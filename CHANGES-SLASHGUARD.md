# Changes in this fork

This is a fork of [google/mangle](https://github.com/google/mangle), Apache-2.0.
Upstream copyright and licence are unchanged and retained in `LICENSE`.

Per Apache-2.0 §4(b), the modified files carry prominent notices of change. This file
records what was changed and why, so the delta is reviewable without diffing.

## Why a fork exists at all

Two capabilities were missing for our use, both small. We are offering both upstream and
neither has been accepted yet; we did not want to block on that, and we expect to need
further patches. The fork is the working copy, not a divergence — it tracks upstream and
carries only what upstream has not yet taken.

## The changes

### 1. `:ne` — not-equals (`symbols/symbols.go`, `builtin/builtin.go`)

Mangle ships `:lt/:le/:gt/:ge` but no not-equals, so every inequality must be expressed as
negation over a domain the program derives first. Added at the same four registration
points `:lt` uses. Branch: `upstream-ne`.

### 2. `:string:starts_with` evaluates its pattern (`builtin/builtin.go`)

The builtin evaluated its first argument through the substitution and took its second raw,
requiring the pattern to be a literal in the program text. A prefix computed from data was
rejected, which made a whole class of prefix join inexpressible. Now both arguments are
evaluated. Literal patterns are unaffected. Branch: `upstream-startswith`.

## Verification

Both changes build clean (`go build ./...`) and were verified against a frozen 1188-fact
corpus: a thirteen-query conformance set matches a SQLite reference implementation
byte-for-byte on every query, including the prefix join that motivated change 2.

### 3. Built-in premises are evaluated in simple-mode provenance (`provenance/provenance.go`)

**The most consequential change in this fork, and the only one that fixed a silent wrong
answer rather than an inexpressible one.**

A premise like `:lt(I, J)` or `:ne(K, "process")` parses as an `ast.Atom`. Simple-mode
`Explain` sent it to `solveAtomPremise`, which searched the **fact store** for `:lt` facts.
There are none — built-ins are decided, not stored. The premise therefore produced no
solutions, and the entire derivation reported `ErrNoProof` for a fact the engine had just
derived correctly.

So **any rule whose body contains a comparison was unexplainable**, which is most security
rules: thresholds, orderings, exclusions. Measured against our own shipping check, whose rule
ends `..., :ne(K, "process")` — every finding it produced was unexplainable in simple mode.

Two things made it worse than a missing feature. The failure is **silent and shaped exactly
like a genuinely underivable goal**: both surface as `provenance: no proof found`, so a
pipeline cannot tell "this finding has no derivation" from "the explainer could not follow
it". And the workaround — full mode — costs 2.2× wall time and buffers every derivation event
in memory (measured: 307,643 events for 47,361 derived facts), which made the defect read as
a mode-selection trade-off rather than as a bug.

The fix mirrors the dispatch the engine already performs at `engine/premise.go:31-43`: if the
premise predicate `IsBuiltin()`, call `builtin.Decide` and thread the resulting substitutions
through, instead of querying the store. A built-in contributes no proof node, because there is
no fact to cite; the rule's other premises still carry the derivation.

Regression tests in `provenance/builtin_premise_test.go` cover `:lt`, `:le`, `:gt`, `:ne`, a
control with no built-in, that a **false** built-in still yields no proof (so the fix cannot
degenerate into "skip built-ins"), and that simple and full mode now agree on the proof ID for
the same derivation.

Not yet offered upstream. It should be — it is not SlashGuard-specific.

### 4. `fn:list:concat` — concatenate two lists (`symbols`, `builtin`, `functional`)

Mangle ships `fn:list:append`, whose type is `(List<X>, X) -> List<X>` — it appends one
**element**. There is no way to concatenate two lists.

That blocks compositional function summaries with access paths, which is the mechanism every
interprocedural taint analysis uses. Instantiating a summary at a call site composes the
summary's path with the path the actual argument already carries: if `wrap` stores its
argument at `.inner` and the argument holds a credential at `.Token`, the call's result holds
it at `.inner.Token`. Without concatenation that composition must be a recursive Datalog rule
whose intermediate results are unbounded — which is exactly what an access-path domain must
not be.

Added at the three registration points `fn:list:append` uses: the symbol, the type rule
`List<X> <= List<X>, List<X>`, and the evaluator. Tests in
`functional/list_concat_test.go` cover both-empty, either-empty, ordering, and a non-list
argument.

**Why it matters beyond convenience.** With it, summary instantiation is ONE rule. CTADL needs
sixteen — its access paths are dotted strings and the empty path is the empty string, so every
combination of empty and non-empty at both ends is a separate case, in a table its own
comments call impossible to write plans for. The list encoding plus concatenation removes that
table entirely.

Verified end to end in `slashguard/research/mangle-capability/probes/P8-summaries.mg`
(a credential composes across two calls to `[/inner, /Token]`) and `P9-recursive-summaries.mg`
(a self-recursive function terminates under the occurrence bound and diverges without it).

Not yet offered upstream. It should be.

### 5. Proof identifiers are deterministic (`provenance/provenance.go`)

Every in-memory fact store iterates a Go map — `SimpleInMemoryStore` at `factstore.go:138`,
`IndexedInMemoryStore` at `:400` — and Go randomises that order on every run. The explainer
consumed the order directly and stopped at `MaxProofs` solutions, so with the default
`MaxProofs = 1` **"the proof" meant "whichever derivation the map yielded first"**.

Measured before the fix: five consecutive runs of the same binary over the same program and
goal produced **five different content-addressed identifiers**. The hash was computed
correctly; the tree it was computed over differed each time.

This is disqualifying rather than untidy. The identifier is the mechanism by which a finding
becomes evidence — it is what an audit cites and what a re-run diffs to show nothing changed.
One that varies run to run can do neither.

**Fixed in the explainer, not the store.** Making `GetFacts` deterministic would impose an
ordering cost on every join in the engine to serve a property only the explainer needs. The
explainer visits few facts — the pattern is usually partly bound, the search capped by
`MaxProofs` — so candidates are collected, sorted by `String()`, and chosen from canonically.
The engine stays free to enumerate in any order; the proof is the canonical member of the set.

After: 10 runs, one identifier, on the goal that previously drifted every time — and on a real
ASVS finding from the shipping check.

Tests in `provenance/determinism_test.go`: stability across 50 explains, that the chosen
premise is the *least* candidate rather than merely a repeatable one, and that
`MaxProofs > 1` still enumerates alternatives (determinism must not be bought by returning
fewer proofs). Mutation-checked — removing the sort fails the suite.

Not yet offered upstream. It should be.

### 6. A truncated proof no longer presents as an axiom (`provenance/`)

The depth-limit node was built as a struct literal with no `Kind`, and `Kind`'s zero value is
`KindEDB` — documented as *"a leaf proof: the fact is stored, not derived"*. So a **derived**
fact the search gave up on was emitted as `edb_leaf` and printed as `[EDB]`.

A consumer joining on `edb_leaf` to enumerate the ground facts a finding rests on would have
accepted an unexplained derived fact as one of them: no error, no missing row, and the
evidence artifact silently claiming an axiom that is not one.

Added `KindTruncated` and a `truncated_at(ProofID, Fact)` relation. Emitting nothing would
have made the truncation invisible; emitting it as `edb_leaf` asserted a falsehood. The tree
printer now says `[TRUNCATED: search exceeded max depth; this subtree is unexplained]`.

Before / after on the same goal:

```
- edb_leaf(/proof/partial/…,[/path, /n0, /n202]).      # a derived fact, asserted as an axiom
+ truncated_at(/proof/partial/…,[/path, /n0, /n202]).  # the search stopped here
  edb_leaf(/proof/…,[/edge, /n251, /n300]).            # a genuine stored fact, unchanged
```

Tests in `provenance/truncation_test.go`, mutation-checked: restoring the Kind-less literal
fails both.

**Was open, now fixed — see change 9,** which also corrects the diagnosis recorded here.

### 7. Aggregated derivations are explainable in simple mode (`provenance/provenance.go`)

Simple mode skipped every rule carrying a transform, so a goal whose derivation passed
through an aggregation had **no proof at all** — `ErrNoProof` for a fact the engine had just
derived. The goal did not need to carry the transform itself; a premise carrying one was
enough to fail the whole derivation:

```
double_decoded(V, N) :- decode_count(V, N), :lt(1, N).          # no transform
decode_count(V, N)   :- decode(_, V, _) |> do fn:group_by(V), let N = fn:count().   # transform
```

`double_decoded("v", 2)` is derived and was unexplainable.

That silently removed an entire class of requirement from having evidence. Anything phrased
as a count — ASVS `v5.0.0-1.1.1`'s *"decoded or unescaped into a canonical form only once"* is
the clear case — produced findings that could not be cited, and the failure was
indistinguishable from a goal that is not derivable.

**What is and is not reconstructed.** The package doc is right that post-hoc grouping is
unreliable: which rows fed a group depends on evaluation order, and guessing would produce a
confident, wrong list of evidence. So the node names the **rule** and the **transform**, and is
marked `Partial` — the aggregation's inputs are declared unreconstructed rather than invented.
Strictly more than `ErrNoProof`, and honest about the gap, which is the discipline
`truncated_at` applies to the depth limit. Full mode records the group's inputs during
evaluation and remains the way to get them.

Tests in `provenance/transform_test.go`, including that an **underived** aggregate goal still
has no proof — without which the fix would degenerate into "any transform rule proves
anything". Mutation-checked: restoring the skip fails three of them.

### 8. Taint benchmarks (`engine/taint_bench_test.go`) — ADDITIVE, not a fix

No engine change. Taint checking is the canonical Datalog application, and the question was
never whether Mangle can express it — recursion, stratified negation, `:ne`, the string
predicates and lists are all present. The question was which FORMULATION scales, and the
three differ by orders of magnitude.

Measured on this fork, synthetic flow graph, fanout 2:

| formulation | 100 nodes | 1000 | 5000 |
|---|---|---|---|
| set-based reachability | 0.78 ms | 12 ms | 70 ms |
| reachability + sanitizer barriers | 0.71 ms | 7.5 ms | 33 ms |

| path-carrying (`tainted(V, Path)`) | 12 nodes | 16 | 20 |
|---|---|---|---|
| | 8.9 ms | 30 ms | 165 ms |

**Path-carrying costs more at 20 nodes than reachability does at 5000.** The reason is
counted rather than asserted: at 18 nodes reachability derives 18 facts and path-carrying
derives 3759, because it derives one fact per distinct path prefix and the path count grows
like Fibonacci in the node count at fanout 2. `TestPathCarryingExplodes` records that curve.

The consequence for us: a formulation that carries the flow path in the term gives witnesses
natively and is unusable beyond toy graphs. Staging — cheap set-based reachability first,
paths reconstructed only for surviving source/sink pairs — is therefore NECESSARY rather than
an optimisation. That is the shape CodeQL uses; its `DataFlowImplStage1.qll` is described as
"a fast initial pruning of global (interprocedural) data flow reachability".

Two controls keep the benchmarks honest. `TestTaintFormulationsAgree` requires the
formulations to find the same answer, because a fast formulation that finds nothing is broken
rather than cheap. `TestSanitizerActuallyBlocks` requires the barrier to stop a flow on a
chain with no way round it, or the sanitized benchmark would be measuring a negation that
never fires — a duplicate of the reachability benchmark wearing a different name.

WHAT THESE DO NOT MEASURE: precision. A synthetic graph has no aliasing, no field
sensitivity and no interprocedural summaries, so nothing here says how many real findings
would be true. That needs a corpus with known answers and is a separate question.

### 9. The proof cache is keyed by what the answer actually depended on (`provenance/provenance.go`)

Change 6 left this open: raising `-max-depth` could turn a returned proof into `ErrNoProof` for
a fact that is in the store. More budget, less result.

**Reproduced before it was fixed,** because the earlier note described the symptom from a
300-hop program nobody kept. The property that matters is SOUNDNESS: a fact the engine derived
and stored must never come back `ErrNoProof`. On a 9-node cyclic graph the unfixed explainer
reports **12 of 81** derived facts as unprovable; at 20 nodes, **332 of 363**. Zero after the
fix. Fixture in `provenance/memo_soundness_test.go`.

**A correction to this entry's own first draft, kept because the mistake is instructive.** The
first version of that test measured MONOTONICITY — a goal provable at one `MaxDepth` staying
provable at a larger one — and reported 37,255 violations across four graph shapes. That number
was an artifact. At a tight `MaxDepth` the explainer returns a derivation whose premises are
truncated nodes, the test counted that partial result as "proved", and nearly every violation
was "partial proof at depth 1 versus `ErrNoProof` at depth N". Counting a partial proof as a
proof is precisely the conflation change 6 exists to remove. With partial results correctly
treated as undecided, the monotonicity sweep finds **nothing** even at the size that produced
the 37,255 — it was decorative, and it was checked against the unfixed explainer rather than
assumed, which is the only reason that was discovered before it shipped as a regression test.

**The cause.** The cache was `map[uint64][]*ProofNode` — keyed by goal hash and nothing else,
which asserts that a goal's proofs depend only on the goal. They also depend on the remaining
depth budget and on which goals are already in progress, so two context-dependent non-answers
were stored as facts about the program: the cycle-breaker's `nil`, and a subtree the depth
limit cut off.

**The keying decision.** An entry now carries the conditions under which it is valid — the
height it consumed, the on-stack goals it cut against, and whether the budget cut it short —
and `reusable()` checks them. Answers with no dependencies and no truncation are facts about
the program and cache exactly as before, which is what keeps negative caching load-bearing.
Depth-truncated answers go in a second cache keyed by goal **and** the budget that cut them,
since that is precisely where such an answer is valid.

**A CORRECTION TO CHANGE 6'S DIAGNOSIS, and it is the most useful thing on this page.** The
earlier note recorded two attempted fixes as having "failed" on performance, and concluded
negative caching was "load-bearing for performance AND unsound for correctness". The second
half is right and the first is a misattribution. The old cache was fast *because* it was
wrong: a cut-poisoned negative pruned the search and returned `ErrNoProof` in about a
millisecond for a goal that is derivable. Measured on the 9-node fixture: the unfixed explainer
answers all 81 goals in **16 ms** with 12 of them wrong; the fixed one answers all 81 correctly
in **363 ms**. There was never a sound-and-equally-fast version to find; the earlier attempts
were being measured against a baseline that was cheating.

The budget-keyed truncation cache recovers most of the cost: `path(/n17, /n12)` at
`MaxDepth=10` went from **39.8 s to 5.8 ms**. Refuting an underivable goal on an 80-node
cyclic graph takes **134 µs**.

**THE LIMIT, PINNED AS A TEST, AND IT IS A REAL COST.** Sound memoisation over a large
recursive cluster needs fixpoint iteration over that cluster's answers, which this explainer
does not do. On a 120-node cyclic graph the outermost goal of the cluster only closes at the
very end, so its members stay conditional and are re-explored: 20,000,000 expansions with
1,303,094 recomputations and no completion. Letting conditional answers be reused without
checking their dependencies makes the same case refute in 117 ms — and reintroduces the
defect. That is the whole trade, measured at both ends.

The cost is steep on dense recursive goals: explaining every derived fact of the 10-node
fixture takes **10.2 s** against **72 ms** unfixed, and the 12-node version does not finish in
two minutes. Real corpora are not dense cyclic path graphs — the ASVS chain runs unchanged
after this change — but whether to spend the engine work on real tabling is a founder call and
is NOT made here.

So `MaxSteps` bounds the search and `ErrSearchExhausted` reports that it stopped.
`TestDenseGraphIsUndecidedNotRefuted` pins the guarantee: **never a refutation the explainer
did not earn.** This is the same defect class as change 6 one level up — `ErrNoProof` meant
both "no derivation exists" and "the explainer could not finish", exactly as a truncated node
used to mean both "leaf" and "gave up". Where the old code returned a fast wrong refutation,
this returns an explicit undecided.

Not yet offered upstream. The `:ne` and `starts_with` branches are independent of it.

### 10. Tabling: recursive goals iterate to a fixpoint (`provenance/provenance.go`)

Change 9 restored soundness and left a cost: sound memoisation over a large recursive cluster
needs fixpoint iteration the explainer did not do, so that shape became slow rather than wrong.
The founder ruled to fund the work (DR-0177): *"THE explainer SHALL decide every goal whose
derivation the engine computed."*

**The mechanism, and it is three small pieces rather than a rewrite.**

- `answers` is the table: best-known proofs per goal, growing monotonically across passes.
- A goal met while already in progress **returns its current answers instead of `nil`**. That
  one line is the crux. Returning nothing made a recursive derivation unprovable on the very
  pass that discovered it, because "in progress" and "no derivation" produced the same answer.
- The **leader** of a cluster — the goal left with no outstanding dependencies — re-evaluates
  until no new answer appears, then the cluster is complete. A `passCache` holds conditional
  answers for the duration of one pass, which restores sharing inside a pass without letting a
  pass trust the one before it.

**Measured.** Explaining every derived fact of the fixture, unfixed → change 9 → tabling:

| nodes | facts | unfixed | change 9 | tabling |
|---:|---:|---|---|---|
| 10 | 91 | 72 ms, 24 wrong | 10.2 s | **129 ms** |
| 12 | 144 | 156 ms, 66 wrong | did not finish in 2 min | **464 ms** |
| 16 | 241 | 408 ms, 188 wrong | did not finish | **1.6 s** |
| 20 | 363 | 1.0 s, 332 wrong | did not finish | **4.3 s** |

Zero unprovable and zero undecided at every size. The 120-node underivable goal that previously
consumed 20,000,000 expansions without completing is now correctly **refuted in 11.1 s**.

So tabling is not merely faster than change 9 — it is faster than the ORIGINAL unsound cache at
every size beyond the smallest, while being correct. The trade change 9 recorded between
soundness and speed was real for the formulation it had, and is gone under this one.

The regression fixture was raised from 9 nodes to 16 as a direct result: before tabling, 16
nodes did not finish, so the test could not have covered the size where the unfixed explainer
gets 188 of 241 facts wrong.

`ErrSearchExhausted` and `MaxSteps` stay. They no longer paper over a capability limit — they
are the runaway guard, and the guarantee they carry is unchanged: never a refutation the
explainer did not earn.

Not yet offered upstream.

### 11. `fn:string:to_number` — the conversion Mangle only ships one way (`symbols`, `builtin`, `functional`)

Mangle ships `fn:number:to_string`, `fn:float64:to_string` and `fn:name:to_string`, and nothing
back. The asymmetry is invisible until a program has to compare a value that arrived as text
against one that arrived as a number, which is the ordinary shape of a policy check: the
declared answer is parsed out of YAML and reaches the fact base as `/string`, the literal it
must hold the code to is read out of source and reaches it as `/number`, and `:lt` bridges
neither.

The alternative was to make each producer decide which side to coerce. That puts the same
judgement in as many places as there are producers, and they drift — the five quoting
implementations `tools/sgcommon/quote.go` was created to replace are the precedent.

**It errors rather than yielding zero, and that is the whole of the design.** A conversion
returning 0 for a string it cannot read would make every `:lt(Declared, Actual)` comparison
against it succeed, so a malformed declaration would report as a satisfied policy — a wrong
answer that never looks wrong. It is also strict in the other direction: base ten, no
whitespace, no other base, nothing `ast.FormatNumber` would not have produced. A value the
engine quietly normalised is a value that differs from the one a reader sees in the file.

Tests in `functional/string_to_number_test.go` cover the accepted forms, ten refused ones,
the round trip against `FormatNumber`, a non-string argument, and that the error names the
offending value so a caller can say which declaration is malformed. Mutation-checked:
replacing the parse failure with `ast.Number(0), nil` fails the suite.

Not yet offered upstream. It should be.

### 12. `:list:member` accepts a bound first argument (`builtin/builtin.go`)

**The mode was the whole of the restriction, and the evaluator had always been right.**

`builtin.Decide` has an `if !memberIsVar` branch that runs `fn:list:contains` for exactly the
case where the member is already known. `symbols.ListMember`'s own doc comment said
`mode(+, -)`. But `builtin.Predicates` declared arg 0 as `ArgModeOutput`, and
`ast.Mode.Check` rejects the goal during analysis, so that branch was unreachable from any
program. The error was `expected Head (arg 0) to be a free variable` — which reads as a
capability limit and was a typo-scale mistake.

What it cost is the natural form of a large class of security rule. "The algorithm is one of
the approved ones", "the audience is one this service answers to", "the channel is one the
policy accepts" are each `:list:member(Value, Approved)` with `Value` bound by an earlier
premise. The workaround was to enumerate and compare — `:list:member(M, Approved), M = Value` —
which computes the same answer while reading as a search for something already known, and which
`slashguard/research/mangle-capability/FINDINGS.md` recorded as Gap C.

One token: `ArgModeOutput` becomes `ArgModeInputOutput`. Tests in
`engine/allowlist_builtins_test.go` run through **analysis**, not through `Decide` — a unit
test against the evaluator would have passed on the unfixed engine and proved nothing. They
cover the bound case, that the free-variable case still generates every element (the fix must
widen the mode, never narrow it), and that a free LIST is still refused, because a domain the
engine would have to invent is an unbounded relation rather than an answer. Mutation-checked.

Not yet offered upstream. It should be.

### 13. `:string:matches` — pattern matching (`symbols`, `builtin`)

Mangle ships prefix, suffix and substring matching and no pattern matching at all. Anything
shaped "a version at least this recent", "a cipher suite from this family", "a directive of
this form" therefore had to be decided inside a producer and reach the engine as a pre-cooked
boolean — which moves policy out of the rules, where it is reviewed as part of the check and
carries a fixture pair, and into an extractor, where it is neither.

RE2, so no backreferences and no lookaround, and no pattern can backtrack pathologically. That
is the same limit `tools/sgfacts/db.go` already documents for its own regexes.

Both arguments are evaluated through the substitution, for the reason recorded on change 2: a
pattern that must be a program literal cannot be joined against data, and the approved shape
lives in a declaration file rather than in the rule.

**An invalid pattern is an error, never a silent non-match.** `regexp.MatchString` returns
`(false, err)`, and a caller that dropped the error would report "nothing matched" — which is
indistinguishable from a clean result, and is the conflation changes 6 and 9 exist to remove
one level down. Tests in `engine/allowlist_builtins_test.go`, mutation-checked: swallowing the
compile error fails the suite.

**IT HAS NO CONSUMER YET, and that is recorded rather than left to be noticed.** No check in
the tranche that added it uses a pattern; its first intended consumer is the TLS version set of
ASVS V12.1.1, which needs a configuration producer that does not exist. A control that exists
and is never invoked is the failure this repository keeps finding under other names, so the
debt carries a decision record and a review date rather than a good intention.

**A BUILT-IN PREDICATE NEEDS FOUR REGISTRATIONS, NOT THREE, and finding that out cost an hour
that the next person should not pay.** Change 4 records three registration points for a
*function* — the symbol, the type rule, the evaluator — and a *predicate* additionally needs
its relation type in `symbols.BuiltinRelations`, which `analysis.inferRelTypesFromPremise`
consults. With three of the four in place, `:string:matches` passed every unit test in
`engine/` and `functional/` and then failed the first time it was pointed at the shipped
driver, with an error naming neither the missing table nor the intended type:

```
load probe.mg: type mismatch: cannot find assignment that works for premise
               :string:matches(V,"^TLSv1[.][23]$")
```

The gap was in the harness, not the engine: `engine`'s `analyzeAndEvalProgram` helper does not
reach that inference path, so a built-in can be unit-test-complete and unloadable by the binary
the gates actually run. `interpreter/builtin_registration_test.go` now exercises each of the
three new built-ins through `Interpreter.Load`, at the level `driver`, `sgates` and `sgreport`
use. Mutation-checked: removing the `BuiltinRelations` entry fails it.

Not yet offered upstream. It should be.

## Upstreaming

Each change is on its own single-concern branch so it can be offered as an independent
pull request. If all are accepted this fork becomes unnecessary and should be retired.
