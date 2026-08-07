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

### 3. Taint benchmarks (`engine/taint_bench_test.go`) — ADDITIVE, not a fix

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

## Upstreaming

Each change is on its own single-concern branch so it can be offered as an independent
pull request. If both are accepted this fork becomes unnecessary and should be retired.
