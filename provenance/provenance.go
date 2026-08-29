// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// Package provenance computes proof trees for derived (IDB) facts.
//
// Two modes are supported:
//
//   - "Simple provenance" ([Explain]) works post-hoc: given a program and
//     the final fact store, it backward-chains to assemble proofs. It
//     handles positive Datalog, equality/inequality builtins, stratified
//     negation via closed-world absence, and recursion with cycle
//     detection. Rules that use aggregation or other transforms are
//     skipped in this mode because post-hoc reconstruction of grouping is
//     not reliable.
//
//   - "Full provenance" ([BuildFromRecording]) uses a [MemoryRecorder]
//     installed via [engine.WithDerivationRecorder] to capture derivation
//     events *during* evaluation. It handles the same features as simple
//     provenance, plus let-transforms (row-wise) and do-transforms
//     (aggregation). When a recorder is attached, the engine fires
//     callbacks at every derivation point so the full DAG, including
//     group-feeding facts, is available to [BuildFromRecording] without
//     re-querying the store.
//
// Both modes produce the same [ProofNode] shape and are emitted through
// the same [EmitFacts] / [Print] helpers.
//
// Proof nodes are identified by a 128-bit content hash computed from the
// rule, the derived fact, and the (sorted) identifiers of sub-proofs. That
// makes the proof graph a DAG where identical sub-derivations are shared.
package provenance

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"sort"

	"codeberg.org/TauCeti/mangle-go/analysis"
	"codeberg.org/TauCeti/mangle-go/ast"
	"codeberg.org/TauCeti/mangle-go/builtin"
	"codeberg.org/TauCeti/mangle-go/factstore"
	"codeberg.org/TauCeti/mangle-go/functional"
	"codeberg.org/TauCeti/mangle-go/unionfind"
)

// Kind distinguishes EDB leaves from derivations.
type Kind int

const (
	// KindEDB is a leaf proof: the fact is stored, not derived.
	KindEDB Kind = iota
	// KindDerived is an interior proof: the fact was derived by a rule.
	KindDerived
	// KindAbsence is a leaf proof of negation: the fact is NOT in the store.
	// Sound under stratified evaluation, which Mangle uses: by the time a
	// negated premise is checked, the stratum defining its predicate has
	// already run to fixpoint.
	KindAbsence
	// KindLetRow is an output of a row-wise let-transform. Its single
	// premise is the conjunctive body row (recorded as a KindDerived
	// node with the body atoms as sub-proofs).
	KindLetRow
	// KindDoAggregate is an output of a do-transform. Its premises are
	// the sub-proofs of the facts that fed this group. The group's
	// key values are stored in GroupKey.
	KindDoAggregate
	// SLASHGUARD: KindTruncated is a node the explainer gave up on — the search
	// exceeded MaxDepth. It is NOT a leaf: the fact may well be derived, and this
	// node says nothing about how.
	//
	// It exists because the truncation node used to be built as a struct literal
	// with no Kind, and Kind's zero value is KindEDB — "a leaf proof: the fact is
	// stored, not derived". So a truncated DERIVED fact was emitted as `edb_leaf`,
	// i.e. asserted as an axiom, and printed as [EDB]. A consumer joining on
	// edb_leaf to enumerate the ground facts a finding rests on would have accepted
	// an unexplained derived fact as one of them, with no error and no missing row.
	KindTruncated
)

// Binding records one entry of a rule's substitution σ.
type Binding struct {
	Var   ast.Variable
	Value ast.Constant
}

// ProofNode is a node in the proof DAG. Shared sub-proofs point to the same node.
type ProofNode struct {
	// ID is a stable, content-addressed identifier of the form "/proof/<hex>".
	ID string
	// Fact is the ground atom this node proves.
	Fact ast.Atom
	// Kind is KindEDB for leaves or KindDerived for rule applications.
	Kind Kind
	// Rule is the clause that fired; nil when Kind == KindEDB.
	Rule *ast.Clause
	// RuleID is the content-addressed rule identifier "/rule/<hex>"; empty when Kind == KindEDB.
	RuleID string
	// Bindings are the rule's substitution entries; empty when Kind == KindEDB.
	Bindings []Binding
	// Premises are the sub-proofs matching the rule's body atoms, in body order.
	Premises []*ProofNode
	// GroupKey is set on KindDoAggregate nodes; it holds the group-by
	// values that define the group this aggregate was computed over.
	GroupKey []ast.Constant
	// TransformText is set on KindLetRow and KindDoAggregate nodes to the
	// rule's transform clause pretty-printed (e.g. "do fn:group_by(X), let S = fn:sum(Y)").
	TransformText string
	// Partial is true if the proof could not be fully expanded (e.g. rule used
	// a negated premise, a transform, or exceeded MaxDepth).
	Partial bool
}

// Options tunes the explainer.
type Options struct {
	// MaxProofs caps the number of alternative proofs returned for a goal.
	// Defaults to 1 (shortest proof only) when zero.
	MaxProofs int
	// MaxDepth caps proof-tree depth. Defaults to 64 when zero. Exceeding the
	// depth marks sub-proofs as Partial rather than failing.
	MaxDepth int
	// MaxSteps caps total goal expansions. Defaults to defaultMaxSteps when zero.
	//
	// SLASHGUARD. MaxDepth bounds how DEEP the search goes; nothing bounded how WIDE. On a
	// cyclic graph the two are not related — a shallow budget over a densely connected fact
	// base still enumerates a combinatorial number of paths. Exceeding this yields
	// ErrSearchExhausted, never ErrNoProof.
	MaxSteps int
}

const (
	defaultMaxProofs = 1
	defaultMaxDepth  = 64
	// defaultMaxSteps is deliberately generous: it is a runaway guard, not a tuning knob.
	// Every goal in the corpora this fork was built for decides in far fewer expansions.
	defaultMaxSteps = 2_000_000
)

// ErrNoProof indicates that no proof was found for the goal. The goal may
// not be in the store, or its derivation uses features outside simple
// provenance (aggregation, transforms, temporal annotations).
var ErrNoProof = errors.New("provenance: no proof found")

// ErrSearchExhausted indicates the explainer ran out of search budget before it could decide
// the goal. The goal may well be derivable; this says only that the search stopped.
//
// SLASHGUARD, AND THIS IS THE SAME DEFECT CLASS AS KindTruncated, ONE LEVEL UP. A truncated
// subtree used to be emitted as an EDB leaf — a give-up asserted as an axiom. ErrNoProof had
// the identical problem at the top: it meant BOTH "this goal has no derivation" and "the
// explainer could not finish", and a consumer cannot tell a negative result from a failure to
// compute one. The four-state model forbids UNOBSERVED from rounding up to a pass, and it
// equally forbids it from rounding down to a refutation.
//
// This matters because the honest fix to the cache-keying defect makes the search cost real.
// The old cache was fast because it was wrong: a cut-poisoned negative pruned the search and
// returned ErrNoProof in about a millisecond for a goal that IS derivable. Measured on
// path(/n17, /n12) at MaxDepth=5 — 1.0ms and wrong, against 242ms and right. Sound memoisation
// does not get to keep that speed, so some goals now exceed the budget, and saying so is the
// only alternative to inventing an answer.
var ErrSearchExhausted = errors.New("provenance: search budget exhausted before the goal could be decided")

// ErrGoalNotGround indicates the caller supplied a goal with free variables.
// Callers should materialize goals by querying the store first.
var ErrGoalNotGround = errors.New("provenance: goal must be ground")

// Explain returns proof trees for the given ground goal. Pass a non-nil
// [Options] to cap alternative proofs or proof depth.
//
// If the goal predicate is EDB and the fact is stored, a single KindEDB
// leaf is returned. If the predicate is IDB, each returned tree corresponds
// to one successful rule application.
func Explain(program *analysis.ProgramInfo, store factstore.ReadOnlyFactStore, goal ast.Atom, opts Options) ([]*ProofNode, error) {
	if opts.MaxProofs == 0 {
		opts.MaxProofs = defaultMaxProofs
	}
	if opts.MaxDepth == 0 {
		opts.MaxDepth = defaultMaxDepth
	}
	if opts.MaxSteps == 0 {
		opts.MaxSteps = defaultMaxSteps
	}
	if !isGround(goal) {
		return nil, ErrGoalNotGround
	}
	e := &explainer{
		program:    program,
		store:      store,
		opts:       opts,
		cache:      make(map[uint64]*memoEntry),
		truncCache: make(map[truncKey]*memoEntry),
		answers:    make(map[uint64][]*ProofNode),
		passCache:  make(map[uint64]*memoEntry),
		onStack:    make(map[uint64]bool),
		ruleIDs:    make(map[int]string),
	}
	proofs := e.explain(goal, 0)
	if len(proofs) == 0 {
		// The order matters and is the whole point. An exhausted search has NOT shown the goal
		// underivable, so it must never be reported as ErrNoProof.
		if e.exhausted {
			return nil, ErrSearchExhausted
		}
		return nil, ErrNoProof
	}
	return proofs, nil
}

// memoEntry is a cached answer PLUS the two things that decide whether it is an answer about
// the program or an artifact of the search that produced it.
//
// SLASHGUARD. The cache used to be map[uint64][]*ProofNode — keyed by goal hash and nothing
// else — which asserted that a goal's proofs depend only on the goal. They do not. They also
// depend on how much depth budget was left when the goal was met, and on which goals were
// already being proved higher up the stack. Storing an answer shaped by either under a
// depth-free, context-free key is what made more budget yield less result.
type memoEntry struct {
	proofs []*ProofNode
	// height is how many explain levels this answer consumed beneath the goal. An answer that
	// fitted in h levels fits in any budget of h or more, so this is what makes a cached
	// answer reusable at a DIFFERENT depth instead of only at the one that produced it.
	height int
	// deps are the on-stack ancestors this computation cut against, sorted. Empty means the
	// search explored the goal to exhaustion and the answer is a fact about the program.
	// Non-empty means the answer is conditional on those goals being in progress.
	deps []uint64
	// truncated marks an answer that ran out of depth budget. It describes the budget, not the
	// goal, and is never reused — a later lookup with more budget must get the real answer.
	truncated bool
}

// explainFrame accumulates, for one in-progress goal, what its subtree consumed and depended
// on. Pushed on entry to explain and merged into the parent on exit.
type explainFrame struct {
	height    int
	deps      map[uint64]bool
	truncated bool
	// pending are goals cached CONDITIONALLY beneath this one. They are held here because a
	// conditional answer is not permanently conditional: it is conditional until the recursive
	// cluster it belongs to finishes. When a goal completes with no outstanding dependencies
	// it is the outermost goal of that cluster, and everything in pending becomes settled.
	//
	// SLASHGUARD, AND THIS IS THE PART THAT MAKES THE FIX VIABLE. Without it, dependency sets
	// propagate up unboundedly, nearly every failing goal in a cyclic graph stays conditional
	// forever, and each one is re-explored from every new context — the exponential blowup that
	// killed both earlier attempts at this defect, and that this fix reproduced on its first
	// measurement (an underivable goal on a 300-hop program did not finish in 600s).
	pending []uint64
}

// truncKey identifies a depth-truncated answer: the goal, plus the budget that cut it.
type truncKey struct {
	goal      uint64
	remaining int
}

type explainer struct {
	program *analysis.ProgramInfo
	store   factstore.ReadOnlyFactStore
	opts    Options
	// cache memoizes proofs per ground goal hash. Avoids recomputing proofs
	// of facts that appear as premises in multiple parent proofs.
	cache map[uint64]*memoEntry
	// truncCache holds answers the DEPTH budget cut short, keyed by goal AND the budget that
	// cut them, because that is exactly the context in which such an answer is valid.
	//
	// SLASHGUARD. Refusing to cache truncated answers at all is correct and catastrophically
	// slow: a tight MaxDepth truncates constantly, so nothing is cacheable and the search
	// thrashes. Measured on path(/n17, /n12) before this cache existed — 39.8s at MaxDepth=10
	// against 205ms at MaxDepth=200, i.e. MORE budget ran 200x FASTER because a generous budget
	// truncates rarely and therefore memoises. Keying by the budget recovers the sharing
	// without reintroducing the poisoning: an answer cut off at budget R is reused only by
	// another lookup at exactly R.
	truncCache map[truncKey]*memoEntry
	// onStack tracks goals currently being proved to break cycles.
	onStack map[uint64]bool
	// frames is the stack of in-progress goals, innermost last.
	frames []*explainFrame
	// steps counts goal expansions; exhausted records that the budget ran out, so a nil
	// result can be reported as undecided rather than as a refutation.
	steps     int
	exhausted bool
	// answers is THE TABLE (DR-0177). Best-known proofs per goal, growing monotonically
	// across fixpoint passes. A goal met while already in progress reads its answers from
	// here instead of receiving nothing, which is what makes recursive clusters converge
	// rather than being re-explored from every context.
	answers map[uint64][]*ProofNode
	// passCache holds CONDITIONAL answers — those computed while some ancestor was still in
	// progress. They are valid only within the fixpoint pass that produced them, because a
	// later pass runs against a larger answer table. Cleared at the start of each pass.
	//
	// This is what makes tabling affordable. Without it every conditional goal is recomputed
	// at every encounter within a single pass, which is precisely the exponential blowup the
	// pre-tabling fix hit: 20,000,000 expansions and 1,303,094 recomputations on a 120-node
	// graph. With it, sharing is restored inside a pass and correctness is restored across
	// passes, which the two caches keep separate rather than trading off.
	passCache map[uint64]*memoEntry
	// epoch increments whenever any goal's answer set grows. A leader iterates while it keeps
	// changing; equality means the cluster has reached its fixpoint.
	epoch int
	// ruleIDs memoizes content-addressed rule IDs keyed by index in program.Rules.
	ruleIDs map[int]string
}

// top returns the frame of the goal currently being proved, or nil at the top level.
func (e *explainer) top() *explainFrame {
	if len(e.frames) == 0 {
		return nil
	}
	return e.frames[len(e.frames)-1]
}

// noteChild merges a completed (or reused) sub-answer into the enclosing goal's frame, so that
// height and dependency information propagate all the way up rather than being lost at the
// first cache write.
func (e *explainer) noteChild(height int, deps []uint64, truncated bool) {
	f := e.top()
	if f == nil {
		return
	}
	if height > f.height {
		f.height = height
	}
	for _, d := range deps {
		// ONLY GOALS STILL IN PROGRESS. A dependency recorded when this answer was first
		// computed refers to that stack, not this one; a goal that has since finished is no
		// longer constraining anything. Propagating stale dependencies made every ancestor
		// permanently conditional on goals nobody was waiting for, so nothing was ever
		// reusable and the search re-explored the same failures from every context. That was
		// the blowup — not the conditional-answer idea itself.
		if e.onStack[d] {
			f.deps[d] = true
		}
	}
	if truncated {
		f.truncated = true
	}
}

// reusable decides whether a cached answer may be returned in the CURRENT context.
//
// The three cases are the whole fix, and each rejects a specific way the old unconditional
// cache lied:
//
//	truncated, or taller than the remaining budget  — an artifact of the budget. Recompute:
//	  this is the case that made a proof marked partial at a depth where nothing was near the
//	  limit, and made raising MaxDepth change an answer for the worse.
//	no dependencies                                 — the search exhausted the goal, so the
//	  answer is about the program. Always reusable, and this is the case that keeps negative
//	  caching alive: a genuinely underivable goal is still cached, so the exponential
//	  re-exploration that killed the naive "never cache empty results" fix does not happen.
//	dependencies                                    — conditional on those goals being in
//	  progress. Reusable when it already carries every proof the caller can use, or when the
//	  same cuts would recur because each dependency is still on the stack.
func (e *explainer) reusable(ent *memoEntry, remaining int) bool {
	if ent.truncated || ent.height > remaining {
		return false
	}
	if len(ent.deps) == 0 {
		return true
	}
	if len(ent.proofs) >= e.opts.MaxProofs {
		return true
	}
	for _, d := range ent.deps {
		if !e.onStack[d] {
			return false
		}
	}
	return true
}

func sortedKeys(m map[uint64]bool) []uint64 {
	if len(m) == 0 {
		return nil
	}
	out := make([]uint64, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Slice(out, func(i, j int) bool { return out[i] < out[j] })
	return out
}

func (e *explainer) explain(goal ast.Atom, depth int) []*ProofNode {
	remaining := e.opts.MaxDepth - depth
	if remaining < 0 {
		// The budget ran out HERE, which is a fact about the enclosing computation. Marking the
		// parent frame is what stops that answer being cached as though it were about the goal.
		if f := e.top(); f != nil {
			f.truncated = true
		}
		return []*ProofNode{{Fact: goal, Kind: KindTruncated, Partial: true, ID: partialID(goal)}}
	}
	e.steps++
	if e.steps > e.opts.MaxSteps {
		// Mark the enclosing computation so its answer is never cached as a settled fact:
		// giving up is a property of the budget, exactly like truncation.
		e.exhausted = true
		if f := e.top(); f != nil {
			f.truncated = true
		}
		return nil
	}
	h := goal.Hash()
	if ent, ok := e.cache[h]; ok && e.reusable(ent, remaining) {
		e.noteChild(ent.height+1, ent.deps, ent.truncated)
		return ent.proofs
	}
	if ent, ok := e.passCache[h]; ok && !ent.truncated && ent.height <= remaining {
		// A conditional answer from THIS pass. Reusing it is what keeps a pass affordable;
		// it is discarded before the next pass rather than trusted beyond one.
		e.noteChild(ent.height+1, ent.deps, false)
		return ent.proofs
	}
	if ent, ok := e.truncCache[truncKey{h, remaining}]; ok {
		e.noteChild(ent.height+1, ent.deps, true)
		return ent.proofs
	}
	if e.onStack[h] {
		// TABLING (DR-0177). This used to return nil, which is what made a recursive
		// derivation unprovable on the pass that discovered it: the goal was in progress, so
		// the answer was "nothing", and nothing is indistinguishable from "no derivation".
		// Returning the answers found so far lets the enclosing derivation complete using a
		// proof an earlier pass established, and the leader keeps iterating until no new
		// answer appears.
		if f := e.top(); f != nil {
			f.deps[h] = true
		}
		return e.answers[h]
	}
	e.onStack[h] = true
	frame := &explainFrame{deps: map[uint64]bool{}}
	e.frames = append(e.frames, frame)

	var proofs []*ProofNode
	for {
		epoch := e.epoch

		// Each pass starts from a clean frame: height, truncation and dependencies are
		// properties of THIS pass, and carrying them across iterations would make a goal look
		// permanently conditional on a cut that a later pass no longer needs.
		frame.height, frame.truncated = 0, false
		for k := range frame.deps {
			delete(frame.deps, k)
		}
		frame.pending = frame.pending[:0]

		proofs = e.evaluateGoal(goal, depth)

		// Answers grow monotonically. This is the table: a proof found in one pass is
		// available to the next, which is what lets a cut return something useful instead of
		// nothing and is the whole mechanism by which the fixpoint converges.
		if len(proofs) > len(e.answers[h]) {
			e.answers[h] = proofs
			e.epoch++
		}
		delete(frame.deps, h)

		// A goal with no outstanding dependencies is the LEADER of its recursive cluster: the
		// cluster is closed beneath it, so it is the one goal that can legitimately iterate
		// the cluster to a fixpoint. A non-leader returns its provisional answer and will be
		// re-evaluated by whichever goal does close the cluster.
		leader := len(frame.deps) == 0
		if !leader || e.epoch == epoch || e.steps > e.opts.MaxSteps {
			break
		}
		// Another pass. Conditional results from the previous pass were computed against a
		// smaller answer table and must not be reused, or nothing would ever improve.
		e.passCache = make(map[uint64]*memoEntry)
	}

	// SLASHGUARD: cache the answer TOGETHER WITH what it consumed and what it depended on.
	//
	// THE DEFECT THIS FIXES, AND IT WAS MEASURED BEFORE IT WAS FIXED. `e.cache[h] = proofs`
	// ran unconditionally against a key that was the goal hash and nothing else. That asserts
	// a goal's proofs depend only on the goal. They also depend on the remaining depth budget
	// and on which goals were already in progress, so two kinds of context-dependent
	// non-answer were stored as though they were facts about the program:
	//
	//   a CUT result. The cycle-breaker returns nil for a goal already being proved higher up
	//   the stack. That nil is correct THERE and meaningless elsewhere — the goal may be
	//   perfectly derivable from another context. Cached, it made a provable goal permanently
	//   unprovable.
	//
	//   a TRUNCATED result. A node the depth limit cut off describes the BUDGET, not the goal.
	//   With no depth in the key, a goal first met near the limit poisoned every later lookup
	//   of it at a shallow depth.
	//
	// The symptom is non-monotonic: more budget, less result. Reproduced in
	// memo_monotonicity_test.go before this change — a 20-node chain with back edges yields
	// 37,255 goal/depth pairs that prove at one MaxDepth and return ErrNoProof at a larger one.
	// `path(/n17, /n12)` proves at MaxDepth=1 and fails from 54 up.
	//
	// WHY THIS IS A KEYING DECISION AND NOT A PATCH. The previous note recorded two attempted
	// fixes, both of which throttled the cache and neither of which kept it: refusing to cache
	// empty results at all made an underivable goal re-explore its failing subtree
	// exponentially, and the SLG completion test degenerated into the same thing on dense
	// graphs. Both failed because they asked "may this answer be cached?" — a yes/no question
	// about an entry whose key was already wrong.
	//
	// The question that works is "under what conditions is this answer valid?", and the answer
	// travels WITH the entry: the height it consumed, the on-stack goals it cut against, and
	// whether the budget cut it short. Nothing is thrown away. An answer that is a fact about
	// the program — no dependencies, no truncation — is cached and reused exactly as before,
	// which is what keeps negative caching load-bearing and avoids the exponential blowup that
	// killed both earlier attempts. Only answers that were shaped by the search carry a
	// condition, and `reusable` checks it. See the three cases documented there.
	//
	// LIMIT, STATED RATHER THAN DISCOVERED. A conditional answer that already carries
	// MaxProofs proofs is reused without re-checking its dependencies, because the caller
	// cannot use more. Below MaxProofs a conditional answer may be short — the cut suppressed
	// alternatives — so it is only reused while the same cuts would recur. That is a
	// completeness bound on ALTERNATIVE proofs, never on whether a proof exists, and the
	// default MaxProofs of 1 does not reach it.
	e.frames = e.frames[:len(e.frames)-1]
	delete(e.onStack, h)
	// A goal is not a dependency on itself: the self-cut is what the cycle-breaker is FOR, and
	// counting it would mark every recursive derivation conditional and never reusable.
	delete(frame.deps, h)

	ent := &memoEntry{
		proofs:    proofs,
		height:    frame.height,
		deps:      sortedKeys(frame.deps),
		truncated: frame.truncated,
	}
	if frame.truncated {
		// An artifact of the budget, so it goes in the budget-keyed cache and never in the one
		// that answers "what is true of this program". Nothing is stored once the STEP budget
		// is gone, because that limit is global and the partial answer describes the whole run
		// rather than this goal.
		if !e.exhausted {
			e.truncCache[truncKey{h, remaining}] = ent
		}
		e.noteChild(ent.height+1, ent.deps, true)
		return proofs
	}
	if len(ent.deps) > 0 {
		// Conditional: valid for this pass only.
		e.passCache[h] = ent
		if pf := e.top(); pf != nil {
			pf.pending = append(pf.pending, frame.pending...)
			pf.pending = append(pf.pending, h)
		}
		e.noteChild(ent.height+1, ent.deps, ent.truncated)
		return proofs
	}
	e.cache[h] = ent

	// COMPLETION. An empty dependency set means every cut beneath this goal was against this
	// goal itself, so the recursive cluster rooted here has been explored to exhaustion. Its
	// answer, and the answers of everything cached conditionally beneath it, are now facts
	// about the program rather than about the search that found them.
	//
	// This is the standard completion step from SLG resolution, and it is what the previous
	// note meant by "real tabling with answer completion". It turns out to be twelve lines
	// here rather than an engine change, because the explainer already maintains the stack
	// that identifies the cluster — the earlier attempts threw the information away by asking
	// only whether an answer was cacheable, instead of recording what it was waiting on.
	for _, g := range frame.pending {
		if pe, ok := e.passCache[g]; ok && !pe.truncated {
			pe.deps = nil
			e.cache[g] = pe
			delete(e.passCache, g)
		}
	}

	e.noteChild(ent.height+1, ent.deps, ent.truncated)
	return proofs
}

// evaluateGoal runs ONE pass of rule matching for a goal. It is called repeatedly by
// explain() while a recursive cluster iterates toward its fixpoint, so it must be free of
// state that outlives a pass — everything it accumulates goes into the caller's frame.
func (e *explainer) evaluateGoal(goal ast.Atom, depth int) []*ProofNode {
	var proofs []*ProofNode
	if e.isEDB(goal.Predicate) && e.store.Contains(goal) {
		proofs = append(proofs, &ProofNode{
			ID:   edbProofID(goal),
			Fact: goal,
			Kind: KindEDB,
		})
	}

	for ruleIdx, rule := range e.program.Rules {
		if len(proofs) >= e.opts.MaxProofs {
			break
		}
		if rule.Head.Predicate != goal.Predicate {
			continue
		}
		// SLASHGUARD: a transform-bearing rule yields a TERMINAL node rather than being skipped.
		//
		// THE DEFECT. Simple mode skipped these entirely, so a goal whose derivation passes
		// through an aggregation had no proof at all — `Explain` returned ErrNoProof for a fact
		// the engine had derived. Measured: `double_decoded(V,N) :- decode_count(V,N), :lt(1,N).`
		// carries no transform itself, but its premise `decode_count` does, so the premise could
		// not be explained and the whole derivation failed.
		//
		// That silently removes an entire class of check from having evidence. Any requirement
		// phrased as a count — ASVS v5.0.0-1.1.1's "decoded ... only once" is the clear case —
		// produces findings that cannot be cited, and the failure looks identical to a goal that
		// is not derivable.
		//
		// WHAT IS AND IS NOT RECONSTRUCTED. The package doc is right that post-hoc grouping is
		// not reliable: which input rows fed a group depends on evaluation, and guessing would
		// produce a confident, wrong list of evidence. So the node names the RULE, the
		// TRANSFORM and the derived fact, and is marked Partial — the aggregation's inputs are
		// declared unreconstructed rather than invented.
		//
		// That is strictly more than ErrNoProof and honest about the gap, which is the same
		// discipline `truncated_at` applies to the depth limit. Full mode, which records the
		// group's input facts during evaluation, remains the way to get them.
		if rule.Transform != nil {
			if !e.store.Contains(goal) {
				continue
			}
			ruleID, ok := e.ruleIDs[ruleIdx]
			if !ok {
				ruleID = ruleContentID(rule)
				e.ruleIDs[ruleIdx] = ruleID
			}
			node := &ProofNode{
				Fact:          goal,
				Kind:          KindDoAggregate,
				Rule:          &e.program.Rules[ruleIdx],
				RuleID:        ruleID,
				TransformText: rule.Transform.String(),
				Partial:       true,
			}
			node.ID = derivedProofID(ruleID, goal, nil)
			proofs = append(proofs, node)
			continue
		}
		rulePremises := rule.Premises
		uf := unionfind.New()
		headUF, err := unionfind.UnifyTermsExtend(rule.Head.Args, baseTermsFrom(goal), uf)
		if err != nil {
			continue
		}
		remaining := e.opts.MaxProofs - len(proofs)
		for _, sol := range e.solveBody(rulePremises, headUF, depth, remaining) {
			if len(proofs) >= e.opts.MaxProofs {
				break
			}
			proof, ok := e.buildProof(&e.program.Rules[ruleIdx], ruleIdx, rule, goal, sol, depth)
			if !ok {
				continue
			}
			proofs = append(proofs, proof)
		}
	}
	return proofs
}

// bodySolution carries a successful body unifier plus the ground premise
// atoms and their sub-proofs.
type bodySolution struct {
	subst        unionfind.UnionFind
	premiseAtoms []ast.Atom
	subProofs    []*ProofNode
	partial      bool
}

func (e *explainer) solveBody(premises []ast.Term, uf unionfind.UnionFind, depth, need int) []bodySolution {
	return e.solveBodyRec(premises, uf, depth, need, nil, nil, false)
}

func (e *explainer) solveBodyRec(premises []ast.Term, uf unionfind.UnionFind, depth, need int, accAtoms []ast.Atom, accProofs []*ProofNode, partial bool) []bodySolution {
	if len(premises) == 0 {
		return []bodySolution{{subst: uf, premiseAtoms: accAtoms, subProofs: accProofs, partial: partial}}
	}
	if need <= 0 {
		return nil
	}
	first, rest := premises[0], premises[1:]
	switch p := first.(type) {
	case ast.Atom:
		return e.solveAtomPremise(p, rest, uf, depth, need, accAtoms, accProofs, partial)
	case ast.Eq:
		ok, err := evalEq(p.Left, p.Right, uf, true)
		if err != nil || !ok {
			return nil
		}
		return e.solveBodyRec(rest, uf, depth, need, accAtoms, accProofs, partial)
	case ast.Ineq:
		ok, err := evalEq(p.Left, p.Right, uf, false)
		if err != nil || !ok {
			return nil
		}
		return e.solveBodyRec(rest, uf, depth, need, accAtoms, accProofs, partial)
	case ast.NegAtom:
		ground, err := functional.EvalAtom(p.Atom, uf)
		if err != nil || !isGround(ground) {
			// Non-ground negation slipped past safety checks; mark partial.
			return e.solveBodyRec(rest, uf, depth, need, accAtoms, accProofs, true)
		}
		if e.store.Contains(ground) {
			// Negated premise fails: the atom IS in the store.
			return nil
		}
		leaf := &ProofNode{
			ID:   absenceProofID(ground),
			Fact: ground,
			Kind: KindAbsence,
		}
		newAtoms := append(append([]ast.Atom(nil), accAtoms...), ground)
		newProofs := append(append([]*ProofNode(nil), accProofs...), leaf)
		return e.solveBodyRec(rest, uf, depth, need, newAtoms, newProofs, partial)
	default:
		// Temporal premises and any other exotic term — mark partial but
		// continue so the user sees an annotated result rather than nothing.
		return e.solveBodyRec(rest, uf, depth, need, accAtoms, accProofs, true)
	}
}

func (e *explainer) solveAtomPremise(pAtom ast.Atom, rest []ast.Term, uf unionfind.UnionFind, depth, need int, accAtoms []ast.Atom, accProofs []*ProofNode, partial bool) []bodySolution {
	pattern, err := functional.EvalAtom(pAtom, uf)
	if err != nil {
		return nil
	}

	// SLASHGUARD: evaluate built-in predicates instead of looking them up in the store.
	//
	// A premise like `:lt(I, J)` or `:ne(K, "process")` parses as an ast.Atom, so before this
	// branch existed it fell through to GetFacts below — which searched the fact store for
	// `:lt` facts, found none, and returned no solutions. The effect was that ANY rule whose
	// body contains a comparison built-in became unexplainable: the engine derived the fact
	// correctly, and simple-mode Explain then reported ErrNoProof for it.
	//
	// That failure was silent and indistinguishable from a genuinely underivable goal, both
	// surfacing as "provenance: no proof found". Measured on our own shipping check, whose
	// rule ends `..., :ne(K, "process")`: every finding it produced was unexplainable in
	// simple mode and explainable in full mode, which is the shape that makes it look like a
	// mode-selection problem rather than a defect.
	//
	// The engine already does exactly this in engine/premise.go:31-43; this mirrors that
	// dispatch. Built-ins contribute no proof node because there is no fact to cite — the
	// premise is decided, not retrieved — so accAtoms and accProofs are threaded through
	// unchanged and the rule's other premises still carry the derivation.
	if pattern.Predicate.IsBuiltin() {
		ok, nsubsts, err := builtin.Decide(pattern, &uf)
		if err != nil || !ok {
			return nil
		}
		var results []bodySolution
		for _, nsubst := range nsubsts {
			if len(results) >= need {
				break
			}
			results = append(results,
				e.solveBodyRec(rest, *nsubst, depth, need-len(results), accAtoms, accProofs, partial)...)
		}
		return results
	}

	// SLASHGUARD: collect the candidate facts and CHOOSE AMONG THEM IN A CANONICAL ORDER.
	//
	// THE DEFECT. Every in-memory fact store iterates a Go map — SimpleInMemoryStore at
	// factstore.go:138, IndexedInMemoryStore at :400 — and Go randomises map iteration order
	// on every run. This loop previously consumed that order directly and stopped at `need`
	// solutions. With the default MaxProofs = 1, "the proof" therefore meant "whichever
	// derivation the map happened to yield first this time".
	//
	// MEASURED: five consecutive runs of the same binary over the same program and the same
	// goal produced five different content-addressed proof identifiers. The hash is computed
	// correctly; the TREE it is computed over was different each time.
	//
	// WHY THAT IS DISQUALIFYING RATHER THAN UNTIDY. A content-addressed proof id is the whole
	// mechanism by which a finding becomes evidence: it is what an audit cites, and what a
	// re-run diffs against to show nothing changed. An identifier that varies run to run can
	// do neither. This is the one property the engine had to have for our use.
	//
	// THE FIX IS HERE, NOT IN THE STORE. Making GetFacts deterministic would impose an
	// ordering cost on every join in the engine, in service of a property only the explainer
	// needs. The explainer visits few facts — the pattern is usually partly bound and the
	// search is capped by MaxProofs — so sorting at the point of CHOICE is both cheaper and
	// more honest: the engine is free to enumerate in any order, and the proof is the
	// canonical member of the set.
	//
	// Sorted by String() rather than Hash(): both are stable, and the string order is the one
	// a human reading two proofs side by side can also reproduce.
	var candidates []ast.Atom
	_ = e.store.GetFacts(pattern, func(fact ast.Atom) error {
		candidates = append(candidates, fact)
		return nil
	})
	sort.Slice(candidates, func(i, j int) bool {
		return candidates[i].String() < candidates[j].String()
	})

	var results []bodySolution
	for _, fact := range candidates {
		if len(results) >= need {
			break
		}
		extended, err := unionfind.UnifyTermsExtend(pattern.Args, fact.Args, uf)
		if err != nil {
			continue
		}
		subProofs := e.explain(fact, depth+1)
		if len(subProofs) == 0 {
			continue
		}
		sub := subProofs[0]
		newAtoms := append(append([]ast.Atom(nil), accAtoms...), fact)
		newProofs := append(append([]*ProofNode(nil), accProofs...), sub)
		newPartial := partial || sub.Partial
		results = append(results,
			e.solveBodyRec(rest, extended, depth, need-len(results), newAtoms, newProofs, newPartial)...)
	}
	return results
}

func (e *explainer) buildProof(ruleRef *ast.Clause, ruleIdx int, rule ast.Clause, goal ast.Atom, sol bodySolution, depth int) (*ProofNode, bool) {
	ruleID, ok := e.ruleIDs[ruleIdx]
	if !ok {
		ruleID = ruleContentID(rule)
		e.ruleIDs[ruleIdx] = ruleID
	}
	bindings := extractBindings(rule, sol.subst)
	node := &ProofNode{
		Fact:     goal,
		Kind:     KindDerived,
		Rule:     ruleRef,
		RuleID:   ruleID,
		Bindings: bindings,
		Premises: sol.subProofs,
		Partial:  sol.partial,
	}
	node.ID = derivedProofID(ruleID, goal, sol.subProofs)
	return node, true
}

func (e *explainer) isEDB(p ast.PredicateSym) bool {
	if e.program == nil {
		return false
	}
	_, ok := e.program.EdbPredicates[p]
	return ok
}

// containsTruncated reports whether any node in these proof trees was cut off by the depth
// limit. Such a result describes the budget rather than the program, so it must not be
// memoised against a goal that may be reached at a shallower depth later.
func containsTruncated(proofs []*ProofNode) bool {
	seen := map[string]bool{}
	var walk func(n *ProofNode) bool
	walk = func(n *ProofNode) bool {
		if n == nil || seen[n.ID] {
			return false
		}
		seen[n.ID] = true
		if n.Kind == KindTruncated {
			return true
		}
		for _, p := range n.Premises {
			if walk(p) {
				return true
			}
		}
		return false
	}
	for _, p := range proofs {
		if walk(p) {
			return true
		}
	}
	return false
}

// --- helpers ---

func isGround(a ast.Atom) bool {
	for _, arg := range a.Args {
		if _, ok := arg.(ast.Constant); !ok {
			return false
		}
	}
	return true
}

func baseTermsFrom(a ast.Atom) []ast.BaseTerm {
	out := make([]ast.BaseTerm, len(a.Args))
	copy(out, a.Args)
	return out
}

// extractBindings returns the rule's variables bound to concrete constants
// under the final substitution. Variables that remain unbound are omitted.
func extractBindings(rule ast.Clause, uf unionfind.UnionFind) []Binding {
	vars := collectVars(rule)
	out := make([]Binding, 0, len(vars))
	for _, v := range vars {
		bound := uf.Get(v)
		c, ok := bound.(ast.Constant)
		if !ok {
			continue
		}
		out = append(out, Binding{Var: v, Value: c})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Var.Symbol < out[j].Var.Symbol })
	return out
}

func collectVars(rule ast.Clause) []ast.Variable {
	seen := make(map[string]ast.Variable)
	addFromAtom := func(a ast.Atom) {
		for _, arg := range a.Args {
			if v, ok := arg.(ast.Variable); ok && v.Symbol != "_" {
				seen[v.Symbol] = v
			}
		}
	}
	addFromAtom(rule.Head)
	for _, p := range rule.Premises {
		if a, ok := p.(ast.Atom); ok {
			addFromAtom(a)
		}
	}
	out := make([]ast.Variable, 0, len(seen))
	for _, v := range seen {
		out = append(out, v)
	}
	return out
}

func evalEq(l, r ast.BaseTerm, uf unionfind.UnionFind, wantEqual bool) (bool, error) {
	lv, err := functional.EvalExpr(l, uf)
	if err != nil {
		return false, err
	}
	rv, err := functional.EvalExpr(r, uf)
	if err != nil {
		return false, err
	}
	eq := lv.Equals(rv)
	if wantEqual {
		return eq, nil
	}
	return !eq, nil
}

// --- content-addressed IDs (128 bits, hex-encoded) ---

const idHexLen = 32 // 128 bits

func contentHashHex(parts ...string) string {
	h := sha256.New()
	for _, p := range parts {
		fmt.Fprintf(h, "%d:%s\n", len(p), p)
	}
	sum := h.Sum(nil)
	return hex.EncodeToString(sum[:16])
}

func edbProofID(a ast.Atom) string {
	return "/proof/" + contentHashHex("edb", a.String())
}

func absenceProofID(a ast.Atom) string {
	return "/proof/" + contentHashHex("absence", a.String())
}

func derivedProofID(ruleID string, goal ast.Atom, sub []*ProofNode) string {
	ids := make([]string, len(sub))
	for i, s := range sub {
		ids[i] = s.ID
	}
	parts := append([]string{"derived", ruleID, goal.String()}, ids...)
	return "/proof/" + contentHashHex(parts...)
}

func ruleContentID(r ast.Clause) string {
	return "/rule/" + contentHashHex("rule", r.String())
}

func partialID(a ast.Atom) string {
	return "/proof/partial/" + contentHashHex("partial", a.String())
}
