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

// SLASHGUARD: a fact the engine derived must never be reported unprovable.
//
// THE DEFECT. The proof cache was keyed by goal hash alone, which asserts that a goal's proofs
// depend only on the goal. They also depend on the remaining depth budget and on which goals
// were already in progress, so two context-dependent non-answers got cached as facts about the
// program: the cycle-breaker's nil, and a subtree the depth limit cut off. The consequence is
// the worst one available to an evidence system — `Explain` returning ErrNoProof for a fact the
// engine had just derived and stored.
//
// MEASURED. On a 16-node cyclic graph the unfixed explainer reports 188 of 241 derived facts as
// unprovable; at 20 nodes it is 332 of 363. Zero after the fix.
//
// A NOTE ON HOW THIS TEST WAS ARRIVED AT, because the first version of it was wrong and the
// mistake is instructive. It originally tested MONOTONICITY — that a goal provable at one
// MaxDepth stays provable at a larger one — and reported 37,255 violations. That number was an
// artifact: at a tight MaxDepth the explainer returns a derivation whose premises are truncated
// nodes, the test counted that partial result as "proved", and nearly every violation was
// "partial proof at depth 1 versus ErrNoProof at depth N". Counting a partial proof as a proof
// is the very conflation the truncation work exists to remove. With partial results correctly
// treated as undecided, the monotonicity sweep finds NOTHING even at the size that produced the
// 37,255 — it was decorative.
//
// Soundness is the property that actually matters and it is far cheaper to check: the engine
// already computed the answer, so there is a ground truth to compare against rather than a
// relationship between two runs.
package provenance

import (
	"errors"
	"fmt"
	"strings"
	"testing"
	"time"

	"codeberg.org/TauCeti/mangle-go/ast"
)

// chainWithBackEdges is a chain long enough to exercise depth, with back edges dense enough
// that the search meets an on-stack goal from many contexts. A pure chain cannot reproduce the
// defect — no goal is ever on the stack twice, so the cycle-breaker never fires.
func chainWithBackEdges(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, "edge(/n%d, /n%d).\n", i, i+1)
	}
	for i := 5; i < n; i += 3 {
		fmt.Fprintf(&b, "edge(/n%d, /n%d).\n", i, i-4)
	}
	b.WriteString("path(X, Y) :- edge(X, Y).\n")
	b.WriteString("path(X, Z) :- path(X, Y), edge(Y, Z).\n")
	return b.String()
}

func derivedFacts(t *testing.T, store interface {
	GetFacts(ast.Atom, func(ast.Atom) error) error
}, pred string, arity int) []ast.Atom {
	t.Helper()
	var out []ast.Atom
	if err := store.GetFacts(ast.NewQuery(ast.PredicateSym{Symbol: pred, Arity: arity}), func(a ast.Atom) error {
		out = append(out, a)
		return nil
	}); err != nil {
		t.Fatalf("GetFacts: %v", err)
	}
	return out
}

// TestDerivedFactsAreExplainable is the property, and the regression guard for the whole
// cache-keying change.
//
// SIZED TO RUN UNDER -race ON EVERY COMMIT, and checked for teeth: at this size the unfixed
// explainer reports 188 of 241 derived facts unprovable. The fixture could only be raised this
// far once tabling landed — before it, 16 nodes did not finish. A regression test
// that cannot catch the bug it was written for is decorative, and this file's own history is
// the argument for measuring that rather than assuming it.
func TestDerivedFactsAreExplainable(t *testing.T) {
	const nodes = 16
	programInfo, store := buildAndEval(t, chainWithBackEdges(nodes))
	facts := derivedFacts(t, &store, "path", 2)
	if len(facts) < 200 {
		t.Fatalf("fixture produced only %d derived facts — too few to prove anything", len(facts))
	}

	var unprovable, exhausted int
	for _, f := range facts {
		_, err := Explain(programInfo, &store, f, Options{MaxDepth: nodes * 4})
		switch {
		case err == nil:
		case errors.Is(err, ErrSearchExhausted):
			// Undecided, not a refutation. Permitted, and counted so a fix that turns every
			// answer into "I gave up" cannot pass this test quietly.
			exhausted++
		default:
			if unprovable < 5 {
				t.Errorf("the engine derived %v but the explainer reports %v", f, err)
			}
			unprovable++
		}
	}
	if unprovable > 0 {
		t.Errorf("%d of %d derived facts reported UNPROVABLE (188 before the cache-keying fix)",
			unprovable, len(facts))
	}
	if exhausted*2 > len(facts) {
		t.Errorf("%d of %d derived facts came back undecided — the budget is doing the work "+
			"the cache should be doing", exhausted, len(facts))
	}
}

// TestKnownRegressionGoal pins the single goal named throughout the defect notes, so a failure
// points at one goal rather than at a sweep.
func TestKnownRegressionGoal(t *testing.T) {
	programInfo, store := buildAndEval(t, chainWithBackEdges(20))
	goal := mustAtom(t, `path(/n17, /n12)`)

	for _, d := range []int{1, 2, 5, 53, 54, 60, 200} {
		proofs, err := Explain(programInfo, &store, goal, Options{MaxDepth: d, MaxSteps: 400_000})
		if errors.Is(err, ErrNoProof) {
			t.Errorf("path(/n17, /n12) at MaxDepth=%d: refuted a derivable goal", d)
		}
		if err == nil && len(proofs) == 0 {
			t.Errorf("path(/n17, /n12) at MaxDepth=%d: no error and no proofs", d)
		}
	}
}

// TestNegativeCachingStillWorks guards the performance half.
//
// An earlier attempt at this defect was abandoned for being too slow: refusing to cache empty
// results made an underivable goal re-explore its failing subtree exponentially. The keying fix
// keeps caching every answer that is a fact about the program, so an underivable goal is still
// refuted on the first miss. If someone removes the completion step in explain(), or makes
// reusable() reject every conditional answer, this is what catches it.
func TestNegativeCachingStillWorks(t *testing.T) {
	programInfo, store := buildAndEval(t, chainWithBackEdges(80))
	goal := mustAtom(t, `path(/n79, /zzz)`)

	start := time.Now()
	_, err := Explain(programInfo, &store, goal, Options{MaxDepth: 180})
	elapsed := time.Since(start)

	if !errors.Is(err, ErrNoProof) {
		t.Fatalf("an underivable goal must be REFUTED, not abandoned: got %v", err)
	}
	if elapsed > 5*time.Second {
		t.Errorf("refuting an underivable goal took %v — negative caching has regressed to the "+
			"exponential re-exploration the earlier fix died on", elapsed)
	}
}

// TestBudgetExhaustionIsUndecidedNotRefuted pins the guarantee that survives whatever the
// explainer's capability happens to be: NEVER A REFUTATION IT DID NOT EARN.
//
// It used to pin a capability LIMIT — a dense recursive cluster the explainer could not decide
// at all. Tabling (DR-0177) removed that limit: the same 120-node goal is now correctly refuted
// in about eleven seconds instead of consuming 20,000,000 expansions without completing. So the
// test now uses a deliberately small MaxSteps to force the budget path, because the property is
// about what the explainer says when it stops early, not about which goals it can reach.
func TestBudgetExhaustionIsUndecidedNotRefuted(t *testing.T) {
	programInfo, store := buildAndEval(t, chainWithBackEdges(120))
	goal := mustAtom(t, `path(/n119, /zzz)`)

	_, err := Explain(programInfo, &store, goal, Options{MaxDepth: 220, MaxSteps: 200_000})
	if errors.Is(err, ErrNoProof) {
		t.Fatalf("reported a refutation it did not earn — the search was cut short, so the " +
			"only honest answer is ErrSearchExhausted")
	}
	if !errors.Is(err, ErrSearchExhausted) {
		t.Fatalf("expected ErrSearchExhausted, got %v", err)
	}
}
