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

// SLASHGUARD: the proof identifier must not depend on map iteration order.
//
// THE DEFECT. Every in-memory fact store iterates a Go map, and Go randomises that order per
// run. The explainer consumed the order directly and stopped at MaxProofs solutions, so with
// the default MaxProofs = 1 "the proof" meant "whichever derivation the map yielded first".
// Five consecutive runs of the same binary over the same program and goal produced five
// different content-addressed identifiers.
//
// WHY IT IS DISQUALIFYING RATHER THAN UNTIDY. The identifier is the mechanism by which a
// finding becomes evidence — it is what an audit cites and what a re-run diffs to show nothing
// changed. One that varies run to run can do neither.
//
// WHAT THESE TESTS CANNOT DO. A single process cannot re-randomise Go's map seed, so they
// cannot reproduce cross-run variation directly. They assert the property that makes it
// impossible instead: the chosen derivation is the canonical member of the candidate set, so
// the same set always yields the same proof regardless of the order it was enumerated in.
package provenance

import (
	"testing"
)

// A goal with SEVERAL derivations must always yield the same one. Without a canonical choice
// this is exactly where the drift entered: many candidate facts, one picked by map order.
func TestProofChoiceIsStableAcrossRepeatedExplains(t *testing.T) {
	// `reach` has two derivations for reach(/a,/c): via /b1 and via /b2. Which one is
	// returned must not vary.
	const program = `
edge(/a, /b1).
edge(/a, /b2).
edge(/b1, /c).
edge(/b2, /c).
reach(X, Y) :- edge(X, Y).
reach(X, Z) :- reach(X, Y), edge(Y, Z).
`
	programInfo, store := buildAndEval(t, program)
	goal := mustAtom(t, `reach(/a, /c)`)

	first := ""
	for i := 0; i < 50; i++ {
		// A fresh explainer each time: the memo cache is per-Explain, so this exercises the
		// candidate ordering rather than reading a cached answer.
		proofs, err := Explain(programInfo, &store, goal, Options{})
		if err != nil {
			t.Fatalf("iteration %d: %v", i, err)
		}
		if first == "" {
			first = proofs[0].ID
			continue
		}
		if proofs[0].ID != first {
			t.Fatalf("iteration %d returned proof %s, first returned %s — the derivation chosen "+
				"depends on fact enumeration order, so the identifier cannot be cited as evidence",
				i, proofs[0].ID, first)
		}
	}
}

// The canonical choice must be the least candidate, not merely a repeatable one. A choice that
// is stable within a process but derived from, say, insertion order would still drift between
// a fresh run and a re-run over a store built in a different sequence.
func TestChosenPremiseIsTheLeastCandidate(t *testing.T) {
	const program = `
edge(/a, /b1).
edge(/a, /b2).
edge(/b1, /c).
edge(/b2, /c).
reach(X, Y) :- edge(X, Y).
reach(X, Z) :- reach(X, Y), edge(Y, Z).
`
	programInfo, store := buildAndEval(t, program)
	proofs, err := Explain(programInfo, &store, mustAtom(t, `reach(/a, /c)`), Options{})
	if err != nil {
		t.Fatalf("Explain: %v", err)
	}
	// The recursive rule's first premise is reach(/a, Y). Candidates sort by String(), so
	// reach(/a,/b1) precedes reach(/a,/b2) and the proof must go through /b1.
	if len(proofs[0].Premises) == 0 {
		t.Fatal("no premises on a derived proof")
	}
	got := proofs[0].Premises[0].Fact.String()
	if want := "reach(/a,/b1)"; got != want {
		t.Errorf("first premise = %s, want %s — the candidate ordering is not canonical", got, want)
	}
}

// Determinism must not have been bought by returning fewer proofs. MaxProofs > 1 still has to
// enumerate alternatives.
func TestCanonicalOrderDoesNotSuppressAlternativeProofs(t *testing.T) {
	const program = `
edge(/a, /b1).
edge(/a, /b2).
edge(/b1, /c).
edge(/b2, /c).
reach(X, Y) :- edge(X, Y).
reach(X, Z) :- reach(X, Y), edge(Y, Z).
`
	programInfo, store := buildAndEval(t, program)
	proofs, err := Explain(programInfo, &store, mustAtom(t, `reach(/a, /c)`), Options{MaxProofs: 5})
	if err != nil {
		t.Fatalf("Explain: %v", err)
	}
	if len(proofs) < 2 {
		t.Errorf("MaxProofs=5 returned %d proof(s); sorting the candidates must not collapse "+
			"the alternatives", len(proofs))
	}
}
