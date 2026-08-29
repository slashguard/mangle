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

// SLASHGUARD: regression tests for built-in predicates in rule bodies.
//
// THE DEFECT THESE PIN. A premise like `:lt(I, J)` or `:ne(K, "x")` parses as an ast.Atom,
// so simple-mode Explain sent it to solveAtomPremise, which searched the FACT STORE for
// `:lt` facts. There are none. The premise therefore yielded no solutions and the whole
// derivation reported ErrNoProof — for a fact the engine had derived correctly.
//
// WHY IT MATTERED MORE THAN IT LOOKED. The failure was silent and shaped exactly like a
// genuinely underivable goal: both surface as "provenance: no proof found". Any rule using a
// comparison was unexplainable, which is most security rules — thresholds, orderings,
// exclusions — and the workaround (full mode) costs 2.2x wall time and buffers every
// derivation event in memory, so the defect read as a mode-selection trade-off rather than
// as a bug.
package provenance

import (
	"strings"
	"testing"

	"codeberg.org/TauCeti/mangle-go/analysis"
	"codeberg.org/TauCeti/mangle-go/engine"
	"codeberg.org/TauCeti/mangle-go/factstore"
	"codeberg.org/TauCeti/mangle-go/parse"
)

// A rule body carrying a comparison built-in must still be explainable. Before the fix each
// of these derived correctly and then reported ErrNoProof.
func TestBuiltinPremiseIsExplained(t *testing.T) {
	const program = `
edge("a", 1).
edge("b", 9).
plain(X)  :- edge(X, _).
withlt(X) :- edge(X, N), :lt(N, 5).
withle(X) :- edge(X, N), :le(N, 1).
withgt(X) :- edge(X, N), :gt(N, 5).
withne(X) :- edge(X, N), :ne(N, 99).
`
	programInfo, store := buildAndEval(t, program)

	for _, tt := range []struct{ goal, why string }{
		{`plain("a")`, "control: no built-in, must have always worked"},
		{`withlt("a")`, ":lt in the body"},
		{`withle("a")`, ":le in the body"},
		{`withgt("b")`, ":gt in the body"},
		{`withne("a")`, ":ne in the body — the SlashGuard fork's addition"},
	} {
		goal := mustAtom(t, tt.goal)
		if !store.Contains(goal) {
			t.Fatalf("%s: fixture wrong — the engine did not derive %s", tt.why, tt.goal)
		}
		proofs, err := Explain(programInfo, &store, goal, Options{})
		if err != nil {
			t.Errorf("%s: Explain(%s) = %v, want a proof. The engine derived this fact; the "+
				"explainer must be able to say why.", tt.why, tt.goal, err)
			continue
		}
		if len(proofs) == 0 || proofs[0].Kind != KindDerived {
			t.Errorf("%s: Explain(%s) returned no derived proof", tt.why, tt.goal)
		}
	}
}

// A built-in contributes no premise NODE, because there is no fact to cite — the premise is
// decided, not retrieved. The rule's other premises must still appear, so the proof names
// the evidence it actually rests on.
func TestBuiltinPremiseContributesNoProofNode(t *testing.T) {
	const program = `
edge("a", 1).
withlt(X) :- edge(X, N), :lt(N, 5).
`
	programInfo, store := buildAndEval(t, program)
	proofs, err := Explain(programInfo, &store, mustAtom(t, `withlt("a")`), Options{})
	if err != nil {
		t.Fatalf("Explain: %v", err)
	}
	if got, want := len(proofs[0].Premises), 1; got != want {
		t.Errorf("premises = %d, want %d (the edge fact only; :lt cites nothing)", got, want)
	}
	if got := proofs[0].Premises[0].Fact.Predicate.Symbol; got != "edge" {
		t.Errorf("premise predicate = %q, want %q", got, "edge")
	}
}

// A built-in that is FALSE must yield no proof rather than a proof that ignores it. Without
// this, the fix could have been written as "skip built-in premises", which would explain
// facts that were never derived.
func TestFalseBuiltinPremiseYieldsNoProof(t *testing.T) {
	const program = `
edge("a", 1).
withlt(X) :- edge(X, N), :lt(N, 5).
`
	programInfo, store := buildAndEval(t, program)
	// `withlt("zzz")` is not derivable: no edge for it. The built-in must not rescue it.
	if _, err := Explain(programInfo, &store, mustAtom(t, `withlt("zzz")`), Options{}); err == nil {
		t.Error("Explain returned a proof for an underivable goal — built-in premises are " +
			"being skipped rather than decided")
	}
}

// Simple and full mode must agree on the proof identifier for the same derivation. They are
// content hashes over the same tree, so a divergence means one mode is reconstructing a
// different derivation from the other.
func TestSimpleAndFullModeAgreeOnBuiltinRules(t *testing.T) {
	const program = `
edge("a", 1).
withne(X) :- edge(X, N), :ne(N, 99).
`
	unit, err := parse.Unit(strings.NewReader(program))
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	programInfo, err := analysis.AnalyzeOneUnit(unit, nil)
	if err != nil {
		t.Fatalf("analyze: %v", err)
	}
	store := factstore.NewSimpleInMemoryStore()
	rec := NewMemoryRecorder()
	if err := engine.EvalProgram(programInfo, &store, engine.WithDerivationRecorder(rec)); err != nil {
		t.Fatalf("eval: %v", err)
	}
	goal := mustAtom(t, `withne("a")`)

	simple, err := Explain(programInfo, &store, goal, Options{})
	if err != nil {
		t.Fatalf("simple mode: %v", err)
	}
	full, err := BuildFromRecording(rec, &store, goal, Options{})
	if err != nil {
		t.Fatalf("full mode: %v", err)
	}
	if simple[0].ID != full[0].ID {
		t.Errorf("proof id differs between modes:\n  simple %s\n  full   %s",
			simple[0].ID, full[0].ID)
	}
}
