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

// SLASHGUARD: a derivation that passes through an aggregation must still be explainable.
//
// THE DEFECT. Simple mode skipped every rule carrying a transform, so a goal whose derivation
// passed through one had no proof at all — ErrNoProof for a fact the engine had derived. The
// goal itself did not need to carry the transform: a premise carrying one was enough to fail
// the whole derivation.
//
// WHY IT MATTERED. It silently removed an entire class of requirement from having evidence.
// Anything phrased as a count — ASVS v5.0.0-1.1.1's "decoded or unescaped into a canonical
// form only once" is the clear case — produced findings that could not be cited, and the
// failure was indistinguishable from a goal that is not derivable.
package provenance

import (
	"strings"
	"testing"
)

const countingProgram = `
decode("h", "v", 1).
decode("h", "v", 4).
decode("i", "w", 2).
decode_count(V, N) :- decode(_, V, _) |> do fn:group_by(V), let N = fn:count().
double_decoded(V, N) :- decode_count(V, N), :lt(1, N).
`

// The goal here carries NO transform; its premise does. That is the shape that failed.
func TestGoalWithAggregatedPremiseIsExplained(t *testing.T) {
	programInfo, store := buildAndEval(t, countingProgram)
	goal := mustAtom(t, `double_decoded("v", 2)`)
	if !store.Contains(goal) {
		t.Fatal("fixture wrong — the engine did not derive the goal")
	}
	proofs, err := Explain(programInfo, &store, goal, Options{})
	if err != nil {
		t.Fatalf("Explain: %v — a derivation passing through an aggregation has no evidence path", err)
	}
	if len(proofs[0].Premises) == 0 {
		t.Fatal("no premises; the aggregated premise was dropped rather than explained")
	}
}

// The aggregate node must name the transform, so a reader can see WHAT produced the number.
func TestAggregateNodeNamesItsTransform(t *testing.T) {
	programInfo, store := buildAndEval(t, countingProgram)
	proofs, err := Explain(programInfo, &store, mustAtom(t, `decode_count("v", 2)`), Options{})
	if err != nil {
		t.Fatalf("Explain: %v", err)
	}
	n := proofs[0]
	if n.Kind != KindDoAggregate {
		t.Errorf("kind = %v, want KindDoAggregate", n.Kind)
	}
	if !strings.Contains(n.TransformText, "group_by") {
		t.Errorf("transform text %q does not name the transform", n.TransformText)
	}
}

// AND IT MUST BE MARKED PARTIAL. Which rows fed a group depends on evaluation order, so
// reconstructing them post-hoc would produce a confident, wrong list of evidence. Declaring
// the gap is the honest answer; full mode records the inputs during evaluation and is how you
// get them.
func TestAggregateNodeIsPartialAndInventsNoInputs(t *testing.T) {
	programInfo, store := buildAndEval(t, countingProgram)
	proofs, err := Explain(programInfo, &store, mustAtom(t, `decode_count("v", 2)`), Options{})
	if err != nil {
		t.Fatalf("Explain: %v", err)
	}
	if !proofs[0].Partial {
		t.Error("the aggregate node is not marked Partial — it claims a complete derivation " +
			"while its inputs were never reconstructed")
	}
	if len(proofs[0].Premises) != 0 {
		t.Errorf("the aggregate node carries %d premises; simple mode cannot know which rows fed "+
			"the group, so any it lists were invented", len(proofs[0].Premises))
	}
}

// A goal that is NOT in the store must still fail, even though its rule carries a transform.
// Without this the fix could have degenerated into "assume any transform rule proves anything".
func TestUnderivedAggregateGoalStillHasNoProof(t *testing.T) {
	programInfo, store := buildAndEval(t, countingProgram)
	if _, err := Explain(programInfo, &store, mustAtom(t, `decode_count("zzz", 9)`), Options{}); err == nil {
		t.Error("Explain returned a proof for a fact that was never derived")
	}
}
