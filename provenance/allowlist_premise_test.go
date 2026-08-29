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

// SLASHGUARD: the three builtins added for the ASVS programme must be EXPLAINABLE.
//
// Fork change 3 routes any premise whose predicate IsBuiltin() through builtin.Decide rather
// than searching the fact store, so these should be covered by that mechanism without further
// work. "Should be" is the reason this file exists: a finding that cannot be explained is not
// evidence, and DR-0181 makes the proof part of the finding rather than an extra a caller may
// request. Each new builtin therefore gets its explainability pinned at the point it is added,
// not discovered to be missing by the first check that needs it.
package provenance

import (
	"testing"
)

func TestAllowlistBuiltinPremisesAreExplained(t *testing.T) {
	const program = `
approved(["aes-gcm", "chacha20-poly1305"]).
cipher_at("crypto.go", "aes-gcm").
tls_at("lb.conf", "TLSv1.3").
declared_seconds("30").
issued_seconds("crypto.go", 45).

ok_cipher(F)  :- cipher_at(F, Alg), approved(L), :list:member(Alg, L).
modern_tls(F) :- tls_at(F, V), :string:matches(V, "^TLSv1[.][23]$").
too_long(F)   :- issued_seconds(F, N), declared_seconds(S), :lt(fn:string:to_number(S), N).
`
	programInfo, store := buildAndEval(t, program)

	for _, tt := range []struct{ goal, why string }{
		{`ok_cipher("crypto.go")`, ":list:member with a bound first argument"},
		{`modern_tls("lb.conf")`, ":string:matches in the body"},
		{`too_long("crypto.go")`, "fn:string:to_number inside a :lt premise"},
	} {
		goal := mustAtom(t, tt.goal)
		if !store.Contains(goal) {
			t.Fatalf("%s: fixture wrong — the engine did not derive %s", tt.why, tt.goal)
		}
		proofs, err := Explain(programInfo, &store, goal, Options{})
		if err != nil {
			t.Errorf("%s: Explain(%s) = %v, want a proof. A finding the explainer cannot "+
				"follow is an assertion, not evidence.", tt.why, tt.goal, err)
			continue
		}
		if len(proofs) == 0 || proofs[0].Kind != KindDerived {
			t.Errorf("%s: Explain(%s) returned no derived proof", tt.why, tt.goal)
		}
	}
}
