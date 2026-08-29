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

// SLASHGUARD: a truncated proof must not present as an axiom.
//
// THE DEFECT. The depth-limit node was built as a struct literal with no Kind, and Kind's zero
// value is KindEDB — documented as "a leaf proof: the fact is stored, not derived". So a
// DERIVED fact the search gave up on was emitted as `edb_leaf` and printed as `[EDB]`.
//
// A consumer joining on edb_leaf to enumerate the ground facts a finding rests on would have
// accepted an unexplained derived fact as one of them: no error, no missing row, and the
// evidence artifact silently claims an axiom that is not one. `truncated_at` says what
// actually happened.
package provenance

import (
	"strings"
	"testing"

	"codeberg.org/TauCeti/mangle-go/ast"
	"codeberg.org/TauCeti/mangle-go/factstore"
)

// A chain long enough to exceed a deliberately small MaxDepth.
const chainProgram = `
edge(/n0, /n1).
edge(/n1, /n2).
edge(/n2, /n3).
edge(/n3, /n4).
edge(/n4, /n5).
path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
`

func TestTruncatedNodeIsNotAnEDBLeaf(t *testing.T) {
	programInfo, store := buildAndEval(t, chainProgram)
	proofs, err := Explain(programInfo, &store, mustAtom(t, `path(/n0, /n5)`), Options{MaxDepth: 1})
	if err != nil {
		t.Fatalf("Explain: %v", err)
	}

	var sawTruncated bool
	var walk func(n *ProofNode)
	walk = func(n *ProofNode) {
		if n.Kind == KindTruncated {
			sawTruncated = true
			if n.Fact.Predicate.Symbol == "path" {
				// The whole point: a DERIVED fact was being labelled a stored one.
				if n.Kind == KindEDB {
					t.Errorf("truncated derived fact %s has Kind KindEDB", n.Fact)
				}
			}
		}
		for _, p := range n.Premises {
			walk(p)
		}
	}
	walk(proofs[0])
	if !sawTruncated {
		t.Fatal("MaxDepth 1 over a 5-hop chain produced no truncated node; the fixture no longer " +
			"exercises the truncation path")
	}
}

// The emitted fact base must distinguish the two. This is the surface a consumer actually
// joins on, so it is the one that matters.
func TestTruncatedNodeEmitsItsOwnRelation(t *testing.T) {
	programInfo, store := buildAndEval(t, chainProgram)
	proofs, err := Explain(programInfo, &store, mustAtom(t, `path(/n0, /n5)`), Options{MaxDepth: 1})
	if err != nil {
		t.Fatalf("Explain: %v", err)
	}
	out := factstore.NewSimpleInMemoryStore()
	if err := EmitFacts(proofs, &out); err != nil {
		t.Fatalf("EmitFacts: %v", err)
	}

	var truncated int
	var derivedAsAxiom []string
	for _, p := range out.ListPredicates() {
		out.GetFacts(ast.NewQuery(p), func(a ast.Atom) error {
			switch a.Predicate.Symbol {
			case "truncated_at":
				truncated++
			case "edb_leaf":
				// `path` is derived by a rule. If it appears as an axiom, the truncation
				// node is still being mislabelled.
				if strings.Contains(a.String(), "/path") {
					derivedAsAxiom = append(derivedAsAxiom, a.String())
				}
			}
			return nil
		})
	}

	if truncated == 0 {
		t.Error("no truncated_at fact emitted — the truncation is invisible to a consumer")
	}
	for _, line := range derivedAsAxiom {
		t.Errorf("a derived `path` fact was emitted as an axiom: %s", line)
	}
}
