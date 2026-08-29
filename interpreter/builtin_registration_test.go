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

// SLASHGUARD: every built-in must be reachable through Interpreter.Load, which is what the
// product actually uses.
//
// WHY THIS FILE EXISTS, AND IT IS A TEST-HARNESS DEFECT RATHER THAN AN ENGINE ONE.
// Adding :string:matches took three registrations — the symbol, the mode in
// builtin.Predicates, and the evaluator — and the unit tests in engine/ and functional/ all
// passed. It then failed the first time it was pointed at the shipped driver:
//
//	load probe.mg: type mismatch: cannot find assignment that works for premise
//	               :string:matches(V,"^TLSv1[.][23]$")
//
// A FOURTH table, symbols.BuiltinRelations, carries each built-in predicate's relation type,
// and analysis.inferRelTypesFromPremise consults it. engine's analyzeAndEvalProgram helper
// does not reach that path, so a builtin can be complete enough to pass every unit test and
// still be unloadable by the binary the gates run.
//
// The error names neither the missing table nor the predicate's intended type, so the next
// person to add a built-in would have paid the same hour. This test is the cheaper answer:
// it exercises each one through Load, at the level `driver` and `sgates` use.
package interpreter

import (
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"codeberg.org/TauCeti/mangle-go/ast"
)

// Each case is a whole program that must LOAD and answer. A built-in missing any of its four
// registrations fails here even when its evaluator is correct.
func TestBuiltinsLoadThroughTheInterpreter(t *testing.T) {
	for _, tt := range []struct {
		name    string
		program string
		query   string
		want    string
	}{
		{
			name: "list_member_with_a_bound_first_argument",
			program: `
approved(["aes-gcm", "chacha20-poly1305"]).
cipher_at("legacy.go", "aes-ecb").
cipher_at("crypto.go", "aes-gcm").
bad_cipher(F) :- cipher_at(F, A), approved(L), !:list:member(A, L).
`,
			query: `bad_cipher(F)`,
			want:  "legacy.go",
		},
		{
			name: "string_matches",
			program: `
tls_at("lb.conf", "TLSv1.3").
tls_at("old.conf", "SSLv3").
modern(F) :- tls_at(F, V), :string:matches(V, "^TLSv1[.][23]$").
`,
			query: `modern(F)`,
			want:  "lb.conf",
		},
		{
			name: "string_matches_with_a_pattern_from_data",
			program: `
declared_pattern("^TLSv1[.][23]$").
tls_at("lb.conf", "TLSv1.3").
tls_at("old.conf", "SSLv3").
modern(F) :- tls_at(F, V), declared_pattern(P), :string:matches(V, P).
`,
			query: `modern(F)`,
			want:  "lb.conf",
		},
		{
			name: "string_to_number_inside_a_comparison",
			program: `
declared_seconds("30").
issued_seconds("totp.go", 45).
issued_seconds("reset.go", 15).
too_long(F) :- issued_seconds(F, N), declared_seconds(S), :lt(fn:string:to_number(S), N).
`,
			query: `too_long(F)`,
			want:  "totp.go",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "probe.mg")
			if err := os.WriteFile(path, []byte(tt.program), 0o600); err != nil {
				t.Fatalf("writing probe: %v", err)
			}
			ip := New(io.Discard, "", nil)
			if err := ip.Load(path); err != nil {
				t.Fatalf("Load: %v — the built-in is registered in some tables and not all of "+
					"them; symbols.BuiltinRelations is the one unit tests do not reach", err)
			}
			atom, err := ip.ParseQuery(tt.query)
			if err != nil {
				t.Fatalf("ParseQuery(%q): %v", tt.query, err)
			}
			results, err := ip.Query(atom)
			if err != nil {
				t.Fatalf("Query(%q): %v", tt.query, err)
			}
			if len(results) != 1 {
				t.Fatalf("Query(%q) returned %d rows, want exactly 1: %v", tt.query, len(results), results)
			}
			got := results[0].(ast.Atom).Args[0].String()
			if !strings.Contains(got, tt.want) {
				t.Errorf("Query(%q) = %s, want %s", tt.query, got, tt.want)
			}
		})
	}
}
