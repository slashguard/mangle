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

// SLASHGUARD: end-to-end tests for the two allowlist-shaped builtins.
//
// BOTH TESTS RUN THROUGH ANALYSIS, not through builtin.Decide directly, and that is the point
// for :list:member: the evaluator always handled a bound first argument, and analysis refused
// the goal before the evaluator ever saw it. A unit test against Decide would have passed
// against the unfixed engine and proved nothing.
package engine

import (
	"strings"
	"testing"

	"codeberg.org/TauCeti/mangle-go/ast"
	"codeberg.org/TauCeti/mangle-go/factstore"
)

// THE SHAPE UNDER TEST is the natural form of an allowlist rule: a value bound by an earlier
// premise, tested for membership of a declared set. Before the mode fix this failed analysis
// with "expected Alg (arg 0) to be a free variable".
func TestListMemberAcceptsABoundFirstArgument(t *testing.T) {
	store := factstore.NewSimpleInMemoryStore()
	program := []ast.Clause{
		clause(`approved(["aes-gcm", "chacha20-poly1305"]).`),
		clause(`cipher_at("crypto.go", "aes-gcm").`),
		clause(`cipher_at("legacy.go", "aes-ecb").`),
		// Alg is bound by cipher_at before :list:member sees it.
		clause(`ok_cipher(F, Alg) :- cipher_at(F, Alg), approved(L), :list:member(Alg, L).`),
		clause(`bad_cipher(F, Alg) :- cipher_at(F, Alg), approved(L), !:list:member(Alg, L).`),
	}
	if err := analyzeAndEvalProgram(t, program, store); err != nil {
		t.Fatalf("program evaluation failed: %v", err)
	}
	for _, want := range []ast.Atom{
		ast.NewAtom("ok_cipher", ast.String("crypto.go"), ast.String("aes-gcm")),
		ast.NewAtom("bad_cipher", ast.String("legacy.go"), ast.String("aes-ecb")),
	} {
		if !store.Contains(want) {
			t.Errorf("expected %v in store %v", want, store)
		}
	}
	// The membership test must not also ADMIT the unapproved one, or the rule is a tautology.
	if bad := ast.NewAtom("ok_cipher", ast.String("legacy.go"), ast.String("aes-ecb")); store.Contains(bad) {
		t.Errorf("unapproved cipher %v was admitted", bad)
	}
}

// THE FREE-VARIABLE MODE STILL GENERATES. The fix widens the mode from output-only to
// input-or-output; it must not narrow it to input-only, which would break every existing
// program that enumerates a list.
func TestListMemberStillGeneratesFromAFreeVariable(t *testing.T) {
	store := factstore.NewSimpleInMemoryStore()
	program := []ast.Clause{
		clause(`approved(["a", "b", "c"]).`),
		clause(`member_of_approved(X) :- approved(L), :list:member(X, L).`),
	}
	if err := analyzeAndEvalProgram(t, program, store); err != nil {
		t.Fatalf("program evaluation failed: %v", err)
	}
	for _, s := range []string{"a", "b", "c"} {
		if want := ast.NewAtom("member_of_approved", ast.String(s)); !store.Contains(want) {
			t.Errorf("expected %v in store %v", want, store)
		}
	}
}

// The SECOND argument is still input-only. A free list is not a domain the engine can invent,
// and accepting one would produce an unbounded relation rather than an error.
func TestListMemberStillRefusesAFreeList(t *testing.T) {
	store := factstore.NewSimpleInMemoryStore()
	program := []ast.Clause{
		clause(`thing("a").`),
		clause(`bad(X, L) :- thing(X), :list:member(X, L).`),
	}
	err := analyzeAndEvalProgram(t, program, store)
	if err == nil {
		t.Fatal("a free list argument was accepted; :list:member cannot invent a domain")
	}
	if !strings.Contains(err.Error(), "L") {
		t.Errorf("error %q does not name the unbound argument", err)
	}
}

// :string:matches — the pattern is a program literal here, which is the simple case.
func TestStringMatches(t *testing.T) {
	store := factstore.NewSimpleInMemoryStore()
	program := []ast.Clause{
		clause(`tls_version("lb.conf", "TLSv1.3").`),
		clause(`tls_version("legacy.conf", "SSLv3").`),
		clause(`modern(F, V) :- tls_version(F, V), :string:matches(V, "^TLSv1[.][23]$").`),
		clause(`not_modern(F, V) :- tls_version(F, V), !:string:matches(V, "^TLSv1[.][23]$").`),
	}
	if err := analyzeAndEvalProgram(t, program, store); err != nil {
		t.Fatalf("program evaluation failed: %v", err)
	}
	if want := ast.NewAtom("modern", ast.String("lb.conf"), ast.String("TLSv1.3")); !store.Contains(want) {
		t.Errorf("expected %v in store %v", want, store)
	}
	if want := ast.NewAtom("not_modern", ast.String("legacy.conf"), ast.String("SSLv3")); !store.Contains(want) {
		t.Errorf("expected %v in store %v", want, store)
	}
	if bad := ast.NewAtom("modern", ast.String("legacy.conf"), ast.String("SSLv3")); store.Contains(bad) {
		t.Errorf("%v matched a pattern it does not satisfy", bad)
	}
}

// A PATTERN COMPUTED FROM DATA is the case the builtin exists for: the approved shape lives in
// a declaration file and reaches the engine as a fact, not as a literal in the rule. This is
// the same property fork change 2 established for :string:starts_with.
func TestStringMatchesEvaluatesItsPattern(t *testing.T) {
	store := factstore.NewSimpleInMemoryStore()
	program := []ast.Clause{
		clause(`declared_pattern("^TLSv1[.][23]$").`),
		clause(`tls_version("lb.conf", "TLSv1.3").`),
		clause(`tls_version("legacy.conf", "SSLv3").`),
		clause(`modern(F, V) :- tls_version(F, V), declared_pattern(P), :string:matches(V, P).`),
	}
	if err := analyzeAndEvalProgram(t, program, store); err != nil {
		t.Fatalf("program evaluation failed: %v", err)
	}
	if want := ast.NewAtom("modern", ast.String("lb.conf"), ast.String("TLSv1.3")); !store.Contains(want) {
		t.Errorf("expected %v in store %v — the pattern was not evaluated through the substitution", want, store)
	}
	if bad := ast.NewAtom("modern", ast.String("legacy.conf"), ast.String("SSLv3")); store.Contains(bad) {
		t.Errorf("%v matched a pattern it does not satisfy", bad)
	}
}

// AN INVALID PATTERN IS AN ERROR, NEVER A SILENT NON-MATCH. regexp.MatchString returns
// (false, err) and a caller that dropped the error would report "nothing matched", which is
// indistinguishable from a clean result — the exact conflation the four-state model forbids.
func TestStringMatchesRefusesAnInvalidPattern(t *testing.T) {
	store := factstore.NewSimpleInMemoryStore()
	program := []ast.Clause{
		clause(`tls_version("lb.conf", "TLSv1.3").`),
		clause(`modern(F) :- tls_version(F, V), :string:matches(V, "^TLSv1(.[23]$").`),
	}
	err := analyzeAndEvalProgram(t, program, store)
	if err == nil {
		t.Fatal("an uncompilable pattern was accepted; the check would report no findings")
	}
	if !strings.Contains(err.Error(), "does not compile") {
		t.Errorf("error %q does not say the pattern failed to compile", err)
	}
}

// A non-string scrutinee does not match and is not an error — the same treatment
// :string:contains and :string:starts_with give it.
func TestStringMatchesIgnoresANonStringScrutinee(t *testing.T) {
	store := factstore.NewSimpleInMemoryStore()
	program := []ast.Clause{
		clause(`port("lb.conf", 443).`),
		clause(`weird(F) :- port(F, P), :string:matches(P, "443").`),
	}
	if err := analyzeAndEvalProgram(t, program, store); err != nil {
		t.Fatalf("a non-string scrutinee should not be an error: %v", err)
	}
	if bad := ast.NewAtom("weird", ast.String("lb.conf")); store.Contains(bad) {
		t.Errorf("%v matched: a number was compared as though it were its own text", bad)
	}
}
