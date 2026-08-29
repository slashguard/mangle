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

// SLASHGUARD: tests for fn:list:concat.
//
// WHY THE BUILTIN EXISTS. Compositional function summaries with access paths need to compose
// the summary's path with the path the actual argument already carries — `wrap` places its
// argument under `.inner`, so a credential at `id.Token` becomes `wrapped.inner.Token` at the
// call's result. `fn:list:append` cannot express that: its type is (List, X) -> List, so it
// appends one ELEMENT.
//
// Without concatenation the composition has to be a recursive Datalog rule whose intermediate
// results are unbounded, which is precisely what an access-path domain must not be. CTADL
// avoids the problem by encoding paths as strings and concatenating with `cat`, at the cost of
// the sixteen-case prefix-matching table its own comments call impossible to plan.
package functional

import (
	"testing"

	"codeberg.org/TauCeti/mangle-go/ast"
	"codeberg.org/TauCeti/mangle-go/symbols"
	"codeberg.org/TauCeti/mangle-go/unionfind"
)

// nameList builds a list of name constants. `name` is the helper the package's existing
// tests already use.
func nameList(names ...string) ast.Constant {
	cs := make([]ast.Constant, len(names))
	for i, n := range names {
		cs[i] = name(n)
	}
	return ast.List(cs)
}

func TestListConcat(t *testing.T) {
	for _, tt := range []struct {
		name       string
		left, want []string
		right      []string
	}{
		{"both non-empty", []string{"/inner"}, []string{"/inner", "/Token"}, []string{"/Token"}},
		{"left empty", nil, []string{"/Token"}, []string{"/Token"}},
		{"right empty", []string{"/inner"}, []string{"/inner"}, nil},
		{"both empty", nil, nil, nil},
		{"order is left then right", []string{"/a", "/b"}, []string{"/a", "/b", "/c"}, []string{"/c"}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			expr := ast.ApplyFn{symbols.Concat, []ast.BaseTerm{nameList(tt.left...), nameList(tt.right...)}}
			got, err := EvalExpr(expr, unionfind.New())
			if err != nil {
				t.Fatalf("EvalExpr: %v", err)
			}
			want := nameList(tt.want...)
			if got.(ast.Constant).String() != want.String() {
				t.Errorf("concat(%v, %v) = %v, want %v", tt.left, tt.right, got, want)
			}
		})
	}
}

// The ORDER matters and is easy to get backwards. A summary's path goes OUTSIDE the actual's:
// if `wrap` stores its argument at `.inner` and the argument already held a credential at
// `.Token`, the result holds it at `.inner.Token`, not `.Token.inner`. Reversing this produces
// paths that are plausible, wrong, and never match a real access path — so the analysis would
// go quietly silent rather than fail.
func TestListConcatOrderIsSummaryThenActual(t *testing.T) {
	summaryPath := nameList("/inner")
	actualPath := nameList("/Token")
	got, err := EvalExpr(ast.ApplyFn{symbols.Concat, []ast.BaseTerm{summaryPath, actualPath}}, unionfind.New())
	if err != nil {
		t.Fatalf("EvalExpr: %v", err)
	}
	if want := nameList("/inner", "/Token"); got.(ast.Constant).String() != want.String() {
		t.Errorf("got %v, want %v — the composition order is reversed, which yields paths that "+
			"never match a real access path and so silence the analysis", got, want)
	}
}

// A non-list argument must error rather than produce a plausible answer.
func TestListConcatRejectsNonList(t *testing.T) {
	if _, err := EvalExpr(
		ast.ApplyFn{symbols.Concat, []ast.BaseTerm{nameList("/a"), name("/notalist")}},
		unionfind.New()); err == nil {
		t.Error("concat accepted a non-list argument")
	}
}
