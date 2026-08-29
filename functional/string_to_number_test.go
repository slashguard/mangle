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

// SLASHGUARD: tests for fn:string:to_number.
//
// WHY THE BUILTIN EXISTS. Mangle ships every conversion toward strings and none back, so a
// program cannot compare a value that arrived as text against one that arrived as a number.
// That is the ordinary shape of a policy check: the declared answer is parsed out of YAML and
// reaches the fact base as a string, the literal it must hold the code to is read out of source
// and reaches it as a number, and `:lt` cannot bridge them.
//
// THE FAILURE MODE UNDER TEST IS THE SILENT ZERO. A conversion that returned 0 for a string it
// could not read would make every `:lt(Declared, Actual)` comparison against it succeed, so a
// malformed declaration would report as a satisfied policy. TestRejects and TestErrorNotZero
// exist to pin that; the rest pin the round-trip against ast.FormatNumber.
package functional

import (
	"strings"
	"testing"

	"codeberg.org/TauCeti/mangle-go/ast"
	"codeberg.org/TauCeti/mangle-go/symbols"
	"codeberg.org/TauCeti/mangle-go/unionfind"
)

func toNumber(t *testing.T, s string) (ast.Constant, error) {
	t.Helper()
	expr := ast.ApplyFn{symbols.StringToNumber, []ast.BaseTerm{ast.String(s)}}
	got, err := EvalExpr(expr, unionfind.New())
	if err != nil {
		return ast.Constant{}, err
	}
	return got.(ast.Constant), nil
}

func TestStringToNumber(t *testing.T) {
	for _, tt := range []struct {
		in   string
		want int64
	}{
		{"0", 0},
		{"30", 30},
		{"900", 900},
		{"43200", 43200},
		{"-1", -1},
		{"+7", 7},
		{"9223372036854775807", 1<<63 - 1},
	} {
		t.Run(tt.in, func(t *testing.T) {
			got, err := toNumber(t, tt.in)
			if err != nil {
				t.Fatalf("fn:string:to_number(%q): %v", tt.in, err)
			}
			if got.Type != ast.NumberType {
				t.Fatalf("fn:string:to_number(%q) returned %v, want a number", tt.in, got.Type)
			}
			if got.NumValue != tt.want {
				t.Errorf("fn:string:to_number(%q) = %d, want %d", tt.in, got.NumValue, tt.want)
			}
		})
	}
}

// STRICT, AND THE EXACT INVERSE OF ast.FormatNumber. Anything FormatNumber would not have
// produced is refused rather than normalised, because a value the engine quietly cleaned up is
// a value that differs from the one a reader sees in the declaration file.
func TestStringToNumberRejects(t *testing.T) {
	for _, in := range []string{
		"",                    // an empty declaration is not a zero
		" 30",                 // leading space
		"30 ",                 // trailing space
		"3 0",                 // an embedded space is not a thousands separator
		"30s",                 // a unit belongs in the relation name, not in the value
		"thirty",              // words
		"0x1e",                // base sixteen: FormatNumber never emits it
		"1e3",                 // exponent notation
		"30.0",                // a float is a different type and must not silently truncate
		"9223372036854775808", // one past the largest int64
	} {
		t.Run(in, func(t *testing.T) {
			if _, err := toNumber(t, in); err == nil {
				t.Errorf("fn:string:to_number(%q) succeeded; it must refuse anything "+
					"ast.FormatNumber would not have produced", in)
			}
		})
	}
}

// THE MUTATION THIS KILLS is `return ast.Number(0), nil` on a parse failure. A zero is the one
// wrong answer that never looks wrong: every threshold comparison against it passes, so the
// check reports clean over a declaration it could not read.
func TestStringToNumberErrsRatherThanReturningZero(t *testing.T) {
	got, err := toNumber(t, "not a number")
	if err == nil {
		t.Fatalf("fn:string:to_number(%q) returned %v with no error", "not a number", got)
	}
	if !strings.Contains(err.Error(), "not a number") {
		t.Errorf("error %q does not name the offending value; a caller cannot report which "+
			"declaration is malformed", err)
	}
}

// A non-string argument is a program error, not a conversion failure.
func TestStringToNumberRejectsNonString(t *testing.T) {
	expr := ast.ApplyFn{symbols.StringToNumber, []ast.BaseTerm{ast.Number(30)}}
	if _, err := EvalExpr(expr, unionfind.New()); err == nil {
		t.Error("fn:string:to_number accepted a number argument")
	}
}

// ROUND TRIP. fn:number:to_string and fn:string:to_number must be inverses, or a value written
// out by one and read back by the other changes under a program that only moved it.
func TestStringToNumberRoundTripsFormatNumber(t *testing.T) {
	for _, n := range []int64{0, 1, -1, 30, 900, 43200, 1<<63 - 1, -(1 << 62)} {
		s := ast.FormatNumber(n)
		got, err := toNumber(t, s)
		if err != nil {
			t.Fatalf("fn:string:to_number(fn:number:to_string(%d)) = %v", n, err)
		}
		if got.NumValue != n {
			t.Errorf("round trip of %d produced %d", n, got.NumValue)
		}
	}
}
