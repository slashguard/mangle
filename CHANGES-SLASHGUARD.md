# Changes in this fork

This is a fork of [google/mangle](https://github.com/google/mangle), Apache-2.0.
Upstream copyright and licence are unchanged and retained in `LICENSE`.

Per Apache-2.0 §4(b), the modified files carry prominent notices of change. This file
records what was changed and why, so the delta is reviewable without diffing.

## Why a fork exists at all

Two capabilities were missing for our use, both small. We are offering both upstream and
neither has been accepted yet; we did not want to block on that, and we expect to need
further patches. The fork is the working copy, not a divergence — it tracks upstream and
carries only what upstream has not yet taken.

## The changes

### 1. `:ne` — not-equals (`symbols/symbols.go`, `builtin/builtin.go`)

Mangle ships `:lt/:le/:gt/:ge` but no not-equals, so every inequality must be expressed as
negation over a domain the program derives first. Added at the same four registration
points `:lt` uses. Branch: `upstream-ne`.

### 2. `:string:starts_with` evaluates its pattern (`builtin/builtin.go`)

The builtin evaluated its first argument through the substitution and took its second raw,
requiring the pattern to be a literal in the program text. A prefix computed from data was
rejected, which made a whole class of prefix join inexpressible. Now both arguments are
evaluated. Literal patterns are unaffected. Branch: `upstream-startswith`.

## Verification

Both changes build clean (`go build ./...`) and were verified against a frozen 1188-fact
corpus: a thirteen-query conformance set matches a SQLite reference implementation
byte-for-byte on every query, including the prefix join that motivated change 2.

## Upstreaming

Each change is on its own single-concern branch so it can be offered as an independent
pull request. If both are accepted this fork becomes unnecessary and should be retired.
