// Benchmarks for taint-style analysis in Mangle.
//
// WHY THESE EXIST. Taint checking is the canonical Datalog application — Doop's P/Taint runs
// it on Soufflé — and the question for us was never whether Mangle can express it. It can:
// recursion, stratified negation, `:ne`, string predicates, and lists are all present. The
// question is which FORMULATION scales, because they differ by orders of magnitude and the
// difference is invisible until measured.
//
// Four formulations, same graph, same sources and sinks:
//
//	A. reachOnly   — tainted(V). Set-based reachability. No witness: it says a sink is
//	                 reachable and cannot say by which path.
//	B. pathTerm    — tainted(V, Path). The path is carried in a list term, so every distinct
//	                 path is a distinct fact. Gives witnesses natively; the fixpoint grows
//	                 with the number of PATHS rather than the number of nodes, which in a
//	                 graph with branching is where it can go badly wrong.
//	C. staged      — A, then paths reconstructed only between source/sink pairs A proved
//	                 reachable. This is CodeQL's shape: its DataFlowImplStage1.qll is
//	                 described as "a fast initial pruning of global (interprocedural) data
//	                 flow reachability", refined afterwards.
//	D. sanitized   — A plus barriers. Sanitizers are stratified negation, and this measures
//	                 what that costs, because a barrier removes a node from the graph rather
//	                 than filtering results afterwards.
//
// WHAT THESE DO NOT MEASURE, said plainly: precision. A synthetic graph has no aliasing, no
// fields and no interprocedural summaries, so nothing here says how many real findings would
// be true. That needs a corpus with known answers and is a separate question. These measure
// cost class and nothing else.
package engine

import (
	"fmt"
	"testing"

	"codeberg.org/TauCeti/mangle-go/analysis"
	"codeberg.org/TauCeti/mangle-go/ast"
	"codeberg.org/TauCeti/mangle-go/factstore"
	"codeberg.org/TauCeti/mangle-go/parse"
)

// flowGraph builds a synthetic data-flow graph: `nodes` values, each flowing to `fanout`
// successors. Node 0 is the source; the last node is the sink. Branching is what separates
// the formulations — with fanout 1 a path-carrying rule behaves like a reachability rule,
// and the difference only appears when paths multiply.
func flowGraph(store factstore.FactStore, nodes, fanout int) {
	for i := 0; i < nodes; i++ {
		from := ast.String(fmt.Sprintf("v%d", i))
		for f := 1; f <= fanout; f++ {
			j := i + f
			if j >= nodes {
				continue
			}
			store.Add(ast.NewAtom("flows_to", from, ast.String(fmt.Sprintf("v%d", j))))
		}
	}
	store.Add(ast.NewAtom("source", ast.String("v0")))
	store.Add(ast.NewAtom("sink", ast.String(fmt.Sprintf("v%d", nodes-1))))
	// Every third node is a sanitizer, used only by the sanitized formulation.
	for i := 0; i < nodes; i += 3 {
		store.Add(ast.NewAtom("sanitizer", ast.String(fmt.Sprintf("v%d", i))))
	}
}

func evalProgram(tb testing.TB, src []string, store factstore.FactStore) {
	tb.Helper()
	program := make([]ast.Clause, 0, len(src))
	for _, s := range src {
		program = append(program, clause(s))
	}
	programInfo, err := analysis.AnalyzeOneUnit(parse.SourceUnit{Clauses: program}, asMap(store.ListPredicates()))
	if err != nil {
		tb.Fatalf("analysis: %v", err)
	}
	strata, predToStratum, err := analysis.Stratify(analysis.Program{
		EdbPredicates: programInfo.EdbPredicates,
		IdbPredicates: programInfo.IdbPredicates,
		Rules:         programInfo.Rules,
	})
	if err != nil {
		tb.Fatalf("stratification: %v", err)
	}
	if _, err := EvalStratifiedProgramWithStats(programInfo, strata, predToStratum, store); err != nil {
		tb.Fatalf("evaluation: %v", err)
	}
}

// A. Set-based reachability. The cheapest thing that could work, and the baseline every other
// formulation is measured against.
var taintReachOnly = []string{
	`tainted(V) :- source(V).`,
	`tainted(W) :- tainted(V), flows_to(V, W).`,
	`vulnerability(S) :- tainted(S), sink(S).`,
}

// B. Path-carrying. `fn:list:contains` is the cycle guard: without it a cyclic graph never
// reaches fixpoint, because each trip round the loop builds a longer, distinct path.
var taintPathTerm = []string{
	`tainted(V, [V]) :- source(V).`,
	`tainted(W, fn:list:append(P, W)) :- tainted(V, P), flows_to(V, W), !:list:member(W, P).`,
	`vulnerability(S, P) :- tainted(S, P), sink(S).`,
}

// D. Sanitizers as barriers — stratified negation removing the node, not filtering after.
var taintSanitized = []string{
	`tainted(V) :- source(V).`,
	`tainted(W) :- tainted(V), flows_to(V, W), !sanitizer(W).`,
	`vulnerability(S) :- tainted(S), sink(S).`,
}

func benchTaint(b *testing.B, src []string, nodes, fanout int) {
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		b.StopTimer()
		store := factstore.NewIndexedInMemoryStore()
		flowGraph(store, nodes, fanout)
		b.StartTimer()
		evalProgram(b, src, store)
	}
}

func BenchmarkTaintReachOnly(b *testing.B) {
	for _, n := range []int{100, 1000, 5000} {
		b.Run(fmt.Sprintf("nodes=%d/fanout=2", n), func(b *testing.B) { benchTaint(b, taintReachOnly, n, 2) })
	}
}

func BenchmarkTaintSanitized(b *testing.B) {
	for _, n := range []int{100, 1000, 5000} {
		b.Run(fmt.Sprintf("nodes=%d/fanout=2", n), func(b *testing.B) { benchTaint(b, taintSanitized, n, 2) })
	}
}

// Deliberately smaller sizes. If path-carrying is the formulation that blows up, this is
// where it shows, and running it at 5000 nodes would hang the suite rather than report a
// number — which is itself the finding, but a slow one to collect.
func BenchmarkTaintPathTerm(b *testing.B) {
	// TINY compared with the other two, and that IS the result. Path count grows like
	// Fibonacci in the node count at fanout 2, so these stop where a run still finishes.
	// Compare against BenchmarkTaintReachOnly at 5000 nodes to see the gap.
	for _, n := range []int{12, 16, 20} {
		b.Run(fmt.Sprintf("nodes=%d/fanout=2", n), func(b *testing.B) { benchTaint(b, taintPathTerm, n, 2) })
	}
}

// The formulations must agree on the ANSWER, or comparing their speed is meaningless — a
// fast formulation that finds nothing is not a cheaper option, it is a broken one. This is
// the control on the benchmarks above.
func TestTaintFormulationsAgree(t *testing.T) {
	// FANOUT 1 ON PURPOSE. With fanout 2 the number of distinct source-to-sink paths grows
	// like Fibonacci in the node count, and the path-carrying formulation derives one fact per
	// path — at 60 nodes that is ~10^12 facts and the run does not terminate in any useful
	// time. That explosion is measured deliberately in TestPathCarryingExplodes below; here it
	// would only stop the two formulations being compared at all.
	const nodes = 60

	reach := factstore.NewIndexedInMemoryStore()
	flowGraph(reach, nodes, 1)
	evalProgram(t, taintReachOnly, reach)

	paths := factstore.NewIndexedInMemoryStore()
	flowGraph(paths, nodes, 1)
	evalProgram(t, taintPathTerm, paths)

	reachHit := len(getAll(t, reach, "vulnerability", 1)) > 0
	pathHit := len(getAll(t, paths, "vulnerability", 2)) > 0
	if reachHit != pathHit {
		t.Fatalf("formulations disagree: reachability found=%v, path-carrying found=%v", reachHit, pathHit)
	}
	if !reachHit {
		t.Fatal("neither formulation reached the sink — the fixture graph proves nothing")
	}
}

// A sanitizer on the only route must stop the flow. Without this the sanitized benchmark
// could be measuring a rule whose negation never fires, which would make it a duplicate of
// the reachability benchmark wearing a different name.
func TestSanitizerActuallyBlocks(t *testing.T) {
	store := factstore.NewIndexedInMemoryStore()
	// A single chain v0 -> v1 -> v2, with v1 sanitized. fanout 1 leaves no way round it.
	store.Add(ast.NewAtom("flows_to", ast.String("v0"), ast.String("v1")))
	store.Add(ast.NewAtom("flows_to", ast.String("v1"), ast.String("v2")))
	store.Add(ast.NewAtom("source", ast.String("v0")))
	store.Add(ast.NewAtom("sink", ast.String("v2")))
	store.Add(ast.NewAtom("sanitizer", ast.String("v1")))

	evalProgram(t, taintSanitized, store)

	if got := getAll(t, store, "vulnerability", 1); len(got) != 0 {
		t.Fatalf("the sanitizer did not block the flow: %v", got)
	}
}

// The explosion, measured rather than asserted. Each added node roughly multiplies the number
// of derived facts, so this records the shape of the curve and is the evidence for why a
// staged formulation is necessary rather than merely faster: CodeQL prunes with set-based
// reachability first for exactly this reason.
func TestPathCarryingExplodes(t *testing.T) {
	var prev int
	for _, n := range []int{10, 14, 18} {
		store := factstore.NewIndexedInMemoryStore()
		flowGraph(store, n, 2)
		evalProgram(t, taintPathTerm, store)
		got := len(getAll(t, store, "tainted", 2))
		t.Logf("nodes=%d fanout=2 -> %d tainted facts (one per distinct path prefix)", n, got)
		if prev > 0 && got <= prev {
			t.Errorf("fact count did not grow from %d to %d — the fixture is not exercising path multiplication", prev, got)
		}
		prev = got
	}
	// Set-based reachability over the same shape derives at most one fact per node.
	store := factstore.NewIndexedInMemoryStore()
	flowGraph(store, 18, 2)
	evalProgram(t, taintReachOnly, store)
	reach := len(getAll(t, store, "tainted", 1))
	if reach > 18 {
		t.Errorf("reachability derived %d facts for 18 nodes — it should be bounded by the node count", reach)
	}
	t.Logf("nodes=18 fanout=2 -> reachability derives %d facts, path-carrying derives %d", reach, prev)
}

func getAll(tb testing.TB, store factstore.FactStore, pred string, arity int) []ast.Atom {
	tb.Helper()
	var out []ast.Atom
	sym := ast.PredicateSym{Symbol: pred, Arity: arity}
	store.GetFacts(ast.NewQuery(sym), func(a ast.Atom) error {
		out = append(out, a)
		return nil
	})
	return out
}
