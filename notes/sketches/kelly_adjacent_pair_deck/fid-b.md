# Fidelity review B (testing): kelly_adjacent_pair_deck

Verdict: **pass**. The Lean statement means what its English says. This judges meaning only, not truth.

Probes: `lean/Recon/Scratch/kelly_adjacent_pair_deck/fidb.lean` (compiles without errors) and `fidb.py` (exact).

- **Counts.** Hand counts on the path 0-1-2-3 match the Lean sets: adjacent (1,2) with F = K2: 2;
  adjacent (1,1) with F = K2: 0; adjacent (2,2) with F = 2K1: 2; non-adjacent (1,1) with F = K2: 2;
  non-adjacent (1,2) with F = 2K1: 2.
- **Full-graph degrees.** Both degrees are `(G.neighborSet _).ncard` in G. The pair (0,1) of the path counts at
  (1,2) and not at (1,1), which a card degree would give.
- **Two readings compared.** A networkx version of the English and a literal version of the Lean sets agree
  for all F, a, b on all 207 isomorphism classes with n = 2..6.
- **Equal vertices.** Compiled: (v,v) is in neither set. In the second set `p.1 ≠ p.2` excludes it
  explicitly; the cardinality of F would exclude it too, so the clause is harmless.
- **Not vacuous.** Positive counts as above; P3 and a relabelled P3 are hypomorphic and unequal as labelled
  graphs (compiled). That pair is isomorphic; no non-isomorphic hypomorphic pair is offered here.
- **n = 3.** F is the one-vertex graph, and the counts record adjacency and degrees only: on P3, adjacent
  (1,2) gives 2 and non-adjacent (1,1) gives 2.
- **n = 2.** The same claim is false for K2 and 2K1 (compiled, `fails_at_two`, a = b = 1: 2 against 0), so
  `3 ≤ n` matters. With n ≥ 3 the truncated `n - 2` is exact.
- **Scope.** F, a, b are quantified after G and H, and both equalities sit under the same quantifiers, as in
  the English. F on `Fin (n-2)` loses nothing, since every graph on n-2 vertices is isomorphic to one.
  `Hypomorphic` is the trusted definition; no conclusion appears as a hypothesis.

The record states no downstream use, so none was assessed.
