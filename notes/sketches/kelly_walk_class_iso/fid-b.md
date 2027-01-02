# Fidelity review B (testing): kelly_walk_class_iso

Verdict: **pass**. This judges meaning only; it is no evidence that the claim is true.
Probe: `lean/Recon/Scratch/kelly_walk_class_iso/fidb.lean` (compiles; standard axioms only).
Exact rational script: run over the networkx atlas, 3 <= n <= 6, t = n + 1/2 and n + 1.

- **Concrete graph.** P4 at t = 5 has walk values 5/19, 6/19, 6/19, 5/19. The Lean sets are
  {0,3} at 5/19 and {1,2} at 6/19 (`p4_class_end`, `p4_class`), as in the script.
- **Not vacuous.** P4 meets all hypotheses (`p4_hyp`, with H = G), and the class {1,2}
  has two vertices and an edge (`p4_edge`). In the script, 272 of 376 non-regular (graph, t)
  pairs have a class containing an edge.
- **"The solution".** For t > n the equation has at most one solution (`unique`), so
  quantifying over x and y with the equations matches the English. The script finds a solution
  in each of 410 cases, within the exact geometric tail bound of the walk series
  sum walks_k(v)/t^(k+1). The indicator sum is the sum over neighbours.
- **xi that no vertex of G has.** The Lean then says exactly that no vertex of H has value xi
  (`missing`). The English says the same: both induced graphs are empty.
- **xi equal to all values of G.** Excluded by `∃ v, x v ≠ ξ`, the literal reading of "not the
  walk value of all vertices of G". Without it the class is all of G and the conclusion
  gives G ≃g H (`full`). In all 410 cases x is constant exactly when G is regular, so that
  case would be reconstruction of regular graphs. For regular G and n >= 3 the
  statement only says that no vertex of H has a value other than the constant.
- **n >= 3 matters.** K2 and 2K1 at t = 3 have values 1/2 and 1/3. At xi = 1/3 the class is
  empty in G and everything in H, so the body fails at n = 2 (`two_fails`).
- **Scope.** xi is fixed before the isomorphism, which may differ for each xi; the English is
  the same. The exclusion is on G only, in both. t is a real with strict t > n, in both.
  `induce`, `≃g` and `Hypomorphic` are the right notions. No conclusion is smuggled in.

Downstream use: none is stated in the record. The statement does not provide one isomorphism
across classes or edges between classes, so it is not reconstruction of G.
