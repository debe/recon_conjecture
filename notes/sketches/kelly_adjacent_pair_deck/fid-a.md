# Fidelity review A (back-translation): kelly_adjacent_pair_deck

Verdict: pass. Meaning only; this says nothing about truth or provability.

**Independent reading of the Lean.** Let n >= 3 and let G, H be simple graphs on Fin n
with a vertex bijection matching each card to an isomorphic card. For every simple graph F
on Fin (n - 2) and all naturals a, b: (1) the number of ordered pairs (u, v) with u ~ v,
u having a neighbours, v having b neighbours, and the subgraph induced on all vertices
except u and v isomorphic to F, is equal for G and H; (2) likewise for ordered pairs with
u != v and u not adjacent to v.

**Comparison with the English: same statement.**
- Ordered pairs: the sets live in `Fin n × Fin n`; a and b attach to first and second entry.
- Distinctness: implied by `Adj` (loopless) in part 1, explicit in part 2. `¬` binds only `Adj`.
- Degrees: `(G.neighborSet u).ncard` uses G itself, not a card, so the other vertex counts.
- Deleted graph: induced on `({u, v}ᶜ : Set (Fin n))`. With u != v it has n - 2 vertices.
- `Fin (n - 2)`: natural subtraction is exact since n >= 3; at n = 3 F has one vertex.
- `ncard`: subsets of finite types, so no infinite-set junk value 0.
- Scope: F, a, b are quantified outside both conjuncts; each conjunct is one equation G = H.
- The two conjuncts cover both adjacency values, and each is asserted separately.
- `Nonempty (_ ≃g F)` is graph isomorphism preserving edges and non-edges.
- Hypothesis is the trusted `Hypomorphic`, with n >= 3 present. It is satisfiable
  (reflexive), and the conclusion is not assumed anywhere.

**Downstream use.** The ledger record states no intended consumer, and none was checked.
