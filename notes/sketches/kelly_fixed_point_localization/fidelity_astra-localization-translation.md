## Back-translation

Take two simple graphs on the same `Fin n`. Assume there is a bijection matching their vertex deletions up to graph isomorphism. Take any permutation τ of that vertex set whose square is the identity and which preserves and reflects adjacency separately in each graph. Fix a set U with fewer than n vertices whose image under τ is U. Suppose that whenever another candidate set W equals its own image under τ and either G[W] or H[W] is isomorphic to G[U], then W = U. Under those assumptions there exists a graph isomorphism from H[U] to G[U].

## Comparison — pass

- A single labeling of the common finite vertex set by `Fin n` transports both graphs, the permutation and every subset together. The deck-matching bijection in `Recon.Hypomorphic` need not be τ, the identity, or compatible with τ; neither wording requires this. Involutivity permits the identity and does not require order exactly two.
- `U.card < n` excludes the entire vertex set but allows the empty set when n is positive. There is no lower bound of three in either reading: at n = 0 there is no proper U; at n = 1 or 2 every proper U has at most one vertex. `map τ.toEmbedding` takes the image of the whole set, not its pointwise fixed part. Coercion from finset to set in `induce` retains exactly those vertices and all edges between them.
- For each invariant W, `(A ∨ B) → W = U` is equivalent to the two implications `A → W = U` and `B → W = U`. Both compare against the **same** G[U]. At W = U the required equality is reflexive regardless of H[U]; if no invariant copy occurs in H, the H implication imposes no existence requirement. The conclusion, by contrast, does require existence (`Nonempty`), not equality of labeled graphs or an isomorphism commuting with τ.
- The hypotheses can hold with U nonempty and τ nonidentity: take both graphs to be a single edge plus an isolated vertex, τ swapping the endpoints, and U the pair of endpoints. This U is invariant without being fixed pointwise, and is the only subset inducing an edge.

No mismatch between the Lean proposition and the proposed English statement.