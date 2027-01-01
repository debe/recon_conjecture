# Fidelity review A (back-translation): kelly_weighted_counts -- PASS

Caveat: the English is the docstring of the statement file, so it was visible when the Lean
was read. The reading below was derived from the Lean term, but not blind.

## Reading of the Lean
For every n >= 3, all graphs G, H on Fin n with a card-matching bijection, every real t > n,
and all real vectors x, y with t x(v) = 1 + sum_{u ~_G v} x(u) and t y(v) = 1 + sum_{u ~_H v} y(u)
for every v: for every k, every graph F on Fin k and every e : Fin k -> Nat with all e(a) >= 1
and sum e(a) < n, the sum over injective maps phi preserving adjacency and non-adjacency from F
to G of prod_a x(phi a)^e(a) equals the same sum for H and y.

## Checks
- Uniqueness: the matrix tI - A has diagonal t and off-diagonal row sums deg(v) <= n-1 < t, so
  it is strictly diagonally dominant and invertible. x and y exist and are unique, so
  "for all x y" means "for the solutions": not vacuous, not stronger than the English.
- Walk description: x = (tI - A)^{-1} 1 = sum_{j>=0} A^j 1 / t^(j+1), convergent since
  ||A||_inf <= n-1 < t. (A^j 1)(v) counts j-step walks from v. The exponent j+1 is right.
- Indicator sum: equals the sum over u with G.Adj v u (probe compiles).
- finsum: F embeds in G via finitely many maps Fin k -> Fin n (Finite probe compiles), so the
  support is finite and finsum is the true sum, not the junk value 0.
- F ↪g G: RelEmbedding, injective with G.Adj (phi a) (phi b) <-> F.Adj a b, i.e. induced
  labelled embeddings; not homomorphisms, not subgraph copies. Matches "induced embeddings".
- Parsing: each finsum stops before "=", and x (phi a) ^ e a is (x (phi a))^(e a) (rfl probe).
- k = 0: one empty embedding, empty product 1, so 1 = 1. Harmless; the English allows it.
- Exponents: sum in Nat, strict < n, as in the English. With e >= 1 this forces k < n.
- Coercions: only (n : R) < t, harmless. Exponents stay natural; x, y, t are real.
- n >= 3 present; hypomorphism is the trusted definition; G and H use one t and one F, e.
- No smuggled conclusion: x and y come from the full graphs; no relation between them is assumed.

Cosmetic: the English uses k both for walk length and for |V(F)|. No effect on meaning.
The statement module and the probes were elaborated with the pinned toolchain. That is no proof
of the statement. Truth and downstream usefulness were not assessed.
