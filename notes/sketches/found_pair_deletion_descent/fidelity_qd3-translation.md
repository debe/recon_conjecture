# Pair-deletion descent — qd3-translation

**Back-translation.** Label two finite simple graphs on the same vertex set. Let τ be a permutation squaring to the identity and preserving adjacency in both graphs. Suppose every real function constant on its orbits belongs to the span of the vectors `A_G^k 1` and the indicators of individual G-degree classes. Choose any symmetric relation Q on the actual τ-orbits. It may relate only distinct two-element orbits joined by a perfect matching in G. On a related block K has the other matching; everywhere else it has G's adjacency. For each vertex x separately, require an isomorphism between the G and K cards missing that same x.

For **each** size-two orbit i, delete its two vertices from both graphs. The conclusion is a conjunction of two implications:

1. If every automorphism of the remaining G commuting with τ fixes each surviving orbit as a set, there is an isomorphism from the remaining K to the remaining G commuting with τ. This is not a requirement that the isomorphism fix each orbit.
2. If the identity is the only permutation of the remaining orbits preserving their sizes and all ordered G-block adjacency totals, there is a choice of two sides such that a surviving matching is in Q exactly when its endpoints lie on different sides.

**Comparison.** I used the original `deep/quotient_descent/notebook.md` under the `walk_degenerate` sketch: Goal (H1 and alignment), Sitting 1 conventions and definition of CO, and C1.4(a,b). Both implications match the English and this source, including the stronger *unsigned* rigidity needed for the cut conclusion.

- H1 gives one span inclusion explicitly; the reverse holds because τ preserves degrees and adjacency, hence fixes every generator. Labeling by `Fin n` is harmless for a common finite vertex set. No reconstruction lower bound is needed here: a two-vertex orbit is an explicit premise, and if it is the entire graph, its deletion is empty and its surviving cut empty.
- Between distinct pairs, involutivity and adjacency invariance force a block with rows `(a,b)` and `(b,a)`. The negated biconditional in `matching` means exactly `a ≠ b`, so sampling representatives neither adds nor loses edges of the matching graph. `Recon.card` in `Basic.lean` deletes just x; `Nonempty` asks for existence for each x, not a simultaneous equivariant family or an arbitrarily permuted deck.
- The complement of i is τ-stable, so the two-argument implication defining `equivariant` tests commutation on every remaining vertex. A permutation fixing each orbit setwise can still swap its two vertices, as CO permits.
- `block p p` counts an internal edge twice, retaining its presence. Off-diagonal totals with the sizes distinguish the unsigned block types, not matching orientations. The cut witness may include i or fixed points, but membership is compared only on surviving matching edges; restricting it to the surviving pair orbits gives exactly the desired cut.

**Non-vacuity example (by inspection).** Take the path `1–2–3–4` and two isolated vertices `5,6`, with τ reversing the path and exchanging the isolates. The three orbits are distinguished by degree, so their indicators already span all orbit-constant functions. Flip the sole matching, between the endpoints and middle pair. Swapping either of those pairs alone carries G to K; for any chosen hole pick a swap avoiding it, giving alignment. Delete `{5,6}`. The surviving pair with an internal edge cannot be exchanged with the pair without one, so unsigned rigidity holds; the surviving Q is the nonempty one-edge cut. This tests that the conclusion is not merely about edges incident to the deleted orbit.

**Verdict: pass (statement fidelity only).**
