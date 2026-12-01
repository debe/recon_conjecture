# Testing review: `kelly_fixed_point_localization`

**Verdict: pass.** The proposed statement, read with `Recon.Hypomorphic` in `Recon.Basic`, matches the English. I compared the hypotheses separately, not just the implication: a false premise could otherwise conceal a mistranslation.

I ran two Python predicates on tuples `(G,H,τ,U)`. The Lean reading used adjacency matrices and explicit bijections for induced isomorphism; for hypomorphism it tried vertex permutations matching all the deleted cards. It tested the double application of τ, adjacency equivalence, the cardinal bound, equality of mapped subset masks, and the single universally quantified condition with the disjunction of the two copy tests. The English reading used multiset equality of decks, classifying induced graphs by vertex count and the least adjacency string over all orderings. It tested permutation cycles of length at most two, preservation of each edge set, strict containment in the vertex set, and unions of cycles. For each graph separately it collected invariant subsets of type `G[U]` and asked whether their locations were contained in `{U}`. Both predicates also returned the conclusion independently.

| Order | Tuples compared | All premises true |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 2 | 1 |
| 2 | 32 | 8 |
| 3 | 3,072 | 62 |
| 4 | 24,576 | 134 |

Through order 3 the search covered every ordered pair of labeled simple graphs. At order 4 it covered every ordered pair drawn from the empty graph, complete graph and all six labeled single-edge graphs. At every order it used every permutation and every subset, including non-involutions where available, and compared the full tuple of hypothesis and conclusion values even when the implication was vacuous. No component disagreed; no tested tuple with all premises true had a false conclusion.

Two discriminating cases at order 4 use `G` with sole edge `01`, `τ=(0 1)`, and `U={0,1}`. This `U` is fixed setwise but not pointwise. With `H` empty, the location premise holds despite no `H` copy; the deck premise fails. With `H` having sole edge `23`, the decks agree but the invariant copy at `{2,3}` violates the location premise. Thus the exclusion on `H` is neither an existence assumption nor uniqueness up to relabeling of locations.

There is no `n ≥ 3` in either reading: this is a proper-subset statement, not reconstructibility of the entire graph. On the common finite carrier, `U.card < n` is exactly properness (including no eligible `U` at order zero). One labeling transports both graphs, the permutation and all subsets to `Fin n`; the card-matching bijection need not equal or commute with τ. `Nonempty (… ≃g …)` asks only for existence of an ordinary induced graph isomorphism, not an equivariant one. The finite comparison is fidelity evidence, not a gate verdict on the mathematical implication.
