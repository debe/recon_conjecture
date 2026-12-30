# Round 89, RECUT: other ways to cut the problem

Nothing here is checked. Labels: [local] compiles in Lean, [script] exact computation, [derived] paper argument
of this note, not refereed. Lean: `lean/Recon/Scratch/r89_recut/Recut.lean` (copy `recut/Recut.lean.txt`),
`cd lean && lake env lean Recon/Scratch/r89_recut/Recut.lean`, exit 0, no sorry, standard axioms.

## Verdict

No recut shrinks the open class for free. One cut has pieces that are weaker than the conjecture and not
restatements: **by the number of edges of a spanning pattern**. Its bottom piece is Kocay's Conjecture 5.1 (1982):
hypomorphic graphs have the same number of spanning trees of every isomorphism type. The repo already names it
(round 14, `t1.md` §6, GT) as open. New here: the linear relations alone settle it for n ≤ 11 and fail at n = 12,
by one explicit obstruction. The simple proof is therefore dead; the statement is not.

## 1. Cuts that fail, and why

| Cut | Verdict |
|---|---|
| Padding G ↦ Φ(G) on more vertices | `padding_embeds` [local]: if Φ(G), Φ(H) are hypomorphic and Φ(G) has a vertex outside some induced copy of G, then Φ(H) contains G as an induced subgraph. Every construction whose new vertices leave G visible, and whose Φ(H) does not hide G, is dead. This generalises `framed_reconstructible` (r84). |
| Amplification: put G or H into the blocks of a pattern | `erasure_no_amplify` [local]: equal label counts plus agreement off one block give agreement everywhere. Counts of the copies of G are visible to the deck, so no pattern of blocks hides the choice. |
| Yang's 2-connected reduction; S4–S6 of `structural_reductions.md` | [derived] Automatic on the D-leaves: a cut vertex of a graph of diameter ≤ 2 is universal, so its complement has an isolated vertex (checked class). On the E-leaves a cut vertex must be an end of the dominating edge. It adds no hypothesis a proof can use. |
| Pendant graphs / a fixed root | [derived] Reconstructing B + (leaf at x) amounts to deciding the root x from the rooted deck of B, when B has no leaf. This is the marked or coloured problem at a lower order (r35 MDS, r80), so it is a subclass of known difficulty. |
| Closest pair (K = G with few edges moved) | [derived] Every card map gives a star-shaped difference at its hole. The smallest case, one edge moved, already contains the pendant class above. Extremality buys nothing. |
| Smallest n, colours as induction | r80. Padding gives coloured reconstruction only below n, and the pinned step needs a vertex named by all cards. |
| Fewest edges among counterexamples of order n | [derived] By complement, G has at most half of all possible edges. All sparser graphs of order n are then reconstructible, so G and K have no matching of edges e ↦ e′ with G − e, K − e′ hypomorphic, once 2^(m−1) > n! (Müller). A real consequence, but no deck data speaks about the cards of G − e grouped by e. |
| Line graphs, subdivisions, double covers | Line graphs give edge reconstruction, which the conjecture implies and not conversely. A subdivision minus a vertex still shows G. A double cover minus a vertex misses N(v), so the map does not preserve hypomorphism. |

## 2. Idea: cut by the edge number of a spanning pattern

**Mechanism.**
1. Let inj(F, G) count injective homomorphisms from a pattern F on n vertices. The deck fixes it for every
   disconnected F (Kocay; `kocay`, r53, local). Only connected F are open.
2. `SparseDecides` [derived]: if inj(F, G) = inj(F, K) for all F with at most J edges, 2^(J+1) > 2·n!, and the edge counts
   agree, then G ≅ K. Proof: let F be a smallest pattern with a difference d ≠ 0. For S ⊆ F let D_S be the difference of the
   numbers of bijections that keep exactly the edges S. Then D_S = ±d for all S, so 2^|F| ≤ Σ|D_S| ≤ 2·n!.
   This is Müller's argument with a different stopping point; compare Godsil–Krasikov–Roditty.
3. So the conjecture is the conjunction of the layers j = n − 1, n, …, about log₂ n! (`LayerTie n j`). Each layer follows
   from the conjecture. Layers above about n·log₂ n are never needed.
4. Bottom layer: trees (`TreeLayer`, `TreeTie`).

**Circularity.** Together the layers are equivalent to the conjecture. A single layer is a consequence of it and
is not known to imply it. That is the difference from the present leaves.

**Wall passed.** Wall 8, in part: the relations use that an edge has no direction. For directed edges they already fail
on two edges (one relation, three oriented trees; compare the 3-cycle with the transitive tournament). Wall 3: a tie of tree
counts does not say G ≅ K. Wall 1 is **not** passed in general, see §3.

**Nearest earlier items.** r14 `t1.md` §6 (GT, no argument for it); r53 (`conj_iff_core_hom`: one top layer, not graded
by edges); r60 (hom system under H1, 74 of 94 at 7 edges); r86 GLUE. The fact that a large enough system of covering relations
decides reconstruction is known: Oliveira–Thatte, arXiv:1301.4121 (abstract).

**First obligation.** `TreeTie` in Lean:
`∀ n, 3 ≤ n → ∀ G K : SimpleGraph (Fin n), Hypomorphic G K → ∀ T, T.IsTree → inj T G = inj T K`.

**Consumer.** `treeDet_reconstructible`, `leaf_of_treeTie` [local]: given `TreeTie`, graphs determined by their
spanning-tree counts are reconstructible, and any leaf reduces to its members with a tree mate. Whether this class meets a
leaf is unknown. It gives **nothing on the two H1 leaves** [derived]: G and its twist have the same equitable
partition with the same parameters, so all tree counts agree there. Only the noH1 leaves could gain.

## 3. The cheapest kill test, run

Relations used: for A, B tied, inj counts of A and B multiply to a sum over covers. If all layers below j are tied, the differences
d_X in layer j satisfy Σ_X d_X · #{S ⊂ E(X) : S ≅ A, X∖S ≅ B} = 0 for all A, B. If only d = 0 solves this (`LayerRigid n j`),
layer j is tied.

| System [script] | Result |
|---|---|
| Trees, n = 4 … 11 | full rank (2, 3, 6, 11, 23, 47, 106, 235), so tied by these relations |
| Trees, **n = 12** | **rank 550 of 551**. All two-block splits used; the kernel vector has integer entries between −2 and 3 on 105 trees and was re-verified over ℤ against all 1822 relations (`recut/tree_primitive_n12.txt`) |
| All connected graphs: n = 5, 6 all layers; n = 7 layers 6–10 | full rank with blocks of ≤ 2 edges |
| Middle layers, count of relations against unknowns | fewer relations than unknowns at n = 18 (ratio 0.83, layer 31), n = 20 (0.68), n = 24 (0.51) |

Reading:
- `LayerRigid 12 11` is contradicted by the witness. "Go up layer by layer with relations of the same total size" cannot
  give `TreeTie` for all n, and cannot give the middle layers from n = 18 on.
- This says nothing against `TreeTie`: the conjecture is known for n ≤ 13 (McKay), so the counts are tied at n = 12
  by something the layer-n−1 relations miss.
- On hypomorphic pairs at n = 12, all differences of tree counts are one unknown number times a fixed vector. That is
  the sharpest form of the bottom layer found so far.
- These are ranks of matrices of trees and small patterns, not a search for counterexamples.

## 4. Next typed step, if funded

Couple the two lowest layers at n = 12: do the relations of total size 12 (551 trees with one repeated edge, plus the connected
unicyclic graphs) exclude the kernel vector?
- If not, inspect why it extends; a pattern for all n would show that counting cannot reach Kocay's conjecture.
- If so, look for the general coupling. The kernel vector lives on trees with 11 edges; the only structure noted
  is that passing to the complement multiplies the difference by (−1)^(n−1), here −1 [derived]. Stark's
  Theorem 3 (arXiv:2509.02604, read through a summary) uses the same relation.

Odds: `TreeTie` for all n by a counting argument about 3 percent; any effect on a noH1 leaf well below 1 percent. As a stand-alone
target it is a published open question since 1982, so "not a restatement" does not mean "easier in practice".
**Recommendation: do not fund a deep line on it for the leaves.** The coupling test is a cheap, separate question.

## Sources

- F. Spier, arXiv:2503.17853, Questions 39 and 40 (read in the PDF text): Kocay's Conj. 5.1, and the stronger question of Ramana,
  Scheinerman and Ullman whether tree homomorphism counts are reconstructible; it cites Gonçalves–Thatte for the obstacle of
  pseudo-similar vertices. Author name from memory of the repo record (`options_algebraic.md`, O10).
- W. L. Kocay, *Some new methods in reconstruction theory*, Combinatorial Mathematics IX (primary not read).
- Oliveira–Thatte, arXiv:1301.4121 (search summary only). Stark, arXiv:2509.02604 (summary of the HTML).
- Yang 1988, Gupta–Mangal–Paliwal 2003, Ramachandran–Monikandan 2009, Aravind–Monikandan arXiv:2601.00620: as recorded in
  `notes/literature/structural_reductions.md`; not re-read.
- Müller 1977; Godsil–Krasikov–Roditty: as recorded in `notes/literature/algebraic_methods.md`.


## Correction after review (r90/review.md)
`padding_embeds` does not generalise `framed_reconstructible`; the conclusions differ. `erasure_no_amplify` covers only maps
that permute the blocks. The n = 12 rank (550 of 551) was confirmed by separate code; it is a script fact.
