# Round 89, angle NOH1: what replaces K = G^Q without integral H1

Nothing checked, nothing submitted. Tags: **[local]** = whole proof, `lake env lean` exit 0, no `sorry`, standard
axioms, not reviewed; **[stmt]** = compiles as a statement only; **[derived]** = my paper argument, unreviewed;
**[script]** = explicit graphs. Read: brief, `open_core.md`, rounds 28-38, 42, 44-47, 53-88, both leaf statements and
their dead ends, r73 NOH1 (sections 0-2, 5), r82 `rung2.md` (sections 0-3), r43 spectral notebook, r28 ideas (algebraic
in full except the end of Idea 3; structural in part), r34 review, r15 t1/t2 (the GT and corank-two parts). Rounds 30
and 82, `fields_menu.md` and `undeepened_lines.md` were read in part. There is no `r78` directory; only the round
report was read.

## 0. Answer

One idea, for one part of the two leaves: **walk corank exactly 2**. It is a side class: by the record it narrows a
counterexample but does not shrink the leaf's difficulty. No idea is offered for corank 3 and above, and none for the
whole of either leaf.

Normal form in the absence of H1 (known, r15 t1 section 7, r34 review; restated): for an aligned hypomorph K, the rows
of Δ = A_K - A_G are orthogonal to the walk space W, so Δ is a symmetric form on W^⊥ with zero diagonal. When
dim W^⊥ = 2 and Δ ≠ 0 it is Δ = a bᵀ + b aᵀ, with a, b in {0, ±1}^V of disjoint supports A = A⁺ ∪ A⁻ and
B = B⁺ ∪ B⁻, |A⁺| = |A⁻| = p, |B⁺| = |B⁻| = q. G joins A⁺ to B⁻ and A⁻ to B⁺ completely and has no edge A⁺B⁺ or A⁻B⁻;
K is the opposite. Call R = V \ (A ∪ B) the hub.

New here: **the card maps are forced too**, and those at all holes in A act on one common graph.

## 1. Idea: corank two, card maps as sign-flipping involutions

**Mechanism.**
1. A_K = U A_G U for the reflections U_a = I - aaᵀ/p and U_b = I - bbᵀ/q. U_b fixes e_x for x outside B, so U_b also
   carries the card G - x to K - x. [derived; uses that span(a, b) = W^⊥ is A_G-invariant]
2. For x in A the vectors 1 and e_x generate everything under A_G. So C = P_xᵀ U_b (P_x any card map at x) commutes
   with the card's matrix and fixes 1, and **C is a symmetric involution**: `commutant_involution` [local, any corank].
3. Hence P_x U_b P_x = U_b. For q ≥ 3 integrality gives P_x² = 1 and P_x b = ±b: `involution_of_reflection` [local].
   Since a restricted to V - x has non-zero sum, the sign is forced: P_x exchanges B⁺ and B⁻ and keeps A⁺ - x, A⁻, R.
4. So all P_x, x in A, restrict to automorphisms of the **same** graph G[R ∪ B], each exchanging B⁺ and B⁻. For p ≥ 3
   the same holds with A and B exchanged.
5. If p, q ≥ 2 all walk profiles in G are distinct [derived], so any isomorphism G → K would be the identity and
   K ≇ G. The goal on this part is a contradiction, not an isomorphism.

If p = 1 or q = 1 then K ≅ G: the two vertices of A have the same neighbours outside B, so swapping them is an
isomorphism [derived].

**First consequence, compiled.** `iso_of_rigid_hub` [local]: if the only automorphism of G[R] is the identity, one card
map of the form in step 4 gives G ≅ K. So in a counterexample with p, q ≥ 3 the hub has a non-trivial involution
for every hole in A and in B. In particular R is non-empty.

**Wall.** 2 and 7. Step 2 alone does not pass wall 2: it also holds for card automorphisms. What is added is that the
maps at 2p different holes are automorphisms of one fixed graph, so they can be composed and compared by name. That is
transport between cards, not separation. Wall 3: "some card map extends" is equivalent to G ≅ K as always;
here it is excluded in advance for p, q ≥ 2, so the target is a contradiction. Wall 8: step 2 uses the symmetry of
A_G, and the form a bᵀ + b aᵀ uses symmetry and the zero diagonal; both fail for tournaments. Finiteness is used
throughout.

**Nearest earlier items.** r15 t1 section 7 and the r34 review have the switch pattern, and stop there. r43 has the walk
reflection for an irreducible non-main polynomial and names "WS" as open. I found neither steps 2-4 nor the hub
statement in what I read.

**First obligation [stmt]**, `CorankTwoCardMaps`:
```lean
∀ n, 3 ≤ n → ∀ G K : SimpleGraph (Fin n), CorankTwo n G →
  (∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) → K ≠ G →
  ∃ a b : Fin n → ℤ, BiSwitch G K a b ∧ ∀ x, a x ≠ 0 → 3 ≤ {v | b v = 1}.ncard → ∀ f, IsCardMap G K x f →
    (∀ v, f (f v) = v) ∧ (∀ v, b (f v) = - b v) ∧ (∀ v, v ≠ x → a (f v) = a v)
```
Its two algebraic cores compile. Missing: the extraction of a, b from ΔW = 0 (row ties are in the checked corank-one
file), the invariance of span(a, b), and the joint cyclicity of 1 and e_x passed to the card.

**Consumer.** `split_corankTwo` [local]: `CorankTwoReconstructible` and reconstruction of `C ∧ ¬CorankTwo` give
reconstruction of any class C, in particular of both noH1 leaf bodies. The remainder would carry "walk corank ≥ 3";
nothing consumes that yet. The bridge to the frozen statements was not written.

**Where on the leaf.** Corank 2 with p, q ≥ 2 has distinct walk profiles, hence trivial automorphism group and
pairwise non-isomorphic cards [derived]. So this is part of the asymmetric, distinct-card half of the leaf, with
¬H1 automatic. It answers the brief's question why "profiles separate all vertices" does not finish: profiles are tied
in the whole graph, but a card map only has to respect profiles of the card, and at x in A it moves all of B.

**What is still open after the first obligation.** The target `CorankTwoReconstructible` [stmt] needs the cards at R
and an argument about the hub. On paper the A-cards alone do not give a contradiction in the hub-group picture: three
points {0, 1, 3} of a 7-gon are chiral under the dihedral group while every two-point subset is not. This is an
analogy for one side of the switch only; I did not build a graph from it. The cases p = 2 or q = 2
(Godsil-McKay size) are not covered by step 3.

**Cheapest kill, run (0.9 s) [script]** `noh1/nonvac.py`, 80 random hub attachments of one designed shape: walk corank
2 occurs for (p, q, |R|) = (3,3,8), (3,3,12), (4,3,10). The instance examined at (3,3,12) has both diameters 2,
24 distinct profiles on 24 vertices, and G ≇ K. So the normal form is not empty and meets the leaf's metric clause. No
card of these pairs agrees, so none is a near-counterexample. The other leaf clauses were not evaluated. A test not run:
is there one graph for which all A- and B-cards agree?

**Odds.** First obligation compiles: 85-90 %. The class closes in a deep budget: about 10-15 %. Effect on either leaf if
it closes: "corank ≥ 3" for a counterexample. Closing a leaf by this line: below 1 %.

## 2. The other routes in the angle

| Route | Part of the leaf | Finding |
|---|---|---|
| Any corank, x with 1 and e_x jointly cyclic | generic asymmetric part | `commutant_involution` still applies: P_x = U_x C_x with C_x a sign choice on the non-main part of the card. U_x then has no fixed small shape, so steps 3-4 have no analogue. No obligation proposed. |
| Profiles separate all vertices | asymmetric | Not sufficient, see section 1; corank 2 is the smallest case where Δ ≠ 0 is not excluded. |
| Fractional isomorphism (GT): hypomorphic ⇒ equal counts of every tree | graphs identified by colour refinement | Would close that part. Already posed in r15 (t1 section 6, t2 section 6); first open case is a spanning caterpillar with two legs. No new argument. |
| Edge deck | all | Wrong direction. Greenwell's theorem gives edge deck ⇒ vertex deck, so equal vertex decks do not give equal edge cards. Lovász and Müller cannot be applied to a hypomorphic pair. |
| Degree-associated deck | all | No gain: the deck already gives the degree of the missing vertex. |
| Closest pair | all | Rounds 30-33 minimised the disagreement of two card maps and found the needed replacement map equivalent to the goal. Minimising instead the number of edges moved at one re-attached vertex gave me no step that uses minimality. |
| Pseudo-similar vertices, repeated cards | repeated-card half | Rounds 35-38 and 45-47: marked-deck statement, no leaf clause applies. Nothing to add; disjoint from section 1 when p, q ≥ 2. |

## 3. Artifacts

- `lean/Recon/Scratch/r89_noh1/CorankTwo.lean`, archived as `noh1/CorankTwo.lean.txt`, log `noh1/CorankTwo.compile.log`.
  Command, from `lean/`: `lake env lean Recon/Scratch/r89_noh1/CorankTwo.lean`; exit 0, two deprecation warnings.
  Imports `Mathlib`, `Recon.Basic`. Whole proofs: `commutant_involution`, `involution_of_reflection`, `iso_of_flip`,
  `iso_of_rigid_hub`, `split_corankTwo`. Statements only: `CorankTwoCardMaps`, `CorankTwoReconstructible`. Not gate-shaped.
- **Next missing lemma:** for all n ≥ 3 and G, K on `Fin n` with `CorankTwo n G`, all same-index cards isomorphic and
  K ≠ G: ∃ a b, `BiSwitch G K a b`, both orthogonal to every walk vector of G.


## Correction after review (r90/review.md)
The (3,3,12) example and its family satisfy the checked `walk_rigid_apex` condition, so none of them is in a noH1 leaf.
