# Round 90, line CLOSE: walk corank two

Nothing checked, nothing submitted. Tags: **[local]** = whole proof, `lake env lean` exit 0, no `sorry`, standard axioms,
unreviewed, and resting on the unreviewed local files `r89_noh1/CorankTwo.lean` and `r90_corank/build/NormalForm.lean`;
**[stmt]** = compiles as a statement only; **[derived]** = my paper argument, unreviewed; **[script]** = explicit graphs
or a SAT run. Notation as in `../r89/noh1.md`: Δ = A_K − A_G = a bᵀ + b aᵀ, supports A, B, hub R, p = |A⁺|, q = |B⁺|.

## 0. Answer

1. The paper claim is right for q ≥ 3 (one wording error, section 1). It is **false for q = 2**: explicit graphs, section 3.
2. The class does not need products of card maps or the hub. **One card map at one hole already gives G ≅ K** [local]:
   a card map at x ∈ A that flips b and keeps a off x extends by x ↦ x. The reason is a weighted degree count with
   weight a (section 2). So for q ≥ 3 the A-holes suffice, one of them; for p ≥ 3 one B-hole. With p, q ≥ 2 this is a
   contradiction: no card at a vertex of A agrees at all (`card_disagree` [local]).
3. `CorankTwoReconstructible` is **reduced** [local] to the case p = q = 2 (`corankTwo_of_residual`). Not closed.
4. In the case p = q = 2 the A-holes do **not** suffice: an explicit pair on 15 vertices has corank 2, K ≇ G and all four
   A-cards agreeing [script, second check]. No B-card and no R-card of it agrees. A second pair has one A-card and one
   B-card agreeing. No pair with all eight A- and B-cards agreeing was found, and for hubs of at most 6 vertices there is
   none [script, SAT, complete only relative to the shape in section 3].
5. Corank ≥ 3: section 5. The first step that fails is the reflection that fixes the hole.

## 1. Check of the claim

- **Alignment.** A hypomorph H comes with a bijection σ; K := H.comap σ has same-index cards and K ≅ H. Done in Lean in
  `corankTwo_of_residual` [local]. The case K = G is trivial.
- **Normal form.** Uses Theorem H (walk vectors tied) from the checked corank-one file; BUILD's `normal_form` [local].
  Rank one is impossible for a symmetric integer matrix with zero diagonal, so Δ ≠ 0 has rank exactly 2.
- **Wording error in r89 step 1.** "A_K = U A_G U for the reflections U_a, U_b" holds for U = U_b alone and for
  U = U_a alone. The product U_a U_b is −1 on W^⊥ and gives back A_G. Only U_b fixes e_x for x ∈ A.
- **Invariance.** A_G a = α a − p b and A_G b = −q a + δ b with α, δ integers (BUILD's `switch_eigen` [local]). On R this
  says every hub vertex has as many neighbours in A⁺ as in A⁻, and the same for B.
- **Reflection in the card.** U_b is block diagonal for e_x ⊕ e_x^⊥ when b(x) = 0, so it carries the padded card matrix
  of G − x to that of K − x. Correct.
- **Joint cyclicity in the card.** For x ∈ A, the vectors 1 and N(x) generate ℚ^{V−x} under A_{G−x}: an invariant
  subspace orthogonal to both, extended by zero, is A_G-invariant, orthogonal to 1 and e_x, hence inside ℚb, hence 0
  because A_G b has the component −q a. Correct; BUILD's `card_cyclic` [local].
- **Integrality.** P U_b P = U_b gives q(P² − 1) = (Pb)(Pᵀb)ᵀ − b bᵀ with right side in [−2, 2]. For q ≥ 3 this forces
  P² = 1 and Pb = ±b. **For q = 2 it does not**: P may be a 4-cycle on B whose square flips b. This case occurs.
- **Sign.** If Pb = b then C = PᵀU_b has C b = −b, so b ⊥ every card walk vector; but b · A_{G−x} 1 = q a(x) ≠ 0. So
  Pb = −b, then C b = b, C fixes A_{G−x} b = −q a′ + δ b, so C a′ = a′ and P a′ = a′. Correct; BUILD's `card_maps`.

## 2. The closing step [local]

`lean/Recon/Scratch/r90_corank/close/Close.lean`, namespace `Recon.Scratch.R90C`.

```lean
theorem iso_of_card_map {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (x : Fin n) (hx : a x ≠ 0) (f : Equiv.Perm (Fin n))
    (hf : IsCardMap G K x f) (hflip : ∀ v, b (f v) = - b v)
    (hkeep : ∀ v, v ≠ x → a (f v) = a v) : Nonempty (G ≃g K)
```

Argument: A_K a = α a + p b. For v ≠ x, (A_K a)(f v) = α a(v) − p b(v) = (A_G a)(v). Both sides are sums of a over
neighbours; the card map matches every term except the one at x. So [f v ~_K x]·a(x) = [v ~_G x]·a(x), and a(x) ≠ 0.
This replaces `iso_of_rigid_hub` of r89: no hypothesis on the hub is needed.

Other whole proofs in the file:

| Name | Content |
|---|---|
| `extend_of_weight` | the same step with no corank hypothesis: weights d on G, d′ on K, non-zero at x, matched off x with their neighbour sums |
| `iso_of_not_two_two` | aligned pair, not (p = 2 and q = 2) ⟹ G ≅ K; uses BUILD's `card_maps`, `iso_of_size_one`, `biSwitch_symm` |
| `corankTwo_of_residual` | `ResidualTwoTwo → CorankTwoReconstructible` (a reduction, not a closure) |
| `not_iso_of_two_two` | p, q ≥ 2 ⟹ K ≇ G. The r89 profile claim, now compiled: an isomorphism fixes every vertex |
| `card_disagree` | p ≥ 2, q ≥ 3, x ∈ A ⟹ G − x ≇ K − x |
| `residual_iff` | the residual with conclusion G ≅ K is equivalent to the residual with conclusion `False` |

Walls: symmetry of A_G is used in the invariance of span(a, b) and in the commutant step; both fail for tournaments.
Finiteness throughout. Nothing here is separation of cards; it is one transported identity.

## 3. The residual p = q = 2

**Shape of a card map at x ∈ A when q = 2 [derived].** Either f² = 1 and b∘f = −b, and then G ≅ K by section 2, which
`not_iso_of_two_two` excludes; or
- f is a 4-cycle ρ on B with ρ² the flip of b, and an involution off B;
- with c := b∘f⁻¹ (a second ±1 vector on B, orthogonal to b and 1): C b = c, hence A_{G−x} c = δ c − 2 (a′∘f); the left
  side vanishes on A − x, so **f maps A − x into the hub**, onto a 3-set R_x;
- R_x is exactly the set of hub vertices whose two B-neighbours are not opposite on the 4-cycle; the rest of the hub
  sees ∅, B or an opposite pair.

Next obligation, **[stmt]** `TwoTwoCardMaps` in `Close.lean`: for p ≥ 2, q = 2, x ∈ A and every card map f at x:
f(f v) = v off B; b(f v) ≠ 0 and b(f(f v)) = −b(v) on B; a(f v) = 0 = b(f v) for v ∈ A − x. Its proof needs BUILD's
`card_maps` reworked at the integrality step (the case analysis above); the rest of that proof is unchanged.

**Explicit pairs [script].** Vertices A⁺ = 0,1; A⁻ = 2,3; B⁺ = 4,5; B⁻ = 6,7; hub from 8. Found by `close/ab_cards.py`
(SAT, python-sat in a scratch virtualenv), checked by the separately written `close/verify_witness.py` (sympy exact
rank, VF2): corank 2, a and b orthogonal to all walk vectors, K has the same walk vectors, all profiles distinct,
Aut(G) trivial, K ≇ G.

| File | n | cards that agree | 
|---|---|---|
| `close/witness_A4_m7.txt` | 15 | all four of A; none of B, none of R |
| `close/witness_AB_m8.txt` | 16 | vertex 0 of A and vertex 4 of B |
| `close/witness_A1_m5.txt` | 13 | vertex 0 of A and hub vertex 11 |

In each, the cards of G that do not agree have no isomorphic card of K at any index. So these are not counterexamples
to anything; they show that for p = q = 2 the cards at A alone do not close the class, and that the hypothesis
`3 ≤ |B⁺|` in `card_maps` cannot be dropped.

**Composites [derived, confirmed on the 15-vertex pair by `close/pi12_check.py`].** For two holes x, x′ ∈ A with the same
rotation up to inverse, f_{x′}⁻¹ f_x completed by x ↦ x′ is an isomorphism G − r → G − r̃ for hub vertices r, r̃ (the
weight a extends it over x). Cards of a corank-two graph with p, q ≥ 2 are pairwise non-isomorphic, so r = r̃: it is an
automorphism of the card G − r. Same sign: it fixes B pointwise. Opposite sign: it flips a and b. It never extends to G.

**All eight holes [script].** `ab_cards.py m --exotic --cegar` imposes the shape above at all eight holes of A ∪ B and
forbids every automorphism found so far. For hub sizes 3, 4, 5, 6 it ends UNSAT after four solutions
(`close/cegar_all8_m*.log`): every such graph has a non-trivial automorphism, so none has corank 2. Hub size 7 and 8 did
not finish in 60 s; sizes 9 and 10 gave only symmetric solutions among 150 each (not exhaustive). Three holes already
behave this way: two A-vertices of the same sign and one B-vertex, hub sizes 5 and 6, UNSAT after four solutions
(`close/cegar_h014_m*.log`). Two holes do
not: see the table. The runs depend on the shape, which is [derived].

**Candidate lemma for the residual (not proved).** p = q = 2, corank 2, K ≠ G: there are no card maps at x₁, x₂ ∈ A of
the same sign together with one at y ∈ B. Sketch, with the gap marked:
1. π := f_{x₂}⁻¹ f_{x₁} ∪ {x₁ ↦ x₂} is an automorphism of G − r⁺, r⁺ the common image of the mate; it fixes B pointwise.
2. ψ := h π h⁻¹ with h the card map at y is an automorphism of K − {y, h(r⁺)}.
3. **Gap:** R^y := h(B − y) equals R_x, h(r⁺) ∈ B has the sign opposite to y, and π exchanges the two vertices of A⁻.
   For hub sizes 6 and 8 each negation is UNSAT [script] (`close/force_F1a`, `F1b`, `F2`, `F3_m*.log`). On paper I have only: if π
   exchanges the two vertices of A⁻ then r⁺ ∈ R^y with a preimage of sign opposite to y (π maps the two arcs of A to
   each other and R^y has 2 + 1 vertices of the two arc types).
4. Given 3, ψ extends over {y, h(r⁺)} by the transposition: the weight b gives the difference of the two adjacencies
   and the weight c gives their sum. The result is a non-trivial automorphism of K, which `not_iso_of_two_two`'s
   argument excludes.

A second gap: the four A-holes may use two different rotation classes when G[B] is empty or complete; not examined.

## 4. Cards at R

- For r ∈ R both reflections fix e_r and span(a, b) stays invariant and orthogonal to 1 in the card. So 1 and e_r are
  **not** jointly cyclic, the commutant step gives nothing, and (G − r, K − r) is again a switch pair with tied walk
  vectors [derived].
- By the profile argument applied to the card: G − r ≅ K − r forces two vertices of G − r with equal walk profiles
  [derived, not compiled; `not_iso_of_two_two` is stated for corank two only].
- For p ≥ 3 or q ≥ 3 the R-cards are not needed. For p = q = 2 they were not needed up to hub size 6, and I have no
  argument that uses them.

## 5. Corank three and more

- Rows of Δ lie in W^⊥ and rank Δ ≤ corank; nothing more (r15 t1 §7). The form a bᵀ + b aᵀ holds exactly when
  rank Δ = 2, whatever the corank; but then span(a, b) need not be A_G-invariant.
- **First failure: the reflection.** One needs a rational orthogonal U, identity on W, with U A_G U = A_K and
  U e_x = e_x. In corank 2 the projection of e_x to W^⊥ lies on ℚa, and U_b fixes a because the supports are disjoint,
  which comes from the zero diagonal in rank 2. In corank c the candidates on W^⊥ form a finite set when the
  eigenvalues there are simple, they need not be rational, and none need fix the projection of e_x.
- **Second failure: integrality.** It used that U − 1 has rank one with entries b_i b_j / q.
- **What survives.** `commutant_involution` (r89, any corank) once some U is available at a hole with joint cyclicity,
  and `extend_of_weight` (any corank): a card map extends as soon as one weight non-zero at the hole is transported
  with its neighbour sums. In corank ≥ 3 nothing known forces a card map to transport any vector of W^⊥.
- One class does survive as a statement: rank Δ = 2, span(a, b) invariant, 1 and e_x jointly cyclic at some x ∈ A,
  q ≥ 3. The proofs of sections 1-2 use corank two only through these three facts [derived, not compiled].

## 6. Artifacts

- Lean: `lean/Recon/Scratch/r90_corank/close/Close.lean` (352 lines), archived as `close/Close.lean.txt`, log
  `close/Close.compile.log`. From `lean/`: `lake env lean Recon/Scratch/r90_corank/close/Close.lean`, exit 0, axioms
  `propext`, `Classical.choice`, `Quot.sound` for all seven theorems. Imports `Mathlib`, `Recon.Basic`,
  `Recon.Scratch.r89_noh1.CorankTwo`, `Recon.Scratch.r90_corank.build.NormalForm`; the last needs the hand-made olean
  (`lake env lean -o .lake/build/lib/lean/Recon/Scratch/r90_corank/build/NormalForm.olean Recon/Scratch/r90_corank/build/NormalForm.lean`).
  Statements only: `ResidualTwoTwo`, `ResidualTwoTwoFalse`, `TwoTwoCardMaps`. Not gate-shaped.
- Scripts in `close/`: `ab_cards.py` (search; options `--exotic --cegar --holes --force --pinA --pinB --noflip --split`),
  `verify_witness.py`, `shape_check.py`, `pi12_check.py`, with logs `*.verify.log`, `cegar_all8_m*.log`,
  `shape_check.log`, `pi12_check.log`. Each run under a minute.
- **Next missing lemma, fully quantified:** `ResidualTwoTwoFalse` in `Close.lean`: for n ≥ 3 and G, K on `Fin n` with
  `CorankTwo n G`, all same-index cards isomorphic, K ≠ G, and any a, b with `BiSwitch G K a b`, both walk-orthogonal,
  |A⁺| = |B⁺| = 2: `False`. First step towards it: `TwoTwoCardMaps` [stmt].
