# Formal handoff: exotic involutions at τ-fixed vertices (sitting r24_1, holder carrier-deep)

Status: **local compilation only**. Nothing here is checked; nothing was submitted to the gate.
No new root was proposed.

## Artifact

- Draft: `lean/Recon/Scratch/<step>/deep_exotic_moves_neighbourhood_r24_1.lean`
  (`<step>` = `conj_kelly_ulam__…__phantom_and_mate__walk_degenerate`), 823 lines.
- Imports: `Mathlib`, `Recon.Basic` only. No checked `Recon.Checked.*` import: the two helpers
  `orbitwise` and `fixed_count` are private in the checked
  `L_found_orbitwise_involution_rigidity` (status checked on main), so they are copied verbatim.
- Command: `cd lean && lake env lean Recon/Scratch/<step>/deep_exotic_moves_neighbourhood_r24_1.lean`
- Output (2026-12-11): exit 0, no errors, no warnings. `#print axioms` for every theorem below
  lists only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
- Fidelity check: a scratch file that concatenates this draft with the namespace of
  `carrier_targets.lean` compiles
  `example : CarrierTargets.ExoticMovesNeighbourhood := …exotic_moves_neighbourhood` and
  `example : CarrierTargets.CarrierDichotomy := …carrier_dichotomy` (exit 0).

## Complete proofs (all compile)

Namespace prefix `Recon.Scratch.`; `C x` abbreviates `({x}ᶜ : Set (Fin n))`.

1. `ExoticMovesNeighbourhood.exotic_moves_neighbourhood` — **the assigned obligation (Line B),
   exact type as assigned**: `∀ n G τ, Involutive τ → (τ ∈ Aut G) → CO(G) → ∀ x, τ x = x →
   ∀ w : card G x ≃g card G x, Involutive w → (w commutes with τ) → (fixed count of w = fixed
   count of τ on the card) → (∀ v, G.Adj x v ↔ G.Adj x (w v)) → ∀ v, (w v).1 = τ v.1`.
   The hypotheses `Involutive w`, `Involutive τ` and `τ ∈ Aut G` are not used.
   Helpers: `extPerm`, `extIso` (extend a card automorphism preserving `N(x)` to `G`).
2. Profile lemmas: `exotic_moves_nbhd` (contrapositive of 1), `exotic_moves_an_orbit`
   (no CO: an exotic map sends some `v` outside `{v, τ v}`), `exotic_count`
   (`#{v : w v = v ∧ τ v ≠ v} = #{v : τ v = v ∧ w v ≠ v}`, vertex form of C1.14 (c)),
   `second_extension` (`G' := G.comap p.symm`: same card at `x`, τ-symmetric,
   `G'.Adj x (w v) ↔ G.Adj x v`, and a τ-equivariant `e : G ≃g G'` with `e x = x`, `e = w` on the card).
3. `DihedralCore.dihedral_core`: for involutions `τ θ` of a finite group, either
   `∃ κ, κ θ κ⁻¹ = τ`, or `∃ w κ, w² = 1 ∧ wτ = τw ∧ w ≠ τ ∧ (w = κτκ⁻¹ ∨ w = κθκ⁻¹)`.
   Witness `w = ρ^(r/2) τ`, `ρ = τθ`, `r = orderOf ρ`.
4. `CarrierDichotomy.carrier_dichotomy` — **Line A, exact type of
   `CarrierTargets.CarrierDichotomy`**, and the stronger `carrier_trichotomy`: in the exotic case
   additionally `(∃ g : card K x ≃g card G x, g τ = w g) ∨ (∃ κ : card G x ≃g card G x, κ τ = w κ)`.
   (A sibling sitting has its own Line A draft `deep_carrier_dichotomy_r24_1.lean`; this copy only
   makes the present file self-contained.)
5. `CarrierDichotomy.carrier_or_exotic_profile`: A and B composed. Under CO(G), at fixed `x`
   with `K - x ≅ G - x`: a carrier, or an involution `w` of `G - x` commuting with τ with
   `∃ v, ¬(G.Adj x v ↔ G.Adj x (w v))`, `∃ v, w v ∉ {v, τ v}`, the count of 2, and the
   trichotomy tail of 4.
6. Rigid-pair regime (vertex form of `Aut(𝔾_I) = 1`; hypothesis `PairCO`: every permutation that
   fixes each τ-fixed vertex, commutes with τ and preserves adjacency between non-fixed vertices
   is orbitwise):
   - `PairPart.pair_part_orbitwise`: every τ-commuting automorphism of `G - x` maps each non-fixed
     `v` into `{v, τ v}`.
   - `PairPart.exotic_moves_fixed_vertex`: an exotic `w` has `f ≠ x` with `τ f = f`, `w f ≠ f`,
     `τ (w f) = w f`. No CO(G) needed.
   - `PairPart.carrier_of_pair_rigid_of_le_two_fixed`: `PairCO` and `#Fix τ ≤ 2` give a carrier
     at every τ-fixed `x`.
   - `PairPart.carrier_of_pair_rigid_connected : CarrierOfPairRigidConnected`: `PairCO`,
     connectivity of the matching graph `M` in cut form
     (`∀ S, (∀ a ∈ S, τ a ≠ a) → (∀ a ∈ S, τ a ∈ S) → S.Nonempty → (∃ b, τ b ≠ b ∧ b ∉ S) →
     ∃ a ∈ S, ∃ b, τ b ≠ b ∧ b ∉ S ∧ ¬(G.Adj a b ↔ G.Adj a (τ b))`) and
     `{v | τ v = v}.ncard ≤ {v | τ v ≠ v}.ncard` give a carrier at every τ-fixed `x`, for every
     τ-symmetric `K` with `K - x ≅ G - x`. This is the carrier premise of the special case of
     C1.15 (`|F| ≤ 2|I|`). It uses neither H1 nor CO(G) nor `K = G^Q`.
7. `PairPart.pairRigidConnectedReconstruct_of_gluing :
   GluingAtFixed → PairRigidConnectedReconstruct`: an implication between two candidate Props
   (see below). It proves neither.

## What this pins (the exact obstruction)

No carrier at a τ-fixed `x` forces an involution `w ∈ Aut(G - x)`, `wτ = τw`, `w ≠ τ`,
`#Fix w = #Fix τ`, that is the image of τ under a card map `K - x → G - x` or under an
automorphism of `G - x`. Under CO(G) it moves `N(x)`. Under `PairCO` it preserves every pair and
moves `#{pair vertices it fixes} ≥ 2` τ-fixed vertices, so `|F| ≥ 3`.

Not formalized, so UNVERIFIED here: the equivalence of `PairCO` with `Aut(𝔾_I) = 1` (notebook
C1.11 (b)), Fact L (carrier ⟹ twist-carrying automorphism) and the gluing theorems C1.12 / C1.15.
These remain sketches. The exotic case is excluded only under `PairCO` with `|F| ≤ 2`, or with
`M` connected and `|F| ≤ 2|I|` (item 6). It is **not** excluded otherwise.

## Next obligation (statement elaborates; proof not written)

`PairPart.GluingAtFixed` (a `def … : Prop` in the draft, fully quantified):

```lean
∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
  (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) →
  (∀ a b, τ a = a → (K.Adj a b ↔ G.Adj a b)) →
  (∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
      (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
      ∀ v, g v = v ∨ g v = τ v) →
  (∃ x y, x ≠ y ∧ τ x = x ∧ τ y = y) →
  (∀ x : Fin n, τ x = x → ∃ g : Recon.card K x ≃g Recon.card G x,
      ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1) →
  Nonempty (K ≃g G)
```

Consumer: `PairRigidConnectedReconstruct` (vertex form of the special case of C1.15 with
conclusion `K ≅ G`); the implication is item 7. Downstream it is meant to replace the paper
gluing C1.12 / C1.15 in the rigid-pair regime. Whether the step's frozen statement can consume
it is not examined here.

Sketch of a proof (paper only, UNVERIFIED, not reviewed): with `P` the non-fixed vertices and
`c(f) := N_G(f) ∩ P` for fixed `f`, each carrier `g_x` restricts to a τ-equivariant
`γ_x : K[P] ≅ G[P]` and permutes `F ∖ x` with `c(g_x f) = γ_x(c f)` (uses the agreement
hypothesis). `γ_y γ_x⁻¹` is orbitwise by `PairCO`, so `Γ A := γ_x(A)` does not depend on `x` for
τ-closed `A`. With `m(A) := #{f : c f = A}`: `m(A) − [c x = A] = m(ΓA) − [c x = ΓA]` for every
fixed `x`. If `Γ(c x₀) ≠ c x₀` then `m(Γ(c x₀)) = m(c x₀) − 1`; a fixed `x₁` of colour
`Γ(c x₀)` gives the reverse inequality, and if there is none a second fixed `y ≠ x₀` gives
`c(g_y x₀) = Γ(c x₀)`. So `Γ` fixes every colour, and `γ_x ∪ id_F : K → G` is an isomorphism.
No H1 is used. Expected Lean cost: the restriction of card maps to `P`, and the counting of
colour classes with `Set.ncard`.

Open after that: the regime `|F| > 2|I|` or `M` disconnected, where the exotic involution is not
excluded. The formal entry point is the tail of `carrier_trichotomy` (τ ↦ w under a card map or
under an automorphism of `G - x`) together with `exotic_moves_fixed_vertex` and `exotic_count`.
