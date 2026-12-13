import Mathlib
import Recon.Basic

/-!
Round 28b scratch draft (holder: gluing builder). Local compilation only; nothing here is checked.

Lines up to `end Recon.Scratch.PairPart` (first occurrence) are copied VERBATIM from
`lean/Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate/deep_exotic_moves_neighbourhood_r24_1.lean`
(lines 3-811; sitting r24_1, holder carrier-deep), including the statement of
`PairPart.GluingAtFixed` (def unchanged) and the consumer `pairRigidConnectedReconstruct_of_gluing`.
The new material is the second `namespace Recon.Scratch.PairPart` block at the end:
a complete proof `gluing_at_fixed : GluingAtFixed` and the consumer
`pair_rigid_connected_reconstruct : PairRigidConnectedReconstruct`.
-/

/-!
Scratch, deep sitting r24_1 (holder carrier-deep). Line B of `carrier_targets.lean`.

`exotic_moves_neighbourhood`: under CO(G) (every automorphism of G commuting with the
involution τ preserves each τ-orbit), an automorphism `w` of the card `G - x` at a τ-fixed
vertex `x` that commutes with τ, has as many fixed points as τ has on the card, and preserves
the neighbourhood of `x`, equals τ on the card.

Local compilation only. Nothing here is a checked result.
-/

namespace Recon.Scratch.ExoticMovesNeighbourhood

open SimpleGraph

abbrev fixSet {A : Type} (f : A → A) : Set A := {a | f a = a}

/-- Copied verbatim from the checked proof file `L_found_orbitwise_involution_rigidity`
(a private helper there, so it cannot be imported). -/
lemma orbitwise {A : Type} [Finite A] {t k : A → A}
    (hk : ∀ a, k a = a ∨ k a = t a) :
    (fixSet t).ncard ≤ (fixSet k).ncard ∧
      ((fixSet k).ncard = (fixSet t).ncard → ∀ a, k a = t a) := by
  have sub : fixSet t ⊆ fixSet k := by
    intro a ha
    exact (hk a).elim id (fun h => h.trans ha)
  refine ⟨Set.ncard_le_ncard sub, fun he => ?_⟩
  have hs := Set.eq_of_subset_of_ncard_le sub he.le
  intro a
  rcases hk a with ha | ha
  · have h : a ∈ fixSet t := hs.symm ▸ (show a ∈ fixSet k from ha)
    exact ha.trans h.symm
  · exact ha

/-- Extend a self-map of `{x}ᶜ` to the whole vertex set by fixing `x`. -/
def extFun {V : Type} [DecidableEq V] (x : V) (w : ({x}ᶜ : Set V) → ({x}ᶜ : Set V)) (v : V) : V :=
  if h : v = x then x else (w ⟨v, h⟩).1

lemma extFun_self {V : Type} [DecidableEq V] (x : V) (w : ({x}ᶜ : Set V) → ({x}ᶜ : Set V)) :
    extFun x w x = x := by simp [extFun]

lemma extFun_ne {V : Type} [DecidableEq V] (x : V) (w : ({x}ᶜ : Set V) → ({x}ᶜ : Set V))
    (v : V) (h : v ≠ x) : extFun x w v = (w ⟨v, h⟩).1 := by simp [extFun, h]

lemma extFun_coe {V : Type} [DecidableEq V] (x : V) (w : ({x}ᶜ : Set V) → ({x}ᶜ : Set V))
    (v : ({x}ᶜ : Set V)) : extFun x w v.1 = (w v).1 := extFun_ne x w v.1 v.2

/-- Extend a permutation of `{x}ᶜ` to a permutation of the whole vertex set fixing `x`. -/
def extPerm {V : Type} [DecidableEq V] (x : V) (w : Equiv.Perm ({x}ᶜ : Set V)) : Equiv.Perm V where
  toFun := extFun x w
  invFun := extFun x w.symm
  left_inv := by
    intro v
    by_cases h : v = x
    · rw [h, extFun_self, extFun_self]
    · rw [extFun_ne x w v h, extFun_coe, Equiv.symm_apply_apply]
  right_inv := by
    intro v
    by_cases h : v = x
    · rw [h, extFun_self, extFun_self]
    · rw [extFun_ne x w.symm v h, extFun_coe, Equiv.apply_symm_apply]

/-- An automorphism of the card `G - x` that preserves the neighbourhood of `x` extends to an
automorphism of `G` fixing `x`. -/
def extIso {V : Type} [DecidableEq V] (G : SimpleGraph V) (x : V)
    (w : Recon.card G x ≃g Recon.card G x)
    (hN : ∀ v : ({x}ᶜ : Set V), G.Adj x v.1 ↔ G.Adj x (w v).1) : G ≃g G where
  toEquiv := extPerm x w.toEquiv
  map_rel_iff' := by
    intro a b
    change G.Adj (extFun x w a) (extFun x w b) ↔ G.Adj a b
    by_cases ha : a = x
    · by_cases hb : b = x
      · rw [ha, hb, extFun_self]
      · rw [ha, extFun_self, extFun_ne x w b hb]
        exact (hN ⟨b, hb⟩).symm
    · by_cases hb : b = x
      · rw [hb, extFun_self, extFun_ne x w a ha, G.adj_comm, G.adj_comm a x]
        exact (hN ⟨a, ha⟩).symm
      · rw [extFun_ne x w a ha, extFun_ne x w b hb]
        exact w.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

lemma extIso_self {V : Type} [DecidableEq V] (G : SimpleGraph V) (x : V)
    (w : Recon.card G x ≃g Recon.card G x)
    (hN : ∀ v : ({x}ᶜ : Set V), G.Adj x v.1 ↔ G.Adj x (w v).1) :
    extIso G x w hN x = x := extFun_self x w

lemma extIso_coe {V : Type} [DecidableEq V] (G : SimpleGraph V) (x : V)
    (w : Recon.card G x ≃g Recon.card G x)
    (hN : ∀ v : ({x}ᶜ : Set V), G.Adj x v.1 ↔ G.Adj x (w v).1) (v : ({x}ᶜ : Set V)) :
    extIso G x w hN v.1 = (w v).1 := extFun_coe x w v

/-- Line B (`CarrierTargets.ExoticMovesNeighbourhood`), complete proof. The hypothesis that `w`
is an involution and the hypothesis that τ is an automorphism of `G` are not used. -/
theorem exotic_moves_neighbourhood :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) →
    (∀ g : G ≃g G, (∀ v, g (τ v) = τ (g v)) → ∀ v, g v = v ∨ g v = τ v) →
    ∀ x : Fin n, τ x = x →
    ∀ w : Recon.card G x ≃g Recon.card G x, Function.Involutive w →
      (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) →
      {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard →
      (∀ v : ({x}ᶜ : Set (Fin n)), G.Adj x v.1 ↔ G.Adj x (w v).1) →
      ∀ v : ({x}ᶜ : Set (Fin n)), (w v).1 = τ v.1 := by
  intro n G τ _hτ _hG hCO x hx w _hw heq hcount hN
  have hcomm : ∀ v, extIso G x w hN (τ v) = τ (extIso G x w hN v) := by
    intro v
    by_cases hv : v = x
    · rw [hv, hx, extIso_self, hx]
    · have hτv : τ v ≠ x := fun h => hv (τ.injective (h.trans hx.symm))
      rw [extIso_coe G x w hN ⟨τ v, hτv⟩, extIso_coe G x w hN ⟨v, hv⟩]
      exact heq ⟨v, hv⟩ ⟨τ v, hτv⟩ rfl
  have horb := hCO (extIso G x w hN) hcomm
  let t : ({x}ᶜ : Set (Fin n)) → ({x}ᶜ : Set (Fin n)) :=
    fun v => ⟨τ v.1, fun (h : τ v.1 = x) => v.2 (τ.injective (h.trans hx.symm))⟩
  have hk : ∀ a : ({x}ᶜ : Set (Fin n)), w a = a ∨ w a = t a := by
    intro a
    rcases horb a.1 with h | h
    · exact Or.inl (Subtype.ext ((extIso_coe G x w hN a).symm.trans h))
    · exact Or.inr (Subtype.ext ((extIso_coe G x w hN a).symm.trans h))
  have hfix : fixSet t = {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1} := by
    ext v
    exact Subtype.ext_iff
  have hall := (orbitwise hk).2 (hcount.trans (congrArg Set.ncard hfix.symm))
  intro v
  exact congrArg Subtype.val (hall v)

/-- The same statement as an inhabitant of the elaborated target Prop, restated here so that the
file does not depend on the statement-only probe `carrier_targets.lean`. -/
def LineB : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) →
    (∀ g : G ≃g G, (∀ v, g (τ v) = τ (g v)) → ∀ v, g v = v ∨ g v = τ v) →
    ∀ x : Fin n, τ x = x →
    ∀ w : Recon.card G x ≃g Recon.card G x, Function.Involutive w →
      (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) →
      {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard →
      (∀ v : ({x}ᶜ : Set (Fin n)), G.Adj x v.1 ↔ G.Adj x (w v).1) →
      ∀ v : ({x}ᶜ : Set (Fin n)), (w v).1 = τ v.1

theorem lineB_holds : LineB := exotic_moves_neighbourhood


/-! ## The exotic profile at a τ-fixed vertex

An *exotic* self-map of the card `G - x` has the fixed count of τ on the card but differs from τ
somewhere. The three statements below pin what such a map must look like. -/

/-- Profile (i), contrapositive of Line B: under CO(G) an exotic automorphism of the card at a
τ-fixed vertex `x` that commutes with τ does not preserve the neighbourhood of `x`. -/
theorem exotic_moves_nbhd :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) →
    (∀ g : G ≃g G, (∀ v, g (τ v) = τ (g v)) → ∀ v, g v = v ∨ g v = τ v) →
    ∀ x : Fin n, τ x = x →
    ∀ w : Recon.card G x ≃g Recon.card G x, Function.Involutive w →
      (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) →
      {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard →
      (∃ v : ({x}ᶜ : Set (Fin n)), (w v).1 ≠ τ v.1) →
      ∃ v : ({x}ᶜ : Set (Fin n)), ¬ (G.Adj x v.1 ↔ G.Adj x (w v).1) := by
  intro n G τ hτ hG hCO x hx w hw heq hcount hex
  by_contra hno
  obtain ⟨v, hv⟩ := hex
  refine hv (exotic_moves_neighbourhood n G τ hτ hG hCO x hx w hw heq hcount (fun u => ?_) v)
  by_contra hu
  exact hno ⟨u, hu⟩

/-- Profile (ii), no CO needed: an exotic self-map of the card moves some vertex out of its
τ-orbit (its quotient map β is not the identity). -/
theorem exotic_moves_an_orbit :
    ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)) (x : Fin n), τ x = x →
    ∀ w : ({x}ᶜ : Set (Fin n)) → ({x}ᶜ : Set (Fin n)),
      {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard →
      (∃ v : ({x}ᶜ : Set (Fin n)), (w v).1 ≠ τ v.1) →
      ∃ v : ({x}ᶜ : Set (Fin n)), (w v).1 ≠ v.1 ∧ (w v).1 ≠ τ v.1 := by
  intro n τ x hx w hcount hex
  by_contra hno
  let t : ({x}ᶜ : Set (Fin n)) → ({x}ᶜ : Set (Fin n)) :=
    fun v => ⟨τ v.1, fun (h : τ v.1 = x) => v.2 (τ.injective (h.trans hx.symm))⟩
  have hk : ∀ a : ({x}ᶜ : Set (Fin n)), w a = a ∨ w a = t a := by
    intro a
    by_cases h1 : (w a).1 = a.1
    · exact Or.inl (Subtype.ext h1)
    · by_cases h2 : (w a).1 = τ a.1
      · exact Or.inr (Subtype.ext h2)
      · exact (hno ⟨a, h1, h2⟩).elim
  have hfix : fixSet t = {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1} := by
    ext v
    exact Subtype.ext_iff
  have hall := (orbitwise hk).2 (hcount.trans (congrArg Set.ncard hfix.symm))
  obtain ⟨v, hv⟩ := hex
  exact hv (congrArg Subtype.val (hall v))

/-- Profile (iii), the count of C1.14 (c) in vertex form: for a self-map of the card with the
fixed count of τ, the vertices in τ-pairs that it fixes are as many as the τ-fixed vertices
that it moves. -/
theorem exotic_count :
    ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)) (x : Fin n)
      (w : ({x}ᶜ : Set (Fin n)) → ({x}ᶜ : Set (Fin n))),
      {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard →
      {v : ({x}ᶜ : Set (Fin n)) | w v = v ∧ τ v.1 ≠ v.1}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1 ∧ w v ≠ v}.ncard := by
  intro n τ x w hcount
  exact (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (Set.toFinite _) (Set.toFinite _)).mp
    hcount

/-- The second extension: an automorphism `w` of the card `G - x` commuting with τ re-attaches
`x` to `w (N(x))`. The result `G'` has the same card at `x`, is τ-symmetric, and is isomorphic
to `G` by a τ-equivariant map that fixes `x` and is `w` on the card. -/
theorem second_extension :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)),
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) →
    ∀ x : Fin n, τ x = x →
    ∀ w : Recon.card G x ≃g Recon.card G x,
      (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) →
      ∃ (G' : SimpleGraph (Fin n)) (e : G ≃g G'),
        e x = x ∧ (∀ v : ({x}ᶜ : Set (Fin n)), e v.1 = (w v).1) ∧
        (∀ v, e (τ v) = τ (e v)) ∧
        (∀ a b, G'.Adj (τ a) (τ b) ↔ G'.Adj a b) ∧
        (∀ a b : ({x}ᶜ : Set (Fin n)), G'.Adj a.1 b.1 ↔ G.Adj a.1 b.1) ∧
        (∀ v : ({x}ᶜ : Set (Fin n)), G'.Adj x (w v).1 ↔ G.Adj x v.1) := by
  intro n G τ hG x hx w heq
  let p : Equiv.Perm (Fin n) := extPerm x w.toEquiv
  have hp_self : p x = x := extFun_self x w
  have hp_coe : ∀ v : ({x}ᶜ : Set (Fin n)), p v.1 = (w v).1 := fun v => extFun_coe x w v
  have hps_self : p.symm x = x := extFun_self x w.symm
  have hps_coe : ∀ v : ({x}ᶜ : Set (Fin n)), p.symm v.1 = (w.symm v).1 :=
    fun v => extFun_coe x w.symm v
  have hcomm : ∀ v, p (τ v) = τ (p v) := by
    intro v
    by_cases hv : v = x
    · rw [hv, hx, hp_self, hx]
    · have hτv : τ v ≠ x := fun h => hv (τ.injective (h.trans hx.symm))
      rw [hp_coe ⟨τ v, hτv⟩, hp_coe ⟨v, hv⟩]
      exact heq ⟨v, hv⟩ ⟨τ v, hτv⟩ rfl
  have hcomm' : ∀ v, p.symm (τ v) = τ (p.symm v) := by
    intro v
    apply p.injective
    rw [Equiv.apply_symm_apply, hcomm, Equiv.apply_symm_apply]
  refine ⟨G.comap p.symm, ⟨p, ?_⟩, hp_self, hp_coe, hcomm, ?_, ?_, ?_⟩
  · intro a b
    change G.Adj (p.symm (p a)) (p.symm (p b)) ↔ G.Adj a b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro a b
    change G.Adj (p.symm (τ a)) (p.symm (τ b)) ↔ G.Adj (p.symm a) (p.symm b)
    rw [hcomm', hcomm']
    exact hG _ _
  · intro a b
    change G.Adj (p.symm a.1) (p.symm b.1) ↔ G.Adj a.1 b.1
    rw [hps_coe, hps_coe]
    exact w.symm.map_rel_iff (a := a) (b := b)
  · intro v
    change G.Adj (p.symm x) (p.symm (w v).1) ↔ G.Adj x v.1
    rw [hps_self, hps_coe, RelIso.symm_apply_apply]

end Recon.Scratch.ExoticMovesNeighbourhood

namespace Recon.Scratch.DihedralCore

/-- Two involutions `τ`, `θ` of a finite group: either they are conjugate, or there is an
involution `w ≠ τ` commuting with `τ` that is conjugate to `τ` or to `θ`. The witnesses are
powers of `ρ = τ θ`: `w = ρ ^ (r / 2) * τ` for `r = orderOf ρ` even. -/
theorem dihedral_core {Γ : Type} [Group Γ] [Finite Γ] (τ θ : Γ) (hτ : τ * τ = 1)
    (hθ : θ * θ = 1) :
    (∃ κ : Γ, κ * θ * κ⁻¹ = τ) ∨
    (∃ w κ : Γ, w * w = 1 ∧ w * τ = τ * w ∧ w ≠ τ ∧ (w = κ * τ * κ⁻¹ ∨ w = κ * θ * κ⁻¹)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Γ, ρ = τ * θ := ⟨_, rfl⟩
  have hρθ : ρ * θ = τ := by rw [hρ, mul_assoc, hθ, mul_one]
  have hτρ : τ * ρ = θ := by rw [hρ, ← mul_assoc, hτ, one_mul]
  have hK1 : τ * ρ * τ = ρ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [hτρ, ← mul_assoc, hρθ, hτ]
  have hK : ∀ k : ℕ, τ * ρ ^ k * τ = (ρ ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => simp [hτ]
    | succ k ih =>
      have h1 : τ * ρ ^ (k + 1) * τ = (τ * ρ ^ k * τ) * (τ * ρ * τ) := by
        rw [pow_succ]
        simp only [mul_assoc]
        rw [← mul_assoc τ τ, hτ, one_mul]
      rw [h1, ih, hK1, ← mul_inv_rev, ← pow_succ']
  have hC : ∀ k : ℕ, τ * ρ ^ k = (ρ ^ k)⁻¹ * τ := by
    intro k
    calc τ * ρ ^ k = τ * ρ ^ k * τ * τ := by rw [mul_assoc (τ * ρ ^ k), hτ, mul_one]
      _ = (ρ ^ k)⁻¹ * τ := by rw [hK]
  have hr : ρ ^ orderOf ρ = 1 := pow_orderOf_eq_one ρ
  have hpos : 0 < orderOf ρ := orderOf_pos ρ
  rcases Nat.even_or_odd' (orderOf ρ) with ⟨m, hm | hm⟩
  · -- even order: the exotic involution `ρ ^ m * τ`
    right
    have hm0 : m ≠ 0 := by omega
    have hz1 : ρ ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm0 (by omega)
    have hz2 : ρ ^ m * ρ ^ m = 1 := by rw [← pow_add, ← two_mul, ← hm, hr]
    have hzinv : (ρ ^ m)⁻¹ = ρ ^ m := inv_eq_of_mul_eq_one_right hz2
    have hzτ : τ * ρ ^ m = ρ ^ m * τ := by rw [hC m, hzinv]
    have hww : ρ ^ m * τ * (ρ ^ m * τ) = 1 := by
      calc ρ ^ m * τ * (ρ ^ m * τ) = ρ ^ m * (τ * ρ ^ m) * τ := by simp only [mul_assoc]
        _ = ρ ^ m * (ρ ^ m * τ) * τ := by rw [hzτ]
        _ = (ρ ^ m * ρ ^ m) * (τ * τ) := by simp only [mul_assoc]
        _ = 1 := by rw [hz2, hτ, mul_one]
    have hwτ : ρ ^ m * τ * τ = τ * (ρ ^ m * τ) := by rw [← mul_assoc τ, hzτ]
    have hne : ρ ^ m * τ ≠ τ := fun h => hz1 (mul_right_cancel (h.trans (one_mul τ).symm))
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · -- `m = 2 k`: conjugate to `τ` by `ρ ^ k`
      refine ⟨ρ ^ m * τ, ρ ^ k, hww, hwτ, hne, Or.inl ?_⟩
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, hC k, ← mul_assoc]
      have hz : ρ ^ m = ρ ^ k * ρ ^ k := by rw [← pow_add, ← two_mul, ← hk]
      rw [hz, mul_inv_cancel_right]
    · -- `m = 2 k + 1`: conjugate to `θ` by `ρ ^ (k + 1)`
      refine ⟨ρ ^ m * τ, ρ ^ (k + 1), hww, hwτ, hne, Or.inr ?_⟩
      rw [eq_mul_inv_iff_mul_eq, mul_assoc (ρ ^ m), hC (k + 1), ← mul_assoc]
      have hz : ρ ^ m = ρ ^ k * ρ ^ (k + 1) := by rw [← pow_add]; congr 1; omega
      rw [hz, mul_inv_cancel_right, pow_succ, mul_assoc, hρθ]
  · -- odd order: conjugate by `ρ ^ (m + 1)`
    left
    refine ⟨ρ ^ (m + 1), ?_⟩
    rw [mul_inv_eq_iff_eq_mul, hC (m + 1)]
    have hz : ρ ^ m = (ρ ^ (m + 1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add]
      have : m + (m + 1) = orderOf ρ := by omega
      rw [this, hr]
    rw [← hz, pow_succ, mul_assoc, hρθ]

end Recon.Scratch.DihedralCore


namespace Recon.Scratch.CarrierDichotomy

open SimpleGraph

abbrev fixSet {A : Type} (f : A → A) : Set A := {a | f a = a}

/-- Copied verbatim from the checked proof file `L_found_orbitwise_involution_rigidity`
(a private helper there, so it cannot be imported). -/
lemma fixed_count {A B : Type} (e : A ≃ B) {f : A → A} {g : B → B}
    (h : ∀ a, e (f a) = g (e a)) : (fixSet f).ncard = (fixSet g).ncard := by
  apply Set.ncard_congr' (e.subtypeEquiv _)
  intro a
  change f a = a ↔ g (e a) = e a
  rw [← h, e.injective.eq_iff]

/-- An involution τ fixing `x`, restricted to `{x}ᶜ`. -/
def restrictPerm {V : Type} (τ : Equiv.Perm V) (hτ : Function.Involutive τ) (x : V)
    (hx : τ x = x) : Equiv.Perm ({x}ᶜ : Set V) where
  toFun v := ⟨τ v.1, fun (h : τ v.1 = x) => v.2 (τ.injective (h.trans hx.symm))⟩
  invFun v := ⟨τ v.1, fun (h : τ v.1 = x) => v.2 (τ.injective (h.trans hx.symm))⟩
  left_inv v := Subtype.ext (hτ v.1)
  right_inv v := Subtype.ext (hτ v.1)

/-- An involutive automorphism τ of `G` fixing `x`, restricted to the card `G - x`. -/
def restrictIso {V : Type} (G : SimpleGraph V) (τ : Equiv.Perm V) (hτ : Function.Involutive τ)
    (hG : ∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) (x : V) (hx : τ x = x) :
    Recon.card G x ≃g Recon.card G x where
  toEquiv := restrictPerm τ hτ x hx
  map_rel_iff' := by
    intro a b
    exact hG a.1 b.1

/-- Line A, refined to a trichotomy. At a τ-fixed vertex `x`, for a card isomorphism
`K - x ≅ G - x` between two τ-symmetric graphs: either some card isomorphism is τ-equivariant
(a carrier), or the card `G - x` has an exotic involution `w` (commutes with τ, differs from τ,
same fixed count) such that either some card isomorphism intertwines τ with `w`, or `w` is
conjugate to τ inside the automorphism group of `G - x`. -/
theorem carrier_trichotomy :
    ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) →
    ∀ x : Fin n, τ x = x → Nonempty (Recon.card K x ≃g Recon.card G x) →
    (∃ g : Recon.card K x ≃g Recon.card G x,
        ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1) ∨
    (∃ w : Recon.card G x ≃g Recon.card G x, Function.Involutive w ∧
        (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) ∧
        (∃ v : ({x}ᶜ : Set (Fin n)), (w v).1 ≠ τ v.1) ∧
        {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard ∧
        ((∃ g : Recon.card K x ≃g Recon.card G x,
            ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → g u = w (g v)) ∨
         (∃ κ : Recon.card G x ≃g Recon.card G x,
            ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → κ u = w (κ v)))) := by
  rintro n G K τ hτ hG hK x hx ⟨φ⟩
  let _ : Finite (Recon.card G x ≃g Recon.card G x) :=
    Finite.of_injective (fun g : Recon.card G x ≃g Recon.card G x =>
      (g : ({x}ᶜ : Set (Fin n)) → ({x}ᶜ : Set (Fin n)))) DFunLike.coe_injective
  let tG : Recon.card G x ≃g Recon.card G x := restrictIso G τ hτ hG x hx
  let tK : Recon.card K x ≃g Recon.card K x := restrictIso K τ hτ hK x hx
  let θ : Recon.card G x ≃g Recon.card G x := φ.symm.trans (tK.trans φ)
  have htG : tG * tG = 1 := RelIso.ext (fun v => Subtype.ext (hτ v.1))
  have htK : ∀ v, tK (tK v) = v := fun v => Subtype.ext (hτ v.1)
  have hθφ : ∀ v, θ (φ v) = φ (tK v) := by
    intro v
    change φ (tK (φ.symm (φ v))) = φ (tK v)
    rw [RelIso.symm_apply_apply]
  have hθ : θ * θ = 1 := by
    apply RelIso.ext
    intro v
    change φ (tK (φ.symm (φ (tK (φ.symm v))))) = v
    rw [RelIso.symm_apply_apply, htK, RelIso.apply_symm_apply]
  have hfixG : fixSet (fun v => tG v) = {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1} := by
    ext v
    exact Subtype.ext_iff
  have hfixK : fixSet (fun v => tK v) = {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1} := by
    ext v
    exact Subtype.ext_iff
  rcases DihedralCore.dihedral_core tG θ htG hθ with ⟨κ, hκ⟩ | ⟨w, κ, hww, hwτ, hne, hconj⟩
  · left
    refine ⟨φ.trans κ, ?_⟩
    intro v u huv
    have hu : u = tK v := Subtype.ext huv
    subst hu
    have h1 : κ (θ (φ v)) = tG (κ (φ v)) :=
      DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp hκ) (φ v)
    have h2 : κ (φ (tK v)) = tG (κ (φ v)) := (congrArg κ (hθφ v)).symm.trans h1
    exact congrArg Subtype.val h2
  · right
    refine ⟨w, fun v => DFunLike.congr_fun hww v, ?_, ?_, ?_⟩
    · intro v u huv
      have hu : u = tG v := Subtype.ext huv
      subst hu
      have h1 : w (tG v) = tG (w v) := DFunLike.congr_fun hwτ v
      exact congrArg Subtype.val h1
    · by_contra hno
      apply hne
      apply RelIso.ext
      intro v
      by_contra hv
      exact hno ⟨v, fun h => hv (Subtype.ext h)⟩
    · rcases hconj with h | h
      · have h1 : ∀ a, κ (tG a) = w (κ a) :=
          fun a => (DFunLike.congr_fun (eq_mul_inv_iff_mul_eq.mp h) a).symm
        have h2 := fixed_count κ.toEquiv (f := fun v => tG v) (g := fun v => w v) h1
        rw [hfixG] at h2
        refine ⟨h2.symm, Or.inr ⟨κ, ?_⟩⟩
        intro v u huv
        have hu : u = tG v := Subtype.ext huv
        subst hu
        exact h1 v
      · have h1 : ∀ a, (φ.toEquiv.trans κ.toEquiv) (tK a) = w ((φ.toEquiv.trans κ.toEquiv) a) := by
          intro a
          have h3 : w (κ (φ a)) = κ (θ (φ a)) :=
            DFunLike.congr_fun (eq_mul_inv_iff_mul_eq.mp h) (φ a)
          change κ (φ (tK a)) = w (κ (φ a))
          rw [h3, hθφ]
        have h2 := fixed_count (φ.toEquiv.trans κ.toEquiv) (f := fun v => tK v)
          (g := fun v => w v) h1
        rw [hfixK] at h2
        refine ⟨h2.symm, Or.inl ⟨φ.trans κ, ?_⟩⟩
        intro v u huv
        have hu : u = tK v := Subtype.ext huv
        subst hu
        exact h1 v

/-- Line A (`CarrierTargets.CarrierDichotomy`), complete proof. -/
theorem carrier_dichotomy :
    ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) →
    ∀ x : Fin n, τ x = x → Nonempty (Recon.card K x ≃g Recon.card G x) →
    (∃ g : Recon.card K x ≃g Recon.card G x,
        ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1) ∨
    (∃ w : Recon.card G x ≃g Recon.card G x, Function.Involutive w ∧
        (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) ∧
        (∃ v : ({x}ᶜ : Set (Fin n)), (w v).1 ≠ τ v.1) ∧
        {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard) := by
  intro n G K τ hτ hG hK x hx hφ
  rcases carrier_trichotomy n G K τ hτ hG hK x hx hφ with h | ⟨w, h1, h2, h3, h4, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, h1, h2, h3, h4⟩

/-- Lines A and B composed, with the full exotic profile. Under CO(G), at a τ-fixed vertex `x`
with `K - x ≅ G - x` for a τ-symmetric `K`: either a carrier exists, or the card `G - x` has an
involution `w` commuting with τ that (i) does not preserve the neighbourhood of `x`, (ii) moves
some vertex out of its τ-orbit, (iii) fixes as many pair vertices as it moves τ-fixed vertices,
and (iv) is the image of τ under a card isomorphism or under an automorphism of `G - x`. -/
theorem carrier_or_exotic_profile :
    ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) →
    (∀ g : G ≃g G, (∀ v, g (τ v) = τ (g v)) → ∀ v, g v = v ∨ g v = τ v) →
    ∀ x : Fin n, τ x = x → Nonempty (Recon.card K x ≃g Recon.card G x) →
    (∃ g : Recon.card K x ≃g Recon.card G x,
        ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1) ∨
    (∃ w : Recon.card G x ≃g Recon.card G x, Function.Involutive w ∧
        (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) ∧
        (∃ v : ({x}ᶜ : Set (Fin n)), ¬ (G.Adj x v.1 ↔ G.Adj x (w v).1)) ∧
        (∃ v : ({x}ᶜ : Set (Fin n)), (w v).1 ≠ v.1 ∧ (w v).1 ≠ τ v.1) ∧
        {v : ({x}ᶜ : Set (Fin n)) | w v = v ∧ τ v.1 ≠ v.1}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1 ∧ w v ≠ v}.ncard ∧
        ((∃ g : Recon.card K x ≃g Recon.card G x,
            ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → g u = w (g v)) ∨
         (∃ κ : Recon.card G x ≃g Recon.card G x,
            ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → κ u = w (κ v)))) := by
  intro n G K τ hτ hG hK hCO x hx hφ
  rcases carrier_trichotomy n G K τ hτ hG hK x hx hφ with h | ⟨w, h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, h1, h2,
      ExoticMovesNeighbourhood.exotic_moves_nbhd n G τ hτ hG hCO x hx w h1 h2 h4 h3,
      ExoticMovesNeighbourhood.exotic_moves_an_orbit n τ x hx w h4 h3,
      ExoticMovesNeighbourhood.exotic_count n τ x w h4, h5⟩

end Recon.Scratch.CarrierDichotomy

/-! ## The rigid-pair regime (vertex form of `Aut(𝔾_I) = 1` in C1.15)

`PairCO`-style hypothesis, in permutation form: every permutation of the vertices that fixes
each τ-fixed vertex, commutes with τ and preserves adjacency between non-fixed vertices
preserves each τ-orbit. -/

namespace Recon.Scratch.PairPart

open SimpleGraph
open Recon.Scratch.CarrierDichotomy (restrictPerm)

lemma moved_of_comm {V : Type} (τ : Equiv.Perm V) (hτ : Function.Involutive τ) (x : V)
    (hx : τ x = x) (w : Equiv.Perm ({x}ᶜ : Set V))
    (hw : ∀ v, w (restrictPerm τ hτ x hx v) = restrictPerm τ hτ x hx (w v))
    (v : ({x}ᶜ : Set V)) (h : τ v.1 ≠ v.1) : τ (w v).1 ≠ (w v).1 := by
  intro h'
  apply h
  have h1 : restrictPerm τ hτ x hx (w v) = w v := Subtype.ext h'
  have h2 : w (restrictPerm τ hτ x hx v) = w v := (hw v).trans h1
  exact congrArg Subtype.val (w.injective h2)

/-- `w` on the non-fixed vertices, the identity on the τ-fixed vertices. -/
def pairFun {V : Type} [DecidableEq V] (τ : Equiv.Perm V) (x : V) (hx : τ x = x)
    (w : ({x}ᶜ : Set V) → ({x}ᶜ : Set V)) (v : V) : V :=
  if h : τ v = v then v else (w ⟨v, fun (hv : v = x) => h (by rw [hv]; exact hx)⟩).1

lemma pairFun_fixed {V : Type} [DecidableEq V] (τ : Equiv.Perm V) (x : V) (hx : τ x = x)
    (w : ({x}ᶜ : Set V) → ({x}ᶜ : Set V)) (v : V) (h : τ v = v) :
    pairFun τ x hx w v = v := by simp [pairFun, h]

lemma pairFun_moved {V : Type} [DecidableEq V] (τ : Equiv.Perm V) (x : V) (hx : τ x = x)
    (w : ({x}ᶜ : Set V) → ({x}ᶜ : Set V)) (v : ({x}ᶜ : Set V)) (h : τ v.1 ≠ v.1) :
    pairFun τ x hx w v.1 = (w v).1 := by simp [pairFun, h]

def pairPerm {V : Type} [DecidableEq V] (τ : Equiv.Perm V) (hτ : Function.Involutive τ) (x : V)
    (hx : τ x = x) (w : Equiv.Perm ({x}ᶜ : Set V))
    (hw : ∀ v, w (restrictPerm τ hτ x hx v) = restrictPerm τ hτ x hx (w v)) :
    Equiv.Perm V where
  toFun := pairFun τ x hx w
  invFun := pairFun τ x hx w.symm
  left_inv := by
    intro v
    by_cases h : τ v = v
    · rw [pairFun_fixed τ x hx w v h, pairFun_fixed τ x hx w.symm v h]
    · have hv : v ≠ x := fun hv => h (by rw [hv]; exact hx)
      rw [pairFun_moved τ x hx w ⟨v, hv⟩ h,
        pairFun_moved τ x hx w.symm (w ⟨v, hv⟩) (moved_of_comm τ hτ x hx w hw ⟨v, hv⟩ h),
        Equiv.symm_apply_apply]
  right_inv := by
    intro v
    have hw' : ∀ v, w.symm (restrictPerm τ hτ x hx v) = restrictPerm τ hτ x hx (w.symm v) := by
      intro v
      apply w.injective
      rw [Equiv.apply_symm_apply, hw, Equiv.apply_symm_apply]
    by_cases h : τ v = v
    · rw [pairFun_fixed τ x hx w.symm v h, pairFun_fixed τ x hx w v h]
    · have hv : v ≠ x := fun hv => h (by rw [hv]; exact hx)
      rw [pairFun_moved τ x hx w.symm ⟨v, hv⟩ h,
        pairFun_moved τ x hx w (w.symm ⟨v, hv⟩)
          (moved_of_comm τ hτ x hx w.symm hw' ⟨v, hv⟩ h),
        Equiv.apply_symm_apply]

/-- In the rigid-pair regime every automorphism of the card at a τ-fixed vertex that commutes
with τ preserves every τ-pair (C1.15: `C(τ) = E(Y) × Ã_x`, the pair part). -/
theorem pair_part_orbitwise :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
        (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
        ∀ v, g v = v ∨ g v = τ v) →
    ∀ x : Fin n, τ x = x →
    ∀ w : Recon.card G x ≃g Recon.card G x,
      (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) →
      ∀ v : ({x}ᶜ : Set (Fin n)), τ v.1 ≠ v.1 → (w v).1 = v.1 ∨ (w v).1 = τ v.1 := by
  intro n G τ hτ hCOP x hx w heq v hv
  have hw : ∀ u, w.toEquiv (restrictPerm τ hτ x hx u) = restrictPerm τ hτ x hx (w.toEquiv u) :=
    fun u => Subtype.ext (heq u (restrictPerm τ hτ x hx u) rfl)
  have hg_fixed : ∀ a, τ a = a → pairPerm τ hτ x hx w.toEquiv hw a = a :=
    fun a h => pairFun_fixed τ x hx w a h
  have hg_moved : ∀ a : ({x}ᶜ : Set (Fin n)), τ a.1 ≠ a.1 →
      pairPerm τ hτ x hx w.toEquiv hw a.1 = (w a).1 := fun a h => pairFun_moved τ x hx w a h
  have hne : ∀ a, τ a ≠ a → a ≠ x := fun a h ha => h (by rw [ha]; exact hx)
  have hτmoved : ∀ a, τ a ≠ a → τ (τ a) ≠ τ a := fun a h h' => h (τ.injective h')
  have h1 : ∀ a, pairPerm τ hτ x hx w.toEquiv hw (τ a) =
      τ (pairPerm τ hτ x hx w.toEquiv hw a) := by
    intro a
    by_cases h : τ a = a
    · rw [h, hg_fixed a h, h]
    · rw [hg_moved ⟨τ a, hne _ (hτmoved a h)⟩ (hτmoved a h), hg_moved ⟨a, hne a h⟩ h]
      exact heq ⟨a, hne a h⟩ ⟨τ a, hne _ (hτmoved a h)⟩ rfl
  have h2 : ∀ a b, τ a ≠ a → τ b ≠ b →
      (G.Adj (pairPerm τ hτ x hx w.toEquiv hw a) (pairPerm τ hτ x hx w.toEquiv hw b) ↔
        G.Adj a b) := by
    intro a b ha hb
    rw [hg_moved ⟨a, hne a ha⟩ ha, hg_moved ⟨b, hne b hb⟩ hb]
    exact w.map_rel_iff (a := ⟨a, hne a ha⟩) (b := ⟨b, hne b hb⟩)
  have h3 := hCOP (pairPerm τ hτ x hx w.toEquiv hw) hg_fixed h1 h2 v.1
  rw [hg_moved v hv] at h3
  exact h3

/-- In the rigid-pair regime an exotic automorphism of the card moves a τ-fixed vertex `f ≠ x`
to another τ-fixed vertex. No CO(G) is needed. -/
theorem exotic_moves_fixed_vertex :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
        (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
        ∀ v, g v = v ∨ g v = τ v) →
    ∀ x : Fin n, τ x = x →
    ∀ w : Recon.card G x ≃g Recon.card G x,
      (∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (w u).1 = τ (w v).1) →
      {v : ({x}ᶜ : Set (Fin n)) | w v = v}.ncard =
          {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1}.ncard →
      (∃ v : ({x}ᶜ : Set (Fin n)), (w v).1 ≠ τ v.1) →
      ∃ f : ({x}ᶜ : Set (Fin n)), τ f.1 = f.1 ∧ (w f).1 ≠ f.1 ∧ τ (w f).1 = (w f).1 := by
  intro n G τ hτ hCOP x hx w heq hcount hex
  obtain ⟨v, h1, h2⟩ := ExoticMovesNeighbourhood.exotic_moves_an_orbit n τ x hx w hcount hex
  by_cases hv : τ v.1 = v.1
  · exact ⟨v, hv, h1, (heq v v hv.symm).symm⟩
  · rcases pair_part_orbitwise n G τ hτ hCOP x hx w heq v hv with h | h
    · exact (h1 h).elim
    · exact (h2 h).elim

/-- Consumer form: in the rigid-pair regime with at most two τ-fixed vertices, every card
isomorphism at a τ-fixed vertex can be corrected to a τ-equivariant one (a carrier exists). -/
theorem carrier_of_pair_rigid_of_le_two_fixed :
    ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) →
    (∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
        (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
        ∀ v, g v = v ∨ g v = τ v) →
    {v : Fin n | τ v = v}.ncard ≤ 2 →
    ∀ x : Fin n, τ x = x → Nonempty (Recon.card K x ≃g Recon.card G x) →
    ∃ g : Recon.card K x ≃g Recon.card G x,
        ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1 := by
  intro n G K τ hτ hG hK hCOP hF x hx hφ
  rcases CarrierDichotomy.carrier_dichotomy n G K τ hτ hG hK x hx hφ with
    h | ⟨w, _, heq, hex, hcount⟩
  · exact h
  · exfalso
    obtain ⟨f, hf, hwf, hτwf⟩ :=
      exotic_moves_fixed_vertex n G τ hτ hCOP x hx w heq hcount hex
    have hsub : ({x, f.1, (w f).1} : Set (Fin n)) ⊆ {v : Fin n | τ v = v} := by
      intro a ha
      rcases ha with ha | ha | ha
      · rw [ha]; exact hx
      · rw [ha]; exact hf
      · rw [Set.mem_singleton_iff.mp ha]; exact hτwf
    have h3 : ({x, f.1, (w f).1} : Set (Fin n)).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨x, f.1, (w f).1, fun h => f.2 h.symm, fun h => (w f).2 h.symm,
        fun h => hwf h.symm, rfl⟩
    have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

/-- Vertex form of the carrier
premise in the special case of C1.15 (rigid pair part, matching graph `M` connected,
`|F| ≤ 2|I|`): a carrier exists at every τ-fixed vertex. The fifth hypothesis is connectivity of
`M` in cut form: every nonempty τ-closed set of non-fixed vertices whose non-fixed complement is
nonempty has a pair-to-pair matching leaving it (`a` is adjacent to exactly one of `b`, `τ b`). -/
def CarrierOfPairRigidConnected : Prop :=
  ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) →
    (∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
        (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
        ∀ v, g v = v ∨ g v = τ v) →
    (∀ S : Set (Fin n), (∀ a ∈ S, τ a ≠ a) → (∀ a ∈ S, τ a ∈ S) → S.Nonempty →
        (∃ b, τ b ≠ b ∧ b ∉ S) →
        ∃ a ∈ S, ∃ b, τ b ≠ b ∧ b ∉ S ∧ ¬ (G.Adj a b ↔ G.Adj a (τ b))) →
    {v : Fin n | τ v = v}.ncard ≤ {v : Fin n | τ v ≠ v}.ncard →
    ∀ x : Fin n, τ x = x → Nonempty (Recon.card K x ≃g Recon.card G x) →
    ∃ g : Recon.card K x ≃g Recon.card G x,
        ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1

/-- The candidate `CarrierOfPairRigidConnected` holds: complete proof. -/
theorem carrier_of_pair_rigid_connected : CarrierOfPairRigidConnected := by
  intro n G K τ hτ hG hK hCOP hM hF x hx hφ
  rcases CarrierDichotomy.carrier_dichotomy n G K τ hτ hG hK x hx hφ with
    h | ⟨w, _, heq, hex, hcount⟩
  · exact h
  · exfalso
    have horb := pair_part_orbitwise n G τ hτ hCOP x hx w heq
    have hne : ∀ a, τ a ≠ a → a ≠ x := fun a h ha => h (by rw [ha]; exact hx)
    have hτmoved : ∀ a, τ a ≠ a → τ (τ a) ≠ τ a := fun a h h' => h (τ.injective h')
    have hc := ExoticMovesNeighbourhood.exotic_count n τ x w hcount
    -- `S`: the non-fixed vertices on which `w` acts as τ
    have hS2 : ∀ a ∈ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a},
        τ a ∈ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a} := by
      rintro a ⟨h, hw⟩
      refine ⟨hτmoved a h, ?_⟩
      rw [heq ⟨a, hne a h⟩ ⟨τ a, hne _ (hτmoved a h)⟩ rfl, hw]
    have hcut : ¬ ∃ a ∈ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a},
        ∃ b, τ b ≠ b ∧ b ∉ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a} ∧
          ¬ (G.Adj a b ↔ G.Adj a (τ b)) := by
      rintro ⟨a, ⟨ha, hwa⟩, b, hb, hbS, hab⟩
      apply hab
      have hwb : (w ⟨b, hne b hb⟩).1 = b := by
        rcases horb ⟨b, hne b hb⟩ hb with h | h
        · exact h
        · exact (hbS ⟨hb, h⟩).elim
      have h1 : G.Adj (w ⟨a, hne a ha⟩).1 (w ⟨b, hne b hb⟩).1 ↔ G.Adj a b :=
        w.map_rel_iff (a := ⟨a, hne a ha⟩) (b := ⟨b, hne b hb⟩)
      rw [hwa, hwb] at h1
      have h2 : G.Adj (τ a) b ↔ G.Adj a (τ b) := by
        have h3 := hG (τ a) b
        rw [hτ a] at h3
        exact h3.symm
      exact h1.symm.trans h2
    by_cases hA : {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a}.Nonempty
    · by_cases hB : ∃ b, τ b ≠ b ∧ b ∉ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a}
      · exact hcut (hM _ (fun a ha => ha.1) hS2 hA hB)
      · -- `w` is τ on every non-fixed vertex: then it is τ, not exotic
        have hB' : ∀ b, τ b ≠ b → ∃ h : τ b ≠ b, (w ⟨b, hne b h⟩).1 = τ b := by
          intro b hb
          by_contra hno
          exact hB ⟨b, hb, hno⟩
        have hempty : {v : ({x}ᶜ : Set (Fin n)) | w v = v ∧ τ v.1 ≠ v.1} = ∅ := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hwv hv
          obtain ⟨_, h⟩ := hB' v.1 hv
          exact hv (h.symm.trans (congrArg Subtype.val hwv))
        rw [hempty, Set.ncard_empty] at hc
        have hempty2 : {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1 ∧ w v ≠ v} = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp hc.symm
        obtain ⟨v, hv⟩ := hex
        apply hv
        by_cases hfix : τ v.1 = v.1
        · have hwv : w v = v := by
            by_contra hwv
            have hmem : v ∈ {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1 ∧ w v ≠ v} := ⟨hfix, hwv⟩
            rw [hempty2] at hmem
            exact hmem
          rw [hwv, hfix]
        · obtain ⟨_, h⟩ := hB' v.1 hfix
          exact h
    · -- `w` fixes every non-fixed vertex: then it moves too many τ-fixed vertices
      have hfixall : ∀ v : ({x}ᶜ : Set (Fin n)), τ v.1 ≠ v.1 → w v = v := by
        intro v hv
        rcases horb v hv with h | h
        · exact Subtype.ext h
        · exact (hA ⟨v.1, hv, h⟩).elim
      have hL : {v : ({x}ᶜ : Set (Fin n)) | w v = v ∧ τ v.1 ≠ v.1}.ncard =
          {v : Fin n | τ v ≠ v}.ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        congr 1
        ext a
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩
          exact hv
        · intro ha
          exact ⟨⟨a, hne a ha⟩, ⟨hfixall ⟨a, hne a ha⟩ ha, ha⟩, rfl⟩
      have hR : {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1 ∧ w v ≠ v}.ncard + 1 ≤
          {v : Fin n | τ v = v}.ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
          ← Set.ncard_sdiff_singleton_add_one (show x ∈ {v : Fin n | τ v = v} from hx)]
        apply Nat.add_le_add_right
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        rintro a ⟨v, ⟨hv, _⟩, rfl⟩
        exact ⟨hv, v.2⟩
      omega

/-- NEXT OBLIGATION, statement only: a candidate Prop, not a theorem. Vertex form of the gluing
theorems C1.12 / C1.15 in the rigid-pair regime: if `K` agrees with `G` on every pair of vertices
one of which is τ-fixed, the pair part of `G` is rigid, there are at least two τ-fixed vertices
and a carrier exists at every τ-fixed vertex, then `K ≅ G`. -/
def GluingAtFixed : Prop :=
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

/-- Statement only: the consumer. Vertex form of the special case of C1.15 with conclusion
`K ≅ G`: rigid pair part, connected matching graph, `2 ≤ |F| ≤ 2|I|`, and `K - x ≅ G - x` at
every τ-fixed `x`. -/
def PairRigidConnectedReconstruct : Prop :=
  ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
    (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) →
    (∀ a b, τ a = a → (K.Adj a b ↔ G.Adj a b)) →
    (∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
        (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
        ∀ v, g v = v ∨ g v = τ v) →
    (∀ S : Set (Fin n), (∀ a ∈ S, τ a ≠ a) → (∀ a ∈ S, τ a ∈ S) → S.Nonempty →
        (∃ b, τ b ≠ b ∧ b ∉ S) →
        ∃ a ∈ S, ∃ b, τ b ≠ b ∧ b ∉ S ∧ ¬ (G.Adj a b ↔ G.Adj a (τ b))) →
    {v : Fin n | τ v = v}.ncard ≤ {v : Fin n | τ v ≠ v}.ncard →
    (∃ x y, x ≠ y ∧ τ x = x ∧ τ y = y) →
    (∀ x : Fin n, τ x = x → Nonempty (Recon.card K x ≃g Recon.card G x)) →
    Nonempty (K ≃g G)

/-- Kernel-checked implication: the gluing statement is the only missing piece for the
consumer. This is an implication between two candidate Props, not a proof of either. -/
theorem pairRigidConnectedReconstruct_of_gluing (h : GluingAtFixed) :
    PairRigidConnectedReconstruct := by
  intro n G K τ hτ hG hK hagree hCOP hM hF h2 hcards
  exact h n G K τ hτ hG hK hagree hCOP h2
    (fun x hx => carrier_of_pair_rigid_connected n G K τ hτ hG hK hCOP hM hF x hx (hcards x hx))

end Recon.Scratch.PairPart

/-! Round 28b: complete proof of `PairPart.GluingAtFixed`. -/

namespace Recon.Scratch.PairPart

open SimpleGraph

/-- A carrier at a τ-fixed vertex `x` extends (fixing `x`) to a τ-equivariant permutation of all
vertices that maps `K`-adjacency to `G`-adjacency away from `x`. -/
lemma carrier_perm {n : ℕ} (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (x : Fin n)
    (hx : τ x = x) (g : Recon.card K x ≃g Recon.card G x)
    (heq : ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1) :
    ∃ h : Equiv.Perm (Fin n), h x = x ∧ (∀ v, h (τ v) = τ (h v)) ∧
      ∀ a b, a ≠ x → b ≠ x → (G.Adj (h a) (h b) ↔ K.Adj a b) := by
  refine ⟨ExoticMovesNeighbourhood.extPerm x g.toEquiv, ?_, ?_, ?_⟩
  · exact ExoticMovesNeighbourhood.extFun_self x _
  · intro v
    change ExoticMovesNeighbourhood.extFun x g.toEquiv (τ v) =
      τ (ExoticMovesNeighbourhood.extFun x g.toEquiv v)
    by_cases hv : v = x
    · rw [hv, hx, ExoticMovesNeighbourhood.extFun_self, hx]
    · have hτv : τ v ≠ x := fun h => hv (τ.injective (h.trans hx.symm))
      rw [ExoticMovesNeighbourhood.extFun_ne x _ (τ v) hτv,
        ExoticMovesNeighbourhood.extFun_ne x _ v hv]
      exact heq ⟨v, hv⟩ ⟨τ v, hτv⟩ rfl
  · intro a b ha hb
    change G.Adj (ExoticMovesNeighbourhood.extFun x g.toEquiv a)
      (ExoticMovesNeighbourhood.extFun x g.toEquiv b) ↔ K.Adj a b
    rw [ExoticMovesNeighbourhood.extFun_ne x _ a ha, ExoticMovesNeighbourhood.extFun_ne x _ b hb]
    exact g.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

/-- A τ-equivariant permutation preserves the set of non-fixed vertices. -/
lemma moved_iff {n : ℕ} (τ h : Equiv.Perm (Fin n)) (hc : ∀ v, h (τ v) = τ (h v)) (v : Fin n) :
    τ (h v) ≠ h v ↔ τ v ≠ v := by
  rw [← hc v]
  exact h.injective.ne_iff

/-- The pair part of a τ-equivariant permutation `h`: `h` on the non-fixed vertices, the identity
on the τ-fixed vertices. -/
def pp {n : ℕ} (τ h : Equiv.Perm (Fin n)) (hc : ∀ v, h (τ v) = τ (h v)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofSubtype (h.subtypePerm (p := fun v => τ v ≠ v) (moved_iff τ h hc))

lemma pp_fixed {n : ℕ} (τ h : Equiv.Perm (Fin n)) (hc : ∀ v, h (τ v) = τ (h v)) (v : Fin n)
    (hv : τ v = v) : pp τ h hc v = v :=
  Equiv.Perm.ofSubtype_subtypePerm_of_not_mem (p := fun v => τ v ≠ v) _ (not_not.mpr hv)

lemma pp_moved {n : ℕ} (τ h : Equiv.Perm (Fin n)) (hc : ∀ v, h (τ v) = τ (h v)) (v : Fin n)
    (hv : τ v ≠ v) : pp τ h hc v = h v :=
  Equiv.Perm.ofSubtype_subtypePerm_of_mem (p := fun v => τ v ≠ v) _ hv

lemma pp_comm {n : ℕ} (τ h : Equiv.Perm (Fin n)) (hτ : Function.Involutive τ)
    (hc : ∀ v, h (τ v) = τ (h v)) (v : Fin n) : pp τ h hc (τ v) = τ (pp τ h hc v) := by
  by_cases hv : τ v = v
  · rw [hv, pp_fixed τ h hc v hv, hv]
  · have hτv : τ (τ v) ≠ τ v := by rw [hτ v]; exact fun h => hv h.symm
    rw [pp_moved τ h hc _ hτv, pp_moved τ h hc v hv, hc]

lemma pp_moved_iff {n : ℕ} (τ h : Equiv.Perm (Fin n)) (hτ : Function.Involutive τ)
    (hc : ∀ v, h (τ v) = τ (h v)) (v : Fin n) : τ (pp τ h hc v) ≠ pp τ h hc v ↔ τ v ≠ v :=
  moved_iff τ (pp τ h hc) (pp_comm τ h hτ hc) v

/-- Adjacency from a τ-fixed vertex does not see the swap inside a τ-orbit. -/
lemma adj_fixed_tau {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (hG : ∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) (f w : Fin n) (hf : τ f = f) :
    G.Adj f (τ w) ↔ G.Adj f w := by
  have h := hG f w
  rw [hf] at h
  exact h

/-- Pair rigidity makes the pair parts of any two carrier extensions agree up to τ pointwise. -/
lemma pp_indep {n : ℕ} (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (hτ : Function.Involutive τ)
    (hCOP : ∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
        (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
        ∀ v, g v = v ∨ g v = τ v)
    (x₁ x₂ : Fin n) (hx₁ : τ x₁ = x₁) (hx₂ : τ x₂ = x₂) (h₁ h₂ : Equiv.Perm (Fin n))
    (hc₁ : ∀ v, h₁ (τ v) = τ (h₁ v)) (hc₂ : ∀ v, h₂ (τ v) = τ (h₂ v))
    (ha₁ : ∀ a b, a ≠ x₁ → b ≠ x₁ → (G.Adj (h₁ a) (h₁ b) ↔ K.Adj a b))
    (ha₂ : ∀ a b, a ≠ x₂ → b ≠ x₂ → (G.Adj (h₂ a) (h₂ b) ↔ K.Adj a b)) (u : Fin n) :
    pp τ h₁ hc₁ u = pp τ h₂ hc₂ u ∨ pp τ h₁ hc₁ u = τ (pp τ h₂ hc₂ u) := by
  set q₁ := pp τ h₁ hc₁ with hq₁
  set q₂ := pp τ h₂ hc₂ with hq₂
  have hai : ∀ v, q₂ (q₂⁻¹ v) = v := fun v => Equiv.apply_symm_apply q₂ v
  have hia : ∀ v, q₂⁻¹ (q₂ v) = v := fun v => Equiv.symm_apply_apply q₂ v
  have hinv_comm : ∀ v, q₂⁻¹ (τ v) = τ (q₂⁻¹ v) := by
    intro v
    rw [Equiv.Perm.inv_eq_iff_eq, pp_comm τ h₂ hτ hc₂, hai]
  have hne : ∀ a (x : Fin n), τ x = x → τ a ≠ a → a ≠ x := fun a x hx ha h => ha (h ▸ hx)
  have hres := hCOP (q₁ * q₂⁻¹)
    (by
      intro v hv
      have h1 : q₂⁻¹ v = v := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact (pp_fixed τ h₂ hc₂ v hv).symm
      rw [Equiv.Perm.mul_apply, h1]
      exact pp_fixed τ h₁ hc₁ v hv)
    (by
      intro v
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv_comm, pp_comm τ h₁ hτ hc₁])
    (by
      intro a b ha hb
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have ha' : τ (q₂⁻¹ a) ≠ q₂⁻¹ a := by
        rw [← pp_moved_iff τ h₂ hτ hc₂, ← hq₂, hai]; exact ha
      have hb' : τ (q₂⁻¹ b) ≠ q₂⁻¹ b := by
        rw [← pp_moved_iff τ h₂ hτ hc₂, ← hq₂, hai]; exact hb
      have e1 : G.Adj (q₁ (q₂⁻¹ a)) (q₁ (q₂⁻¹ b)) ↔ K.Adj (q₂⁻¹ a) (q₂⁻¹ b) := by
        rw [hq₁, pp_moved τ h₁ hc₁ _ ha', pp_moved τ h₁ hc₁ _ hb']
        exact ha₁ _ _ (hne _ x₁ hx₁ ha') (hne _ x₁ hx₁ hb')
      have e2 : G.Adj (q₂ (q₂⁻¹ a)) (q₂ (q₂⁻¹ b)) ↔ K.Adj (q₂⁻¹ a) (q₂⁻¹ b) := by
        rw [hq₂, pp_moved τ h₂ hc₂ _ ha', pp_moved τ h₂ hc₂ _ hb']
        exact ha₂ _ _ (hne _ x₂ hx₂ ha') (hne _ x₂ hx₂ hb')
      rw [hai, hai] at e2
      exact e1.trans e2.symm)
    (q₂ u)
  rw [Equiv.Perm.mul_apply, hia] at hres
  exact hres

/-- Complete proof of the candidate `GluingAtFixed`. -/
theorem gluing_at_fixed : GluingAtFixed := by
  intro n G K τ hτ hG hK hagree hCOP h2 hcar
  obtain ⟨x₀, y₀, hxy, hx₀, hy₀⟩ := h2
  have hH : ∀ x, τ x = x → ∃ h : Equiv.Perm (Fin n), h x = x ∧ (∀ v, h (τ v) = τ (h v)) ∧
      ∀ a b, a ≠ x → b ≠ x → (G.Adj (h a) (h b) ↔ K.Adj a b) := by
    intro x hx
    obtain ⟨g, hg⟩ := hcar x hx
    exact carrier_perm G K τ x hx g hg
  choose H hHx hHc hHa using hH
  have hne : ∀ a (x : Fin n), τ x = x → τ a ≠ a → a ≠ x := fun a x hx ha h => ha (h ▸ hx)
  -- the reference pair part
  set q := pp τ (H x₀ hx₀) (hHc x₀ hx₀) with hq
  have hqP : ∀ u, τ u ≠ u → τ (q u) ≠ q u := fun u hu =>
    (pp_moved_iff τ _ hτ (hHc x₀ hx₀) u).mpr hu
  -- independence of the base point, seen from a fixed vertex
  have hindep : ∀ x (hx : τ x = x) f, τ f = f → ∀ u,
      (G.Adj f (pp τ (H x hx) (hHc x hx) u) ↔ G.Adj f (q u)) := by
    intro x hx f hf u
    rcases pp_indep G K τ hτ hCOP x x₀ hx hx₀ (H x hx) (H x₀ hx₀) (hHc x hx) (hHc x₀ hx₀)
      (hHa x hx) (hHa x₀ hx₀) u with h | h
    · rw [h]
    · rw [h, adj_fixed_tau G τ hG f _ hf]
  -- the carrier at `x` maps the colour of `f` to the Γ-image read through `q`
  have hstep : ∀ x (hx : τ x = x) f, τ f = f → f ≠ x → ∀ u, τ u ≠ u →
      (G.Adj (H x hx f) (q u) ↔ G.Adj f u) := by
    intro x hx f hf hfx u hu
    have hHf : τ (H x hx f) = H x hx f := by rw [← hHc x hx f, hf]
    rw [← hindep x hx _ hHf u, pp_moved τ _ _ u hu, hHa x hx f u hfx (hne u x hx hu)]
    exact hagree f u hf
  -- every colour class is fixed by Γ
  have hstab : ∀ a, τ a = a → ∀ u, τ u ≠ u → (G.Adj a (q u) ↔ G.Adj a u) := by
    intro a ha
    by_contra hnot
    classical
    -- `R f`: `f` has the colour of `a`; `T f`: `f` has the Γ-image of the colour of `a`
    have hcard : ∀ x (hx : τ x = x),
        (Finset.univ.filter (fun f => τ f = f ∧ f ≠ x ∧
          ∀ u, τ u ≠ u → (G.Adj a u ↔ G.Adj f u))).card =
        (Finset.univ.filter (fun f => τ f = f ∧ f ≠ x ∧
          ∀ u, τ u ≠ u → (G.Adj f (q u) ↔ G.Adj a u))).card := by
      intro x hx
      apply Finset.card_bij' (fun f _ => H x hx f) (fun f _ => (H x hx).symm f)
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        obtain ⟨hf1, hf2, hf3⟩ := hf
        refine ⟨by rw [← hHc x hx f, hf1], ?_, ?_⟩
        · intro h
          apply hf2
          apply (H x hx).injective
          rw [h, hHx x hx]
        · intro u hu
          rw [hstep x hx f hf1 hf2 u hu]
          exact (hf3 u hu).symm
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        obtain ⟨hf1, hf2, hf3⟩ := hf
        set e := (H x hx).symm f with he
        have hfe : H x hx e = f := Equiv.apply_symm_apply _ f
        have he1 : τ e = e := by
          apply (H x hx).injective
          rw [hHc x hx e, hfe, hf1]
        have he2 : e ≠ x := by
          intro h
          apply hf2
          rw [← hfe, h, hHx x hx]
        refine ⟨he1, he2, ?_⟩
        intro u hu
        rw [← hf3 u hu, ← hfe]
        exact hstep x hx e he1 he2 u hu
      · intro f _
        exact Equiv.symm_apply_apply _ f
      · intro f _
        exact Equiv.apply_symm_apply _ f
    -- the colour of `a` is not Γ-stable, so `R` and `T` are exclusive
    have hexcl : ∀ z, (∀ u, τ u ≠ u → (G.Adj a u ↔ G.Adj z u)) →
        ¬ ∀ u, τ u ≠ u → (G.Adj z (q u) ↔ G.Adj a u) := by
      intro z hR hT
      apply hnot
      intro u hu
      rw [hR (q u) (hqP u hu)]
      exact hT u hu
    have hTa : ¬ ∀ u, τ u ≠ u → (G.Adj a (q u) ↔ G.Adj a u) := hexcl a (fun _ _ => Iff.rfl)
    by_cases hz : ∃ z, τ z = z ∧ ∀ u, τ u ≠ u → (G.Adj z (q u) ↔ G.Adj a u)
    · obtain ⟨z, hz1, hz2⟩ := hz
      have hza : z ≠ a := by
        rintro rfl
        exact hTa hz2
      have hRz : ¬ ∀ u, τ u ≠ u → (G.Adj a u ↔ G.Adj z u) := fun h => hexcl z h hz2
      have e1 := hcard a ha
      have e2 := hcard z hz1
      have hS : Finset.univ.filter (fun f => τ f = f ∧ f ≠ z ∧
            ∀ u, τ u ≠ u → (G.Adj a u ↔ G.Adj f u)) =
          insert a (Finset.univ.filter (fun f => τ f = f ∧ f ≠ a ∧
            ∀ u, τ u ≠ u → (G.Adj a u ↔ G.Adj f u))) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hfa : f = a
          · exact Or.inl hfa
          · exact Or.inr ⟨h1, hfa, h3⟩
        · rintro (rfl | ⟨h1, _, h3⟩)
          · exact ⟨ha, fun h => hza h.symm, fun _ _ => Iff.rfl⟩
          · refine ⟨h1, ?_, h3⟩
            rintro rfl
            exact hRz h3
      have hT : Finset.univ.filter (fun f => τ f = f ∧ f ≠ a ∧
            ∀ u, τ u ≠ u → (G.Adj f (q u) ↔ G.Adj a u)) =
          insert z (Finset.univ.filter (fun f => τ f = f ∧ f ≠ z ∧
            ∀ u, τ u ≠ u → (G.Adj f (q u) ↔ G.Adj a u))) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hfz : f = z
          · exact Or.inl hfz
          · exact Or.inr ⟨h1, hfz, h3⟩
        · rintro (rfl | ⟨h1, _, h3⟩)
          · exact ⟨hz1, hza, hz2⟩
          · refine ⟨h1, ?_, h3⟩
            rintro rfl
            exact hTa h3
      rw [hS, Finset.card_insert_of_notMem (by simp)] at e2
      rw [hT, Finset.card_insert_of_notMem (by simp)] at e1
      omega
    · -- no vertex carries the image colour: compare at a second fixed vertex
      obtain ⟨y, hy, hya⟩ : ∃ y, τ y = y ∧ y ≠ a := by
        by_cases h : x₀ = a
        · exact ⟨y₀, hy₀, fun h' => hxy (h.trans h'.symm)⟩
        · exact ⟨x₀, hx₀, h⟩
      have e := hcard y hy
      have hpos : 0 < (Finset.univ.filter (fun f => τ f = f ∧ f ≠ y ∧
          ∀ u, τ u ≠ u → (G.Adj a u ↔ G.Adj f u))).card :=
        Finset.card_pos.mpr ⟨a, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ha, fun h => hya h.symm, by simp⟩⟩
      have hzero : (Finset.univ.filter (fun f => τ f = f ∧ f ≠ y ∧
          ∀ u, τ u ≠ u → (G.Adj f (q u) ↔ G.Adj a u))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro f - ⟨h1, -, h3⟩
        exact hz ⟨f, h1, h3⟩
      omega
  refine ⟨{ toEquiv := q, map_rel_iff' := ?_ }⟩
  intro a b
  change G.Adj (q a) (q b) ↔ K.Adj a b
  by_cases ha : τ a = a
  · by_cases hb : τ b = b
    · rw [pp_fixed τ _ _ a ha, pp_fixed τ _ _ b hb]
      exact (hagree a b ha).symm
    · rw [pp_fixed τ _ _ a ha, hstab a ha b hb]
      exact (hagree a b ha).symm
  · by_cases hb : τ b = b
    · rw [pp_fixed τ _ _ b hb, G.adj_comm, K.adj_comm, hstab b hb a ha]
      exact (hagree b a hb).symm
    · rw [pp_moved τ _ _ a ha, pp_moved τ _ _ b hb]
      exact hHa x₀ hx₀ a b (hne a x₀ hx₀ ha) (hne b x₀ hx₀ hb)



/-- The consumer of the r24 draft, now unconditional (local compilation only). -/
theorem pair_rigid_connected_reconstruct : PairRigidConnectedReconstruct :=
  pairRigidConnectedReconstruct_of_gluing gluing_at_fixed

/-- Exact-type check against the verbatim copied statement. -/
example : GluingAtFixed := gluing_at_fixed

end Recon.Scratch.PairPart

#print axioms Recon.Scratch.PairPart.carrier_perm
#print axioms Recon.Scratch.PairPart.pp_indep
#print axioms Recon.Scratch.PairPart.gluing_at_fixed
#print axioms Recon.Scratch.PairPart.pair_rigid_connected_reconstruct
#print axioms Recon.Scratch.PairPart.carrier_of_pair_rigid_connected
#print axioms Recon.Scratch.PairPart.pairRigidConnectedReconstruct_of_gluing
