import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts

import Recon.Statements.S_kelly_walk_class_iso

namespace Recon.Checked.L_kelly_walk_class_iso

open SimpleGraph Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts

variable {n : ℕ} {W : Type} [Fintype W]

/-- Weight of a map at the point `c`: `Π_a x(φ a) · Π_{i outside} (1 + x_i c)`. -/
noncomputable def tw (x : Fin n → ℝ) (c : ℝ) (φ : W → Fin n) : ℝ :=
  (∏ a, x (φ a)) * ∏ i ∈ out φ, (1 + x i * c)

/-- The checked polynomial identity, evaluated at a real point. -/
lemma eval_al (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) {t : ℝ} (ht : (n : ℝ) < t)
    (F : SimpleGraph W) (hW : Fintype.card W < n) (c : ℝ) :
    indSum F G (tw (xv t G) c) = indSum F K (tw (xv t G) c) := by
  have h := gp_al hn G K g ht (n - Fintype.card W - 1) W F (by omega)
  have h1 := congrArg (Polynomial.eval c) h
  rw [gp_eval, gp_eval, ← xv_al hn G K g ht] at h1
  exact h1

/-- A level set vertex outside the copy kills the weight at `c = -1/ξ`. -/
lemma tw_zero (x : Fin n → ℝ) (ξ : ℝ) (φ : W → Fin n) (i : Fin n) (hi : x i = ξ) (hξ : ξ ≠ 0)
    (hout : i ∉ Set.range φ) : tw x (-ξ⁻¹) φ = 0 := by
  unfold tw
  have h : ∏ j ∈ out φ, (1 + x j * -ξ⁻¹) = 0 := by
    have hmem : i ∈ out φ := by
      simp only [out, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hout
    refine Finset.prod_eq_zero (i := i) hmem ?_
    rw [hi, mul_neg, mul_inv_cancel₀ hξ]
    norm_num
  rw [h, mul_zero]

lemma indSum_pos_of (F : SimpleGraph W) (X : SimpleGraph (Fin n)) (P : (W → Fin n) → Prop)
    (φ₀ : W → Fin n) (h0 : IsInd F X φ₀) (hP : P φ₀) :
    0 < indSum F X (fun φ => if P φ then (1 : ℝ) else 0) := by
  unfold indSum
  refine Finset.sum_pos' (fun φ _ => by beta_reduce; split_ifs <;> norm_num)
    ⟨φ₀, Finset.mem_univ _, ?_⟩
  beta_reduce
  rw [ite_eq_left h0, ite_eq_left hP]
  exact one_pos

lemma indSum_zero_of (F : SimpleGraph W) (X : SimpleGraph (Fin n)) (P : (W → Fin n) → Prop)
    (h : ∀ φ, IsInd F X φ → ¬ P φ) :
    indSum F X (fun φ => if P φ then (1 : ℝ) else 0) = 0 := by
  unfold indSum
  refine Finset.sum_eq_zero fun φ _ => ?_
  beta_reduce
  by_cases hi : IsInd F X φ
  · rw [ite_eq_left hi, ite_eq_right (h φ hi)]
  · rw [ite_eq_right hi]

/-- An injection from a finite set `C` into the ambient type whose range is not `C` misses a
point of `C`. -/
lemma miss_class (C : Set (Fin n)) (φ : C → Fin n) (hφ : Function.Injective φ)
    (hr : Set.range φ ≠ C) : ∃ i, i ∈ C ∧ i ∉ Set.range φ := by
  by_contra hcon
  push Not at hcon
  apply hr
  have h1 : (Finset.univ.image φ).card = Fintype.card C := by
    rw [Finset.card_image_of_injective _ hφ, Finset.card_univ]
  have h2 : C.toFinset.card = Fintype.card C := Set.toFinset_card C
  have hsub : C.toFinset ⊆ Finset.univ.image φ := by
    intro i hi
    obtain ⟨a, ha⟩ := hcon i (Set.mem_toFinset.mp hi)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h1, h2])
  ext i
  constructor
  · rintro ⟨a, ha⟩
    have : i ∈ Finset.univ.image φ := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
    rw [← heq] at this
    exact Set.mem_toFinset.mp this
  · exact hcon i

/-- **The subgraph induced on a walk level set, aligned form.** -/
theorem class_iso_al (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) {t : ℝ} (ht : (n : ℝ) < t) (ξ : ℝ)
    (hne : ∃ v, xv t G v ≠ ξ) :
    Nonempty (G.induce {v | xv t G v = ξ} ≃g K.induce {v | xv t G v = ξ}) := by
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  set x := xv t G with hx
  set C : Set (Fin n) := {v | x v = ξ} with hC
  have hW : Fintype.card C < n := by
    obtain ⟨v, hv⟩ := hne
    have h := Fintype.card_subtype_lt (p := fun v => x v = ξ) (x := v) hv
    rw [Fintype.card_fin] at h
    exact lt_of_eq_of_lt (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)) h
  have hev := eval_al hn G K g ht (G.induce C) hW (-ξ⁻¹)
  set D : ℝ := ∏ i ∈ Finset.univ.filter (fun i => i ∉ C), (1 + x i * -ξ⁻¹) with hD
  have hD0 : D ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hiC : x i ≠ ξ := by simpa [hC] using hi
    by_cases hξ : ξ = 0
    · rw [hξ]; simp
    · intro h0
      apply hiC
      field_simp at h0
      linarith
  have key : ∀ X : SimpleGraph (Fin n), indSum (G.induce C) X (tw x (-ξ⁻¹))
      = (ξ ^ Fintype.card C * D) *
        indSum (G.induce C) X (fun φ => if Set.range φ = C then (1 : ℝ) else 0) := by
    intro X
    unfold indSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    beta_reduce
    by_cases h : IsInd (G.induce C) X φ
    · by_cases hr : Set.range φ = C
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left hr, mul_one]
        unfold tw
        have hmem : ∀ a, x (φ a) = ξ := fun a => by
          have : φ a ∈ C := by rw [← hr]; exact ⟨a, rfl⟩
          exact this
        have hout : out φ = Finset.univ.filter (fun i => i ∉ C) := by
          ext i
          simp only [out, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hr]
        rw [hout, Finset.prod_congr rfl fun a _ => hmem a, Finset.prod_const, Finset.card_univ]
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right hr, mul_zero]
        obtain ⟨i, hi, ho⟩ := miss_class C φ h.1 hr
        have hpos := xv_pos G ht' i
        have hi' : x i = ξ := hi
        exact tw_zero x ξ φ i hi' (by rw [← hi']; exact hpos.ne') ho
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [key G, key K] at hev
  have hκ : ξ ^ Fintype.card C * D ≠ 0 := by
    refine mul_ne_zero ?_ hD0
    by_cases hemp : Fintype.card C = 0
    · rw [hemp, pow_zero]; exact one_ne_zero
    · obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hemp)
      have hpos := xv_pos G ht' i
      have hi' : x i = ξ := hi
      exact pow_ne_zero _ (by rw [← hi']; exact hpos.ne')
  have hcount := mul_left_cancel₀ hκ hev
  have hG : IsInd (G.induce C) G (fun a : C => (a : Fin n)) ∧
      Set.range (fun a : C => (a : Fin n)) = C :=
    ⟨⟨Subtype.val_injective, fun a b => Iff.rfl⟩, Subtype.range_coe⟩
  have hGpos : 0 < indSum (G.induce C) G (fun φ => if Set.range φ = C then (1 : ℝ) else 0) :=
    indSum_pos_of (G.induce C) G (fun φ => Set.range φ = C) _ hG.1 hG.2
  rw [hcount] at hGpos
  obtain ⟨φ, hφ⟩ : ∃ φ : C → Fin n, IsInd (G.induce C) K φ ∧ Set.range φ = C := by
    by_contra hcon
    push Not at hcon
    exact lt_irrefl _ (lt_of_lt_of_eq hGpos
      (indSum_zero_of (G.induce C) K (fun φ => Set.range φ = C) hcon))
  obtain ⟨⟨hinj, hadj⟩, hr⟩ := hφ
  have hmem : ∀ a : C, φ a ∈ C := fun a => by rw [← hr]; exact ⟨a, rfl⟩
  let f : C → C := fun a => ⟨φ a, hmem a⟩
  have hf : Function.Injective f := fun a b h => hinj (congrArg Subtype.val h)
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  exact ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} => hadj a b }⟩

theorem main : Recon.Statements.S_kelly_walk_class_iso := by
  intro n hn G H hGH t ht x y hx hy ξ hne
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  have key : ∀ (X : SimpleGraph (Fin n)) (z : Fin n → ℝ),
      (∀ v : Fin n, t * z v = 1 + ∑ u : Fin n, Set.indicator (X.neighborSet v) z u) →
      z = xv t X := by
    intro X z hz
    refine sub_eq_zero.mp (dom X ht' _ fun v => ?_)
    have h1 := hz v
    have h2 := xv_eq X ht' v
    have h3 : ∑ u : Fin n, Set.indicator (X.neighborSet v) z u = ∑ u : Fin n, ad X v u * z u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : X.Adj v u <;> simp [Set.indicator, ad, h]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith
  obtain rfl := key G x hx
  obtain rfl := key H y hy
  obtain ⟨σ, hσ⟩ := hGH
  obtain ⟨e⟩ := class_iso_al hn G (H.comap σ) (align G H σ hσ) ht ξ hne
  have hval : ∀ v, xv t H (σ v) = xv t G v := walk_value_eq hn G H σ hσ t ht
  let f : ({v | xv t G v = ξ} : Set (Fin n)) → ({w | xv t H w = ξ} : Set (Fin n)) :=
    fun a => ⟨σ a, by
      have h := a.2
      simp only [Set.mem_ofPred_eq] at h ⊢
      rw [hval, h]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (σ.injective (congrArg Subtype.val h))
    · rintro ⟨w, hw⟩
      simp only [Set.mem_ofPred_eq] at hw
      refine ⟨⟨σ.symm w, ?_⟩, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        rw [← hval, Equiv.apply_symm_apply, hw]
      · exact Subtype.ext (Equiv.apply_symm_apply σ w)
  exact ⟨e.trans { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := Iff.rfl }⟩

/-- Anchor graph: the path `0 - 1 - 2`. -/
def pathThree : SimpleGraph (Fin 3) where
  Adj a b := a ≠ b ∧ (a = 1 ∨ b = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Anchor, non-vacuity: on the path `0 - 1 - 2` with `t = 4` the walk values are
`5/14, 3/7, 5/14`. The graph is not regular, the value `5/14` is not taken by every vertex, and
it is taken by two different vertices. -/
theorem anchor_two_equal_values :
    (¬ ∃ d : ℕ, ∀ v, (pathThree.neighborSet v).ncard = d) ∧
    ∃ x : Fin 3 → ℝ, ((3 : ℕ) : ℝ) < 4 ∧
      (∀ v : Fin 3, 4 * x v = 1 + ∑ u : Fin 3, Set.indicator (pathThree.neighborSet v) x u) ∧
      ∃ ξ : ℝ, (∃ v, x v ≠ ξ) ∧ ∃ u v, u ≠ v ∧ x u = ξ ∧ x v = ξ := by
  constructor
  · rintro ⟨d, hd⟩
    have h0 : pathThree.neighborSet 0 = {1} := by
      ext v; fin_cases v <;> simp [pathThree]
    have h1 : pathThree.neighborSet 1 = {0, 2} := by
      ext v; fin_cases v <;> simp [pathThree]
    have e0 := hd 0
    have e1 := hd 1
    rw [h0, Set.ncard_singleton] at e0
    rw [h1, Set.ncard_pair (by decide)] at e1
    omega
  · refine ⟨![5 / 14, 3 / 7, 5 / 14], by norm_num, ?_, 5 / 14, ⟨1, by norm_num⟩,
      0, 2, by decide, by simp, by simp⟩
    intro v
    fin_cases v <;> simp [Fin.sum_univ_three, Set.indicator, pathThree] <;> norm_num

end Recon.Checked.L_kelly_walk_class_iso

theorem Recon.Checked.L_kelly_walk_class_iso : Recon.Statements.S_kelly_walk_class_iso :=
  Recon.Checked.L_kelly_walk_class_iso.main
