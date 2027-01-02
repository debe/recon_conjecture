import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Checked.L_found_distinct_walks__signed_system
import Recon.Statements.S_found_one_twin_pair__doubled_node_system

open Recon.Checked.L_found_distinct_walks__signed_system.P16 (sgnPoly)
open Recon.Checked.L_found_distinct_walks__signed_system.P17 (newton_coeff)
open Recon.Checked.L_found_distinct_walks__signed_system.P20 (tauA tauB)
open Recon.Checked.L_found_distinct_walks__signed_system.P21 (Alt_N42a Enu_N42a Lp_N42a alt_N42a cs_N42a deriv_prod_N42a enu_exists_N42a enu_inj_N42a enu_lt_N42a grow_N42a half_N42a sgn_zero_N42a supp_card_N42a)
open Recon.Checked.L_found_distinct_walks__signed_system.P23 (one_repeat_N42b pattern_N42b prod_sign_N42b)
open Recon.Checked.L_found_distinct_walks__signed_system.P27 (Tb_N42d Tb_succ_N42d Tt_N42d Tt_succ_N42d tauA_eq_N42d)
open Recon.Checked.L_found_distinct_walks__signed_system.P29 (enu_refl_N42e omit_N42e)
open Recon.Checked.L_found_distinct_walks__signed_system.P6 (psum)
open Recon.Checked.L_found_distinct_walks__signed_system.P7 (sign_test)
namespace Recon.Checked.L_found_one_twin_pair__doubled_node_system
open Classical Polynomial
def RowSys2 {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ) (k : ι) : Prop :=
  Function.Injective u ∧ (∀ i j, M i j = M j i) ∧ (∀ i, M i i = 0) ∧
    (∀ i j, i ≠ k → j ≠ k → (M i j = 0 ∨ M i j = 1 ∨ M i j = -1)) ∧
    (∀ i, -2 ≤ M i k ∧ M i k ≤ 2) ∧ (∀ i, ∃ j, M i j ≠ 0) ∧ 3 ≤ p ∧
    (∀ e < p, ∀ i, ∑ j, (M i j : Hyperreal) * u j ^ e = 0) ∧
    (∀ i, ∑ j, (M i j : Hyperreal) / (u i - u j) = 0)
def RowSys2Card (c : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ) (k : ι),
    RowSys2 u M p k → 2 * p + c ≤ Fintype.card ι
def WEnu {κ : Type} [Fintype κ] (v : κ → Hyperreal) (ν : ℕ → κ) : Prop :=
  (∀ a b, a ≤ b → b < Fintype.card κ → v (ν a) ≤ v (ν b)) ∧
    (∀ j, ∃ r < Fintype.card κ, ν r = j) ∧
    ∀ a b, a < Fintype.card κ → b < Fintype.card κ → ν a = ν b → a = b
lemma wenu_exists {κ : Type} [Fintype κ] [Nonempty κ] (v : κ → Hyperreal) : ∃ ν, WEnu v ν := by
  let e0 : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let f : Fin (Fintype.card κ) → Hyperreal := fun a => v (e0 a)
  have hm : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  refine ⟨fun r => if h : r < Fintype.card κ then e0 (Tuple.sort f ⟨r, h⟩)
    else Classical.arbitrary κ, ?_, ?_, ?_⟩
  · intro a b hab hb
    have ha : a < Fintype.card κ := lt_of_le_of_lt hab hb
    simp only [ha, hb, dite_true]
    exact hm (Fin.mk_le_mk.mpr hab)
  · intro j
    obtain ⟨r, hr⟩ := (Tuple.sort f).surjective (e0.symm j)
    refine ⟨r, r.2, ?_⟩
    simp only [r.2, dite_true, Fin.eta, hr, Equiv.apply_symm_apply]
  · intro a b ha hb h
    simp only [ha, hb, dite_true] at h
    have := (Tuple.sort f).injective (e0.injective h)
    simpa using this
lemma wenu_sum {κ : Type} [Fintype κ] {v : κ → Hyperreal} {ν : ℕ → κ} (he : WEnu v ν)
    {α : Type*} [AddCommMonoid α] (g : κ → α) :
    ∑ h ∈ Finset.range (Fintype.card κ), g (ν h) = ∑ j, g j := by
  refine Finset.sum_bij (fun h _ => ν h) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    exact he.2.2 a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  · intro j _
    obtain ⟨r, hr, rfl⟩ := he.2.1 j
    exact ⟨r, Finset.mem_range.mpr hr, rfl⟩
lemma wenu_seg {κ : Type} [Fintype κ] {v : κ → Hyperreal} {ν : ℕ → κ} (he : WEnu v ν)
    (Q : κ → Prop) (hQ : ∀ a b, a ≤ b → b < Fintype.card κ → Q (ν b) → Q (ν a)) (h : ℕ)
    (hh : h < Fintype.card κ) : Q (ν h) ↔ h < (Finset.univ.filter Q).card := by
  have hc : (Finset.univ.filter Q).card =
      ((Finset.range (Fintype.card κ)).filter fun r => Q (ν r)).card := by
    symm
    refine Finset.card_bij (fun r _ => ν r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hr ⊢
      exact hr.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      exact he.2.2 a b ha.1 hb.1 hab
    · intro j hj
      obtain ⟨r, hr, rfl⟩ := he.2.1 j
      exact ⟨r, by simpa using ⟨hr, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  rw [hc]
  constructor
  · intro hq
    have h1 : Finset.range (h + 1) ⊆
        (Finset.range (Fintype.card κ)).filter fun r => Q (ν r) := by
      intro r hr
      simp only [Finset.mem_range] at hr
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hQ r h (by omega) hh hq⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    omega
  · intro hlt
    by_contra hq
    have h1 : ((Finset.range (Fintype.card κ)).filter fun r => Q (ν r)) ⊆ Finset.range h := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      simp only [Finset.mem_range]
      by_contra hc2
      exact hq (hQ h r (by omega) hr.1 hr.2)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    omega
lemma wenu_psum {κ : Type} [Fintype κ] {v : κ → Hyperreal} {ν : ℕ → κ} (he : WEnu v ν)
    (Q : κ → Prop) (hQ : ∀ a b, a ≤ b → b < Fintype.card κ → Q (ν b) → Q (ν a)) (g : κ → ℤ) :
    ∑ j ∈ Finset.univ.filter Q, g j = ∑ h ∈ Finset.range (Finset.univ.filter Q).card, g (ν h) := by
  symm
  have ht : (Finset.univ.filter Q).card ≤ Fintype.card κ := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_le _ _
  refine Finset.sum_bij (fun h _ => ν h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    simp only [Finset.mem_range] at hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (wenu_seg he Q hQ h (by omega)).mpr hh
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    exact he.2.2 a b (by omega) (by omega) hab
  · intro j hj
    obtain ⟨r, hr, rfl⟩ := he.2.1 j
    refine ⟨r, ?_, rfl⟩
    simp only [Finset.mem_range]
    exact (wenu_seg he Q hQ r hr).mp (Finset.mem_filter.mp hj).2
lemma alt_weak {κ : Type} [Fintype κ] [Nonempty κ] {v : κ → Hyperreal} {ν : ℕ → κ}
    (he : WEnu v ν) (σ : κ → ℤ) (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (hc : ∀ a b, v a = v b → σ a = σ b) (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ a < p, ∑ j, (σ j : Hyperreal) * v j ^ a = 0) :
    Alt_N42a (fun k => ∑ h ∈ Finset.range (k + 1), σ (ν h)) (Fintype.card κ) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  set S : Finset Hyperreal := Finset.univ.image v with hS
  set w : S → Hyperreal := fun x =>
    ((∑ j ∈ Finset.univ.filter (fun j => v j = x.1), σ j : ℤ) : Hyperreal) with hw
  set T : Hyperreal → ℤ := fun y => ∑ j ∈ Finset.univ.filter (fun j => v j ≤ y), σ j with hT
  have hinj : Function.Injective (fun x : S => (x : Hyperreal)) := Subtype.val_injective
  have hw0 : w ≠ 0 := by
    obtain ⟨j0⟩ := (inferInstance : Nonempty κ)
    intro h0
    have h1 := congrFun h0 ⟨v j0, Finset.mem_image_of_mem v (Finset.mem_univ j0)⟩
    simp only [hw, Pi.zero_apply] at h1
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => v j = v j0), σ j
        = ((Finset.univ.filter (fun j => v j = v j0)).card : ℤ) * σ j0 := by
      rw [Finset.sum_congr rfl fun j hj => hc j j0 (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    have h3 : 0 < (Finset.univ.filter (fun j => v j = v j0)).card :=
      Finset.card_pos.mpr ⟨j0, by simp⟩
    have h4 : (∑ j ∈ Finset.univ.filter (fun j => v j = v j0), σ j : ℤ) = 0 := by
      exact_mod_cast h1
    rw [h2] at h4
    rcases hσ j0 with h5 | h5 <;> rw [h5] at h4 <;> omega
  have hmom : ∀ a ≤ q, ∑ x : S, w x * (x : Hyperreal) ^ a = 0 := by
    intro a ha
    rw [← h a (by omega)]
    rw [Finset.sum_coe_sort S (fun x => ((∑ j ∈ Finset.univ.filter (fun j => v j = x), σ j : ℤ) :
      Hyperreal) * x ^ a)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := v)
      (fun j _ => Finset.mem_image_of_mem v (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hps : ∀ x : S, psum (fun x : S => (x : Hyperreal)) w x = ((T x.1 : ℤ) : Hyperreal) := by
    intro x
    unfold psum
    simp only [hT, hw]
    rw [Finset.sum_filter, Finset.sum_coe_sort S (fun y => if y ≤ x.1 then
      ((∑ j ∈ Finset.univ.filter (fun j => v j = y), σ j : ℤ) : Hyperreal) else 0)]
    push_cast
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun j => v j ≤ x.1)) (t := S)
      (g := v) (fun j _ => Finset.mem_image_of_mem v (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hj => ⟨by rw [hj]; exact hy, hj⟩
      · exact fun hj => hj.2
    · symm
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact absurd (hj.2 ▸ hj.1) hy
  obtain ⟨s, h1, h2, h3⟩ := sign_test (fun x : S => (x : Hyperreal)) hinj w hw0 q hmom
  have hQ : ∀ y : Hyperreal, ∀ a b, a ≤ b → b < Fintype.card κ → v (ν b) ≤ y → v (ν a) ≤ y :=
    fun y a b hab hb hy => le_trans (he.1 a b hab hb) hy
  set t : Hyperreal → ℕ := fun y => (Finset.univ.filter (fun j => v j ≤ y)).card with ht
  have hTt : ∀ y, T y = ∑ h ∈ Finset.range (t y), σ (ν h) := fun y =>
    wenu_psum he (fun j => v j ≤ y) (hQ y) σ
  have htle : ∀ y, t y ≤ Fintype.card κ := by
    intro y
    rw [← Finset.card_univ]
    exact Finset.card_filter_le _ _
  have hT0 : ∀ k, T (s k).1 ≠ 0 := by
    intro k
    have := h2 k
    rw [hps] at this
    exact_mod_cast this
  have htpos : ∀ k, 0 < t (s k).1 := by
    intro k
    by_contra hcon
    have h0 : t (s k).1 = 0 := by omega
    have := hTt (s k).1
    rw [h0, Finset.range_zero, Finset.sum_empty] at this
    exact hT0 k this
  have hD : ∀ k, ∑ h ∈ Finset.range (t (s k).1 - 1 + 1), σ (ν h) = T (s k).1 := by
    intro k
    rw [hTt, show t (s k).1 - 1 + 1 = t (s k).1 by have := htpos k; omega]
  refine ⟨fun i => if hi : i < q + 1 then t (s ⟨i, hi⟩).1 - 1 else 0, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    refine ⟨by have := htle (s ⟨i, hi⟩).1; have := htpos ⟨i, hi⟩; omega, ?_⟩
    rw [hD]
    exact hT0 _
  · intro i hi
    have hi' : i < q + 1 := by omega
    simp only [hi, hi', dite_true]
    have h4 := h3 ⟨i, by omega⟩
    rw [hps, hps] at h4
    have h5 : T (s ⟨i, hi'⟩).1 * T (s ⟨i + 1, hi⟩).1 < 0 := by exact_mod_cast h4
    have hlt : (s ⟨i, hi'⟩).1 < (s ⟨i + 1, hi⟩).1 := h1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have h6 : t (s ⟨i, hi'⟩).1 ≤ t (s ⟨i + 1, hi⟩).1 := by
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hj hlt.le
    have h7 : t (s ⟨i, hi'⟩).1 ≠ t (s ⟨i + 1, hi⟩).1 := by
      intro heq
      have h8 : T (s ⟨i, hi'⟩).1 = T (s ⟨i + 1, hi⟩).1 := by rw [hTt, hTt, heq]
      rw [h8] at h5
      exact absurd h5 (not_lt.mpr (mul_self_nonneg _))
    refine ⟨by have := htpos ⟨i, hi'⟩; omega, ?_⟩
    rw [hD, hD]
    exact h5
def WR {κ : Type} [Fintype κ] (v : κ → Hyperreal) (σ : κ → ℤ) (z : Hyperreal) (p : ℕ) : Prop :=
  (∀ a b, v a = v b → σ a = σ b) ∧ (∀ k, σ k = 1 ∨ σ k = -1) ∧ (∀ k, v k ≠ z) ∧ 1 ≤ p ∧
    (∀ a < p, ∑ k, (σ k : Hyperreal) * v k ^ a = 0) ∧ ∑ k, (σ k : Hyperreal) / (z - v k) = 0
lemma cs_eq_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) : cs_N42a v σ z 1 = cs_N42a v σ z (-1) := by
  have h1 : ∑ k, (σ k : Hyperreal) / (z - v k) = cs_N42a v σ z 1 - cs_N42a v σ z (-1) := by
    unfold cs_N42a
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases h.2.1 j with h | h <;> simp [h, neg_div]
  rw [h.2.2.2.2.2] at h1
  exact (sub_eq_zero.mp h1.symm)
lemma Lp_deriv_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) :
    (derivative (Lp_N42a v σ)).eval z = (Lp_N42a v σ).eval z * cs_N42a v σ z 1 := by
  have h1 := deriv_prod_N42a v z (Finset.univ.filter fun j => σ j = 1) fun k _ => h.2.2.1 k
  have h2 := deriv_prod_N42a v z (Finset.univ.filter fun j => σ j = -1) fun k _ => h.2.2.1 k
  have h3 := cs_eq_w h
  unfold Lp_N42a sgnPoly
  rw [derivative_sub, eval_sub, eval_sub, h1, h2]
  change _ * cs_N42a v σ z 1 - _ * cs_N42a v σ z (-1) = _
  rw [← h3]; ring
lemma Lp_node_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) (k : κ) :
    (Lp_N42a v σ).eval (v k) = -(σ k : Hyperreal) * (sgnPoly v σ (-σ k)).eval (v k) := by
  have h0 := sgn_zero_N42a v σ k
  unfold Lp_N42a
  rcases h.2.1 k with h1 | h1 <;> rw [h1] at h0 ⊢ <;> simp [h0]
lemma sgn_ne_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) (k : κ) : (sgnPoly v σ (-σ k)).eval (v k) ≠ 0 := by
  unfold sgnPoly
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [eval_sub, eval_X, eval_C]
  refine sub_ne_zero.mpr fun hc => ?_
  have h1 := h.1 _ _ hc
  rcases h.2.1 k with h2 | h2 <;> omega
lemma Lp_ne_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) (k : κ) : (Lp_N42a v σ).eval (v k) ≠ 0 := by
  rw [Lp_node_w h]
  refine mul_ne_zero ?_ (sgn_ne_w h k)
  rcases h.2.1 k with h1 | h1 <;> simp [h1]
lemma Lp_lin_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) (hl : (Finset.univ.filter fun j => σ j = 1).card ≤ p + 1) :
    ∃ a b : Hyperreal, (∀ w, (Lp_N42a v σ).eval w = a + b * w) ∧ b = (a + b * z) * cs_N42a v σ z 1 ∧
      ((Finset.univ.filter fun j => σ j = 1).card ≤ p → b = 0) := by
  have hc := newton_coeff v σ (fun j => Or.inr (h.2.1 j)) p h.2.2.2.1 h.2.2.2.2.1
  have hL : Lp_N42a v σ = C ((Lp_N42a v σ).coeff 0) + C ((Lp_N42a v σ).coeff 1) * X := by
    ext d
    rcases d with _ | _ | d
    · simp
    · simp
    · rw [Lp_N42a, hc (d + 1 + 1) (by omega)]
      simp
  refine ⟨(Lp_N42a v σ).coeff 0, (Lp_N42a v σ).coeff 1, ?_, ?_, ?_⟩
  · intro w
    conv_lhs => rw [hL]
    simp
  · have h1 := Lp_deriv_w h
    rw [hL] at h1
    simpa using h1
  · intro h2
    exact hc 1 (by omega)
lemma flip_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) {ν : ℕ → κ} (he : WEnu v ν) (l r : ℕ) (hl : Fintype.card κ = 2 * l)
    (hr : r + 1 < 2 * l) (hs : σ (ν (r + 1)) = -σ (ν r)) :
    0 < (-1 : Hyperreal) ^ r * ((Lp_N42a v σ).eval (v (ν r)) * (Lp_N42a v σ).eval (v (ν (r + 1)))) := by
  have h1 := Lp_node_w h (ν r)
  have h2 := Lp_node_w h (ν (r + 1))
  have hσ := h.2.1 (ν r)
  rw [hs, neg_neg] at h2
  have h3 := prod_sign_N42b v (v (ν r)) (Finset.univ.filter fun j => σ j = -σ (ν r)) (by
    intro j hj hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := h.1 _ _ hc; omega)
  have h4 := prod_sign_N42b v (v (ν (r + 1))) (Finset.univ.filter fun j => σ j = σ (ν r)) (by
    intro j hj hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := h.1 _ _ hc; omega)
  have h5 : (sgnPoly v σ (-σ (ν r))).eval (v (ν r)) =
      ∏ j ∈ Finset.univ.filter (fun j => σ j = -σ (ν r)), (v (ν r) - v j) := by
    unfold sgnPoly; rw [eval_prod]; simp
  have h6 : (sgnPoly v σ (σ (ν r))).eval (v (ν (r + 1))) =
      ∏ j ∈ Finset.univ.filter (fun j => σ j = σ (ν r)), (v (ν (r + 1)) - v j) := by
    unfold sgnPoly; rw [eval_prod]; simp
  rw [← h5] at h3
  rw [← h6] at h4
  have hc : ((Finset.univ.filter fun j => σ j = -σ (ν r)).filter fun j => v (ν r) < v j).card +
      ((Finset.univ.filter fun j => σ j = σ (ν r)).filter fun j => v (ν (r + 1)) < v j).card +
      (r + 1) = 2 * l := by
    suffices hh : ((Finset.univ.filter fun j => σ j = -σ (ν r)).filter
        fun j => v (ν r) < v j).card + ((Finset.univ.filter fun j => σ j = σ (ν r)).filter
        fun j => v (ν (r + 1)) < v j).card = Fintype.card κ - (r + 1) by omega
    have hI : ((Finset.range (Fintype.card κ)).filter fun k => r + 1 ≤ k).card
        = Fintype.card κ - (r + 1) := by
      have : ((Finset.range (Fintype.card κ)).filter fun k => r + 1 ≤ k)
          = Finset.Ico (r + 1) (Fintype.card κ) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [this, Nat.card_Ico]
    rw [← hI, Finset.filter_filter, Finset.filter_filter, Finset.card_filter, Finset.card_filter,
      Finset.card_filter, ← Finset.sum_add_distrib, ← wenu_sum he]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < Fintype.card κ := Finset.mem_range.mp hk
    have b1 := h.2.1 (ν k)
    have hr1 : r + 1 < Fintype.card κ := by omega
    rcases Nat.lt_or_ge k (r + 1) with c | c
    · have c1 : v (ν k) ≤ v (ν r) := he.1 k r (by omega) (by omega)
      have c2 : v (ν k) ≤ v (ν (r + 1)) := he.1 k (r + 1) (by omega) hr1
      have c3 : ¬ r + 1 ≤ k := by omega
      simp [c3, not_lt.mpr c1, not_lt.mpr c2]
    · have c1 : v (ν r) ≤ v (ν k) := he.1 r k (by omega) hk'
      have c2 : v (ν (r + 1)) ≤ v (ν k) := he.1 (r + 1) k c hk'
      by_cases c3 : σ (ν k) = σ (ν r)
      · have c4 : σ (ν k) ≠ -σ (ν r) := by omega
        have c5 : v (ν (r + 1)) < v (ν k) := lt_of_le_of_ne c2 fun hh => by
          have := h.1 _ _ hh; omega
        have c6 : σ (ν r) ≠ -σ (ν r) := by omega
        simp [c, c3, c5, c6]
      · have c4 : σ (ν k) = -σ (ν r) := by omega
        have c5 : v (ν r) < v (ν k) := lt_of_le_of_ne c1 fun hh => by
          have := h.1 _ _ hh; omega
        have c6 : -σ (ν r) ≠ σ (ν r) := by omega
        simp [c, c4, c5, c6]
  have h7 := mul_pos h3 h4
  have h8 : (-1 : Hyperreal) ^ ((Finset.univ.filter fun j => σ j = -σ (ν r)).filter
      fun j => v (ν r) < v j).card * (-1 : Hyperreal) ^ ((Finset.univ.filter
      fun j => σ j = σ (ν r)).filter fun j => v (ν (r + 1)) < v j).card = -(-1) ^ r := by
    rw [← pow_add]
    generalize ((Finset.univ.filter fun j => σ j = -σ (ν r)).filter
      fun j => v (ν r) < v j).card + ((Finset.univ.filter
      fun j => σ j = σ (ν r)).filter fun j => v (ν (r + 1)) < v j).card = q at hc
    have h9 : (-1 : Hyperreal) ^ (q + (r + 1)) = 1 := by
      rw [hc]; exact Even.neg_one_pow ⟨l, by ring⟩
    have h10 : (-1 : Hyperreal) ^ (r + 1) * (-1) ^ (r + 1) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨r + 1, rfl⟩
    rw [pow_add] at h9
    calc (-1 : Hyperreal) ^ q = (-1) ^ q * ((-1) ^ (r + 1) * (-1) ^ (r + 1)) := by rw [h10, mul_one]
      _ = ((-1) ^ q * (-1) ^ (r + 1)) * (-1) ^ (r + 1) := by ring
      _ = _ := by rw [h9, pow_succ]; ring
  have h11 : ((σ (ν r) : ℤ) : Hyperreal) * (σ (ν r) : Hyperreal) = 1 := by
    rcases hσ with h | h <;> simp [h]
  rw [h1, h2]
  push_cast
  have h12 : ∀ a b x y s t : Hyperreal, a * b = -t → s * s = 1 → 0 < a * x * (b * y) →
      0 < t * (-s * x * (- -s * y)) := by
    intro a b x y s t e1 e2 e3
    have : t * (-s * x * (- -s * y)) = a * x * (b * y) := by
      linear_combination (-(x * y)) * e1 - t * x * y * e2
    rw [this]; exact e3
  exact h12 _ _ _ _ _ _ h8 h11 h7
lemma root_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) (hl : (Finset.univ.filter fun j => σ j = 1).card = p + 1) (e : ℤ)
    (he : e = 1 ∨ e = -1) (hab : ∀ j, σ j = e → z < v j) :
    ∃ c B : Hyperreal, c < 0 ∧ B ≠ 0 ∧ (∀ w, (Lp_N42a v σ).eval w = B * (1 + c * (w - z))) ∧
      ∀ j, σ j = e → 1 + c * (v j - z) < 0 := by
  have hp := h.2.2.2.1
  have h0 := supp_card_N42a σ (fun k => Or.inr (h.2.1 k)) (by simpa using h.2.2.2.2.1 0 (by omega))
  obtain ⟨a, b, c1, c2, -⟩ := Lp_lin_w h hl.le
  have hc : cs_N42a v σ z e = cs_N42a v σ z 1 := by
    rcases he with rfl | rfl
    · rfl
    · exact (cs_eq_w h).symm
  have hcard : (Finset.univ.filter fun j => σ j = e).card = p + 1 := by
    rcases he with rfl | rfl
    · exact hl
    · omega
  have h1 : ∀ j, σ j = e → 1 + cs_N42a v σ z 1 * (v j - z) < 0 := by
    intro j hj
    have hj' : j ∈ Finset.univ.filter fun j => σ j = e := by simp [hj]
    have h2 : 0 < v j - z := sub_pos.mpr (hab j hj)
    rw [← hc, cs_N42a, ← Finset.add_sum_erase _ _ hj', add_mul]
    have h3 : (z - v j)⁻¹ * (v j - z) = -1 := by
      have : z - v j ≠ 0 := by intro hh; linarith
      field_simp; ring
    have h4 : ∑ k ∈ (Finset.univ.filter fun j => σ j = e).erase j, (z - v k)⁻¹ < 0 := by
      refine Finset.sum_neg (fun k hk => ?_) ?_
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact inv_lt_zero.mpr (sub_neg.mpr (hab k hk.2))
      · rw [← Finset.card_pos, Finset.card_erase_of_mem hj']
        omega
    nlinarith [mul_neg_of_neg_of_pos h4 h2]
  obtain ⟨j, hj⟩ : (Finset.univ.filter fun j => σ j = e).Nonempty := by
    rw [← Finset.card_pos]; omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have h2 : cs_N42a v σ z 1 < 0 := by
    have h3 := h1 j hj
    have h4 := hab j hj
    by_contra hcon
    nlinarith [mul_nonneg (not_lt.mp hcon) (sub_pos.mpr h4).le]
  have h3 : ∀ w, (Lp_N42a v σ).eval w = (a + b * z) * (1 + cs_N42a v σ z 1 * (w - z)) := by
    intro w
    rw [c1]
    linear_combination (w - z) * c2
  refine ⟨cs_N42a v σ z 1, a + b * z, h2, ?_, h3, h1⟩
  intro hcon
  have := Lp_ne_w h j
  rw [h3, hcon, zero_mul] at this
  exact this rfl
lemma wr_card {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : WR v σ z p) :
    Fintype.card κ = 2 * (Finset.univ.filter fun j => σ j = 1).card ∧
      (Finset.univ.filter fun j => σ j = 1).card = (Finset.univ.filter fun j => σ j = -1).card := by
  have h1 := supp_card_N42a σ (fun k => Or.inr (h.2.1 k))
    (by simpa using h.2.2.2.2.1 0 (by have := h.2.2.2.1; omega))
  refine ⟨?_, h1.1⟩
  rw [← h1.2, ← Finset.card_univ]
  congr 1
  ext k
  simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
  rcases h.2.1 k with h2 | h2 <;> omega
theorem unit_count {κ : Type} [Fintype κ] [Nonempty κ] {v : κ → Hyperreal} {σ : κ → ℤ}
    {z : Hyperreal} {p : ℕ} (h : WR v σ z p) :
    p ≤ (Finset.univ.filter fun j => σ j = 1).card ∧
      (((∀ k, z < v k) ∨ (∀ k, v k < z)) → p + 1 ≤ (Finset.univ.filter fun j => σ j = 1).card) := by
  obtain ⟨ν, hν⟩ := wenu_exists v
  obtain ⟨h2, h2'⟩ := wr_card h
  have hp := h.2.2.2.1
  have h3 := alt_weak hν σ h.2.1 h.1 p hp h.2.2.2.2.1
  rw [h2] at h3
  obtain ⟨-, g, h4, h5⟩ := half_N42a (fun k => σ (ν k)) _ p (fun k _ => h.2.1 _) h3
  have h6 : p ≤ (Finset.univ.filter fun j => σ j = 1).card := by
    have a1 := grow_N42a g p (fun i hi => (h5 i hi).1) (p - 1) 0 (by omega)
    have a2 := h4 (0 + (p - 1)) (by omega)
    omega
  refine ⟨h6, fun hs => ?_⟩
  by_contra hcon
  have hl : (Finset.univ.filter fun j => σ j = 1).card = p := by omega
  obtain ⟨a, b, c1, c2, c3⟩ := Lp_lin_w h (by omega)
  have hb : b = 0 := c3 (by omega)
  obtain ⟨j0⟩ := (inferInstance : Nonempty κ)
  have ha : a ≠ 0 := by
    have := Lp_ne_w h j0
    rw [c1, hb] at this
    simpa using this
  have hc : cs_N42a v σ z 1 = 0 := by
    rw [hb] at c2
    simpa [ha] using c2.symm
  have hn : (Finset.univ.filter fun k => σ k = 1).Nonempty := by
    rw [← Finset.card_pos]; omega
  unfold cs_N42a at hc
  rcases hs with hs | hs
  · exact absurd hc (ne_of_lt (Finset.sum_neg (fun k _ => inv_lt_zero.mpr (sub_neg.mpr (hs k))) hn))
  · exact absurd hc (ne_of_gt (Finset.sum_pos (fun k _ => inv_pos.mpr (sub_pos.mpr (hs k))) hn))
theorem unit_shapeA {κ : Type} [Fintype κ] [Nonempty κ] {v : κ → Hyperreal} {σ : κ → ℤ}
    {z : Hyperreal} {p : ℕ} (h : WR v σ z p) {ν : ℕ → κ} (hν : WEnu v ν)
    (hl : (Finset.univ.filter fun j => σ j = 1).card = p + 1) (hall : ∀ k, z < v k) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ r < 2 * (p + 1), σ (ν r) = c * tauA r := by
  have hp := h.2.2.2.1
  have h2 : Fintype.card κ = 2 * (p + 1) := by rw [(wr_card h).1, hl]
  have h3 := alt_weak hν σ h.2.1 h.1 p hp h.2.2.2.2.1
  rw [h2] at h3
  have hσ : ∀ k < 2 * (p + 1), σ (ν k) = 1 ∨ σ (ν k) = -1 := fun k _ => h.2.1 (ν k)
  obtain ⟨hodd, g, h4, h5⟩ := half_N42a (fun k => σ (ν k)) (p + 1) p hσ h3
  have hz : ∑ r ∈ Finset.range (2 * (p + 1)), σ (ν r) = 0 := by
    rw [← h2, wenu_sum hν σ]
    have a3 := h.2.2.2.2.1 0 (by omega)
    simp only [pow_zero, mul_one] at a3
    exact_mod_cast a3
  have hst : ∀ a, ∑ r ∈ Finset.range (2 * (a + 1) + 1), σ (ν r) =
      ∑ r ∈ Finset.range (2 * a + 1), σ (ν r) + σ (ν (2 * a + 1)) + σ (ν (2 * a + 2)) := by
    intro a
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have hl2 : ∑ r ∈ Finset.range (2 * p + 1), σ (ν r) + σ (ν (2 * p + 1)) = 0 := by
    have := hz
    rwa [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Finset.sum_range_succ _ (2 * p + 1)] at this
  obtain ⟨b, h6, h7⟩ := one_repeat_N42b (fun a => ∑ r ∈ Finset.range (2 * a + 1), σ (ν r)) p hp
    (fun a ha => hodd a (by omega))
    (fun a ha => by
      have a1 := hst a
      have a3 := hσ (2 * a + 1) (by omega)
      have a4 := hσ (2 * a + 2) (by omega)
      simp only [a1]
      omega)
    (by simpa using hσ 0 (by omega))
    (by have := hσ (2 * p + 1) (by omega); omega) g h4 h5
  have hrep : ∀ a < p, ¬ (∑ r ∈ Finset.range (2 * (a + 1) + 1), σ (ν r) =
      -∑ r ∈ Finset.range (2 * a + 1), σ (ν r)) →
      (Lp_N42a v σ).eval (v (ν (2 * a + 1))) * (Lp_N42a v σ).eval (v (ν (2 * a + 2))) < 0 := by
    intro a ha hn
    have a1 := hst a
    have a3 := hσ (2 * a + 1) (by omega)
    have a4 := hσ (2 * a + 2) (by omega)
    have a5 := h6 a (by omega)
    have a6 := h6 (a + 1) (by omega)
    have a7 := flip_w h hν (p + 1) (2 * a + 1) h2 (by omega) (by
      change σ (ν (2 * a + 2)) = -σ (ν (2 * a + 1)); omega)
    have a8 : (-1 : Hyperreal) ^ (2 * a + 1) = -1 := Odd.neg_one_pow ⟨a, rfl⟩
    rw [a8] at a7
    simp only [show 2 * a + 1 + 1 = 2 * a + 2 by ring] at a7
    linarith
  obtain ⟨c, B, r1, r2, r3, r4⟩ := root_w h hl 1 (Or.inl rfl) fun j _ => hall j
  obtain ⟨c', B', r1', r2', r3', r4'⟩ := root_w h hl (-1) (Or.inr rfl) fun j _ => hall j
  have hsame : ∀ k : κ, 1 + c * (v k - z) < 0 := by
    have hB : B' = B := by
      have q1 := r3 z
      have q2 := r3' z
      rw [q1] at q2
      simpa using q2.symm
    have hcc : c' = c := by
      have q1 := r3 (z + 1)
      have q2 := r3' (z + 1)
      rw [q1, hB] at q2
      have q3 := mul_left_cancel₀ r2 q2
      linarith
    rw [hcc] at r4'
    intro k
    rcases h.2.1 k with q | q
    · exact r4 k q
    · exact r4' k q
  have hnf : ∀ a < p, ∑ r ∈ Finset.range (2 * (a + 1) + 1), σ (ν r) =
      -∑ r ∈ Finset.range (2 * a + 1), σ (ν r) := by
    intro a ha
    by_contra hn
    have q1 := hrep a ha hn
    rw [r3, r3] at q1
    have q2 := mul_pos_of_neg_of_neg (hsame (ν (2 * a + 1))) (hsame (ν (2 * a + 2)))
    nlinarith [mul_pos (mul_self_pos.mpr r2) q2]
  have := pattern_N42b (fun k => σ (ν k)) p hp hσ h6 hz False (fun a ha _ => hnf a ha)
    (fun hh => hh.elim)
  simpa using this
abbrev UIdx {ι : Type} (w : ι → ℤ) : Type := Σ j : ι, Fin (w j).natAbs
lemma usum {ι : Type} [Fintype ι] (w : ι → ℤ) (f : ι → Hyperreal) :
    ∑ x : UIdx w, (Int.sign (w x.1) : Hyperreal) * f x.1 = ∑ j, (w j : Hyperreal) * f j := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  congr 1
  have h1 : (w j).sign * ((w j).natAbs : ℤ) = w j := by
    rw [Int.natCast_natAbs]
    exact Int.sign_mul_abs (w j)
  have h2 : ((w j).natAbs : Hyperreal) = (((w j).natAbs : ℤ) : Hyperreal) :=
    (Int.cast_natCast _).symm
  rw [mul_comm, h2, ← Int.cast_mul, h1]
lemma ucard {ι : Type} [Fintype ι] (w : ι → ℤ) (Q : ι → Prop) :
    (Finset.univ.filter fun x : UIdx w => Q x.1).card =
      ∑ j ∈ Finset.univ.filter Q, (w j).natAbs := by
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h <;> simp
lemma ucard_all {ι : Type} [Fintype ι] (w : ι → ℤ) :
    Fintype.card (UIdx w) = ∑ j, (w j).natAbs := by
  rw [Fintype.card_sigma]
  simp
lemma uidx_ne {ι : Type} (w : ι → ℤ) (x : UIdx w) : w x.1 ≠ 0 :=
  Int.natAbs_pos.mp (Fin.pos x.2)
lemma wr_of_row2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) :
    WR (fun x : UIdx (M i) => u x.1) (fun x => Int.sign (M i x.1)) (u i) p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun a b hab => ?_, fun x => ?_, fun x hx => ?_, by omega, ?_, ?_⟩
  · have : a.1 = b.1 := h1 hab
    simp only [this]
  · rcases lt_or_gt_of_ne (uidx_ne (M i) x) with hx | hx
    · right; exact Int.sign_eq_neg_one_of_neg hx
    · left; exact Int.sign_eq_one_of_pos hx
  · exact uidx_ne (M i) x (by rw [h1 hx]; exact h3 i)
  · intro a ha
    rw [← h8 a ha i]
    exact usum (M i) (fun j => u j ^ a)
  · rw [← h9 i]
    have := usum (M i) (fun j => (u i - u j)⁻¹)
    simpa [div_eq_mul_inv] using this
theorem row_count2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι)
    (hs : (∀ j, M i j ≠ 0 → u i < u j) ∨ (∀ j, M i j ≠ 0 → u j < u i)) :
    2 * p + 2 ≤ ∑ j, (M i j).natAbs := by
  have hW := wr_of_row2 h i
  obtain ⟨j0, hj0⟩ := h.2.2.2.2.2.1 i
  have hne : Nonempty (UIdx (M i)) := ⟨⟨j0, ⟨0, Int.natAbs_pos.mpr hj0⟩⟩⟩
  have h1 := (unit_count hW).2 (by
    rcases hs with hs | hs
    · exact Or.inl fun x => hs x.1 (uidx_ne (M i) x)
    · exact Or.inr fun x => hs x.1 (uidx_ne (M i) x))
  have h2 := (wr_card hW).1
  have h3 := ucard_all (M i)
  omega
lemma row_weight_aux {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) (hik : i ≠ k) (j : ι) :
    (M i j).natAbs + (if j = i then 1 else 0) ≤ 1 + (if j = k then 1 else 0) := by
  by_cases hji : j = i
  · subst hji
    simp [h.2.2.1 j]
  · by_cases hjk : j = k
    · subst hjk
      have := h.2.2.2.2.1 i
      simp only [hji, ite_false, ite_true]
      omega
    · rcases h.2.2.2.1 i j hik hjk with h0 | h0 | h0 <;> simp [h0, hji, hjk]
lemma row_weight_sums {ι : Type} [Fintype ι] (M : ι → ι → ℤ) (i k : ι) :
    ∑ j, ((M i j).natAbs + (if j = i then 1 else 0)) = ∑ j, (M i j).natAbs + 1 ∧
    ∑ j : ι, (1 + (if j = k then 1 else 0)) = Fintype.card ι + 1 := by
  constructor
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
lemma row_weight_le {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) (hik : i ≠ k) : ∑ j, (M i j).natAbs ≤ Fintype.card ι := by
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => row_weight_aux h i hik j
  rw [(row_weight_sums M i k).1, (row_weight_sums M i k).2] at hs
  omega
lemma row_weight_eq {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) (hik : i ≠ k) (he : ∑ j, (M i j).natAbs = Fintype.card ι) :
    (M i k).natAbs = 2 ∧ ∀ j, j ≠ i → M i j ≠ 0 := by
  have hs := (Finset.sum_eq_sum_iff_of_le
    fun j (_ : j ∈ Finset.univ) => row_weight_aux h i hik j).mp (by
      rw [(row_weight_sums M i k).1, (row_weight_sums M i k).2, he])
  constructor
  · have := hs k (Finset.mem_univ k)
    simp only [Ne.symm hik, ite_false, ite_true] at this
    omega
  · intro j hji h0
    have := hs j (Finset.mem_univ j)
    rw [h0] at this
    simp only [hji, ite_false, Int.natAbs_zero] at this
    split_ifs at this <;> omega
theorem rowsys2_ge {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) : 2 * p + 2 ≤ Fintype.card ι := by
  have hne : Nonempty ι := ⟨k⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min u
  obtain ⟨i1, hi1⟩ := Finite.exists_max u
  by_cases hk : i0 = k
  · have h01 : i1 ≠ k := by
      intro hc
      obtain ⟨j, hj⟩ := h.2.2.2.2.2.1 k
      have hjk : j ≠ k := fun e => hj (by rw [e]; exact h.2.2.1 k)
      have : u j = u k := le_antisymm (by rw [← hc]; exact hi1 j) (by rw [← hk]; exact hi0 j)
      exact hjk (h.1 this)
    have h1 := row_count2 h i1 (Or.inr fun j hj => lt_of_le_of_ne (hi1 j)
      fun e => hj (by rw [h.1 e]; exact h.2.2.1 i1))
    have h2 := row_weight_le h i1 h01
    omega
  · have h1 := row_count2 h i0 (Or.inl fun j hj => lt_of_le_of_ne (hi0 j)
      fun e => hj (by rw [← h.1 e]; exact h.2.2.1 i0))
    have h2 := row_weight_le h i0 hk
    omega
theorem row_par2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) (hik : i ≠ k) (hs : ∀ j, M i j ≠ 0 → u i < u j)
    (hw : ∑ j, (M i j).natAbs = 2 * p + 2) (hk2 : (M i k).natAbs = 2) :
    Odd (Finset.univ.filter fun j => M i j ≠ 0 ∧ u j < u k).card := by
  have hW := wr_of_row2 h i
  have hne : Nonempty (UIdx (M i)) := ⟨⟨k, ⟨0, by omega⟩⟩⟩
  obtain ⟨ν, hν⟩ := wenu_exists (fun x : UIdx (M i) => u x.1)
  have hN : Fintype.card (UIdx (M i)) = 2 * (p + 1) := by rw [ucard_all, hw]; ring
  have hl : (Finset.univ.filter fun x : UIdx (M i) => Int.sign (M i x.1) = 1).card = p + 1 := by
    have := (wr_card hW).1
    omega
  obtain ⟨c, hc, hpat⟩ := unit_shapeA hW hν hl (fun x => hs x.1 (uidx_ne (M i) x))
  obtain ⟨t, ht⟩ : ∃ t, t = (Finset.univ.filter fun x : UIdx (M i) => u x.1 < u k).card := ⟨_, rfl⟩
  have e1 : t = (Finset.univ.filter fun j => M i j ≠ 0 ∧ u j < u k).card := by
    rw [ht]
    refine (ucard (M i) (fun j => u j < u k)).trans ?_
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : u j < u k
    · have hjk : j ≠ k := fun e => by rw [e] at hj; exact lt_irrefl _ hj
      rcases h.2.2.2.1 i j hik hjk with h0 | h0 | h0 <;> simp [h0, hj]
    · simp [hj]
  have e2 : (Finset.univ.filter fun x : UIdx (M i) => u x.1 ≤ u k).card = t + 2 := by
    rw [ht]
    refine (ucard (M i) (fun j => u j ≤ u k)).trans ?_
    refine Eq.trans ?_ (congrArg (· + 2) (ucard (M i) (fun j => u j < u k)).symm)
    rw [Finset.sum_filter, Finset.sum_filter]
    have hk' : (∑ a : ι, if a = k then 2 else 0 : ℕ) = 2 := by simp
    rw [← hk', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (u j) (u k) with a | a | a
    · have : j ≠ k := fun e => by rw [e] at a; exact lt_irrefl _ a
      simp [a, a.le, this]
    · have : j = k := h.1 a
      subst this; simp [hk2]
    · have : j ≠ k := fun e => by rw [e] at a; exact lt_irrefl _ a
      simp [not_le.mpr a, not_lt.mpr a.le, this]
  have hle : t + 2 ≤ 2 * (p + 1) := by
    rw [← e2, ← hN, ← Finset.card_univ]
    exact Finset.card_filter_le _ _
  have s1 : ∀ r, r < Fintype.card (UIdx (M i)) → (u (ν r).1 < u k ↔ r < t) := fun r hr => by
    rw [ht]
    exact wenu_seg hν (fun x => u x.1 < u k)
      (fun a b hab hb hq => lt_of_le_of_lt (hν.1 a b hab hb) hq) r hr
  have s2 : ∀ r, r < Fintype.card (UIdx (M i)) → (u (ν r).1 ≤ u k ↔ r < t + 2) := fun r hr => by
    rw [← e2]
    exact wenu_seg hν (fun x => u x.1 ≤ u k)
      (fun a b hab hb hq => le_trans (hν.1 a b hab hb) hq) r hr
  have hkt : ∀ r, t ≤ r → r < t + 2 → (ν r).1 = k := by
    intro r hr1 hr2
    have a1 : ¬ u (ν r).1 < u k := fun hq => by
      have := (s1 r (by omega)).mp hq
      omega
    have a2 : u (ν r).1 ≤ u k := (s2 r (by omega)).mpr hr2
    exact h.1 (le_antisymm a2 (not_lt.mp a1))
  have q1 := hpat t (by omega)
  have q2 := hpat (t + 1) (by omega)
  simp only [hkt t le_rfl (by omega), hkt (t + 1) (by omega) (by omega)] at q1 q2
  have q4 : tauA t = tauA (t + 1) := by
    have : c * tauA t = c * tauA (t + 1) := by rw [← q1, ← q2]
    rcases hc with rfl | rfl <;> simpa using this
  rw [tauA_eq_N42d, tauA_eq_N42d] at q4
  rw [← e1, Nat.odd_iff]
  split_ifs at q4 <;> omega
lemma refl_sys2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) : RowSys2 (fun j => -u j) M p k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun a b hab => h1 (neg_injective hab), h2, h3, h4, h5, h6, h7, fun a ha i => ?_,
    fun i => ?_⟩
  · have h10 : ∑ j, (M i j : Hyperreal) * (-u j) ^ a =
        (-1) ^ a * ∑ j, (M i j : Hyperreal) * u j ^ a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow]; ring
    rw [h10, h8 a ha i, mul_zero]
  · have h10 : ∑ j, (M i j : Hyperreal) / (-u i - -u j) =
        -∑ j, (M i j : Hyperreal) / (u i - u j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show -u i - -u j = -(u i - u j) by ring, div_neg]
    rw [h10, h9 i, neg_zero]
lemma below_even {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 2) (i0 : ι) (hi0 : ∀ j, u i0 ≤ u j)
    (hk : i0 ≠ k) : Even (Finset.univ.filter fun j => u j < u k).card := by
  have hs : ∀ j, M i0 j ≠ 0 → u i0 < u j := fun j hj => lt_of_le_of_ne (hi0 j)
    fun e => hj (by rw [← h.1 e]; exact h.2.2.1 i0)
  have h1 := row_count2 h i0 (Or.inl hs)
  have h2 := row_weight_le h i0 hk
  obtain ⟨hk2, hfull⟩ := row_weight_eq h i0 hk (by omega)
  have h3 := row_par2 h i0 hk hs (by omega) hk2
  have h4 : (Finset.univ.filter fun j => M i0 j ≠ 0 ∧ u j < u k) =
      (Finset.univ.filter fun j => u j < u k).erase i0 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨fun e => a (by rw [e]; exact h.2.2.1 i0), b⟩
    · rintro ⟨a, b⟩
      exact ⟨hfull j a, b⟩
  have h5 : i0 ∈ Finset.univ.filter fun j => u j < u k := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_ne (hi0 k) fun e => hk (h.1 e)
  rw [h4, Finset.card_erase_of_mem h5, Nat.odd_iff] at h3
  have h6 := Finset.card_pos.mpr ⟨i0, h5⟩
  rw [Nat.even_iff]
  omega
theorem rowsys2_ne2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) : Fintype.card ι ≠ 2 * p + 2 := by
  intro hc
  have hne : Nonempty ι := ⟨k⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min u
  obtain ⟨i1, hi1⟩ := Finite.exists_max u
  have hsplit : (Finset.univ.filter fun j => u j < u k).card +
      (Finset.univ.filter fun j => u k < u j).card + 1 = Fintype.card ι := by
    have key : ∀ j, ((if u j < u k then 1 else 0) + (if u k < u j then 1 else 0) +
        (if j = k then 1 else 0) : ℕ) = 1 := by
      intro j
      rcases lt_trichotomy (u j) (u k) with a | a | a
      · have : j ≠ k := fun e => by rw [e] at a; exact lt_irrefl _ a
        simp [a, not_lt.mpr a.le, this]
      · have : j = k := h.1 a
        subst this; simp
      · have : j ≠ k := fun e => by rw [e] at a; exact lt_irrefl _ a
        simp [a, not_lt.mpr a.le, this]
    have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) fun j _ => key j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter,
      Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k), Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at h1
    exact h1
  have hlow : i0 = k → (Finset.univ.filter fun j => u j < u k).card = 0 := by
    intro e
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact absurd hj (not_lt.mpr (e ▸ hi0 j))
  have hhigh : i1 = k → (Finset.univ.filter fun j => u k < u j).card = 0 := by
    intro e
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact absurd hj (not_lt.mpr (e ▸ hi1 j))
  have hR := refl_sys2 h
  by_cases hk0 : i0 = k
  · have h01 : i1 ≠ k := by
      intro hc1
      obtain ⟨j, hj⟩ := h.2.2.2.2.2.1 k
      have hjk : j ≠ k := fun e => hj (by rw [e]; exact h.2.2.1 k)
      have : u j = u k := le_antisymm (by rw [← hc1]; exact hi1 j) (by rw [← hk0]; exact hi0 j)
      exact hjk (h.1 this)
    have e2 := below_even hR hc i1 (fun j => neg_le_neg (hi1 j)) h01
    simp only [neg_lt_neg_iff] at e2
    have := hlow hk0
    rw [Nat.even_iff] at e2
    omega
  · by_cases hk1 : i1 = k
    · have e1 := below_even h hc i0 hi0 hk0
      have := hhigh hk1
      rw [Nat.even_iff] at e1
      omega
    · have e1 := below_even h hc i0 hi0 hk0
      have e2 := below_even hR hc i1 (fun j => neg_le_neg (hi1 j)) hk1
      simp only [neg_lt_neg_iff] at e2
      rw [Nat.even_iff] at e1 e2
      omega
theorem rowsys2_card3 : RowSys2Card 3 := by
  intro ι _ u M p k h
  have h1 := rowsys2_ge h
  have h2 := rowsys2_ne2 h
  omega
theorem unit_count1 {κ : Type} [Fintype κ] [Nonempty κ] {v : κ → Hyperreal} {σ : κ → ℤ}
    {z : Hyperreal} {p : ℕ} (h : WR v σ z p)
    (hs : (Finset.univ.filter fun k => v k < z).card ≤ 1 ∨
      (Finset.univ.filter fun k => z < v k).card ≤ 1) :
    p + 1 ≤ (Finset.univ.filter fun j => σ j = 1).card := by
  have h6 := (unit_count h).1
  by_contra hcon
  have hl : (Finset.univ.filter fun j => σ j = 1).card = p := by omega
  obtain ⟨a, b, c1, c2, c3⟩ := Lp_lin_w h (by omega)
  have hb : b = 0 := c3 (by omega)
  obtain ⟨j0⟩ := (inferInstance : Nonempty κ)
  have ha : a ≠ 0 := by
    have := Lp_ne_w h j0
    rw [c1, hb] at this
    simpa using this
  have hc : cs_N42a v σ z 1 = 0 := by
    rw [hb] at c2
    simpa [ha] using c2.symm
  have h1 := (wr_card h).2
  have hp := h.2.2.2.1
  have key : ∀ e : ℤ, (e = 1 ∨ e = -1) →
      (∃ j, σ j = e ∧ v j < z) ∧ ∃ j, σ j = e ∧ z < v j := by
    intro e he
    have hz : cs_N42a v σ z e = 0 := by
      rcases he with rfl | rfl
      · exact hc
      · rw [← cs_eq_w h, hc]
    have hn : (Finset.univ.filter fun k => σ k = e).Nonempty := by
      rw [← Finset.card_pos]
      rcases he with rfl | rfl <;> omega
    unfold cs_N42a at hz
    constructor
    · by_contra hc2
      push Not at hc2
      refine absurd hz (ne_of_lt (Finset.sum_neg (fun k hk => ?_) hn))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact inv_lt_zero.mpr (sub_neg.mpr (lt_of_le_of_ne (hc2 k hk) (h.2.2.1 k).symm))
    · by_contra hc2
      push Not at hc2
      refine absurd hz (ne_of_gt (Finset.sum_pos (fun k hk => ?_) hn))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact inv_pos.mpr (sub_pos.mpr (lt_of_le_of_ne (hc2 k hk) (h.2.2.1 k)))
  obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := key 1 (Or.inl rfl)
  obtain ⟨⟨y1, y2, y3⟩, y4, y5, y6⟩ := key (-1) (Or.inr rfl)
  rcases hs with hs | hs
  · refine absurd hs (not_le.mpr (Finset.one_lt_card.mpr ⟨x1, by simp [x3], y1, by simp [y3], ?_⟩))
    rintro rfl; omega
  · refine absurd hs (not_le.mpr (Finset.one_lt_card.mpr ⟨x4, by simp [x6], y4, by simp [y6], ?_⟩))
    rintro rfl; omega
theorem unit_shapeB {κ : Type} [Fintype κ] [Nonempty κ] {v : κ → Hyperreal} {σ : κ → ℤ}
    {z : Hyperreal} {p : ℕ} (h : WR v σ z p) {ν : ℕ → κ} (hν : WEnu v ν)
    (hl : (Finset.univ.filter fun j => σ j = 1).card = p + 1) (hlow : v (ν 0) < z)
    (hab : ∀ k, 1 ≤ k → k < 2 * (p + 1) → z < v (ν k)) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ r < 2 * (p + 1), σ (ν r) = c * tauB r := by
  have hp := h.2.2.2.1
  have h2 : Fintype.card κ = 2 * (p + 1) := by rw [(wr_card h).1, hl]
  have h3 := alt_weak hν σ h.2.1 h.1 p hp h.2.2.2.2.1
  rw [h2] at h3
  have hσ : ∀ k < 2 * (p + 1), σ (ν k) = 1 ∨ σ (ν k) = -1 := fun k _ => h.2.1 (ν k)
  obtain ⟨hodd, g, h4, h5⟩ := half_N42a (fun k => σ (ν k)) (p + 1) p hσ h3
  have hz : ∑ r ∈ Finset.range (2 * (p + 1)), σ (ν r) = 0 := by
    rw [← h2, wenu_sum hν σ]
    have a3 := h.2.2.2.2.1 0 (by omega)
    simp only [pow_zero, mul_one] at a3
    exact_mod_cast a3
  have hst : ∀ a, ∑ r ∈ Finset.range (2 * (a + 1) + 1), σ (ν r) =
      ∑ r ∈ Finset.range (2 * a + 1), σ (ν r) + σ (ν (2 * a + 1)) + σ (ν (2 * a + 2)) := by
    intro a
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have hl2 : ∑ r ∈ Finset.range (2 * p + 1), σ (ν r) + σ (ν (2 * p + 1)) = 0 := by
    have := hz
    rwa [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Finset.sum_range_succ _ (2 * p + 1)] at this
  obtain ⟨b, h6, h7⟩ := one_repeat_N42b (fun a => ∑ r ∈ Finset.range (2 * a + 1), σ (ν r)) p hp
    (fun a ha => hodd a (by omega))
    (fun a ha => by
      have a1 := hst a
      have a3 := hσ (2 * a + 1) (by omega)
      have a4 := hσ (2 * a + 2) (by omega)
      simp only [a1]
      omega)
    (by simpa using hσ 0 (by omega))
    (by have := hσ (2 * p + 1) (by omega); omega) g h4 h5
  have s0 := hσ 0 (by omega)
  have s1 := hσ 1 (by omega)
  have hs : σ (ν 1) = σ (ν 0) := by
    by_contra hn
    have q0 : σ (ν (0 + 1)) = -σ (ν 0) := by simp only [zero_add]; omega
    have q1 := flip_w h hν (p + 1) 0 h2 (by omega) q0
    obtain ⟨c, B, r1, r2, r3, r4⟩ := root_w h hl (σ (ν 1)) s1 (by
      intro j hj
      obtain ⟨q, hq, rfl⟩ := hν.2.1 j
      rcases Nat.eq_zero_or_pos q with q3 | q3
      · subst q3; exact absurd hj.symm hn
      · exact hab q q3 (by omega))
    rw [r3, r3] at q1
    have q4 := r4 (ν 1) rfl
    have q5 : 0 < 1 + c * (v (ν 0) - z) := by
      nlinarith [mul_pos_of_neg_of_neg r1 (sub_neg.mpr hlow)]
    simp only [zero_add, pow_zero, one_mul] at q1
    nlinarith [mul_pos (mul_self_pos.mpr r2) (mul_pos q5 (neg_pos.mpr q4))]
  have h31 : ∑ r ∈ Finset.range 3, σ (ν r) = σ (ν 0) := by
    have a1 := hst 0
    have a2 := h6 1 (by omega)
    have a3 := hσ 2 (by omega)
    simp only [mul_zero, zero_add, mul_one, Finset.sum_range_one] at a1 a2
    rw [show 2 + 1 = 3 from rfl] at a1 a2
    omega
  have hb0 : b = 0 := by
    by_contra hn
    have a1 := h7 0 (by omega) (fun hh => hn hh.symm)
    simp only [mul_zero, zero_add, mul_one, Finset.sum_range_one] at a1
    rw [show 2 + 1 = 3 from rfl] at a1
    omega
  have := pattern_N42b (fun k => σ (ν k)) p hp hσ h6 hz True
    (fun a ha q => h7 a ha (by rw [hb0]; exact q trivial)) (fun _ => ⟨h31, hs⟩)
  simpa using this
lemma usumZ {ι : Type} [Fintype ι] (w : ι → ℤ) (Q : ι → Prop) :
    ∑ x ∈ Finset.univ.filter (fun x : UIdx w => Q x.1), Int.sign (w x.1) =
      ∑ j ∈ Finset.univ.filter Q, w j := by
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hq
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, Int.natCast_natAbs]
    exact Int.sign_mul_abs (w j)
  · simp
lemma tauA_sum (t : ℕ) : ∑ r ∈ Finset.range t, tauA r = Tt_N42d t := by
  induction t with
  | zero => simp [Tt_N42d]
  | succ t ih => rw [Finset.sum_range_succ, ih, Tt_succ_N42d]
lemma tauB_sum (t : ℕ) : ∑ r ∈ Finset.range t, tauB r = Tb_N42d t := by
  induction t with
  | zero => simp [Tb_N42d, Tt_N42d]
  | succ t ih => rw [Finset.sum_range_succ, ih, Tb_succ_N42d]
lemma psum_of_pattern {ι : Type} [Fintype ι] {u : ι → Hyperreal} (w : ι → ℤ) {ν : ℕ → UIdx w}
    (hν : WEnu (fun x : UIdx w => u x.1) ν) (c : ℤ) (τ : ℕ → ℤ) (T : ℕ → ℤ)
    (hT : ∀ t, ∑ r ∈ Finset.range t, τ r = T t)
    (hpat : ∀ r < Fintype.card (UIdx w), Int.sign (w (ν r).1) = c * τ r) (y : Hyperreal) :
    ∑ j ∈ Finset.univ.filter (fun j => u j ≤ y), w j =
      c * T (∑ j ∈ Finset.univ.filter (fun j => u j ≤ y), (w j).natAbs) := by
  have e1 := usumZ w (fun j => u j ≤ y)
  have e2 := ucard w (fun j => u j ≤ y)
  have e3 := wenu_psum hν (fun x => u x.1 ≤ y)
    (fun a b hab hb hq => le_trans (hν.1 a b hab hb) hq) (fun x => Int.sign (w x.1))
  have hle : (Finset.univ.filter fun x : UIdx w => u x.1 ≤ y).card ≤ Fintype.card (UIdx w) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_le _ _
  have e4 : ∑ r ∈ Finset.range (Finset.univ.filter fun x : UIdx w => u x.1 ≤ y).card,
      Int.sign (w (ν r).1) = c * T (Finset.univ.filter fun x : UIdx w => u x.1 ≤ y).card := by
    rw [← hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => hpat r ?_
    have := Finset.mem_range.mp hr
    omega
  exact e1.symm.trans (e3.trans (e4.trans (congrArg (fun t => c * T t) e2)))
theorem row_psumA {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) (hs : ∀ j, M i j ≠ 0 → u i < u j)
    (hw : ∑ j, (M i j).natAbs = 2 * p + 2) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ y : Hyperreal,
      ∑ j ∈ Finset.univ.filter (fun j => u j ≤ y), M i j =
        c * Tt_N42d (∑ j ∈ Finset.univ.filter (fun j => u j ≤ y), (M i j).natAbs) := by
  have hW := wr_of_row2 h i
  obtain ⟨j0, hj0⟩ := h.2.2.2.2.2.1 i
  have hne : Nonempty (UIdx (M i)) := ⟨⟨j0, ⟨0, Int.natAbs_pos.mpr hj0⟩⟩⟩
  obtain ⟨ν, hν⟩ := wenu_exists (fun x : UIdx (M i) => u x.1)
  have hN : Fintype.card (UIdx (M i)) = 2 * (p + 1) := by rw [ucard_all, hw]; ring
  have hl : (Finset.univ.filter fun x : UIdx (M i) => Int.sign (M i x.1) = 1).card = p + 1 := by
    have := (wr_card hW).1
    omega
  obtain ⟨c, hc, hpat⟩ := unit_shapeA hW hν hl (fun x => hs x.1 (uidx_ne (M i) x))
  exact ⟨c, hc, psum_of_pattern (M i) hν c tauA Tt_N42d tauA_sum (fun r hr => hpat r (by omega))⟩
theorem row_psumB {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i j1 : ι) (h1 : u j1 < u i) (h11 : (M i j1).natAbs = 1)
    (hs : ∀ j, j ≠ j1 → M i j ≠ 0 → u i < u j) (hw : ∑ j, (M i j).natAbs = 2 * p + 2) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ y : Hyperreal,
      ∑ j ∈ Finset.univ.filter (fun j => u j ≤ y), M i j =
        c * Tb_N42d (∑ j ∈ Finset.univ.filter (fun j => u j ≤ y), (M i j).natAbs) := by
  have hW := wr_of_row2 h i
  have hne : Nonempty (UIdx (M i)) := ⟨⟨j1, ⟨0, by omega⟩⟩⟩
  obtain ⟨ν, hν⟩ := wenu_exists (fun x : UIdx (M i) => u x.1)
  have hN : Fintype.card (UIdx (M i)) = 2 * (p + 1) := by rw [ucard_all, hw]; ring
  have hl : (Finset.univ.filter fun x : UIdx (M i) => Int.sign (M i x.1) = 1).card = p + 1 := by
    have := (wr_card hW).1
    omega
  have hone : (Finset.univ.filter fun x : UIdx (M i) => u x.1 < u i).card = 1 := by
    refine (ucard (M i) (fun j => u j < u i)).trans ?_
    rw [Finset.sum_eq_single_of_mem j1 (by simp [h1]), h11]
    intro j hj hjne
    by_contra hz
    have := hs j hjne (fun e => hz (by rw [e]; rfl))
    exact absurd (Finset.mem_filter.mp hj).2 (not_lt.mpr this.le)
  have s1 : ∀ r, r < Fintype.card (UIdx (M i)) → (u (ν r).1 < u i ↔ r < 1) := fun r hr => by
    rw [← hone]
    exact wenu_seg hν (fun x => u x.1 < u i)
      (fun a b hab hb hq => lt_of_le_of_lt (hν.1 a b hab hb) hq) r hr
  obtain ⟨c, hc, hpat⟩ := unit_shapeB hW hν hl ((s1 0 (by omega)).mpr (by omega))
    (fun r hr1 hr2 => lt_of_le_of_ne
      (not_lt.mp fun hq => by have := (s1 r (by omega)).mp hq; omega) (hW.2.2.1 (ν r)).symm)
  exact ⟨c, hc, psum_of_pattern (M i) hν c tauB Tb_N42d tauB_sum (fun r hr => hpat r (by omega))⟩
lemma enu_sum {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (he : Enu_N42a u ν)
    {α : Type*} [AddCommMonoid α] (f : ι → α) {q : ℕ} (hq : q < Fintype.card ι) :
    ∑ j ∈ Finset.univ.filter (fun j => u j ≤ u (ν q)), f j =
      ∑ h ∈ Finset.range (q + 1), f (ν h) := by
  symm
  refine Finset.sum_bij (fun h _ => ν h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hh ⊢
    exact not_lt.mp fun hc => by have := (enu_lt_N42a he hq (by omega)).mp hc; omega
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    exact enu_inj_N42a he (by omega) (by omega) hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, hh, rfl⟩ := he.2 j
    refine ⟨h, ?_, rfl⟩
    have := mt (enu_lt_N42a he hq hh).mpr (not_lt.mpr hj)
    simp only [Finset.mem_range]; omega
lemma row_weight_even {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) : Even (∑ j, (M i j).natAbs) := by
  rw [← ucard_all, (wr_card (wr_of_row2 h i)).1]
  exact even_two_mul _
theorem row_count2B {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι)
    (hs : ∑ j ∈ Finset.univ.filter (fun j => u j < u i), (M i j).natAbs ≤ 1 ∨
      ∑ j ∈ Finset.univ.filter (fun j => u i < u j), (M i j).natAbs ≤ 1) :
    2 * p + 2 ≤ ∑ j, (M i j).natAbs := by
  have hW := wr_of_row2 h i
  obtain ⟨j0, hj0⟩ := h.2.2.2.2.2.1 i
  have hne : Nonempty (UIdx (M i)) := ⟨⟨j0, ⟨0, Int.natAbs_pos.mpr hj0⟩⟩⟩
  have e1 := ucard (M i) (fun j => u j < u i)
  have e2 := ucard (M i) (fun j => u i < u j)
  have h1 := unit_count1 hW (by
    rcases hs with hs | hs
    · exact Or.inl (e1.trans_le hs)
    · exact Or.inr (e2.trans_le hs))
  have h2 := (wr_card hW).1
  have h3 := ucard_all (M i)
  omega
theorem row_enuA {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) {ν : ℕ → ι} (hν : Enu_N42a u ν) (i : ι)
    (hs : ∀ j, M i j ≠ 0 → u i < u j) (hw : ∑ j, (M i j).natAbs = 2 * p + 2) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ q < Fintype.card ι,
      ∑ r ∈ Finset.range (q + 1), M i (ν r) =
        c * Tt_N42d (∑ r ∈ Finset.range (q + 1), (M i (ν r)).natAbs) := by
  obtain ⟨c, hc, hpat⟩ := row_psumA h i hs hw
  refine ⟨c, hc, fun q hq => ?_⟩
  rw [← enu_sum hν (fun j => M i j) hq, ← enu_sum hν (fun j => (M i j).natAbs) hq]
  exact hpat (u (ν q))
theorem row_enuB {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) {ν : ℕ → ι} (hν : Enu_N42a u ν) (i j1 : ι) (h1 : u j1 < u i)
    (h11 : (M i j1).natAbs = 1) (hs : ∀ j, j ≠ j1 → M i j ≠ 0 → u i < u j)
    (hw : ∑ j, (M i j).natAbs = 2 * p + 2) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ q < Fintype.card ι,
      ∑ r ∈ Finset.range (q + 1), M i (ν r) =
        c * Tb_N42d (∑ r ∈ Finset.range (q + 1), (M i (ν r)).natAbs) := by
  obtain ⟨c, hc, hpat⟩ := row_psumB h i j1 h1 h11 hs hw
  refine ⟨c, hc, fun q hq => ?_⟩
  rw [← enu_sum hν (fun j => M i j) hq, ← enu_sum hν (fun j => (M i j).natAbs) hq]
  exact hpat (u (ν q))
theorem cmp2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) {ν : ℕ → ι} (hν : Enu_N42a u ν) (i i' : ι) (c d : ℤ)
    (hnz : ∃ j, c * M i j - d * M i' j ≠ 0) :
    Alt_N42a (fun q => c * ∑ r ∈ Finset.range (q + 1), M i (ν r) -
      d * ∑ r ∈ Finset.range (q + 1), M i' (ν r)) (Fintype.card ι) p := by
  have hp := h.2.2.2.2.2.2.1
  have h1 := alt_N42a hν h.1 (fun j => c * M i j - d * M i' j) hnz p (by omega) (fun e he => by
    have q1 := h.2.2.2.2.2.2.2.1 e he i
    have q2 := h.2.2.2.2.2.2.2.1 e he i'
    have q3 : ∑ j, ((c * M i j - d * M i' j : ℤ) : Hyperreal) * u j ^ e =
        (c : Hyperreal) * ∑ j, (M i j : Hyperreal) * u j ^ e -
        (d : Hyperreal) * ∑ j, (M i' j : Hyperreal) * u j ^ e := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [q3, q1, q2]; ring)
  have h2 : (fun q => ∑ r ∈ Finset.range (q + 1), (c * M i (ν r) - d * M i' (ν r))) =
      fun q => c * ∑ r ∈ Finset.range (q + 1), M i (ν r) -
        d * ∑ r ∈ Finset.range (q + 1), M i' (ν r) := by
    funext q
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [← h2]
  exact h1
lemma gsum (a q : ℕ) : ∑ r ∈ Finset.range (q + 1), (if r = a then 0 else 1 : ℕ) =
    q + 1 - (if a ≤ q then 1 else 0) := by
  induction q with
  | zero =>
    by_cases h : a = 0
    · subst h; simp
    · have h' : ¬ (0 = a) := fun e => h e.symm
      simp [h, h']
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega
lemma full_of_top {p : ℕ} (a : ℕ) (ha : a ≤ 1) (x : ℕ → ℤ) (T : ℕ → ℤ) (c : ℤ)
    (hT0 : T (2 * p + 2) = 0) (hT1 : T (2 * p) = 0)
    (hsum : ∀ q < 2 * p + 3, ∑ r ∈ Finset.range (q + 1), x r =
      c * T (∑ r ∈ Finset.range (q + 1), (x r).natAbs))
    (htot : ∑ r ∈ Finset.range (2 * p + 3), (x r).natAbs = 2 * p + 2)
    (hle : ∀ r < 2 * p + 2, (x r).natAbs ≤ 1) (hk : (x (2 * p + 2)).natAbs ≤ 2)
    (ha0 : x a = 0) :
    ∀ q < 2 * p + 3, ∑ r ∈ Finset.range (q + 1), (x r).natAbs =
      q + 1 - (if a ≤ q then 1 else 0) := by
  have e1 := hsum (2 * p + 2) (by omega)
  rw [show 2 * p + 2 + 1 = 2 * p + 3 by ring, htot, hT0, mul_zero] at e1
  have e2 := hsum (2 * p + 1) (by omega)
  rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring] at e2
  have e3 : ∑ r ∈ Finset.range (2 * p + 2), (x r).natAbs + (x (2 * p + 2)).natAbs = 2 * p + 2 := by
    rw [← Finset.sum_range_succ]; exact htot
  have e4 : ∑ r ∈ Finset.range (2 * p + 3), x r =
      ∑ r ∈ Finset.range (2 * p + 2), x r + x (2 * p + 2) := Finset.sum_range_succ _ _
  have hk1 : (x (2 * p + 2)).natAbs ≤ 1 := by
    by_contra hcon
    have h2 : (x (2 * p + 2)).natAbs = 2 := by omega
    have h3 : ∑ r ∈ Finset.range (2 * p + 2), (x r).natAbs = 2 * p := by omega
    rw [h3, hT1, mul_zero] at e2
    rw [e1, e2, zero_add] at e4
    rw [← e4] at h2
    simp at h2
  have hg : ∀ r ∈ Finset.range (2 * p + 3), (x r).natAbs ≤ (if r = a then 0 else 1 : ℕ) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    split_ifs with h
    · rw [h, ha0]; simp
    · rcases Nat.lt_or_ge r (2 * p + 2) with h1 | h1
      · exact hle r h1
      · rw [show r = 2 * p + 2 by omega]; exact hk1
  have hall := (Finset.sum_eq_sum_iff_of_le hg).mp (by
    rw [htot, show 2 * p + 3 = 2 * p + 2 + 1 by ring, gsum a (2 * p + 2)]
    split_ifs <;> omega)
  intro q hq
  rw [← gsum a q]
  exact Finset.sum_congr rfl fun r hr => hall r (by
    have := Finset.mem_range.mp hr
    exact Finset.mem_range.mpr (by omega))
lemma Tt_even (p : ℕ) : Tt_N42d (2 * p) = 0 := by
  unfold Tt_N42d
  split_ifs <;> omega
lemma cmp_nonneg (q : ℕ) : (0 : ℤ) ≤ Tt_N42d (q + 1 - (if 0 ≤ q then 1 else 0)) -
    Tb_N42d (q + 1 - (if 1 ≤ q then 1 else 0)) := by
  rcases q with _ | q
  · simp [Tt_N42d, Tb_N42d]
  · rw [if_pos (Nat.zero_le _), if_pos (by omega), show q + 1 + 1 - 1 = q + 1 by omega]
    unfold Tb_N42d Tt_N42d
    split_ifs <;> omega
theorem ne3_top {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) (hk : ∀ j, u j ≤ u k) : False := by
  have hne : Nonempty ι := ⟨k⟩
  obtain ⟨ν, hν⟩ := enu_exists_N42a u h.1
  have hp := h.2.2.2.2.2.2.1
  have hkν : ν (2 * p + 2) = k := by
    obtain ⟨q, hq, hqk⟩ := hν.2 k
    rcases Nat.lt_or_ge q (2 * p + 2) with h1 | h1
    · have := hν.1 q (2 * p + 2) h1 (by omega)
      rw [hqk] at this
      exact absurd this (not_lt.mpr (hk _))
    · rw [← hqk]; congr 1; omega
  have hne_k : ∀ a, a ≤ 1 → ν a ≠ k := fun a ha e => by
    have := enu_inj_N42a hν (by omega) (by omega) (e.trans hkν.symm)
    omega
  have huniv : ∀ f : ι → ℕ, ∑ r ∈ Finset.range (2 * p + 3), f (ν r) = ∑ j, f j := by
    intro f
    have := enu_sum hν f (q := 2 * p + 2) (by omega)
    rw [show 2 * p + 2 + 1 = 2 * p + 3 by ring] at this
    rw [← this, Finset.filter_true_of_mem fun j _ => by rw [hkν]; exact hk j]
  have hwt : ∀ a, a ≤ 1 → 2 * p + 2 ≤ ∑ j, (M (ν a) j).natAbs →
      ∑ j, (M (ν a) j).natAbs = 2 * p + 2 := by
    intro a ha hge
    have h1 := row_weight_le h (ν a) (hne_k a ha)
    have h2 := row_weight_even h (ν a)
    rw [Nat.even_iff] at h2
    omega
  have hentry : ∀ a, a ≤ 1 → (∀ r < 2 * p + 2, (M (ν a) (ν r)).natAbs ≤ 1) ∧
      (M (ν a) (ν (2 * p + 2))).natAbs ≤ 2 := by
    intro a ha
    constructor
    · intro r hr
      have hrk : ν r ≠ k := fun e => by
        have := enu_inj_N42a hν (by omega) (by omega) (e.trans hkν.symm)
        omega
      rcases h.2.2.2.1 (ν a) (ν r) (hne_k a ha) hrk with h0 | h0 | h0 <;> simp [h0]
    · rw [hkν]
      have := h.2.2.2.2.1 (ν a)
      omega
  have hs0 : ∀ j, M (ν 0) j ≠ 0 → u (ν 0) < u j := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    rcases Nat.eq_zero_or_pos r with r0 | r0
    · subst r0; exact absurd (h.2.2.1 _) hj
    · exact hν.1 0 r r0 hr
  have hw0 := hwt 0 (by omega) (row_count2 h (ν 0) (Or.inl hs0))
  obtain ⟨c, hc1, hc2⟩ := row_enuA h hν (ν 0) hs0 hw0
  rw [hc] at hc2
  have hW0 := full_of_top 0 (by omega) (fun r => M (ν 0) (ν r)) Tt_N42d c
    (by rw [show 2 * p + 2 = 2 * (p + 1) by ring]; exact Tt_even _) (Tt_even p) hc2
    (by rw [huniv fun j => (M (ν 0) j).natAbs, hw0]) (hentry 0 (by omega)).1
    (hentry 0 (by omega)).2 (h.2.2.1 _)
  have h01 : (M (ν 1) (ν 0)).natAbs = 1 := by
    have q0 := hW0 0 (by omega)
    have q1 := hW0 1 (by omega)
    rw [Finset.sum_range_succ] at q1
    rw [h.2.1]
    simp only [zero_add] at q0 q1
    simp only [Nat.zero_le, if_true, zero_le_one] at q0 q1
    omega
  have hs1 : ∀ j, j ≠ ν 0 → M (ν 1) j ≠ 0 → u (ν 1) < u j := by
    intro j hj0 hj
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    have hr0 : r ≠ 0 := fun e => hj0 (by rw [e])
    have hr1 : r ≠ 1 := fun e => hj (by rw [e]; exact h.2.2.1 _)
    exact hν.1 1 r (by omega) hr
  have hbelow : ∑ j ∈ Finset.univ.filter (fun j => u j < u (ν 1)), (M (ν 1) j).natAbs ≤ 1 := by
    rw [Finset.sum_eq_single_of_mem (ν 0) (by simpa using hν.1 0 1 (by omega) (by omega)), h01]
    intro j hj hj0
    by_contra hz
    have := hs1 j hj0 (fun e => hz (by rw [e]; rfl))
    exact absurd (Finset.mem_filter.mp hj).2 (not_lt.mpr this.le)
  have hw1 := hwt 1 le_rfl (row_count2B h (ν 1) (Or.inl hbelow))
  obtain ⟨d, hd1, hd2⟩ := row_enuB h hν (ν 1) (ν 0) (hν.1 0 1 (by omega) (by omega)) h01 hs1 hw1
  rw [hc] at hd2
  have hTb : ∀ t, 3 ≤ t → Tb_N42d t = Tt_N42d t := by
    intro t ht
    unfold Tb_N42d
    rw [if_neg (by omega), if_neg (by omega)]
  have hW1 := full_of_top 1 le_rfl (fun r => M (ν 1) (ν r)) Tb_N42d d
    (by rw [hTb _ (by omega), show 2 * p + 2 = 2 * (p + 1) by ring]; exact Tt_even _)
    (by rw [hTb _ (by omega)]; exact Tt_even p) hd2
    (by rw [huniv fun j => (M (ν 1) j).natAbs, hw1]) (hentry 1 le_rfl).1
    (hentry 1 le_rfl).2 (h.2.2.1 _)
  have hcc : c * c = 1 := by rcases hc1 with rfl | rfl <;> norm_num
  have hdd : d * d = 1 := by rcases hd1 with rfl | rfl <;> norm_num
  have hA := cmp2 h hν (ν 0) (ν 1) c d ⟨ν 0, by
    rw [h.2.2.1, mul_zero, zero_sub]
    have : M (ν 1) (ν 0) ≠ 0 := by
      intro e; rw [e] at h01; simp at h01
    rcases hd1 with rfl | rfl <;> simpa using this⟩
  rw [hc] at hA
  obtain ⟨s, g1, g2⟩ := hA
  have hD : ∀ q < 2 * p + 3, (0 : ℤ) ≤ c * ∑ r ∈ Finset.range (q + 1), M (ν 0) (ν r) -
      d * ∑ r ∈ Finset.range (q + 1), M (ν 1) (ν r) := by
    intro q hq
    rw [hc2 q hq, hd2 q hq, hW0 q hq, hW1 q hq, ← mul_assoc, ← mul_assoc, hcc, hdd, one_mul, one_mul]
    exact cmp_nonneg q
  obtain ⟨-, k2⟩ := g2 0 (by omega)
  exact absurd k2 (not_lt.mpr (mul_nonneg (hD _ (g1 0 (by omega)).1) (hD _ (g1 (0 + 1) (by omega)).1)))
theorem ne3_extreme {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) :
    ¬ (∀ j, u j ≤ u k) ∧ ¬ (∀ j, u k ≤ u j) :=
  ⟨fun hk => ne3_top h hc hk, fun hk => ne3_top (refl_sys2 h) hc fun j => neg_le_neg (hk j)⟩
lemma two_ext_w {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z z' : Hyperreal}
    {p : ℕ} (h : WR v σ z p) (h' : WR v σ z' p) (hz : z ≠ z')
    (hl : (Finset.univ.filter fun j => σ j = 1).card = p + 1) (s : Hyperreal)
    (hs : ∀ k m, 0 < s * ((z - v k) * (z' - v m))) : False := by
  have hp := h.2.2.2.1
  obtain ⟨a, b, c1, c2, -⟩ := Lp_lin_w h hl.le
  obtain ⟨a', b', c1', c2', -⟩ := Lp_lin_w h' hl.le
  have ha : a' = a := by
    have q1 := c1 0
    rw [c1' 0] at q1; simpa using q1
  have hb : b' = b := by
    have q1 := c1 1
    rw [c1' 1, ha] at q1; simpa using q1
  rw [ha, hb] at c2'
  set A := Finset.univ.filter fun j => σ j = 1 with hA
  have hq : ∀ k m, 0 < s * ((z - v k)⁻¹ * (z' - v m)⁻¹) := by
    intro k m
    have h1 := hs k m
    have h2 : z - v k ≠ 0 := sub_ne_zero.mpr (h.2.2.1 k).symm
    have h3 : z' - v m ≠ 0 := sub_ne_zero.mpr (h'.2.2.1 m).symm
    have h4 : s * ((z - v k)⁻¹ * (z' - v m)⁻¹) =
        s * ((z - v k) * (z' - v m)) * ((z - v k)⁻¹ * (z' - v m)⁻¹) ^ 2 := by
      field_simp
    rw [h4]
    exact mul_pos h1 (sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero h3)))
  have hprod : cs_N42a v σ z 1 * cs_N42a v σ z' 1 =
      ∑ k ∈ A, ∑ m ∈ A, (z - v k)⁻¹ * (z' - v m)⁻¹ := by
    unfold cs_N42a
    rw [Finset.sum_mul_sum]
  have hdiff : cs_N42a v σ z' 1 - cs_N42a v σ z 1 =
      (z - z') * ∑ k ∈ A, (z - v k)⁻¹ * (z' - v k)⁻¹ := by
    unfold cs_N42a
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : z - v k ≠ 0 := sub_ne_zero.mpr (h.2.2.1 k).symm
    have h3 : z' - v k ≠ 0 := sub_ne_zero.mpr (h'.2.2.1 k).symm
    field_simp; ring
  have hoff : 0 < s * (cs_N42a v σ z 1 * cs_N42a v σ z' 1 -
      ∑ k ∈ A, (z - v k)⁻¹ * (z' - v k)⁻¹) := by
    rw [hprod, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_pos (fun k hk => ?_) (by rw [← Finset.card_pos]; omega)
    rw [← Finset.add_sum_erase _ _ hk, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_pos (fun m _ => hq k m) ?_
    rw [← Finset.card_pos, Finset.card_erase_of_mem hk]; omega
  obtain ⟨k0, hk0⟩ : A.Nonempty := by rw [← Finset.card_pos]; omega
  have hcc : 0 < s * (cs_N42a v σ z 1 * cs_N42a v σ z' 1) := by
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_pos (fun k _ => ?_) ⟨k0, hk0⟩
    rw [Finset.mul_sum]
    exact Finset.sum_pos (fun m _ => hq k m) ⟨k0, hk0⟩
  have hc0 : cs_N42a v σ z 1 ≠ 0 := by
    intro hh; rw [hh] at hcc; simp at hcc
  have hb0 : b ≠ 0 := by
    intro hh
    rw [hh] at c2
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp c2.symm with q | q
      · simpa using q
      · exact absurd q hc0
    have := Lp_ne_w h k0
    rw [c1, hh, ha0] at this
    simp at this
  have h5 : b * ((z - z') * (cs_N42a v σ z 1 * cs_N42a v σ z' 1) -
      (cs_N42a v σ z' 1 - cs_N42a v σ z 1)) = 0 := by
    linear_combination -(cs_N42a v σ z' 1) * c2 + cs_N42a v σ z 1 * c2'
  have h6 := (mul_eq_zero.mp h5).resolve_left hb0
  rw [hdiff, ← mul_sub] at h6
  have h7 := (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr hz)
  rw [h7] at hoff
  simp at hoff
theorem ext2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i i' : ι) (hii : i ≠ i') (e : ℤ) (hprop : ∀ j, M i j = e * M i' j)
    (hw : ∑ j, (M i j).natAbs = 2 * p + 2)
    (hi : (∀ j, M i j ≠ 0 → u i < u j) ∨ (∀ j, M i j ≠ 0 → u j < u i))
    (hi' : (∀ j, M i' j ≠ 0 → u i' < u j) ∨ (∀ j, M i' j ≠ 0 → u j < u i')) : False := by
  have hW := wr_of_row2 h i
  have hne' : ∀ x : UIdx (M i), M i' x.1 ≠ 0 := fun x hx =>
    uidx_ne (M i) x (by rw [hprop, hx, mul_zero])
  have hW' : WR (fun x : UIdx (M i) => u x.1) (fun x => Int.sign (M i x.1)) (u i') p := by
    refine ⟨hW.1, hW.2.1, fun x hx => ?_, hW.2.2.2.1, hW.2.2.2.2.1, ?_⟩
    · exact hne' x (by rw [h.1 hx]; exact h.2.2.1 i')
    · have h1 := usum (M i) (fun j => (u i' - u j)⁻¹)
      have h2 : ∑ j, (M i j : Hyperreal) * (u i' - u j)⁻¹ =
          (e : Hyperreal) * ∑ j, (M i' j : Hyperreal) / (u i' - u j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hprop j]; push_cast; ring
      rw [h2, h.2.2.2.2.2.2.2.2 i', mul_zero] at h1
      simpa [div_eq_mul_inv] using h1
  have hl : (Finset.univ.filter fun x : UIdx (M i) => Int.sign (M i x.1) = 1).card = p + 1 := by
    have := (wr_card hW).1
    have := ucard_all (M i)
    omega
  have hne : u i ≠ u i' := fun hh => hii (h.1 hh)
  rcases hi with hi | hi <;> rcases hi' with hk | hk
  · refine two_ext_w hW hW' hne hl 1 fun x y => ?_
    have a1 := hi x.1 (uidx_ne (M i) x)
    have a2 := hk y.1 (hne' y)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
  · refine two_ext_w hW hW' hne hl (-1) fun x y => ?_
    have a1 := hi x.1 (uidx_ne (M i) x)
    have a2 := hk y.1 (hne' y)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
  · refine two_ext_w hW hW' hne hl (-1) fun x y => ?_
    have a1 := hi x.1 (uidx_ne (M i) x)
    have a2 := hk y.1 (hne' y)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
  · refine two_ext_w hW hW' hne hl 1 fun x y => ?_
    have a1 := hi x.1 (uidx_ne (M i) x)
    have a2 := hk y.1 (hne' y)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
lemma both3 {α : Type*} [AddCommMonoid α] (g : ℕ → α) (n k : ℕ) (hk : k ≤ n) :
    ∑ r ∈ Finset.range k, g r + ∑ r ∈ Finset.range (n - k), g (n - 1 - r) =
      ∑ r ∈ Finset.range n, g r := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, zero_add, Nat.sub_zero]
    exact Finset.sum_range_reflect g n
  | succ k ih =>
    rw [← ih (by omega), Finset.sum_range_succ, show n - k = n - (k + 1) + 1 by omega,
      Finset.sum_range_succ _ (n - (k + 1)), show n - 1 - (n - (k + 1)) = k by omega]
    abel
lemma Tt_refl (p n : ℕ) (hn : n ≤ 2 * p + 2) :
    Tt_N42d (2 * p + 2 - n) = (if p % 2 = 0 then 1 else -1) * Tt_N42d n := by
  unfold Tt_N42d
  split_ifs <;> omega
lemma enu_univ {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (he : Enu_N42a u ν)
    {α : Type*} [AddCommMonoid α] (f : ι → α) :
    ∑ r ∈ Finset.range (Fintype.card ι), f (ν r) = ∑ j, f j := by
  refine Finset.sum_bij (fun r _ => ν r) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    exact enu_inj_N42a he ha hb hab
  · intro j _
    obtain ⟨r, hr, rfl⟩ := he.2 j
    exact ⟨r, Finset.mem_range.mpr hr, rfl⟩
lemma row_sum0 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (i : ι) : ∑ j, M i j = 0 := by
  have h1 := h.2.2.2.2.2.2.2.1 0 (by have := h.2.2.2.2.2.2.1; omega) i
  simp only [pow_zero, mul_one] at h1
  exact_mod_cast h1
theorem row_enuA_top {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) {ν : ℕ → ι} (hν : Enu_N42a u ν) (i : ι)
    (hs : ∀ j, M i j ≠ 0 → u j < u i) (hw : ∑ j, (M i j).natAbs = 2 * p + 2) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ q < Fintype.card ι,
      ∑ r ∈ Finset.range (q + 1), M i (ν r) =
        c * Tt_N42d (∑ r ∈ Finset.range (q + 1), (M i (ν r)).natAbs) := by
  obtain ⟨c, hc, hpat⟩ := row_enuA (refl_sys2 h) (enu_refl_N42e hν) i
    (fun j hj => neg_lt_neg (hs j hj)) hw
  refine ⟨-c * (if p % 2 = 0 then 1 else -1), ?_, fun q hq => ?_⟩
  · rcases hc with rfl | rfl <;> split_ifs <;> simp
  · have b1 := both3 (fun r => M i (ν r)) (Fintype.card ι) (q + 1) (by omega)
    have b2 := both3 (fun r => (M i (ν r)).natAbs) (Fintype.card ι) (q + 1) (by omega)
    rw [enu_univ hν (fun j => M i j), row_sum0 h i] at b1
    rw [enu_univ hν (fun j => (M i j).natAbs), hw] at b2
    rcases Nat.lt_or_ge (q + 1) (Fintype.card ι) with hlt | hge
    · have e := hpat (Fintype.card ι - (q + 1) - 1) (by omega)
      rw [show Fintype.card ι - (q + 1) - 1 + 1 = Fintype.card ι - (q + 1) by omega] at e
      beta_reduce at e b1 b2
      have e2 : ∑ r ∈ Finset.range (Fintype.card ι - (q + 1)),
          (M i (ν (Fintype.card ι - 1 - r))).natAbs =
          2 * p + 2 - ∑ r ∈ Finset.range (q + 1), (M i (ν r)).natAbs := by omega
      rw [e2, Tt_refl p _ (by omega)] at e
      rw [e] at b1
      linear_combination b1
    · have hqn : q + 1 = Fintype.card ι := by omega
      rw [hqn, Nat.sub_self, Finset.sum_range_zero, add_zero] at b1 b2
      rw [hqn, b1, b2]
      have : Tt_N42d (2 * p + 2) = 0 := by unfold Tt_N42d; split_ifs <;> omega
      rw [this, mul_zero]
theorem mutual3 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) {ν : ℕ → ι} (hν : Enu_N42a u ν) (i i' : ι) (hii : i ≠ i')
    (hw : ∑ j, (M i j).natAbs = 2 * p + 2)
    (hi : (∀ j, M i j ≠ 0 → u i < u j) ∨ (∀ j, M i j ≠ 0 → u j < u i))
    (hi' : (∀ j, M i' j ≠ 0 → u i' < u j) ∨ (∀ j, M i' j ≠ 0 → u j < u i'))
    (habs : ∀ j, (M i j).natAbs = (M i' j).natAbs) : False := by
  have hw' : ∑ j, (M i' j).natAbs = 2 * p + 2 := by
    rw [← hw]; exact Finset.sum_congr rfl fun j _ => (habs j).symm
  have key : ∀ i0, ∑ j, (M i0 j).natAbs = 2 * p + 2 →
      ((∀ j, M i0 j ≠ 0 → u i0 < u j) ∨ (∀ j, M i0 j ≠ 0 → u j < u i0)) →
      ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ q < Fintype.card ι,
        ∑ r ∈ Finset.range (q + 1), M i0 (ν r) =
          c * Tt_N42d (∑ r ∈ Finset.range (q + 1), (M i0 (ν r)).natAbs) := by
    intro i0 hw0 hi0
    rcases hi0 with a | a
    · exact row_enuA h hν i0 a hw0
    · exact row_enuA_top h hν i0 a hw0
  obtain ⟨c, hc, hR⟩ := key i hw hi
  obtain ⟨d, hd, hR'⟩ := key i' hw' hi'
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hS : ∀ q < Fintype.card ι, ∑ r ∈ Finset.range (q + 1), M i (ν r) =
      c * d * ∑ r ∈ Finset.range (q + 1), M i' (ν r) := by
    intro q hq
    have e : ∑ r ∈ Finset.range (q + 1), (M i (ν r)).natAbs =
        ∑ r ∈ Finset.range (q + 1), (M i' (ν r)).natAbs :=
      Finset.sum_congr rfl fun r _ => habs (ν r)
    rw [hR q hq, hR' q hq, e, ← mul_assoc, mul_assoc c d d, hdd, mul_one]
  have hprop : ∀ q < Fintype.card ι, M i (ν q) = c * d * M i' (ν q) := by
    intro q hq
    rcases q with _ | q
    · have := hS 0 hq
      simpa using this
    · have a1 := hS q (by omega)
      have a2 := hS (q + 1) hq
      simp only [Finset.sum_range_succ] at a1 a2
      linear_combination a2 - a1
  refine ext2 h i i' hii (c * d) (fun j => ?_) hw hi hi'
  obtain ⟨q, hq, rfl⟩ := hν.2 j
  exact hprop q hq
lemma form3 (p i0 κ : ℕ) (y : ℕ → ℕ) (hi : i0 < 2 * p + 3) (hκ : κ < 2 * p + 3) (hik : i0 ≠ κ)
    (h0 : y i0 = 0) (h1 : ∀ r < 2 * p + 3, r ≠ κ → y r ≤ 1) (h2 : y κ ≤ 2)
    (htot : ∑ r ∈ Finset.range (2 * p + 3), y r = 2 * p + 2) :
    (∀ r < 2 * p + 3, y r = if r = i0 then 0 else 1) ∨
    ∃ a < 2 * p + 3, a ≠ i0 ∧ a ≠ κ ∧
      ∀ r < 2 * p + 3, y r = if r = i0 ∨ r = a then 0 else if r = κ then 2 else 1 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ r, g r = if r = i0 then 0 else 1 := ⟨_, fun _ => rfl⟩
  have hgs : ∑ r ∈ Finset.range (2 * p + 3), g r = 2 * p + 2 := by
    rw [Finset.sum_congr rfl fun r _ => hg r, show 2 * p + 3 = 2 * p + 2 + 1 by ring,
      gsum i0 (2 * p + 2), if_pos (by omega)]
    omega
  by_cases hk : y κ ≤ 1
  · left
    have hle : ∀ r ∈ Finset.range (2 * p + 3), y r ≤ g r := by
      intro r hr
      rw [hg]
      by_cases e2 : r = i0
      · rw [e2, h0]; simp
      · rw [if_neg e2]
        by_cases e1 : r = κ
        · rw [e1]; exact hk
        · exact h1 r (Finset.mem_range.mp hr) e1
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp (htot.trans hgs.symm)
    exact fun r hr => (hall r (Finset.mem_range.mpr hr)).trans (hg r)
  · right
    have hk2 : y κ = 2 := by omega
    obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ, ∀ r, z r = if r = κ then 1 else y r := ⟨_, fun _ => rfl⟩
    have hκm : κ ∈ Finset.range (2 * p + 3) := Finset.mem_range.mpr hκ
    have hzκ : z κ = 1 := by rw [hz, if_pos rfl]
    have hgκ : g κ = 1 := by rw [hg, if_neg (fun e => hik e.symm)]
    have hzy : ∑ r ∈ Finset.range (2 * p + 3), z r + 1 = ∑ r ∈ Finset.range (2 * p + 3), y r := by
      rw [← Finset.add_sum_erase _ z hκm, ← Finset.add_sum_erase _ y hκm]
      have : ∑ r ∈ (Finset.range (2 * p + 3)).erase κ, z r =
          ∑ r ∈ (Finset.range (2 * p + 3)).erase κ, y r :=
        Finset.sum_congr rfl fun r hr => by rw [hz, if_neg (Finset.ne_of_mem_erase hr)]
      rw [this, hk2, hzκ]; omega
    have hzg : ∀ r ∈ Finset.range (2 * p + 3), z r ≤ g r := by
      intro r hr
      by_cases e1 : r = κ
      · rw [e1, hzκ, hgκ]
      · rw [hz, if_neg e1, hg]
        by_cases e2 : r = i0
        · rw [e2, h0]; simp
        · rw [if_neg e2]; exact h1 r (Finset.mem_range.mp hr) e1
    have hlt : ∑ r ∈ Finset.range (2 * p + 3), z r < ∑ r ∈ Finset.range (2 * p + 3), g r := by omega
    obtain ⟨a, ha, hza⟩ := Finset.exists_lt_of_sum_lt hlt
    have ha' := Finset.mem_range.mp ha
    have hga : g a ≤ 1 := by rw [hg]; split_ifs <;> omega
    have haκ : a ≠ κ := by
      intro e; rw [e, hzκ, hgκ] at hza; omega
    have hai : a ≠ i0 := by
      intro e; rw [e, hg, if_pos rfl] at hza; omega
    have hza0 : z a = 0 := by omega
    have hga1 : g a = 1 := by omega
    have hya : y a = 0 := by rw [hz, if_neg haκ] at hza0; exact hza0
    have hsum_e : ∑ r ∈ (Finset.range (2 * p + 3)).erase a, z r =
        ∑ r ∈ (Finset.range (2 * p + 3)).erase a, g r := by
      have q1 := Finset.add_sum_erase (Finset.range (2 * p + 3)) z ha
      have q2 := Finset.add_sum_erase (Finset.range (2 * p + 3)) g ha
      omega
    have hall := (Finset.sum_eq_sum_iff_of_le fun r hr =>
      hzg r (Finset.mem_of_mem_erase hr)).mp hsum_e
    refine ⟨a, ha', hai, haκ, fun r hr => ?_⟩
    by_cases e0 : r = a
    · rw [e0, hya, if_pos (Or.inr rfl)]
    · have q := hall r (Finset.mem_erase.mpr ⟨e0, Finset.mem_range.mpr hr⟩)
      rw [hz, hg] at q
      by_cases e1 : r = i0
      · rw [e1, h0, if_pos (Or.inl rfl)]
      · by_cases e2 : r = κ
        · rw [e2, hk2, if_neg (by rw [← e2]; exact fun e => e.elim e1 e0), if_pos rfl]
        · rw [if_neg e2, if_neg e1] at q
          rw [q, if_neg (fun e => e.elim e1 e0), if_neg e2]
lemma psF (i0 n : ℕ) (y : ℕ → ℕ) (hy : ∀ r < n, y r = if r = i0 then 0 else 1) :
    ∀ q < n, ∑ r ∈ Finset.range (q + 1), y r + (if i0 ≤ q then 1 else 0) = q + 1 := by
  intro q hq
  induction q with
  | zero => rw [Finset.sum_range_one, hy 0 hq]; split_ifs <;> omega
  | succ q ih =>
    rw [Finset.sum_range_succ, hy (q + 1) hq]
    have := ih (by omega)
    split_ifs at this ⊢ <;> omega
lemma psD (i0 a κ n : ℕ) (y : ℕ → ℕ) (hia : a ≠ i0) (haκ : a ≠ κ) (hik : i0 ≠ κ)
    (hy : ∀ r < n, y r = if r = i0 ∨ r = a then 0 else if r = κ then 2 else 1) :
    ∀ q < n, ∑ r ∈ Finset.range (q + 1), y r + (if i0 ≤ q then 1 else 0) +
      (if a ≤ q then 1 else 0) = q + 1 + (if κ ≤ q then 1 else 0) := by
  intro q hq
  induction q with
  | zero => rw [Finset.sum_range_one, hy 0 hq]; split_ifs <;> omega
  | succ q ih =>
    rw [Finset.sum_range_succ, hy (q + 1) hq]
    have := ih (by omega)
    split_ifs at this ⊢ <;> omega
lemma alt_virt (f g : ℕ → ℤ) (m m' p κ : ℕ) (hm : m' = m + 1)
    (hfg : ∀ q < m, f q = g (q + if κ ≤ q then 1 else 0)) (h : Alt_N42a f m p) :
    Alt_N42a g m' p := by
  subst hm
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨fun i => s i + if κ ≤ s i then 1 else 0, fun i hi => ⟨?_, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · have := (h1 i hi).1
    show s i + (if κ ≤ s i then 1 else 0) < m + 1
    split_ifs <;> omega
  · show g (s i + if κ ≤ s i then 1 else 0) ≠ 0
    rw [← hfg _ (h1 i hi).1]; exact (h1 i hi).2
  · have := (h2 i hi).1
    show s i + (if κ ≤ s i then 1 else 0) < s (i + 1) + (if κ ≤ s (i + 1) then 1 else 0)
    split_ifs <;> omega
  · show g (s i + if κ ≤ s i then 1 else 0) * g (s (i + 1) + if κ ≤ s (i + 1) then 1 else 0) < 0
    rw [← hfg _ (h1 i (by omega)).1, ← hfg _ (h1 (i + 1) hi).1]; exact (h2 i hi).2
lemma dblA (w : ℕ) (c : ℤ) (hc : c = 1 ∨ c = -1)
    (hx : (c * Tt_N42d (w + 2) - c * Tt_N42d w).natAbs = 2) : w % 2 = 1 := by
  unfold Tt_N42d at hx
  rcases hc with rfl | rfl <;> split_ifs at hx <;> omega
lemma dblB (w : ℕ) (c : ℤ) (hc : c = 1 ∨ c = -1)
    (hx : (c * Tb_N42d (w + 2) - c * Tb_N42d w).natAbs = 2) :
    w = 0 ∨ w = 2 ∨ w = 3 ∨ (5 ≤ w ∧ w % 2 = 1) := by
  unfold Tb_N42d Tt_N42d at hx
  rcases hc with rfl | rfl <;> split_ifs at hx <;> omega
lemma row_seq3 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) {ν : ℕ → ι} (hν : Enu_N42a u ν)
    {κ : ℕ} (hκ : ν κ = k) (hκm : κ < 2 * p + 3) (i0 : ℕ) (hi : i0 < 2 * p + 3) (hik : i0 ≠ κ)
    (hw : ∑ j, (M (ν i0) j).natAbs = 2 * p + 2) :
    (∀ r < 2 * p + 3, (M (ν i0) (ν r)).natAbs = if r = i0 then 0 else 1) ∨
    ∃ a < 2 * p + 3, a ≠ i0 ∧ a ≠ κ ∧ ∀ r < 2 * p + 3,
      (M (ν i0) (ν r)).natAbs = if r = i0 ∨ r = a then 0 else if r = κ then 2 else 1 := by
  have hne : ν i0 ≠ k := fun e =>
    hik (enu_inj_N42a hν (by omega) (by omega) (e.trans hκ.symm))
  refine form3 p i0 κ (fun r => (M (ν i0) (ν r)).natAbs) hi hκm hik ?_ ?_ ?_ ?_
  · simp [h.2.2.1]
  · intro r hr hrκ
    have hrk : ν r ≠ k := fun e =>
      hrκ (enu_inj_N42a hν (by omega) (by omega) (e.trans hκ.symm))
    rcases h.2.2.2.1 (ν i0) (ν r) hne hrk with h0 | h0 | h0 <;> simp [h0]
  · show (M (ν i0) (ν κ)).natAbs ≤ 2
    rw [hκ]
    have := h.2.2.2.2.1 (ν i0)
    omega
  · have := enu_univ hν (fun j => (M (ν i0) j).natAbs)
    rw [hc] at this
    rw [this, hw]
lemma omit_mutual3 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) {ν : ℕ → ι} (hν : Enu_N42a u ν)
    {κ : ℕ} (hκ : ν κ = k) (hκm : κ < 2 * p + 3) (i0 i1 : ℕ) (hi0 : i0 < 2 * p + 3)
    (hi1 : i1 < 2 * p + 3) (h01 : i0 ≠ i1) (h0κ : i0 ≠ κ) (h1κ : i1 ≠ κ)
    (hw0 : ∑ j, (M (ν i0) j).natAbs = 2 * p + 2) (hw1 : ∑ j, (M (ν i1) j).natAbs = 2 * p + 2)
    (he0 : (∀ j, M (ν i0) j ≠ 0 → u (ν i0) < u j) ∨ (∀ j, M (ν i0) j ≠ 0 → u j < u (ν i0)))
    (he1 : (∀ j, M (ν i1) j ≠ 0 → u (ν i1) < u j) ∨ (∀ j, M (ν i1) j ≠ 0 → u j < u (ν i1)))
    (hz : M (ν i0) (ν i1) = 0) : False := by
  have hz' : M (ν i1) (ν i0) = 0 := by rw [h.2.1]; exact hz
  have hne : ν i0 ≠ ν i1 := fun e => h01 (enu_inj_N42a hν (by omega) (by omega) e)
  rcases row_seq3 h hc hν hκ hκm i0 hi0 h0κ hw0 with hf | ⟨a, ha, ha0, haκ, hf⟩
  · have q := hf i1 hi1
    rw [hz, if_neg (Ne.symm h01)] at q
    simp at q
  · rcases row_seq3 h hc hν hκ hκm i1 hi1 h1κ hw1 with hg | ⟨b, hb, hb0, hbκ, hg⟩
    · have q := hg i0 hi0
      rw [hz', if_neg h01] at q
      simp at q
    · have ha1 : a = i1 := by
        have q := hf i1 hi1
        rw [hz] at q
        simp only [Int.natAbs_zero] at q
        split_ifs at q <;> omega
      have hb1 : b = i0 := by
        have q := hg i0 hi0
        rw [hz'] at q
        simp only [Int.natAbs_zero] at q
        split_ifs at q <;> omega
      refine mutual3 h hν (ν i0) (ν i1) hne hw0 he0 he1 fun j => ?_
      obtain ⟨r, hr, rfl⟩ := hν.2 j
      rw [hc] at hr
      rw [hf r hr, hg r hr, ha1, hb1]
      split_ifs <;> omega
theorem bottom_pos {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) {ν : ℕ → ι} (hν : Enu_N42a u ν)
    {κ : ℕ} (hκ : ν κ = k) (h2 : 2 ≤ κ) (hκ1 : κ ≤ 2 * p + 1) :
    κ = 3 ∨ κ = 4 ∨ (κ = 2 * p + 1 ∧ ∃ a, 2 ≤ a ∧ a ≤ 5 ∧ ∀ r < 2 * p + 3,
      (M (ν 0) (ν r)).natAbs = if r = 0 ∨ r = a then 0 else if r = κ then 2 else 1) := by
  have hp := h.2.2.2.2.2.2.1
  have hκm : κ < 2 * p + 3 := by omega
  have hne_k : ∀ a, a < 2 * p + 3 → a ≠ κ → ν a ≠ k := fun a ha hak e =>
    hak (enu_inj_N42a hν (by omega) (by omega) (e.trans hκ.symm))
  have hwt : ∀ a, a < 2 * p + 3 → a ≠ κ → 2 * p + 2 ≤ ∑ j, (M (ν a) j).natAbs →
      ∑ j, (M (ν a) j).natAbs = 2 * p + 2 := by
    intro a ha hak hge
    have h1 := row_weight_le h (ν a) (hne_k a ha hak)
    have h2 := row_weight_even h (ν a)
    rw [Nat.even_iff] at h2
    omega
  have hs0 : ∀ j, M (ν 0) j ≠ 0 → u (ν 0) < u j := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    rcases Nat.eq_zero_or_pos r with r0 | r0
    · subst r0; exact absurd (h.2.2.1 _) hj
    · exact hν.1 0 r r0 hr
  have hw0 := hwt 0 (by omega) (by omega) (row_count2 h (ν 0) (Or.inl hs0))
  have hsT : ∀ j, M (ν (2 * p + 2)) j ≠ 0 → u j < u (ν (2 * p + 2)) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    rcases Nat.lt_or_ge r (2 * p + 2) with r0 | r0
    · exact hν.1 r (2 * p + 2) r0 (by omega)
    · exact absurd (by rw [show r = 2 * p + 2 by omega]; exact h.2.2.1 _) hj
  have hwT := hwt (2 * p + 2) (by omega) (by omega) (row_count2 h (ν (2 * p + 2)) (Or.inr hsT))
  have hz0T : M (ν 0) (ν (2 * p + 2)) ≠ 0 := fun hz =>
    omit_mutual3 h hc hν hκ hκm 0 (2 * p + 2) (by omega) (by omega) (by omega) (by omega)
      (by omega) hw0 hwT (Or.inl hs0) (Or.inr hsT) hz
  have hz01 : M (ν 0) (ν 1) ≠ 0 := by
    intro hz
    have hz' : M (ν 1) (ν 0) = 0 := by rw [h.2.1]; exact hz
    have hs1 : ∀ j, M (ν 1) j ≠ 0 → u (ν 1) < u j := by
      intro j hj
      obtain ⟨r, hr, rfl⟩ := hν.2 j
      have hr0 : r ≠ 0 := fun e => hj (by rw [e]; exact hz')
      have hr1 : r ≠ 1 := fun e => hj (by rw [e]; exact h.2.2.1 _)
      exact hν.1 1 r (by omega) hr
    have hw1 := hwt 1 (by omega) (by omega) (row_count2 h (ν 1) (Or.inl hs1))
    exact omit_mutual3 h hc hν hκ hκm 0 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) hw0 hw1 (Or.inl hs0) (Or.inl hs1) hz
  have h10 : (M (ν 1) (ν 0)).natAbs = 1 := by
    have e : M (ν 1) (ν 0) ≠ 0 := by rw [h.2.1]; exact hz01
    rcases h.2.2.2.1 (ν 1) (ν 0) (hne_k 1 (by omega) (by omega)) (hne_k 0 (by omega) (by omega))
      with h0 | h0 | h0
    · exact absurd h0 e
    · simp [h0]
    · simp [h0]
  have hs1 : ∀ j, j ≠ ν 0 → M (ν 1) j ≠ 0 → u (ν 1) < u j := by
    intro j hj0 hj
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    have hr0 : r ≠ 0 := fun e => hj0 (by rw [e])
    have hr1 : r ≠ 1 := fun e => hj (by rw [e]; exact h.2.2.1 _)
    exact hν.1 1 r (by omega) hr
  have hbelow : ∑ j ∈ Finset.univ.filter (fun j => u j < u (ν 1)), (M (ν 1) j).natAbs ≤ 1 := by
    rw [Finset.sum_eq_single_of_mem (ν 0) (by simpa using hν.1 0 1 (by omega) (by omega)), h10]
    intro j hj hj0
    by_contra hz
    have := hs1 j hj0 (fun e => hz (by rw [e]; rfl))
    exact absurd (Finset.mem_filter.mp hj).2 (not_lt.mpr this.le)
  have hw1 := hwt 1 (by omega) (by omega) (row_count2B h (ν 1) (Or.inl hbelow))
  obtain ⟨c, hc1, hc2⟩ := row_enuA h hν (ν 0) hs0 hw0
  obtain ⟨d, hd1, hd2⟩ := row_enuB h hν (ν 1) (ν 0) (hν.1 0 1 (by omega) (by omega)) h10 hs1 hw1
  rw [hc] at hc2 hd2
  have hV0 : ∃ a', 2 ≤ a' ∧ a' ≤ 2 * p + 2 ∧
      (∀ q < 2 * p + 3, ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs =
        q + (if κ ≤ q then 1 else 0) - (if a' ≤ q + (if κ ≤ q then 1 else 0) then 1 else 0)) ∧
      (a' = κ + 1 ∨ (a' ≠ κ ∧ a' ≠ κ + 1 ∧ (M (ν 0) (ν κ)).natAbs = 2 ∧
        ∃ a, a' = a + (if κ < a then 1 else 0) ∧ ∀ r < 2 * p + 3,
          (M (ν 0) (ν r)).natAbs = if r = 0 ∨ r = a then 0 else if r = κ then 2 else 1)) := by
    rcases row_seq3 h hc hν hκ hκm 0 (by omega) (by omega) hw0 with hf | ⟨a, ha, ha0, haκ, hf⟩
    · refine ⟨κ + 1, by omega, by omega, fun q hq => ?_, Or.inl rfl⟩
      have e : ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs + (if 0 ≤ q then 1 else 0) =
          q + 1 := psF 0 (2 * p + 3) (fun r => (M (ν 0) (ν r)).natAbs) hf q hq
      split_ifs at e ⊢ <;> omega
    · have ha1 : a ≠ 1 := by
        intro e1
        have q := hf 1 (by omega)
        rw [if_pos (Or.inr e1.symm)] at q
        exact hz01 (Int.natAbs_eq_zero.mp q)
      have haT : a ≠ 2 * p + 2 := by
        intro e1
        have q := hf (2 * p + 2) (by omega)
        rw [if_pos (Or.inr e1.symm)] at q
        exact hz0T (Int.natAbs_eq_zero.mp q)
      refine ⟨a + (if κ < a then 1 else 0), by split_ifs <;> omega, by split_ifs <;> omega,
        fun q hq => ?_, Or.inr ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_, a, rfl, hf⟩⟩
      · have e : ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs + (if 0 ≤ q then 1 else 0) +
            (if a ≤ q then 1 else 0) = q + 1 + (if κ ≤ q then 1 else 0) :=
          psD 0 a κ (2 * p + 3) (fun r => (M (ν 0) (ν r)).natAbs) ha0 haκ (by omega) hf q hq
        split_ifs at e ⊢ <;> omega
      · rw [hf κ hκm]; split_ifs <;> omega
  have hW10 : ∑ r ∈ Finset.range (0 + 1), (M (ν 1) (ν r)).natAbs = 1 := by simp [h10]
  have hV1 : ∃ b', 2 ≤ b' ∧
      (∀ q < 2 * p + 3, 1 ≤ q → ∑ r ∈ Finset.range (q + 1), (M (ν 1) (ν r)).natAbs =
        q + (if κ ≤ q then 1 else 0) - (if b' ≤ q + (if κ ≤ q then 1 else 0) then 1 else 0)) ∧
      (b' = κ ∨ (b' ≠ κ ∧ b' ≠ κ + 1 ∧ (M (ν 1) (ν κ)).natAbs = 2)) := by
    rcases row_seq3 h hc hν hκ hκm 1 (by omega) (by omega) hw1 with hf | ⟨b, hb, hb0, hbκ, hf⟩
    · refine ⟨κ, by omega, fun q hq hq1 => ?_, Or.inl rfl⟩
      have e : ∑ r ∈ Finset.range (q + 1), (M (ν 1) (ν r)).natAbs + (if 1 ≤ q then 1 else 0) =
          q + 1 := psF 1 (2 * p + 3) (fun r => (M (ν 1) (ν r)).natAbs) hf q hq
      split_ifs at e ⊢ <;> omega
    · have hb00 : b ≠ 0 := by
        intro e0
        have q := hf 0 (by omega)
        rw [h10, if_pos (Or.inr e0.symm)] at q
        omega
      refine ⟨b + (if κ < b then 1 else 0), by split_ifs <;> omega,
        fun q hq hq1 => ?_, Or.inr ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩⟩
      · have e : ∑ r ∈ Finset.range (q + 1), (M (ν 1) (ν r)).natAbs + (if 1 ≤ q then 1 else 0) +
            (if b ≤ q then 1 else 0) = q + 1 + (if κ ≤ q then 1 else 0) :=
          psD 1 b κ (2 * p + 3) (fun r => (M (ν 1) (ν r)).natAbs) hb0 hbκ (by omega) hf q hq
        split_ifs at e ⊢ <;> omega
      · rw [hf κ hκm]; split_ifs <;> omega
  obtain ⟨a', ha1, ha2, hW0, ht0⟩ := hV0
  obtain ⟨b', hb1, hW1, ht1⟩ := hV1
  have hcc : c * c = 1 := by rcases hc1 with rfl | rfl <;> norm_num
  have hdd : d * d = 1 := by rcases hd1 with rfl | rfl <;> norm_num
  have hA := cmp2 h hν (ν 0) (ν 1) c d ⟨ν 0, by
    rw [h.2.2.1, mul_zero, zero_sub]
    have : M (ν 1) (ν 0) ≠ 0 := by
      intro e; rw [e] at h10; simp at h10
    rcases hd1 with rfl | rfl <;> simpa using this⟩
  rw [hc] at hA
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k = if k = 0 then 1 else
      Tt_N42d (k - if a' ≤ k then 1 else 0) - Tb_N42d (k - if b' ≤ k then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hfg : ∀ q < 2 * p + 3, c * ∑ r ∈ Finset.range (q + 1), M (ν 0) (ν r) -
      d * ∑ r ∈ Finset.range (q + 1), M (ν 1) (ν r) = g (q + if κ ≤ q then 1 else 0) := by
    intro q hq
    rw [hc2 q hq, hd2 q hq, ← mul_assoc, ← mul_assoc, hcc, hdd, one_mul, one_mul, hg]
    rcases Nat.eq_zero_or_pos q with q0 | q0
    · subst q0
      have e0 : 0 + (if κ ≤ 0 then 1 else 0) -
          (if a' ≤ 0 + (if κ ≤ 0 then 1 else 0) then 1 else 0) = 0 := by split_ifs <;> omega
      have e1 : 0 + (if κ ≤ 0 then 1 else 0) = 0 := by split_ifs <;> omega
      rw [hW0 0 (by omega), hW10, e0, if_pos e1]
      simp [Tt_N42d, Tb_N42d]
    · have e1 : ¬ (q + (if κ ≤ q then 1 else 0) = 0) :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le q0 (Nat.le_add_right _ _))
      rw [hW0 q hq, hW1 q hq q0, if_neg e1]
  have hB := alt_virt (fun q => c * ∑ r ∈ Finset.range (q + 1), M (ν 0) (ν r) -
      d * ∑ r ∈ Finset.range (q + 1), M (ν 1) (ν r)) g (2 * p + 3) (2 * p + 4) p κ (by ring)
      hfg hA
  rw [show g = fun k => if k = 0 then 1 else
      Tt_N42d (k - if a' ≤ k then 1 else 0) - Tb_N42d (k - if b' ≤ k then 1 else 0) from
    funext hg] at hB
  obtain ⟨r1, r2⟩ := omit_N42e p a' b' hp ha1 ha2 hb1 hB
  have hD : b' = κ → ∃ a, 2 ≤ a ∧ a ≤ 5 ∧ ∀ r < 2 * p + 3,
      (M (ν 0) (ν r)).natAbs = if r = 0 ∨ r = a then 0 else if r = κ then 2 else 1 := by
    intro hb
    rcases ht0 with ha | ⟨-, -, -, a, haa, hf⟩
    · omega
    · exact ⟨a, by split_ifs at haa <;> omega, by split_ifs at haa <;> omega, hf⟩
  suffices hmain : κ = 3 ∨ κ = 4 ∨ (κ = 2 * p + 1 ∧ b' = κ) by
    rcases hmain with e | e | ⟨e, e'⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨e, hD e'⟩)
  have hk1 : κ - 1 + 1 = κ := by omega
  rcases ht1 with hb | ⟨hb2, hb3, hb4⟩
  · right; right; omega
  · have w1 : ∑ r ∈ Finset.range (κ + 1), (M (ν 1) (ν r)).natAbs = κ - 1 + 2 := by
      rw [hW1 κ hκm (by omega)]; split_ifs <;> omega
    have w0 : ∑ r ∈ Finset.range κ, (M (ν 1) (ν r)).natAbs = κ - 1 := by
      have := hW1 (κ - 1) (by omega) (by omega)
      rw [hk1] at this
      rw [this]; split_ifs <;> omega
    have e1 := hd2 κ hκm
    have e0 := hd2 (κ - 1) (by omega)
    rw [hk1] at e0
    rw [w1] at e1
    rw [w0] at e0
    have hx : M (ν 1) (ν κ) = d * Tb_N42d (κ - 1 + 2) - d * Tb_N42d (κ - 1) := by
      rw [Finset.sum_range_succ] at e1
      linear_combination e1 - e0
    have hB1 := dblB (κ - 1) d hd1 (by rw [← hx]; exact hb4)
    rcases ht0 with ha | ⟨ha3, ha4, ha5, -⟩
    · omega
    · have f1 := hc2 κ hκm
      have f0 := hc2 (κ - 1) (by omega)
      rw [hk1] at f0
      rw [Finset.sum_range_succ] at f1
      rcases Nat.lt_or_ge a' κ with hlt | hge
      · have v1 : ∑ r ∈ Finset.range (κ + 1), (M (ν 0) (ν r)).natAbs = κ - 2 + 2 := by
          rw [hW0 κ hκm]; split_ifs <;> omega
        have v0 : ∑ r ∈ Finset.range κ, (M (ν 0) (ν r)).natAbs = κ - 2 := by
          have := hW0 (κ - 1) (by omega)
          rw [hk1] at this
          rw [this]; split_ifs <;> omega
        rw [v1] at f1
        rw [v0] at f0
        have hy : M (ν 0) (ν κ) = c * Tt_N42d (κ - 2 + 2) - c * Tt_N42d (κ - 2) := by
          linear_combination f1 - f0
        have hA1 := dblA (κ - 2) c hc1 (by rw [← hy]; exact ha5)
        omega
      · have v1 : ∑ r ∈ Finset.range (κ + 1), (M (ν 0) (ν r)).natAbs = κ - 1 + 2 := by
          rw [hW0 κ hκm]; split_ifs <;> omega
        have v0 : ∑ r ∈ Finset.range κ, (M (ν 0) (ν r)).natAbs = κ - 1 := by
          have := hW0 (κ - 1) (by omega)
          rw [hk1] at this
          rw [this]; split_ifs <;> omega
        rw [v1] at f1
        rw [v0] at f0
        have hy : M (ν 0) (ν κ) = c * Tt_N42d (κ - 1 + 2) - c * Tt_N42d (κ - 1) := by
          linear_combination f1 - f0
        have hA1 := dblA (κ - 1) c hc1 (by rw [← hy]; exact ha5)
        omega
theorem top_pos {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) {ν : ℕ → ι} (hν : Enu_N42a u ν)
    {κ : ℕ} (hκ : ν κ = k) (h1 : 1 ≤ κ) (hκ2 : κ ≤ 2 * p) :
    κ = 2 * p - 1 ∨ κ = 2 * p - 2 ∨ κ = 1 := by
  have hν' := enu_refl_N42e hν
  have hk' : (fun q => ν (Fintype.card ι - 1 - q)) (2 * p + 2 - κ) = k := by
    show ν (Fintype.card ι - 1 - (2 * p + 2 - κ)) = k
    rw [hc, show 2 * p + 3 - 1 - (2 * p + 2 - κ) = κ by omega]
    exact hκ
  have := bottom_pos (refl_sys2 h) hc hν' hk' (by omega) (by omega)
  rcases this with e | e | ⟨e, -⟩ <;> omega
theorem mid_pos {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) {ν : ℕ → ι} (hν : Enu_N42a u ν)
    {κ : ℕ} (hκ : ν κ = k) (hκm : κ < 2 * p + 3) :
    κ = 1 ∨ κ = 2 * p + 1 ∨ (p = 3 ∧ κ = 4) := by
  have hp := h.2.2.2.2.2.2.1
  have hex := ne3_extreme h hc
  have h0 : κ ≠ 0 := by
    intro e
    subst e
    refine hex.2 fun j => ?_
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    rw [← hκ]
    rcases Nat.eq_zero_or_pos r with r0 | r0
    · subst r0; exact le_refl _
    · exact (hν.1 0 r r0 hr).le
  have hT : κ ≠ 2 * p + 2 := by
    intro e
    subst e
    refine hex.1 fun j => ?_
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    rw [← hκ]
    rcases Nat.lt_or_ge r (2 * p + 2) with r0 | r0
    · exact (hν.1 r (2 * p + 2) r0 (by omega)).le
    · rw [show r = 2 * p + 2 by omega]
  by_cases a1 : κ = 1
  · exact Or.inl a1
  by_cases a2 : κ = 2 * p + 1
  · exact Or.inr (Or.inl a2)
  have b := bottom_pos h hc hν hκ (by omega) (by omega)
  have t := top_pos h hc hν hκ (by omega) (by omega)
  right; right
  rcases b with e | e | ⟨e, -⟩ <;> rcases t with f | f | f <;> omega
theorem two_pos {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) {ν : ℕ → ι} (hν : Enu_N42a u ν)
    (hκ : ν (2 * p + 1) = k) :
    p = 3 ∧ ∀ r < 2 * p + 3, (M (ν 0) (ν r)).natAbs =
      if r = 0 ∨ r = 5 then 0 else if r = 2 * p + 1 then 2 else 1 := by
  have hp := h.2.2.2.2.2.2.1
  obtain ⟨a, ha2, ha5, hf⟩ : ∃ a, 2 ≤ a ∧ a ≤ 5 ∧ ∀ r < 2 * p + 3,
      (M (ν 0) (ν r)).natAbs = if r = 0 ∨ r = a then 0 else if r = 2 * p + 1 then 2 else 1 := by
    rcases bottom_pos h hc hν hκ (by omega) (by omega) with e | e | ⟨-, q⟩
    · omega
    · omega
    · exact q
  have hκm : 2 * p + 1 < 2 * p + 3 := by omega
  have hne_k : ∀ a, a < 2 * p + 3 → a ≠ 2 * p + 1 → ν a ≠ k := fun a ha hak e =>
    hak (enu_inj_N42a hν (by omega) (by omega) (e.trans hκ.symm))
  have hwt : ∀ a, a < 2 * p + 3 → a ≠ 2 * p + 1 → 2 * p + 2 ≤ ∑ j, (M (ν a) j).natAbs →
      ∑ j, (M (ν a) j).natAbs = 2 * p + 2 := by
    intro a ha hak hge
    have h1 := row_weight_le h (ν a) (hne_k a ha hak)
    have h2 := row_weight_even h (ν a)
    rw [Nat.even_iff] at h2
    omega
  have hs0 : ∀ j, M (ν 0) j ≠ 0 → u (ν 0) < u j := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    rcases Nat.eq_zero_or_pos r with r0 | r0
    · subst r0; exact absurd (h.2.2.1 _) hj
    · exact hν.1 0 r r0 hr
  have hw0 := hwt 0 (by omega) (by omega) (row_count2 h (ν 0) (Or.inl hs0))
  have hsT : ∀ j, M (ν (2 * p + 2)) j ≠ 0 → u j < u (ν (2 * p + 2)) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := hν.2 j
    rcases Nat.lt_or_ge r (2 * p + 2) with r0 | r0
    · exact hν.1 r (2 * p + 2) r0 (by omega)
    · exact absurd (by rw [show r = 2 * p + 2 by omega]; exact h.2.2.1 _) hj
  have hwT := hwt (2 * p + 2) (by omega) (by omega) (row_count2 h (ν (2 * p + 2)) (Or.inr hsT))
  obtain ⟨c, hc1, hc2⟩ := row_enuA h hν (ν 0) hs0 hw0
  obtain ⟨d, hd1, hd2⟩ := row_enuA_top h hν (ν (2 * p + 2)) hsT hwT
  rw [hc] at hc2 hd2
  have hW0 : ∀ q < 2 * p + 3, ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs + 1 +
      (if a ≤ q then 1 else 0) = q + 1 + (if 2 * p + 1 ≤ q then 1 else 0) := by
    intro q hq
    have e : ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs + (if 0 ≤ q then 1 else 0) +
        (if a ≤ q then 1 else 0) = q + 1 + (if 2 * p + 1 ≤ q then 1 else 0) :=
      psD 0 a (2 * p + 1) (2 * p + 3) (fun r => (M (ν 0) (ν r)).natAbs) (by omega) (by omega)
        (by omega) hf q hq
    rw [if_pos (Nat.zero_le q)] at e
    exact e
  have hWT : ∀ q < 2 * p + 3, ∑ r ∈ Finset.range (q + 1), (M (ν (2 * p + 2)) (ν r)).natAbs +
      (if 2 * p + 2 ≤ q then 1 else 0) = q + 1 := by
    rcases row_seq3 h hc hν hκ hκm (2 * p + 2) (by omega) (by omega) hwT with
      hg | ⟨b, hb, hb0, hbκ, hg⟩
    · exact psF (2 * p + 2) (2 * p + 3) (fun r => (M (ν (2 * p + 2)) (ν r)).natAbs) hg
    · exfalso
      have e := psD (2 * p + 2) b (2 * p + 1) (2 * p + 3)
        (fun r => (M (ν (2 * p + 2)) (ν r)).natAbs) hb0 hbκ (by omega) hg
      have e1 : ∑ r ∈ Finset.range (2 * p + 1 + 1), (M (ν (2 * p + 2)) (ν r)).natAbs +
          (if 2 * p + 2 ≤ 2 * p + 1 then 1 else 0) + (if b ≤ 2 * p + 1 then 1 else 0) =
          2 * p + 1 + 1 + (if 2 * p + 1 ≤ 2 * p + 1 then 1 else 0) := e (2 * p + 1) (by omega)
      have e0 : ∑ r ∈ Finset.range (2 * p + 1), (M (ν (2 * p + 2)) (ν r)).natAbs +
          (if 2 * p + 2 ≤ 2 * p then 1 else 0) + (if b ≤ 2 * p then 1 else 0) =
          2 * p + 1 + (if 2 * p + 1 ≤ 2 * p then 1 else 0) := e (2 * p) (by omega)
      have v1 : ∑ r ∈ Finset.range (2 * p + 1 + 1), (M (ν (2 * p + 2)) (ν r)).natAbs =
          2 * p + 2 := by split_ifs at e1 <;> omega
      have v0 : ∑ r ∈ Finset.range (2 * p + 1), (M (ν (2 * p + 2)) (ν r)).natAbs = 2 * p := by
        split_ifs at e0 <;> omega
      have f1 := hd2 (2 * p + 1) (by omega)
      have f0 := hd2 (2 * p) (by omega)
      rw [v1] at f1
      rw [v0] at f0
      rw [Finset.sum_range_succ] at f1
      have hy : M (ν (2 * p + 2)) (ν (2 * p + 1)) =
          d * Tt_N42d (2 * p + 2) - d * Tt_N42d (2 * p) := by linear_combination f1 - f0
      have hx : (M (ν (2 * p + 2)) (ν (2 * p + 1))).natAbs = 2 := by
        rw [hg (2 * p + 1) (by omega)]; split_ifs <;> omega
      have := dblA (2 * p) d hd1 (by rw [← hy]; exact hx)
      omega
  have hcc : c * c = 1 := by rcases hc1 with rfl | rfl <;> norm_num
  have hdd : d * d = 1 := by rcases hd1 with rfl | rfl <;> norm_num
  have hTz : M (ν (2 * p + 2)) (ν 0) ≠ 0 := by
    intro e
    have q := hWT 0 (by omega)
    rw [Finset.sum_range_one, e] at q
    split_ifs at q <;> simp at q <;> omega
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, ∀ q, F q = c * ∑ r ∈ Finset.range (q + 1), M (ν 0) (ν r) -
      -d * ∑ r ∈ Finset.range (q + 1), M (ν (2 * p + 2)) (ν r) := ⟨_, fun _ => rfl⟩
  have hA : Alt_N42a F (2 * p + 3) p := by
    have := cmp2 h hν (ν 0) (ν (2 * p + 2)) c (-d) ⟨ν 0, by
      rw [h.2.2.1, mul_zero, zero_sub]
      rcases hd1 with rfl | rfl <;> simpa using hTz⟩
    rw [hc] at this
    rw [show F = fun q => c * ∑ r ∈ Finset.range (q + 1), M (ν 0) (ν r) -
      -d * ∑ r ∈ Finset.range (q + 1), M (ν (2 * p + 2)) (ν r) from funext hF]
    exact this
  have hval : ∀ q < 2 * p + 3, F q =
      Tt_N42d (∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs) +
      Tt_N42d (∑ r ∈ Finset.range (q + 1), (M (ν (2 * p + 2)) (ν r)).natAbs) := by
    intro q hq
    rw [hF, hc2 q hq, hd2 q hq, neg_mul, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, hcc, hdd,
      one_mul, one_mul]
  have hcl : ∀ q < 2 * p + 3, F q ≠ 0 → (q < a ∧ (0 < F q ↔ (q ≤ 1 ∨ q = 4))) ∨
      (q = 2 * p + 1 ∧ (0 < F q ↔ p % 2 = 0)) := by
    intro q hq hne
    rw [hval q hq] at hne ⊢
    have e0 := hW0 q hq
    have eT := hWT q hq
    rcases Nat.lt_or_ge q a with h1 | h1
    · left
      refine ⟨h1, ?_⟩
      have w0 : ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs = q := by
        split_ifs at e0 <;> omega
      have wT : ∑ r ∈ Finset.range (q + 1), (M (ν (2 * p + 2)) (ν r)).natAbs = q + 1 := by
        split_ifs at eT <;> omega
      rw [w0, wT]
      have : q ≤ 4 := by omega
      clear e0 eT w0 wT hne
      interval_cases q <;> simp [Tt_N42d]
    · rcases Nat.lt_or_ge q (2 * p + 1) with h3 | h3
      · exfalso
        have w0 : ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs = q - 1 := by
          split_ifs at e0 <;> omega
        have wT : ∑ r ∈ Finset.range (q + 1), (M (ν (2 * p + 2)) (ν r)).natAbs = q + 1 := by
          split_ifs at eT <;> omega
        rw [w0, wT] at hne
        apply hne
        unfold Tt_N42d
        split_ifs <;> omega
      · rcases Nat.lt_or_ge q (2 * p + 2) with h4 | h4
        · right
          have hq' : q = 2 * p + 1 := by omega
          have w0 : ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs = 2 * p + 1 := by
            split_ifs at e0 <;> omega
          have wT : ∑ r ∈ Finset.range (q + 1), (M (ν (2 * p + 2)) (ν r)).natAbs =
              2 * p + 2 := by split_ifs at eT <;> omega
          rw [w0, wT]
          refine ⟨hq', ?_⟩
          unfold Tt_N42d
          split_ifs <;> omega
        · exfalso
          have w0 : ∑ r ∈ Finset.range (q + 1), (M (ν 0) (ν r)).natAbs = 2 * p + 2 := by
            split_ifs at e0 <;> omega
          have wT : ∑ r ∈ Finset.range (q + 1), (M (ν (2 * p + 2)) (ν r)).natAbs =
              2 * p + 2 := by split_ifs at eT <;> omega
          rw [w0, wT] at hne
          apply hne
          unfold Tt_N42d
          split_ifs <;> omega
  obtain ⟨s, g1, g2⟩ := hA
  have hsg : ∀ i, i + 1 < p → s i < s (i + 1) ∧ (0 < F (s i) ↔ ¬ 0 < F (s (i + 1))) := by
    intro i hi
    obtain ⟨q1, q2⟩ := g2 i hi
    refine ⟨q1, ?_⟩
    rcases mul_neg_iff.mp q2 with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact ⟨fun _ => not_lt.mpr r2.le, fun _ => r1⟩
    · exact ⟨fun r => absurd r (not_lt.mpr r1.le), fun r => absurd r2 r⟩
  have k0 := hcl (s 0) (g1 0 (by omega)).1 (g1 0 (by omega)).2
  have k1 := hcl (s 1) (g1 1 (by omega)).1 (g1 1 (by omega)).2
  have k2 := hcl (s 2) (g1 2 (by omega)).1 (g1 2 (by omega)).2
  have j0 : s 0 < s 1 ∧ (0 < F (s 0) ↔ ¬ 0 < F (s 1)) := hsg 0 (by omega)
  have j1 : s 1 < s 2 ∧ (0 < F (s 1) ↔ ¬ 0 < F (s 2)) := hsg 1 (by omega)
  have hpa : p = 3 ∧ a = 5 := by
    rcases Nat.lt_or_ge p 4 with p3 | p4
    · omega
    · exfalso
      have k3 := hcl (s 3) (g1 3 (by omega)).1 (g1 3 (by omega)).2
      have j2 : s 2 < s 3 ∧ (0 < F (s 2) ↔ ¬ 0 < F (s 3)) := hsg 2 (by omega)
      rcases Nat.lt_or_ge p 5 with p4' | p5
      · omega
      · have k4 := hcl (s 4) (g1 4 (by omega)).1 (g1 4 (by omega)).2
        have j3 : s 3 < s 4 ∧ (0 < F (s 3) ↔ ¬ 0 < F (s 4)) := hsg 3 (by omega)
        omega
  obtain ⟨hp3, ha5'⟩ := hpa
  subst ha5'
  exact ⟨hp3, hf⟩
theorem two_pos' {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hc : Fintype.card ι = 2 * p + 3) {ν : ℕ → ι} (hν : Enu_N42a u ν)
    (hκ : ν 1 = k) : p = 3 := by
  have hk' : (fun q => ν (Fintype.card ι - 1 - q)) (2 * p + 1) = k := by
    show ν (Fintype.card ι - 1 - (2 * p + 1)) = k
    rw [hc, show 2 * p + 3 - 1 - (2 * p + 1) = 1 by omega]
    exact hκ
  exact (two_pos (refl_sys2 h) hc (enu_refl_N42e hν) hk').1
theorem rowsys2_ne3_p4 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hp4 : 4 ≤ p) : Fintype.card ι ≠ 2 * p + 3 := by
  intro hc
  have hne : Nonempty ι := ⟨k⟩
  obtain ⟨ν, hν⟩ := enu_exists_N42a u h.1
  obtain ⟨κ, hκm, hκ⟩ := hν.2 k
  rw [hc] at hκm
  rcases mid_pos h hc hν hκ hκm with e | e | ⟨e, -⟩
  · subst e
    have := two_pos' h hc hν hκ
    omega
  · subst e
    have := (two_pos h hc hν hκ).1
    omega
  · omega
end Recon.Checked.L_found_one_twin_pair__doubled_node_system
namespace Recon.Checked.L_found_one_twin_pair__doubled_node_system
theorem final : Recon.Statements.S_found_one_twin_pair__doubled_node_system := by
  intro ι _ u M p k h
  have h3 : 2 * p + 3 ≤ Fintype.card ι := rowsys2_card3 ι u M p k h
  exact ⟨h3, fun hp => by have := rowsys2_ne3_p4 (u := u) (M := M) (k := k) h hp; omega⟩
end Recon.Checked.L_found_one_twin_pair__doubled_node_system
theorem Recon.Checked.L_found_one_twin_pair__doubled_node_system : Recon.Statements.S_found_one_twin_pair__doubled_node_system :=
  Recon.Checked.L_found_one_twin_pair__doubled_node_system.final
