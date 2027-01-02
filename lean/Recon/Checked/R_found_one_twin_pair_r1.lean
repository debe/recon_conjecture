import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Checked.R_found_distinct_walks_r1
import Recon.Checked.L_found_distinct_walks__walk_rigidity
import Recon.Checked.L_found_distinct_walks__signed_system
import Recon.Checked.L_found_distinct_walks__sign_rows
import Recon.Checked.L_found_distinct_walks__residue_powers
import Recon.Statements.S_found_one_twin_pair
import Recon.Statements.S_found_one_twin_pair__pair_rigidity
import Recon.Statements.S_found_one_twin_pair__doubled_node_system

open Recon.Checked.R_found_distinct_walks_r1.P1 (aE aE_intCast aE_nonneg natCast_lt_omega resid seqHom seqHom_congr stP)
open Recon.Checked.R_found_distinct_walks_r1.P1.P2 (IsWalkVec walk_expand wc wc_one)
open Recon.Checked.R_found_distinct_walks_r1.P1.P3 (walk_unique)
open Recon.Checked.R_found_distinct_walks_r1.P1.P4 (Xv Xv_expand xs xs_isWalkVec xs_pos)
open Recon.Checked.R_found_distinct_walks_r1.P1.P5 (CProf Prof Prof.adj Prof.lin Prof.mono Prof.mul Prof.mulx Prof.one Yv chg dM dM_cases dM_self dM_symm ind kerM mxp)
open Recon.Checked.R_found_distinct_walks_r1.P11 (laurent_test_classes)
open Recon.Checked.R_found_distinct_walks_r1.P13 (interp_moments)
open Recon.Checked.R_found_distinct_walks_r1.P15 (recip_div)
open Recon.Checked.R_found_distinct_walks_r1.P17 (newton_coeff)
open Recon.Checked.R_found_distinct_walks_r1.P19 (rational_form)
open Recon.Checked.R_found_distinct_walks_r1.P20 (RowSys)
open Recon.Checked.R_found_distinct_walks_r1.P32 (row_sys_card sl)
open Recon.Checked.R_found_distinct_walks_r1.P41 (stP_C_X stP_add stP_mul)
open Recon.Checked.R_found_distinct_walks_r1.P42 (clSum lvlDen)
open Recon.Checked.R_found_distinct_walks_r1.P43 (cluster_residue)
open Recon.Checked.R_found_distinct_walks_r1.P45 (resid_shift)
open Recon.Checked.R_found_distinct_walks_r1.P47 (resid_const)
open Recon.Checked.R_found_distinct_walks_r1.P51 (resid_lemma82)
open Recon.Checked.R_found_distinct_walks_r1.P53 (resid_two)
open Recon.Checked.R_found_distinct_walks_r1.P63.P64 (equitable_walks wc_eq_of_xs xs_lt_of_degree_lt)
open Recon.Checked.R_found_distinct_walks_r1.P87 (wc_wr)
open Recon.Checked.R_found_distinct_walks_r1.P9 (sign_test_classes)
open Recon.Checked.R_found_distinct_walks_r1.P93 (hom_by_type mtype type_al)
open Recon.Checked.R_found_distinct_walks_r1.P95 (Gen prof_span rhom rhom_total totL)
open Recon.Checked.R_found_distinct_walks_r1.P97 (cross_sum dM_germ gp_edge)
open Recon.Checked.R_found_distinct_walks_r1.P98 (cprof_lin cprof_mono cprof_mul cprof_one)
open Recon.Checked.R_found_distinct_walks_r1.P99 (comm_BP vander_BP)
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Filter
lemma exists_seq_rep {ι : Type*} (v : ι → Hyperreal) :
    ∃ f : ℕ → ι → ℝ, ∀ i, v i = seqHom (fun k => f k i) := by
  choose g hg using fun i => Hyperreal.ofSeq_surjective (v i)
  exact ⟨fun k i => g i k, fun i => (hg i).symm⟩
lemma seqHom_eq_iff {f g : ℕ → ℝ} :
    seqHom f = seqHom g ↔ ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k = g k :=
  Filter.Germ.coe_eq
lemma seqHom_lt_iff {f g : ℕ → ℝ} :
    seqHom f < seqHom g ↔ ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k < g k :=
  Hyperreal.ofSeq_lt_ofSeq
variable {n : ℕ}
def Pair (G H : SimpleGraph (Fin n)) : Prop :=
  14 ≤ n ∧ (∀ v, Nonempty (Recon.card G v ≃g Recon.card H v)) ∧ ¬ Nonempty (G ≃g H)
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
noncomputable def psum {K : Type*} [Field K] [LinearOrder K] {ι : Type} [Fintype ι]
    (u w : ι → K) (i : ι) : K :=
  ∑ h ∈ Finset.univ.filter (fun h => u h ≤ u i), w h
open Classical Polynomial
noncomputable def eps_N1 (R : Finset ℝ) (t : ℝ) : ℝ := ∏ r ∈ R, if t < r then -1 else 1
lemma eps_sq_N1 (R : Finset ℝ) (t : ℝ) : eps_N1 R t * eps_N1 R t = 1 := by
  rw [eps_N1, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun r _ => by split_ifs <;> norm_num
lemma eps_pos_N1 (R : Finset ℝ) (t : ℝ) (ht : t ∉ R) : 0 < (∏ r ∈ R, (t - r)) * eps_N1 R t := by
  rw [eps_N1, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun r hr => ?_
  have hne : t ≠ r := fun h => ht (h ▸ hr)
  split_ifs with h
  · linarith
  · have := lt_of_le_of_ne (not_lt.mp h) hne.symm
    linarith
lemma pattern_N1 (c : ℝ → ℝ) (T : Finset ℝ) : (∀ t ∈ T, c t = 0) ∨
    ∃ (R : Finset ℝ) (σ : ℝ) (s : ℕ → ℝ), R ⊆ T ∧ (∀ k ≤ R.card, s k ∈ T ∧ c (s k) ≠ 0) ∧
      (∀ k < R.card, s k < s (k + 1) ∧ c (s k) * c (s (k + 1)) < 0) ∧
      (∀ t ∈ T, 0 ≤ σ * c t * eps_N1 R t) ∧ (∀ r ∈ R, r ≤ s R.card) ∧
      0 < σ * c (s R.card) := by
  induction T using Finset.induction_on_max with
  | empty => left; simp
  | insert x T hx ih =>
    have hxT : x ∉ T := fun h => lt_irrefl _ (hx x h)
    rcases ih with h0 | ⟨R, σ, s, hR, hs, ha, hp, hl, hσ⟩
    · by_cases hc : c x = 0
      · left
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        exacts [hc, h0 t ht]
      · right
        refine ⟨∅, c x, fun _ => x, by simp, by simp [hc], by simp, ?_, by simp, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · simpa [eps_N1] using mul_self_nonneg (c t)
          · simp [h0 t ht]
        · exact mul_self_pos.mpr hc
    · have hlast := (hs _ le_rfl).1
      have e1 : ∀ r ∈ R, ¬ x < r := fun r hr => not_lt.mpr ((hl r hr).trans (hx _ hlast).le)
      have hex : eps_N1 R x = 1 := Finset.prod_eq_one fun r hr => by simp [e1 r hr]
      right
      rcases le_or_gt 0 (σ * c x) with h | h
      · refine ⟨R, σ, s, hR.trans (Finset.subset_insert _ _),
          fun k hk => ⟨Finset.mem_insert_of_mem (hs k hk).1, (hs k hk).2⟩, ha, ?_, hl, hσ⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rw [hex, mul_one]; exact h
        · exact hp t ht
      · have hxR : x ∉ R := fun h => hxT (hR h)
        have hcard : (insert x R).card = R.card + 1 := Finset.card_insert_of_notMem hxR
        have hcx : c x ≠ 0 := right_ne_zero_of_mul h.ne
        refine ⟨insert x R, -σ, fun k => if k ≤ R.card then s k else x,
          Finset.insert_subset_insert _ hR, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hk' : k ≤ R.card
          · simp only [hk', ite_true]
            exact ⟨Finset.mem_insert_of_mem (hs k hk').1, (hs k hk').2⟩
          · simp only [hk', ite_false]
            exact ⟨Finset.mem_insert_self _ _, hcx⟩
        · intro k hk
          rw [hcard] at hk
          by_cases hk' : k < R.card
          · simp only [hk'.le, Nat.succ_le_of_lt hk', ite_true]
            exact ha k hk'
          · obtain rfl : k = R.card := by omega
            simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
            refine ⟨hx _ hlast, ?_⟩
            by_contra hcon
            have h1 := mul_nonneg (mul_self_nonneg σ) (not_lt.mp hcon)
            have h2 := mul_neg_of_pos_of_neg hσ h
            nlinarith
        · intro t ht
          rw [eps_N1, Finset.prod_insert hxR]
          change 0 ≤ -σ * c t * (_ * eps_N1 R t)
          rcases Finset.mem_insert.mp ht with rfl | ht
          · rw [hex]; simp; linarith
          · rw [ite_eq_left (hx t ht)]
            have := hp t ht
            linarith
        · intro r hr
          rw [hcard]
          simp only [Nat.not_succ_le_self, ite_false]
          rcases Finset.mem_insert.mp hr with rfl | hr
          exacts [le_rfl, not_lt.mp (e1 r hr)]
        · rw [hcard]
          simp only [Nat.not_succ_le_self, ite_false]
          linarith
open MeasureTheory Set in
lemma parts_N1 {ι : Type} [Fintype ι] (u w : ι → ℝ) (hu : Function.Injective u) (hw : w ≠ 0)
    (h0 : ∑ i, w i = 0) (A B : ℝ) (hA : ∀ i, A ≤ u i) (hA' : ∃ i, u i = A) (hB : ∀ i, u i ≤ B)
    (R : Finset ℝ) (hR : ∀ r ∈ R, ∃ i, u i = r) (σ : ℝ) (hσ : σ ≠ 0)
    (hp : ∀ i, 0 ≤ σ * psum u w i * eps_N1 R (u i))
    (g g' : ℝ → ℝ) (hg : ∀ t ∈ Icc A B, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc A B))
    (hw0 : ∑ i, w i * g (u i) = 0) (hpos : ∀ t ∈ Icc A B, t ∉ R → 0 < g' t * eps_N1 R t)
    (hz : ∀ t ∈ R, g' t = 0) : False := by
  set S : ℝ → ℝ := fun t => ∑ i ∈ Finset.univ.filter (fun i => u i < t), w i with hS
  have hint : IntegrableOn g' (Ioc A B) :=
    (hg'.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hSg : ∀ t, S t * g' t = ∑ i, w i * (Ioi (u i)).indicator g' t := by
    intro t
    simp only [hS, Finset.sum_filter, Finset.sum_mul, indicator_apply, mem_Ioi]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hI : ∀ i, IntegrableOn (fun t => w i * (Ioi (u i)).indicator g' t) (Ioc A B) :=
    fun i => (hint.indicator measurableSet_Ioi).const_mul _
  have hval : ∫ t in Ioc A B, S t * g' t = 0 := by
    simp_rw [hSg]
    rw [integral_finsetSum _ fun i _ => hI i]
    have : ∀ i, ∫ t in Ioc A B, w i * (Ioi (u i)).indicator g' t = w i * (g B - g (u i)) := by
      intro i
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi,
        sup_eq_right.mpr (hA i), ← intervalIntegral.integral_of_le (hB i),
        intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · intro t ht
        rw [uIcc_of_le (hB i)] at ht
        exact hg t ⟨(hA i).trans ht.1, ht.2⟩
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (hB i)]
        exact hg'.mono (Icc_subset_Icc_left (hA i))
    simp_rw [this, mul_sub, Finset.sum_sub_distrib, hw0, ← Finset.sum_mul, h0]
    simp
  have hprev : ∀ t ∈ Ioc A B, ∃ i, u i < t ∧ S t = psum u w i ∧ ∀ h, u h < t → u h ≤ u i := by
    intro t ht
    obtain ⟨i0, hi0⟩ := hA'
    obtain ⟨i, hi, hm⟩ := (Finset.univ.filter (fun i => u i < t)).exists_max_image u
      ⟨i0, by simp [hi0, ht.1]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hm
    refine ⟨i, hi, ?_, hm⟩
    simp only [hS, psum]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hm h, fun h' => h'.trans_lt hi⟩
  have heps : ∀ t ∈ Ioc A B, t ∉ R → ∀ i, u i < t → (∀ h, u h < t → u h ≤ u i) →
      eps_N1 R t = eps_N1 R (u i) := by
    intro t ht htR i hi hm
    refine Finset.prod_congr rfl fun r hr => ?_
    obtain ⟨h, rfl⟩ := hR r hr
    have hne : t ≠ u h := fun e => htR (e ▸ hr)
    have : t < u h ↔ u i < u h := ⟨fun h' => hi.trans h', fun h' => by
      by_contra hc
      exact absurd (hm h (lt_of_le_of_ne (not_lt.mp hc) hne.symm)) (not_le.mpr h')⟩
    simp only [this]
  have key : ∀ t ∈ Ioc A B, 0 ≤ σ * (S t * g' t) := by
    intro t ht
    by_cases htR : t ∈ R
    · simp [hz t htR]
    obtain ⟨i, hi, hSi, hm⟩ := hprev t ht
    have h1 := hp i
    have h2 := hpos t (Ioc_subset_Icc_self ht) htR
    rw [← heps t ht htR i hi hm] at h1
    have h3 := mul_nonneg h1 h2.le
    have h4 := eps_sq_N1 R t
    rw [hSi]
    calc 0 ≤ _ := h3
      _ = σ * (psum u w i * g' t) * (eps_N1 R t * eps_N1 R t) := by ring
      _ = _ := by rw [h4, mul_one]
  have hInt : IntegrableOn (fun t => σ * (S t * g' t)) (Ioc A B) := by
    simp_rw [hSg]
    exact (integrable_finsetSum _ fun i _ => hI i).const_mul _
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter (fun i => w i ≠ 0)).exists_min_image u
    ⟨j, by simpa using hj⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  have hci : psum u w i = w i := by
    rw [psum]
    refine Finset.sum_eq_single_of_mem i (by simp) fun h hh hne => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    by_contra hc
    exact hne (hu (le_antisymm hh (hmin h hc)))
  have hne : ∃ k, u i < u k := by
    by_contra hc
    push Not at hc
    have : psum u w i = 0 := by
      rw [psum, Finset.filter_true_of_mem fun h _ => hc h, h0]
    exact hi (hci ▸ this)
  obtain ⟨k0, hk0⟩ := hne
  obtain ⟨k, hk, hkm⟩ := (Finset.univ.filter (fun k => u i < u k)).exists_min_image u
    ⟨k0, by simpa using hk0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hkm
  have hsub : Ioo (u i) (u k) \ (R : Set ℝ) ⊆
      Function.support (fun t => σ * (S t * g' t)) ∩ Ioc A B := by
    rintro t ⟨ht, htR⟩
    have htI : t ∈ Ioc A B := ⟨(hA i).trans_lt ht.1, ht.2.le.trans (hB k)⟩
    refine ⟨?_, htI⟩
    have hSt : S t = psum u w i := by
      simp only [hS, psum]
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h' => ?_, fun h' => h'.trans_lt ht.1⟩
      by_contra hc
      exact absurd (hkm h (not_le.mp hc)) (not_le.mpr (h'.trans ht.2))
    have h2 := hpos t (Ioc_subset_Icc_self htI) (by simpa using htR)
    rw [Function.mem_support, hSt, hci]
    exact mul_ne_zero hσ (mul_ne_zero hi (left_ne_zero_of_mul h2.ne'))
  have hposI := (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall key)) hInt).mpr
    (lt_of_lt_of_le (by
      rw [measure_sdiff_null (R.finite_toSet.measure_zero _), Real.volume_Ioo]
      simpa using hk) (measure_mono hsub))
  rw [integral_const_mul, hval, mul_zero] at hposI
  exact lt_irrefl _ hposI
lemma alt_N1 (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) :
    ∀ k ≤ R.card, 0 < (-1 : ℝ) ^ (R.card + k) * (∏ r ∈ R, (X - C r)).coeff k := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert x R hx ih =>
    have ih := ih fun r hr => hR r (Finset.mem_insert_of_mem hr)
    have hx0 := hR x (Finset.mem_insert_self _ _)
    have hdeg : (∏ r ∈ R, (X - C r)).natDegree = R.card := by
      rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C r]; simp
    intro k hk
    rw [Finset.card_insert_of_notMem hx] at hk ⊢
    rw [Finset.prod_insert hx, sub_mul, coeff_sub, coeff_C_mul]
    have h2 : 0 ≤ (-1 : ℝ) ^ (R.card + k) * (∏ r ∈ R, (X - C r)).coeff k := by
      by_cases h : k ≤ R.card
      · exact (ih k h).le
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    cases k with
    | zero =>
      have := mul_pos hx0 (ih 0 (Nat.zero_le _))
      rw [coeff_X_mul_zero]
      calc 0 < _ := this
        _ = _ := by ring
    | succ k =>
      have h1 := ih k (by omega)
      have h3 := mul_nonneg hx0.le h2
      rw [coeff_X_mul]
      calc 0 < _ := add_pos_of_pos_of_nonneg h1 h3
        _ = _ := by ring
lemma poly_N1 (Kn Nn : ℕ) (R : Finset ℝ) (hR : Kn = 0 ∨ ∀ r ∈ R, 0 < r) (hc : R.card < Kn + Nn) :
    ∃ (P : ℝ[X]) (e : ℤ), (Kn = 0 → e = 0) ∧
      (∀ k, P.coeff k ≠ 0 → -(Kn : ℤ) ≤ k + e + 1 ∧ k + e + 1 ≤ Nn ∧ (k : ℤ) + e + 1 ≠ 0) ∧
      ∀ t : ℝ, Kn = 0 ∨ 0 < t → ∃ c : ℝ, 0 < c ∧ P.eval t = c * ∏ r ∈ R, (t - r) := by
  have hdeg : (∏ r ∈ R, (X - C r)).natDegree = R.card := by
    rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C r]; simp
  have hev : ∀ t : ℝ, (∏ r ∈ R, (X - C r)).eval t = ∏ r ∈ R, (t - r) := fun t => by
    simp [eval_prod]
  have hk : ∀ k, (∏ r ∈ R, (X - C r)).coeff k ≠ 0 → k ≤ R.card := fun k h =>
    hdeg ▸ le_natDegree_of_ne_zero h
  rcases Nat.eq_zero_or_pos Kn with h0 | h0
  · subst h0
    exact ⟨_, 0, fun _ => rfl, fun k h => by have := hk k h; omega,
      fun t _ => ⟨1, one_pos, by rw [hev, one_mul]⟩⟩
  have hR' := hR.resolve_left h0.ne'
  rcases Nat.lt_or_ge R.card Kn with h | h
  · exact ⟨_, -Kn - 1, fun h => absurd h h0.ne', fun k h => by have := hk k h; omega,
      fun t _ => ⟨1, one_pos, by rw [hev, one_mul]⟩⟩
  obtain ⟨K, rfl⟩ : ∃ K, Kn = K + 1 := ⟨Kn - 1, by omega⟩
  have a1 := alt_N1 R hR' K (by omega)
  have a2 := alt_N1 R hR' (K + 1) h
  set P := ∏ r ∈ R, (X - C r)
  have hne : P.coeff (K + 1) ≠ 0 := right_ne_zero_of_mul a2.ne'
  have hq : 0 < -(P.coeff K / P.coeff (K + 1)) := by
    have h1 : 0 < -(P.coeff K * P.coeff (K + 1)) := by
      calc 0 < _ := mul_pos a1 a2
        _ = -(((-1 : ℝ) ^ (R.card + K)) ^ 2 * (P.coeff K * P.coeff (K + 1))) := by ring
        _ = _ := by rw [← pow_mul, mul_comm _ 2, pow_mul]; simp
    have h2 : 0 < P.coeff (K + 1) ^ 2 := by positivity
    have h3 := div_pos h1 h2
    calc 0 < _ := h3
      _ = _ := by field_simp
  refine ⟨(X + C (-(P.coeff K / P.coeff (K + 1)))) * P, -((K + 1 : ℕ) : ℤ) - 1,
    fun h => absurd h h0.ne', fun k hk' => ?_, fun t ht => ⟨t + -(P.coeff K / P.coeff (K + 1)), ?_, ?_⟩⟩
  · have h1 : k ≤ R.card + 1 := by
      by_contra hc
      apply hk'
      cases k with
      | zero => omega
      | succ k =>
        rw [add_mul, coeff_add, coeff_C_mul, coeff_X_mul,
          coeff_eq_zero_of_natDegree_lt (p := P) (n := k) (by omega),
          coeff_eq_zero_of_natDegree_lt (p := P) (n := k + 1) (by omega)]
        simp
    have h2 : k ≠ K + 1 := by
      rintro rfl
      apply hk'
      rw [add_mul, coeff_add, coeff_C_mul, coeff_X_mul]
      field_simp
      ring
    omega
  · have := ht.resolve_left h0.ne'
    linarith
  · rw [eval_mul, hev]; simp
lemma anti_N1 {ι : Type} [Fintype ι] (u w : ι → ℝ) (P : ℝ[X]) (e : ℤ)
    (h : ∀ k, P.coeff k ≠ 0 → (k : ℤ) + e + 1 ≠ 0 ∧ ∑ i, w i * u i ^ ((k : ℤ) + e + 1) = 0) :
    ∃ g : ℝ → ℝ, (∀ t, (e = 0 ∨ t ≠ 0) → HasDerivAt g (t ^ e * P.eval t) t) ∧
      ∑ i, w i * g (u i) = 0 := by
  refine ⟨fun t => ∑ k ∈ Finset.range (P.natDegree + 1),
    P.coeff k / ((k : ℤ) + e + 1 : ℤ) * t ^ ((k : ℤ) + e + 1), fun t ht => ?_, ?_⟩
  · rw [eval_eq_sum_range, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : P.coeff k = 0
    · simpa [hk] using hasDerivAt_const t (0 : ℝ)
    have h1 := hasDerivAt_zpow ((k : ℤ) + e + 1) t (by
      rcases ht with rfl | ht
      · right; positivity
      · left; exact ht)
    have h2 := h1.const_mul (P.coeff k / ((k : ℤ) + e + 1 : ℤ))
    convert h2 using 1
    have h3 : (((k : ℤ) + e + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (h k hk).1
    have h4 : t ^ ((k : ℤ) + e + 1 - 1) = t ^ e * t ^ k := by
      rw [add_sub_cancel_right]
      rcases ht with rfl | ht
      · simp
      · rw [zpow_add₀ ht, mul_comm, zpow_natCast]
    rw [h4]
    field_simp
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : P.coeff k = 0
    · simp [hk]
    calc _ = P.coeff k / ((k : ℤ) + e + 1 : ℤ) * ∑ i, w i * u i ^ ((k : ℤ) + e + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [(h k hk).2, mul_zero]
lemma real_N1 {ι : Type} [Fintype ι] (u w : ι → ℝ) (hu : Function.Injective u) (hw : w ≠ 0)
    (Kn Nn : ℕ) (hpos : Kn = 0 ∨ ∀ i, 0 < u i)
    (h : ∀ k : ℤ, -(Kn : ℤ) ≤ k → k ≤ Nn → ∑ i, w i * u i ^ k = 0) :
    ∃ s : Fin (Kn + Nn + 1) → ι, StrictMono (fun k => u (s k)) ∧ (∀ k, psum u w (s k) ≠ 0) ∧
      ∀ k : Fin (Kn + Nn), psum u w (s k.castSucc) * psum u w (s k.succ) < 0 := by
  have h0 : ∑ i, w i = 0 := by simpa using h 0 (by omega) (by omega)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨j, Finset.mem_univ _⟩
  obtain ⟨ia, -, hA⟩ := Finset.univ.exists_min_image u hne
  obtain ⟨ib, -, hB⟩ := Finset.univ.exists_max_image u hne
  set c : ℝ → ℝ := fun t => ∑ i ∈ Finset.univ.filter (fun i => u i ≤ t), w i
  have hc : ∀ i, c (u i) = psum u w i := fun i => rfl
  rcases pattern_N1 c (Finset.univ.image u) with hz | ⟨R, σ, s, hR, hs, ha, hp, hl, hσ⟩
  · exfalso
    obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter (fun i => w i ≠ 0)).exists_min_image u
      ⟨j, by simpa using hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
    have hci : psum u w i = w i := by
      rw [psum]
      refine Finset.sum_eq_single_of_mem i (by simp) fun h hh hne => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      by_contra hc
      exact hne (hu (le_antisymm hh (hmin h hc)))
    exact hi (hci ▸ hz (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hmem : ∀ r ∈ R, ∃ i, u i = r := fun r hr => by simpa using hR hr
  rcases Nat.lt_or_ge R.card (Kn + Nn) with hlt | hge
  · exfalso
    obtain ⟨P, e, he, hco, hev⟩ := poly_N1 Kn Nn R (hpos.imp_right fun hp r hr => by
      obtain ⟨i, rfl⟩ := hmem r hr; exact hp i) hlt
    obtain ⟨g, hg, hg0⟩ := anti_N1 u w P e fun k hk =>
      ⟨(hco k hk).2.2, h _ (hco k hk).1 (hco k hk).2.1⟩
    have hdom : ∀ t ∈ Set.Icc (u ia) (u ib), Kn = 0 ∨ 0 < t := fun t ht =>
      hpos.imp_right fun hp => (hp ia).trans_le ht.1
    have hdom' : ∀ t ∈ Set.Icc (u ia) (u ib), e = 0 ∨ t ≠ 0 := fun t ht =>
      (hdom t ht).imp he ne_of_gt
    have hpow : ∀ t ∈ Set.Icc (u ia) (u ib), 0 < t ^ e := fun t ht => by
      rcases hdom t ht with h | h
      · simp [he h]
      · exact zpow_pos h e
    refine parts_N1 u w hu hw h0 (u ia) (u ib) (fun i => hA i (Finset.mem_univ _)) ⟨ia, rfl⟩
      (fun i => hB i (Finset.mem_univ _)) R hmem σ (left_ne_zero_of_mul hσ.ne')
      (fun i => hp (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))) g
      (fun t => t ^ e * P.eval t) (fun t ht => hg t (hdom' t ht)) ?_ hg0 ?_ ?_
    · intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_zpow₀ t e ((hdom' t ht).symm.imp_right fun h => h.ge)).mul
        P.continuous.continuousAt
    · intro t ht htR
      obtain ⟨c, hc, hPc⟩ := hev t (hdom t ht)
      have := mul_pos (mul_pos (hpow t ht) hc) (eps_pos_N1 R t htR)
      rw [hPc]
      calc 0 < _ := this
        _ = _ := by ring
    · intro t ht
      obtain ⟨i, rfl⟩ := hmem t ht
      obtain ⟨c, hc, hPc⟩ := hev (u i) (hpos.imp_right fun hp => hp i)
      rw [hPc, Finset.prod_eq_zero ht (sub_self _)]
      simp
  · have hex : ∀ k : Fin (Kn + Nn + 1), ∃ i, u i = s k := fun k => by
      simpa using (hs k (by omega)).1
    choose q hq using hex
    refine ⟨q, Fin.strictMono_iff_lt_succ.mpr fun k => ?_, fun k => ?_, fun k => ?_⟩
    · simp only [hq]
      exact (ha k (by omega)).1
    · rw [← hc, hq]; exact (hs k (by omega)).2
    · rw [← hc, ← hc, hq, hq]; exact (ha k (by omega)).2
lemma hyper_N1 {ι : Type} [Fintype ι] (u w : ι → Hyperreal) (hu : Function.Injective u)
    (hw : w ≠ 0) (Kn Nn : ℕ) (hpos : Kn = 0 ∨ ∀ i, 0 < u i)
    (h : ∀ k : ℤ, -(Kn : ℤ) ≤ k → k ≤ Nn → ∑ i, w i * u i ^ k = 0) :
    ∃ s : Fin (Kn + Nn + 1) → ι, StrictMono (fun k => u (s k)) ∧ (∀ k, psum u w (s k) ≠ 0) ∧
      ∀ k : Fin (Kn + Nn), psum u w (s k.castSucc) * psum u w (s k.succ) < 0 := by
  obtain ⟨f, hf⟩ := exists_seq_rep u
  obtain ⟨g, hg⟩ := exists_seq_rep w
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have eu : ∀ i i', ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), (f k i < f k i' ↔ u i < u i') := by
    intro i i'
    by_cases h' : u i < u i'
    · have h2 := h'
      rw [hf i, hf i', seqHom_lt_iff] at h2
      filter_upwards [h2] with k hk using iff_of_true hk h'
    · have h2 := h'
      rw [hf i, hf i', seqHom_lt_iff, ← Ultrafilter.eventually_not] at h2
      filter_upwards [h2] with k hk using iff_of_false hk h'
  have ew : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), g k j ≠ 0 := by
    have h2 : ¬ seqHom (fun k => g k j) = seqHom (fun _ => 0) := by
      rw [← hg j]; exact hj
    rwa [seqHom_eq_iff, ← Ultrafilter.eventually_not] at h2
  have epos : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), Kn = 0 ∨ ∀ i, 0 < f k i := by
    rcases hpos with h' | h'
    · exact Filter.Eventually.of_forall fun _ => Or.inl h'
    · have : ∀ i, ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), 0 < f k i := fun i => by
        have h2 : seqHom (fun _ => 0) < seqHom (fun k => f k i) := by rw [← hf i]; exact h' i
        exact seqHom_lt_iff.mp h2
      filter_upwards [Filter.eventually_all.mpr this] with k hk using Or.inr hk
  have hzp : ∀ i (m : ℤ), u i ^ m = seqHom (fun k => f k i ^ m) := by
    intro i m
    rw [hf i]
    rfl
  have em : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∀ m ∈ Finset.Icc (-(Kn : ℤ)) Nn,
      ∑ i, g k i * f k i ^ m = 0 := by
    refine (Finset.eventually_all _).mpr fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have h2 := h m hm.1 hm.2
    simp_rw [hzp, hg, ← map_mul, ← map_sum] at h2
    have h3 : seqHom (∑ i, (fun k => g k i) * fun k => f k i ^ m) = seqHom (fun _ => 0) := h2
    filter_upwards [seqHom_eq_iff.mp h3] with k hk
    simpa using hk
  have hps : ∀ i, psum u w i = seqHom (fun k => psum (f k) (g k) i) := by
    intro i
    rw [psum, Finset.sum_congr rfl fun h _ => hg h, ← map_sum]
    refine seqHom_eq_iff.mpr ?_
    filter_upwards [Filter.eventually_all.mpr fun h => eu i h] with k hk
    simp only [Finset.sum_apply, psum]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← not_lt, ← not_lt, hk h]
  have hall : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∃ s : Fin (Kn + Nn + 1) → ι,
      StrictMono (fun l => u (s l)) ∧ (∀ l, psum (f k) (g k) (s l) ≠ 0) ∧
      ∀ l : Fin (Kn + Nn), psum (f k) (g k) (s l.castSucc) * psum (f k) (g k) (s l.succ) < 0 := by
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun i' => eu i i',
      ew, epos, em] with k h1 h2 h3 h4
    obtain ⟨s, s1, s2, s3⟩ := real_N1 (f k) (g k) (fun i i' hii => hu (le_antisymm
        (not_lt.mp fun hc => hii.not_gt ((h1 _ _).mpr hc))
        (not_lt.mp fun hc => hii.not_lt ((h1 _ _).mpr hc))))
      (fun h0 => h2 (congrFun h0 j)) Kn Nn h3
      (fun m hm hm' => h4 m (Finset.mem_Icc.mpr ⟨hm, hm'⟩))
    exact ⟨s, fun a b hab => (h1 _ _).mp (s1 hab), s2, s3⟩
  rw [Ultrafilter.eventually_exists_iff] at hall
  obtain ⟨s, hs⟩ := hall
  refine ⟨s, ?_, fun l => ?_, fun l => ?_⟩
  · obtain ⟨k, hk⟩ := hs.exists
    exact hk.1
  · rw [hps]
    have h2 : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ¬ psum (f k) (g k) (s l) = (0 : ℝ) := by
      filter_upwards [hs] with k hk using hk.2.1 l
    rw [Ultrafilter.eventually_not] at h2
    exact fun h3 => h2 (seqHom_eq_iff.mp (h3 : _ = seqHom (fun _ => 0)))
  · rw [hps, hps, ← map_mul]
    refine (seqHom_lt_iff (g := fun _ => 0)).mpr ?_
    filter_upwards [hs] with k hk using hk.2.2 l
theorem sign_test {ι : Type} [Fintype ι] (u : ι → Hyperreal) (hu : Function.Injective u)
    (w : ι → Hyperreal) (hw : w ≠ 0) (a : ℕ) (h : ∀ j ≤ a, ∑ i, w i * u i ^ j = 0) :
    ∃ s : Fin (a + 1) → ι, StrictMono (fun k => u (s k)) ∧ (∀ k, psum u w (s k) ≠ 0) ∧
      ∀ k : Fin a, psum u w (s k.castSucc) * psum u w (s k.succ) < 0 := by
  have := hyper_N1 u w hu hw 0 a (Or.inl rfl) fun k hk hk' => by
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by simpa using hk)
    simpa using h j (by omega)
  rwa [Nat.zero_add] at this
noncomputable def pl_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) :
    Polynomial K := ∏ j ∈ S, (X - C (y j))
lemma pl_erase_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) {S : Finset ι} {a : ι}
    (ha : a ∈ S) : pl_N8 y S = (X - C (y a)) * pl_N8 y (S.erase a) :=
  (Finset.mul_prod_erase S (fun j => X - C (y j)) ha).symm
lemma cf_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) {S : Finset ι} {a : ι}
    (ha : a ∈ S) (k : ℕ) : (pl_N8 y S).coeff k =
      (X * pl_N8 y (S.erase a)).coeff k - y a * (pl_N8 y (S.erase a)).coeff k := by
  rw [pl_erase_N8 y ha, sub_mul, coeff_sub, coeff_C_mul]
lemma cf_zero_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) {S : Finset ι} {a : ι}
    (ha : a ∈ S) : (pl_N8 y S).coeff 0 = - (y a * (pl_N8 y (S.erase a)).coeff 0) := by
  rw [cf_N8 y ha, coeff_X_mul_zero, zero_sub]
lemma cf_succ_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) {S : Finset ι} {a : ι}
    (ha : a ∈ S) (k : ℕ) : (pl_N8 y S).coeff (k + 1) =
      (pl_N8 y (S.erase a)).coeff k - y a * (pl_N8 y (S.erase a)).coeff (k + 1) := by
  rw [cf_N8 y ha, coeff_X_mul]
lemma pl_monic_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) :
    (pl_N8 y S).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (y j)
lemma pl_deg_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) :
    (pl_N8 y S).natDegree = S.card := by
  unfold pl_N8
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (y j)]
  simp
lemma pl_top_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) :
    (pl_N8 y S).coeff S.card = 1 := by
  have := (pl_monic_N8 y S).coeff_natDegree
  rwa [pl_deg_N8] at this
lemma pl_eval_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) (z : K) :
    (pl_N8 y S).eval z = ∏ j ∈ S, (z - y j) := by
  simp [pl_N8, eval_prod]
lemma pl_der_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) :
    derivative (pl_N8 y S) = ∑ a ∈ S, pl_N8 y (S.erase a) := by
  unfold pl_N8
  rw [derivative_prod_finset]
  simp
lemma sum_cf_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) (k : ℕ) :
    ∑ a ∈ S, (pl_N8 y (S.erase a)).coeff k = (pl_N8 y S).coeff (k + 1) * (k + 1) := by
  rw [← coeff_derivative, pl_der_N8, finsetSum_coeff]
lemma newton_N8 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type}
    (y : ι → K) : ∀ (n : ℕ) (S : Finset ι), S.card = n → (∀ j ∈ S, y j ≠ 0) → ∀ k ≤ n,
      0 < (pl_N8 y S).coeff k ^ 2 - (X * pl_N8 y S).coeff k * (pl_N8 y S).coeff (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro S hS _ k hk
    obtain rfl : k = 0 := by omega
    rw [Finset.card_eq_zero] at hS
    subst hS
    simp [pl_N8]
  | succ n ih =>
    intro S hS hy k hk
    obtain ⟨a0, ha0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    cases k with
    | zero =>
      have h0 : (pl_N8 y S).coeff 0 ≠ 0 := by
        rw [coeff_zero_eq_eval_zero, pl_eval_N8]
        exact Finset.prod_ne_zero_iff.mpr fun j hj => by simpa using hy j hj
      rw [coeff_X_mul_zero, zero_mul, sub_zero]
      positivity
    | succ k =>
      rw [coeff_X_mul]
      have hpos : 0 < ∑ a ∈ S, ((pl_N8 y (S.erase a)).coeff k ^ 2 -
          (X * pl_N8 y (S.erase a)).coeff k * (pl_N8 y (S.erase a)).coeff (k + 1)) := by
        refine Finset.sum_pos (fun a ha => ?_) ⟨a0, ha0⟩
        exact ih (S.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
          (fun j hj => hy j (Finset.mem_of_mem_erase hj)) k (by omega)
      have he : ∑ a ∈ S, ((pl_N8 y (S.erase a)).coeff k ^ 2 -
          (X * pl_N8 y (S.erase a)).coeff k * (pl_N8 y (S.erase a)).coeff (k + 1)) =
          (pl_N8 y S).coeff (k + 1) * (k + 1) * (pl_N8 y S).coeff (k + 1) -
            (pl_N8 y S).coeff (k + 1 + 1) * ((k + 1 : ℕ) + 1) * (pl_N8 y S).coeff k := by
        rw [← sum_cf_N8, ← sum_cf_N8, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [cf_succ_N8 y ha k, cf_N8 y ha k]
        ring
      rw [he] at hpos
      push_cast at hpos
      have hk0 : (0 : K) ≤ k := Nat.cast_nonneg k
      rcases lt_or_ge ((pl_N8 y S).coeff k * (pl_N8 y S).coeff (k + 1 + 1)) 0 with h | h
      · have := sq_nonneg ((pl_N8 y S).coeff (k + 1))
        linarith
      · by_contra hc
        push Not at hc
        nlinarith
lemma ext_neg_N8 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type}
    (y : ι → K) (S : Finset ι) (hy : ∀ j ∈ S, y j < 0) :
    ∀ k ≤ S.card, 0 < (pl_N8 y S).coeff k := by
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    simp [pl_N8]
  | insert a S ha ih =>
    intro k hk
    have ih := ih fun j hj => hy j (Finset.mem_insert_of_mem hj)
    have h1 := hy a (Finset.mem_insert_self a S)
    have hm := Finset.mem_insert_self a S
    rw [Finset.card_insert_of_notMem ha] at hk
    cases k with
    | zero =>
      rw [cf_zero_N8 y hm, Finset.erase_insert ha]
      nlinarith [ih 0 (Nat.zero_le _)]
    | succ k =>
      rw [cf_succ_N8 y hm, Finset.erase_insert ha]
      have h2 := ih k (by omega)
      rcases Nat.lt_or_ge S.card (k + 1) with h3 | h3
      · rw [coeff_eq_zero_of_natDegree_lt (p := pl_N8 y S) (n := k + 1)
          (by rw [pl_deg_N8]; exact h3)]
        linarith
      · nlinarith [ih (k + 1) h3]
lemma ext_pos_N8 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type}
    (y : ι → K) (S : Finset ι) (hy : ∀ j ∈ S, 0 < y j) :
    ∀ k ≤ S.card, 0 < (-1) ^ (S.card + k) * (pl_N8 y S).coeff k := by
  intro k hk
  have h := ext_neg_N8 (fun j => - y j) S (fun j hj => neg_neg_of_pos (hy j hj)) k hk
  have e : ∀ (T : Finset ι) (i : ℕ), (pl_N8 (fun j => - y j) T).coeff i =
      (-1) ^ (T.card + i) * (pl_N8 y T).coeff i := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro i
      cases i <;> simp [pl_N8, coeff_one]
    | insert a T ha ih =>
      intro i
      have hm := Finset.mem_insert_self a T
      rw [Finset.card_insert_of_notMem ha]
      cases i with
      | zero =>
        rw [cf_zero_N8 _ hm, cf_zero_N8 _ hm, Finset.erase_insert ha, ih]
        ring
      | succ i =>
        rw [cf_succ_N8 _ hm, cf_succ_N8 _ hm, Finset.erase_insert ha, ih, ih]
        ring
  rwa [e] at h
lemma recip_N8 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι)
    (hy : ∀ j ∈ S, y j ≠ 0) : ∀ i k, i + k = S.card →
      (pl_N8 y S).coeff i = (∏ j ∈ S, (- y j)) * (pl_N8 (fun j => (y j)⁻¹) S).coeff k := by
  induction S using Finset.induction_on with
  | empty =>
    intro i k h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ k = 0 := by simpa using h
    simp [pl_N8]
  | insert a S ha ih =>
    intro i k h
    have ih := ih fun j hj => hy j (Finset.mem_insert_of_mem hj)
    have h1 := hy a (Finset.mem_insert_self a S)
    have hm := Finset.mem_insert_self a S
    have hz : ∀ (w : ι → K) (d : ℕ), S.card < d → (pl_N8 w S).coeff d = 0 := fun w d hd =>
      coeff_eq_zero_of_natDegree_lt (by rw [pl_deg_N8]; exact hd)
    rw [Finset.card_insert_of_notMem ha] at h
    rw [Finset.prod_insert ha]
    cases i with
    | zero =>
      obtain rfl : k = S.card + 1 := by omega
      rw [cf_zero_N8 y hm, cf_succ_N8 _ hm, Finset.erase_insert ha, hz _ _ (Nat.lt_succ_self _),
        ih 0 S.card (by omega)]
      ring
    | succ i =>
      cases k with
      | zero =>
        rw [cf_succ_N8 y hm, cf_zero_N8 _ hm, Finset.erase_insert ha, hz y (i + 1) (by omega),
          ih i 0 (by omega)]
        field_simp
        ring
      | succ k =>
        rw [cf_succ_N8 y hm, cf_succ_N8 _ hm, Finset.erase_insert ha, ih i (k + 1) (by omega),
          ih (i + 1) k (by omega)]
        field_simp
        ring
noncomputable def tr_N61 {K : Type*} [Field K] (s : ℕ) (F : Polynomial K) : Polynomial K :=
  ∑ k ∈ Finset.range s, monomial k (F.coeff k)
lemma tr_coeff_N61 {K : Type*} [Field K] (s : ℕ) (F : Polynomial K) (k : ℕ) :
    (tr_N61 s F).coeff k = if k < s then F.coeff k else 0 := by
  simp only [tr_N61, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp
lemma ten_N61 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) (k : ℕ) :
    derivative (tr_N61 (k + 1) (pl_N8 y S)) * pl_N8 y S -
      tr_N61 (k + 1) (pl_N8 y S) * derivative (pl_N8 y S) =
    X ^ k * ∑ a ∈ S, C (y a * (pl_N8 y (S.erase a)).coeff k) * pl_N8 y (S.erase a) := by
  have h1 : derivative (tr_N61 (k + 1) (pl_N8 y S)) =
      ∑ a ∈ S, tr_N61 k (pl_N8 y (S.erase a)) := by
    ext d
    rw [coeff_derivative, tr_coeff_N61, finsetSum_coeff]
    simp only [tr_coeff_N61]
    by_cases hd : d < k
    · simp only [hd, ite_true, Nat.succ_lt_succ_iff]
      exact (sum_cf_N8 y S d).symm
    · simp [hd]
  have h2 : ∀ a ∈ S, tr_N61 (k + 1) (pl_N8 y S) = (X - C (y a)) * tr_N61 k (pl_N8 y (S.erase a)) -
      C (y a * (pl_N8 y (S.erase a)).coeff k) * X ^ k := by
    intro a ha
    ext d
    rw [coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, tr_coeff_N61,
      tr_coeff_N61]
    cases d with
    | zero =>
      rw [coeff_X_mul_zero, cf_zero_N8 y ha]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [hk, hk.ne]
    | succ d =>
      rw [coeff_X_mul, tr_coeff_N61, cf_succ_N8 y ha]
      rcases lt_trichotomy (d + 1) k with hk | hk | hk
      · simp [hk, hk.ne, show d < k by omega]
      · subst hk
        simp
      · simp [show ¬ d < k by omega, show ¬ d + 1 < k by omega, show d + 1 ≠ k by omega]
  rw [h1, pl_der_N8, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h2 a ha]
  rw [show pl_N8 y S = _ from pl_erase_N8 y ha]
  ring
lemma logder_N61 {K : Type*} [Field K] {ι : Type} (y : ι → K) (S : Finset ι) (z : K)
    (hz : ∀ j ∈ S, z - y j ≠ 0) : (derivative (pl_N8 y S)).eval z =
      (pl_N8 y S).eval z * ∑ j ∈ S, 1 / (z - y j) := by
  rw [pl_der_N8, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [pl_erase_N8 y ha, eval_mul]
  have := hz a ha
  simp only [eval_sub, eval_X, eval_C]
  field_simp
lemma onesign_N61 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type}
    (S : Finset ι) (hS : S.Nonempty) (f : ι → K) (e : K) (h : ∀ a ∈ S, 0 < e * f a) :
    ∑ a ∈ S, f a ≠ 0 := by
  intro h0
  have := Finset.sum_pos h hS
  rw [← Finset.mul_sum, h0, mul_zero] at this
  exact lt_irrefl _ this
lemma same_sign_N71 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type}
    (y : ι → K) (S : Finset ι) (hy : ∀ j ∈ S, y j ≠ 0) (k : ℕ) (hk : k + 2 ≤ S.card)
    (h0 : (pl_N8 y S).coeff (k + 1) = 0) (a b : ι) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    0 < (pl_N8 y (S.erase a)).coeff (k + 1) * (pl_N8 y (S.erase b)).coeff (k + 1) := by
  have hba : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hab' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have h1 := newton_N8 y _ ((S.erase a).erase b) rfl
    (fun j hj => hy j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))) k
    (by rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha]; omega)
  rw [cf_succ_N8 y ha, cf_succ_N8 y hba, cf_N8 y hba] at h0
  rw [cf_succ_N8 y hba, cf_succ_N8 y hab', Finset.erase_right_comm (a := b)]
  convert h1 using 1
  linear_combination (pl_N8 y ((S.erase a).erase b)).coeff (k + 1) * h0
theorem resid_const_den (N D : Polynomial ℝ) (c : ℝ) (hc : c ≠ 0) (a : ℝ) (μ : ℕ) :
    resid N (C c * D) a μ = c⁻¹ * resid N D a μ := by
  simp only [resid, mul_comp, C_comp, Polynomial.coe_mul, Polynomial.coe_C,
    PowerSeries.mul_inv_rev, PowerSeries.C_inv, ← mul_assoc]
  rw [mul_comm, PowerSeries.coeff_C_mul]
variable {V : Type} [Fintype V]
lemma xv_isWalkVec (G : SimpleGraph V) (t : ℝ) (ht : (Fintype.card V : ℝ) < t) :
    IsWalkVec G t (Recon.Checked.L_kelly_weighted_counts.xv t G) := by
  intro v
  have := Recon.Checked.L_kelly_weighted_counts.xv_eq G ht v
  simpa [aE, Recon.Checked.L_kelly_weighted_counts.ad] using this
theorem xs_eq_of_wc (G : SimpleGraph V) (a b : V) (h : ∀ k, wc G k a = wc G k b) :
    xs G a = xs G b := by
  refine seqHom_congr (2 * Fintype.card V) fun k hk => ?_
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hk' : 2 * (Fintype.card V : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hk0 : (0 : ℝ) < k := by linarith
  have hx := xv_isWalkVec G (k : ℝ) (by linarith)
  set x := Recon.Checked.L_kelly_weighted_counts.xv (k : ℝ) G with hxd
  set c : ℝ := (Fintype.card V : ℝ) with hcd
  have hb : ∀ N : ℕ, |(k : ℝ) ^ 2 * x a - (k : ℝ) ^ 2 * x b| ≤ 2 * c * (c * (k : ℝ)⁻¹) ^ N := by
    intro N
    obtain ⟨a0, a1⟩ := walk_expand hx hk'.le hk0 N a
    obtain ⟨b0, b1⟩ := walk_expand hx hk'.le hk0 N b
    simp only [h] at a0 a1
    have e : 2 * c * (c * (k : ℝ)⁻¹) ^ N = 2 * c ^ (N + 1) * (k : ℝ)⁻¹ ^ N := by
      rw [mul_pow]; ring
    rw [e, abs_le]
    constructor <;> linarith
  have hlim : Filter.Tendsto (fun N : ℕ => 2 * c * (c * (k : ℝ)⁻¹) ^ N) Filter.atTop
      (nhds (2 * c * 0)) := by
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_).const_mul _
    rw [← div_eq_mul_inv, div_lt_one hk0]
    linarith
  have h0 : |(k : ℝ) ^ 2 * x a - (k : ℝ) ^ 2 * x b| ≤ 2 * c * 0 :=
    ge_of_tendsto' hlim hb
  rw [mul_zero] at h0
  have h1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
  exact mul_left_cancel₀ (pow_ne_zero 2 hk0.ne') h1
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem pair_xs (hP : Pair G H) : xs G = xs H := by
  funext v
  refine seqHom_congr n fun k hk => ?_
  have h3 : 3 ≤ n := by have := hP.1; omega
  exact congrFun (Recon.Checked.L_kelly_weighted_counts.xv_al h3 G H hP.2.1 (t := (k : ℝ))
    (by exact_mod_cast hk)) v
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (ad wr wr_zero wr_succ walks_al)
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem pair_wc (hP : Pair G H) (k : ℕ) : wc G k = wc H k := by
  funext v
  have hn : 3 ≤ n := by have := hP.1; omega
  have h : ((wc G k v : ℤ) : ℝ) = ((wc H k v : ℤ) : ℝ) := by
    rw [wc_wr, wc_wr, wr, wr, walks_al hn G H hP.2.1]
  exact_mod_cast h
theorem pair_ker_wc (hP : Pair G H) (k : ℕ) : kerM G H (wc G k) := by
  intro i
  have h : wc G (k + 1) i = wc H (k + 1) i := congrFun (pair_wc hP (k + 1)) i
  simp only [wc] at h
  rw [← pair_wc hP k] at h
  simp only [dM, sub_mul, Finset.sum_sub_distrib]
  rw [h, sub_self]
theorem pair_mxp_low (hP : Pair G H) : mxp G H 0 = 0 ∧ mxp G H 1 = 0 := by
  constructor
  · funext i
    have h := pair_ker_wc hP 0 i
    simp only [wc, mul_one] at h
    simp only [mxp, pow_zero, mul_one, Pi.zero_apply]
    exact_mod_cast h
  · funext i
    have h1 := xs_isWalkVec G i
    have h2 := xs_isWalkVec H i
    rw [← pair_xs hP] at h2
    simp only [mxp, pow_one, Pi.zero_apply, dM, Int.cast_sub, aE_intCast, sub_mul,
      Finset.sum_sub_distrib]
    linear_combination h2 - h1
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Classical Polynomial
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric
  (extE extE_a extE_adj)
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma card_degrees (hP : Pair G H) (i : Fin n) (g : ℤ → ℤ) :
    ∑ j ∈ Finset.univ.erase i, g (wc G 1 j - aE ℤ G i j)
      = ∑ j ∈ Finset.univ.erase i, g (wc H 1 j - aE ℤ H i j) := by
  obtain ⟨p, hp, hadj⟩ : ∃ p : Fin n ≃ Fin n, p i = i ∧
      ∀ x y, x ≠ i → y ≠ i → (H.Adj (p x) (p y) ↔ G.Adj x y) :=
    ⟨extE (hP.2.1 i).some, extE_a _, extE_adj _⟩
  have hmem : ∀ j, j ∈ Finset.univ.erase i ↔ p j ∈ Finset.univ.erase i := fun j => by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact not_congr ⟨fun h => by rw [h, hp], fun h => p.injective (by rw [h, hp])⟩
  have hd : ∀ (X : SimpleGraph (Fin n)) (j : Fin n),
      wc X 1 j - aE ℤ X i j = ∑ k ∈ Finset.univ.erase i, aE ℤ X j k := by
    intro X j
    have h1 := Finset.add_sum_erase Finset.univ (fun k => aE ℤ X j k) (Finset.mem_univ i)
    have h2 : aE ℤ X i j = aE ℤ X j i := by simp only [aE, X.adj_comm i j]
    have h3 : wc X 1 j = ∑ k, aE ℤ X j k := by simp [wc]
    rw [h3, h2, ← h1]; ring
  refine Finset.sum_equiv p hmem fun j hj => ?_
  rw [hd, hd]
  congr 1
  refine Finset.sum_equiv p hmem fun k hk => ?_
  unfold aE
  exact if_congr (hadj j k (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hk)).symm rfl rfl
theorem deg_balance (hP : Pair G H) (b : ℕ) : kerM G H (ind fun j => G.degree j = b) := by
  intro i
  have h := card_degrees hP i (fun d => if d < b then 1 else 0)
  rw [← pair_wc hP 1, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dM_self, zero_mul, zero_add, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wc_one]
  unfold dM ind aE
  by_cases h1 : G.Adj i j <;> by_cases h2 : H.Adj i j <;> simp only [h1, h2, ite_true, ite_false] <;>
    split_ifs <;> first | rfl | omega
lemma almost_regular_K5 (hP : Pair G H) (r : Fin n) (u : ℤ) (h : ∀ j, j ≠ r → wc G 1 j = u) :
    False := by
  obtain ⟨p, hp, hadj⟩ : ∃ p : Fin n ≃ Fin n, p r = r ∧
      ∀ x y, x ≠ r → y ≠ r → (H.Adj (p x) (p y) ↔ G.Adj x y) :=
    ⟨extE (hP.2.1 r).some, extE_a _, extE_adj _⟩
  have hpr : ∀ j, j ≠ r → p j ≠ r := fun j hj h' => hj (p.injective (by rw [h', hp]))
  have hmem : ∀ j, j ∈ Finset.univ.erase r ↔ p j ∈ Finset.univ.erase r := fun j => by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact not_congr ⟨fun h => by rw [h, hp], fun h => p.injective (by rw [h, hp])⟩
  have hd : ∀ (Y : SimpleGraph (Fin n)) (j : Fin n),
      wc Y 1 j - aE ℤ Y r j = ∑ k ∈ Finset.univ.erase r, aE ℤ Y j k := by
    intro Y j
    have h1 := Finset.add_sum_erase Finset.univ (fun k => aE ℤ Y j k) (Finset.mem_univ r)
    have h2 : aE ℤ Y r j = aE ℤ Y j r := by simp only [aE, Y.adj_comm r j]
    have h3 : wc Y 1 j = ∑ k, aE ℤ Y j k := by simp [wc]
    rw [h3, h2, ← h1]; ring
  have hr : ∀ j, j ≠ r → (H.Adj r (p j) ↔ G.Adj r j) := by
    intro j hj
    have h1 : wc G 1 j - aE ℤ G r j = wc H 1 (p j) - aE ℤ H r (p j) := by
      rw [hd, hd]
      refine Finset.sum_equiv p hmem fun k hk => ?_
      unfold aE
      exact if_congr (hadj j k hj (Finset.ne_of_mem_erase hk)).symm rfl rfl
    rw [← pair_wc hP 1, h j hj, h _ (hpr j hj)] at h1
    unfold aE at h1
    by_cases h2 : G.Adj r j <;> by_cases h3 : H.Adj r (p j) <;> simp [h2, h3] at h1 ⊢
    omega
  refine hP.2.2 ⟨⟨p, fun {x y} => ?_⟩⟩
  by_cases hx : x = r
  · by_cases hy : y = r
    · rw [hx, hy]; simp
    · rw [hx, hp]; exact hr y hy
  · by_cases hy : y = r
    · rw [hy, hp, H.adj_comm, G.adj_comm]; exact hr x hx
    · exact hadj x y hx hy
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (IsInd)
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem hom_weighted (hP : Pair G H) {W : Type} [Fintype W] (F : SimpleGraph W) (e : W → ℕ)
    (he : ∀ a, 1 ≤ e a) (hlt : ∑ a, e a < n) :
    (∑ φ : W → Fin n,
        if (∀ a b, F.Adj a b → G.Adj (φ a) (φ b)) then ∏ a, xs G (φ a) ^ e a else 0) =
      ∑ φ : W → Fin n,
        if (∀ a b, F.Adj a b → H.Adj (φ a) (φ b)) then ∏ a, xs H (φ a) ^ e a else 0 := by
  have hn : 3 ≤ n := by have := hP.1; omega
  have hGH : Recon.Hypomorphic G H := ⟨Equiv.refl _, hP.2.1⟩
  rw [hom_by_type, hom_by_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  by_cases h1 : ∃ φ₀ : W → Fin n, mtype G φ₀ = τ
  · obtain ⟨φ₀, rfl⟩ := h1
    exact type_al hn hGH e he hlt G φ₀
  by_cases h2 : ∃ φ₀ : W → Fin n, mtype H φ₀ = τ
  · obtain ⟨φ₀, rfl⟩ := h2
    exact type_al hn hGH e he hlt H φ₀
  rw [Finset.filter_false_of_mem fun φ _ h => h1 ⟨φ, h⟩,
    Finset.filter_false_of_mem fun φ _ h => h2 ⟨φ, h⟩, Finset.sum_empty, Finset.sum_empty]
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (ext cons sum_cons)
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem tree_total (hP : Pair G H) {d : ℕ} {u u' : Fin n → Hyperreal} (h : Prof G H d u u')
    (hd : d + 2 ≤ n) : ∑ i, xs G i * u i = ∑ i, xs H i * u' i := by
  have h1 : Submodule.span Hyperreal (Gen G H d) ≤ LinearMap.ker (totL G H) := by
    rw [Submodule.span_le]
    rintro _ ⟨W, _, F, J, w, r, h1, h2, rfl⟩
    refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
    change ∑ i, xs G i * rhom G F J w r i = ∑ i, xs H i * rhom H F J w r i
    rw [rhom_total, rhom_total]
    convert hom_weighted hP (ext F J) (fun a => a.elim (r + 1) w) ?_ ?_
    · rintro (_ | a)
      · exact Nat.succ_le_succ (Nat.zero_le r)
      · exact h1 a
    · rw [Fintype.sum_option]
      simp only [Option.elim]
      omega
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h1 (prof_span h)))
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (IsInd ad ad_symm deg_al xv xv_al xv_pos gp gp_eval
  gp_al indSum out)
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma recip_real (hP : Pair G H) {t : ℝ} (ht : (n : ℝ) < t) (i : Fin n) :
    ∑ j, (ad G i j - ad H i j) * (xv t G j *
      ∏ l ∈ (Finset.univ.erase i).erase j, (xv t G i - xv t G l)) = 0 := by
  have h14 := hP.1
  have hn : 3 ≤ n := by omega
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  set x := xv t G with hx
  have hxi : 0 < x i := xv_pos G ht' i
  have h := congrArg (Polynomial.eval (-(x i)⁻¹)) (gp_al hn G H hP.2.1 ht (n - 3) (Fin 2) ⊤
    (by rw [Fintype.card_fin]; omega))
  rw [← xv_al hn G H hP.2.1 ht, ← hx, gp_edge, gp_edge, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← Finset.sum_sub_distrib, ← sub_mul] at h
  have h1 := cross_sum (fun a b => (ad G a b - ad H a b) * (x a * x b *
    ∏ l ∈ (Finset.univ.erase a).erase b, (1 + x l * -(x i)⁻¹))) i ?_ ?_ ?_ h
  · have h2 : ∀ j, (ad G i j - ad H i j) * (x j *
        ∏ l ∈ (Finset.univ.erase i).erase j, (x i - x l))
        = x i ^ (n - 3) * ((ad G i j - ad H i j) * (x i * x j *
          ∏ l ∈ (Finset.univ.erase i).erase j, (1 + x l * -(x i)⁻¹))) := by
      intro j
      by_cases hij : j = i
      · subst hij; simp [ad]
      have hc : ((Finset.univ.erase i).erase j).card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have h3 : ∏ l ∈ (Finset.univ.erase i).erase j, (x i - x l)
          = x i ^ (n - 2) * ∏ l ∈ (Finset.univ.erase i).erase j, (1 + x l * -(x i)⁻¹) := by
        rw [← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        field_simp
        ring
      rw [h3, show n - 2 = (n - 3) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum, h1, mul_zero]
  · intro a b
    rw [ad_symm G a b, ad_symm H a b, Finset.erase_right_comm, mul_comm (x a) (x b)]
  · simp [ad]
  · intro a b ha hb
    have h4 : ∏ l ∈ (Finset.univ.erase a).erase b, (1 + x l * -(x i)⁻¹) = 0 := by
      refine Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨Ne.symm hb,
        Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ _⟩⟩) ?_
      field_simp
      ring
    change _ * _ = _
    rw [h4, mul_zero, mul_zero]
lemma dM_row (hP : Pair G H) (i : Fin n) : ∑ j, (dM G H i j : Hyperreal) = 0 := by
  have hn : 3 ≤ n := by have := hP.1; omega
  have h := deg_al hn G H hP.2.1 i
  simp only [dM_germ, ← map_sum]
  rw [← map_zero seqHom]
  congr 1
  funext k
  simp [Finset.sum_sub_distrib, h]
lemma recip_cleared (hP : Pair G H) (i : Fin n) :
    ∑ j, (dM G H i j : Hyperreal) * (xs G j *
      ∏ l ∈ (Finset.univ.erase i).erase j, (xs G i - xs G l)) = 0 := by
  simp only [dM_germ, xs, ← map_sub, ← map_prod, ← map_mul, ← map_sum]
  rw [← map_zero seqHom]
  refine seqHom_congr n fun k hk => ?_
  have := recip_real hP (t := (k : ℝ)) (by exact_mod_cast hk) i
  simpa using this
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem prof_pairing (hP : Pair G H) {dU dV : ℕ} {U V : Fin n → Hyperreal}
    (hU : CProf G H dU U) (hV : CProf G H dV V) (hd : dU + dV + 2 < n) :
    ∑ i, ∑ j, xs G i * U i * (dM G H i j : Hyperreal) * (xs G j * V j) = 0 := by
  have hx := pair_xs hP
  have h1 := tree_total hP (Prof.mul hU (Prof.adj hV)) (by omega)
  rw [← hx] at h1
  have h2 : ∀ i j, (dM G H i j : Hyperreal) = aE Hyperreal G i j - aE Hyperreal H i j := by
    intro i j
    simp only [dM, Int.cast_sub, aE_intCast]
  simp only [h2]
  have h3 : ∀ i, ∑ j, xs G i * U i * (aE Hyperreal G i j - aE Hyperreal H i j) * (xs G j * V j)
      = xs G i * (U i * ∑ j, aE Hyperreal G i j * (xs G j * V j))
        - xs G i * (U i * ∑ j, aE Hyperreal H i j * (xs G j * V j)) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h3, Finset.sum_sub_distrib]
  rw [h1, sub_self]
theorem cprof_mulx (hP : Pair G H) {d : ℕ} {W : Fin n → Hyperreal} (h : CProf G H d W) :
    CProf G H (d + 1) (fun i => xs G i * W i) := by
  have h1 := Prof.mulx h
  rwa [← pair_xs hP] at h1
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma cprof_pow_BP (hP : Pair G H) (a : ℕ) : CProf G H a (fun i => xs G i ^ a) := by
  induction a with
  | zero => simpa using cprof_one G H
  | succ a ih => simpa only [pow_succ'] using cprof_mulx hP ih
theorem pow_form (hP : Pair G H) (a b : ℕ) (hab : a + b < n) :
    ∑ i, ∑ j, xs G i ^ a * (dM G H i j : Hyperreal) * xs G j ^ b = 0 := by
  have h0 : ∀ i, ∑ j, (dM G H i j : Hyperreal) * xs G j ^ 0 = 0 := fun i =>
    congrFun (pair_mxp_low hP).1 i
  rcases a with _ | a
  · rw [comm_BP (fun i => xs G i ^ 0) fun j => xs G j ^ b]
    exact Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero]
  rcases b with _ | b
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h0 i, mul_zero]
  have h := prof_pairing hP (cprof_pow_BP hP a) (cprof_pow_BP hP b) (by omega)
  simpa only [pow_succ'] using h
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (IsInd ad ad_symm deg_al xv xv_al xv_pos gp gp_eval
  gp_al indSum out)
lemma pair_sum {K : Type*} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → ι → K) (a b : ι)
    (hab : a ≠ b) (hs : ∀ i j, T i j = T j i)
    (h0 : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → T i j = 0)
    (haa : T a a = 0) (hbb : T b b = 0) (hab0 : T a b = 0) (h : ∑ i, ∑ j, T i j = 0) :
    2 * ∑ j ∈ (Finset.univ.erase a).erase b, (T a j + T b j) = 0 := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have split : ∀ f : ι → K,
      ∑ j, f j = f a + f b + ∑ j ∈ (Finset.univ.erase a).erase b, f j := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, add_assoc]
  have h3 : ∀ i ∈ (Finset.univ.erase a).erase b, ∑ j, T i j = T a i + T b i := by
    intro i hi
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [split (fun j => T i j), hs i a, hs i b, Finset.sum_eq_zero, add_zero]
    intro j hj
    exact h0 i j hia hib (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  rw [split (fun i => ∑ j, T i j), split (fun j => T a j), split (fun j => T b j), haa, hbb, hab0,
    hs b a, hab0, Finset.sum_congr rfl h3, Finset.sum_add_distrib] at h
  rw [Finset.sum_add_distrib]
  linear_combination h
lemma merged_alg {K : Type*} [Field K] [Infinite K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ι → K)
    (x : ι → K) (a b : ι) (hab : a ≠ b) (h2 : (2 : K) ≠ 0)
    (hsym : ∀ i j, m i j = m j i) (hdiag : ∀ i, m i i = 0) (hmab : m a b = 0)
    (hxab : x a = x b) (hxa : x a ≠ 0) (hne : ∀ l, l ≠ a → l ≠ b → x l ≠ x a)
    (hall : ∀ c : K, ∑ i, ∑ j, m i j * (x i * x j *
      ∏ l ∈ (Finset.univ.erase i).erase j, (1 + x l * c)) = 0) :
    ∑ j ∈ (Finset.univ.erase a).erase b, (m a j + m b j) * (x j / (x a - x j)) = 0 := by
  set s := (Finset.univ.erase a).erase b with hs
  set c0 : K := -(x a)⁻¹ with hc0
  set q : ι → K[X] := fun l => 1 + C (x l) * X with hq
  set P : ι → ι → K[X] := fun i j =>
    C (m i j * (x i * x j)) * ∏ l ∈ (Finset.univ.erase i).erase j, q l with hPdef
  have hP0 : ∑ i, ∑ j, P i j = 0 := by
    refine Polynomial.funext fun c => ?_
    simp only [hPdef, hq, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_X,
      eval_zero]
    rw [← hall c]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hD : ∑ i, ∑ j, (derivative (P i j)).eval c0 = 0 := by
    have h := congrArg (fun p => (derivative p).eval c0) hP0
    simpa only [derivative_sum, eval_finsetSum, derivative_zero, eval_zero] using h
  have hqa : (q a).eval c0 = 0 := by
    simp only [hq, hc0, eval_add, eval_one, eval_mul, eval_C, eval_X]
    field_simp
    ring
  have hqb : (q b).eval c0 = 0 := by
    simp only [hq, hc0, ← hxab, eval_add, eval_one, eval_mul, eval_C, eval_X]
    field_simp
    ring
  have hdq : ∀ l, derivative (q l) = C (x l) := by
    intro l
    simp [hq]
  have hlin : ∀ l, l ≠ a → l ≠ b → 1 + x l * c0 = (x a - x l) / x a := by
    intro l _ _
    rw [hc0]
    field_simp
    ring
  have hfin := pair_sum (fun i j => (derivative (P i j)).eval c0) a b hab ?_ ?_ ?_ ?_ ?_ hD
  · have hT : ∀ j ∈ s, (derivative (P a j)).eval c0 + (derivative (P b j)).eval c0
        = x a ^ 3 * (∏ l ∈ s, (1 + x l * c0)) * ((m a j + m b j) * (x j / (x a - x j))) := by
      intro j hj
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hbm : b ∈ (Finset.univ.erase a).erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hjb, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩⟩
      have ham : a ∈ (Finset.univ.erase b).erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hja, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩⟩
      have e1 : ((Finset.univ.erase a).erase j).erase b = s.erase j := by
        rw [hs, Finset.erase_right_comm]
      have e2 : ((Finset.univ.erase b).erase j).erase a = s.erase j := by
        rw [hs, Finset.erase_right_comm (a := j) (b := a), Finset.erase_right_comm (a := b) (b := a)]
      have hPa : P a j = C (m a j * (x a * x j)) * (q b * ∏ l ∈ s.erase j, q l) := by
        simp only [hPdef]
        rw [← e1, Finset.mul_prod_erase _ _ hbm]
      have hPb : P b j = C (m b j * (x b * x j)) * (q a * ∏ l ∈ s.erase j, q l) := by
        simp only [hPdef]
        rw [← e2, Finset.mul_prod_erase _ _ ham]
      have hj0 : x a - x j ≠ 0 := sub_ne_zero.mpr (hne j hja hjb).symm
      have hR : (∏ l ∈ s.erase j, q l).eval c0 * ((x a - x j) / x a)
          = ∏ l ∈ s, (1 + x l * c0) := by
        rw [← hlin j hja hjb, eval_prod, mul_comm, ← Finset.mul_prod_erase s _ hj]
        simp only [hq, eval_add, eval_one, eval_mul, eval_C, eval_X]
      rw [hPa, hPb, ← hR]
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_add, eval_C, hdq,
        hqa, hqb, add_zero]
      rw [← hxab]
      field_simp
    rw [Finset.sum_congr rfl hT, ← Finset.mul_sum] at hfin
    have hPi : ∏ l ∈ s, (1 + x l * c0) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
      have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [hlin l hla hlb]
      exact div_ne_zero (sub_ne_zero.mpr (hne l hla hlb).symm) hxa
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left h2)).resolve_left
      (mul_ne_zero (pow_ne_zero 3 hxa) hPi)
  · intro i j
    simp only [hPdef]
    rw [hsym i j, Finset.erase_right_comm, mul_comm (x i) (x j)]
  · intro i j hia hib hja hjb
    have ham : a ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hja, Finset.mem_erase.mpr ⟨Ne.symm hia, Finset.mem_univ _⟩⟩
    have hbm : b ∈ ((Finset.univ.erase i).erase j).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨Ne.symm hjb,
        Finset.mem_erase.mpr ⟨Ne.symm hib, Finset.mem_univ _⟩⟩⟩
    simp only [hPdef]
    rw [← Finset.mul_prod_erase _ _ ham, ← Finset.mul_prod_erase _ _ hbm]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_add, eval_C, hdq,
      hqa, hqb, add_zero, mul_zero, zero_mul]
  · simp only [hPdef, hdiag, zero_mul, map_zero, eval_zero]
  · simp only [hPdef, hdiag, zero_mul, map_zero, eval_zero]
  · simp only [hPdef, hmab, zero_mul, map_zero, eval_zero]
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
def OnePair (G : SimpleGraph (Fin n)) (a b : Fin n) : Prop :=
  a ≠ b ∧ (∀ k, wc G k a = wc G k b) ∧
    ∀ i j, (∀ k, wc G k i = wc G k j) → i = j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)
def Pair1 (G H : SimpleGraph (Fin n)) (a b : Fin n) : Prop := Pair G H ∧ OnePair G a b
lemma xs_pair {a b : Fin n} (h : OnePair G a b) : xs G a = xs G b := xs_eq_of_wc G a b h.2.1
lemma xs_ne {a b : Fin n} (h : OnePair G a b) {i j : Fin n} (hij : i ≠ j)
    (h1 : ¬ (i = a ∧ j = b)) (h2 : ¬ (i = b ∧ j = a)) : xs G i ≠ xs G j := by
  intro he
  rcases h.2.2 i j (wc_eq_of_xs G i j he) with h3 | h3 | h3
  · exact hij h3
  · exact h1 h3
  · exact h2 h3
theorem edge_hyper (hP : Pair G H) (c : Hyperreal) :
    ∑ i, ∑ j, (dM G H i j : Hyperreal) * (xs G i * xs G j *
      ∏ l ∈ (Finset.univ.erase i).erase j, (1 + xs G l * c)) = 0 := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective c
  have h14 := hP.1
  have hn : 3 ≤ n := by omega
  have hq : ∀ l, (1 : Hyperreal) + xs G l * Hyperreal.ofSeq f
      = seqHom (fun k => 1 + xv (k : ℝ) G l * f k) := fun l => rfl
  simp only [hq]
  simp only [dM_germ, xs, ← map_prod, ← map_mul, ← map_sum]
  rw [← map_zero seqHom]
  refine seqHom_congr n fun k hk => ?_
  have ht : (n : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := congrArg (Polynomial.eval (f k)) (gp_al hn G H hP.2.1 ht (n - 3) (Fin 2) ⊤
    (by rw [Fintype.card_fin]; omega))
  rw [← xv_al hn G H hP.2.1 ht, gp_edge, gp_edge, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← Finset.sum_sub_distrib, ← sub_mul] at h
  simpa using h
theorem recip_off {a b : Fin n} (hP : Pair1 G H a b) (i : Fin n) (hia : i ≠ a) (hib : i ≠ b) :
    ∑ j, (dM G H i j : Hyperreal) / (xs G i - xs G j) = 0 := by
  have hne : ∀ j, j ≠ i → xs G i - xs G j ≠ 0 := fun j hj =>
    sub_ne_zero.mpr (xs_ne hP.2 (Ne.symm hj) (fun h => hia h.1) (fun h => hib h.1))
  have hD : ∏ l ∈ Finset.univ.erase i, (xs G i - xs G l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => hne l (Finset.ne_of_mem_erase hl)
  have h1 : ∀ j, (dM G H i j : Hyperreal) * (xs G j *
      ∏ l ∈ (Finset.univ.erase i).erase j, (xs G i - xs G l))
      = (∏ l ∈ Finset.univ.erase i, (xs G i - xs G l)) *
        (xs G i * ((dM G H i j : Hyperreal) / (xs G i - xs G j)) - (dM G H i j : Hyperreal)) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [dM_self]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
    have := hne j hj
    field_simp
    ring
  have h2 := recip_cleared hP.1 i
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_sub_distrib, dM_row hP.1,
    sub_zero, ← Finset.mul_sum] at h2
  exact ((mul_eq_zero.mp h2).resolve_left hD |> mul_eq_zero.mp).resolve_left (xs_pos G i).ne'
theorem pair_entry {a b : Fin n} (hP : Pair1 G H a b) : dM G H a b = 0 := by
  have hab := hP.2.1
  have hx := xs_pair hP.2
  have h := recip_cleared hP.1 a
  rw [Finset.sum_eq_single b] at h
  · have hPi : ∏ l ∈ (Finset.univ.erase a).erase b, (xs G a - xs G l) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
      have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      exact sub_ne_zero.mpr (xs_ne hP.2 (Ne.symm hla) (fun h => hlb h.2) (fun h => hab h.1))
    have h3 := (mul_eq_zero.mp h).resolve_right (mul_ne_zero (xs_pos G b).ne' hPi)
    exact_mod_cast h3
  · intro j _ hjb
    by_cases hja : j = a
    · subst hja; simp [dM_self]
    · have hbm : b ∈ (Finset.univ.erase a).erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hjb, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩⟩
      rw [Finset.prod_eq_zero hbm (sub_eq_zero.mpr hx), mul_zero, mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'
theorem recip_merged {a b : Fin n} (hP : Pair1 G H a b) :
    ∑ j ∈ (Finset.univ.erase a).erase b,
      ((dM G H a j : Hyperreal) + (dM G H b j : Hyperreal)) / (xs G a - xs G j) = 0 := by
  have hab := hP.2.1
  have hx := xs_pair hP.2
  have hmab : (dM G H a b : Hyperreal) = 0 := by rw [pair_entry hP]; simp
  have hne : ∀ l, l ≠ a → l ≠ b → xs G l ≠ xs G a := fun l hla hlb =>
    xs_ne hP.2 hla (fun h => hab h.2) (fun h => hlb h.1)
  have hinf : Infinite Hyperreal :=
    Infinite.of_injective (fun k : ℕ => (k : Hyperreal)) Nat.cast_injective
  have hsym : ∀ i j, (dM G H i j : Hyperreal) = (dM G H j i : Hyperreal) := fun i j => by
    rw [dM_symm]
  have hdiag : ∀ i, (dM G H i i : Hyperreal) = 0 := fun i => by rw [dM_self]; exact Int.cast_zero
  have h := merged_alg (fun i j => (dM G H i j : Hyperreal)) (xs G) a b hab two_ne_zero
    hsym hdiag hmab hx (xs_pos G a).ne' hne (edge_hyper hP.1)
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hrow : ∀ i, (dM G H i a : Hyperreal) + ((dM G H i b : Hyperreal)
      + ∑ j ∈ (Finset.univ.erase a).erase b, (dM G H i j : Hyperreal)) = 0 := by
    intro i
    rw [Finset.add_sum_erase (Finset.univ.erase a) (fun j => (dM G H i j : Hyperreal)) hb,
      Finset.add_sum_erase Finset.univ (fun j => (dM G H i j : Hyperreal)) (Finset.mem_univ a)]
    exact dM_row hP.1 i
  have hra : ∑ j ∈ (Finset.univ.erase a).erase b, (dM G H a j : Hyperreal) = 0 := by
    have := hrow a
    rw [hdiag a, hmab, zero_add, zero_add] at this
    exact this
  have hrb : ∑ j ∈ (Finset.univ.erase a).erase b, (dM G H b j : Hyperreal) = 0 := by
    have := hrow b
    rw [hdiag b, hsym b a, hmab, zero_add, zero_add] at this
    exact this
  have h4 : ∀ j ∈ (Finset.univ.erase a).erase b,
      ((dM G H a j : Hyperreal) + (dM G H b j : Hyperreal)) * (xs G j / (xs G a - xs G j))
      = xs G a * (((dM G H a j : Hyperreal) + (dM G H b j : Hyperreal)) / (xs G a - xs G j))
        - ((dM G H a j : Hyperreal) + (dM G H b j : Hyperreal)) := by
    intro j hj
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have h5 : xs G a - xs G j ≠ 0 := sub_ne_zero.mpr (hne j hja hjb).symm
    field_simp
    ring
  have h6 : xs G a * ∑ j ∈ (Finset.univ.erase a).erase b,
      ((dM G H a j : Hyperreal) + (dM G H b j : Hyperreal)) / (xs G a - xs G j) = 0 := by
    have h7 := h
    rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, hra, hrb, add_zero,
      sub_zero, ← Finset.mul_sum] at h7
    exact h7
  exact (mul_eq_zero.mp h6).resolve_left (xs_pos G a).ne'
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
namespace Anti92
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Finset
variable {F : Type*} [Field F] {V : Type*} [Fintype V] [DecidableEq V]
def mv (A : V → V → F) (v : V → F) : V → F := fun i => ∑ j, A i j * v j
def dt (u v : V → F) : F := ∑ i, u i * v i
def dl (a a' : V) : V → F := fun i => (if i = a then 1 else 0) - (if i = a' then 1 else 0)
def path3 (A : V → V → F) (x : V → F) (e f : ℕ) : F :=
  dt (fun i => x i ^ e) (mv A (fun j => x j * mv A (fun k => x k ^ f) j))
lemma dt_dl (a a' : V) (v : V → F) : dt (dl a a') v = v a - v a' := by
  simp [dt, dl, sub_mul, Finset.sum_sub_distrib]
lemma dt_comm (u v : V → F) : dt u v = dt v u := by
  simp [dt, mul_comm]
lemma dt_mv_symm (A : V → V → F) (hA : ∀ i j, A i j = A j i) (u v : V → F) :
    dt u (mv A v) = dt (mv A u) v := by
  simp only [dt, mv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA i j]; ring
lemma mv_pert (A A' : V → V → F) (s : V → F) (a a' : V)
    (hM : ∀ i j, A i j - A' i j = dl a a' i * s j + s i * dl a a' j) (v : V → F) (i : V) :
    mv A' v i = mv A v i - dl a a' i * dt s v - s i * dt (dl a a') v := by
  simp only [mv, dt, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (-(v j)) * hM i j
lemma dt_three (u p q r : V → F) (c d : F) :
    dt u (fun i => p i - q i * c - r i * d) = dt u p - c * dt u q - d * dt u r := by
  simp only [dt, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma path3_pert (A A' : V → V → F) (x s : V → F) (a a' : V) (haa : a ≠ a')
    (hA : ∀ i j, A i j = A j i) (hx : x a = x a')
    (hM : ∀ i j, A i j - A' i j = dl a a' i * s j + s i * dl a a' j) (e f : ℕ) :
    path3 A' x e f = path3 A x e f
      - x a * (dt s (fun k => x k ^ f)
                * (mv A (fun k => x k ^ e) a - mv A (fun k => x k ^ e) a')
             + dt s (fun k => x k ^ e)
                * (mv A (fun k => x k ^ f) a - mv A (fun k => x k ^ f) a')
             - 2 * dt s (fun k => x k ^ e) * dt s (fun k => x k ^ f)) := by
  have hδ : ∀ g : ℕ, dt (dl a a') (fun k => x k ^ g) = 0 := by
    intro g; rw [dt_dl, hx, sub_self]
  have hda : dl (F := F) a a' a = 1 := by simp [dl, haa]
  have hda' : dl (F := F) a a' a' = -1 := by simp [dl, haa.symm]
  have hin : (fun j => x j * mv A' (fun k => x k ^ f) j)
      = fun j => x j * mv A (fun k => x k ^ f) j
          - (x j * dl a a' j) * dt s (fun k => x k ^ f) - 0 * 0 := by
    funext j
    rw [mv_pert A A' s a a' hM, hδ f]; ring
  set σe := dt s (fun k => x k ^ e) with hσe
  set σf := dt s (fun k => x k ^ f) with hσf
  set αe := mv A (fun k => x k ^ e) with hαe
  set αf := mv A (fun k => x k ^ f) with hαf
  set w : V → F := fun j => x j * αf j - (x j * dl a a' j) * σf - 0 * 0 with hw
  have hout : mv A' w = fun i => mv A w i - dl a a' i * dt s w - s i * dt (dl a a') w := by
    funext i; exact mv_pert A A' s a a' hM w i
  have hδw : dt (dl a a') w = x a * (αf a - αf a' - 2 * σf) := by
    rw [dt_dl, hw]; simp only [hda, hda']; rw [← hx]; ring
  have hAw : dt (fun i => x i ^ e) (mv A w)
      = path3 A x e f - σf * (x a * (αe a - αe a')) := by
    rw [dt_mv_symm A hA, ← hαe, hw,
      dt_three αe (fun j => x j * αf j) (fun j => x j * dl a a' j) (fun _ => 0) σf 0]
    have h1 : dt αe (fun j => x j * αf j) = path3 A x e f := by
      rw [path3, dt_mv_symm A hA]
    have h2 : dt αe (fun j => x j * dl a a' j) = x a * (αe a - αe a') := by
      have : dt αe (fun j => x j * dl a a' j) = dt (dl a a') (fun j => x j * αe j) := by
        simp only [dt]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, dt_dl, ← hx]; ring
    rw [h1, h2]; ring
  rw [path3, hin, hout,
    dt_three (fun i => x i ^ e) (mv A w) (dl a a') s (dt s w) (dt (dl a a') w),
    hAw, dt_comm (fun i => x i ^ e) (dl a a'), hδ e, dt_comm (fun i => x i ^ e) s, ← hσe, hδw]
  ring
lemma vand (S : Finset V) (x c : V → F) (hinj : Set.InjOn x (S : Set V))
    (h : ∀ e, e < S.card → ∑ k ∈ S, c k * x k ^ e = 0) : ∀ k ∈ S, c k = 0 := by
  intro k0 hk0
  set q : Polynomial F := ∏ k ∈ S.erase k0, (Polynomial.X - Polynomial.C (x k)) with hq
  have hdeg : q.natDegree < S.card := by
    rw [hq, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hk0]
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨k0, hk0⟩) one_pos
  have hsum : ∑ k ∈ S, c k * q.eval (x k) = 0 := by
    have hk : ∀ k ∈ S, c k * q.eval (x k)
        = ∑ e ∈ Finset.range S.card, q.coeff e * (c k * x k ^ e) := by
      intro k _
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [Finset.sum_congr rfl hk, Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [← Finset.mul_sum, h e (Finset.mem_range.mp he), mul_zero]
  have hz : ∀ k ∈ S, k ≠ k0 → c k * q.eval (x k) = 0 := by
    intro k hk hne
    have : q.eval (x k) = 0 := by
      rw [hq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hk⟩) (by simp)
    rw [this, mul_zero]
  rw [Finset.sum_eq_single_of_mem k0 hk0 hz] at hsum
  have hne : q.eval (x k0) ≠ 0 := by
    rw [hq, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro h0
    have := hinj hk0 (Finset.mem_of_mem_erase hk) (sub_eq_zero.mp h0)
    exact (Finset.ne_of_mem_erase hk) this.symm
  exact (mul_eq_zero.mp hsum).resolve_right hne
theorem one_pair_anti [DecidableEq F]
    (h2 : (2 : F) ≠ 0)
    (A A' : V → V → F) (x s : V → F) (a a' : V) (haa : a ≠ a')
    (hA : ∀ i j, A i j = A j i) (hAd : ∀ i, A i i = 0)
    (hx : x a = x a') (hxa : x a ≠ 0)
    (hinj : ∀ k l, k ≠ a → k ≠ a' → l ≠ a → l ≠ a' → x k = x l → k = l)
    (hsa : s a = 0) (hsa' : s a' = 0)
    (hM : ∀ i j, A i j - A' i j = dl a a' i * s j + s i * dl a a' j)
    (hs0 : ∑ k, s k = 0)
    (hdeg : ∑ k, A a k = ∑ k, A a' k)
    (N : ℕ)
    (hpath : ∀ e f, 1 ≤ e → 1 ≤ f → e + f ≤ N → path3 A x e f = path3 A' x e f)
    (p : ℕ) (hp1 : 1 ≤ p) (h2p : 2 * p ≤ N) (hσp : dt s (fun k => x k ^ p) ≠ 0)
    (hcard : (Finset.univ.filter
        (fun k => k ≠ a ∧ k ≠ a' ∧ A a k - A a' k - s k ≠ 0)).card + p ≤ N + 1) :
    ∀ i j, A' i j = A (Equiv.swap a a' i) (Equiv.swap a a' j) := by
  set σ : ℕ → F := fun e => dt s (fun k => x k ^ e) with hσ
  set g : ℕ → F := fun e => mv A (fun k => x k ^ e) a - mv A (fun k => x k ^ e) a' with hg
  have key : ∀ e f, 1 ≤ e → 1 ≤ f → e + f ≤ N →
      σ f * g e + σ e * g f - 2 * σ e * σ f = 0 := by
    intro e f he hf hef
    have h1 := path3_pert A A' x s a a' haa hA hx hM e f
    rw [← hpath e f he hf hef] at h1
    have h3 : x a * (σ f * g e + σ e * g f - 2 * σ e * σ f) = 0 := by
      simp only [hσ, hg]; linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_left hxa
  have hgp : g p = σ p := by
    have h := key p p hp1 hp1 (by omega)
    have h' : (2 * σ p) * (g p - σ p) = 0 := by linear_combination h
    have := (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hσp)
    exact sub_eq_zero.mp this
  have hge : ∀ e, 1 ≤ e → e + p ≤ N → g e = σ e := by
    intro e he hep
    have h := key e p he hp1 hep
    have h' : σ p * (g e - σ e) = 0 := by rw [hgp] at h; linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hσp)
  set c : V → F := fun k => A a k - A a' k - s k with hc
  have hmom : ∀ e, e + p ≤ N → ∑ k, c k * x k ^ e = 0 := by
    intro e hep
    have hsplit : ∑ k, c k * x k ^ e = g e - σ e := by
      simp only [hc, hg, hσ, mv, dt]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp only [pow_zero, mul_one, hc]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hdeg, hs0]; ring
    · rw [hsplit, hge e he hep, sub_self]
  set S : Finset V := Finset.univ.filter (fun k => k ≠ a ∧ k ≠ a' ∧ c k ≠ 0) with hS
  have hSmom : ∀ e, e < S.card → ∑ k ∈ S, c k * x k ^ e = 0 := by
    intro e he
    have hep : e + p ≤ N := by omega
    have hpt : ∀ k, (if k ≠ a ∧ k ≠ a' ∧ c k ≠ 0 then c k * x k ^ e else 0)
        = c k * x k ^ e - (if k = a then c a * x a ^ e else 0)
            - (if k = a' then c a' * x a' ^ e else 0) := by
      intro k
      by_cases hka : k = a
      · subst hka; simp [haa]
      · by_cases hka' : k = a'
        · subst hka'; simp [hka]
        · by_cases hck : c k = 0
          · simp [hka, hka', hck]
          · simp [hka, hka', hck]
    rw [hS, Finset.sum_filter, Finset.sum_congr rfl fun k _ => hpt k,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, hmom e hep]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [hc, hsa, hsa', hAd, hA a' a, ← hx]; ring
  have hSinj : Set.InjOn x (S : Set V) := by
    intro k hk l hl hkl
    simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk hl
    exact hinj k l hk.1 hk.2.1 hl.1 hl.2.1 hkl
  have hczero : ∀ k, k ≠ a → k ≠ a' → c k = 0 := by
    intro k hka hka'
    by_contra hck
    have hkS : k ∈ S := by simp [hS, hka, hka', hck]
    exact hck (vand S x c hSinj hSmom k hkS)
  have hda : dl (F := F) a a' a = 1 := by simp [dl, haa]
  have hda' : dl (F := F) a a' a' = -1 := by simp [dl, haa.symm]
  have hdk : ∀ k, k ≠ a → k ≠ a' → dl (F := F) a a' k = 0 := by
    intro k hka hka'; simp [dl, hka, hka']
  intro i j
  have hMij := hM i j
  rcases eq_or_ne i a with rfl | hia
  · rcases eq_or_ne j i with rfl | hja
    · rw [Equiv.swap_apply_left, hAd]
      rw [hda, hsa, hAd] at hMij; linear_combination -hMij
    · rcases eq_or_ne j a' with rfl | hja'
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hA j i]
        rw [hda, hda', hsa, hsa'] at hMij; linear_combination -hMij
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hja hja']
        have hcj := hczero j hja hja'
        rw [hda, hsa, hdk j hja hja'] at hMij
        simp only [hc] at hcj
        linear_combination -hMij + hcj
  · rcases eq_or_ne i a' with rfl | hia'
    · rcases eq_or_ne j a with rfl | hja
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hA j i]
        rw [hda, hda', hsa, hsa'] at hMij; linear_combination -hMij
      · rcases eq_or_ne j i with rfl | hja'
        · rw [Equiv.swap_apply_right, hAd]
          rw [hda', hsa', hAd] at hMij; linear_combination -hMij
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hja hja']
          have hcj := hczero j hja hja'
          rw [hda', hsa', hdk j hja hja'] at hMij
          simp only [hc] at hcj
          linear_combination -hMij - hcj
    · rw [Equiv.swap_apply_of_ne_of_ne hia hia']
      have hci := hczero i hia hia'
      simp only [hc] at hci
      rcases eq_or_ne j a with rfl | hja
      · rw [Equiv.swap_apply_left]
        rw [hda, hsa, hdk i hia hia'] at hMij
        linear_combination -hMij + hci + hA i j - hA i a'
      · rcases eq_or_ne j a' with rfl | hja'
        · rw [Equiv.swap_apply_right]
          rw [hda', hsa', hdk i hia hia'] at hMij
          linear_combination -hMij - hci + hA i j - hA i a
        · rw [Equiv.swap_apply_of_ne_of_ne hja hja']
          rw [hdk i hia hia', hdk j hja hja'] at hMij
          linear_combination -hMij
variable [CharZero F]
lemma esymm_eq_of_psum (l : ℕ) (f g : Fin l → F)
    (h : ∀ e, 1 ≤ e → e ≤ l → ∑ i, f i ^ e = ∑ i, g i ^ e) :
    ∀ k, k ≤ l → MvPolynomial.aeval f (MvPolynomial.esymm (Fin l) F k) = MvPolynomial.aeval g (MvPolynomial.esymm (Fin l) F k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have hN := MvPolynomial.mul_esymm_eq_sum (Fin l) F k
      have hf := congrArg (MvPolynomial.aeval f) hN
      have hg := congrArg (MvPolynomial.aeval g) hN
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum, MvPolynomial.aeval_X]
        at hf hg
      have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      apply mul_left_cancel₀ hk0
      rw [hf, hg]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have h2 := (Finset.mem_filter.mp ha).2
      have h1 : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      rw [ih a.1 h2 (by omega), h a.2 (by omega) (by omega)]
lemma multiset_eq_of_psum (l : ℕ) (f g : Fin l → F)
    (h : ∀ e, 1 ≤ e → e ≤ l → ∑ i, f i ^ e = ∑ i, g i ^ e) :
    (Finset.univ.val.map f) = (Finset.univ.val.map g) := by
  have hE := esymm_eq_of_psum l f g h
  have hpoly : ((Finset.univ.val.map f).map fun t => Polynomial.X - Polynomial.C t).prod
      = ((Finset.univ.val.map g).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin l) F,
      ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin l) F,
      hE j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have := congrArg Polynomial.roots hpoly
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
lemma exists_moment_ne (x : V → F) (T1 T2 : Finset V)
    (hd : Disjoint T1 T2) (hc : T1.card = T2.card) (hpos : 0 < T1.card)
    (hinj : Set.InjOn x (↑(T1 ∪ T2) : Set V)) :
    ∃ p, 1 ≤ p ∧ p ≤ T1.card ∧ ∑ k ∈ T1, x k ^ p ≠ ∑ k ∈ T2, x k ^ p := by
  by_contra hcon
  push Not at hcon
  set l := T1.card with hl
  let e1 : T1 ≃ Fin l := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let e2 : T2 ≃ Fin l := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hc.symm)
  let f : Fin l → F := fun i => x (e1.symm i)
  let g : Fin l → F := fun i => x (e2.symm i)
  have hf : ∀ e, ∑ i, f i ^ e = ∑ k ∈ T1, x k ^ e := by
    intro e
    rw [← Finset.sum_coe_sort T1 (fun k => x k ^ e)]
    exact Equiv.sum_comp e1.symm (fun k : T1 => x k ^ e)
  have hg : ∀ e, ∑ i, g i ^ e = ∑ k ∈ T2, x k ^ e := by
    intro e
    rw [← Finset.sum_coe_sort T2 (fun k => x k ^ e)]
    exact Equiv.sum_comp e2.symm (fun k : T2 => x k ^ e)
  have hm := multiset_eq_of_psum l f g (fun e he1 hel => by rw [hf, hg]; exact hcon e he1 hel)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  have hmem : f (e1 ⟨k, hk⟩) ∈ Finset.univ.val.map f :=
    Multiset.mem_map_of_mem f (Finset.mem_univ_val _)
  rw [hm] at hmem
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  have hx : x (e2.symm j : V) = x k := by simpa [f, g] using hj
  have hkk := hinj (by simp) (by simp [hk]) hx
  exact Finset.disjoint_left.mp hd hk (hkk ▸ (e2.symm j).2)
def adF (F : Type*) [Field F] (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : F :=
  if G.Adj i j then 1 else 0
lemma adF_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    adF F G i j = adF F G j i := by
  unfold adF; simp only [G.adj_comm i j]
lemma adF_self (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : adF F G i i = 0 := by
  unfold adF; simp
lemma adF_01 (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    adF F G i j = 0 ∨ adF F G i j = 1 := by
  unfold adF; by_cases h1 : G.Adj i j <;> simp [h1]
lemma adF_eq_iff (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (i j i' j' : V) : adF F G i j = adF F K i' j' ↔ (G.Adj i j ↔ K.Adj i' j') := by
  unfold adF
  by_cases h1 : G.Adj i j <;> by_cases h2 : K.Adj i' j' <;> simp [h1, h2]
lemma fold_c (u u' w w' : F) (hu : u = 0 ∨ u = 1) (hu' : u' = 0 ∨ u' = 1)
    (hw : w = 0 ∨ w = 1) (hw' : w' = 0 ∨ w' = 1) (h : u + w = u' + w') (hne : u - u' ≠ 0) :
    u - w - (u - u') = 0 := by
  rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases hw' with rfl | rfl <;>
    first
      | (exfalso; norm_num at hne; done)
      | (exfalso; norm_num at h; done)
      | norm_num
theorem one_pair_anti_graph [DecidableEq F]
    (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (x : V → F) (a a' : V) (haa : a ≠ a')
    (hx : x a = x a') (hxa : x a ≠ 0)
    (hinj : ∀ k l, k ≠ a → k ≠ a' → l ≠ a → l ≠ a' → x k = x l → k = l)
    (hrest : ∀ k l, k ≠ a → k ≠ a' → l ≠ a → l ≠ a' → (G.Adj k l ↔ K.Adj k l))
    (hpair : G.Adj a a' ↔ K.Adj a a')
    (hfold : ∀ k, k ≠ a → k ≠ a' →
      adF F G a k + adF F G a' k = adF F K a k + adF F K a' k)
    (hdegK : ∑ k, adF F G a k = ∑ k, adF F K a k)
    (hdeg : ∑ k, adF F G a k = ∑ k, adF F G a' k)
    (hpath : ∀ e f, 1 ≤ e → 1 ≤ f → e + f + 2 ≤ Fintype.card V →
      path3 (adF F G) x e f = path3 (adF F K) x e f) :
    (∀ i j, K.Adj i j ↔ G.Adj i j) ∨
      (∀ i j, K.Adj i j ↔ G.Adj (Equiv.swap a a' i) (Equiv.swap a a' j)) := by
  have hAs : ∀ i j, adF F G i j = adF F G j i := adF_symm G
  have hA's : ∀ i j, adF F K i j = adF F K j i := adF_symm K
  have hpairF : adF F G a a' = adF F K a a' := (adF_eq_iff G K a a' a a').mpr hpair
  set s : V → F := fun k => adF F G a k - adF F K a k with hs
  have hsa : s a = 0 := by simp only [hs, adF_self, sub_self]
  have hsa' : s a' = 0 := by simp only [hs]; rw [hpairF, sub_self]
  have hda : dl (F := F) a a' a = 1 := by simp [dl, haa]
  have hda' : dl (F := F) a a' a' = -1 := by simp [dl, haa.symm]
  have hdk : ∀ k, k ≠ a → k ≠ a' → dl (F := F) a a' k = 0 := by
    intro k hka hka'; simp [dl, hka, hka']
  have hfold' : ∀ k, k ≠ a → k ≠ a' → adF F G a' k - adF F K a' k = - s k := by
    intro k hka hka'; have := hfold k hka hka'; simp only [hs]; linear_combination this
  have hsk : ∀ k, s k = adF F G a k - adF F K a k := fun k => rfl
  have hM : ∀ i j, adF F G i j - adF F K i j = dl a a' i * s j + s i * dl a a' j := by
    intro i j
    by_cases hia : i = a
    · rw [hia, hda, hsa, hsk j]; ring
    · by_cases hia' : i = a'
      · rw [hia', hda', hsa']
        by_cases hja : j = a
        · rw [hja, hsa, hAs a' a, hA's a' a, hpairF]; ring
        · by_cases hja' : j = a'
          · rw [hja', hsa', adF_self, adF_self]; ring
          · rw [hfold' j hja hja']; ring
      · rw [hdk i hia hia']
        by_cases hja : j = a
        · rw [hja, hda, hsk i, hAs i a, hA's i a]; ring
        · by_cases hja' : j = a'
          · rw [hja', hda', hAs i a', hA's i a', hfold' i hia hia']; ring
          · rw [hdk j hja hja', (adF_eq_iff G K i j i j).mpr (hrest i j hia hia' hja hja')]
            ring
  have hs0 : ∑ k, s k = 0 := by
    simp only [hs]; rw [Finset.sum_sub_distrib, hdegK, sub_self]
  by_cases hzero : ∀ k, s k = 0
  · left
    intro i j
    have h := hM i j
    rw [hzero i, hzero j] at h
    have h' : adF F G i j = adF F K i j := by linear_combination h
    exact ((adF_eq_iff G K i j i j).mp h').symm
  · right
    push Not at hzero
    obtain ⟨k0, hk0⟩ := hzero
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have h1n : (1 : F) ≠ -1 := by intro h; apply h2; linear_combination h
    have hs01 : ∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1 := by
      intro k
      rcases adF_01 (F := F) G a k with h | h <;> rcases adF_01 (F := F) K a k with h' | h' <;>
        simp [hs, h, h']
    set T1 : Finset V := Finset.univ.filter (fun k => s k = 1) with hT1
    set T2 : Finset V := Finset.univ.filter (fun k => s k = -1) with hT2
    have hdisj : Disjoint T1 T2 := by
      rw [hT1, hT2, Finset.disjoint_filter]
      intro k _ h1 h2'
      exact h1n (h1.symm.trans h2')
    have hsplit : ∀ (k : V) (y : F), s k * y
        = (if s k = 1 then y else 0) - (if s k = -1 then y else 0) := by
      intro k y
      rcases hs01 k with h | h | h
      · simp [h, h1n.symm]
      · simp [h, h1n]
      · simp [h, h1n.symm]
    have hcardF : (T1.card : F) = (T2.card : F) := by
      have : ∑ k, s k = (T1.card : F) - (T2.card : F) := by
        have hk : ∀ k ∈ (Finset.univ : Finset V), s k
            = (if s k = 1 then (1 : F) else 0) - (if s k = -1 then 1 else 0) := by
          intro k _; simpa using hsplit k 1
        rw [Finset.sum_congr rfl hk, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
      rw [hs0] at this
      exact (sub_eq_zero.mp this.symm)
    have hcardeq : T1.card = T2.card := Nat.cast_injective hcardF
    have hpos : 0 < T1.card := by
      rcases hs01 k0 with h | h | h
      · exact absurd h hk0
      · exact Finset.card_pos.mpr ⟨k0, by simp [hT1, h]⟩
      · rw [hcardeq]; exact Finset.card_pos.mpr ⟨k0, by simp [hT2, h]⟩
    have hoff : ∀ k, s k ≠ 0 → k ≠ a ∧ k ≠ a' := by
      intro k hk
      exact ⟨fun h => hk (h ▸ hsa), fun h => hk (h ▸ hsa')⟩
    have hmemT : ∀ k, k ∈ T1 ∪ T2 → s k ≠ 0 := by
      intro k hk
      rcases Finset.mem_union.mp hk with h | h
      · have : s k = 1 := by simpa [hT1] using h
        rw [this]; exact one_ne_zero
      · have : s k = -1 := by simpa [hT2] using h
        rw [this]; exact neg_ne_zero.mpr one_ne_zero
    have hinjT : Set.InjOn x (↑(T1 ∪ T2) : Set V) := by
      intro k hk l hl hkl
      have hk' := hoff k (hmemT k hk)
      have hl' := hoff l (hmemT l hl)
      exact hinj k l hk'.1 hk'.2 hl'.1 hl'.2 hkl
    obtain ⟨p, hp1, hpl, hpne⟩ := exists_moment_ne x T1 T2 hdisj hcardeq hpos hinjT
    have hσp : dt s (fun k => x k ^ p) ≠ 0 := by
      have : dt s (fun k => x k ^ p) = ∑ k ∈ T1, x k ^ p - ∑ k ∈ T2, x k ^ p := by
        simp only [dt]
        rw [Finset.sum_congr rfl fun k _ => hsplit k (x k ^ p), Finset.sum_sub_distrib,
          hT1, hT2, Finset.sum_filter, Finset.sum_filter]
      rw [this]; exact sub_ne_zero.mpr hpne
    set Sc : Finset V := Finset.univ.filter
      (fun k => k ≠ a ∧ k ≠ a' ∧ adF F G a k - adF F G a' k - s k ≠ 0) with hSc
    have hczero : ∀ k, s k ≠ 0 → adF F G a k - adF F G a' k - s k = 0 := by
      intro k hk
      obtain ⟨hka, hka'⟩ := hoff k hk
      exact fold_c _ _ _ _ (adF_01 G a k) (adF_01 K a k) (adF_01 G a' k) (adF_01 K a' k)
        (hfold k hka hka') hk
    have hdisj3 : Disjoint (T1 ∪ T2) Sc := by
      rw [Finset.disjoint_left]
      intro k hk hkS
      have hc0 := hczero k (hmemT k hk)
      simp only [hSc, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
      exact hkS.2.2 hc0
    have hsubset : (T1 ∪ T2) ∪ Sc ⊆ (Finset.univ.erase a).erase a' := by
      intro k hk
      rcases Finset.mem_union.mp hk with h | h
      · have := hoff k (hmemT k h)
        simp [this.1, this.2]
      · simp only [hSc, Finset.mem_filter, Finset.mem_univ, true_and] at h
        simp [h.1, h.2.1]
    have hR : ((Finset.univ.erase a).erase a').card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (by simp [haa.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      omega
    have hcount : T1.card + T2.card + Sc.card ≤ Fintype.card V - 2 := by
      rw [← hR, ← Finset.card_union_of_disjoint hdisj, ← Finset.card_union_of_disjoint hdisj3]
      exact Finset.card_le_card hsubset
    have hcardgoal : Sc.card + p ≤ Fintype.card V - 2 + 1 := by omega
    have hres := one_pair_anti h2 (adF F G) (adF F K) x s a a' haa hAs (adF_self G) hx hxa hinj
      hsa hsa' hM hs0 hdeg (Fintype.card V - 2)
      (fun e f he hf hef => hpath e f he hf (by omega))
      p hp1 (by omega) hσp hcardgoal
    intro i j
    exact (adF_eq_iff K G i j _ _).mp (hres i j)
end Anti92
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
namespace F0
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
open Anti92 (path3 adF one_pair_anti_graph mv dt)
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma dM_eq_zero_iff (G H : SimpleGraph (Fin n)) (i j : Fin n) :
    dM G H i j = 0 ↔ (G.Adj i j ↔ H.Adj i j) := by
  unfold dM aE
  by_cases h1 : G.Adj i j <;> by_cases h2 : H.Adj i j <;> simp [h1, h2]
lemma dM_cast (G H : SimpleGraph (Fin n)) (i j : Fin n) :
    (dM G H i j : Hyperreal) = aE Hyperreal G i j - aE Hyperreal H i j := by
  simp only [dM, Int.cast_sub, aE_intCast]
lemma aE_symm (X : SimpleGraph (Fin n)) (i j : Fin n) :
    aE Hyperreal X i j = aE Hyperreal X j i := by
  unfold aE
  simp only [X.adj_comm i j]
lemma aE_degree1 (X : SimpleGraph (Fin n)) (v : Fin n) :
    ∑ k, aE Hyperreal X v k = (X.degree v : Hyperreal) := by
  simp [aE, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
lemma path3_star (X : SimpleGraph (Fin n)) (x : Fin n → Hyperreal) (e f : ℕ) :
    path3 (aE Hyperreal X) x (e + 1) (f + 1)
      = ∑ j, x j * ((∑ i, aE Hyperreal X j i * (x i * x i ^ e)) *
          (∑ k, aE Hyperreal X j k * (x k * x k ^ f))) := by
  unfold path3 dt mv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [aE_symm X i j, pow_succ', pow_succ']
  ring
theorem fold_zero_false {a b : Fin n} (hP : Pair1 G H a b)
    (hrest : ∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G H i l = 0)
    (hfold : ∀ i, i ≠ a → i ≠ b → dM G H i a + dM G H i b = 0) : False := by
  have hab := hP.2.1
  have hx := xs_pair hP.2
  have hxs := pair_xs hP.1
  have hn := hP.1.1
  have hadF : ∀ X : SimpleGraph (Fin n), adF Hyperreal X = aE Hyperreal X := fun X => rfl
  have key := one_pair_anti_graph (F := Hyperreal) G H (xs G) a b hab hx (xs_pos G a).ne'
    (fun k l hka hkb hla hlb h => by_contra fun hne =>
      xs_ne hP.2 hne (fun h' => hka h'.1) (fun h' => hkb h'.1) h)
    (fun k l hka hkb hla hlb => (dM_eq_zero_iff G H k l).mp (hrest k l hka hkb hla hlb))
    ((dM_eq_zero_iff G H a b).mp (pair_entry hP)) ?_ ?_ ?_ ?_
  · rcases key with h | h
    · exact hP.1.2.2 ⟨⟨Equiv.refl _, fun {i j} => h i j⟩⟩
    · refine hP.1.2.2 ⟨⟨Equiv.swap a b, fun {i j} => ?_⟩⟩
      have := h (Equiv.swap a b i) (Equiv.swap a b j)
      simpa only [Equiv.swap_apply_self] using this
  · intro k hka hkb
    have h := hfold k hka hkb
    have h' : (dM G H a k : Hyperreal) + (dM G H b k : Hyperreal) = 0 := by
      rw [dM_symm G H a k, dM_symm G H b k]
      exact_mod_cast h
    rw [dM_cast, dM_cast] at h'
    rw [hadF, hadF]
    linear_combination h'
  · have h := dM_row hP.1 a
    simp only [dM_cast, Finset.sum_sub_distrib] at h
    rw [hadF, hadF]
    exact sub_eq_zero.mp h
  · have h := hP.2.2.1 1
    rw [wc_one, wc_one] at h
    have h' : G.degree a = G.degree b := by exact_mod_cast h
    rw [hadF, aE_degree1, aE_degree1, h']
  · intro e f he hf hef
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [Fintype.card_fin] at hef
    have h1 := tree_total hP.1 (Prof.mul (Prof.adj (cprof_pow_BP hP.1 e'))
      (Prof.adj (cprof_pow_BP hP.1 f'))) (by omega)
    rw [← hxs] at h1
    rw [hadF, hadF, path3_star, path3_star]
    exact h1
end F0
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma fold_sum {a b : Fin n} (hab : a ≠ b) (v f : Fin n → Hyperreal) (hf : f a = f b) :
    ∑ i : {i : Fin n // i ≠ b}, (if i.1 = a then v a + v b else v i.1) * f i.1
      = ∑ i, v i * f i := by
  have h1 : ∑ i : {i : Fin n // i ≠ b}, (if i.1 = a then v a + v b else v i.1) * f i.1
      = ∑ i ∈ Finset.univ.erase b, (if i = a then v a + v b else v i) * f i := by
    refine (Finset.sum_subtype (Finset.univ.erase b) (fun x => ?_)
      (fun i => (if i = a then v a + v b else v i) * f i)).symm
    simp
  have h2 : ∀ i ∈ Finset.univ.erase b, (if i = a then v a + v b else v i) * f i
      = v i * f i + (if i = a then v b * f b else 0) := by
    intro i _
    by_cases hi : i = a
    · subst hi
      simp only [ite_true]
      rw [← hf]
      ring
    · simp only [hi, ite_false, add_zero]
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ha,
    ← Finset.add_sum_erase Finset.univ (fun i => v i * f i) (Finset.mem_univ b)]
  ring
theorem p_ge1 {a b : Fin n} (hP : Pair1 G H a b) (p : ℕ) (hpn : p < n)
    (hv : (∃ i, i ≠ a ∧ i ≠ b ∧ mxp G H p i ≠ 0) ∨ mxp G H p a + mxp G H p b ≠ 0) :
    (Finset.univ.image fun i : Fin n => G.degree i).card + 1 ≤ p := by
  have hab := hP.2.1
  have hx := xs_pair hP.2
  have hdeg : G.degree a = G.degree b := by
    have h := hP.2.2.1 1
    rw [wc_one, wc_one] at h
    exact_mod_cast h
  set v : Fin n → Hyperreal := mxp G H p with hvdef
  set u : {i : Fin n // i ≠ b} → Hyperreal := fun i => xs G i.1 with hu
  set w : {i : Fin n // i ≠ b} → Hyperreal := fun i => if i.1 = a then v a + v b else v i.1
    with hwdef
  set d : {i : Fin n // i ≠ b} → ℤ := fun i => (G.degree i.1 : ℤ) with hd
  have huinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    exact xs_ne hP.2 (fun h => hne (Subtype.ext h)) (fun h => j.2 h.2) (fun h => i.2 h.1) hij
  have hw : w ≠ 0 := by
    rcases hv with ⟨i, hia, hib, hi⟩ | hv
    · intro h0
      have := congrFun h0 ⟨i, hib⟩
      simp only [hwdef, hia, ite_false, Pi.zero_apply] at this
      exact hi this
    · intro h0
      have := congrFun h0 ⟨a, hab⟩
      simp only [hwdef, ite_true, Pi.zero_apply] at this
      exact hv this
  have hmom : ∀ j ≤ n - 1 - p, ∑ i, w i * u i ^ j = 0 := by
    intro j hj
    have h1 := fold_sum hab v (fun i => xs G i ^ j) (by simp only [hx])
    rw [h1]
    have h2 := pow_form hP.1 j p (by omega)
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hvdef, mxp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdlt : ∀ i i', d i < d i' → u i < u i' := by
    intro i i' h
    have h' : (G.degree i.1 : ℤ) < (G.degree i'.1 : ℤ) := h
    exact xs_lt_of_degree_lt G i.1 i'.1 (by exact_mod_cast h')
  have hcl : ∀ c : ℤ, ∑ i ∈ Finset.univ.filter (fun i => d i = c), w i = 0 := by
    intro c
    rw [Finset.sum_filter]
    rcases lt_or_ge c 0 with hc | hc
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro h
      have : (0 : ℤ) ≤ d i := Int.natCast_nonneg _
      omega
    · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc
      have h1 := fold_sum hab v (fun i => ((ind (fun j => G.degree j = c') i : ℤ) : Hyperreal))
        (by simp [ind, hdeg])
      have h3 : ∑ i, v i * ((ind (fun j => G.degree j = c') i : ℤ) : Hyperreal) = 0 := by
        simp only [hvdef, mxp, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h4 := deg_balance hP.1 c' k
        have h5 : ∑ i, (dM G H i k : Hyperreal) * xs G k ^ p *
            ((ind (fun j => G.degree j = c') i : ℤ) : Hyperreal)
            = xs G k ^ p * ((∑ i, dM G H k i * ind (fun j => G.degree j = c') i : ℤ) : Hyperreal) := by
          rw [Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dM_symm G H i k, Int.cast_mul]
          ring
        rw [h5, h4, Int.cast_zero, mul_zero]
      have h6 : ∑ i : {i : Fin n // i ≠ b}, (if d i = (c' : ℤ) then w i else 0)
          = ∑ i : {i : Fin n // i ≠ b}, (if i.1 = a then v a + v b else v i.1) *
            ((ind (fun j => G.degree j = c') i.1 : ℤ) : Hyperreal) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : d i = (c' : ℤ)
        · have hi0 : (G.degree i.1 : ℤ) = (c' : ℤ) := hi
          have hi' : G.degree i.1 = c' := by exact_mod_cast hi0
          simp [hi, ind, hi', hwdef]
        · have hi' : ¬ G.degree i.1 = c' := fun h => hi (by simp only [hd, h])
          simp [hi, ind, hi']
      rw [h6, h1, h3]
  have hmain := sign_test_classes u huinj w hw (n - 1 - p) hmom d hdlt hcl
  have hcard : Fintype.card {i : Fin n // i ≠ b} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have himg : (Finset.univ.image fun i : Fin n => G.degree i).card ≤ (Finset.univ.image d).card := by
    refine Finset.card_le_card_of_injOn (fun c : ℕ => (c : ℤ)) (fun c hc => ?_)
      (fun x _ y _ h => Int.ofNat.inj h)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    by_cases hib : i = b
    · subst hib
      exact Finset.mem_image.mpr ⟨⟨a, hab⟩, Finset.mem_univ _, by simp only [hd, hdeg]⟩
    · exact Finset.mem_image.mpr ⟨⟨i, hib⟩, Finset.mem_univ _, rfl⟩
  rw [hcard] at hmain
  omega
lemma two_degrees1 {a b : Fin n} (hn : 3 ≤ n) (h : OnePair G a b) :
    2 ≤ (Finset.univ.image fun i : Fin n => G.degree i).card := by
  by_contra hlt
  have h1 : (Finset.univ.image fun i : Fin n => G.degree i).card ≤ 1 := by omega
  rw [Finset.card_le_one] at h1
  have hreg : ∀ i i' : Fin n, G.degree i = G.degree i' := fun i i' =>
    h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i'))
  have hall := equitable_walks G (fun _ => 0) (fun i i' _ c => by
    by_cases hc : (0 : ℤ) = c
    · subst hc
      have e : ∀ x : Fin n, (Finset.univ.filter fun j => G.Adj x j ∧ (0 : ℤ) = 0) = G.neighborFinset x := by
        intro x
        ext j
        simp
      rw [e i, e i']
      exact hreg i i'
    · simp [hc])
  obtain ⟨c, hc⟩ : ∃ c, c ∈ (Finset.univ.erase a).erase b := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.1.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  rcases h.2.2 c a (fun k => hall k c a rfl) with h3 | h3 | h3
  · exact hca h3
  · exact hca h3.1
  · exact hcb h3.1
theorem p_ge_three1 {a b : Fin n} (hP : Pair1 G H a b) (p : ℕ) (hpn : p < n)
    (hv : (∃ i, i ≠ a ∧ i ≠ b ∧ mxp G H p i ≠ 0) ∨ mxp G H p a + mxp G H p b ≠ 0) : 3 ≤ p := by
  have h1 := p_ge1 hP p hpn hv
  have h2 := two_degrees1 (by have := hP.1.1; omega) hP.2
  omega
theorem weight_test {ι : Type} [Fintype ι] (u : ι → Hyperreal) (hu : Function.Injective u)
    (w : ι → ℤ) (hw : w ≠ 0) (N : ℕ) (h : ∀ j ≤ N, ∑ i, (w i : Hyperreal) * u i ^ j = 0) :
    2 * ((N : ℤ) + 1) ≤ ∑ i, |w i| := by
  have hw' : (fun i => (w i : Hyperreal)) ≠ 0 := by
    intro h0
    apply hw
    funext i
    have h1 := congrFun h0 i
    simpa using h1
  obtain ⟨s, hs, hne, halt⟩ := sign_test u hu (fun i => (w i : Hyperreal)) hw' N h
  set A : Fin (N + 1) → Finset ι := fun k => Finset.univ.filter fun h => u h ≤ u (s k) with hA
  set T : Fin (N + 1) → ℤ := fun k => ∑ h ∈ A k, w h with hT
  have hps : ∀ k, psum u (fun i => (w i : Hyperreal)) (s k) = (T k : Hyperreal) := by
    intro k
    simp only [psum, hT, hA, Int.cast_sum]
  have hT0 : ∀ k, T k ≠ 0 := by
    intro k hk
    apply hne k
    rw [hps, hk]
    simp
  have hTalt : ∀ k : Fin N, T k.castSucc * T k.succ < 0 := by
    intro k
    have h1 := halt k
    rw [hps, hps] at h1
    exact_mod_cast h1
  have htot : ∑ i, w i = 0 := by
    have h1 := h 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one] at h1
    exact_mod_cast h1
  set F : Fin (N + 1) → ℤ := fun k => ∑ h ∈ A k, |w h| with hF
  have hmono : ∀ k : Fin N, A k.castSucc ⊆ A k.succ := by
    intro k x hx
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans (hs (Fin.castSucc_lt_succ)).le
  have hstep : ∀ k : Fin N, F k.castSucc + 2 ≤ F k.succ := by
    intro k
    have h1 : F k.succ = F k.castSucc + ∑ h ∈ A k.succ \ A k.castSucc, |w h| := by
      simp only [hF]
      rw [add_comm]
      exact (Finset.sum_sdiff (hmono k)).symm
    have h2 : T k.succ = T k.castSucc + ∑ h ∈ A k.succ \ A k.castSucc, w h := by
      simp only [hT]
      rw [add_comm]
      exact (Finset.sum_sdiff (hmono k)).symm
    have h3 := Finset.abs_sum_le_sum_abs (fun h => w h) (A k.succ \ A k.castSucc)
    have h4 := hTalt k
    have h5 : 2 ≤ |T k.succ - T k.castSucc| := by
      rcases mul_neg_iff.mp h4 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · rw [abs_of_neg (by linarith)]
        omega
      · rw [abs_of_pos (by linarith)]
        omega
    rw [h2, add_sub_cancel_left] at h5
    linarith
  have hind : ∀ k : Fin (N + 1), 2 * ((k : ℕ) : ℤ) + 1 ≤ F k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have h3 := Finset.abs_sum_le_sum_abs (fun h => w h) (A 0)
      have h4 : 1 ≤ |T 0| := Int.one_le_abs (hT0 0)
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
      exact h4.trans h3
    | succ k ih =>
      have h1 := hstep k
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc] at ih ⊢
      linarith
  have hlast := hind (Fin.last N)
  have h6 : ∑ i, |w i| = F (Fin.last N) + ∑ h ∈ Finset.univ \ A (Fin.last N), |w h| := by
    simp only [hF]
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ _)).symm
  have h7 : ∑ i, w i = T (Fin.last N) + ∑ h ∈ Finset.univ \ A (Fin.last N), w h := by
    simp only [hT]
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ _)).symm
  have h8 := Finset.abs_sum_le_sum_abs (fun h => w h) (Finset.univ \ A (Fin.last N))
  have h9 : 1 ≤ |T (Fin.last N)| := Int.one_le_abs (hT0 _)
  have h10 : ∑ h ∈ Finset.univ \ A (Fin.last N), w h = -T (Fin.last N) := by linarith
  rw [h10, abs_neg] at h8
  simp only [Fin.val_last] at hlast
  linarith
lemma sum_off_pair {M : Type*} [AddCommMonoid M] {a b : Fin n} (f : Fin n → M) (ha : f a = 0)
    (hb : f b = 0) : ∑ j : {j : Fin n // j ≠ a ∧ j ≠ b}, f j.1 = ∑ j, f j := by
  have h1 : ∑ j : {j : Fin n // j ≠ a ∧ j ≠ b}, f j.1
      = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ a ∧ j ≠ b), f j :=
    (Finset.sum_subtype _ (fun x => by simp) f).symm
  rw [h1]
  refine Finset.sum_filter_of_ne fun j _ hj => ?_
  exact ⟨fun h => hj (h ▸ ha), fun h => hj (h ▸ hb)⟩
lemma sum_bound_pair {a b : Fin n} (hab : a ≠ b) (g : Fin n → ℤ) (c : ℤ) (ha : g a = 0)
    (hb : g b = 0) (hg : ∀ j, g j ≤ c) : ∑ j, g j ≤ c * ((n : ℤ) - 2) := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      g j ≤ c - (if j = a then c else 0) - (if j = b then c else 0) := by
    intro j _
    by_cases h1 : j = a
    · subst h1
      simp [ha, hab]
    · by_cases h2 : j = b
      · subst h2
        simp [hb, h1]
      · simp [h1, h2, hg j]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
  ring
lemma weight_pair {a b : Fin n} (hO : OnePair G a b) (w : Fin n → ℤ) (hwa : w a = 0)
    (hwb : w b = 0) (N : ℕ) (h : ∀ e ≤ N, ∑ j, (w j : Hyperreal) * xs G j ^ e = 0) :
    w = 0 ∨ 2 * ((N : ℤ) + 1) ≤ ∑ j, |w j| := by
  by_cases hw : w = 0
  · exact Or.inl hw
  right
  set u : {j : Fin n // j ≠ a ∧ j ≠ b} → Hyperreal := fun j => xs G j.1 with hu
  set w' : {j : Fin n // j ≠ a ∧ j ≠ b} → ℤ := fun j => w j.1 with hw'
  have huinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    exact xs_ne hO (fun h => hne (Subtype.ext h)) (fun h => i.2.1 h.1) (fun h => i.2.2 h.1) hij
  have hw0 : w' ≠ 0 := by
    intro h0
    apply hw
    funext j
    by_cases h1 : j = a
    · rw [h1, hwa]; rfl
    · by_cases h2 : j = b
      · rw [h2, hwb]; rfl
      · exact congrFun h0 ⟨j, h1, h2⟩
  have hmom : ∀ e ≤ N, ∑ j, (w' j : Hyperreal) * u j ^ e = 0 := by
    intro e he
    rw [← h e he]
    exact sum_off_pair (fun j => (w j : Hyperreal) * xs G j ^ e) (by simp [hwa]) (by simp [hwb])
  have h1 := weight_test u huinj w' hw0 N hmom
  rwa [sum_off_pair (fun j => |w j|) (by simp [hwa]) (by simp [hwb])] at h1
lemma sign_row_zero {a b : Fin n} (hO : OnePair G a b) (w : Fin n → ℤ) (hwa : w a = 0)
    (hwb : w b = 0) (hs : ∀ j, |w j| ≤ 1) (N : ℕ) (hN : n ≤ 2 * N + 3)
    (h : ∀ e ≤ N, ∑ j, (w j : Hyperreal) * xs G j ^ e = 0) : w = 0 := by
  rcases weight_pair hO w hwa hwb N h with h1 | h1
  · exact h1
  · have h2 := sum_bound_pair hO.1 (fun j => |w j|) 1 (by simp [hwa]) (by simp [hwb]) hs
    have h3 : (n : ℤ) ≤ 2 * N + 3 := by exact_mod_cast hN
    linarith
lemma mxp_fold_zero {a b : Fin n} (hO : OnePair G a b) (i : Fin n)
    (hrest : ∀ l, l ≠ a → l ≠ b → dM G H i l = 0) (hfold : dM G H i a + dM G H i b = 0) (e : ℕ) :
    mxp G H e i = 0 := by
  have hx := xs_pair hO
  simp only [mxp]
  rw [Fintype.sum_eq_add a b hO.1]
  · rw [← hx, ← add_mul]
    have h1 : (dM G H i a : Hyperreal) + (dM G H i b : Hyperreal) = 0 := by exact_mod_cast hfold
    rw [h1, zero_mul]
  · intro l hl
    rw [hrest l hl.1 hl.2]
    simp
lemma sum_off_b {M : Type*} [AddCommMonoid M] {b : Fin n} (f : Fin n → M) (hb : f b = 0) :
    ∑ j : {j : Fin n // j ≠ b}, f j.1 = ∑ j, f j := by
  have h1 : ∑ j : {j : Fin n // j ≠ b}, f j.1
      = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ b), f j :=
    (Finset.sum_subtype _ (fun x => by simp) f).symm
  rw [h1]
  exact Finset.sum_filter_of_ne fun j _ hj h => hj (h ▸ hb)
lemma weight_fold {a b : Fin n} (hO : OnePair G a b) (w : Fin n → ℤ) (hwb : w b = 0) (N : ℕ)
    (h : ∀ e ≤ N, ∑ j, (w j : Hyperreal) * xs G j ^ e = 0) :
    w = 0 ∨ 2 * ((N : ℤ) + 1) ≤ ∑ j, |w j| := by
  by_cases hw : w = 0
  · exact Or.inl hw
  right
  set u : {j : Fin n // j ≠ b} → Hyperreal := fun j => xs G j.1 with hu
  set w' : {j : Fin n // j ≠ b} → ℤ := fun j => w j.1 with hw'
  have huinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    exact xs_ne hO (fun h => hne (Subtype.ext h)) (fun h => j.2 h.2) (fun h => i.2 h.1) hij
  have hw0 : w' ≠ 0 := by
    intro h0
    apply hw
    funext j
    by_cases h2 : j = b
    · rw [h2, hwb]; rfl
    · exact congrFun h0 ⟨j, h2⟩
  have hmom : ∀ e ≤ N, ∑ j, (w' j : Hyperreal) * u j ^ e = 0 := by
    intro e he
    rw [← h e he]
    exact sum_off_b (fun j => (w j : Hyperreal) * xs G j ^ e) (by simp [hwb])
  have h1 := weight_test u huinj w' hw0 N hmom
  rwa [sum_off_b (fun j => |w j|) (by simp [hwb])] at h1
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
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
theorem rowsys2_card3 : RowSys2Card 3 :=
  fun ι _ u M p k h => ((Fact.out : Recon.Statements.S_found_one_twin_pair__doubled_node_system) ι u M p k h).1
theorem rowsys2_ne3_p4 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ} {k : ι}
    (h : RowSys2 u M p k) (hp4 : 4 ≤ p) : Fintype.card ι ≠ 2 * p + 3 :=
  fun hc => by
  have := ((Fact.out : Recon.Statements.S_found_one_twin_pair__doubled_node_system) ι u M p k h).2 hp4
  omega
theorem rigidity1_use {V : Type} [Fintype V] (G : SimpleGraph V) (a0 b0 : V)
    (hV : 12 ≤ Fintype.card V)
    (hx : ∀ i j, xs G i = xs G j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) :
    ¬ ∃ α β γ : Hyperreal, ∀ i,
      ∑ j, aE Hyperreal G i j * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ :=
  (Fact.out : Recon.Statements.S_found_one_twin_pair__pair_rigidity) V G a0 b0 hV (xs G) (xs_isWalkVec G) hx
variable {n : ℕ} {G : SimpleGraph (Fin n)}
noncomputable def mx (G : SimpleGraph (Fin n)) (Mm : Fin n → Fin n → ℤ) (e : ℕ) (i : Fin n) :
    Hyperreal := ∑ j, (Mm i j : Hyperreal) * xs G j ^ e
noncomputable def uG (G : SimpleGraph (Fin n)) (e : ℕ) (i : Fin n) : Hyperreal :=
  ∑ j, aE Hyperreal G i j * xs G j ^ e
def Sys (G : SimpleGraph (Fin n)) (a b : Fin n) (Mm : Fin n → Fin n → ℤ)
    (CP : ℕ → (Fin n → Hyperreal) → Prop) : Prop :=
  (∀ i j, Mm i j = Mm j i) ∧ (∀ i, Mm i i = 0) ∧
  (∀ i j, Mm i j = 0 ∨ Mm i j = 1 ∨ Mm i j = -1) ∧ Mm a b = 0 ∧
  (∀ i, mx G Mm 0 i = 0) ∧ (∀ i, mx G Mm 1 i = 0) ∧
  CP 0 (fun _ => 1) ∧
  (∀ d W, CP d W → CP (d + 1) (fun i => xs G i * W i)) ∧
  (∀ d e U W, CP d U → CP e W → CP (d + e) (fun i => U i * W i)) ∧
  (∀ d U W (c : Hyperreal), CP d U → CP d W → CP d (fun i => U i + c * W i)) ∧
  (∀ d e U, d ≤ e → CP d U → CP e U) ∧
  (∀ dU dV U V, CP dU U → CP dV V → dU + dV + 2 < n →
    ∑ i, ∑ j, xs G i * U i * (Mm i j : Hyperreal) * (xs G j * V j) = 0) ∧
  (∀ d U, CP d U → (∀ i, ∑ j, (Mm i j : Hyperreal) * (xs G j * U j) = 0) →
    CP (d + 1) (fun i => ∑ j, aE Hyperreal G i j * (xs G j * U j)))
variable {a b : Fin n} {Mm : Fin n → Fin n → ℤ} {CP : ℕ → (Fin n → Hyperreal) → Prop}
theorem Sys.sym (h : Sys G a b Mm CP) (i j : Fin n) : Mm i j = Mm j i := h.1 i j
theorem Sys.diag (h : Sys G a b Mm CP) (i : Fin n) : Mm i i = 0 := h.2.1 i
theorem Sys.cases (h : Sys G a b Mm CP) (i j : Fin n) :
    Mm i j = 0 ∨ Mm i j = 1 ∨ Mm i j = -1 := h.2.2.1 i j
theorem Sys.ab (h : Sys G a b Mm CP) : Mm a b = 0 := h.2.2.2.1
theorem Sys.m0 (h : Sys G a b Mm CP) (i : Fin n) : mx G Mm 0 i = 0 := h.2.2.2.2.1 i
theorem Sys.one (h : Sys G a b Mm CP) : CP 0 (fun _ => 1) := h.2.2.2.2.2.2.1
theorem Sys.mulx (h : Sys G a b Mm CP) {d : ℕ} {W : Fin n → Hyperreal} (hW : CP d W) :
    CP (d + 1) (fun i => xs G i * W i) := h.2.2.2.2.2.2.2.1 d W hW
theorem Sys.mul (h : Sys G a b Mm CP) {d e : ℕ} {U W : Fin n → Hyperreal} (hU : CP d U)
    (hW : CP e W) : CP (d + e) (fun i => U i * W i) := h.2.2.2.2.2.2.2.2.1 d e U W hU hW
theorem Sys.lin (h : Sys G a b Mm CP) {d : ℕ} {U W : Fin n → Hyperreal} (hU : CP d U)
    (hW : CP d W) (c : Hyperreal) : CP d (fun i => U i + c * W i) :=
  h.2.2.2.2.2.2.2.2.2.1 d U W c hU hW
theorem Sys.mono (h : Sys G a b Mm CP) {d e : ℕ} {U : Fin n → Hyperreal} (hU : CP d U)
    (hde : d ≤ e) : CP e U := h.2.2.2.2.2.2.2.2.2.2.1 d e U hde hU
theorem Sys.pairing (h : Sys G a b Mm CP) {dU dV : ℕ} {U V : Fin n → Hyperreal} (hU : CP dU U)
    (hV : CP dV V) (hd : dU + dV + 2 < n) :
    ∑ i, ∑ j, xs G i * U i * (Mm i j : Hyperreal) * (xs G j * V j) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 dU dV U V hU hV hd
theorem Sys.adj (h : Sys G a b Mm CP) {d : ℕ} {U : Fin n → Hyperreal} (hU : CP d U)
    (h0 : ∀ i, ∑ j, (Mm i j : Hyperreal) * (xs G j * U j) = 0) :
    CP (d + 1) (fun i => ∑ j, aE Hyperreal G i j * (xs G j * U j)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2 d U hU h0
theorem Sys.symm (h : Sys G a b Mm CP) : Sys G b a Mm CP := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  rw [h.sym]; exact h.ab
lemma OnePair.symm {a b : Fin n} (h : OnePair G a b) : OnePair G b a :=
  ⟨h.1.symm, fun k => (h.2.1 k).symm, fun i j hij => by
    rcases h.2.2 i j hij with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)⟩
lemma cp_pow (hS : Sys G a b Mm CP) (e : ℕ) : CP e (fun i => xs G i ^ e) := by
  induction e with
  | zero => simpa using hS.one
  | succ e ih => simpa only [pow_succ'] using hS.mulx ih
lemma cp_smul (hS : Sys G a b Mm CP) {d : ℕ} {W : Fin n → Hyperreal} (hW : CP d W)
    (c : Hyperreal) : CP d (fun i => c * W i) := by
  have h := hS.lin hW hW (c - 1)
  convert h using 1
  funext i; ring
lemma cp_sum (hS : Sys G a b Mm CP) {d : ℕ} (s : Finset (Fin n))
    (f : Fin n → Fin n → Hyperreal) (h : ∀ k ∈ s, CP d (f k)) :
    CP d (fun i => ∑ k ∈ s, f k i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 := cp_smul hS (hS.mono hS.one (Nat.zero_le d)) 0
    simpa using h1
  | insert a s ha ih =>
    have h1 := hS.lin (h a (Finset.mem_insert_self a s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) 1
    convert h1 using 1
    funext i
    rw [Finset.sum_insert ha, one_mul]
lemma cp_sep (hS : Sys G a b Mm CP) {d : ℕ} {W : Fin n → Hyperreal} (hW : CP d W)
    (s : Finset (Fin n)) :
    CP (s.card + d) (fun i => (∏ z ∈ s, (xs G i - xs G z)) * W i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hW
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, show s.card + 1 + d = s.card + d + 1 by ring]
    have h := hS.lin (hS.mulx ih) (hS.mono ih (Nat.le_succ _)) (-xs G a)
    convert h using 1
    funext i
    rw [Finset.prod_insert ha]; ring
lemma cp_uG (hS : Sys G a b Mm CP) (e : ℕ) (he : 1 ≤ e) (h0 : ∀ i, mx G Mm e i = 0) :
    CP e (uG G e) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h := hS.adj (cp_pow hS e) (fun i => by
    rw [← h0 i, mx]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ'])
  convert h using 1
  funext i
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
theorem pairS_moment_at (hO : OnePair G a b) (hS : Sys G a b Mm CP) {d : ℕ}
    {W : Fin n → Hyperreal} (hW : CP d W) (e : ℕ)
    (h0 : ∀ i, i ≠ a → i ≠ b → W i * mx G Mm e i = 0) (he : d + e + 1 < n) :
    W a * mx G Mm e a + W b * mx G Mm e b = 0 := by
  rcases e with _ | e
  · rw [hS.m0, hS.m0]
    simp
  have hab := hO.1
  have hx := xs_pair hO
  have h1 := hS.pairing hW (cp_pow hS e) (by omega)
  have h2 : ∀ i, ∑ j, xs G i * W i * (Mm i j : Hyperreal) * (xs G j * xs G j ^ e)
      = xs G i * (W i * mx G Mm (e + 1) i) := by
    intro i
    simp only [mx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl fun i _ => h2 i, Fintype.sum_eq_add a b hab] at h1
  · rw [← hx, ← mul_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (xs_pos G a).ne'
  · intro i hi
    rw [h0 i hi.1 hi.2, mul_zero]
theorem pairS_moment (hO : OnePair G a b) (hS : Sys G a b Mm CP) {d : ℕ}
    {W : Fin n → Hyperreal} (hW : CP d W)
    (h0 : ∀ i, i ≠ a → i ≠ b → W i = 0 ∨ ∀ e, mx G Mm e i = 0) (e : ℕ) (he : d + e + 1 < n) :
    W a * mx G Mm e a + W b * mx G Mm e b = 0 := by
  refine pairS_moment_at hO hS hW e (fun i hia hib => ?_) he
  rcases h0 i hia hib with h | h
  · rw [h, zero_mul]
  · rw [h, mul_zero]
theorem antiS (hO : OnePair G a b) (hS : Sys G a b Mm CP) (e : ℕ)
    (hoff : ∀ i, i ≠ a → i ≠ b → mx G Mm e i = 0) (hg : mx G Mm e a ≠ 0)
    {d : ℕ} {U : Fin n → Hyperreal} (hU : CP d U) (he : d + e + 1 < n) : U a = U b := by
  have h1 := pairS_moment_at hO hS hU e (fun i hia hib => by rw [hoff i hia hib, mul_zero]) he
  have h2 := pairS_moment_at hO hS hS.one e
    (fun i hia hib => by rw [hoff i hia hib, mul_zero]) (by omega)
  simp only [one_mul] at h2
  have h3 : (U a - U b) * mx G Mm e a = 0 := by linear_combination h1 - U b * h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hg)
lemma mx_fold_zero (hO : OnePair G a b) (Mm : Fin n → Fin n → ℤ) (i : Fin n)
    (hrest : ∀ l, l ≠ a → l ≠ b → Mm i l = 0) (hfold : Mm i a + Mm i b = 0) (e : ℕ) :
    mx G Mm e i = 0 := by
  have hx := xs_pair hO
  simp only [mx]
  rw [Fintype.sum_eq_add a b hO.1]
  · rw [← hx, ← add_mul]
    have h1 : (Mm i a : Hyperreal) + (Mm i b : Hyperreal) = 0 := by exact_mod_cast hfold
    rw [h1, zero_mul]
  · intro l hl
    rw [hrest l hl.1 hl.2]
    simp
theorem pairS_removal (hO : OnePair G a b) (hS : Sys G a b Mm CP) {d q : ℕ}
    {W : Fin n → Hyperreal} (hW : CP d W) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hn : 2 * d < n)
    (hn4 : W a = 0 ∨ W b = 0 ∨ W a = W b ∨ 4 * d < n)
    (hq : ∀ e < q, mx G Mm e a = 0 ∧ mx G Mm e b = 0)
    (h0 : ∀ i, i ≠ a → i ≠ b → W i = 0 ∨ ∀ e, mx G Mm e i = 0) :
    ((W a = 0 ∨ ∀ j, Mm a j = 0) ∧ (W b = 0 ∨ ∀ j, Mm b j = 0)) ∨
      (W a = W b ∧ ∀ j, Mm a j + Mm b j = 0) := by
  have hab := hO.1
  have haa : Mm a a = 0 := hS.diag a
  have hbb : Mm b b = 0 := hS.diag b
  have hab0 : Mm a b = 0 := hS.ab
  have hba0 : Mm b a = 0 := by rw [hS.sym]; exact hab0
  have hsa : ∀ j, |Mm a j| ≤ 1 := by
    intro j
    rcases hS.cases a j with h | h | h <;> rw [h] <;> decide
  have hsb : ∀ j, |Mm b j| ≤ 1 := by
    intro j
    rcases hS.cases b j with h | h | h <;> rw [h] <;> decide
  have m1 : ∀ e, d + e + 1 < n → W a * mx G Mm e a + W b * mx G Mm e b = 0 :=
    fun e he => pairS_moment hO hS hW h0 e he
  have h0' : ∀ i, i ≠ a → i ≠ b → W i * W i = 0 ∨ ∀ e, mx G Mm e i = 0 := by
    intro i hia hib
    rcases h0 i hia hib with h | h
    · exact Or.inl (by rw [h]; ring)
    · exact Or.inr h
  have m2 : ∀ e, d + d + e + 1 < n →
      W a * W a * mx G Mm e a + W b * W b * mx G Mm e b = 0 :=
    fun e he => pairS_moment hO hS (hS.mul hW hW) h0' e he
  have rowa : ∀ N : ℕ, n ≤ 2 * N + 3 → (∀ e ≤ N, mx G Mm e a = 0) → ∀ j, Mm a j = 0 := by
    intro N hN h j
    exact congrFun (sign_row_zero hO (fun j => Mm a j) haa hab0 hsa N hN h) j
  have rowb : ∀ N : ℕ, n ≤ 2 * N + 3 → (∀ e ≤ N, mx G Mm e b = 0) → ∀ j, Mm b j = 0 := by
    intro N hN h j
    exact congrFun (sign_row_zero hO (fun j => Mm b j) hba0 hbb hsb N hN h) j
  by_cases ha : W a = 0
  · by_cases hb : W b = 0
    · exact Or.inl ⟨Or.inl ha, Or.inl hb⟩
    · refine Or.inl ⟨Or.inl ha, Or.inr (rowb (n - d - 2) (by omega) fun e he => ?_)⟩
      have h1 := m1 e (by omega)
      rw [ha, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hb
  by_cases hb : W b = 0
  · refine Or.inl ⟨Or.inr (rowa (n - d - 2) (by omega) fun e he => ?_), Or.inl hb⟩
    have h1 := m1 e (by omega)
    rw [hb, zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha
  by_cases hWab : W a = W b
  ·
    set N : ℕ := n - d - 2 with hN
    have hsum : ∀ e ≤ N, mx G Mm e a + mx G Mm e b = 0 := by
      intro e he
      have h1 := m1 e (by omega)
      rw [← hWab, ← mul_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha
    set cb : Fin n → ℤ := fun j => Mm a j + Mm b j with hcb
    set dl : Fin n → ℤ := fun j => Mm a j - Mm b j with hdl
    have hcbm : ∀ e ≤ N, ∑ j, (cb j : Hyperreal) * xs G j ^ e = 0 := by
      intro e he
      rw [← hsum e he]
      simp only [mx, hcb, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rcases weight_pair hO cb (by simp [hcb, haa, hba0]) (by simp [hcb, hab0, hbb]) N hcbm
      with h1 | h1
    · exact Or.inr ⟨hWab, fun j => congrFun h1 j⟩
    · have hdlm : ∀ e ≤ q - 1, ∑ j, (dl j : Hyperreal) * xs G j ^ e = 0 := by
        intro e he
        have h2 := hq e (by omega)
        have h3 : ∑ j, (dl j : Hyperreal) * xs G j ^ e = mx G Mm e a - mx G Mm e b := by
          simp only [mx, hdl, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
        rw [h3, h2.1, h2.2, sub_zero]
      have hpt : ∀ j, |cb j| + |dl j| ≤ 2 := by
        intro j
        simp only [hcb, hdl]
        rcases hS.cases a j with h | h | h <;> rcases hS.cases b j with h' | h' | h' <;>
          rw [h, h'] <;> decide
      have hbd := sum_bound_pair hab (fun j => |cb j| + |dl j|) 2
        (by simp [hcb, hdl, haa, hba0]) (by simp [hcb, hdl, hab0, hbb]) hpt
      rw [Finset.sum_add_distrib] at hbd
      have hNc : ((N : ℕ) : ℤ) = (n : ℤ) - d - 2 := by omega
      have hdl0 : dl = 0 := by
        rcases weight_pair hO dl (by simp [hdl, haa, hba0]) (by simp [hdl, hab0, hbb]) (q - 1)
          hdlm with h2 | h2
        · exact h2
        · exfalso
          have hqc : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          have hdqc : (d : ℤ) ≤ q := by exact_mod_cast hdq
          rw [hqc] at h2
          rw [hNc] at h1
          linarith
      have heq : ∀ j, Mm a j = Mm b j := by
        intro j
        have h2 := congrFun hdl0 j
        simp only [hdl, Pi.zero_apply] at h2
        linarith
      have hza : ∀ e ≤ N, mx G Mm e a = 0 := by
        intro e he
        have h2 := hsum e he
        have h3 : mx G Mm e b = mx G Mm e a := by
          simp only [mx]
          exact Finset.sum_congr rfl fun j _ => by rw [heq j]
        rw [h3] at h2
        linarith
      have hra := rowa N (by omega) hza
      exact Or.inl ⟨Or.inr hra, Or.inr fun j => by rw [← heq j]; exact hra j⟩
  ·
    have hn4' : 4 * d < n := by
      rcases hn4 with h | h | h | h
      · exact absurd h ha
      · exact absurd h hb
      · exact absurd h hWab
      · exact h
    have hboth : ∀ e ≤ n - 2 * d - 2, mx G Mm e a = 0 ∧ mx G Mm e b = 0 := by
      intro e he
      have h1 := m1 e (by omega)
      have h2 := m2 e (by omega)
      have h3 : W a * (W a - W b) * mx G Mm e a = 0 := by linear_combination h2 - W b * h1
      have h4 : W b * (W b - W a) * mx G Mm e b = 0 := by linear_combination h2 - W a * h1
      have h5 : W a - W b ≠ 0 := sub_ne_zero.mpr hWab
      have h6 : W b - W a ≠ 0 := sub_ne_zero.mpr (Ne.symm hWab)
      exact ⟨(mul_eq_zero.mp h3).resolve_left (mul_ne_zero ha h5),
        (mul_eq_zero.mp h4).resolve_left (mul_ne_zero hb h6)⟩
    exact Or.inl ⟨Or.inr (rowa (n - 2 * d - 2) (by omega) fun e he => (hboth e he).1),
      Or.inr (rowb (n - 2 * d - 2) (by omega) fun e he => (hboth e he).2)⟩
theorem singleS_core (hO : OnePair G a b) (hS : Sys G a b Mm CP) {i : Fin n} (hia : i ≠ a)
    (hib : i ≠ b) {d : ℕ} (hn : 2 * d + 1 < n)
    (hmom : ∀ e, d + e + 1 < n → mx G Mm e i = 0) :
    (∀ l, l ≠ a → l ≠ b → Mm i l = 0) ∧ Mm i a + Mm i b = 0 := by
  have hab := hO.1
  have hx := xs_pair hO
  set w : Fin n → ℤ := fun j =>
    if j = a then Mm i a + Mm i b else if j = b then 0 else Mm i j with hw
  have hwa : w a = Mm i a + Mm i b := by simp [hw]
  have hwb : w b = 0 := by simp [hw, hab.symm]
  have hwo : ∀ j, j ≠ a → j ≠ b → w j = Mm i j := by
    intro j h1 h2
    simp [hw, h1, h2]
  have hwm : ∀ e, ∑ j, (w j : Hyperreal) * xs G j ^ e = mx G Mm e i := by
    intro e
    rw [← sub_eq_zero]
    simp only [mx, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [Fintype.sum_eq_add a b hab]
    · rw [hwa, hwb, ← hx]
      push_cast
      ring
    · intro j hj
      rw [hwo j hj.1 hj.2, sub_self, zero_mul]
  have hbd : ∑ j, |w j| ≤ (n : ℤ) - 1 := by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        |w j| ≤ 1 + (if j = a then 1 else 0) - (if j = b then 1 else 0)
          - (if j = i then 1 else 0) := by
      intro j _
      by_cases h1 : j = a
      · subst h1
        rw [hwa]
        simp only [ite_true, hab, Ne.symm hia, ite_false]
        rcases hS.cases i j with h | h | h <;> rcases hS.cases i b with h' | h' | h' <;>
          rw [h, h'] <;> decide
      · by_cases h2 : j = b
        · subst h2
          rw [hwb]
          simp [h1, Ne.symm hib]
        · rw [hwo j h1 h2]
          by_cases h3 : j = i
          · subst h3
            simp [h1, h2, hS.diag]
          · simp only [h1, h2, h3, ite_false]
            rcases hS.cases i j with h | h | h <;> rw [h] <;> decide
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      nsmul_eq_mul]
    ring
  have hw0 : w = 0 := by
    rcases weight_fold hO w hwb (n - d - 2) (fun e he => by rw [hwm e]; exact hmom e (by omega))
      with h1 | h1
    · exact h1
    · exfalso
      have hNc : ((n - d - 2 : ℕ) : ℤ) = (n : ℤ) - d - 2 := by omega
      rw [hNc] at h1
      have h2 : (2 * d + 1 : ℤ) < n := by exact_mod_cast hn
      linarith
  refine ⟨fun l hla hlb => ?_, ?_⟩
  · rw [← hwo l hla hlb, hw0]; rfl
  · rw [← hwa, hw0]; rfl
theorem singleS_removal (hO : OnePair G a b) (hS : Sys G a b Mm CP) {i : Fin n} (hia : i ≠ a)
    (hib : i ≠ b) {d : ℕ} {U : Fin n → Hyperreal} (hU : CP d U) (hn : 2 * d + 1 < n)
    (h0 : ∀ l, l ≠ i → U l = 0 ∨ ∀ e, mx G Mm e l = 0) (hUi : U i ≠ 0) :
    (∀ l, l ≠ a → l ≠ b → Mm i l = 0) ∧ Mm i a + Mm i b = 0 := by
  have hab := hO.1
  have hx := xs_pair hO
  have hmom : ∀ e, d + e + 1 < n → mx G Mm e i = 0 := by
    intro e he
    rcases e with _ | e
    · exact hS.m0 i
    have h1 := hS.pairing hU (cp_pow hS e) (by omega)
    have h2 : ∀ l, ∑ j, xs G l * U l * (Mm l j : Hyperreal) * (xs G j * xs G j ^ e)
        = xs G l * (U l * mx G Mm (e + 1) l) := by
      intro l
      simp only [mx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun l _ => h2 l, Fintype.sum_eq_single i] at h1
    · rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 (xs_pos G i).ne'
      · exact (mul_eq_zero.mp h3).resolve_left hUi
    · intro l hl
      rcases h0 l hl with h | h
      · rw [h]; ring
      · rw [h]; ring
  exact singleS_core hO hS hia hib hn hmom
theorem pairS_one (hO : OnePair G a b) (hS : Sys G a b Mm CP) (ha0 : ∀ j, Mm a j = 0) {d : ℕ}
    {W : Fin n → Hyperreal} (hW : CP d W) (hn : 2 * d < n)
    (h0 : ∀ i, i ≠ a → i ≠ b → W i = 0 ∨ ∀ e, mx G Mm e i = 0) :
    W b = 0 ∨ ∀ j, Mm b j = 0 := by
  by_cases hb : W b = 0
  · exact Or.inl hb
  right
  have hba0 : Mm b a = 0 := by rw [hS.sym]; exact hS.ab
  have hsb : ∀ j, |Mm b j| ≤ 1 := by
    intro j
    rcases hS.cases b j with h | h | h <;> rw [h] <;> decide
  have hma : ∀ e, mx G Mm e a = 0 := fun e => by
    simp only [mx, ha0]
    simp
  have hn2 : 2 ≤ n := by
    by_contra h
    exact hO.1 (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  intro j
  refine congrFun (sign_row_zero hO (fun j => Mm b j) hba0 (hS.diag b) hsb (n - d - 2)
    (by omega) fun e he => ?_) j
  have h1 := pairS_moment hO hS hW h0 e (by omega)
  rw [hma e, mul_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left hb
lemma uG_zero (G : SimpleGraph (Fin n)) (i : Fin n) : uG G 0 i = ((wc G 1 i : ℤ) : Hyperreal) := by
  simp only [uG, pow_zero, mul_one, wc, Int.cast_sum, aE_intCast]
theorem swap_step (hO : OnePair G a b) (hS : Sys G a b Mm CP) (Mt : Fin n → Fin n → ℤ)
    (ht : ∀ e i, mx G Mt e i =
      mx G Mm e (Equiv.swap a b i) + (uG G e i - uG G e (Equiv.swap a b i)))
    (hsq : ∀ e, 1 ≤ e → 2 * e + 2 ≤ n →
      ∑ i, xs G i * uG G e i ^ 2 = ∑ i, xs G i * (uG G e i - mx G Mm e i) ^ 2)
    (e1 : ℕ) (hlow : ∀ e < e1, ∀ i, mx G Mm e i = 0)
    (hoff : ∀ i, i ≠ a → i ≠ b → mx G Mm e1 i = 0) (hg : mx G Mm e1 a ≠ 0)
    (hbud : 2 * e1 + 2 ≤ n) : ∀ e ≤ e1, ∀ i, mx G Mt e i = 0 := by
  have hab := hO.1
  have hx := xs_pair hO
  have hsa : Equiv.swap a b a = b := Equiv.swap_apply_left a b
  have hsb : Equiv.swap a b b = a := Equiv.swap_apply_right a b
  have hso : ∀ i, i ≠ a → i ≠ b → Equiv.swap a b i = i := fun i h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have he1 : 1 ≤ e1 := by
    rcases Nat.eq_zero_or_pos e1 with h | h
    · exact absurd (hS.m0 a) (by rw [h] at hg; exact hg)
    · exact h
  have hsymu : ∀ e < e1, uG G e a = uG G e b := by
    intro e he
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, uG_zero, uG_zero, hO.2.1 1]
    · exact antiS hO hS e1 hoff hg (cp_uG hS e h (hlow e he)) (by omega)
  have hsum : mx G Mm e1 a + mx G Mm e1 b = 0 := by
    have h1 := pairS_moment_at hO hS hS.one e1
      (fun i hia hib => by rw [hoff i hia hib, mul_zero]) (by omega)
    simpa using h1
  have hgd : mx G Mm e1 a = uG G e1 a - uG G e1 b := by
    have h1 := hsq e1 he1 hbud
    have h2 : ∑ i, xs G i * ((uG G e1 i - mx G Mm e1 i) ^ 2 - uG G e1 i ^ 2) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h1, sub_self]
    rw [Fintype.sum_eq_add a b hab] at h2
    · have hb : mx G Mm e1 b = -mx G Mm e1 a := by linear_combination hsum
      rw [hb, ← hx] at h2
      have h3 : xs G a * (2 * mx G Mm e1 a) * (mx G Mm e1 a - (uG G e1 a - uG G e1 b)) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 (xs_pos G a).ne'
        · exact absurd (by linarith : mx G Mm e1 a = 0) hg
      · exact sub_eq_zero.mp h4
    · intro i hi
      rw [hoff i hi.1 hi.2, sub_zero, sub_self, mul_zero]
  intro e he i
  rw [ht e i]
  rcases Nat.lt_or_ge e e1 with hlt | hge
  · rw [hlow e hlt]
    by_cases hia : i = a
    · rw [hia, hsa, hsymu e hlt]; ring
    · by_cases hib : i = b
      · rw [hib, hsb, hsymu e hlt]; ring
      · rw [hso i hia hib]; ring
  · have hee : e = e1 := le_antisymm he hge
    rw [hee]
    by_cases hia : i = a
    · rw [hia, hsa]; linear_combination hsum - hgd
    · by_cases hib : i = b
      · rw [hib, hsb]; linear_combination hgd
      · rw [hso i hia hib, hoff i hia hib]; ring
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma mx_dM (G H : SimpleGraph (Fin n)) : mx G (dM G H) = mxp G H := rfl
lemma dM_castH (G H : SimpleGraph (Fin n)) (i j : Fin n) :
    (dM G H i j : Hyperreal) = aE Hyperreal G i j - aE Hyperreal H i j := by
  simp only [dM, Int.cast_sub, aE_intCast]
def TT (G H : SimpleGraph (Fin n)) : Prop :=
  ∀ d (u u' : Fin n → Hyperreal), Prof G H d u u' → d + 2 ≤ n →
    ∑ i, xs G i * u i = ∑ i, xs H i * u' i
theorem sys_of_weak {a b : Fin n} (hx : xs G = xs H) (hT : TT G H) (hab : dM G H a b = 0)
    (hm0 : ∀ i, mx G (dM G H) 0 i = 0) (hm1 : ∀ i, mx G (dM G H) 1 i = 0) :
    Sys G a b (dM G H) (CProf G H) := by
  refine ⟨dM_symm G H, dM_self G H, dM_cases G H, hab, hm0, hm1, Prof.one G H, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro d W hW
    have h1 := Prof.mulx hW
    rwa [← hx] at h1
  · intro d e U W hU hW
    exact Prof.mul hU hW
  · intro d U W c hU hW
    exact Prof.lin hU hW c
  · intro d e U hde hU
    exact Prof.mono hU hde
  · intro dU dV U V hU hV hd
    have h1 := hT _ _ _ (Prof.mul hU (Prof.adj hV)) (by omega)
    rw [← hx] at h1
    simp only [dM_castH]
    have h3 : ∀ i, ∑ j, xs G i * U i * (aE Hyperreal G i j - aE Hyperreal H i j) * (xs G j * V j)
        = xs G i * (U i * ∑ j, aE Hyperreal G i j * (xs G j * V j))
          - xs G i * (U i * ∑ j, aE Hyperreal H i j * (xs G j * V j)) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h3, Finset.sum_sub_distrib]
    rw [h1, sub_self]
  · intro d U hU h0
    have h1 := Prof.adj hU
    rw [← hx] at h1
    have h2 : (fun i => ∑ j, aE Hyperreal H i j * (xs G j * U j))
        = fun i => ∑ j, aE Hyperreal G i j * (xs G j * U j) := by
      funext i
      have h3 := h0 i
      simp only [dM_castH, sub_mul, Finset.sum_sub_distrib] at h3
      linear_combination -h3
    rwa [h2] at h1
theorem sys_of_pair {a b : Fin n} (hP : Pair1 G H a b) : Sys G a b (dM G H) (CProf G H) :=
  sys_of_weak (pair_xs hP.1) (fun _ _ _ h hd => tree_total hP.1 h hd) (pair_entry hP)
    (fun i => congrFun (pair_mxp_low hP.1).1 i) (fun i => congrFun (pair_mxp_low hP.1).2 i)
def swapG (H : SimpleGraph (Fin n)) (a b : Fin n) : SimpleGraph (Fin n) :=
  H.comap (Equiv.swap a b)
lemma aE_swapG {R : Type*} [Zero R] [One R] (H : SimpleGraph (Fin n)) (a b i j : Fin n) :
    aE R (swapG H a b) i j = aE R H (Equiv.swap a b i) (Equiv.swap a b j) := by
  unfold aE swapG
  simp only [SimpleGraph.comap_adj]
lemma xs_swapG (H : SimpleGraph (Fin n)) (a b i : Fin n) :
    xs (swapG H a b) i = xs H (Equiv.swap a b i) := by
  have h1 : IsWalkVec (swapG H a b) Hyperreal.omega (fun i => xs H (Equiv.swap a b i)) := by
    intro v
    rw [xs_isWalkVec H (Equiv.swap a b v)]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap a b)]
    exact Finset.sum_congr rfl fun u _ => by rw [aE_swapG]
  have h2 := walk_unique (xs_isWalkVec (swapG H a b)) h1 (by
    have := natCast_lt_omega (Fintype.card (Fin n)); exact this)
  exact congrFun h2 i
lemma xs_swap_inv {a b : Fin n} (hO : OnePair G a b) (i : Fin n) :
    xs G (Equiv.swap a b i) = xs G i := by
  by_cases hia : i = a
  · rw [hia, Equiv.swap_apply_left, xs_pair hO]
  · by_cases hib : i = b
    · rw [hib, Equiv.swap_apply_right, xs_pair hO]
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
lemma prof_swap (G H : SimpleGraph (Fin n)) (a b : Fin n) {d : ℕ} {u u' : Fin n → Hyperreal}
    (h : Prof G (swapG H a b) d u u') : Prof G H d u (fun i => u' (Equiv.swap a b i)) := by
  refine h (fun d u u' => Prof G H d u (fun i => u' (Equiv.swap a b i))) (Prof.one G H) ?_ ?_ ?_
    ?_ ?_
  · intro d u u' hu
    have h1 := Prof.mulx hu
    convert h1 using 2
    simp only [xs_swapG, Equiv.swap_apply_self]
  · intro d e u u' v v' hu hv
    exact Prof.mul hu hv
  · intro d u u' hu
    have h1 := Prof.adj hu
    convert h1 using 2
    rw [← Equiv.sum_comp (Equiv.swap a b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [aE_swapG, xs_swapG, Equiv.swap_apply_self]
  · intro d u u' v v' c hu hv
    exact Prof.lin hu hv c
  · intro d e u u' hde hu
    exact Prof.mono hu hde
lemma uG_low_swap {a b : Fin n} (hO : OnePair G a b) (e : ℕ) (he : e ≤ 1) (i : Fin n) :
    uG G e (Equiv.swap a b i) = uG G e i := by
  have h1 : ∀ v, uG G 1 v = Hyperreal.omega * xs G v - 1 := by
    intro v
    rw [xs_isWalkVec G v]
    simp only [uG, pow_one]
    ring
  have h0 : uG G 0 a = uG G 0 b := by rw [uG_zero, uG_zero, hO.2.1 1]
  by_cases hia : i = a
  · rw [hia, Equiv.swap_apply_left]
    interval_cases e
    · exact h0.symm
    · rw [h1, h1, xs_pair hO]
  · by_cases hib : i = b
    · rw [hib, Equiv.swap_apply_right]
      interval_cases e
      · exact h0
      · rw [h1, h1, xs_pair hO]
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
lemma mx_swap {a b : Fin n} (hO : OnePair G a b) (H : SimpleGraph (Fin n)) (e : ℕ) (i : Fin n) :
    mx G (dM G (swapG H a b)) e i
      = mx G (dM G H) e (Equiv.swap a b i) + (uG G e i - uG G e (Equiv.swap a b i)) := by
  have h1 : mx G (dM G (swapG H a b)) e i
      = uG G e i - ∑ j, aE Hyperreal H (Equiv.swap a b i) j * xs G j ^ e := by
    simp only [mx, uG, dM_castH, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap a b)
      (fun j => aE Hyperreal H (Equiv.swap a b i) j * xs G j ^ e)]
    exact Finset.sum_congr rfl fun j _ => by rw [aE_swapG, xs_swap_inv hO]
  rw [h1]
  simp only [mx, uG, dM_castH, sub_mul, Finset.sum_sub_distrib]
  ring
lemma mx_swap' {a b : Fin n} (hO : OnePair G a b) (H : SimpleGraph (Fin n)) (e : ℕ) (i : Fin n) :
    mx G (dM G H) e i
      = mx G (dM G (swapG H a b)) e (Equiv.swap a b i)
        + (uG G e i - uG G e (Equiv.swap a b i)) := by
  rw [mx_swap hO H e (Equiv.swap a b i), Equiv.swap_apply_self]
  ring
theorem sys_swap {a b : Fin n} (hP : Pair1 G H a b) :
    Sys G a b (dM G (swapG H a b)) (CProf G (swapG H a b)) := by
  have hO := hP.2
  have hx : xs G = xs (swapG H a b) := by
    funext i
    rw [xs_swapG, ← pair_xs hP.1, xs_swap_inv hO]
  refine sys_of_weak hx ?_ ?_ ?_ ?_
  · intro d u u' h hd
    have h1 := tree_total hP.1 (prof_swap G H a b h) hd
    rw [h1, ← Equiv.sum_comp (Equiv.swap a b)]
    exact Finset.sum_congr rfl fun i _ => by rw [xs_swapG, Equiv.swap_apply_self]
  · have h1 := pair_entry hP
    have h3 : aE ℤ H b a = aE ℤ H a b := by
      unfold aE
      simp only [H.adj_comm b a]
    simp only [dM, aE_swapG, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 ⊢
    rw [h3]; exact h1
  · intro i
    rw [mx_swap hO, uG_low_swap hO 0 (by norm_num), mx_dM, (pair_mxp_low hP.1).1]
    simp
  · intro i
    rw [mx_swap hO, uG_low_swap hO 1 le_rfl, mx_dM, (pair_mxp_low hP.1).2]
    simp
theorem fold_swap (G H : SimpleGraph (Fin n)) (a b : Fin n) :
    (∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G (swapG H a b) i l = dM G H i l) ∧
    (∀ i, i ≠ a → i ≠ b →
      dM G (swapG H a b) i a + dM G (swapG H a b) i b = dM G H i a + dM G H i b) ∧
    (∀ i, i ≠ a → i ≠ b →
      dM G (swapG H a b) a i + dM G (swapG H a b) b i = dM G H a i + dM G H b i) := by
  refine ⟨fun i l hia hib hla hlb => ?_, fun i hia hib => ?_, fun i hia hib => ?_⟩
  · simp only [dM, aE_swapG, Equiv.swap_apply_of_ne_of_ne hia hib,
      Equiv.swap_apply_of_ne_of_ne hla hlb]
  · simp only [dM, aE_swapG, Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  · simp only [dM, aE_swapG, Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
lemma sq_total (hx : xs G = xs H) (hT : TT G H) (e : ℕ) (he : 1 ≤ e) (hbud : 2 * e + 2 ≤ n) :
    ∑ i, xs G i * uG G e i ^ 2 = ∑ i, xs G i * (uG G e i - mx G (dM G H) e i) ^ 2 := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hpow : ∀ f : ℕ, Prof G H f (fun i => xs G i ^ f) (fun i => xs G i ^ f) := by
    intro f
    induction f with
    | zero => simpa using Prof.one G H
    | succ f ih =>
      have h1 := Prof.mulx ih
      rw [← hx] at h1
      simpa only [pow_succ'] using h1
  have h1 := Prof.adj (hpow e)
  have h2 := hT _ _ _ (Prof.mul h1 h1) (by omega)
  rw [← hx] at h2
  have h3 : ∀ i, ∑ j, aE Hyperreal G i j * (xs G j * xs G j ^ e) = uG G (e + 1) i := fun i =>
    Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  have h4 : ∀ i, ∑ j, aE Hyperreal H i j * (xs G j * xs G j ^ e)
      = uG G (e + 1) i - mx G (dM G H) (e + 1) i := by
    intro i
    simp only [mx, uG, dM_castH, sub_mul, Finset.sum_sub_distrib]
    rw [sub_sub_cancel]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  simp only [h3, h4] at h2
  simpa only [sq] using h2
lemma anti_budget {a b : Fin n} {Mm : Fin n → Fin n → ℤ} {CP : ℕ → (Fin n → Hyperreal) → Prop}
    (hO : OnePair G a b) (hS : Sys G a b Mm CP) (e1 : ℕ)
    (hlow : ∀ e < e1, ∀ i, mx G Mm e i = 0) (hg : mx G Mm e1 a ≠ 0) : 2 * e1 + 2 ≤ n := by
  by_contra hlt
  have he1 : 1 ≤ e1 := by
    rcases Nat.eq_zero_or_pos e1 with h | h
    · exact absurd (hS.m0 a) (by rw [h] at hg; exact hg)
    · exact h
  have hsa : ∀ j, |Mm a j| ≤ 1 := by
    intro j
    rcases hS.cases a j with h | h | h <;> rw [h] <;> decide
  have h1 := sign_row_zero hO (fun j => Mm a j) (hS.diag a) hS.ab hsa (e1 - 1) (by omega)
    (fun e he => hlow e (by omega) a)
  apply hg
  simp only [mx]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show Mm a j = 0 from congrFun h1 j]
  simp
theorem normalise {a b : Fin n} (hP : Pair1 G H a b) :
    ∃ H' : SimpleGraph (Fin n), (H' = H ∨ H' = swapG H a b) ∧
      Sys G a b (dM G H') (CProf G H') ∧
      ∀ e1, (∀ e < e1, ∀ i, mx G (dM G H') e i = 0) → (∃ i, mx G (dM G H') e1 i ≠ 0) →
        ((∃ i, i ≠ a ∧ i ≠ b ∧ mx G (dM G H') e1 i ≠ 0) ∨
          mx G (dM G H') e1 a + mx G (dM G H') e1 b ≠ 0) := by
  have hO := hP.2
  have hS := sys_of_pair hP
  have hS' := sys_swap hP
  have hx := pair_xs hP.1
  have hx' : xs G = xs (swapG H a b) := by
    funext i
    rw [xs_swapG, ← pair_xs hP.1, xs_swap_inv hO]
  have hT : TT G H := fun _ _ _ h hd => tree_total hP.1 h hd
  have hT' : TT G (swapG H a b) := by
    intro d u u' h hd
    have h1 := tree_total hP.1 (prof_swap G H a b h) hd
    rw [h1, ← Equiv.sum_comp (Equiv.swap a b)]
    exact Finset.sum_congr rfl fun i _ => by rw [xs_swapG, Equiv.swap_apply_self]
  have hanti : ∀ (Mm : Fin n → Fin n → ℤ) (e1 : ℕ), (∃ i, mx G Mm e1 i ≠ 0) →
      ¬ ((∃ i, i ≠ a ∧ i ≠ b ∧ mx G Mm e1 i ≠ 0) ∨ mx G Mm e1 a + mx G Mm e1 b ≠ 0) →
      (∀ i, i ≠ a → i ≠ b → mx G Mm e1 i = 0) ∧ mx G Mm e1 a ≠ 0 := by
    intro Mm e1 hex hno
    push Not at hno
    refine ⟨fun i hia hib => hno.1 i hia hib, fun h0 => ?_⟩
    obtain ⟨i, hi⟩ := hex
    by_cases hia : i = a
    · exact hi (hia ▸ h0)
    · by_cases hib : i = b
      · have h2 := hno.2
        rw [h0, zero_add] at h2
        exact hi (hib ▸ h2)
      · exact hi (hno.1 i hia hib)
  by_cases hA : ∃ e1, (∀ e < e1, ∀ i, mx G (dM G H) e i = 0) ∧ (∃ i, mx G (dM G H) e1 i ≠ 0) ∧
      ¬ ((∃ i, i ≠ a ∧ i ≠ b ∧ mx G (dM G H) e1 i ≠ 0) ∨
        mx G (dM G H) e1 a + mx G (dM G H) e1 b ≠ 0)
  · obtain ⟨e1, hlow, hex, hno⟩ := hA
    obtain ⟨hoff, hg⟩ := hanti _ e1 hex hno
    have hbud := anti_budget hO hS e1 hlow hg
    have hkill := swap_step hO hS (dM G (swapG H a b)) (mx_swap hO H)
      (fun e he hb => sq_total hx hT e he hb) e1 hlow hoff hg hbud
    refine ⟨swapG H a b, Or.inr rfl, hS', fun e2 hlow2 hex2 => ?_⟩
    by_contra hno2
    obtain ⟨hoff2, hg2⟩ := hanti _ e2 hex2 hno2
    have he12 : e1 < e2 := by
      by_contra hle
      obtain ⟨i, hi⟩ := hex2
      exact hi (hkill e2 (by omega) i)
    have hbud2 := anti_budget hO hS' e2 hlow2 hg2
    have hkill2 := swap_step hO hS' (dM G H) (mx_swap' hO H)
      (fun e he hb => sq_total hx' hT' e he hb) e2 hlow2 hoff2 hg2 hbud2
    obtain ⟨i, hi⟩ := hex
    exact hi (hkill2 e1 he12.le i)
  · refine ⟨H, Or.inl rfl, hS, fun e1 hlow hex => ?_⟩
    by_contra hno
    exact hA ⟨e1, hlow, hex, hno⟩
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n} {p : ℕ}
def vis (a b : Fin n) (Mm : Fin n → Fin n → ℤ) (i : Fin n) : Prop :=
  (∃ l, l ≠ a ∧ l ≠ b ∧ Mm i l ≠ 0) ∨ Mm i a + Mm i b ≠ 0
noncomputable def T0 (a b : Fin n) (Mm : Fin n → Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ≠ a ∧ i ≠ b ∧ vis a b Mm i
def NPair (G H : SimpleGraph (Fin n)) (a b : Fin n) (p : ℕ) : Prop :=
  OnePair G a b ∧ xs G = xs H ∧ TT G H ∧ dM G H a b = 0 ∧ 3 ≤ p ∧
  (∀ e < p, ∀ i, mx G (dM G H) e i = 0) ∧
  ((∃ i, i ≠ a ∧ i ≠ b ∧ mx G (dM G H) p i ≠ 0) ∨
    mx G (dM G H) p a + mx G (dM G H) p b ≠ 0)
theorem NPair.sys (hN : NPair G H a b p) : Sys G a b (dM G H) (CProf G H) := by
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  exact sys_of_weak hx hT hab0 (hlow 0 (by omega)) (hlow 1 (by omega))
lemma T0_not_a (a b : Fin n) (Mm : Fin n → Fin n → ℤ) : a ∉ T0 a b Mm :=
  fun h => (Finset.mem_filter.mp h).2.1 rfl
lemma T0_not_b (a b : Fin n) (Mm : Fin n → Fin n → ℤ) : b ∉ T0 a b Mm :=
  fun h => (Finset.mem_filter.mp h).2.2.1 rfl
lemma T0_ne_a {a b : Fin n} {Mm : Fin n → Fin n → ℤ} {i : Fin n} (h : i ∈ T0 a b Mm) : i ≠ a :=
  (Finset.mem_filter.mp h).2.1
lemma T0_ne_b {a b : Fin n} {Mm : Fin n → Fin n → ℤ} {i : Fin n} (h : i ∈ T0 a b Mm) : i ≠ b :=
  (Finset.mem_filter.mp h).2.2.1
lemma N_ne_b {a b : Fin n} (hab : a ≠ b) {Mm : Fin n → Fin n → ℤ} {i : Fin n}
    (h : i ∈ insert a (T0 a b Mm)) : i ≠ b := by
  rcases Finset.mem_insert.mp h with h1 | h1
  · rw [h1]; exact hab
  · exact T0_ne_b h1
lemma T0_card_le (hab : a ≠ b) (Mm : Fin n → Fin n → ℤ) : (T0 a b Mm).card + 2 ≤ n := by
  have h1 : (insert a (insert b (T0 a b Mm))).card ≤ n := by
    simpa using Finset.card_le_univ (insert a (insert b (T0 a b Mm)))
  rw [Finset.card_insert_of_notMem (by simp [hab, T0_not_a]),
    Finset.card_insert_of_notMem (T0_not_b a b Mm)] at h1
  omega
lemma mx_invis (hO : OnePair G a b) (Mm : Fin n → Fin n → ℤ) (e : ℕ) (i : Fin n) (hia : i ≠ a)
    (hib : i ≠ b) (hi : i ∉ T0 a b Mm) : mx G Mm e i = 0 := by
  refine mx_fold_zero hO Mm i ?_ ?_ e
  · intro l hla hlb
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, Or.inl ⟨l, hla, hlb, h⟩⟩)
  · by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, Or.inr h⟩)
lemma xs_inj_off (hO : OnePair G a b) {i j : Fin n} (hi : i ≠ b) (hj : j ≠ b)
    (h : xs G i = xs G j) : i = j := by
  by_contra hne
  exact xs_ne hO hne (fun h1 => hj h1.2) (fun h1 => hi h1.1) h
lemma sum_nodes (hab : a ≠ b) (Mm : Fin n → Fin n → ℤ) (F : Fin n → Hyperreal)
    (hF : ∀ i, i ≠ a → i ≠ b → i ∉ T0 a b Mm → F i = 0) :
    ∑ i, F i = ∑ i ∈ insert a (T0 a b Mm), (if i = a then F a + F b else F i) := by
  have haT := T0_not_a a b Mm
  have hbT := T0_not_b a b Mm
  rw [Finset.sum_insert haT, if_pos (rfl : a = a)]
  have h1 : ∑ i ∈ T0 a b Mm, (if i = a then F a + F b else F i) = ∑ i ∈ T0 a b Mm, F i :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ a := by rintro rfl; exact haT hi
      rw [if_neg hne]
  rw [h1]
  have h2 : ∑ i, F i = ∑ i ∈ insert a (insert b (T0 a b Mm)), F i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, not_or] at hi
    exact hF i hi.1 hi.2.1 hi.2.2
  rw [h2, Finset.sum_insert (by simp [hab, haT]), Finset.sum_insert hbT]
  ring
lemma prof_pow (hx : xs G = xs H) (f : ℕ) :
    Prof G H f (fun i => xs G i ^ f) (fun i => xs G i ^ f) := by
  induction f with
  | zero => simpa using Prof.one G H
  | succ f ih =>
    have h1 := Prof.mulx ih
    rw [← hx] at h1
    simpa only [pow_succ'] using h1
noncomputable def wv (G H : SimpleGraph (Fin n)) (p : ℕ) (u u' : Fin n → Hyperreal)
    (i : Fin n) : Hyperreal :=
  u i * uG G p i - u' i * (uG G p i - mx G (dM G H) p i)
noncomputable def wf (G H : SimpleGraph (Fin n)) (a b : Fin n) (p : ℕ)
    (u u' : Fin n → Hyperreal) (i : Fin n) : Hyperreal :=
  if i = a then wv G H p u u' a + wv G H p u u' b else wv G H p u u' i
lemma wv_agree (G H : SimpleGraph (Fin n)) (p : ℕ) (u u' : Fin n → Hyperreal) (i : Fin n)
    (h : u i = u' i) : wv G H p u u' i = u i * mx G (dM G H) p i := by
  rw [wv, ← h]; ring
lemma gen_mom (hx : xs G = xs H) (hT : TT G H) {d0 : ℕ} {u u' : Fin n → Hyperreal}
    (hu : Prof G H d0 u u') (j p : ℕ) (hp : 1 ≤ p) (hb : j + d0 + p + 2 ≤ n) :
    ∑ i, xs G i ^ j * (xs G i * wv G H p u u' i) = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 := hT _ _ _ (Prof.mul (Prof.mul (prof_pow hx j) hu) (Prof.adj (prof_pow hx q)))
    (by omega)
  rw [← hx] at h1
  have h3 : ∀ i, ∑ k, aE Hyperreal G i k * (xs G k * xs G k ^ q) = uG G (q + 1) i := fun i =>
    Finset.sum_congr rfl fun k _ => by rw [pow_succ']
  have h4 : ∀ i, ∑ k, aE Hyperreal H i k * (xs G k * xs G k ^ q)
      = uG G (q + 1) i - mx G (dM G H) (q + 1) i := by
    intro i
    simp only [mx, uG, dM_castH, sub_mul, Finset.sum_sub_distrib]
    rw [sub_sub_cancel]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
  simp only [h3, h4] at h1
  rw [← sub_eq_zero] at h1
  rw [← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wv]; ring
lemma fold_mom (hO : OnePair G a b) (hx : xs G = xs H) (hT : TT G H) {d0 : ℕ}
    {u u' : Fin n → Hyperreal} (hu : Prof G H d0 u u')
    (hag : ∀ i, i ≠ a → i ≠ b → u i = u' i) (j p : ℕ) (hp : 1 ≤ p)
    (hb : j + d0 + p + 2 ≤ n) :
    ∑ i ∈ insert a (T0 a b (dM G H)), (xs G i * wf G H a b p u u' i) * xs G i ^ j = 0 := by
  have h1 := gen_mom hx hT hu j p hp hb
  rw [sum_nodes hO.1 (dM G H) _ (fun i hia hib hi => by
    rw [wv_agree G H p u u' i (hag i hia hib), mx_invis hO _ p i hia hib hi]; ring)] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hia : i = a
  · rw [if_pos hia, wf, if_pos hia, hia, ← xs_pair hO]; ring
  · rw [if_neg hia, wf, if_neg hia]; ring
noncomputable def rQ (G H : SimpleGraph (Fin n)) (a b : Fin n) (p : ℕ) : ℕ :=
  (T0 a b (dM G H)).card + 1 + p - n
def IsHq (G H : SimpleGraph (Fin n)) (a b : Fin n) (p : ℕ) (Hh : Polynomial Hyperreal) : Prop :=
  Hh ≠ 0 ∧ Hh.natDegree ≤ rQ G H a b p ∧
    ((T0 a b (dM G H)).filter fun i => Hh.eval (xs G i) = 0).card + 1 ≤ rQ G H a b p ∧
    ∀ (d0 : ℕ) (u u' : Fin n → Hyperreal), Prof G H d0 u u' →
      (∀ i, i ≠ a → i ≠ b → u i = u' i) →
      ∃ Q : Polynomial Hyperreal, Q.natDegree ≤ rQ G H a b p + d0 ∧
        (∀ i ∈ T0 a b (dM G H), Q.eval (xs G i) = Hh.eval (xs G i) * u i) ∧
        (∀ c : Hyperreal, wv G H p u u' a + wv G H p u u' b
            = c * (mx G (dM G H) p a + mx G (dM G H) p b) →
          Q.eval (xs G a) = Hh.eval (xs G a) * c)
theorem exists_Hq (hN : NPair G H a b p) :
    n ≤ (T0 a b (dM G H)).card + p ∧ ∃ Hh, IsHq G H a b p Hh := by
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  have hab := hO.1
  have hxp := xs_pair hO
  have haT := T0_not_a a b (dM G H)
  have hbT := T0_not_b a b (dM G H)
  have hbN : b ∉ insert a (T0 a b (dM G H)) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hab.symm, hbT⟩
  have hcardN : (insert a (T0 a b (dM G H))).card = (T0 a b (dM G H)).card + 1 :=
    Finset.card_insert_of_notMem haT
  have hcard : Fintype.card {i // i ∈ insert a (T0 a b (dM G H))}
      = (T0 a b (dM G H)).card + 1 := by rw [Fintype.card_coe, hcardN]
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  set u : {i // i ∈ insert a (T0 a b (dM G H))} → Hyperreal := fun i => xs G i with hu
  have huinj : Function.Injective u := fun i j h =>
    Subtype.ext (xs_inj_off hO (N_ne_b hab i.2) (N_ne_b hab j.2) h)
  have hone : ∀ i, wf G H a b p (fun _ => 1) (fun _ => 1) i
      = if i = a then mx G (dM G H) p a + mx G (dM G H) p b else mx G (dM G H) p i := by
    intro i
    simp only [wf, wv]
    split_ifs <;> ring
  have hmom : ∀ j < n - p, ∑ i : {i // i ∈ insert a (T0 a b (dM G H))},
      wf G H a b p (fun _ => 1) (fun _ => 1) i * u i ^ j = 0 := by
    intro j hj
    rw [Finset.sum_coe_sort (insert a (T0 a b (dM G H)))
      (fun i => wf G H a b p (fun _ => 1) (fun _ => 1) i * xs G i ^ j)]
    rcases j with _ | j
    · have h1 : ∑ i, mx G (dM G H) p i = 0 := by
        simp only [mx]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.sum_mul]
        have h2 := hlow 0 (by omega) k
        simp only [mx, pow_zero, mul_one] at h2
        have h3 : ∑ i, (dM G H i k : Hyperreal) = ∑ i, (dM G H k i : Hyperreal) :=
          Finset.sum_congr rfl fun i _ => by rw [dM_symm]
        rw [h3, h2, zero_mul]
      rw [sum_nodes hab (dM G H) _ (fun i hia hib hi => mx_invis hO _ p i hia hib hi)] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hone, pow_zero, mul_one]
    · have h1 := fold_mom hO hx hT (Prof.one G H) (fun _ _ _ => rfl) j p (by omega) (by omega)
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]; ring
  obtain ⟨L, hL1, hL2⟩ := interp_moments u huinj
    (fun i => wf G H a b p (fun _ => 1) (fun _ => 1) i) (n - p) hmom
  rw [hcard] at hL2
  have hinv : ∀ i, i ≠ a → i ≠ b → i ∉ T0 a b (dM G H) → mx G (dM G H) p i = 0 :=
    fun i hia hib hi => mx_invis hO _ p i hia hib hi
  have hL0 : L ≠ 0 := by
    intro h0
    have hz : ∀ i ∈ insert a (T0 a b (dM G H)),
        wf G H a b p (fun _ => 1) (fun _ => 1) i = 0 := by
      intro i hi
      have h1 := hL1 ⟨i, hi⟩
      rw [h0, eval_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (@Finset.ne_of_mem_erase _ (fun a b => propDecidable (a = b))
          _ _ _ hj) (huinj h).symm)
    rcases hdef with ⟨i, hia, hib, hi⟩ | hk
    · by_cases hiT : i ∈ T0 a b (dM G H)
      · have h1 := hz i (Finset.mem_insert_of_mem hiT)
        rw [hone, if_neg hia] at h1
        exact hi h1
      · exact hi (hinv i hia hib hiT)
    · have h1 := hz a (Finset.mem_insert_self _ _)
      rw [hone, if_pos (rfl : a = a)] at h1
      exact hk h1
  have hr1 : n ≤ (T0 a b (dM G H)).card + p := by
    by_contra hlt
    apply hL0
    ext d
    rw [coeff_zero]
    exact hL2 d (by omega)
  have hLd : L.natDegree ≤ rQ G H a b p - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun d hd => hL2 d (by omega)
  refine ⟨hr1, X * L, mul_ne_zero X_ne_zero hL0, ?_, ?_, ?_⟩
  · rw [natDegree_mul X_ne_zero hL0, natDegree_X]; omega
  · have h1 : ((T0 a b (dM G H)).filter fun i => (X * L).eval (xs G i) = 0).card
        ≤ L.natDegree := by
      refine le_trans ?_ ((Multiset.toFinset_card_le L.roots).trans (card_roots' L))
      refine Finset.card_le_card_of_injOn (xs G) (fun i hi => ?_) ?_
      · have h2 := (Finset.mem_filter.mp hi).2
        rw [eval_mul, eval_X] at h2
        have h3 := (mul_eq_zero.mp h2).resolve_left (xs_pos G i).ne'
        simpa [hL0] using h3
      · intro i hi j hj h
        have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
        have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
        exact xs_inj_off hO (fun h1 => hbT (h1 ▸ hi')) (fun h1 => hbT (h1 ▸ hj')) h
    omega
  · intro d0 u1 u1' hu1 hag
    have hmomW : ∀ j < n - p - 1 - d0, ∑ i : {i // i ∈ insert a (T0 a b (dM G H))},
        (xs G i * wf G H a b p u1 u1' i) * u i ^ j = 0 := by
      intro j hj
      rw [Finset.sum_coe_sort (insert a (T0 a b (dM G H)))
        (fun i => (xs G i * wf G H a b p u1 u1' i) * xs G i ^ j)]
      exact fold_mom hO hx hT hu1 hag j p (by omega) (by omega)
    obtain ⟨Q, hQ1, hQ2⟩ := interp_moments u huinj
      (fun i => xs G i * wf G H a b p u1 u1' i) (n - p - 1 - d0) hmomW
    rw [hcard] at hQ2
    refine ⟨Q, natDegree_le_iff_coeff_eq_zero.mpr fun d hd => hQ2 d (by omega),
      fun i hi => ?_, fun c hc => ?_⟩
    · have hia : i ≠ a := fun h => haT (h ▸ hi)
      have hib : i ≠ b := fun h => hbT (h ▸ hi)
      have h1 := hQ1 ⟨i, Finset.mem_insert_of_mem hi⟩
      have h2 := hL1 ⟨i, Finset.mem_insert_of_mem hi⟩
      simp only [hu] at h1 h2
      rw [hone, if_neg hia] at h2
      rw [wf, if_neg hia, wv_agree G H p u1 u1' i (hag i hia hib)] at h1
      rw [h1, eval_mul, eval_X, h2]; ring
    · have h1 := hQ1 ⟨a, Finset.mem_insert_self _ _⟩
      have h2 := hL1 ⟨a, Finset.mem_insert_self _ _⟩
      simp only [hu] at h1 h2
      rw [hone, if_pos (rfl : a = a)] at h2
      rw [wf, if_pos (rfl : a = a), hc] at h1
      rw [h1, eval_mul, eval_X, h2]; ring
lemma cprof_Yv (hN : NPair G H a b p) : CProf G H 2 (Yv G) := by
  have hS := hN.sys
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  exact cp_uG hS 2 (by norm_num) (hlow 2 (by omega))
lemma cprof_YpowQ (hN : NPair G H a b p) (j : ℕ) :
    CProf G H (2 * j) (fun i => Yv G i ^ j) := by
  induction j with
  | zero => simpa using cprof_one G H
  | succ j ih =>
    have h := cprof_mul ih (cprof_Yv hN)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    simpa only [pow_succ] using h
theorem rat_formQ (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    (Hh : Polynomial Hyperreal) (hH : IsHq G H a b p Hh) :
    ∃ B Cc : Polynomial Hyperreal, IsCoprime B Cc ∧ Cc ≠ 0 ∧ Cc.natDegree ≤ 1 ∧
      B.natDegree ≤ 3 ∧ ∀ i ∈ T0 a b (dM G H), Hh.eval (xs G i) ≠ 0 →
        Cc.eval (xs G i) ≠ 0 ∧ Yv G i * Cc.eval (xs G i) = B.eval (xs G i) := by
  have hO := hN.1
  have hp3 := hN.2.2.2.2.1
  have hTn := T0_card_le hO.1 (dM G H)
  have hbT := T0_not_b a b (dM G H)
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  obtain ⟨B, Cc, h1, h2, h3, h4, h5⟩ := rational_form (ι := {i // i ∈ T0 a b (dM G H)})
    (fun i => xs G i)
    (fun i j h => Subtype.ext (xs_inj_off hO (T0_ne_b i.2) (T0_ne_b j.2) h))
    (fun i => Yv G i) Hh hH.1 (rQ G H a b p) hH.2.1 (by rw [Fintype.card_coe]; omega) fun j => by
      obtain ⟨Q, hQ1, hQ2, _⟩ := hH.2.2.2 (2 * j) _ _ (cprof_YpowQ hN j) (fun _ _ _ => rfl)
      exact ⟨Q, hQ1, fun i => hQ2 i i.2⟩
  exact ⟨B, Cc, h1, h2, h3, h4, fun i hi => h5 ⟨i, hi⟩⟩
theorem remove_excQ (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    (Hh : Polynomial Hyperreal) (hH : IsHq G H a b p Hh) {d : ℕ} (W : Fin n → Hyperreal)
    (hW : CProf G H d W) (hd : d + (T0 a b (dM G H)).card ≤ n + 1)
    (h0 : ∀ i ∈ T0 a b (dM G H), Hh.eval (xs G i) ≠ 0 → W i = 0) :
    ∀ i ∈ T0 a b (dM G H), W i = 0 := by
  have hS := hN.sys
  have hO := hN.1
  have hab := hO.1
  have hTn := T0_card_le hab (dM G H)
  have haT := T0_not_a a b (dM G H)
  have hbT := T0_not_b a b (dM G H)
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  intro i hi
  by_contra hWi
  have hia : i ≠ a := fun h => haT (h ▸ hi)
  have hib : i ≠ b := fun h => hbT (h ▸ hi)
  set Z := (T0 a b (dM G H)).filter fun i => Hh.eval (xs G i) = 0 with hZ
  have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨hi, by
    by_contra h
    exact hWi (h0 i hi h)⟩
  have hZc : Z.card + 1 ≤ rQ G H a b p := hH.2.2.1
  have haZ : a ∉ Z.erase i := fun h => haT (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have hsc : (insert a (Z.erase i)).card = Z.card := by
    rw [Finset.card_insert_of_notMem haZ, Finset.card_erase_add_one hiZ]
  have hV := cp_sep hS hW (insert a (Z.erase i))
  rw [hsc] at hV
  have hVi : (∏ z ∈ insert a (Z.erase i), (xs G i - xs G z)) * W i ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr fun h => ?_) hWi
    rcases Finset.mem_insert.mp hz with h1 | h1
    · rw [h1] at h
      exact hia (xs_inj_off hO hib hab h)
    · have hzT := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).1
      exact (Finset.ne_of_mem_erase h1)
        (xs_inj_off hO hib (T0_ne_b hzT) h).symm
  have hV0 : ∀ l, l ≠ i → (∏ z ∈ insert a (Z.erase i), (xs G l - xs G z)) * W l = 0 ∨
      ∀ e, mx G (dM G H) e l = 0 := by
    intro l hli
    by_cases hla : l = a
    · left
      rw [Finset.prod_eq_zero (Finset.mem_insert_self a _) (by rw [hla, sub_self]), zero_mul]
    by_cases hlb : l = b
    · left
      rw [Finset.prod_eq_zero (Finset.mem_insert_self a _)
        (by rw [hlb, ← xs_pair hO, sub_self]), zero_mul]
    by_cases hlT : l ∈ T0 a b (dM G H)
    · left
      by_cases hlZ : l ∈ Z
      · rw [Finset.prod_eq_zero (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hli, hlZ⟩))
          (sub_self _), zero_mul]
      · rw [h0 l hlT fun h => hlZ (Finset.mem_filter.mpr ⟨hlT, h⟩), mul_zero]
    · right
      exact fun e => mx_invis hO _ e l hla hlb hlT
  have h1 := singleS_removal hO hS hia hib hV (by omega) hV0 hVi
  rcases (Finset.mem_filter.mp hi).2.2.2 with ⟨l, hla, hlb, hl⟩ | h2
  · exact hl (h1.1 l hla hlb)
  · exact h2 h1.2
def PairState (Mm : Fin n → Fin n → ℤ) (a b : Fin n) (W : Fin n → Hyperreal) : Prop :=
  ((W a = 0 ∨ ∀ j, Mm a j = 0) ∧ (W b = 0 ∨ ∀ j, Mm b j = 0)) ∨
    (W a = W b ∧ ∀ j, Mm a j + Mm b j = 0)
theorem pair_stateQ (hN : NPair G H a b p) {d : ℕ} (W : Fin n → Hyperreal)
    (hW : CProf G H d W) (hd1 : 1 ≤ d) (hdp : d ≤ p) (hn : 2 * d < n)
    (hn4 : W a = 0 ∨ W b = 0 ∨ W a = W b ∨ 4 * d < n)
    (h0 : ∀ i ∈ T0 a b (dM G H), W i = 0) : PairState (dM G H) a b W := by
  have hS := hN.sys
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  refine pairS_removal hO hS hW hd1 hdp hn hn4 (fun e he => ⟨hlow e he a, hlow e he b⟩)
    (fun i hia hib => ?_)
  by_cases hi : i ∈ T0 a b (dM G H)
  · exact Or.inl (h0 i hi)
  · exact Or.inr fun e => mx_invis hO _ e i hia hib hi
def QuadOn (G H : SimpleGraph (Fin n)) (a b : Fin n) : Prop :=
  ∃ f0 f1 f2 : Hyperreal, ∀ i ∈ T0 a b (dM G H),
    Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2
def CubicOn (G H : SimpleGraph (Fin n)) (a b : Fin n) : Prop :=
  ∃ f0 f1 f2 f3 : Hyperreal, f3 ≠ 0 ∧ ∀ i ∈ T0 a b (dM G H),
    Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + f3 * xs G i ^ 3
def PoleForm (G H : SimpleGraph (Fin n)) (a b : Fin n) : Prop :=
  ∃ ρ f0 f1 f2 c : Hyperreal, c ≠ 0 ∧
    (∀ i ∈ T0 a b (dM G H), xs G i ≠ ρ ∧
      Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + c / (xs G i - ρ)) ∧
    ((∀ v, (v = a ∨ v = b) → (∃ j, dM G H v j ≠ 0) → xs G v ≠ ρ ∧
        Yv G v = f0 + f1 * xs G v + f2 * xs G v ^ 2 + c / (xs G v - ρ)) ∨
      ((xs G a - ρ) * (Yv G a - Yv G b) = 0 ∧ ∀ j, dM G H a j + dM G H b j = 0))
theorem pole_rawQ (hN : NPair G H a b p) (hn : 13 ≤ n)
    (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card) (hquad : ¬ QuadOn G H a b)
    (hcub : ¬ CubicOn G H a b) : PoleForm G H a b := by
  have hS := hN.sys
  have hO := hN.1
  have hp3 := hN.2.2.2.2.1
  have hTn := T0_card_le hO.1 (dM G H)
  obtain ⟨_, Hh, hH⟩ := exists_Hq hN
  obtain ⟨B, Cc, hcop, hC0, hCd, hBd, hrat⟩ := rat_formQ hN hcard Hh hH
  obtain ⟨c1, c0, hCe⟩ : ∃ c1 c0, Cc = C c1 * X + C c0 :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one hCd⟩
  have hCv : ∀ z, Cc.eval z = c1 * z + c0 := fun z => by rw [hCe]; simp
  have hBv : ∀ z, B.eval z = B.coeff 0 + B.coeff 1 * z + B.coeff 2 * z ^ 2 + B.coeff 3 * z ^ 3 :=
    fun z => by
      rw [eval_eq_sum_range' (show B.natDegree < 4 by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
      ring
  have hWc : CProf G H 3 (fun i => Yv G i * Cc.eval (xs G i) - B.eval (xs G i)) := by
    have h1 := cprof_one G H
    have x1 : CProf G H (0 + 1) (fun i => xs G i * 1) := hS.mulx h1
    have x2 := hS.mulx x1
    have x3 := hS.mulx x2
    have hY := cprof_Yv hN
    have hxY : CProf G H (2 + 1) (fun i => xs G i * Yv G i) := hS.mulx hY
    have k0 := cprof_mono h1 (show 0 ≤ 3 by norm_num)
    have k1 := cprof_mono x1 (show 0 + 1 ≤ 3 by norm_num)
    have k2 := cprof_mono x2 (show 0 + 1 + 1 ≤ 3 by norm_num)
    have kY := cprof_mono hY (show 2 ≤ 3 by norm_num)
    have h := cprof_lin (cprof_lin (cprof_lin (cprof_lin (cprof_lin (cprof_lin
      (cprof_lin k0 k0 (-1)) hxY c1) kY c0) k0 (-B.coeff 0)) k1 (-B.coeff 1)) k2 (-B.coeff 2))
      x3 (-B.coeff 3)
    convert h using 1
    funext i
    rw [hCv, hBv]; ring
  have hW := remove_excQ hN hcard Hh hH _ hWc (by omega) fun i hi hne => by
    rw [(hrat i hi hne).2, sub_self]
  have hPS := pair_stateQ hN _ hWc (by norm_num) hp3 (by omega)
    (Or.inr (Or.inr (Or.inr (by omega)))) hW
  have hCne : ∀ v, Yv G v * Cc.eval (xs G v) - B.eval (xs G v) = 0 → Cc.eval (xs G v) ≠ 0 := by
    intro v h1 h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    obtain ⟨s, t, hst⟩ := hcop
    have h2 := congrArg (eval (xs G v)) hst
    rw [eval_add, eval_mul, eval_mul, h0, h1, eval_one, mul_zero, mul_zero, add_zero] at h2
    exact zero_ne_one h2
  have hW' : ∀ v, Yv G v * Cc.eval (xs G v) - B.eval (xs G v) = 0 →
      Yv G v * (c1 * xs G v + c0) = B.coeff 0 + B.coeff 1 * xs G v +
        B.coeff 2 * xs G v ^ 2 + B.coeff 3 * xs G v ^ 3 := fun v hv => by
    rw [← hCv, ← hBv]; exact sub_eq_zero.mp hv
  by_cases hc1 : c1 = 0
  · exfalso
    have hc0 : c0 ≠ 0 := by
      rintro rfl
      exact hC0 (by rw [hCe, hc1]; simp)
    have hY : ∀ i ∈ T0 a b (dM G H), Yv G i = B.coeff 0 / c0 + B.coeff 1 / c0 * xs G i +
        B.coeff 2 / c0 * xs G i ^ 2 + B.coeff 3 / c0 * xs G i ^ 3 := fun i hi => by
      have h1 := hW' i (hW i hi)
      rw [hc1, zero_mul, zero_add] at h1
      field_simp
      linear_combination h1
    by_cases h3 : B.coeff 3 = 0
    · refine hquad ⟨B.coeff 0 / c0, B.coeff 1 / c0, B.coeff 2 / c0, fun i hi => ?_⟩
      rw [hY i hi, h3]; ring
    · exact hcub ⟨_, _, _, _, div_ne_zero h3 hc0, hY⟩
  · set ρ := -c0 / c1 with hρ
    have hc0 : c0 = -(c1 * ρ) := by rw [hρ]; field_simp
    have hne : ∀ v, Yv G v * Cc.eval (xs G v) - B.eval (xs G v) = 0 → xs G v - ρ ≠ 0 :=
      fun v hv h0 => hCne v hv (by rw [hCv, hc0]; linear_combination c1 * h0)
    have hY : ∀ v, Yv G v * Cc.eval (xs G v) - B.eval (xs G v) = 0 → Yv G v =
        (B.coeff 1 + B.coeff 2 * ρ + B.coeff 3 * ρ ^ 2) / c1 +
          (B.coeff 2 + B.coeff 3 * ρ) / c1 * xs G v + B.coeff 3 / c1 * xs G v ^ 2 +
            (B.eval ρ / c1) / (xs G v - ρ) := fun v hv => by
      have h1 := hW' v hv
      have h2 := hne v hv
      rw [hc0] at h1
      rw [hBv]
      field_simp
      linear_combination h1
    refine ⟨ρ, _, _, _, B.eval ρ / c1, ?_, fun i hi =>
      ⟨sub_ne_zero.mp (hne i (hW i hi)), hY i (hW i hi)⟩, ?_⟩
    · intro h0
      refine hquad ⟨(B.coeff 1 + B.coeff 2 * ρ + B.coeff 3 * ρ ^ 2) / c1,
        (B.coeff 2 + B.coeff 3 * ρ) / c1, B.coeff 3 / c1, fun i hi => ?_⟩
      rw [hY i (hW i hi), h0, zero_div, add_zero]
    · rcases hPS with ⟨ha, hb⟩ | ⟨hsym, hfold⟩
      · left
        intro v hv hrow
        have hv0 : Yv G v * Cc.eval (xs G v) - B.eval (xs G v) = 0 := by
          obtain ⟨j, hj⟩ := hrow
          rcases hv with rfl | rfl
          · exact ha.resolve_right fun h => hj (h j)
          · exact hb.resolve_right fun h => hj (h j)
        exact ⟨sub_ne_zero.mp (hne v hv0), hY v hv0⟩
      · right
        refine ⟨?_, hfold⟩
        have h1 : (Yv G a * Cc.eval (xs G a) - B.eval (xs G a))
            - (Yv G b * Cc.eval (xs G b) - B.eval (xs G b)) = 0 := sub_eq_zero.mpr hsym
        rw [← xs_pair hO, hCv, hc0] at h1
        have h2 : c1 * ((xs G a - ρ) * (Yv G a - Yv G b)) = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h2).resolve_left hc1
lemma weak_of_choice (hP : Pair1 G H a b) (H' : SimpleGraph (Fin n))
    (h : H' = H ∨ H' = swapG H a b) : xs G = xs H' ∧ TT G H' ∧ dM G H' a b = 0 := by
  have hO := hP.2
  rcases h with rfl | rfl
  · exact ⟨pair_xs hP.1, fun _ _ _ h hd => tree_total hP.1 h hd, pair_entry hP⟩
  · refine ⟨?_, ?_, ?_⟩
    · funext i
      rw [xs_swapG, ← pair_xs hP.1, xs_swap_inv hO]
    · intro d u u' h hd
      have h1 := tree_total hP.1 (prof_swap G H a b h) hd
      rw [h1, ← Equiv.sum_comp (Equiv.swap a b)]
      exact Finset.sum_congr rfl fun i _ => by rw [xs_swapG, Equiv.swap_apply_self]
    · exact (sys_swap hP).ab
lemma mx_fold_swap (hO : OnePair G a b) (H H' : SimpleGraph (Fin n))
    (h : H' = H ∨ H' = swapG H a b) (e : ℕ) :
    (∀ i, i ≠ a → i ≠ b → mx G (dM G H') e i = mx G (dM G H) e i) ∧
      mx G (dM G H') e a + mx G (dM G H') e b = mx G (dM G H) e a + mx G (dM G H) e b := by
  rcases h with rfl | rfl
  · exact ⟨fun _ _ _ => rfl, rfl⟩
  · refine ⟨fun i hia hib => ?_, ?_⟩
    · rw [mx_swap hO, Equiv.swap_apply_of_ne_of_ne hia hib]; ring
    · rw [mx_swap hO, mx_swap hO, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
theorem exists_NPair (hP : Pair1 G H a b) :
    ∃ (H' : SimpleGraph (Fin n)) (p : ℕ), (H' = H ∨ H' = swapG H a b) ∧ NPair G H' a b p := by
  have hO := hP.2
  have hab := hO.1
  have hn14 := hP.1.1
  obtain ⟨H', hH', hS', hnorm⟩ := normalise hP
  obtain ⟨hx', hT', hab0'⟩ := weak_of_choice hP H' hH'
  have hfs : (∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G H' i l = dM G H i l) ∧
      (∀ i, i ≠ a → i ≠ b → dM G H' i a + dM G H' i b = dM G H i a + dM G H i b) := by
    rcases hH' with rfl | rfl
    · exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · exact ⟨(fold_swap G H a b).1, (fold_swap G H a b).2.1⟩
  have hex : ∃ e, ∃ i, mx G (dM G H') e i ≠ 0 := by
    by_contra hno
    push Not at hno
    have hrow : ∀ i, i ≠ a → i ≠ b →
        (∀ l, l ≠ a → l ≠ b → dM G H' i l = 0) ∧ dM G H' i a + dM G H' i b = 0 :=
      fun i hia hib => singleS_core hO hS' hia hib (d := 0) (by omega) fun e _ => hno e i
    refine F0.fold_zero_false hP (fun i l hia hib hla hlb => ?_) (fun i hia hib => ?_)
    · rw [← hfs.1 i l hia hib hla hlb]; exact (hrow i hia hib).1 l hla hlb
    · rw [← hfs.2 i hia hib]; exact (hrow i hia hib).2
  have hpdef := Nat.find_spec hex
  have hpmin : ∀ e < Nat.find hex, ∀ i, mx G (dM G H') e i = 0 := fun e he i => by
    have h1 := Nat.find_min hex he
    push Not at h1
    exact h1 i
  have hdef := hnorm (Nat.find hex) hpmin hpdef
  have hpn : Nat.find hex < n := by
    by_contra hge
    have hrow : ∀ i, i ≠ a → i ≠ b →
        (∀ l, l ≠ a → l ≠ b → dM G H' i l = 0) ∧ dM G H' i a + dM G H' i b = 0 :=
      fun i hia hib => singleS_core hO hS' hia hib (d := 0) (by omega)
        fun e he => hpmin e (by omega) i
    refine F0.fold_zero_false hP (fun i l hia hib hla hlb => ?_) (fun i hia hib => ?_)
    · rw [← hfs.1 i l hia hib hla hlb]; exact (hrow i hia hib).1 l hla hlb
    · rw [← hfs.2 i hia hib]; exact (hrow i hia hib).2
  have hms := mx_fold_swap hO H H' hH' (Nat.find hex)
  have hp3 : 3 ≤ Nat.find hex := by
    refine p_ge_three1 hP (Nat.find hex) hpn ?_
    rcases hdef with ⟨i, hia, hib, hi⟩ | hk
    · exact Or.inl ⟨i, hia, hib, by rw [← mx_dM, ← hms.1 i hia hib]; exact hi⟩
    · exact Or.inr (by rw [← mx_dM, ← hms.2]; exact hk)
  exact ⟨H', Nat.find hex, hH', hO, hx', hT', hab0', hp3, hpmin, hdef⟩
theorem card_p3 (hN : NPair G H a b 3) (hn : 12 ≤ n) :
    2 * 3 + 3 ≤ (T0 a b (dM G H)).card := by
  have h1 := (exists_Hq hN).1
  omega
lemma card_image_T0 (hO : OnePair G a b) (Mm : Fin n → Fin n → ℤ) :
    ((T0 a b Mm).image (xs G)).card = (T0 a b Mm).card :=
  Finset.card_image_of_injOn fun i hi j hj h =>
    xs_inj_off hO (T0_ne_b (Finset.mem_coe.mp hi)) (T0_ne_b (Finset.mem_coe.mp hj)) h
lemma cprof_shift {d0 : ℕ} {W : Fin n → Hyperreal} (hW : CProf G H d0 W) (c : Hyperreal) :
    CProf G H d0 (fun i => W i + c * 1) :=
  cprof_lin hW (cprof_mono (cprof_one G H) (Nat.zero_le _)) c
theorem binary_constQ (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    {d0 : ℕ} (W : Fin n → Hyperreal) (hW : CProf G H d0 W)
    (hd : d0 + (T0 a b (dM G H)).card ≤ n + 1)
    (hdeg : 2 * (rQ G H a b p + d0) < (T0 a b (dM G H)).card)
    (hb : ∀ i ∈ T0 a b (dM G H), W i = 0 ∨ W i = 1) :
    ∃ c : Hyperreal, ∀ i ∈ T0 a b (dM G H), W i = c := by
  have hO := hN.1
  obtain ⟨_, Hh, hH⟩ := exists_Hq hN
  obtain ⟨Q, hQ1, hQ2, _⟩ := hH.2.2.2 d0 W W hW (fun _ _ _ => rfl)
  have hz : Q * (Q - Hh) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((T0 a b (dM G H)).image (xs G))
      (fun z hz => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_mul, eval_sub, hQ2 i hi]
      rcases hb i hi with h | h <;> rw [h] <;> ring
    · rw [card_image_T0 hO]
      have h1 := natDegree_mul_le (p := Q) (q := Q - Hh)
      have h2 := natDegree_sub_le Q Hh
      have h3 := hH.2.1
      have h4 : (Q - Hh).natDegree ≤ rQ G H a b p + d0 := h2.trans (max_le hQ1 (by omega))
      omega
  rcases mul_eq_zero.mp hz with h | h
  · refine ⟨0, remove_excQ hN hcard Hh hH W hW hd fun i hi hne => ?_⟩
    have h1 := hQ2 i hi
    rw [h, eval_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hne
  · refine ⟨1, fun i hi => ?_⟩
    have h1 := remove_excQ hN hcard Hh hH _ (cprof_shift hW (-1)) hd (fun i hi hne => ?_) i hi
    · linear_combination h1
    · have h1 := hQ2 i hi
      rw [sub_eq_zero.mp h] at h1
      have h2 : Hh.eval (xs G i) * (W i - 1) = 0 := by linear_combination -h1
      have h3 := (mul_eq_zero.mp h2).resolve_left hne
      linear_combination h3
def foldM (a b : Fin n) (Mm : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ :=
  if i = a then (if j = a then 0 else Mm a j + Mm b j)
  else (if j = a then Mm i a + Mm i b else Mm i j)
lemma not_T0 {Mm : Fin n → Fin n → ℤ} {i : Fin n} (hia : i ≠ a) (hib : i ≠ b)
    (hi : i ∉ T0 a b Mm) : (∀ l, l ≠ a → l ≠ b → Mm i l = 0) ∧ Mm i a + Mm i b = 0 := by
  refine ⟨fun l hla hlb => ?_, ?_⟩
  · by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, Or.inl ⟨l, hla, hlb, h⟩⟩)
  · by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, Or.inr h⟩)
lemma sum_fold_row (hab : a ≠ b) (Mm : Fin n → Fin n → ℤ) (c : Fin n → Hyperreal)
    (hc : ∀ j, j ≠ a → j ≠ b → j ∉ T0 a b Mm → c j = 0) :
    ∑ j : {j // j ∈ insert a (T0 a b Mm)}, (if (j : Fin n) = a then c a + c b else c j)
      = ∑ j, c j := by
  rw [sum_nodes hab Mm c hc, Finset.sum_coe_sort (insert a (T0 a b Mm))
    (fun j => if j = a then c a + c b else c j)]
lemma fold_row_off (hab : a ≠ b) (Mm : Fin n → Fin n → ℤ) (hsym : ∀ i j, Mm i j = Mm j i)
    (i : Fin n) (hia : i ≠ a) (hib : i ≠ b) (g : Fin n → Hyperreal) (hg : g a = g b) :
    ∑ j : {j // j ∈ insert a (T0 a b Mm)}, (foldM a b Mm i j : Hyperreal) * g j
      = ∑ j, (Mm i j : Hyperreal) * g j := by
  rw [← sum_fold_row hab Mm (fun j => (Mm i j : Hyperreal) * g j) (fun j hja hjb hj => by
    have h := (not_T0 hja hjb hj).1 i hia hib
    rw [hsym i j, h]; simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : Fin n) = a
  · simp only [foldM, hia, hj, if_true, if_false]
    push_cast
    rw [hg]; ring
  · simp only [foldM, hia, hj, if_false]
lemma fold_row_k (hab : a ≠ b) (Mm : Fin n → Fin n → ℤ) (hsym : ∀ i j, Mm i j = Mm j i)
    (hdiag : ∀ i, Mm i i = 0) (hab0 : Mm a b = 0) (g : Fin n → Hyperreal) :
    ∑ j : {j // j ∈ insert a (T0 a b Mm)}, (foldM a b Mm a j : Hyperreal) * g j
      = ∑ j, ((Mm a j : Hyperreal) + (Mm b j : Hyperreal)) * g j := by
  have hba0 : Mm b a = 0 := by rw [hsym]; exact hab0
  have hca : ((Mm a a : Hyperreal) + (Mm b a : Hyperreal)) * g a = 0 := by
    rw [hdiag a, hba0]; simp
  have hcb : ((Mm a b : Hyperreal) + (Mm b b : Hyperreal)) * g b = 0 := by
    rw [hdiag b, hab0]; simp
  rw [← sum_fold_row hab Mm (fun j => ((Mm a j : Hyperreal) + (Mm b j : Hyperreal)) * g j)
    (fun j hja hjb hj => by
      have h := (not_T0 hja hjb hj).2
      have h' : (Mm a j : Hyperreal) + (Mm b j : Hyperreal) = 0 := by
        rw [hsym a j, hsym b j]; exact_mod_cast h
      rw [h', zero_mul])]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : Fin n) = a
  · simp only [foldM, hj, if_true]
    rw [hca, hcb]; simp
  · simp only [foldM, hj, if_true, if_false]
    push_cast; ring
theorem fold_rowsys2 (hP : Pair1 G H a b) (p : ℕ) (hp3 : 3 ≤ p)
    (hoff : ∀ e < p, ∀ i, i ≠ a → i ≠ b → mx G (dM G H) e i = 0)
    (hk : ∀ e < p, mx G (dM G H) e a + mx G (dM G H) e b = 0)
    (hzero : ¬ ∀ j, dM G H a j + dM G H b j = 0) :
    RowSys2 (fun i : {i // i ∈ insert a (T0 a b (dM G H))} => xs G i)
      (fun i j => foldM a b (dM G H) i j) p ⟨a, Finset.mem_insert_self _ _⟩ := by
  have hO := hP.2
  have hab := hO.1
  have hxp := xs_pair hO
  have hab0 := pair_entry hP
  have hsym := dM_symm G H
  have hdiag := dM_self G H
  have hcase : ∀ i j, dM G H i j = 0 ∨ dM G H i j = 1 ∨ dM G H i j = -1 := dM_cases G H
  have hT0 : ∀ j, j ≠ a → j ≠ b → vis a b (dM G H) j → j ∈ T0 a b (dM G H) := fun j hja hjb h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja, hjb, h⟩
  refine ⟨fun i j h => Subtype.ext (xs_inj_off hO (N_ne_b hab i.2) (N_ne_b hab j.2) h),
    ?_, ?_, ?_, ?_, ?_, hp3, ?_, ?_⟩
  ·
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [foldM]
    by_cases hia : i = a <;> by_cases hja : j = a <;> simp only [hia, hja, if_true, if_false]
    · rw [hsym a j, hsym b j]
    · rw [hsym i a, hsym i b]
    · exact hsym i j
  ·
    rintro ⟨i, hi⟩
    simp only [foldM]
    by_cases hia : i = a <;> simp only [hia, if_true, if_false]
    exact hdiag i
  ·
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hik hjk
    have hia : i ≠ a := fun h => hik (Subtype.ext h)
    have hja : j ≠ a := fun h => hjk (Subtype.ext h)
    simp only [foldM, hia, hja, if_false]
    exact hcase i j
  ·
    rintro ⟨i, hi⟩
    simp only [foldM]
    by_cases hia : i = a <;> simp only [hia, if_true, if_false]
    · constructor <;> norm_num
    · rcases hcase i a with h | h | h <;> rcases hcase i b with h' | h' | h' <;>
        rw [h, h'] <;> constructor <;> norm_num
  ·
    rintro ⟨i, hi⟩
    by_cases hia : i = a
    · subst hia
      by_contra hno
      push Not at hno
      apply hzero
      intro j
      by_cases hja : j = i
      · rw [hja, hdiag i, hsym b i, hab0]; rfl
      by_cases hjb : j = b
      · rw [hjb, hab0, hdiag b]; rfl
      by_cases hjT : j ∈ T0 i b (dM G H)
      · have h1 := hno ⟨j, Finset.mem_insert_of_mem hjT⟩
        simpa only [foldM, hja, if_true, if_false] using h1
      · have h := (not_T0 hja hjb hjT).2
        rw [hsym i j, hsym b j]; exact h
    · have hiT : i ∈ T0 a b (dM G H) := (Finset.mem_insert.mp hi).resolve_left hia
      have hib := T0_ne_b hiT
      rcases (Finset.mem_filter.mp hiT).2.2.2 with ⟨l, hla, hlb, hl⟩ | h2
      · have hlT : l ∈ T0 a b (dM G H) :=
          hT0 l hla hlb (Or.inl ⟨i, hia, hib, by rw [hsym]; exact hl⟩)
        refine ⟨⟨l, Finset.mem_insert_of_mem hlT⟩, ?_⟩
        simpa only [foldM, hia, hla, if_false] using hl
      · refine ⟨⟨a, Finset.mem_insert_self _ _⟩, ?_⟩
        simpa only [foldM, hia, if_true, if_false] using h2
  ·
    rintro e he ⟨i, hi⟩
    by_cases hia : i = a
    · subst hia
      have h1 := fold_row_k hab (dM G H) hsym hdiag hab0 (fun j => xs G j ^ e)
      have h2 := hk e he
      simp only [mx] at h2
      rw [← Finset.sum_add_distrib] at h2
      rw [h1, ← h2]
      exact Finset.sum_congr rfl fun j _ => by ring
    · have hiT : i ∈ T0 a b (dM G H) := (Finset.mem_insert.mp hi).resolve_left hia
      have h1 := fold_row_off hab (dM G H) hsym i hia (T0_ne_b hiT) (fun j => xs G j ^ e)
        (by rw [hxp])
      rw [h1]
      exact hoff e he i hia (T0_ne_b hiT)
  ·
    rintro ⟨i, hi⟩
    simp only [div_eq_mul_inv]
    by_cases hia : i = a
    · subst hia
      have h1 := fold_row_k hab (dM G H) hsym hdiag hab0 (fun j => (xs G i - xs G j)⁻¹)
      have h2 := recip_merged hP
      rw [h1, ← h2]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hj' : j = i ∨ j = b := by
        by_contra hne
        push Not at hne
        exact hj (Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ _⟩⟩)
      rcases hj' with rfl | rfl
      · rw [hdiag j, hsym b j, hab0]; simp
      · rw [hab0, hdiag j]; simp
    · have hiT : i ∈ T0 a b (dM G H) := (Finset.mem_insert.mp hi).resolve_left hia
      have h1 := fold_row_off hab (dM G H) hsym i hia (T0_ne_b hiT)
        (fun j => (xs G i - xs G j)⁻¹) (by rw [hxp])
      have h2 := recip_off hP i hia (T0_ne_b hiT)
      simp only [div_eq_mul_inv] at h2
      rw [h1]; exact h2
lemma rowsys_of_rowsys2 {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    {k : ι} (h : RowSys2 u M p k) (hs : ∀ i, M i k = 0 ∨ M i k = 1 ∨ M i k = -1) :
    RowSys u M p := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i j => ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  by_cases hj : j = k
  · rw [hj]; exact hs i
  by_cases hi : i = k
  · rw [hi, h.2.1 k j]; exact hs j
  exact h.2.2.2.1 i j hi hj
lemma fold_choice (hP : Pair1 G H a b) (H' : SimpleGraph (Fin n))
    (hH' : H' = H ∨ H' = swapG H a b) :
    (∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G H' i l = dM G H i l) ∧
    (∀ i, i ≠ a → i ≠ b → dM G H' i a + dM G H' i b = dM G H i a + dM G H i b) ∧
    (∀ j, dM G H' a j + dM G H' b j = dM G H a j + dM G H b j) := by
  rcases hH' with rfl | rfl
  · exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  · refine ⟨(fold_swap G H a b).1, (fold_swap G H a b).2.1, fun j => ?_⟩
    have h1 := pair_entry hP
    have h2 := (sys_swap hP).ab
    by_cases hja : j = a
    · rw [hja, dM_self, dM_self, dM_symm G _ b a, h2, dM_symm G H b a, h1]
    by_cases hjb : j = b
    · rw [hjb, dM_self, dM_self, h2, h1]
    exact (fold_swap G H a b).2.2 j hja hjb
lemma T0_choice (hP : Pair1 G H a b) (H' : SimpleGraph (Fin n))
    (hH' : H' = H ∨ H' = swapG H a b) : T0 a b (dM G H') = T0 a b (dM G H) := by
  obtain ⟨h1, h2, _⟩ := fold_choice hP H' hH'
  refine Finset.filter_congr fun i _ => and_congr_right fun hia => and_congr_right fun hib => ?_
  unfold vis
  rw [h2 i hia hib]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨l, hla, hlb, hl⟩
    exact ⟨l, hla, hlb, by rwa [h1 i l hia hib hla hlb] at hl⟩
  · rintro ⟨l, hla, hlb, hl⟩
    exact ⟨l, hla, hlb, by rwa [h1 i l hia hib hla hlb]⟩
theorem card_bridge (hP : Pair1 G H a b) (H' : SimpleGraph (Fin n))
    (hH' : H' = H ∨ H' = swapG H a b) (hN : NPair G H' a b p)
    (hzero : ¬ ∀ j, dM G H' a j + dM G H' b j = 0) :
    (4 ≤ p → 2 * p + 3 ≤ (T0 a b (dM G H')).card) ∧
    (((∀ j, dM G H' a j = 0) ∨ (∀ j, dM G H' b j = 0)) →
      2 * p + 4 ≤ (T0 a b (dM G H')).card) := by
  have hO := hP.2
  have hab := hO.1
  obtain ⟨h1, h2, h3⟩ := fold_choice hP H' hH'
  have hT := T0_choice hP H' hH'
  obtain ⟨_, _, _, hab0', hp3, hlow, _⟩ := hN
  have hz : ¬ ∀ j, dM G H a j + dM G H b j = 0 := fun h => hzero fun j => by rw [h3 j]; exact h j
  have hR := fold_rowsys2 hP p hp3
    (fun e he i hia hib => by rw [← (mx_fold_swap hO H H' hH' e).1 i hia hib]; exact hlow e he i)
    (fun e he => by rw [← (mx_fold_swap hO H H' hH' e).2, hlow e he a, hlow e he b, add_zero]) hz
  have hcardι : Fintype.card {i // i ∈ insert a (T0 a b (dM G H))}
      = (T0 a b (dM G H)).card + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (T0_not_a a b (dM G H))]
  rw [hT]
  refine ⟨fun hp4 => ?_, fun hrow => ?_⟩
  · have h4 := rowsys2_card3 _ _ _ _ _ hR
    have h5 := rowsys2_ne3_p4 hR hp4
    rw [hcardι] at h4 h5
    omega
  · have hs : ∀ i : {i // i ∈ insert a (T0 a b (dM G H))},
        foldM a b (dM G H) i a = 0 ∨ foldM a b (dM G H) i a = 1 ∨ foldM a b (dM G H) i a = -1 := by
      rintro ⟨i, hi⟩
      by_cases hia : i = a
      · left; simp only [foldM, hia, if_true]
      · have hiT : i ∈ T0 a b (dM G H) := (Finset.mem_insert.mp hi).resolve_left hia
        have hib := T0_ne_b hiT
        simp only [foldM, hia, if_true, if_false]
        rw [← h2 i hia hib]
        rcases hrow with h | h
        · rw [dM_symm G H' i a, h i, zero_add]; exact dM_cases G H' i b
        · rw [dM_symm G H' i b, h i, add_zero]; exact dM_cases G H' i a
    have hne : Nonempty {i // i ∈ insert a (T0 a b (dM G H))} :=
      ⟨⟨a, Finset.mem_insert_self _ _⟩⟩
    have h4 := row_sys_card _ _ _ (rowsys_of_rowsys2 hR hs)
    rw [hcardι] at h4
    omega
noncomputable def uvec {n : ℕ} (i : Fin n) : Fin n → Hyperreal := fun j => if j = i then 1 else 0
lemma cprof_unitQ (hS : Sys G a b (dM G H) (CProf G H)) {d : ℕ} {W : Fin n → Hyperreal}
    (hW : CProf G H d W) (T : Finset (Fin n)) (h0 : ∀ j, j ∉ T → W j = 0)
    (h1 : ∀ j ∈ T, W j ≠ 0) (i : Fin n) (hi : i ∈ T)
    (hinj : ∀ z ∈ T, z ≠ i → xs G i ≠ xs G z) :
    CProf G H (T.card - 1 + d) (uvec i) := by
  have h2 := cp_sep hS hW (T.erase i)
  rw [Finset.card_erase_of_mem hi] at h2
  have hc : (∏ z ∈ T.erase i, (xs G i - xs G z)) * W i ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz =>
      sub_ne_zero.mpr (hinj z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz))) (h1 i hi)
  have h3 := cp_smul hS h2 ((∏ z ∈ T.erase i, (xs G i - xs G z)) * W i)⁻¹
  convert h3 using 1
  funext j
  by_cases hj : j = i
  · subst hj; rw [inv_mul_cancel₀ hc]; simp [uvec]
  · have h4 : (∏ z ∈ T.erase i, (xs G j - xs G z)) * W j = 0 := by
      by_cases hjT : j ∈ T
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, hjT⟩) (sub_self _), zero_mul]
      · rw [h0 j hjT, mul_zero]
    rw [h4, mul_zero]; simp [uvec, hj]
lemma unit_sum (X : SimpleGraph (Fin n)) (i k : Fin n) :
    ∑ j, aE Hyperreal X k j * (xs G j * ((xs G i)⁻¹ * uvec i j)) = aE Hyperreal X k i := by
  have hx := (xs_pos G i).ne'
  rw [Finset.sum_eq_single i]
  · simp only [uvec, if_true, mul_one]
    rw [mul_inv_cancel₀ hx, mul_one]
  · intro j _ hj; simp [uvec, hj]
  · intro h; exact absurd (Finset.mem_univ i) h
lemma cprof_colQ (hS : Sys G a b (dM G H) (CProf G H)) {d : ℕ} (i : Fin n)
    (hcol : ∀ k, dM G H k i = 0) (h : CProf G H d (uvec i)) :
    CProf G H (d + 1) (fun k => aE Hyperreal G k i) := by
  have h1 := hS.adj (cp_smul hS h (xs G i)⁻¹) (fun k => by
    rw [Finset.sum_eq_single i]
    · rw [hcol k]; simp
    · intro j _ hj; simp [uvec, hj]
    · intro h; exact absurd (Finset.mem_univ i) h)
  simp only [unit_sum] at h1
  exact h1
theorem binary_constK (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    {d0 : ℕ} (W : Fin n → Hyperreal) (hW : CProf G H d0 W)
    (hd : d0 + (T0 a b (dM G H)).card ≤ n + 1)
    (hdeg : 2 * (rQ G H a b p + d0) < (T0 a b (dM G H)).card + 1)
    (hb : ∀ i ∈ T0 a b (dM G H), W i = 0 ∨ W i = 1) (c : Hyperreal) (hc : c = 0 ∨ c = 1)
    (hk : W a * mx G (dM G H) p a + W b * mx G (dM G H) p b
      = c * (mx G (dM G H) p a + mx G (dM G H) p b)) :
    ∃ η : Hyperreal, ∀ i ∈ T0 a b (dM G H), W i = η := by
  have hO := hN.1
  have hab := hO.1
  obtain ⟨_, Hh, hH⟩ := exists_Hq hN
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hH.2.2.2 d0 W W hW (fun _ _ _ => rfl)
  have hQa := hQ3 c (by rw [wv_agree G H p W W a rfl, wv_agree G H p W W b rfl]; exact hk)
  have hz : Q * (Q - Hh) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((insert a (T0 a b (dM G H))).image (xs G)) (fun z hz => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_mul, eval_sub]
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h, hQa]
        rcases hc with h' | h' <;> rw [h'] <;> ring
      · rw [hQ2 i h]
        rcases hb i h with h' | h' <;> rw [h'] <;> ring
    · rw [Finset.card_image_of_injOn (fun i hi j hj h => xs_inj_off hO
        (N_ne_b hab (Finset.mem_coe.mp hi)) (N_ne_b hab (Finset.mem_coe.mp hj)) h),
        Finset.card_insert_of_notMem (T0_not_a a b (dM G H))]
      have h1 := natDegree_mul_le (p := Q) (q := Q - Hh)
      have h2 := natDegree_sub_le Q Hh
      have h3 := hH.2.1
      have h4 : (Q - Hh).natDegree ≤ rQ G H a b p + d0 := h2.trans (max_le hQ1 (by omega))
      omega
  rcases mul_eq_zero.mp hz with h | h
  · refine ⟨0, remove_excQ hN hcard Hh hH W hW hd fun i hi hne => ?_⟩
    have h1 := hQ2 i hi
    rw [h, eval_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hne
  · refine ⟨1, fun i hi => ?_⟩
    have h1 := remove_excQ hN hcard Hh hH _ (cprof_shift hW (-1)) hd (fun i hi hne => ?_) i hi
    · linear_combination h1
    · have h1 := hQ2 i hi
      rw [sub_eq_zero.mp h] at h1
      have h2 : Hh.eval (xs G i) * (W i - 1) = 0 := by linear_combination -h1
      have h3 := (mul_eq_zero.mp h2).resolve_left hne
      linear_combination h3
theorem nq_main (hN : NPair G H a b p) (hn : 20 ≤ n)
    (hzero : ¬ ∀ j, dM G H a j + dM G H b j = 0)
    (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    (hcardz : ((∀ j, dM G H a j = 0) ∨ (∀ j, dM G H b j = 0)) →
      2 * p + 4 ≤ (T0 a b (dM G H)).card)
    (hq : QuadOn G H a b) :
    ∃ i, i ≠ a ∧ i ≠ b ∧ i ∉ T0 a b (dM G H) ∧ dM G H a i ≠ 0 ∧
      ∃ d, d + (T0 a b (dM G H)).card + 1 ≤ n ∧ CProf G H d (uvec i) := by
  by_contra hno
  obtain ⟨f0, f1, f2, hq⟩ := hq
  have hS := hN.sys
  have hO := hN.1
  have hab := hO.1
  have hp3 := hN.2.2.2.2.1
  have hnp := (exists_Hq hN).1
  have hTn := T0_card_le hab (dM G H)
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  have hYc := cprof_Yv hN
  have hsym := dM_symm G H
  have hm : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have hchg_iff : ∀ v, v ∈ chg G H ↔ ∃ j, dM G H v j ≠ 0 := fun v => by simp [chg]
  have hT0chg : T0 a b (dM G H) ⊆ chg G H := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2.2.2 with ⟨l, _, _, hl⟩ | h2
    · exact (hchg_iff i).mpr ⟨l, hl⟩
    · refine (hchg_iff i).mpr ?_
      by_contra h
      push Not at h
      exact h2 (by rw [h a, h b]; rfl)
  have hkin : (∃ j, dM G H a j ≠ 0) ∨ (∃ j, dM G H b j ≠ 0) := by
    by_contra h
    push Not at h
    exact hzero fun j => by rw [h.1 j, h.2 j]; rfl
  have haT := T0_not_a a b (dM G H)
  have hbT := T0_not_b a b (dM G H)
  have hchg1 : (T0 a b (dM G H)).card + 1 ≤ (chg G H).card := by
    rcases hkin with h | h
    · have h2 := Finset.card_le_card (Finset.insert_subset ((hchg_iff a).mpr h) hT0chg)
      rwa [Finset.card_insert_of_notMem haT] at h2
    · have h2 := Finset.card_le_card (Finset.insert_subset ((hchg_iff b).mpr h) hT0chg)
      rwa [Finset.card_insert_of_notMem hbT] at h2
  have hchg2 : (∃ j, dM G H a j ≠ 0) → (∃ j, dM G H b j ≠ 0) →
      (T0 a b (dM G H)).card + 2 ≤ (chg G H).card := by
    intro h1 h2
    have h3 := Finset.card_le_card (Finset.insert_subset ((hchg_iff a).mpr h1)
      (Finset.insert_subset ((hchg_iff b).mpr h2) hT0chg))
    rwa [Finset.card_insert_of_notMem (by simp [hab, haT]), Finset.card_insert_of_notMem hbT] at h3
  have hT0ne : (T0 a b (dM G H)).Nonempty := Finset.card_pos.mp (by omega)
  have F1 : ∀ (d : ℕ) (W : Fin n → Hyperreal), CProf G H d W → 1 ≤ d →
      d + (chg G H).card ≤ n + 2 → (W a = 0 ∨ W b = 0 ∨ W a = W b ∨ 4 * d < n) →
      (∀ i ∈ T0 a b (dM G H), W i = 0) →
      ∀ v, (v = a ∨ v = b) → (∃ j, dM G H v j ≠ 0) → W v = 0 := by
    intro d W hW hd1 hdc hn4 h0 v hv hrow
    obtain ⟨j0, hj0⟩ := hrow
    have h0' : ∀ i, i ≠ a → i ≠ b → W i = 0 ∨ ∀ e, mx G (dM G H) e i = 0 := fun i hia hib => by
      by_cases hi : i ∈ T0 a b (dM G H)
      · exact Or.inl (h0 i hi)
      · exact Or.inr fun e => mx_invis hO _ e i hia hib hi
    by_cases ha0 : ∀ j, dM G H a j = 0
    · have h1 := pairS_one hO hS ha0 hW (by omega) h0'
      rcases hv with hv | hv
      · rw [hv] at hj0; exact absurd (ha0 j0) hj0
      · rw [hv] at hj0 ⊢
        exact h1.resolve_right fun h => hj0 (h j0)
    by_cases hb0 : ∀ j, dM G H b j = 0
    · have h1 := pairS_one hO.symm hS.symm hb0 hW (by omega) (fun i hib hia => h0' i hia hib)
      rcases hv with hv | hv
      · rw [hv] at hj0 ⊢
        exact h1.resolve_right fun h => hj0 (h j0)
      · rw [hv] at hj0; exact absurd (hb0 j0) hj0
    · push Not at ha0 hb0
      have hc2 := hchg2 ha0 hb0
      rcases pair_stateQ hN W hW hd1 (by omega) (by omega) hn4 h0 with ⟨ha, hb⟩ | ⟨_, hfold⟩
      · rcases hv with hv | hv
        · rw [hv] at hj0 ⊢
          exact ha.resolve_right fun h => hj0 (h j0)
        · rw [hv] at hj0 ⊢
          exact hb.resolve_right fun h => hj0 (h j0)
      · exact absurd hfold hzero
  have hbin : ∀ (d0 : ℕ) (W : Fin n → Hyperreal), CProf G H d0 W →
      d0 + (chg G H).card ≤ n + 2 → (∀ i, W i = 0 ∨ W i = 1) →
      ∃ η : Hyperreal, ∀ i ∈ T0 a b (dM G H), W i = η := by
    intro d0 W hW hdc hb
    by_cases ha0 : ∀ j, dM G H a j = 0
    · have hma : mx G (dM G H) p a = 0 := by simp [mx, ha0]
      have hz := hcardz (Or.inl ha0)
      exact binary_constK hN hcard W hW (by omega) (by omega) (fun i _ => hb i) (W b) (hb b)
        (by rw [hma]; ring)
    by_cases hb0 : ∀ j, dM G H b j = 0
    · have hmb : mx G (dM G H) p b = 0 := by simp [mx, hb0]
      have hz := hcardz (Or.inr hb0)
      exact binary_constK hN hcard W hW (by omega) (by omega) (fun i _ => hb i) (W a) (hb a)
        (by rw [hmb]; ring)
    · push Not at ha0 hb0
      have hc2 := hchg2 ha0 hb0
      exact binary_constQ hN hcard W hW (by omega) (by omega) (fun i _ => hb i)
  have noAS : ∀ (d : ℕ) (W : Fin n → Hyperreal) (R : Finset (Fin n)), CProf G H d W →
      d ≤ 2 + R.card → (∀ i ∈ T0 a b (dM G H), W i = 0) →
      (∀ v, (v = a ∨ v = b) → (∃ j, dM G H v j ≠ 0) → W v = 0) →
      (∀ i ∈ R, i ∉ chg G H) → (∀ i ∈ R, W i = 0) → ∀ i, W i ≠ 0 → i ∉ chg G H := by
    intro d W R hW hdR h0 hWp hRc hWR i hWi hic
    obtain ⟨j, hj⟩ := (hchg_iff i).mp hic
    have hiT : i ∉ T0 a b (dM G H) := fun h => hWi (h0 i h)
    have hia : i ≠ a := fun h => hWi (hWp i (Or.inl h) ⟨j, hj⟩)
    have hib : i ≠ b := fun h => hWi (hWp i (Or.inr h) ⟨j, hj⟩)
    obtain ⟨hrest, hfold⟩ := not_T0 hia hib hiT
    have hia0 : dM G H i a ≠ 0 := by
      intro h
      have hib0 : dM G H i b = 0 := by omega
      by_cases hja : j = a
      · rw [hja] at hj; exact hj h
      by_cases hjb : j = b
      · rw [hjb] at hj; exact hj hib0
      exact hj (hrest j hja hjb)
    have hai : dM G H a i ≠ 0 := by rw [hsym a i]; exact hia0
    have hbi : dM G H b i ≠ 0 := by
      rw [hsym b i]
      intro h
      exact hia0 (by omega)
    have hWa : W a = 0 := hWp a (Or.inl rfl) ⟨i, hai⟩
    have hWb : W b = 0 := hWp b (Or.inr rfl) ⟨i, hbi⟩
    set T := Finset.univ.filter fun k => W k ≠ 0 with hT
    have hiTT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWi⟩
    have hU := cprof_unitQ hS hW T (fun k hk => by simpa [hT] using hk)
      (fun k hk => (Finset.mem_filter.mp hk).2) i hiTT
      (fun z _ hz => xs_ne hO (Ne.symm hz) (fun h => hia h.1) (fun h => hib h.1))
    have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hiTT⟩
    have hd1 : Disjoint T R := Finset.disjoint_left.mpr fun k hk hkR =>
      (Finset.mem_filter.mp hk).2 (hWR k hkR)
    have hd2 : Disjoint (T ∪ R) (insert a (insert b (T0 a b (dM G H)))) := by
      rw [Finset.disjoint_left]
      intro k hk hk2
      have hk2' : k = a ∨ k = b ∨ k ∈ T0 a b (dM G H) := by simpa using hk2
      rcases Finset.mem_union.mp hk with h | h
      · have hWk := (Finset.mem_filter.mp h).2
        rcases hk2' with h3 | h3 | h3
        · rw [h3] at hWk; exact hWk hWa
        · rw [h3] at hWk; exact hWk hWb
        · exact hWk (h0 k h3)
      · have hkc := hRc k h
        rcases hk2' with h3 | h3 | h3
        · rw [h3] at hkc; exact hkc ((hchg_iff a).mpr ⟨i, hai⟩)
        · rw [h3] at hkc; exact hkc ((hchg_iff b).mpr ⟨i, hbi⟩)
        · exact hkc (hT0chg h3)
    have hcb : T.card + R.card + (T0 a b (dM G H)).card + 2 ≤ n := by
      have h1 := Finset.card_le_univ ((T ∪ R) ∪ insert a (insert b (T0 a b (dM G H))))
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_insert_of_notMem (by simp [hab, haT]), Finset.card_insert_of_notMem hbT,
        Fintype.card_fin] at h1
      omega
    exact hno ⟨i, hia, hib, hiT, hai, T.card - 1 + d, by omega, hU⟩
  have hinjU : ∀ i z, i ∉ chg G H → z ∉ chg G H → z ≠ i → xs G i ≠ xs G z := by
    intro i z hi hz hne
    have hnot : ∀ v w, v ∉ chg G H → w ∉ chg G H → ¬ (v = a ∧ w = b) := by
      rintro v w hv hw ⟨h1, h2⟩
      rcases hkin with h | h
      · exact hv ((hchg_iff v).mpr (by rw [h1]; exact h))
      · exact hw ((hchg_iff w).mpr (by rw [h2]; exact h))
    exact xs_ne hO (Ne.symm hne) (hnot i z hi hz) (fun h => hnot z i hz hi ⟨h.2, h.1⟩)
  have hoffc : ∀ R : Finset (Fin n), (∀ i ∈ R, i ∉ chg G H) → R.card + (chg G H).card ≤ n := by
    intro R hR
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hR)]
    simpa using Finset.card_le_univ (R ∪ chg G H)
  set Good : Finset (Fin n) → Prop := fun R => (∀ i ∈ R, i ∉ chg G H) ∧
    (∀ i ∈ R, CProf G H (1 + R.card) (uvec i)) ∧
      ∀ i, i ∉ R → Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 with hGood
  have hex : ∃ R, Good R := by
    set D : Fin n → Hyperreal := fun i => Yv G i - (f0 + f1 * xs G i + f2 * xs G i ^ 2) with hD
    have hDc : CProf G H 2 D := by
      have h1 := cprof_one G H
      have x1 : CProf G H (0 + 1) (fun i => xs G i * 1) := hS.mulx h1
      have x2 := hS.mulx x1
      have k0 := cprof_mono h1 (show 0 ≤ 2 by norm_num)
      have k1 := cprof_mono x1 (show 0 + 1 ≤ 2 by norm_num)
      have h := cprof_lin (cprof_lin (cprof_lin hYc k0 (-f0)) k1 (-f1)) x2 (-f2)
      convert h using 1
      funext i
      simp only [hD]; ring
    have hDT : ∀ i ∈ T0 a b (dM G H), D i = 0 := fun i hi => sub_eq_zero.mpr (hq i hi)
    have hDp := F1 2 D hDc (by norm_num) (by omega) (Or.inr (Or.inr (Or.inr (by omega)))) hDT
    have hDchg := noAS 2 D ∅ hDc (by simp) hDT hDp (by simp) (by simp)
    refine ⟨Finset.univ.filter fun i => D i ≠ 0, ?_, ?_, ?_⟩
    · intro i hi
      exact hDchg i (Finset.mem_filter.mp hi).2
    · intro i hi
      have h1 := cprof_unitQ hS hDc (Finset.univ.filter fun i => D i ≠ 0)
        (fun j hj => by simpa using hj) (fun j hj => (Finset.mem_filter.mp hj).2) i hi
        (fun z hz hzi => hinjU i z (hDchg i (Finset.mem_filter.mp hi).2)
          (hDchg z (Finset.mem_filter.mp hz).2) hzi)
      have h2 := Finset.card_pos.mpr ⟨i, hi⟩
      exact cprof_mono h1 (by omega)
    · intro i hi
      have h1 : D i = 0 := by simpa using hi
      exact sub_eq_zero.mp h1
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card
    (by obtain ⟨R, hR⟩ := hex; exact ⟨R, by simpa using hR⟩)
  have hRG : Good R := (Finset.mem_filter.mp hR).2
  obtain ⟨hR1, hR2, hR3⟩ := hRG
  have hRc := hoffc R hR1
  have hcol : ∀ i ∈ R, ∃ η : Hyperreal, 0 ≤ η ∧ ∀ k, k ∉ R → aE Hyperreal G k i = η := by
    intro i hi
    have hcolz : ∀ k, dM G H k i = 0 := fun k => by
      rw [hsym k i]
      by_contra h
      exact hR1 i hi ((hchg_iff i).mpr ⟨k, h⟩)
    have hA := cprof_colQ hS i hcolz (hR2 i hi)
    have hbinA : ∀ k, aE Hyperreal G k i = 0 ∨ aE Hyperreal G k i = 1 := fun k => by
      unfold aE; split_ifs <;> simp
    obtain ⟨η, hη⟩ := hbin _ _ hA (by omega) hbinA
    obtain ⟨k0, hk0⟩ := hT0ne
    have hη01 : η = 0 ∨ η = 1 := by rw [← hη k0 hk0]; exact hbinA k0
    refine ⟨η, by rw [← hη k0 hk0]; exact aE_nonneg G k0 i, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨k1, hk1, hk1'⟩ := hcon
    set D : Fin n → Hyperreal := fun k => aE Hyperreal G k i - η -
      ∑ l ∈ R, (aE Hyperreal G l i - η) * uvec l k with hD
    have hsum : ∀ k, ∑ l ∈ R, (aE Hyperreal G l i - η) * uvec l k =
        if k ∈ R then aE Hyperreal G k i - η else 0 := fun k => by
      simp only [uvec, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have hDR : ∀ k ∈ R, D k = 0 := fun k hk => by
      simp only [hD]; rw [hsum, ite_eq_left hk, sub_self]
    have hDn : ∀ k, k ∉ R → D k = aE Hyperreal G k i - η := fun k hk => by
      simp only [hD]; rw [hsum, ite_eq_right hk, sub_zero]
    have hDc : CProf G H (1 + R.card + 1) D := by
      have h1 := cp_sum hS R (fun l k => (aE Hyperreal G l i - η) * uvec l k)
        fun l hl => cp_smul hS (cprof_mono (hR2 l hl) (Nat.le_succ _)) _
      have h2 := cprof_lin (cprof_lin hA (cprof_mono (cprof_one G H) (Nat.zero_le _)) (-η)) h1 (-1)
      convert h2 using 1
      funext k
      simp only [hD]
      rw [mul_one, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    have hDT : ∀ k ∈ T0 a b (dM G H), D k = 0 := fun k hk => by
      rw [hDn k (fun h => hR1 k h (hT0chg hk)), hη k hk, sub_self]
    have hn3 : D a = 0 ∨ D b = 0 ∨ D a = D b := by
      by_cases haR : a ∈ R
      · exact Or.inl (hDR a haR)
      by_cases hbR : b ∈ R
      · exact Or.inr (Or.inl (hDR b hbR))
      rw [hDn a haR, hDn b hbR]
      rcases hbinA a with h1 | h1 <;> rcases hbinA b with h2 | h2 <;>
        rcases hη01 with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
    have hn4 : D a = 0 ∨ D b = 0 ∨ D a = D b ∨ 4 * (1 + R.card + 1) < n := by
      rcases hn3 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have hDp := F1 _ D hDc (by omega) (by omega) hn4 hDT
    have hDchg := noAS _ D R hDc (by omega) hDT hDp hR1 hDR
    set T := Finset.univ.filter fun k => D k ≠ 0 with hT
    have hTR : Disjoint R T := Finset.disjoint_left.mpr fun k hk hkT =>
      (Finset.mem_filter.mp hkT).2 (hDR k hk)
    have hk1T : k1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hDn k1 hk1]; exact sub_ne_zero.mpr hk1'⟩
    have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨k1, hk1T⟩
    have hcU : (R ∪ T).card = R.card + T.card := Finset.card_union_of_disjoint hTR
    have hgood : Good (R ∪ T) := by
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_union.mp hk with h1 | h1
        · exact hR1 k h1
        · exact hDchg k (Finset.mem_filter.mp h1).2
      · intro k hk
        rw [hcU]
        rcases Finset.mem_union.mp hk with h1 | h1
        · exact cprof_mono (hR2 k h1) (by omega)
        · exact cprof_mono (cprof_unitQ hS hDc T (fun j hj => by simpa [hT] using hj)
            (fun j hj => (Finset.mem_filter.mp hj).2) k h1
            (fun z hz hzk => hinjU k z (hDchg k (Finset.mem_filter.mp h1).2)
              (hDchg z (Finset.mem_filter.mp hz).2) hzk)) (by omega)
      · intro k hk
        exact hR3 k fun h1 => hk (Finset.mem_union_left _ h1)
    have h1 := hmax (R ∪ T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    omega
  choose! η hη0 hη using hcol
  set lam : Hyperreal := 1 + ∑ i ∈ R, η i * xs G i with hlam
  have hlpos : 0 < lam := by
    have : 0 ≤ ∑ i ∈ R, η i * xs G i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hη0 i hi) (xs_pos G i).le
    linarith
  set B0 : SimpleGraph {k // k ∉ R} := G.comap Subtype.val with hB0
  have hsplit : ∀ (k : {k // k ∉ R}) (f : Fin n → Hyperreal),
      ∑ u, aE Hyperreal G k u * f u =
        ∑ i ∈ R, η i * f i + ∑ u : {k // k ∉ R}, aE Hyperreal B0 k u * f u := by
    intro k f
    rw [← Finset.sum_add_sum_compl R]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [hη i hi k k.2]
    · exact Finset.sum_subtype Rᶜ (fun x => Finset.mem_compl)
        fun u => aE Hyperreal G k u * f u
  set g : {k // k ∉ R} → Hyperreal := fun k => xs G k / lam with hg
  have hgw : IsWalkVec B0 Hyperreal.omega g := by
    intro k
    have h1 := xs_isWalkVec G k
    rw [hsplit k (xs G), ← add_assoc, ← hlam] at h1
    have h2 : ∑ u, aE Hyperreal B0 k u * g u = (∑ u, aE Hyperreal B0 k u * xs G u) / lam := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun u _ => by simp only [hg]; ring
    rw [h2]
    simp only [hg]
    field_simp
    exact h1
  have hxg : xs B0 = g := walk_unique (xs_isWalkVec B0) hgw (natCast_lt_omega _)
  have hcardK : 12 ≤ Fintype.card {k // k ∉ R} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
  have hkey : ∀ i j : {k // k ∉ R}, xs B0 i = xs B0 j →
      i = j ∨ (i.1 = a ∧ j.1 = b) ∨ (i.1 = b ∧ j.1 = a) := by
    intro i j hij
    rw [hxg] at hij
    simp only [hg] at hij
    have h := (div_left_inj' hlpos.ne').mp hij
    by_contra hcon
    push Not at hcon
    exact xs_ne hO (fun h' => hcon.1 (Subtype.ext h')) (fun h' => hcon.2.1 h'.1 h'.2)
      (fun h' => hcon.2.2 h'.1 h'.2) h
  have hx : ∃ a0 b0 : {k // k ∉ R}, ∀ i j, xs B0 i = xs B0 j →
      i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0) := by
    obtain ⟨k0, hk0⟩ := hT0ne
    have hk0R : k0 ∉ R := fun h => hR1 k0 h (hT0chg hk0)
    by_cases haR : a ∈ R
    · refine ⟨⟨k0, hk0R⟩, ⟨k0, hk0R⟩, fun i j hij => ?_⟩
      rcases hkey i j hij with h | h | h
      · exact Or.inl h
      · exact absurd haR (by rw [← h.1]; exact i.2)
      · exact absurd haR (by rw [← h.2]; exact j.2)
    by_cases hbR : b ∈ R
    · refine ⟨⟨k0, hk0R⟩, ⟨k0, hk0R⟩, fun i j hij => ?_⟩
      rcases hkey i j hij with h | h | h
      · exact Or.inl h
      · exact absurd hbR (by rw [← h.2]; exact j.2)
      · exact absurd hbR (by rw [← h.1]; exact i.2)
    · refine ⟨⟨a, haR⟩, ⟨b, hbR⟩, fun i j hij => ?_⟩
      rcases hkey i j hij with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
      · exact Or.inr (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
  obtain ⟨a0, b0, hx⟩ := hx
  refine rigidity1_use B0 a0 b0 hcardK hx
    ⟨f2, f1 / lam, (f0 - ∑ i ∈ R, η i * xs G i ^ 2) / lam ^ 2, fun k => ?_⟩
  rw [hxg]
  have h1 := hR3 k k.2
  have h2 := hsplit k fun u => xs G u ^ 2
  change Yv G k = _ at h2
  have h3 : ∑ u, aE Hyperreal B0 k u * g u ^ 2 =
      (∑ u, aE Hyperreal B0 k u * xs G u ^ 2) / lam ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by simp only [hg]; rw [div_pow, mul_div_assoc]
  rw [h3]
  simp only [hg]
  have hl := hlpos.ne'
  field_simp
  linear_combination h1 - h2
lemma swapG_swapG (H : SimpleGraph (Fin n)) (a b : Fin n) : swapG (swapG H a b) a b = H := by
  ext u v
  simp [swapG, SimpleGraph.comap_adj]
lemma weak_swap (hO : OnePair G a b) (hx : xs G = xs H) (hT : TT G H) (hab0 : dM G H a b = 0) :
    xs G = xs (swapG H a b) ∧ TT G (swapG H a b) ∧ dM G (swapG H a b) a b = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [xs_swapG, ← hx, xs_swap_inv hO]
  · intro d u u' h hd
    have h1 := hT _ _ _ (prof_swap G H a b h) hd
    rw [h1, ← Equiv.sum_comp (Equiv.swap a b)]
    exact Finset.sum_congr rfl fun i _ => by rw [xs_swapG, Equiv.swap_apply_self]
  · have h3 : aE ℤ H b a = aE ℤ H a b := by
      unfold aE
      simp only [H.adj_comm b a]
    have h1 := hab0
    simp only [dM, aE_swapG, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 ⊢
    rw [h3]; exact h1
theorem NPair.swap (hN : NPair G H a b p) (hD : ∀ e < p, uG G e a = uG G e b) :
    NPair G (swapG H a b) a b p := by
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  obtain ⟨hx', hT', hab0'⟩ := weak_swap hO hx hT hab0
  refine ⟨hO, hx', hT', hab0', hp3, fun e he i => ?_, ?_⟩
  · rw [mx_swap hO, hlow e he, zero_add]
    by_cases hia : i = a
    · rw [hia, Equiv.swap_apply_left, hD e he, sub_self]
    · by_cases hib : i = b
      · rw [hib, Equiv.swap_apply_right, hD e he, sub_self]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, sub_self]
  · have hms := mx_fold_swap hO H (swapG H a b) (Or.inr rfl) p
    rcases hdef with ⟨i, hia, hib, hi⟩ | hk
    · exact Or.inl ⟨i, hia, hib, by rw [hms.1 i hia hib]; exact hi⟩
    · exact Or.inr (by rw [hms.2]; exact hk)
theorem switch (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (hiT : i ∉ T0 a b (dM G H))
    (hai : dM G H a i ≠ 0) {d : ℕ} (hd : d + (T0 a b (dM G H)).card + 1 ≤ n)
    (hU : CProf G H d (uvec i)) :
    NPair G (swapG H a b) a b p ∧
      ((∀ j, dM G (swapG H a b) a j = 0) ∨ (∀ j, dM G (swapG H a b) b j = 0)) := by
  have hS := hN.sys
  have hN' := hN
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  have hab := hO.1
  have hxp := xs_pair hO
  have hnp := (exists_Hq hN').1
  have hTn := T0_card_le hab (dM G H)
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  obtain ⟨hrest, hfold⟩ := not_T0 hia hib hiT
  have hsym := dM_symm G H
  have hcp : Prof G H (d + 1) (fun k => aE Hyperreal G k i) (fun k => aE Hyperreal H k i) := by
    have h1 := Prof.adj (cp_smul hS hU (xs G i)⁻¹)
    rw [← hx] at h1
    simp only [unit_sum] at h1
    exact h1
  have hagree : ∀ k, k ≠ a → k ≠ b → aE Hyperreal G k i = aE Hyperreal H k i := by
    intro k hka hkb
    have h1 : (dM G H k i : Hyperreal) = 0 := by rw [hsym k i, hrest k hka hkb]; simp
    rw [dM_castH] at h1
    exact sub_eq_zero.mp h1
  have hbinA : ∀ k, aE Hyperreal G k i = 0 ∨ aE Hyperreal G k i = 1 := fun k => by
    unfold aE; split_ifs <;> simp
  have hbinH : ∀ k, aE Hyperreal H k i = 0 ∨ aE Hyperreal H k i = 1 := fun k => by
    unfold aE; split_ifs <;> simp
  obtain ⟨_, Hh, hH⟩ := exists_Hq hN'
  obtain ⟨Q, hQ1, hQ2, _⟩ := hH.2.2.2 (d + 1) _ _ hcp hagree
  have hz : Q * (Q - Hh) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((T0 a b (dM G H)).image (xs G))
      (fun z hz => ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_mul, eval_sub, hQ2 k hk]
      rcases hbinA k with h | h <;> rw [h] <;> ring
    · rw [card_image_T0 hO]
      have h1 := natDegree_mul_le (p := Q) (q := Q - Hh)
      have h2 := natDegree_sub_le Q Hh
      have h3 := hH.2.1
      have h4 : (Q - Hh).natDegree ≤ rQ G H a b p + (d + 1) := h2.trans (max_le hQ1 (by omega))
      omega
  have hη : ∃ η : Hyperreal, (η = 0 ∨ η = 1) ∧
      ∀ k ∈ T0 a b (dM G H), Hh.eval (xs G k) ≠ 0 → aE Hyperreal G k i = η := by
    rcases mul_eq_zero.mp hz with h | h
    · refine ⟨0, Or.inl rfl, fun k hk hne => ?_⟩
      have h1 := hQ2 k hk
      rw [h, eval_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hne
    · refine ⟨1, Or.inr rfl, fun k hk hne => ?_⟩
      have h1 := hQ2 k hk
      rw [sub_eq_zero.mp h] at h1
      have h2 : Hh.eval (xs G k) * (aE Hyperreal G k i - 1) = 0 := by linear_combination -h1
      linear_combination (mul_eq_zero.mp h2).resolve_left hne
  obtain ⟨η, hη01, hηne⟩ := hη
  have P1 : Prof G H (d + 1) (fun k => aE Hyperreal G k i + (-η) * 1)
      (fun k => aE Hyperreal H k i + (-η) * 1) :=
    Prof.lin hcp (Prof.mono (Prof.one G H) (Nat.zero_le _)) (-η)
  have P2 : CProf G H (0 + 1) (fun k => xs G k * 1 + (-xs G a) * 1) :=
    cprof_lin (hS.mulx (cprof_one G H)) (cprof_mono (cprof_one G H) (Nat.zero_le _)) (-xs G a)
  have P3 : CProf G H (0 + 1 + (d + 1))
      (fun k => (xs G k * 1 + (-xs G a) * 1) * (aE Hyperreal G k i + (-η) * 1)) := by
    have h := Prof.mul P2 P1
    unfold CProf
    convert h using 1
    funext k
    by_cases hka : k = a
    · rw [hka]; ring
    by_cases hkb : k = b
    · rw [hkb, ← hxp]; ring
    · rw [hagree k hka hkb]
  have hP3T := remove_excQ hN' hcard Hh hH _ P3 (by omega)
    (fun k hk hne => by rw [hηne k hk hne]; ring)
  have hηT : ∀ k ∈ T0 a b (dM G H), aE Hyperreal G k i = η := by
    intro k hk
    have h1 := hP3T k hk
    have hne : xs G k ≠ xs G a := fun h => T0_ne_a hk (xs_inj_off hO (T0_ne_b hk) hab h)
    have h2 : (xs G k - xs G a) * (aE Hyperreal G k i - η) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne))
  have hid : ∀ e, 1 ≤ e → d + e + 3 ≤ n →
      (aE Hyperreal G a i - η) * uG G e a
        - (aE Hyperreal H a i - η) * (uG G e a - mx G (dM G H) e a)
      + ((aE Hyperreal G b i - η) * uG G e b
        - (aE Hyperreal H b i - η) * (uG G e b - mx G (dM G H) e b)) = 0 := by
    intro e he hbud
    have h1 := gen_mom hx hT P1 0 e he (by omega)
    rw [Fintype.sum_eq_add a b hab (fun k hk => by
      simp only [wv]
      rw [← hagree k hk.1 hk.2]
      by_cases hkT : k ∈ T0 a b (dM G H)
      · rw [hηT k hkT]; ring
      · rw [mx_invis hO _ e k hk.1 hk.2 hkT]; ring)] at h1
    simp only [wv, pow_zero, one_mul] at h1
    rw [← hxp] at h1
    have h2 : xs G a * ((aE Hyperreal G a i - η) * uG G e a
        - (aE Hyperreal H a i - η) * (uG G e a - mx G (dM G H) e a)
      + ((aE Hyperreal G b i - η) * uG G e b
        - (aE Hyperreal H b i - η) * (uG G e b - mx G (dM G H) e b))) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (xs_pos G a).ne'
  have hta : (dM G H a i : Hyperreal) = aE Hyperreal G a i - aE Hyperreal H a i :=
    dM_castH G H a i
  have htb : (dM G H b i : Hyperreal) = aE Hyperreal G b i - aE Hyperreal H b i :=
    dM_castH G H b i
  have hbi : dM G H b i = -dM G H a i := by
    have h := hfold
    rw [hsym i a, hsym i b] at h
    omega
  have key : (∀ e, 1 ≤ e → d + e + 3 ≤ n →
        mx G (dM G H) e b + (uG G e a - uG G e b) = 0) ∨
      (∀ e, 1 ≤ e → d + e + 3 ≤ n → mx G (dM G H) e a + (uG G e b - uG G e a) = 0) := by
    rcases dM_cases G H a i with h | h | h
    · exact absurd h hai
    · rw [h] at hbi
      rw [h] at hta
      rw [hbi] at htb
      have e1 : aE Hyperreal G a i = 1 ∧ aE Hyperreal H a i = 0 := by
        rcases hbinA a with g | g <;> rcases hbinH a with g' | g' <;> rw [g, g'] at hta <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at hta)
      have e2 : aE Hyperreal G b i = 0 ∧ aE Hyperreal H b i = 1 := by
        rcases hbinA b with g | g <;> rcases hbinH b with g' | g' <;> rw [g, g'] at htb <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at htb)
      rcases hη01 with h0 | h0
      · left
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination h5
      · right
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination -h5
    · rw [h] at hbi
      rw [h] at hta
      rw [hbi] at htb
      have e1 : aE Hyperreal G a i = 0 ∧ aE Hyperreal H a i = 1 := by
        rcases hbinA a with g | g <;> rcases hbinH a with g' | g' <;> rw [g, g'] at hta <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at hta)
      have e2 : aE Hyperreal G b i = 1 ∧ aE Hyperreal H b i = 0 := by
        rcases hbinA b with g | g <;> rcases hbinH b with g' | g' <;> rw [g, g'] at htb <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at htb)
      rcases hη01 with h0 | h0
      · right
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination h5
      · left
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination -h5
  have hD : ∀ e < p, uG G e a = uG G e b := by
    intro e he
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · have h1 := uG_low_swap hO 0 (by norm_num) a
      rw [Equiv.swap_apply_left] at h1
      rw [h0]; exact h1.symm
    · rcases key with hk | hk
      · have h1 := hk e hpos (by omega)
        rw [hlow e he b, zero_add] at h1
        exact sub_eq_zero.mp h1
      · have h1 := hk e hpos (by omega)
        rw [hlow e he a, zero_add] at h1
        exact (sub_eq_zero.mp h1).symm
  have hN2 := hN'.swap hD
  have hS2 := hN2.sys
  have hrow : ∀ v, (v = a ∨ v = b) →
      (∀ e, 1 ≤ e → d + e + 3 ≤ n → mx G (dM G (swapG H a b)) e v = 0) →
      ∀ j, dM G (swapG H a b) v j = 0 := by
    intro v hv hmom j
    have hva : dM G (swapG H a b) v a = 0 := by
      rcases hv with hv | hv
      · rw [hv]; exact hS2.diag a
      · rw [hv, hS2.sym]; exact hS2.ab
    have hvb : dM G (swapG H a b) v b = 0 := by
      rcases hv with hv | hv
      · rw [hv]; exact hS2.ab
      · rw [hv]; exact hS2.diag b
    have hs : ∀ j, |dM G (swapG H a b) v j| ≤ 1 := by
      intro j
      rcases hS2.cases v j with h | h | h <;> rw [h] <;> decide
    refine congrFun (sign_row_zero hO (fun j => dM G (swapG H a b) v j) hva hvb hs (n - d - 3)
      (by omega) fun e he => ?_) j
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · rw [h0]; exact hS2.m0 v
    · exact hmom e hpos (by omega)
  refine ⟨hN2, ?_⟩
  rcases key with hk | hk
  · left
    exact hrow a (Or.inl rfl) fun e he hb => by
      rw [mx_swap hO, Equiv.swap_apply_left]; exact hk e he hb
  · right
    exact hrow b (Or.inr rfl) fun e he hb => by
      rw [mx_swap hO, Equiv.swap_apply_right]; exact hk e he hb
lemma bil_zero (hO : OnePair G a b) (Mm : Fin n → Fin n → ℤ) (hsym : ∀ i j, Mm i j = Mm j i)
    (d f : Fin n → Hyperreal) (hdT : ∀ i ∈ T0 a b Mm, d i = 0)
    (hF : f a = f b ∨ (∀ j, Mm a j = 0) ∨ (∀ j, Mm b j = 0))
    (hpair : ((d a = 0 ∨ ∀ j, Mm a j = 0) ∧ (d b = 0 ∨ ∀ j, Mm b j = 0)) ∨
      (d a = d b ∧ ∀ j, Mm a j + Mm b j = 0)) :
    ∑ i, d i * ∑ k, (Mm i k : Hyperreal) * f k = 0 := by
  have hab := hO.1
  have hrowF : ∀ i, i ≠ a → i ≠ b → i ∉ T0 a b Mm → ∑ k, (Mm i k : Hyperreal) * f k = 0 := by
    intro i hia hib hi
    have h1 : ∀ l, l ≠ a → l ≠ b → Mm i l = 0 := by
      intro l hla hlb
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, Or.inl ⟨l, hla, hlb, h⟩⟩)
    have h2 : Mm i a + Mm i b = 0 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, Or.inr h⟩)
    have h2' : (Mm i a : Hyperreal) + (Mm i b : Hyperreal) = 0 := by exact_mod_cast h2
    rw [Fintype.sum_eq_add a b hab (fun k hk => by rw [h1 k hk.1 hk.2]; simp)]
    rcases hF with hf | hra | hrb
    · rw [← hf]; linear_combination f a * h2'
    · have h3 : Mm i a = 0 := by rw [hsym]; exact hra i
      have h4 : Mm i b = 0 := by omega
      rw [h3, h4]; simp
    · have h4 : Mm i b = 0 := by rw [hsym]; exact hrb i
      have h3 : Mm i a = 0 := by omega
      rw [h3, h4]; simp
  rw [Fintype.sum_eq_add a b hab (fun i hi => by
    by_cases hiT : i ∈ T0 a b Mm
    · rw [hdT i hiT, zero_mul]
    · rw [hrowF i hi.1 hi.2 hiT, mul_zero])]
  rcases hpair with ⟨ha, hb⟩ | ⟨hd, hfold⟩
  · have h1 : d a * ∑ k, (Mm a k : Hyperreal) * f k = 0 := by
      rcases ha with h | h
      · rw [h, zero_mul]
      · simp [h]
    have h2 : d b * ∑ k, (Mm b k : Hyperreal) * f k = 0 := by
      rcases hb with h | h
      · rw [h, zero_mul]
      · simp [h]
    rw [h1, h2, add_zero]
  · have h1 : ∑ k, (Mm a k : Hyperreal) * f k + ∑ k, (Mm b k : Hyperreal) * f k = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h2 : (Mm a k : Hyperreal) + (Mm b k : Hyperreal) = 0 := by exact_mod_cast hfold k
      linear_combination f k * h2
    rw [hd]; linear_combination d b * h1
lemma bil_eq (hO : OnePair G a b) (Mm : Fin n → Fin n → ℤ) (hsym : ∀ i j, Mm i j = Mm j i)
    (g g0 h h0 : Fin n → Hyperreal) (hg0 : g0 a = g0 b)
    (hgT : ∀ i ∈ T0 a b Mm, g i = g0 i) (hhT : ∀ i ∈ T0 a b Mm, h i = h0 i)
    (hF : h a = h b ∨ (∀ j, Mm a j = 0) ∨ (∀ j, Mm b j = 0))
    (hpg : ((g a = g0 a ∨ ∀ j, Mm a j = 0) ∧ (g b = g0 b ∨ ∀ j, Mm b j = 0)) ∨
      (g a - g0 a = g b - g0 b ∧ ∀ j, Mm a j + Mm b j = 0))
    (hph : ((h a = h0 a ∨ ∀ j, Mm a j = 0) ∧ (h b = h0 b ∨ ∀ j, Mm b j = 0)) ∨
      (h a - h0 a = h b - h0 b ∧ ∀ j, Mm a j + Mm b j = 0)) :
    ∑ i, ∑ k, g i * (Mm i k : Hyperreal) * h k = ∑ i, ∑ k, g0 i * (Mm i k : Hyperreal) * h0 k := by
  have e1 := bil_zero hO Mm hsym (fun i => g i - g0 i) h
    (fun i hi => sub_eq_zero.mpr (hgT i hi)) hF (by
      rcases hpg with ⟨ha, hb⟩ | ⟨hd, hfold⟩
      · exact Or.inl ⟨ha.imp sub_eq_zero.mpr id, hb.imp sub_eq_zero.mpr id⟩
      · exact Or.inr ⟨hd, hfold⟩)
  have e2 := bil_zero hO Mm hsym (fun i => h i - h0 i) g0
    (fun i hi => sub_eq_zero.mpr (hhT i hi)) (Or.inl hg0) (by
      rcases hph with ⟨ha, hb⟩ | ⟨hd, hfold⟩
      · exact Or.inl ⟨ha.imp sub_eq_zero.mpr id, hb.imp sub_eq_zero.mpr id⟩
      · exact Or.inr ⟨hd, hfold⟩)
  have e3 : ∑ k, (h k - h0 k) * ∑ i, (Mm k i : Hyperreal) * g0 i
      = ∑ i, ∑ k, g0 i * (Mm i k : Hyperreal) * (h k - h0 k) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [hsym k i]; ring
  rw [e3] at e2
  have e4 : ∑ i, ∑ k, g i * (Mm i k : Hyperreal) * h k
      - ∑ i, ∑ k, g0 i * (Mm i k : Hyperreal) * h0 k
      = ∑ i, (g i - g0 i) * ∑ k, (Mm i k : Hyperreal) * h k
        + ∑ i, ∑ k, g0 i * (Mm i k : Hyperreal) * (h k - h0 k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2, add_zero] at e4
  exact sub_eq_zero.mp e4
lemma defect_moments_false (hN : NPair G H a b p)
    (h : ∀ j < (T0 a b (dM G H)).card + 1, ∑ i, mx G (dM G H) p i * xs G i ^ j = 0) : False := by
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  have hab := hO.1
  have haT := T0_not_a a b (dM G H)
  set vb : Fin n → Hyperreal := fun i =>
    if i = a then mx G (dM G H) p a + mx G (dM G H) p b else mx G (dM G H) p i with hvb
  have hcard : (Finset.univ : Finset {i // i ∈ insert a (T0 a b (dM G H))}).card
      = (T0 a b (dM G H)).card + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_insert_of_notMem haT]
  have hz := vander_BP (Finset.univ : Finset {i // i ∈ insert a (T0 a b (dM G H))})
    (fun i => xs G i) (fun i => vb i)
    (fun i j hij => Subtype.ext (xs_inj_off hO (N_ne_b hab i.2) (N_ne_b hab j.2) hij))
    (fun j hj => by
      rw [hcard] at hj
      have h1 := h j hj
      rw [sum_nodes hab (dM G H) _ (fun i hia hib hi => by
        rw [mx_invis hO _ p i hia hib hi, zero_mul])] at h1
      rw [Finset.sum_coe_sort (insert a (T0 a b (dM G H))) (fun i => vb i * xs G i ^ j), ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hia : i = a
      · simp only [hvb, hia, if_true, ← xs_pair hO]; ring
      · simp only [hvb, hia, if_false])
  rcases hdef with ⟨i, hia, hib, hi⟩ | hk
  · by_cases hiT : i ∈ T0 a b (dM G H)
    · have h1 := hz ⟨i, Finset.mem_insert_of_mem hiT⟩ (Finset.mem_univ _)
      simp only [hvb, hia, if_false] at h1
      exact hi h1
    · exact hi (mx_invis hO _ p i hia hib hiT)
  · have h1 := hz ⟨a, Finset.mem_insert_self _ _⟩ (Finset.mem_univ _)
    simp only [hvb, if_true] at h1
    exact hk h1
theorem no_cubicQ (hN : NPair G H a b p) (hn : 13 ≤ n)
    (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card) : ¬ CubicOn G H a b := by
  rintro ⟨f0, f1, f2, f3, hf3, hq⟩
  have hS := hN.sys
  have hO := hN.1
  have hab := hO.1
  have hxp := xs_pair hO
  have hp3 := hN.2.2.2.2.1
  have hlow := hN.2.2.2.2.2.1
  have hTn := T0_card_le hab (dM G H)
  have hYc := cprof_Yv hN
  set D3 : Fin n → Hyperreal := fun i =>
    Yv G i - (f0 + f1 * xs G i + f2 * xs G i ^ 2 + f3 * xs G i ^ 3) with hD3
  have hD3c : CProf G H 3 D3 := by
    have h1 := cprof_one G H
    have x1 : CProf G H (0 + 1) (fun i => xs G i * 1) := hS.mulx h1
    have x2 := hS.mulx x1
    have x3 := hS.mulx x2
    have k0 := cprof_mono h1 (show 0 ≤ 3 by norm_num)
    have k1 := cprof_mono x1 (show 0 + 1 ≤ 3 by norm_num)
    have k2 := cprof_mono x2 (show 0 + 1 + 1 ≤ 3 by norm_num)
    have kY := cprof_mono hYc (show 2 ≤ 3 by norm_num)
    have h := cprof_lin (cprof_lin (cprof_lin (cprof_lin kY k0 (-f0)) k1 (-f1)) k2 (-f2))
      x3 (-f3)
    convert h using 1
    funext i
    simp only [hD3]; ring
  have hD3T : ∀ i ∈ T0 a b (dM G H), D3 i = 0 := fun i hi => sub_eq_zero.mpr (hq i hi)
  have hPS := pair_stateQ hN D3 hD3c (by norm_num) hp3 (by omega)
    (Or.inr (Or.inr (Or.inr (by omega)))) hD3T
  have hYsym : D3 a = D3 b → Yv G a = Yv G b := by
    intro h
    simp only [hD3, ← hxp] at h
    linear_combination h
  have hcp : ∀ s, ∃ W, CProf G H ((2 * s + 2) / 3) W ∧ (∀ i, D3 i = 0 → W i = xs G i ^ s) ∧
      (Yv G a = Yv G b → W a = W b) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      match s, ih with
      | 0, _ => exact ⟨_, cprof_one G H, fun i _ => by simp, fun _ => rfl⟩
      | 1, _ =>
        exact ⟨_, (hS.mulx (cprof_one G H) : CProf G H (0 + 1) (fun i => xs G i * 1)),
          fun i _ => by simp, fun _ => by rw [hxp]⟩
      | 2, _ =>
        exact ⟨_, (hS.mulx (hS.mulx (cprof_one G H)) :
          CProf G H (0 + 1 + 1) (fun i => xs G i * (xs G i * 1))), fun i _ => by ring,
          fun _ => by rw [hxp]⟩
      | s + 3, ih =>
        obtain ⟨W0, hW0, e0, s0⟩ := ih s (by omega)
        obtain ⟨W1, hW1, e1, s1⟩ := ih (s + 1) (by omega)
        obtain ⟨W2, hW2, e2, s2⟩ := ih (s + 2) (by omega)
        have hY := cprof_mul hW0 hYc
        have c0 : CProf G H ((2 * (s + 3) + 2) / 3) W0 := cprof_mono hW0 (by omega)
        have c1 : CProf G H ((2 * (s + 3) + 2) / 3) W1 := cprof_mono hW1 (by omega)
        have c2 : CProf G H ((2 * (s + 3) + 2) / 3) W2 := cprof_mono hW2 (by omega)
        have cY := cprof_mono hY (show _ ≤ (2 * (s + 3) + 2) / 3 by omega)
        have hz := cprof_lin c0 c0 (-1)
        have hs := cprof_lin hz
          (cprof_lin (cprof_lin (cprof_lin cY c2 (-f2)) c1 (-f1)) c0 (-f0)) f3⁻¹
        refine ⟨_, hs, fun i hi => ?_, fun hY => ?_⟩
        · have hYi : Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + f3 * xs G i ^ 3 :=
            sub_eq_zero.mp hi
          rw [e0 i hi, e1 i hi, e2 i hi, hYi]
          field_simp
          ring
        · rw [s0 hY, s1 hY, s2 hY, hY]
  have hstate : ∀ (W : Fin n → Hyperreal) (s : ℕ), (∀ i, D3 i = 0 → W i = xs G i ^ s) →
      (Yv G a = Yv G b → W a = W b) →
      ((xs G a * W a = xs G a * xs G a ^ s ∨ ∀ j, dM G H a j = 0) ∧
        (xs G b * W b = xs G b * xs G b ^ s ∨ ∀ j, dM G H b j = 0)) ∨
      (xs G a * W a - xs G a * xs G a ^ s = xs G b * W b - xs G b * xs G b ^ s ∧
        ∀ j, dM G H a j + dM G H b j = 0) := by
    intro W s hW hWs
    rcases hPS with ⟨ha, hb⟩ | ⟨hd, hfold⟩
    · exact Or.inl ⟨ha.imp (fun h => by rw [hW a h]) id, hb.imp (fun h => by rw [hW b h]) id⟩
    · exact Or.inr ⟨by rw [hWs (hYsym hd), hxp], hfold⟩
  have hsymF : ∀ (W : Fin n → Hyperreal) (s : ℕ), (∀ i, D3 i = 0 → W i = xs G i ^ s) →
      (Yv G a = Yv G b → W a = W b) →
      (xs G a * W a = xs G b * W b ∨ (∀ j, dM G H a j = 0) ∨ (∀ j, dM G H b j = 0)) := by
    intro W s hW hWs
    rcases hPS with ⟨ha, hb⟩ | ⟨hd, hfold⟩
    · rcases ha with ha0 | hra
      · rcases hb with hb0 | hrb
        · exact Or.inl (by rw [hW a ha0, hW b hb0, hxp])
        · exact Or.inr (Or.inr hrb)
      · exact Or.inr (Or.inl hra)
    · exact Or.inl (by rw [hWs (hYsym hd), hxp])
  refine defect_moments_false hN fun j hj => ?_
  rcases j with _ | s
  · simp only [pow_zero, mul_one, mx]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul]
    have h2 := hlow 0 (by omega) k
    simp only [mx, pow_zero, mul_one] at h2
    have h3 : ∑ i, (dM G H i k : Hyperreal) = ∑ i, (dM G H k i : Hyperreal) :=
      Finset.sum_congr rfl fun i _ => by rw [dM_symm]
    rw [h3, h2, zero_mul]
  · obtain ⟨U, hU, eU, sU⟩ := hcp s
    obtain ⟨V, hV, eV, sV⟩ := hcp (p - 1)
    have h1 := hS.pairing hU hV (by omega)
    have h2 := bil_eq hO (dM G H) (dM_symm G H) (fun i => xs G i * U i)
      (fun i => xs G i * xs G i ^ s) (fun i => xs G i * V i)
      (fun i => xs G i * xs G i ^ (p - 1)) (by rw [hxp])
      (fun i hi => by rw [eU i (hD3T i hi)]) (fun i hi => by rw [eV i (hD3T i hi)])
      (hsymF V (p - 1) eV sV) (hstate U s eU sU) (hstate V (p - 1) eV sV)
    rw [h2] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : xs G k ^ p = xs G k * xs G k ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h3, pow_succ]; ring
lemma sign_support (hO : OnePair G a b) (w : Fin n → ℤ) (hwb : w b = 0) (hw0 : ∃ j, w j ≠ 0)
    (hw1 : ∀ j, w j = 0 ∨ w j = 1 ∨ w j = -1) (q : ℕ)
    (hq : ∀ e < q, ∑ j, (w j : Hyperreal) * xs G j ^ e = 0) :
    2 * q ≤ (Finset.univ.filter fun j => w j ≠ 0).card := by
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · omega
  have key : ∀ {M : Type} [AddCommGroup M] (f : Fin n → M), f b = 0 →
      ∑ i : {i : Fin n // i ≠ b}, f i = ∑ i, f i := by
    intro M _ f hf
    rw [← Finset.sum_subtype (Finset.univ.erase b) (by simp) f]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hf, zero_add]
  have hinj : Function.Injective fun i : {i : Fin n // i ≠ b} => xs G i := fun i j h =>
    Subtype.ext (xs_inj_off hO i.2 j.2 h)
  have hne : (fun i : {i : Fin n // i ≠ b} => w i) ≠ 0 := by
    obtain ⟨j, hj⟩ := hw0
    intro h
    have hjb : j ≠ b := fun h' => hj (h' ▸ hwb)
    exact hj (congrFun h ⟨j, hjb⟩)
  have h1 := weight_test (fun i : {i : Fin n // i ≠ b} => xs G i) hinj
    (fun i : {i : Fin n // i ≠ b} => w i) hne (q - 1) (fun j hj => by
      rw [key (fun i => (w i : Hyperreal) * xs G i ^ j) (by rw [hwb]; simp)]
      exact hq j (by omega))
  rw [key (fun i => |w i|) (by rw [hwb]; simp)] at h1
  have h2 : ∑ i, |w i| = ((Finset.univ.filter fun j => w j ≠ 0).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hw1 i with h | h | h <;> rw [h] <;> simp
  rw [h2] at h1
  have h3 : ((q - 1 : ℕ) : ℤ) + 1 = q := by omega
  rw [h3] at h1
  exact_mod_cast h1
theorem col_one (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    (w : Fin n → ℤ) (hwb : w b = 0) (hw0 : ∃ j, w j ≠ 0)
    (hw1 : ∀ j, w j = 0 ∨ w j = 1 ∨ w j = -1) {q : ℕ}
    (hq : ∀ e < q, ∑ j, (w j : Hyperreal) * xs G j ^ e = 0)
    {d0 : ℕ} (W : Fin n → Hyperreal) (hW : CProf G H d0 W)
    (hd : d0 + (T0 a b (dM G H)).card ≤ n + 1)
    (hk : W a * mx G (dM G H) p a + W b * mx G (dM G H) p b = 0)
    (hkf : mx G (dM G H) p a + mx G (dM G H) p b = 0)
    (hW1 : ∀ i ∈ T0 a b (dM G H), w i ≠ 0 → W i = 1)
    (hdeg : rQ G H a b p + d0 +
      ((Finset.univ.filter fun j => w j ≠ 0) \ T0 a b (dM G H)).card ≤ 2 * q) :
    ∀ i ∈ T0 a b (dM G H), W i = 1 := by
  have hO := hN.1
  have hab := hO.1
  obtain ⟨_, Hh, hH⟩ := exists_Hq hN
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hH.2.2.2 d0 W W hW (fun _ _ _ => rfl)
  have hQa : ∀ c : Hyperreal, Q.eval (xs G a) = Hh.eval (xs G a) * c := fun c =>
    hQ3 c (by rw [wv_agree G H p W W a rfl, wv_agree G H p W W b rfl, hk, hkf, mul_zero])
  have hQ0 : Q.eval (xs G a) = 0 := by simpa using hQa 0
  have hH0 : Hh.eval (xs G a) = 0 := by
    have h := hQa 1
    rw [hQ0, mul_one] at h
    exact h.symm
  set J := Finset.univ.filter fun j => w j ≠ 0 with hJ
  have hJc : 2 * q ≤ J.card := sign_support hO w hwb hw0 hw1 q hq
  have hsplit : (J ∩ T0 a b (dM G H)).card + (J \ T0 a b (dM G H)).card = J.card :=
    Finset.card_inter_add_card_sdiff J _
  have haJ : a ∉ J ∩ T0 a b (dM G H) := fun h =>
    T0_not_a a b (dM G H) (Finset.mem_inter.mp h).2
  have hz : Q - Hh = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((insert a (J ∩ T0 a b (dM G H))).image (xs G)) (fun z hz => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub]
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h, hQ0, hH0, sub_zero]
      · have hiT := (Finset.mem_inter.mp h).2
        have hiJ := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
        rw [hQ2 i hiT, hW1 i hiT hiJ, mul_one, sub_self]
    · rw [Finset.card_image_of_injOn (fun i hi j hj h => xs_inj_off hO
        (N_ne_b hab (Finset.insert_subset_insert a Finset.inter_subset_right
          (Finset.mem_coe.mp hi)))
        (N_ne_b hab (Finset.insert_subset_insert a Finset.inter_subset_right
          (Finset.mem_coe.mp hj))) h),
        Finset.card_insert_of_notMem haJ]
      have h2 := natDegree_sub_le Q Hh
      have h3 := hH.2.1
      have h4 : (Q - Hh).natDegree ≤ rQ G H a b p + d0 := h2.trans (max_le hQ1 (by omega))
      omega
  intro i hi
  have h1 := remove_excQ hN hcard Hh hH _ (cprof_shift hW (-1)) hd (fun i hi hne => ?_) i hi
  · linear_combination h1
  · have h1 := hQ2 i hi
    rw [sub_eq_zero.mp hz] at h1
    have h2 : Hh.eval (xs G i) * (W i - 1) = 0 := by linear_combination -h1
    have h3 := (mul_eq_zero.mp h2).resolve_left hne
    linear_combination h3
lemma fold_col (G H : SimpleGraph (Fin n)) (a b i : Fin n)
    (h : dM G H a i + dM G H b i = 0) (hne : dM G H a i ≠ 0) :
    aE Hyperreal G i a + aE Hyperreal G i b = 1 := by
  rw [show aE Hyperreal G i a = aE Hyperreal G a i by unfold aE; rw [G.adj_comm],
    show aE Hyperreal G i b = aE Hyperreal G b i by unfold aE; rw [G.adj_comm]]
  by_cases h1 : G.Adj a i <;> by_cases h2 : H.Adj a i <;> by_cases h3 : G.Adj b i <;>
    by_cases h4 : H.Adj b i <;> simp [dM, aE, h1, h2, h3, h4] at h hne ⊢
lemma mx_fold_p (Mm : Fin n → Fin n → ℤ) (hzero : ∀ j, Mm a j + Mm b j = 0) (e : ℕ) :
    mx G Mm e a + mx G Mm e b = 0 := by
  simp only [mx]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : ((Mm a j : ℤ) : Hyperreal) + ((Mm b j : ℤ) : Hyperreal) = 0 := by
    exact_mod_cast hzero j
  rw [← add_mul, h, zero_mul]
theorem t3_col (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    (hzero : ∀ j, dM G H a j + dM G H b j = 0) (ha : ∃ j, dM G H a j ≠ 0)
    {d0 : ℕ} (W : Fin n → Hyperreal) (hW : CProf G H d0 W)
    (hd : d0 + (T0 a b (dM G H)).card ≤ n + 1) (hWab : W a = W b)
    (hWu : ∀ i ∈ T0 a b (dM G H), W i = aE Hyperreal G i a + aE Hyperreal G i b)
    (hdeg : rQ G H a b p + d0 +
      ((Finset.univ.filter fun j => dM G H a j ≠ 0) \ T0 a b (dM G H)).card ≤ 2 * p) :
    ∀ i ∈ T0 a b (dM G H), W i = 1 := by
  have hkf := mx_fold_p (G := G) (dM G H) hzero p
  refine col_one hN hcard (fun j => dM G H a j) hN.2.2.2.1 ha (fun j => dM_cases G H a j)
    (fun e he => hN.2.2.2.2.2.1 e he a) W hW hd ?_ hkf (fun i hi hne => ?_) hdeg
  · rw [hWab, ← mul_add, hkf, mul_zero]
  · rw [hWu i hi]
    exact fold_col G H a b i (hzero i) hne
noncomputable def dvec (G : SimpleGraph (Fin n)) (a b j : Fin n) : ℤ :=
  if j = a ∨ j = b then 0 else aE ℤ G a j - aE ℤ G b j
lemma dvec_cases (G : SimpleGraph (Fin n)) (a b j : Fin n) :
    dvec G a b j = 0 ∨ dvec G a b j = 1 ∨ dvec G a b j = -1 := by
  unfold dvec aE
  split_ifs <;> simp
lemma dvec_mom (hO : OnePair G a b) (e : ℕ) :
    ∑ j, (dvec G a b j : Hyperreal) * xs G j ^ e = uG G e a - uG G e b := by
  have hab := hO.1
  have hx := xs_pair hO
  simp only [uG]
  rw [← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add a b hab]
  · simp only [dvec, true_or, or_true, if_true, Int.cast_zero, zero_mul]
    rw [← hx]
    have h1 : aE Hyperreal G a a = 0 := by simp [aE]
    have h2 : aE Hyperreal G b b = 0 := by simp [aE]
    have h3 : aE Hyperreal G b a = aE Hyperreal G a b := by unfold aE; rw [G.adj_comm]
    rw [h1, h2, h3]; ring
  · intro j hj
    have hj' : ¬ (j = a ∨ j = b) := fun h => h.elim hj.1 hj.2
    simp only [dvec, if_neg hj']
    rw [Int.cast_sub, aE_intCast, aE_intCast]; ring
theorem t1_col (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    (ha0 : ∀ j, dM G H a j = 0) (hb0 : ∀ j, dM G H b j = 0) {q : ℕ}
    (hD : ∀ e < q, uG G e a = uG G e b) (hne : ∃ j, dvec G a b j ≠ 0)
    {d0 : ℕ} (W : Fin n → Hyperreal) (hW : CProf G H d0 W)
    (hd : d0 + (T0 a b (dM G H)).card ≤ n + 1)
    (hWu : ∀ i ∈ T0 a b (dM G H), W i = aE Hyperreal G i a + aE Hyperreal G i b)
    (hdeg : rQ G H a b p + d0 +
      ((Finset.univ.filter fun j => dvec G a b j ≠ 0) \ T0 a b (dM G H)).card ≤ 2 * q) :
    ∀ i ∈ T0 a b (dM G H), W i = 1 := by
  have hO := hN.1
  have hma : mx G (dM G H) p a = 0 := by simp [mx, ha0]
  have hmb : mx G (dM G H) p b = 0 := by simp [mx, hb0]
  refine col_one hN hcard (dvec G a b) (by simp [dvec]) hne (dvec_cases G a b)
    (fun e he => by rw [dvec_mom hO, hD e he, sub_self]) W hW hd (by rw [hma, hmb]; ring)
    (by rw [hma, hmb]; ring) (fun i hi hne' => ?_) hdeg
  rw [hWu i hi]
  have hia := T0_ne_a hi
  have hib := T0_ne_b hi
  have h0 : ¬ (i = a ∨ i = b) := fun h => h.elim hia hib
  rw [show aE Hyperreal G i a = aE Hyperreal G a i by unfold aE; rw [G.adj_comm],
    show aE Hyperreal G i b = aE Hyperreal G b i by unfold aE; rw [G.adj_comm]]
  simp only [dvec, if_neg h0] at hne'
  by_cases h1 : G.Adj a i <;> by_cases h3 : G.Adj b i <;> simp [aE, h1, h3] at hne' ⊢
theorem remove_excQ2 (hN : NPair G H a b p)
    (Hh : Polynomial Hyperreal) (hH : IsHq G H a b p Hh) {d : ℕ} (W : Fin n → Hyperreal)
    (hW : CProf G H d W) (hd : 2 * (rQ G H a b p + d) ≤ n)
    (h0 : ∀ i ∈ T0 a b (dM G H), Hh.eval (xs G i) ≠ 0 → W i = 0) :
    ∀ i ∈ T0 a b (dM G H), W i = 0 := by
  have hS := hN.sys
  have hO := hN.1
  have hab := hO.1
  have haT := T0_not_a a b (dM G H)
  have hbT := T0_not_b a b (dM G H)
  intro i hi
  by_contra hWi
  have hia : i ≠ a := fun h => haT (h ▸ hi)
  have hib : i ≠ b := fun h => hbT (h ▸ hi)
  set Z := (T0 a b (dM G H)).filter fun i => Hh.eval (xs G i) = 0 with hZ
  have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨hi, by
    by_contra h
    exact hWi (h0 i hi h)⟩
  have hZc : Z.card + 1 ≤ rQ G H a b p := hH.2.2.1
  have haZ : a ∉ Z.erase i := fun h => haT (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have hsc : (insert a (Z.erase i)).card = Z.card := by
    rw [Finset.card_insert_of_notMem haZ, Finset.card_erase_add_one hiZ]
  have hV := cp_sep hS hW (insert a (Z.erase i))
  rw [hsc] at hV
  have hVi : (∏ z ∈ insert a (Z.erase i), (xs G i - xs G z)) * W i ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr fun h => ?_) hWi
    rcases Finset.mem_insert.mp hz with h1 | h1
    · rw [h1] at h
      exact hia (xs_inj_off hO hib hab h)
    · have hzT := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).1
      exact (Finset.ne_of_mem_erase h1)
        (xs_inj_off hO hib (T0_ne_b hzT) h).symm
  have hV0 : ∀ l, l ≠ i → (∏ z ∈ insert a (Z.erase i), (xs G l - xs G z)) * W l = 0 ∨
      ∀ e, mx G (dM G H) e l = 0 := by
    intro l hli
    by_cases hla : l = a
    · left
      rw [Finset.prod_eq_zero (Finset.mem_insert_self a _) (by rw [hla, sub_self]), zero_mul]
    by_cases hlb : l = b
    · left
      rw [Finset.prod_eq_zero (Finset.mem_insert_self a _)
        (by rw [hlb, ← xs_pair hO, sub_self]), zero_mul]
    by_cases hlT : l ∈ T0 a b (dM G H)
    · left
      by_cases hlZ : l ∈ Z
      · rw [Finset.prod_eq_zero (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hli, hlZ⟩))
          (sub_self _), zero_mul]
      · rw [h0 l hlT fun h => hlZ (Finset.mem_filter.mpr ⟨hlT, h⟩), mul_zero]
    · right
      exact fun e => mx_invis hO _ e l hla hlb hlT
  have h1 := singleS_removal hO hS hia hib hV (by omega) hV0 hVi
  rcases (Finset.mem_filter.mp hi).2.2.2 with ⟨l, hla, hlb, hl⟩ | h2
  · exact hl (h1.1 l hla hlb)
  · exact h2 h1.2
theorem binary_constR (hN : NPair G H a b p) {d0 : ℕ} (W : Fin n → Hyperreal)
    (hW : CProf G H d0 W) (hd : 2 * (rQ G H a b p + d0) ≤ n)
    (hdeg : 2 * (rQ G H a b p + d0) < (T0 a b (dM G H)).card + 2)
    (hk : W a * mx G (dM G H) p a + W b * mx G (dM G H) p b = 0)
    (hkf : mx G (dM G H) p a + mx G (dM G H) p b = 0)
    (hb : ∀ i ∈ T0 a b (dM G H), W i = 0 ∨ W i = 1) :
    ∃ η : Hyperreal, ∀ i ∈ T0 a b (dM G H), W i = η := by
  have hO := hN.1
  have hab := hO.1
  obtain ⟨_, Hh, hH⟩ := exists_Hq hN
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hH.2.2.2 d0 W W hW (fun _ _ _ => rfl)
  have hQa : ∀ c : Hyperreal, Q.eval (xs G a) = Hh.eval (xs G a) * c := fun c =>
    hQ3 c (by rw [wv_agree G H p W W a rfl, wv_agree G H p W W b rfl, hk, hkf, mul_zero])
  have hQ0 : Q.eval (xs G a) = 0 := by simpa using hQa 0
  have hH0 : Hh.eval (xs G a) = 0 := by
    have h := hQa 1
    rw [hQ0, mul_one] at h
    exact h.symm
  obtain ⟨Q1, rfl⟩ := dvd_iff_isRoot.mpr hQ0
  obtain ⟨H1, rfl⟩ := dvd_iff_isRoot.mpr hH0
  have hXne : (X - C (xs G a) : Polynomial Hyperreal) ≠ 0 := X_sub_C_ne_zero _
  have hH1 : H1 ≠ 0 := fun h => hH.1 (by rw [h, mul_zero])
  have hH1d : H1.natDegree + 1 ≤ rQ G H a b p := by
    have h := hH.2.1
    rw [natDegree_mul hXne hH1, natDegree_X_sub_C] at h
    omega
  have hQ1d : Q1.natDegree + 1 ≤ rQ G H a b p + d0 := by
    by_cases h0 : Q1 = 0
    · rw [h0, natDegree_zero]; omega
    · rw [natDegree_mul hXne h0, natDegree_X_sub_C] at hQ1
      omega
  have hne : ∀ i ∈ T0 a b (dM G H), xs G i - xs G a ≠ 0 := fun i hi =>
    sub_ne_zero.mpr fun h => T0_ne_a hi (xs_inj_off hO (T0_ne_b hi) hab h)
  have hQ2' : ∀ i ∈ T0 a b (dM G H), Q1.eval (xs G i) = H1.eval (xs G i) * W i := by
    intro i hi
    have h := hQ2 i hi
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h
    exact mul_left_cancel₀ (hne i hi) (by linear_combination h)
  have hz : Q1 * (Q1 - H1) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((T0 a b (dM G H)).image (xs G))
      (fun z hz => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_mul, eval_sub, hQ2' i hi]
      rcases hb i hi with h' | h' <;> rw [h'] <;> ring
    · rw [card_image_T0 hO]
      have h1 := natDegree_mul_le (p := Q1) (q := Q1 - H1)
      have h2 := natDegree_sub_le Q1 H1
      have h4 : (Q1 - H1).natDegree + 1 ≤ rQ G H a b p + d0 := by
        rcases le_total Q1.natDegree H1.natDegree with h5 | h5
        · rw [max_eq_right h5] at h2; omega
        · rw [max_eq_left h5] at h2; omega
      omega
  rcases mul_eq_zero.mp hz with h | h
  · refine ⟨0, remove_excQ2 hN _ hH W hW hd fun i hi hne' => ?_⟩
    have h1 := hQ2 i hi
    rw [h, mul_zero, eval_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hne'
  · refine ⟨1, fun i hi => ?_⟩
    have h1 := remove_excQ2 hN _ hH _ (cprof_shift hW (-1)) hd (fun i hi hne' => ?_) i hi
    · linear_combination h1
    · have h1 := hQ2 i hi
      rw [sub_eq_zero.mp h] at h1
      have h2 : ((X - C (xs G a)) * H1).eval (xs G i) * (W i - 1) = 0 := by
        linear_combination -h1
      have h3 := (mul_eq_zero.mp h2).resolve_left hne'
      linear_combination h3
variable {Mm : Fin n → Fin n → ℤ} {CP : ℕ → (Fin n → Hyperreal) → Prop}
lemma cp_zero (hS : Sys G a b Mm CP) (d : ℕ) : CP d (fun _ => 0) := by
  have h1 := cp_smul hS (hS.mono hS.one (Nat.zero_le d)) 0
  simpa using h1
lemma unit_of (hS : Sys G a b Mm CP) {d : ℕ} {W : Fin n → Hyperreal} (hW : CP d W)
    (S : Finset (Fin n)) (V : Fin n → Hyperreal) (c : Hyperreal) (hc : c ≠ 0)
    (h : ∀ k, (∏ z ∈ S, (xs G k - xs G z)) * W k = c * V k) : CP (S.card + d) V := by
  have h1 := cp_smul hS (cp_sep hS hW S) c⁻¹
  convert h1 using 1
  funext k
  rw [h k, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
lemma cp_col (hS : Sys G a b Mm CP) {d : ℕ} {V : Fin n → Hyperreal} (hV : CP d V)
    (c : Hyperreal) (hc : c ≠ 0) (hVc : ∀ j, V j ≠ 0 → xs G j = c)
    (hM : ∀ k, ∑ j, (Mm k j : Hyperreal) * V j = 0) :
    CP (d + 1) (fun k => ∑ j, aE Hyperreal G k j * V j) := by
  have hpt : ∀ j, xs G j * (c⁻¹ * V j) = V j := by
    intro j
    by_cases hj : V j = 0
    · rw [hj]; ring
    · rw [hVc j hj, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have h1 := hS.adj (cp_smul hS hV c⁻¹) (fun k => by simp only [hpt]; exact hM k)
  simp only [hpt] at h1
  exact h1
theorem pairS_zero_at (hO : OnePair G a b) (hS : Sys G a b Mm CP) {d : ℕ}
    {W : Fin n → Hyperreal} (hW : CP d W) (hn : 2 * d < n)
    (h0 : ∀ i, i ≠ a → i ≠ b → W i = 0 ∨ ∀ e, mx G Mm e i = 0) (ha : W a = 0) :
    W b = 0 ∨ ∀ j, Mm b j = 0 := by
  by_cases hb : W b = 0
  · exact Or.inl hb
  right
  have hba0 : Mm b a = 0 := by rw [hS.sym]; exact hS.ab
  have hsb : ∀ j, |Mm b j| ≤ 1 := by
    intro j
    rcases hS.cases b j with h | h | h <;> rw [h] <;> decide
  have hn2 : 2 ≤ n := by
    by_contra h
    exact hO.1 (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  intro j
  refine congrFun (sign_row_zero hO (fun j => Mm b j) hba0 (hS.diag b) hsb (n - d - 2)
    (by omega) fun e he => ?_) j
  have h1 := pairS_moment hO hS hW h0 e (by omega)
  rw [ha, zero_mul, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left hb
lemma unit1 (hO : OnePair G a b) (hS : Sys G a b Mm CP) {d : ℕ} {W : Fin n → Hyperreal}
    (hW : CP d W) (T : Finset (Fin n)) (hT : ∀ k, k ∈ T ↔ W k ≠ 0) {j : Fin n} (hj : j ∈ T)
    (hnp : ¬ (a ∈ T ∧ b ∈ T)) : CP (T.card - 1 + d) (uvec j) := by
  have h := unit_of hS hW (T.erase j) (uvec j) ((∏ z ∈ T.erase j, (xs G j - xs G z)) * W j)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr
      (xs_ne hO (Finset.ne_of_mem_erase hz).symm
        (fun h => hnp ⟨h.1 ▸ hj, h.2 ▸ Finset.mem_of_mem_erase hz⟩)
        (fun h => hnp ⟨h.2 ▸ Finset.mem_of_mem_erase hz, h.1 ▸ hj⟩))) ((hT j).mp hj))
    (fun k => by
      by_cases hk : k = j
      · subst hk; simp [uvec]
      · have h4 : (∏ z ∈ T.erase j, (xs G k - xs G z)) * W k = 0 := by
          by_cases hkT : k ∈ T
          · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, hkT⟩) (sub_self _), zero_mul]
          · rw [not_not.mp ((hT k).not.mp hkT), mul_zero]
        rw [h4]; simp [uvec, hk])
  rwa [Finset.card_erase_of_mem hj] at h
lemma unit2 (hO : OnePair G a b) (hS : Sys G a b Mm CP) {d : ℕ} {W : Fin n → Hyperreal}
    (hW : CP d W) (T : Finset (Fin n)) (hT : ∀ k, k ∈ T ↔ W k ≠ 0) (ha : a ∈ T) (hb : b ∈ T)
    {j : Fin n} (hj : j ∈ T) (hja : j ≠ a) (hjb : j ≠ b) : CP (T.card - 2 + d) (uvec j) := by
  have hab := hO.1
  have hjb' : b ∈ T.erase j := Finset.mem_erase.mpr ⟨hjb.symm, hb⟩
  have h := unit_of hS hW ((T.erase j).erase b) (uvec j)
    ((∏ z ∈ (T.erase j).erase b, (xs G j - xs G z)) * W j)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr
      (xs_ne hO (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)).symm
        (fun h => hja h.1) (fun h => hjb h.1))) ((hT j).mp hj))
    (fun k => by
      by_cases hk : k = j
      · subst hk; simp [uvec]
      · have h4 : (∏ z ∈ (T.erase j).erase b, (xs G k - xs G z)) * W k = 0 := by
          by_cases hkT : k ∈ T
          · by_cases hkb : k = b
            · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hab, Finset.mem_erase.mpr
                ⟨hja.symm, ha⟩⟩) (by rw [hkb, ← xs_pair hO, sub_self]), zero_mul]
            · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkb, Finset.mem_erase.mpr
                ⟨hk, hkT⟩⟩) (sub_self _), zero_mul]
          · rw [not_not.mp ((hT k).not.mp hkT), mul_zero]
        rw [h4]; simp [uvec, hk])
  have hc : ((T.erase j).erase b).card = T.card - 2 := by
    rw [Finset.card_erase_of_mem hjb', Finset.card_erase_of_mem hj]; omega
  rwa [hc] at h
lemma unit3 (hO : OnePair G a b) (hS : Sys G a b Mm CP) {d : ℕ} {W : Fin n → Hyperreal}
    (hW : CP d W) (T : Finset (Fin n)) (hT : ∀ k, k ∈ T ↔ W k ≠ 0) (ha : a ∈ T) (hb : b ∈ T)
    (hWab : W a = W b) : CP (T.card - 2 + d) (fun k => uvec a k + uvec b k) := by
  have hab := hO.1
  have hx := xs_pair hO
  have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h := unit_of hS hW ((T.erase a).erase b) (fun k => uvec a k + uvec b k)
    ((∏ z ∈ (T.erase a).erase b, (xs G a - xs G z)) * W a)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr
      (xs_ne hO (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)).symm
        (fun h => (Finset.ne_of_mem_erase hz) h.2)
        (fun h => hab h.1))) ((hT a).mp ha))
    (fun k => by
      by_cases hka : k = a
      · subst hka; simp [uvec, hab]
      by_cases hkb : k = b
      · subst hkb; simp [uvec, hab.symm, hx, hWab]
      · have h4 : (∏ z ∈ (T.erase a).erase b, (xs G k - xs G z)) * W k = 0 := by
          by_cases hkT : k ∈ T
          · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkb, Finset.mem_erase.mpr
              ⟨hka, hkT⟩⟩) (sub_self _), zero_mul]
          · rw [not_not.mp ((hT k).not.mp hkT), mul_zero]
        rw [h4]; simp [uvec, hka, hkb])
  have hc : ((T.erase a).erase b).card = T.card - 2 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
  rwa [hc] at h
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n} {p : ℕ}
noncomputable def nu (a b : Fin n) (R : Finset (Fin n)) : ℕ :=
  if a ∈ R ∧ b ∈ R then R.card - 1 else R.card
noncomputable def kap (a b : Fin n) (R : Finset (Fin n)) (s : Bool) : ℕ :=
  1 + nu a b R + (if s = true then 1 else 0)
def SymSt (a b : Fin n) (R : Finset (Fin n)) (s : Bool) : Prop := a ∈ R ∧ b ∈ R ∧ s = false
noncomputable def Vst (a b : Fin n) (R : Finset (Fin n)) (s : Bool) (l : Fin n) :
    Fin n → Hyperreal := fun k =>
  if SymSt a b R s then (if l = a then uvec a k + uvec b k else if l = b then 0 else uvec l k)
  else uvec l k
lemma kap_both {R : Finset (Fin n)} {s : Bool} (ha : a ∈ R) (hb : b ∈ R) :
    kap a b R s = R.card + (if s = true then 1 else 0) := by
  have := Finset.card_pos.mpr ⟨a, ha⟩
  simp only [kap, nu, if_pos (And.intro ha hb)]
  omega
lemma kap_nb {R : Finset (Fin n)} {s : Bool} (h : ¬ (a ∈ R ∧ b ∈ R)) :
    kap a b R s = 1 + R.card + (if s = true then 1 else 0) := by
  simp only [kap, nu, if_neg h]
lemma uvec_sum (R : Finset (Fin n)) (c : Fin n → Hyperreal) (k : Fin n) :
    ∑ l ∈ R, c l * uvec l k = if k ∈ R then c k else 0 := by
  simp only [uvec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
lemma Vst_sum {R : Finset (Fin n)} {s : Bool} (hab : a ≠ b) (c : Fin n → Hyperreal)
    (k : Fin n) :
    ∑ l ∈ R, c l * Vst a b R s l k
      = if SymSt a b R s ∧ k = b then c a else if k ∈ R then c k else 0 := by
  by_cases hs : SymSt a b R s
  · have haR := hs.1
    have hbR := hs.2.1
    have hterm : ∀ l, c l * Vst a b R s l k = c l * uvec l k
        + (if l = a then c a * uvec b k else 0) - (if l = b then c b * uvec b k else 0) := by
      intro l
      simp only [Vst, if_pos hs]
      by_cases hla : l = a
      · rw [if_pos hla, if_pos hla, if_neg (fun h => hab (hla.symm.trans h)), hla]; ring
      · by_cases hlb : l = b
        · rw [if_neg hla, if_pos hlb, if_neg hla, if_pos hlb, hlb]; ring
        · rw [if_neg hla, if_neg hlb, if_neg hla, if_neg hlb]; ring
    have e1 : ∑ l ∈ R, (if l = a then c a * uvec b k else 0) = c a * uvec b k := by
      rw [Finset.sum_ite_eq' R a (fun _ => c a * uvec b k), if_pos haR]
    have e2 : ∑ l ∈ R, (if l = b then c b * uvec b k else 0) = c b * uvec b k := by
      rw [Finset.sum_ite_eq' R b (fun _ => c b * uvec b k), if_pos hbR]
    rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      uvec_sum, e1, e2]
    by_cases hkb : k = b
    · rw [hkb, if_pos hbR, if_pos ⟨hs, rfl⟩]
      simp [uvec]
    · rw [if_neg (show ¬ (SymSt a b R s ∧ k = b) from fun h => hkb h.2)]
      simp [uvec, hkb]
  · have h1 : ∀ l, c l * Vst a b R s l k = c l * uvec l k := fun l => by
      simp only [Vst, if_neg hs]
    rw [Finset.sum_congr rfl fun l _ => h1 l, uvec_sum,
      if_neg (show ¬ (SymSt a b R s ∧ k = b) from fun h => hs h.1)]
def Ctx (G H : SimpleGraph (Fin n)) (a b : Fin n) (E : Finset (Fin n)) (fr : Prop) : Prop :=
  T0 a b (dM G H) ⊆ E ∧ a ∉ E ∧ b ∉ E ∧
  (¬ fr → ∀ (d : ℕ) (W : Fin n → Hyperreal), CProf G H d W → 1 ≤ d →
    (∀ i ∈ T0 a b (dM G H), W i = 0) →
    ((W a = 0 ∧ d + (T0 a b (dM G H)).card ≤ n + 1) ∨
      ((W a = 0 ∨ W b = 0 ∨ W a = W b ∨ 4 * d < n) ∧ d + (T0 a b (dM G H)).card ≤ n)) →
    W a = W b) ∧
  (¬ fr → ∀ (d : ℕ) (W : Fin n → Hyperreal), CProf G H d W →
    (∀ i ∈ T0 a b (dM G H), W i = 0) → W a = W b →
    (Finset.univ.filter fun j => W j ≠ 0 ∧ j ≠ b).card + d + (T0 a b (dM G H)).card ≤ n + 1 →
    ∀ i ∈ E, W i = 0) ∧
  (fr → E = T0 a b (dM G H))
def Good0 (G H : SimpleGraph (Fin n)) (a b : Fin n) (E : Finset (Fin n)) (fr : Prop)
    (R : Finset (Fin n)) (s : Bool) : Prop :=
  (∀ i ∈ R, i ∉ E) ∧ (∀ l ∈ R, CProf G H (kap a b R s) (Vst a b R s l)) ∧
  (s = true → fr ∧ a ∈ R ∧ b ∈ R) ∧ (¬ fr → (a ∈ R ↔ b ∈ R))
theorem ext_state (hN : NPair G H a b p) {E : Finset (Fin n)} {fr : Prop}
    (hC : Ctx G H a b E fr) {R : Finset (Fin n)} {s : Bool} (hG : Good0 G H a b E fr R s)
    (W : Fin n → Hyperreal) (hW : CProf G H (kap a b R s + 1) W)
    (hWT : ∀ i ∈ T0 a b (dM G H), W i = 0) (hWR : ∀ k ∈ R, k ≠ b → W k = 0)
    (hWb : b ∈ R → W b ≠ 0 → a ∈ R ∧ s = false)
    (hW3 : W a = 0 ∨ W b = 0 ∨ W a = W b ∨ (¬ fr ∧ 4 * (kap a b R s + 1) < n)) :
    ∃ R' s', Good0 G H a b E fr R' s' ∧ R ⊆ R' ∧ (∀ j, W j ≠ 0 → j ∈ R') ∧
      ((∃ j, W j ≠ 0) → 2 * R.card + (if s = true then 1 else 0)
        < 2 * R'.card + (if s' = true then 1 else 0)) := by
  have hS := hN.sys
  have hO := hN.1
  have hab := hO.1
  obtain ⟨hTE, haE, hbE, hsymP, hsymE, hfrE⟩ := hC
  obtain ⟨g1, g2, g4, g5⟩ := hG
  have hRT0 : Disjoint R (T0 a b (dM G H)) :=
    Finset.disjoint_left.mpr fun i hi h => g1 i hi (hTE h)
  have hn2 : a ∉ R → b ∉ R → R.card + (T0 a b (dM G H)).card + 2 ≤ n := by
    intro h1 h2
    have hd : Disjoint (insert a (insert b R)) (T0 a b (dM G H)) := by
      rw [Finset.disjoint_left]
      intro k hk hkT
      rcases Finset.mem_insert.mp hk with h | h
      · exact T0_not_a a b _ (h ▸ hkT)
      rcases Finset.mem_insert.mp h with h | h
      · exact T0_not_b a b _ (h ▸ hkT)
      · exact Finset.disjoint_left.mp hRT0 h hkT
    have h3 := Finset.card_le_univ (insert a (insert b R) ∪ T0 a b (dM G H))
    rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem (by simp [hab, h1]),
      Finset.card_insert_of_notMem h2, Fintype.card_fin] at h3
    omega
  have hsF : ¬ fr → s = false := fun hf => by
    cases hs : s
    · rfl
    · exact absurd (g4 hs).1 hf
  have hif : s = false → (if s = true then 1 else 0) = 0 := fun h => by rw [h]; rfl
  have hsymW : ¬ fr → W a = W b := by
    intro hf
    have hs := hsF hf
    refine hsymP hf _ W hW (by omega) hWT ?_
    by_cases haR : a ∈ R
    · have hbR := (g5 hf).mp haR
      left
      refine ⟨hWR a haR hab, ?_⟩
      have h1 := Finset.card_le_univ (R ∪ T0 a b (dM G H))
      rw [Finset.card_union_of_disjoint hRT0, Fintype.card_fin] at h1
      rw [kap_both haR hbR, hif hs]; omega
    · have hbR : b ∉ R := fun h => haR ((g5 hf).mpr h)
      right
      refine ⟨?_, ?_⟩
      · rcases hW3 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h.2))
      · have := hn2 haR hbR
        rw [kap_nb (fun h => haR h.1), hif hs]; omega
  set T := Finset.univ.filter fun j => W j ≠ 0 with hTdef
  have hT : ∀ k, k ∈ T ↔ W k ≠ 0 := fun k => by simp [hTdef]
  have hWRs : ¬ fr → ∀ k ∈ R, W k = 0 := by
    intro hf k hk
    by_cases hkb : k = b
    · rw [hkb, ← hsymW hf]
      exact hWR a ((g5 hf).mpr (hkb ▸ hk)) hab
    · exact hWR k hk hkb
  have hWE : ∀ i ∈ E, W i = 0 := by
    by_cases hf : fr
    · rw [hfrE hf]; exact hWT
    · refine hsymE hf _ W hW hWT (hsymW hf) ?_
      set S := Finset.univ.filter fun j => W j ≠ 0 ∧ j ≠ b with hSdef
      have hs := hsF hf
      have hSR : Disjoint S R := Finset.disjoint_left.mpr fun k hk hkR =>
        (Finset.mem_filter.mp hk).2.1 (hWRs hf k hkR)
      have hST : Disjoint S (T0 a b (dM G H)) := Finset.disjoint_left.mpr fun k hk h =>
        (Finset.mem_filter.mp hk).2.1 (hWT k h)
      have hbS : b ∉ S := fun h => (Finset.mem_filter.mp h).2.2 rfl
      by_cases haR : a ∈ R
      · have hbR := (g5 hf).mp haR
        have h1 := Finset.card_le_univ (S ∪ (R ∪ T0 a b (dM G H)))
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hSR, hST⟩),
          Finset.card_union_of_disjoint hRT0, Fintype.card_fin] at h1
        rw [kap_both haR hbR, hif hs]; omega
      · have hbR : b ∉ R := fun h => haR ((g5 hf).mpr h)
        have hd : Disjoint (insert b S) (R ∪ T0 a b (dM G H)) := by
          rw [Finset.disjoint_left]
          intro k hk hk2
          rcases Finset.mem_insert.mp hk with h | h
          · rcases Finset.mem_union.mp hk2 with h2 | h2
            · exact hbR (h ▸ h2)
            · exact T0_not_b a b _ (h ▸ h2)
          · rcases Finset.mem_union.mp hk2 with h2 | h2
            · exact Finset.disjoint_left.mp hSR h h2
            · exact Finset.disjoint_left.mp hST h h2
        have h1 := Finset.card_le_univ (insert b S ∪ (R ∪ T0 a b (dM G H)))
        rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hRT0,
          Finset.card_insert_of_notMem hbS, Fintype.card_fin] at h1
        rw [kap_nb (fun h => haR h.1), hif hs]; omega
  have hTE' : ∀ j ∈ T, j ∉ E := fun j hj h => (hT j).mp hj (hWE j h)
  have hnew : ∀ j, W j ≠ 0 → j ∈ R ∪ T := fun j hj => Finset.mem_union_right _ ((hT j).mpr hj)
  have hg1 : ∀ i ∈ R ∪ T, i ∉ E := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact g1 i h
    · exact hTE' i h
  by_cases hc1 : b ∈ R ∧ W b ≠ 0
  ·
    obtain ⟨hbR, hWb'⟩ := hc1
    obtain ⟨haR, hs⟩ := hWb hbR hWb'
    have hf : fr := by
      by_contra hf
      exact hWb' (hWRs hf b hbR)
    have haW : W a = 0 := hWR a haR hab
    have haT : a ∉ T := fun h => (hT a).mp h haW
    have hbT : b ∈ T := (hT b).mpr hWb'
    have hnp : ¬ (a ∈ T ∧ b ∈ T) := fun h => haT h.1
    have hRT : R ∩ T ⊆ {b} := by
      intro k hk
      rw [Finset.mem_singleton]
      by_contra hkb
      exact (hT k).mp (Finset.mem_inter.mp hk).2 (hWR k (Finset.mem_inter.mp hk).1 hkb)
    have hcard : R.card + T.card ≤ (R ∪ T).card + 1 := by
      have h1 := Finset.card_union_add_card_inter R T
      have h2 := Finset.card_le_card hRT
      rw [Finset.card_singleton] at h2
      omega
    have haR' : a ∈ R ∪ T := Finset.mem_union_left _ haR
    have hbR' : b ∈ R ∪ T := Finset.mem_union_left _ hbR
    have hns : ¬ SymSt a b (R ∪ T) true := fun h => absurd h.2.2 (by decide)
    have hk0 : kap a b R s = R.card := by rw [kap_both haR hbR, hif hs]; rfl
    have hk1 : kap a b (R ∪ T) true = (R ∪ T).card + 1 := by rw [kap_both haR' hbR']; rfl
    have hsym0 : SymSt a b R s := ⟨haR, hbR, hs⟩
    have hunit : ∀ j ∈ T, CProf G H (kap a b (R ∪ T) true) (uvec j) := fun j hj =>
      hS.mono (unit1 hO hS hW T hT hj hnp) (by
        rw [hk1, hk0]
        have := Finset.card_pos.mpr ⟨j, hj⟩
        omega)
    refine ⟨R ∪ T, true, ⟨hg1, ?_, fun _ => ⟨hf, haR', hbR'⟩, fun h => absurd hf h⟩,
      Finset.subset_union_left, hnew, fun _ => ?_⟩
    · intro l hl
      have hV : Vst a b (R ∪ T) true l = uvec l := by
        funext k; simp only [Vst, if_neg hns]
      rw [hV]
      by_cases hlT : l ∈ T
      · exact hunit l hlT
      · have hlR : l ∈ R := (Finset.mem_union.mp hl).resolve_right hlT
        have hlb : l ≠ b := fun h => hlT (h ▸ hbT)
        have h2 := g2 l hlR
        by_cases hla : l = a
        · have h3 : CProf G H (kap a b R s) (fun k => uvec a k + uvec b k) := by
            have h5 := g2 a haR
            have h6 : Vst a b R s a = fun k => uvec a k + uvec b k := by
              funext k; simp only [Vst, if_pos hsym0, if_true]
            rwa [h6] at h5
          have h4 := hS.lin (hS.mono h3 (by rw [hk1, hk0]; omega)) (hunit b hbT) (-1)
          rw [hla]
          convert h4 using 1
          funext k; ring
        · have h3 : Vst a b R s l = uvec l := by
            funext k; simp only [Vst, if_pos hsym0, if_neg hla, if_neg hlb]
          rw [h3] at h2
          exact hS.mono h2 (by rw [hk1, hk0]; omega)
    · have h1 := Finset.card_le_card (Finset.subset_union_left (s₁ := R) (s₂ := T))
      rw [hif hs, if_pos rfl]; omega
  · have hWRall : ∀ k ∈ R, W k = 0 := by
      intro k hk
      by_cases hkb : k = b
      · by_contra hne
        exact hc1 ⟨hkb ▸ hk, hkb ▸ hne⟩
      · exact hWR k hk hkb
    have hRT : Disjoint R T := Finset.disjoint_left.mpr fun k hk hkT =>
      (hT k).mp hkT (hWRall k hk)
    have hcard : (R ∪ T).card = R.card + T.card := Finset.card_union_of_disjoint hRT
    have hmeas : ∀ s' : Bool, (s = true → s' = true) → (∃ j, W j ≠ 0) →
        2 * R.card + (if s = true then 1 else 0)
          < 2 * (R ∪ T).card + (if s' = true then 1 else 0) := by
      rintro s' hss ⟨j, hj⟩
      have := Finset.card_pos.mpr ⟨j, (hT j).mpr hj⟩
      rw [hcard]
      split_ifs with h1 h2 <;> first | omega | exact absurd (hss h1) h2
    by_cases hboth : a ∈ T ∧ b ∈ T
    ·
      obtain ⟨haT, hbT⟩ := hboth
      have haR : a ∉ R := fun h => Finset.disjoint_left.mp hRT h haT
      have hbR : b ∉ R := fun h => Finset.disjoint_left.mp hRT h hbT
      have hs : s = false := by
        cases hs : s
        · rfl
        · exact absurd (g4 hs).2.1 haR
      have hWab : W a = W b := by
        by_cases hf : fr
        · rcases hW3 with h | h | h | h
          · exact absurd h ((hT a).mp haT)
          · exact absurd h ((hT b).mp hbT)
          · exact h
          · exact absurd hf h.1
        · exact hsymW hf
      have haR' : a ∈ R ∪ T := Finset.mem_union_right _ haT
      have hbR' : b ∈ R ∪ T := Finset.mem_union_right _ hbT
      have hsym1 : SymSt a b (R ∪ T) false := ⟨haR', hbR', rfl⟩
      have hns0 : ¬ SymSt a b R s := fun h => haR h.1
      have hk0 : kap a b R s = 1 + R.card := by rw [kap_nb (fun h => haR h.1), hif hs]; rfl
      have hk1 : kap a b (R ∪ T) false = R.card + T.card := by
        rw [kap_both haR' hbR', hcard]; rfl
      have hT2 : 2 ≤ T.card := by
        have h1 := Finset.card_le_card (show ({a, b} : Finset (Fin n)) ⊆ T from by
          intro k hk
          rcases Finset.mem_insert.mp hk with h | h
          · rw [h]; exact haT
          · rw [Finset.mem_singleton.mp h]; exact hbT)
        rwa [Finset.card_pair hab] at h1
      refine ⟨R ∪ T, false, ⟨hg1, ?_, fun h => absurd h (by decide),
        fun _ => ⟨fun _ => hbR', fun _ => haR'⟩⟩, Finset.subset_union_left, hnew,
        hmeas false (fun h => by rw [hs] at h; exact h)⟩
      intro l hl
      by_cases hla : l = a
      · have hV : Vst a b (R ∪ T) false l = fun k => uvec a k + uvec b k := by
          funext k; simp only [Vst, if_pos hsym1, if_pos hla]
        rw [hV]
        exact hS.mono (unit3 hO hS hW T hT haT hbT hWab) (by rw [hk1, hk0]; omega)
      by_cases hlb : l = b
      · have hV : Vst a b (R ∪ T) false l = fun _ => 0 := by
          funext k; simp only [Vst, if_pos hsym1, if_neg hla, if_pos hlb]
        rw [hV]; exact cp_zero hS _
      · have hV : Vst a b (R ∪ T) false l = uvec l := by
          funext k; simp only [Vst, if_pos hsym1, if_neg hla, if_neg hlb]
        rw [hV]
        rcases Finset.mem_union.mp hl with h | h
        · have h2 := g2 l h
          have h3 : Vst a b R s l = uvec l := by funext k; simp only [Vst, if_neg hns0]
          rw [h3] at h2
          exact hS.mono h2 (by rw [hk1, hk0]; omega)
        · exact hS.mono (unit2 hO hS hW T hT haT hbT h hla hlb) (by rw [hk1, hk0]; omega)
    · have hunit : ∀ j ∈ T, CProf G H (T.card - 1 + (kap a b R s + 1)) (uvec j) :=
        fun j hj => unit1 hO hS hW T hT hj hboth
      by_cases hpT : a ∈ T ∨ b ∈ T
      ·
        have hf : fr := by
          by_contra hf
          have h := hsymW hf
          rcases hpT with h1 | h1
          · exact hboth ⟨h1, (hT b).mpr (h ▸ (hT a).mp h1)⟩
          · exact hboth ⟨(hT a).mpr (h.symm ▸ (hT b).mp h1), h1⟩
        have hnR : ¬ (a ∈ R ∧ b ∈ R) := by
          rintro ⟨h1, h2⟩
          rcases hpT with h | h
          · exact Finset.disjoint_left.mp hRT h1 h
          · exact Finset.disjoint_left.mp hRT h2 h
        have hs : s = false := by
          cases hs : s
          · rfl
          · exact absurd (g4 hs).2 hnR
        have hns0 : ¬ SymSt a b R s := fun h => hnR ⟨h.1, h.2.1⟩
        have hk0 : kap a b R s = 1 + R.card := by rw [kap_nb hnR, hif hs]; rfl
        have hTpos : 0 < T.card := by
          rcases hpT with h | h <;> exact Finset.card_pos.mpr ⟨_, h⟩
        have hold : ∀ l ∈ R, CProf G H (1 + R.card) (uvec l) := fun l hl => by
          have h2 := g2 l hl
          have h3 : Vst a b R s l = uvec l := by funext k; simp only [Vst, if_neg hns0]
          rwa [h3, hk0] at h2
        by_cases hb2 : a ∈ R ∪ T ∧ b ∈ R ∪ T
        · have hk1 : kap a b (R ∪ T) true = R.card + T.card + 1 := by
            rw [kap_both hb2.1 hb2.2, hcard]; rfl
          have hns : ¬ SymSt a b (R ∪ T) true := fun h => absurd h.2.2 (by decide)
          refine ⟨R ∪ T, true, ⟨hg1, ?_, fun _ => ⟨hf, hb2.1, hb2.2⟩, fun h => absurd hf h⟩,
            Finset.subset_union_left, hnew, hmeas true (fun _ => rfl)⟩
          intro l hl
          have hV : Vst a b (R ∪ T) true l = uvec l := by
            funext k; simp only [Vst, if_neg hns]
          rw [hV]
          rcases Finset.mem_union.mp hl with h | h
          · exact hS.mono (hold l h) (by rw [hk1]; omega)
          · exact hS.mono (hunit l h) (by rw [hk1, hk0]; omega)
        · have hk1 : kap a b (R ∪ T) false = 1 + (R.card + T.card) := by
            rw [kap_nb hb2, hcard]; rfl
          have hns : ¬ SymSt a b (R ∪ T) false := fun h => hb2 ⟨h.1, h.2.1⟩
          refine ⟨R ∪ T, false, ⟨hg1, ?_, fun h => absurd h (by decide), fun h => absurd hf h⟩,
            Finset.subset_union_left, hnew, hmeas false (fun h => by rw [hs] at h; exact h)⟩
          intro l hl
          have hV : Vst a b (R ∪ T) false l = uvec l := by
            funext k; simp only [Vst, if_neg hns]
          rw [hV]
          rcases Finset.mem_union.mp hl with h | h
          · exact hS.mono (hold l h) (by rw [hk1]; omega)
          · exact hS.mono (hunit l h) (by rw [hk1, hk0]; omega)
      ·
        have haT : a ∉ T := fun h => hpT (Or.inl h)
        have hbT : b ∉ T := fun h => hpT (Or.inr h)
        have hma : a ∈ R ∪ T ↔ a ∈ R := by simp [Finset.mem_union, haT]
        have hmb : b ∈ R ∪ T ↔ b ∈ R := by simp [Finset.mem_union, hbT]
        have hsymiff : SymSt a b (R ∪ T) s ↔ SymSt a b R s := by
          unfold SymSt; rw [hma, hmb]
        have hk1 : kap a b (R ∪ T) s = kap a b R s + T.card := by
          by_cases hRb : a ∈ R ∧ b ∈ R
          · rw [kap_both (hma.mpr hRb.1) (hmb.mpr hRb.2), kap_both hRb.1 hRb.2, hcard]; omega
          · rw [kap_nb (fun h => hRb ⟨hma.mp h.1, hmb.mp h.2⟩), kap_nb hRb, hcard]; omega
        have hVeq : ∀ l, Vst a b (R ∪ T) s l = Vst a b R s l := by
          intro l
          funext k
          by_cases h : SymSt a b R s
          · simp only [Vst, if_pos h, if_pos (hsymiff.mpr h)]
          · simp only [Vst, if_neg h, if_neg (fun h' => h (hsymiff.mp h'))]
        refine ⟨R ∪ T, s, ⟨hg1, ?_, fun h => ⟨(g4 h).1, hma.mpr (g4 h).2.1, hmb.mpr (g4 h).2.2⟩,
          fun hf => by rw [hma, hmb]; exact g5 hf⟩, Finset.subset_union_left, hnew,
          hmeas s id⟩
        intro l hl
        rw [hVeq]
        rcases Finset.mem_union.mp hl with h | h
        · exact hS.mono (g2 l h) (by rw [hk1]; omega)
        · have hla : l ≠ a := fun h' => haT (h' ▸ h)
          have hlb : l ≠ b := fun h' => hbT (h' ▸ h)
          have hV : Vst a b R s l = uvec l := by
            funext k
            by_cases h' : SymSt a b R s
            · simp only [Vst, if_pos h', if_neg hla, if_neg hlb]
            · simp only [Vst, if_neg h']
          rw [hV]
          have := Finset.card_pos.mpr ⟨l, h⟩
          exact hS.mono (hunit l h) (by rw [hk1]; omega)
theorem closure_false (hN : NPair G H a b p) (hn : 20 ≤ n)
    (hzero : ∀ j, dM G H a j + dM G H b j = 0)
    (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card)
    {E : Finset (Fin n)} {fr : Prop} (hC : Ctx G H a b E fr)
    (hMcol : ∀ i, i ∉ E → i ≠ a → i ≠ b → ∀ k, dM G H k i = 0)
    (hfree : fr → (∀ j, dM G H a j = 0) ∧ (∀ j, dM G H b j = 0) ∧ Yv G a = Yv G b)
    (hbin : ∀ (d0 : ℕ) (W : Fin n → Hyperreal), CProf G H d0 W →
      (d0 + (T0 a b (dM G H)).card ≤ n + 1 ∨ (fr ∧ d0 + (T0 a b (dM G H)).card ≤ n + 2)) →
      (∀ i, W i = 0 ∨ W i = 1) → ∃ η : Hyperreal, ∀ i ∈ T0 a b (dM G H), W i = η)
    (hcolP : ∀ d0 : ℕ, CProf G H d0 (fun k => aE Hyperreal G k a + aE Hyperreal G k b) →
      d0 + E.card ≤ n + 1 →
      ∃ c : Hyperreal, ∀ i ∈ T0 a b (dM G H), aE Hyperreal G i a + aE Hyperreal G i b = c)
    (hq : QuadOn G H a b) : False := by
  obtain ⟨f0, f1, f2, hq⟩ := hq
  have hS := hN.sys
  have hO := hN.1
  have hab := hO.1
  have hxp := xs_pair hO
  have hp3 := hN.2.2.2.2.1
  have hnp := (exists_Hq hN).1
  have hYc := cprof_Yv hN
  have hsym := dM_symm G H
  have hTE := hC.1
  have haE := hC.2.1
  have hbE := hC.2.2.1
  have hT0ne : (T0 a b (dM G H)).Nonempty := Finset.card_pos.mp (by omega)
  set D : Fin n → Hyperreal := fun i => Yv G i - (f0 + f1 * xs G i + f2 * xs G i ^ 2) with hD
  have hDc : CProf G H 2 D := by
    have h1 := cprof_one G H
    have x1 : CProf G H (0 + 1) (fun i => xs G i * 1) := hS.mulx h1
    have x2 := hS.mulx x1
    have k0 := cprof_mono h1 (show 0 ≤ 2 by norm_num)
    have k1 := cprof_mono x1 (show 0 + 1 ≤ 2 by norm_num)
    have h := cprof_lin (cprof_lin (cprof_lin hYc k0 (-f0)) k1 (-f1)) x2 (-f2)
    convert h using 1
    funext i
    simp only [hD]; ring
  have hDT : ∀ i ∈ T0 a b (dM G H), D i = 0 := fun i hi => sub_eq_zero.mpr (hq i hi)
  have hex : ∃ x : Finset (Fin n) × Bool, Good0 G H a b E fr x.1 x.2 ∧
      ∀ i, i ∉ x.1 → Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 := by
    have hk : kap a b (∅ : Finset (Fin n)) false = 1 := by simp [kap, nu]
    have hG0 : Good0 G H a b E fr ∅ false :=
      ⟨by simp, by simp, fun h => absurd h (by decide), fun _ => by simp⟩
    obtain ⟨R', s', hG', _, hsupp, _⟩ := ext_state hN hC hG0 D (by rw [hk]; exact hDc) hDT
      (by simp) (by simp) (by
        by_cases hf : fr
        · right; right; left
          simp only [hD]
          rw [(hfree hf).2.2, hxp]
        · right; right; right
          exact ⟨hf, by rw [hk]; omega⟩)
    exact ⟨(R', s'), hG', fun i hi => by
      have h : D i = 0 := by
        by_contra h
        exact hi (hsupp i h)
      exact sub_eq_zero.mp h⟩
  obtain ⟨⟨R, s⟩, hR, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun x : Finset (Fin n) × Bool => Good0 G H a b E fr x.1 x.2 ∧
      ∀ i, i ∉ x.1 → Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2)
    (fun x => 2 * x.1.card + (if x.2 = true then 1 else 0))
    (by obtain ⟨x, hx⟩ := hex; exact ⟨x, by simpa using hx⟩)
  have hG : Good0 G H a b E fr R s := (Finset.mem_filter.mp hR).2.1
  have hR3 : ∀ i, i ∉ R → Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 :=
    (Finset.mem_filter.mp hR).2.2
  have hext0 : ∀ W : Fin n → Hyperreal, CProf G H (kap a b R s + 1) W →
      (∀ i ∈ T0 a b (dM G H), W i = 0) → (∀ k ∈ R, k ≠ b → W k = 0) →
      (b ∈ R → W b ≠ 0 → a ∈ R ∧ s = false) →
      (W a = 0 ∨ W b = 0 ∨ W a = W b ∨ (¬ fr ∧ 4 * (kap a b R s + 1) < n)) →
      ∀ j, W j = 0 := by
    intro W hW h1 h2 h3 h4 j
    by_contra hj
    obtain ⟨R', s', hG', hsub, _, hlt⟩ := ext_state hN hC hG W hW h1 h2 h3 h4
    have h5 : 2 * R'.card + (if s' = true then 1 else 0)
        ≤ 2 * R.card + (if s = true then 1 else 0) :=
      hmax (R', s') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG',
        fun i hi => hR3 i fun h => hi (hsub h)⟩)
    exact absurd h5 (not_le.mpr (hlt ⟨j, hj⟩))
  have hg1 := hG.1
  have hg2 := hG.2.1
  have hg4 := hG.2.2.1
  have hg5 := hG.2.2.2
  have hRT0 : ∀ i ∈ T0 a b (dM G H), i ∉ R := fun i hi h => hg1 i h (hTE hi)
  have hRE : R.card + E.card ≤ n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hg1)]
    simpa using Finset.card_le_univ (R ∪ E)
  have hET : (T0 a b (dM G H)).card ≤ E.card := Finset.card_le_card hTE
  have hR1 : ¬ (a ∈ R ∧ b ∈ R) → R.card + 1 + E.card ≤ n := by
    intro h
    obtain ⟨v, hv1, hv2⟩ : ∃ v, v ∉ R ∧ v ∉ E := by
      by_cases ha : a ∈ R
      · exact ⟨b, fun hb => h ⟨ha, hb⟩, hbE⟩
      · exact ⟨a, ha, haE⟩
    have h1 := Finset.card_le_univ (insert v R ∪ E)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k hk hkE => by
      rcases Finset.mem_insert.mp hk with h2 | h2
      · exact hv2 (h2 ▸ hkE)
      · exact hg1 k h2 hkE), Finset.card_insert_of_notMem hv1, Fintype.card_fin] at h1
    omega
  have hkapB : kap a b R s + 1 + (T0 a b (dM G H)).card ≤ n + 1 ∨
      (fr ∧ kap a b R s + 1 + (T0 a b (dM G H)).card ≤ n + 2) := by
    by_cases hb2 : a ∈ R ∧ b ∈ R
    · rw [kap_both hb2.1 hb2.2]
      by_cases hs : s = true
      · right
        refine ⟨(hg4 hs).1, ?_⟩
        rw [if_pos hs]; omega
      · left
        rw [if_neg hs]; omega
    · have hs : ¬ s = true := fun hs => hb2 (hg4 hs).2
      left
      have := hR1 hb2
      rw [kap_nb hb2, if_neg hs]; omega
  have hcolGen : ∀ (C : Fin n → Hyperreal) (η : Hyperreal), CProf G H (kap a b R s + 1) C →
      (∀ i ∈ T0 a b (dM G H), C i = η) → (a ∉ R → b ∉ R → C a = η ∨ C b = η ∨ C a = C b) →
      ∀ k, k ∉ R → C k = η := by
    intro C η hCc hCη hCab k hk
    set D' : Fin n → Hyperreal := fun k => C k - η - ∑ l ∈ R, (C l - η) * Vst a b R s l k
      with hD'
    have hD'c : CProf G H (kap a b R s + 1) D' := by
      have h1 := cp_sum hS R (fun l k => (C l - η) * Vst a b R s l k) fun l hl =>
        cp_smul hS (hS.mono (hg2 l hl) (Nat.le_succ _)) _
      have h2 := hS.lin (hS.lin hCc (hS.mono hS.one (Nat.zero_le _)) (-η)) h1 (-1)
      convert h2 using 1
      funext k
      simp only [hD']; ring
    have hval : ∀ k, D' k = C k - η -
        (if SymSt a b R s ∧ k = b then C a - η else if k ∈ R then C k - η else 0) := fun k => by
      simp only [hD']
      rw [Vst_sum hab (fun l => C l - η) k]
    have h1 : ∀ i ∈ T0 a b (dM G H), D' i = 0 := fun i hi => by
      rw [hval, if_neg (show ¬ (SymSt a b R s ∧ i = b) from fun h => T0_ne_b hi h.2),
        if_neg (hRT0 i hi), hCη i hi]; ring
    have h2 : ∀ k ∈ R, k ≠ b → D' k = 0 := fun k hk hkb => by
      rw [hval, if_neg (show ¬ (SymSt a b R s ∧ k = b) from fun h => hkb h.2), if_pos hk]; ring
    have h3 : b ∈ R → D' b ≠ 0 → a ∈ R ∧ s = false := by
      intro hbR hne
      by_contra hns
      apply hne
      rw [hval, if_neg (show ¬ (SymSt a b R s ∧ b = b) from fun h => hns ⟨h.1.1, h.1.2.2⟩),
        if_pos hbR]; ring
    have h4 : D' a = 0 ∨ D' b = 0 ∨ D' a = D' b ∨ (¬ fr ∧ 4 * (kap a b R s + 1) < n) := by
      by_cases haR : a ∈ R
      · exact Or.inl (h2 a haR hab)
      by_cases hbR : b ∈ R
      · right; left
        rw [hval, if_neg (show ¬ (SymSt a b R s ∧ b = b) from fun h => haR h.1.1), if_pos hbR]
        ring
      · have ea : D' a = C a - η := by
          rw [hval, if_neg (show ¬ (SymSt a b R s ∧ a = b) from fun h => hab h.2), if_neg haR]
          ring
        have eb : D' b = C b - η := by
          rw [hval, if_neg (show ¬ (SymSt a b R s ∧ b = b) from fun h => haR h.1.1),
            if_neg hbR]
          ring
        rcases hCab haR hbR with h | h | h
        · left; rw [ea, h]; ring
        · right; left; rw [eb, h]; ring
        · right; right; left; rw [ea, eb, h]
    have h5 := hext0 D' hD'c h1 h2 h3 h4 k
    rw [hval, if_neg (show ¬ (SymSt a b R s ∧ k = b) from fun h => hk (h.2 ▸ h.1.2.1)),
      if_neg hk] at h5
    linear_combination h5
  have hord : ∀ l ∈ R, Vst a b R s l = uvec l → (∀ k, dM G H k l = 0) →
      ∃ η : Hyperreal, 0 ≤ η ∧
        ∀ k, k ∉ R → ∑ j, aE Hyperreal G k j * Vst a b R s l j = η := by
    intro l hl hV hM
    have hsumV : ∀ k, ∑ j, aE Hyperreal G k j * uvec l j = aE Hyperreal G k l := fun k => by
      simp only [uvec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hCc : CProf G H (kap a b R s + 1) (fun k => aE Hyperreal G k l) := by
      have h1 := cp_col hS (hg2 l hl) (xs G l) (xs_pos G l).ne' (fun j hj => by
        rw [hV] at hj
        by_cases hjl : j = l
        · rw [hjl]
        · exact absurd (by simp [uvec, hjl]) hj) (fun k => by
        rw [hV]
        have h : ∑ j, (dM G H k j : Hyperreal) * uvec l j = (dM G H k l : Hyperreal) := by
          simp only [uvec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            if_true]
        rw [h, hM k]; simp)
      rw [hV] at h1
      simp only [hsumV] at h1
      exact h1
    have hbinA : ∀ k, aE Hyperreal G k l = 0 ∨ aE Hyperreal G k l = 1 := fun k => by
      unfold aE; split_ifs <;> simp
    obtain ⟨η, hη⟩ := hbin _ _ hCc hkapB hbinA
    obtain ⟨k0, hk0⟩ := hT0ne
    have hη01 : η = 0 ∨ η = 1 := by rw [← hη k0 hk0]; exact hbinA k0
    have h := hcolGen _ η hCc hη (fun _ _ => by
      rcases hbinA a with h1 | h1 <;> rcases hbinA b with h2 | h2 <;>
        rcases hη01 with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num)
    refine ⟨η, by rcases hη01 with h | h <;> rw [h] <;> norm_num, fun k hk => ?_⟩
    rw [hV, hsumV]; exact h k hk
  have hcolL : ∀ l ∈ R, ∃ η : Hyperreal, 0 ≤ η ∧
      ∀ k, k ∉ R → ∑ j, aE Hyperreal G k j * Vst a b R s l j = η := by
    intro l hl
    by_cases hst : SymSt a b R s
    · by_cases hla : l = a
      ·
        have hV : Vst a b R s l = fun k => uvec a k + uvec b k := by
          funext k; simp only [Vst, if_pos hst, if_pos hla]
        have hsumV : ∀ k, ∑ j, aE Hyperreal G k j * (uvec a j + uvec b j)
            = aE Hyperreal G k a + aE Hyperreal G k b := fun k => by
          simp only [mul_add, Finset.sum_add_distrib, uvec, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hCc : CProf G H (kap a b R s + 1)
            (fun k => aE Hyperreal G k a + aE Hyperreal G k b) := by
          have h1 := cp_col hS (hg2 l hl) (xs G a) (xs_pos G a).ne' (fun j hj => by
            rw [hV] at hj
            by_cases hja : j = a
            · rw [hja]
            by_cases hjb : j = b
            · rw [hjb, hxp]
            exact absurd (by simp [uvec, hja, hjb]) hj) (fun k => by
            rw [hV]
            have h : ∑ j, (dM G H k j : Hyperreal) * (uvec a j + uvec b j)
                = (dM G H k a : Hyperreal) + (dM G H k b : Hyperreal) := by
              simp only [mul_add, Finset.sum_add_distrib, uvec, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, if_true]
            rw [h, hsym k a, hsym k b]
            exact_mod_cast hzero k)
          rw [hV] at h1
          simp only [hsumV] at h1
          exact h1
        have hk : kap a b R s = R.card := by
          rw [kap_both hst.1 hst.2.1, hst.2.2]; rfl
        obtain ⟨c, hc⟩ := hcolP _ hCc (by rw [hk]; omega)
        have hc0 : 0 ≤ c := by
          obtain ⟨k0, hk0⟩ := hT0ne
          rw [← hc k0 hk0]
          exact add_nonneg (aE_nonneg G k0 a) (aE_nonneg G k0 b)
        have h := hcolGen _ c hCc hc (fun haR _ => absurd hst.1 haR)
        refine ⟨c, hc0, fun k hk => ?_⟩
        rw [hV, hsumV]; exact h k hk
      by_cases hlb : l = b
      · refine ⟨0, le_rfl, fun k _ => ?_⟩
        have hV : Vst a b R s l = fun _ => 0 := by
          funext k; simp only [Vst, if_pos hst, if_neg hla, if_pos hlb]
        rw [hV]; simp
      · exact hord l hl (by funext k; simp only [Vst, if_pos hst, if_neg hla, if_neg hlb])
          (hMcol l (hg1 l hl) hla hlb)
    · refine hord l hl (by funext k; simp only [Vst, if_neg hst]) ?_
      by_cases hlp : l = a ∨ l = b
      · have hf : fr := by
          by_contra hf
          have hs : s = false := by
            cases hs : s
            · rfl
            · exact absurd (hg4 hs).1 hf
          rcases hlp with h | h
          · exact hst ⟨h ▸ hl, (hg5 hf).mp (h ▸ hl), hs⟩
          · exact hst ⟨(hg5 hf).mpr (h ▸ hl), h ▸ hl, hs⟩
        intro k
        rcases hlp with h | h
        · rw [h, hsym]; exact (hfree hf).1 k
        · rw [h, hsym]; exact (hfree hf).2.1 k
      · exact hMcol l (hg1 l hl) (fun h => hlp (Or.inl h)) (fun h => hlp (Or.inr h))
  choose! η hη0 hη using hcolL
  have hRsum : ∀ k, k ∉ R → ∀ f : Fin n → Hyperreal, f a = f b →
      ∑ u ∈ R, aE Hyperreal G k u * f u = ∑ l ∈ R, η l * f l := by
    intro k hk f hf
    have h1 : ∑ l ∈ R, η l * f l
        = ∑ l ∈ R, (∑ j, aE Hyperreal G k j * Vst a b R s l j) * f l :=
      Finset.sum_congr rfl fun l hl => by rw [hη l hl k hk]
    rw [h1]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ j, ∑ l ∈ R, aE Hyperreal G k j * Vst a b R s l j * f l
        = aE Hyperreal G k j * (if j ∈ R then f j else 0) := by
      intro j
      have h3 := Vst_sum (R := R) (s := s) hab f j
      rw [show ∑ l ∈ R, aE Hyperreal G k j * Vst a b R s l j * f l
          = aE Hyperreal G k j * ∑ l ∈ R, f l * Vst a b R s l j from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring, h3]
      by_cases hjb : SymSt a b R s ∧ j = b
      · rw [if_pos hjb, hjb.2, if_pos hjb.1.2.1, hf]
      · rw [if_neg hjb]
    rw [Finset.sum_congr rfl fun j _ => h2 j]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  set lam : Hyperreal := 1 + ∑ i ∈ R, η i * xs G i with hlam
  have hlpos : 0 < lam := by
    have : 0 ≤ ∑ i ∈ R, η i * xs G i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hη0 i hi) (xs_pos G i).le
    linarith
  set B0 : SimpleGraph {k // k ∉ R} := G.comap Subtype.val with hB0
  have hsplit : ∀ (k : {k // k ∉ R}) (f : Fin n → Hyperreal), f a = f b →
      ∑ u, aE Hyperreal G k u * f u =
        ∑ i ∈ R, η i * f i + ∑ u : {k // k ∉ R}, aE Hyperreal B0 k u * f u := by
    intro k f hf
    rw [← Finset.sum_add_sum_compl R, hRsum k k.2 f hf]
    congr 1
    exact Finset.sum_subtype Rᶜ (fun x => Finset.mem_compl)
      fun u => aE Hyperreal G k u * f u
  set g : {k // k ∉ R} → Hyperreal := fun k => xs G k / lam with hg
  have hgw : IsWalkVec B0 Hyperreal.omega g := by
    intro k
    have h1 := xs_isWalkVec G k
    rw [hsplit k (xs G) hxp, ← add_assoc, ← hlam] at h1
    have h2 : ∑ u, aE Hyperreal B0 k u * g u = (∑ u, aE Hyperreal B0 k u * xs G u) / lam := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun u _ => by simp only [hg]; ring
    rw [h2]
    simp only [hg]
    field_simp
    exact h1
  have hxg : xs B0 = g := walk_unique (xs_isWalkVec B0) hgw (natCast_lt_omega _)
  have hcardK : 12 ≤ Fintype.card {k // k ∉ R} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
  have hkey : ∀ i j : {k // k ∉ R}, xs B0 i = xs B0 j →
      i = j ∨ (i.1 = a ∧ j.1 = b) ∨ (i.1 = b ∧ j.1 = a) := by
    intro i j hij
    rw [hxg] at hij
    simp only [hg] at hij
    have h := (div_left_inj' hlpos.ne').mp hij
    by_contra hcon
    push Not at hcon
    exact xs_ne hO (fun h' => hcon.1 (Subtype.ext h')) (fun h' => hcon.2.1 h'.1 h'.2)
      (fun h' => hcon.2.2 h'.1 h'.2) h
  have hx : ∃ a0 b0 : {k // k ∉ R}, ∀ i j, xs B0 i = xs B0 j →
      i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0) := by
    obtain ⟨k0, hk0⟩ := hT0ne
    have hk0R : k0 ∉ R := hRT0 k0 hk0
    by_cases haR : a ∈ R
    · refine ⟨⟨k0, hk0R⟩, ⟨k0, hk0R⟩, fun i j hij => ?_⟩
      rcases hkey i j hij with h | h | h
      · exact Or.inl h
      · exact absurd haR (by rw [← h.1]; exact i.2)
      · exact absurd haR (by rw [← h.2]; exact j.2)
    by_cases hbR : b ∈ R
    · refine ⟨⟨k0, hk0R⟩, ⟨k0, hk0R⟩, fun i j hij => ?_⟩
      rcases hkey i j hij with h | h | h
      · exact Or.inl h
      · exact absurd hbR (by rw [← h.2]; exact j.2)
      · exact absurd hbR (by rw [← h.1]; exact i.2)
    · refine ⟨⟨a, haR⟩, ⟨b, hbR⟩, fun i j hij => ?_⟩
      rcases hkey i j hij with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
      · exact Or.inr (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
  obtain ⟨a0, b0, hx⟩ := hx
  refine rigidity1_use B0 a0 b0 hcardK hx
    ⟨f2, f1 / lam, (f0 - ∑ i ∈ R, η i * xs G i ^ 2) / lam ^ 2, fun k => ?_⟩
  rw [hxg]
  have h1 := hR3 k k.2
  have h2 := hsplit k (fun u => xs G u ^ 2) (show xs G a ^ 2 = xs G b ^ 2 by rw [hxp])
  change Yv G k = _ at h2
  have h3 : ∑ u, aE Hyperreal B0 k u * g u ^ 2 =
      (∑ u, aE Hyperreal B0 k u * xs G u ^ 2) / lam ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by simp only [hg]; rw [div_pow, mul_div_assoc]
  rw [h3]
  simp only [hg]
  have hl := hlpos.ne'
  field_simp
  linear_combination h1 - h2
theorem nq_T3 (hN : NPair G H a b p) (hn : 20 ≤ n)
    (hzero : ∀ j, dM G H a j + dM G H b j = 0) (ha : ∃ j, dM G H a j ≠ 0)
    (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card) (hq : QuadOn G H a b) :
    ∃ i, i ≠ a ∧ i ≠ b ∧ i ∉ T0 a b (dM G H) ∧ dM G H a i ≠ 0 ∧
      ∃ d, d + (T0 a b (dM G H)).card ≤ n ∧ CProf G H d (uvec i) := by
  by_contra hno
  have hS := hN.sys
  have hO := hN.1
  have hab := hO.1
  have hxp := xs_pair hO
  have hp3 := hN.2.2.2.2.1
  have hnp := (exists_Hq hN).1
  have hTn := T0_card_le hab (dM G H)
  have hsym := dM_symm G H
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  have hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card := by omega
  have hb : ∃ j, dM G H b j ≠ 0 := by
    obtain ⟨j, hj⟩ := ha
    exact ⟨j, fun h => hj (by have := hzero j; omega)⟩
  set E := Finset.univ.filter fun i => i ≠ a ∧ i ≠ b ∧ ∃ j, dM G H i j ≠ 0 with hE
  have hTE : T0 a b (dM G H) ⊆ E := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, T0_ne_a hi, T0_ne_b hi, ?_⟩
    rcases (Finset.mem_filter.mp hi).2.2.2 with ⟨l, _, _, hl⟩ | h2
    · exact ⟨l, hl⟩
    · by_contra h
      push Not at h
      exact h2 (by rw [h a, h b]; rfl)
  have hET := Finset.card_le_card hTE
  refine closure_false hN hn hzero hcard5 (E := E) (fr := False)
    ⟨hTE, by simp [hE], by simp [hE], fun _ => ?_, fun _ => ?_, fun h => h.elim⟩ ?_
    (fun h => h.elim) ?_ ?_ hq
  ·
    intro d W hW hd1 hWT hcase
    have h0' : ∀ i, i ≠ a → i ≠ b → W i = 0 ∨ ∀ e, mx G (dM G H) e i = 0 := by
      intro i hia hib
      by_cases hi : i ∈ T0 a b (dM G H)
      · exact Or.inl (hWT i hi)
      · exact Or.inr fun e => mx_invis hO _ e i hia hib hi
    rcases hcase with ⟨ha0, hd⟩ | ⟨h4, hd⟩
    · rcases pairS_zero_at hO hS hW (by omega) h0' ha0 with h | h
      · rw [ha0, h]
      · obtain ⟨j, hj⟩ := hb
        exact absurd (h j) hj
    · rcases pair_stateQ hN W hW hd1 (by omega) (by omega) h4 hWT with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain ⟨j, hj⟩ := ha
        obtain ⟨j', hj'⟩ := hb
        rw [h1.resolve_right (fun h => hj (h j)), h2.resolve_right (fun h => hj' (h j'))]
      · exact h1
  ·
    intro d W hW hWT hWab hbound i hiE
    by_contra hWi
    obtain ⟨_, hia, hib, j, hj⟩ := Finset.mem_filter.mp hiE
    have hiT : i ∉ T0 a b (dM G H) := fun h => hWi (hWT i h)
    obtain ⟨hrest, hfold⟩ := not_T0 hia hib hiT
    have hia0 : dM G H i a ≠ 0 := by
      intro h
      have hib0 : dM G H i b = 0 := by omega
      by_cases hja : j = a
      · rw [hja] at hj; exact hj h
      by_cases hjb : j = b
      · rw [hjb] at hj; exact hj hib0
      exact hj (hrest j hja hjb)
    have hai : dM G H a i ≠ 0 := by rw [hsym a i]; exact hia0
    set S := Finset.univ.filter fun j => W j ≠ 0 ∧ j ≠ b with hSdef
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWi, hib⟩
    have hU := unit_of hS hW (S.erase i) (uvec i)
      ((∏ z ∈ S.erase i, (xs G i - xs G z)) * W i)
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr
        (xs_ne hO (Finset.ne_of_mem_erase hz).symm (fun h => hia h.1) (fun h => hib h.1))) hWi)
      (fun k => by
        by_cases hk : k = i
        · rw [hk]; simp [uvec]
        · have h4 : (∏ z ∈ S.erase i, (xs G k - xs G z)) * W k = 0 := by
            by_cases hWk : W k = 0
            · rw [hWk, mul_zero]
            by_cases hkb : k = b
            · have haS : a ∈ S.erase i := Finset.mem_erase.mpr ⟨fun h => hia h.symm,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hWab, ← hkb]; exact hWk, hab⟩⟩
              rw [Finset.prod_eq_zero haS (by rw [hkb, ← hxp, sub_self]), zero_mul]
            · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hWk, hkb⟩⟩) (sub_self _), zero_mul]
          rw [h4]; simp [uvec, hk])
    rw [Finset.card_erase_of_mem hiS] at hU
    have hSpos := Finset.card_pos.mpr ⟨i, hiS⟩
    exact hno ⟨i, hia, hib, hiT, hai, _, by omega, hU⟩
  ·
    intro i hiE hia hib k
    by_contra h
    exact hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, k, by rw [hsym]; exact h⟩)
  ·
    intro d0 W hW hcase hbW
    rcases hcase with h | ⟨hf, _⟩
    · exact binary_constQ hN hcard W hW h (by omega) (fun i _ => hbW i)
    · exact hf.elim
  ·
    intro d0 hu hbound
    have hsub : (Finset.univ.filter fun j => dM G H a j ≠ 0) \ T0 a b (dM G H)
        ⊆ E \ T0 a b (dM G H) := by
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
      have h3 := (Finset.mem_filter.mp h1).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, a, ?_⟩, h2⟩
      · intro h; rw [h, dM_self] at h3; exact h3 rfl
      · intro h; rw [h, hN.2.2.2.1] at h3; exact h3 rfl
      · rw [hsym]; exact h3
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_sdiff_add_card_eq_card hTE
    refine ⟨1, t3_col hN hcard hzero ha _ hu (by omega) ?_ (fun i _ => rfl) (by omega)⟩
    show aE Hyperreal G a a + aE Hyperreal G a b = aE Hyperreal G b a + aE Hyperreal G b b
    simp [aE, G.adj_comm b a]
theorem nq_T1x (hN : NPair G H a b p) (hn : 20 ≤ n)
    (ha0 : ∀ j, dM G H a j = 0) (hb0 : ∀ j, dM G H b j = 0)
    (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card)
    (hD : ∀ e < p, uG G e a = uG G e b) : ¬ QuadOn G H a b := by
  intro hq
  have hO := hN.1
  have hab := hO.1
  have hp3 := hN.2.2.2.2.1
  have hnp := (exists_Hq hN).1
  have hTn := T0_card_le hab (dM G H)
  have hsym := dM_symm G H
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  have hma : mx G (dM G H) p a = 0 := by simp [mx, ha0]
  have hmb : mx G (dM G H) p b = 0 := by simp [mx, hb0]
  refine closure_false hN hn (fun j => by rw [ha0, hb0]; rfl) hcard5
    (E := T0 a b (dM G H)) (fr := True)
    ⟨subset_rfl, T0_not_a a b _, T0_not_b a b _, fun h => (h trivial).elim,
      fun h => (h trivial).elim, fun _ => rfl⟩ ?_ (fun _ => ⟨ha0, hb0, hD 2 (by omega)⟩) ?_ ?_ hq
  · intro i hiT hia hib k
    obtain ⟨hrest, _⟩ := not_T0 hia hib hiT
    rw [hsym k i]
    by_cases hka : k = a
    · rw [hka, hsym, ha0]
    by_cases hkb : k = b
    · rw [hkb, hsym, hb0]
    exact hrest k hka hkb
  · intro d0 W hW hcase hbW
    have hd2 : d0 + (T0 a b (dM G H)).card ≤ n + 2 := by
      rcases hcase with h | h
      · omega
      · exact h.2
    exact binary_constR hN W hW (by omega) (by omega) (by rw [hma, hmb]; ring)
      (by rw [hma, hmb]; ring) (fun i _ => hbW i)
  · intro d0 hu hbound
    by_cases hne : ∃ j, dvec G a b j ≠ 0
    swap
    ·
      push Not at hne
      have hW := cp_smul hN.sys hu (2⁻¹ : Hyperreal)
      obtain ⟨c, hc⟩ := binary_constR hN _ hW (by omega) (by omega) (by rw [hma, hmb]; ring)
        (by rw [hma, hmb]; ring) (fun i hi => by
          have h0 : ¬ (i = a ∨ i = b) := fun h => h.elim (T0_ne_a hi) (T0_ne_b hi)
          have hd0 := hne i
          simp only [dvec, if_neg h0] at hd0
          rw [show aE Hyperreal G i a = aE Hyperreal G a i by unfold aE; rw [G.adj_comm],
            show aE Hyperreal G i b = aE Hyperreal G b i by unfold aE; rw [G.adj_comm]]
          by_cases h1 : G.Adj a i <;> by_cases h3 : G.Adj b i <;>
            simp [aE, h1, h3] at hd0 ⊢ <;> norm_num)
      exact ⟨2 * c, fun i hi => by
        have h : (2⁻¹ : Hyperreal) * (aE Hyperreal G i a + aE Hyperreal G i b) = c := hc i hi
        linear_combination 2 * h⟩
    refine ⟨1, t1_col hN (by omega) ha0 hb0 hD hne _ hu hbound (fun i _ => rfl) ?_⟩
    set J := (Finset.univ.filter fun j => dvec G a b j ≠ 0) \ T0 a b (dM G H) with hJ
    have hd : Disjoint J (insert a (insert b (T0 a b (dM G H)))) := by
      rw [Finset.disjoint_left]
      intro k hk hk2
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hk
      have h3 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_insert.mp hk2 with h | h
      · exact h3 (by simp [dvec, h])
      rcases Finset.mem_insert.mp h with h | h
      · exact h3 (by simp [dvec, h])
      · exact h2 h
    have h1 := Finset.card_le_univ (J ∪ insert a (insert b (T0 a b (dM G H))))
    rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem
      (by simp [hab, T0_not_a a b (dM G H)]), Finset.card_insert_of_notMem (T0_not_b a b _),
      Fintype.card_fin] at h1
    omega
theorem switch2 (hN : NPair G H a b p) (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card)
    {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (hiT : i ∉ T0 a b (dM G H))
    (hai : dM G H a i ≠ 0) {d : ℕ} (hd : d + (T0 a b (dM G H)).card ≤ n)
    (hU : CProf G H d (uvec i)) :
    NPair G (swapG H a b) a b p ∧ (∀ e < p, uG G e a = uG G e b) ∧
      ((∀ j, dM G (swapG H a b) a j = 0) ∨ (∀ j, dM G (swapG H a b) b j = 0)) := by
  have hS := hN.sys
  have hN' := hN
  obtain ⟨hO, hx, hT, hab0, hp3, hlow, hdef⟩ := hN
  have hab := hO.1
  have hxp := xs_pair hO
  have hnp := (exists_Hq hN').1
  have hTn := T0_card_le hab (dM G H)
  have hr : rQ G H a b p = (T0 a b (dM G H)).card + 1 + p - n := rfl
  obtain ⟨hrest, hfold⟩ := not_T0 hia hib hiT
  have hsym := dM_symm G H
  have hcp : Prof G H (d + 1) (fun k => aE Hyperreal G k i) (fun k => aE Hyperreal H k i) := by
    have h1 := Prof.adj (cp_smul hS hU (xs G i)⁻¹)
    rw [← hx] at h1
    simp only [unit_sum] at h1
    exact h1
  have hagree : ∀ k, k ≠ a → k ≠ b → aE Hyperreal G k i = aE Hyperreal H k i := by
    intro k hka hkb
    have h1 : (dM G H k i : Hyperreal) = 0 := by rw [hsym k i, hrest k hka hkb]; simp
    rw [dM_castH] at h1
    exact sub_eq_zero.mp h1
  have hbinA : ∀ k, aE Hyperreal G k i = 0 ∨ aE Hyperreal G k i = 1 := fun k => by
    unfold aE; split_ifs <;> simp
  have hbinH : ∀ k, aE Hyperreal H k i = 0 ∨ aE Hyperreal H k i = 1 := fun k => by
    unfold aE; split_ifs <;> simp
  obtain ⟨_, Hh, hH⟩ := exists_Hq hN'
  obtain ⟨Q, hQ1, hQ2, _⟩ := hH.2.2.2 (d + 1) _ _ hcp hagree
  have hz : Q * (Q - Hh) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((T0 a b (dM G H)).image (xs G))
      (fun z hz => ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_mul, eval_sub, hQ2 k hk]
      rcases hbinA k with h | h <;> rw [h] <;> ring
    · rw [card_image_T0 hO]
      have h1 := natDegree_mul_le (p := Q) (q := Q - Hh)
      have h2 := natDegree_sub_le Q Hh
      have h3 := hH.2.1
      have h4 : (Q - Hh).natDegree ≤ rQ G H a b p + (d + 1) := h2.trans (max_le hQ1 (by omega))
      omega
  have hη : ∃ η : Hyperreal, (η = 0 ∨ η = 1) ∧
      ∀ k ∈ T0 a b (dM G H), Hh.eval (xs G k) ≠ 0 → aE Hyperreal G k i = η := by
    rcases mul_eq_zero.mp hz with h | h
    · refine ⟨0, Or.inl rfl, fun k hk hne => ?_⟩
      have h1 := hQ2 k hk
      rw [h, eval_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hne
    · refine ⟨1, Or.inr rfl, fun k hk hne => ?_⟩
      have h1 := hQ2 k hk
      rw [sub_eq_zero.mp h] at h1
      have h2 : Hh.eval (xs G k) * (aE Hyperreal G k i - 1) = 0 := by linear_combination -h1
      linear_combination (mul_eq_zero.mp h2).resolve_left hne
  obtain ⟨η, hη01, hηne⟩ := hη
  have P1 : Prof G H (d + 1) (fun k => aE Hyperreal G k i + (-η) * 1)
      (fun k => aE Hyperreal H k i + (-η) * 1) :=
    Prof.lin hcp (Prof.mono (Prof.one G H) (Nat.zero_le _)) (-η)
  have P2 : CProf G H (0 + 1) (fun k => xs G k * 1 + (-xs G a) * 1) :=
    cprof_lin (hS.mulx (cprof_one G H)) (cprof_mono (cprof_one G H) (Nat.zero_le _)) (-xs G a)
  have P3 : CProf G H (0 + 1 + (d + 1))
      (fun k => (xs G k * 1 + (-xs G a) * 1) * (aE Hyperreal G k i + (-η) * 1)) := by
    have h := Prof.mul P2 P1
    unfold CProf
    convert h using 1
    funext k
    by_cases hka : k = a
    · rw [hka]; ring
    by_cases hkb : k = b
    · rw [hkb, ← hxp]; ring
    · rw [hagree k hka hkb]
  have hP3T := remove_excQ2 hN' Hh hH _ P3 (by omega)
    (fun k hk hne => by rw [hηne k hk hne]; ring)
  have hηT : ∀ k ∈ T0 a b (dM G H), aE Hyperreal G k i = η := by
    intro k hk
    have h1 := hP3T k hk
    have hne : xs G k ≠ xs G a := fun h => T0_ne_a hk (xs_inj_off hO (T0_ne_b hk) hab h)
    have h2 : (xs G k - xs G a) * (aE Hyperreal G k i - η) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne))
  have hid : ∀ e, 1 ≤ e → d + e + 3 ≤ n →
      (aE Hyperreal G a i - η) * uG G e a
        - (aE Hyperreal H a i - η) * (uG G e a - mx G (dM G H) e a)
      + ((aE Hyperreal G b i - η) * uG G e b
        - (aE Hyperreal H b i - η) * (uG G e b - mx G (dM G H) e b)) = 0 := by
    intro e he hbud
    have h1 := gen_mom hx hT P1 0 e he (by omega)
    rw [Fintype.sum_eq_add a b hab (fun k hk => by
      simp only [wv]
      rw [← hagree k hk.1 hk.2]
      by_cases hkT : k ∈ T0 a b (dM G H)
      · rw [hηT k hkT]; ring
      · rw [mx_invis hO _ e k hk.1 hk.2 hkT]; ring)] at h1
    simp only [wv, pow_zero, one_mul] at h1
    rw [← hxp] at h1
    have h2 : xs G a * ((aE Hyperreal G a i - η) * uG G e a
        - (aE Hyperreal H a i - η) * (uG G e a - mx G (dM G H) e a)
      + ((aE Hyperreal G b i - η) * uG G e b
        - (aE Hyperreal H b i - η) * (uG G e b - mx G (dM G H) e b))) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (xs_pos G a).ne'
  have hta : (dM G H a i : Hyperreal) = aE Hyperreal G a i - aE Hyperreal H a i :=
    dM_castH G H a i
  have htb : (dM G H b i : Hyperreal) = aE Hyperreal G b i - aE Hyperreal H b i :=
    dM_castH G H b i
  have hbi : dM G H b i = -dM G H a i := by
    have h := hfold
    rw [hsym i a, hsym i b] at h
    omega
  have key : (∀ e, 1 ≤ e → d + e + 3 ≤ n →
        mx G (dM G H) e b + (uG G e a - uG G e b) = 0) ∨
      (∀ e, 1 ≤ e → d + e + 3 ≤ n → mx G (dM G H) e a + (uG G e b - uG G e a) = 0) := by
    rcases dM_cases G H a i with h | h | h
    · exact absurd h hai
    · rw [h] at hbi
      rw [h] at hta
      rw [hbi] at htb
      have e1 : aE Hyperreal G a i = 1 ∧ aE Hyperreal H a i = 0 := by
        rcases hbinA a with g | g <;> rcases hbinH a with g' | g' <;> rw [g, g'] at hta <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at hta)
      have e2 : aE Hyperreal G b i = 0 ∧ aE Hyperreal H b i = 1 := by
        rcases hbinA b with g | g <;> rcases hbinH b with g' | g' <;> rw [g, g'] at htb <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at htb)
      rcases hη01 with h0 | h0
      · left
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination h5
      · right
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination -h5
    · rw [h] at hbi
      rw [h] at hta
      rw [hbi] at htb
      have e1 : aE Hyperreal G a i = 0 ∧ aE Hyperreal H a i = 1 := by
        rcases hbinA a with g | g <;> rcases hbinH a with g' | g' <;> rw [g, g'] at hta <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at hta)
      have e2 : aE Hyperreal G b i = 1 ∧ aE Hyperreal H b i = 0 := by
        rcases hbinA b with g | g <;> rcases hbinH b with g' | g' <;> rw [g, g'] at htb <;>
          first | exact ⟨g, g'⟩ | (exfalso; norm_num at htb)
      rcases hη01 with h0 | h0
      · right
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination h5
      · left
        intro e he hbud
        have h5 := hid e he hbud
        rw [e1.1, e1.2, e2.1, e2.2, h0] at h5
        linear_combination -h5
  have hD : ∀ e < p, uG G e a = uG G e b := by
    intro e he
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · have h1 := uG_low_swap hO 0 (by norm_num) a
      rw [Equiv.swap_apply_left] at h1
      rw [h0]; exact h1.symm
    · rcases key with hk | hk
      · have h1 := hk e hpos (by omega)
        rw [hlow e he b, zero_add] at h1
        exact sub_eq_zero.mp h1
      · have h1 := hk e hpos (by omega)
        rw [hlow e he a, zero_add] at h1
        exact (sub_eq_zero.mp h1).symm
  have hN2 := hN'.swap hD
  have hS2 := hN2.sys
  have hrow : ∀ v, (v = a ∨ v = b) →
      (∀ e, 1 ≤ e → d + e + 3 ≤ n → mx G (dM G (swapG H a b)) e v = 0) →
      ∀ j, dM G (swapG H a b) v j = 0 := by
    intro v hv hmom j
    have hva : dM G (swapG H a b) v a = 0 := by
      rcases hv with hv | hv
      · rw [hv]; exact hS2.diag a
      · rw [hv, hS2.sym]; exact hS2.ab
    have hvb : dM G (swapG H a b) v b = 0 := by
      rcases hv with hv | hv
      · rw [hv]; exact hS2.ab
      · rw [hv]; exact hS2.diag b
    have hs : ∀ j, |dM G (swapG H a b) v j| ≤ 1 := by
      intro j
      rcases hS2.cases v j with h | h | h <;> rw [h] <;> decide
    refine congrFun (sign_row_zero hO (fun j => dM G (swapG H a b) v j) hva hvb hs (n - d - 3)
      (by omega) fun e he => ?_) j
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · rw [h0]; exact hS2.m0 v
    · exact hmom e hpos (by omega)
  refine ⟨hN2, hD, ?_⟩
  rcases key with hk | hk
  · left
    exact hrow a (Or.inl rfl) fun e he hb => by
      rw [mx_swap hO, Equiv.swap_apply_left]; exact hk e he hb
  · right
    exact hrow b (Or.inr rfl) fun e he hb => by
      rw [mx_swap hO, Equiv.swap_apply_right]; exact hk e he hb
lemma T0_swap (G H : SimpleGraph (Fin n)) (a b : Fin n) :
    T0 a b (dM G (swapG H a b)) = T0 a b (dM G H) := by
  obtain ⟨h1, h2, _⟩ := fold_swap G H a b
  refine Finset.filter_congr fun i _ => and_congr_right fun hia => and_congr_right fun hib => ?_
  unfold vis
  rw [h2 i hia hib]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨l, hla, hlb, hl⟩
    exact ⟨l, hla, hlb, by rwa [h1 i l hia hib hla hlb] at hl⟩
  · rintro ⟨l, hla, hlb, hl⟩
    exact ⟨l, hla, hlb, by rwa [h1 i l hia hib hla hlb]⟩
theorem nq_zero_T3 (hN : NPair G H a b p) (hn : 20 ≤ n)
    (hzero : ∀ j, dM G H a j + dM G H b j = 0) (ha : ∃ j, dM G H a j ≠ 0)
    (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card) : ¬ QuadOn G H a b := by
  intro hq
  obtain ⟨i, hia, hib, hiT, hai, d, hd, hU⟩ := nq_T3 hN hn hzero ha hcard5 hq
  obtain ⟨hN2, hD, hrow⟩ := switch2 hN hcard5 hia hib hiT hai hd hU
  have hT := T0_swap G H a b
  have hfs := fold_swap G H a b
  have hzero2 : ∀ j, dM G (swapG H a b) a j + dM G (swapG H a b) b j = 0 := by
    intro j
    by_cases hja : j = a
    · rw [hja, dM_self, dM_symm G _ b a, hN2.2.2.2.1]; rfl
    by_cases hjb : j = b
    · rw [hjb, dM_self, hN2.2.2.2.1]; rfl
    rw [hfs.2.2 j hja hjb]; exact hzero j
  have ha0 : ∀ j, dM G (swapG H a b) a j = 0 := by
    rcases hrow with h | h
    · exact h
    · intro j
      have := hzero2 j
      rw [h j] at this
      omega
  have hb0 : ∀ j, dM G (swapG H a b) b j = 0 := by
    intro j
    have := hzero2 j
    rw [ha0 j] at this
    omega
  have hq2 : QuadOn G (swapG H a b) a b := by
    obtain ⟨f0, f1, f2, h⟩ := hq
    exact ⟨f0, f1, f2, fun k hk => h k (hT ▸ hk)⟩
  exact nq_T1x hN2 hn ha0 hb0 (by rw [hT]; exact hcard5) hD hq2
theorem card_zero (hP : Pair1 G H a b) (H' : SimpleGraph (Fin n))
    (hH' : H' = H ∨ H' = swapG H a b) (hN : NPair G H' a b p)
    (hzero : ∀ j, dM G H' a j + dM G H' b j = 0) :
    2 * p + 5 ≤ (T0 a b (dM G H')).card := by
  have hO := hP.2
  have hab := hO.1
  have hxp := xs_pair hO
  obtain ⟨h1, h2, h3⟩ := fold_choice hP H' hH'
  have hT := T0_choice hP H' hH'
  have hsym := dM_symm G H
  have hz : ∀ j, dM G H a j + dM G H b j = 0 := fun j => by rw [← h3 j]; exact hzero j
  obtain ⟨_, _, _, _, hp3, hlow, hdef⟩ := hN
  have hne : Nonempty {i // i ∈ T0 a b (dM G H)} := by
    rcases hdef with ⟨i, hia, hib, hi⟩ | hk
    · refine ⟨⟨i, ?_⟩⟩
      rw [← hT]
      by_contra hiT
      exact hi (mx_invis hO _ p i hia hib hiT)
    · exact absurd (mx_fold_p (G := G) (dM G H') hzero p) hk
  have hcol : ∀ i, (dM G H i a : Hyperreal) + (dM G H i b : Hyperreal) = 0 := fun i => by
    rw [hsym i a, hsym i b]; exact_mod_cast hz i
  have hsumT : ∀ i ∈ T0 a b (dM G H), ∀ g : Fin n → Hyperreal, g a = g b →
      ∑ j : {j // j ∈ T0 a b (dM G H)}, (dM G H i j : Hyperreal) * g j
        = ∑ j, (dM G H i j : Hyperreal) * g j := by
    intro i hi g hg
    rw [sum_nodes hab (dM G H) (fun j => (dM G H i j : Hyperreal) * g j)
      (fun j hja hjb hj => by
        have h := (not_T0 hja hjb hj).1 i (T0_ne_a hi) (T0_ne_b hi)
        rw [hsym i j, h]; simp),
      Finset.sum_insert (T0_not_a a b (dM G H)), if_pos rfl, hg, ← add_mul, hcol i, zero_mul,
      zero_add, Finset.sum_coe_sort (T0 a b (dM G H)) (fun j => (dM G H i j : Hyperreal) * g j)]
    exact Finset.sum_congr rfl fun j hj => by rw [if_neg (T0_ne_a hj)]
  have hR : RowSys (fun i : {i // i ∈ T0 a b (dM G H)} => xs G i)
      (fun i j => dM G H i j) p := by
    refine ⟨fun i j h => Subtype.ext (xs_inj_off hO (T0_ne_b i.2) (T0_ne_b j.2) h),
      fun i j => hsym i j, fun i => dM_self G H i, fun i j => dM_cases G H i j, ?_, hp3, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases (Finset.mem_filter.mp hi).2.2.2 with ⟨l, hla, hlb, hl⟩ | hf
      · exact ⟨⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hla, hlb,
          Or.inl ⟨i, T0_ne_a hi, T0_ne_b hi, by rw [hsym]; exact hl⟩⟩⟩, hl⟩
      · exact absurd (by rw [hsym i a, hsym i b]; exact hz i) hf
    · rintro e he ⟨i, hi⟩
      have h4 := hsumT i hi (fun j => xs G j ^ e) (by rw [hxp])
      rw [h4]
      have h5 := hlow e he i
      rw [(mx_fold_swap hO H H' hH' e).1 i (T0_ne_a hi) (T0_ne_b hi)] at h5
      exact h5
    · rintro ⟨i, hi⟩
      simp only [div_eq_mul_inv]
      have h4 := hsumT i hi (fun j => (xs G i - xs G j)⁻¹) (by rw [hxp])
      rw [h4]
      have h5 := recip_off hP i (T0_ne_a hi) (T0_ne_b hi)
      simp only [div_eq_mul_inv] at h5
      exact h5
  have h6 := row_sys_card _ _ _ hR
  rw [Fintype.card_coe] at h6
  rw [hT]; exact h6
theorem pole_T3 (hP : Pair1 G H a b) (hn : 20 ≤ n) (H' : SimpleGraph (Fin n))
    (hH' : H' = H ∨ H' = swapG H a b) (hN : NPair G H' a b p)
    (hzero : ∀ j, dM G H' a j + dM G H' b j = 0) (ha : ∃ j, dM G H' a j ≠ 0) :
    PoleForm G H' a b := by
  have h5 := card_zero hP H' hH' hN hzero
  exact pole_rawQ hN (by omega) (by omega) (nq_zero_T3 hN hn hzero ha h5)
    (no_cubicQ hN (by omega) (by omega))
theorem pole_T1x (hP : Pair1 G H a b) (hn : 20 ≤ n) (H' : SimpleGraph (Fin n))
    (hH' : H' = H ∨ H' = swapG H a b) (hN : NPair G H' a b p)
    (ha0 : ∀ j, dM G H' a j = 0) (hb0 : ∀ j, dM G H' b j = 0)
    (hD : ∀ e < p, uG G e a = uG G e b) : PoleForm G H' a b := by
  have h5 := card_zero hP H' hH' hN (fun j => by rw [ha0, hb0]; rfl)
  exact pole_rawQ hN (by omega) (by omega) (nq_T1x hN hn ha0 hb0 h5 hD)
    (no_cubicQ hN (by omega) (by omega))
theorem pole_zero_cases (hP : Pair1 G H a b) (hn : 20 ≤ n)
    (hzero : ∀ j, dM G H a j + dM G H b j = 0) :
    ∃ H' p, (H' = H ∨ H' = swapG H a b) ∧ NPair G H' a b p ∧
      (PoleForm G H' a b ∨ ((∀ j, dM G H' a j = 0) ∧ (∀ j, dM G H' b j = 0) ∧
        ∃ e < p, uG G e a ≠ uG G e b)) := by
  obtain ⟨H', p, hH', hN⟩ := exists_NPair hP
  have hz : ∀ j, dM G H' a j + dM G H' b j = 0 := fun j => by
    rw [(fold_choice hP H' hH').2.2 j]; exact hzero j
  refine ⟨H', p, hH', hN, ?_⟩
  by_cases ha : ∃ j, dM G H' a j ≠ 0
  · exact Or.inl (pole_T3 hP hn H' hH' hN hz ha)
  push Not at ha
  have hb : ∀ j, dM G H' b j = 0 := fun j => by
    have := hz j
    rw [ha j] at this
    omega
  by_cases hD : ∀ e < p, uG G e a = uG G e b
  · exact Or.inl (pole_T1x hP hn H' hH' hN ha hb hD)
  · push Not at hD
    exact Or.inr ⟨ha, hb, hD⟩
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
def RowDataW {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal) (p s : ℕ) :
    Prop :=
  (∀ i j, σ i = 1 → σ j = -1 → u i ≠ u j) ∧ (∀ j, σ j = 0 ∨ σ j = 1 ∨ σ j = -1) ∧
    (∃ j, σ j ≠ 0) ∧ (∀ j, σ j ≠ 0 → u j ≠ ρ) ∧ 1 ≤ p ∧ 1 ≤ s ∧
    (∀ a < p, ∑ j, (σ j : Hyperreal) * u j ^ a = 0) ∧
    (∀ a, 1 ≤ a → a < s → ∑ j, (σ j : Hyperreal) * ((u j - ρ)⁻¹) ^ a = 0)
lemma core_W {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowDataW u σ ρ p s) :
    ∃ Sp Sm : Finset ι, Sp = Finset.univ.filter (fun j => σ j = 1) ∧
      Sm = Finset.univ.filter (fun j => σ j = -1) ∧ Sp.card = sl σ ∧ Sm.card = sl σ ∧
      1 ≤ sl σ ∧ s ≤ sl σ ∧ p ≤ sl σ ∧
      ∃ lam : Hyperreal, (lam = 1 → p + s ≤ sl σ) ∧
        (∀ k < s, (pl_N8 (fun j => u j - ρ) Sp).coeff k =
          lam * (pl_N8 (fun j => u j - ρ) Sm).coeff k) ∧
        ∀ d, sl σ < d + p → (pl_N8 (fun j => u j - ρ) Sp).coeff d =
          (pl_N8 (fun j => u j - ρ) Sm).coeff d := by
  obtain ⟨hu, hσ, ⟨j0, hj0⟩, hρ, hp, hs, hpow, hrec⟩ := h
  set y : ι → Hyperreal := fun j => u j - ρ with hy
  set Sp := Finset.univ.filter (fun j => σ j = 1) with hSp
  set Sm := Finset.univ.filter (fun j => σ j = -1) with hSm
  have hcp : Sp.card = sl σ := rfl
  have hsum : ∑ j, σ j = (Sp.card : ℤ) - Sm.card := by
    rw [hSp, hSm, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hσ j with h | h | h <;> simp [h]
  have hcm : Sm.card = sl σ := by
    have h0 := hpow 0 hp
    simp only [pow_zero, mul_one] at h0
    have h1 : ∑ j, σ j = 0 := by exact_mod_cast h0
    omega
  have hl : 1 ≤ sl σ := by
    rcases hσ j0 with h | h | h
    · exact absurd h hj0
    · rw [← hcp]; exact Finset.card_pos.mpr ⟨j0, by simp [hSp, h]⟩
    · rw [← hcm]; exact Finset.card_pos.mpr ⟨j0, by simp [hSm, h]⟩
  have hypow : ∀ a < p, ∑ j, (σ j : Hyperreal) * y j ^ a = 0 := by
    intro a ha
    have : ∀ j, (σ j : Hyperreal) * y j ^ a = ∑ m ∈ Finset.range (a + 1),
        (-ρ) ^ (a - m) * (a.choose m) * ((σ j : Hyperreal) * u j ^ m) := by
      intro j
      rw [hy]
      simp only [sub_eq_add_neg]
      rw [add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [← Finset.mul_sum, hpow m (by have := Finset.mem_range.mp hm; omega), mul_zero]
  have hyrec : ∀ a < s, ∑ j, (σ j : Hyperreal) * ((fun j => (y j)⁻¹) j) ^ a = 0 := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simpa using hpow 0 hp
    · exact hrec a h ha
  have hynz : ∀ j, σ j ≠ 0 → y j ≠ 0 := fun j hj => sub_ne_zero.mpr (hρ j hj)
  have hPp : ∀ j ∈ Sp, y j ≠ 0 := fun j hj => hynz j (by simp [hSp] at hj; simp [hj])
  have hPm : ∀ j ∈ Sm, y j ≠ 0 := fun j hj => hynz j (by simp [hSm] at hj; simp [hj])
  have hhi : ∀ d, sl σ < d + p → (pl_N8 y Sp).coeff d = (pl_N8 y Sm).coeff d := by
    intro d hd
    have := newton_coeff y σ hσ p hp hypow d hd
    rw [coeff_sub, sub_eq_zero] at this
    exact this
  have hlo : ∀ k ≤ sl σ, k < s → (pl_N8 (fun j => (y j)⁻¹) Sp).coeff (sl σ - k) =
      (pl_N8 (fun j => (y j)⁻¹) Sm).coeff (sl σ - k) := by
    intro k hk hks
    have := newton_coeff (fun j => (y j)⁻¹) σ hσ s hs hyrec (sl σ - k)
      (show sl σ < _ by omega)
    rw [coeff_sub, sub_eq_zero] at this
    exact this
  have hne : pl_N8 y Sp ≠ pl_N8 y Sm := by
    intro he
    obtain ⟨j, hj⟩ : Sp.Nonempty := Finset.card_pos.mp (by omega)
    have h1 : (pl_N8 y Sp).eval (y j) = 0 := by
      rw [pl_eval_N8]; exact Finset.prod_eq_zero hj (sub_self _)
    rw [he, pl_eval_N8, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, hi, hij⟩ := h1
    simp only [hSp, hSm, Finset.mem_filter, Finset.mem_univ, true_and] at hj hi
    exact hu j i hj hi (sub_left_injective (sub_eq_zero.mp hij))
  obtain ⟨d, hd⟩ : ∃ d, (pl_N8 y Sp).coeff d ≠ (pl_N8 y Sm).coeff d := by
    by_contra hc
    push Not at hc
    exact hne (by ext d; exact hc d)
  have hdp : d + p ≤ sl σ := by
    by_contra hc
    exact hd (hhi d (by omega))
  have hm0 : ∏ j ∈ Sm, (- y j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => neg_ne_zero.mpr (hPm j hj)
  set lam := (∏ j ∈ Sp, (- y j)) / ∏ j ∈ Sm, (- y j) with hlam
  have hlow : ∀ k < s, (pl_N8 y Sp).coeff k = lam * (pl_N8 y Sm).coeff k := by
    intro k hk
    rcases Nat.lt_or_ge (sl σ) k with h1 | h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [pl_deg_N8, hcp]; exact h1),
        coeff_eq_zero_of_natDegree_lt (by rw [pl_deg_N8, hcm]; exact h1), mul_zero]
    · rw [recip_N8 y Sp hPp k (sl σ - k) (by omega), recip_N8 y Sm hPm k (sl σ - k) (by omega),
        hlo k h1 hk, hlam, ← mul_assoc, div_mul_cancel₀ _ hm0]
  have h1s : lam = 1 → s ≤ d := by
    intro h1
    by_contra hc
    exact hd (by rw [hlow d (by omega), h1, one_mul])
  have hsl : s ≤ sl σ := by
    by_contra hc
    have h2 := hlow (sl σ) (by omega)
    have h3 := pl_top_N8 y Sp
    have h4 := pl_top_N8 y Sm
    rw [hcp] at h3
    rw [hcm] at h4
    rw [h3, h4, mul_one] at h2
    have := h1s h2.symm
    omega
  exact ⟨Sp, Sm, rfl, rfl, hcp, hcm, hl, hsl, by omega, lam,
    fun h1 => by have := h1s h1; omega, hlow, hhi⟩
theorem row_bound_W {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowDataW u σ ρ p s) :
    s ≤ sl σ ∧ p + s ≤ sl σ + 2 ∧
      (((∀ j, σ j ≠ 0 → ρ < u j) ∨ (∀ j, σ j ≠ 0 → u j < ρ)) → p + s ≤ sl σ + 1) := by
  obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, hl1, hsl, hpl, lam, hlam, hlow, hhi⟩ := core_W u σ ρ p s h
  obtain ⟨-, -, -, hρ, hp1, -⟩ := h
  have hm : ∀ j ∈ Sm, σ j ≠ 0 := fun j hj => by simp [hSm] at hj; simp [hj]
  have hzero : sl σ < p + s → ∀ k, sl σ < k + p → k < s →
      (pl_N8 (fun j => u j - ρ) Sm).coeff k = 0 := by
    intro hc k h1 h2
    have h3 := hlow k h2
    rw [hhi k h1] at h3
    have h4 : lam - 1 ≠ 0 := fun h => by have := hlam (sub_eq_zero.mp h); omega
    refine (mul_eq_zero.mp ?_).resolve_left h4
    linear_combination -h3
  refine ⟨hsl, ?_, fun hside => ?_⟩
  · by_contra hc
    obtain ⟨k, hk⟩ : ∃ k, sl σ = k + p := ⟨sl σ - p, by omega⟩
    have h1 := hzero (by omega) (k + 1) (by omega) (by omega)
    have h2 := hzero (by omega) (k + 1 + 1) (by omega) (by omega)
    have h3 := newton_N8 (fun j => u j - ρ) (sl σ) Sm hcm
      (fun j hj => sub_ne_zero.mpr (hρ j (hm j hj))) (k + 1) (by omega)
    rw [h1, h2] at h3
    simp at h3
  · by_contra hc
    have h1 := hzero (by omega) (sl σ - p + 1) (by omega) (by omega)
    rcases hside with h | h
    · have h2 := ext_pos_N8 (fun j => u j - ρ) Sm (fun j hj => sub_pos.mpr (h j (hm j hj)))
        (sl σ - p + 1) (by omega)
      rw [h1, mul_zero] at h2
      exact lt_irrefl _ h2
    · have h2 := ext_neg_N8 (fun j => u j - ρ) Sm (fun j hj => sub_neg.mpr (h j (hm j hj)))
        (sl σ - p + 1) (by omega)
      rw [h1] at h2
      exact lt_irrefl _ h2
lemma keysum_W {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowDataW u σ ρ p s) (hl : sl σ < p + s) (z0 : Hyperreal)
    (hnode : ∀ j, σ j ≠ 0 → u j ≠ z0)
    (hρ0 : z0 ≠ ρ) (hrec : ∑ j, (σ j : Hyperreal) / (z0 - u j) = 0) (k : ℕ)
    (hk : s = k + 1) (Sm : Finset ι) (hSm : Sm = Finset.univ.filter (fun j => σ j = -1)) :
    ∑ a ∈ Sm, (u a - ρ) * (pl_N8 (fun j => u j - ρ) (Sm.erase a)).coeff k /
      (z0 - u a) = 0 := by
  obtain ⟨Sp, Sm', hSp, hSm', hcp, hcm, hl1, hsl, hpl, lam, hlam, hlow, hhi⟩ :=
    core_W u σ ρ p s h
  obtain rfl : Sm' = Sm := hSm'.trans hSm.symm
  obtain ⟨hu, hσ, -⟩ := h
  set y : ι → Hyperreal := fun j => u j - ρ with hy
  set z := z0 - ρ with hz
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hρ0
  have hlam1 : lam - 1 ≠ 0 := fun h => by have := hlam (sub_eq_zero.mp h); omega
  have hsub : ∀ j, z - y j = z0 - u j := fun j => by simp [hz, hy]
  have hne : ∀ j, σ j ≠ 0 → z - y j ≠ 0 := by
    intro j hj
    rw [hsub, sub_ne_zero]
    intro he
    exact hnode j hj he.symm
  have hnp : ∀ j ∈ Sp, z - y j ≠ 0 := fun j hj => hne j (by simp [hSp] at hj; simp [hj])
  have hnm : ∀ j ∈ Sm', z - y j ≠ 0 := fun j hj => hne j (by simp [hSm] at hj; simp [hj])
  have hsums : ∑ j ∈ Sp, 1 / (z - y j) = ∑ j ∈ Sm', 1 / (z - y j) := by
    rw [← sub_eq_zero, ← hrec, hSp, hSm, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsub]
    rcases hσ j with h | h | h <;> simp [h, neg_div]
  have hdiff : pl_N8 y Sp = pl_N8 y Sm' + C (lam - 1) * tr_N61 (k + 1) (pl_N8 y Sm') := by
    ext d
    rw [coeff_add, coeff_C_mul, tr_coeff_N61]
    split_ifs with hd
    · rw [hlow d (by omega)]; ring
    · rw [hhi d (by omega)]; ring
  have h1 := logder_N61 y Sp z hnp
  have h2 := logder_N61 y Sm' z hnm
  rw [hsums, hdiff] at h1
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
    eval_C] at h1
  have h3 := congrArg (eval z) (ten_N61 y Sm' k)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C] at h3
  have hQ : (pl_N8 y Sm').eval z ≠ 0 := by
    rw [pl_eval_N8]; exact Finset.prod_ne_zero_iff.mpr hnm
  have h4 : z ^ k * ∑ a ∈ Sm', y a * (pl_N8 y (Sm'.erase a)).coeff k *
      (pl_N8 y (Sm'.erase a)).eval z = 0 := by
    rw [← h3]
    refine (mul_eq_zero.mp ?_).resolve_left hlam1
    rw [h2] at h1 ⊢
    linear_combination (pl_N8 y Sm').eval z * h1
  have h5 := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero k hz0)
  have h6 : ∑ a ∈ Sm', y a * (pl_N8 y (Sm'.erase a)).coeff k * (pl_N8 y (Sm'.erase a)).eval z =
      (pl_N8 y Sm').eval z * ∑ a ∈ Sm', y a * (pl_N8 y (Sm'.erase a)).coeff k / (z0 - u a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h7 := hnm a ha
    have h8 : (pl_N8 y Sm').eval z = (z - y a) * (pl_N8 y (Sm'.erase a)).eval z := by
      rw [pl_erase_N8 y ha]; simp
    rw [h8, ← hsub]
    field_simp
  rw [h6] at h5
  exact (mul_eq_zero.mp h5).resolve_left hQ
theorem extreme_row_W {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowDataW u σ ρ p s) (z0 : Hyperreal) (hnode : ∀ j, σ j ≠ 0 → u j ≠ z0)
    (hrec : ∑ j, (σ j : Hyperreal) / (z0 - u j) = 0)
    (hside : (ρ < z0 ∧ ∀ j, σ j ≠ 0 → ρ < u j) ∨ (z0 < ρ ∧ ∀ j, σ j ≠ 0 → u j < ρ))
    (hext : (∀ j, σ j ≠ 0 → z0 < u j) ∨ (∀ j, σ j ≠ 0 → u j < z0)) :
    p + s ≤ sl σ := by
  by_contra hc
  push Not at hc
  obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, hl1, hsl, hpl, -⟩ := core_W u σ ρ p s h
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by have := h.2.2.2.2.2.1; omega⟩
  have hρ0 : z0 ≠ ρ := by
    rcases hside with h | h
    · exact h.1.ne'
    · exact h.1.ne
  have key := keysum_W u σ ρ p s h hc z0 hnode hρ0 hrec k hk Sm hSm
  have hm : ∀ j ∈ Sm, σ j ≠ 0 := fun j hj => by simp [hSm] at hj; simp [hj]
  have hS : Sm.Nonempty := Finset.card_pos.mp (by omega)
  have hd : ∃ e : Hyperreal, ∀ a ∈ Sm, 0 < e * (z0 - u a)⁻¹ := by
    rcases hext with h | h
    · exact ⟨-1, fun a ha => by
        have := inv_lt_zero.mpr (sub_neg.mpr (h a (hm a ha))); linarith⟩
    · exact ⟨1, fun a ha => by
        have := inv_pos.mpr (sub_pos.mpr (h a (hm a ha))); linarith⟩
  have hn : ∃ e : Hyperreal, ∀ a ∈ Sm, 0 < e * ((u a - ρ) *
      (pl_N8 (fun j => u j - ρ) (Sm.erase a)).coeff k) := by
    have hcard : ∀ a ∈ Sm, (Sm.erase a).card = sl σ - 1 := fun a ha => by
      rw [Finset.card_erase_of_mem ha, hcm]
    rcases hside with h | h
    · refine ⟨(-1) ^ (sl σ - 1 + k), fun a ha => ?_⟩
      have h1 := ext_pos_N8 (fun j => u j - ρ) (Sm.erase a)
        (fun j hj => sub_pos.mpr (h.2 j (hm j (Finset.mem_of_mem_erase hj)))) k
        (by rw [hcard a ha]; omega)
      rw [hcard a ha] at h1
      have h2 := mul_pos (sub_pos.mpr (h.2 a (hm a ha))) h1
      linarith
    · refine ⟨-1, fun a ha => ?_⟩
      have h1 := ext_neg_N8 (fun j => u j - ρ) (Sm.erase a)
        (fun j hj => sub_neg.mpr (h.2 j (hm j (Finset.mem_of_mem_erase hj)))) k
        (by rw [hcard a ha]; omega)
      have h2 := mul_neg_of_neg_of_pos (sub_neg.mpr (h.2 a (hm a ha))) h1
      linarith
  obtain ⟨e1, he1⟩ := hd
  obtain ⟨e2, he2⟩ := hn
  refine onesign_N61 Sm hS _ (e2 * e1) (fun a ha => ?_) key
  have := mul_pos (he2 a ha) (he1 a ha)
  rw [div_eq_mul_inv]
  linarith
lemma end_aux_W {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowDataW u σ ρ p s) (hs : 2 ≤ s) (z0 : Hyperreal)
    (hnode : ∀ j, σ j ≠ 0 → u j ≠ z0) (hρ0 : z0 ≠ ρ)
    (hrec : ∑ j, (σ j : Hyperreal) / (z0 - u j) = 0)
    (hside : (∀ j, σ j = -1 → z0 < u j) ∨ (∀ j, σ j = -1 → u j < z0)) :
    p + s ≤ sl σ + 1 := by
  by_contra hc
  push Not at hc
  have hle := (row_bound_W u σ ρ p s h).2.1
  obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, hl1, hsl, hpl, lam, hlam, hlow, hhi⟩ :=
    core_W u σ ρ p s h
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 + 1 := ⟨s - 2, by omega⟩
  have key := keysum_W u σ ρ p s h (by omega) z0 hnode hρ0 hrec (k + 1) hk Sm hSm
  have hm1 : ∀ j ∈ Sm, σ j = -1 := fun j hj => by simpa [hSm] using hj
  have hm : ∀ j ∈ Sm, σ j ≠ 0 := fun j hj => by simp [hm1 j hj]
  have hy : ∀ j ∈ Sm, u j - ρ ≠ 0 := fun j hj => sub_ne_zero.mpr (h.2.2.2.1 j (hm j hj))
  have hq : (pl_N8 (fun j => u j - ρ) Sm).coeff (k + 1) = 0 := by
    have h3 := hlow (k + 1) (by omega)
    rw [hhi (k + 1) (by omega)] at h3
    have h4 : lam - 1 ≠ 0 := fun h => by have := hlam (sub_eq_zero.mp h); omega
    refine (mul_eq_zero.mp ?_).resolve_left h4
    linear_combination -h3
  set c : ι → Hyperreal := fun a => (pl_N8 (fun j => u j - ρ) (Sm.erase a)).coeff (k + 1) with hcd
  have hc0 : ∑ a ∈ Sm, (u a - ρ) * c a = 0 := by
    have e : ∀ a ∈ Sm, (u a - ρ) * c a =
        (pl_N8 (fun j => u j - ρ) (Sm.erase a)).coeff k := fun a ha => by
      have := cf_succ_N8 (fun j => u j - ρ) ha k
      rw [hq] at this
      linear_combination this
    rw [Finset.sum_congr rfl e, sum_cf_N8, hq, zero_mul]
  have hnz : ∀ a ∈ Sm, z0 - u a ≠ 0 := by
    intro a ha he
    exact hnode a (hm a ha) (sub_eq_zero.mp he).symm
  have key2 : ∑ a ∈ Sm, (u a - ρ) ^ 2 * c a / (z0 - u a) = 0 := by
    have e : ∀ a ∈ Sm, (u a - ρ) ^ 2 * c a / (z0 - u a) =
        (z0 - ρ) * ((u a - ρ) * c a / (z0 - u a)) - (u a - ρ) * c a := fun a ha => by
      have := hnz a ha
      field_simp
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, key, hc0]
    ring
  obtain ⟨a0, ha0⟩ : Sm.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b0, hb0, hab0⟩ := Finset.exists_mem_ne (by omega : 1 < Sm.card) a0
  have hc1 : ∀ a ∈ Sm, 0 < c a0 * c a := by
    intro a ha
    rcases eq_or_ne a0 a with rfl | hne
    · have h5 := same_sign_N71 (fun j => u j - ρ) Sm hy k (by omega) hq a0 b0 ha0 hb0 hab0.symm
      exact mul_self_pos.mpr (left_ne_zero_of_mul h5.ne')
    · exact same_sign_N71 (fun j => u j - ρ) Sm hy k (by omega) hq a0 a ha0 ha hne
  have hd : ∃ e : Hyperreal, ∀ a ∈ Sm, 0 < e * (z0 - u a)⁻¹ := by
    rcases hside with h | h
    · exact ⟨-1, fun a ha => by
        have := inv_lt_zero.mpr (sub_neg.mpr (h a (hm1 a ha))); linarith⟩
    · exact ⟨1, fun a ha => by
        have := inv_pos.mpr (sub_pos.mpr (h a (hm1 a ha))); linarith⟩
  obtain ⟨e, he⟩ := hd
  have hpos : 0 < ∑ a ∈ Sm, (c a0 * e) * ((u a - ρ) ^ 2 * c a / (z0 - u a)) := by
    refine Finset.sum_pos (fun a ha => ?_) ⟨a0, ha0⟩
    have h7 := mul_pos (mul_pos (hc1 a ha) (he a ha)) (pow_pos (abs_pos.mpr (hy a ha)) 2)
    rw [sq_abs] at h7
    rw [div_eq_mul_inv]
    linarith
  rw [← Finset.mul_sum, key2, mul_zero] at hpos
  exact lt_irrefl _ hpos
theorem end_row_W {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowDataW u σ ρ p s) (hs : 2 ≤ s) (z0 : Hyperreal)
    (hnode : ∀ j, σ j ≠ 0 → u j ≠ z0) (hρ0 : z0 ≠ ρ)
    (hrec : ∑ j, (σ j : Hyperreal) / (z0 - u j) = 0)
    (hsplit : ((∀ j, σ j = -1 → z0 < u j) ∨ (∀ j, σ j = -1 → u j < z0)) ∨
      ((∀ j, σ j = 1 → z0 < u j) ∨ (∀ j, σ j = 1 → u j < z0))) :
    p + s ≤ sl σ + 1 := by
  rcases hsplit with hside | hside
  · exact end_aux_W u σ ρ p s h hs z0 hnode hρ0 hrec hside
  · obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, -⟩ := core_W u σ ρ p s h
    have hsl : sl (fun j => - σ j) = sl σ := by
      rw [← hcm, hSm]
      unfold sl
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← hsl]
    obtain ⟨h1, h2, ⟨j0, h3⟩, h4, h5, h6, h7, h8⟩ := h
    refine end_aux_W u (fun j => - σ j) ρ p s ⟨fun i j hi hj => ?_, fun j => ?_,
      ⟨j0, neg_ne_zero.mpr h3⟩, fun j hj => h4 j (neg_ne_zero.mp hj), h5, h6, fun a ha => ?_,
      fun a ha ha' => ?_⟩ hs z0 (fun j hj => hnode j (neg_ne_zero.mp hj)) hρ0 ?_ ?_
    · change -σ i = 1 at hi
      change -σ j = -1 at hj
      exact (h1 j i (by omega) (by omega)).symm
    · have := h2 j
      change -σ j = 0 ∨ -σ j = 1 ∨ -σ j = -1
      omega
    · simpa using h7 a ha
    · simpa using h8 a ha ha'
    · simpa [neg_div] using hrec
    · refine hside.imp (fun h j hj => h j ?_) (fun h j hj => h j ?_) <;>
      · change -σ j = -1 at hj
        omega
noncomputable def wl {ι : Type} [Fintype ι] (w : ι → ℤ) : ℕ := ∑ j, (w j).toNat
def WRow {ι : Type} [Fintype ι] (u : ι → Hyperreal) (w : ι → ℤ) (ρ : Hyperreal) (p s : ℕ) :
    Prop :=
  Function.Injective u ∧ (∃ j, w j ≠ 0) ∧ (∀ j, w j ≠ 0 → u j ≠ ρ) ∧ 1 ≤ p ∧ 1 ≤ s ∧
    (∀ a < p, ∑ j, (w j : Hyperreal) * u j ^ a = 0) ∧
    (∀ a, 1 ≤ a → a < s → ∑ j, (w j : Hyperreal) * ((u j - ρ)⁻¹) ^ a = 0)
abbrev Ex {ι : Type} (w : ι → ℤ) : Type := Σ j : ι, Fin (w j).natAbs
lemma ex_sum {ι : Type} [Fintype ι] (w : ι → ℤ) (f : ι → Hyperreal) :
    ∑ x : Ex w, (((w x.1).sign : ℤ) : Hyperreal) * f x.1 = ∑ j, (w j : Hyperreal) * f j := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ _y : Fin (w j).natAbs, (((w j).sign : ℤ) : Hyperreal) * f j = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h := Int.sign_mul_natAbs (w j)
  have h2 : (((w j).sign : ℤ) : Hyperreal) * (((w j).natAbs : ℤ) : Hyperreal) =
      (w j : Hyperreal) := by rw [← Int.cast_mul, h]
  rw [Int.cast_natCast] at h2
  linear_combination h2
lemma ex_sl {ι : Type} [Fintype ι] (w : ι → ℤ) :
    sl (fun x : Ex w => (w x.1).sign) = wl w := by
  unfold sl wl
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ _y : Fin (w j).natAbs, if (w j).sign = 1 then 1 else 0) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases lt_trichotomy (w j) 0 with h | h | h
  · have h1 : (w j).sign = -1 := Int.sign_eq_neg_one_of_neg h
    have h2 : (w j).toNat = 0 := by omega
    simp [h1, h2]
  · simp [h]
  · have h1 : (w j).sign = 1 := Int.sign_eq_one_of_pos h
    have h2 : (w j).toNat = (w j).natAbs := by omega
    simp [h1, h2]
lemma ex_row {ι : Type} [Fintype ι] (u : ι → Hyperreal) (w : ι → ℤ) (ρ : Hyperreal) (p s : ℕ)
    (h : WRow u w ρ p s) :
    RowDataW (fun x : Ex w => u x.1) (fun x : Ex w => (w x.1).sign) ρ p s := by
  obtain ⟨hu, ⟨j0, hj0⟩, hρ, hp, hs, hpow, hrec⟩ := h
  refine ⟨fun x y hx hy he => ?_, fun x => ?_, ⟨⟨j0, ⟨0, Int.natAbs_pos.mpr hj0⟩⟩, ?_⟩,
    fun x hx => hρ x.1 fun h0 => hx ?_, hp, hs, fun a ha => ?_, fun a ha ha' => ?_⟩
  · have h1 : x.1 = y.1 := hu he
    change (w x.1).sign = 1 at hx
    change (w y.1).sign = -1 at hy
    rw [h1] at hx
    omega
  · rcases lt_trichotomy (w x.1) 0 with h | h | h
    · exact Or.inr (Or.inr (Int.sign_eq_neg_one_of_neg h))
    · exact Or.inl (by change (w x.1).sign = 0; rw [h]; rfl)
    · exact Or.inr (Or.inl (Int.sign_eq_one_of_pos h))
  · change (w j0).sign ≠ 0
    exact fun h => hj0 (Int.sign_eq_zero_iff_zero.mp h)
  · change (w x.1).sign = 0
    rw [h0]; rfl
  · exact (ex_sum w fun j => u j ^ a).trans (hpow a ha)
  · exact (ex_sum w fun j => ((u j - ρ)⁻¹) ^ a).trans (hrec a ha ha')
lemma ex_ne {ι : Type} (w : ι → ℤ) (x : Ex w) : w x.1 ≠ 0 :=
  Int.natAbs_pos.mp (Fin.pos x.2)
lemma ex_rec {ι : Type} [Fintype ι] (w : ι → ℤ) (u : ι → Hyperreal) (z0 : Hyperreal)
    (hrec : ∑ j, (w j : Hyperreal) / (z0 - u j) = 0) :
    ∑ x : Ex w, (((w x.1).sign : ℤ) : Hyperreal) / (z0 - u x.1) = 0 := by
  simp only [div_eq_mul_inv] at hrec ⊢
  exact (ex_sum w fun j => (z0 - u j)⁻¹).trans hrec
theorem row_bound_wt {ι : Type} [Fintype ι] (u : ι → Hyperreal) (w : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : WRow u w ρ p s) :
    s ≤ wl w ∧ p + s ≤ wl w + 2 ∧
      (((∀ j, w j ≠ 0 → ρ < u j) ∨ (∀ j, w j ≠ 0 → u j < ρ)) → p + s ≤ wl w + 1) := by
  have h1 := row_bound_W _ _ ρ p s (ex_row u w ρ p s h)
  rw [ex_sl] at h1
  refine ⟨h1.1, h1.2.1, fun hside => h1.2.2 ?_⟩
  exact hside.imp (fun hh x _ => hh x.1 (ex_ne w x)) (fun hh x _ => hh x.1 (ex_ne w x))
theorem extreme_row_wt {ι : Type} [Fintype ι] (u : ι → Hyperreal) (w : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : WRow u w ρ p s) (i0 : ι) (h0 : w i0 = 0)
    (hrec : ∑ j, (w j : Hyperreal) / (u i0 - u j) = 0)
    (hside : (ρ < u i0 ∧ ∀ j, w j ≠ 0 → ρ < u j) ∨ (u i0 < ρ ∧ ∀ j, w j ≠ 0 → u j < ρ))
    (hext : (∀ j, w j ≠ 0 → u i0 < u j) ∨ (∀ j, w j ≠ 0 → u j < u i0)) :
    p + s ≤ wl w := by
  have hnode : ∀ x : Ex w, (w x.1).sign ≠ 0 → u x.1 ≠ u i0 := fun x _ he =>
    ex_ne w x (h.1 he ▸ h0)
  have h1 := extreme_row_W _ _ ρ p s (ex_row u w ρ p s h) (u i0) hnode
    (ex_rec w u (u i0) hrec)
    (hside.imp (fun hh => ⟨hh.1, fun x _ => hh.2 x.1 (ex_ne w x)⟩)
      (fun hh => ⟨hh.1, fun x _ => hh.2 x.1 (ex_ne w x)⟩))
    (hext.imp (fun hh x _ => hh x.1 (ex_ne w x)) (fun hh x _ => hh x.1 (ex_ne w x)))
  rwa [ex_sl] at h1
theorem end_row_wt {ι : Type} [Fintype ι] (u : ι → Hyperreal) (w : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : WRow u w ρ p s) (hs : 2 ≤ s) (i0 : ι) (h0 : w i0 = 0) (hρ0 : u i0 ≠ ρ)
    (hrec : ∑ j, (w j : Hyperreal) / (u i0 - u j) = 0)
    (hend : (Finset.univ.filter fun j => w j ≠ 0 ∧ u j < u i0).card ≤ 1 ∨
      (Finset.univ.filter fun j => w j ≠ 0 ∧ u i0 < u j).card ≤ 1) :
    p + s ≤ wl w + 1 := by
  have hn : ∀ j, w j ≠ 0 → u j ≠ u i0 := fun j hj he => hj (h.1 he ▸ h0)
  have hnode : ∀ x : Ex w, (w x.1).sign ≠ 0 → u x.1 ≠ u i0 := fun x _ => hn x.1 (ex_ne w x)
  have hsplit : ((∀ x : Ex w, (w x.1).sign = -1 → u i0 < u x.1) ∨
      (∀ x : Ex w, (w x.1).sign = -1 → u x.1 < u i0)) ∨
      ((∀ x : Ex w, (w x.1).sign = 1 → u i0 < u x.1) ∨
        (∀ x : Ex w, (w x.1).sign = 1 → u x.1 < u i0)) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨⟨a, ha, ha'⟩, b, hb, hb'⟩, ⟨a2, ha2, ha2'⟩, b2, hb2, hb2'⟩ := hc
    have hl : ∀ x : Ex w, u x.1 ≤ u i0 → u x.1 < u i0 := fun x hx =>
      lt_of_le_of_ne hx (hn x.1 (ex_ne w x))
    have hr : ∀ x : Ex w, u i0 ≤ u x.1 → u i0 < u x.1 := fun x hx =>
      lt_of_le_of_ne hx (hn x.1 (ex_ne w x)).symm
    rcases hend with hh | hh
    · have := Finset.card_le_one.mp hh a.1 (by simp [ex_ne w a, hl a ha']) a2.1
        (by simp [ex_ne w a2, hl a2 ha2'])
      rw [this] at ha
      omega
    · have := Finset.card_le_one.mp hh b.1 (by simp [ex_ne w b, hr b hb']) b2.1
        (by simp [ex_ne w b2, hr b2 hb2'])
      rw [this] at hb
      omega
  have h1 := end_row_W _ _ ρ p s (ex_row u w ρ p s h) hs (u i0) hnode hρ0
    (ex_rec w u (u i0) hrec) hsplit
  rwa [ex_sl] at h1
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical
lemma wl_abs {ι : Type} [Fintype ι] (w : ι → ℤ) (h0 : ∑ j, w j = 0) :
    ∑ j, |w j| = 2 * (wl w : ℤ) := by
  have h1 : ∀ j, |w j| = 2 * ((w j).toNat : ℤ) - w j := fun j => by
    rcases le_or_gt 0 (w j) with h | h
    · rw [abs_of_nonneg h, Int.toNat_of_nonneg h]; ring
    · rw [abs_of_neg h, Int.toNat_of_nonpos h.le]; simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, h0, ← Finset.mul_sum]
  unfold wl
  push_cast
  ring
lemma wl_count {ι : Type} [Fintype ι] (w : ι → ℤ) (k : ι) (T : Finset ι)
    (h0 : ∑ j, w j = 0) (hT : ∀ j, w j ≠ 0 → j ∈ T) (h1 : ∀ j, j ≠ k → |w j| ≤ 1)
    (h2 : |w k| ≤ 2) : 2 * wl w ≤ T.card + 1 := by
  have h3 : ∑ j, |w j| = ∑ j ∈ T, |w j| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
    have : w j = 0 := by_contra fun h => hj (hT j h)
    simp [this]
  have h4 : ∑ j ∈ T, |w j| ≤ ∑ j ∈ T, ((1 : ℤ) + if j = k then 1 else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = k
    · subst hj; simpa using h2
    · simpa [hj] using h1 j hj
  have h5 : ∑ j ∈ T, ((1 : ℤ) + if j = k then 1 else 0) ≤ T.card + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs <;> omega
  have h6 := wl_abs w h0
  omega
theorem quot_window {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (k : ι)
    (ρ : Hyperreal) (p s q : ℕ)
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (hent : ∀ i j, i ≠ k → j ≠ k → |M i j| ≤ 1) (hk2 : ∀ i, |M i k| ≤ 2)
    (hne : ∃ i j, M i j ≠ 0)
    (hrow : ∀ i, (∃ j, M i j ≠ 0) → WRow u (M i) ρ p s ∧ u i ≠ ρ)
    (hrec : ∀ i, ∑ j, (M i j : Hyperreal) / (u i - u j) = 0)
    (hs : 2 ≤ s) (hqp : q ≤ p) (hqs : q ≤ 2 * s + 1)
    (hA : (Finset.univ.filter fun i => ∃ j, M i j ≠ 0).card +
      3 * (Fintype.card ι - (Finset.univ.filter fun i => ∃ j, M i j ≠ 0).card) + 2 ≤ 3 * q) :
    (∀ i, ∃ j, M i j ≠ 0) ∧ p = q ∧ (q = 2 * s ∨ q = 2 * s + 1) ∧
      (Fintype.card ι + 2 = 3 * q ∨ Fintype.card ι + 3 = 3 * q) := by
  set S := Finset.univ.filter fun i => ∃ j, M i j ≠ 0 with hS
  have hmem : ∀ i, i ∈ S ↔ ∃ j, M i j ≠ 0 := fun i => by simp [hS]
  have hcol : ∀ i j, M i j ≠ 0 → j ∈ S := fun i j h => (hmem j).mpr ⟨i, by rwa [hsym j i]⟩
  obtain ⟨i0, hi0, hi0k⟩ : ∃ i, i ∈ S ∧ i ≠ k := by
    obtain ⟨i, j, hij⟩ := hne
    by_cases hik : i = k
    · refine ⟨j, hcol i j hij, fun hjk => hij ?_⟩
      rw [hik, hjk, hdiag]
    · exact ⟨i, (hmem i).mpr ⟨j, hij⟩, hik⟩
  obtain ⟨e, he, hmin⟩ := (S.erase k).exists_min_image u ⟨i0, Finset.mem_erase.mpr ⟨hi0k, hi0⟩⟩
  have heS : e ∈ S := Finset.mem_of_mem_erase he
  have hek : e ≠ k := Finset.ne_of_mem_erase he
  obtain ⟨hW, hρe⟩ := hrow e ((hmem e).mp heS)
  have hend : (Finset.univ.filter fun j => M e j ≠ 0 ∧ u j < u e).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have key : ∀ j, M e j ≠ 0 → u j < u e → j = k := fun j h1 h2 => by
      by_contra hjk
      exact absurd h2 (not_lt.mpr (hmin j (Finset.mem_erase.mpr ⟨hjk, hcol e j h1⟩)))
    rw [key x hx'.1 hx'.2, key y hy'.1 hy'.2]
  have h71 := end_row_wt u (M e) ρ p s hW hs e (hdiag e) hρe (hrec e) (Or.inl hend)
  have h0 : ∑ j, M e j = 0 := by
    have h := hW.2.2.2.2.2.1 0 hW.2.2.2.1
    simp only [pow_zero, mul_one] at h
    exact_mod_cast h
  have hcnt := wl_count (M e) k (S.erase e) h0
    (fun j hj => Finset.mem_erase.mpr ⟨fun h => hj (by rw [h, hdiag]), hcol e j hj⟩)
    (fun j hj => hent e j hek hj) (hk2 e)
  rw [Finset.card_erase_of_mem heS] at hcnt
  have hSn : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hSp : 0 < S.card := Finset.card_pos.mpr ⟨e, heS⟩
  have hfull : S.card = Fintype.card ι := by omega
  refine ⟨fun i => (hmem i).mp ?_, by omega, by omega, by omega⟩
  rw [(Finset.card_eq_iff_eq_univ S).mp hfull]
  exact Finset.mem_univ i
theorem quot_window3 {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (k : ι)
    (ρ : Hyperreal) (p s q : ℕ)
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (hent : ∀ i j, i ≠ k → j ≠ k → |M i j| ≤ 1) (hk2 : ∀ i, |M i k| ≤ 2)
    (hne : ∃ i j, M i j ≠ 0)
    (hrow : ∀ i, (∃ j, M i j ≠ 0) → WRow u (M i) ρ p s ∧ u i ≠ ρ)
    (hrec : ∀ i, ∑ j, (M i j : Hyperreal) / (u i - u j) = 0)
    (hs : 2 ≤ s) (hqp : q ≤ p) (hqs : q ≤ 2 * s + 1)
    (hA : (Finset.univ.filter fun i => ∃ j, M i j ≠ 0).card +
      3 * (Fintype.card ι - (Finset.univ.filter fun i => ∃ j, M i j ≠ 0).card) + 2 ≤ 3 * q)
    (dg : ι → ℕ) (hmono : ∀ i j, dg i < dg j → u i < u j)
    (hbal : ∀ i (b : ℕ), ∑ j ∈ Finset.univ.filter (fun j => dg j = b), M i j = 0)
    (hlo : ∀ i, i ≠ k → wl (M i) ≤ dg i)
    (hhi : ∀ i, i ≠ k → dg i + wl (M i) ≤ Fintype.card ι)
    (hD : ∃ i j, dg i ≠ dg j) :
    p = q ∧ q = 2 * s + 1 ∧ Fintype.card ι + 2 = 3 * q ∧
      (∀ i, i ≠ k → dg i = 3 * s ∨ dg i = 3 * s + 1) ∧
      (∃ i, i ≠ k ∧ dg i = 3 * s) ∧ (∃ i, i ≠ k ∧ dg i = 3 * s + 1) ∧
      ∃ i, i ≠ k ∧ dg i = dg k := by
  obtain ⟨hall, hpq, hq2, hN⟩ :=
    quot_window u M k ρ p s q hsym hdiag hent hk2 hne hrow hrec hs hqp hqs hA
  have hcolk : ∃ i, i ≠ k ∧ dg i = dg k := by
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := hall k
    have h1 := hbal j (dg k)
    have h2 : Finset.univ.filter (fun i => dg i = dg k) = {k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by_contra fun hik => hc i hik h, fun h => by rw [h]⟩
    rw [h2, Finset.sum_singleton] at h1
    exact hj (by rw [hsym k j, h1])
  have hne' : (Finset.univ.erase k).Nonempty := by
    obtain ⟨i, hi, _⟩ := hcolk
    exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  obtain ⟨e1, he1, hmin⟩ := (Finset.univ.erase k).exists_min_image u hne'
  obtain ⟨e2, he2, hmax⟩ := (Finset.univ.erase k).exists_max_image u hne'
  have he1k := Finset.ne_of_mem_erase he1
  have he2k := Finset.ne_of_mem_erase he2
  have hin : ∀ j, j ≠ k → j ∈ Finset.univ.erase k := fun j hj =>
    Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hl1 : p + s ≤ wl (M e1) + 1 := by
    obtain ⟨hW, hρe⟩ := hrow e1 (hall e1)
    refine end_row_wt u (M e1) ρ p s hW hs e1 (hdiag e1) hρe (hrec e1) (Or.inl ?_)
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have key : ∀ j, u j < u e1 → j = k := fun j h2 => by
      by_contra hjk
      exact absurd h2 (not_lt.mpr (hmin j (hin j hjk)))
    rw [key x (Finset.mem_filter.mp hx).2.2, key y (Finset.mem_filter.mp hy).2.2]
  have hl2 : p + s ≤ wl (M e2) + 1 := by
    obtain ⟨hW, hρe⟩ := hrow e2 (hall e2)
    refine end_row_wt u (M e2) ρ p s hW hs e2 (hdiag e2) hρe (hrec e2) (Or.inr ?_)
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have key : ∀ j, u e2 < u j → j = k := fun j h2 => by
      by_contra hjk
      exact absurd h2 (not_lt.mpr (hmax j (hin j hjk)))
    rw [key x (Finset.mem_filter.mp hx).2.2, key y (Finset.mem_filter.mp hy).2.2]
  have hd1 : ∀ i, i ≠ k → dg e1 ≤ dg i := fun i hi => by
    by_contra h
    exact absurd (hmono i e1 (not_le.mp h)) (not_lt.mpr (hmin i (hin i hi)))
  have hd2 : ∀ i, i ≠ k → dg i ≤ dg e2 := fun i hi => by
    by_contra h
    exact absurd (hmono e2 i (not_le.mp h)) (not_lt.mpr (hmax i (hin i hi)))
  have a1 := hlo e1 he1k
  have a2 := hhi e2 he2k
  have b1 := hd1 e2 he2k
  have hreg : dg e1 ≠ dg e2 := by
    intro h
    obtain ⟨i, j, hij⟩ := hD
    obtain ⟨i0, hi0, hi0k⟩ := hcolk
    have hc : ∀ i, dg i = dg e1 := fun i => by
      by_cases hik : i = k
      · have c1 := hd1 i0 hi0
        have c2 := hd2 i0 hi0
        rw [hik, ← hi0k]
        omega
      · have c1 := hd1 i hik
        have c2 := hd2 i hik
        omega
    exact hij (by rw [hc i, hc j])
  refine ⟨hpq, by omega, by omega, fun i hi => ?_, ⟨e1, he1k, by omega⟩, ⟨e2, he2k, by omega⟩,
    hcolk⟩
  have c1 := hd1 i hi
  have c2 := hd2 i hi
  omega
variable {n : ℕ}
lemma wc_two_sum (G : SimpleGraph (Fin n)) (i : Fin n) :
    wc G 2 i = ∑ j, aE ℤ G i j * (G.degree j : ℤ) := by
  show ∑ j, aE ℤ G i j * wc G 1 j = _
  simp only [wc_one]
lemma deg_sum_E (G : SimpleGraph (Fin n)) (i : Fin n) : (G.degree i : ℤ) = ∑ j, aE ℤ G i j := by
  rw [← wc_one]
  show ∑ j, aE ℤ G i j * wc G 0 j = _
  simp [wc]
theorem two_deg_walks (G : SimpleGraph (Fin n)) (d1 d2 : ℕ)
    (hdeg : ∀ i, G.degree i = d1 ∨ G.degree i = d2)
    (hns : ∀ i i', G.degree i = G.degree i' → wc G 2 i = wc G 2 i') :
    ∀ k i i', G.degree i = G.degree i' → wc G k i = wc G k i' := by
  intro k
  induction k with
  | zero => intro i i' _; rfl
  | succ k ih =>
    intro i i' hi
    obtain ⟨lam, mu, h⟩ : ∃ lam mu : ℚ, ∀ j, (wc G k j : ℚ) = lam + mu * (G.degree j : ℚ) := by
      by_cases hc : ∀ j, G.degree j = G.degree i
      · exact ⟨wc G k i, 0, fun j => by rw [ih j i (hc j)]; ring⟩
      · push Not at hc
        obtain ⟨i2, h2⟩ := hc
        have hne : (G.degree i2 : ℚ) - G.degree i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
        refine ⟨wc G k i - (wc G k i2 - wc G k i) / (G.degree i2 - G.degree i) * G.degree i,
          (wc G k i2 - wc G k i) / (G.degree i2 - G.degree i), fun j => ?_⟩
        have hj : G.degree j = G.degree i ∨ G.degree j = G.degree i2 := by
          have a1 := hdeg j
          have a2 := hdeg i
          have a3 := hdeg i2
          omega
        rcases hj with hj | hj
        · rw [ih j i hj, hj]; ring
        · rw [ih j i2 hj, hj]; field_simp; ring
    have key : ∀ x, (wc G (k + 1) x : ℚ) =
        lam * ((G.degree x : ℤ) : ℚ) + mu * (wc G 2 x : ℚ) := by
      intro x
      have e1 : wc G (k + 1) x = ∑ j, aE ℤ G x j * wc G k j := rfl
      rw [e1, wc_two_sum, deg_sum_E G x]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h j]; ring
    have e := key i
    have e' := key i'
    have hq : (wc G (k + 1) i : ℚ) = wc G (k + 1) i' := by rw [e, e', hi, hns i i' hi]
    exact_mod_cast hq
theorem w3_close (G : SimpleGraph (Fin n)) {a b : Fin n} (hO : OnePair G a b) (hn : 5 ≤ n)
    (d1 d2 : ℕ) (hdeg : ∀ i, G.degree i = d1 ∨ G.degree i = d2)
    (hns : ∀ i i', G.degree i = G.degree i' → wc G 2 i = wc G 2 i') : False := by
  have hw := two_deg_walks G d1 d2 hdeg hns
  set S : Finset (Fin n) := (Finset.univ.erase a).erase b with hS
  have hcard : 3 ≤ S.card := by
    have h1 : (Finset.univ.erase a : Finset (Fin n)).card = n - 1 := by simp
    have h2 : (Finset.univ.erase a : Finset (Fin n)).card - 1 ≤ S.card :=
      Finset.pred_card_le_card_erase
    omega
  have hmap : ∀ i ∈ S, G.degree i ∈ ({d1, d2} : Finset ℕ) := fun i _ => by
    rcases hdeg i with h | h <;> simp [h]
  have hlt : ({d1, d2} : Finset ℕ).card < S.card := by
    have := Finset.card_le_two (a := d1) (b := d2)
    omega
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  have hx1 := Finset.mem_erase.mp hx
  have hx2 := Finset.mem_erase.mp hx1.2
  rcases hO.2.2 x y (fun k => hw k x y hd) with h | h | h
  · exact hxy h
  · exact hx2.1 h.1
  · exact hx1.1 h.1
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
def St (z : Hyperreal) (r : ℝ) : Prop :=
  0 ≤ ArchimedeanClass.mk z ∧ ArchimedeanClass.stdPart z = r
lemma St_add {z w : Hyperreal} {r s : ℝ} (hz : St z r) (hw : St w s) : St (z + w) (r + s) :=
  ⟨(le_min hz.1 hw.1).trans (ArchimedeanClass.min_le_mk_add _ _), by
    rw [ArchimedeanClass.stdPart_add hz.1 hw.1, hz.2, hw.2]⟩
lemma St_mul {z w : Hyperreal} {r s : ℝ} (hz : St z r) (hw : St w s) : St (z * w) (r * s) :=
  ⟨by rw [ArchimedeanClass.mk_mul]; exact add_nonneg hz.1 hw.1, by
    rw [ArchimedeanClass.stdPart_mul hz.1 hw.1, hz.2, hw.2]⟩
lemma St_int (m : ℤ) : St (m : Hyperreal) m :=
  ⟨ArchimedeanClass.mk_intCast_nonneg _, ArchimedeanClass.stdPart_intCast _⟩
lemma St_pow {z : Hyperreal} {r : ℝ} (hz : St z r) (k : ℕ) : St (z ^ k) (r ^ k) := by
  induction k with
  | zero => simpa using St_int 1
  | succ k ih => rw [pow_succ, pow_succ]; exact St_mul ih hz
lemma St_eps : St Hyperreal.epsilon 0 :=
  ⟨Hyperreal.archimedeanClassMk_epsilon_pos.le,
    ArchimedeanClass.stdPart_eq_zero.mpr Hyperreal.archimedeanClassMk_epsilon_pos.ne'⟩
lemma St_sum {ι : Type} (s : Finset ι) (z : ι → Hyperreal) (r : ι → ℝ)
    (h : ∀ i ∈ s, St (z i) (r i)) : St (∑ i ∈ s, z i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using St_int 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact St_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma St_congr {z : Hyperreal} {r s : ℝ} (h : St z r) (hs : s = r) : St z s := hs ▸ h
lemma St_sub_int (d1 d2 : ℤ) : St ((d1 : Hyperreal) - d2) ((d1 : ℝ) - d2) := by
  have h := St_int (d1 - d2)
  push_cast at h
  exact h
lemma mom_gen {ι : Type} [Fintype ι] (P : ι → Prop) (r w : ι → ℤ) (d1 d2 : ℤ)
    (x Z : ι → Hyperreal) (hZ : ∀ j, St (Z j) (w j))
    (hX1 : ∀ j, P j → x j = d1 + Hyperreal.epsilon * Z j)
    (hX2 : ∀ j, ¬ P j → x j = d2 + Hyperreal.epsilon * Z j) (D : ℕ)
    (hpoly : ∀ Q : Polynomial Hyperreal, Q.natDegree ≤ D →
      ∑ j, (r j : Hyperreal) * Q.eval (x j) = 0)
    (α k : ℕ) (hαk : α + (α + k) ≤ D) :
    ∑ j, (r j : ℝ) * (if P j then (w j : ℝ) ^ α * ((d1 : ℝ) - d2) ^ (α + k)
      else (0 : ℝ) ^ k * (((d2 : ℝ) - d1) ^ α * (w j : ℝ) ^ (α + k))) = 0 := by
  set Q : Polynomial Hyperreal :=
    (X - C (d1 : Hyperreal)) ^ α * (X - C (d2 : Hyperreal)) ^ (α + k) with hQ
  have hdeg : Q.natDegree ≤ D := by
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_pow_le (p := (X - C (d1 : Hyperreal))) (n := α)
    have h2 := natDegree_pow_le (p := (X - C (d2 : Hyperreal))) (n := α + k)
    rw [natDegree_X_sub_C] at h1 h2
    omega
  have h0 := hpoly Q hdeg
  set T : ι → Hyperreal := fun j =>
    if P j then Z j ^ α * (((d1 : Hyperreal) - d2) + Hyperreal.epsilon * Z j) ^ (α + k)
    else Hyperreal.epsilon ^ k *
      ((((d2 : Hyperreal) - d1) + Hyperreal.epsilon * Z j) ^ α * Z j ^ (α + k)) with hT
  have hev : ∀ j, Q.eval (x j) = Hyperreal.epsilon ^ α * T j := by
    intro j
    simp only [hQ, hT, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    by_cases hj : P j
    · rw [ite_eq_left hj, hX1 j hj]; ring
    · rw [ite_eq_right hj, hX2 j hj]; ring
  have h1 : ∑ j, (r j : Hyperreal) * T j = 0 := by
    have h2 : Hyperreal.epsilon ^ α * ∑ j, (r j : Hyperreal) * T j = 0 := by
      rw [← h0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hev j]; ring
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ Hyperreal.epsilon_ne_zero)
  have hst : St (∑ j, (r j : Hyperreal) * T j)
      (∑ j, (r j : ℝ) * (if P j then (w j : ℝ) ^ α * ((d1 : ℝ) - d2) ^ (α + k)
        else (0 : ℝ) ^ k * (((d2 : ℝ) - d1) ^ α * (w j : ℝ) ^ (α + k)))) := by
    refine St_sum _ _ _ fun j _ => St_mul (St_int (r j)) ?_
    simp only [hT]
    by_cases hj : P j
    · rw [ite_eq_left hj, ite_eq_left hj]
      have e1 := St_add (St_sub_int d1 d2) (St_mul St_eps (hZ j))
      exact St_congr (St_mul (St_pow (hZ j) α) (St_pow e1 (α + k))) (by ring)
    · rw [ite_eq_right hj, ite_eq_right hj]
      have e2 := St_add (St_sub_int d2 d1) (St_mul St_eps (hZ j))
      exact St_congr (St_mul (St_pow St_eps k) (St_mul (St_pow e2 α) (St_pow (hZ j) (α + k))))
        (by ring)
  have h3 := hst.2
  rw [h1, ArchimedeanClass.stdPart_zero] at h3
  exact h3.symm
lemma mom_low {ι : Type} [Fintype ι] (P : ι → Prop) (r w : ι → ℤ) (d1 d2 : ℤ) (hd : d1 ≠ d2)
    (x Z : ι → Hyperreal) (hZ : ∀ j, St (Z j) (w j))
    (hX1 : ∀ j, P j → x j = d1 + Hyperreal.epsilon * Z j)
    (hX2 : ∀ j, ¬ P j → x j = d2 + Hyperreal.epsilon * Z j) (D : ℕ)
    (hpoly : ∀ Q : Polynomial Hyperreal, Q.natDegree ≤ D →
      ∑ j, (r j : Hyperreal) * Q.eval (x j) = 0)
    (a : ℕ) (ha : 2 * a + 1 ≤ D) : ∑ j, r j * (if P j then w j ^ a else 0) = 0 := by
  have h := mom_gen P r w d1 d2 x Z hZ hX1 hX2 D hpoly a 1 (by omega)
  have hΔ : ((d1 : ℝ) - d2) ^ (a + 1) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast hd))
  have h2 : ((d1 : ℝ) - d2) ^ (a + 1) * ∑ j, (r j : ℝ) * (if P j then (w j : ℝ) ^ a else 0) = 0 := by
    refine Eq.trans ?_ h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · simp only [ite_eq_left hj]; ring
    · simp only [ite_eq_right hj]; ring
  have h3 := (mul_eq_zero.mp h2).resolve_left hΔ
  have h4 : ((∑ j, r j * (if P j then w j ^ a else 0) : ℤ) : ℝ) = 0 := by
    push_cast
    exact h3
  exact_mod_cast h4
lemma mom_mid {ι : Type} [Fintype ι] (P : ι → Prop) (r w : ι → ℤ) (d1 d2 : ℤ)
    (x Z : ι → Hyperreal) (hZ : ∀ j, St (Z j) (w j))
    (hX1 : ∀ j, P j → x j = d1 + Hyperreal.epsilon * Z j)
    (hX2 : ∀ j, ¬ P j → x j = d2 + Hyperreal.epsilon * Z j) (D : ℕ)
    (hpoly : ∀ Q : Polynomial Hyperreal, Q.natDegree ≤ D →
      ∑ j, (r j : Hyperreal) * Q.eval (x j) = 0)
    (s : ℕ) (hs : 2 * s ≤ D) :
    (d1 - d2) ^ s * ∑ j, r j * (if P j then w j ^ s else 0) +
      (d2 - d1) ^ s * ∑ j, r j * (if P j then 0 else w j ^ s) = 0 := by
  have h := mom_gen P r w d1 d2 x Z hZ hX1 hX2 D hpoly s 0 (by omega)
  have h4 : (((d1 - d2) ^ s * ∑ j, r j * (if P j then w j ^ s else 0) +
      (d2 - d1) ^ s * ∑ j, r j * (if P j then 0 else w j ^ s) : ℤ) : ℝ) = 0 := by
    push_cast
    refine Eq.trans ?_ h
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · simp only [ite_eq_left hj, add_zero, pow_zero]; ring
    · simp only [ite_eq_right hj, add_zero, pow_zero]; ring
  exact_mod_cast h4
lemma lev {ι : Type} [Fintype ι] (P : ι → Prop) (r f : ι → ℤ) (S : Finset ℤ)
    (hS : ∀ i, P i → f i ∈ S)
    (hm : ∀ a < S.card, ∑ j, r j * (if P j then f j ^ a else 0) = 0) (c : ℤ) :
    ∑ j, r j * (if P j ∧ f j = c then 1 else 0) = 0 := by
  by_cases hc : c ∈ S
  · set g : Polynomial ℤ := ∏ c' ∈ S.erase c, (X - C c') with hg
    have hdeg : g.natDegree < S.card := by
      rw [hg, natDegree_prod_of_monic _ _ fun c' _ => monic_X_sub_C c']
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card (Finset.erase_ssubset hc)
    have hg0 : g.eval c ≠ 0 := by
      rw [hg, eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun c' hc' => ?_
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hc').symm
    have h1 : ∑ j, r j * (if P j then g.eval (f j) else 0) = 0 := by
      have h2 : ∀ j, r j * (if P j then g.eval (f j) else 0) =
          ∑ a ∈ Finset.range S.card, g.coeff a * (r j * (if P j then f j ^ a else 0)) := by
        intro j
        split_ifs
        · rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        · simp
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [← Finset.mul_sum, hm a (Finset.mem_range.mp ha), mul_zero]
    have h3 : ∀ j, r j * (if P j then g.eval (f j) else 0) =
        g.eval c * (r j * (if P j ∧ f j = c then 1 else 0)) := by
      intro j
      by_cases hP : P j
      · by_cases hf : f j = c
        · have hc' : P j ∧ f j = c := ⟨hP, hf⟩
          rw [ite_eq_left hP, ite_eq_left hc', hf]; ring
        · have h0 : g.eval (f j) = 0 := by
            rw [hg, eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hf, hS j hP⟩) (by simp)
          simp [hP, hf, h0]
      · simp [hP]
    simp only [h3] at h1
    rw [← Finset.mul_sum] at h1
    exact (mul_eq_zero.mp h1).resolve_left hg0
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ (P j ∧ f j = c) := fun h => hc (h.2 ▸ hS j h.1)
    simp [this]
theorem level_ker {ι : Type} [Fintype ι] (P : ι → Prop) (r w : ι → ℤ) (d1 d2 : ℤ) (hd : d1 ≠ d2)
    (x Z : ι → Hyperreal) (hZ : ∀ j, St (Z j) (w j))
    (hX1 : ∀ j, P j → x j = d1 + Hyperreal.epsilon * Z j)
    (hX2 : ∀ j, ¬ P j → x j = d2 + Hyperreal.epsilon * Z j) (s : ℕ)
    (hpoly : ∀ Q : Polynomial Hyperreal, Q.natDegree ≤ 2 * s →
      ∑ j, (r j : Hyperreal) * Q.eval (x j) = 0)
    (A B : Finset ℤ) (hA : ∀ j, P j → w j ∈ A) (hB : ∀ j, ¬ P j → w j ∈ B)
    (hAc : A.card ≤ s + 1) (hBc : B.card ≤ s) (c : ℤ) :
    ∑ j, r j * (if P j ∧ w j = c then 1 else 0) = 0 ∧
      ∑ j, r j * (if ¬ P j ∧ w j = c then 1 else 0) = 0 := by
  have hlevB : ∀ c, ∑ j, r j * (if ¬ P j ∧ w j = c then 1 else 0) = 0 := fun c => by
    have h := lev (fun j => ¬ P j) r w B hB (fun a ha =>
      mom_low (fun j => ¬ P j) r w d2 d1 hd.symm x Z hZ hX2 (fun j hj => hX1 j (not_not.mp hj))
        (2 * s) hpoly a (by omega)) c
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    by_cases hj : P j <;> by_cases hw : w j = c <;> simp [hj, hw]
  have hBs : ∑ j, r j * (if P j then 0 else w j ^ s) = 0 := by
    have e : ∀ j, r j * (if P j then 0 else w j ^ s) =
        ∑ c ∈ B, c ^ s * (r j * (if ¬ P j ∧ w j = c then 1 else 0)) := by
      intro j
      by_cases hj : P j
      · simp [hj]
      · have e2 : ∀ c ∈ B, c ^ s * (r j * (if ¬ P j ∧ w j = c then 1 else 0)) =
            if w j = c then c ^ s * r j else 0 := by
          intro c _
          by_cases h : w j = c <;> simp [hj, h]
        rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq, ite_eq_left (hB j hj), ite_eq_right hj]
        ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, hlevB c, mul_zero]
  have hlowA : ∀ a < A.card, ∑ j, r j * (if P j then w j ^ a else 0) = 0 := by
    intro a ha
    rcases Nat.lt_or_ge a s with h | h
    · exact mom_low P r w d1 d2 hd x Z hZ hX1 hX2 (2 * s) hpoly a (by omega)
    · obtain rfl : a = s := by omega
      have hm := mom_mid P r w d1 d2 x Z hZ hX1 hX2 (2 * a) hpoly a le_rfl
      rw [hBs, mul_zero, add_zero] at hm
      exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hd))
  exact ⟨lev P r w A hA hlowA c, hlevB c⟩
lemma fin_C {c : Hyperreal} (hc : 0 ≤ ArchimedeanClass.mk c) (d : ℕ) :
    0 ≤ ArchimedeanClass.mk ((C c).coeff d) := by
  rw [coeff_C]; split_ifs <;> simp [hc]
lemma fin_X (d : ℕ) : 0 ≤ ArchimedeanClass.mk ((X : Polynomial Hyperreal).coeff d) := by
  rw [coeff_X]; split_ifs <;> simp
lemma stP_lin_pow (x y : Hyperreal) (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) (J : ℕ) :
    (∀ d, 0 ≤ ArchimedeanClass.mk (((C x + C y * X) ^ J).coeff d)) ∧
      stP ((C x + C y * X) ^ J) =
        (C (ArchimedeanClass.stdPart x) + C (ArchimedeanClass.stdPart y) * X) ^ J := by
  obtain ⟨m1, m2⟩ := stP_mul (C y) X (fin_C hy) fin_X
  have a1 : ∀ d, 0 ≤ ArchimedeanClass.mk ((C x + C y * X).coeff d) := fun d => by
    rw [coeff_add]
    exact (le_min (fin_C hx d) (m1 d)).trans (ArchimedeanClass.min_le_mk_add _ _)
  have a2 : stP (C x + C y * X) =
      C (ArchimedeanClass.stdPart x) + C (ArchimedeanClass.stdPart y) * X := by
    rw [stP_add _ _ (fin_C hx) m1, m2, (stP_C_X x).1, (stP_C_X y).1, (stP_C_X 0).2]
  induction J with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1]
    exact ⟨fin_C (by simp), by rw [(stP_C_X 1).1, ArchimedeanClass.stdPart_one, C_1]⟩
  | succ J ih =>
    obtain ⟨p1, p2⟩ := stP_mul _ _ ih.1 a1
    rw [pow_succ, pow_succ]
    exact ⟨p1, by rw [p2, ih.2, a2]⟩
lemma stP_prod {κ : Type} (s : Finset κ) (y : κ → Hyperreal) (e : Hyperreal)
    (hy : ∀ j ∈ s, 0 ≤ ArchimedeanClass.mk (y j)) (he : 0 < ArchimedeanClass.mk e) :
    (∀ d, 0 ≤ ArchimedeanClass.mk ((∏ j ∈ s, (C (y j) + C e * X)).coeff d)) ∧
      stP (∏ j ∈ s, (C (y j) + C e * X)) = C (∏ j ∈ s, ArchimedeanClass.stdPart (y j)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1]
    exact ⟨fin_C (by simp), by rw [(stP_C_X 1).1, ArchimedeanClass.stdPart_one]⟩
  | insert j s hj ih =>
    have ih' := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have h1 := stP_lin_pow (y j) e (hy j (Finset.mem_insert_self j s)) he.le 1
    rw [pow_one, pow_one, ArchimedeanClass.stdPart_eq_zero.mpr he.ne', C_0, zero_mul,
      add_zero] at h1
    obtain ⟨p1, p2⟩ := stP_mul _ _ h1.1 ih'.1
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact ⟨p1, by rw [p2, h1.2, ih'.2, C_mul]⟩
theorem cell_no_split {ι : Type} [Fintype ι] (Z : ι → Hyperreal) (hZ : Function.Injective Z)
    (hfin : ∀ i, 0 ≤ ArchimedeanClass.mk (Z i)) (Fn Q : Polynomial Hyperreal)
    (hF : ∀ k, 0 ≤ ArchimedeanClass.mk (Fn.coeff k))
    (hQ : ∀ k, 0 ≤ ArchimedeanClass.mk (Q.coeff k))
    (c : ℝ) (hc : c ≠ 0) (hQc : stP Q = C c)
    (h0 : ∀ a, clSum Z Fn Q a = 0)
    (hnum : (∃ c' : ℝ, c' ≠ 0 ∧ stP Fn = C c') ∨
      (∃ (u : ℝ) (K : ℕ), stP Fn = (X - C u) ^ K ∧ Fintype.card ι ≤ K ∧
        (Finset.univ.image fun i => ArchimedeanClass.stdPart (Z i)).card ≤ 3)) :
    (Finset.univ.image fun i => ArchimedeanClass.stdPart (Z i)).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hm1 : ∀ a ∈ Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i)),
      1 ≤ (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = a).card := fun a ha => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have hres : ∀ a ∈ Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i)),
      resid (stP Fn) (lvlDen (Finset.univ.image fun i => ArchimedeanClass.stdPart (Z i))
        (fun b => (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = b).card) a) a
        (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = a).card = 0 := by
    intro a ha
    have h := (cluster_residue Z hZ hfin Fn Q hF hQ a (by rw [hQc, eval_C]; exact hc) ha).2
    rw [h0 a, ArchimedeanClass.stdPart_zero, hQc, resid_const_den _ _ c hc] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hc)
  rcases hnum with ⟨c', hc', hF'⟩ | ⟨u, K, hF', hK, h3⟩
  · obtain ⟨a, ha, hne⟩ := resid_const _ hcon _ hm1 c' hc'
    rw [← hF'] at hne
    exact hne (hres a ha)
  · have hsum : ∑ a ∈ Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i)),
        (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = a).card =
        Fintype.card ι := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_image (fun i => ArchimedeanClass.stdPart (Z i))
        Finset.univ).symm
    obtain ⟨a, ha, hne⟩ := resid_lemma82 _ hcon h3 _ hm1 u K (by omega)
    rw [← hF'] at hne
    exact hne (hres a ha)
theorem pole_small {ι : Type} [Fintype ι] (Z : ι → Hyperreal) (hZ : Function.Injective Z)
    (hfin : ∀ i, 0 ≤ ArchimedeanClass.mk (Z i)) (R : Hyperreal) (J : ℕ) (d d' : ℝ) (hdd : d ≠ d')
    (hlev : (Finset.univ.image fun i => ArchimedeanClass.stdPart (Z i)) = {d, d'})
    (hRf : 0 ≤ ArchimedeanClass.mk R) (hRs : ArchimedeanClass.stdPart R = d)
    (h0 : clSum Z ((X - C R) ^ J) 1 d = 0) :
    (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = d).card ≤ J := by
  by_contra hcon
  push Not at hcon
  have hnum := stP_lin_pow (-R) 1 (by rwa [ArchimedeanClass.mk_neg]) (by simp) J
  have e : (C (-R) + C (1 : Hyperreal) * X : Polynomial Hyperreal) = X - C R := by
    rw [C_neg, C_1]; ring
  rw [e, ArchimedeanClass.stdPart_neg, hRs, ArchimedeanClass.stdPart_one] at hnum
  have e2 : (C (-d) + C (1 : ℝ) * X : Polynomial ℝ) = X - C d := by rw [C_neg, C_1]; ring
  rw [e2] at hnum
  obtain ⟨n1, n2⟩ := hnum
  have hQ1 : ∀ k, 0 ≤ ArchimedeanClass.mk ((1 : Polynomial Hyperreal).coeff k) := fun k => by
    rw [← C_1]; exact fin_C (by simp) k
  have hs1 : stP (1 : Polynomial Hyperreal) = 1 := by
    rw [← C_1, (stP_C_X 1).1, ArchimedeanClass.stdPart_one, C_1]
  have ha : d ∈ Finset.univ.image fun i => ArchimedeanClass.stdPart (Z i) := by
    rw [hlev]; simp
  have hb : d' ∈ Finset.univ.image fun i => ArchimedeanClass.stdPart (Z i) := by
    rw [hlev]; simp
  have h := (cluster_residue Z hZ hfin _ 1 n1 hQ1 d (by rw [hs1]; simp) ha).2
  rw [h0, ArchimedeanClass.stdPart_zero, n2, hs1, one_mul, hlev] at h
  have hden : lvlDen ({d, d'} : Finset ℝ)
      (fun b => (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = b).card) d =
      (X - C d') ^ (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = d').card := by
    unfold lvlDen
    have he : ({d, d'} : Finset ℝ).erase d = {d'} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
      · rintro rfl
        exact ⟨hdd.symm, Or.inr rfl⟩
    rw [he, Finset.prod_singleton]
  have hmb : 1 ≤ (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = d').card := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have hsh := resid_shift 1 ((X - C d') ^
    (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = d').card) d
    (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = d).card J (by omega)
  rw [mul_one, ite_eq_left hcon] at hsh
  rw [hden, hsh] at h
  have h2 := (resid_two d d' hdd
    ((Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = d).card - J)
    (Finset.univ.filter fun i => ArchimedeanClass.stdPart (Z i) = d').card (by omega) hmb 0 1).mp
    (by rw [C_0, zero_mul, zero_add, C_1]; exact h.symm)
  norm_num at h2
lemma prod_sub {ι : Type} [Fintype ι] (s : Finset ι) (i : s) (g : ι → Hyperreal) :
    Finset.prod ((Finset.univ : Finset s).erase i) (fun j => g j.1) =
      ∏ j ∈ s.erase (i : ι), g j := by
  refine Finset.prod_nbij (fun j => (j : ι)) (fun j hj => ?_)
    (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ?_) (fun _ _ => rfl)
  · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hj
    exact ⟨⟨j, h2⟩, by simpa [Subtype.ext_iff] using h1, rfl⟩
lemma sum_sub {ι : Type} [Fintype ι] {M : Type} [AddCommMonoid M] (s : Finset ι) (p : ι → Prop)
    (g : ι → M) :
    Finset.sum (Finset.univ.filter fun j : s => p j.1) (fun j => g j.1) =
      ∑ j ∈ s.filter p, g j := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort s fun j => if p j then g j else 0
theorem cell_one {ι : Type} [Fintype ι] (X : ι → Hyperreal) (T : Finset ι) (L e : Hyperreal)
    (he0 : e ≠ 0) (he : 0 < ArchimedeanClass.mk e) (Z : ι → Hyperreal)
    (hmem : ∀ i ∈ T, X i = L + e * Z i)
    (hfin : ∀ i ∈ T, 0 ≤ ArchimedeanClass.mk (Z i))
    (hinj : ∀ i ∈ T, ∀ j ∈ T, Z i = Z j → i = j)
    (hout : ∀ j, j ∉ T →
      0 ≤ ArchimedeanClass.mk (L - X j) ∧ ArchimedeanClass.stdPart (L - X j) ≠ 0)
    (R : Hyperreal) (J : ℕ)
    (h18 : ∀ a : ℝ, ∑ i ∈ T.filter (fun i => ArchimedeanClass.stdPart (Z i) = a),
      (X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j) = 0)
    (hnum : (L - R ≠ 0 ∧ 0 < ArchimedeanClass.mk (e / (L - R))) ∨
      (0 ≤ ArchimedeanClass.mk ((L - R) / e) ∧ T.card ≤ J ∧
        (T.image fun i => ArchimedeanClass.stdPart (Z i)).card ≤ 3)) :
    (T.image fun i => ArchimedeanClass.stdPart (Z i)).card ≤ 1 := by
  obtain ⟨Zs, hZs⟩ : ∃ Zs : T → Hyperreal, ∀ i : T, Zs i = Z i := ⟨fun i => Z i, fun _ => rfl⟩
  have hZinj : Function.Injective Zs := fun i j h => by
    rw [hZs, hZs] at h
    exact Subtype.ext (hinj i i.2 j j.2 h)
  have hZfin : ∀ i, 0 ≤ ArchimedeanClass.mk (Zs i) := fun i => by rw [hZs]; exact hfin i i.2
  obtain ⟨hQ1, hQ2⟩ := stP_prod (Finset.univ \ T) (fun j => L - X j) e
    (fun j hj => (hout j (Finset.mem_sdiff.mp hj).2).1) he
  have hc : ∏ j ∈ Finset.univ \ T, ArchimedeanClass.stdPart (L - X j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => (hout j (Finset.mem_sdiff.mp hj).2).2
  have him : (Finset.univ.image fun i : T => ArchimedeanClass.stdPart (Zs i)) =
      T.image fun i => ArchimedeanClass.stdPart (Z i) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hZs]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  have hQev : ∀ i : T, (∏ j ∈ Finset.univ \ T, (C (L - X j) + C e * Polynomial.X)).eval (Zs i) =
      ∏ j ∈ Finset.univ \ T, (X i - X j) := fun i => by
    rw [eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [hZs, hmem i i.2]; ring
  have hin : ∀ i : T, ∏ j ∈ T.erase (i : ι), (X i - X j) =
      e ^ (T.card - 1) * ∏ j ∈ Finset.univ.erase i, (Zs i - Zs j) := fun i => by
    simp only [hZs]
    rw [prod_sub T i fun j => Z i - Z j, ← Finset.card_erase_of_mem i.2,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hmem i i.2, hmem j (Finset.mem_of_mem_erase hj)]; ring
  have hsplit : ∀ i : T, ∏ j ∈ Finset.univ.erase (i : ι), (X i - X j) =
      (∏ j ∈ Finset.univ \ T, (X i - X j)) * ∏ j ∈ T.erase (i : ι), (X i - X j) := fun i => by
    rw [← Finset.prod_union]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and, and_true]
      by_cases h : j = i
      · subst h; simp
      · simp [h]; tauto
    · rw [Finset.disjoint_left]
      exact fun j h2 h3 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h3)
  have hzero : ∀ (Fn : Polynomial Hyperreal) (κ : Hyperreal),
      (∀ i : T, Fn.eval (Zs i) = κ * (X i - R) ^ J) → ∀ a,
        clSum Zs Fn (∏ j ∈ Finset.univ \ T, (C (L - X j) + C e * Polynomial.X)) a = 0 := by
    intro Fn κ hFn a
    have hne2 : e ^ (T.card - 1) ≠ 0 := pow_ne_zero _ he0
    have hterm : ∀ i : T, Fn.eval (Zs i) /
        ((∏ j ∈ Finset.univ \ T, (C (L - X j) + C e * Polynomial.X)).eval (Zs i) *
          ∏ j ∈ Finset.univ.erase i, (Zs i - Zs j)) =
        (κ * e ^ (T.card - 1)) *
          ((X i - R) ^ J / ∏ j ∈ Finset.univ.erase (i : ι), (X i - X j)) := by
      intro i
      rw [hFn i, hsplit i, hin i, hQev i,
        ← mul_div_mul_left (κ * (X i - R) ^ J) _ hne2]
      ring
    rw [clSum]
    refine (Finset.sum_congr (g := fun i : T => (κ * e ^ (T.card - 1)) *
      ((X i - R) ^ J / ∏ j ∈ Finset.univ.erase (i : ι), (X i - X j))) rfl
      fun i _ => by convert hterm i).trans ?_
    rw [← Finset.mul_sum]
    have h2 := sum_sub T (fun i => ArchimedeanClass.stdPart (Z i) = a)
      (fun i => (X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j))
    rw [h18 a] at h2
    simp only [hZs]
    rw [h2, mul_zero]
  rcases hnum with ⟨hLR, hδ⟩ | ⟨hy, hTJ, h3⟩
  · obtain ⟨n1, n2⟩ := stP_lin_pow 1 (e / (L - R)) (by simp) hδ.le J
    have n2' : stP ((C (1 : Hyperreal) + C (e / (L - R)) * Polynomial.X) ^ J) = C 1 := by
      rw [n2, ArchimedeanClass.stdPart_one, ArchimedeanClass.stdPart_eq_zero.mpr hδ.ne']
      simp
    have h0 := hzero ((C (1 : Hyperreal) + C (e / (L - R)) * Polynomial.X) ^ J)
      ((L - R)⁻¹ ^ J) (fun i => by
      simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X]
      rw [hZs, hmem i i.2, ← mul_pow]
      congr 1
      field_simp
      ring)
    have h := cell_no_split Zs hZinj hZfin _ _ n1 hQ1 _ hc hQ2 h0
      (Or.inl ⟨1, one_ne_zero, n2'⟩)
    rwa [him] at h
  · obtain ⟨n1, n2⟩ := stP_lin_pow ((L - R) / e) 1 hy (by simp) J
    have n2' : stP ((C ((L - R) / e) + C (1 : Hyperreal) * Polynomial.X) ^ J) =
        (Polynomial.X - C (-(ArchimedeanClass.stdPart ((L - R) / e)))) ^ J := by
      rw [n2, ArchimedeanClass.stdPart_one, C_1, C_neg]
      ring
    have h0 := hzero ((C ((L - R) / e) + C (1 : Hyperreal) * Polynomial.X) ^ J)
      (e⁻¹ ^ J) (fun i => by
      simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X]
      rw [hZs, hmem i i.2, ← mul_pow]
      congr 1
      field_simp
      ring)
    have h := cell_no_split Zs hZinj hZfin _ _ n1 hQ1 _ hc hQ2 h0
      (Or.inr ⟨_, J, n2', by rw [Fintype.card_coe]; exact hTJ, by rw [him]; exact h3⟩)
    rwa [him] at h
lemma St_X {ι : Type} (X Z : ι → Hyperreal) (dg w : ι → ℤ)
    (hX : ∀ i, X i = dg i + Hyperreal.epsilon * Z i) (hZ : ∀ i, St (Z i) (w i)) (i : ι) :
    St (X i) (dg i) := by
  rw [hX i]
  exact St_congr (St_add (St_int (dg i)) (St_mul St_eps (hZ i))) (by ring)
theorem class_one_level {ι : Type} [Fintype ι] (X Z : ι → Hyperreal) (dg w : ι → ℤ) (d d' : ℤ)
    (hd : d ≠ d') (hdg : ∀ i, dg i = d ∨ dg i = d') (h2 : ∃ i, dg i = d')
    (hX : ∀ i, X i = dg i + Hyperreal.epsilon * Z i) (hZ : ∀ i, St (Z i) (w i))
    (hinj : Function.Injective X)
    (A : Finset ℤ) (hA : ∀ j, dg j = d → w j ∈ A) (hAc : A.card ≤ 3)
    (R : Hyperreal) (J : ℕ)
    (hcls : ∑ i, (if dg i = d then (X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j)
      else 0) = 0)
    (hlvl : ∀ c : ℤ, ∑ i, (if dg i = d ∧ w i = c then
      (X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j) else 0) = 0) :
    ∀ i i', dg i = d → dg i' = d → w i = w i' := by
  intro i0 i1 hi0 hi1
  have hε0 : Hyperreal.epsilon ≠ 0 := Hyperreal.epsilon_ne_zero
  have hstX := St_X X Z dg w hX hZ
  set T : Finset ι := Finset.univ.filter fun i => dg i = d with hT
  have hTm : ∀ i, i ∈ T ↔ dg i = d := fun i => by simp [hT]
  have hcast : ∀ i, ArchimedeanClass.stdPart (Z i) = (w i : ℝ) := fun i => (hZ i).2
  have h18 : ∀ a : ℝ, ∑ i ∈ T.filter (fun i => ArchimedeanClass.stdPart (Z i) = a),
      (X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j) = 0 := by
    intro a
    by_cases ha : ∃ c : ℤ, (c : ℝ) = a
    · obtain ⟨c, rfl⟩ := ha
      rw [← hlvl c, hT, Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (dg i = d ∧ ArchimedeanClass.stdPart (Z i) = (c : ℝ)) ↔ (dg i = d ∧ w i = c) := by
        rw [hcast i]
        exact and_congr_right fun _ => Int.cast_inj
      by_cases h : dg i = d ∧ w i = c
      · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (mt e.mp h)]
    · refine Finset.sum_eq_zero fun i hi => absurd ⟨w i, ?_⟩ ha
      rw [← hcast i]
      exact (Finset.mem_filter.mp hi).2
  have hlev3 : (T.image fun i => ArchimedeanClass.stdPart (Z i)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_image_le (s := A)
      (f := fun c : ℤ => (c : ℝ))).trans hAc)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hcast i]
    exact Finset.mem_image_of_mem _ (hA i ((hTm i).mp hi))
  have hout : ∀ j, j ∉ T → 0 ≤ ArchimedeanClass.mk ((d : Hyperreal) - X j) ∧
      ArchimedeanClass.stdPart ((d : Hyperreal) - X j) ≠ 0 := by
    intro j hj
    have hj' : dg j = d' := (hdg j).resolve_left fun h => hj ((hTm j).mpr h)
    have e : (d : Hyperreal) - X j = (d : ℤ) + ((-1 : ℤ) : Hyperreal) * X j := by
      push_cast; ring
    have h := St_add (St_int d) (St_mul (St_int (-1)) (hstX j))
    rw [e]
    refine ⟨h.1, ?_⟩
    rw [h.2, hj']
    push_cast
    have : (d : ℝ) ≠ d' := by exact_mod_cast hd
    intro h0
    exact this (by linarith)
  have hnum : ((d : Hyperreal) - R ≠ 0 ∧
      0 < ArchimedeanClass.mk (Hyperreal.epsilon / ((d : Hyperreal) - R))) ∨
      (0 ≤ ArchimedeanClass.mk (((d : Hyperreal) - R) / Hyperreal.epsilon) ∧ T.card ≤ J ∧
        (T.image fun i => ArchimedeanClass.stdPart (Z i)).card ≤ 3) := by
    by_cases hy : 0 ≤ ArchimedeanClass.mk (((d : Hyperreal) - R) / Hyperreal.epsilon)
    · refine Or.inr ⟨hy, ?_, hlev3⟩
      have hR : R = (d : ℤ) + ((-1 : ℤ) : Hyperreal) * Hyperreal.epsilon *
          (((d : Hyperreal) - R) / Hyperreal.epsilon) := by
        push_cast
        field_simp
        ring
      have hRS : St R (d : ℝ) := by
        rw [hR]
        exact St_congr (St_add (St_int d) (St_mul (St_mul (St_int (-1)) St_eps) ⟨hy, rfl⟩))
          (by ring)
      obtain ⟨j1, hj1⟩ := h2
      have hlev : (Finset.univ.image fun i => ArchimedeanClass.stdPart (X i)) =
          {(d : ℝ), (d' : ℝ)} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          rw [(hstX i).2]
          rcases hdg i with h | h
          · exact Or.inl (by rw [h])
          · exact Or.inr (by rw [h])
        · rintro (rfl | rfl)
          · exact ⟨i0, by rw [(hstX i0).2, hi0]⟩
          · exact ⟨j1, by rw [(hstX j1).2, hj1]⟩
      have h0 : clSum X ((Polynomial.X - C R) ^ J) 1 (d : ℝ) = 0 := by
        rw [clSum, ← hcls, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : ArchimedeanClass.stdPart (X i) = (d : ℝ) ↔ dg i = d := by
          rw [(hstX i).2]; exact Int.cast_inj
        simp only [eval_pow, eval_sub, eval_X, eval_C, eval_one, one_mul]
        by_cases h : dg i = d
        · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (mt e.mp h)]
      have hps := pole_small X hinj (fun i => (hstX i).1) R J (d : ℝ) (d' : ℝ)
        (by exact_mod_cast hd) hlev hRS.1 hRS.2 h0
      refine le_trans (le_of_eq ?_) hps
      congr 1
      ext i
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hstX i).2]
      exact Int.cast_inj.symm
    · left
      push Not at hy
      have hy0 : ((d : Hyperreal) - R) / Hyperreal.epsilon ≠ 0 := by
        intro h
        rw [h, ArchimedeanClass.mk_zero] at hy
        exact absurd hy (by simp)
      refine ⟨fun h => hy0 (by rw [h, zero_div]), ?_⟩
      rw [← inv_div]
      by_contra hcon
      push Not at hcon
      have h3 := add_neg_of_neg_of_nonpos hy hcon
      rw [← ArchimedeanClass.mk_mul, mul_inv_cancel₀ hy0, ArchimedeanClass.mk_one] at h3
      exact lt_irrefl _ h3
  have hc := cell_one X T (d : Hyperreal) Hyperreal.epsilon hε0
    Hyperreal.archimedeanClassMk_epsilon_pos Z
    (fun i hi => by rw [hX i, (hTm i).mp hi])
    (fun i _ => (hZ i).1)
    (fun i hi j hj h => hinj (by rw [hX i, hX j, (hTm i).mp hi, (hTm j).mp hj, h]))
    hout R J h18 hnum
  have h5 := Finset.card_le_one.mp hc _
    (Finset.mem_image_of_mem _ ((hTm i0).mpr hi0)) _ (Finset.mem_image_of_mem _ ((hTm i1).mpr hi1))
  rw [hcast, hcast] at h5
  exact_mod_cast h5
theorem w3_levels {ι : Type} [Fintype ι] (X Z : ι → Hyperreal) (dg w : ι → ℤ) (d1 d2 : ℤ)
    (hd : d1 ≠ d2) (hdg : ∀ i, dg i = d1 ∨ dg i = d2)
    (h1 : ∃ i, dg i = d1) (h2 : ∃ i, dg i = d2)
    (hX : ∀ i, X i = dg i + Hyperreal.epsilon * Z i) (hZ : ∀ i, St (Z i) (w i))
    (hinj : Function.Injective X)
    (M : ι → ι → ℤ) (s : ℕ) (hs : 2 ≤ s)
    (hpoly : ∀ i, ∀ Q : Polynomial Hyperreal, Q.natDegree ≤ 2 * s →
      ∑ j, (M i j : Hyperreal) * Q.eval (X j) = 0)
    (A B : Finset ℤ) (hA : ∀ j, dg j = d1 → w j ∈ A) (hB : ∀ j, dg j = d2 → w j ∈ B)
    (hAc : A.card ≤ 3) (hBc : B.card ≤ 2)
    (R : Hyperreal) (J : ℕ)
    (h18 : ∀ g : ι → ℤ, (∀ i, ∑ j, M i j * g j = 0) →
      ∑ i, (g i : Hyperreal) * ((X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j)) = 0) :
    ∀ i i', dg i = dg i' → w i = w i' := by
  have hX1 : ∀ j, dg j = d1 → X j = d1 + Hyperreal.epsilon * Z j := fun j hj => by rw [hX j, hj]
  have hX2 : ∀ j, ¬ dg j = d1 → X j = d2 + Hyperreal.epsilon * Z j := fun j hj => by
    rw [hX j, (hdg j).resolve_left hj]
  have hB' : ∀ j, ¬ dg j = d1 → w j ∈ B := fun j hj => hB j ((hdg j).resolve_left hj)
  have hn2 : ∀ j, (¬ dg j = d1) ↔ dg j = d2 := fun j =>
    ⟨fun h => (hdg j).resolve_left h, fun h h' => hd (h'.symm.trans h)⟩
  have hk1 : ∀ c : ℤ, ∀ i, ∑ j, M i j * (if dg j = d1 ∧ w j = c then 1 else 0) = 0 := by
    intro c i
    have h := (level_ker (fun j => dg j = d1) (M i) w d1 d2 hd X Z hZ hX1 hX2 s (hpoly i) A B hA hB'
      (by omega) (by omega) c).1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    by_cases h' : dg j = d1 ∧ w j = c
    · rw [ite_eq_left h', ite_eq_left h']
    · rw [ite_eq_right h', ite_eq_right h']
  have hk2 : ∀ c : ℤ, ∀ i, ∑ j, M i j * (if dg j = d2 ∧ w j = c then 1 else 0) = 0 := by
    intro c i
    have h := (level_ker (fun j => dg j = d1) (M i) w d1 d2 hd X Z hZ hX1 hX2 s (hpoly i) A B hA hB'
      (by omega) (by omega) c).2
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    by_cases h' : dg j = d2 ∧ w j = c
    · rw [ite_eq_left h', ite_eq_left (show ¬ dg j = d1 ∧ w j = c from ⟨(hn2 j).mpr h'.1, h'.2⟩)]
    · rw [ite_eq_right h', ite_eq_right (show ¬ (¬ dg j = d1 ∧ w j = c) from
        fun h'' => h' ⟨(hn2 j).mp h''.1, h''.2⟩)]
  have hc1 : ∀ i, ∑ j, M i j * (if dg j = d1 then 1 else 0) = 0 := by
    intro i
    have h := mom_low (fun j => dg j = d1) (M i) w d1 d2 hd X Z hZ hX1 hX2 (2 * s) (hpoly i) 0
      (by omega)
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    by_cases h' : dg j = d1
    · rw [ite_eq_left h', ite_eq_left h', pow_zero]
    · rw [ite_eq_right h', ite_eq_right h']
  have hc2 : ∀ i, ∑ j, M i j * (if dg j = d2 then 1 else 0) = 0 := by
    intro i
    have h := mom_low (fun j => ¬ dg j = d1) (M i) w d2 d1 hd.symm X Z hZ hX2
      (fun j hj => hX1 j (not_not.mp hj)) (2 * s) (hpoly i) 0 (by omega)
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    by_cases h' : dg j = d2
    · rw [ite_eq_left h', ite_eq_left ((hn2 j).mpr h'), pow_zero]
    · rw [ite_eq_right h', ite_eq_right (show ¬ ¬ dg j = d1 from fun h'' => h' ((hn2 j).mp h''))]
  have conv : ∀ (p : ι → Prop) [DecidablePred p],
      (∀ i, ∑ j, M i j * (if p j then 1 else 0) = 0) →
      ∑ i, (if p i then (X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j) else 0) = 0 := by
    intro p _ hp
    refine Eq.trans ?_ (h18 _ hp)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i
    · rw [ite_eq_left h, ite_eq_left h, Int.cast_one, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero, zero_mul]
  intro i i' hii
  rcases hdg i with hi | hi
  · exact class_one_level X Z dg w d1 d2 hd hdg h2 hX hZ hinj A hA hAc R J
      (conv _ hc1) (fun c => conv _ (hk1 c)) i i' hi (hii ▸ hi)
  · exact class_one_level X Z dg w d2 d1 hd.symm (fun j => (hdg j).symm) h1 hX hZ hinj B hB
      (by omega) R J (conv _ hc2) (fun c => conv _ (hk2 c)) i i' hi (hii ▸ hi)
lemma wl_count0 {ι : Type} [Fintype ι] (w : ι → ℤ) (k : ι) (T : Finset ι)
    (h0 : ∑ j, w j = 0) (hT : ∀ j, w j ≠ 0 → j ∈ T) (h1 : ∀ j, j ≠ k → |w j| ≤ 1)
    (hk : w k = 0) : 2 * wl w ≤ T.card := by
  have h3 : ∑ j, |w j| = ∑ j ∈ T, |w j| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
    have : w j = 0 := by_contra fun h => hj (hT j h)
    simp [this]
  have h4 : ∑ j ∈ T, |w j| ≤ ∑ j ∈ T, (1 : ℤ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = k
    · subst hj; simp [hk]
    · exact h1 j hj
  have h5 : ∑ j ∈ T, (1 : ℤ) = T.card := by simp
  have h6 := wl_abs w h0
  omega
lemma sum_subT {ι : Type} [Fintype ι] (T : Finset ι) (f : ι → Hyperreal)
    (hf : ∀ i, i ∉ T → f i = 0) : ∑ i : T, f i = ∑ i, f i := by
  rw [Finset.sum_coe_sort T f]
  exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi => hf i hi
theorem ext_test_q {ι : Type} [Fintype ι] (u : ι → Hyperreal) (hu : Function.Injective u)
    (v : ι → Hyperreal) (dg : ι → ℕ) (hmono : ∀ i j, dg i < dg j → u i < u j)
    (T : Finset ι) (hpos : ∀ i ∈ T, 0 < u i) (hT : ∀ i, i ∉ T → v i = 0) (hv : ∃ i, v i ≠ 0)
    (Kn Nn : ℕ) (hmomP : ∀ a ≤ Nn, ∑ i, v i * u i ^ a = 0)
    (hmomN : ∀ j, 1 ≤ j → j ≤ Kn → ∑ i, v i * ((u i)⁻¹) ^ j = 0)
    (hcl : ∀ b : ℕ, ∑ i ∈ Finset.univ.filter (fun i => dg i = b), v i = 0) :
    Kn + Nn + (T.image dg).card + 1 ≤ T.card := by
  have hcard : Fintype.card T = T.card := Fintype.card_coe _
  have hcast : Function.Injective fun m : ℕ => (m : ℤ) := Nat.cast_injective
  have him : (Finset.univ.image fun i : T => (dg i : ℤ)).card = (T.image dg).card := by
    rw [← Finset.card_image_of_injective _ hcast]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists,
      exists_exists_and_eq_and]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e⟩, fun ⟨a, h, e⟩ => ⟨a, h, e⟩⟩
  rw [← hcard, ← him]
  refine laurent_test_classes (fun i : T => u i) (fun a b hab => Subtype.ext (hu hab))
    (fun i => hpos i i.2) (fun i => v i) ?_ _ _ ?_ _ ?_ ?_
  · obtain ⟨i, hi⟩ := hv
    have hiT : i ∈ T := by
      by_contra h
      exact hi (hT i h)
    exact Function.ne_iff.mpr ⟨⟨i, hiT⟩, hi⟩
  · intro k hk1 hk2
    rw [sum_subT T (fun i => v i * u i ^ k) fun i hi => by simp [hT i hi]]
    rcases le_or_gt 0 k with h | h
    · lift k to ℕ using h
      simp only [zpow_natCast]
      exact hmomP k (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by omega⟩
      simp only [zpow_neg, zpow_natCast, ← inv_pow]
      exact hmomN j (by omega) (by omega)
  · intro i i' h
    exact hmono i i' (by exact_mod_cast h)
  · intro b
    rw [Finset.sum_filter, sum_subT T (fun i => if (dg i : ℤ) = b then v i else 0)
      fun i hi => by simp [hT i hi]]
    by_cases hb : ∃ m : ℕ, (m : ℤ) = b
    · obtain ⟨m, rfl⟩ := hb
      refine Eq.trans ?_ (hcl m)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : dg i = m
      · simp [h]
      · have : ¬ (dg i : ℤ) = (m : ℤ) := fun h' => h (by exact_mod_cast h')
        simp [h, this]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun h => hb ⟨_, h⟩]
lemma ar_qn (n N m l δ p s q : ℕ) (hN : N + 1 = n) (hq : q = min p (2 * s + 3))
    (h61 : p + s ≤ l) (hcnt : 2 * l ≤ m - 1 + δ) (hδ : δ ≤ 1) (hm : m ≤ N) (hs1 : 1 ≤ s) :
    q + 1 ≤ n := by omega
lemma ar_cases (n N m D l δ p s q J : ℕ) (hn : 20 ≤ n) (hN : N + 1 = n)
    (hq : q = min p (2 * s + 3)) (hJ : J = (n - q - 2) / 2) (h61 : p + s ≤ l)
    (hcnt : 2 * l ≤ m - 1 + δ) (hδ : δ ≤ 1) (hm : m ≤ N) (hm0 : 0 < m)
    (ht : J - 1 + (n - 1 - q) + D + 1 ≤ m) (hD : 1 ≤ D) (hs1 : 1 ≤ s) :
    (m = N ∧ D = 1) ∨ (m = N ∧ D = 2) ∨ (m + 1 = N ∧ D = 1 ∧ δ = 1) := by omega
lemma ar_bud (n N c l δ p s q J a : ℕ) (hn : 20 ≤ n) (hN : N + 1 = n)
    (hq : q = min p (2 * s + 3)) (hJ : J = (n - q - 2) / 2) (h61 : p + s ≤ l)
    (hcnt : 2 * l ≤ N - 1 + δ) (hδ : δ ≤ 1) (ht : J - 1 + (n - 1 - q) + 2 + 1 ≤ N)
    (hs1 : 1 ≤ s) (hsmall : 2 * c ≤ N) (ha : a < c) : a + 4 + q + 1 ≤ n := by omega
lemma ar_final (n N c c' l δ p s q J : ℕ) (hn : 20 ≤ n) (hN : N + 1 = n)
    (hq : q = min p (2 * s + 3)) (hJ : J = (n - q - 2) / 2) (h61 : p + s ≤ l)
    (hcnt : 2 * l ≤ N - 1 + δ) (hδ : δ ≤ 1) (hs1 : 1 ≤ s) (hsplit : c + c' = N)
    (ht2 : J - 1 + (n - 1 - q) + 1 + 1 ≤ c') (hC2 : 2 ≤ c) : False := by omega
theorem fold_zero_q {ι : Type} [Fintype ι] (n : ℕ) (hn : 20 ≤ n) (hcard : Fintype.card ι + 1 = n)
    (u : ι → Hyperreal) (hu : Function.Injective u) (hpos : ∀ i, 0 < u i)
    (M : ι → ι → ℤ) (k : ι)
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (hent : ∀ i j, i ≠ k → j ≠ k → |M i j| ≤ 1) (hk2 : ∀ i, |M i k| ≤ 2)
    (hne : ∃ i j, M i j ≠ 0)
    (dg : ι → ℕ) (hmono : ∀ i j, dg i < dg j → u i < u j)
    (hbal : ∀ i (b : ℕ), ∑ j ∈ Finset.univ.filter (fun j => dg j = b), M i j = 0)
    (p s q J : ℕ) (hq : q = min p (2 * s + 3)) (hJ : J = (n - q - 2) / 2)
    (hrow : ∀ i, (∃ j, M i j ≠ 0) → WRow u (M i) 0 p s)
    (hrec : ∀ i, i ≠ k → ∑ j, (M i j : Hyperreal) / (u i - u j) = 0)
    (v : ι → Hyperreal) (hv0 : ∃ i, v i ≠ 0) (hvS : ∀ i, (∀ j, M i j = 0) → v i = 0)
    (hvcl : ∀ b : ℕ, ∑ i ∈ Finset.univ.filter (fun i => dg i = b), v i = 0)
    (hmomP : ∀ a, a + q + 1 ≤ n → ∑ i, v i * u i ^ a = 0)
    (hmomN : ∀ j, 1 ≤ j → j + 1 ≤ J → ∑ i, v i * ((u i)⁻¹) ^ j = 0)
    (hclm : (∀ i, ∃ j, M i j ≠ 0) → (Finset.univ.image dg).card = 2 → ∀ (b a : ℕ),
      a + 4 + q + 1 ≤ n → ∑ i ∈ Finset.univ.filter (fun i => dg i = b), v i * u i ^ a = 0)
    (hD : ∃ i j, dg i ≠ dg j)
    (hK5 : ∀ r, r ≠ k → ∃ i j, i ≠ r ∧ j ≠ r ∧ dg i ≠ dg j) : False := by
  obtain ⟨S, hSm⟩ : ∃ S : Finset ι, ∀ i, i ∈ S ↔ ∃ j, M i j ≠ 0 :=
    ⟨Finset.univ.filter fun i => ∃ j, M i j ≠ 0, fun i => by simp⟩
  have hsupp : ∀ i j, M i j ≠ 0 → j ∈ S := fun i j h => (hSm j).mpr ⟨i, by rwa [hsym j i]⟩
  have hSne : S.Nonempty := by
    obtain ⟨i, j, h⟩ := hne
    exact ⟨i, (hSm i).mpr ⟨j, h⟩⟩
  obtain ⟨e, heS, hek, hext⟩ : ∃ e ∈ S, e ≠ k ∧
      ((∀ j ∈ S, j ≠ e → u e < u j) ∨ (∀ j ∈ S, j ≠ e → u j < u e)) := by
    obtain ⟨e1, he1, hmin⟩ := Finset.exists_min_image S u hSne
    obtain ⟨e2, he2, hmax⟩ := Finset.exists_max_image S u hSne
    by_cases h1 : e1 = k
    · by_cases h2 : e2 = k
      · exfalso
        obtain ⟨j, hj⟩ := (hSm k).mp (h1 ▸ he1)
        have hjS := hsupp k j hj
        have ha := hmin j hjS
        have hb := hmax j hjS
        rw [h1] at ha
        rw [h2] at hb
        have hjk : j = k := hu (le_antisymm hb ha)
        rw [hjk, hdiag] at hj
        exact hj rfl
      · exact ⟨e2, he2, h2, Or.inr fun j hj hje =>
          lt_of_le_of_ne (hmax j hj) fun h => hje (hu h)⟩
    · exact ⟨e1, he1, h1, Or.inl fun j hj hje =>
        lt_of_le_of_ne (hmin j hj) fun h => hje (hu h).symm⟩
  have hrowe := hrow e ((hSm e).mp heS)
  have hp1 : 1 ≤ p := hrowe.2.2.2.1
  have hs1 : 1 ≤ s := hrowe.2.2.2.2.1
  have hne' : ∀ j, M e j ≠ 0 → j ≠ e := fun j hj hje => hj (by rw [hje, hdiag])
  have h61 := extreme_row_wt u (M e) 0 p s hrowe e (hdiag e) (hrec e hek)
    (Or.inl ⟨hpos e, fun j _ => hpos j⟩)
    (by
      rcases hext with h | h
      · exact Or.inl fun j hj => h j (hsupp e j hj) (hne' j hj)
      · exact Or.inr fun j hj => h j (hsupp e j hj) (hne' j hj))
  have h0e : ∑ j, M e j = 0 := by
    have h := hrowe.2.2.2.2.2.1 0 hp1
    simp only [pow_zero, mul_one] at h
    exact_mod_cast h
  obtain ⟨δ, hδ1, hδk, hcnt⟩ : ∃ δ : ℕ, δ ≤ 1 ∧ (δ = 1 → M e k ≠ 0) ∧
      2 * wl (M e) ≤ (S.erase e).card + δ := by
    by_cases hz : M e k = 0
    · exact ⟨0, by omega, by omega, wl_count0 (M e) k (S.erase e) h0e
        (fun j hj => Finset.mem_erase.mpr ⟨hne' j hj, hsupp e j hj⟩)
        (fun j hj => hent e j hek hj) hz⟩
    · exact ⟨1, le_rfl, fun _ => hz, wl_count (M e) k (S.erase e) h0e
        (fun j hj => Finset.mem_erase.mpr ⟨hne' j hj, hsupp e j hj⟩)
        (fun j hj => hent e j hek hj) (hk2 e)⟩
  rw [Finset.card_erase_of_mem heS] at hcnt
  have hSn : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hSp : 0 < S.card := Finset.card_pos.mpr ⟨e, heS⟩
  have hvT : ∀ i, i ∉ S → v i = 0 := fun i hi =>
    hvS i fun j => by_contra fun h => hi ((hSm i).mpr ⟨j, h⟩)
  have hqn : q + 1 ≤ n := ar_qn n _ _ _ δ p s q hcard hq h61 hcnt hδ1 hSn hs1
  have hmP : ∀ a ≤ n - 1 - q, ∑ i, v i * u i ^ a = 0 := fun a ha => hmomP a (by omega)
  have hmN : ∀ j, 1 ≤ j → j ≤ J - 1 → ∑ i, v i * ((u i)⁻¹) ^ j = 0 := fun j h1 h2 =>
    hmomN j h1 (by omega)
  have ht := ext_test_q u hu v dg hmono S (fun i _ => hpos i) hvT hv0 (J - 1) (n - 1 - q)
    hmP hmN hvcl
  have hD1 : 1 ≤ (S.image dg).card := Finset.card_pos.mpr (hSne.image _)
  have hconst : (S.image dg).card = 1 → ∀ i ∈ S, ∀ j ∈ S, dg i = dg j := fun h i hi j hj =>
    Finset.card_le_one.mp h.le _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj)
  have hcases : (S.card = Fintype.card ι ∧ (S.image dg).card = 1) ∨
      (S.card = Fintype.card ι ∧ (S.image dg).card = 2) ∨
      (S.card + 1 = Fintype.card ι ∧ (S.image dg).card = 1 ∧ δ = 1) :=
    ar_cases n _ _ _ _ δ p s q J hn hcard hq hJ h61 hcnt hδ1 hSn hSp ht hD1 hs1
  rcases hcases with ⟨hm, hD1'⟩ | ⟨hm, hD2⟩ | ⟨hm, hD1', hδ⟩
  · have hall : S = Finset.univ := Finset.eq_univ_of_card S hm
    obtain ⟨i, j, hij⟩ := hD
    exact hij (hconst hD1' i (hall ▸ Finset.mem_univ i) j (hall ▸ Finset.mem_univ j))
  · have hall : S = Finset.univ := Finset.eq_univ_of_card S hm
    have hall' : ∀ i, ∃ j, M i j ≠ 0 := fun i => (hSm i).mp (hall ▸ Finset.mem_univ i)
    rw [hall] at hD2
    rw [hall, Finset.card_univ] at hcnt
    rw [hall, hD2, Finset.card_univ] at ht
    have key : ∀ b b' : ℕ, b ≠ b' → Finset.univ.image dg = {b, b'} →
        2 * (Finset.univ.filter fun i => dg i = b).card ≤ Fintype.card ι → False := by
      intro b b' hbb him hsmall
      have hdg : ∀ i, dg i = b ∨ dg i = b' := fun i => by
        have : dg i ∈ Finset.univ.image dg := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [him] at this
        simpa using this
      obtain ⟨i0, -, hi0⟩ := Finset.mem_image.mp
        (show b ∈ Finset.univ.image dg by rw [him]; simp)
      obtain ⟨i1, -, hi1⟩ := Finset.mem_image.mp
        (show b' ∈ Finset.univ.image dg by rw [him]; simp)
      have hC2 : 2 ≤ (Finset.univ.filter fun i => dg i = b).card := by
        by_contra hlt
        have hle : (Finset.univ.filter fun i => dg i = b).card ≤ 1 := by omega
        have hsing : (Finset.univ.filter fun i => dg i = b) = {i0} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hi0], fun x hx => ?_⟩
          exact Finset.card_le_one.mp hle x hx i0 (by simp [hi0])
        obtain ⟨j, hj⟩ := hall' i0
        have h1 := hbal j b
        rw [hsing, Finset.sum_singleton] at h1
        rw [hsym i0 j] at hj
        exact hj h1
      have hsplit : (Finset.univ.filter fun i => dg i = b).card +
          (Finset.univ.filter fun i => dg i = b').card = Fintype.card ι := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
          (fun i => dg i = b)
        rw [Finset.card_univ] at h1
        rw [← h1]
        congr 2
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h h' => hbb (h'.symm.trans h), fun h => (hdg i).resolve_left h⟩
      have hvC : ∀ i ∈ Finset.univ.filter (fun i => dg i = b), v i = 0 :=
        vander_BP _ u v hu fun a ha => hclm hall' hD2 b a
          (ar_bud n _ _ _ δ p s q J a hn hcard hq hJ h61 hcnt hδ1 ht hs1 hsmall ha)
      have hvT' : ∀ i, i ∉ Finset.univ.filter (fun i => dg i = b') → v i = 0 := fun i hi =>
        hvC i (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact (hdg i).resolve_right hi)
      have ht2 := ext_test_q u hu v dg hmono _ (fun i _ => hpos i) hvT' hv0 (J - 1) (n - 1 - q)
        hmP hmN hvcl
      have him2 : ((Finset.univ.filter fun i => dg i = b').image dg).card = 1 := by
        refine Finset.card_eq_one.mpr ⟨b', Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_image.mpr ⟨i1, by simp [hi1], hi1⟩
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hi).2
      rw [him2] at ht2
      exact ar_final n _ _ _ _ δ p s q J hn hcard hq hJ h61 hcnt hδ1 hs1 hsplit ht2 hC2
    obtain ⟨b1, b2, hb12, him⟩ := Finset.card_eq_two.mp hD2
    have hdg : ∀ i, dg i = b1 ∨ dg i = b2 := fun i => by
      have : dg i ∈ Finset.univ.image dg := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [him] at this
      simpa using this
    have hsplit : (Finset.univ.filter fun i => dg i = b1).card +
        (Finset.univ.filter fun i => dg i = b2).card = Fintype.card ι := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (fun i => dg i = b1)
      rw [Finset.card_univ] at h1
      rw [← h1]
      congr 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h h' => hb12 (h'.symm.trans h), fun h => (hdg i).resolve_left h⟩
    rcases Nat.le_total (Finset.univ.filter fun i => dg i = b1).card
      (Finset.univ.filter fun i => dg i = b2).card with h | h
    · exact key b1 b2 hb12 him (by omega)
    · exact key b2 b1 hb12.symm (by rw [him, Finset.pair_comm]) (by omega)
  · have hkS : k ∈ S := hsupp e k (hδk hδ)
    obtain ⟨r, hr⟩ : ∃ r, Sᶜ = {r} := by
      rw [← Finset.card_eq_one, Finset.card_compl]
      omega
    have hrS : r ∉ S := Finset.mem_compl.mp (by rw [hr]; exact Finset.mem_singleton_self r)
    have hr' : ∀ j, j ≠ r → j ∈ S := fun j hj => by
      by_contra h
      have := Finset.mem_compl.mpr h
      rw [hr, Finset.mem_singleton] at this
      exact hj this
    obtain ⟨i, j, hi, hj, hij⟩ := hK5 r (fun h => hrS (h ▸ hkS))
    exact hij (hconst hD1' i (hr' i hi) j (hr' j hj))
lemma prod_eraseT {ι : Type} [Fintype ι] (T : Finset ι) (_ : DecidableEq T) (i : T)
    (f : ι → Hyperreal) : ∏ j ∈ Finset.univ.erase i, f j = ∏ j ∈ T.erase i, f j := by
  refine Finset.prod_bij (fun j _ => (j : ι)) (fun j hj => ?_) (fun j _ k _ h => Subtype.ext h)
    (fun j hj => ?_) fun j _ => rfl
  · exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (Subtype.ext h), j.2⟩
  · exact ⟨⟨j, Finset.mem_of_mem_erase hj⟩, Finset.mem_erase.mpr
      ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
theorem lam_q {ι : Type} [Fintype ι] (n : ℕ) (u : ι → Hyperreal) (hu : Function.Injective u)
    (ρ : Hyperreal) (S : Finset ι) (hρS : ∀ i ∈ S, u i ≠ ρ)
    (v : ι → Hyperreal) (hv0 : ∃ i, v i ≠ 0) (hvS : ∀ i, i ∉ S → v i = 0)
    (q J : ℕ) (hqn : q + 1 ≤ n)
    (hmomP : ∀ a, a + q + 1 ≤ n → ∑ i, v i * u i ^ a = 0)
    (hmomN : ∀ j, 1 ≤ j → j ≤ J → ∑ i, u i * v i * ((u i - ρ)⁻¹) ^ j = 0) :
    ∃ L : Polynomial Hyperreal, L ≠ 0 ∧ L.natDegree + (n - q) + 1 ≤ S.card ∧
      (∀ i ∈ S, L.eval (u i) = (∏ j ∈ S.erase i, (u i - u j)) * v i) ∧
      (X - C ρ) ^ J ∣ X * L := by
  have hinj : Function.Injective fun i : S => u i := fun a b h => Subtype.ext (hu h)
  have hcard : Fintype.card S = S.card := Fintype.card_coe _
  obtain ⟨L, hL1, hL2⟩ := interp_moments (fun i : S => u i) hinj
    (fun i => v i) (n - q) (fun j hj =>
      (sum_subT S (fun i => v i * u i ^ j) fun i hi => by simp [hvS i hi]).trans
        (hmomP j (by omega)))
  rw [hcard] at hL2
  have hLe : ∀ i ∈ S, L.eval (u i) = (∏ j ∈ S.erase i, (u i - u j)) * v i := fun i hi => by
    rw [hL1 ⟨i, hi⟩, mul_comm]
    exact congrArg (· * _) (prod_eraseT _ _ ⟨i, hi⟩ fun j => u i - u j)
  have hL0 : L ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hv0
    have hiS : i ∈ S := by
      by_contra h
      exact hi (hvS i h)
    have h := hLe i hiS
    rw [eval_zero] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.mp h
      exact Finset.ne_of_mem_erase hj (hu (sub_eq_zero.mp h)).symm
    · exact hi h
  have hSp : 0 < S.card := by
    obtain ⟨i, hi⟩ := hv0
    exact Finset.card_pos.mpr ⟨i, by_contra fun h => hi (hvS i h)⟩
  have hdeg : L.natDegree + (n - q) + 1 ≤ S.card := by
    by_contra h
    exact hL0 (leadingCoeff_eq_zero.mp (hL2 L.natDegree (by omega)))
  refine ⟨L, hL0, hdeg, hLe, ?_⟩
  have hdiv := recip_div (fun i : S => u i) (fun i => u i * v i) ρ (fun i => hρS i i.2)
    J (fun j h1 h2 =>
      (sum_subT S (fun i => u i * v i * ((u i - ρ)⁻¹) ^ j) fun i hi => by simp [hvS i hi]).trans
        (hmomN j h1 h2))
  convert hdiv using 1
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hinj (fun i => ?_) ?_
  · rw [eval_mul, eval_X, hL1, eval_finsetSum, Finset.sum_eq_single i]
    · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      ring
    · intro k _ hk
      rw [eval_mul, eval_prod]
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero ((@Finset.mem_erase _ (_) _ _ _).mpr ⟨hk.symm, Finset.mem_univ i⟩)
          (by simp))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hcard]
    refine max_lt ?_ ?_
    · rw [natDegree_X_mul hL0]; omega
    · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := S.card - 1) _ _
        fun i _ => ?_) (by omega)
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
      simp [Finset.card_erase_of_mem]
lemma coprime_pow (ρ : Hyperreal) (hρ0 : ρ ≠ 0) (J : ℕ) :
    IsCoprime ((X - C ρ) ^ J) (X : Polynomial Hyperreal) := by
  refine IsCoprime.pow_left ?_
  have := isCoprime_X_sub_C_of_isUnit_sub (R := Hyperreal) (a := ρ) (b := 0) (by simpa using hρ0)
  simpa using this
theorem fold_A {ι : Type} [Fintype ι] (n : ℕ) (hcard : Fintype.card ι + 1 = n)
    (u : ι → Hyperreal) (hu : Function.Injective u) (ρ : Hyperreal) (hρ0 : ρ ≠ 0)
    (S : Finset ι) (hρS : ∀ i ∈ S, u i ≠ ρ)
    (v : ι → Hyperreal) (hv0 : ∃ i, v i ≠ 0) (hvS : ∀ i, i ∉ S → v i = 0)
    (q J : ℕ) (hJ : J = (n - q - 2) / 2) (hqn : q + 1 ≤ n)
    (hmomP : ∀ a, a + q + 1 ≤ n → ∑ i, v i * u i ^ a = 0)
    (hmomN : ∀ j, 1 ≤ j → j ≤ J → ∑ i, u i * v i * ((u i - ρ)⁻¹) ^ j = 0) :
    S.card + 3 * (Fintype.card ι - S.card) + 2 ≤ 3 * q := by
  obtain ⟨L, hL0, hdeg, _, hdiv⟩ := lam_q n u hu ρ S hρS v hv0 hvS q J hqn hmomP hmomN
  have h1 := natDegree_le_of_dvd ((coprime_pow ρ hρ0 J).dvd_of_dvd_mul_left hdiv) hL0
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h1
  have hSn := Finset.card_le_univ S
  omega
theorem h18_q {ι : Type} [Fintype ι] (n : ℕ) (hcard : Fintype.card ι + 1 = n)
    (u : ι → Hyperreal) (hu : Function.Injective u) (ρ : Hyperreal) (hρ0 : ρ ≠ 0)
    (hρS : ∀ i, u i ≠ ρ) (v : ι → Hyperreal) (hv0 : ∃ i, v i ≠ 0)
    (q J : ℕ) (hJ : J = (n - q - 2) / 2) (hwin : Fintype.card ι + 2 = 3 * q)
    (hmomP : ∀ a, a + q + 1 ≤ n → ∑ i, v i * u i ^ a = 0)
    (hmomN : ∀ j, 1 ≤ j → j ≤ J → ∑ i, u i * v i * ((u i - ρ)⁻¹) ^ j = 0)
    (X : ι → Hyperreal) (c1 c2 R : Hyperreal) (hc2 : c2 ≠ 0) (hX : ∀ i, X i = c2 * u i + c1)
    (hR : R = c2 * ρ + c1) (g : ι → ℤ) (hg : ∑ i, (g i : Hyperreal) * v i = 0) :
    ∑ i, (g i : Hyperreal) * ((X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j)) = 0 := by
  have hqn : q + 1 ≤ n := by omega
  obtain ⟨L, hL0, hdeg, hev, hdiv⟩ := lam_q n u hu ρ Finset.univ (fun i _ => hρS i) v hv0
    (fun i hi => absurd (Finset.mem_univ i) hi) q J hqn hmomP hmomN
  rw [Finset.card_univ] at hdeg
  obtain ⟨Nn, hN⟩ := (coprime_pow ρ hρ0 J).dvd_of_dvd_mul_left hdiv
  have hN0 : Nn ≠ 0 := by rintro rfl; exact hL0 (by rw [hN, mul_zero])
  have h1 := congrArg natDegree hN
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero ρ)) hN0, natDegree_pow,
    natDegree_X_sub_C, mul_one] at h1
  have hNd : Nn.natDegree = 0 := by omega
  have hc : Nn = C (Nn.coeff 0) := eq_C_of_natDegree_eq_zero hNd
  have hc0 : Nn.coeff 0 ≠ 0 := by
    intro h
    exact hN0 (by rw [hc, h, C_0])
  have key : ∀ i, (X i - R) ^ J / ∏ j ∈ Finset.univ.erase i, (X i - X j) =
      (c2 ^ J / c2 ^ (Fintype.card ι - 1) * (Nn.coeff 0)⁻¹) * v i := fun i => by
    have h2 := hev i (Finset.mem_univ i)
    rw [hN, hc, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_C] at h2
    have h6 : ∏ j ∈ Finset.univ.erase i, (u i - u j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
        Finset.ne_of_mem_erase hj (hu h).symm
    have h3 : X i - R = c2 * (u i - ρ) := by rw [hX, hR]; ring
    have h4 : ∏ j ∈ Finset.univ.erase i, (X i - X j) =
        c2 ^ (Fintype.card ι - 1) * ∏ j ∈ Finset.univ.erase i, (u i - u j) := by
      have h5 : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      rw [← h5, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [hX, hX]; ring
    have h7 : (u i - ρ) ^ J = (∏ j ∈ Finset.univ.erase i, (u i - u j)) * v i / Nn.coeff 0 := by
      rw [eq_div_iff hc0]; exact h2
    have hc2' : c2 ^ (Fintype.card ι - 1) ≠ 0 := pow_ne_zero _ hc2
    rw [h3, h4, mul_pow, h7]
    field_simp
  simp only [key]
  have h8 : ∑ i, (g i : Hyperreal) *
      ((c2 ^ J / c2 ^ (Fintype.card ι - 1) * (Nn.coeff 0)⁻¹) * v i) =
      (c2 ^ J / c2 ^ (Fintype.card ι - 1) * (Nn.coeff 0)⁻¹) * ∑ i, (g i : Hyperreal) * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h8, hg, mul_zero]
theorem quot_end {ι : Type} [Fintype ι] (n : ℕ) (hn : 20 ≤ n) (hcard : Fintype.card ι + 1 = n)
    (u : ι → Hyperreal) (hu : Function.Injective u) (hpos : ∀ i, 0 < u i)
    (M : ι → ι → ℤ) (k : ι)
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (hent : ∀ i j, i ≠ k → j ≠ k → |M i j| ≤ 1) (hk2 : ∀ i, |M i k| ≤ 2)
    (hne : ∃ i j, M i j ≠ 0)
    (dg : ι → ℕ) (hmono : ∀ i j, dg i < dg j → u i < u j)
    (hbal : ∀ i (b : ℕ), ∑ j ∈ Finset.univ.filter (fun j => dg j = b), M i j = 0)
    (hlo : ∀ i, i ≠ k → wl (M i) ≤ dg i)
    (hhi : ∀ i, i ≠ k → dg i + wl (M i) ≤ Fintype.card ι)
    (hD : ∃ i j, dg i ≠ dg j)
    (hK5 : ∀ r, r ≠ k → ∃ i j, i ≠ r ∧ j ≠ r ∧ dg i ≠ dg j)
    (ρ : Hyperreal) (p s q J : ℕ)
    (hq : q = min p (2 * s + 1 + if ρ = 0 then 2 else 0)) (hJ : J = (n - q - 2) / 2)
    (hrow : ∀ i, (∃ j, M i j ≠ 0) → WRow u (M i) ρ p s ∧ u i ≠ ρ)
    (hrec : ∀ i, ∑ j, (M i j : Hyperreal) / (u i - u j) = 0)
    (v : ι → Hyperreal) (hv0 : ∃ i, v i ≠ 0) (hvS : ∀ i, (∀ j, M i j = 0) → v i = 0)
    (hvcl : ∀ b : ℕ, ∑ i ∈ Finset.univ.filter (fun i => dg i = b), v i = 0)
    (hmomP : ∀ a, a + q + 1 ≤ n → ∑ i, v i * u i ^ a = 0)
    (hmomN : ∀ j, 1 ≤ j → j ≤ J → ∑ i, u i * v i * ((u i - ρ)⁻¹) ^ j = 0)
    (hclm : ρ = 0 → (∀ i, ∃ j, M i j ≠ 0) → (Finset.univ.image dg).card = 2 → ∀ (b a : ℕ),
      a + 4 + q + 1 ≤ n → ∑ i ∈ Finset.univ.filter (fun i => dg i = b), v i * u i ^ a = 0)
    (hker : ∀ g : ι → ℤ, (∀ i, ∑ j, M i j * g j = 0) → ∑ i, (g i : Hyperreal) * v i = 0)
    (X Z : ι → Hyperreal) (w : ι → ℤ) (c1 c2 : Hyperreal) (hc2 : c2 ≠ 0)
    (hXu : ∀ i, X i = c2 * u i + c1)
    (hXZ : ∀ i, X i = (dg i : Hyperreal) + Hyperreal.epsilon * Z i) (hZ : ∀ i, St (Z i) (w i))
    (hlev : p = 2 * s + 1 → Fintype.card ι = 6 * s + 1 → (∀ i, ∃ j, M i j ≠ 0) →
      (∀ i, dg i = 3 * s ∨ dg i = 3 * s + 1) → ∀ d : ℕ, ∃ A : Finset ℤ,
      (∀ j, dg j = d → w j ∈ A) ∧ A.card ≤ if dg k = d then 3 else 2) :
    (∃ d1 d2 : ℕ, ∀ i, dg i = d1 ∨ dg i = d2) ∧ ∀ i i', dg i = dg i' → w i = w i' := by
  have hρ0 : ρ ≠ 0 := by
    intro h0
    subst h0
    rw [ite_eq_left rfl] at hq
    refine fold_zero_q n hn hcard u hu hpos M k hsym hdiag hent hk2 hne dg hmono hbal p s q J
      (by omega) hJ (fun i hi => (hrow i hi).1) (fun i _ => hrec i) v hv0 hvS hvcl hmomP
      (fun j h1 h2 => ?_) (hclm rfl) hD hK5
    refine Eq.trans ?_ (hmomN (j + 1) (by omega) h2)
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hpos i).ne'
    rw [sub_zero, pow_succ]
    field_simp
  rw [ite_eq_right hρ0] at hq
  obtain ⟨i0, j0, h00⟩ := hne
  obtain ⟨i1, hi1k, hi1⟩ : ∃ i, i ≠ k ∧ ∃ j, M i j ≠ 0 := by
    by_cases h : i0 = k
    · refine ⟨j0, fun hj => h00 ?_, i0, by rwa [hsym j0 i0]⟩
      rw [h, hj, hdiag]
    · exact ⟨i0, h, j0, h00⟩
  obtain ⟨hW1, -⟩ := hrow i1 hi1
  have hs1 : 1 ≤ s := hW1.2.2.2.2.1
  have hrb := (row_bound_wt u (M i1) ρ p s hW1).2.1
  have hl1 := hlo i1 hi1k
  have hh1 := hhi i1 hi1k
  have hqn : q + 1 ≤ n := by omega
  have hSn : (Finset.univ.filter fun i => ∃ j, M i j ≠ 0).card ≤ Fintype.card ι :=
    Finset.card_le_univ _
  have hA := fold_A n hcard u hu ρ hρ0 (Finset.univ.filter fun i => ∃ j, M i j ≠ 0)
    (fun i hi => (hrow i (Finset.mem_filter.mp hi).2).2) v hv0
    (fun i hi => hvS i fun j => by_contra fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, h⟩)) q J hJ hqn hmomP hmomN
  have hs2 : 2 ≤ s := by omega
  obtain ⟨hall, -, -, -⟩ := quot_window u M k ρ p s q hsym hdiag hent hk2 ⟨i0, j0, h00⟩ hrow hrec
    hs2 (by omega) (by omega) hA
  obtain ⟨hpq, hq2, hN, hdeg, ⟨ia, hiak, hia⟩, ⟨ib, hibk, hib⟩, ic, hick, hic⟩ :=
    quot_window3 u M k ρ p s q hsym hdiag hent hk2 ⟨i0, j0, h00⟩ hrow hrec hs2 (by omega)
      (by omega) hA dg hmono hbal hlo hhi hD
  have hdegall : ∀ i, dg i = 3 * s ∨ dg i = 3 * s + 1 := fun i => by
    by_cases h : i = k
    · rw [h, ← hic]; exact hdeg ic hick
    · exact hdeg i h
  have h18 : ∀ g : ι → ℤ, (∀ i, ∑ j, M i j * g j = 0) →
      ∑ i, (g i : Hyperreal) * ((X i - (c2 * ρ + c1)) ^ J /
        ∏ j ∈ Finset.univ.erase i, (X i - X j)) = 0 :=
    fun g hg => h18_q n hcard u hu ρ hρ0 (fun i => (hrow i (hall i)).2) v hv0 q J hJ hN hmomP
      hmomN X c1 c2 _ hc2 hXu rfl g (hker g hg)
  have hpoly : ∀ i, ∀ Q : Polynomial Hyperreal, Q.natDegree ≤ 2 * s →
      ∑ j, (M i j : Hyperreal) * Q.eval (X j) = 0 := by
    intro i Q hQ
    obtain ⟨hW, -⟩ := hrow i (hall i)
    have hmom := hW.2.2.2.2.2.1
    have hd : (Q.comp (C c2 * Polynomial.X + C c1)).natDegree < p := by
      rw [natDegree_comp, natDegree_linear hc2, mul_one]; omega
    have he : ∀ j, Q.eval (X j) = (Q.comp (C c2 * Polynomial.X + C c1)).eval (u j) := fun j => by
      rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, hXu j]
    simp only [he, eval_eq_sum_range' hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have h2 := hmom a (Finset.mem_range.mp ha)
    calc ∑ j, (M i j : Hyperreal) * ((Q.comp (C c2 * Polynomial.X + C c1)).coeff a * u j ^ a)
        = (Q.comp (C c2 * Polynomial.X + C c1)).coeff a * ∑ j, (M i j : Hyperreal) * u j ^ a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  have hlev := hlev (by omega) (by omega) hall hdegall
  obtain ⟨A, hA1, hA2⟩ := hlev (dg k)
  rw [ite_eq_left rfl] at hA2
  obtain ⟨d', hd', hdk⟩ : ∃ d' : ℕ, d' ≠ dg k ∧ ∀ i, dg i = dg k ∨ dg i = d' := by
    rcases hdegall k with h | h
    · exact ⟨3 * s + 1, by omega, fun i => by rcases hdegall i with h' | h' <;> omega⟩
    · exact ⟨3 * s, by omega, fun i => by rcases hdegall i with h' | h' <;> omega⟩
  obtain ⟨B, hB1, hB2⟩ := hlev d'
  rw [ite_eq_right (fun h => hd' h.symm)] at hB2
  obtain ⟨i2, hi2⟩ : ∃ i, dg i = d' := by
    rcases hdegall k with h | h
    · exact ⟨ib, by have := hdk ib; omega⟩
    · exact ⟨ia, by have := hdk ia; omega⟩
  refine ⟨⟨dg k, d', hdk⟩, ?_⟩
  have hlv := w3_levels X Z (fun i => (dg i : ℤ)) w (dg k : ℤ) (d' : ℤ)
    (by exact_mod_cast hd'.symm)
    (fun i => (hdk i).elim (fun h => Or.inl (by exact_mod_cast h))
      (fun h => Or.inr (by exact_mod_cast h)))
    ⟨k, rfl⟩ ⟨i2, by exact_mod_cast hi2⟩
    (fun i => by
      show X i = (((dg i : ℕ) : ℤ) : Hyperreal) + _
      rw [Int.cast_natCast]; exact hXZ i)
    hZ
    (fun i j h => hu (by
      rw [hXu i, hXu j] at h
      exact mul_left_cancel₀ hc2 (add_right_cancel h)))
    M s hs2 hpoly A B
    (fun j hj => hA1 j (by exact_mod_cast hj)) (fun j hj => hB1 j (by exact_mod_cast hj))
    hA2 hB2 _ J h18
  intro i i' h
  exact hlv i i' (by exact_mod_cast h)
theorem br1_end {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (hO : OnePair G a b)
    (hn : 20 ≤ n)
    (M : {i : Fin n // i ≠ b} → {i : Fin n // i ≠ b} → ℤ)
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (hent : ∀ i j, i ≠ ⟨a, hO.1⟩ → j ≠ ⟨a, hO.1⟩ → |M i j| ≤ 1)
    (hk2 : ∀ i, |M i ⟨a, hO.1⟩| ≤ 2) (hne : ∃ i j, M i j ≠ 0)
    (hbal : ∀ i (d : ℕ), ∑ j ∈ Finset.univ.filter
      (fun j : {i : Fin n // i ≠ b} => G.degree j = d), M i j = 0)
    (hlo : ∀ i : {i : Fin n // i ≠ b}, i ≠ ⟨a, hO.1⟩ → wl (M i) ≤ G.degree i)
    (hhi : ∀ i : {i : Fin n // i ≠ b}, i ≠ ⟨a, hO.1⟩ → G.degree i + wl (M i) ≤ n - 1)
    (hK5 : ∀ r : {i : Fin n // i ≠ b}, r ≠ ⟨a, hO.1⟩ →
      ∃ i j : {i : Fin n // i ≠ b}, i ≠ r ∧ j ≠ r ∧ G.degree i ≠ G.degree j)
    (ρ : Hyperreal) (p s q J : ℕ)
    (hq : q = min p (2 * s + 1 + if ρ = 0 then 2 else 0)) (hJ : J = (n - q - 2) / 2)
    (hrow : ∀ i : {i : Fin n // i ≠ b}, (∃ j, M i j ≠ 0) →
      WRow (fun j : {i : Fin n // i ≠ b} => xs G j) (M i) ρ p s ∧ xs G i ≠ ρ)
    (hrec : ∀ i : {i : Fin n // i ≠ b}, ∑ j : {i : Fin n // i ≠ b},
      (M i j : Hyperreal) / (xs G i - xs G j) = 0)
    (v : {i : Fin n // i ≠ b} → Hyperreal) (hv0 : ∃ i, v i ≠ 0)
    (hvS : ∀ i, (∀ j, M i j = 0) → v i = 0)
    (hvcl : ∀ d : ℕ, ∑ i ∈ Finset.univ.filter
      (fun i : {i : Fin n // i ≠ b} => G.degree i = d), v i = 0)
    (hmomP : ∀ e, e + q + 1 ≤ n → ∑ i : {i : Fin n // i ≠ b}, v i * xs G i ^ e = 0)
    (hmomN : ∀ j, 1 ≤ j → j ≤ J →
      ∑ i : {i : Fin n // i ≠ b}, xs G i * v i * ((xs G i - ρ)⁻¹) ^ j = 0)
    (hclm : ρ = 0 → (∀ i, ∃ j, M i j ≠ 0) →
      (Finset.univ.image fun i : {i : Fin n // i ≠ b} => G.degree i).card = 2 → ∀ (d e : ℕ),
      e + 4 + q + 1 ≤ n → ∑ i ∈ Finset.univ.filter
        (fun i : {i : Fin n // i ≠ b} => G.degree i = d), v i * xs G i ^ e = 0)
    (hker : ∀ g : {i : Fin n // i ≠ b} → ℤ, (∀ i, ∑ j, M i j * g j = 0) →
      ∑ i, (g i : Hyperreal) * v i = 0)
    (Z : {i : Fin n // i ≠ b} → Hyperreal)
    (hXZ : ∀ i : {i : Fin n // i ≠ b},
      Xv G i = (G.degree i : Hyperreal) + Hyperreal.epsilon * Z i)
    (hZ : ∀ i : {i : Fin n // i ≠ b}, St (Z i) (wc G 2 i))
    (hlev : p = 2 * s + 1 → n = 6 * s + 2 → (∀ i, ∃ j, M i j ≠ 0) →
      (∀ i : {i : Fin n // i ≠ b}, G.degree i = 3 * s ∨ G.degree i = 3 * s + 1) →
      ∀ d : ℕ, ∃ A : Finset ℤ, (∀ j : {i : Fin n // i ≠ b}, G.degree j = d →
      wc G 2 j ∈ A) ∧ A.card ≤ if G.degree a = d then 3 else 2) : False := by
  have hcard : Fintype.card {i : Fin n // i ≠ b} + 1 = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  have hdab : G.degree a = G.degree b := by
    have h1 := hO.2.1 1
    rw [wc_one, wc_one] at h1
    exact_mod_cast h1
  have hinj : Function.Injective fun j : {i : Fin n // i ≠ b} => xs G j := by
    intro i j h
    by_contra hij
    exact xs_ne hO (fun h' => hij (Subtype.ext h')) (fun h' => j.2 h'.2) (fun h' => i.2 h'.1) h
  have hD : ∃ i j : {i : Fin n // i ≠ b}, G.degree i ≠ G.degree j := by
    by_contra hcon
    push Not at hcon
    have h2 := two_degrees1 (G := G) (by omega) hO
    have key : ∀ x : Fin n, G.degree x = G.degree a := fun x => by
      by_cases hx : x = b
      · rw [hx, hdab]
      · exact hcon ⟨x, hx⟩ ⟨a, hO.1⟩
    have h3 : (Finset.univ.image fun i : Fin n => G.degree i).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        rw [key i, key j]
    omega
  obtain ⟨⟨d1, d2, hdd⟩, hlv⟩ := quot_end n hn hcard (fun j : {i : Fin n // i ≠ b} => xs G j)
    hinj (fun i => xs_pos G i) M ⟨a, hO.1⟩ hsym hdiag hent hk2 hne
    (fun j : {i : Fin n // i ≠ b} => G.degree j)
    (fun i j h => xs_lt_of_degree_lt G i j h) hbal hlo
    (fun i hi => by have := hhi i hi; omega) hD hK5 ρ p s q J hq hJ hrow hrec v hv0 hvS hvcl
    hmomP hmomN hclm hker (fun j : {i : Fin n // i ≠ b} => Xv G j) Z
    (fun j : {i : Fin n // i ≠ b} => wc G 2 j) (-Hyperreal.omega) (Hyperreal.omega ^ 2)
    (pow_ne_zero 2 Hyperreal.omega_pos.ne') (fun i => by unfold Xv; ring) hXZ hZ
    (fun h1 h2 => hlev h1 (by omega))
  have rep : ∀ x : Fin n, ∃ j : {i : Fin n // i ≠ b},
      G.degree j = G.degree x ∧ wc G 2 j = wc G 2 x := fun x => by
    by_cases hx : x = b
    · exact ⟨⟨a, hO.1⟩, by rw [hx]; exact hdab, by rw [hx]; exact hO.2.1 2⟩
    · exact ⟨⟨x, hx⟩, rfl, rfl⟩
  refine w3_close G hO (by omega) d1 d2 (fun x => ?_) (fun x x' h => ?_)
  · obtain ⟨j, hj, -⟩ := rep x
    rw [← hj]
    exact hdd j
  · obtain ⟨j, hj1, hj2⟩ := rep x
    obtain ⟨j', hj1', hj2'⟩ := rep x'
    rw [← hj2, ← hj2']
    exact hlv j j' (by rw [hj1, hj1', h])
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
noncomputable def rowq (G H : SimpleGraph (Fin n)) (a b : Fin n) (x : Fin n)
    (j : {i : Fin n // i ≠ b}) : ℤ :=
  dM G H x j + if (j : Fin n) = a then dM G H x b else 0
noncomputable def Mq (G H : SimpleGraph (Fin n)) (a b : Fin n) (i j : {i : Fin n // i ≠ b}) : ℤ :=
  rowq G H a b i j + if (i : Fin n) = a then rowq G H a b b j else 0
lemma rowq_sum {R : Type*} [CommRing R] {a b : Fin n} (hab : a ≠ b) (x : Fin n) (f : Fin n → R)
    (hf : f a = f b) :
    ∑ j : {i : Fin n // i ≠ b}, ((rowq G H a b x j : ℤ) : R) * f j =
      ∑ j, ((dM G H x j : ℤ) : R) * f j := by
  have h1 : ∑ j : {i : Fin n // i ≠ b}, ((rowq G H a b x j : ℤ) : R) * f j
      = ∑ j ∈ Finset.univ.erase b,
        (((dM G H x j + if j = a then dM G H x b else 0 : ℤ)) : R) * f j := by
    refine (Finset.sum_subtype (Finset.univ.erase b) (fun y => ?_)
      (fun j => (((dM G H x j + if j = a then dM G H x b else 0 : ℤ)) : R) * f j)).symm
    simp
  have h2 : ∀ j ∈ Finset.univ.erase b,
      (((dM G H x j + if j = a then dM G H x b else 0 : ℤ)) : R) * f j
      = ((dM G H x j : ℤ) : R) * f j + (if j = a then ((dM G H x b : ℤ) : R) * f b else 0) := by
    intro j _
    by_cases hj : j = a
    · rw [ite_eq_left hj, ite_eq_left hj, hj, ← hf]
      push_cast
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, add_zero, add_zero]
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha,
    ← Finset.add_sum_erase Finset.univ (fun j => ((dM G H x j : ℤ) : R) * f j) (Finset.mem_univ b)]
  ring
lemma Mq_sum {R : Type*} [CommRing R] {a b : Fin n} (hab : a ≠ b) (i : {i : Fin n // i ≠ b})
    (f : Fin n → R) (hf : f a = f b) :
    ∑ j : {i : Fin n // i ≠ b}, ((Mq G H a b i j : ℤ) : R) * f j =
      ∑ j, ((dM G H i j : ℤ) : R) * f j +
        if (i : Fin n) = a then ∑ j, ((dM G H b j : ℤ) : R) * f j else 0 := by
  rw [← rowq_sum hab (i : Fin n) f hf]
  by_cases hi : (i : Fin n) = a
  · rw [ite_eq_left hi, ← rowq_sum hab b f hf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Mq, ite_eq_left hi]
    push_cast
    ring
  · rw [ite_eq_right hi, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Mq, ite_eq_right hi, add_zero]
lemma Mq_off {a b : Fin n} (i j : {i : Fin n // i ≠ b}) (hi : (i : Fin n) ≠ a)
    (hj : (j : Fin n) ≠ a) : Mq G H a b i j = dM G H i j := by
  simp only [Mq, rowq, ite_eq_right hi, ite_eq_right hj, add_zero]
lemma Mq_col {a b : Fin n} (i : {i : Fin n // i ≠ b}) (hi : (i : Fin n) ≠ a) (hab : a ≠ b) :
    Mq G H a b i ⟨a, hab⟩ = dM G H i a + dM G H i b := by
  simp [Mq, rowq, hi]
lemma Mq_symm {a b : Fin n} (i j : {i : Fin n // i ≠ b}) : Mq G H a b i j = Mq G H a b j i := by
  simp only [Mq, rowq]
  rw [dM_symm G H (i : Fin n) j, dM_symm G H (i : Fin n) b, dM_symm G H b (j : Fin n)]
  split_ifs <;> ring
lemma Mq_diag {a b : Fin n} (hP : Pair1 G H a b) (i : {i : Fin n // i ≠ b}) :
    Mq G H a b i i = 0 := by
  have h1 := pair_entry hP
  have h2 : dM G H b a = 0 := by rw [dM_symm, h1]
  by_cases hi : (i : Fin n) = a
  · simp only [Mq, rowq, ite_eq_left hi, hi, dM_self, h1, h2]
    norm_num
  · simp only [Mq, rowq, ite_eq_right hi, dM_self, add_zero]
lemma dM_abs (G H : SimpleGraph (Fin n)) (i j : Fin n) : |dM G H i j| ≤ 1 := by
  rcases dM_cases G H i j with h | h | h <;> rw [h] <;> norm_num
lemma Mq_ent {a b : Fin n} (hab : a ≠ b) (i j : {i : Fin n // i ≠ b}) (hi : i ≠ ⟨a, hab⟩)
    (hj : j ≠ ⟨a, hab⟩) : |Mq G H a b i j| ≤ 1 := by
  rw [Mq_off i j (fun h => hi (Subtype.ext h)) (fun h => hj (Subtype.ext h))]
  exact dM_abs G H i j
lemma Mq_k2 {a b : Fin n} (hP : Pair1 G H a b) (i : {i : Fin n // i ≠ b}) :
    |Mq G H a b i ⟨a, hP.2.1⟩| ≤ 2 := by
  by_cases hi : i = ⟨a, hP.2.1⟩
  · rw [hi, Mq_diag hP]; norm_num
  · rw [Mq_col i (fun h => hi (Subtype.ext h)) hP.2.1]
    have h1 := dM_abs G H i a
    have h2 := dM_abs G H i b
    exact (abs_add_le _ _).trans (by linarith)
lemma Mq_ne {a b : Fin n} (hP : Pair1 G H a b) : ∃ i j, Mq G H a b i j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine F0.fold_zero_false hP (fun i l hia hib hla hlb => ?_) (fun i hia hib => ?_)
  · have h := hcon ⟨i, hib⟩ ⟨l, hlb⟩
    rwa [Mq_off _ _ hia hla] at h
  · have h := hcon ⟨i, hib⟩ ⟨a, hP.2.1⟩
    rwa [Mq_col _ hia hP.2.1] at h
lemma deg_pair {a b : Fin n} (hO : OnePair G a b) : G.degree a = G.degree b := by
  have h1 := hO.2.1 1
  rw [wc_one, wc_one] at h1
  exact_mod_cast h1
lemma Mq_bal {a b : Fin n} (hP : Pair1 G H a b) (i : {i : Fin n // i ≠ b}) (d : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : {i : Fin n // i ≠ b} => G.degree j = d),
      Mq G H a b i j = 0 := by
  have hk := deg_balance hP.1 d
  have h := Mq_sum (G := G) (H := H) (R := ℤ) hP.2.1 i (ind fun j => G.degree j = d)
    (by
      have hd := deg_pair hP.2
      unfold ind
      by_cases h : G.degree b = d <;> simp [h, hd])
  simp only [Int.cast_id] at h
  rw [hk (i : Fin n), hk b] at h
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h.trans (by simp))
  by_cases hj : G.degree (j : Fin n) = d
  · rw [ite_eq_left hj]; simp [ind, hj]
  · rw [ite_eq_right hj]; simp [ind, hj]
lemma Mq_K5 {a b : Fin n} (hP : Pair1 G H a b) (r : {i : Fin n // i ≠ b})
    (hr : r ≠ ⟨a, hP.2.1⟩) :
    ∃ i j : {i : Fin n // i ≠ b}, i ≠ r ∧ j ≠ r ∧ G.degree i ≠ G.degree j := by
  by_contra hcon
  push Not at hcon
  refine almost_regular_K5 hP.1 (r : Fin n) (G.degree a : ℤ) fun x hx => ?_
  rw [wc_one]
  have hra : (⟨a, hP.2.1⟩ : {i : Fin n // i ≠ b}) ≠ r := fun h => hr h.symm
  by_cases hxb : x = b
  · rw [hxb, ← deg_pair hP.2]
  · exact_mod_cast hcon ⟨x, hxb⟩ ⟨a, hP.2.1⟩ (fun h => hx (congrArg Subtype.val h)) hra
lemma Mq_rec {a b : Fin n} (hP : Pair1 G H a b) (i : {i : Fin n // i ≠ b}) :
    ∑ j : {i : Fin n // i ≠ b}, (Mq G H a b i j : Hyperreal) / (xs G i - xs G j) = 0 := by
  have hx := xs_pair hP.2
  by_cases hi : (i : Fin n) = a
  · obtain ⟨F, hF⟩ : ∃ F : Fin n → Hyperreal, ∀ j, F j = if j = a then 0 else
        ((dM G H a j : Hyperreal) + (dM G H b j : Hyperreal)) / (xs G a - xs G j) :=
      ⟨_, fun _ => rfl⟩
    have hm := recip_merged hP
    rw [Finset.erase_right_comm] at hm
    have h1 : ∀ j : {i : Fin n // i ≠ b},
        (Mq G H a b i j : Hyperreal) / (xs G i - xs G j) = F j := by
      intro j
      rw [hF]
      by_cases hja : (j : Fin n) = a
      · rw [ite_eq_left hja, hi, hja, sub_self, div_zero]
      · rw [ite_eq_right hja]
        simp [Mq, rowq, hi, hja]
    have h2 : ∑ j : {i : Fin n // i ≠ b}, F j = ∑ j ∈ Finset.univ.erase b, F j :=
      (Finset.sum_subtype (Finset.univ.erase b) (fun y => by simp) F).symm
    rw [Finset.sum_congr rfl fun j _ => h1 j, h2,
      ← Finset.sum_erase (Finset.univ.erase b) (a := a) (by rw [hF, ite_eq_left rfl])]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) hm
    rw [hF, ite_eq_right (Finset.ne_of_mem_erase hj)]
  · have hib : (i : Fin n) ≠ b := i.2
    have h := Mq_sum (G := G) (H := H) (R := Hyperreal) hP.2.1 i
      (fun j => (xs G i - xs G j)⁻¹) (by simp only [hx])
    rw [ite_eq_right hi, add_zero] at h
    simp only [div_eq_mul_inv]
    rw [h]
    have h2 := recip_off hP (i : Fin n) hi hib
    simp only [div_eq_mul_inv] at h2
    exact h2
lemma Z_st (G : SimpleGraph (Fin n)) (v : Fin n) :
    St ((Xv G v - (G.degree v : Hyperreal)) / Hyperreal.epsilon) (wc G 2 v) := by
  obtain ⟨h0, h1⟩ := Xv_expand G 2 v
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h0 h1
  simp only [pow_zero, mul_one, pow_one, zero_add, wc_one, Int.cast_natCast] at h0 h1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h0 h1
  have hp : 0 < Hyperreal.epsilon := Hyperreal.epsilon_pos
  have hε0 : Hyperreal.epsilon ≠ 0 := hp.ne'
  set r := (Xv G v - (G.degree v : Hyperreal)) / Hyperreal.epsilon - (wc G 2 v : Hyperreal)
    with hr
  have e : Xv G v - ((G.degree v : Hyperreal) + (wc G 2 v : Hyperreal) * Hyperreal.epsilon) =
      Hyperreal.epsilon * r := by
    rw [hr]; field_simp; ring
  rw [e] at h0 h1
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right h0 hp
  have hr1 : r ≤ ((2 * n ^ 3 : ℕ) : Hyperreal) * Hyperreal.epsilon := by
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hp
    push_cast
    rw [Fintype.card_fin]
    ring
  have hrp : 0 < ArchimedeanClass.mk r := by
    refine lt_of_lt_of_le ?_ (ArchimedeanClass.mk_antitoneOn hr0 (hr0.trans hr1) hr1)
    rw [ArchimedeanClass.mk_mul]
    exact Hyperreal.archimedeanClassMk_epsilon_pos.trans_le
      (le_add_of_nonneg_left (ArchimedeanClass.mk_natCast_nonneg _))
  have hY : (Xv G v - (G.degree v : Hyperreal)) / Hyperreal.epsilon =
      r + (wc G 2 v : Hyperreal) := by rw [hr]; ring
  have hc : 0 ≤ ArchimedeanClass.mk ((wc G 2 v : ℤ) : Hyperreal) :=
    ArchimedeanClass.mk_intCast_nonneg _
  rw [hY]
  exact ⟨(le_min hrp.le hc).trans (ArchimedeanClass.min_le_mk_add _ _), by
    rw [ArchimedeanClass.stdPart_add_eq_right hrp, ArchimedeanClass.stdPart_intCast]⟩
lemma wl_rowq {a b : Fin n} (hab : a ≠ b) (x : Fin n) :
    wl (rowq G H a b x) ≤ ∑ j, (dM G H x j).toNat := by
  unfold wl
  have h1 : ∑ j : {i : Fin n // i ≠ b}, (rowq G H a b x j).toNat
      ≤ ∑ j : {i : Fin n // i ≠ b},
        ((dM G H x j).toNat + if (j : Fin n) = a then (dM G H x b).toNat else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    unfold rowq
    split_ifs <;> omega
  have h2 : ∑ j : {i : Fin n // i ≠ b},
      ((dM G H x j).toNat + if (j : Fin n) = a then (dM G H x b).toNat else 0)
      = ∑ j ∈ Finset.univ.erase b,
        ((dM G H x j).toNat + if j = a then (dM G H x b).toNat else 0) :=
    (Finset.sum_subtype (Finset.univ.erase b) (fun y => by simp)
      (fun j => (dM G H x j).toNat + if j = a then (dM G H x b).toNat else 0)).symm
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha] at h1
  have h3 := Finset.add_sum_erase Finset.univ (fun j => (dM G H x j).toNat) (Finset.mem_univ b)
  omega
lemma row_pos (hP : Pair G H) (x : Fin n) :
    ∑ j, (dM G H x j).toNat ≤ G.degree x ∧ G.degree x + ∑ j, (dM G H x j).toNat ≤ n - 1 := by
  have hc : ∀ j, (dM G H x j).toNat ≤ (if G.Adj x j then 1 else 0) ∧
      (if G.Adj x j then 1 else 0) + (-dM G H x j).toNat ≤ 1 := by
    intro j
    unfold dM aE
    split_ifs <;> omega
  have hdeg : ∑ j, (if G.Adj x j then 1 else 0) = G.degree x := by
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hrow : ∑ j, dM G H x j = 0 := by
    have h := dM_row hP x
    exact_mod_cast h
  have hbal : ∑ j, (dM G H x j).toNat = ∑ j, (-dM G H x j).toNat := by
    have h1 : ∑ j, (((dM G H x j).toNat : ℤ) - ((-dM G H x j).toNat : ℤ)) = 0 := by
      rw [← hrow]
      exact Finset.sum_congr rfl fun j _ => by omega
    rw [Finset.sum_sub_distrib] at h1
    have h2 : ((∑ j, (dM G H x j).toNat : ℕ) : ℤ) = ((∑ j, (-dM G H x j).toNat : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h2
  refine ⟨hdeg ▸ Finset.sum_le_sum fun j _ => (hc j).1, ?_⟩
  rw [hbal, ← hdeg, ← Finset.sum_add_distrib]
  have hx : (if G.Adj x x then 1 else 0) + (-dM G H x x).toNat = 0 := by
    rw [dM_self]; simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx, zero_add]
  have hle := Finset.sum_le_card_nsmul (Finset.univ.erase x)
    (fun j => (if G.Adj x j then 1 else 0) + (-dM G H x j).toNat) 1 (fun j _ => (hc j).2)
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hle
  exact hle
lemma Mq_lo {a b : Fin n} (hP : Pair1 G H a b) (i : {i : Fin n // i ≠ b})
    (hi : i ≠ ⟨a, hP.2.1⟩) :
    wl (Mq G H a b i) ≤ G.degree i ∧ G.degree i + wl (Mq G H a b i) ≤ n - 1 := by
  have hi' : (i : Fin n) ≠ a := fun h => hi (Subtype.ext h)
  have e : Mq G H a b i = rowq G H a b i := funext fun j => by
    simp only [Mq, ite_eq_right hi', add_zero]
  have h1 := wl_rowq (G := G) (H := H) hP.2.1 (i : Fin n)
  have h2 := row_pos hP.1 (i : Fin n)
  rw [e]
  omega
theorem br1_pair {a b : Fin n} (hP : Pair1 G H a b) (hn : 20 ≤ n)
    (ρ : Hyperreal) (p s q J : ℕ)
    (hq : q = min p (2 * s + 1 + if ρ = 0 then 2 else 0)) (hJ : J = (n - q - 2) / 2)
    (hrow : ∀ i : {i : Fin n // i ≠ b}, (∃ j, Mq G H a b i j ≠ 0) →
      WRow (fun j : {i : Fin n // i ≠ b} => xs G j) (Mq G H a b i) ρ p s ∧ xs G i ≠ ρ)
    (v : {i : Fin n // i ≠ b} → Hyperreal) (hv0 : ∃ i, v i ≠ 0)
    (hvS : ∀ i, (∀ j, Mq G H a b i j = 0) → v i = 0)
    (hvcl : ∀ d : ℕ, ∑ i ∈ Finset.univ.filter
      (fun i : {i : Fin n // i ≠ b} => G.degree i = d), v i = 0)
    (hmomP : ∀ e, e + q + 1 ≤ n → ∑ i : {i : Fin n // i ≠ b}, v i * xs G i ^ e = 0)
    (hmomN : ∀ j, 1 ≤ j → j ≤ J →
      ∑ i : {i : Fin n // i ≠ b}, xs G i * v i * ((xs G i - ρ)⁻¹) ^ j = 0)
    (hclm : ρ = 0 → (∀ i, ∃ j, Mq G H a b i j ≠ 0) →
      (Finset.univ.image fun i : {i : Fin n // i ≠ b} => G.degree i).card = 2 → ∀ (d e : ℕ),
      e + 4 + q + 1 ≤ n → ∑ i ∈ Finset.univ.filter
        (fun i : {i : Fin n // i ≠ b} => G.degree i = d), v i * xs G i ^ e = 0)
    (hker : ∀ g : {i : Fin n // i ≠ b} → ℤ, (∀ i, ∑ j, Mq G H a b i j * g j = 0) →
      ∑ i, (g i : Hyperreal) * v i = 0)
    (hlev : p = 2 * s + 1 → n = 6 * s + 2 → (∀ i, ∃ j, Mq G H a b i j ≠ 0) →
      (∀ i : {i : Fin n // i ≠ b}, G.degree i = 3 * s ∨ G.degree i = 3 * s + 1) →
      ∀ d : ℕ, ∃ A : Finset ℤ, (∀ j : {i : Fin n // i ≠ b}, G.degree j = d →
      wc G 2 j ∈ A) ∧ A.card ≤ if G.degree a = d then 3 else 2) : False :=
  br1_end G hP.2 hn (Mq G H a b) Mq_symm (Mq_diag hP) (Mq_ent hP.2.1) (Mq_k2 hP) (Mq_ne hP)
    (Mq_bal hP) (fun i hi => (Mq_lo hP i hi).1) (fun i hi => (Mq_lo hP i hi).2) (Mq_K5 hP) ρ p s q J hq hJ hrow (Mq_rec hP) v hv0 hvS hvcl hmomP hmomN
    hclm hker (fun i => (Xv G i - (G.degree i : Hyperreal)) / Hyperreal.epsilon)
    (fun i => by
      have := Hyperreal.epsilon_ne_zero
      field_simp
      ring)
    (fun i => Z_st G i) hlev
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ}
def PoleQ (G H : SimpleGraph (Fin n)) (a b : Fin n) (ρ : Hyperreal) (p s q J : ℕ)
    (v : {i : Fin n // i ≠ b} → Hyperreal) : Prop :=
  q = min p (2 * s + 1 + if ρ = 0 then 2 else 0) ∧ J = (n - q - 2) / 2 ∧
  (∀ i : {i : Fin n // i ≠ b}, (∃ j, Mq G H a b i j ≠ 0) →
    WRow (fun j : {i : Fin n // i ≠ b} => xs G j) (Mq G H a b i) ρ p s ∧ xs G i ≠ ρ) ∧
  (∃ i, v i ≠ 0) ∧ (∀ i, (∀ j, Mq G H a b i j = 0) → v i = 0) ∧
  (∀ d : ℕ, ∑ i ∈ Finset.univ.filter
    (fun i : {i : Fin n // i ≠ b} => G.degree i = d), v i = 0) ∧
  (∀ e, e + q + 1 ≤ n → ∑ i : {i : Fin n // i ≠ b}, v i * xs G i ^ e = 0) ∧
  (∀ j, 1 ≤ j → j ≤ J →
    ∑ i : {i : Fin n // i ≠ b}, xs G i * v i * ((xs G i - ρ)⁻¹) ^ j = 0) ∧
  (ρ = 0 → (∀ i, ∃ j, Mq G H a b i j ≠ 0) →
    (Finset.univ.image fun i : {i : Fin n // i ≠ b} => G.degree i).card = 2 → ∀ (d e : ℕ),
    e + 4 + q + 1 ≤ n → ∑ i ∈ Finset.univ.filter
      (fun i : {i : Fin n // i ≠ b} => G.degree i = d), v i * xs G i ^ e = 0) ∧
  (∀ g : {i : Fin n // i ≠ b} → ℤ, (∀ i, ∑ j, Mq G H a b i j * g j = 0) →
    ∑ i, (g i : Hyperreal) * v i = 0)
def LevQ (G H : SimpleGraph (Fin n)) (a b : Fin n) (p s : ℕ) : Prop :=
  p = 2 * s + 1 → n = 6 * s + 2 → (∀ i, ∃ j, Mq G H a b i j ≠ 0) →
    (∀ i : {i : Fin n // i ≠ b}, G.degree i = 3 * s ∨ G.degree i = 3 * s + 1) →
    ∀ d : ℕ, ∃ A : Finset ℤ, (∀ j : {i : Fin n // i ≠ b}, G.degree j = d →
      wc G 2 j ∈ A) ∧ A.card ≤ if G.degree a = d then 3 else 2
def PoleForm1 (G H : SimpleGraph (Fin n)) (a b : Fin n) (ρ f0 f1 f2 c : Hyperreal) : Prop :=
  c ≠ 0 ∧
  (∀ i, i ≠ a → i ≠ b →
    ((∃ l, l ≠ a ∧ l ≠ b ∧ dM G H i l ≠ 0) ∨ dM G H i a + dM G H i b ≠ 0) →
    xs G i ≠ ρ ∧ Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + c / (xs G i - ρ)) ∧
  ((∀ v, (v = a ∨ v = b) → (∃ j, dM G H v j ≠ 0) →
      xs G v ≠ ρ ∧ Yv G v = f0 + f1 * xs G v + f2 * xs G v ^ 2 + c / (xs G v - ρ)) ∨
    ((xs G a - ρ) * (Yv G a - Yv G b) = 0 ∧ ∀ j, dM G H a j + dM G H b j = 0))
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma ind_pos {P : Fin n → Prop} {j : Fin n} (h : P j) : ind P j = 1 := by simp [ind, h]
lemma ind_neg {P : Fin n → Prop} {j : Fin n} (h : ¬ P j) : ind P j = 0 := by simp [ind, h]
lemma row_bal (hP : Pair G H) (x : Fin n) :
    ∑ j, ((dM G H x j).toNat : ℤ) = ∑ j, ((-dM G H x j).toNat : ℤ) := by
  have hrow : ∑ j, dM G H x j = 0 := by
    have h := dM_row hP x
    exact_mod_cast h
  have h1 : ∑ j, (((dM G H x j).toNat : ℤ) - ((-dM G H x j).toNat : ℤ)) = 0 := by
    rw [← hrow]
    exact Finset.sum_congr rfl fun j _ => by omega
  rw [Finset.sum_sub_distrib] at h1
  linarith
lemma spread_row (hP : Pair G H) (x : Fin n) (P : Fin n → Prop)
    (hk : ∑ j, dM G H x j * ind P j = 0) :
    2 * ∑ j, aE ℤ G x j * ind P j - ∑ j, ind P j + ind P x ≤
        (G.degree x : ℤ) - ∑ j, ((dM G H x j).toNat : ℤ) ∧
      -((n : ℤ) - 1 - G.degree x - ∑ j, ((dM G H x j).toNat : ℤ)) ≤
        2 * ∑ j, aE ℤ G x j * ind P j - ∑ j, ind P j + ind P x := by
  have hbal := row_bal hP x
  have hdeg := deg_sum_E G x
  have h01 : ∀ j, ind P j = 0 ∨ ind P j = 1 := fun j => by
    by_cases h : P j
    · exact Or.inr (ind_pos h)
    · exact Or.inl (ind_neg h)
  have hup : ∀ j, (aE ℤ G x j + aE ℤ H x j - 1) * ind P j ≤
      aE ℤ G x j - ((dM G H x j).toNat : ℤ) - (if j = x then ind P x else 0) := by
    intro j
    by_cases hj : j = x
    · rw [hj]
      simp [aE, dM_self]
    · rw [ite_eq_right hj]
      unfold dM aE
      rcases h01 j with h | h <;> rw [h] <;> split_ifs <;> omega
  have hlo : ∀ j, (if j = x then 1 else 0) + aE ℤ G x j + ((-dM G H x j).toNat : ℤ) - 1 -
      (if j = x then ind P x else 0) ≤ (aE ℤ G x j + aE ℤ H x j - 1) * ind P j := by
    intro j
    by_cases hj : j = x
    · rw [hj]
      simp [aE, dM_self]
    · rw [ite_eq_right hj, ite_eq_right hj]
      unfold dM aE
      rcases h01 j with h | h <;> rw [h] <;> split_ifs <;> omega
  have hS1 : ∑ j, (aE ℤ G x j + aE ℤ H x j - 1) * ind P j =
      2 * ∑ j, aE ℤ G x j * ind P j - ∑ j, ind P j := by
    have h : ∀ j, (aE ℤ G x j + aE ℤ H x j - 1) * ind P j =
        2 * (aE ℤ G x j * ind P j) - ind P j - dM G H x j * ind P j := fun j => by
      unfold dM; ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hk, sub_zero]
  have hU := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hup j
  have hL := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlo j
  rw [hS1] at hU hL
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at hU hL
  constructor <;> linarith
theorem lev_q {a b : Fin n} (hP : Pair1 G H a b) (ρ : Hyperreal) (p s : ℕ)
    (hrow : ∀ i : {i : Fin n // i ≠ b}, (∃ j, Mq G H a b i j ≠ 0) →
      WRow (fun j : {i : Fin n // i ≠ b} => xs G j) (Mq G H a b i) ρ p s ∧ xs G i ≠ ρ) :
    LevQ G H a b p s := by
  intro hp hn hall hdeg d
  have hdab := deg_pair hP.2
  have hdegall : ∀ x : Fin n, G.degree x = 3 * s ∨ G.degree x = 3 * s + 1 := fun x => by
    by_cases hx : x = b
    · rw [hx, ← hdab]; exact hdeg ⟨a, hP.2.1⟩
    · exact hdeg ⟨x, hx⟩
  obtain ⟨m1, hm1⟩ : ∃ m1 : ℤ, m1 = ∑ j, ind (fun j => G.degree j = 3 * s) j := ⟨_, rfl⟩
  have hwc : ∀ x : Fin n, wc G 2 x = (3 * s + 1) * (G.degree x : ℤ) -
      ∑ j, aE ℤ G x j * ind (fun j => G.degree j = 3 * s) j := by
    intro x
    rw [wc_two_sum, deg_sum_E G x, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : (G.degree j : ℤ) = 3 * s + 1 - ind (fun j => G.degree j = 3 * s) j := by
      rcases hdegall j with h | h
      · rw [ind_pos (P := fun j => G.degree j = 3 * s) h, h]; push_cast; ring
      · rw [ind_neg (P := fun j => G.degree j = 3 * s) (show ¬ G.degree j = 3 * s by omega), h]
        push_cast; ring
    rw [h3]; ring
  have hcnt : ∀ x : Fin n, x ≠ a → x ≠ b →
      -((3 * s : ℤ) + 2 - G.degree x) ≤
        2 * ∑ j, aE ℤ G x j * ind (fun j => G.degree j = 3 * s) j - m1 +
          ind (fun j => G.degree j = 3 * s) x ∧
      2 * ∑ j, aE ℤ G x j * ind (fun j => G.degree j = 3 * s) j - m1 +
          ind (fun j => G.degree j = 3 * s) x ≤ (G.degree x : ℤ) - 3 * s + 1 := by
    intro x hxa hxb
    obtain ⟨h1, h2⟩ := spread_row hP.1 x _ (deg_balance hP.1 (3 * s) x)
    obtain ⟨hW, -⟩ := hrow ⟨x, hxb⟩ (hall ⟨x, hxb⟩)
    have hrb := (row_bound_wt _ _ ρ p s hW).2.1
    have e : Mq G H a b ⟨x, hxb⟩ = rowq G H a b x := funext fun j => by
      show rowq G H a b x j + (if x = a then rowq G H a b b j else 0) = rowq G H a b x j
      rw [ite_eq_right hxa, add_zero]
    rw [e] at hrb
    have hl := wl_rowq (G := G) (H := H) hP.2.1 x
    have hlZ : (3 * s : ℤ) - 1 ≤ ∑ j, ((dM G H x j).toNat : ℤ) := by
      have h3 : 3 * s ≤ (∑ j, (dM G H x j).toNat) + 1 := by omega
      have h4 : ((3 * s : ℕ) : ℤ) ≤ ((∑ j, (dM G H x j).toNat : ℕ) : ℤ) + 1 := by
        exact_mod_cast h3
      push_cast at h4
      linarith
    rw [← hm1] at h1 h2
    have hnZ : (n : ℤ) = 6 * s + 2 := by exact_mod_cast hn
    constructor <;> linarith
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = if d = 3 * s then (m1 - 2) / 2 else m1 / 2 := ⟨_, rfl⟩
  have hmem : ∀ j : {i : Fin n // i ≠ b}, G.degree j = d → (j : Fin n) ≠ a →
      wc G 2 j = (3 * s + 1) * (d : ℤ) - t ∨ wc G 2 j = (3 * s + 1) * (d : ℤ) - t - 1 := by
    intro j hj hja
    obtain ⟨h1, h2⟩ := hcnt j hja j.2
    rw [hwc, hj]
    have key : ∑ x, aE ℤ G j x * ind (fun j => G.degree j = 3 * s) x = t ∨
        ∑ x, aE ℤ G j x * ind (fun j => G.degree j = 3 * s) x = t + 1 := by
      rcases hdegall (j : Fin n) with h | h
      · have hi := ind_pos (P := fun j => G.degree j = 3 * s) h
        have hd3 : d = 3 * s := by omega
        rw [hi, h] at h1 h2
        rw [ite_eq_left hd3] at ht
        push_cast at h1 h2
        omega
      · have hi := ind_neg (P := fun j => G.degree j = 3 * s)
          (show ¬ G.degree (j : Fin n) = 3 * s by omega)
        have hd3 : ¬ d = 3 * s := by omega
        rw [hi, h] at h1 h2
        rw [ite_eq_right hd3] at ht
        push_cast at h1 h2
        omega
    rcases key with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (by ring)
  by_cases had : G.degree a = d
  · refine ⟨insert (wc G 2 a) {(3 * s + 1) * (d : ℤ) - t, (3 * s + 1) * (d : ℤ) - t - 1},
      fun j hj => ?_, ?_⟩
    · by_cases hja : (j : Fin n) = a
      · rw [hja]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        rcases hmem j hj hja with h | h <;> rw [h] <;> simp
    · rw [ite_eq_left had]
      have h2 := Finset.card_le_two (a := (3 * s + 1) * (d : ℤ) - t)
        (b := (3 * s + 1) * (d : ℤ) - t - 1)
      exact (Finset.card_insert_le _ _).trans (by omega)
  · refine ⟨{(3 * s + 1) * (d : ℤ) - t, (3 * s + 1) * (d : ℤ) - t - 1}, fun j hj => ?_, ?_⟩
    · have hja : (j : Fin n) ≠ a := fun h => had (by rw [← h]; exact hj)
      rcases hmem j hj hja with h | h <;> rw [h] <;> simp
    · rw [ite_eq_right had]
      exact Finset.card_le_two
def WSys (G : SimpleGraph (Fin n)) (a b : Fin n) (Mm : Fin n → Fin n → ℤ)
    (CP : ℕ → (Fin n → Hyperreal) → Prop) : Prop :=
  (∀ i j, Mm i j = Mm j i) ∧ (∀ i, Mm i i = 0) ∧
  (∀ i j, Mm i j = 0 ∨ Mm i j = 1 ∨ Mm i j = -1) ∧ Mm a b = 0 ∧
  (∀ i, ∑ j, (Mm i j : Hyperreal) * xs G j ^ 0 = 0) ∧
  (∀ i, ∑ j, (Mm i j : Hyperreal) * xs G j ^ 1 = 0) ∧
  CP 0 (fun _ => 1) ∧
  (∀ d W, CP d W → CP (d + 1) (fun i => xs G i * W i)) ∧
  (∀ d e U W, CP d U → CP e W → CP (d + e) (fun i => U i * W i)) ∧
  (∀ d U W (c : Hyperreal), CP d U → CP d W → CP d (fun i => U i + c * W i)) ∧
  (∀ d e U, d ≤ e → CP d U → CP e U) ∧
  (∀ dU dV U V, CP dU U → CP dV V → dU + dV + 2 < n →
    ∑ i, ∑ j, xs G i * U i * (Mm i j : Hyperreal) * (xs G j * V j) = 0) ∧
  (∀ d U, CP d U → (∀ i, ∑ j, (Mm i j : Hyperreal) * (xs G j * U j) = 0) →
    CP (d + 1) (fun i => ∑ j, aE Hyperreal G i j * (xs G j * U j)))
variable {a b : Fin n}
lemma WSys.ab (h : WSys G a b (dM G H) (CProf G H)) : dM G H a b = 0 := by
  obtain ⟨_, _, _, hab, _⟩ := h
  exact hab
lemma WSys.m0 (h : WSys G a b (dM G H) (CProf G H)) : mxp G H 0 = 0 := by
  obtain ⟨_, _, _, _, hm0, _⟩ := h
  exact funext fun i => hm0 i
lemma WSys.mulx (h : WSys G a b (dM G H) (CProf G H)) {d : ℕ} {W : Fin n → Hyperreal}
    (hW : CProf G H d W) : CProf G H (d + 1) (fun i => xs G i * W i) := by
  obtain ⟨_, _, _, _, _, _, _, hmulx, _⟩ := h
  exact hmulx d W hW
lemma WSys.pairing (h : WSys G a b (dM G H) (CProf G H)) {dU dV : ℕ}
    {U V : Fin n → Hyperreal} (hU : CProf G H dU U) (hV : CProf G H dV V)
    (hd : dU + dV + 2 < n) :
    ∑ i, ∑ j, xs G i * U i * (dM G H i j : Hyperreal) * (xs G j * V j) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpair, _⟩ := h
  exact hpair dU dV U V hU hV hd
lemma WSys.adj (h : WSys G a b (dM G H) (CProf G H)) {d : ℕ} {U : Fin n → Hyperreal}
    (hU : CProf G H d U) (h0 : ∀ i, ∑ j, (dM G H i j : Hyperreal) * (xs G j * U j) = 0) :
    CProf G H (d + 1) (fun i => ∑ j, aE Hyperreal G i j * (xs G j * U j)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hadj⟩ := h
  exact hadj d U hU h0
lemma wcp_pow (hS : WSys G a b (dM G H) (CProf G H)) (e : ℕ) :
    CProf G H e (fun i => xs G i ^ e) := by
  induction e with
  | zero => simpa using cprof_one G H
  | succ e ih => simpa only [pow_succ'] using hS.mulx ih
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma cprof_T {a b : Fin n} (hS : WSys G a b (dM G H) (CProf G H))
    (hYc : CProf G H 2 (Yv G)) (f0 f1 f2 : Hyperreal) :
    CProf G H 2 (fun i => Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2) := by
  have h1 : CProf G H 2 (fun _ => 1) := cprof_mono (cprof_one G H) (by omega)
  have hx : CProf G H 1 (fun i => xs G i * 1) := hS.mulx (cprof_one G H)
  have hx2 : CProf G H 2 (fun i => xs G i * (xs G i * 1)) := hS.mulx hx
  have hx1 : CProf G H 2 (fun i => xs G i * 1) := cprof_mono hx (by omega)
  have hZ := cprof_lin (cprof_lin (cprof_lin hYc h1 (-f0)) hx1 (-f1)) hx2 (-f2)
  have he : (fun i => Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2) =
      fun i => Yv G i + -f0 * 1 + -f1 * (xs G i * 1) + -f2 * (xs G i * (xs G i * 1)) := by
    funext i; ring
  rw [he]; exact hZ
theorem opp_rows_zero {a b : Fin n} (hO : OnePair G a b)
    (hS : WSys G a b (dM G H) (CProf G H)) (hn : 11 ≤ n) (hYc : CProf G H 2 (Yv G))
    (ρ f0 f1 f2 c : Hyperreal) (hc : c ≠ 0)
    (hpole : ∀ i, i ≠ a → i ≠ b →
      ((∃ l, l ≠ a ∧ l ≠ b ∧ dM G H i l ≠ 0) ∨ dM G H i a + dM G H i b ≠ 0) →
      xs G i ≠ ρ ∧ Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + c / (xs G i - ρ))
    (hopp : ∀ j, dM G H a j + dM G H b j = 0) (hxa : xs G a = ρ) (hY : Yv G a ≠ Yv G b) :
    ∀ j, dM G H a j = 0 := by
  have hab := hO.1
  have hxb : xs G b = ρ := by rw [← xs_pair hO]; exact hxa
  have hTc := cprof_T hS hYc f0 f1 f2
  have hxT := hS.mulx hTc
  have hP3 : CProf G H 3
      (fun i => c - (xs G i - ρ) * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2)) := by
    have h1 : CProf G H 3 (fun _ => 1) := cprof_mono (cprof_one G H) (by omega)
    have h0 := cprof_lin (cprof_lin (cprof_lin h1 h1 (c - 1)) hxT (-1))
      (cprof_mono hTc (show 2 ≤ 3 by omega)) ρ
    have he : (fun i => c - (xs G i - ρ) * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2)) =
        fun i => 1 + (c - 1) * 1 +
          -1 * (xs G i * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2)) +
          ρ * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2) := by
      funext i; ring
    rw [he]; exact h0
  have hV := cprof_mul hP3 hYc
  set V : Fin n → Hyperreal := fun i =>
    (c - (xs G i - ρ) * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2)) * Yv G i with hVd
  have hVa : V a = c * Yv G a := by simp [hVd, hxa]
  have hVb : V b = c * Yv G b := by simp [hVd, hxb]
  have hV0 : ∀ i, i ≠ a → i ≠ b →
      ((∃ l, l ≠ a ∧ l ≠ b ∧ dM G H i l ≠ 0) ∨ dM G H i a + dM G H i b ≠ 0) → V i = 0 := by
    intro i hia hib hch
    obtain ⟨h3, h4⟩ := hpole i hia hib hch
    have h5 : xs G i - ρ ≠ 0 := sub_ne_zero.mpr h3
    have h6 : c - (xs G i - ρ) * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2) = 0 := by
      rw [h4]
      field_simp
      ring
    simp only [hVd, h6, zero_mul]
  have hmb : ∀ e, mxp G H e b = - mxp G H e a := by
    intro e
    simp only [mxp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h' : dM G H b j = - dM G H a j := by have := hopp j; linarith
    rw [h']; push_cast; ring
  have hρ : ρ ≠ 0 := by rw [← hxa]; exact (xs_pos G a).ne'
  have hmom : ∀ e, e + 7 ≤ n → mxp G H e a = 0 := by
    intro e he
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0]; exact congrFun hS.m0 a
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have h : ∑ i, ∑ j, (xs G i * xs G i ^ e') * (dM G H i j : Hyperreal) * (xs G j * V j) = 0 :=
      hS.pairing (wcp_pow hS e') hV (by omega)
    rw [comm_BP (fun i => xs G i * xs G i ^ e') (fun j => xs G j * V j)] at h
    have h3 : ∀ j, ∑ i, (dM G H j i : Hyperreal) * (xs G i * xs G i ^ e') =
        mxp G H (e' + 1) j := by
      intro j; simp only [mxp, pow_succ']
    simp only [h3] at h
    rw [Fintype.sum_eq_add a b hab] at h
    · rw [hVa, hVb, hmb, hxa, hxb] at h
      have h4 : ρ * c * (Yv G a - Yv G b) * mxp G H (e' + 1) a = 0 := by linear_combination h
      exact (mul_eq_zero.mp h4).resolve_left
        (mul_ne_zero (mul_ne_zero hρ hc) (sub_ne_zero.mpr hY))
    · intro j hj
      by_cases hch : (∃ l, l ≠ a ∧ l ≠ b ∧ dM G H j l ≠ 0) ∨ dM G H j a + dM G H j b ≠ 0
      · rw [hV0 j hj.1 hj.2 hch]; ring
      · have h5 : ∀ l, l ≠ a → l ≠ b → dM G H j l = 0 := fun l hla hlb => by
          by_contra hne
          exact hch (Or.inl ⟨l, hla, hlb, hne⟩)
        have h6 : dM G H j a + dM G H j b = 0 := by
          by_contra hne
          exact hch (Or.inr hne)
        rw [mxp_fold_zero hO j h5 h6]; ring
  have hw := sign_row_zero hO (dM G H a) (dM_self G H a) hS.ab
    (fun j => dM_abs G H a j) (n - 7) (by omega) (fun e he => hmom e (by omega))
  intro j
  exact congrFun hw j
lemma row_moment_ne {ι : Type} [Fintype ι] (u : ι → Hyperreal) (hu : Function.Injective u)
    (w : ι → ℤ) (hw : ∃ j, w j ≠ 0) : ∃ e, ∑ j, (w j : Hyperreal) * u j ^ e ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hw' : w ≠ 0 := fun h => by
    obtain ⟨j, hj⟩ := hw
    exact hj (congrFun h j)
  have h := weight_test u hu w hw' (∑ i, |w i|).toNat (fun j _ => hcon j)
  have h0 : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Int.toNat_of_nonneg h0] at h
  linarith
lemma img_orth {ι : Type} [Fintype ι] (M : ι → ι → ℤ) (f c : ι → Hyperreal)
    (hc : ∀ j, ∑ i, c i * (M i j : Hyperreal) = 0) :
    ∑ i, c i * ∑ j, (M i j : Hyperreal) * f j = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc ∑ i, c i * ((M i j : Hyperreal) * f j) = f j * ∑ i, c i * (M i j : Hyperreal) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hc j, mul_zero]
theorem poleQ_abs {a b : Fin n} (hO : OnePair G a b) (hm0' : mxp G H 0 = 0)
    (hne : ∃ i j, Mq G H a b i j ≠ 0)
    (hbal : ∀ (i : {i : Fin n // i ≠ b}) (d : ℕ),
      ∑ j ∈ Finset.univ.filter (fun j : {i : Fin n // i ≠ b} => G.degree j = d),
        Mq G H a b i j = 0)
    (ρ : Hyperreal) (Ub : {i : Fin n // i ≠ b} → Hyperreal)
    (hUb : ∀ j : {i : Fin n // i ≠ b}, (∃ l, Mq G H a b j l ≠ 0) →
      xs G j ≠ ρ ∧ Ub j = (xs G j - ρ)⁻¹)
    (hPI : ∀ e m e' m' : ℕ, e + 2 * m + (e' + 2 * m') + 2 < n →
      ∑ i : {i : Fin n // i ≠ b}, ∑ j : {i : Fin n // i ≠ b},
        (xs G i ^ (e + 1) * Ub i ^ m) * (Mq G H a b i j : Hyperreal) *
          (xs G j ^ (e' + 1) * Ub j ^ m') = 0)
    (hPIc : ρ = 0 → (∀ i, ∃ j, Mq G H a b i j ≠ 0) →
      (Finset.univ.image fun i : {i : Fin n // i ≠ b} => G.degree i).card = 2 →
      ∀ (d e e' m' : ℕ), e + 4 + (e' + 2 * m') + 2 < n →
        ∑ i ∈ Finset.univ.filter (fun i : {i : Fin n // i ≠ b} => G.degree i = d),
          xs G i ^ (e + 1) * ∑ j, (Mq G H a b i j : Hyperreal) *
            (xs G j ^ (e' + 1) * Ub j ^ m') = 0) :
    ∃ (p s q J : ℕ) (v : {i : Fin n // i ≠ b} → Hyperreal), PoleQ G H a b ρ p s q J v := by
  have hab := hO.1
  set u : {i : Fin n // i ≠ b} → Hyperreal := fun j => xs G j with hu
  have huinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    exact xs_ne hO (fun h => hne (Subtype.ext h)) (fun h => j.2 h.2) (fun h => i.2 h.1) hij
  set z : {i : Fin n // i ≠ b} → Hyperreal := fun j => (u j - ρ)⁻¹ with hz
  have hzinj : Function.Injective z := fun i j h =>
    huinj (sub_left_injective (inv_injective h))
  have hm0 : ∀ x, ∑ j, (dM G H x j : Hyperreal) * (1 : Hyperreal) = 0 := fun x => by
    have h := congrFun hm0' x
    simpa [mxp] using h
  have hrow0 : ∀ i, ∑ j, (Mq G H a b i j : Hyperreal) = 0 := fun i => by
    have h := Mq_sum (G := G) (H := H) hab i (fun _ => (1 : Hyperreal)) rfl
    rw [hm0, hm0] at h
    simpa using h
  have hcol0 : ∀ j, ∑ i, (Mq G H a b i j : Hyperreal) = 0 := fun j => by
    rw [← hrow0 j]
    exact Finset.sum_congr rfl fun i _ => by rw [Mq_symm]
  obtain ⟨i0, j0, h0⟩ := hne
  set mP : ℕ → {i : Fin n // i ≠ b} → Hyperreal := fun e i =>
    ∑ j, (Mq G H a b i j : Hyperreal) * u j ^ e with hmP
  set mR : ℕ → {i : Fin n // i ≠ b} → Hyperreal := fun t i =>
    ∑ j, (Mq G H a b i j : Hyperreal) * z j ^ t with hmR
  have hmP0 : ∀ i, mP 0 i = 0 := fun i => by simpa [hmP] using hrow0 i
  have hmR0 : ∀ i, mR 0 i = 0 := fun i => by simpa [hmR] using hrow0 i
  have hpne : {e | ∃ i, mP e i ≠ 0}.Nonempty := by
    obtain ⟨e, he⟩ := row_moment_ne u huinj (Mq G H a b i0) ⟨j0, h0⟩
    exact ⟨e, i0, he⟩
  set p := sInf {e | ∃ i, mP e i ≠ 0} with hp
  have hpm : ∃ i, mP p i ≠ 0 := Nat.sInf_mem hpne
  have hplt : ∀ e, e < p → ∀ i, mP e i = 0 := fun e he i => by
    by_contra h
    exact Nat.notMem_of_lt_sInf he ⟨i, h⟩
  have hp1 : 1 ≤ p := by
    by_contra h
    obtain ⟨i, hi⟩ := hpm
    rw [show p = 0 by omega] at hi
    exact hi (hmP0 i)
  have hsne : {t | 1 ≤ t ∧ ∃ i, mR t i ≠ 0}.Nonempty := by
    obtain ⟨e, he⟩ := row_moment_ne z hzinj (Mq G H a b i0) ⟨j0, h0⟩
    refine ⟨e, ?_, i0, he⟩
    by_contra h
    rw [show e = 0 by omega] at he
    exact he (hmR0 i0)
  set s := sInf {t | 1 ≤ t ∧ ∃ i, mR t i ≠ 0} with hs
  have hsm : 1 ≤ s ∧ ∃ i, mR s i ≠ 0 := Nat.sInf_mem hsne
  have hslt : ∀ t, 1 ≤ t → t < s → ∀ i, mR t i = 0 := fun t h1 h2 i => by
    by_contra h
    exact Nat.notMem_of_lt_sInf h2 ⟨h1, i, h⟩
  have hs1 := hsm.1
  have hcolU : ∀ i j : {i : Fin n // i ≠ b}, Mq G H a b i j ≠ 0 →
      u j - ρ ≠ 0 ∧ Ub j = z j := fun i j hij => by
    obtain ⟨h1, h2⟩ := hUb j ⟨i, by rwa [Mq_symm]⟩
    exact ⟨sub_ne_zero.mpr h1, h2⟩
  set q := min p (2 * s + 1 + if ρ = 0 then 2 else 0) with hq
  have hW : ∃ (eW mW : ℕ) (lam : Hyperreal) (f : {i : Fin n // i ≠ b} → Hyperreal),
      lam ≠ 0 ∧ eW + 2 * mW + 1 = q ∧
      (∃ i, ∑ j, (Mq G H a b i j : Hyperreal) * f j ≠ 0) ∧
      ∀ i, ∑ j, (Mq G H a b i j : Hyperreal) * (u j ^ (eW + 1) * Ub j ^ mW) =
        lam * ∑ j, (Mq G H a b i j : Hyperreal) * f j := by
    by_cases hpq : p ≤ 2 * s + 1 + if ρ = 0 then 2 else 0
    · refine ⟨p - 1, 0, 1, fun j => u j ^ p, one_ne_zero, ?_, hpm, fun i => ?_⟩
      · rw [hq, min_eq_left hpq]; omega
      · rw [one_mul, Nat.sub_add_cancel hp1]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_zero, mul_one]
    · have hqs : q = 2 * s + 1 + if ρ = 0 then 2 else 0 := by
        rw [hq]; exact min_eq_right (by omega)
      by_cases hρ : ρ = 0
      · refine ⟨0, s + 1, 1, fun j => z j ^ s, one_ne_zero, ?_, hsm.2, fun i => ?_⟩
        · rw [hqs, if_pos hρ]; omega
        · rw [one_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : Mq G H a b i j = 0
          · rw [hij]; simp
          · obtain ⟨h1, h2⟩ := hcolU i j hij
            rw [h2]
            have h3 : u j * z j = 1 := by
              rw [hz]
              simp only [hρ, sub_zero]
              rw [hρ, sub_zero] at h1
              exact mul_inv_cancel₀ h1
            rw [zero_add, pow_one, pow_succ, ← mul_assoc (u j), mul_comm (u j), mul_assoc, h3,
              mul_one]
      · refine ⟨0, s, ρ, fun j => z j ^ s, hρ, ?_, hsm.2, fun i => ?_⟩
        · rw [hqs, if_neg hρ]; omega
        · have hR : mR (s - 1) i = 0 := by
            rcases Nat.lt_or_ge (s - 1) 1 with h | h
            · rw [show s - 1 = 0 by omega]; exact hmR0 i
            · exact hslt (s - 1) h (by omega) i
          have hsum : ∑ j, (Mq G H a b i j : Hyperreal) * (u j ^ (0 + 1) * Ub j ^ s) =
              mR (s - 1) i + ρ * mR s i := by
            simp only [hmR]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : Mq G H a b i j = 0
            · rw [hij]; simp
            · obtain ⟨h1, h2⟩ := hcolU i j hij
              rw [h2]
              have h3 : (u j - ρ) * z j = 1 := mul_inv_cancel₀ h1
              have h4 : z j ^ s = z j ^ (s - 1) * z j := by
                rw [← pow_succ, Nat.sub_add_cancel hs1]
              have h5 : u j * z j = 1 + ρ * z j := by linear_combination h3
              rw [zero_add, pow_one, h4]
              linear_combination (Mq G H a b i j : Hyperreal) * z j ^ (s - 1) * h5
          rw [hsum, hR, zero_add]
  obtain ⟨eW, mW, lam, f, hlam, hcost, hv0, hWv⟩ := hW
  set v : {i : Fin n // i ≠ b} → Hyperreal := fun i =>
    ∑ j, (Mq G H a b i j : Hyperreal) * f j with hv
  have hvS : ∀ i, (∀ j, Mq G H a b i j = 0) → v i = 0 := fun i hi => by
    simp only [hv]
    exact Finset.sum_eq_zero fun j _ => by rw [hi j]; simp
  have horth : ∀ c : {i : Fin n // i ≠ b} → Hyperreal,
      (∀ j, ∑ i, c i * (Mq G H a b i j : Hyperreal) = 0) → ∑ i, c i * v i = 0 :=
    fun c hc => img_orth (Mq G H a b) f c hc
  have hvcl : ∀ d : ℕ, ∑ i ∈ Finset.univ.filter
      (fun i : {i : Fin n // i ≠ b} => G.degree i = d), v i = 0 := by
    intro d
    have h := horth (fun i => if G.degree (i : Fin n) = d then 1 else 0) (fun j => by
      have hb := hbal j d
      have hb' : ∑ i ∈ Finset.univ.filter
          (fun i : {i : Fin n // i ≠ b} => G.degree i = d), (Mq G H a b i j : Hyperreal) = 0 := by
        have : ∑ i ∈ Finset.univ.filter
            (fun i : {i : Fin n // i ≠ b} => G.degree i = d), Mq G H a b i j = 0 := by
          rw [← hb]
          exact Finset.sum_congr rfl fun i _ => Mq_symm i j
        exact_mod_cast this
      rw [Finset.sum_filter] at hb'
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hb'
      split_ifs <;> simp)
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    split_ifs <;> simp
  have hv0' : ∃ i, v i ≠ 0 := hv0
  have hS : ∀ i, (∃ j, Mq G H a b i j ≠ 0) ∨ v i = 0 := fun i => by
    by_cases h : ∃ j, Mq G H a b i j ≠ 0
    · exact Or.inl h
    · push Not at h
      exact Or.inr (hvS i h)
  refine ⟨p, s, q, (n - q - 2) / 2, v, hq, rfl, ?_, hv0', hvS, hvcl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨⟨huinj, hi, fun j hj => sub_ne_zero.mp (hcolU i j hj).1, hp1, hs1,
      fun e he => hplt e he i, fun t h1 h2 => hslt t h1 h2 i⟩, (hUb i hi).1⟩
  · intro e he
    rcases Nat.eq_zero_or_pos e with h | h
    · have h1 := horth (fun _ => 1) (fun j => by simpa using hcol0 j)
      rw [h]
      simpa using h1
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have h1 := hPI e' 0 eW mW (by omega)
      have h2 : ∑ i : {i : Fin n // i ≠ b}, ∑ j : {i : Fin n // i ≠ b},
          (xs G i ^ (e' + 1) * Ub i ^ 0) * (Mq G H a b i j : Hyperreal) *
            (xs G j ^ (eW + 1) * Ub j ^ mW) = lam * ∑ i, v i * u i ^ (e' + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h3 := hWv i
        simp only [hu] at h3
        simp only [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, h3]
        simp only [hu, hv]
        ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hlam
  · intro j hj1 hjJ
    have hb : 2 * j + q + 2 ≤ n := by
      have := Nat.div_mul_le_self (n - q - 2) 2
      omega
    have h1 := hPI 0 j eW mW (by omega)
    have h2 : ∑ i : {i : Fin n // i ≠ b}, ∑ l : {i : Fin n // i ≠ b},
        (xs G i ^ (0 + 1) * Ub i ^ j) * (Mq G H a b i l : Hyperreal) *
          (xs G l ^ (eW + 1) * Ub l ^ mW) =
        lam * ∑ i : {i : Fin n // i ≠ b}, xs G i * v i * ((xs G i - ρ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 := hWv i
      simp only [hu] at h3
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, h3]
      rcases hS i with h4 | h4
      · rw [(hUb i h4).2]
        simp only [hv]
        ring
      · have h5 : ∑ l, (Mq G H a b i l : Hyperreal) * f l = 0 := h4
        rw [h4, h5]
        ring
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left hlam
  · intro hρ hall hdeg d e he
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h]
      simpa using hvcl d
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have h1 := hPIc hρ hall hdeg d e' eW mW (by omega)
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : {i : Fin n // i ≠ b} => G.degree i = d),
          xs G i ^ (e' + 1) * ∑ j, (Mq G H a b i j : Hyperreal) *
            (xs G j ^ (eW + 1) * Ub j ^ mW) =
          lam * ∑ i ∈ Finset.univ.filter (fun i : {i : Fin n // i ≠ b} => G.degree i = d),
            v i * xs G i ^ (e' + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h3 := hWv i
        simp only [hu] at h3
        rw [h3]
        simp only [hv]
        ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hlam
  · intro g hg
    refine horth (fun i => (g i : Hyperreal)) fun j => ?_
    have h := hg j
    have h' : ∑ i, (Mq G H a b j i : Hyperreal) * (g i : Hyperreal) = 0 := by exact_mod_cast h
    rw [← h']
    exact Finset.sum_congr rfl fun i _ => by rw [Mq_symm i j]; ring
noncomputable def kap_E (G H : SimpleGraph (Fin n)) (a b : Fin n) (f : Fin n → Hyperreal) :
    Hyperreal :=
  if ∀ l, dM G H a l = 0 then f b else f a
noncomputable def flat (G H : SimpleGraph (Fin n)) (a b : Fin n) (f : Fin n → Hyperreal) :
    Fin n → Hyperreal :=
  fun j => if j = a ∨ j = b then kap_E G H a b f else f j
def GoodF (G H : SimpleGraph (Fin n)) (a b : Fin n) (f : Fin n → Hyperreal) : Prop :=
  (∀ l, dM G H a l = 0) ∨ (∀ l, dM G H b l = 0) ∨ f a = f b
lemma flat_ab {a b : Fin n} (f : Fin n → Hyperreal) :
    flat G H a b f a = flat G H a b f b := by
  simp [flat]
lemma flat_eq {a b : Fin n} (f : Fin n → Hyperreal) (h : f a = f b) (j : Fin n) :
    flat G H a b f j = f j := by
  unfold flat kap_E
  by_cases hj : j = a ∨ j = b
  · rw [ite_eq_left hj]
    rcases hj with hj | hj
    · split_ifs
      · rw [hj, h]
      · rw [hj]
    · split_ifs
      · rw [hj]
      · rw [hj, h]
  · rw [ite_eq_right hj]
lemma flat_mul {a b : Fin n} (g R : Fin n → Hyperreal) (hg : GoodF G H a b g)
    (hRa : (∀ l, dM G H a l = 0) → R a = 0) (hRb : (∀ l, dM G H b l = 0) → R b = 0)
    (i : Fin n) : flat G H a b g i * R i = g i * R i := by
  unfold flat kap_E
  by_cases hia : i = a
  · rw [ite_eq_left (Or.inl hia)]
    by_cases hra : ∀ l, dM G H a l = 0
    · rw [hia, hRa hra, mul_zero, mul_zero]
    · rw [ite_eq_right hra, hia]
  · by_cases hib : i = b
    · rw [ite_eq_left (Or.inr hib)]
      by_cases hra : ∀ l, dM G H a l = 0
      · rw [ite_eq_left hra, hib]
      · rw [ite_eq_right hra]
        rcases hg with h | h | h
        · exact absurd h hra
        · rw [hib, hRb h, mul_zero, mul_zero]
        · rw [h, hib]
    · rw [ite_eq_right (fun h => h.elim hia hib)]
lemma flat_row {a b : Fin n} (f : Fin n → Hyperreal) (hf : GoodF G H a b f) (x : Fin n) :
    ∑ j, (dM G H x j : Hyperreal) * flat G H a b f j = ∑ j, (dM G H x j : Hyperreal) * f j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := flat_mul f (fun j => (dM G H x j : Hyperreal)) hf
    (fun h => by
      show ((dM G H x a : ℤ) : Hyperreal) = 0
      rw [dM_symm, h x]; simp)
    (fun h => by
      show ((dM G H x b : ℤ) : Hyperreal) = 0
      rw [dM_symm, h x]; simp) j
  rw [mul_comm, h, mul_comm]
lemma sum_Q {b : Fin n} (F : Fin n → Hyperreal) :
    ∑ i : {i : Fin n // i ≠ b}, F i = ∑ i, F i - F b := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  congr 1
  exact (Finset.sum_subtype (Finset.univ.erase b) (fun y => by simp) F).symm
lemma fold_pairing {a b : Fin n} (hab : a ≠ b) (f g : Fin n → Hyperreal)
    (hf : GoodF G H a b f) (hg : GoodF G H a b g) :
    ∑ i : {i : Fin n // i ≠ b}, flat G H a b g i *
        ∑ j : {i : Fin n // i ≠ b}, (Mq G H a b i j : Hyperreal) * flat G H a b f j =
      ∑ i, g i * ∑ j, (dM G H i j : Hyperreal) * f j := by
  set R : Fin n → Hyperreal := fun x => ∑ j, (dM G H x j : Hyperreal) * f j with hR
  have hRa : (∀ l, dM G H a l = 0) → R a = 0 := fun h =>
    Finset.sum_eq_zero fun j _ => by rw [h j]; simp
  have hRb : (∀ l, dM G H b l = 0) → R b = 0 := fun h =>
    Finset.sum_eq_zero fun j _ => by rw [h j]; simp
  have h2 : ∀ i : {i : Fin n // i ≠ b},
      ∑ j : {i : Fin n // i ≠ b}, (Mq G H a b i j : Hyperreal) * flat G H a b f j =
        R i + if (i : Fin n) = a then R b else 0 := fun i => by
    rw [Mq_sum hab i (flat G H a b f) (flat_ab f), flat_row f hf, flat_row f hf]
  set F : Fin n → Hyperreal := fun x =>
    flat G H a b g x * (R x + if x = a then R b else 0) with hF
  have h3 : ∑ i : {i : Fin n // i ≠ b}, flat G H a b g i *
        ∑ j : {i : Fin n // i ≠ b}, (Mq G H a b i j : Hyperreal) * flat G H a b f j =
      ∑ i : {i : Fin n // i ≠ b}, F i :=
    Finset.sum_congr rfl fun i _ => by rw [h2 i]
  rw [h3, sum_Q F]
  have h4 : ∑ x, F x = ∑ x, flat G H a b g x * R x + flat G H a b g a * R b := by
    simp only [hF, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h5 : F b = flat G H a b g a * R b := by
    simp only [hF]
    rw [ite_eq_right (Ne.symm hab), add_zero, flat_ab g]
  rw [h4, h5, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ => flat_mul g R hg hRa hRb i
lemma flat_pow {a b : Fin n} (hO : OnePair G a b) (U : Fin n → Hyperreal) (e m : ℕ)
    (j : Fin n) :
    flat G H a b (fun i => xs G i ^ e * U i ^ m) j = xs G j ^ e * flat G H a b U j ^ m := by
  unfold flat kap_E
  by_cases hj : j = a ∨ j = b
  · have hxa : xs G j = xs G a := by
      rcases hj with h | h
      · rw [h]
      · rw [h, xs_pair hO]
    have hxb : xs G j = xs G b := by rw [hxa, xs_pair hO]
    rw [ite_eq_left hj, ite_eq_left hj]
    by_cases hra : ∀ l, dM G H a l = 0
    · rw [ite_eq_left hra, ite_eq_left hra, hxb]
    · rw [ite_eq_right hra, ite_eq_right hra, hxa]
  · rw [ite_eq_right hj, ite_eq_right hj]
lemma good_pow {a b : Fin n} (hO : OnePair G a b) (U : Fin n → Hyperreal)
    (hg : GoodF G H a b U) (e m : ℕ) : GoodF G H a b (fun i => xs G i ^ e * U i ^ m) := by
  rcases hg with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by show xs G a ^ e * U a ^ m = xs G b ^ e * U b ^ m
                             rw [h, xs_pair hO]))
lemma cprof_Upow {d : ℕ} {U : Fin n → Hyperreal} (h : CProf G H d U) (m : ℕ) :
    CProf G H (d * m) (fun i => U i ^ m) := by
  induction m with
  | zero => simpa using cprof_one G H
  | succ m ih =>
    have h1 := cprof_mul ih h
    have he : (fun i => U i ^ (m + 1)) = fun i => U i ^ m * U i := by
      funext i; rw [pow_succ]
    rw [he, show d * (m + 1) = d * m + d by ring]
    exact h1
theorem pi_fold {a b : Fin n} (hO : OnePair G a b) (hS : WSys G a b (dM G H) (CProf G H))
    (U : Fin n → Hyperreal) (hU : CProf G H 2 U) (hg : GoodF G H a b U) (e m e' m' : ℕ)
    (hc : e + 2 * m + (e' + 2 * m') + 2 < n) :
    ∑ i : {i : Fin n // i ≠ b}, ∑ j : {i : Fin n // i ≠ b},
      (xs G i ^ (e + 1) * flat G H a b U i ^ m) * (Mq G H a b i j : Hyperreal) *
        (xs G j ^ (e' + 1) * flat G H a b U j ^ m') = 0 := by
  have hA := cprof_mul (wcp_pow hS e) (cprof_Upow hU m)
  have hB := cprof_mul (wcp_pow hS e') (cprof_Upow hU m')
  have h := hS.pairing hA hB (by omega)
  have hf := fold_pairing hO.1 (fun i => xs G i ^ (e' + 1) * U i ^ m')
    (fun i => xs G i ^ (e + 1) * U i ^ m) (good_pow hO U hg (e' + 1) m')
    (good_pow hO U hg (e + 1) m)
  have h1 : ∑ i, (fun i => xs G i ^ (e + 1) * U i ^ m) i *
      ∑ j, (dM G H i j : Hyperreal) * (fun i => xs G i ^ (e' + 1) * U i ^ m') j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pow_succ]
    ring
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hf.trans h1)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flat_pow hO U (e + 1) m, flat_pow hO U (e' + 1) m']
  ring
lemma row_sum_aE (K : SimpleGraph (Fin n)) (i : Fin n) :
    ∑ j, aE Hyperreal K i j = (K.degree i : Hyperreal) := by
  simp [aE, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
lemma deg_profile4 {a b : Fin n} (hS : WSys G a b (dM G H) (CProf G H)) (U : Fin n → Hyperreal)
    (hU : CProf G H 2 U) (r : Fin n) (hxU : ∀ j, j ≠ r → xs G j * U j = 1) :
    CProf G H 4 (fun i => (G.degree i : Hyperreal)) := by
  have hZ := cprof_lin (cprof_mono hU (show 2 ≤ 2 + 1 by omega))
    (cprof_lin (hS.mulx hU) (cprof_mono (cprof_one G H) (show 0 ≤ 2 + 1 by omega)) (-1))
    (-(xs G r)⁻¹)
  have key : ∀ j, xs G j * (U j + -(xs G r)⁻¹ * (xs G j * U j + -1 * 1)) = 1 := by
    intro j
    by_cases hj : j = r
    · subst hj
      have := (xs_pos G j).ne'
      field_simp
      ring
    · have h1 : xs G j * (U j + -(xs G r)⁻¹ * (xs G j * U j + -1 * 1)) =
          xs G j * U j + -(xs G r)⁻¹ * xs G j * (xs G j * U j - 1) := by ring
      rw [h1, hxU j hj]; ring
  have h := hS.adj hZ (fun i => by
    have h0 := congrFun hS.m0 i
    simp only [mxp, pow_zero, Pi.zero_apply] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => by rw [key j])
  have he : (fun i => (G.degree i : Hyperreal)) = fun i =>
      ∑ j, aE Hyperreal G i j * (xs G j * (U j + -(xs G r)⁻¹ * (xs G j * U j + -1 * 1))) := by
    funext i
    rw [← row_sum_aE]
    exact Finset.sum_congr rfl fun j _ => by rw [key j, mul_one]
  rw [he]
  exact h
theorem pic_fold {a b : Fin n} (hO : OnePair G a b) (hS : WSys G a b (dM G H) (CProf G H))
    (U : Fin n → Hyperreal) (hU : CProf G H 2 U) (hg : GoodF G H a b U) (r : Fin n)
    (hxU : ∀ j, j ≠ r → xs G j * U j = 1) (d0 d1 : ℕ) (hd : d0 ≠ d1)
    (hdeg : ∀ i : Fin n, G.degree i = d0 ∨ G.degree i = d1) (e e' m' : ℕ)
    (hc : e + 4 + (e' + 2 * m') + 2 < n) :
    ∑ i ∈ Finset.univ.filter (fun i : {i : Fin n // i ≠ b} => G.degree i = d0),
      xs G i ^ (e + 1) * ∑ j, (Mq G H a b i j : Hyperreal) *
        (xs G j ^ (e' + 1) * flat G H a b U j ^ m') = 0 := by
  have hD := deg_profile4 hS U hU r hxU
  have h1 : CProf G H 4 (fun _ => 1) := cprof_mono (cprof_one G H) (by omega)
  have hne : (d0 : Hyperreal) - d1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  set κ : Hyperreal := -(d1 : Hyperreal) * ((d0 : Hyperreal) - d1)⁻¹ with hκ
  have hI := cprof_lin (cprof_lin h1 h1 (κ - 1)) hD ((d0 : Hyperreal) - d1)⁻¹
  set I : Fin n → Hyperreal := fun i =>
    1 + (κ - 1) * 1 + ((d0 : Hyperreal) - d1)⁻¹ * (G.degree i : Hyperreal) with hId
  have hIv : ∀ i, I i = if G.degree i = d0 then 1 else 0 := by
    intro i
    rcases hdeg i with h | h
    · rw [ite_eq_left h]
      simp only [hId, hκ, h]
      field_simp
      ring
    · rw [ite_eq_right (by rw [h]; exact fun h' => hd h'.symm)]
      simp only [hId, hκ, h]
      field_simp
      ring
  have hA := cprof_mul (wcp_pow hS e) hI
  have hB := cprof_mul (wcp_pow hS e') (cprof_Upow hU m')
  have h := hS.pairing hA hB (by omega)
  have hab : I a = I b := by rw [hIv, hIv, deg_pair hO]
  have hga : (fun i => xs G i ^ (e + 1) * I i) a = (fun i => xs G i ^ (e + 1) * I i) b := by
    show xs G a ^ (e + 1) * I a = xs G b ^ (e + 1) * I b
    rw [hab, xs_pair hO]
  have hf := fold_pairing hO.1 (fun i => xs G i ^ (e' + 1) * U i ^ m')
    (fun i => xs G i ^ (e + 1) * I i) (good_pow hO U hg (e' + 1) m')
    (Or.inr (Or.inr hga))
  have h2 : ∑ i, (fun i => xs G i ^ (e + 1) * I i) i *
      ∑ j, (dM G H i j : Hyperreal) * (fun i => xs G i ^ (e' + 1) * U i ^ m') j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pow_succ]
    ring
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hf.trans h2)
  rw [flat_eq _ hga]
  show _ = xs G i ^ (e + 1) * I i * _
  rw [hIv]
  have h3 : ∑ j : {i : Fin n // i ≠ b}, (Mq G H a b i j : Hyperreal) *
        flat G H a b (fun i => xs G i ^ (e' + 1) * U i ^ m') j =
      ∑ j : {i : Fin n // i ≠ b}, (Mq G H a b i j : Hyperreal) *
        (xs G j ^ (e' + 1) * flat G H a b U j ^ m') :=
    Finset.sum_congr rfl fun j _ => by rw [flat_pow hO U (e' + 1) m']
  rw [h3]
  split_ifs <;> ring
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical
variable {n : ℕ}
lemma Mq_k_row {G H : SimpleGraph (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (h1 : dM G H a b = 0) (l : {i : Fin n // i ≠ b}) :
    Mq G H a b ⟨a, hab⟩ l = dM G H a l + dM G H b l := by
  by_cases hl : (l : Fin n) = a
  · simp [Mq, rowq, hl, h1, dM_self]
  · simp [Mq, rowq, hl]
theorem poleQ_weak {G H : SimpleGraph (Fin n)} {a b : Fin n} (hO : OnePair G a b)
    (hS : WSys G a b (dM G H) (CProf G H)) (hn : 11 ≤ n) (hYc : CProf G H 2 (Yv G))
    (hne : ∃ i j, Mq G H a b i j ≠ 0)
    (hbal : ∀ (i : {i : Fin n // i ≠ b}) (d : ℕ),
      ∑ j ∈ Finset.univ.filter (fun j : {i : Fin n // i ≠ b} => G.degree j = d),
        Mq G H a b i j = 0)
    (ρ f0 f1 f2 c : Hyperreal) (hform : PoleForm1 G H a b ρ f0 f1 f2 c) :
    ∃ (p s q J : ℕ) (v : {i : Fin n // i ≠ b} → Hyperreal), PoleQ G H a b ρ p s q J v := by
  obtain ⟨hc, hpole, halt⟩ := hform
  have hab := hO.1
  have hx := xs_pair hO
  set U : Fin n → Hyperreal := fun i =>
    c⁻¹ * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2) with hUd
  have hU : CProf G H 2 U := by
    have h1 : CProf G H 2 (fun _ => 1) := cprof_mono (cprof_one G H) (by omega)
    have h0 := cprof_lin (cprof_lin h1 h1 (-1)) (cprof_T hS hYc f0 f1 f2) c⁻¹
    have he : U = fun i => 1 + -1 * 1 +
        c⁻¹ * (Yv G i - f0 - f1 * xs G i - f2 * xs G i ^ 2) := by
      funext i; simp only [hUd]; ring
    rw [he]; exact h0
  have hUp : ∀ i, xs G i ≠ ρ →
      Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + c / (xs G i - ρ) →
      U i = (xs G i - ρ)⁻¹ := by
    intro i h3 h4
    have h5 : xs G i - ρ ≠ 0 := sub_ne_zero.mpr h3
    simp only [hUd, h4]
    field_simp
    ring
  have hgood : GoodF G H a b U := by
    by_cases hra : ∀ l, dM G H a l = 0
    · exact Or.inl hra
    by_cases hrb : ∀ l, dM G H b l = 0
    · exact Or.inr (Or.inl hrb)
    refine Or.inr (Or.inr ?_)
    push Not at hra hrb
    rcases halt with h1 | ⟨h3, h4⟩
    · obtain ⟨ha1, ha2⟩ := h1 a (Or.inl rfl) hra
      obtain ⟨hb1, hb2⟩ := h1 b (Or.inr rfl) hrb
      rw [hUp a ha1 ha2, hUp b hb1 hb2, hx]
    · by_cases hY : Yv G a = Yv G b
      · simp only [hUd, hY, hx]
      · exfalso
        have hxa : xs G a = ρ :=
          sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hY))
        obtain ⟨l, hl⟩ := hra
        exact hl (opp_rows_zero hO hS hn hYc ρ f0 f1 f2 c hc hpole h4 hxa hY l)
  have hUb : ∀ j : {i : Fin n // i ≠ b}, (∃ l, Mq G H a b j l ≠ 0) →
      xs G j ≠ ρ ∧ flat G H a b U j = (xs G j - ρ)⁻¹ := by
    intro j ⟨l, hl⟩
    by_cases hja : (j : Fin n) = a
    · have hjk : j = ⟨a, hab⟩ := Subtype.ext hja
      rw [hjk, Mq_k_row hab hS.ab] at hl
      have h1 : ∀ v, (v = a ∨ v = b) → (∃ j, dM G H v j ≠ 0) →
          xs G v ≠ ρ ∧ Yv G v = f0 + f1 * xs G v + f2 * xs G v ^ 2 + c / (xs G v - ρ) := by
        rcases halt with h1 | ⟨_, h4⟩
        · exact h1
        · exact absurd (h4 l) hl
      have hfl : flat G H a b U j = kap_E G H a b U := by simp [flat, hja]
      rw [hfl, hja]
      unfold kap_E
      by_cases hra : ∀ l, dM G H a l = 0
      · rw [ite_eq_left hra]
        have hrb : ∃ j, dM G H b j ≠ 0 := ⟨l, fun h => hl (by rw [hra l, h, add_zero])⟩
        obtain ⟨hb1, hb2⟩ := h1 b (Or.inr rfl) hrb
        rw [hx]
        exact ⟨hb1, hUp b hb1 hb2⟩
      · rw [ite_eq_right hra]
        push Not at hra
        obtain ⟨ha1, ha2⟩ := h1 a (Or.inl rfl) hra
        exact ⟨ha1, hUp a ha1 ha2⟩
    · have hjb := j.2
      have hch : (∃ l, l ≠ a ∧ l ≠ b ∧ dM G H j l ≠ 0) ∨ dM G H j a + dM G H j b ≠ 0 := by
        by_cases hla : (l : Fin n) = a
        · right
          have hlk : l = ⟨a, hab⟩ := Subtype.ext hla
          rw [hlk, Mq_col j hja hab] at hl
          exact hl
        · left
          rw [Mq_off j l hja hla] at hl
          exact ⟨l, hla, l.2, hl⟩
      obtain ⟨h3, h4⟩ := hpole j hja hjb hch
      have hfl : flat G H a b U j = U j := by simp [flat, hja, hjb]
      rw [hfl]
      exact ⟨h3, hUp j h3 h4⟩
  refine poleQ_abs hO hS.m0 hne hbal ρ (fun j => flat G H a b U j) hUb
    (fun e m e' m' hc' => pi_fold hO hS U hU hgood e m e' m' hc') ?_
  intro hρ hall hdeg d e e' m' hc'
  have hxU : ∃ r, ∀ j, j ≠ r → xs G j * U j = 1 := by
    have hoff : ∀ j, j ≠ a → j ≠ b → xs G j * U j = 1 := fun j hja hjb => by
      obtain ⟨h3, h4⟩ := hUb ⟨j, hjb⟩ (hall _)
      have hfl : flat G H a b U j = U j := by simp [flat, hja, hjb]
      simp only [hfl, hρ, sub_zero] at h4
      rw [h4]
      exact mul_inv_cancel₀ (xs_pos G j).ne'
    obtain ⟨h3, h4⟩ := hUb ⟨a, hab⟩ (hall _)
    have hfl : flat G H a b U a = kap_E G H a b U := by simp [flat]
    simp only [hfl, hρ, sub_zero] at h4
    unfold kap_E at h4
    by_cases hra : ∀ l, dM G H a l = 0
    · rw [ite_eq_left hra] at h4
      refine ⟨a, fun j hja => ?_⟩
      by_cases hjb : j = b
      · rw [hjb, h4, ← hx]
        exact mul_inv_cancel₀ (xs_pos G a).ne'
      · exact hoff j hja hjb
    · rw [ite_eq_right hra] at h4
      refine ⟨b, fun j hjb => ?_⟩
      by_cases hja : j = a
      · rw [hja, h4]
        exact mul_inv_cancel₀ (xs_pos G a).ne'
      · exact hoff j hja hjb
  obtain ⟨r, hr⟩ := hxU
  by_cases hdm : d ∈ Finset.univ.image fun i : {i : Fin n // i ≠ b} => G.degree i
  · obtain ⟨x, y, hxy, hSd⟩ := Finset.card_eq_two.mp hdeg
    have hall2 : ∀ i : {i : Fin n // i ≠ b}, G.degree i = x ∨ G.degree i = y := fun i => by
      have h : G.degree i ∈ Finset.univ.image fun i : {i : Fin n // i ≠ b} => G.degree i :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [hSd] at h
      simpa using h
    have hallF : ∀ i : Fin n, G.degree i = x ∨ G.degree i = y := fun i => by
      by_cases hib : i = b
      · rw [hib, ← deg_pair hO]
        exact hall2 ⟨a, hab⟩
      · exact hall2 ⟨i, hib⟩
    rw [hSd] at hdm
    have hd' : d = x ∨ d = y := by simpa using hdm
    rcases hd' with h | h
    · rw [h]
      exact pic_fold hO hS U hU hgood r hr x y hxy hallF e e' m' hc'
    · rw [h]
      exact pic_fold hO hS U hU hgood r hr y x (Ne.symm hxy) (fun i => (hallF i).symm) e e' m'
        hc'
  · have h : Finset.univ.filter (fun i : {i : Fin n // i ≠ b} => G.degree i = d) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun i _ hi => hdm ?_
      rw [← hi]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [h, Finset.sum_empty]
lemma Mq_fold_eq {G H H' : SimpleGraph (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (h0 : dM G H a b = 0) (h0' : dM G H' a b = 0)
    (hf : (∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G H' i l = dM G H i l) ∧
      (∀ i, i ≠ a → i ≠ b → dM G H' i a + dM G H' i b = dM G H i a + dM G H i b) ∧
      (∀ i, i ≠ a → i ≠ b → dM G H' a i + dM G H' b i = dM G H a i + dM G H b i))
    (i j : {i : Fin n // i ≠ b}) : Mq G H' a b i j = Mq G H a b i j := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  by_cases hi : (i : Fin n) = a
  · have hik : i = ⟨a, hab⟩ := Subtype.ext hi
    rw [hik, Mq_k_row hab h0', Mq_k_row hab h0]
    by_cases hj : (j : Fin n) = a
    · rw [hj, dM_self, dM_self, dM_symm G H' b a, dM_symm G H b a, h0, h0']
    · exact hf3 j hj j.2
  · by_cases hj : (j : Fin n) = a
    · have hjk : j = ⟨a, hab⟩ := Subtype.ext hj
      rw [hjk, Mq_col i hi hab, Mq_col i hi hab]
      exact hf2 i hi i.2
    · rw [Mq_off i j hi hj, Mq_off i j hi hj]
      exact hf1 i j hi i.2 hj j.2
theorem br1_final5 {G H H' : SimpleGraph (Fin n)} {a b : Fin n}
    (hP : Pair1 G H a b) (hn : 20 ≤ n) (hS : WSys G a b (dM G H') (CProf G H'))
    (hf : (∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G H' i l = dM G H i l) ∧
      (∀ i, i ≠ a → i ≠ b → dM G H' i a + dM G H' i b = dM G H i a + dM G H i b) ∧
      (∀ i, i ≠ a → i ≠ b → dM G H' a i + dM G H' b i = dM G H a i + dM G H b i))
    (hYc : CProf G H' 2 (Yv G)) (ρ f0 f1 f2 c : Hyperreal)
    (hpole : PoleForm1 G H' a b ρ f0 f1 f2 c) : False := by
  have hM : Mq G H' a b = Mq G H a b :=
    funext fun i => funext fun j => Mq_fold_eq hP.2.1 (pair_entry hP) hS.ab hf i j
  have hne : ∃ i j, Mq G H' a b i j ≠ 0 := by rw [hM]; exact Mq_ne hP
  have hbal : ∀ (i : {i : Fin n // i ≠ b}) (d : ℕ),
      ∑ j ∈ Finset.univ.filter (fun j : {i : Fin n // i ≠ b} => G.degree j = d),
        Mq G H' a b i j = 0 := by
    rw [hM]; exact fun i d => Mq_bal hP i d
  obtain ⟨p, s, q, J, v, hQ⟩ :=
    poleQ_weak hP.2 hS (by omega) hYc hne hbal ρ f0 f1 f2 c hpole
  unfold PoleQ at hQ
  rw [hM] at hQ
  obtain ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hQ
  exact br1_pair hP hn ρ p s q J h1 h3 h4 v h5 h6 h7 h8 h9 h10 h11 (lev_q hP ρ p s h4)
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n} {p : ℕ}
theorem pole_one_pair3 (hP : Pair1 G H a b) (hn : 20 ≤ n)
    (hzero : ¬ ∀ j, dM G H a j + dM G H b j = 0) :
    ∃ H' p, (H' = H ∨ H' = swapG H a b) ∧ NPair G H' a b p ∧ PoleForm G H' a b := by
  have hcardOf : ∀ (H' : SimpleGraph (Fin n)) (p : ℕ), (H' = H ∨ H' = swapG H a b) →
      NPair G H' a b p →
      (¬ ∀ j, dM G H' a j + dM G H' b j = 0) ∧ 2 * p + 3 ≤ (T0 a b (dM G H')).card ∧
      (((∀ j, dM G H' a j = 0) ∨ (∀ j, dM G H' b j = 0)) →
        2 * p + 4 ≤ (T0 a b (dM G H')).card) := by
    intro H' p hH' hN
    have hz : ¬ ∀ j, dM G H' a j + dM G H' b j = 0 := fun h => hzero fun j => by
      rw [← (fold_choice hP H' hH').2.2 j]; exact h j
    have hcb := card_bridge hP H' hH' hN hz
    refine ⟨hz, ?_, hcb.2⟩
    have hp3 := hN.2.2.2.2.1
    rcases Nat.lt_or_ge p 4 with h | h
    · have hp : p = 3 := by omega
      subst hp
      exact card_p3 hN (by omega)
    · exact hcb.1 h
  obtain ⟨H', p, hH', hN⟩ := exists_NPair hP
  obtain ⟨hz, hcard, hcardz⟩ := hcardOf H' p hH' hN
  by_cases hq : QuadOn G H' a b
  · obtain ⟨i, hia, hib, hiT, hai, d, hd, hU⟩ := nq_main hN hn hz hcard hcardz hq
    obtain ⟨hN2, hrow⟩ := switch hN hcard hia hib hiT hai hd hU
    have hH2 : swapG H' a b = H ∨ swapG H' a b = swapG H a b := by
      rcases hH' with h | h
      · right; rw [h]
      · left; rw [h, swapG_swapG]
    obtain ⟨hz2, hcard2, hcardz2⟩ := hcardOf _ p hH2 hN2
    have hq2 : ¬ QuadOn G (swapG H' a b) a b := by
      intro hq2
      obtain ⟨j, hja, hjb, hjT, haj, _⟩ := nq_main hN2 hn hz2 hcard2 hcardz2 hq2
      rcases hrow with h | h
      · exact haj (h j)
      · have h1 := (not_T0 hja hjb hjT).2
        rw [dM_symm G _ j a, dM_symm G _ j b, h j, add_zero] at h1
        exact haj h1
    exact ⟨_, p, hH2, hN2, pole_rawQ hN2 (by omega) hcard2 hq2 (no_cubicQ hN2 (by omega) hcard2)⟩
  · exact ⟨H', p, hH', hN, pole_rawQ hN (by omega) hcard hq (no_cubicQ hN (by omega) hcard)⟩
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
open Classical
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n}
theorem br1_of_poleForm (hP : Pair1 G H a b) (hn : 20 ≤ n) (H' : SimpleGraph (Fin n)) (p : ℕ)
    (hH' : H' = H ∨ H' = swapG H a b) (hN : NPair G H' a b p) (hF : PoleForm G H' a b) :
    False := by
  obtain ⟨ρ, f0, f1, f2, c, hc, hT0, h3⟩ := hF
  have hf : (∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G H' i l = dM G H i l) ∧
      (∀ i, i ≠ a → i ≠ b → dM G H' i a + dM G H' i b = dM G H i a + dM G H i b) ∧
      (∀ i, i ≠ a → i ≠ b → dM G H' a i + dM G H' b i = dM G H a i + dM G H b i) := by
    rcases hH' with h | h
    · rw [h]
      exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · rw [h]
      exact fold_swap G H a b
  have hS : WSys G a b (dM G H') (CProf G H') := hN.sys
  exact br1_final5 hP hn hS hf (cprof_Yv hN) ρ f0 f1 f2 c
    ⟨hc, fun i hia hib hv =>
      hT0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib, hv⟩), h3⟩
theorem br1_zero_fold (hP : Pair1 G H a b) (hn : 20 ≤ n) :
    ∀ j, dM G H a j + dM G H b j = 0 := by
  by_contra hz
  obtain ⟨H', p, hH', hN, hF⟩ := pole_one_pair3 hP hn hz
  exact br1_of_poleForm hP hn H' p hH' hN hF
theorem br1_twins (hP : Pair1 G H a b) (hn : 20 ≤ n)
    (ht : ∀ j, j ≠ a → j ≠ b → (G.Adj a j ↔ G.Adj b j)) : False := by
  obtain ⟨H', p, hH', hN, h | ⟨-, -, e, -, he⟩⟩ := pole_zero_cases hP hn (br1_zero_fold hP hn)
  · exact br1_of_poleForm hP hn H' p hH' hN h
  · apply he
    have hab := hP.2.1
    have hx := xs_pair hP.2
    have hsw : ∀ v, v = a ∨ v = b → uG G e v = aE Hyperreal G v a * xs G a ^ e
        + aE Hyperreal G v b * xs G b ^ e
        + ∑ j ∈ (Finset.univ.erase a).erase b, aE Hyperreal G v j * xs G j ^ e := by
      intro v _
      rw [add_assoc, Finset.add_sum_erase _ (fun j => aE Hyperreal G v j * xs G j ^ e)
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.add_sum_erase _ (fun j => aE Hyperreal G v j * xs G j ^ e) (Finset.mem_univ a)]
      rfl
    rw [hsw a (Or.inl rfl), hsw b (Or.inr rfl), ← hx]
    have h1 : ∑ j ∈ (Finset.univ.erase a).erase b, aE Hyperreal G a j * xs G j ^ e
        = ∑ j ∈ (Finset.univ.erase a).erase b, aE Hyperreal G b j * xs G j ^ e := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb := (Finset.mem_erase.mp hj).1
      have hja := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp only [aE, ht j hja hjb]
    rw [h1]
    simp only [aE, G.adj_comm a b, G.irrefl, if_false]
    ring
lemma wc_twins (G : SimpleGraph (Fin n)) {a b : Fin n}
    (ht : ∀ j, j ≠ a → j ≠ b → (G.Adj a j ↔ G.Adj b j)) : ∀ k, wc G k a = wc G k b := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hab : a = b
    · rw [hab]
    have hsw : ∀ v, wc G (k + 1) v = aE ℤ G v a * wc G k a + aE ℤ G v b * wc G k b
        + ∑ j ∈ (Finset.univ.erase a).erase b, aE ℤ G v j * wc G k j := by
      intro v
      rw [add_assoc, Finset.add_sum_erase _ (fun j => aE ℤ G v j * wc G k j)
          (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
        Finset.add_sum_erase _ (fun j => aE ℤ G v j * wc G k j) (Finset.mem_univ a)]
      rfl
    rw [hsw a, hsw b, ih]
    have h1 : ∑ j ∈ (Finset.univ.erase a).erase b, aE ℤ G a j * wc G k j
        = ∑ j ∈ (Finset.univ.erase a).erase b, aE ℤ G b j * wc G k j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb := (Finset.mem_erase.mp hj).1
      have hja := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp only [aE, ht j hja hjb]
    rw [h1]
    simp only [aE, G.adj_comm a b, G.irrefl, if_false]
    ring
theorem twins_class : Recon.ClassReconstructible (fun n G => 20 ≤ n ∧ ∃ a b : Fin n, a ≠ b ∧
    (∀ j : Fin n, j ≠ a → j ≠ b → (G.Adj a j ↔ G.Adj b j)) ∧
    ∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) →
      (∀ k : ℕ, ∀ x : Fin n, w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) →
      ∀ i j : Fin n, (∀ k : ℕ, w k i = w k j) → i = j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
  intro n _ G hG H hGH
  obtain ⟨hn, a, b, hab, ht, hw⟩ := hG
  by_contra hni
  have hs : ∀ k x, wc G (k + 1) x = ∑ y, Set.indicator (G.neighborSet x) (wc G k) y := by
    intro k x
    show ∑ j, aE ℤ G x j * wc G k j = _
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj x y <;> simp [aE, Set.indicator, h]
  have hO : OnePair G a b := ⟨hab, wc_twins G ht, hw (wc G) (fun _ => rfl) hs⟩
  obtain ⟨σ, hσ⟩ := hGH
  have hP : Pair G (H.comap σ) :=
    ⟨by omega, fun v => Recon.Checked.L_kelly_weighted_counts.align G H σ hσ v,
      fun ⟨f⟩ => hni ⟨f.trans (SimpleGraph.Iso.comap σ H)⟩⟩
  exact br1_twins ⟨hP, hO⟩ hn ht
end Recon.Checked.R_found_one_twin_pair_r1
namespace Recon.Checked.R_found_one_twin_pair_r1
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers] [Fact Recon.Statements.S_found_one_twin_pair__pair_rigidity] [Fact Recon.Statements.S_found_one_twin_pair__doubled_node_system]
theorem final : Recon.Statements.S_found_one_twin_pair := by
  exact twins_class
end Recon.Checked.R_found_one_twin_pair_r1
theorem Recon.Checked.R_found_one_twin_pair_r1 : Recon.Statements.S_found_one_twin_pair__pair_rigidity → Recon.Statements.S_found_one_twin_pair__doubled_node_system → Recon.Statements.S_found_one_twin_pair :=
  fun h1 h2 =>
    haveI := Fact.mk Recon.Checked.L_found_distinct_walks__walk_rigidity
    haveI := Fact.mk Recon.Checked.L_found_distinct_walks__signed_system
    haveI := Fact.mk Recon.Checked.L_found_distinct_walks__sign_rows
    haveI := Fact.mk Recon.Checked.L_found_distinct_walks__residue_powers
    haveI := Fact.mk h1
    haveI := Fact.mk h2
    Recon.Checked.R_found_one_twin_pair_r1.final
