import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Statements.S_found_distinct_walks__signed_system

namespace Recon.Checked.L_found_distinct_walks__signed_system
namespace P1
open Classical Filter
noncomputable def seqHom : (ℕ → ℝ) →+* Hyperreal :=
  Filter.Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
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
noncomputable def aE (R : Type*) [Zero R] [One R] {V : Type} (G : SimpleGraph V) (i j : V) : R :=
  if G.Adj i j then 1 else 0
namespace P4
variable {V : Type} [Fintype V]
noncomputable def xs (G : SimpleGraph V) (v : V) : Hyperreal :=
  seqHom (fun k => Recon.Checked.L_kelly_weighted_counts.xv (k : ℝ) G v)
end P4
open P4
namespace P5
variable {n : ℕ}
def Prof (G H : SimpleGraph (Fin n)) (d : ℕ) (u u' : Fin n → Hyperreal) : Prop :=
  ∀ P : ℕ → (Fin n → Hyperreal) → (Fin n → Hyperreal) → Prop,
    P 0 (fun _ => 1) (fun _ => 1) →
    (∀ d u u', P d u u' → P (d + 1) (fun i => xs G i * u i) (fun i => xs H i * u' i)) →
    (∀ d e u u' v v', P d u u' → P e v v' →
      P (d + e) (fun i => u i * v i) (fun i => u' i * v' i)) →
    (∀ d u u', P d u u' → P (d + 1) (fun i => ∑ j, aE Hyperreal G i j * (xs G j * u j))
      (fun i => ∑ j, aE Hyperreal H i j * (xs H j * u' j))) →
    (∀ d u u' v v' (c : Hyperreal), P d u u' → P d v v' →
      P d (fun i => u i + c * v i) (fun i => u' i + c * v' i)) →
    (∀ d e u u', d ≤ e → P d u u' → P e u u') →
    P d u u'
lemma Prof.mul {G H : SimpleGraph (Fin n)} {d e : ℕ} {u u' v v' : Fin n → Hyperreal}
    (hu : Prof G H d u u') (hv : Prof G H e v v') :
    Prof G H (d + e) (fun i => u i * v i) (fun i => u' i * v' i) :=
  fun P h1 h2 h3 h4 h5 h6 =>
    h3 d e u u' v v' (hu P h1 h2 h3 h4 h5 h6) (hv P h1 h2 h3 h4 h5 h6)
lemma Prof.mono {G H : SimpleGraph (Fin n)} {d e : ℕ} {u u' : Fin n → Hyperreal}
    (h : Prof G H d u u') (hde : d ≤ e) : Prof G H e u u' :=
  fun P h1 h2 h3 h4 h5 h6 => h6 d e u u' hde (h P h1 h2 h3 h4 h5 h6)
end P5
open P5
end P1
open P1 P1.P4 P1.P5
open Classical Polynomial
namespace P6
noncomputable def psum {K : Type*} [Field K] [LinearOrder K] {ι : Type} [Fintype ι]
    (u w : ι → K) (i : ι) : K :=
  ∑ h ∈ Finset.univ.filter (fun h => u h ≤ u i), w h
end P6
open P6
namespace P7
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
end P7
open P7
namespace P13
open Classical Polynomial
noncomputable def num_N6 {F : Type*} [Field F] {ι : Type} (s : Finset ι) (u w : ι → F) :
    Polynomial F :=
  ∑ i ∈ s, C (w i) * ∏ k ∈ s.erase i, (X - C (u k))
lemma num_mul_N6 {F : Type*} [Field F] {ι : Type} (s : Finset ι) (u w : ι → F) :
    num_N6 s u (fun i => w i * u i) =
      X * num_N6 s u w - C (∑ i ∈ s, w i) * ∏ k ∈ s, (X - C (u k)) := by
  simp only [num_N6, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase s _ hi, C_mul]
  ring
lemma num_coeff_N6 {F : Type*} [Field F] {ι : Type} (s : Finset ι) (u : ι → F) (k : ℕ) :
    ∀ (w : ι → F), (∀ j < k, ∑ i ∈ s, w i * u i ^ j = 0) → ∀ d, s.card < d + k + 1 →
      (num_N6 s u w).coeff d = 0 := by
  induction k with
  | zero =>
    intro w _ d hd
    rw [num_N6, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  | succ k ih =>
    intro w h d hd
    have h0 : ∑ i ∈ s, w i = 0 := by simpa using h 0 (Nat.succ_pos k)
    have h1 := ih (fun i => w i * u i) (fun j hj => by
      rw [← h (j + 1) (by omega)]
      exact Finset.sum_congr rfl fun i _ => by ring) (d + 1) (by omega)
    rwa [num_mul_N6, h0, C_0, zero_mul, sub_zero, coeff_X_mul] at h1
end P13
open P13
namespace P16
noncomputable def sgnPoly {F : Type*} [Field F] {ι : Type} [Fintype ι] (u : ι → F) (σ : ι → ℤ)
    (c : ℤ) : Polynomial F :=
  ∏ j ∈ Finset.univ.filter (fun j => σ j = c), (X - C (u j))
end P16
open P16
namespace P17
open Classical Polynomial
lemma deriv_NI {F : Type*} [Field F] {ι : Type} (s : Finset ι) (u : ι → F) :
    derivative (∏ k ∈ s, (X - C (u k))) = ∑ i ∈ s, ∏ k ∈ s.erase i, (X - C (u k)) := by
  rw [derivative_prod_finset]
  exact Finset.sum_congr rfl fun i _ => by simp
lemma wron_NI {F : Type*} [Field F] {ι : Type} (A B : Finset ι) (hAB : Disjoint A B)
    (u w : ι → F) (hA : ∀ i ∈ A, w i = 1) (hB : ∀ i ∈ B, w i = -1) :
    num_N6 (A ∪ B) u w = derivative (∏ k ∈ A, (X - C (u k))) * ∏ k ∈ B, (X - C (u k)) -
      (∏ k ∈ A, (X - C (u k))) * derivative (∏ k ∈ B, (X - C (u k))) := by
  rw [num_N6, Finset.sum_union hAB, deriv_NI, deriv_NI, Finset.sum_mul, Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hiB : i ∉ B := Finset.disjoint_left.mp hAB hi
    rw [hA i hi, C_1, one_mul, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hiB,
      Finset.prod_union (hAB.mono_left (Finset.erase_subset _ _))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
    rw [hB i hi, C_neg, C_1, neg_one_mul, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem hiA,
      Finset.prod_union (hAB.mono_right (Finset.erase_subset _ _))]
lemma monic_sub_NI {F : Type*} [Field F] [CharZero F] (P Q : Polynomial F) (l k : ℕ)
    (hP : P.Monic) (hQ : Q.Monic) (hPl : P.natDegree = l) (hQl : Q.natDegree = l)
    (hW : ∀ d, 2 * l < d + k + 1 → (derivative P * Q - P * derivative Q).coeff d = 0)
    (d : ℕ) (hd : l < d + k) : (P - Q).coeff d = 0 := by
  by_contra hne
  set D := P - Q with hD
  have hD0 : D ≠ 0 := fun h => hne (by rw [h, coeff_zero])
  have hdle : d ≤ D.natDegree := le_natDegree_of_ne_zero hne
  have hlt : D.natDegree < l := by
    have h1 : D.natDegree ≤ l := (natDegree_sub_le P Q).trans (by rw [hPl, hQl, max_self])
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have h3 : D.coeff l = 0 := by
      have e1 : P.coeff l = 1 := by rw [← hPl]; exact hP
      have e2 : Q.coeff l = 1 := by rw [← hQl]; exact hQ
      rw [hD, coeff_sub, e1, e2, sub_self]
    rw [← h2] at h3
    exact hD0 (leadingCoeff_eq_zero.mp h3)
  have e : derivative P * Q - P * derivative Q = derivative D * Q - D * derivative Q := by
    rw [hD, derivative_sub]; ring
  rw [e] at hW
  set δ := D.natDegree with hδ
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := hW (δ + m) (by omega)
  have h2 : (D * derivative Q).coeff (δ + m) = D.coeff δ * (m + 1) := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl ((natDegree_derivative_le Q).trans (by omega)),
      coeff_derivative]
    have : Q.coeff (m + 1) = 1 := by rw [← hQl]; exact hQ
    rw [this, one_mul]
  have h3 : (derivative D * Q).coeff (δ + m) = D.coeff δ * δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h0
    · have : derivative D = 0 := by
        rw [eq_C_of_natDegree_eq_zero (p := D) (by omega), derivative_C]
      rw [this, zero_mul, coeff_zero, h0]; simp
    · obtain ⟨c, hc⟩ : ∃ c, δ = c + 1 := ⟨δ - 1, by omega⟩
      rw [show δ + m = c + (m + 1) by omega,
        coeff_mul_add_eq_of_natDegree_le ((natDegree_derivative_le D).trans (by omega)) hQl.le,
        coeff_derivative]
      have : Q.coeff (m + 1) = 1 := by rw [← hQl]; exact hQ
      rw [this, mul_one, hc]; push_cast; ring
  rw [coeff_sub, h2, h3, ← mul_sub] at h1
  have h4 : D.coeff δ ≠ 0 := fun h => hD0 (leadingCoeff_eq_zero.mp h)
  have h5 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h4)
  have h6 : δ = m + 1 := by exact_mod_cast h5
  omega
theorem newton_coeff {F : Type*} [Field F] [CharZero F] {ι : Type} [Fintype ι] (u : ι → F)
    (σ : ι → ℤ) (hσ : ∀ j, σ j = 0 ∨ σ j = 1 ∨ σ j = -1) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ a < k, ∑ j, (σ j : F) * u j ^ a = 0) (d : ℕ)
    (hd : (Finset.univ.filter (fun j => σ j = 1)).card < d + k) :
    (sgnPoly u σ 1 - sgnPoly u σ (-1)).coeff d = 0 := by
  set A := Finset.univ.filter (fun j => σ j = 1) with hA
  set B := Finset.univ.filter (fun j => σ j = -1) with hB
  have mA : ∀ i ∈ A, σ i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
  have mB : ∀ i ∈ B, σ i = -1 := fun i hi => (Finset.mem_filter.mp hi).2
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := mA i h1; have := mB i h2; omega
  have hs : ∀ a < k, ∑ j ∈ A ∪ B, (σ j : F) * u j ^ a = 0 := fun a ha => by
    rw [← h a ha]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have h0 : σ j = 0 := by
      rcases hσ j with h1 | h1 | h1
      · exact h1
      · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)) hj
      · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)) hj
    rw [h0]; simp
  have hc : B.card = A.card := by
    have h0 := hs 0 hk
    rw [Finset.sum_union hAB,
      Finset.sum_congr rfl (fun i hi => by rw [mA i hi] : ∀ i ∈ A, _ = ((1 : ℤ) : F) * u i ^ 0),
      Finset.sum_congr rfl (fun i hi => by rw [mB i hi] : ∀ i ∈ B, _ = ((-1 : ℤ) : F) * u i ^ 0)]
      at h0
    simp only [pow_zero, mul_one, Finset.sum_const, nsmul_eq_mul, Int.cast_one, Int.cast_neg,
      mul_neg] at h0
    have h1 : (A.card : F) = B.card := by linear_combination h0
    exact_mod_cast h1.symm
  have hdeg : ∀ T : Finset ι, (∏ j ∈ T, (X - C (u j))).natDegree = T.card := fun T => by
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
  refine monic_sub_NI _ _ A.card k (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _) (hdeg A) ((hdeg B).trans hc)
    (fun e he => ?_) d hd
  rw [← wron_NI A B hAB u (fun j => (σ j : F)) (fun i hi => by rw [mA i hi]; simp)
    (fun i hi => by rw [mB i hi]; simp)]
  refine num_coeff_N6 _ u k _ hs e ?_
  rw [Finset.card_union_of_disjoint hAB, hc]; omega
end P17
open P17
namespace P20
def RowSys {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ) : Prop :=
  Function.Injective u ∧ (∀ i j, M i j = M j i) ∧ (∀ i, M i i = 0) ∧
    (∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) ∧ (∀ i, ∃ j, M i j ≠ 0) ∧ 3 ≤ p ∧
    (∀ a < p, ∀ i, ∑ j, (M i j : Hyperreal) * u j ^ a = 0) ∧
    (∀ i, ∑ j, (M i j : Hyperreal) / (u i - u j) = 0)
noncomputable def rl {ι : Type} [Fintype ι] (M : ι → ι → ℤ) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => M i j = 1).card
noncomputable def belowS {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => M i j ≠ 0 ∧ u j < u i).card
noncomputable def aboveS {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => M i j ≠ 0 ∧ u i < u j).card
noncomputable def rk {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (i j : ι) : ℕ :=
  (Finset.univ.filter fun j' => M i j' ≠ 0 ∧ u j' < u j).card
def tauA (r : ℕ) : ℤ := (-1) ^ ((r + 1) / 2)
def tauB (r : ℕ) : ℤ := if r = 0 ∨ r = 2 then -tauA r else tauA r
end P20
open P20
namespace P21
open Classical Polynomial
def Enu_N42a {ι : Type} [Fintype ι] (u : ι → Hyperreal) (ν : ℕ → ι) : Prop :=
  (∀ a b, a < b → b < Fintype.card ι → u (ν a) < u (ν b)) ∧ ∀ j, ∃ k < Fintype.card ι, ν k = j
lemma enu_exists_N42a {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → Hyperreal)
    (hu : Function.Injective u) : ∃ ν, Enu_N42a u ν := by
  have hc : (Finset.univ.image u).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ]
  have h1 : ∀ k : Fin (Fintype.card ι), ∃ j, u j = (Finset.univ.image u).orderEmbOfFin hc k := by
    intro k
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ((Finset.univ.image u).orderEmbOfFin_mem hc k)
    exact ⟨j, hj⟩
  choose g hg using h1
  refine ⟨fun k => if h : k < Fintype.card ι then g ⟨k, h⟩ else Classical.arbitrary ι, ?_, ?_⟩
  · intro a b hab hb
    have ha : a < Fintype.card ι := by omega
    simp only [ha, hb, dite_eq_left, hg]
    exact ((Finset.univ.image u).orderEmbOfFin hc).strictMono hab
  · intro j
    have : u j ∈ Set.range ((Finset.univ.image u).orderEmbOfFin hc) := by
      rw [Finset.range_orderEmbOfFin]; simp
    obtain ⟨k, hk⟩ := this
    refine ⟨k, k.2, ?_⟩
    simp only [k.2, dite_eq_left]
    exact hu (by rw [hg]; exact hk)
lemma enu_lt_N42a {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (he : Enu_N42a u ν)
    {a b : ℕ} (ha : a < Fintype.card ι) (hb : b < Fintype.card ι) :
    u (ν a) < u (ν b) ↔ a < b := by
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_ge b a with h1 | h1
    · exact absurd h (not_lt.mpr (he.1 b a h1 ha).le)
    · have : a = b := by omega
      subst this; exact lt_irrefl _ h
  · exact fun h => he.1 a b h hb
lemma enu_inj_N42a {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (he : Enu_N42a u ν)
    {a b : ℕ} (ha : a < Fintype.card ι) (hb : b < Fintype.card ι) (h : ν a = ν b) : a = b := by
  have h1 := enu_lt_N42a he ha hb
  have h2 := enu_lt_N42a he hb ha
  rw [h] at h1 h2
  simp only [lt_self_iff_false, false_iff] at h1 h2
  omega
lemma enu_filter_N42a {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (he : Enu_N42a u ν)
    (Q : ι → Prop) {k : ℕ} (hk : k < Fintype.card ι) :
    (Finset.univ.filter fun j => Q j ∧ u j < u (ν k)).card =
      ((Finset.range k).filter fun h => Q (ν h)).card := by
  symm
  refine Finset.card_bij (fun h _ => ν h) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hh ⊢
    exact ⟨hh.2, he.1 _ _ hh.1 hk⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact enu_inj_N42a he (by omega) (by omega) hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, hh, rfl⟩ := he.2 j
    exact ⟨h, by simpa using ⟨(enu_lt_N42a he hh hk).mp hj.2, hj.1⟩, rfl⟩
def Alt_N42a (D : ℕ → ℤ) (m q : ℕ) : Prop :=
  ∃ s : ℕ → ℕ, (∀ i < q, s i < m ∧ D (s i) ≠ 0) ∧
    ∀ i, i + 1 < q → s i < s (i + 1) ∧ D (s i) * D (s (i + 1)) < 0
lemma psum_enu_N42a {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (he : Enu_N42a u ν)
    (w : ι → ℤ) {k : ℕ} (hk : k < Fintype.card ι) :
    psum u (fun i => (w i : Hyperreal)) (ν k) =
      ((∑ h ∈ Finset.range (k + 1), w (ν h) : ℤ) : Hyperreal) := by
  unfold psum
  push_cast
  symm
  refine Finset.sum_bij (fun h _ => ν h) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hh ⊢
    exact not_lt.mp fun hc => by have := (enu_lt_N42a he hk (by omega)).mp hc; omega
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    exact enu_inj_N42a he (by omega) (by omega) hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, hh, rfl⟩ := he.2 j
    refine ⟨h, ?_, rfl⟩
    have := mt (enu_lt_N42a he hk hh).mpr (not_lt.mpr hj)
    simp only [Finset.mem_range]; omega
  · intro _ _; rfl
lemma alt_N42a {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (he : Enu_N42a u ν)
    (hu : Function.Injective u) (w : ι → ℤ) (hw : ∃ j, w j ≠ 0) (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ a < p, ∑ j, (w j : Hyperreal) * u j ^ a = 0) :
    Alt_N42a (fun k => ∑ h ∈ Finset.range (k + 1), w (ν h)) (Fintype.card ι) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hw' : (fun i => (w i : Hyperreal)) ≠ 0 := by
    obtain ⟨j, hj⟩ := hw
    intro hc
    have h1 : (w j : Hyperreal) = 0 := congrFun hc j
    exact hj (by exact_mod_cast h1)
  obtain ⟨s, h1, h2, h3⟩ := sign_test u hu _ hw' q fun j hj => h j (by omega)
  choose t ht1 ht2 using fun k => he.2 (s k)
  have h4 : ∀ k, psum u (fun i => (w i : Hyperreal)) (s k) =
      ((∑ h ∈ Finset.range (t k + 1), w (ν h) : ℤ) : Hyperreal) := fun k => by
    rw [← psum_enu_N42a he w (ht1 k), ht2]
  refine ⟨fun i => if hi : i < q + 1 then t ⟨i, hi⟩ else 0, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_eq_left]
    refine ⟨ht1 _, ?_⟩
    have := h2 ⟨i, hi⟩
    rw [h4] at this
    exact_mod_cast this
  · intro i hi
    have hi' : i < q + 1 := by omega
    simp only [hi, hi', dite_eq_left]
    constructor
    · refine (enu_lt_N42a he (ht1 _) (ht1 _)).mp ?_
      rw [ht2, ht2]
      exact h1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    · have := h3 ⟨i, by omega⟩
      rw [h4, h4] at this
      exact_mod_cast this
lemma supp_card_N42a {ι : Type} [Fintype ι] (σ : ι → ℤ) (hσ : ∀ j, σ j = 0 ∨ σ j = 1 ∨ σ j = -1)
    (h : ∑ j, (σ j : Hyperreal) = 0) :
    (Finset.univ.filter fun j => σ j = 1).card = (Finset.univ.filter fun j => σ j = -1).card ∧
    (Finset.univ.filter fun j => σ j ≠ 0).card =
      2 * (Finset.univ.filter fun j => σ j = 1).card := by
  have h0 : ∑ j, σ j = 0 := by exact_mod_cast h
  have h1 : ∑ j, σ j = ((Finset.univ.filter fun j => σ j = 1).card : ℤ) -
      (Finset.univ.filter fun j => σ j = -1).card := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hσ j with h | h | h <;> simp [h]
  have h2 : (Finset.univ.filter fun j => σ j ≠ 0).card =
      (Finset.univ.filter fun j => σ j = 1).card + (Finset.univ.filter fun j => σ j = -1).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hσ j with h | h | h <;> simp [h]
  omega
def FR_N42a {κ : Type} [Fintype κ] (v : κ → Hyperreal) (σ : κ → ℤ) (z : Hyperreal) (p : ℕ) : Prop :=
  Function.Injective v ∧ (∀ k, σ k = 1 ∨ σ k = -1) ∧ (∀ k, v k ≠ z) ∧ 1 ≤ p ∧
    (∀ a < p, ∑ k, (σ k : Hyperreal) * v k ^ a = 0) ∧ ∑ k, (σ k : Hyperreal) / (z - v k) = 0
noncomputable def cs_N42a {κ : Type} [Fintype κ] (v : κ → Hyperreal) (σ : κ → ℤ) (z : Hyperreal)
    (e : ℤ) : Hyperreal :=
  ∑ j ∈ Finset.univ.filter (fun j => σ j = e), (z - v j)⁻¹
lemma cs_eq_N42a {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) : cs_N42a v σ z 1 = cs_N42a v σ z (-1) := by
  have h1 : ∑ k, (σ k : Hyperreal) / (z - v k) = cs_N42a v σ z 1 - cs_N42a v σ z (-1) := by
    unfold cs_N42a
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases h.2.1 j with h | h <;> simp [h, neg_div]
  rw [h.2.2.2.2.2] at h1
  exact (sub_eq_zero.mp h1.symm)
lemma deriv_prod_N42a {κ : Type} (v : κ → Hyperreal) (z : Hyperreal) (A : Finset κ)
    (hz : ∀ k ∈ A, v k ≠ z) :
    (derivative (∏ j ∈ A, (X - C (v j)))).eval z =
      (∏ j ∈ A, (X - C (v j))).eval z * ∑ j ∈ A, (z - v j)⁻¹ := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have h1 : z - v a ≠ 0 := sub_ne_zero.mpr (hz a (Finset.mem_insert_self _ _)).symm
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul, eval_add, eval_mul, eval_mul,
      ih fun k hk => hz k (Finset.mem_insert_of_mem hk), eval_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, eval_sub, eval_X,
      eval_C]
    field_simp
noncomputable def Lp_N42a {κ : Type} [Fintype κ] (v : κ → Hyperreal) (σ : κ → ℤ) :
    Polynomial Hyperreal := sgnPoly v σ 1 - sgnPoly v σ (-1)
lemma Lp_deriv_N42a {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) :
    (derivative (Lp_N42a v σ)).eval z = (Lp_N42a v σ).eval z * cs_N42a v σ z 1 := by
  have h1 := deriv_prod_N42a v z (Finset.univ.filter fun j => σ j = 1) fun k _ => h.2.2.1 k
  have h2 := deriv_prod_N42a v z (Finset.univ.filter fun j => σ j = -1) fun k _ => h.2.2.1 k
  have h3 := cs_eq_N42a h
  unfold Lp_N42a sgnPoly
  rw [derivative_sub, eval_sub, eval_sub, h1, h2]
  change _ * cs_N42a v σ z 1 - _ * cs_N42a v σ z (-1) = _
  rw [← h3]; ring
lemma sgn_zero_N42a {κ : Type} [Fintype κ] (v : κ → Hyperreal) (σ : κ → ℤ) (k : κ) :
    (sgnPoly v σ (σ k)).eval (v k) = 0 := by
  unfold sgnPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero (i := k) (by simp) (by simp)
lemma Lp_node_N42a {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) (k : κ) :
    (Lp_N42a v σ).eval (v k) = -(σ k : Hyperreal) * (sgnPoly v σ (-σ k)).eval (v k) := by
  have h0 := sgn_zero_N42a v σ k
  unfold Lp_N42a
  rcases h.2.1 k with h1 | h1 <;> rw [h1] at h0 ⊢ <;> simp [h0]
lemma sgn_ne_N42a {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) (k : κ) : (sgnPoly v σ (-σ k)).eval (v k) ≠ 0 := by
  unfold sgnPoly
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [eval_sub, eval_X, eval_C]
  refine sub_ne_zero.mpr fun hc => ?_
  have := h.1 hc
  subst this
  rcases h.2.1 k with h1 | h1 <;> omega
lemma Lp_ne_N42a {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) (k : κ) : (Lp_N42a v σ).eval (v k) ≠ 0 := by
  rw [Lp_node_N42a h]
  refine mul_ne_zero ?_ (sgn_ne_N42a h k)
  rcases h.2.1 k with h1 | h1 <;> simp [h1]
lemma Lp_lin_N42a {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) (hl : (Finset.univ.filter fun j => σ j = 1).card ≤ p + 1) :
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
  · have h1 := Lp_deriv_N42a h
    rw [hL] at h1
    simpa using h1
  · intro h2
    exact hc 1 (by omega)
lemma sub_sum_N42a {ι : Type} [Fintype ι] (σ : ι → ℤ) (f : ι → Hyperreal)
    (hf : ∀ j, σ j = 0 → f j = 0) : ∑ k : {j // σ j ≠ 0}, f k = ∑ j, f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => σ j ≠ 0) (by simp) f,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : σ j = 0
  · simp [h, hf j h]
  · simp [h]
lemma fr_of_row_N42a {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) (i : ι) :
    FR_N42a (fun j : {j // M i j ≠ 0} => u j) (fun j => M i j) (u i) p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a b hab => Subtype.ext (h1 hab), fun k => ?_, fun k hk => ?_, by omega, ?_, ?_⟩
  · exact (h4 i k).resolve_left k.2
  · exact k.2 (by rw [h1 hk]; exact h3 i)
  · intro a ha
    rw [← h7 a ha i]
    exact sub_sum_N42a (M i) (fun j => (M i j : Hyperreal) * u j ^ a) fun j hj => by simp [hj]
  · rw [← h8 i]
    exact sub_sum_N42a (M i) (fun j => (M i j : Hyperreal) / (u i - u j)) fun j hj => by simp [hj]
lemma sub_card_N42a {ι : Type} [Fintype ι] (σ : ι → ℤ) (Q : ι → Prop) :
    (Finset.univ.filter fun k : {j // σ j ≠ 0} => Q k).card =
      (Finset.univ.filter fun j => σ j ≠ 0 ∧ Q j).card := by
  refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨k.2, hk⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j, hj.1⟩, by simpa using hj.2, rfl⟩
lemma sub_rl_N42a {ι : Type} [Fintype ι] (M : ι → ι → ℤ) (i : ι) :
    (Finset.univ.filter fun k : {j // M i j ≠ 0} => M i k = 1).card = rl M i := by
  have h1 := sub_card_N42a (M i) fun j => M i j = 1
  have h2 : rl M i = (Finset.univ.filter fun j => M i j ≠ 0 ∧ M i j = 1).card := by
    unfold rl
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => ⟨by omega, h⟩
    · exact fun h => h.2
  rw [h2]
  convert h1
lemma half_N42a (σ : ℕ → ℤ) (l p : ℕ) (hσ : ∀ k < 2 * l, σ k = 1 ∨ σ k = -1)
    (h : Alt_N42a (fun k => ∑ h ∈ Finset.range (k + 1), σ h) (2 * l) p) :
    (∀ g < l, (∑ h ∈ Finset.range (2 * g + 1), σ h) % 2 = 1) ∧
    ∃ g : ℕ → ℕ, (∀ i < p, g i < l) ∧ ∀ i, i + 1 < p → g i < g (i + 1) ∧
      (∑ h ∈ Finset.range (2 * g i + 1), σ h) * (∑ h ∈ Finset.range (2 * g (i + 1) + 1), σ h) < 0 := by
  have h0 : ∀ g < l, (∑ h ∈ Finset.range (2 * g + 1), σ h) % 2 = 1 := by
    intro g
    induction g with
    | zero =>
      intro hg
      have := hσ 0 (by omega)
      simp only [mul_zero, zero_add, Finset.sum_range_one]
      omega
    | succ g ih =>
      intro hg
      have h1 := ih (by omega)
      have h2 := hσ (2 * g + 1) (by omega)
      have h3 := hσ (2 * g + 2) (by omega)
      rw [show 2 * (g + 1) + 1 = 2 * g + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, show 2 * g + 1 + 1 = 2 * g + 2 by ring]
      omega
  refine ⟨h0, ?_⟩
  obtain ⟨s, h1, h2⟩ := h
  have h3 : ∀ i < p,
      (0 < ∑ h ∈ Finset.range (s i + 1), σ h → 0 < ∑ h ∈ Finset.range (2 * (s i / 2) + 1), σ h) ∧
      (∑ h ∈ Finset.range (s i + 1), σ h < 0 → ∑ h ∈ Finset.range (2 * (s i / 2) + 1), σ h < 0) := by
    intro i hi
    have h4 := (h1 i hi).1
    have h5 := h0 (s i / 2) (by omega)
    rcases Nat.even_or_odd' (s i) with ⟨c, hc | hc⟩
    · rw [hc, show 2 * c / 2 = c by omega]
      exact ⟨id, id⟩
    · rw [show s i / 2 = c by omega] at h5 ⊢
      rw [hc, Finset.sum_range_succ]
      have := hσ (2 * c + 1) (by omega)
      omega
  refine ⟨fun i => s i / 2, fun i hi => ?_, fun i hi => ?_⟩
  · have := (h1 i hi).1
    change s i / 2 < l
    omega
  · obtain ⟨h4, h5⟩ := h2 i hi
    obtain ⟨a1, a2⟩ := h3 i (by omega)
    obtain ⟨b1, b2⟩ := h3 (i + 1) hi
    have h6 : (∑ h ∈ Finset.range (2 * (s i / 2) + 1), σ h) *
        (∑ h ∈ Finset.range (2 * (s (i + 1) / 2) + 1), σ h) < 0 := by
      rcases mul_neg_iff.mp h5 with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact mul_neg_of_pos_of_neg (a1 c1) (b2 c2)
      · exact mul_neg_of_neg_of_pos (a2 c1) (b1 c2)
    have h7 : s i / 2 ≤ s (i + 1) / 2 := by omega
    refine ⟨lt_of_le_of_ne h7 fun hc => ?_, h6⟩
    change s i / 2 = s (i + 1) / 2 at hc
    rw [hc] at h6
    exact absurd h6 (not_lt.mpr (mul_self_nonneg _))
lemma grow_N42a (g : ℕ → ℕ) (p : ℕ) (h : ∀ i, i + 1 < p → g i < g (i + 1)) :
    ∀ d i, i + d < p → g i + d ≤ g (i + d) := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := h (i + d) (by omega)
    rw [show i + (d + 1) = i + d + 1 by ring]
    omega
theorem row_count {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ)
    (h : RowSys u M p) (i : ι) :
    p ≤ rl M i ∧ ((belowS u M i ≤ 1 ∨ aboveS u M i ≤ 1) → p + 1 ≤ rl M i) := by
  have hF := fr_of_row_N42a h i
  obtain ⟨j0, hj0⟩ := h.2.2.2.2.1 i
  have hne : Nonempty {j // M i j ≠ 0} := ⟨⟨j0, hj0⟩⟩
  obtain ⟨ν, hν⟩ := enu_exists_N42a _ hF.1
  have h1 := supp_card_N42a (fun k : {j // M i j ≠ 0} => M i k) (fun k => Or.inr (hF.2.1 k))
    (by simpa using hF.2.2.2.2.1 0 (by have := hF.2.2.2.1; omega))
  have h2 : Fintype.card {j // M i j ≠ 0} = 2 * rl M i := by
    rw [← sub_rl_N42a M i, ← h1.2, ← Finset.card_univ]
    congr 1
    ext k
    simpa using k.2
  have h3 := alt_N42a hν hF.1 (fun k => M i k) ⟨⟨j0, hj0⟩, hj0⟩ p hF.2.2.2.1 hF.2.2.2.2.1
  rw [h2] at h3
  obtain ⟨-, g, h4, h5⟩ := half_N42a (fun k => M i (ν k)) (rl M i) p (fun k _ => hF.2.1 _) h3
  have hp := hF.2.2.2.1
  have h6 : p ≤ rl M i := by
    have a1 := grow_N42a g p (fun i hi => (h5 i hi).1) (p - 1) 0 (by omega)
    have a2 := h4 (0 + (p - 1)) (by omega)
    omega
  refine ⟨h6, fun hs => ?_⟩
  by_contra hcon
  have hl : rl M i = p := by omega
  obtain ⟨a, b, c1, c2, c3⟩ := Lp_lin_N42a hF (by rw [sub_rl_N42a]; omega)
  have hb : b = 0 := c3 (by rw [sub_rl_N42a]; omega)
  have ha : a ≠ 0 := by
    have := Lp_ne_N42a hF ⟨j0, hj0⟩
    rw [c1, hb] at this
    simpa using this
  have hc : cs_N42a (fun j : {j // M i j ≠ 0} => u j) (fun j => M i j) (u i) 1 = 0 := by
    rw [hb] at c2
    simpa [ha] using c2.symm
  have h3p := h.2.2.2.2.2.1
  have key : ∀ e : ℤ, (e = 1 ∨ e = -1) →
      (∃ j, M i j = e ∧ u j < u i) ∧ ∃ j, M i j = e ∧ u i < u j := by
    intro e he
    have hz : cs_N42a (fun j : {j // M i j ≠ 0} => u j) (fun j => M i j) (u i) e = 0 := by
      rcases he with rfl | rfl
      · exact hc
      · rw [← cs_eq_N42a hF, hc]
    have hn : (Finset.univ.filter fun k : {j // M i j ≠ 0} => M i k = e).Nonempty := by
      rw [← Finset.card_pos]
      have := sub_rl_N42a M i
      rcases he with rfl | rfl
      · omega
      · have := h1.1; omega
    unfold cs_N42a at hz
    constructor
    · by_contra hc2
      push Not at hc2
      refine absurd hz (ne_of_lt (Finset.sum_neg (fun k hk => ?_) hn))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact inv_lt_zero.mpr (sub_neg.mpr (lt_of_le_of_ne (hc2 k hk) (hF.2.2.1 k).symm))
    · by_contra hc2
      push Not at hc2
      refine absurd hz (ne_of_gt (Finset.sum_pos (fun k hk => ?_) hn))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact inv_pos.mpr (sub_pos.mpr (lt_of_le_of_ne (hc2 k hk) (hF.2.2.1 k)))
  obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := key 1 (Or.inl rfl)
  obtain ⟨⟨y1, y2, y3⟩, y4, y5, y6⟩ := key (-1) (Or.inr rfl)
  rcases hs with hs | hs
  · refine absurd hs (not_le.mpr (Finset.one_lt_card.mpr ⟨x1, ?_, y1, ?_, ?_⟩))
    · simp [x2, x3]
    · simp [y2, y3]
    · rintro rfl; omega
  · refine absurd hs (not_le.mpr (Finset.one_lt_card.mpr ⟨x4, ?_, y4, ?_, ?_⟩))
    · simp [x5, x6]
    · simp [y5, y6]
    · rintro rfl; omega
end P21
open P21
namespace P23
open Classical Polynomial
lemma one_repeat_N42b (O : ℕ → ℤ) (p : ℕ) (hp : 1 ≤ p) (h1 : ∀ a ≤ p, O a % 2 = 1)
    (h2 : ∀ a < p, -2 ≤ O (a + 1) - O a ∧ O (a + 1) - O a ≤ 2) (h3 : O 0 = 1 ∨ O 0 = -1)
    (h4 : O p = 1 ∨ O p = -1) (g : ℕ → ℕ) (h5 : ∀ i < p, g i < p + 1)
    (h6 : ∀ i, i + 1 < p → g i < g (i + 1) ∧ O (g i) * O (g (i + 1)) < 0) :
    ∃ b, (∀ a ≤ p, O a = 1 ∨ O a = -1) ∧ ∀ a < p, a ≠ b → O (a + 1) = -O a := by
  have hg := grow_N42a g p (fun i hi => (h6 i hi).1)
  have h7 : ∀ i < p, i ≤ g i ∧ g i ≤ i + 1 := by
    intro i hi
    have a1 := hg i 0 (by omega)
    have a2 := hg (p - 1 - i) i (by omega)
    rw [show i + (p - 1 - i) = p - 1 by omega] at a2
    rw [show 0 + i = i by omega] at a1
    have a3 := h5 (p - 1) (by omega)
    omega
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t ≤ p, (∀ i < t, g i = i) ∧ ∀ i < p, t ≤ i → g i = i + 1 := by
    have hex : ∃ t, p ≤ t ∨ g t = t + 1 := ⟨p, Or.inl le_rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun i hi => ?_, fun i hi hti => ?_⟩
    · have a1 := Nat.find_min hex hi
      push Not at a1
      have := h7 i a1.1
      omega
    · rcases Nat.find_spec hex with a1 | a1
      · omega
      · have a2 := hg (i - Nat.find hex) (Nat.find hex) (by omega)
        rw [show Nat.find hex + (i - Nat.find hex) = i by omega] at a2
        have := h7 i hi
        omega
  have h8 : ∀ a < p, a ≠ t → a + 1 ≠ t → (O a = 1 ∨ O a = -1) ∧ O (a + 1) = -O a := by
    intro a ha b1 b2
    have h9 : O a * O (a + 1) < 0 := by
      rcases Nat.lt_or_ge a t with c | c
      · have := (h6 a (by omega)).2
        rwa [ht2 a c, ht2 (a + 1) (by omega)] at this
      · have := (h6 (a - 1) (by omega)).2
        rwa [ht3 (a - 1) (by omega) (by omega), ht3 (a - 1 + 1) (by omega) (by omega),
          show a - 1 + 1 = a by omega] at this
    have c1 := h1 a (by omega)
    have c2 := h1 (a + 1) (by omega)
    have c3 := h2 a ha
    rcases mul_neg_iff.mp h9 with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> omega
  have h9 : ∀ a ≤ p, a ≠ t → O a = 1 ∨ O a = -1 := by
    intro a ha hat
    by_cases c1 : a = 0
    · subst c1; exact h3
    by_cases c2 : a = p
    · subst c2; exact h4
    by_cases c3 : a + 1 = t
    · have := h8 (a - 1) (by omega) (by omega) (by omega)
      rw [show a - 1 + 1 = a by omega] at this
      omega
    · exact (h8 a (by omega) hat c3).1
  have h10 : O t = 1 ∨ O t = -1 := by
    by_cases c1 : t = 0
    · subst c1; exact h3
    by_cases c2 : t = p
    · subst c2; exact h4
    have d1 := h9 (t - 1) (by omega) (by omega)
    have d2 := h9 (t + 1) (by omega) (by omega)
    have d3 := h2 (t - 1) (by omega)
    have d4 := h2 t (by omega)
    have d5 := (h6 (t - 1) (by omega)).2
    rw [ht2 (t - 1) (by omega), ht3 (t - 1 + 1) (by omega) (by omega),
      show t - 1 + 1 = t by omega] at d5
    rw [show t - 1 + 1 = t by omega] at d3
    have d6 := h1 t ht1
    rcases mul_neg_iff.mp d5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have h11 : ∀ a ≤ p, O a = 1 ∨ O a = -1 := fun a ha => by
    by_cases c : a = t
    · subst c; exact h10
    · exact h9 a ha c
  by_cases c : t ≠ 0 ∧ O (t - 1) = O t
  · refine ⟨t - 1, h11, fun a ha hat => ?_⟩
    by_cases c1 : a = t
    · subst c1
      have d5 := (h6 (a - 1) (by omega)).2
      rw [ht2 (a - 1) (by omega), ht3 (a - 1 + 1) (by omega) (by omega),
        show a - 1 + 1 = a by omega] at d5
      have d1 := h11 (a + 1) (by omega)
      have d2 := h11 a (by omega)
      rcases mul_neg_iff.mp d5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    · exact (h8 a ha c1 (by omega)).2
  · refine ⟨t, h11, fun a ha hat => ?_⟩
    by_cases c1 : a + 1 = t
    · have d1 := h11 (a + 1) (by omega)
      have d2 := h11 a (by omega)
      have d3 : O (t - 1) ≠ O t := fun h => c ⟨by omega, h⟩
      rw [show t - 1 = a by omega, ← c1] at d3
      omega
    · exact (h8 a ha hat c1).2
lemma prod_sign_N42b {κ : Type} (v : κ → Hyperreal) (x : Hyperreal) (A : Finset κ)
    (hx : ∀ j ∈ A, v j ≠ x) :
    0 < (-1 : Hyperreal) ^ (A.filter fun j => x < v j).card * ∏ j ∈ A, (x - v j) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have h1 := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have h2 := hx a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.filter_insert]
    split_ifs with h3
    · rw [Finset.card_insert_of_notMem (by simp [ha]), pow_succ]
      nlinarith [mul_pos h1 (sub_pos.mpr h3)]
    · have h4 : v a < x := lt_of_le_of_ne (not_lt.mp h3) h2
      nlinarith [mul_pos h1 (sub_pos.mpr h4)]
lemma flip_N42b {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) {ν : ℕ → κ} (he : Enu_N42a v ν) (l r : ℕ) (hl : Fintype.card κ = 2 * l)
    (hr : r + 1 < 2 * l) (hs : σ (ν (r + 1)) = -σ (ν r)) :
    0 < (-1 : Hyperreal) ^ r * ((Lp_N42a v σ).eval (v (ν r)) * (Lp_N42a v σ).eval (v (ν (r + 1)))) := by
  have h1 := Lp_node_N42a h (ν r)
  have h2 := Lp_node_N42a h (ν (r + 1))
  have hσ := h.2.1 (ν r)
  rw [hs, neg_neg] at h2
  have h3 := prod_sign_N42b v (v (ν r)) (Finset.univ.filter fun j => σ j = -σ (ν r)) (by
    intro j hj hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := h.1 hc; subst this; omega)
  have h4 := prod_sign_N42b v (v (ν (r + 1))) (Finset.univ.filter fun j => σ j = σ (ν r)) (by
    intro j hj hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := h.1 hc; subst this; omega)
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
    have a1 := enu_filter_N42a he (fun _ => True) (k := r + 1) (by omega)
    simp only [true_and, Finset.filter_true, Finset.card_range] at a1
    suffices hh : ((Finset.univ.filter fun j => σ j = -σ (ν r)).filter
        fun j => v (ν r) < v j).card + ((Finset.univ.filter fun j => σ j = σ (ν r)).filter
        fun j => v (ν (r + 1)) < v j).card +
        (Finset.univ.filter fun j => v j < v (ν (r + 1))).card = Fintype.card κ by omega
    rw [← Finset.card_univ (α := κ), Finset.card_eq_sum_ones (Finset.univ : Finset κ),
      Finset.filter_filter, Finset.filter_filter, Finset.card_filter, Finset.card_filter,
      Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨k, hk, rfl⟩ := he.2 j
    simp only [enu_lt_N42a he (show r < Fintype.card κ by omega) hk,
      enu_lt_N42a he (show r + 1 < Fintype.card κ by omega) hk,
      enu_lt_N42a he hk (show r + 1 < Fintype.card κ by omega)]
    have b1 := h.2.1 (ν k)
    rcases Nat.lt_trichotomy k (r + 1) with c | c | c
    · have c1 : ¬ r < k := by omega
      have c2 : ¬ r + 1 < k := by omega
      simp [c, c1, c2]
    · subst c
      simp [hs]
    · have c1 : r < k := by omega
      have c2 : ¬ k < r + 1 := by omega
      by_cases c3 : σ (ν k) = σ (ν r)
      · have c4 : σ (ν k) ≠ -σ (ν r) := by omega
        simp [c, c1, c2, c3]; omega
      · have c4 : σ (ν k) = -σ (ν r) := by omega
        simp [c, c1, c2, c4]; omega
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
lemma root_N42b {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z : Hyperreal} {p : ℕ}
    (h : FR_N42a v σ z p) (hl : (Finset.univ.filter fun j => σ j = 1).card = p + 1) (e : ℤ)
    (he : e = 1 ∨ e = -1) (hab : ∀ j, σ j = e → z < v j) :
    ∃ c B : Hyperreal, c < 0 ∧ B ≠ 0 ∧ (∀ w, (Lp_N42a v σ).eval w = B * (1 + c * (w - z))) ∧
      ∀ j, σ j = e → 1 + c * (v j - z) < 0 := by
  have hp := h.2.2.2.1
  have h0 := supp_card_N42a σ (fun k => Or.inr (h.2.1 k)) (by simpa using h.2.2.2.2.1 0 (by omega))
  obtain ⟨a, b, c1, c2, -⟩ := Lp_lin_N42a h hl.le
  have hc : cs_N42a v σ z e = cs_N42a v σ z 1 := by
    rcases he with rfl | rfl
    · rfl
    · exact (cs_eq_N42a h).symm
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
  have := Lp_ne_N42a h j
  rw [h3, hcon, zero_mul] at this
  exact this rfl
lemma tau_even_N42b (k : ℕ) : tauA (2 * k + 2) = -(-1) ^ k := by
  unfold tauA
  rw [show (2 * k + 2 + 1) / 2 = k + 1 by omega, pow_succ]; ring
lemma tau_odd_N42b (k : ℕ) : tauA (2 * k + 1) = -(-1) ^ k := by
  unfold tauA
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ]; ring
lemma pattern_N42b (σ : ℕ → ℤ) (p : ℕ) (hp : 1 ≤ p) (hσ : ∀ k < 2 * (p + 1), σ k = 1 ∨ σ k = -1)
    (hO : ∀ a ≤ p, ∑ h ∈ Finset.range (2 * a + 1), σ h = 1 ∨
      ∑ h ∈ Finset.range (2 * a + 1), σ h = -1)
    (hlast : ∑ h ∈ Finset.range (2 * (p + 1)), σ h = 0) (b0 : Prop)
    (halt : ∀ a < p, (b0 → a ≠ 0) → ∑ h ∈ Finset.range (2 * (a + 1) + 1), σ h =
      -∑ h ∈ Finset.range (2 * a + 1), σ h)
    (hb0 : b0 → ∑ h ∈ Finset.range 3, σ h = σ 0 ∧ σ 1 = σ 0) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ k < 2 * (p + 1),
      σ k = c * (if ¬ b0 then tauA k else tauB k) := by
  have hst : ∀ a, ∑ h ∈ Finset.range (2 * (a + 1) + 1), σ h =
      ∑ h ∈ Finset.range (2 * a + 1), σ h + σ (2 * a + 1) + σ (2 * a + 2) := by
    intro a
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have hl2 : ∑ h ∈ Finset.range (2 * p + 1), σ h + σ (2 * p + 1) = 0 := by
    rw [← hlast, show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Finset.sum_range_succ _ (2 * p + 1)]
  have h0 := hσ 0 (by omega)
  by_cases hb : b0
  · obtain ⟨h1, h2⟩ := hb0 hb
    have hcl : ∀ a, 1 ≤ a → a ≤ p → ∑ h ∈ Finset.range (2 * a + 1), σ h = -σ 0 * (-1) ^ a := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => intro _; simpa using h1
      | succ a ha ih =>
        intro hap
        rw [halt a (by omega) (fun _ => by omega), ih (by omega), pow_succ]; ring
    refine ⟨-σ 0, by omega, fun k hk => ?_⟩
    simp only [hb, not_true_eq_false, ite_false]
    have h3 : σ 2 = -σ 0 := by
      have := hst 0
      simp only [mul_zero, zero_add, mul_one, Finset.sum_range_one] at this
      rw [show 2 + 1 = 3 from rfl] at this
      omega
    rcases Nat.lt_or_ge k 3 with h4 | h4
    · interval_cases k
      · simp [tauB, tauA]
      · simp [tauB, tauA, h2]
      · simp [tauB, tauA, h3]
    have h5 : tauB k = tauA k := by
      unfold tauB; rw [ite_eq_right (by omega)]
    rw [h5]
    obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 ∨ k = 2 * a + 2 := ⟨(k - 1) / 2, by omega⟩
    have h6 : 1 ≤ a := by omega
    have h7 : tauA k = -(-1) ^ a := by
      rcases ha with rfl | rfl
      · exact tau_odd_N42b a
      · exact tau_even_N42b a
    have h8 := hcl a h6 (by omega)
    have h9 := hO a (by omega)
    rw [h7, show -σ 0 * -(-1) ^ a = -(-σ 0 * (-1) ^ a) by ring, ← h8]
    by_cases hap : a = p
    · subst hap
      rcases ha with rfl | rfl <;> omega
    · have a1 := halt a (by omega) (fun _ => by omega)
      have a2 := hst a
      have a3 := hσ (2 * a + 1) (by omega)
      have a4 := hσ (2 * a + 2) (by omega)
      rcases ha with rfl | rfl <;> omega
  · have hcl : ∀ a ≤ p, ∑ h ∈ Finset.range (2 * a + 1), σ h = σ 0 * (-1) ^ a := by
      intro a
      induction a with
      | zero => intro _; simp
      | succ a ih =>
        intro hap
        rw [halt a (by omega) (fun h => absurd h hb), ih (by omega), pow_succ]; ring
    refine ⟨σ 0, h0, fun k hk => ?_⟩
    simp only [hb, not_false_eq_true, ite_true]
    rcases Nat.eq_zero_or_pos k with h4 | h4
    · subst h4; simp [tauA]
    obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 ∨ k = 2 * a + 2 := ⟨(k - 1) / 2, by omega⟩
    have h7 : tauA k = -(-1) ^ a := by
      rcases ha with rfl | rfl
      · exact tau_odd_N42b a
      · exact tau_even_N42b a
    have h8 := hcl a (by omega)
    have h9 := hO a (by omega)
    rw [h7, show σ 0 * -(-1) ^ a = -(σ 0 * (-1) ^ a) by ring, ← h8]
    by_cases hap : a = p
    · subst hap
      rcases ha with rfl | rfl <;> omega
    · have a1 := halt a (by omega) (fun h => absurd h hb)
      have a2 := hst a
      have a3 := hσ (2 * a + 1) (by omega)
      have a4 := hσ (2 * a + 2) (by omega)
      rcases ha with rfl | rfl <;> omega
theorem row_shape {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ)
    (h : RowSys u M p) (i : ι) (hb : belowS u M i ≤ 1) (hl : rl M i = p + 1) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ j, M i j ≠ 0 →
      M i j = c * (if belowS u M i = 0 then tauA (rk u M i j) else tauB (rk u M i j)) := by
  have hF := fr_of_row_N42a h i
  obtain ⟨j0, hj0⟩ := h.2.2.2.2.1 i
  have hne : Nonempty {j // M i j ≠ 0} := ⟨⟨j0, hj0⟩⟩
  obtain ⟨ν, hν⟩ := enu_exists_N42a _ hF.1
  have hp := hF.2.2.2.1
  have h1 := supp_card_N42a (fun k : {j // M i j ≠ 0} => M i k) (fun k => Or.inr (hF.2.1 k))
    (by simpa using hF.2.2.2.2.1 0 (by omega))
  have h2 : Fintype.card {j // M i j ≠ 0} = 2 * (p + 1) := by
    rw [← hl, ← sub_rl_N42a M i, ← h1.2, ← Finset.card_univ]
    congr 1
    ext k
    simpa using k.2
  have hl' : (Finset.univ.filter fun k : {j // M i j ≠ 0} => M i k = 1).card = p + 1 := by
    rw [sub_rl_N42a, hl]
  have h3 := alt_N42a hν hF.1 (fun k => M i k) ⟨⟨j0, hj0⟩, hj0⟩ p hp hF.2.2.2.2.1
  rw [h2] at h3
  have hσ : ∀ k < 2 * (p + 1), M i (ν k) = 1 ∨ M i (ν k) = -1 := fun k _ => hF.2.1 (ν k)
  obtain ⟨hodd, g, h4, h5⟩ := half_N42a (fun k => M i (ν k)) (p + 1) p hσ h3
  have hrk : ∀ k < 2 * (p + 1), rk u M i (ν k) = k := by
    intro k hk
    have a1 := enu_filter_N42a hν (fun _ => True) (k := k) (by omega)
    simp only [true_and, Finset.filter_true, Finset.card_range] at a1
    have a2 := sub_card_N42a (M i) fun j => u j < u (ν k)
    have a3 := a2.symm.trans a1
    unfold rk
    convert a3
  have hbel : belowS u M i = (Finset.univ.filter fun k : {j // M i j ≠ 0} => u k < u i).card :=
    (sub_card_N42a (M i) fun j => u j < u i).symm
  have hab : ∀ k, 1 ≤ k → k < 2 * (p + 1) → u i < u (ν k) := by
    intro k hk1 hk
    refine lt_of_le_of_ne (not_lt.mp fun hc => ?_) (hF.2.2.1 (ν k)).symm
    have h01 := hν.1 0 k (by omega) (by omega)
    have : 1 < (Finset.univ.filter fun k : {j // M i j ≠ 0} => u k < u i).card :=
      Finset.one_lt_card.mpr ⟨ν 0, by simpa using h01.trans hc, ν k, by simpa using hc,
        fun hh => by have := enu_inj_N42a hν (by omega) (by omega) hh; omega⟩
    omega
  have hz : ∑ h ∈ Finset.range (2 * (p + 1)), M i (ν h) = 0 := by
    have a1 := psum_enu_N42a hν (fun k => M i k) (k := 2 * p + 1) (by omega)
    have a2 : psum (fun j : {j // M i j ≠ 0} => u j) (fun k => ((M i k : ℤ) : Hyperreal))
        (ν (2 * p + 1)) = 0 := by
      have a3 := hF.2.2.2.2.1 0 (by omega)
      simp only [pow_zero, mul_one] at a3
      rw [← a3]
      unfold psum
      rw [Finset.filter_true_of_mem]
      intro j _
      obtain ⟨k, hk, rfl⟩ := hν.2 j
      exact not_lt.mp fun hc => by have := (enu_lt_N42a hν (by omega) hk).mp hc; omega
    rw [a2] at a1
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring]
    exact_mod_cast a1.symm
  have hst : ∀ a, ∑ h ∈ Finset.range (2 * (a + 1) + 1), M i (ν h) =
      ∑ h ∈ Finset.range (2 * a + 1), M i (ν h) + M i (ν (2 * a + 1)) + M i (ν (2 * a + 2)) := by
    intro a
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have hl2 : ∑ h ∈ Finset.range (2 * p + 1), M i (ν h) + M i (ν (2 * p + 1)) = 0 := by
    have := hz
    rwa [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Finset.sum_range_succ _ (2 * p + 1)] at this
  obtain ⟨b, h6, h7⟩ := one_repeat_N42b (fun a => ∑ h ∈ Finset.range (2 * a + 1), M i (ν h)) p hp
    (fun a ha => hodd a (by omega))
    (fun a ha => by
      have a1 := hst a
      have a3 := hσ (2 * a + 1) (by omega)
      have a4 := hσ (2 * a + 2) (by omega)
      simp only [a1]
      omega)
    (by simpa using hσ 0 (by omega))
    (by have := hσ (2 * p + 1) (by omega); omega) g h4 h5
  have hrep : ∀ a < p, ¬ (∑ h ∈ Finset.range (2 * (a + 1) + 1), M i (ν h) =
      -∑ h ∈ Finset.range (2 * a + 1), M i (ν h)) →
      (Lp_N42a (fun j : {j // M i j ≠ 0} => u j) (fun j => M i j)).eval (u (ν (2 * a + 1))) *
      (Lp_N42a (fun j : {j // M i j ≠ 0} => u j) (fun j => M i j)).eval (u (ν (2 * a + 2))) < 0 := by
    intro a ha hn
    have a1 := hst a
    have a3 := hσ (2 * a + 1) (by omega)
    have a4 := hσ (2 * a + 2) (by omega)
    have a5 := h6 a (by omega)
    have a6 := h6 (a + 1) (by omega)
    have a7 := flip_N42b hF hν (p + 1) (2 * a + 1) h2 (by omega) (by
      change M i (ν (2 * a + 2)) = -M i (ν (2 * a + 1)); omega)
    have a8 : (-1 : Hyperreal) ^ (2 * a + 1) = -1 := Odd.neg_one_pow ⟨a, rfl⟩
    rw [a8] at a7
    simp only [show 2 * a + 1 + 1 = 2 * a + 2 by ring] at a7
    linarith
  have hgoal : ∀ b0 : Prop, (b0 ↔ belowS u M i ≠ 0) →
      (∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ k < 2 * (p + 1),
        M i (ν k) = c * (if ¬ b0 then tauA k else tauB k)) →
      ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ j, M i j ≠ 0 →
        M i j = c * (if belowS u M i = 0 then tauA (rk u M i j) else tauB (rk u M i j)) := by
    rintro b0 hb0 ⟨c, hc, hc2⟩
    refine ⟨c, hc, fun j hj => ?_⟩
    obtain ⟨k, hk, hkj⟩ := hν.2 ⟨j, hj⟩
    have a1 := hc2 k (by omega)
    have a2 := hrk k (by omega)
    rw [hkj] at a1 a2
    simp only at a1 a2
    rw [a2, a1]
    by_cases h0 : belowS u M i = 0 <;> simp [hb0, h0]
  by_cases h0 : belowS u M i = 0
  ·
    have hall : ∀ k : {j // M i j ≠ 0}, u i < u k := by
      intro k
      refine lt_of_le_of_ne (not_lt.mp fun hc => ?_) (hF.2.2.1 k).symm
      rw [hbel, Finset.card_eq_zero] at h0
      have : k ∈ (Finset.univ.filter fun k : {j // M i j ≠ 0} => u k < u i) := by simpa using hc
      rw [h0] at this
      simp at this
    obtain ⟨c, B, r1, r2, r3, r4⟩ := root_N42b hF hl' 1 (Or.inl rfl) fun j _ => hall j
    obtain ⟨c', B', r1', r2', r3', r4'⟩ := root_N42b hF hl' (-1) (Or.inr rfl) fun j _ => hall j
    have hsame : ∀ k : {j // M i j ≠ 0}, 1 + c * (u k - u i) < 0 := by
      obtain ⟨jp, hjp⟩ : (Finset.univ.filter fun k : {j // M i j ≠ 0} => M i k = 1).Nonempty := by
        rw [← Finset.card_pos]; omega
      have hB : B' = B := by
        have q1 := r3 (u i)
        have q2 := r3' (u i)
        rw [q1] at q2
        simpa using q2.symm
      have hcc : c' = c := by
        have q1 := r3 (u i + 1)
        have q2 := r3' (u i + 1)
        rw [q1, hB] at q2
        have q3 := mul_left_cancel₀ r2 q2
        linarith
      rw [hcc] at r4'
      intro k
      rcases hF.2.1 k with q | q
      · exact r4 k q
      · exact r4' k q
    have hnf : ∀ a < p, ∑ h ∈ Finset.range (2 * (a + 1) + 1), M i (ν h) =
        -∑ h ∈ Finset.range (2 * a + 1), M i (ν h) := by
      intro a ha
      by_contra hn
      have q1 := hrep a ha hn
      rw [r3, r3] at q1
      have q2 := mul_pos_of_neg_of_neg (hsame (ν (2 * a + 1))) (hsame (ν (2 * a + 2)))
      nlinarith [mul_pos (mul_self_pos.mpr r2) q2]
    refine hgoal False (by simp [h0]) ?_
    exact pattern_N42b (fun k => M i (ν k)) p hp hσ h6 hz False (fun a ha _ => hnf a ha)
      (fun hh => hh.elim)
  ·
    have hlow : u (ν 0) < u i := by
      have : (Finset.univ.filter fun k : {j // M i j ≠ 0} => u k < u i).Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨k, hk⟩ := this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨q, hq, rfl⟩ := hν.2 k
      rcases Nat.eq_zero_or_pos q with q0 | q0
      · subst q0; exact hk
      · exact absurd hk (not_lt.mpr (hab q q0 (by omega)).le)
    have s0 := hσ 0 (by omega)
    have s1 := hσ 1 (by omega)
    have hs : M i (ν 1) = M i (ν 0) := by
      by_contra hn
      have q0 : M i (ν (0 + 1)) = -M i (ν 0) := by simp only [zero_add]; omega
      have q1 := flip_N42b hF hν (p + 1) 0 h2 (by omega) q0
      obtain ⟨c, B, r1, r2, r3, r4⟩ := root_N42b hF hl' (M i (ν 1)) s1 (by
        intro j hj
        obtain ⟨q, hq, rfl⟩ := hν.2 j
        rcases Nat.eq_zero_or_pos q with q3 | q3
        · subst q3; exact absurd hj.symm hn
        · exact hab q q3 (by omega))
      rw [r3, r3] at q1
      have q4 := r4 (ν 1) rfl
      have q5 : 0 < 1 + c * (u (ν 0) - u i) := by
        nlinarith [mul_pos_of_neg_of_neg r1 (sub_neg.mpr hlow)]
      simp only [zero_add, pow_zero, one_mul] at q1
      nlinarith [mul_pos (mul_self_pos.mpr r2) (mul_pos q5 (neg_pos.mpr q4))]
    have h31 : ∑ h ∈ Finset.range 3, M i (ν h) = M i (ν 0) := by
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
    refine hgoal True (by simp [h0]) ?_
    exact pattern_N42b (fun k => M i (ν k)) p hp hσ h6 hz True
      (fun a ha q => h7 a ha (by rw [hb0]; exact q trivial)) (fun _ => ⟨h31, hs⟩)
end P23
open P23
namespace P25
open Classical Polynomial
lemma refl_sys_N42c {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) : RowSys (fun j => -u j) M p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a b hab => h1 (neg_injective hab), h2, h3, h4, h5, h6, fun a ha i => ?_, fun i => ?_⟩
  · have h9 : ∑ j, (M i j : Hyperreal) * (-u j) ^ a =
        (-1) ^ a * ∑ j, (M i j : Hyperreal) * u j ^ a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow]; ring
    rw [h9, h7 a ha i, mul_zero]
  · have h9 : ∑ j, (M i j : Hyperreal) / (-u i - -u j) =
        -∑ j, (M i j : Hyperreal) / (u i - u j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show -u i - -u j = -(u i - u j) by ring, div_neg]
    rw [h9, h8 i, neg_zero]
lemma refl_below_N42c {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (i : ι) :
    belowS (fun j => -u j) M i = aboveS u M i := by
  unfold belowS aboveS
  congr 1
  ext j
  simp
lemma supp_of_sys_N42c {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) (i : ι) : (Finset.univ.filter fun j => M i j ≠ 0).card = 2 * rl M i :=
  (supp_card_N42a (M i) (h.2.2.2.1 i)
    (by simpa using h.2.2.2.2.2.2.1 0 (by have := h.2.2.2.2.2.1; omega) i)).2
lemma refl_rk_N42c {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) (i j : ι) (hj : M i j ≠ 0) :
    rk (fun j => -u j) M i j + rk u M i j + 1 = 2 * rl M i := by
  rw [← supp_of_sys_N42c h i]
  have h1 : (Finset.univ.filter fun k => k = j).card = 1 :=
    Finset.card_eq_one.mpr ⟨j, by ext; simp⟩
  rw [← h1]
  unfold rk
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst hk; simp [hj]
  · by_cases h2 : M i k = 0
    · simp [h2, hk]
    · rcases lt_or_gt_of_ne (fun hc => hk (h.1 hc)) with h3 | h3
      · simp [h2, hk, h3, h3.le]
      · simp [h2, hk, h3, h3.le]
lemma tau_refl_N42c (p r : ℕ) (hr : r ≤ 2 * p + 1) :
    tauA (2 * p + 1 - r) = (-1) ^ (p + 1) * tauA r := by
  unfold tauA
  rw [← pow_add]
  have h1 : (2 * p + 1 - r + 1) / 2 + 2 * ((r + 1) / 2) = p + 1 + (r + 1) / 2 := by omega
  rw [← h1, pow_add, Even.neg_one_pow (n := 2 * ((r + 1) / 2)) ⟨(r + 1) / 2, by ring⟩, mul_one]
lemma two_ext_N42c {κ : Type} [Fintype κ] {v : κ → Hyperreal} {σ : κ → ℤ} {z z' : Hyperreal}
    {p : ℕ} (h : FR_N42a v σ z p) (h' : FR_N42a v σ z' p) (hz : z ≠ z')
    (hl : (Finset.univ.filter fun j => σ j = 1).card = p + 1) (s : Hyperreal)
    (hs : ∀ k m, 0 < s * ((z - v k) * (z' - v m))) : False := by
  have hp := h.2.2.2.1
  obtain ⟨a, b, c1, c2, -⟩ := Lp_lin_N42a h hl.le
  obtain ⟨a', b', c1', c2', -⟩ := Lp_lin_N42a h' hl.le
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
    have := Lp_ne_N42a h k0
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
lemma ext_shape_N42c {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) (i : ι) (hl : rl M i = p + 1)
    (hi : (∀ j, M i j ≠ 0 → u i < u j) ∨ (∀ j, M i j ≠ 0 → u j < u i)) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ j, M i j ≠ 0 → M i j = c * tauA (rk u M i j) := by
  rcases hi with hi | hi
  · have hb : belowS u M i = 0 := by
      unfold belowS
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ hj => lt_asymm hj.2 (hi j hj.1)
    obtain ⟨c, hc, hc2⟩ := row_shape u M p h i (by omega) hl
    exact ⟨c, hc, fun j hj => by rw [hc2 j hj, hb]; simp⟩
  · have hb : belowS (fun j => -u j) M i = 0 := by
      rw [refl_below_N42c]
      unfold aboveS
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ hj => lt_asymm hj.2 (hi j hj.1)
    obtain ⟨c, hc, hc2⟩ := row_shape _ M p (refl_sys_N42c h) i (by omega) hl
    refine ⟨c * (-1) ^ (p + 1), ?_, fun j hj => ?_⟩
    · rcases neg_one_pow_eq_or ℤ (p + 1) with q | q <;> rw [q] <;> omega
    · have h1 := refl_rk_N42c h i j hj
      rw [hc2 j hj, hb, mul_assoc, ← tau_refl_N42c p _ (by omega)]
      simp only [ite_true]
      rw [show rk (fun j => -u j) M i j = 2 * p + 1 - rk u M i j by omega]
theorem row_exterior {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ)
    (h : RowSys u M p) (i k : ι) (hik : i ≠ k) (hli : rl M i = p + 1) (hlk : rl M k = p + 1)
    (hsupp : ∀ j, M i j ≠ 0 ↔ M k j ≠ 0)
    (hi : (∀ j, M i j ≠ 0 → u i < u j) ∨ (∀ j, M i j ≠ 0 → u j < u i))
    (hk : (∀ j, M k j ≠ 0 → u k < u j) ∨ (∀ j, M k j ≠ 0 → u j < u k)) : False := by
  obtain ⟨c, hc, hc2⟩ := ext_shape_N42c h i hli hi
  obtain ⟨d, hd, hd2⟩ := ext_shape_N42c h k hlk hk
  have hrk : ∀ j, rk u M k j = rk u M i j := by
    intro j
    unfold rk
    congr 1
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsupp j']
  have hprop : ∀ j, M i j = c * d * M k j := by
    intro j
    by_cases hj : M i j = 0
    · have : M k j = 0 := by
        by_contra hh; exact (hsupp j).mpr hh hj
      rw [hj, this, mul_zero]
    · rw [hc2 j hj, hd2 j ((hsupp j).mp hj), hrk]
      rcases hd with rfl | rfl <;> ring
  have hF := fr_of_row_N42a h i
  have hF' : FR_N42a (fun j : {j // M i j ≠ 0} => u j) (fun j => M i j) (u k) p := by
    refine ⟨hF.1, hF.2.1, fun j hj => ?_, hF.2.2.2.1, hF.2.2.2.2.1, ?_⟩
    · exact (hsupp j).mp j.2 (by rw [h.1 hj]; exact h.2.2.1 k)
    · rw [sub_sum_N42a (M i) (fun j => (M i j : Hyperreal) / (u k - u j)) fun j hj => by simp [hj]]
      have h1 := h.2.2.2.2.2.2.2 k
      have h2 : ∑ j, (M i j : Hyperreal) / (u k - u j) =
          ((c * d : ℤ) : Hyperreal) * ∑ j, (M k j : Hyperreal) / (u k - u j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hprop j]; push_cast; ring
      rw [h2, h1, mul_zero]
  have hl : (Finset.univ.filter fun k : {j // M i j ≠ 0} => M i k = 1).card = p + 1 := by
    rw [sub_rl_N42a, hli]
  have hne : u i ≠ u k := fun hh => hik (h.1 hh)
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · refine two_ext_N42c hF hF' hne hl 1 fun x y => ?_
    have a1 := hi x x.2
    have a2 := hk y ((hsupp y).mp y.2)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
  · refine two_ext_N42c hF hF' hne hl (-1) fun x y => ?_
    have a1 := hi x x.2
    have a2 := hk y ((hsupp y).mp y.2)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
  · refine two_ext_N42c hF hF' hne hl (-1) fun x y => ?_
    have a1 := hi x x.2
    have a2 := hk y ((hsupp y).mp y.2)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
  · refine two_ext_N42c hF hF' hne hl 1 fun x y => ?_
    have a1 := hi x x.2
    have a2 := hk y ((hsupp y).mp y.2)
    nlinarith [mul_pos (sub_pos.mpr a1) (sub_pos.mpr a2)]
end P25
open P25
namespace P27
open Classical Polynomial
def Tt_N42d (r : ℕ) : ℤ := if r % 4 = 1 then 1 else if r % 4 = 3 then -1 else 0
def Tb_N42d (r : ℕ) : ℤ := if r = 1 then -1 else if r = 2 then -2 else Tt_N42d r
lemma tauA_eq_N42d (r : ℕ) : tauA r = if r % 4 = 0 ∨ r % 4 = 3 then 1 else -1 := by
  have h1 : tauA r = (-1) ^ ((r + 1) / 2 % 2) := by
    unfold tauA; exact neg_one_pow_eq_pow_mod_two _
  rw [h1]
  split_ifs with h
  · rw [show (r + 1) / 2 % 2 = 0 by omega, pow_zero]
  · rw [show (r + 1) / 2 % 2 = 1 by omega, pow_one]
lemma Tt_succ_N42d (r : ℕ) : Tt_N42d (r + 1) = Tt_N42d r + tauA r := by
  rw [tauA_eq_N42d]
  unfold Tt_N42d
  split_ifs <;> omega
lemma Tb_succ_N42d (r : ℕ) : Tb_N42d (r + 1) = Tb_N42d r + tauB r := by
  unfold Tb_N42d tauB
  rw [Tt_succ_N42d, tauA_eq_N42d]
  unfold Tt_N42d
  split_ifs <;> omega
def Pt_N42d (i a k : ℕ) : ℤ :=
  if k = i ∨ k = a then 0
  else if i = 0 then tauA (k - (if i < k then 1 else 0) - (if a < k then 1 else 0))
  else tauB (k - (if i < k then 1 else 0) - (if a < k then 1 else 0))
lemma sumA_N42d (a : ℕ) (ha : 1 ≤ a) (k : ℕ) :
    ∑ h ∈ Finset.range (k + 1), Pt_N42d 0 a h = Tt_N42d (k - if a ≤ k then 1 else 0) := by
  induction k with
  | zero => simp [Pt_N42d, Tt_N42d]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold Pt_N42d
    simp only [ite_true]
    rcases Nat.lt_trichotomy a (k + 1) with h | h | h
    · rw [ite_eq_left (show a ≤ k by omega), ite_eq_right (show ¬ (k + 1 = 0 ∨ k + 1 = a) by omega),
        ite_eq_left (show 0 < k + 1 by omega), ite_eq_left h, ite_eq_left (show a ≤ k + 1 by omega),
        show k + 1 - 1 - 1 = k - 1 by omega, ← Tt_succ_N42d]
      congr 1; omega
    · rw [ite_eq_right (show ¬ a ≤ k by omega), ite_eq_left (show (k + 1 = 0 ∨ k + 1 = a) by omega),
        ite_eq_left (show a ≤ k + 1 by omega), add_zero]
      rfl
    · rw [ite_eq_right (show ¬ a ≤ k by omega), ite_eq_right (show ¬ (k + 1 = 0 ∨ k + 1 = a) by omega),
        ite_eq_left (show 0 < k + 1 by omega), ite_eq_right (show ¬ a < k + 1 by omega),
        ite_eq_right (show ¬ a ≤ k + 1 by omega), show k + 1 - 1 - 0 = k by omega, Nat.sub_zero, Nat.sub_zero,
        ← Tt_succ_N42d]
lemma sumB_N42d (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (hk : 1 ≤ k) :
    ∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h = Tb_N42d (k - if b ≤ k then 1 else 0) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : ¬ b ≤ 1 := by omega
    have h2 : ¬ (0 = b) := by omega
    simp [Finset.sum_range_succ, Pt_N42d, Tb_N42d, tauB, tauA, h1, h2]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih]
    unfold Pt_N42d
    rw [ite_eq_right (show ¬ (1 = 0) by omega)]
    rcases Nat.lt_trichotomy b (k + 1) with h | h | h
    · rw [ite_eq_left (show b ≤ k by omega), ite_eq_right (show ¬ (k + 1 = 1 ∨ k + 1 = b) by omega),
        ite_eq_left (show 1 < k + 1 by omega), ite_eq_left h, ite_eq_left (show b ≤ k + 1 by omega),
        show k + 1 - 1 - 1 = k - 1 by omega, ← Tb_succ_N42d]
      congr 1; omega
    · rw [ite_eq_right (show ¬ b ≤ k by omega), ite_eq_left (show (k + 1 = 1 ∨ k + 1 = b) by omega),
        ite_eq_left (show b ≤ k + 1 by omega), add_zero]
      rfl
    · rw [ite_eq_right (show ¬ b ≤ k by omega), ite_eq_right (show ¬ (k + 1 = 1 ∨ k + 1 = b) by omega),
        ite_eq_left (show 1 < k + 1 by omega), ite_eq_right (show ¬ b < k + 1 by omega),
        ite_eq_right (show ¬ b ≤ k + 1 by omega), show k + 1 - 1 - 0 = k by omega, Nat.sub_zero, Nat.sub_zero,
        ← Tb_succ_N42d]
def Om_N42d {ι : Type} [Fintype ι] (M : ι → ι → ℤ) (ν : ℕ → ι) (i a : ℕ) : Prop :=
  ∀ k < Fintype.card ι, M (ν i) (ν k) ≠ 0 ↔ (k ≠ i ∧ k ≠ a)
lemma range_card_N42d (i a k : ℕ) (hia : i < a) :
    ((Finset.range k).filter fun h => h ≠ i ∧ h ≠ a).card =
      k - (if i < k then 1 else 0) - (if a < k then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : k ≠ i ∧ k ≠ a
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), ih]
      split_ifs <;> omega
    · rw [ite_eq_right h, ih]
      split_ifs <;> omega
lemma row_pat_N42d {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) {ν : ℕ → ι} (hν : Enu_N42a u ν) (i a : ℕ) (hi : i ≤ 1) (hia : i < a)
    (hc : 1 < Fintype.card ι) (hO : Om_N42d M ν i a) (hl : rl M (ν i) = p + 1) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ k < Fintype.card ι, M (ν i) (ν k) = c * Pt_N42d i a k := by
  have hrk : ∀ k < Fintype.card ι, rk u M (ν i) (ν k) =
      k - (if i < k then 1 else 0) - (if a < k then 1 else 0) := by
    intro k hk
    have h1 := enu_filter_N42a hν (fun j => M (ν i) j ≠ 0) hk
    have h2 : rk u M (ν i) (ν k) =
        ((Finset.range k).filter fun h => M (ν i) (ν h) ≠ 0).card := by
      unfold rk; convert h1
    rw [h2, ← range_card_N42d i a k hia]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hq => hO q (by omega)
  have hb : belowS u M (ν i) = i := by
    have h1 : belowS u M (ν i) = rk u M (ν i) (ν i) := rfl
    rw [h1, hrk i (by omega)]
    split_ifs <;> omega
  obtain ⟨c, hc1, hc2⟩ := row_shape u M p h (ν i) (by omega) hl
  refine ⟨c, hc1, fun k hk => ?_⟩
  unfold Pt_N42d
  by_cases h1 : M (ν i) (ν k) = 0
  · have h2 : k = i ∨ k = a := by
      by_contra hh
      push Not at hh
      exact (hO k hk).mpr hh h1
    rw [h1, ite_eq_left h2, mul_zero]
  · have h2 := (hO k hk).mp h1
    rw [ite_eq_right (by omega), hc2 _ h1, hb, hrk k hk]
lemma cmp_N42d {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) {ν : ℕ → ι} (hν : Enu_N42a u ν) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 1 < Fintype.card ι) (hO0 : Om_N42d M ν 0 a) (hO1 : Om_N42d M ν 1 b)
    (hl0 : rl M (ν 0) = p + 1) (hl1 : rl M (ν 1) = p + 1) :
    Alt_N42a (fun k => if k = 0 then 1 else Tt_N42d (k - if a ≤ k then 1 else 0) -
      Tb_N42d (k - if b ≤ k then 1 else 0)) (Fintype.card ι) p := by
  obtain ⟨c, hc1, hc2⟩ := row_pat_N42d h hν 0 a (by omega) (by omega) hc hO0 hl0
  obtain ⟨d, hd1, hd2⟩ := row_pat_N42d h hν 1 b (by omega) (by omega) hc hO1 hl1
  have hp := h.2.2.2.2.2.1
  have hcc : c * c = 1 := by rcases hc1 with rfl | rfl <;> norm_num
  have hdd : d * d = 1 := by rcases hd1 with rfl | rfl <;> norm_num
  have hw : ∀ k < Fintype.card ι, c * M (ν 0) (ν k) - d * M (ν 1) (ν k) =
      Pt_N42d 0 a k - Pt_N42d 1 b k := by
    intro k hk
    rw [hc2 k hk, hd2 k hk, ← mul_assoc, ← mul_assoc, hcc, hdd]; ring
  have h1 := alt_N42a hν h.1 (fun j => c * M (ν 0) j - d * M (ν 1) j)
    ⟨ν 0, by
      have := hw 0 (by omega)
      simp only [this]
      have h2 : ¬ (0 = b) := by omega
      simp [Pt_N42d, tauB, tauA, h2]⟩ p (by omega) (fun e he => by
      have q1 := h.2.2.2.2.2.2.1 e he (ν 0)
      have q2 := h.2.2.2.2.2.2.1 e he (ν 1)
      have q3 : ∑ j, ((c * M (ν 0) j - d * M (ν 1) j : ℤ) : Hyperreal) * u j ^ e =
          (c : Hyperreal) * ∑ j, (M (ν 0) j : Hyperreal) * u j ^ e -
          (d : Hyperreal) * ∑ j, (M (ν 1) j : Hyperreal) * u j ^ e := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [q3, q1, q2]; ring)
  have h2 : ∀ k < Fintype.card ι, ∑ q ∈ Finset.range (k + 1),
      (c * M (ν 0) (ν q) - d * M (ν 1) (ν q)) = if k = 0 then 1 else
        Tt_N42d (k - if a ≤ k then 1 else 0) - Tb_N42d (k - if b ≤ k then 1 else 0) := by
    intro k hk
    rw [Finset.sum_congr rfl fun q hq => hw q (by simp at hq; omega), Finset.sum_sub_distrib,
      sumA_N42d a (by omega)]
    by_cases h3 : k = 0
    · subst h3
      have h4 : ¬ (0 = b) := by omega
      simp [Pt_N42d, tauB, tauA, h4, Tt_N42d]
    · rw [sumB_N42d b hb k (by omega), ite_eq_right h3]
  obtain ⟨s, h3, h4⟩ := h1
  refine ⟨s, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨q1, q2⟩ := h3 i hi
    simp only [h2 _ q1] at q2
    exact ⟨q1, q2⟩
  · obtain ⟨q1, q2⟩ := h4 i hi
    simp only [h2 _ (h3 i (by omega)).1, h2 _ (h3 (i + 1) hi).1] at q2
    exact ⟨q1, q2⟩
lemma rl_end_N42d {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) {ν : ℕ → ι} (hν : Enu_N42a u ν) (hc : Fintype.card ι ≤ 2 * p + 4) (i : ℕ)
    (hi : i ≤ 1) (hic : i < Fintype.card ι) :
    rl M (ν i) = p + 1 ∧ (Finset.univ.filter fun j => M (ν i) j = 0).card + (2 * p + 2) =
      Fintype.card ι := by
  have h1 : belowS u M (ν i) ≤ 1 := by
    have h2 := enu_filter_N42a hν (fun j => M (ν i) j ≠ 0) hic
    have h3 : belowS u M (ν i) =
        ((Finset.range i).filter fun h => M (ν i) (ν h) ≠ 0).card := by
      unfold belowS; convert h2
    have h4 := Finset.card_filter_le (Finset.range i) fun h => M (ν i) (ν h) ≠ 0
    rw [Finset.card_range] at h4
    omega
  have h2 := (row_count u M p h (ν i)).2 (Or.inl h1)
  have h3 := (supp_card_N42a (M (ν i)) (h.2.2.2.1 (ν i))
    (by simpa using h.2.2.2.2.2.2.1 0 (by have := h.2.2.2.2.2.1; omega) (ν i))).2
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun j => M (ν i) j = 0)
  rw [Finset.card_univ] at h4
  have h5 : 0 < (Finset.univ.filter fun j => M (ν i) j = 0).card :=
    Finset.card_pos.mpr ⟨ν i, by simp [h.2.2.1]⟩
  have h6 : (Finset.univ.filter fun j => M (ν i) j = 1).card = rl M (ν i) := rfl
  rw [h6] at h3
  have h7 : (Finset.univ.filter fun j => ¬ M (ν i) j = 0).card = 2 * rl M (ν i) := h3
  omega
theorem row_sys_ne_a {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ)
    (h : RowSys u M p) : Fintype.card ι ≠ 2 * p + 3 := by
  intro hc
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ν, hν⟩ := enu_exists_N42a u h.1
  have hp := h.2.2.2.2.2.1
  have hO : ∀ i ≤ 1, rl M (ν i) = p + 1 ∧ Om_N42d M ν i (Fintype.card ι) := by
    intro i hi
    obtain ⟨h1, h2⟩ := rl_end_N42d h hν (by omega) i hi (by omega)
    refine ⟨h1, fun k hk => ?_⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (show (Finset.univ.filter fun j => M (ν i) j = 0).card = 1 by omega)
    have h3 : ∀ j, M (ν i) j = 0 ↔ j = x := fun j => by
      have := Finset.ext_iff.mp hx j
      simpa using this
    have h4 := (h3 (ν i)).mp (h.2.2.1 _)
    rw [Ne, h3, ← h4]
    constructor
    · exact fun hh => ⟨fun q => hh (by rw [q]), by omega⟩
    · exact fun hh q => hh.1 (enu_inj_N42a hν hk (by omega) q)
  obtain ⟨s, h1, h2⟩ := cmp_N42d h hν (Fintype.card ι) (Fintype.card ι) (by omega) (by omega)
    (by omega) (hO 0 (by omega)).2 (hO 1 le_rfl).2 (hO 0 (by omega)).1 (hO 1 le_rfl).1
  have h3 : ∀ k < Fintype.card ι, (0 : ℤ) ≤ if k = 0 then 1 else
      Tt_N42d (k - if Fintype.card ι ≤ k then 1 else 0) -
      Tb_N42d (k - if Fintype.card ι ≤ k then 1 else 0) := by
    intro k hk
    rw [ite_eq_right (show ¬ Fintype.card ι ≤ k by omega), Nat.sub_zero]
    unfold Tb_N42d Tt_N42d
    split_ifs <;> omega
  exact absurd (h2 0 (by omega)).2 (not_lt.mpr
    (mul_nonneg (h3 _ (h1 0 (by omega)).1) (h3 _ (h1 (0 + 1) (by omega)).1)))
end P27
open P27
namespace P29
open Classical Polynomial
lemma omit_N42e (p a b : ℕ) (hp : 3 ≤ p) (ha : 2 ≤ a) (ha2 : a ≤ 2 * p + 2) (hb : 2 ≤ b)
    (h : Alt_N42a (fun k => if k = 0 then 1 else Tt_N42d (k - if a ≤ k then 1 else 0) -
      Tb_N42d (k - if b ≤ k then 1 else 0)) (2 * p + 4) p) : a ≤ 5 ∧ 2 * p + 1 ≤ b := by
  obtain ⟨s, h1, h2⟩ := h
  set D : ℕ → ℤ := fun k => if k = 0 then 1 else Tt_N42d (k - if a ≤ k then 1 else 0) -
      Tb_N42d (k - if b ≤ k then 1 else 0) with hD
  have hlow : ∀ k ≤ 3, 0 ≤ D k := by
    intro k hk
    simp only [hD]
    unfold Tb_N42d Tt_N42d
    interval_cases k <;> split_ifs <;> omega
  have hhigh : ∀ k, 4 ≤ k → D k ≠ 0 →
      (b ≤ k ∧ k < a ∧ (0 < D k ↔ k / 2 % 2 = 0)) ∨
      (a ≤ k ∧ k < b ∧ (0 < D k ↔ k / 2 % 2 = 1)) := by
    intro k hk hk0
    simp only [hD] at hk0 ⊢
    rw [ite_eq_right (show ¬ k = 0 by omega)] at hk0 ⊢
    by_cases h3 : a ≤ k <;> by_cases h4 : b ≤ k
    · rw [ite_eq_left h3, ite_eq_left h4] at hk0
      refine absurd ?_ hk0
      unfold Tb_N42d
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
    · right
      refine ⟨h3, by omega, ?_⟩
      rw [ite_eq_left h3, ite_eq_right h4]
      unfold Tb_N42d Tt_N42d
      split_ifs <;> omega
    · left
      refine ⟨h4, by omega, ?_⟩
      rw [ite_eq_right h3, ite_eq_left h4]
      unfold Tb_N42d Tt_N42d
      split_ifs <;> omega
    · rw [ite_eq_right h3, ite_eq_right h4] at hk0
      refine absurd ?_ hk0
      unfold Tb_N42d
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have hsgn : ∀ i, i + 1 < p → s i < s (i + 1) ∧ (0 < D (s i) ↔ ¬ 0 < D (s (i + 1))) := by
    intro i hi
    obtain ⟨q1, q2⟩ := h2 i hi
    refine ⟨q1, ?_⟩
    rcases mul_neg_iff.mp q2 with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact ⟨fun _ => not_lt.mpr r2.le, fun _ => r1⟩
    · exact ⟨fun r => absurd r (not_lt.mpr r1.le), fun r => absurd r2 r⟩
  have hpos : ∀ i < p, s i ≤ 3 → 0 < D (s i) := fun i hi h3 =>
    lt_of_le_of_ne (hlow _ h3) (h1 i hi).2.symm
  rcases Nat.lt_or_ge a b with hab | hab
  ·
    have hg := grow_N42a (fun i => if s i ≤ 3 then 1 else s i / 2) p (fun i hi => by
      obtain ⟨q1, q2⟩ := hsgn i hi
      have q3 := hpos i (by omega)
      have q4 := hpos (i + 1) hi
      have q5 := hhigh (s i)
      have q6 := hhigh (s (i + 1))
      have q7 := (h1 i (by omega)).2
      have q8 := (h1 (i + 1) hi).2
      change (if s i ≤ 3 then 1 else s i / 2) < if s (i + 1) ≤ 3 then 1 else s (i + 1) / 2
      have q9 : D (s i) ≠ 0 := q7
      have q10 : D (s (i + 1)) ≠ 0 := q8
      split_ifs <;> omega)
    have g1 := hg (p - 1) 0 (by omega)
    have g2 := hg (p - 2) 1 (by omega)
    rw [show 0 + (p - 1) = p - 1 by omega] at g1
    rw [show 1 + (p - 2) = p - 1 by omega] at g2
    obtain ⟨b1, b2⟩ := h1 (p - 1) (by omega)
    have b3 := hhigh (s (p - 1))
    obtain ⟨c1, c2⟩ := h1 0 (by omega)
    obtain ⟨d1, d2⟩ := h1 1 (by omega)
    have c3 := hhigh (s 0)
    have d3 := hhigh (s 1)
    have b2' : D (s (p - 1)) ≠ 0 := b2
    have c2' : D (s 0) ≠ 0 := c2
    have d2' : D (s 1) ≠ 0 := d2
    have e1 := (hsgn 0 (by omega)).2
    have e2 := hpos 0 (by omega)
    have e3 := hpos 1 (by omega)
    simp only [zero_add] at e1
    split_ifs at g1 g2 <;> omega
  ·
    exfalso
    have hg := grow_N42a (fun i => if s i ≤ 3 then 2 else s i / 2) p (fun i hi => by
      obtain ⟨q1, q2⟩ := hsgn i hi
      have q3 := hpos i (by omega)
      have q4 := hpos (i + 1) hi
      have q5 := hhigh (s i)
      have q6 := hhigh (s (i + 1))
      have q9 : D (s i) ≠ 0 := (h1 i (by omega)).2
      have q10 : D (s (i + 1)) ≠ 0 := (h1 (i + 1) hi).2
      change (if s i ≤ 3 then 2 else s i / 2) < if s (i + 1) ≤ 3 then 2 else s (i + 1) / 2
      split_ifs <;> omega)
    have g1 := hg (p - 1) 0 (by omega)
    rw [show 0 + (p - 1) = p - 1 by omega] at g1
    have b2' : D (s (p - 1)) ≠ 0 := (h1 (p - 1) (by omega)).2
    have b3 := hhigh (s (p - 1))
    split_ifs at g1 <;> omega
lemma enu_refl_N42e {ι : Type} [Fintype ι] {u : ι → Hyperreal} {ν : ℕ → ι} (hν : Enu_N42a u ν) :
    Enu_N42a (fun j => -u j) (fun k => ν (Fintype.card ι - 1 - k)) := by
  refine ⟨fun a b hab hb => neg_lt_neg (hν.1 _ _ (by omega) (by omega)), fun j => ?_⟩
  obtain ⟨k, hk, rfl⟩ := hν.2 j
  exact ⟨Fintype.card ι - 1 - k, by omega, by
    simp only [show Fintype.card ι - 1 - (Fintype.card ι - 1 - k) = k by omega]⟩
lemma om_ex_N42e {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) {ν : ℕ → ι} (hν : Enu_N42a u ν) (hc : Fintype.card ι = 2 * p + 4) (i : ℕ)
    (hi : i < Fintype.card ι)
    (hC : (Finset.univ.filter fun j => M (ν i) j = 0).card + (2 * p + 2) = Fintype.card ι) :
    ∃ a < Fintype.card ι, a ≠ i ∧ Om_N42d M ν i a := by
  have h1 : ν i ∈ Finset.univ.filter fun j => M (ν i) j = 0 := by simp [h.2.2.1]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
    (show ((Finset.univ.filter fun j => M (ν i) j = 0).erase (ν i)).card = 1 by
      rw [Finset.card_erase_of_mem h1]; omega)
  have h3 : ∀ j, (j ≠ ν i ∧ M (ν i) j = 0) ↔ j = x := fun j => by
    have := Finset.ext_iff.mp hx j
    simpa using this
  obtain ⟨a, ha, rfl⟩ := hν.2 x
  have h4 := (h3 (ν a)).mpr rfl
  refine ⟨a, ha, fun q => h4.1 (by rw [q]), fun k hk => ?_⟩
  constructor
  · intro hh
    exact ⟨fun q => hh (by rw [q]; exact h.2.2.1 _), fun q => hh (by rw [q]; exact h4.2)⟩
  · rintro ⟨q1, q2⟩ hh
    exact q2 (enu_inj_N42a hν hk ha ((h3 _).mp ⟨fun q => q1 (enu_inj_N42a hν hk hi q), hh⟩))
lemma mutual_N42e {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) {ν : ℕ → ι} (hν : Enu_N42a u ν) (hc : Fintype.card ι = 2 * p + 4) (a : ℕ)
    (ha : a < Fintype.card ι) (ha1 : a = 1 ∨ a = 2 * p + 3) (hO : Om_N42d M ν 0 a)
    (hl0 : rl M (ν 0) = p + 1) (hl1 : rl M (ν a) = p + 1)
    (hC : (Finset.univ.filter fun j => M (ν a) j = 0).card + (2 * p + 2) = Fintype.card ι) :
    False := by
  obtain ⟨b, hb, hb1, hb2⟩ := om_ex_N42e h hν hc a ha hC
  have h0 : M (ν a) (ν 0) = 0 := by
    rw [h.2.1]
    by_contra hh
    exact ((hO a ha).mp hh).2 rfl
  have hb0 : b = 0 := by
    by_contra hh
    exact (hb2 0 (by omega)).mpr ⟨by omega, fun q => hh q.symm⟩ h0
  subst hb0
  refine row_exterior u M p h (ν 0) (ν a)
    (fun q => by have := enu_inj_N42a hν (by omega) ha q; omega) hl0 hl1 ?_ (Or.inl ?_) ?_
  · intro j
    obtain ⟨k, hk, rfl⟩ := hν.2 j
    rw [hO k hk, hb2 k hk]; exact and_comm
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := hν.2 j
    have := (hO k hk).mp hj
    exact hν.1 0 k (by omega) hk
  · rcases ha1 with ha1 | ha1
    · left
      intro j hj
      obtain ⟨k, hk, rfl⟩ := hν.2 j
      have := (hb2 k hk).mp hj
      exact hν.1 a k (by omega) hk
    · right
      intro j hj
      obtain ⟨k, hk, rfl⟩ := hν.2 j
      have := (hb2 k hk).mp hj
      exact hν.1 k a (by omega) ha
lemma ends_N42e {ι : Type} [Fintype ι] {u : ι → Hyperreal} {M : ι → ι → ℤ} {p : ℕ}
    (h : RowSys u M p) {ν : ℕ → ι} (hν : Enu_N42a u ν) (hc : Fintype.card ι = 2 * p + 4) :
    ∃ a b, a ≤ 5 ∧ 2 * p + 1 ≤ b ∧ b < 2 * p + 4 ∧ Om_N42d M ν 0 a ∧ Om_N42d M ν 1 b ∧
      rl M (ν 1) = p + 1 := by
  have hp := h.2.2.2.2.2.1
  obtain ⟨l0, c0⟩ := rl_end_N42d h hν (by omega) 0 (by omega) (by omega)
  obtain ⟨l1, c1⟩ := rl_end_N42d h hν (by omega) 1 (by omega) (by omega)
  obtain ⟨l2, c2⟩ := rl_end_N42d (refl_sys_N42c h) (enu_refl_N42e hν) (by omega) 0 (by omega) (by omega)
  simp only [Nat.sub_zero, show Fintype.card ι - 1 = 2 * p + 3 by omega] at l2 c2
  obtain ⟨a, ha, ha0, hOa⟩ := om_ex_N42e h hν hc 0 (by omega) c0
  obtain ⟨b, hb, hb0, hOb⟩ := om_ex_N42e h hν hc 1 (by omega) c1
  have a1 : a ≠ 1 := fun q => by
    subst q
    exact mutual_N42e h hν hc 1 ha (Or.inl rfl) hOa l0 l1 c1
  have a2 : a ≠ 2 * p + 3 := fun q => by
    subst q
    exact mutual_N42e h hν hc _ ha (Or.inr rfl) hOa l0 l2 c2
  have b1 : b ≠ 0 := fun q => by
    subst q
    have q1 : M (ν 1) (ν 0) = 0 := by
      by_contra hh; exact ((hOb 0 (by omega)).mp hh).2 rfl
    rw [h.2.1] at q1
    exact (hOa 1 (by omega)).mpr ⟨by omega, fun q => a1 q.symm⟩ q1
  have h1 := cmp_N42d h hν a b (by omega) (by omega) (by omega) hOa hOb l0 l1
  rw [hc] at h1
  obtain ⟨r1, r2⟩ := omit_N42e p a b hp (by omega) (by omega) (by omega) h1
  exact ⟨a, b, r1, r2, by omega, hOa, hOb, l1⟩
lemma both_N42e (p b k : ℕ) (hk : k ≤ 2 * p + 4) :
    ∑ h ∈ Finset.range k, Pt_N42d 1 b (2 * p + 3 - h) +
      ∑ h ∈ Finset.range (2 * p + 4 - k), Pt_N42d 1 b h =
      ∑ h ∈ Finset.range (2 * p + 4), Pt_N42d 1 b h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih (by omega), Finset.sum_range_succ, show 2 * p + 4 - k = 2 * p + 4 - (k + 1) + 1 by omega,
      Finset.sum_range_succ _ (2 * p + 4 - (k + 1)),
      show 2 * p + 4 - (k + 1) = 2 * p + 3 - k by omega]
    ring
lemma total_N42e (p b : ℕ) (hp : 3 ≤ p) (hb : 2 * p + 1 ≤ b) (hb2 : b ≤ 2 * p + 2) :
    ∑ h ∈ Finset.range (2 * p + 4), Pt_N42d 1 b h = 0 := by
  rw [show 2 * p + 4 = 2 * p + 3 + 1 by ring, sumB_N42d b (by omega) _ (by omega),
    ite_eq_left (by omega)]
  unfold Tb_N42d Tt_N42d
  split_ifs <;> omega
lemma last_N42e (p b : ℕ) (hp : 3 ≤ p) (hb : 2 * p + 1 ≤ b) (hb2 : b ≤ 2 * p + 2) (e : ℤ)
    (he : e = if p % 2 = 1 then 1 else -1) :
    (∀ k ≤ 3, (∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h) +
        e * ∑ h ∈ Finset.range (2 * p + 3 - k), Pt_N42d 1 b h ≤ 0) ∧
    (∀ k, 4 ≤ k → k < 2 * p + 4 → 0 ≤ -e * ((∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h) +
        e * ∑ h ∈ Finset.range (2 * p + 3 - k), Pt_N42d 1 b h)) ∧
    (∑ h ∈ Finset.range (0 + 1), Pt_N42d 1 b h) +
        e * ∑ h ∈ Finset.range (2 * p + 3 - 0), Pt_N42d 1 b h ≠ 0 := by
  have htot := total_N42e p b hp hb hb2
  have hP : ∀ k, ∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h =
      if k = 0 then -1 else Tb_N42d (k - if b ≤ k then 1 else 0) := by
    intro k
    by_cases h3 : k = 0
    · subst h3
      have h4 : ¬ (0 = b) := by omega
      simp [Pt_N42d, tauB, tauA, h4]
    · rw [sumB_N42d b (by omega) k (by omega), ite_eq_right h3]
  have hTt : ∀ r, (r % 4 = 1 ∧ Tt_N42d r = 1) ∨ (r % 4 = 3 ∧ Tt_N42d r = -1) ∨
      ((r % 4 = 0 ∨ r % 4 = 2) ∧ Tt_N42d r = 0) := by
    intro r
    unfold Tt_N42d
    split_ifs <;> omega
  have hS : ∀ k, (k = 0 ∧ ∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h = -1) ∨
      (k = 1 ∧ ∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h = -1) ∨
      (k = 2 ∧ ∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h = -2) ∨
      (3 ≤ k ∧ k < b ∧ ∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h = Tt_N42d k) ∨
      (b ≤ k ∧ ∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b h = Tt_N42d (k - 1)) := by
    intro k
    rw [hP]
    rcases Nat.lt_or_ge k b with h1 | h1
    · rw [ite_eq_right (show ¬ b ≤ k by omega), Nat.sub_zero]
      unfold Tb_N42d
      split_ifs <;> omega
    · rw [ite_eq_left h1, ite_eq_right (show ¬ k = 0 by omega)]
      unfold Tb_N42d
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩)))
  have hee : (p % 2 = 1 ∧ e = 1) ∨ (p % 2 = 0 ∧ e = -1) := by
    rw [he]; split_ifs <;> omega
  refine ⟨fun k hk => ?_, fun k hk hk2 => ?_, ?_⟩
  · rw [show 2 * p + 3 - k = 2 * p + 2 - k + 1 by omega]
    have q1 := hS k
    have q2 := hS (2 * p + 2 - k)
    have q3 := hTt k
    have q4 := hTt (2 * p + 2 - k)
    have q5 := hTt (2 * p + 2 - k - 1)
    rcases hee with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r2] <;> omega
  · rcases Nat.lt_or_ge k (2 * p + 3) with h3 | h3
    · rw [show 2 * p + 3 - k = 2 * p + 2 - k + 1 by omega]
      have q1 := hS k
      have q2 := hS (2 * p + 2 - k)
      have q3 := hTt k
      have q4 := hTt (2 * p + 2 - k)
      have q5 := hTt (k - 1)
      rcases hee with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r2] <;> omega
    · rw [show k + 1 = 2 * p + 4 by omega, htot, show 2 * p + 3 - k = 0 by omega]
      simp
  · rw [show 2 * p + 3 - 0 = 2 * p + 2 + 1 by omega]
    have q1 := hS 0
    have q2 := hS (2 * p + 2)
    have q4 := hTt (2 * p + 2)
    have q5 := hTt (2 * p + 2 - 1)
    rcases hee with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r2] <;> omega
theorem row_sys_ne_b {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ)
    (h : RowSys u M p) : Fintype.card ι ≠ 2 * p + 4 := by
  intro hc
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ν, hν⟩ := enu_exists_N42a u h.1
  have hp := h.2.2.2.2.2.1
  have h' := refl_sys_N42c h
  have hν' := enu_refl_N42e hν
  have hm : Fintype.card ι - 1 = 2 * p + 3 := by omega
  rw [hm] at hν'
  obtain ⟨a, b, a1, b1, b2, hOa, hOb, l1⟩ := ends_N42e h hν hc
  obtain ⟨a', b', a1', b1', b2', hOa', hOb', l1'⟩ := ends_N42e h' hν' hc
  have zb : M (ν 1) (ν b) = 0 := by
    by_contra hh; exact ((hOb b (by omega)).mp hh).2 rfl
  have zb' : M (ν (2 * p + 3 - 1)) (ν (2 * p + 3 - b')) = 0 := by
    by_contra hh; exact ((hOb' b' (by omega)).mp hh).2 rfl
  have e1 : b ≠ 2 * p + 3 := by
    intro q
    refine (hOa' (2 * p + 2) (by omega)).mpr ⟨by omega, by omega⟩ ?_
    simp only [Nat.sub_zero, show 2 * p + 3 - (2 * p + 2) = 1 by omega]
    rw [h.2.1, ← q]; exact zb
  have e2 : b' ≠ 2 * p + 3 := by
    intro q
    refine (hOa (2 * p + 2) (by omega)).mpr ⟨by omega, by omega⟩ ?_
    rw [q, h.2.1] at zb'
    simpa only [Nat.sub_self, show 2 * p + 3 - 1 = 2 * p + 2 by omega] using zb'
  have e3 : b = 2 * p + 2 → b' = 2 * p + 2 := by
    intro q
    by_contra hh
    refine (hOb' (2 * p + 2) (by omega)).mpr ⟨by omega, fun q => hh q.symm⟩ ?_
    simp only [show 2 * p + 3 - (2 * p + 2) = 1 by omega, show 2 * p + 3 - 1 = 2 * p + 2 by omega]
    rw [h.2.1, ← q]; exact zb
  have e4 : b' = 2 * p + 2 → b = 2 * p + 2 := by
    intro q
    by_contra hh
    refine (hOb (2 * p + 2) (by omega)).mpr ⟨by omega, fun q => hh q.symm⟩ ?_
    rw [q, h.2.1] at zb'
    simpa only [show 2 * p + 3 - (2 * p + 2) = 1 by omega,
      show 2 * p + 3 - 1 = 2 * p + 2 by omega] using zb'
  have e5 : b' = b := by omega
  subst e5
  obtain ⟨c, hc1, hc2⟩ := row_pat_N42d h hν 1 b' le_rfl (by omega) (by omega) hOb l1
  obtain ⟨d, hd1, hd2⟩ := row_pat_N42d h' hν' 1 b' le_rfl (by omega) (by omega) hOb' l1'
  have hcc : c * c = 1 := by rcases hc1 with rfl | rfl <;> norm_num
  have hdd : d * d = 1 := by rcases hd1 with rfl | rfl <;> norm_num
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = if p % 2 = 1 then 1 else -1 := ⟨_, rfl⟩
  have hw : ∀ k < 2 * p + 4, c * M (ν 1) (ν k) - e * d * M (ν (2 * p + 3 - 1)) (ν k) =
      Pt_N42d 1 b' k - e * Pt_N42d 1 b' (2 * p + 3 - k) := by
    intro k hk
    have q := hd2 (2 * p + 3 - k) (by omega)
    rw [show 2 * p + 3 - (2 * p + 3 - k) = k by omega] at q
    rw [hc2 k (by omega), q, ← mul_assoc, hcc, show e * d * (d * Pt_N42d 1 b' (2 * p + 3 - k)) =
      (d * d) * (e * Pt_N42d 1 b' (2 * p + 3 - k)) by ring, hdd]
    ring
  have htot := total_N42e p b' hp (by omega) (by omega)
  have hD : ∀ k < 2 * p + 4, ∑ q ∈ Finset.range (k + 1),
      (c * M (ν 1) (ν q) - e * d * M (ν (2 * p + 3 - 1)) (ν q)) =
      (∑ h ∈ Finset.range (k + 1), Pt_N42d 1 b' h) +
        e * ∑ h ∈ Finset.range (2 * p + 3 - k), Pt_N42d 1 b' h := by
    intro k hk
    rw [Finset.sum_congr rfl fun q hq => hw q (by simp at hq; omega), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    have q := both_N42e p b' (k + 1) (by omega)
    rw [htot, show 2 * p + 4 - (k + 1) = 2 * p + 3 - k by omega] at q
    linear_combination (-e) * q
  obtain ⟨hlow, hhigh, hzero⟩ := last_N42e p b' hp (by omega) (by omega) e he
  have hMz : ∃ j, c * M (ν 1) j - e * d * M (ν (2 * p + 3 - 1)) j ≠ 0 := by
    refine ⟨ν 0, ?_⟩
    have q1 := hD 0 (by omega)
    rw [Finset.sum_range_one] at q1
    rw [q1]
    exact hzero
  have hA := alt_N42a hν h.1 (fun j => c * M (ν 1) j - e * d * M (ν (2 * p + 3 - 1)) j) hMz p
    (by omega) (fun f hf => by
      have q1 := h.2.2.2.2.2.2.1 f hf (ν 1)
      have q2 := h.2.2.2.2.2.2.1 f hf (ν (2 * p + 3 - 1))
      have q3 : ∑ j, ((c * M (ν 1) j - e * d * M (ν (2 * p + 3 - 1)) j : ℤ) : Hyperreal) * u j ^ f =
          (c : Hyperreal) * ∑ j, (M (ν 1) j : Hyperreal) * u j ^ f -
          ((e * d : ℤ) : Hyperreal) * ∑ j, (M (ν (2 * p + 3 - 1)) j : Hyperreal) * u j ^ f := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [q3, q1, q2]; ring)
  rw [hc] at hA
  obtain ⟨s, h1, h2⟩ := hA
  simp only at h1 h2
  have g0 := (h1 0 (by omega)).1
  have g1 := (h1 1 (by omega)).1
  have g2 := (h1 2 (by omega)).1
  obtain ⟨k1, k2⟩ := h2 0 (by omega)
  obtain ⟨k3, k4⟩ := h2 1 (by omega)
  simp only [zero_add, show 1 + 1 = 2 from rfl] at k1 k2 k3 k4
  rw [hD _ g0, hD _ g1] at k2
  rw [hD _ g1, hD _ g2] at k4
  have hee : e = 1 ∨ e = -1 := by rw [he]; split_ifs <;> simp
  rcases Nat.lt_or_ge (s 1) 4 with h3 | h3
  · exact absurd k2 (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos (hlow _ (by omega))
      (hlow _ (by omega))))
  · have q1 := hhigh _ h3 g1
    have q2 := hhigh _ (by omega) g2
    have q3 := mul_nonneg q1 q2
    refine absurd k4 (not_lt.mpr ?_)
    rcases hee with r | r
    · rw [r] at q3 ⊢; linarith
    · rw [r] at q3 ⊢; linarith
end P29
open P29
namespace P31
open Classical Polynomial
theorem row_sys_ge {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → Hyperreal) (M : ι → ι → ℤ)
    (p : ℕ) (h : RowSys u M p) : 2 * p + 3 ≤ Fintype.card ι := by
  obtain ⟨i, hi⟩ := Finite.exists_min u
  have h1 : belowS u M i = 0 := by
    unfold belowS
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ hj => absurd hj.2 (not_lt.mpr (hi j))
  have h2 := (row_count u M p h i).2 (Or.inl (by omega))
  have h3 := (supp_card_N42a (M i) (h.2.2.2.1 i)
    (by simpa using h.2.2.2.2.2.2.1 0 (by have := h.2.2.2.2.2.1; omega) i)).2
  have h4 : (Finset.univ.filter fun j => M i j = 1).card = rl M i := rfl
  rw [h4] at h3
  have h5 : (Finset.univ.filter fun j => M i j ≠ 0).card < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, by simp [h.2.2.1]⟩)
  omega
end P31
open P31
namespace P32
theorem row_sys_card {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → Hyperreal) (M : ι → ι → ℤ)
    (p : ℕ) (h : RowSys u M p) : 2 * p + 5 ≤ Fintype.card ι := by
  have h1 := row_sys_ge u M p h
  have h2 := row_sys_ne_a u M p h
  have h3 := row_sys_ne_b u M p h
  omega
end P32
open P32
theorem final : Recon.Statements.S_found_distinct_walks__signed_system := by
  exact fun ι _ _ u M p h => row_sys_card u M p h
end Recon.Checked.L_found_distinct_walks__signed_system

theorem Recon.Checked.L_found_distinct_walks__signed_system : Recon.Statements.S_found_distinct_walks__signed_system :=
  Recon.Checked.L_found_distinct_walks__signed_system.final
