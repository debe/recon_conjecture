import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Statements.S_found_distinct_walks__sign_rows

namespace Recon.Checked.L_found_distinct_walks__sign_rows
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
noncomputable def nb (G : SimpleGraph (Fin n)) (Cs : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∑ j ∈ Cs, aE ℤ G i j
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
namespace P9
open Classical Polynomial
lemma count_N1c {ι : Type} [Fintype ι] (u : ι → Hyperreal) (w : ι → Hyperreal) (a : ℕ)
    (s : Fin (a + 1) → ι) (hs : StrictMono fun k => u (s k)) (hs0 : ∀ k, psum u w (s k) ≠ 0)
    (d : ι → ℤ) (hd : ∀ i i', d i < d i' → u i < u i')
    (hcl : ∀ b : ℤ, ∑ i ∈ Finset.univ.filter (fun i => d i = b), w i = 0) :
    a + (Finset.univ.image d).card + 1 ≤ Fintype.card ι := by
  have top : ∀ b ∈ Finset.univ.image d, ∃ i, d i = b ∧ psum u w i = 0 := by
    intro b hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨i, hi, hm⟩ := (Finset.univ.filter (fun i => d i = d j)).exists_max_image u
      ⟨j, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hm
    refine ⟨i, hi, ?_⟩
    have e : ∀ h, u h ≤ u i ↔ d h ≤ d i := fun h => by
      refine ⟨fun h1 => not_lt.mp fun h2 => absurd (hd _ _ h2) (not_lt.mpr h1), fun h1 => ?_⟩
      rcases h1.lt_or_eq with h2 | h2
      exacts [(hd _ _ h2).le, hm h (h2.trans hi)]
    simp only [psum, e]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image d) (g := d)
      fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.filter_filter]
    by_cases hc : c ≤ d i
    · rw [← hcl c]
      refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
    · refine Finset.sum_eq_zero fun x hx => absurd ?_ hc
      have := (Finset.mem_filter.mp hx).2
      exact this.2 ▸ this.1
  have : Nonempty ι := ⟨s 0⟩
  choose! t ht using top
  have hinj : Function.Injective s := fun x y hxy => hs.injective (congrArg u hxy)
  have c1 : (Finset.univ.image s).card = a + 1 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have c2 : ((Finset.univ.image d).image t).card = (Finset.univ.image d).card :=
    Finset.card_image_of_injOn fun x hx y hy hxy => by
      rw [← (ht x hx).1, ← (ht y hy).1, hxy]
  have hdis : Disjoint (Finset.univ.image s) ((Finset.univ.image d).image t) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbk⟩ := Finset.mem_image.mp hy
    exact hs0 k (hbk ▸ (ht b hb).2)
  have := Finset.card_le_univ (Finset.univ.image s ∪ (Finset.univ.image d).image t)
  rw [Finset.card_union_of_disjoint hdis, c1, c2] at this
  omega
theorem sign_test_classes {ι : Type} [Fintype ι] (u : ι → Hyperreal) (hu : Function.Injective u)
    (w : ι → Hyperreal) (hw : w ≠ 0) (a : ℕ) (h : ∀ j ≤ a, ∑ i, w i * u i ^ j = 0)
    (d : ι → ℤ) (hd : ∀ i i', d i < d i' → u i < u i')
    (hcl : ∀ b : ℤ, ∑ i ∈ Finset.univ.filter (fun i => d i = b), w i = 0) :
    a + (Finset.univ.image d).card + 1 ≤ Fintype.card ι := by
  obtain ⟨s, s1, s2, -⟩ := sign_test u hu w hw a h
  exact count_N1c u w a s s1 s2 d hd hcl
end P9
open P9
namespace P11
open Classical Polynomial
theorem laurent_test_classes {ι : Type} [Fintype ι] (y : ι → Hyperreal)
    (hy : Function.Injective y) (hpos : ∀ i, 0 < y i)
    (w : ι → Hyperreal) (hw : w ≠ 0) (Kn Nn : ℕ)
    (h : ∀ k : ℤ, -(Kn : ℤ) ≤ k → k ≤ Nn → ∑ i, w i * y i ^ k = 0)
    (d : ι → ℤ) (hd : ∀ i i', d i < d i' → y i < y i')
    (hcl : ∀ b : ℤ, ∑ i ∈ Finset.univ.filter (fun i => d i = b), w i = 0) :
    Kn + Nn + (Finset.univ.image d).card + 1 ≤ Fintype.card ι := by
  obtain ⟨s, s1, s2, -⟩ := hyper_N1 y w hy hw Kn Nn (Or.inr hpos) h
  exact count_N1c y w (Kn + Nn) s s1 s2 d hd hcl
end P11
open P11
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
namespace P32
def RowData {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal) (p s : ℕ) :
    Prop :=
  Function.Injective u ∧ (∀ j, σ j = 0 ∨ σ j = 1 ∨ σ j = -1) ∧ (∃ j, σ j ≠ 0) ∧
    (∀ j, σ j ≠ 0 → u j ≠ ρ) ∧ 1 ≤ p ∧ 1 ≤ s ∧
    (∀ a < p, ∑ j, (σ j : Hyperreal) * u j ^ a = 0) ∧
    (∀ a, 1 ≤ a → a < s → ∑ j, (σ j : Hyperreal) * ((u j - ρ)⁻¹) ^ a = 0)
noncomputable def sl {ι : Type} [Fintype ι] (σ : ι → ℤ) : ℕ :=
  (Finset.univ.filter fun j => σ j = 1).card
end P32
open P32
namespace P33
open Classical Polynomial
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
lemma core_N8 {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) :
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
  have hyi : Function.Injective y := fun i j hij => hu (sub_left_injective hij)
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
    have := hyi (sub_eq_zero.mp hij)
    subst this
    simp only [hSp, hSm, Finset.mem_filter, Finset.mem_univ, true_and] at hj hi
    omega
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
theorem row_bound {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) :
    s ≤ sl σ ∧ p + s ≤ sl σ + 2 ∧
      (((∀ j, σ j ≠ 0 → ρ < u j) ∨ (∀ j, σ j ≠ 0 → u j < ρ)) → p + s ≤ sl σ + 1) := by
  obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, hl1, hsl, hpl, lam, hlam, hlow, hhi⟩ := core_N8 u σ ρ p s h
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
end P33
open P33
namespace P35
open Classical Polynomial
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
lemma keysum_N61 {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) (hl : sl σ < p + s) (i0 : ι) (h0 : σ i0 = 0)
    (hρ0 : u i0 ≠ ρ) (hrec : ∑ j, (σ j : Hyperreal) / (u i0 - u j) = 0) (k : ℕ)
    (hk : s = k + 1) (Sm : Finset ι) (hSm : Sm = Finset.univ.filter (fun j => σ j = -1)) :
    ∑ a ∈ Sm, (u a - ρ) * (pl_N8 (fun j => u j - ρ) (Sm.erase a)).coeff k /
      (u i0 - u a) = 0 := by
  obtain ⟨Sp, Sm', hSp, hSm', hcp, hcm, hl1, hsl, hpl, lam, hlam, hlow, hhi⟩ :=
    core_N8 u σ ρ p s h
  obtain rfl : Sm' = Sm := hSm'.trans hSm.symm
  obtain ⟨hu, hσ, -⟩ := h
  set y : ι → Hyperreal := fun j => u j - ρ with hy
  set z := u i0 - ρ with hz
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hρ0
  have hlam1 : lam - 1 ≠ 0 := fun h => by have := hlam (sub_eq_zero.mp h); omega
  have hsub : ∀ j, z - y j = u i0 - u j := fun j => by simp [hz, hy]
  have hne : ∀ j, σ j ≠ 0 → z - y j ≠ 0 := by
    intro j hj
    rw [hsub, sub_ne_zero]
    intro he
    exact hj (hu he ▸ h0)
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
      (pl_N8 y Sm').eval z * ∑ a ∈ Sm', y a * (pl_N8 y (Sm'.erase a)).coeff k / (u i0 - u a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h7 := hnm a ha
    have h8 : (pl_N8 y Sm').eval z = (z - y a) * (pl_N8 y (Sm'.erase a)).eval z := by
      rw [pl_erase_N8 y ha]; simp
    rw [h8, ← hsub]
    field_simp
  rw [h6] at h5
  exact (mul_eq_zero.mp h5).resolve_left hQ
lemma onesign_N61 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type}
    (S : Finset ι) (hS : S.Nonempty) (f : ι → K) (e : K) (h : ∀ a ∈ S, 0 < e * f a) :
    ∑ a ∈ S, f a ≠ 0 := by
  intro h0
  have := Finset.sum_pos h hS
  rw [← Finset.mul_sum, h0, mul_zero] at this
  exact lt_irrefl _ this
theorem extreme_row {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) (i0 : ι) (h0 : σ i0 = 0)
    (hrec : ∑ j, (σ j : Hyperreal) / (u i0 - u j) = 0)
    (hside : (ρ < u i0 ∧ ∀ j, σ j ≠ 0 → ρ < u j) ∨ (u i0 < ρ ∧ ∀ j, σ j ≠ 0 → u j < ρ))
    (hext : (∀ j, σ j ≠ 0 → u i0 < u j) ∨ (∀ j, σ j ≠ 0 → u j < u i0)) :
    p + s ≤ sl σ := by
  by_contra hc
  push Not at hc
  obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, hl1, hsl, hpl, -⟩ := core_N8 u σ ρ p s h
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by have := h.2.2.2.2.2.1; omega⟩
  have hρ0 : u i0 ≠ ρ := by
    rcases hside with h | h
    · exact h.1.ne'
    · exact h.1.ne
  have key := keysum_N61 u σ ρ p s h hc i0 h0 hρ0 hrec k hk Sm hSm
  have hm : ∀ j ∈ Sm, σ j ≠ 0 := fun j hj => by simp [hSm] at hj; simp [hj]
  have hS : Sm.Nonempty := Finset.card_pos.mp (by omega)
  have hd : ∃ e : Hyperreal, ∀ a ∈ Sm, 0 < e * (u i0 - u a)⁻¹ := by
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
end P35
open P35
namespace P37
open Classical Polynomial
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
lemma end_aux_N71 {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) (hs : 2 ≤ s) (i0 : ι) (h0 : σ i0 = 0) (hρ0 : u i0 ≠ ρ)
    (hrec : ∑ j, (σ j : Hyperreal) / (u i0 - u j) = 0)
    (hside : (∀ j, σ j = -1 → u i0 < u j) ∨ (∀ j, σ j = -1 → u j < u i0)) :
    p + s ≤ sl σ + 1 := by
  by_contra hc
  push Not at hc
  have hle := (row_bound u σ ρ p s h).2.1
  obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, hl1, hsl, hpl, lam, hlam, hlow, hhi⟩ :=
    core_N8 u σ ρ p s h
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 + 1 := ⟨s - 2, by omega⟩
  have key := keysum_N61 u σ ρ p s h (by omega) i0 h0 hρ0 hrec (k + 1) hk Sm hSm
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
  have hnz : ∀ a ∈ Sm, u i0 - u a ≠ 0 := by
    intro a ha he
    exact hm a ha (h.1 (sub_eq_zero.mp he) ▸ h0)
  have key2 : ∑ a ∈ Sm, (u a - ρ) ^ 2 * c a / (u i0 - u a) = 0 := by
    have e : ∀ a ∈ Sm, (u a - ρ) ^ 2 * c a / (u i0 - u a) =
        (u i0 - ρ) * ((u a - ρ) * c a / (u i0 - u a)) - (u a - ρ) * c a := fun a ha => by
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
  have hd : ∃ e : Hyperreal, ∀ a ∈ Sm, 0 < e * (u i0 - u a)⁻¹ := by
    rcases hside with h | h
    · exact ⟨-1, fun a ha => by
        have := inv_lt_zero.mpr (sub_neg.mpr (h a (hm1 a ha))); linarith⟩
    · exact ⟨1, fun a ha => by
        have := inv_pos.mpr (sub_pos.mpr (h a (hm1 a ha))); linarith⟩
  obtain ⟨e, he⟩ := hd
  have hpos : 0 < ∑ a ∈ Sm, (c a0 * e) * ((u a - ρ) ^ 2 * c a / (u i0 - u a)) := by
    refine Finset.sum_pos (fun a ha => ?_) ⟨a0, ha0⟩
    have h7 := mul_pos (mul_pos (hc1 a ha) (he a ha)) (pow_pos (abs_pos.mpr (hy a ha)) 2)
    rw [sq_abs] at h7
    rw [div_eq_mul_inv]
    linarith
  rw [← Finset.mul_sum, key2, mul_zero] at hpos
  exact lt_irrefl _ hpos
theorem end_row {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) (hs : 2 ≤ s) (i0 : ι) (h0 : σ i0 = 0) (hρ0 : u i0 ≠ ρ)
    (hrec : ∑ j, (σ j : Hyperreal) / (u i0 - u j) = 0)
    (hend : (Finset.univ.filter fun j => σ j ≠ 0 ∧ u j < u i0).card ≤ 1 ∨
      (Finset.univ.filter fun j => σ j ≠ 0 ∧ u i0 < u j).card ≤ 1) :
    p + s ≤ sl σ + 1 := by
  have hnode : ∀ j, σ j ≠ 0 → u j ≠ u i0 := fun j hj he => hj (h.1 he ▸ h0)
  have hsplit : ((∀ j, σ j = -1 → u i0 < u j) ∨ (∀ j, σ j = -1 → u j < u i0)) ∨
      ((∀ j, σ j = 1 → u i0 < u j) ∨ (∀ j, σ j = 1 → u j < u i0)) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨⟨a, ha, ha'⟩, b, hb, hb'⟩, ⟨a2, ha2, ha2'⟩, b2, hb2, hb2'⟩ := hc
    have hl : ∀ j, σ j ≠ 0 → u j ≤ u i0 → u j < u i0 := fun j hj h => lt_of_le_of_ne h (hnode j hj)
    have hr : ∀ j, σ j ≠ 0 → u i0 ≤ u j → u i0 < u j := fun j hj h =>
      lt_of_le_of_ne h (hnode j hj).symm
    have na : σ a ≠ 0 := by omega
    have nb : σ b ≠ 0 := by omega
    have na2 : σ a2 ≠ 0 := by omega
    have nb2 : σ b2 ≠ 0 := by omega
    rcases hend with h | h
    · have := Finset.card_le_one.mp h a (by simp [na, hl a na ha']) a2 (by simp [na2, hl a2 na2 ha2'])
      subst this
      omega
    · have := Finset.card_le_one.mp h b (by simp [nb, hr b nb hb']) b2 (by simp [nb2, hr b2 nb2 hb2'])
      subst this
      omega
  rcases hsplit with hside | hside
  · exact end_aux_N71 u σ ρ p s h hs i0 h0 hρ0 hrec hside
  · obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, -⟩ := core_N8 u σ ρ p s h
    have hsl : sl (fun j => - σ j) = sl σ := by
      rw [← hcm, hSm]
      unfold sl
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← hsl]
    obtain ⟨h1, h2, ⟨j0, h3⟩, h4, h5, h6, h7, h8⟩ := h
    refine end_aux_N71 u (fun j => - σ j) ρ p s ⟨h1, fun j => ?_, ⟨j0, neg_ne_zero.mpr h3⟩,
      fun j hj => h4 j (neg_ne_zero.mp hj), h5, h6, fun a ha => ?_, fun a ha ha' => ?_⟩ hs i0
      (by simp [h0]) hρ0 ?_ ?_
    · have := h2 j
      change -σ j = 0 ∨ -σ j = 1 ∨ -σ j = -1
      omega
    · simpa using h7 a ha
    · simpa using h8 a ha ha'
    · simpa [neg_div] using hrec
    · refine hside.imp (fun h j hj => h j ?_) (fun h j hj => h j ?_) <;>
      · change -σ j = -1 at hj
        omega
end P37
open P37
namespace P39
open Classical Polynomial
lemma fin_mul_N101 {x y : Hyperreal} (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) : 0 ≤ ArchimedeanClass.mk (x * y) := by
  rw [ArchimedeanClass.mk_mul]; exact add_nonneg hx hy
lemma fin_sub_N101 {x y : Hyperreal} (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) : 0 ≤ ArchimedeanClass.mk (x - y) := by
  rw [sub_eq_add_neg]
  refine (le_min hx ?_).trans (ArchimedeanClass.min_le_mk_add _ _)
  rwa [ArchimedeanClass.mk_neg]
lemma fin_sum_N101 {ι : Type} (S : Finset ι) (f : ι → Hyperreal)
    (h : ∀ i ∈ S, 0 ≤ ArchimedeanClass.mk (f i)) : 0 ≤ ArchimedeanClass.mk (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans (ArchimedeanClass.min_le_mk_add _ _)
lemma st_sub_N101 {x y : Hyperreal} (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) : ArchimedeanClass.stdPart (x - y) =
      ArchimedeanClass.stdPart x - ArchimedeanClass.stdPart y := ArchimedeanClass.stdPart_sub hx hy
lemma pos_of_st_N101 {x : Hyperreal} (h : 0 < ArchimedeanClass.stdPart x) : 0 < x := by
  by_contra hc
  push Not at hc
  exact absurd (ArchimedeanClass.stdPart_nonpos hc) (not_le.mpr h)
lemma fin_of_st_N101 {x : Hyperreal} (h : ArchimedeanClass.stdPart x ≠ 0) :
    ArchimedeanClass.mk x = 0 := by
  by_contra hc
  exact h (ArchimedeanClass.stdPart_eq_zero.mpr hc)
lemma red_N101 {ι : Type} (y : ι → Hyperreal) (S : Finset ι)
    (hy : ∀ j ∈ S, 0 ≤ ArchimedeanClass.mk (y j)) : ∀ k,
      0 ≤ ArchimedeanClass.mk ((pl_N8 y S).coeff k) ∧
      ArchimedeanClass.stdPart ((pl_N8 y S).coeff k) =
        (pl_N8 (fun j => ArchimedeanClass.stdPart (y j)) S).coeff k := by
  induction S using Finset.induction_on with
  | empty =>
    intro k
    cases k <;> simp [pl_N8, coeff_one]
  | insert a S ha ih =>
    intro k
    have ih := ih fun j hj => hy j (Finset.mem_insert_of_mem hj)
    have h1 := hy a (Finset.mem_insert_self a S)
    have hm := Finset.mem_insert_self a S
    have h2 : 0 ≤ ArchimedeanClass.mk ((X * pl_N8 y S).coeff k) ∧
        ArchimedeanClass.stdPart ((X * pl_N8 y S).coeff k) =
          (X * pl_N8 (fun j => ArchimedeanClass.stdPart (y j)) S).coeff k := by
      cases k with
      | zero => simp
      | succ k => simpa only [coeff_X_mul] using ih k
    rw [cf_N8 y hm, cf_N8 _ hm, Finset.erase_insert ha]
    have h3 := fin_mul_N101 h1 (ih k).1
    refine ⟨fin_sub_N101 h2.1 h3, ?_⟩
    rw [st_sub_N101 h2.1 h3, h2.2, ArchimedeanClass.stdPart_mul h1 (ih k).1, (ih k).2]
lemma two_level_N101 {ι : Type} (w : ι → ℝ) (D : ℝ) (hD : D ≠ 0) (n c k : ℕ) (h1 : n ≤ k)
    (h2 : k ≤ n + c) : ∃ e : ℝ, ∀ A B : Finset ι, Disjoint A B → A.card = n → B.card = c →
      (∀ j ∈ A, w j = 0) → (∀ j ∈ B, w j = D) → 0 < e * (pl_N8 w (A ∪ B)).coeff k := by
  have hform : ∀ A B : Finset ι, Disjoint A B → A.card = n → (∀ j ∈ A, w j = 0) →
      (pl_N8 w (A ∪ B)).coeff k = (pl_N8 w B).coeff (k - n) := by
    intro A B hAB hA hw
    have : pl_N8 w (A ∪ B) = X ^ n * pl_N8 w B := by
      unfold pl_N8
      rw [Finset.prod_union hAB, ← hA, ← Finset.prod_const]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [hw j hj, C_0, sub_zero]
    rw [this, coeff_X_pow_mul', ite_eq_left h1]
  rcases lt_or_gt_of_ne hD with h | h
  · refine ⟨1, fun A B hAB hA hB hwA hwB => ?_⟩
    rw [hform A B hAB hA hwA, one_mul]
    exact ext_neg_N8 w B (fun j hj => by rw [hwB j hj]; exact h) (k - n) (by omega)
  · refine ⟨(-1) ^ (c + (k - n)), fun A B hAB hA hB hwA hwB => ?_⟩
    rw [hform A B hAB hA hwA, ← hB]
    exact ext_pos_N8 w B (fun j hj => by rw [hwB j hj]; exact h) (k - n) (by omega)
theorem pole_class_row {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) (a b : ℝ) (hab : a ≠ b)
    (hfin : ∀ j, 0 ≤ ArchimedeanClass.mk (u j))
    (hst : ∀ j, ArchimedeanClass.stdPart (u j) = a ∨ ArchimedeanClass.stdPart (u j) = b)
    (hρf : 0 ≤ ArchimedeanClass.mk ρ) (hρa : ArchimedeanClass.stdPart ρ = a)
    (hl : sl σ + 1 = p + s) (i0 : ι) (h0 : σ i0 = 0)
    (hb : ArchimedeanClass.stdPart (u i0) = b)
    (hrec : ∑ j, (σ j : Hyperreal) / (u i0 - u j) = 0)
    (hext : (∀ j, σ j ≠ 0 → u i0 < u j) ∨ (∀ j, σ j ≠ 0 → u j < u i0))
    (hbal : (Finset.univ.filter fun j => σ j = 1 ∧ ArchimedeanClass.stdPart (u j) = a).card =
      (Finset.univ.filter fun j => σ j = -1 ∧ ArchimedeanClass.stdPart (u j) = a).card) :
    s ≤ (Finset.univ.filter fun j => σ j = 1 ∧ ArchimedeanClass.stdPart (u j) = a).card := by
  rw [hbal]
  by_contra hc
  push Not at hc
  obtain ⟨Sp, Sm, hSp, hSm, hcp, hcm, hl1, hsl, hpl, -⟩ := core_N8 u σ ρ p s h
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hρ0 : u i0 ≠ ρ := fun he => hab (by rw [← hρa, ← he, hb])
  have key := keysum_N61 u σ ρ p s h (by omega) i0 h0 hρ0 hrec k hk Sm hSm
  have hm1 : ∀ j ∈ Sm, σ j = -1 := fun j hj => by simpa [hSm] using hj
  have hm : ∀ j ∈ Sm, σ j ≠ 0 := fun j hj => by simp [hm1 j hj]
  set y : ι → Hyperreal := fun j => u j - ρ with hy
  have hyf : ∀ j, 0 ≤ ArchimedeanClass.mk (y j) := fun j => fin_sub_N101 (hfin j) hρf
  have hys : ∀ j, ArchimedeanClass.stdPart (y j) = ArchimedeanClass.stdPart (u j) - a := fun j => by
    rw [hy]; simp only; rw [st_sub_N101 (hfin j) hρf, hρa]
  set w : ι → ℝ := fun j => ArchimedeanClass.stdPart (y j) with hw
  set A := Sm.filter (fun j => ArchimedeanClass.stdPart (u j) = a) with hA
  set B := Sm.filter (fun j => ¬ ArchimedeanClass.stdPart (u j) = a) with hB
  have hAB : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hU : A ∪ B = Sm := Finset.filter_union_filter_not_eq _ _
  have hAc : A.card < s := by
    have : A = Finset.univ.filter fun j => σ j = -1 ∧ ArchimedeanClass.stdPart (u j) = a := by
      rw [hA, hSm, Finset.filter_filter]
    rw [this]; exact hc
  have hcard : A.card + B.card = sl σ := by rw [← Finset.card_union_of_disjoint hAB, hU, hcm]
  have hwA : ∀ j ∈ A, w j = 0 := fun j hj => by
    rw [hw]; simp only; rw [hys, (Finset.mem_filter.mp hj).2, sub_self]
  have hwB : ∀ j ∈ B, w j = b - a := fun j hj => by
    rw [hw]; simp only
    rw [hys, (hst j).resolve_left (Finset.mem_filter.mp hj).2]
  have hD : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨e, he⟩ := two_level_N101 w (b - a) hD A.card (B.card - 1) k (by omega) (by omega)
  have hsmA : ∀ j ∈ A, j ∈ Sm := fun j hj => (Finset.mem_filter.mp hj).1
  have hsmB : ∀ j ∈ B, j ∈ Sm := fun j hj => (Finset.mem_filter.mp hj).1
  set c : ι → Hyperreal := fun j => (pl_N8 y (Sm.erase j)).coeff k with hcdef
  have hcf : ∀ j, 0 ≤ ArchimedeanClass.mk (c j) := fun j => (red_N101 y _ (fun i _ => hyf i) k).1
  have hcs : ∀ j ∈ B, 0 < e * ArchimedeanClass.stdPart (c j) := by
    intro j hj
    have hjA : j ∉ A := Finset.disjoint_right.mp hAB hj
    rw [hcdef]; simp only
    rw [(red_N101 y _ (fun i _ => hyf i) k).2,
      show Sm.erase j = A ∪ B.erase j by
        rw [← hU, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hjA]]
    exact he A (B.erase j) (hAB.mono_right (Finset.erase_subset _ _)) rfl
      (Finset.card_erase_of_mem hj) hwA (fun i hi => hwB i (Finset.mem_of_mem_erase hi))
  set e1 : Hyperreal := ((e * (b - a) : ℝ) : Hyperreal) with he1
  have hr : ∀ r : ℝ, 0 ≤ ArchimedeanClass.mk (r : Hyperreal) ∧
      ArchimedeanClass.stdPart (r : Hyperreal) = r := fun r =>
    ⟨ArchimedeanClass.mk_map_nonneg_of_archimedean Hyperreal.coeRingHom r,
      ArchimedeanClass.stdPart_map_real Hyperreal.coeRingHom r⟩
  have hnum : ∀ j ∈ B, 0 < ArchimedeanClass.stdPart (e1 * (y j * c j)) := by
    intro j hj
    rw [ArchimedeanClass.stdPart_mul (hr _).1 (fin_mul_N101 (hyf j) (hcf j)), (hr _).2,
      ArchimedeanClass.stdPart_mul (hyf j) (hcf j), show ArchimedeanClass.stdPart (y j) = b - a from
        hwB j hj]
    have := mul_pos (hcs j hj) (pow_pos (abs_pos.mpr hD) 2)
    rw [sq_abs] at this
    linarith
  obtain ⟨e2, ⟨he2f, he2s⟩, hd⟩ : ∃ e2 : Hyperreal, (0 ≤ ArchimedeanClass.mk e2 ∧
      ArchimedeanClass.stdPart e2 ≠ 0) ∧ ∀ j ∈ B, 0 < e2 * (u i0 - u j)⁻¹ := by
    rcases hext with h | h
    · exact ⟨-1, by simp, fun j hj => by
        have := inv_lt_zero.mpr (sub_neg.mpr (h j (hm j (hsmB j hj)))); linarith⟩
    · exact ⟨1, by simp, fun j hj => by
        have := inv_pos.mpr (sub_pos.mpr (h j (hm j (hsmB j hj)))); linarith⟩
  set t : ι → Hyperreal := fun j => y j * c j / (u i0 - u j) with ht
  have htpos : ∀ j ∈ B, 0 < e1 * e2 * t j := fun j hj => by
    have := mul_pos (pos_of_st_N101 (hnum j hj)) (hd j hj)
    rw [ht]; simp only
    rw [div_eq_mul_inv]
    linarith
  have hsum : ∑ j ∈ A, t j + ∑ j ∈ B, t j = 0 := by
    rw [← Finset.sum_union hAB, hU]; exact key
  have hAf : 0 ≤ ArchimedeanClass.mk (∑ j ∈ A, t j) := by
    refine fin_sum_N101 A t fun j hj => ?_
    have h1 : ArchimedeanClass.stdPart (u i0 - u j) = b - a := by
      rw [st_sub_N101 (hfin i0) (hfin j), hb, (Finset.mem_filter.mp hj).2]
    have h2 := fin_of_st_N101 (h1.trans_ne hD)
    rw [ht]; simp only
    rw [div_eq_mul_inv]
    refine fin_mul_N101 (fin_mul_N101 (hyf j) (hcf j)) ?_
    rw [ArchimedeanClass.mk_inv, h2, neg_zero]
  obtain ⟨j, hj⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  have hle : e1 * e2 * t j ≤ - (e1 * e2 * ∑ j ∈ A, t j) := by
    have h1 := Finset.single_le_sum (f := fun j => e1 * e2 * t j) (fun i hi => (htpos i hi).le) hj
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ j ∈ B, t j = - ∑ j ∈ A, t j := by linear_combination hsum
    rw [h2, mul_neg] at h1
    exact h1
  have htf : 0 ≤ ArchimedeanClass.mk (e1 * e2 * t j) := by
    have h1 := ArchimedeanClass.mk_le_mk_of_abs (a := e1 * e2 * t j)
      (b := - (e1 * e2 * ∑ j ∈ A, t j))
      (by rw [abs_of_pos (htpos j hj)]; exact hle.trans (le_abs_self _))
    refine le_trans ?_ h1
    rw [ArchimedeanClass.mk_neg]
    exact fin_mul_N101 (fin_mul_N101 (hr _).1 he2f) hAf
  have hdf := fin_sub_N101 (hfin i0) (hfin j)
  have hds : ArchimedeanClass.stdPart (u i0 - u j) = 0 := by
    rw [st_sub_N101 (hfin i0) (hfin j), hb, (hst j).resolve_left (Finset.mem_filter.mp hj).2, sub_self]
  have hne : u i0 - u j ≠ 0 := by
    intro h1
    have := hd j hj
    rw [h1] at this
    simp at this
  have hfinal : e2 * (e1 * (y j * c j)) = e1 * e2 * t j * (u i0 - u j) := by
    rw [ht]; simp only
    field_simp
  have h3 := congrArg ArchimedeanClass.stdPart hfinal
  rw [ArchimedeanClass.stdPart_mul htf hdf, hds, mul_zero, ArchimedeanClass.stdPart_mul he2f
    (fin_mul_N101 (hr _).1 (fin_mul_N101 (hyf j) (hcf j)))] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact he2s h4
  · exact absurd h4 (hnum j hj).ne'
end P39
open P39
theorem final : Recon.Statements.S_found_distinct_walks__sign_rows := by
  refine ⟨fun ι _ u hu w hw a h d hd hcl => sign_test_classes u hu w hw a h d hd hcl,
    fun ι _ y hy hpos w hw K N h d hd hcl => laurent_test_classes y hy hpos w hw K N h d hd hcl,
    fun ι _ u σ ρ p s h => ⟨row_bound u σ ρ p s h,
      fun i0 h0 hrec hside hext => extreme_row u σ ρ p s h i0 h0 hrec hside hext,
      fun hs i0 h0 hρ0 hrec hend => end_row u σ ρ p s h hs i0 h0 hρ0 hrec hend,
      fun a b hab hfin hst hρf hρa hl i0 h0 hb hrec hext hbal =>
        pole_class_row u σ ρ p s h a b hab hfin hst hρf hρa hl i0 h0 hb hrec hext hbal⟩⟩
end Recon.Checked.L_found_distinct_walks__sign_rows

theorem Recon.Checked.L_found_distinct_walks__sign_rows : Recon.Statements.S_found_distinct_walks__sign_rows :=
  Recon.Checked.L_found_distinct_walks__sign_rows.final
