import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Statements.S_found_distinct_walks__residue_powers

namespace Recon.Checked.L_found_distinct_walks__residue_powers
namespace P1
open Classical Filter
noncomputable def resid (N D : Polynomial ℝ) (a : ℝ) (μ : ℕ) : ℝ :=
  PowerSeries.coeff (μ - 1)
    (((N.comp (Polynomial.X + Polynomial.C a) : Polynomial ℝ) : PowerSeries ℝ) *
      ((D.comp (Polynomial.X + Polynomial.C a) : Polynomial ℝ) : PowerSeries ℝ)⁻¹)
end P1
open P1
open Classical Polynomial
namespace P42
noncomputable def lvlDen (A : Finset ℝ) (m : ℝ → ℕ) (a : ℝ) : Polynomial ℝ :=
  ∏ b ∈ A.erase a, (X - C b) ^ m b
end P42
open P42
namespace P45
open Classical Polynomial
theorem resid_lin (N1 N2 D : Polynomial ℝ) (c : ℝ) (a : ℝ) (μ : ℕ) :
    resid (N1 + C c * N2) D a μ = resid N1 D a μ + c * resid N2 D a μ := by
  simp only [resid, add_comp, mul_comp, C_comp, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_C, add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]
theorem resid_shift (N D : Polynomial ℝ) (a : ℝ) (μ J : ℕ) (hμ : 1 ≤ μ) :
    resid ((X - C a) ^ J * N) D a μ = if J < μ then resid N D a (μ - J) else 0 := by
  have h : (X - C a : Polynomial ℝ).comp (X + C a) = X := by simp
  simp only [resid, mul_comp, pow_comp, h, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, mul_assoc, PowerSeries.coeff_X_pow_mul']
  by_cases hJ : J < μ
  · rw [ite_eq_left hJ, ite_eq_left (by omega), show μ - 1 - J = μ - J - 1 by omega]
  · rw [ite_eq_right hJ, ite_eq_right (by omega)]
theorem resid_cancel (N D E : Polynomial ℝ) (a : ℝ) (μ : ℕ) (hD : D.eval a ≠ 0)
    (hE : E.eval a ≠ 0) : resid (N * E) (D * E) a μ = resid N D a μ := by
  have h : PowerSeries.constantCoeff ((E.comp (X + C a) : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
    simpa [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp] using hE
  simp only [resid, mul_comp, Polynomial.coe_mul, PowerSeries.mul_inv_rev]
  congr 1
  rw [mul_assoc, ← mul_assoc _ (_)⁻¹ (_)⁻¹, PowerSeries.mul_inv_cancel _ h, one_mul]
end P45
open P45
namespace P49
open Classical Polynomial
lemma inv_prod_R81 {κ : Type} (T : Finset κ) (f : κ → PowerSeries ℝ) :
    (∏ b ∈ T, f b)⁻¹ = ∏ b ∈ T, (f b)⁻¹ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, PowerSeries.mul_inv_rev,
      ih, mul_comm]
lemma rescale_inv_R81 (s : ℝ) (f : PowerSeries ℝ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.rescale s f⁻¹ = (PowerSeries.rescale s f)⁻¹ := by
  symm
  rw [PowerSeries.inv_eq_iff_mul_eq_one, ← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
lemma rescale_lin_R81 (s : ℝ) (hs : s * s = 1) (c : ℝ) :
    PowerSeries.rescale s (PowerSeries.X + PowerSeries.C c) =
      PowerSeries.C s * (PowerSeries.X + PowerSeries.C (s * c)) := by
  have h : PowerSeries.rescale s (PowerSeries.C c) = PowerSeries.C c := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · simp [h]
    · simp
  rw [map_add, h, mul_add, ← map_mul, ← mul_assoc, hs, one_mul, PowerSeries.rescale_X]
lemma twist_R81 (A : Finset ℝ) (m : ℝ → ℕ) (a u : ℝ) (K μ : ℕ) (s : ℝ) (hs : s * s = 1)
    (h : PowerSeries.coeff (μ - 1) ((PowerSeries.X + PowerSeries.C (s * (a - u))) ^ K *
      ∏ b ∈ A.erase a, ((PowerSeries.X + PowerSeries.C (s * (a - b))) ^ m b)⁻¹) ≠ 0) :
    resid ((X - C u) ^ K) (lvlDen A m a) a μ ≠ 0 := by
  intro h0
  apply h
  have hs0 : s ≠ 0 := left_ne_zero_of_mul (hs ▸ one_ne_zero)
  have e : ∀ c : ℝ, (((X - C c).comp (X + C a) : ℝ[X]) : PowerSeries ℝ) =
      PowerSeries.X + PowerSeries.C (a - c) := by
    intro c
    simp only [sub_comp, X_comp, C_comp, Polynomial.coe_sub, Polynomial.coe_add,
      Polynomial.coe_X, Polynomial.coe_C, map_sub]
    ring
  have h1 : PowerSeries.coeff (μ - 1) ((PowerSeries.X + PowerSeries.C (a - u)) ^ K *
      ∏ b ∈ A.erase a, ((PowerSeries.X + PowerSeries.C (a - b)) ^ m b)⁻¹) = 0 := by
    have e2 : (((lvlDen A m a).comp (X + C a) : ℝ[X]) : PowerSeries ℝ) =
        ∏ b ∈ A.erase a, (PowerSeries.X + PowerSeries.C (a - b)) ^ m b := by
      rw [lvlDen, Polynomial.prod_comp, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, pow_comp, Polynomial.coe_pow, e]
    rw [← h0, resid, e2, inv_prod_R81, pow_comp, Polynomial.coe_pow, e]
  have h2 : PowerSeries.rescale s ((PowerSeries.X + PowerSeries.C (a - u)) ^ K *
      ∏ b ∈ A.erase a, ((PowerSeries.X + PowerSeries.C (a - b)) ^ m b)⁻¹) =
      PowerSeries.C (s ^ K * ∏ b ∈ A.erase a, (s ^ m b)⁻¹) *
      ((PowerSeries.X + PowerSeries.C (s * (a - u))) ^ K *
      ∏ b ∈ A.erase a, ((PowerSeries.X + PowerSeries.C (s * (a - b))) ^ m b)⁻¹) := by
    rw [map_mul, map_pow, rescale_lin_R81 s hs, map_prod]
    have : ∀ b ∈ A.erase a, PowerSeries.rescale s
        ((PowerSeries.X + PowerSeries.C (a - b)) ^ m b)⁻¹ = PowerSeries.C (s ^ m b)⁻¹ *
          ((PowerSeries.X + PowerSeries.C (s * (a - b))) ^ m b)⁻¹ := by
      intro b hb
      have hab : a - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
      rw [rescale_inv_R81 _ _ (by simp [hab]), map_pow, rescale_lin_R81 s hs, mul_pow,
        PowerSeries.mul_inv_rev, mul_comm, ← map_pow, PowerSeries.C_inv]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, mul_pow,
      map_mul PowerSeries.C (s ^ K), map_prod, map_pow PowerSeries.C s K]
    ring
  have h3 := congrArg (PowerSeries.coeff (μ - 1)) h2
  rw [PowerSeries.coeff_rescale, h1, mul_zero, PowerSeries.coeff_C_mul] at h3
  refine (mul_eq_zero.mp h3.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hs0) ?_)
  exact Finset.prod_ne_zero_iff.mpr fun b _ => inv_ne_zero (pow_ne_zero _ hs0)
def Sg_R81 (f : PowerSeries ℝ) : Prop := ∃ s : ℝ, ∀ k, 0 < s * PowerSeries.coeff k f
lemma Sg_mul_R81 {f g : PowerSeries ℝ} (hf : Sg_R81 f) (hg : Sg_R81 g) : Sg_R81 (f * g) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨r, hr⟩ := hg
  refine ⟨s * r, fun k => ?_⟩
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_pos (fun x _ => ?_) ⟨(0, k), by simp⟩
  calc 0 < _ := mul_pos (hs x.1) (hr x.2)
    _ = _ := by ring
lemma Sg_lin_R81 {c : ℝ} (hc : c < 0) : Sg_R81 (PowerSeries.X + PowerSeries.C c)⁻¹ := by
  have h : (PowerSeries.X + PowerSeries.C c)⁻¹ =
      PowerSeries.mk fun k => -((-c)⁻¹) ^ (k + 1) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hc.ne])]
    ext k
    rw [mul_add, map_add, PowerSeries.coeff_mul_C]
    have hc' : (-c)⁻¹ * c = -1 := by field_simp [hc.ne]
    cases k with
    | zero => simp [hc.ne]
    | succ k =>
      rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), pow_succ _ (k + 1)]
      linear_combination -((-c)⁻¹) ^ (k + 1) * hc'
  refine ⟨-1, fun k => ?_⟩
  rw [h, PowerSeries.coeff_mk]
  have : 0 < ((-c)⁻¹) ^ (k + 1) := pow_pos (inv_pos.mpr (neg_pos.mpr hc)) _
  linarith
lemma Sg_pow_R81 {f : PowerSeries ℝ} (hf : Sg_R81 f⁻¹) (m : ℕ) (hm : 1 ≤ m) : Sg_R81 (f ^ m)⁻¹ := by
  induction m, hm using Nat.le_induction with
  | base => simpa using hf
  | succ m _ ih => rw [pow_succ, PowerSeries.mul_inv_rev]; exact Sg_mul_R81 hf ih
lemma pow_coeff_R81 (c : ℝ) (K k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.X + PowerSeries.C c) ^ K) = c ^ (K - k) * K.choose k := by
  rw [← Polynomial.coeff_X_add_C_pow, ← Polynomial.coeff_coe]
  simp
lemma end_R81 (A : Finset ℝ) (m : ℝ → ℕ) (hm : ∀ b ∈ A, 1 ≤ m b) (a u : ℝ) (K μ : ℕ)
    (hA : (A.erase a).Nonempty) (s : ℝ) (hs : s * s = 1) (hu : K = 0 ∨ 0 < s * (a - u))
    (hb : ∀ b ∈ A, b ≠ a → s * (a - b) < 0) :
    resid ((X - C u) ^ K) (lvlDen A m a) a μ ≠ 0 := by
  refine twist_R81 A m a u K μ s hs ?_
  obtain ⟨σ, hσ⟩ : Sg_R81 (∏ b ∈ A.erase a,
      ((PowerSeries.X + PowerSeries.C (s * (a - b))) ^ m b)⁻¹) :=
    Finset.prod_induction_nonempty _ Sg_R81 (fun _ _ => Sg_mul_R81) hA fun b hb' => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hb'
      exact Sg_pow_R81 (Sg_lin_R81 (hb b h2 h1)) _ (hm b h2)
  have hn : ∀ k, 0 ≤ PowerSeries.coeff k
      ((PowerSeries.X + PowerSeries.C (s * (a - u))) ^ K : PowerSeries ℝ) := by
    intro k
    rw [pow_coeff_R81]
    rcases hu with rfl | hu
    · simp
    · positivity
  have h0 : 0 < PowerSeries.coeff 0
      ((PowerSeries.X + PowerSeries.C (s * (a - u))) ^ K : PowerSeries ℝ) := by
    rw [pow_coeff_R81]
    rcases hu with rfl | hu
    · simp
    · simpa using pow_pos hu K
  refine right_ne_zero_of_mul (a := σ) (ne_of_gt ?_)
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_pos' (fun x _ => ?_) ⟨(0, μ - 1), by simp, ?_⟩
  · calc 0 ≤ _ := mul_nonneg (hn x.1) (hσ x.2).le
      _ = _ := by ring
  · calc 0 < _ := mul_pos h0 (hσ (μ - 1))
      _ = _ := by ring
lemma degC_R81 (c : ℝ) (p : ℝ[X]) : (C c * p).degree ≤ p.degree := by
  rw [C_mul']; exact degree_smul_le _ _
noncomputable def Tm_R81 (A : Finset ℝ) (m : ℝ → ℕ) : ℝ[X] := ∏ b ∈ A, (X - C b) ^ (m b - 1)
lemma lvlDen_eval_R81 (A : Finset ℝ) (m : ℝ → ℕ) (a : ℝ) : (lvlDen A m a).eval a ≠ 0 := by
  rw [lvlDen, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
  have := Finset.ne_of_mem_erase hb
  simpa [sub_eq_zero] using fun h : a = b => absurd h.symm this
lemma lvlDen_degree_R81 (A : Finset ℝ) (m : ℝ → ℕ) (a : ℝ) :
    (lvlDen A m a).degree = ((∑ b ∈ A.erase a, m b : ℕ) : WithBot ℕ) := by
  rw [lvlDen, degree_prod]
  simp [degree_pow, degree_X_sub_C]
lemma primitive_R81 (A : Finset ℝ) : ∀ (M : ℕ) (m : ℝ → ℕ), (∀ a ∈ A, 1 ≤ m a) →
    ∑ a ∈ A, (m a - 1) = M → ∀ P : ℝ[X], P.degree < ((∑ a ∈ A, m a : ℕ) : WithBot ℕ) →
    (∀ a ∈ A, resid P (lvlDen A m a) a (m a) = 0) →
    ∃ N : ℝ[X], N.degree < (M : WithBot ℕ) ∧
      (derivative N * Tm_R81 A m - N * derivative (Tm_R81 A m)) * ∏ a ∈ A, (X - C a) =
        P * Tm_R81 A m := by
  intro M
  induction M with
  | zero =>
    intro m hm hM P hP hres
    have h1 : ∀ a ∈ A, m a = 1 := fun a ha => by
      have := Finset.sum_eq_zero_iff.mp hM a ha
      have := hm a ha
      omega
    have hP0 : P = 0 := by
      refine eq_zero_of_degree_lt_of_eval_finset_eq_zero A ?_ fun a ha => ?_
      · rw [Finset.sum_congr rfl h1] at hP
        simpa using hP
      · have h2 := hres a ha
        rw [h1 a ha, resid, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_inv, mul_eq_zero] at h2
        rcases h2 with h2 | h2
        · simpa [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp] using h2
        · exact absurd (inv_eq_zero.mp h2) (by
            simpa [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp] using
              lvlDen_eval_R81 A m a)
    exact ⟨0, by simp, by simp [hP0]⟩
  | succ M ih =>
    intro m hm hM P hP hres
    obtain ⟨a, ha, hma⟩ : ∃ a ∈ A, m a - 1 ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨μ, hμ⟩ : ∃ μ, m a = μ + 2 := ⟨m a - 2, by omega⟩
    set m' := Function.update m a (μ + 1) with hm'
    have ma' : m' a = μ + 1 := Function.update_self ..
    have mb' : ∀ b, b ≠ a → m' b = m b := fun b hb => Function.update_of_ne hb ..
    set E := lvlDen A m a with hE
    have hEa : E.eval a ≠ 0 := lvlDen_eval_R81 A m a
    have hE' : lvlDen A m' a = E :=
      Finset.prod_congr rfl fun b hb => by rw [mb' b (Finset.ne_of_mem_erase hb)]
    set c : ℝ := -P.eval a / (((μ : ℝ) + 1) * E.eval a) with hc
    have hroot : (P + C (((μ : ℝ) + 1) * c) * E).IsRoot a := by
      have : ((μ : ℝ) + 1) ≠ 0 := by positivity
      simp only [IsRoot.def, eval_add, eval_mul, eval_C, hc]
      field_simp
      ring
    obtain ⟨P1, hP1⟩ := dvd_iff_isRoot.mpr hroot
    have s1 := Finset.add_sum_erase A m ha
    have s2 := Finset.add_sum_erase A m' ha
    have s3 : ∑ b ∈ A.erase a, m' b = ∑ b ∈ A.erase a, m b :=
      Finset.sum_congr rfl fun b hb => mb' b (Finset.ne_of_mem_erase hb)
    have s4 := Finset.add_sum_erase A (fun b => m b - 1) ha
    have s5 := Finset.add_sum_erase A (fun b => m' b - 1) ha
    have s6 : ∑ b ∈ A.erase a, (m' b - 1) = ∑ b ∈ A.erase a, (m b - 1) :=
      Finset.sum_congr rfl fun b hb => by rw [mb' b (Finset.ne_of_mem_erase hb)]
    simp only [ma', hμ] at s1 s2 s4 s5
    have hdP1 : P1.degree < ((∑ b ∈ A, m' b : ℕ) : WithBot ℕ) := by
      by_cases h0 : P1 = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      have h1 : ((X - C a) * P1).degree < ((∑ b ∈ A, m b : ℕ) : WithBot ℕ) := by
        rw [← hP1]
        refine (degree_add_le _ _).trans_lt (max_lt hP ?_)
        refine (degC_R81 _ _).trans_lt ?_
        rw [hE, lvlDen_degree_R81]
        exact_mod_cast (by omega : ∑ b ∈ A.erase a, m b < ∑ b ∈ A, m b)
      rw [degree_mul, degree_X_sub_C, degree_eq_natDegree h0] at h1
      rw [degree_eq_natDegree h0]
      have h2 : 1 + P1.natDegree < ∑ b ∈ A, m b := by exact_mod_cast h1
      exact_mod_cast (by omega : P1.natDegree < ∑ b ∈ A, m' b)
    have hres' : ∀ b ∈ A, resid P1 (lvlDen A m' b) b (m' b) = 0 := by
      intro b hb
      by_cases hba : b = a
      · subst hba
        have h1 := resid_shift P1 E b (μ + 2) 1 (by omega)
        rw [ite_eq_left (by omega), pow_one, ← hP1, resid_lin, ← hμ, hres b hb, hμ] at h1
        have h2 : resid E E b (μ + 2) = 0 := by
          rw [resid, PowerSeries.mul_inv_cancel, PowerSeries.coeff_one, ite_eq_right (by omega)]
          simpa [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp] using hEa
        rw [h2] at h1
        rw [hE', ma']
        simpa using h1.symm
      · have hab : a ∈ A.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
        have e1 : lvlDen A m b = lvlDen A m' b * (X - C a) := by
          rw [lvlDen, lvlDen, ← Finset.mul_prod_erase _ _ hab, ← Finset.mul_prod_erase _ _ hab,
            hμ, ma']
          have : ∏ x ∈ (A.erase b).erase a, (X - C x) ^ m' x =
              ∏ x ∈ (A.erase b).erase a, (X - C x) ^ m x :=
            Finset.prod_congr rfl fun x hx => by rw [mb' x (Finset.ne_of_mem_erase hx)]
          rw [this]
          ring
        have e2 : E = (X - C b) ^ m b * ∏ x ∈ (A.erase a).erase b, (X - C x) ^ m x :=
          (Finset.mul_prod_erase _ (fun x => (X - C x) ^ m x)
            (Finset.mem_erase.mpr ⟨hba, hb⟩)).symm
        rw [mb' b hba, ← resid_cancel P1 (lvlDen A m' b) (X - C a) b (m b)
          (lvlDen_eval_R81 A m' b) (by simpa [sub_eq_zero] using hba), ← e1, mul_comm P1, ← hP1,
          resid_lin, hres b hb, e2, resid_shift _ _ _ _ _ (hm b hb), ite_eq_right (lt_irrefl _)]
        simp
    obtain ⟨N1, hN1, hN2⟩ := ih m' (fun b hb => by
      by_cases hba : b = a
      · rw [hba, ma']; omega
      · rw [mb' b hba]; exact hm b hb) (by omega) P1 hdP1 hres'
    set T0 := ∏ b ∈ A.erase a, (X - C b) ^ (m b - 1) with hT0
    set A0 := ∏ b ∈ A.erase a, (X - C b) with hA0
    have t1 : Tm_R81 A m' = (X - C a) ^ μ * T0 := by
      rw [Tm_R81, ← Finset.mul_prod_erase _ _ ha, ma', Nat.add_sub_cancel]
      congr 1
      exact Finset.prod_congr rfl fun b hb => by rw [mb' b (Finset.ne_of_mem_erase hb)]
    have t2 : Tm_R81 A m = (X - C a) * ((X - C a) ^ μ * T0) := by
      rw [Tm_R81, ← Finset.mul_prod_erase _ _ ha, hμ, show μ + 2 - 1 = μ + 1 by omega]
      ring
    have t3 : ∏ b ∈ A, (X - C b) = (X - C a) * A0 := (Finset.mul_prod_erase _ _ ha).symm
    have t4 : E = T0 * A0 := by
      rw [hE, lvlDen, hT0, hA0, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [← pow_succ, Nat.sub_add_cancel (hm b (Finset.mem_of_mem_erase hb))]
    have hLS : (X - C a) * derivative ((X - C a) ^ μ) = C (μ : ℝ) * (X - C a) ^ μ := by
      cases μ with
      | zero => simp
      | succ μ => rw [derivative_X_sub_C_pow]; simp; ring
    rw [t1, t3] at hN2
    refine ⟨(X - C a) * N1 + C c * T0, ?_, ?_⟩
    · have hT0d : T0.degree = ((∑ b ∈ A.erase a, (m b - 1) : ℕ) : WithBot ℕ) := by
        rw [hT0, degree_prod]; simp [degree_pow, degree_X_sub_C]
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · by_cases h0 : N1 = 0
        · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        rw [degree_eq_natDegree h0] at hN1
        rw [degree_mul, degree_X_sub_C, degree_eq_natDegree h0]
        have h2 : N1.natDegree < M := by exact_mod_cast hN1
        exact_mod_cast (by omega : 1 + N1.natDegree < M + 1)
      · refine (degC_R81 _ _).trans_lt ?_
        rw [hT0d]
        exact_mod_cast (by omega : ∑ b ∈ A.erase a, (m b - 1) < M + 1)
    · rw [t2, t3]
      rw [t4] at hP1
      generalize (X - C a) ^ μ = S at *
      have hX : derivative (X - C a) = 1 := derivative_X_sub_C a
      simp only [map_add, derivative_mul, derivative_C, hX] at hN2 ⊢
      have hCμ : (C (((μ : ℝ) + 1) * c) : ℝ[X]) = (C (μ : ℝ) + 1) * C c := by simp
      rw [hCμ] at hP1
      linear_combination (X - C a) ^ 2 * hN2 - (X - C a) * S * T0 * hP1 -
        C c * T0 ^ 2 * (X - C a) * A0 * hLS
lemma lag_R81 (u : ℝ) (s : Multiset ℝ) (q : ℝ[X]) (hq : q = (s.map fun a => X - C a).prod)
    (h : q.eval u ≠ 0) :
    0 ≤ (derivative q).eval u ^ 2 - q.eval u * (derivative (derivative q)).eval u ∧
      (s ≠ 0 → 0 < (derivative q).eval u ^ 2 - q.eval u * (derivative (derivative q)).eval u) := by
  induction s using Multiset.induction_on generalizing q with
  | empty => subst hq; simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hq
    set r := (s.map fun a => X - C a).prod
    subst hq
    rw [eval_mul] at h
    have h1 := (ih r rfl (right_ne_zero_of_mul h)).1
    have h2 : 0 < r.eval u ^ 2 := by have := right_ne_zero_of_mul h; positivity
    have h3 := mul_nonneg (sq_nonneg (u - a)) h1
    have h4 : 0 < (derivative ((X - C a) * r)).eval u ^ 2 -
        ((X - C a) * r).eval u * (derivative (derivative ((X - C a) * r))).eval u := by
      simp only [derivative_mul, derivative_X_sub_C, map_add, eval_add, eval_mul, eval_sub,
        eval_X, eval_C, one_mul]
      nlinarith
    exact ⟨h4.le, fun _ => h4⟩
lemma splits_der_R81 {p : ℝ[X]} (hp : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := card_roots_le_derivative p
  have h2 := natDegree_derivative_le p
  have h3 := card_roots' (derivative p)
  by_cases h : p.natDegree = 0
  · rw [derivative_of_natDegree_zero h]; simp
  omega
lemma inherit_R81 {p : ℝ[X]} (hp : p.Splits) (u : ℝ) (j : ℕ) (h0 : derivative^[j] p ≠ 0)
    (h1 : (derivative^[j] p).eval u = 0) (h2 : (derivative^[j + 1] p).eval u = 0) :
    p.eval u = 0 := by
  have hs : ∀ j, (derivative^[j] p).Splits := fun j => by
    induction j with
    | zero => exact hp
    | succ j ih => rw [Function.iterate_succ_apply']; exact splits_der_R81 ih
  induction j with
  | zero => exact h1
  | succ j ih =>
    have hne : derivative^[j] p ≠ 0 := fun h => h0 (by
      rw [Function.iterate_succ_apply', h, map_zero])
    refine ih hne ?_ h1
    by_contra hc
    set q := derivative^[j] p
    rw [Function.iterate_succ_apply'] at h0 h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h2
    have hq := (hs j).eq_prod_roots
    have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    change q = C q.leadingCoeff * (q.roots.map fun a => X - C a).prod at hq
    set r := (q.roots.map fun a => X - C a).prod with hr
    have hroots : q.roots ≠ 0 := by
      intro h
      rw [hr, h] at hq
      apply h0
      change derivative q = 0
      rw [hq]; simp
    have hru : r.eval u ≠ 0 := by
      intro h; apply hc; rw [hq]; simp [h]
    have h3 := (lag_R81 u q.roots r hr hru).2 hroots
    have d1 : (derivative r).eval u = 0 := by
      have h4 : (derivative q).eval u = 0 := h1
      rw [hq] at h4
      simpa [derivative_C_mul, hlc] using h4
    have d2 : (derivative (derivative r)).eval u = 0 := by
      have h4 : (derivative (derivative q)).eval u = 0 := h2
      rw [hq] at h4
      simpa [derivative_C_mul, hlc] using h4
    rw [d1, d2] at h3
    simp at h3
lemma three_R81 (A : Finset ℝ) (hA : 3 ≤ A.card) (m : ℝ → ℕ) (hm : ∀ a ∈ A, 1 ≤ m a)
    (K : ℕ) (hK : K + 2 ≤ ∑ a ∈ A, m a) (u : ℝ) (hu : u ∉ A)
    (hres : ∀ a ∈ A, resid ((X - C u) ^ K) (lvlDen A m a) a (m a) = 0) : False := by
  obtain ⟨N, hN, hode⟩ := primitive_R81 A _ m hm rfl ((X - C u) ^ K) (by
    rw [degree_pow, degree_X_sub_C]
    simpa using (by exact_mod_cast (by omega : K < ∑ a ∈ A, m a) :
      (K : WithBot ℕ) < ((∑ a ∈ A, m a : ℕ) : WithBot ℕ))) hres
  set T := Tm_R81 A m with hT
  set Q := ∏ a ∈ A, (X - C a) with hQ
  have hTm : T.Monic := monic_prod_of_monic _ _ fun b _ => (monic_X_sub_C b).pow _
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C b
  have hTd : T.natDegree = ∑ a ∈ A, (m a - 1) := by
    rw [hT, Tm_R81, natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C b).pow _]
    simp [natDegree_pow]
  have hQd : Q.natDegree = A.card := by
    rw [hQ, natDegree_prod_of_monic _ _ fun b _ => monic_X_sub_C b]; simp
  have hne : ∀ b ∈ A, u - b ≠ 0 := fun b hb => sub_ne_zero.mpr fun h => hu (h ▸ hb)
  have hTu : T.eval u ≠ 0 := by
    rw [hT, Tm_R81, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b hb => by simpa using pow_ne_zero _ (hne b hb)
  have hQu : Q.eval u ≠ 0 := by
    rw [hQ, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b hb => by simpa using hne b hb
  have hTs : T.Splits := by
    rw [hT, Tm_R81]
    exact Splits.prod fun b _ => (Splits.X_sub_C b).pow _
  have hLne : (X - C u : ℝ[X]) ≠ 0 := X_sub_C_ne_zero u
  have hrhs : (X - C u) ^ K * T ≠ 0 := mul_ne_zero (pow_ne_zero _ hLne) hTm.ne_zero
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hrhs (by rw [← hode]; simp)
  rw [degree_eq_natDegree hN0, ← hTd] at hN
  have hNT : N.natDegree < T.natDegree := by exact_mod_cast hN
  have hdeg : N.natDegree + A.card ≤ K + 1 := by
    set W := derivative N * T - N * derivative T with hW
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hN0
    have hWc : W.coeff (N.natDegree + (T.natDegree - 1)) ≠ 0 := by
      have c2 : (N * derivative T).coeff (N.natDegree + (T.natDegree - 1)) =
          N.leadingCoeff * T.natDegree := by
        rw [coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le T), coeff_derivative,
          Nat.sub_add_cancel (by omega), coeff_natDegree, coeff_natDegree, hTm.leadingCoeff]
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
      have c1 : (derivative N * T).coeff (N.natDegree + (T.natDegree - 1)) =
          N.leadingCoeff * N.natDegree := by
        by_cases h0 : N.natDegree = 0
        · rw [derivative_of_natDegree_zero h0]; simp [h0]
        · rw [show N.natDegree + (T.natDegree - 1) = (N.natDegree - 1) + T.natDegree by omega,
            coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le N) le_rfl, coeff_derivative,
            Nat.sub_add_cancel (by omega), coeff_natDegree, coeff_natDegree, hTm.leadingCoeff]
          rw [Nat.cast_sub (by omega)]
          push_cast; ring
      rw [hW, coeff_sub, c1, c2, ← mul_sub]
      refine mul_ne_zero hlc (sub_ne_zero.mpr ?_)
      exact_mod_cast hNT.ne
    have hW0 : W ≠ 0 := fun h => hWc (by rw [h, coeff_zero])
    have h1 := le_natDegree_of_ne_zero hWc
    have h2 := congrArg natDegree hode
    rw [natDegree_mul hW0 hQm.ne_zero, natDegree_mul (pow_ne_zero _ hLne) hTm.ne_zero,
      natDegree_pow, natDegree_X_sub_C, hQd] at h2
    omega
  set c := N.eval u / T.eval u with hc
  set H := N - C c * T with hH
  have hodeH : (derivative H * T - H * derivative T) * Q = (X - C u) ^ K * T := by
    rw [← hode, hH]
    simp only [map_sub, derivative_C_mul]
    ring
  have hH0 : H ≠ 0 := by
    intro h
    exact hrhs (by rw [← hodeH, h]; simp)
  have hdvd : ∀ j ≤ K, (X - C u) ^ (j + 1) ∣ H := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [zero_add, pow_one, dvd_iff_isRoot, IsRoot.def, hH, eval_sub, eval_mul, eval_C, hc]
      field_simp
      ring
    | succ i ih =>
      intro hi
      obtain ⟨G, hG⟩ := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k, K = i + (k + 1) := ⟨K - i - 1, by omega⟩
      have h1 : ((C ((i : ℝ) + 1) * G + (X - C u) * derivative G) * T -
          (X - C u) * G * derivative T) * Q = (X - C u) ^ (k + 1) * T := by
        refine mul_left_cancel₀ (pow_ne_zero i hLne) ?_
        have h2 := hodeH
        rw [hG, derivative_mul, derivative_X_sub_C_pow, hk] at h2
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h2
        have h3 : (C ((i : ℝ) + 1) : ℝ[X]) = (i : ℝ[X]) + 1 := by simp
        rw [h3]
        simp only [map_add, map_natCast, map_one] at h2
        linear_combination h2
      have h4 := congrArg (eval u) h1
      simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_pow, sub_self, zero_mul,
        add_zero, sub_zero, zero_pow (Nat.succ_ne_zero k)] at h4
      have h5 : ((i : ℝ) + 1) ≠ 0 := by positivity
      have h6 : G.eval u = 0 := by
        simpa [h5, hTu, hQu] using h4
      obtain ⟨G', hG'⟩ := dvd_iff_isRoot.mpr h6
      exact ⟨G', by rw [hG, hG']; ring⟩
  have hmul : K < rootMultiplicity u H :=
    Nat.lt_of_succ_le ((le_rootMultiplicity_iff hH0).mpr (hdvd K le_rfl))
  have hHd : K + 1 ≤ H.natDegree := by
    have := natDegree_le_of_dvd (hdvd K le_rfl) hH0
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hc0 : c ≠ 0 := by
    intro h
    rw [hH, h] at hHd
    simp at hHd
    omega
  have hTK : K + 1 ≤ T.natDegree := by
    have h1 := natDegree_sub_le N (C c * T)
    have h2 := natDegree_C_mul_le c T
    rw [← hH] at h1
    have h3 := le_max_iff.mp h1
    omega
  have hder : ∀ j, K - 1 ≤ j → j ≤ K → (derivative^[j] T).eval u = 0 := by
    intro j h1 h2
    have h3 := isRoot_iterate_derivative_of_lt_rootMultiplicity (h2.trans_lt hmul)
    rw [IsRoot.def, hH, iterate_derivative_sub, iterate_derivative_C_mul,
      iterate_derivative_eq_zero (show N.natDegree < j by omega)] at h3
    simpa [hc0] using h3
  refine hTu (inherit_R81 hTs u (K - 1) (fun h => ?_) (hder _ le_rfl (by omega)) (hder _ (by omega) (by omega)))
  have h1 := congrArg (fun p : ℝ[X] => p.coeff (T.natDegree - (K - 1))) h
  simp only [coeff_iterate_derivative, coeff_zero, Nat.sub_add_cancel (show K - 1 ≤ T.natDegree by omega),
    coeff_natDegree, hTm.leadingCoeff] at h1
  have h2 : T.natDegree.descFactorial (K - 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  simp at h1
  omega
theorem resid_lemma81 (A : Finset ℝ) (hA : 2 ≤ A.card) (m : ℝ → ℕ) (hm : ∀ a ∈ A, 1 ≤ m a)
    (K : ℕ) (hK : K + 2 ≤ ∑ a ∈ A, m a) (u : ℝ) (hu : u ∉ A)
    (hres : ∀ a ∈ A, resid ((X - C u) ^ K) (lvlDen A m a) a (m a) = 0) :
    0 < K ∧ A.card = 2 ∧ ∃ x ∈ A, ∃ y ∈ A, x < u ∧ u < y := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, hl, hmin⟩ := A.exists_min_image id hne
  obtain ⟨r, hr, hmax⟩ := A.exists_max_image id hne
  simp only [id] at hmin hmax
  have her : ∀ a ∈ A, (A.erase a).Nonempty := fun a ha =>
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  have hL : ¬ (K = 0 ∨ 0 < 1 * (l - u)) := fun h =>
    end_R81 A m hm l u K _ (her l hl) 1 (by norm_num) h
      (fun b hb hne => by have := lt_of_le_of_ne (hmin b hb) hne.symm; linarith) (hres l hl)
  have hR : ¬ (K = 0 ∨ 0 < -1 * (r - u)) := fun h =>
    end_R81 A m hm r u K _ (her r hr) (-1) (by norm_num) h
      (fun b hb hne => by have := lt_of_le_of_ne (hmax b hb) hne; linarith) (hres r hr)
  push Not at hL hR
  refine ⟨by omega, ?_, l, hl, r, hr, lt_of_le_of_ne (by linarith) fun h => hu (h ▸ hl),
    lt_of_le_of_ne (by linarith) fun h => hu (h ▸ hr)⟩
  by_contra h2
  exact three_R81 A (by omega) m hm K hK u hu hres
end P49
open P49
namespace P51
open Classical Polynomial
def Pc_R82 (n : ℕ) (y k : PowerSeries ℝ) : Prop :=
  ∃ p : ℝ[X], (∀ j, 0 ≤ p.coeff j) ∧ 0 < p.coeff 0 ∧
    PowerSeries.X ^ (n + 1) ∣ k - p.eval₂ PowerSeries.C y
lemma Pc_mul_R82 {n : ℕ} {y k l : PowerSeries ℝ} (hk : Pc_R82 n y k) (hl : Pc_R82 n y l) :
    Pc_R82 n y (k * l) := by
  obtain ⟨p, p1, p2, p3⟩ := hk
  obtain ⟨q, q1, q2, q3⟩ := hl
  refine ⟨p * q, fun j => ?_, by rw [mul_coeff_zero]; exact mul_pos p2 q2, ?_⟩
  · rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (p1 _) (q1 _)
  · rw [eval₂_mul]
    have := dvd_add (Dvd.dvd.mul_right p3 l) (Dvd.dvd.mul_left q3 (p.eval₂ PowerSeries.C y))
    convert this using 1
    ring
lemma Pc_one_R82 (n : ℕ) (y : PowerSeries ℝ) : Pc_R82 n y 1 :=
  ⟨1, fun j => by rw [coeff_one]; split_ifs <;> norm_num, by simp, by simp⟩
lemma Pc_pow_R82 {n : ℕ} {y k : PowerSeries ℝ} (hk : Pc_R82 n y k) (m : ℕ) :
    Pc_R82 n y (k ^ m) := by
  induction m with
  | zero => simpa using Pc_one_R82 n y
  | succ m ih => rw [pow_succ]; exact Pc_mul_R82 ih hk
lemma Pc_lin_R82 (n : ℕ) {β δ : ℝ} (hβ : 0 < β) (hδ : β ≤ δ) :
    Pc_R82 n (PowerSeries.X * (PowerSeries.X + PowerSeries.C β)⁻¹)
      ((PowerSeries.X + PowerSeries.C β) * (PowerSeries.X + PowerSeries.C δ)⁻¹) := by
  have hd : 0 < δ := hβ.trans_le hδ
  set g : PowerSeries ℝ := PowerSeries.X + PowerSeries.C β with hg
  set f : PowerSeries ℝ := PowerSeries.X + PowerSeries.C δ with hf
  have g1 : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hg, hβ.ne'])
  have f1 : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hf, hd.ne'])
  have hr : 0 ≤ (δ - β) / δ := div_nonneg (sub_nonneg.mpr hδ) hd.le
  set r := (δ - β) / δ with hr'
  set y := PowerSeries.X * g⁻¹ with hy
  refine ⟨∑ j ∈ Finset.range (n + 1), C (β / δ * r ^ j) * X ^ j, fun j => ?_, ?_, ?_⟩
  · rw [finsetSum_coeff]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    have : 0 ≤ β / δ * r ^ i := by positivity
    split_ifs <;> simp [this]
  · rw [finsetSum_coeff, Finset.sum_range_succ']
    simp [hβ, hd]
  · have hev : (∑ j ∈ Finset.range (n + 1), C (β / δ * r ^ j) * X ^ j : ℝ[X]).eval₂
        PowerSeries.C y = PowerSeries.C (β / δ) *
          ∑ j ∈ Finset.range (n + 1), (PowerSeries.C r * y) ^ j := by
      rw [eval₂_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow]
      ring
    have hgeo := mul_neg_geom_sum (PowerSeries.C r * y) (n + 1)
    have hfac : f * PowerSeries.C (β / δ) = g * (1 - PowerSeries.C r * y) := by
      have e1 : PowerSeries.C β * PowerSeries.C δ⁻¹ + PowerSeries.C r = (1 : PowerSeries ℝ) := by
        rw [← map_mul, ← map_add, ← map_one (PowerSeries.C (R := ℝ))]
        congr 1
        rw [hr']; field_simp; ring
      have e2 : PowerSeries.C δ * PowerSeries.C δ⁻¹ = (1 : PowerSeries ℝ) := by
        rw [← map_mul, mul_inv_cancel₀ hd.ne', map_one]
      rw [hy, div_eq_mul_inv, map_mul]
      rw [hf]
      linear_combination (PowerSeries.X) * e1 + PowerSeries.C β * e2 +
        PowerSeries.C r * PowerSeries.X * g1 - hg
    have hmain : g * f⁻¹ - PowerSeries.C (β / δ) *
        ∑ j ∈ Finset.range (n + 1), (PowerSeries.C r * y) ^ j =
        g * f⁻¹ * (PowerSeries.C r * y) ^ (n + 1) := by
      linear_combination (PowerSeries.C (β / δ) *
        ∑ j ∈ Finset.range (n + 1), (PowerSeries.C r * y) ^ j) * f1 -
        f⁻¹ * (∑ j ∈ Finset.range (n + 1), (PowerSeries.C r * y) ^ j) * hfac - g * f⁻¹ * hgeo
    rw [hev, hmain, hy]
    refine Dvd.dvd.mul_left (pow_dvd_pow_of_dvd ?_ _) _
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
lemma mid_R82 (A : Finset ℝ) (m : ℝ → ℕ) (a u : ℝ) (haA : a ∈ A) (hma : 1 ≤ m a) (K : ℕ)
    (hK : ∑ b ∈ A, m b ≤ K) (s : ℝ) (hs : s * s = 1) (hu : 0 < s * (a - u))
    (hb : ∀ b ∈ A, b ≠ a → s * (a - u) ≤ s * (a - b)) :
    resid ((X - C u) ^ K) (lvlDen A m a) a (m a) ≠ 0 := by
  refine twist_R81 A m a u K (m a) s hs (ne_of_gt ?_)
  set β := s * (a - u)
  set n := m a - 1 with hn
  set g : PowerSeries ℝ := PowerSeries.X + PowerSeries.C β with hg
  have g1 : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hg, hu.ne'])
  have hsum := Finset.add_sum_erase A m haA
  set M := ∑ b ∈ A.erase a, m b
  obtain ⟨p, p1, p2, q, hq⟩ : Pc_R82 n (PowerSeries.X * g⁻¹) (∏ b ∈ A.erase a,
      (g * (PowerSeries.X + PowerSeries.C (s * (a - b)))⁻¹) ^ m b) :=
    Finset.prod_induction _ (Pc_R82 n (PowerSeries.X * g⁻¹)) (fun _ _ => Pc_mul_R82)
      (Pc_one_R82 _ _) fun b hb' => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hb'
        exact Pc_pow_R82 (Pc_lin_R82 n hu (hb b h2 h1)) _
  have e1 : g ^ K * ∏ b ∈ A.erase a, ((PowerSeries.X + PowerSeries.C (s * (a - b))) ^ m b)⁻¹ =
      g ^ (K - M) * ∏ b ∈ A.erase a,
        (g * (PowerSeries.X + PowerSeries.C (s * (a - b)))⁻¹) ^ m b := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (by omega)]
    simp_rw [PowerSeries.inv_pow]
  have hE : n ≤ K - M := by omega
  have hterm : ∀ j, j ≤ n → g ^ (K - M) * (PowerSeries.X * g⁻¹) ^ j =
      PowerSeries.X ^ j * g ^ (K - M - j) := by
    intro j hj
    obtain ⟨d, hd⟩ : ∃ d, K - M = d + j := ⟨K - M - j, by omega⟩
    rw [hd, Nat.add_sub_cancel, pow_add, mul_pow]
    calc _ = PowerSeries.X ^ j * g ^ d * (g * g⁻¹) ^ j := by
          rw [mul_pow g]; ring
      _ = _ := by rw [g1, one_pow, mul_one]
  rw [e1, sub_eq_iff_eq_add.mp hq, mul_add, map_add, mul_left_comm,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), zero_add, eval₂_eq_sum_range,
    Finset.mul_sum, map_sum]
  have hcoef : ∀ j, PowerSeries.coeff n
      (g ^ (K - M) * (PowerSeries.C (p.coeff j) * (PowerSeries.X * g⁻¹) ^ j)) =
      if j ≤ n then p.coeff j * (β ^ (K - M - j - (n - j)) * (K - M - j).choose (n - j)) else 0 := by
    intro j
    rw [mul_left_comm, PowerSeries.coeff_C_mul]
    split_ifs with hj
    · rw [hterm j hj, PowerSeries.coeff_X_pow_mul', ite_eq_left hj, hg, pow_coeff_R81]
    · rw [mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right hj, mul_zero]
  simp_rw [hcoef]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨0, by simp, ?_⟩
  · split_ifs with hj
    · have := p1 j
      positivity
    · exact le_rfl
  · rw [ite_eq_left (Nat.zero_le _)]
    have : 0 < (K - M - 0).choose (n - 0) := Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < ((K - M - 0).choose (n - 0) : ℕ) := by exact_mod_cast this
    exact mul_pos p2 (mul_pos (pow_pos hu _) h2)
lemma cancel_R82 (A : Finset ℝ) (m : ℝ → ℕ) (a u : ℝ) (huA : u ∈ A) (hau : a ≠ u) (K μ : ℕ)
    (hK : m u ≤ K) : resid ((X - C u) ^ K) (lvlDen A m a) a μ =
      resid ((X - C u) ^ (K - m u)) (lvlDen (A.erase u) m a) a μ := by
  have e : lvlDen A m a = lvlDen (A.erase u) m a * (X - C u) ^ m u := by
    rw [lvlDen, lvlDen, Finset.erase_right_comm, mul_comm]
    exact (Finset.mul_prod_erase _ (fun b => (X - C b) ^ m b)
      (Finset.mem_erase.mpr ⟨hau.symm, huA⟩)).symm
  rw [e, ← resid_cancel _ (lvlDen (A.erase u) m a) ((X - C u) ^ m u) a μ, ← pow_add,
    Nat.sub_add_cancel hK]
  · rw [lvlDen, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    have := Finset.ne_of_mem_erase hb
    simpa [sub_eq_zero] using fun h : a = b => absurd h.symm this
  · simp [sub_eq_zero, hau]
theorem resid_lemma82 (A : Finset ℝ) (hA : 2 ≤ A.card) (hA3 : A.card ≤ 3) (m : ℝ → ℕ)
    (hm : ∀ a ∈ A, 1 ≤ m a) (u : ℝ) (K : ℕ) (hK : ∑ a ∈ A, m a ≤ K) :
    ∃ a ∈ A, resid ((X - C u) ^ K) (lvlDen A m a) a (m a) ≠ 0 := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, hl, hmin⟩ := A.exists_min_image id hne
  obtain ⟨r, hr, hmax⟩ := A.exists_max_image id hne
  simp only [id] at hmin hmax
  have her : ∀ a ∈ A, (A.erase a).Nonempty := fun a ha =>
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  have hmK : ∀ a ∈ A, m a ≤ K := fun a ha =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hK
  rcases lt_or_ge u l with h1 | h1
  · exact ⟨l, hl, end_R81 A m hm l u K _ (her l hl) 1 (by norm_num) (Or.inr (by linarith))
      fun b hb hne => by have := lt_of_le_of_ne (hmin b hb) hne.symm; linarith⟩
  rcases lt_or_ge r u with h2 | h2
  · exact ⟨r, hr, end_R81 A m hm r u K _ (her r hr) (-1) (by norm_num) (Or.inr (by linarith))
      fun b hb hne => by have := lt_of_le_of_ne (hmax b hb) hne; linarith⟩
  by_cases h3 : l < u ∧ ∀ b ∈ A, b ≠ l → u ≤ b
  · exact ⟨l, hl, mid_R82 A m l u hl (hm l hl) K hK (-1) (by norm_num) (by linarith)
      fun b hb hne => by have := h3.2 b hb hne; linarith⟩
  by_cases h4 : u < r ∧ ∀ b ∈ A, b ≠ r → b ≤ u
  · exact ⟨r, hr, mid_R82 A m r u hr (hm r hr) K hK 1 (by norm_num) (by linarith)
      fun b hb hne => by have := h4.2 b hb hne; linarith⟩
  have hlr : l < r := by
    obtain ⟨b, hb⟩ := her l hl
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    exact (lt_of_le_of_ne (hmin b hb2) hb1.symm).trans_le (hmax b hb2)
  have h3' : l = u ∨ ∃ b ∈ A, b ≠ l ∧ b < u := by
    by_contra hc
    push Not at hc
    exact h3 ⟨lt_of_le_of_ne h1 hc.1, hc.2⟩
  have h4' : u = r ∨ ∃ b ∈ A, b ≠ r ∧ u < b := by
    by_contra hc
    push Not at hc
    exact h4 ⟨lt_of_le_of_ne h2 hc.1, hc.2⟩
  rcases h3' with rfl | ⟨b, hb, hbl, hbu⟩
  ·
    rcases h4' with rfl | ⟨c, hc, hcr, hlc⟩
    · exact absurd hlr (lt_irrefl _)
    have hB : (A.erase l).Nonempty := her l hl
    obtain ⟨a, ha, hamin⟩ := (A.erase l).exists_min_image id hB
    simp only [id] at hamin
    obtain ⟨hal, haA⟩ := Finset.mem_erase.mp ha
    refine ⟨a, haA, ?_⟩
    rw [cancel_R82 A m a l hl hal K _ (hmK l hl)]
    refine end_R81 (A.erase l) m (fun b hb => hm b (Finset.mem_of_mem_erase hb)) a l _ _ ?_ 1
      (by norm_num) (Or.inr ?_) fun b hb hne => ?_
    · refine ⟨r, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hlr.ne', hr⟩⟩⟩
      have := hamin c (Finset.mem_erase.mpr ⟨hlc.ne', hc⟩)
      have := lt_of_le_of_ne (hmax c hc) hcr
      intro h; linarith
    · have := lt_of_le_of_ne (hmin a haA) hal.symm
      linarith
    · have := lt_of_le_of_ne (hamin b hb) hne.symm
      linarith
  rcases h4' with rfl | ⟨c, hc, hcr, huc⟩
  · have hB : (A.erase u).Nonempty := her u hr
    obtain ⟨a, ha, hamax⟩ := (A.erase u).exists_max_image id hB
    simp only [id] at hamax
    obtain ⟨hal, haA⟩ := Finset.mem_erase.mp ha
    refine ⟨a, haA, ?_⟩
    rw [cancel_R82 A m a u hr hal K _ (hmK u hr)]
    refine end_R81 (A.erase u) m (fun b hb => hm b (Finset.mem_of_mem_erase hb)) a u _ _ ?_ (-1)
      (by norm_num) (Or.inr ?_) fun b hb hne => ?_
    · refine ⟨l, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hlr.ne, hl⟩⟩⟩
      have := hamax b (Finset.mem_erase.mpr ⟨hbu.ne, hb⟩)
      have := lt_of_le_of_ne (hmin b hb) hbl.symm
      intro h; linarith
    · have := lt_of_le_of_ne (hmax a haA) hal
      linarith
    · have := lt_of_le_of_ne (hamax b hb) hne
      linarith
  · exfalso
    have q1 := lt_of_le_of_ne (hmin b hb) hbl.symm
    have q2 := lt_of_le_of_ne (hmax c hc) hcr
    have hsub : ({l, b, c, r} : Finset ℝ) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({l, b, c, r} : Finset ℝ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using q2.ne
      · simpa using ⟨(hbu.trans huc).ne, ((hbu.trans huc).trans q2).ne⟩
      · simpa using ⟨q1.ne, (q1.trans (hbu.trans huc)).ne, hlr.ne⟩
    have := Finset.card_le_card hsub
    omega
end P51
open P51
theorem final : Recon.Statements.S_found_distinct_walks__residue_powers := by
  intro R hR A hA m hm u K
  have e : R = resid := by funext N D a μ; exact hR N D a μ
  subst e
  exact ⟨fun hK hu hres => resid_lemma81 A hA m hm K hK u hu hres,
    fun hA3 hK => resid_lemma82 A hA hA3 m hm u K hK⟩
end Recon.Checked.L_found_distinct_walks__residue_powers

theorem Recon.Checked.L_found_distinct_walks__residue_powers : Recon.Statements.S_found_distinct_walks__residue_powers :=
  Recon.Checked.L_found_distinct_walks__residue_powers.final
