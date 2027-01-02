import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Statements.S_found_distinct_walks__walk_rigidity

namespace Recon.Checked.L_found_distinct_walks__walk_rigidity
namespace P1
open Classical Filter
noncomputable def seqHom : (ℕ → ℝ) →+* Hyperreal :=
  Filter.Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
lemma seqHom_congr {f g : ℕ → ℝ} (N : ℕ) (h : ∀ k : ℕ, N < k → f k = g k) :
    seqHom f = seqHom g := by
  refine Filter.Germ.coe_eq.mpr (Nat.hyperfilter_le_atTop ?_)
  filter_upwards [Filter.eventually_gt_atTop N] with k hk using h k hk
lemma seqHom_const (c : ℝ) : seqHom (fun _ => c) = (c : Hyperreal) := rfl
lemma seqHom_natCast : seqHom (fun k => (k : ℝ)) = Hyperreal.omega := rfl
noncomputable def aE (R : Type*) [Zero R] [One R] {V : Type} (G : SimpleGraph V) (i j : V) : R :=
  if G.Adj i j then 1 else 0
lemma aE_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {V : Type}
    (G : SimpleGraph V) (i j : V) : 0 ≤ aE K G i j := by
  unfold aE; split_ifs <;> simp
lemma aE_le_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {V : Type}
    (G : SimpleGraph V) (i j : V) : aE K G i j ≤ 1 := by
  unfold aE; split_ifs <;> simp
lemma aE_intCast {K : Type*} [Field K] {V : Type} (G : SimpleGraph V) (i j : V) :
    ((aE ℤ G i j : ℤ) : K) = aE K G i j := by
  unfold aE; split_ifs <;> simp
namespace P2
variable {V : Type} [Fintype V]
noncomputable def wc (G : SimpleGraph V) : ℕ → V → ℤ
  | 0 => fun _ => 1
  | (k + 1) => fun i => ∑ j, aE ℤ G i j * wc G k j
lemma wc_one (G : SimpleGraph V) (v : V) : wc G 1 v = G.degree v := by
  simp [wc, aE, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def IsWalkVec (G : SimpleGraph V) (t : K) (x : V → K) : Prop :=
  ∀ v, t * x v = 1 + ∑ u, aE K G v u * x u
lemma walk_pos {G : SimpleGraph V} {t : K} {x : V → K} (hx : IsWalkVec G t x)
    (ht : (Fintype.card V : K) < t) (v : V) : 0 < x v := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨m, hm⟩ := Finite.exists_min x
  refine lt_of_lt_of_le ?_ (hm v)
  by_contra hle
  push Not at hle
  have h1 : Fintype.card V * x m ≤ ∑ u, aE K G m u * x u := by
    calc (Fintype.card V : K) * x m = ∑ _u : V, x m := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun u _ => ?_
        nlinarith [aE_le_one (K := K) G m u, aE_nonneg (K := K) G m u, hm u]
  have h2 := hx m
  nlinarith
lemma walk_le {G : SimpleGraph V} {t : K} {x : V → K} (hx : IsWalkVec G t x)
    (ht : 2 * (Fintype.card V : K) ≤ t) (ht0 : 0 < t) (v : V) : t * x v ≤ 2 := by
  have hc : (Fintype.card V : K) < t := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · simpa [h] using ht0
    · have : (0 : K) < Fintype.card V := by exact_mod_cast h
      linarith
  have : Nonempty V := ⟨v⟩
  obtain ⟨m, hm⟩ := Finite.exists_max x
  have hpos := walk_pos hx hc
  have h1 : ∑ u, aE K G m u * x u ≤ Fintype.card V * x m := by
    calc _ ≤ ∑ _u : V, x m := by
          refine Finset.sum_le_sum fun u _ => ?_
          nlinarith [aE_le_one (K := K) G m u, aE_nonneg (K := K) G m u, hm u, hpos u]
      _ = _ := by simp
  have h2 := hx m
  have h3 : t * x m ≤ 2 := by nlinarith [hpos m]
  nlinarith [hm v]
noncomputable def walkRem (G : SimpleGraph V) (x : V → K) : ℕ → V → K
  | 0 => x
  | (N + 1) => fun v => ∑ u, aE K G v u * walkRem G x N u
lemma walkRem_step {G : SimpleGraph V} {t : K} {x : V → K} (hx : IsWalkVec G t x) (ht0 : 0 < t)
    (N : ℕ) (v : V) :
    walkRem G x N v = t⁻¹ * (wc G N v : K) + t⁻¹ * walkRem G x (N + 1) v := by
  induction N generalizing v with
  | zero =>
    have := hx v
    simp only [walkRem, wc, Int.cast_one]
    field_simp
    linarith
  | succ N ih =>
    have e1 : walkRem G x (N + 1) v = ∑ u, aE K G v u * walkRem G x N u := rfl
    have e2 : walkRem G x (N + 1 + 1) v = ∑ u, aE K G v u * walkRem G x (N + 1) u := rfl
    have e3 : ((wc G (N + 1) v : ℤ) : K) = ∑ u, aE K G v u * (wc G N u : K) := by
      simp [wc, aE_intCast]
    rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ih u]; ring
lemma walkRem_bound {G : SimpleGraph V} {t : K} {x : V → K} (hx : IsWalkVec G t x)
    (ht : 2 * (Fintype.card V : K) ≤ t) (ht0 : 0 < t) (N : ℕ) (v : V) :
    0 ≤ walkRem G x N v ∧ t * walkRem G x N v ≤ 2 * (Fintype.card V : K) ^ N := by
  have hc : (Fintype.card V : K) < t := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · simpa [h] using ht0
    · have : (0 : K) < Fintype.card V := by exact_mod_cast h
      linarith
  induction N generalizing v with
  | zero => exact ⟨(walk_pos hx hc v).le, by simpa [walkRem] using walk_le hx ht ht0 v⟩
  | succ N ih =>
    refine ⟨Finset.sum_nonneg fun u _ => mul_nonneg (aE_nonneg G v u) (ih u).1, ?_⟩
    rw [walkRem, Finset.mul_sum]
    calc ∑ u, t * (aE K G v u * walkRem G x N u)
        ≤ ∑ _u : V, 2 * (Fintype.card V : K) ^ N := by
          refine Finset.sum_le_sum fun u _ => ?_
          have h1 := (ih u).2
          have h2 := (ih u).1
          nlinarith [aE_le_one (K := K) G v u, aE_nonneg (K := K) G v u, mul_nonneg ht0.le h2]
      _ = _ := by simp; ring
lemma walk_sum {G : SimpleGraph V} {t : K} {x : V → K} (hx : IsWalkVec G t x) (ht0 : 0 < t)
    (N : ℕ) (v : V) :
    x v = ∑ k ∈ Finset.range N, (wc G k v : K) * t⁻¹ ^ (k + 1) + t⁻¹ ^ N * walkRem G x N v := by
  induction N with
  | zero => simp [walkRem]
  | succ N ih =>
    conv_lhs => rw [ih, walkRem_step hx ht0 N v]
    rw [Finset.sum_range_succ]; ring
lemma walk_expand {G : SimpleGraph V} {t : K} {x : V → K} (hx : IsWalkVec G t x)
    (ht : 2 * (Fintype.card V : K) ≤ t) (ht0 : 0 < t) (N : ℕ) (v : V) :
    0 ≤ t ^ 2 * x v - t - ∑ j ∈ Finset.range N, (wc G (j + 1) v : K) * t⁻¹ ^ j ∧
      t ^ 2 * x v - t - ∑ j ∈ Finset.range N, (wc G (j + 1) v : K) * t⁻¹ ^ j
        ≤ 2 * (Fintype.card V : K) ^ (N + 1) * t⁻¹ ^ N := by
  have key : t ^ 2 * x v - t - ∑ j ∈ Finset.range N, (wc G (j + 1) v : K) * t⁻¹ ^ j
      = t⁻¹ ^ N * (t * walkRem G x (N + 1) v) := by
    have h := walk_sum hx ht0 (N + 1) v
    rw [Finset.sum_range_succ'] at h
    rw [h, mul_add, mul_add, Finset.mul_sum]
    have h0 : (wc G 0 v : K) = 1 := by simp [wc]
    have hte : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    have e : ∀ j ∈ Finset.range N, t ^ 2 * ((wc G (j + 1) v : K) * t⁻¹ ^ (j + 1 + 1))
        = (wc G (j + 1) v : K) * t⁻¹ ^ j := fun j _ => by
      linear_combination ((wc G (j + 1) v : K) * t⁻¹ ^ j * (t * t⁻¹ + 1)) * hte
    rw [Finset.sum_congr rfl e, h0]
    linear_combination (t + t * t⁻¹ ^ N * walkRem G x (N + 1) v) * hte
  rw [key]
  obtain ⟨h1, h2⟩ := walkRem_bound hx ht ht0 (N + 1) v
  have hp : (0 : K) ≤ t⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr ht0.le) N
  refine ⟨mul_nonneg hp (mul_nonneg ht0.le h1), ?_⟩
  calc t⁻¹ ^ N * (t * walkRem G x (N + 1) v) ≤ t⁻¹ ^ N * (2 * (Fintype.card V : K) ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left h2 hp
    _ = _ := by ring
end P2
open P2
namespace P3
variable {V : Type} [Fintype V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
lemma walk_unique {G : SimpleGraph V} {t : K} {x y : V → K} (hx : IsWalkVec G t x)
    (hy : IsWalkVec G t y) (ht : (Fintype.card V : K) < t) : x = y := by
  by_contra hne
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
  have : Nonempty V := ⟨w⟩
  obtain ⟨v, hv⟩ := Finite.exists_max (fun v => |x v - y v|)
  have hpos : 0 < |x v - y v| := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hw)) (hv w)
  have he : t * (x v - y v) = ∑ u, aE K G v u * (x u - y u) := by
    have h1 := hx v
    have h2 := hy v
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have h1 : |t * (x v - y v)| ≤ Fintype.card V * |x v - y v| := by
    rw [he]
    calc |∑ u, aE K G v u * (x u - y u)| ≤ ∑ u, |aE K G v u * (x u - y u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, |x v - y v| := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [abs_mul, abs_of_nonneg (aE_nonneg G v u)]
        nlinarith [aE_le_one (K := K) G v u, aE_nonneg (K := K) G v u, hv u, abs_nonneg (x u - y u)]
      _ = _ := by simp
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) ht
  rw [abs_mul, abs_of_pos ht0] at h1
  nlinarith
end P3
open P3
lemma aE_hyper {V : Type} (G : SimpleGraph V) (i j : V) :
    aE Hyperreal G i j = seqHom (fun _ => Recon.Checked.L_kelly_weighted_counts.ad G i j) := by
  rw [seqHom_const]
  unfold aE Recon.Checked.L_kelly_weighted_counts.ad
  split_ifs
  · exact Hyperreal.coe_one.symm
  · exact Hyperreal.coe_zero.symm
lemma coe_natCast_hyper (m : ℕ) : ((m : ℝ) : Hyperreal) = (m : Hyperreal) :=
  map_natCast Hyperreal.coeRingHom m
lemma coe_intCast_hyper (m : ℤ) : ((m : ℝ) : Hyperreal) = (m : Hyperreal) :=
  map_intCast Hyperreal.coeRingHom m
lemma natCast_lt_omega (m : ℕ) : (m : Hyperreal) < Hyperreal.omega := by
  rw [← coe_natCast_hyper]
  exact Hyperreal.coe_lt_omega (m : ℝ)
namespace P4
variable {V : Type} [Fintype V]
noncomputable def xs (G : SimpleGraph V) (v : V) : Hyperreal :=
  seqHom (fun k => Recon.Checked.L_kelly_weighted_counts.xv (k : ℝ) G v)
lemma xs_isWalkVec (G : SimpleGraph V) : IsWalkVec G Hyperreal.omega (xs G) := by
  intro v
  simp only [xs, aE_hyper, ← seqHom_natCast, ← map_mul, ← map_sum, ← map_one seqHom, ← map_add]
  refine seqHom_congr (Fintype.card V) fun k hk => ?_
  have := Recon.Checked.L_kelly_weighted_counts.xv_eq G (t := (k : ℝ)) (by exact_mod_cast hk) v
  simpa using this
noncomputable def Xv (G : SimpleGraph V) (v : V) : Hyperreal :=
  Hyperreal.omega ^ 2 * xs G v - Hyperreal.omega
lemma Xv_expand (G : SimpleGraph V) (N : ℕ) (v : V) :
    0 ≤ Xv G v - ∑ j ∈ Finset.range N, (wc G (j + 1) v : Hyperreal) * Hyperreal.epsilon ^ j ∧
      Xv G v - ∑ j ∈ Finset.range N, (wc G (j + 1) v : Hyperreal) * Hyperreal.epsilon ^ j
        ≤ 2 * (Fintype.card V : Hyperreal) ^ (N + 1) * Hyperreal.epsilon ^ N := by
  have h2 : 2 * (Fintype.card V : Hyperreal) ≤ Hyperreal.omega := by
    have := natCast_lt_omega (2 * Fintype.card V)
    push_cast at this
    exact this.le
  have := walk_expand (xs_isWalkVec G) h2 Hyperreal.omega_pos N v
  rwa [Hyperreal.inv_omega] at this
end P4
open P4
end P1
open P1 P1.P2 P1.P3 P1.P4
open Classical Polynomial
namespace P56
open Classical Polynomial
lemma fin_add_RS {z w : Hyperreal} (hz : 0 ≤ ArchimedeanClass.mk z)
    (hw : 0 ≤ ArchimedeanClass.mk w) : 0 ≤ ArchimedeanClass.mk (z + w) :=
  (le_min hz hw).trans (ArchimedeanClass.min_le_mk_add z w)
end P56
open P56
namespace P58
def Asym (z : Hyperreal) (f : PowerSeries ℝ) : Prop :=
  ∀ N : ℕ, 0 ≤ ArchimedeanClass.mk
    ((z - ∑ j ∈ Finset.range N, ((PowerSeries.coeff j f : ℝ) : Hyperreal) * Hyperreal.epsilon ^ j)
      * Hyperreal.omega ^ N)
noncomputable def Xf {V : Type} [Fintype V] (G : SimpleGraph V) (i : V) : PowerSeries ℝ :=
  PowerSeries.mk fun j => (wc G (j + 1) i : ℝ)
end P58
open P58
namespace P59
open Classical Polynomial
namespace P60
noncomputable def evE : Polynomial ℝ →+* Hyperreal :=
  Polynomial.eval₂RingHom (Hyperreal.coeRingHom : ℝ →+* Hyperreal) Hyperreal.epsilon
lemma evE_C (c : ℝ) : evE (C c) = (c : Hyperreal) := by
  simp only [evE, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl
lemma evE_X : evE X = Hyperreal.epsilon := by
  simp [evE]
lemma evE_trunc (f : PowerSeries ℝ) (N : ℕ) : evE (PowerSeries.trunc N f) =
    ∑ j ∈ Finset.range N, ((PowerSeries.coeff j f : ℝ) : Hyperreal) * Hyperreal.epsilon ^ j := by
  simp only [evE, Polynomial.coe_eval₂RingHom, PowerSeries.eval₂_trunc_eq_sum_range]
  rfl
lemma fin_mul {z w : Hyperreal} (hz : 0 ≤ ArchimedeanClass.mk z)
    (hw : 0 ≤ ArchimedeanClass.mk w) : 0 ≤ ArchimedeanClass.mk (z * w) := by
  rw [ArchimedeanClass.mk_mul]
  exact add_nonneg hz hw
lemma fin_evE (p : Polynomial ℝ) : 0 ≤ ArchimedeanClass.mk (evE p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact fin_add_RS hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evE_C, evE_X]
    refine fin_mul (Hyperreal.archimedeanClassMk_coe_nonneg a) ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact fin_mul ih Hyperreal.archimedeanClassMk_epsilon_pos.le
lemma asym_iff {z : Hyperreal} {f : PowerSeries ℝ} : Asym z f ↔ ∀ N : ℕ, ∃ r : Hyperreal,
    0 ≤ ArchimedeanClass.mk r ∧
      z = evE (PowerSeries.trunc N f) + Hyperreal.epsilon ^ N * r := by
  have hew : ∀ N : ℕ, Hyperreal.epsilon ^ N * Hyperreal.omega ^ N = 1 := fun N => by
    rw [← mul_pow, Hyperreal.epsilon_mul_omega, one_pow]
  constructor
  · intro h N
    refine ⟨_, h N, ?_⟩
    rw [evE_trunc]
    linear_combination (-(z - ∑ j ∈ Finset.range N, ((PowerSeries.coeff j f : ℝ) : Hyperreal) *
      Hyperreal.epsilon ^ j)) * hew N
  · intro h N
    obtain ⟨r, hr, hz⟩ := h N
    rw [← evE_trunc, hz]
    convert hr using 2
    linear_combination r * hew N
theorem asym_X {V : Type} [Fintype V] (G : SimpleGraph V) (i : V) : Asym (Xv G i) (Xf G i) := by
  intro N
  obtain ⟨h0, h1⟩ := Xv_expand G N i
  have hs : ∑ j ∈ Finset.range N, ((PowerSeries.coeff j (Xf G i) : ℝ) : Hyperreal) *
      Hyperreal.epsilon ^ j =
      ∑ j ∈ Finset.range N, (wc G (j + 1) i : Hyperreal) * Hyperreal.epsilon ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Xf, PowerSeries.coeff_mk, coe_intCast_hyper]
  rw [hs]
  have hp : (0 : Hyperreal) ≤ Hyperreal.omega ^ N := pow_nonneg Hyperreal.omega_pos.le N
  have hew : Hyperreal.epsilon ^ N * Hyperreal.omega ^ N = 1 := by
    rw [← mul_pow, Hyperreal.epsilon_mul_omega, one_pow]
  refine ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom
    (r := 0) (s := 2 * (Fintype.card V : ℝ) ^ (N + 1)) ?_ ?_
  · rw [map_zero]
    exact mul_nonneg h0 hp
  · have h2 := mul_le_mul_of_nonneg_right h1 hp
    rw [mul_assoc _ (Hyperreal.epsilon ^ N), hew, mul_one] at h2
    refine h2.trans (le_of_eq ?_)
    rw [map_mul, map_pow, map_natCast, map_ofNat]
theorem asym_C (c : ℝ) : Asym (c : Hyperreal) (PowerSeries.C c) := by
  refine asym_iff.mpr fun N => ?_
  rcases N with _ | N
  · exact ⟨c, Hyperreal.archimedeanClassMk_coe_nonneg c, by simp⟩
  · exact ⟨0, by simp, by rw [PowerSeries.trunc_C, evE_C]; simp⟩
theorem asym_eps : Asym Hyperreal.epsilon (PowerSeries.X : PowerSeries ℝ) := by
  refine asym_iff.mpr fun N => ?_
  rcases N with _ | _ | N
  · exact ⟨_, Hyperreal.archimedeanClassMk_epsilon_pos.le, by simp⟩
  · exact ⟨1, by simp, by rw [zero_add, PowerSeries.trunc_one_X]; simp⟩
  · exact ⟨0, by simp, by rw [PowerSeries.trunc_X, evE_X]; simp⟩
theorem asym_add {z w : Hyperreal} {f g : PowerSeries ℝ} (hz : Asym z f) (hw : Asym w g) :
    Asym (z + w) (f + g) := by
  refine asym_iff.mpr fun N => ?_
  obtain ⟨r, hr, h1⟩ := asym_iff.mp hz N
  obtain ⟨s, hs, h2⟩ := asym_iff.mp hw N
  refine ⟨r + s, fin_add_RS hr hs, ?_⟩
  rw [map_add, map_add]
  linear_combination h1 + h2
theorem asym_mul {z w : Hyperreal} {f g : PowerSeries ℝ} (hz : Asym z f) (hw : Asym w g) :
    Asym (z * w) (f * g) := by
  refine asym_iff.mpr fun N => ?_
  obtain ⟨r, hr, h1⟩ := asym_iff.mp hz N
  obtain ⟨s, hs, h2⟩ := asym_iff.mp hw N
  have hdvd : (X : Polynomial ℝ) ^ N ∣ PowerSeries.trunc N f * PowerSeries.trunc N g -
      PowerSeries.trunc N (f * g) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hd, ← Polynomial.coe_mul,
      Polynomial.coeff_coe, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have h3 := congrArg evE hq
  rw [map_sub, map_mul evE, map_mul evE, map_pow, evE_X] at h3
  have hwf : 0 ≤ ArchimedeanClass.mk w := by
    obtain ⟨t, ht, h4⟩ := asym_iff.mp hw 0
    rw [h4]
    simpa using ht
  refine ⟨evE q + evE (PowerSeries.trunc N f) * s + r * w,
    fin_add_RS (fin_add_RS (fin_evE q) (fin_mul (fin_evE _) hs)) (fin_mul hr hwf), ?_⟩
  linear_combination w * h1 + evE (PowerSeries.trunc N f) * h2 + h3
theorem asym_zero {f : PowerSeries ℝ} (h : Asym 0 f) : f = 0 := by
  ext m
  rw [map_zero]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨r, hr, h1⟩ := asym_iff.mp h (m + 1)
    rw [evE_trunc, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
      rw [ih j (Finset.mem_range.mp hj), Hyperreal.coe_zero, zero_mul]), zero_add] at h1
    by_contra hne
    have h2 : ((PowerSeries.coeff m f : ℝ) : Hyperreal) = -(Hyperreal.epsilon * r) := by
      refine mul_left_cancel₀ (pow_ne_zero m Hyperreal.epsilon_ne_zero) ?_
      linear_combination -h1
    have h3 := Hyperreal.archimedeanClassMk_coe hne
    rw [h2, ArchimedeanClass.mk_neg, ArchimedeanClass.mk_mul] at h3
    exact (add_pos_of_pos_of_nonneg Hyperreal.archimedeanClassMk_epsilon_pos hr).ne' h3
lemma asym_unique {z : Hyperreal} {f g : PowerSeries ℝ} (hf : Asym z f) (hg : Asym z g) :
    f = g := by
  have h := asym_add hf (asym_mul (asym_C (-1)) hg)
  have h0 : z + ((-1 : ℝ) : Hyperreal) * z = 0 := by
    rw [Hyperreal.coe_neg, Hyperreal.coe_one]; ring
  rw [h0] at h
  have h1 := asym_zero h
  rw [map_neg, map_one] at h1
  linear_combination h1
lemma asym_sub {z w : Hyperreal} {f g : PowerSeries ℝ} (hz : Asym z f) (hw : Asym w g) :
    Asym (z - w) (f - g) := by
  have h := asym_add hz (asym_mul (asym_C (-1)) hw)
  rw [Hyperreal.coe_neg, Hyperreal.coe_one, map_neg, map_one] at h
  convert h using 1 <;> ring
lemma asym_sum {ι : Type} (s : Finset ι) (z : ι → Hyperreal) (f : ι → PowerSeries ℝ)
    (h : ∀ i ∈ s, Asym (z i) (f i)) : Asym (∑ i ∈ s, z i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := asym_C 0
    rw [Hyperreal.coe_zero, map_zero] at this
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact asym_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end P60
open P60
end P59
open P59 P59.P60
namespace P63
open Classical Polynomial
namespace P64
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
end P64
open P64
end P63
open P63 P63.P64
namespace P66
variable {V : Type} [Fintype V]
noncomputable def Yf (G : SimpleGraph V) (B : V → V → ℝ) (i : V) : PowerSeries ℝ :=
  2 * Xf G i - PowerSeries.C (G.degree i : ℝ) +
    PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (B i j) * Xf G j ^ 2
def FRel (G : SimpleGraph V) (B : V → V → ℝ) : Prop :=
  ∃ A0 A1 A2 : LaurentSeries ℝ, ∀ i,
    ((Yf G B i : PowerSeries ℝ) : LaurentSeries ℝ) =
      A2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        A1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + A0
end P66
open P66
namespace P67
open Classical Polynomial
namespace P68
variable {V : Type} [Fintype V]
noncomputable def Pw (G : SimpleGraph V) (i : V) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (wc G k i : ℝ)
lemma Pw_eq (G : SimpleGraph V) (i : V) : Pw G i = 1 + PowerSeries.X * Xf G i := by
  ext k
  rcases k with _ | k
  · simp [Pw, wc]
  · simp [Pw, Xf, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
lemma Pw_walk (G : SimpleGraph V) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (i : V) :
    Pw G i = 1 + PowerSeries.X * ∑ j, PowerSeries.C (B i j) * Pw G j := by
  ext k
  rcases k with _ | k
  · simp [Pw, wc]
  · simp [Pw, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, hw]
lemma B_Pw (G : SimpleGraph V) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (i : V) :
    ∑ j, PowerSeries.C (B i j) * Pw G j = Xf G i := by
  have h1 := Pw_walk G B hw i
  rw [Pw_eq] at h1
  exact (mul_left_cancel₀ PowerSeries.X_ne_zero (add_left_cancel h1)).symm
lemma Yf_eq (G : SimpleGraph V) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (i : V) :
    Yf G B i = ∑ j, PowerSeries.C (B i j) * Pw G j ^ 2 := by
  have h1 : ∑ j, PowerSeries.C (B i j) = PowerSeries.C (G.degree i : ℝ) := by
    rw [← map_sum]
    congr 1
    have := hw 0 i
    rw [zero_add, wc_one] at this
    simpa [wc] using this
  have h2 : PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (B i j) * Xf G j ^ 2
      = ∑ j, PowerSeries.C (B i j) * Pw G j ^ 2 - 2 * ∑ j, PowerSeries.C (B i j) * Pw G j
        + ∑ j, PowerSeries.C (B i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pw_eq]; ring
  rw [Yf, h2, h1, B_Pw G B hw]; ring
lemma lin_inj (B : V → V → ℝ) (ψ : PowerSeries ℝ) (hψ : PowerSeries.constantCoeff ψ = 0)
    (v : V → LaurentSeries ℝ)
    (h : ∀ i, v i = (ψ : LaurentSeries ℝ) * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) :
      LaurentSeries ℝ) * v j) : v = 0 := by
  set M : Matrix V V (PowerSeries ℝ) := 1 - Matrix.of fun i j => ψ * PowerSeries.C (B i j) with hM
  have hd : PowerSeries.constantCoeff M.det = 1 := by
    rw [RingHom.map_det]
    have : (PowerSeries.constantCoeff (R := ℝ)).mapMatrix M = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hM, Matrix.one_apply, hij, hψ]
    rw [this, Matrix.det_one]
  set f : PowerSeries ℝ →+* LaurentSeries ℝ := HahnSeries.ofPowerSeries ℤ ℝ with hf
  have hinj : Function.Injective f := HahnSeries.ofPowerSeries_injective
  have hne : (f.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    have h1 := hinj (h0.trans (map_zero f).symm)
    rw [h1] at hd
    simp at hd
  refine Matrix.eq_zero_of_mulVec_eq_zero hne ?_
  funext i
  have h1 := h i
  rw [Finset.mul_sum] at h1
  have h2 : f.mapMatrix M = 1 - Matrix.of fun i j => f ψ * f (PowerSeries.C (B i j)) := by
    ext i j
    by_cases hij : i = j <;> simp [hM, hij]
  rw [h2, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_assoc]
  exact sub_eq_zero.mpr h1
lemma Pw_inj (G : SimpleGraph V) (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b)
    {a b : V} (h : Pw G a = Pw G b) : a = b := by
  refine hW a b fun k => ?_
  have := congrArg (PowerSeries.coeff k) h
  simpa [Pw] using this
lemma Pw_const (G : SimpleGraph V) (i : V) : PowerSeries.constantCoeff (Pw G i) = 1 := by
  rw [Pw_eq]; simp
lemma Pw_ne (G : SimpleGraph V) (i : V) : Pw G i ≠ 0 := by
  intro h
  have := Pw_const G i
  rw [h] at this
  simp at this
lemma rel_Pw (G : SimpleGraph V) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ))
    (A0 A1 A2 : LaurentSeries ℝ)
    (h : ∀ i, ((Yf G B i : PowerSeries ℝ) : LaurentSeries ℝ) =
      A2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        A1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + A0) :
    ∃ b c : LaurentSeries ℝ, ∀ i,
      ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 *
        ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
          ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 =
        A2 * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
          b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) + c := by
  set e : LaurentSeries ℝ := ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) with he
  refine ⟨e * A1 - 2 * A2, A2 - e * A1 + e ^ 2 * A0, fun i => ?_⟩
  have h1 := h i
  rw [Yf_eq G B hw, map_sum] at h1
  simp only [map_mul, map_pow] at h1
  rw [h1, Pw_eq]
  simp only [map_add, map_mul, map_one]
  rw [← he]; ring
lemma exists_deg_eq (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    ∃ a b, a ≠ b ∧ G.degree a = G.degree b := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective fun v : V => (⟨G.degree v, G.degree_lt_card_verts v⟩ :
      Fin (Fintype.card V)) := by
    intro a b hab
    by_contra hne
    exact hcon a b hne (by simpa using hab)
  have hs := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩).2
  obtain ⟨a, ha⟩ := hs ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := hs ⟨Fintype.card V - 1, by omega⟩
  have ha' : G.degree a = 0 := by simpa using ha
  have hb' : G.degree b = Fintype.card V - 1 := by simpa using hb
  have hab : b ≠ a := by
    rintro rfl
    omega
  have h1 : G.neighborFinset b = Finset.univ.erase b := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [SimpleGraph.mem_neighborFinset] at hx
      simp [hx.ne']
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        SimpleGraph.card_neighborFinset_eq_degree, hb']
  have h2 : G.Adj b a := by
    rw [← SimpleGraph.mem_neighborFinset, h1]
    simp [hab.symm]
  have h3 : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, h2.symm⟩
  omega
lemma regular_walks (G : SimpleGraph V) (h : ∀ a b, G.degree a = G.degree b) (k : ℕ) (a b : V) :
    wc G k a = wc G k b := by
  have key : ∀ k (i : V), wc G k i = (G.degree a : ℤ) ^ k := by
    intro k
    induction k with
    | zero => intro i; simp [wc]
    | succ k ih =>
      intro i
      have h1 : wc G (k + 1) i = ∑ j, aE ℤ G i j * wc G k j := rfl
      have h2 := wc_one G i
      have h3 : wc G 1 i = ∑ j, aE ℤ G i j := by simp [wc]
      simp only [h1, ih]
      rw [← Finset.sum_mul, ← h3, h2, h i a]; ring
  rw [key, key]
lemma exists_deg_ne (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) : ∃ a b, G.degree a ≠ G.degree b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  exact hab (hW a b fun k => regular_walks G hcon k a b)
lemma order_of_wronskian {f g : PowerSeries ℝ} (r s : ℕ) (u v : PowerSeries ℝ)
    (hf : f = PowerSeries.X ^ r * u) (hg : g = PowerSeries.X ^ s * v)
    (hu : PowerSeries.constantCoeff u ≠ 0) (hv : PowerSeries.constantCoeff v ≠ 0)
    (h : PowerSeries.derivative f * g = f * PowerSeries.derivative g) : r = s := by
  have hd : ∀ (r : ℕ) (u : PowerSeries ℝ), PowerSeries.X *
      PowerSeries.derivative (PowerSeries.X ^ r * u) =
      PowerSeries.X ^ r * ((r : PowerSeries ℝ) * u + PowerSeries.X * PowerSeries.derivative u) := by
    intro r u
    rcases r with _ | r
    · simp
    · rw [Derivation.leibniz, PowerSeries.derivative_X_pow]
      simp only [smul_eq_mul, Nat.add_sub_cancel, map_natCast]
      ring
  have h1 : PowerSeries.X ^ (r + s) * (((r : PowerSeries ℝ) * u +
      PowerSeries.X * PowerSeries.derivative u) * v) = PowerSeries.X ^ (r + s) *
      (((s : PowerSeries ℝ) * v + PowerSeries.X * PowerSeries.derivative v) * u) := by
    have h2 := hd r u
    have h3 := hd s v
    rw [← hf] at h2
    rw [← hg] at h3
    calc _ = (PowerSeries.X * PowerSeries.derivative f) * g := by rw [h2, hg]; ring
      _ = f * (PowerSeries.X * PowerSeries.derivative g) := by linear_combination PowerSeries.X * h
      _ = _ := by rw [h3, hf]; ring
  have h2 := congrArg PowerSeries.constantCoeff
    (mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h1)
  simp only [map_mul, map_add, map_natCast, PowerSeries.constantCoeff_X, zero_mul, add_zero] at h2
  have h3 : ((r : ℝ) - s) * (PowerSeries.constantCoeff u * PowerSeries.constantCoeff v) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact_mod_cast sub_eq_zero.mp h4
  · exact absurd h4 (mul_ne_zero hu hv)
lemma exists_factor {f : PowerSeries ℝ} (hf : f ≠ 0) : ∃ (r : ℕ) (u : PowerSeries ℝ),
    f = PowerSeries.X ^ r * u ∧ PowerSeries.constantCoeff u ≠ 0 ∧
      PowerSeries.coeff r f = PowerSeries.constantCoeff u := by
  have hex : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (PowerSeries.ext fun n => by simpa using hcon n)
  obtain ⟨u, hu⟩ := PowerSeries.X_pow_dvd_iff.mpr fun m hm => not_not.mp (Nat.find_min hex hm)
  have h1 : PowerSeries.coeff (Nat.find hex) f = PowerSeries.constantCoeff u := by
    have := PowerSeries.coeff_X_pow_mul u (Nat.find hex) 0
    rwa [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hu] at this
  exact ⟨_, u, hu, h1 ▸ Nat.find_spec hex, h1⟩
theorem frel_ne_eps (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ))
    (A0 A1 A2 : LaurentSeries ℝ)
    (h : ∀ i, ((Yf G B i : PowerSeries ℝ) : LaurentSeries ℝ) =
      A2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        A1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + A0) :
    A2 ≠ ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) := by
  intro hA
  obtain ⟨b0, c0, hrel⟩ := rel_Pw G B hw A0 A1 A2 h
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℝ) :=
    HahnSeries.ofPowerSeries_injective
  set e : LaurentSeries ℝ := ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) with he
  have he0 : e ≠ 0 := fun h0 => PowerSeries.X_ne_zero (hinj (h0.trans (map_zero _).symm))
  set b := b0 / e with hb
  set c := c0 / e with hc
  have hb' : b0 = e * b := by rw [hb]; field_simp
  have hc' : c0 = e * c := by rw [hc]; field_simp
  have h1 : ∀ i, e * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
      ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 =
      ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) + c := by
    intro i
    have h2 := hrel i
    rw [hA, hb', hc'] at h2
    refine mul_left_cancel₀ he0 ?_
    linear_combination h2
  have h2 : ∀ i, ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) = 1 +
      e * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
        ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro i
    conv_lhs => rw [Pw_walk G B hw i]
    simp only [map_add, map_one, map_mul, map_sum, he]
  have h3 : ∀ i, PowerSeries.X * PowerSeries.derivative (Pw G i) + Pw G i = Pw G i +
      PowerSeries.X * ∑ j, PowerSeries.C (B i j) *
        (PowerSeries.X * PowerSeries.derivative (Pw G j) + Pw G j) := by
    intro i
    have h4 := congrArg PowerSeries.derivative (Pw_walk G B hw i)
    rw [map_add, Derivation.leibniz, map_sum] at h4
    simp only [PowerSeries.derivative_one, PowerSeries.derivative_X, Derivation.leibniz,
      PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h4
    have h5 : ∑ j, PowerSeries.C (B i j) *
        (PowerSeries.X * PowerSeries.derivative (Pw G j) + Pw G j) = PowerSeries.X *
        ∑ j, PowerSeries.C (B i j) * PowerSeries.derivative (Pw G j) +
        ∑ j, PowerSeries.C (B i j) * Pw G j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h5]
    linear_combination PowerSeries.X * h4
  have h3' : ∀ i, ((PowerSeries.X * PowerSeries.derivative (Pw G i) + Pw G i : PowerSeries ℝ) :
      LaurentSeries ℝ) = ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) +
      e * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
        ((PowerSeries.X * PowerSeries.derivative (Pw G j) + Pw G j : PowerSeries ℝ) :
          LaurentSeries ℝ) := by
    intro i
    conv_lhs => rw [h3 i]
    rw [map_add, map_mul, map_sum]
    simp only [map_mul, he]
  have h4 := lin_inj B PowerSeries.X PowerSeries.constantCoeff_X
    (fun i => ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 + b *
      ((PowerSeries.X * PowerSeries.derivative (Pw G i) + Pw G i : PowerSeries ℝ) :
        LaurentSeries ℝ) + c * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ)) (by
    intro i
    have e1 : ∀ p t q : V → LaurentSeries ℝ, ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) :
        LaurentSeries ℝ) * (p j + b * t j + c * q j) =
        ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * p j +
        b * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * t j +
        c * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * q j := by
      intro p t q
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    linear_combination (-1 : LaurentSeries ℝ) * h1 i + b * h3' i + c * h2 i)
  set q : V → PowerSeries ℝ := fun i => (Pw G i)⁻¹ with hq
  have hPq : ∀ i, Pw G i * q i = 1 := fun i =>
    PowerSeries.mul_inv_cancel _ (by rw [Pw_const]; exact one_ne_zero)
  have h5 : ∀ i, b * ((PowerSeries.X * PowerSeries.derivative (q i) - q i : PowerSeries ℝ) :
      LaurentSeries ℝ) = 1 + c * ((q i : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro i
    have h6 := congrFun h4 i
    simp only [Pi.zero_apply] at h6
    have h7 : ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) *
        ((q i : PowerSeries ℝ) : LaurentSeries ℝ) = 1 := by
      rw [← map_mul, hPq, map_one]
    have h8 : PowerSeries.derivative (q i) = -(q i) ^ 2 * PowerSeries.derivative (Pw G i) :=
      PowerSeries.derivative_inv' _
    rw [h8]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow] at h6 ⊢
    set P := (HahnSeries.ofPowerSeries ℤ ℝ) (Pw G i)
    set Q := (HahnSeries.ofPowerSeries ℤ ℝ) (q i)
    linear_combination (-Q ^ 2) * h6 + (P * Q + 1 + b * Q + c * Q) * h7
  have hqinj : ∀ i j, q i = q j → i = j := by
    intro i j hij
    refine Pw_inj G hW ?_
    calc Pw G i = Pw G i * (Pw G j * q j) := by rw [hPq, mul_one]
      _ = Pw G j * (Pw G i * q i) := by rw [hij]; ring
      _ = Pw G j := by rw [hPq, mul_one]
  obtain ⟨a1, a2, ha, hda⟩ := exists_deg_eq G (by omega)
  obtain ⟨b1, b2, hdb⟩ := exists_deg_ne G (by omega) hW
  have hbne : b1 ≠ b2 := fun h0 => hdb (by rw [h0])
  have hb0 : b ≠ 0 := by
    intro h0
    have h6 := h5 a1
    have h7 := h5 a2
    rw [h0, zero_mul] at h6 h7
    have h8 : c * (((q a1 : PowerSeries ℝ) : LaurentSeries ℝ) -
        ((q a2 : PowerSeries ℝ) : LaurentSeries ℝ)) = 0 := by linear_combination h7 - h6
    rcases mul_eq_zero.mp h8 with h9 | h9
    · rw [h9] at h6; simp at h6
    · exact ha (hqinj _ _ (hinj (sub_eq_zero.mp h9)))
  have hu1 : q a1 - q a2 ≠ 0 := fun h0 => ha (hqinj _ _ (sub_eq_zero.mp h0))
  have hu2 : q b1 - q b2 ≠ 0 := fun h0 => hbne (hqinj _ _ (sub_eq_zero.mp h0))
  have hwr : PowerSeries.derivative (q a1 - q a2) * (q b1 - q b2) =
      (q a1 - q a2) * PowerSeries.derivative (q b1 - q b2) := by
    refine hinj (mul_left_cancel₀ (mul_ne_zero hb0 he0) ?_)
    have g1 := h5 a1
    have g2 := h5 a2
    have g3 := h5 b1
    have g4 := h5 b2
    simp only [map_sub, map_mul] at g1 g2 g3 g4 ⊢
    rw [← he] at g1 g2 g3 g4
    set Q1 := (HahnSeries.ofPowerSeries ℤ ℝ) (q a1)
    set Q2 := (HahnSeries.ofPowerSeries ℤ ℝ) (q a2)
    set Q3 := (HahnSeries.ofPowerSeries ℤ ℝ) (q b1)
    set Q4 := (HahnSeries.ofPowerSeries ℤ ℝ) (q b2)
    linear_combination (Q3 - Q4) * (g1 - g2) - (Q1 - Q2) * (g3 - g4)
  have hq0 : ∀ i, PowerSeries.coeff 0 (q i) = 1 := by
    intro i
    have := congrArg PowerSeries.constantCoeff (hPq i)
    rw [map_mul, Pw_const] at this
    simpa using this
  have hq1 : ∀ i, PowerSeries.coeff 1 (q i) = -(G.degree i : ℝ) := by
    intro i
    have h6 := congrArg (PowerSeries.coeff 1) (hPq i)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h6
    simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons,
      Finset.sum_singleton] at h6
    have h7 : PowerSeries.coeff 1 (Pw G i) = (G.degree i : ℝ) := by simp [Pw, wc_one]
    have h8 : PowerSeries.coeff 0 (Pw G i) = 1 := by simp [Pw, wc]
    simp [h7, h8, hq0, PowerSeries.coeff_one] at h6
    linarith
  obtain ⟨r, u, hr, hu, hru⟩ := exists_factor hu1
  obtain ⟨s, v, hs, hv, hsv⟩ := exists_factor hu2
  have hrs := order_of_wronskian r s u v hr hs hu hv hwr
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact hu (by rw [← hru, map_sub, hq0, hq0, sub_self])
    · exact hu (by rw [← hru, map_sub, hq1, hq1, hda, sub_self])
  have h9 : PowerSeries.coeff 1 (q b1 - q b2) = 0 := by
    rw [hs, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [map_sub, hq1, hq1] at h9
  exact hdb (by exact_mod_cast (by linarith : (G.degree b1 : ℝ) = G.degree b2))
end P68
open P68
end P67
open P67 P67.P68
namespace P69
open Classical Polynomial
namespace P70
variable {V : Type} [Fintype V]
lemma omega_xs (G : SimpleGraph V) (i : V) :
    Hyperreal.omega * xs G i = 1 + Hyperreal.epsilon * Xv G i := by
  have h := Hyperreal.epsilon_mul_omega
  unfold Xv
  linear_combination (1 - Hyperreal.omega * xs G i) * h
lemma asym_Pw (G : SimpleGraph V) (i : V) : Asym (Hyperreal.omega * xs G i) (Pw G i) := by
  rw [omega_xs, Pw_eq]
  have h := asym_add (asym_C 1) (asym_mul asym_eps (asym_X G i))
  rwa [Hyperreal.coe_one, map_one] at h
theorem rigid_walks (G : SimpleGraph V) (B : V → V → ℝ)
    (hB : ∀ i, Hyperreal.omega * xs G i = 1 + ∑ j, (B i j : Hyperreal) * xs G j) (k : ℕ) (i : V) :
    ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ) := by
  have h1 : Asym (1 + Hyperreal.epsilon * ∑ j, (B i j : Hyperreal) * (Hyperreal.omega * xs G j))
      (1 + PowerSeries.X * ∑ j, PowerSeries.C (B i j) * Pw G j) := by
    have h := asym_add (asym_C 1) (asym_mul asym_eps (asym_sum Finset.univ _ _
      fun j _ => asym_mul (asym_C (B i j)) (asym_Pw G j)))
    rwa [Hyperreal.coe_one, map_one] at h
  have h2 : 1 + Hyperreal.epsilon * ∑ j, (B i j : Hyperreal) * (Hyperreal.omega * xs G j) =
      Hyperreal.omega * xs G i := by
    rw [hB i, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((B i j : Hyperreal) * xs G j) * Hyperreal.epsilon_mul_omega
  rw [h2] at h1
  have h3 := congrArg (PowerSeries.coeff (k + 1)) (asym_unique h1 (asym_Pw G i))
  simpa [Pw, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] using h3
end P70
open P70
end P69
open P69 P69.P70
namespace P72
open Classical Polynomial
namespace P73
variable {V : Type} [Fintype V]
theorem rigid_bridge (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hinj : Function.Injective (xs G)) (B : V → V → ℝ)
    (hB : ∀ i, Hyperreal.omega * xs G i = 1 + ∑ j, (B i j : Hyperreal) * xs G j)
    (h : ∃ α β γ : Hyperreal, ∀ i,
      ∑ j, (B i j : Hyperreal) * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ) : FRel G B := by
  obtain ⟨α, β, γ, hrel⟩ := h
  have hw := rigid_walks G B hB
  have hXinj : ∀ {a b : V}, Xf G a = Xf G b → a = b := by
    intro a b hab
    refine hinj (xs_eq_of_wc G a b fun k => ?_)
    rcases k with _ | k
    · rfl
    · have := congrArg (PowerSeries.coeff k) hab
      simpa [Xf] using this
  set y : V → Hyperreal := fun i => ∑ j, (B i j : Hyperreal) * (Hyperreal.omega * xs G j) ^ 2
    with hy
  have hYa : ∀ i, Asym (y i) (Yf G B i) := by
    intro i
    rw [Yf_eq G B hw]
    refine asym_sum Finset.univ _ _ fun j _ => asym_mul (asym_C (B i j)) ?_
    rw [pow_two, pow_two]
    exact asym_mul (asym_Pw G j) (asym_Pw G j)
  have hyrel : ∃ a2 a1 a0 : Hyperreal, ∀ i, y i = a2 * Xv G i ^ 2 + a1 * Xv G i + a0 := by
    refine ⟨α * Hyperreal.epsilon ^ 2, 2 * α * Hyperreal.epsilon + β,
      α + β * Hyperreal.omega + γ * Hyperreal.omega ^ 2, fun i => ?_⟩
    have h1 : y i = Hyperreal.omega ^ 2 * ∑ j, (B i j : Hyperreal) * xs G j ^ 2 := by
      rw [hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := omega_xs G i
    have h3 : Hyperreal.omega ^ 2 * xs G i = Xv G i + Hyperreal.omega := by unfold Xv; ring
    rw [h1, hrel i]
    linear_combination α * (Hyperreal.omega * xs G i + 1 + Hyperreal.epsilon * Xv G i) * h2 +
      β * h3
  obtain ⟨a2, a1, a0, hyr⟩ := hyrel
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ := Fintype.two_lt_card_iff.mp (show 2 < Fintype.card V by omega)
  have hdet : ∀ i, Yf G B i * ((Xf G p - Xf G q) * (Xf G p - Xf G r) * (Xf G q - Xf G r)) =
      Yf G B p * ((Xf G i - Xf G q) * (Xf G i - Xf G r) * (Xf G q - Xf G r)) -
      Yf G B q * ((Xf G i - Xf G p) * (Xf G i - Xf G r) * (Xf G p - Xf G r)) +
      Yf G B r * ((Xf G i - Xf G p) * (Xf G i - Xf G q) * (Xf G p - Xf G q)) := by
    intro i
    have hd : ∀ a b, Asym (Xv G a - Xv G b) (Xf G a - Xf G b) :=
      fun a b => asym_sub (asym_X G a) (asym_X G b)
    have hl := asym_mul (hYa i) (asym_mul (asym_mul (hd p q) (hd p r)) (hd q r))
    have hr := asym_add (asym_sub
      (asym_mul (hYa p) (asym_mul (asym_mul (hd i q) (hd i r)) (hd q r)))
      (asym_mul (hYa q) (asym_mul (asym_mul (hd i p) (hd i r)) (hd p r))))
      (asym_mul (hYa r) (asym_mul (asym_mul (hd i p) (hd i q)) (hd p q)))
    refine asym_unique hl ?_
    convert hr using 1
    rw [hyr i, hyr p, hyr q, hyr r]
    ring
  have hLinj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℝ) :=
    HahnSeries.ofPowerSeries_injective
  have hne : ∀ {a b : V}, a ≠ b → ((Xf G a : PowerSeries ℝ) : LaurentSeries ℝ) -
      ((Xf G b : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
    fun hab h0 => hab (hXinj (hLinj (sub_eq_zero.mp h0)))
  have n1 := hne hpq
  have n2 := hne hpr
  have n3 := hne hqr
  have hdL := fun i => congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (hdet i)
  simp only [map_add, map_sub, map_mul] at hdL
  set P := (HahnSeries.ofPowerSeries ℤ ℝ) (Xf G p)
  set Q := (HahnSeries.ofPowerSeries ℤ ℝ) (Xf G q)
  set R := (HahnSeries.ofPowerSeries ℤ ℝ) (Xf G r)
  set yp := (HahnSeries.ofPowerSeries ℤ ℝ) (Yf G B p)
  set yq := (HahnSeries.ofPowerSeries ℤ ℝ) (Yf G B q)
  set yr := (HahnSeries.ofPowerSeries ℤ ℝ) (Yf G B r)
  have hD : (P - Q) * (P - R) * (Q - R) ≠ 0 := mul_ne_zero (mul_ne_zero n1 n2) n3
  set D := (P - Q) * (P - R) * (Q - R) with hDd
  refine ⟨(yp * (Q - R) * (Q * R) - yq * (P - R) * (P * R) + yr * (P - Q) * (P * Q)) / D,
    -(yp * (Q - R) * (Q + R) - yq * (P - R) * (P + R) + yr * (P - Q) * (P + Q)) / D,
    (yp * (Q - R) - yq * (P - R) + yr * (P - Q)) / D, fun i => ?_⟩
  refine mul_right_cancel₀ hD ?_
  have h9 : ∀ u v w x : LaurentSeries ℝ, (w / D * x ^ 2 + v / D * x + u / D) * D =
      w * x ^ 2 + v * x + u := by
    intro u v w x
    field_simp
  rw [h9, hdL i]
  ring
end P73
open P73
end P72
open P72 P72.P73
namespace P75
open Classical Polynomial
namespace P76
variable {V : Type} [Fintype V]
lemma Pw_subst_walk (G : SimpleGraph V) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ))
    (ψ : PowerSeries ℝ) (hψ0 : PowerSeries.constantCoeff ψ = 0) (i : V) :
    (Pw G i).subst ψ = 1 + ψ * ∑ j, PowerSeries.C (B i j) * (Pw G j).subst ψ := by
  have hs : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero' hψ0
  have h := congrArg (PowerSeries.substAlgHom hs) (Pw_walk G B hw i)
  have hC : ∀ c : ℝ, PowerSeries.substAlgHom hs (PowerSeries.C c) = PowerSeries.C c :=
    fun c => (PowerSeries.substAlgHom hs).commutes c
  have hX : PowerSeries.substAlgHom hs (PowerSeries.X : PowerSeries ℝ) = ψ := PowerSeries.substAlgHom_X hs
  rw [map_add, map_one, map_mul, map_sum, hX] at h
  simp only [map_mul, hC] at h
  simpa only [PowerSeries.coe_substAlgHom] using h
lemma Pw_subst_eq (G : SimpleGraph V) (ψ : PowerSeries ℝ)
    (hψ0 : PowerSeries.constantCoeff ψ = 0) (i : V) :
    (Pw G i).subst ψ = 1 + ψ * (Xf G i).subst ψ := by
  have hs : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero' hψ0
  have h := congrArg (PowerSeries.substAlgHom hs) (Pw_eq G i)
  have hX : PowerSeries.substAlgHom hs (PowerSeries.X : PowerSeries ℝ) = ψ := PowerSeries.substAlgHom_X hs
  rw [map_add, map_one, map_mul, hX] at h
  simpa only [PowerSeries.coe_substAlgHom] using h
theorem frel_subst (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ))
    (A0 A1 A2 : LaurentSeries ℝ)
    (h : ∀ i, ((Yf G B i : PowerSeries ℝ) : LaurentSeries ℝ) =
      A2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        A1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + A0)
    (ψ : PowerSeries ℝ) (hψ0 : PowerSeries.constantCoeff ψ = 0)
    (hψ : ((ψ : PowerSeries ℝ) : LaurentSeries ℝ) * A2 =
      ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2) :
    ∃ U0 U1 U2 : LaurentSeries ℝ, ∀ i,
      (((Xf G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) =
        U2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
          U1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + U0 := by
  have hA := frel_ne_eps G hV hW B hw A0 A1 A2 h
  obtain ⟨b0, c0, hrel⟩ := rel_Pw G B hw A0 A1 A2 h
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℝ) :=
    HahnSeries.ofPowerSeries_injective
  set e : LaurentSeries ℝ := ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) with he
  set p : LaurentSeries ℝ := ((ψ : PowerSeries ℝ) : LaurentSeries ℝ) with hp
  have he0 : e ≠ 0 := fun h0 => PowerSeries.X_ne_zero (hinj (h0.trans (map_zero _).symm))
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hψ
    exact pow_ne_zero 2 he0 hψ.symm
  have hpe : p ≠ e := by
    intro h0
    rw [h0, pow_two] at hψ
    exact hA (mul_left_cancel₀ he0 hψ)
  set b := p * b0 / e ^ 2 with hb
  set c := p * c0 / e ^ 2 with hc
  set s := 1 - p / e with hs
  have hs0 : s ≠ 0 := by
    intro h0
    have : p / e = 1 := (sub_eq_zero.mp h0).symm
    exact hpe ((div_eq_one_iff_eq he0).mp this)
  have hb' : p * b0 = e ^ 2 * b := by rw [hb]; field_simp
  have hc' : p * c0 = e ^ 2 * c := by rw [hc]; field_simp
  have hse : p = e * (1 - s) := by rw [hs]; field_simp; ring
  have h1 : ∀ i, p * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
      ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 =
      ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) + c := by
    intro i
    refine mul_left_cancel₀ (pow_ne_zero 2 he0) ?_
    linear_combination p * hrel i + ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 * hψ +
      ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) * hb' + hc'
  have h2 : ∀ i, p * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
      ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) =
      (1 - s) * (((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) - 1) := by
    intro i
    have h3 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_walk G B hw i)
    simp only [map_add, map_one, map_mul, map_sum] at h3
    rw [← he] at h3
    rw [hse]
    linear_combination (-(1 - s)) * h3
  have h3 : ∀ i, (((Pw G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) = 1 +
      p * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
        (((Pw G j).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro i
    have h4 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_subst_walk G B hw ψ hψ0 i)
    simpa only [map_add, map_one, map_mul, map_sum] using h4
  set κ := b * (1 - s) - c * s with hκ
  have h4 := lin_inj B ψ hψ0
    (fun i => s * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
      b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) -
      κ * (((Pw G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ)) (by
    intro i
    have e1 : ∀ f g q : V → LaurentSeries ℝ, ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) :
        LaurentSeries ℝ) * (s * f j + b * g j - κ * q j) =
        s * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * f j +
        b * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * g j -
        κ * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * q j := by
      intro f g q
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    linear_combination (-s) * h1 i - b * h2 i - κ * h3 i)
  have h5 : ∀ i, s * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
      b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) =
      κ * (((Pw G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) :=
    fun i => sub_eq_zero.mp (congrFun h4 i)
  have hκ0 : κ ≠ 0 := by
    intro h0
    have h6 : ∀ i, ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) = -b / s := by
      intro i
      have h7 := h5 i
      rw [h0, zero_mul] at h7
      have h8 : ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
        fun h9 => Pw_ne G i (hinj (h9.trans (map_zero _).symm))
      rw [eq_div_iff hs0]
      refine mul_left_cancel₀ h8 ?_
      linear_combination h7
    obtain ⟨a1, a2, ha⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
    exact ha (Pw_inj G hW (hinj ((h6 a1).trans (h6 a2).symm)))
  refine ⟨(s + b - κ) / (κ * p), (2 * s + b) * e / (κ * p), s * e ^ 2 / (κ * p), fun i => ?_⟩
  have h6 := h5 i
  have h7 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_eq G i)
  have h8 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_subst_eq G ψ hψ0 i)
  simp only [map_add, map_one, map_mul] at h7 h8
  rw [h7, h8, ← he, ← hp] at h6
  refine mul_left_cancel₀ (mul_ne_zero hκ0 hp0) ?_
  have h9 : ∀ u v w x : LaurentSeries ℝ, κ * p * (w / (κ * p) * x ^ 2 + v / (κ * p) * x +
      u / (κ * p)) = w * x ^ 2 + v * x + u := by
    intro u v w x
    field_simp
  rw [h9]
  linear_combination -h6
end P76
open P76
end P75
open P75 P75.P76
namespace P78
open Classical Polynomial
namespace P79
variable {V : Type} [Fintype V]
theorem rigid_one (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b)
    (h1 : (Finset.univ.image fun i => G.degree i).card ≤ 1) : False := by
  obtain ⟨a, b, hab⟩ := exists_deg_ne G (by omega) hW
  exact hab (Finset.card_le_one.mp h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
end P79
open P79
end P78
open P78 P78.P79
namespace P81
open Classical Polynomial
lemma isUnit_sub {x y : PowerSeries ℝ}
    (h : PowerSeries.constantCoeff x ≠ PowerSeries.constantCoeff y) : IsUnit (x - y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)
lemma quad_lift (x y : Fin 3 → PowerSeries ℝ)
    (hx : ∀ i j, i ≠ j → PowerSeries.constantCoeff (x i) ≠ PowerSeries.constantCoeff (x j))
    (c0 c1 c2 : LaurentSeries ℝ)
    (h : ∀ i, ((y i : PowerSeries ℝ) : LaurentSeries ℝ) =
      c2 * ((x i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        c1 * ((x i : PowerSeries ℝ) : LaurentSeries ℝ) + c0) :
    ∃ p0 p1 p2 : PowerSeries ℝ, c0 = (p0 : LaurentSeries ℝ) ∧ c1 = (p1 : LaurentSeries ℝ) ∧
      c2 = (p2 : LaurentSeries ℝ) := by
  obtain ⟨v, hv⟩ := (isUnit_sub (hx 0 1 (by decide))).exists_right_inv
  obtain ⟨w, hw⟩ := (isUnit_sub (hx 0 2 (by decide))).exists_right_inv
  obtain ⟨u, hu⟩ := (isUnit_sub (hx 1 2 (by decide))).exists_right_inv
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hv' := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) hv
  have hw' := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) hw
  have hu' := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) hu
  simp only [map_mul, map_sub, map_one] at hv' hw' hu'
  set q2 : PowerSeries ℝ := ((y 0 - y 1) * v - (y 0 - y 2) * w) * u with hq2
  have e1 : (((y 0 - y 1) * v : PowerSeries ℝ) : LaurentSeries ℝ) =
      c2 * ((x 0 : LaurentSeries ℝ) + (x 1 : LaurentSeries ℝ)) + c1 := by
    simp only [map_mul, map_sub]
    linear_combination (h0 - h1) * (v : LaurentSeries ℝ) +
      (c2 * ((x 0 : LaurentSeries ℝ) + (x 1 : LaurentSeries ℝ)) + c1) * hv'
  have e2 : (((y 0 - y 2) * w : PowerSeries ℝ) : LaurentSeries ℝ) =
      c2 * ((x 0 : LaurentSeries ℝ) + (x 2 : LaurentSeries ℝ)) + c1 := by
    simp only [map_mul, map_sub]
    linear_combination (h0 - h2) * (w : LaurentSeries ℝ) +
      (c2 * ((x 0 : LaurentSeries ℝ) + (x 2 : LaurentSeries ℝ)) + c1) * hw'
  have e3 : c2 = (q2 : LaurentSeries ℝ) := by
    rw [hq2, map_mul, map_sub, e1, e2]
    linear_combination -c2 * hu'
  have e4 : c1 = (((y 0 - y 1) * v - q2 * (x 0 + x 1) : PowerSeries ℝ) : LaurentSeries ℝ) := by
    rw [map_sub, e1, map_mul, ← e3, map_add]; ring
  refine ⟨y 0 - q2 * x 0 ^ 2 - ((y 0 - y 1) * v - q2 * (x 0 + x 1)) * x 0, _, _, ?_, e4, e3⟩
  rw [map_sub, map_sub, map_mul _ q2, map_mul _ _ (x 0), ← e4, ← e3, map_pow]
  linear_combination -h0
lemma quad_dvd (x : Fin 3 → PowerSeries ℝ)
    (hx : ∀ i j, i ≠ j → PowerSeries.constantCoeff (x i) ≠ PowerSeries.constantCoeff (x j))
    (p0 p1 p2 N : PowerSeries ℝ) (h : ∀ i, N ∣ p2 * x i ^ 2 + p1 * x i + p0) :
    N ∣ p0 ∧ N ∣ p1 ∧ N ∣ p2 := by
  have e1 : N ∣ p2 * (x 0 + x 1) + p1 := by
    rw [← (isUnit_sub (hx 0 1 (by decide))).dvd_mul_left]
    convert dvd_sub (h 0) (h 1) using 1; ring
  have e2 : N ∣ p2 * (x 0 + x 2) + p1 := by
    rw [← (isUnit_sub (hx 0 2 (by decide))).dvd_mul_left]
    convert dvd_sub (h 0) (h 2) using 1; ring
  have e3 : N ∣ p2 := by
    rw [← (isUnit_sub (hx 1 2 (by decide))).dvd_mul_left]
    convert dvd_sub e1 e2 using 1; ring
  have e4 : N ∣ p1 := (dvd_add_right (e3.mul_right _)).mp e1
  exact ⟨(dvd_add_right (dvd_add (e3.mul_right _) (e4.mul_right _))).mp (h 0), e4, e3⟩
lemma exists_split {f : PowerSeries ℝ} (hf : f ≠ 0) :
    ∃ (r : ℕ) (v : PowerSeries ℝ), PowerSeries.constantCoeff v ≠ 0 ∧
      f = PowerSeries.X ^ r * v := by
  obtain ⟨v, h, hv⟩ := (FiniteMultiplicity.of_prime_left
    (PowerSeries.prime_X (R := ℝ)) hf).exists_eq_pow_mul_and_not_dvd
  exact ⟨_, v, fun h0 => hv (PowerSeries.X_dvd_iff.mpr h0), h⟩
lemma subst_cong (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (h : ℕ)
    (hd : PowerSeries.X ^ h ∣ σ PowerSeries.X - PowerSeries.X) (f : PowerSeries ℝ) :
    PowerSeries.X ^ h ∣ σ f - f := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have hX : (PowerSeries.X : PowerSeries ℝ) ∣ σ PowerSeries.X :=
    (dvd_sub_self_right).mp ((dvd_pow_self _ hh.ne').trans hd)
  have hp' : ∀ p : Polynomial ℝ, (p : PowerSeries ℝ) =
      Polynomial.aeval (PowerSeries.X : PowerSeries ℝ) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, hp, hq, map_add]
    | monomial n a =>
      rw [Polynomial.coe_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_apply]
      ext m
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial]
  have hp : ∀ p : Polynomial ℝ, σ (p : PowerSeries ℝ) = Polynomial.aeval (σ PowerSeries.X) p := by
    intro p
    rw [Polynomial.aeval_algHom_apply, ← hp']
  obtain ⟨g, hg⟩ : PowerSeries.X ^ h ∣ f - (PowerSeries.trunc h f : PowerSeries ℝ) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [PowerSeries.coeff_trunc, hm]
  have e : f = (PowerSeries.trunc h f : PowerSeries ℝ) + PowerSeries.X ^ h * g := by
    rw [← hg]; ring
  generalize PowerSeries.trunc h f = p at e
  have h1 : PowerSeries.X ^ h ∣ σ (p : PowerSeries ℝ) - (p : PowerSeries ℝ) := by
    refine hd.trans ?_
    rw [hp p, hp' p]
    simpa [Polynomial.aeval_def, ← Polynomial.eval_map] using
      Polynomial.sub_dvd_eval_sub (σ PowerSeries.X) PowerSeries.X
        (p.map (algebraMap ℝ (PowerSeries ℝ)))
  have h2 : PowerSeries.X ^ h ∣ σ (PowerSeries.X ^ h * g) := by
    rw [map_mul, map_pow]
    exact (pow_dvd_pow_of_dvd hX h).mul_right _
  have h3 : σ f - f = (σ (p : PowerSeries ℝ) - (p : PowerSeries ℝ)) + σ (PowerSeries.X ^ h * g) -
      PowerSeries.X ^ h * g := by
    rw [e, map_add]; ring
  rw [h3]
  exact dvd_sub (dvd_add h1 h2) (dvd_mul_right _ _)
lemma cc_eq (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (s : PowerSeries ℝ)
    (hσ : σ PowerSeries.X = PowerSeries.X * s) (f : PowerSeries ℝ) :
    PowerSeries.constantCoeff (σ f) = PowerSeries.constantCoeff f := by
  have h := subst_cong σ 1 ⟨s - 1, by rw [hσ]; ring⟩ f
  rw [pow_one, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at h
  exact h
lemma pair_eq (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (s : PowerSeries ℝ)
    (hσ : σ PowerSeries.X = PowerSeries.X * s) (U0 U1 U2 y z : PowerSeries ℝ) (hyz : y ≠ z)
    (hc : PowerSeries.constantCoeff y = PowerSeries.constantCoeff z)
    (hy : σ y = U2 * y ^ 2 + U1 * y + U0) (hz : σ z = U2 * z ^ 2 + U1 * z + U0) :
    ∃ (r : ℕ) (v : PowerSeries ℝ), 1 ≤ r ∧ PowerSeries.constantCoeff v ≠ 0 ∧
      y - z = PowerSeries.X ^ r * v ∧ s ^ r * σ v = v * (U2 * (y + z) + U1) := by
  obtain ⟨r, v, hv, h⟩ := exists_split (sub_ne_zero.mpr hyz)
  have hr : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    subst this
    apply hv
    rw [pow_zero, one_mul] at h
    rw [← h, map_sub, hc, sub_self]
  refine ⟨r, v, hr, hv, h, ?_⟩
  have h1 := congrArg σ h
  rw [map_sub, hy, hz, map_mul, map_pow, hσ, mul_pow] at h1
  apply mul_left_cancel₀ (pow_ne_zero r (PowerSeries.X_ne_zero (R := ℝ)))
  linear_combination -h1 + (U2 * (y + z) + U1) * h
lemma pow_sub_one_split (s : PowerSeries ℝ) (hs : PowerSeries.constantCoeff s = 1) (r : ℕ) :
    ∃ g : PowerSeries ℝ, PowerSeries.constantCoeff g = r ∧ s ^ r - 1 = (s - 1) * g := by
  refine ⟨∑ i ∈ Finset.range r, s ^ i, by simp [hs], ?_⟩
  rw [mul_comm, geom_sum_mul]
lemma scale_sq (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (s : PowerSeries ℝ)
    (hσ : σ PowerSeries.X = PowerSeries.X * s) (x : Fin 3 → PowerSeries ℝ)
    (hx : ∀ i j, i ≠ j → PowerSeries.constantCoeff (x i) ≠ PowerSeries.constantCoeff (x j))
    (U0 U1 U2 : PowerSeries ℝ) (hU : ∀ i, σ (x i) = U2 * x i ^ 2 + U1 * x i + U0)
    (y z : PowerSeries ℝ) (hyz : y ≠ z)
    (hc : PowerSeries.constantCoeff y = PowerSeries.constantCoeff z)
    (hy : σ y = U2 * y ^ 2 + U1 * y + U0) (hz : σ z = U2 * z ^ 2 + U1 * z + U0) :
    PowerSeries.constantCoeff s = 1 ∨ PowerSeries.constantCoeff s = -1 := by
  have hX : ∀ f, PowerSeries.X ∣ σ f - f := fun f => by
    simpa using subst_cong σ 1 ⟨s - 1, by rw [hσ]; ring⟩ f
  obtain ⟨-, h1, h2⟩ := quad_dvd x hx U0 (U1 - 1) U2 PowerSeries.X (fun i => by
    have := hX (x i)
    rw [hU i] at this
    convert this using 1; ring)
  obtain ⟨r, v, hr, hv, -, h⟩ := pair_eq σ s hσ U0 U1 U2 y z hyz hc hy hz
  have e := congrArg PowerSeries.constantCoeff h
  have e1 : PowerSeries.constantCoeff U1 = 1 := by
    have := PowerSeries.X_dvd_iff.mp h1
    rwa [map_sub, map_one, sub_eq_zero] at this
  rw [map_mul, map_mul, map_add, map_mul, PowerSeries.X_dvd_iff.mp h2, e1, cc_eq σ s hσ, map_pow]
    at e
  have e2 : PowerSeries.constantCoeff s ^ r = 1 := by
    apply mul_right_cancel₀ hv
    linear_combination e
  rcases (pow_eq_one_iff_cases).mp e2 with h | h | h
  · omega
  · exact Or.inl h
  · exact Or.inr h.1
lemma case_pos (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (s : PowerSeries ℝ)
    (hσ : σ PowerSeries.X = PowerSeries.X * s) (hs : PowerSeries.constantCoeff s = 1)
    (x : Fin 3 → PowerSeries ℝ)
    (hx : ∀ i j, i ≠ j → PowerSeries.constantCoeff (x i) ≠ PowerSeries.constantCoeff (x j))
    (U0 U1 U2 : PowerSeries ℝ) (hU : ∀ i, σ (x i) = U2 * x i ^ 2 + U1 * x i + U0)
    (y z : PowerSeries ℝ) (hyz : y ≠ z)
    (hc : PowerSeries.constantCoeff y = PowerSeries.constantCoeff z)
    (hy : σ y = U2 * y ^ 2 + U1 * y + U0) (hz : σ z = U2 * z ^ 2 + U1 * z + U0) :
    s = 1 := by
  by_contra hne
  obtain ⟨m, k, hk, hm⟩ := exists_split (sub_ne_zero.mpr hne)
  have hX : ∀ f, PowerSeries.X ^ (m + 1) ∣ σ f - f := fun f =>
    subst_cong σ (m + 1) ⟨k, by rw [hσ]; linear_combination PowerSeries.X * hm⟩ f
  obtain ⟨-, h1, h2⟩ := quad_dvd x hx U0 (U1 - 1) U2 (PowerSeries.X ^ (m + 1)) (fun i => by
    have := hX (x i)
    rw [hU i] at this
    convert this using 1; ring)
  obtain ⟨r, v, hr, hv, -, h⟩ := pair_eq σ s hσ U0 U1 U2 y z hyz hc hy hz
  obtain ⟨g, hg, hg'⟩ := pow_sub_one_split s hs r
  have h3 : PowerSeries.X ^ m * PowerSeries.X ∣ PowerSeries.X ^ m * (k * g * σ v) := by
    rw [← pow_succ]
    have h4 : PowerSeries.X ^ (m + 1) ∣ v * (U2 * (y + z) + (U1 - 1)) - (σ v - v) :=
      dvd_sub (((h2.mul_right _).add h1).mul_left _) (hX v)
    convert h4 using 1
    linear_combination h - σ v * hg' - g * σ v * hm
  have h5 := (mul_dvd_mul_iff_left (pow_ne_zero m (PowerSeries.X_ne_zero (R := ℝ)))).mp h3
  rw [PowerSeries.X_dvd_iff, map_mul, map_mul, cc_eq σ s hσ, hg] at h5
  have hr' : (r : ℝ) ≠ 0 := by positivity
  exact (mul_ne_zero (mul_ne_zero hk hr') hv) h5
lemma case_neg {ι : Type} (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (s : PowerSeries ℝ)
    (hσ : σ PowerSeries.X = PowerSeries.X * s) (hs : PowerSeries.constantCoeff s = -1)
    (x : ι → PowerSeries ℝ) (t : Fin 3 → ι)
    (ht : ∀ i j, i ≠ j →
      PowerSeries.constantCoeff (x (t i)) ≠ PowerSeries.constantCoeff (x (t j)))
    (U0 U1 U2 : PowerSeries ℝ) (hU : ∀ i, σ (x i) = U2 * x i ^ 2 + U1 * x i + U0)
    (a b c : ℝ) (ha : a ≠ 0)
    (hl : ∀ i, PowerSeries.coeff 1 (x i) = a * PowerSeries.constantCoeff (x i) ^ 2 +
      b * PowerSeries.constantCoeff (x i) + c) :
    ∃ R0 R1 R2 R3 k : ℝ, R3 ≠ 0 ∧
      (∀ i, R3 * PowerSeries.constantCoeff (x i) ^ 3 + R2 * PowerSeries.constantCoeff (x i) ^ 2 +
        R1 * PowerSeries.constantCoeff (x i) + R0 = 0) ∧
      ∀ i j, x i ≠ x j → PowerSeries.constantCoeff (x i) = PowerSeries.constantCoeff (x j) →
        ∃ r : ℕ, 1 ≤ r ∧ 3 * R3 * PowerSeries.constantCoeff (x i) ^ 2 +
          2 * R2 * PowerSeries.constantCoeff (x i) + R1 = r * k := by
  have hX1 : ∀ f, PowerSeries.X ∣ σ f - f := fun f => by
    simpa using subst_cong σ 1 ⟨s - 1, by rw [hσ]; ring⟩ f
  have hcc := cc_eq σ s hσ
  have hsplit : ∀ f : PowerSeries ℝ, ∃ g, f =
      PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X * g := fun f => by
    obtain ⟨g, hg⟩ : PowerSeries.X ∣ f - PowerSeries.C (PowerSeries.constantCoeff f) := by
      rw [PowerSeries.X_dvd_iff]; simp
    exact ⟨g, by rw [← hg]; ring⟩
  have hσC : ∀ r : ℝ, σ (PowerSeries.C r) = PowerSeries.C r := fun r => σ.commutes r
  obtain ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩ := quad_dvd (fun i => x (t i)) ht U0 (U1 - 1) U2
    PowerSeries.X (fun i => by
      have := hX1 (x (t i))
      rw [hU (t i)] at this
      convert this using 1; ring)
  obtain ⟨b1, hb1⟩ := hsplit s
  rw [hs, map_neg, map_one] at hb1
  obtain ⟨e, he⟩ := hsplit b1
  obtain ⟨w0, hw0⟩ := hsplit u0
  obtain ⟨w1, hw1⟩ := hsplit u1
  obtain ⟨w2, hw2⟩ := hsplit u2
  set β : ℝ := PowerSeries.constantCoeff b1 with hβ
  set v0 : ℝ := PowerSeries.constantCoeff u0 with hv0
  set v1 : ℝ := PowerSeries.constantCoeff u1 with hv1
  set v2 : ℝ := PowerSeries.constantCoeff u2 with hv2
  have hv2a : v2 = -2 * a := by
    have hq : ∀ i, v2 * PowerSeries.constantCoeff (x i) ^ 2 +
        v1 * PowerSeries.constantCoeff (x i) + v0 =
        -2 * (a * PowerSeries.constantCoeff (x i) ^ 2 +
          b * PowerSeries.constantCoeff (x i) + c) := by
      intro i
      rw [← hl i]
      obtain ⟨g, hg⟩ : PowerSeries.X ^ 2 ∣ x i - PowerSeries.C (PowerSeries.constantCoeff (x i)) -
          PowerSeries.X * PowerSeries.C (PowerSeries.coeff 1 (x i)) := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp
        · simp
      have hg' := congrArg σ hg
      rw [map_sub, map_sub, hσC, map_mul, map_mul, map_pow, hσC, hσ] at hg'
      have h1 : u2 * x i ^ 2 + u1 * x i + u0 =
          (s - 1) * PowerSeries.C (PowerSeries.coeff 1 (x i)) +
            PowerSeries.X * (s ^ 2 * σ g - g) := by
        apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℝ))
        linear_combination hg' - hg - hU i - x i ^ 2 * hu2 - x i * hu1 - hu0
      have h2 := congrArg PowerSeries.constantCoeff h1
      simp only [map_add, map_mul, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_C, hs] at h2
      linear_combination h2
    have h0 := quad_dvd (fun i => PowerSeries.C (PowerSeries.constantCoeff (x (t i))))
      (fun i j h => by simpa using ht i j h) (PowerSeries.C (v0 + 2 * c))
      (PowerSeries.C (v1 + 2 * b)) (PowerSeries.C (v2 + 2 * a)) 0 (fun i => by
        rw [zero_dvd_iff, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add]
        rw [show (v2 + 2 * a) * PowerSeries.constantCoeff (x (t i)) ^ 2 +
          (v1 + 2 * b) * PowerSeries.constantCoeff (x (t i)) + (v0 + 2 * c) = 0 by
            linear_combination hq (t i), map_zero])
    have h1 := congrArg PowerSeries.constantCoeff (zero_dvd_iff.mp h0.2.2)
    rw [PowerSeries.constantCoeff_C, map_zero] at h1
    linarith
  have hσw : ∀ (v : ℝ) (u w : PowerSeries ℝ), u = PowerSeries.C v + PowerSeries.X * w →
      σ u = PowerSeries.C v + PowerSeries.X * (s * σ w) := by
    intro v u w h
    rw [h, map_add, map_mul, hσC, hσ]; ring
  have hσU2 : σ U2 = PowerSeries.X * s * (PowerSeries.C v2 + PowerSeries.X * (s * σ w2)) := by
    rw [hu2, map_mul, hσ, hσw _ _ _ hw2]
  have hσU1 : σ U1 = 1 + PowerSeries.X * s * (PowerSeries.C v1 + PowerSeries.X * (s * σ w1)) := by
    rw [show U1 = 1 + PowerSeries.X * u1 by rw [← hu1]; ring, map_add, map_one, map_mul, hσ,
      hσw _ _ _ hw1]
  have hσU0 : σ U0 = PowerSeries.X * s * (PowerSeries.C v0 + PowerSeries.X * (s * σ w0)) := by
    rw [hu0, map_mul, hσ, hσw _ _ _ hw0]
  let q : Polynomial (PowerSeries ℝ) := C u2 * X ^ 2 + C u1 * X + C u0
  let F : Polynomial (PowerSeries ℝ) :=
    (C w2 * X ^ 2 + C w1 * X + C w0) +
    C b1 * (C (PowerSeries.C v2) * X ^ 2 + C (PowerSeries.C v1) * X + C (PowerSeries.C v0)) +
    C s * (q * (C (PowerSeries.C v2) * (2 * X + C PowerSeries.X * q) + C (PowerSeries.C v1))) +
    C (s ^ 2) * (C (σ w2) * (X + C PowerSeries.X * q) ^ 2 +
      C (σ w1) * (X + C PowerSeries.X * q) + C (σ w0))
  have hF : ∀ i, σ (σ (x i)) - x i = PowerSeries.X ^ 2 * F.eval (x i) := by
    intro i
    have hq : q.eval (x i) = u2 * x i ^ 2 + u1 * x i + u0 := by simp [q]
    have hz : σ (x i) = x i + PowerSeries.X * q.eval (x i) := by
      rw [hq]; linear_combination hU i + x i ^ 2 * hu2 + x i * hu1 + hu0
    have h1 : σ (σ (x i)) = σ U2 * σ (x i) ^ 2 + σ U1 * σ (x i) + σ U0 := by
      conv_lhs => rw [hU i]
      simp only [map_add, map_mul, map_pow]
    have hFe : F.eval (x i) = (w2 * x i ^ 2 + w1 * x i + w0) +
        b1 * (PowerSeries.C v2 * x i ^ 2 + PowerSeries.C v1 * x i + PowerSeries.C v0) +
        s * (q.eval (x i) * (PowerSeries.C v2 * (2 * x i + PowerSeries.X * q.eval (x i)) +
          PowerSeries.C v1)) +
        s ^ 2 * (σ w2 * (x i + PowerSeries.X * q.eval (x i)) ^ 2 +
          σ w1 * (x i + PowerSeries.X * q.eval (x i)) + σ w0) := by
      simp [F]
    rw [h1, hσU2, hσU1, hσU0, hz, hFe]
    generalize q.eval (x i) = Q at *
    have hq' : Q = (PowerSeries.C v2 * x i ^ 2 + PowerSeries.C v1 * x i + PowerSeries.C v0) +
        PowerSeries.X * (w2 * x i ^ 2 + w1 * x i + w0) := by
      rw [hq, hw2, hw1, hw0]; ring
    linear_combination PowerSeries.X * hq' + PowerSeries.X *
      (PowerSeries.C v2 * x i ^ 2 + PowerSeries.C v1 * x i + PowerSeries.C v0) * hb1
  have hσb : σ b1 = PowerSeries.C β + PowerSeries.X * (s * σ e) := hσw _ _ _ he
  have hσs : σ s = -1 + PowerSeries.X * s * σ b1 := by
    conv_lhs => rw [hb1]
    rw [map_add, map_neg, map_one, map_mul, hσ]
  obtain ⟨K, hK⟩ : ∃ K, s * σ s = 1 + PowerSeries.X ^ 2 * K := by
    refine ⟨-e + (s - 1) * b1 * PowerSeries.C β + s ^ 3 * σ e, ?_⟩
    rw [hσs, hσb]
    linear_combination (-1 + PowerSeries.X * (s - 1) * PowerSeries.C β) * hb1 -
      PowerSeries.X * he
  let T : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ := σ.comp σ
  have hT : ∀ f, T f = σ (σ f) := fun f => rfl
  have hTX : T PowerSeries.X = PowerSeries.X * (1 + PowerSeries.X ^ 2 * K) := by
    rw [hT, hσ, map_mul, hσ, ← hK]; ring
  have hT3 : ∀ f, PowerSeries.X ^ 3 ∣ T f - f :=
    subst_cong T 3 ⟨K, by rw [hTX]; ring⟩
  have hccF : ∀ (P : Polynomial (PowerSeries ℝ)) (y : PowerSeries ℝ),
      PowerSeries.constantCoeff (P.eval y) =
        (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff y) := by
    intro P y
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  obtain ⟨R0, R1, R2, hR⟩ : ∃ R0 R1 R2 : ℝ, F.map PowerSeries.constantCoeff =
      C (-2 * v2 ^ 2) * X ^ 3 + C R2 * X ^ 2 + C R1 * X + C R0 := by
    refine ⟨2 * PowerSeries.constantCoeff w0 + β * v0 - v0 * v1,
      2 * PowerSeries.constantCoeff w1 + β * v1 - (v1 ^ 2 + 2 * v0 * v2),
      2 * PowerSeries.constantCoeff w2 + β * v2 - 3 * v1 * v2, ?_⟩
    simp only [F, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_ofNat, hcc, hs, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C, map_pow, ← hβ, ← hv0, ← hv1, ← hv2, map_zero, map_add, map_sub,
      map_mul, map_neg, map_one, map_ofNat]
    ring
  refine ⟨R0, R1, R2, -2 * v2 ^ 2, PowerSeries.constantCoeff K, ?_, ?_, ?_⟩
  · rw [hv2a]
    have : 0 < a ^ 2 := by positivity
    nlinarith
  · intro i
    have h1 : PowerSeries.X ^ 2 * PowerSeries.X ∣ PowerSeries.X ^ 2 * F.eval (x i) := by
      rw [← hF i, ← pow_succ]; exact hT3 (x i)
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := ℝ)))).mp h1
    rw [PowerSeries.X_dvd_iff, hccF, hR] at h2
    simpa using h2
  · intro i j hij hc
    obtain ⟨r, v, hr, hv, h, -⟩ := pair_eq σ s hσ U0 U1 U2 (x i) (x j) hij hc (hU i) (hU j)
    refine ⟨r, hr, ?_⟩
    obtain ⟨g, hg, hg'⟩ := pow_sub_one_split (1 + PowerSeries.X ^ 2 * K) (by simp) r
    obtain ⟨m, hm⟩ := hT3 v
    obtain ⟨n, hn⟩ : ∃ n, F.eval (x i) = F.eval (x j) + F.derivative.eval (x j) * (x i - x j) +
        n * (x i - x j) ^ 2 := by
      have := F.binomExpansion (x j) (x i - x j)
      rw [add_sub_cancel] at this
      exact ⟨_, this.2⟩
    have h1 := congrArg T h
    rw [map_sub, map_mul, map_pow, hTX, mul_pow] at h1
    have h2 : K * g * T v + PowerSeries.X * m =
        v * (F.derivative.eval (x j) + n * (x i - x j)) := by
      apply mul_left_cancel₀ (pow_ne_zero (r + 2) (PowerSeries.X_ne_zero (R := ℝ)))
      have h3 := hF i
      have h4 := hF j
      rw [← hT] at h3 h4
      linear_combination (-PowerSeries.X ^ r * T v) * hg' - PowerSeries.X ^ r * hm - h1 + h3 - h4 +
        h + PowerSeries.X ^ 2 * hn +
        PowerSeries.X ^ 2 * (F.derivative.eval (x j) + n * (x i - x j)) * h
    have h3 := congrArg PowerSeries.constantCoeff h2
    have hTv : PowerSeries.constantCoeff (T v) = PowerSeries.constantCoeff v := by
      rw [hT, hcc, hcc]
    have hder : ∀ r3 r2 r1 r0 d : ℝ, (Polynomial.derivative
        (C r3 * X ^ 3 + C r2 * X ^ 2 + C r1 * X + C r0)).eval d =
        3 * r3 * d ^ 2 + 2 * r2 * d + r1 := by
      intro r3 r2 r1 r0 d
      simp; ring
    have hFd : PowerSeries.constantCoeff (F.derivative.eval (x j)) =
        3 * (-2 * v2 ^ 2) * PowerSeries.constantCoeff (x j) ^ 2 +
          2 * R2 * PowerSeries.constantCoeff (x j) + R1 := by
      rw [hccF, ← Polynomial.derivative_map, hR, hder]
    simp only [map_add, map_mul, map_sub, hg, hTv, PowerSeries.constantCoeff_X, hFd, hc,
      sub_self] at h3
    apply mul_left_cancel₀ hv
    rw [hc]
    linear_combination -h3
lemma deg_comb {V : Type} [Fintype V] (G : SimpleGraph V)
    (h2 : ∀ i j, G.degree i = G.degree j → wc G 2 i = wc G 2 j)
    (D1 D2 D3 : ℕ) (h12 : D1 < D2) (h23 : D2 < D3)
    (hD : ∀ i, G.degree i = D1 ∨ G.degree i = D2 ∨ G.degree i = D3)
    (e1 : ∃ i, G.degree i = D1) (e2 : ∃ i, G.degree i = D2) (e3 : ∃ i, G.degree i = D3)
    (hs : (∀ i j, G.degree i = D2 → G.degree j = D2 → i = j) ∨
      ((∀ i j, G.degree i = D1 → G.degree j = D1 → i = j) ∧
        (∀ i j, G.degree i = D3 → G.degree j = D3 → i = j))) :
    ∀ i j, G.degree i = G.degree j → ∀ k, wc G k i = wc G k j := by
  obtain ⟨m1, d1⟩ := e1
  obtain ⟨m2, d2⟩ := e2
  obtain ⟨m3, d3⟩ := e3
  let N : ℕ → V → ℤ := fun D i => ∑ j, if G.degree j = D then aE ℤ G i j else 0
  have hsum : ∀ f : V → ℤ, (∀ i j, G.degree i = G.degree j → f i = f j) → ∀ i,
      ∑ j, aE ℤ G i j * f j = f m1 * N D1 i + f m2 * N D2 i + f m3 * N D3 i := by
    intro f hf i
    simp only [N, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hD j with h | h | h
    · rw [hf j m1 (h.trans d1.symm), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [hf j m2 (h.trans d2.symm), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [hf j m3 (h.trans d3.symm), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hdeg : ∀ i, (G.degree i : ℤ) = N D1 i + N D2 i + N D3 i := by
    intro i
    have := hsum (fun _ => 1) (fun _ _ _ => rfl) i
    rw [← wc_one, show wc G 1 i = ∑ j, aE ℤ G i j * 1 from rfl, this]; ring
  have htwo : ∀ i, wc G 2 i = D1 * N D1 i + D2 * N D2 i + D3 * N D3 i := by
    intro i
    have := hsum (wc G 1) (fun i j h => by rw [wc_one, wc_one, h]) i
    rw [show wc G 2 i = ∑ j, aE ℤ G i j * wc G 1 j from rfl, this, wc_one, wc_one, wc_one,
      d1, d2, d3]
  have hsing : ∀ D m, G.degree m = D → (∀ i j, G.degree i = D → G.degree j = D → i = j) →
      ∀ i, N D i = aE ℤ G i m := by
    intro D m hm hu i
    simp only [N]
    rw [Finset.sum_eq_single m, ite_eq_left hm]
    · intro j _ hj
      exact ite_eq_right fun h => hj (hu j m h hm)
    · simp
  have h01 : ∀ i j, aE ℤ G i j = 0 ∨ aE ℤ G i j = 1 := by
    intro i j; unfold aE; split_ifs <;> simp
  have c12 : (D1 : ℤ) < D2 := by exact_mod_cast h12
  have c23 : (D2 : ℤ) < D3 := by exact_mod_cast h23
  have hN : ∀ i j, G.degree i = G.degree j →
      N D1 i = N D1 j ∧ N D2 i = N D2 j ∧ N D3 i = N D3 j := by
    intro i j hij
    have a1 := hdeg i
    have a2 := hdeg j
    have a3 := htwo i
    have a4 := htwo j
    rw [h2 i j hij] at a3
    rw [hij] at a1
    rcases hs with hs | ⟨hs1, hs3⟩
    · have b1 := hsing D2 m2 d2 hs i
      have b2 := hsing D2 m2 d2 hs j
      have key : ((D3 : ℤ) - D1) * (N D3 i - N D3 j) = -((D2 - D1) * (N D2 i - N D2 j)) := by
        linear_combination a4 - a3 + D1 * (a1 - a2)
      have hz : N D3 i - N D3 j = 0 := by
        have hb : -1 ≤ N D2 i - N D2 j ∧ N D2 i - N D2 j ≤ 1 := by
          rw [b1, b2]
          rcases h01 i m2 with h | h <;> rcases h01 j m2 with h' | h' <;> rw [h, h'] <;> norm_num
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · nlinarith
        · nlinarith
      have hz2 : N D2 i - N D2 j = 0 := by
        rw [hz, mul_zero] at key
        have : ((D2 : ℤ) - D1) * (N D2 i - N D2 j) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · omega
        · exact h
      omega
    · have rel : ∀ i j, G.degree i = G.degree j →
          ((D2 : ℤ) - D1) * (N D1 i - N D1 j) = (D3 - D2) * (N D3 i - N D3 j) := by
        intro i j hij
        have a1 := hdeg i
        have a2 := hdeg j
        have a3 := htwo i
        have a4 := htwo j
        rw [h2 i j hij] at a3
        rw [hij] at a1
        linear_combination a3 - a4 - D2 * (a1 - a2)
      by_cases hz : N D1 i - N D1 j = 0
      · have := rel i j hij
        rw [hz, mul_zero] at this
        rcases mul_eq_zero.mp this.symm with h | h
        · omega
        · omega
      exfalso
      have hij' : i ≠ j := by rintro rfl; exact hz (sub_self _)
      have hmid : G.degree i = D2 := by
        rcases hD i with h | h | h
        · exact absurd (hs1 i j h (hij ▸ h)) hij'
        · exact h
        · exact absurd (hs3 i j h (hij ▸ h)) hij'
      have n1 := hsing D1 m1 d1 hs1
      have n3 := hsing D3 m3 d3 hs3
      have hex : ((D2 : ℤ) - D1 = D3 - D2) ∧ ∃ j0, G.degree j0 = D2 ∧
          N D1 j0 = 0 ∧ N D3 j0 = 0 := by
        have hr := rel i j hij
        have q1 := h01 i m1
        have q2 := h01 j m1
        have q3 := h01 i m3
        have q4 := h01 j m3
        rw [← n1] at q1 q2
        rw [← n3] at q3 q4
        rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rcases q3 with q3 | q3 <;>
          rcases q4 with q4 | q4 <;> rw [q1, q2, q3, q4] at hr <;>
          simp only [sub_zero, sub_self, zero_sub, mul_zero, mul_one, mul_neg] at hr <;>
          first
          | (exfalso; linarith)
          | (exfalso; apply hz; rw [q1, q2, sub_self])
          | exact ⟨by linarith, i, hmid, q1, q3⟩
          | exact ⟨by linarith, j, hij ▸ hmid, q2, q4⟩
      obtain ⟨heq, j0, hj0, z1, z3⟩ := hex
      have hmidall : ∀ m, G.degree m = D2 → aE ℤ G m m1 = aE ℤ G m m3 := by
        intro m hm
        have hr := rel m j0 (hm.trans hj0.symm)
        rw [z1, z3, sub_zero, sub_zero, heq, n1, n3] at hr
        exact mul_left_cancel₀ (by omega) hr
      have hsymm : ∀ a b, aE ℤ G a b = aE ℤ G b a := fun a b => by
        unfold aE; simp only [G.adj_comm a b]
      have hself : ∀ a, aE ℤ G a a = 0 := fun a => by unfold aE; simp
      have hd1 := hdeg m1
      have hd3 := hdeg m3
      have hmm : N D2 m1 = N D2 m3 := by
        simp only [N]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with h
        · rw [hsymm m1 m, hsymm m3 m, hmidall m h]
        · rfl
      rw [n1, n3, hself, d1] at hd1
      rw [n1, n3, hself, d3, hsymm m3 m1] at hd3
      omega
  have key : ∀ k, ∀ i j, G.degree i = G.degree j → wc G k i = wc G k j := by
    intro k
    induction k with
    | zero => intro i j _; rfl
    | succ k ih =>
      intro i j hij
      obtain ⟨n1, n2, n3⟩ := hN i j hij
      rw [show wc G (k + 1) i = ∑ u, aE ℤ G i u * wc G k u from rfl,
        show wc G (k + 1) j = ∑ u, aE ℤ G j u * wc G k u from rfl, hsum _ ih i, hsum _ ih j,
        n1, n2, n3]
  exact fun i j hij k => key k i j hij
lemma affine_walks {V : Type} [Fintype V] (G : SimpleGraph V) (b c : ℝ)
    (h : ∀ i, (wc G 2 i : ℝ) = b * (G.degree i : ℝ) + c) :
    ∀ i j, G.degree i = G.degree j → ∀ k, wc G k i = wc G k j := by
  have key : ∀ k, ∃ p q : ℝ, ∀ i, (wc G k i : ℝ) = p * (G.degree i : ℝ) + q := by
    intro k
    induction k with
    | zero => exact ⟨0, 1, fun i => by simp [wc]⟩
    | succ k ih =>
      obtain ⟨p, q, hpq⟩ := ih
      refine ⟨p * b + q, p * c, fun i => ?_⟩
      have e1 : (wc G 2 i : ℝ) = ∑ j, (aE ℤ G i j : ℝ) * (G.degree j : ℝ) := by
        rw [show wc G 2 i = ∑ j, aE ℤ G i j * wc G 1 j from rfl]
        push_cast [wc_one]; rfl
      have e2 : (G.degree i : ℝ) = ∑ j, (aE ℤ G i j : ℝ) := by
        have : (wc G 1 i : ℝ) = ∑ j, (aE ℤ G i j : ℝ) := by simp [wc]
        rw [← this, wc_one]; push_cast; rfl
      have e3 : (wc G (k + 1) i : ℝ) = p * (wc G 2 i : ℝ) + q * (G.degree i : ℝ) := by
        rw [e1, e2, wc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hpq j]; ring
      rw [e3, h i]; ring
  intro i j hij k
  obtain ⟨p, q, hpq⟩ := key k
  have : (wc G k i : ℝ) = wc G k j := by rw [hpq, hpq, hij]
  exact_mod_cast this
lemma exists_rep {V : Type} [Fintype V] (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V) :
    ∃ i j, i ≠ j ∧ G.degree i = G.degree j := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective fun i => G.degree i := fun i j h => by
    by_contra h'
    exact hcon i j h' h
  have himg : Finset.univ.image (fun i => G.degree i) = Finset.range (Fintype.card V) := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.mpr (G.degree_lt_card_verts i)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_univ]
  have h0 : 0 ∈ Finset.univ.image (fun i => G.degree i) := by rw [himg, Finset.mem_range]; omega
  have h1 : Fintype.card V - 1 ∈ Finset.univ.image (fun i => G.degree i) := by
    rw [himg, Finset.mem_range]; omega
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h0
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h1
  have huv : u ≠ v := by rintro rfl; omega
  have hN : G.neighborFinset v = Finset.univ.erase v := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.ne', Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hv.ge
  have hadj : G.Adj v u := by
    rw [← SimpleGraph.mem_neighborFinset, hN]
    exact Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩
  have : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj.symm⟩
  omega
lemma cc_Xf {V : Type} [Fintype V] (G : SimpleGraph V) (i : V) :
    PowerSeries.constantCoeff (Xf G i) = (G.degree i : ℝ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Xf, PowerSeries.coeff_mk, wc_one]
  simp
lemma Xf_inj {V : Type} [Fintype V] (G : SimpleGraph V) {i j : V} (h : Xf G i = Xf G j) :
    ∀ k, wc G k i = wc G k j := by
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    have := congrArg (PowerSeries.coeff k) h
    simpa [Xf] using this
theorem rigid_three {V : Type} [Fintype V] (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (hF : FRel G B)
    (h3 : 3 ≤ (Finset.univ.image fun i => G.degree i).card) : False := by
  obtain ⟨A0, A1, A2, hA⟩ := hF
  obtain ⟨i0, j0, hij, hdij⟩ := exists_rep G hV
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq h3
  have hmem : ∀ k : Fin 3, ∃ i, G.degree i = S.orderEmbOfFin hScard k := fun k => by
    simpa using hS (S.orderEmbOfFin_mem hScard k)
  choose t ht using hmem
  have htmono : StrictMono fun k => G.degree (t k) := by
    intro a b hab
    simp only [ht]
    exact (S.orderEmbOfFin hScard).strictMono hab
  have htne : ∀ i j, i ≠ j → PowerSeries.constantCoeff (Xf G (t i)) ≠
      PowerSeries.constantCoeff (Xf G (t j)) := by
    intro i j h e
    rw [cc_Xf, cc_Xf] at e
    exact h (htmono.injective (by exact_mod_cast e))
  obtain ⟨p0, p1, p2, rfl, rfl, rfl⟩ := quad_lift (fun k => Xf G (t k)) (fun k => Yf G B (t k))
    htne A0 A1 A2 (fun k => hA (t k))
  have hA' : ∀ i, Yf G B i = p2 * Xf G i ^ 2 + p1 * Xf G i + p0 := fun i => by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℝ)
    have := hA i
    push_cast
    exact this
  have hfirst : ∀ i, ∃ g, Yf G B i - Xf G i =
      PowerSeries.X * (PowerSeries.C (wc G 2 i : ℝ) + PowerSeries.X * g) := by
    intro i
    have h1 : PowerSeries.X ^ 2 ∣ Xf G i - PowerSeries.C (G.degree i : ℝ) -
        PowerSeries.X * PowerSeries.C (wc G 2 i : ℝ) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      interval_cases m
      · simp [cc_Xf]
      · simp [Xf, -map_natCast]
    obtain ⟨g, hg⟩ := h1
    refine ⟨g + ∑ j, PowerSeries.C (B i j) * Xf G j ^ 2, ?_⟩
    unfold Yf
    linear_combination hg
  obtain ⟨⟨q0, rfl⟩, ⟨q1, hq1⟩, ⟨q2, rfl⟩⟩ := quad_dvd (fun k => Xf G (t k)) htne p0 (p1 - 1) p2
    PowerSeries.X (fun k => by
      obtain ⟨g, hg⟩ := hfirst (t k)
      refine ⟨_, Eq.trans ?_ hg⟩
      linear_combination -hA' (t k))
  have hl : ∀ i, (wc G 2 i : ℝ) = PowerSeries.constantCoeff q2 * (G.degree i : ℝ) ^ 2 +
      PowerSeries.constantCoeff q1 * (G.degree i : ℝ) + PowerSeries.constantCoeff q0 := by
    intro i
    obtain ⟨g, hg⟩ := hfirst i
    have h1 : PowerSeries.C (wc G 2 i : ℝ) + PowerSeries.X * g =
        q2 * Xf G i ^ 2 + q1 * Xf G i + q0 := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℝ))
      linear_combination hA' i - hg + Xf G i * hq1
    have h2 := congrArg PowerSeries.constantCoeff h1
    simpa [cc_Xf] using h2
  have ha : PowerSeries.constantCoeff q2 ≠ 0 := by
    intro h0
    refine hij (hW _ _ (affine_walks G (PowerSeries.constantCoeff q1)
      (PowerSeries.constantCoeff q0) (fun i => ?_) i0 j0 hdij))
    rw [hl i, h0]; ring
  obtain ⟨s, hs⟩ : ∃ s, q2 * s = 1 :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)).exists_right_inv
  have hψ0 : PowerSeries.constantCoeff (PowerSeries.X * s : PowerSeries ℝ) = 0 := by simp
  obtain ⟨U0, U1, U2, hU⟩ := frel_subst G hV hW B hw _ _ _ hA (PowerSeries.X * s) hψ0 (by
    rw [← PowerSeries.coe_mul, ← PowerSeries.coe_pow]
    congr 1
    linear_combination PowerSeries.X ^ 2 * hs)
  obtain ⟨U0, U1, U2, rfl, rfl, rfl⟩ := quad_lift (fun k => Xf G (t k)) (fun k => _)
    htne U0 U1 U2 (fun k => hU (t k))
  have hsub : PowerSeries.HasSubst (PowerSeries.X * s : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hψ0
  let σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ := PowerSeries.substAlgHom hsub
  have hσX : σ PowerSeries.X = PowerSeries.X * s := PowerSeries.substAlgHom_X hsub
  have hU' : ∀ i, σ (Xf G i) = U2 * Xf G i ^ 2 + U1 * Xf G i + U0 := fun i => by
    have h1 : σ (Xf G i) = (Xf G i).subst (PowerSeries.X * s : PowerSeries ℝ) :=
      congrFun (PowerSeries.coe_substAlgHom hsub) _
    rw [h1]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℝ)
    have := hU i
    push_cast
    exact this
  have hne : Xf G i0 ≠ Xf G j0 := fun h => hij (hW _ _ (Xf_inj G h))
  have hcc : PowerSeries.constantCoeff (Xf G i0) = PowerSeries.constantCoeff (Xf G j0) := by
    rw [cc_Xf, cc_Xf, hdij]
  rcases scale_sq σ s hσX (fun k => Xf G (t k)) htne U0 U1 U2 (fun k => hU' (t k)) _ _ hne hcc
    (hU' i0) (hU' j0) with h1 | h1
  · have hs1 := case_pos σ s hσX h1 (fun k => Xf G (t k)) htne U0 U1 U2 (fun k => hU' (t k)) _ _
      hne hcc (hU' i0) (hU' j0)
    refine frel_ne_eps G hV hW B hw _ _ _ hA ?_
    rw [hs1, mul_one] at hs
    rw [hs, mul_one]
  · obtain ⟨R0, R1, R2, R3, k, hR3, hroot, hder⟩ := case_neg σ s hσX h1 (Xf G) t htne U0 U1 U2 hU'
      _ _ _ ha (fun i => by rw [cc_Xf]; simpa [Xf] using hl i)
    simp only [cc_Xf] at hroot hder
    have hder' : ∀ i j, i ≠ j → G.degree i = G.degree j → ∃ r : ℕ, 1 ≤ r ∧
        3 * R3 * (G.degree i : ℝ) ^ 2 + 2 * R2 * (G.degree i : ℝ) + R1 = r * k :=
      fun i j h e => hder i j (fun h' => h (hW _ _ (Xf_inj G h'))) (by rw [e])
    have l12 : G.degree (t 0) < G.degree (t 1) := htmono (by decide)
    have l23 : G.degree (t 1) < G.degree (t 2) := htmono (by decide)
    have r1 := hroot (t 0)
    have r2 := hroot (t 1)
    have r3 := hroot (t 2)
    have c12 : (G.degree (t 0) : ℝ) < G.degree (t 1) := by exact_mod_cast l12
    have c23 : (G.degree (t 1) : ℝ) < G.degree (t 2) := by exact_mod_cast l23
    obtain ⟨f2, f1, f0⟩ : R2 = -R3 * ((G.degree (t 0) : ℝ) + G.degree (t 1) + G.degree (t 2)) ∧
        R1 = R3 * ((G.degree (t 0) : ℝ) * G.degree (t 1) + (G.degree (t 0) : ℝ) * G.degree (t 2) +
          (G.degree (t 1) : ℝ) * G.degree (t 2)) ∧
        R0 = -R3 * ((G.degree (t 0) : ℝ) * G.degree (t 1) * G.degree (t 2)) := by
      generalize (G.degree (t 0) : ℝ) = x at *
      generalize (G.degree (t 1) : ℝ) = y at *
      generalize (G.degree (t 2) : ℝ) = z at *
      have e1 : R3 * (x ^ 2 + x * y + y ^ 2) + R2 * (x + y) + R1 = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr c12.ne)
        linear_combination r1 - r2
      have e2 : R3 * (y ^ 2 + y * z + z ^ 2) + R2 * (y + z) + R1 = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr c23.ne)
        linear_combination r2 - r3
      have e3 : R3 * (x + y + z) + R2 = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr (c12.trans c23).ne)
        linear_combination e1 - e2
      have g2 : R2 = -R3 * (x + y + z) := by linear_combination e3
      have g1 : R1 = R3 * (x * y + x * z + y * z) := by
        rw [g2] at e1; linear_combination e1
      refine ⟨g2, g1, ?_⟩
      rw [g2, g1] at r1; linear_combination r1
    have hD : ∀ i, G.degree i = G.degree (t 0) ∨ G.degree i = G.degree (t 1) ∨
        G.degree i = G.degree (t 2) := by
      intro i
      have h := hroot i
      have h' : R3 * (((G.degree i : ℝ) - G.degree (t 0)) * (((G.degree i : ℝ) - G.degree (t 1)) *
          ((G.degree i : ℝ) - G.degree (t 2)))) = 0 := by
        rw [f2, f1, f0] at h; linear_combination h
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h hR3
      rcases mul_eq_zero.mp h with h | h
      · left; exact_mod_cast sub_eq_zero.mp h
      rcases mul_eq_zero.mp h with h | h
      · right; left; exact_mod_cast sub_eq_zero.mp h
      · right; right; exact_mod_cast sub_eq_zero.mp h
    have hopp : ∀ i j i' j', i ≠ j → G.degree i = G.degree j → i' ≠ j' →
        G.degree i' = G.degree j' → G.degree i = G.degree (t 1) →
        (G.degree i' = G.degree (t 0) ∨ G.degree i' = G.degree (t 2)) → False := by
      intro i j i' j' h e h' e' hi hi'
      obtain ⟨r, hr, hr'⟩ := hder' i j h e
      obtain ⟨q, hq, hq'⟩ := hder' i' j' h' e'
      have hpos : 0 ≤ ((r : ℝ) * k) * (q * k) := by
        have : 0 ≤ (r : ℝ) * q * k ^ 2 := by positivity
        linarith
      have hR : 0 < R3 ^ 2 := by positivity
      have p1 := sub_pos.mpr c12
      have p2 := sub_pos.mpr c23
      have p3 := sub_pos.mpr (c12.trans c23)
      rw [← hr', ← hq', hi, f2, f1] at hpos
      rcases hi' with hi' | hi'
      · rw [hi'] at hpos
        have := mul_pos hR (mul_pos (mul_pos p1 p2) (mul_pos p1 p3))
        linarith
      · rw [hi'] at hpos
        have := mul_pos hR (mul_pos (mul_pos p1 p2) (mul_pos p2 p3))
        linarith
    refine hij (hW _ _ (deg_comb G (fun i j e => ?_) _ _ _ l12 l23 hD ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
      ?_ i0 j0 hdij))
    · have := hl i
      rw [e, ← hl j] at this
      exact_mod_cast this
    · by_contra hcon
      push Not at hcon
      obtain ⟨⟨i, j, hi, hj, hne'⟩, hout⟩ := hcon
      by_cases hA1 : ∀ i j, G.degree i = G.degree (t 0) → G.degree j = G.degree (t 0) → i = j
      · obtain ⟨i', j', hi', hj', h'⟩ := hout hA1
        exact hopp i j i' j' hne' (hi.trans hj.symm) h' (hi'.trans hj'.symm) hi (Or.inr hi')
      · push Not at hA1
        obtain ⟨i', j', hi', hj', h'⟩ := hA1
        exact hopp i j i' j' hne' (hi.trans hj.symm) h' (hi'.trans hj'.symm) hi (Or.inl hi')
end P81
open P81
namespace P83
open Classical Polynomial
lemma two_small {V : Type} {P Q : Finset V}
    (h : ∀ a ∈ P, ∀ a' ∈ P, ∀ b ∈ Q, ∀ b' ∈ Q, a ≠ a' → b ≠ b' → False) :
    Finset.card P ≤ 1 ∨ Finset.card Q ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.mp hcon.1
  obtain ⟨b, hb, b', hb', hne'⟩ := Finset.one_lt_card.mp hcon.2
  exact h a ha a' ha' b hb b' hb' hne hne'
namespace P84
variable {V : Type} [Fintype V]
theorem two_vary (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b)
    (h2 : (Finset.univ.image fun i => G.degree i).card = 2) :
    ∃ i j k, G.degree i = G.degree j ∧ wc G 2 i ≠ wc G 2 j ∧ G.degree k ≠ G.degree i ∧
      ∀ l, G.degree l = G.degree i ∨ G.degree l = G.degree k := by
  obtain ⟨u, w, huw, him⟩ := Finset.card_eq_two.mp h2
  have hd : ∀ l, G.degree l = u ∨ G.degree l = w := fun l => by
    have := Finset.mem_image_of_mem (fun i => G.degree i) (Finset.mem_univ l)
    rw [him] at this
    simpa using this
  have hex : ∀ d ∈ ({u, w} : Finset ℕ), ∃ a, G.degree a = d := fun d hdm => by
    rw [← him] at hdm
    simpa using hdm
  obtain ⟨p, hp⟩ := hex u (by simp)
  obtain ⟨q, hq⟩ := hex w (by simp)
  have key : ∃ i j, G.degree i = G.degree j ∧ wc G 2 i ≠ wc G 2 j := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k i j, G.degree i = G.degree j → wc G k i = wc G k j := by
      intro k
      induction k with
      | zero => intro i j _; rfl
      | succ k ih =>
        intro i j hij
        have hz : ((w : ℤ) - u) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast huw.symm)
        have hf : ∀ l, ((w : ℤ) - u) * wc G k l =
            (w * wc G k p - u * wc G k q) * 1 + (wc G k q - wc G k p) * wc G 1 l := by
          intro l
          rw [wc_one]
          rcases hd l with h | h
          · rw [ih l p (by rw [h, hp]), h]; ring
          · rw [ih l q (by rw [h, hq]), h]; ring
        have hs : ∀ l, ((w : ℤ) - u) * wc G (k + 1) l =
            (w * wc G k p - u * wc G k q) * wc G 1 l + (wc G k q - wc G k p) * wc G 2 l := by
          intro l
          change ((w : ℤ) - u) * (∑ j, aE ℤ G l j * wc G k j) =
            (w * wc G k p - u * wc G k q) * (∑ j, aE ℤ G l j * 1) +
              (wc G k q - wc G k p) * (∑ j, aE ℤ G l j * wc G 1 j)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination aE ℤ G l j * hf j
        refine mul_left_cancel₀ hz ?_
        rw [hs i, hs j, hcon i j hij, wc_one, wc_one, hij]
    obtain ⟨a, -, b, -, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset V)) (t := Finset.univ.image fun i => G.degree i)
      (f := fun i => G.degree i) (by rw [h2, Finset.card_univ]; omega)
      (fun x hx => Finset.mem_image_of_mem _ hx)
    exact hab (hW a b fun k => hall k a b he)
  obtain ⟨i, j, hij, hl⟩ := key
  rcases hd i with h | h
  · exact ⟨i, j, q, hij, hl, by rw [hq, h]; exact huw.symm, fun l => by rw [h, hq]; exact hd l⟩
  · exact ⟨i, j, p, hij, hl, by rw [hp, h]; exact huw, fun l => by rw [h, hp]; exact (hd l).symm⟩
lemma Xf_coeff (G : SimpleGraph V) (i : V) (m : ℕ) :
    PowerSeries.coeff m (Xf G i) = (wc G (m + 1) i : ℝ) := by simp [Xf]
lemma Xf_const (G : SimpleGraph V) (i : V) :
    PowerSeries.constantCoeff (Xf G i) = (G.degree i : ℝ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Xf_coeff, wc_one]; simp
lemma Xf_dvd_iff (G : SimpleGraph V) (i j : V) (N : ℕ) :
    (PowerSeries.X : PowerSeries ℝ) ^ N ∣ Xf G i - Xf G j ↔
      ∀ m < N, wc G (m + 1) i = wc G (m + 1) j := by
  rw [PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [map_sub, Xf_coeff, Xf_coeff, sub_eq_zero]
  exact_mod_cast Iff.rfl
lemma Xf_inj_L31h (G : SimpleGraph V) (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) {i j : V}
    (h : Xf G i = Xf G j) : i = j := by
  refine hW i j fun k => ?_
  cases k with
  | zero => rfl
  | succ k =>
    have := congrArg (PowerSeries.coeff k) h
    rw [Xf_coeff, Xf_coeff] at this
    exact_mod_cast this
lemma Yf_const (G : SimpleGraph V) (B : V → V → ℝ) (i : V) :
    PowerSeries.constantCoeff (Yf G B i) = (G.degree i : ℝ) := by
  have h2 : PowerSeries.constantCoeff (2 : PowerSeries ℝ) = 2 := map_ofNat _ 2
  simp only [Yf, map_add, map_sub, map_mul, map_pow, Xf_const, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, h2]
  ring
lemma Yf_one (G : SimpleGraph V) (B : V → V → ℝ) (i : V) :
    PowerSeries.coeff 1 (Yf G B i) = 2 * (wc G 2 i : ℝ) := by
  have h1 : (2 : PowerSeries ℝ) * Xf G i = Xf G i + Xf G i := by ring
  have h2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * ∑ j, PowerSeries.C (B i j) * Xf G j ^ 2) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (Dvd.intro _ rfl) 1 (by norm_num)
  simp only [Yf, h1, map_add, map_sub, h2, Xf_coeff, PowerSeries.coeff_C]
  norm_num
  ring
lemma coeff_one_X_mul (p : PowerSeries ℝ) :
    PowerSeries.coeff 1 (PowerSeries.X * p) = PowerSeries.constantCoeff p := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.coeff_succ_X_mul 0 p
lemma slope_unit {s : LaurentSeries ℝ} {p q : PowerSeries ℝ}
    (hp : PowerSeries.constantCoeff p ≠ 0) (h : s * (p : LaurentSeries ℝ) = (q : LaurentSeries ℝ)) :
    s = ((q * p⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) := by
  have h1 : ((p * p⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) = 1 := by
    rw [PowerSeries.mul_inv_cancel _ hp]; exact PowerSeries.coe_one
  rw [PowerSeries.coe_mul] at h1 ⊢
  rw [← h, mul_assoc, h1, mul_one]
theorem two_lead (G : SimpleGraph V) (B : V → V → ℝ) (A0 A1 A2 : LaurentSeries ℝ)
    (h : ∀ i, ((Yf G B i : PowerSeries ℝ) : LaurentSeries ℝ) =
      A2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        A1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + A0)
    (i j k : V) (hij : G.degree i = G.degree j) (hl : wc G 2 i ≠ wc G 2 j)
    (hk : G.degree k ≠ G.degree i) :
    ∃ a : PowerSeries ℝ, PowerSeries.constantCoeff a ≠ 0 ∧ A2 = (a : LaurentSeries ℝ) := by
  set XL : V → LaurentSeries ℝ := fun i => ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) with hXL
  have hX1 : (PowerSeries.X : PowerSeries ℝ) ∣ Xf G i - Xf G j := by
    rw [PowerSeries.X_dvd_iff, map_sub, Xf_const, Xf_const, hij, sub_self]
  have hY1 : (PowerSeries.X : PowerSeries ℝ) ∣ Yf G B i - Yf G B j := by
    rw [PowerSeries.X_dvd_iff, map_sub, Yf_const, Yf_const, hij, sub_self]
  obtain ⟨p, hp⟩ := hX1
  obtain ⟨q, hq⟩ := hY1
  have hp0 : PowerSeries.constantCoeff p = (wc G 2 i : ℝ) - wc G 2 j := by
    have := congrArg (PowerSeries.coeff 1) hp
    rw [map_sub, Xf_coeff, Xf_coeff, coeff_one_X_mul] at this
    exact this.symm
  have hq0 : PowerSeries.constantCoeff q = 2 * ((wc G 2 i : ℝ) - wc G 2 j) := by
    have := congrArg (PowerSeries.coeff 1) hq
    rw [map_sub, Yf_one, Yf_one, coeff_one_X_mul] at this
    linarith
  have hpn : PowerSeries.constantCoeff p ≠ 0 := by
    rw [hp0]; exact sub_ne_zero.mpr (by exact_mod_cast hl)
  have hdn : (G.degree i : ℝ) - G.degree k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.symm)
  have hrn : PowerSeries.constantCoeff (Xf G i - Xf G k) ≠ 0 := by
    rwa [map_sub, Xf_const, Xf_const]
  have hXn : ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 := by
    intro h0
    exact PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  have e1 : (A2 * (XL i + XL j) + A1) * (p : LaurentSeries ℝ) = (q : LaurentSeries ℝ) := by
    refine mul_left_cancel₀ hXn ?_
    have a1 := congrArg (fun f : PowerSeries ℝ => (f : LaurentSeries ℝ)) hp
    have a2 := congrArg (fun f : PowerSeries ℝ => (f : LaurentSeries ℝ)) hq
    simp only [PowerSeries.coe_sub, PowerSeries.coe_mul] at a1 a2
    linear_combination (-(A2 * (XL i + XL j) + A1)) * a1 + a2 - h i + h j
  have e2 : (A2 * (XL i + XL k) + A1) * ((Xf G i - Xf G k : PowerSeries ℝ) : LaurentSeries ℝ) =
      ((Yf G B i - Yf G B k : PowerSeries ℝ) : LaurentSeries ℝ) := by
    rw [PowerSeries.coe_sub, PowerSeries.coe_sub]
    linear_combination -h i + h k
  have f1 := slope_unit hpn e1
  have f2 := slope_unit hrn e2
  have hrn' : PowerSeries.constantCoeff (Xf G j - Xf G k) ≠ 0 := by
    rwa [map_sub, Xf_const, Xf_const, ← hij]
  refine ⟨(q * p⁻¹ - (Yf G B i - Yf G B k) * (Xf G i - Xf G k)⁻¹) * (Xf G j - Xf G k)⁻¹, ?_,
    slope_unit hrn' ?_⟩
  · have hln : (wc G 2 i : ℝ) - wc G 2 j ≠ 0 := by rwa [hp0] at hpn
    have hc : PowerSeries.constantCoeff
        (q * p⁻¹ - (Yf G B i - Yf G B k) * (Xf G i - Xf G k)⁻¹) = 1 := by
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_inv, hp0, hq0, Yf_const, Xf_const]
      field_simp
      norm_num
    rw [map_mul, hc, one_mul, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero hrn'
  · rw [PowerSeries.coe_sub (q * p⁻¹), ← f1, ← f2, PowerSeries.coe_sub]
    ring
lemma subst_slope {φ D : PowerSeries ℝ} (hD : D ≠ 0) {N : ℕ}
    (hN : (PowerSeries.X : PowerSeries ℝ) ^ N ∣ D) :
    ∃ h : PowerSeries ℝ, D.subst (PowerSeries.X ^ 2 * φ : PowerSeries ℝ) =
      PowerSeries.X ^ N * h * D := by
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ 2 * φ : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  obtain ⟨r, g, hg, hDg⟩ : ∃ r : ℕ, ∃ g : PowerSeries ℝ, PowerSeries.constantCoeff g ≠ 0 ∧
      D = PowerSeries.X ^ r * g :=
    ⟨D.order.toNat, D.divXPowOrder,
      fun h0 => hD (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp h0),
      PowerSeries.X_pow_order_mul_divXPowOrder.symm⟩
  have hr : N ≤ r := by
    by_contra hlt
    have := PowerSeries.X_pow_dvd_iff.mp hN r (by omega)
    rw [hDg, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    exact hg this
  refine ⟨PowerSeries.X ^ (r - N) * φ ^ r * g.subst (PowerSeries.X ^ 2 * φ : PowerSeries ℝ) * g⁻¹, ?_⟩
  have hgi := PowerSeries.mul_inv_cancel g hg
  have hX : (PowerSeries.X : PowerSeries ℝ) ^ N * PowerSeries.X ^ (r - N) = PowerSeries.X ^ r := by
    rw [← pow_add]; congr 1; omega
  conv_lhs => rw [hDg, PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs]
  conv_rhs => rw [hDg]
  linear_combination (-(PowerSeries.X ^ r * φ ^ r * g.subst (PowerSeries.X ^ 2 * φ : PowerSeries ℝ) *
    g * g⁻¹)) * hX - (PowerSeries.X ^ r * PowerSeries.X ^ r * φ ^ r *
      g.subst (PowerSeries.X ^ 2 * φ : PowerSeries ℝ)) * hgi
theorem two_collide (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (hF : FRel G B)
    (i j k : V) (hij : G.degree i = G.degree j) (hl : wc G 2 i ≠ wc G 2 j)
    (hk : G.degree k ≠ G.degree i) (N : ℕ) (_hN : 1 ≤ N) (a a' b b' : V) (ha : a ≠ a')
    (hb : b ≠ b') (haa : ∀ m < N, wc G (m + 1) a = wc G (m + 1) a')
    (hbb : ∀ m < N, wc G (m + 1) b = wc G (m + 1) b') :
    ∀ m < N, wc G (m + 1) a = wc G (m + 1) b := by
  obtain ⟨A0, A1, A2, h⟩ := hF
  obtain ⟨α, hα, hA2⟩ := two_lead G B A0 A1 A2 h i j k hij hl hk
  have hψ : ((PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) * A2 =
      ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 := by
    rw [hA2, ← PowerSeries.coe_mul, mul_assoc, PowerSeries.inv_mul_cancel _ hα, mul_one]
    exact map_pow (HahnSeries.ofPowerSeries ℤ ℝ) _ _
  obtain ⟨U0, U1, U2, hU⟩ := frel_subst G hV hW B hw A0 A1 A2 h (PowerSeries.X ^ 2 * α⁻¹)
    (by simp) hψ
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  set XL : V → LaurentSeries ℝ := fun i => ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) with hXL
  have hsl : ∀ x y : V, (U2 * (XL x + XL y) + U1) *
      ((Xf G x - Xf G y : PowerSeries ℝ) : LaurentSeries ℝ) =
      (((Xf G x - Xf G y).subst (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) : PowerSeries ℝ) :
        LaurentSeries ℝ) := by
    intro x y
    rw [PowerSeries.subst_sub hs, PowerSeries.coe_sub, PowerSeries.coe_sub, hU x, hU y]
    ring
  have hsame : ∀ x y : V, x ≠ y → ∀ M : ℕ, (∀ m < M, wc G (m + 1) x = wc G (m + 1) y) →
      ∃ g : PowerSeries ℝ, U2 * (XL x + XL y) + U1 =
        ((PowerSeries.X ^ M * g : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro x y hxy M hM
    have hD : Xf G x - Xf G y ≠ 0 := fun h0 => hxy (Xf_inj_L31h G hW (sub_eq_zero.mp h0))
    obtain ⟨g, hg⟩ := subst_slope (φ := α⁻¹) hD ((Xf_dvd_iff G x y M).mpr hM)
    refine ⟨g, ?_⟩
    have hDL : ((Xf G x - Xf G y : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 := fun h0 =>
      hD (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
    refine mul_right_cancel₀ hDL ?_
    rw [hsl x y, hg, PowerSeries.coe_mul]
  have hne : i ≠ j := fun e => hl (by rw [e])
  have hdn : (G.degree i : ℝ) - G.degree k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.symm)
  have hrn : PowerSeries.constantCoeff (Xf G i - Xf G k) ≠ 0 := by
    rwa [map_sub, Xf_const, Xf_const]
  have hrn' : PowerSeries.constantCoeff (Xf G j - Xf G k) ≠ 0 := by
    rwa [map_sub, Xf_const, Xf_const, ← hij]
  obtain ⟨q, hq0, hq⟩ : ∃ q : PowerSeries ℝ, PowerSeries.constantCoeff q ≠ 0 ∧
      U2 = (q : LaurentSeries ℝ) := by
    obtain ⟨g, hg⟩ := hsame i j hne 1 (fun m hm => by
      obtain rfl : m = 0 := by omega
      rw [wc_one, wc_one, hij])
    have f2 := slope_unit hrn (hsl i k)
    refine ⟨_, ?_, slope_unit (q := PowerSeries.X ^ 1 * g -
      (Xf G i - Xf G k).subst (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) * (Xf G i - Xf G k)⁻¹)
      hrn' ?_⟩
    · have hc : PowerSeries.constantCoeff ((Xf G i - Xf G k).subst
          (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) : PowerSeries ℝ) =
          PowerSeries.constantCoeff (Xf G i - Xf G k) :=
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by
          change PowerSeries.constantCoeff (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) = 0
          simp) _
      rw [map_mul, map_sub, map_mul, map_mul, hc, PowerSeries.constantCoeff_inv,
        PowerSeries.constantCoeff_inv, mul_inv_cancel₀ hrn]
      simpa using hrn'
    · rw [PowerSeries.coe_sub (PowerSeries.X ^ 1 * g), ← hg, ← f2, PowerSeries.coe_sub]
      ring
  obtain ⟨g, hg⟩ := hsame a a' ha N haa
  obtain ⟨g', hg'⟩ := hsame b b' hb N hbb
  have hqe : q * (Xf G a + Xf G a' - Xf G b - Xf G b') = PowerSeries.X ^ N * (g - g') := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℝ)
    rw [mul_sub (PowerSeries.X ^ N : PowerSeries ℝ)]
    rw [PowerSeries.coe_mul, PowerSeries.coe_sub (PowerSeries.X ^ N * g), ← hg, ← hg', hq]
    simp only [PowerSeries.coe_sub, PowerSeries.coe_add]
    ring
  have hdv : (PowerSeries.X : PowerSeries ℝ) ^ N ∣ Xf G a + Xf G a' - Xf G b - Xf G b' := by
    refine ⟨q⁻¹ * (g - g'), ?_⟩
    linear_combination q⁻¹ * hqe - (Xf G a + Xf G a' - Xf G b - Xf G b') *
      PowerSeries.inv_mul_cancel q hq0
  intro m hm
  have h1 := PowerSeries.X_pow_dvd_iff.mp hdv m hm
  simp only [map_sub, map_add, Xf_coeff, ← haa m hm, ← hbb m hm] at h1
  have h2 : (wc G (m + 1) a : ℝ) = wc G (m + 1) b := by linarith
  exact_mod_cast h2
lemma aE_sum (G : SimpleGraph V) (i p q : V) (L x y : ℤ) :
    ∑ j, aE ℤ G i j * (L + x * (if j = p then 1 else 0) + y * (if j = q then 1 else 0)) =
      G.degree i * L + x * aE ℤ G i p + y * aE ℤ G i q := by
  have h1 : ∑ j, aE ℤ G i j = (G.degree i : ℤ) := by
    rw [← wc_one]; simp [wc]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
  simp [mul_comm]
theorem two_graph (G : SimpleGraph V) (v : V) (u : ℕ) (hu : ∀ i, i ≠ v → G.degree i = u)
    (hv : G.degree v ≠ u) (i j : V) (hi : i ≠ v) (hj : j ≠ v) (hl : wc G 2 i ≠ wc G 2 j)
    (hC : ∀ N, 1 ≤ N → ∀ a a' b b' : V, a ≠ a' → b ≠ b' →
      (∀ m < N, wc G (m + 1) a = wc G (m + 1) a') →
      (∀ m < N, wc G (m + 1) b = wc G (m + 1) b') →
      ∀ m < N, wc G (m + 1) a = wc G (m + 1) b) : False := by
  have hz : (G.degree v : ℤ) - u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv)
  have hd : ∀ l, wc G 1 l = u + ((G.degree v : ℤ) - u) * (if l = v then 1 else 0) +
      0 * (if l = v then 1 else 0) := by
    intro l
    rw [wc_one]
    by_cases h : l = v
    · rw [h]; simp
    · rw [hu l h, ite_eq_right h]; simp
  have hl2 : ∀ l, wc G 2 l = G.degree l * u + ((G.degree v : ℤ) - u) * aE ℤ G l v := by
    intro l
    change ∑ j, aE ℤ G l j * wc G 1 j = _
    simp only [hd]
    rw [aE_sum]; ring
  have hA : ∀ l m, G.Adj l m → aE ℤ G l m = 1 := fun l m h => ite_eq_left h
  have hA' : ∀ l m, ¬ G.Adj l m → aE ℤ G l m = 0 := fun l m h => ite_eq_right h
  obtain ⟨y, z, hyv, hzv, hy, hzn⟩ : ∃ y z, y ≠ v ∧ z ≠ v ∧ G.Adj y v ∧ ¬ G.Adj z v := by
    by_cases h1 : G.Adj i v <;> by_cases h2 : G.Adj j v
    · exact absurd (by rw [hl2, hl2, hu i hi, hu j hj, hA _ _ h1, hA _ _ h2]) hl
    · exact ⟨i, j, hi, hj, h1, h2⟩
    · exact ⟨j, i, hj, hi, h2, h1⟩
    · exact absurd (by rw [hl2, hl2, hu i hi, hu j hj, hA' _ _ h1, hA' _ _ h2]) hl
  have hcard : ∀ p q : V, p ≠ q → Finset.card (((Finset.univ.erase p).erase q).filter
      fun l => G.Adj l q) + (if G.Adj q p then 1 else 0) = G.degree q := by
    intro p q hpq
    have e : ((Finset.univ.erase p).erase q).filter (fun l => G.Adj l q) =
        (G.neighborFinset q).erase p := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset, G.adj_comm q l]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2.ne, h1⟩, h2⟩
    rw [e]
    split_ifs with h
    · rw [Finset.card_erase_add_one ((G.mem_neighborFinset q p).mpr h)]; rfl
    · rw [Finset.erase_eq_of_notMem (fun h' => h ((G.mem_neighborFinset q p).mp h'))]; rfl
  have hwv : Finset.card ((Finset.univ.erase v).filter fun l => G.Adj l v) = G.degree v := by
    change _ = Finset.card (G.neighborFinset v)
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset, G.adj_comm v l]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have hsum1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v)
    (fun l => G.Adj l v)
  rw [hwv, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hsum1
  have hu1 : 1 ≤ u := by
    rw [← hu y hyv]
    exact (G.degree_pos_iff_exists_adj y).mpr ⟨v, hy⟩
  have hu2 : u + 2 ≤ Fintype.card V := by
    have h1 := hcard v z hzv.symm
    rw [ite_eq_right hzn, hu z hzv] at h1
    have h2 := Finset.card_le_card (Finset.filter_subset (fun l => G.Adj l z)
      ((Finset.univ.erase v).erase z))
    rw [Finset.card_erase_of_mem (by simp [hzv]), Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at h2
    have h3 : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨z, v, hzv⟩
    omega
  have hpar : Even ((Fintype.card V - 1) * u + G.degree v) := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
      Finset.sum_congr rfl fun l hl => hu l (Finset.ne_of_mem_erase hl), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, smul_eq_mul] at h1
    rw [h1]; exact even_two_mul _
  have hL2 := two_small (P := (Finset.univ.erase v).filter fun l => G.Adj l v)
    (Q := (Finset.univ.erase v).filter fun l => ¬ G.Adj l v) (by
      intro a ha a' ha' b hb b' hb' hne hne'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha ha' hb hb'
      have hlev : ∀ p q, p ≠ v → q ≠ v → (G.Adj p v ↔ G.Adj q v) →
          ∀ m < 2, wc G (m + 1) p = wc G (m + 1) q := by
        intro p q hp hq hpq m hm
        interval_cases m
        · rw [wc_one, wc_one, hu p hp, hu q hq]
        · rw [hl2, hl2, hu p hp, hu q hq]; simp only [aE, hpq]
      have := hC 2 (by norm_num) a a' b b' hne hne' (hlev a a' ha.1 ha'.1 (by tauto))
        (hlev b b' hb.1 hb'.1 (by tauto)) 1 (by norm_num)
      rw [hl2, hl2, hu a ha.1, hu b hb.1, hA _ _ ha.2, hA' _ _ hb.2] at this
      apply hz; linarith)
  obtain ⟨x, hxv, hx⟩ : ∃ x, x ≠ v ∧ ∀ l, l ≠ v → l ≠ x → (G.Adj l v ↔ ¬ G.Adj x v) := by
    rcases hL2 with h | h
    · refine ⟨y, hyv, fun l hlv hly => ?_⟩
      have := Finset.card_le_one.mp h
      simp only [hy, not_true_eq_false, iff_false]
      exact fun hla => hly (this l (by simp [hlv, hla]) y (by simp [hyv, hy]))
    · refine ⟨z, hzv, fun l hlv hlz => ?_⟩
      have := Finset.card_le_one.mp h
      simp only [hzn, not_false_eq_true, iff_true]
      by_contra hla
      exact hlz (this l (by simp [hlv, hla]) z (by simp [hzv, hzn]))
  obtain ⟨L, x', v', hx', hf⟩ : ∃ L x' v' : ℤ, x' ≠ 0 ∧ ∀ l, wc G 2 l =
      L + x' * (if l = x then 1 else 0) + v' * (if l = v then 1 else 0) := by
    by_cases hxa : G.Adj x v
    · refine ⟨u * u, (G.degree v : ℤ) - u, wc G 2 v - u * u, hz, fun l => ?_⟩
      by_cases h1 : l = v
      · rw [ite_eq_right (fun h => hxv (h.symm.trans h1)), h1]; simp
      · by_cases h2 : l = x
        · rw [ite_eq_right h1, ite_eq_left h2, hl2, hu l h1, h2, hA _ _ hxa]; ring
        · rw [ite_eq_right h1, ite_eq_right h2, hl2, hu l h1, hA' _ _ (fun h => (hx l h1 h2).mp h hxa)]; ring
    · refine ⟨u * u + ((G.degree v : ℤ) - u), -((G.degree v : ℤ) - u),
        wc G 2 v - (u * u + ((G.degree v : ℤ) - u)), neg_ne_zero.mpr hz, fun l => ?_⟩
      by_cases h1 : l = v
      · rw [ite_eq_right (fun h => hxv (h.symm.trans h1)), h1]; simp
      · by_cases h2 : l = x
        · rw [ite_eq_right h1, ite_eq_left h2, hl2, hu l h1, h2, hA' _ _ hxa]; ring
        · rw [ite_eq_right h1, ite_eq_right h2, hl2, hu l h1, hA _ _ ((hx l h1 h2).mpr hxa)]; ring
  have hl3 : ∀ l, wc G 3 l = G.degree l * L + x' * aE ℤ G l x + v' * aE ℤ G l v := by
    intro l
    change ∑ j, aE ℤ G l j * wc G 2 j = _
    simp only [hf]
    rw [aE_sum]
  have hL3 := two_small (P := ((Finset.univ.erase v).erase x).filter fun l => G.Adj l x)
    (Q := ((Finset.univ.erase v).erase x).filter fun l => ¬ G.Adj l x) (by
      intro a ha a' ha' b hb b' hb' hne hne'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha ha' hb hb'
      have hv2 : ∀ p q, p ≠ v ∧ p ≠ x → q ≠ v ∧ q ≠ x → aE ℤ G p v = aE ℤ G q v := by
        intro p q hp hq
        simp only [aE, hx p hp.1 hp.2, hx q hq.1 hq.2]
      have hlev : ∀ p q, p ≠ v ∧ p ≠ x → q ≠ v ∧ q ≠ x → (G.Adj p x ↔ G.Adj q x) →
          ∀ m < 3, wc G (m + 1) p = wc G (m + 1) q := by
        intro p q hp hq hpq m hm
        interval_cases m
        · rw [wc_one, wc_one, hu p hp.1, hu q hq.1]
        · rw [hl2, hl2, hu p hp.1, hu q hq.1, hv2 p q hp hq]
        · rw [hl3, hl3, hu p hp.1, hu q hq.1, hv2 p q hp hq]; simp only [aE, hpq]
      have := hC 3 (by norm_num) a a' b b' hne hne'
        (hlev a a' ha.1.symm ha'.1.symm (by tauto))
        (hlev b b' hb.1.symm hb'.1.symm (by tauto)) 2 (by norm_num)
      rw [hl3, hl3, hu a ha.1.2, hu b hb.1.2, hv2 a b ha.1.symm hb.1.symm, hA _ _ ha.2,
        hA' _ _ hb.2] at this
      apply hx'; linarith)
  have hsum2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ.erase v).erase x)
    (fun l => G.Adj l x)
  rw [Finset.card_erase_of_mem (by simp [hxv]), Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hsum2
  have hP := hcard v x hxv.symm
  rw [hu x hxv] at hP
  have hdeg : if G.Adj x v then G.degree v = 1 else G.degree v + 2 = Fintype.card V := by
    split_ifs with hxa
    · rw [← hwv, Finset.card_eq_one]
      refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hxv, hxa], fun l hlm => ?_⟩⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hlm
      by_contra hlx
      exact (hx l hlm.1 hlx).mp hlm.2 hxa
    · have h1 : Finset.card ((Finset.univ.erase v).filter fun l => ¬ G.Adj l v) = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hxv, hxa], fun l hlm => ?_⟩⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hlm
        by_contra hlx
        exact hlm.2 ((hx l hlm.1 hlx).mpr hxa)
      omega
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, Nat.even_add, Nat.even_mul] at hpar
  rw [hn] at hsum2 hu2 hdeg
  simp only [Nat.even_iff] at hpar
  split_ifs at hdeg hP with hxa
  · omega
  · omega
theorem rigid_two (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (hF : FRel G B)
    (h2 : (Finset.univ.image fun i => G.degree i).card = 2) : False := by
  obtain ⟨i, j, k, hij, hl, hk, hall⟩ := two_vary G hV hW h2
  have hC := two_collide G hV hW B hw hF i j k hij hl hk
  have d1 : ∀ a b, G.degree a = G.degree b → ∀ m < 1, wc G (m + 1) a = wc G (m + 1) b := by
    intro a b hab m hm
    obtain rfl : m = 0 := by omega
    rw [wc_one, wc_one, hab]
  have hne : i ≠ j := fun e => hl (by rw [e])
  refine two_graph G k (G.degree i) (fun l hlk => ?_) hk i j (fun e => hk (by rw [e]))
    (fun e => hk (by rw [hij, e])) hl hC
  rcases hall l with h | h
  · exact h
  · have := hC 1 le_rfl i j l k hne hlk (d1 _ _ hij) (d1 _ _ h) 0 one_pos
    rw [wc_one, wc_one] at this
    exact_mod_cast this.symm
end P84
open P84
end P83
open P83 P83.P84
namespace P85
variable {V : Type} [Fintype V]
theorem rigidity (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hinj : Function.Injective (xs G)) (B : V → V → ℝ)
    (hB : ∀ i, Hyperreal.omega * xs G i = 1 + ∑ j, (B i j : Hyperreal) * xs G j) :
    ¬ ∃ α β γ : Hyperreal, ∀ i,
      ∑ j, (B i j : Hyperreal) * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ := by
  intro hrel
  have hW : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b :=
    fun a b hab => hinj (xs_eq_of_wc G a b hab)
  have hw := rigid_walks G B hB
  have hF := rigid_bridge G hV hinj B hB hrel
  rcases Nat.lt_or_ge (Finset.univ.image fun i => G.degree i).card 2 with h1 | h1
  · exact rigid_one G hV hW (by omega)
  · rcases Nat.lt_or_ge (Finset.univ.image fun i => G.degree i).card 3 with h2 | h2
    · exact rigid_two G hV hW B hw hF (by omega)
    · exact rigid_three G hV hW B hw hF h2
end P85
open P85
theorem final : Recon.Statements.S_found_distinct_walks__walk_rigidity := by
  intro V _ G hV x hx hinj B hB
  have e : x = xs G := walk_unique (G := G) (t := Hyperreal.omega) hx (xs_isWalkVec G) (natCast_lt_omega _)
  subst e
  exact rigidity G hV hinj B hB
end Recon.Checked.L_found_distinct_walks__walk_rigidity

theorem Recon.Checked.L_found_distinct_walks__walk_rigidity : Recon.Statements.S_found_distinct_walks__walk_rigidity :=
  Recon.Checked.L_found_distinct_walks__walk_rigidity.final
