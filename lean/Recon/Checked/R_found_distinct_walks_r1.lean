import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Statements.S_found_distinct_walks
import Recon.Statements.S_found_distinct_walks__walk_rigidity
import Recon.Statements.S_found_distinct_walks__signed_system
import Recon.Statements.S_found_distinct_walks__sign_rows
import Recon.Statements.S_found_distinct_walks__residue_powers

namespace Recon.Checked.R_found_distinct_walks_r1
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
lemma xs_pos (G : SimpleGraph V) (v : V) : 0 < xs G v :=
  walk_pos (xs_isWalkVec G) (natCast_lt_omega _) v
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
theorem stdPart_Xv (G : SimpleGraph V) (v : V) :
    ArchimedeanClass.stdPart (Xv G v) = G.degree v := by
  obtain ⟨h0, h1⟩ := Xv_expand G 1 v
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add, pow_one,
    wc_one] at h0 h1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h1
  refine ArchimedeanClass.stdPart_eq Hyperreal.coeRingHom (fun s hs => ?_) (fun s hs => ?_)
  · have h3 : ((s : ℝ) : Hyperreal) ≤ ((G.degree v : ℝ) : Hyperreal) :=
      Hyperreal.coe_le_coe.mpr hs.le
    have h4 : ((G.degree v : ℝ) : Hyperreal) = ((G.degree v : ℤ) : Hyperreal) := by
      norm_cast
    change ((s : ℝ) : Hyperreal) ≤ Xv G v
    rw [h4] at h3
    linarith
  · set c : ℝ := 2 * (Fintype.card V : ℝ) ^ 2 with hc
    have hcpos : 0 ≤ c := by positivity
    have hδ : 0 < (s - G.degree v) / (c + 1) := div_pos (sub_pos.mpr hs) (by linarith)
    have he := Hyperreal.epsilon_lt_of_pos hδ
    have h5 : (c : Hyperreal) * Hyperreal.epsilon ≤ ((c * ((s - G.degree v) / (c + 1)) : ℝ) : Hyperreal) := by
      rw [Hyperreal.coe_mul]
      exact mul_le_mul_of_nonneg_left he.le (Hyperreal.coe_nonneg.mpr hcpos)
    have h6 : c * ((s - G.degree v) / (c + 1)) ≤ s - G.degree v := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith [sub_pos.mpr hs]
    have h7 : ((c * ((s - G.degree v) / (c + 1)) : ℝ) : Hyperreal) ≤ ((s - G.degree v : ℝ) : Hyperreal) :=
      Hyperreal.coe_le_coe.mpr h6
    have h8 : (c : Hyperreal) = 2 * (Fintype.card V : Hyperreal) ^ 2 := by
      rw [hc]; push_cast; rfl
    have h9 : ((s - G.degree v : ℝ) : Hyperreal) = (s : Hyperreal) - ((G.degree v : ℤ) : Hyperreal) := by
      push_cast; rfl
    change Xv G v ≤ ((s : ℝ) : Hyperreal)
    rw [h8] at h5
    rw [h9] at h7
    linarith
end P4
open P4
theorem xs_weighted_kelly {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hGH : Recon.Hypomorphic G H) {W : Type} [Fintype W]
    (F : SimpleGraph W) (e : W → ℕ) (he : ∀ a, 1 ≤ e a) (hlt : ∑ a, e a < n) :
    ∑ᶠ φ : F ↪g G, ∏ a, xs G (φ a) ^ e a = ∑ᶠ φ : F ↪g H, ∏ a, xs H (φ a) ^ e a := by
  have key : ∀ X : SimpleGraph (Fin n), ∑ᶠ φ : F ↪g X, ∏ a, xs X (φ a) ^ e a
      = seqHom (fun k => ∑ᶠ φ : F ↪g X,
          ∏ a, Recon.Checked.L_kelly_weighted_counts.xv (k : ℝ) X (φ a) ^ e a) := by
    intro X
    have : Fintype (F ↪g X) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    simp only [xs, ← map_pow, ← map_prod, ← map_sum]
    congr 1
    funext k
    simp [finsum_eq_sum_of_fintype]
  rw [key G, key H]
  exact seqHom_congr n fun k hk =>
    Recon.Checked.L_kelly_weighted_counts.weighted_kelly hn G H hGH (k : ℝ)
      (by exact_mod_cast hk) F e he hlt
noncomputable def ratSub : Subfield Hyperreal :=
  Subfield.closure (Set.range Hyperreal.ofReal ∪ {Hyperreal.omega})
lemma omega_mem_ratSub : Hyperreal.omega ∈ ratSub :=
  Subfield.subset_closure (Or.inr rfl)
lemma coe_mem_ratSub (r : ℝ) : (r : Hyperreal) ∈ ratSub :=
  Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
noncomputable def resid (N D : Polynomial ℝ) (a : ℝ) (μ : ℕ) : ℝ :=
  PowerSeries.coeff (μ - 1)
    (((N.comp (Polynomial.X + Polynomial.C a) : Polynomial ℝ) : PowerSeries ℝ) *
      ((D.comp (Polynomial.X + Polynomial.C a) : Polynomial ℝ) : PowerSeries ℝ)⁻¹)
noncomputable def stP (F : Polynomial Hyperreal) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (F.natDegree + 1),
    Polynomial.monomial k (ArchimedeanClass.stdPart (F.coeff k))
namespace P5
variable {n : ℕ}
def Pair (G H : SimpleGraph (Fin n)) : Prop :=
  14 ≤ n ∧ (∀ v, Nonempty (Recon.card G v ≃g Recon.card H v)) ∧
    (∀ a b, (∀ k, wc G k a = wc G k b) → a = b) ∧ ¬ Nonempty (G ≃g H)
noncomputable def dM (G H : SimpleGraph (Fin n)) (i j : Fin n) : ℤ := aE ℤ G i j - aE ℤ H i j
lemma dM_symm (G H : SimpleGraph (Fin n)) (i j : Fin n) : dM G H i j = dM G H j i := by
  simp only [dM, aE, G.adj_comm i j, H.adj_comm i j]
lemma dM_self (G H : SimpleGraph (Fin n)) (i : Fin n) : dM G H i i = 0 := by
  simp [dM, aE]
lemma dM_cases (G H : SimpleGraph (Fin n)) (i j : Fin n) :
    dM G H i j = 0 ∨ dM G H i j = 1 ∨ dM G H i j = -1 := by
  unfold dM aE
  split_ifs <;> simp
noncomputable def chg (G H : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, dM G H i j ≠ 0
noncomputable def dS (G H : SimpleGraph (Fin n)) : Finset ℕ :=
  (chg G H).image fun i => G.degree i
noncomputable def lrow (G H : SimpleGraph (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => dM G H i j = 1).card
noncomputable def mxp (G H : SimpleGraph (Fin n)) (a : ℕ) (i : Fin n) : Hyperreal :=
  ∑ j, (dM G H i j : Hyperreal) * xs G j ^ a
noncomputable def pIdx (G H : SimpleGraph (Fin n)) : ℕ := sInf {a | mxp G H a ≠ 0}
noncomputable def Yv (G : SimpleGraph (Fin n)) (i : Fin n) : Hyperreal :=
  ∑ j, aE Hyperreal G i j * xs G j ^ 2
def kerM (G H : SimpleGraph (Fin n)) (g : Fin n → ℤ) : Prop := ∀ i, ∑ j, dM G H i j * g j = 0
noncomputable def ind (P : Fin n → Prop) : Fin n → ℤ := fun i => if P i then 1 else 0
noncomputable def nb (G : SimpleGraph (Fin n)) (Cs : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∑ j ∈ Cs, aE ℤ G i j
noncomputable def Xc (G : SimpleGraph (Fin n)) : ℕ → ℕ → Fin n → ℤ
  | 0, k => fun _ => if k = 0 then 1 else 0
  | (a + 1), k => fun i => ∑ j ∈ Finset.range (k + 1), wc G (j + 1) i * Xc G a (k - j) i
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
lemma Prof.one (G H : SimpleGraph (Fin n)) : Prof G H 0 (fun _ => 1) (fun _ => 1) :=
  fun _ h1 _ _ _ _ _ => h1
lemma Prof.mulx {G H : SimpleGraph (Fin n)} {d : ℕ} {u u' : Fin n → Hyperreal}
    (h : Prof G H d u u') :
    Prof G H (d + 1) (fun i => xs G i * u i) (fun i => xs H i * u' i) :=
  fun P h1 h2 h3 h4 h5 h6 => h2 d u u' (h P h1 h2 h3 h4 h5 h6)
lemma Prof.mul {G H : SimpleGraph (Fin n)} {d e : ℕ} {u u' v v' : Fin n → Hyperreal}
    (hu : Prof G H d u u') (hv : Prof G H e v v') :
    Prof G H (d + e) (fun i => u i * v i) (fun i => u' i * v' i) :=
  fun P h1 h2 h3 h4 h5 h6 =>
    h3 d e u u' v v' (hu P h1 h2 h3 h4 h5 h6) (hv P h1 h2 h3 h4 h5 h6)
lemma Prof.adj {G H : SimpleGraph (Fin n)} {d : ℕ} {u u' : Fin n → Hyperreal}
    (h : Prof G H d u u') :
    Prof G H (d + 1) (fun i => ∑ j, aE Hyperreal G i j * (xs G j * u j))
      (fun i => ∑ j, aE Hyperreal H i j * (xs H j * u' j)) :=
  fun P h1 h2 h3 h4 h5 h6 => h4 d u u' (h P h1 h2 h3 h4 h5 h6)
lemma Prof.lin {G H : SimpleGraph (Fin n)} {d : ℕ} {u u' v v' : Fin n → Hyperreal}
    (hu : Prof G H d u u') (hv : Prof G H d v v') (c : Hyperreal) :
    Prof G H d (fun i => u i + c * v i) (fun i => u' i + c * v' i) :=
  fun P h1 h2 h3 h4 h5 h6 =>
    h5 d u u' v v' c (hu P h1 h2 h3 h4 h5 h6) (hv P h1 h2 h3 h4 h5 h6)
lemma Prof.mono {G H : SimpleGraph (Fin n)} {d e : ℕ} {u u' : Fin n → Hyperreal}
    (h : Prof G H d u u') (hde : d ≤ e) : Prof G H e u u' :=
  fun P h1 h2 h3 h4 h5 h6 => h6 d e u u' hde (h P h1 h2 h3 h4 h5 h6)
def CProf (G H : SimpleGraph (Fin n)) (d : ℕ) (W : Fin n → Hyperreal) : Prop := Prof G H d W W
def PoleData (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) : Prop :=
  ρ ∈ ratSub ∧ ∃ f0 f1 f2 c : Hyperreal, f0 ∈ ratSub ∧ f1 ∈ ratSub ∧ f2 ∈ ratSub ∧ c ∈ ratSub ∧
    c ≠ 0 ∧ ∀ i ∈ chg G H, xs G i ≠ ρ ∧
      Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + c / (xs G i - ρ)
noncomputable def mrp (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) (a : ℕ) (i : Fin n) : Hyperreal :=
  ∑ j, (dM G H i j : Hyperreal) * ((xs G j - ρ)⁻¹) ^ a
noncomputable def sIdx (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) : ℕ :=
  sInf {a | 1 ≤ a ∧ mrp G H ρ a ≠ 0}
noncomputable def qIdx (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) : ℕ :=
  min (pIdx G H) (2 * sIdx G H ρ + 1 + if ρ = 0 then 2 else 0)
noncomputable def vsel (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) : Fin n → Hyperreal :=
  if pIdx G H = qIdx G H ρ then mxp G H (pIdx G H) else mrp G H ρ (sIdx G H ρ)
noncomputable def Jn (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) : ℕ := (n - qIdx G H ρ - 2) / 2
def ExtPole (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) : Prop :=
  (∀ i ∈ chg G H, ρ < xs G i) ∨ (∀ i ∈ chg G H, xs G i < ρ)
noncomputable def Rr (ρ : Hyperreal) : Hyperreal := Hyperreal.omega ^ 2 * ρ - Hyperreal.omega
def IsLam (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) (Lam : Polynomial Hyperreal) : Prop :=
  Lam ≠ 0 ∧ Lam.natDegree + Jn G H ρ + 1 ≤ qIdx G H ρ ∧
    ∀ g : Fin n → ℤ, kerM G H g →
      ∑ i, (g i : Hyperreal) * ((Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i) /
        ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j)) = 0
end P5
open P5
end P1
open P1 P1.P2 P1.P3 P1.P4 P1.P5
variable [Fact Recon.Statements.S_found_distinct_walks__walk_rigidity] [Fact Recon.Statements.S_found_distinct_walks__signed_system] [Fact Recon.Statements.S_found_distinct_walks__sign_rows] [Fact Recon.Statements.S_found_distinct_walks__residue_powers]
open Classical Polynomial
namespace P9
open Classical Polynomial
theorem sign_test_classes {ι : Type} [Fintype ι] (u : ι → Hyperreal) (hu : Function.Injective u)
    (w : ι → Hyperreal) (hw : w ≠ 0) (a : ℕ) (h : ∀ j ≤ a, ∑ i, w i * u i ^ j = 0)
    (d : ι → ℤ) (hd : ∀ i i', d i < d i' → u i < u i')
    (hcl : ∀ b : ℤ, ∑ i ∈ Finset.univ.filter (fun i => d i = b), w i = 0) :
    a + (Finset.univ.image d).card + 1 ≤ Fintype.card ι :=
  (Fact.out : Recon.Statements.S_found_distinct_walks__sign_rows).1 ι u hu w hw a h d hd hcl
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
    Kn + Nn + (Finset.univ.image d).card + 1 ≤ Fintype.card ι :=
  (Fact.out : Recon.Statements.S_found_distinct_walks__sign_rows).2.1 ι y hy hpos w hw Kn Nn h d hd hcl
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
theorem interp_moments {F : Type*} [Field F] {ι : Type} [Fintype ι] (u : ι → F)
    (hu : Function.Injective u) (w : ι → F) (k : ℕ) (h : ∀ j < k, ∑ i, w i * u i ^ j = 0) :
    ∃ L : Polynomial F, (∀ i, L.eval (u i) = w i * ∏ j ∈ Finset.univ.erase i, (u i - u j)) ∧
      ∀ d, Fintype.card ι < d + k + 1 → L.coeff d = 0 := by
  refine ⟨num_N6 Finset.univ u w, fun i => ?_, num_coeff_N6 Finset.univ u k w h⟩
  rw [num_N6, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hj
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i⟩),
      mul_zero]
    simp
  · intro h'
    exact absurd (Finset.mem_univ _) h'
end P13
open P13
namespace P15
open Classical Polynomial
lemma num_step_N12 {F : Type*} [Field F] {ι : Type} [Fintype ι] (u v : ι → F) (ρ : F) :
    ∑ i, C (v i * (u i - ρ)) * ∏ k ∈ Finset.univ.erase i, (X - C (u k)) =
      (X - C ρ) * (∑ i, C (v i) * ∏ k ∈ Finset.univ.erase i, (X - C (u k))) -
        C (∑ i, v i) * ∏ k, (X - C (u k)) := by
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ hi, C_mul, C_sub]
  ring
theorem recip_div {F : Type*} [Field F] {ι : Type} [Fintype ι] (u : ι → F) (w : ι → F) (ρ : F)
    (hρ : ∀ i, u i ≠ ρ) (J : ℕ) (h : ∀ j, 1 ≤ j → j ≤ J → ∑ i, w i * ((u i - ρ)⁻¹) ^ j = 0) :
    (X - C ρ) ^ J ∣ ∑ i, C (w i) * ∏ k ∈ Finset.univ.erase i, (X - C (u k)) := by
  induction J generalizing w with
  | zero => simp
  | succ J ih =>
    have h1 := ih (fun i => w i * (u i - ρ)⁻¹) fun j hj hjJ => by
      rw [← h (j + 1) (by omega) (by omega)]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h0 : ∑ i, w i * (u i - ρ)⁻¹ = 0 := by simpa using h 1 le_rfl (by omega)
    have h2 := num_step_N12 u (fun i => w i * (u i - ρ)⁻¹) ρ
    rw [h0, C_0, zero_mul, sub_zero] at h2
    have h3 : ∀ i, w i * (u i - ρ)⁻¹ * (u i - ρ) = w i := fun i =>
      inv_mul_cancel_right₀ (sub_ne_zero.mpr (hρ i)) _
    simp only [h3] at h2
    rw [h2, pow_succ']
    exact mul_dvd_mul_left _ h1
end P15
open P15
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
namespace P19
open Classical Polynomial
lemma eq_nodes_N5b {F : Type*} [Field F] {ι : Type} [Fintype ι] (u : ι → F)
    (hu : Function.Injective u) (P Q : Polynomial F) (hP : P.natDegree < Fintype.card ι)
    (hQ : Q.natDegree < Fintype.card ι) (h : ∀ i, P.eval (u i) = Q.eval (u i)) : P = Q := by
  rw [← sub_eq_zero]
  by_contra hne
  have h1 : (Finset.univ.image u).card ≤ (P - Q).natDegree := by
    refine (Finset.card_le_card fun x hx => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' (P - Q)))
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, h i, sub_self]
  rw [Finset.card_image_of_injective _ hu, Finset.card_univ] at h1
  have := natDegree_sub_le P Q
  omega
lemma arith_N5b (r k b : ℕ) (h2 : 2 ≤ k) (hk : k ≤ r) (hb : r + 3 ≤ 2 * b + k) (h : b * k ≤ r) :
    False := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h2
  nlinarith [Nat.mul_le_mul_right (2 + t) (show s + 3 ≤ 2 * b by omega), Nat.zero_le (t * s)]
theorem rational_form {F : Type*} [Field F] {ι : Type} [Fintype ι] (u : ι → F)
    (hu : Function.Injective u) (y : ι → F) (Hh : Polynomial F) (hH : Hh ≠ 0) (r : ℕ)
    (hr : Hh.natDegree ≤ r) (hm : 2 * r + 5 ≤ Fintype.card ι)
    (hQ : ∀ j : ℕ, ∃ Q : Polynomial F, Q.natDegree ≤ r + 2 * j ∧
      ∀ i, Q.eval (u i) = Hh.eval (u i) * y i ^ j) :
    ∃ B Cc : Polynomial F, IsCoprime B Cc ∧ Cc ≠ 0 ∧ Cc.natDegree ≤ 1 ∧ B.natDegree ≤ 3 ∧
      ∀ i, Hh.eval (u i) ≠ 0 → Cc.eval (u i) ≠ 0 ∧ y i * Cc.eval (u i) = B.eval (u i) := by
  choose Q hQd hQe using hQ
  have hQ0 : Q 0 = Hh := eq_nodes_N5b u hu _ _ (by have := hQd 0; omega) (by omega) fun i => by
    rw [hQe, pow_zero, mul_one]
  obtain ⟨B, Cc, g, hco, hB, hC⟩ : ∃ B Cc g : Polynomial F, IsCoprime B Cc ∧ Q 1 = g * B ∧
      Hh = g * Cc := by
    have hg : EuclideanDomain.gcd (Q 1) Hh ≠ 0 := fun h =>
      hH (EuclideanDomain.gcd_eq_zero_iff.mp h).2
    obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_left (Q 1) Hh
    obtain ⟨Cc, hC⟩ := EuclideanDomain.gcd_dvd_right (Q 1) Hh
    refine ⟨B, Cc, _, ⟨EuclideanDomain.gcdA (Q 1) Hh, EuclideanDomain.gcdB (Q 1) Hh, ?_⟩, hB, hC⟩
    have h1 := EuclideanDomain.gcd_eq_gcd_ab (Q 1) Hh
    refine mul_left_cancel₀ hg ?_
    linear_combination (-1 : Polynomial F) * h1 - EuclideanDomain.gcdA (Q 1) Hh * hB -
      EuclideanDomain.gcdB (Q 1) Hh * hC
  have hg0 : g ≠ 0 := fun h => hH (by rw [hC, h, zero_mul])
  have hC0 : Cc ≠ 0 := fun h => hH (by rw [hC, h, mul_zero])
  have hval : ∀ i, Hh.eval (u i) ≠ 0 → Cc.eval (u i) ≠ 0 ∧ y i * Cc.eval (u i) = B.eval (u i) := by
    intro i hi
    have h1 := hQe 1 i
    rw [hB, hC, eval_mul, eval_mul, pow_one] at h1
    rw [hC, eval_mul] at hi
    exact ⟨right_ne_zero_of_mul hi, mul_left_cancel₀ (left_ne_zero_of_mul hi) (by
      linear_combination -h1)⟩
  have hCr : Cc.natDegree ≤ r := (natDegree_le_of_dvd ⟨g, by rw [hC]; ring⟩ hH).trans hr
  have hBr : B.natDegree ≤ r + 2 := by
    rcases eq_or_ne B 0 with h | h
    · simp [h]
    · exact (natDegree_le_of_dvd ⟨g, by rw [hB]; ring⟩ (by rw [hB]; exact mul_ne_zero hg0 h)).trans
        (hQd 1)
  have hstep : ∀ k j : ℕ, Cc.natDegree ≤ k → B.natDegree ≤ k + 2 → 2 * j + k ≤ r + 4 →
      Cc ^ j * Q j = B ^ j * Hh := by
    intro k j hCk hBk
    induction j with
    | zero => intro _; rw [pow_zero, pow_zero, hQ0]
    | succ j ih =>
      intro hj
      have h1 : Cc * Q (j + 1) = B * Q j := by
        refine eq_nodes_N5b u hu _ _ ?_ ?_ fun i => ?_
        · have := natDegree_mul_le (p := Cc) (q := Q (j + 1))
          have := hQd (j + 1); omega
        · have := natDegree_mul_le (p := B) (q := Q j)
          have := hQd j; omega
        · rw [eval_mul, eval_mul, hQe, hQe]
          by_cases hi : Hh.eval (u i) = 0
          · rw [hi]; ring
          · rw [← (hval i hi).2]; ring
      calc Cc ^ (j + 1) * Q (j + 1) = Cc ^ j * (Cc * Q (j + 1)) := by ring
        _ = B * (Cc ^ j * Q j) := by rw [h1]; ring
        _ = B ^ (j + 1) * Hh := by rw [ih (by omega)]; ring
  have hmain : ∀ k : ℕ, 2 ≤ k → k ≤ r → Cc.natDegree ≤ k → B.natDegree ≤ k + 2 →
      (Cc.natDegree = k ∨ B.natDegree = k + 2) → False := by
    intro k h2 hkr hCk hBk hor
    set b := (r + 4 - k) / 2 with hb
    have h1 := hstep k b hCk hBk (by omega)
    have h3 : Cc ^ b ∣ Hh := (hco.symm.pow (m := b) (n := b)).dvd_of_dvd_mul_left ⟨_, h1.symm⟩
    have h4 : b * Cc.natDegree ≤ Hh.natDegree := by
      rw [← natDegree_pow]; exact natDegree_le_of_dvd h3 hH
    refine arith_N5b r k b h2 hkr (by omega) ?_
    rcases hor with h | h
    · rw [← h]; exact h4.trans hr
    · have hB0 : B ≠ 0 := by rintro rfl; simp at h
      have h5 := congrArg natDegree h1
      rw [natDegree_mul (pow_ne_zero _ hB0) hH, natDegree_pow, h] at h5
      have h6 := natDegree_mul_le (p := Cc ^ b) (q := Q b)
      rw [natDegree_pow, h5] at h6
      have h7 := hQd b
      have : b * (k + 2) = b * k + 2 * b := by ring
      omega
  refine ⟨B, Cc, hco, hC0, ?_, ?_, hval⟩
  · by_contra hc
    rcases le_total B.natDegree (Cc.natDegree + 2) with h | h
    · exact hmain Cc.natDegree (by omega) hCr le_rfl h (Or.inl rfl)
    · exact hmain (B.natDegree - 2) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
  · by_contra hc
    rcases le_total B.natDegree (Cc.natDegree + 2) with h | h
    · exact hmain Cc.natDegree (by omega) hCr le_rfl h (Or.inl rfl)
    · exact hmain (B.natDegree - 2) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
end P19
open P19
namespace P20
def RowSys {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (p : ℕ) : Prop :=
  Function.Injective u ∧ (∀ i j, M i j = M j i) ∧ (∀ i, M i i = 0) ∧
    (∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) ∧ (∀ i, ∃ j, M i j ≠ 0) ∧ 3 ≤ p ∧
    (∀ a < p, ∀ i, ∑ j, (M i j : Hyperreal) * u j ^ a = 0) ∧
    (∀ i, ∑ j, (M i j : Hyperreal) / (u i - u j) = 0)
noncomputable def rk {ι : Type} [Fintype ι] (u : ι → Hyperreal) (M : ι → ι → ℤ) (i j : ι) : ℕ :=
  (Finset.univ.filter fun j' => M i j' ≠ 0 ∧ u j' < u j).card
end P20
open P20
namespace P32
theorem row_sys_card {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → Hyperreal) (M : ι → ι → ℤ)
    (p : ℕ) (h : RowSys u M p) : 2 * p + 5 ≤ Fintype.card ι :=
  (Fact.out : Recon.Statements.S_found_distinct_walks__signed_system) ι u M p h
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
theorem row_bound {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) :
    s ≤ sl σ ∧ p + s ≤ sl σ + 2 ∧
      (((∀ j, σ j ≠ 0 → ρ < u j) ∨ (∀ j, σ j ≠ 0 → u j < ρ)) → p + s ≤ sl σ + 1) :=
  ((Fact.out : Recon.Statements.S_found_distinct_walks__sign_rows).2.2 ι u σ ρ p s h).1
end P33
open P33
namespace P35
open Classical Polynomial
theorem extreme_row {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) (i0 : ι) (h0 : σ i0 = 0)
    (hrec : ∑ j, (σ j : Hyperreal) / (u i0 - u j) = 0)
    (hside : (ρ < u i0 ∧ ∀ j, σ j ≠ 0 → ρ < u j) ∨ (u i0 < ρ ∧ ∀ j, σ j ≠ 0 → u j < ρ))
    (hext : (∀ j, σ j ≠ 0 → u i0 < u j) ∨ (∀ j, σ j ≠ 0 → u j < u i0)) :
    p + s ≤ sl σ :=
  ((Fact.out : Recon.Statements.S_found_distinct_walks__sign_rows).2.2 ι u σ ρ p s h).2.1 i0 h0 hrec hside hext
end P35
open P35
namespace P37
open Classical Polynomial
theorem end_row {ι : Type} [Fintype ι] (u : ι → Hyperreal) (σ : ι → ℤ) (ρ : Hyperreal)
    (p s : ℕ) (h : RowData u σ ρ p s) (hs : 2 ≤ s) (i0 : ι) (h0 : σ i0 = 0) (hρ0 : u i0 ≠ ρ)
    (hrec : ∑ j, (σ j : Hyperreal) / (u i0 - u j) = 0)
    (hend : (Finset.univ.filter fun j => σ j ≠ 0 ∧ u j < u i0).card ≤ 1 ∨
      (Finset.univ.filter fun j => σ j ≠ 0 ∧ u i0 < u j).card ≤ 1) :
    p + s ≤ sl σ + 1 :=
  ((Fact.out : Recon.Statements.S_found_distinct_walks__sign_rows).2.2 ι u σ ρ p s h).2.2.1 hs i0 h0 hρ0 hrec hend
end P37
open P37
namespace P39
open Classical Polynomial
lemma fin_mul_N101 {x y : Hyperreal} (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) : 0 ≤ ArchimedeanClass.mk (x * y) := by
  rw [ArchimedeanClass.mk_mul]; exact add_nonneg hx hy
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
    s ≤ (Finset.univ.filter fun j => σ j = 1 ∧ ArchimedeanClass.stdPart (u j) = a).card :=
  ((Fact.out : Recon.Statements.S_found_distinct_walks__sign_rows).2.2 ι u σ ρ p s h).2.2.2 a b hab hfin hst hρf hρa hl i0 h0 hb hrec hext hbal
end P39
open P39
namespace P41
open Classical Polynomial
lemma sp_coeff (F : Polynomial Hyperreal) (k : ℕ) :
    (stP F).coeff k = ArchimedeanClass.stdPart (F.coeff k) := by
  simp only [stP, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using h),
      ArchimedeanClass.stdPart_zero]
lemma sp_sum {ι : Type*} (s : Finset ι) (f : ι → Hyperreal)
    (h : ∀ i ∈ s, 0 ≤ ArchimedeanClass.mk (f i)) :
    0 ≤ ArchimedeanClass.mk (∑ i ∈ s, f i) ∧
      ArchimedeanClass.stdPart (∑ i ∈ s, f i) = ∑ i ∈ s, ArchimedeanClass.stdPart (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ArchimedeanClass.stdPart_add h3 h1, h2]
    exact ⟨(le_min h3 h1).trans (ArchimedeanClass.min_le_mk_add _ _), rfl⟩
theorem stP_mul (F1 F2 : Polynomial Hyperreal) (h1 : ∀ k, 0 ≤ ArchimedeanClass.mk (F1.coeff k))
    (h2 : ∀ k, 0 ≤ ArchimedeanClass.mk (F2.coeff k)) :
    (∀ k, 0 ≤ ArchimedeanClass.mk ((F1 * F2).coeff k)) ∧ stP (F1 * F2) = stP F1 * stP F2 := by
  have key := fun k => sp_sum (Finset.HasAntidiagonal.antidiagonal k) (fun x => F1.coeff x.1 * F2.coeff x.2)
    fun x _ => fin_mul_N101 (h1 x.1) (h2 x.2)
  refine ⟨fun k => by rw [coeff_mul]; exact (key k).1, ?_⟩
  ext k
  rw [sp_coeff, coeff_mul, (key k).2, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sp_coeff, sp_coeff, ArchimedeanClass.stdPart_mul (h1 _) (h2 _)]
theorem stP_add (F1 F2 : Polynomial Hyperreal) (h1 : ∀ k, 0 ≤ ArchimedeanClass.mk (F1.coeff k))
    (h2 : ∀ k, 0 ≤ ArchimedeanClass.mk (F2.coeff k)) : stP (F1 + F2) = stP F1 + stP F2 := by
  ext k
  simp only [sp_coeff, coeff_add]
  exact ArchimedeanClass.stdPart_add (h1 k) (h2 k)
theorem stP_C_X (c : Hyperreal) :
    stP (C c) = C (ArchimedeanClass.stdPart c) ∧ stP (X : Polynomial Hyperreal) = X := by
  constructor <;> ext k
  · rw [sp_coeff, coeff_C, coeff_C]; split_ifs <;> simp
  · rw [sp_coeff, coeff_X, coeff_X]; split_ifs <;> simp
end P41
open P41
namespace P42
noncomputable def lvlDen (A : Finset ℝ) (m : ℝ → ℕ) (a : ℝ) : Polynomial ℝ :=
  ∏ b ∈ A.erase a, (X - C b) ^ m b
noncomputable def clSum {ι : Type} [Fintype ι] (Z : ι → Hyperreal) (Fn Q : Polynomial Hyperreal)
    (a : ℝ) : Hyperreal :=
  ∑ i ∈ Finset.univ.filter (fun i => ArchimedeanClass.stdPart (Z i) = a),
    Fn.eval (Z i) / (Q.eval (Z i) * ∏ j ∈ Finset.univ.erase i, (Z i - Z j))
end P42
open P42
namespace P43
open Classical Polynomial
noncomputable def finS : Subring Hyperreal where
  carrier := {x | 0 ≤ ArchimedeanClass.mk x}
  mul_mem' := fun {a b} ha hb => by
    change 0 ≤ ArchimedeanClass.mk (a * b)
    rw [ArchimedeanClass.mk_mul]; exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change 0 ≤ ArchimedeanClass.mk (a + b)
    exact (le_min ha hb).trans (ArchimedeanClass.min_le_mk_add a b)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    change 0 ≤ ArchimedeanClass.mk (-a)
    rw [ArchimedeanClass.mk_neg]; exact ha
noncomputable def stH : finS →+* ℝ where
  toFun x := ArchimedeanClass.stdPart (x : Hyperreal)
  map_one' := by simp
  map_mul' x y := ArchimedeanClass.stdPart_mul x.2 y.2
  map_zero' := by simp
  map_add' x y := ArchimedeanClass.stdPart_add x.2 y.2
lemma finS_unit (x : finS) (h : stH x ≠ 0) : IsUnit x := by
  have h0 : ArchimedeanClass.mk (x : Hyperreal) = 0 := by
    by_contra hne
    exact h (ArchimedeanClass.stdPart_eq_zero.mpr hne)
  have hx : (x : Hyperreal) ≠ 0 := by
    intro hx
    rw [hx] at h0
    simp at h0
  refine IsUnit.of_mul_eq_one ⟨(x : Hyperreal)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hx))
  change 0 ≤ ArchimedeanClass.mk (x : Hyperreal)⁻¹
  rw [ArchimedeanClass.mk_inv, h0, neg_zero]
lemma finS_lift (F : Polynomial Hyperreal) (hF : ∀ k, 0 ≤ ArchimedeanClass.mk (F.coeff k)) :
    ∃ f : Polynomial finS, f.map finS.subtype = F ∧ f.map stH = stP F := by
  have h : ∃ f : Polynomial finS, f.map finS.subtype = F := by
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    exact fun k => ⟨⟨F.coeff k, hF k⟩, rfl⟩
  obtain ⟨f, rfl⟩ := h
  refine ⟨f, rfl, ?_⟩
  ext k
  simp only [stP, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rw [coeff_map, coeff_map]; rfl
  · have h0 : (f.map finS.subtype).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk)
    rw [coeff_map] at h0 ⊢
    change ArchimedeanClass.stdPart (finS.subtype (f.coeff k)) = 0
    rw [h0, ArchimedeanClass.stdPart_zero]
lemma resid_of_bezout (A B D : Polynomial ℝ) (a : ℝ) (μ : ℕ) (hμ : 1 ≤ μ)
    (hA : A.natDegree ≤ μ - 1) (hD : D.eval a ≠ 0) :
    resid (A * D + B * (X - C a) ^ μ) D a μ = A.coeff (μ - 1) := by
  have h : PowerSeries.constantCoeff ((D.comp (X + C a) : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
    simpa [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp] using hD
  have hX : (X - C a : Polynomial ℝ).comp (X + C a) = X := by simp
  simp only [resid, add_comp, mul_comp, pow_comp, hX, Polynomial.coe_mul, Polynomial.coe_add,
    Polynomial.coe_pow, Polynomial.coe_X]
  rw [add_mul, mul_assoc, PowerSeries.mul_inv_cancel _ h, mul_one, mul_right_comm, map_add,
    PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega), add_zero, Polynomial.coeff_coe,
    ← taylor_apply]
  rcases hA.lt_or_eq with h1 | h1
  · rw [coeff_eq_zero_of_natDegree_lt h1,
      coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  · rw [← h1, coeff_taylor_natDegree, leadingCoeff]
lemma cluster_core {ι : Type} (T : Finset ι) (hT : T.Nonempty) (z : ι → finS)
    (hz : Function.Injective z) (N E : Polynomial finS) (a : ℝ) (hza : ∀ i ∈ T, stH (z i) = a)
    (hE : (E.map stH).eval a ≠ 0) :
    ∃ c : finS, ∑ i ∈ T, ((N.eval (z i) : finS) : Hyperreal) /
        (((E.eval (z i) : finS) : Hyperreal) *
          ∏ j ∈ T.erase i, ((z i : Hyperreal) - (z j : Hyperreal))) = c ∧
      stH c = resid (N.map stH) (E.map stH) a T.card := by
  have hunit : ∀ i ∈ T, IsUnit (E.eval (z i)) := fun i hi => by
    refine finS_unit _ ?_
    rwa [← hza i hi, eval_map, eval₂_hom] at hE
  set P : Polynomial finS := ∏ i ∈ T, (X - C (z i)) with hP
  have hPm : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hPd : P.natDegree = T.card := by
    rw [hP, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hco : IsCoprime P E := by
    refine IsCoprime.prod_left fun i hi => ?_
    obtain ⟨w, hw⟩ := (hunit i hi).exists_left_inv
    have h1 := modByMonic_add_div E (X - C (z i))
    rw [modByMonic_X_sub_C_eq_C_eval] at h1
    have h2 : C w * C (E.eval (z i)) = 1 := by rw [← C_mul, hw, C_1]
    exact ⟨-(C w * (E /ₘ (X - C (z i)))), C w, by linear_combination (-C w) * h1 + h2⟩
  obtain ⟨u, v, huv⟩ := hco
  set A := (N * v) %ₘ P with hA
  set B := (N * v) /ₘ P with hB
  have hAB : A + P * B = N * v := modByMonic_add_div _ _
  have hN : N = A * E + (N * u + B * E) * P := by
    linear_combination (-N) * huv - E * hAB
  have hc : 1 ≤ T.card := hT.card_pos
  have hAd : A.degree < T.card := by
    have := degree_modByMonic_lt (N * v) hPm
    rwa [degree_eq_natDegree hPm.ne_zero, hPd] at this
  have hAn : A.natDegree ≤ T.card - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    exact fun k hk => coeff_eq_zero_of_degree_lt (hAd.trans_le (by exact_mod_cast (by omega)))
  refine ⟨A.coeff (T.card - 1), ?_, ?_⟩
  · have h1 := Lagrange.coeff_eq_sum (s := T) (v := fun i => (z i : Hyperreal))
      (fun i _ j _ h => hz (Subtype.ext h)) (P := A.map finS.subtype)
      (lt_of_le_of_lt degree_map_le hAd)
    rw [coeff_map] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h1.symm
    have hPz : P.eval (z i) = 0 := by
      rw [hP, eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have h2 : N.eval (z i) = A.eval (z i) * E.eval (z i) := by
      conv_lhs => rw [hN]
      simp [hPz]
    have h3 : ((E.eval (z i) : finS) : Hyperreal) ≠ 0 := fun h =>
      (hunit i hi).ne_zero (Subtype.ext h)
    have h4 : (A.map finS.subtype).eval (z i : Hyperreal) = ((A.eval (z i) : finS) : Hyperreal) := by
      rw [show (z i : Hyperreal) = finS.subtype (z i) from rfl, eval_map, eval₂_hom]; rfl
    rw [h2, h4, Subring.coe_mul, mul_comm ((A.eval (z i) : finS) : Hyperreal), mul_div_mul_left _ _ h3]
  · have hPs : P.map stH = (X - C a) ^ T.card := by
      rw [hP, Polynomial.map_prod, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by simp [hza i hi]
    have h1 : N.map stH = A.map stH * E.map stH +
        (N * u + B * E).map stH * (X - C a) ^ T.card := by
      conv_lhs => rw [hN]
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hPs]
    rw [h1, resid_of_bezout _ _ _ _ _ hc (natDegree_map_le.trans hAn) hE, coeff_map]
theorem cluster_residue {ι : Type} [Fintype ι] (Z : ι → Hyperreal) (hZ : Function.Injective Z)
    (hfin : ∀ i, 0 ≤ ArchimedeanClass.mk (Z i)) (Fn Q : Polynomial Hyperreal)
    (hF : ∀ k, 0 ≤ ArchimedeanClass.mk (Fn.coeff k)) (hQ : ∀ k, 0 ≤ ArchimedeanClass.mk (Q.coeff k))
    (a : ℝ) (hQa : (stP Q).eval a ≠ 0)
    (ha : a ∈ Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i))) :
    0 ≤ ArchimedeanClass.mk (clSum Z Fn Q a) ∧
      ArchimedeanClass.stdPart (clSum Z Fn Q a)
        = resid (stP Fn)
            (stP Q * lvlDen (Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i)))
              (fun b => (Finset.univ.filter (fun i => ArchimedeanClass.stdPart (Z i) = b)).card) a)
            a (Finset.univ.filter (fun i => ArchimedeanClass.stdPart (Z i) = a)).card := by
  obtain ⟨N, hN1, hN2⟩ := finS_lift Fn hF
  obtain ⟨q, hq1, hq2⟩ := finS_lift Q hQ
  set z : ι → finS := fun i => ⟨Z i, hfin i⟩ with hz
  have hzi : Function.Injective z := fun i j h => hZ (congrArg Subtype.val h)
  have hst : ∀ i, stH (z i) = ArchimedeanClass.stdPart (Z i) := fun i => rfl
  set T := Finset.univ.filter (fun i => ArchimedeanClass.stdPart (Z i) = a) with hT
  set T' := Finset.univ.filter (fun i => ¬ ArchimedeanClass.stdPart (Z i) = a) with hT'
  set E : Polynomial finS := q * ∏ j ∈ T', (X - C (z j)) with hEdef
  have hTne : T.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    exact ⟨i, by simp [hT, hi]⟩
  have hEm : E.map stH = stP Q *
      lvlDen (Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i)))
        (fun b => (Finset.univ.filter (fun i => ArchimedeanClass.stdPart (Z i) = b)).card) a := by
    rw [hEdef, Polynomial.map_mul, hq2, Polynomial.map_prod, lvlDen]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (s := T')
      (t := (Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i))).erase a)
      (g := fun i => ArchimedeanClass.stdPart (Z i))
      (fun i hi => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2,
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hba := (Finset.mem_erase.mp hb).1
    have hfil : T'.filter (fun i => ArchimedeanClass.stdPart (Z i) = b) =
        Finset.univ.filter (fun i => ArchimedeanClass.stdPart (Z i) = b) := by
      ext i
      simp only [hT', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun h' => hba (h.symm.trans h'), h⟩⟩
    rw [hfil, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Polynomial.map_sub, map_X, map_C, hst, (Finset.mem_filter.mp hi).2]
  have hE : (E.map stH).eval a ≠ 0 := by
    rw [hEm, eval_mul, lvlDen, eval_prod]
    refine mul_ne_zero hQa (Finset.prod_ne_zero_iff.mpr fun b hb => ?_)
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
  obtain ⟨c, hc1, hc2⟩ := cluster_core T hTne z hzi N E a
    (fun i hi => (Finset.mem_filter.mp hi).2) hE
  have hev : ∀ (f : Polynomial finS) i,
      ((f.eval (z i) : finS) : Hyperreal) = (f.map finS.subtype).eval (Z i) := fun f i => by
    rw [show Z i = finS.subtype (z i) from rfl, eval_map, eval₂_hom]; rfl
  have hsum : clSum Z Fn Q a = c := by
    rw [← hc1, clSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [hev, hev, hN1]
    congr 1
    rw [hEdef, Polynomial.map_mul, hq1, eval_mul, mul_assoc, Polynomial.map_prod, eval_prod]
    congr 1
    have hun : Finset.univ.erase i = T' ∪ T.erase i := by
      ext j
      simp only [hT, hT', Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true]
      by_cases h : j = i
      · subst h; simp [hi']
      · simp [h]; tauto
    have hdis : Disjoint T' (T.erase i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).2
    rw [hun, Finset.prod_union hdis]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C]; rfl
  rw [hsum]
  exact ⟨c.2, by rw [← hEm, ← hN2]; exact hc2⟩
end P43
open P43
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
namespace P47
open Classical Polynomial
def r80Sg (f : PowerSeries ℝ) : Prop := ∃ s : ℝ, ∀ k, 0 < s * PowerSeries.coeff k f⁻¹
lemma r80Sg_mul {f g : PowerSeries ℝ} (hf : r80Sg f) (hg : r80Sg g) : r80Sg (f * g) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨r, hr⟩ := hg
  refine ⟨r * s, fun k => ?_⟩
  rw [PowerSeries.mul_inv_rev, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_pos (fun x _ => ?_) ⟨(0, k), by simp⟩
  calc 0 < (r * PowerSeries.coeff x.1 g⁻¹) * (s * PowerSeries.coeff x.2 f⁻¹) :=
        mul_pos (hr _) (hs _)
    _ = _ := by ring
lemma r80Sg_pow {f : PowerSeries ℝ} (hf : r80Sg f) (m : ℕ) (hm : 1 ≤ m) : r80Sg (f ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using hf
  | succ m _ ih => rw [pow_succ]; exact r80Sg_mul ih hf
lemma r80Sg_lin {β : ℝ} (hβ : 0 < β) : r80Sg (PowerSeries.X - PowerSeries.C β) := by
  have h : (PowerSeries.X - PowerSeries.C β)⁻¹ =
      PowerSeries.mk fun k => -(β⁻¹) ^ (k + 1) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hβ.ne'])]
    ext k
    rw [mul_sub, map_sub, PowerSeries.coeff_mul_C]
    cases k with
    | zero => simp [hβ.ne']
    | succ k =>
      rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
      rw [pow_succ _ (k + 1)]
      linear_combination (β⁻¹) ^ (k + 1) * inv_mul_cancel₀ hβ.ne'
  refine ⟨-1, fun k => ?_⟩
  rw [h, PowerSeries.coeff_mk]
  have : 0 < (β⁻¹) ^ (k + 1) := by positivity
  linarith
theorem resid_const (A : Finset ℝ) (hA : 2 ≤ A.card) (m : ℝ → ℕ) (hm : ∀ a ∈ A, 1 ≤ m a)
    (c : ℝ) (hc : c ≠ 0) : ∃ a ∈ A, resid (C c) (lvlDen A m a) a (m a) ≠ 0 := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image id hne
  refine ⟨a, ha, ?_⟩
  have hne' : (A.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  have key : r80Sg (((lvlDen A m a).comp (X + C a) : Polynomial ℝ) : PowerSeries ℝ) := by
    have e : (((lvlDen A m a).comp (X + C a) : Polynomial ℝ) : PowerSeries ℝ) =
        ∏ b ∈ A.erase a, (PowerSeries.X - PowerSeries.C (b - a)) ^ m b := by
      rw [lvlDen, Polynomial.prod_comp, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [Polynomial.coeToPowerSeries.ringHom_apply, pow_comp, Polynomial.coe_pow]
      congr 1
      simp only [sub_comp, X_comp, C_comp, Polynomial.coe_sub, Polynomial.coe_add,
        Polynomial.coe_X, Polynomial.coe_C, map_sub]
      ring
    rw [e]
    refine Finset.prod_induction_nonempty _ r80Sg (fun _ _ => r80Sg_mul) hne' fun b hb => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hb
    exact r80Sg_pow (r80Sg_lin (sub_pos.mpr (lt_of_le_of_ne (hmin b h2) (Ne.symm h1)))) _ (hm b h2)
  obtain ⟨s, hs⟩ := key
  rw [resid, C_comp, Polynomial.coe_C, PowerSeries.coeff_C_mul]
  exact mul_ne_zero hc (right_ne_zero_of_mul (hs _).ne')
end P47
open P47
namespace P49
open Classical Polynomial
theorem resid_lemma81 (A : Finset ℝ) (hA : 2 ≤ A.card) (m : ℝ → ℕ) (hm : ∀ a ∈ A, 1 ≤ m a)
    (K : ℕ) (hK : K + 2 ≤ ∑ a ∈ A, m a) (u : ℝ) (hu : u ∉ A)
    (hres : ∀ a ∈ A, resid ((X - C u) ^ K) (lvlDen A m a) a (m a) = 0) :
    0 < K ∧ A.card = 2 ∧ ∃ x ∈ A, ∃ y ∈ A, x < u ∧ u < y :=
  ((Fact.out : Recon.Statements.S_found_distinct_walks__residue_powers) resid (fun _ _ _ _ => rfl) A hA m hm u K).1 hK hu hres
end P49
open P49
namespace P51
open Classical Polynomial
theorem resid_lemma82 (A : Finset ℝ) (hA : 2 ≤ A.card) (hA3 : A.card ≤ 3) (m : ℝ → ℕ)
    (hm : ∀ a ∈ A, 1 ≤ m a) (u : ℝ) (K : ℕ) (hK : ∑ a ∈ A, m a ≤ K) :
    ∃ a ∈ A, resid ((X - C u) ^ K) (lvlDen A m a) a (m a) ≠ 0 :=
  ((Fact.out : Recon.Statements.S_found_distinct_walks__residue_powers) resid (fun _ _ _ _ => rfl) A hA m hm u K).2 hA3 hK
end P51
open P51
namespace P53
open Classical Polynomial
lemma r2_rec (β : ℝ) (hβ : β ≠ 0) (b k : ℕ) :
    β * ((k : ℝ) + 1) * PowerSeries.coeff (k + 1) ((PowerSeries.X - PowerSeries.C β)⁻¹ ^ b) =
      ((b : ℝ) + k) * PowerSeries.coeff k ((PowerSeries.X - PowerSeries.C β)⁻¹ ^ b) := by
  set u : PowerSeries ℝ := PowerSeries.X - PowerSeries.C β with hu
  have h1 : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hu, hβ])
  have hdu : PowerSeries.derivative u = 1 := by
    simp [hu, PowerSeries.derivative_C, PowerSeries.derivative_X]
  have hd : u * PowerSeries.derivative (u⁻¹ ^ b) = -((b : PowerSeries ℝ) * u⁻¹ ^ b) := by
    cases b with
    | zero => simp
    | succ b =>
      rw [Derivation.leibniz_pow, PowerSeries.derivative_inv', hdu]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      linear_combination (-((b + 1 : ℕ) : PowerSeries ℝ) * u⁻¹ ^ (b + 1)) * h1
  have h2 := congrArg (PowerSeries.coeff k) hd
  rw [hu, sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, map_neg,
    ← hu, ← map_natCast (PowerSeries.C (R := ℝ)) b, PowerSeries.coeff_C_mul] at h2
  cases k with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul] at h2
    push_cast at h2 ⊢
    linarith
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h2
    push_cast at h2 ⊢
    linarith
lemma r2_ne (β : ℝ) (hβ : β ≠ 0) (b k : ℕ) (hb : 1 ≤ b) :
    PowerSeries.coeff k ((PowerSeries.X - PowerSeries.C β)⁻¹ ^ b) ≠ 0 := by
  induction k with
  | zero => simp [hβ]
  | succ k ih =>
    have h := r2_rec β hβ b k
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have : ((b : ℝ) + k) ≠ 0 := by positivity
    exact right_ne_zero_of_mul (h ▸ mul_ne_zero this ih)
theorem resid_two (l1 l2 : ℝ) (hne : l1 ≠ l2) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (c1 c0 : ℝ) :
    resid (C c1 * X + C c0) ((X - C l2) ^ b) l1 a = 0 ↔
      c0 + c1 * (l1 + ((a : ℝ) - 1) / ((a : ℝ) + b - 2) * (l2 - l1)) = 0 := by
  have hβ : l2 - l1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have e : resid (C c1 * X + C c0) ((X - C l2) ^ b) l1 a = PowerSeries.coeff (a - 1)
      ((PowerSeries.C c1 * PowerSeries.X + PowerSeries.C (c1 * l1 + c0)) *
        (PowerSeries.X - PowerSeries.C (l2 - l1))⁻¹ ^ b) := by
    rw [resid, PowerSeries.inv_pow]
    simp only [add_comp, mul_comp, pow_comp, sub_comp, X_comp, C_comp, Polynomial.coe_sub,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_C, map_sub, map_add, map_mul]
    congr 2
    · ring
    · congr 2; ring
  rw [e, add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hn := r2_ne (l2 - l1) hβ b k hb
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, zero_add, mul_eq_zero, or_iff_left hn]
    norm_num
    rw [add_comm]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    have h := r2_rec (l2 - l1) hβ b k
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hs : (b : ℝ) + k ≠ 0 := by positivity
    set g1 := PowerSeries.coeff (k + 1) ((PowerSeries.X - PowerSeries.C (l2 - l1))⁻¹ ^ b)
    set g0 := PowerSeries.coeff k ((PowerSeries.X - PowerSeries.C (l2 - l1))⁻¹ ^ b)
    have h0 : g0 = (l2 - l1) * ((k : ℝ) + 1) / ((b : ℝ) + k) * g1 := by
      field_simp; linarith
    have h3 : c1 * g0 + (c1 * l1 + c0) * g1 =
        g1 * (c0 + c1 * (l1 + (((k + 1 + 1 : ℕ) : ℝ) - 1) /
          (((k + 1 + 1 : ℕ) : ℝ) + b - 2) * (l2 - l1))) := by
      rw [h0, show (((k + 1 + 1 : ℕ) : ℝ) + b - 2) = (b : ℝ) + k by push_cast; ring]
      push_cast
      field_simp
      ring
    rw [h3, mul_eq_zero, or_iff_right hn]
end P53
open P53
namespace P56
open Classical Polynomial
theorem xs_mem_ratSub {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : xs G v ∈ ratSub := by
  let om : ratSub := ⟨Hyperreal.omega, omega_mem_ratSub⟩
  let T : (V → ratSub) →ₗ[ratSub] (V → ratSub) :=
    { toFun := fun x i => om * x i - ∑ j, aE ratSub G i j * x j
      map_add' := fun x y => by
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring }
  have hcoe : ∀ (x : V → ratSub) (i : V), ((T x i : ratSub) : Hyperreal) =
      Hyperreal.omega * x i - ∑ j, aE Hyperreal G i j * (x j : Hyperreal) := by
    intro x i
    change ((om * x i - ∑ j, aE ratSub G i j * x j : ratSub) : Hyperreal) = _
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold aE
    split_ifs <;> simp
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : IsWalkVec G Hyperreal.omega (fun i => xs G i + (x i : Hyperreal)) := by
      intro i
      have h2 := xs_isWalkVec G i
      have h3 := hcoe x i
      rw [hx] at h3
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at h3
      simp only [mul_add, Finset.sum_add_distrib]
      linear_combination h2 - h3
    have h4 := walk_unique (xs_isWalkVec G) h1 (natCast_lt_omega _)
    funext i
    have h5 := congrFun h4 i
    simp only [left_eq_add] at h5
    exact Subtype.ext h5
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj (fun _ => 1)
  have h1 : IsWalkVec G Hyperreal.omega (fun i => (x i : Hyperreal)) := by
    intro i
    have h3 := hcoe x i
    rw [hx] at h3
    simp only [OneMemClass.coe_one] at h3
    linear_combination -h3
  rw [walk_unique (xs_isWalkVec G) h1 (natCast_lt_omega _)]
  exact (x v).2
noncomputable def ev_RS (c : Hyperreal) : Polynomial ℝ →+* Hyperreal :=
  Polynomial.eval₂RingHom (Hyperreal.coeRingHom : ℝ →+* Hyperreal) c
lemma ev_C_RS (c : Hyperreal) (a : ℝ) : ev_RS c (C a) = (a : Hyperreal) := by
  simp only [ev_RS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl
lemma ev_X_RS (c : Hyperreal) : ev_RS c X = c := by simp [ev_RS]
lemma fin_add_RS {z w : Hyperreal} (hz : 0 ≤ ArchimedeanClass.mk z)
    (hw : 0 ≤ ArchimedeanClass.mk w) : 0 ≤ ArchimedeanClass.mk (z + w) :=
  (le_min hz hw).trans (ArchimedeanClass.min_le_mk_add z w)
lemma fin_eps_RS (p : Polynomial ℝ) : 0 ≤ ArchimedeanClass.mk (ev_RS Hyperreal.epsilon p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact fin_add_RS hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ev_C_RS, ev_X_RS,
      ArchimedeanClass.mk_mul, ArchimedeanClass.mk_pow]
    exact add_nonneg (Hyperreal.archimedeanClassMk_coe_nonneg a)
      (nsmul_nonneg Hyperreal.archimedeanClassMk_epsilon_pos.le n)
lemma unit_eps_RS (p : Polynomial ℝ) (hp : p.coeff 0 ≠ 0) :
    ArchimedeanClass.mk (ev_RS Hyperreal.epsilon p) = 0 := by
  by_contra hne
  rw [← ne_eq, ← ArchimedeanClass.stdPart_eq_zero, ← divX_mul_X_add p, map_add, map_mul, ev_C_RS,
    ev_X_RS, ArchimedeanClass.stdPart_add_eq_right, Hyperreal.stdPart_coe] at hne
  · exact hp hne
  · rw [ArchimedeanClass.mk_mul]
    exact lt_of_lt_of_le Hyperreal.archimedeanClassMk_epsilon_pos
      (le_add_of_nonneg_left (fin_eps_RS _))
lemma order_poly_RS (p : Polynomial ℝ) (hp : p ≠ 0) : ∃ u : Hyperreal,
    ArchimedeanClass.mk u = 0 ∧ ev_RS Hyperreal.omega p = u * Hyperreal.omega ^ p.natDegree := by
  refine ⟨ev_RS Hyperreal.epsilon p.reverse, unit_eps_RS _ ?_, ?_⟩
  · rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hp
  · have : Invertible Hyperreal.omega := invertibleOfNonzero Hyperreal.omega_ne_zero
    have h := eval₂_reverse_mul_pow (Hyperreal.coeRingHom : ℝ →+* Hyperreal) Hyperreal.omega p
    rw [invOf_eq_inv, Hyperreal.inv_omega] at h
    exact h.symm
lemma frac_RS (z : Hyperreal) (hz : z ∈ ratSub) : ∃ f g : Polynomial ℝ,
    ev_RS Hyperreal.omega g ≠ 0 ∧ z * ev_RS Hyperreal.omega g = ev_RS Hyperreal.omega f := by
  induction hz using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | hx
    · exact ⟨C r, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one, ev_C_RS]⟩
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨X, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one, ev_X_RS, hx]⟩
  | one => exact ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, g, hg, e⟩ := hx
    obtain ⟨f', g', hg', e'⟩ := hy
    refine ⟨f * g' + f' * g, g * g', by rw [map_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
  | neg x _ hx =>
    obtain ⟨f, g, hg, e⟩ := hx
    exact ⟨-f, g, hg, by rw [map_neg, ← e]; ring⟩
  | inv x _ hx =>
    obtain ⟨f, g, hg, e⟩ := hx
    rcases eq_or_ne x 0 with h | h
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [h, inv_zero, zero_mul, map_zero]⟩
    · refine ⟨g, f, by rw [← e]; exact mul_ne_zero h hg, ?_⟩
      rw [← e, inv_mul_cancel_left₀ h]
  | mul x y _ _ hx hy =>
    obtain ⟨f, g, hg, e⟩ := hx
    obtain ⟨f', g', hg', e'⟩ := hy
    refine ⟨f * f', g * g', by rw [map_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [map_mul, map_mul, ← e, ← e']; ring
theorem ratSub_order (z : Hyperreal) (hz : z ∈ ratSub) (h0 : z ≠ 0) :
    ∃ k : ℤ, ArchimedeanClass.mk (z * Hyperreal.omega ^ k) = 0 := by
  obtain ⟨f, g, hg, e⟩ := frac_RS z hz
  have hf0 : f ≠ 0 := fun h => by
    rw [h, map_zero] at e; exact mul_ne_zero h0 hg e
  have hg0 : g ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨a, ha, ea⟩ := order_poly_RS f hf0
  obtain ⟨b, hb, eb⟩ := order_poly_RS g hg0
  have hw := Hyperreal.omega_ne_zero
  have hb0 : b ≠ 0 := fun h => hg (by rw [eb, h, zero_mul])
  refine ⟨(g.natDegree : ℤ) - f.natDegree, ?_⟩
  have h1 : z * Hyperreal.omega ^ ((g.natDegree : ℤ) - f.natDegree) = a * b⁻¹ := by
    rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast]
    rw [ea, eb] at e
    field_simp
    linear_combination e
  rw [h1, ArchimedeanClass.mk_mul, ArchimedeanClass.mk_inv, ha, hb, neg_zero, add_zero]
theorem ratSub_step (z : Hyperreal) (hz : z ∈ ratSub) (hf : 0 ≤ ArchimedeanClass.mk z) :
    (z - (ArchimedeanClass.stdPart z : ℝ)) * Hyperreal.omega ∈ ratSub ∧
      0 ≤ ArchimedeanClass.mk ((z - (ArchimedeanClass.stdPart z : ℝ)) * Hyperreal.omega) := by
  have hm := sub_mem hz (coe_mem_ratSub (ArchimedeanClass.stdPart z))
  refine ⟨mul_mem hm omega_mem_ratSub, ?_⟩
  set w := z - ((ArchimedeanClass.stdPart z : ℝ) : Hyperreal) with hw
  have hs : ArchimedeanClass.stdPart w = 0 := by
    rw [hw, ArchimedeanClass.stdPart_sub hf (Hyperreal.archimedeanClassMk_coe_nonneg _),
      Hyperreal.stdPart_coe, sub_self]
  have hwf : 0 ≤ ArchimedeanClass.mk w := by
    rw [hw, sub_eq_add_neg, ← Hyperreal.coe_neg]
    exact fin_add_RS hf (Hyperreal.archimedeanClassMk_coe_nonneg _)
  have hpos : 0 < ArchimedeanClass.mk w :=
    lt_of_le_of_ne hwf (Ne.symm (ArchimedeanClass.stdPart_eq_zero.mp hs))
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, zero_mul]; simp
  obtain ⟨k, hk⟩ := ratSub_order w hm h0
  have hfin : ∀ m : ℕ, 0 ≤ ArchimedeanClass.mk (Hyperreal.omega ^ (-(m : ℤ))) := fun m => by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Hyperreal.inv_omega, ArchimedeanClass.mk_pow]
    exact nsmul_nonneg Hyperreal.archimedeanClassMk_epsilon_pos.le m
  rcases le_or_gt k 0 with hk0 | hk0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
    rw [ArchimedeanClass.mk_mul] at hk
    exact absurd hk (add_pos_of_pos_of_nonneg hpos (hfin m)).ne'
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 1 + (m : ℤ) := ⟨(k - 1).natAbs, by omega⟩
    have h1 : w * Hyperreal.omega =
        w * Hyperreal.omega ^ (1 + (m : ℤ)) * Hyperreal.omega ^ (-(m : ℤ)) := by
      rw [mul_assoc, ← zpow_add₀ Hyperreal.omega_ne_zero, add_neg_cancel_right, zpow_one]
    rw [h1, ArchimedeanClass.mk_mul, hk, zero_add]
    exact hfin m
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
theorem asym_st {z : Hyperreal} {f : PowerSeries ℝ} (h : Asym z f) :
    0 ≤ ArchimedeanClass.mk z ∧ ArchimedeanClass.stdPart z = PowerSeries.constantCoeff f := by
  obtain ⟨r, hr, h1⟩ := asym_iff.mp h 1
  rw [PowerSeries.trunc_one_left, evE_C, pow_one] at h1
  have hpos : 0 < ArchimedeanClass.mk (Hyperreal.epsilon * r) := by
    rw [ArchimedeanClass.mk_mul]
    exact add_pos_of_pos_of_nonneg Hyperreal.archimedeanClassMk_epsilon_pos hr
  rw [h1]
  refine ⟨fin_add_RS (Hyperreal.archimedeanClassMk_coe_nonneg _) hpos.le, ?_⟩
  rw [ArchimedeanClass.stdPart_add_eq_left hpos, Hyperreal.stdPart_coe,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
lemma asym_unique {z : Hyperreal} {f g : PowerSeries ℝ} (hf : Asym z f) (hg : Asym z g) :
    f = g := by
  have h := asym_add hf (asym_mul (asym_C (-1)) hg)
  have h0 : z + ((-1 : ℝ) : Hyperreal) * z = 0 := by
    rw [Hyperreal.coe_neg, Hyperreal.coe_one]; ring
  rw [h0] at h
  have h1 := asym_zero h
  rw [map_neg, map_one] at h1
  linear_combination h1
end P60
open P60
end P59
open P59 P59.P60
namespace P63
open Classical Polynomial
namespace P64
variable {V : Type} [Fintype V]
theorem wc_eq_of_xs (G : SimpleGraph V) (a b : V) (h : xs G a = xs G b) :
    ∀ k, wc G k a = wc G k b := by
  have h1 := asym_X G a
  rw [Xv, h] at h1
  have h2 : Xf G a = Xf G b := asym_unique h1 (asym_X G b)
  intro k
  rcases k with _ | k
  · rfl
  · have := congrArg (PowerSeries.coeff k) h2
    simpa [Xf] using this
theorem xs_lt_of_degree_lt (G : SimpleGraph V) (a b : V) (h : G.degree a < G.degree b) :
    xs G a < xs G b := by
  by_contra hle
  push Not at hle
  have h1 : Xv G b ≤ Xv G a := by
    have := mul_le_mul_of_nonneg_left hle (pow_nonneg Hyperreal.omega_pos.le 2)
    unfold Xv
    linarith
  have h2 := ArchimedeanClass.stdPart_monotoneOn (asym_st (asym_X G b)).1
    (asym_st (asym_X G a)).1 h1
  rw [stdPart_Xv, stdPart_Xv] at h2
  exact absurd (by exact_mod_cast h2) (not_le.mpr h)
theorem equitable_walks (G : SimpleGraph V) (f : V → ℤ)
    (hf : ∀ i i', f i = f i' → ∀ b : ℤ,
      (Finset.univ.filter fun j => G.Adj i j ∧ f j = b).card =
        (Finset.univ.filter fun j => G.Adj i' j ∧ f j = b).card) :
    ∀ k i i', f i = f i' → wc G k i = wc G k i' := by
  intro k
  induction k with
  | zero => intro i i' _; rfl
  | succ k ih =>
    intro i i' hi
    have key : ∀ b : ℤ, ∀ i, ∀ j0, f j0 = b →
        ∑ j ∈ Finset.univ.filter (fun j => f j = b), aE ℤ G i j * wc G k j =
          ((Finset.univ.filter fun j => G.Adj i j ∧ f j = b).card : ℤ) * wc G k j0 := by
      intro b i j0 h0
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : f j = b
      · rw [ih j j0 (hj.trans h0.symm)]
        by_cases hadj : G.Adj i j <;> simp [aE, hadj, hj]
      · simp [hj]
    have hsum : ∀ i, wc G (k + 1) i = ∑ b ∈ Finset.univ.image f,
        ∑ j ∈ Finset.univ.filter (fun j => f j = b), aE ℤ G i j * wc G k j := by
      intro i
      exact (Finset.sum_fiberwise_of_maps_to
        (fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j)) _).symm
    rw [hsum, hsum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hb
    rw [key b i j0 hj0, key b i' j0 hj0, hf i i' hi b]
end P64
open P64
end P63
open P63 P63.P64
namespace P85
variable {V : Type} [Fintype V]
theorem rigidity (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hinj : Function.Injective (xs G)) (B : V → V → ℝ)
    (hB : ∀ i, Hyperreal.omega * xs G i = 1 + ∑ j, (B i j : Hyperreal) * xs G j) :
    ¬ ∃ α β γ : Hyperreal, ∀ i,
      ∑ j, (B i j : Hyperreal) * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ :=
  (Fact.out : Recon.Statements.S_found_distinct_walks__walk_rigidity) V G hV (xs G) (xs_isWalkVec G) hinj B hB
end P85
open P85
namespace P86
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem pair_of_hyp (hn : 14 ≤ n) (G H : SimpleGraph (Fin n))
    (hw : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b) (hGH : Recon.Hypomorphic G H)
    (hni : ¬ Nonempty (G ≃g H)) : ∃ H' : SimpleGraph (Fin n), Pair G H' := by
  obtain ⟨σ, hσ⟩ := hGH
  refine ⟨H.comap σ, hn, fun v => Recon.Checked.L_kelly_weighted_counts.align G H σ hσ v, hw, ?_⟩
  rintro ⟨f⟩
  exact hni ⟨f.trans (SimpleGraph.Iso.comap σ H)⟩
theorem pair_xs (hP : Pair G H) : xs G = xs H := by
  funext v
  refine seqHom_congr n fun k hk => ?_
  have h3 : 3 ≤ n := by have := hP.1; omega
  exact congrFun (Recon.Checked.L_kelly_weighted_counts.xv_al h3 G H hP.2.1 (t := (k : ℝ))
    (by exact_mod_cast hk)) v
end P86
open P86
namespace P87
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (ad wr wr_zero wr_succ walks_al)
lemma wc_wr {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) :
    ((wc G k v : ℤ) : ℝ) = wr G k v := by
  induction k generalizing v with
  | zero => rw [wr_zero]; simp [wc]
  | succ k ih =>
    rw [wr_succ, wc, Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Int.cast_mul, ih, aE_intCast]; rfl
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
theorem pair_chg (hP : Pair G H) :
    (chg G H).Nonempty ∧ ∀ i j, dM G H i j ≠ 0 → i ∈ chg G H ∧ j ∈ chg G H := by
  have hm : ∀ i j, dM G H i j ≠ 0 → i ∈ chg G H := fun i j h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩
  refine ⟨?_, fun i j h => ⟨hm i j h, hm j i (by rwa [dM_symm])⟩⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h0 : ∀ i j, dM G H i j = 0 := fun i j => by
    by_contra h
    simpa [hne] using hm i j h
  have : G = H := by
    ext i j
    have h := h0 i j
    unfold dM aE at h
    by_cases h1 : G.Adj i j <;> by_cases h2 : H.Adj i j <;> simp [h1, h2] at h ⊢
  subst this
  exact hP.2.2.2 ⟨SimpleGraph.Iso.refl⟩
theorem class_two (hP : Pair G H) (P : Fin n → Prop) (hk : kerM G H (ind P)) (i : Fin n)
    (hi : i ∈ chg G H) (hPi : P i) : ∃ j ∈ chg G H, j ≠ i ∧ P j := by
  obtain ⟨k, hik⟩ := (Finset.mem_filter.mp hi).2
  have h := hk k
  by_contra hno
  push Not at hno
  rw [Finset.sum_eq_single i] at h
  · rw [dM_symm] at h
    exact hik (by simpa [ind, hPi] using h)
  · intro j _ hj
    by_cases hd : dM G H k j = 0
    · rw [hd, zero_mul]
    · simp [ind, hno j ((pair_chg hP).2 k j hd).2 hj]
  · intro h'
    exact absurd (Finset.mem_univ _) h'
end P87
open P87
namespace P88
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem pair_inj (hP : Pair G H) : Function.Injective (xs G) :=
  fun a b h => hP.2.2.1 a b (wc_eq_of_xs G a b h)
end P88
open P88
namespace P89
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
end P89
open P89
namespace P91
open Classical Polynomial
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric
  (extE extE_a extE_adj)
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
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
  refine hP.2.2.2 ⟨⟨p, fun {x y} => ?_⟩⟩
  by_cases hx : x = r
  · by_cases hy : y = r
    · rw [hx, hy]; simp
    · rw [hx, hp]; exact hr y hy
  · by_cases hy : y = r
    · rw [hy, hp, H.adj_comm, G.adj_comm]; exact hr x hx
    · exact hadj x y hx hy
theorem two_degrees (hP : Pair G H) (he : n ≤ (chg G H).card + 1) : 2 ≤ (dS G H).card := by
  by_contra hlt
  have hn := hP.1
  have h1 : (dS G H).card ≤ 1 := by omega
  rw [Finset.card_le_one] at h1
  obtain ⟨i0, hi0⟩ := (pair_chg hP).1
  have h2 : ∀ j ∈ chg G H, wc G 1 j = (G.degree i0 : ℤ) := fun j hj => by
    rw [wc_one]
    exact_mod_cast h1 _ (Finset.mem_image_of_mem _ hj) _ (Finset.mem_image_of_mem _ hi0)
  have h3 : (chg G H)ᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  rw [Finset.card_le_one] at h3
  by_cases hr : ∃ r, r ∉ chg G H
  · obtain ⟨r, hr⟩ := hr
    refine almost_regular_K5 hP r _ fun j hj => h2 j ?_
    by_contra hjS
    exact hj (h3 j (Finset.mem_compl.mpr hjS) r (Finset.mem_compl.mpr hr))
  · push Not at hr
    exact almost_regular_K5 hP i0 _ fun j _ => h2 j (hr j)
end P91
open P91
namespace P93
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (IsInd)
lemma finsum_emb' {R : Type*} [AddCommMonoid R] {V W : Type} [Fintype V] [Fintype W]
    (F : SimpleGraph W) (G : SimpleGraph V) (f : (W → V) → R) :
    ∑ᶠ φ : F ↪g G, f φ = ∑ φ : W → V, if IsInd F G φ then f φ else 0 := by
  let E : (F ↪g G) ≃ {φ : W → V // IsInd F G φ} :=
    { toFun := fun φ => ⟨φ, φ.injective, fun _ _ => φ.map_rel_iff⟩
      invFun := fun φ => ⟨⟨φ.1, φ.2.1⟩, fun {a b} => φ.2.2 a b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv E.symm, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  exact (Finset.sum_subtype (p := IsInd F G) _ (fun φ => by simp) f).symm
def mtype {V W : Type} (X : SimpleGraph V) (φ : W → V) : (W → W → Prop) × (W → W → Prop) :=
  (fun a b => φ a = φ b, fun a b => X.Adj (φ a) (φ b))
lemma sum_mtype {R : Type*} [AddCommMonoid R] {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
    (Q : SimpleGraph U) (X : SimpleGraph V) (p : W → U) (hp : Function.Surjective p)
    (g : (W → V) → R) :
    ∑ φ ∈ Finset.univ.filter (fun φ => mtype X φ = mtype Q p), g φ
      = ∑ ψ : U → V, if IsInd Q X ψ then g (ψ ∘ p) else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun ψ _ => ψ ∘ p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ψ hψ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · funext a b
      exact propext h1.eq_iff
    · funext a b
      exact propext (h2 _ _)
  · intro ψ _ ψ' _ h
    exact hp.injective_comp_right h
  · intro φ hφ
    have h := (Finset.mem_filter.mp hφ).2
    have h1 : ∀ a b, φ a = φ b ↔ p a = p b := fun a b =>
      iff_of_eq (congrFun (congrFun (congrArg Prod.fst h) a) b)
    have h2 : ∀ a b, X.Adj (φ a) (φ b) ↔ Q.Adj (p a) (p b) := fun a b =>
      iff_of_eq (congrFun (congrFun (congrArg Prod.snd h) a) b)
    have hs : ∀ a, φ (Function.surjInv hp (p a)) = φ a := fun a =>
      (h1 _ _).mpr (Function.surjInv_eq hp _)
    refine ⟨fun y => φ (Function.surjInv hp y), ?_, funext hs⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y z hyz => ?_, fun y z => ?_⟩
    · have := (h1 _ _).mp hyz
      rwa [Function.surjInv_eq hp, Function.surjInv_eq hp] at this
    · rw [h2, Function.surjInv_eq hp, Function.surjInv_eq hp]
lemma type_al {n : ℕ} (hn : 3 ≤ n) {G H : SimpleGraph (Fin n)} (hGH : Recon.Hypomorphic G H)
    {W : Type} [Fintype W] (e : W → ℕ) (he : ∀ a, 1 ≤ e a) (hlt : ∑ a, e a < n)
    (Y : SimpleGraph (Fin n)) (φ₀ : W → Fin n) :
    ∑ φ ∈ Finset.univ.filter (fun φ => mtype G φ = mtype Y φ₀), ∏ a, xs G (φ a) ^ e a
      = ∑ φ ∈ Finset.univ.filter (fun φ => mtype H φ = mtype Y φ₀), ∏ a, xs H (φ a) ^ e a := by
  let p : W → Set.range φ₀ := Set.rangeFactorization φ₀
  have hp : Function.Surjective p := Set.rangeFactorization_surjective
  let Q : SimpleGraph (Set.range φ₀) := Y.induce (Set.range φ₀)
  have ht : mtype Y φ₀ = mtype Q p := by
    refine Prod.ext ?_ ?_
    · funext a b
      exact propext (Subtype.ext_iff (a1 := p a) (a2 := p b)).symm
    · rfl
  let e' : Set.range φ₀ → ℕ := fun y => ∑ a ∈ Finset.univ.filter (fun a => p a = y), e a
  have hsum : ∑ y, e' y = ∑ a, e a := Finset.sum_fiberwise _ _ _
  have he' : ∀ y, 1 ≤ e' y := fun y => by
    obtain ⟨a, ha⟩ := hp y
    exact (he a).trans (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))
  have hprod : ∀ (z : Fin n → Hyperreal) (ψ : Set.range φ₀ → Fin n),
      ∏ a, z ((ψ ∘ p) a) ^ e a = ∏ y, z (ψ y) ^ e' y := by
    intro z ψ
    rw [← Finset.prod_fiberwise Finset.univ p]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← (Finset.mem_filter.mp ha).2]; rfl
  have key := xs_weighted_kelly hn G H hGH Q e' he' (by rw [hsum]; exact hlt)
  rw [finsum_emb' Q G fun ψ => ∏ y, xs G (ψ y) ^ e' y,
    finsum_emb' Q H fun ψ => ∏ y, xs H (ψ y) ^ e' y] at key
  rw [ht, sum_mtype Q G p hp, sum_mtype Q H p hp]
  simp only [hprod]
  exact key
lemma hom_by_type {n : ℕ} {W : Type} [Fintype W] (F : SimpleGraph W) (X : SimpleGraph (Fin n))
    (f : (W → Fin n) → Hyperreal) :
    (∑ φ : W → Fin n, if (∀ a b, F.Adj a b → X.Adj (φ a) (φ b)) then f φ else 0)
      = ∑ τ : (W → W → Prop) × (W → W → Prop), if (∀ a b, F.Adj a b → τ.2 a b) then
          ∑ φ ∈ Finset.univ.filter (fun φ => mtype X φ = τ), f φ else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ (mtype X)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun φ hφ => ite_eq_left ?_
    rw [← (Finset.mem_filter.mp hφ).2] at h
    exact h
  · refine Finset.sum_eq_zero fun φ hφ => ite_eq_right ?_
    rw [← (Finset.mem_filter.mp hφ).2] at h
    exact h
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
end P93
open P93
namespace P95
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (ext cons sum_cons)
noncomputable def rhom {n : ℕ} (X : SimpleGraph (Fin n)) {W : Type} [Fintype W]
    (F : SimpleGraph W) (J : Finset W) (e : W → ℕ) (r : ℕ) (i : Fin n) : Hyperreal :=
  xs X i ^ r * ∑ φ : W → Fin n,
    if (∀ a b, F.Adj a b → X.Adj (φ a) (φ b)) ∧ ∀ a ∈ J, X.Adj i (φ a) then
      ∏ a, xs X (φ a) ^ e a else 0
def Gen {n : ℕ} (G H : SimpleGraph (Fin n)) (d : ℕ) :
    Set ((Fin n → Hyperreal) × (Fin n → Hyperreal)) :=
  {p | ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W) (J : Finset W) (e : W → ℕ) (r : ℕ),
    (∀ a, 1 ≤ e a) ∧ ∑ a, e a + r ≤ d ∧ p = (rhom G F J e r, rhom H F J e r)}
lemma hom_ext {V W : Type} (F : SimpleGraph W) (J : Finset W) (X : SimpleGraph V) (φ : W → V)
    (i : V) : (∀ a b, (ext F J).Adj a b → X.Adj (cons φ i a) (cons φ i b)) ↔
      (∀ a b, F.Adj a b → X.Adj (φ a) (φ b)) ∧ ∀ a ∈ J, X.Adj i (φ a) := by
  constructor
  · intro h
    exact ⟨fun a b hab => h (some a) (some b) hab, fun a ha => h none (some a) ha⟩
  · rintro ⟨h1, h2⟩ a b hab
    match a, b, hab with
    | some a, some b, hab => exact h1 a b hab
    | some a, none, hab => exact (h2 a hab).symm
    | none, some b, hab => exact h2 b hab
lemma root_in {n : ℕ} (X : SimpleGraph (Fin n)) {W : Type} [Fintype W] (F : SimpleGraph W)
    (J : Finset W) (e : W → ℕ) (r : ℕ) (P : Fin n → Prop) :
    (∑ ψ : Option W → Fin n, if (∀ a b, (ext F J).Adj a b → X.Adj (ψ a) (ψ b)) ∧ P (ψ none) then
        ∏ a, xs X (ψ a) ^ (a.elim (r + 1) e : ℕ) else 0)
      = ∑ i, if P i then xs X i * rhom X F J e r i else 0 := by
  rw [sum_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : ∀ φ : W → Fin n, cons φ i none = i := fun _ => rfl
  have h1 : ∀ φ : W → Fin n, ∏ a, xs X (cons φ i a) ^ (a.elim (r + 1) e : ℕ)
      = xs X i ^ (r + 1) * ∏ a, xs X (φ a) ^ e a := fun φ => by
    rw [Fintype.prod_option]; rfl
  simp only [hom_ext, h0, h1]
  by_cases hi : P i
  · simp only [hi, and_true, ite_true, rhom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    split_ifs
    · rw [pow_succ]; ring
    · simp
  · simp [hi]
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma Gen.mono {d e : ℕ} (h : d ≤ e) : Gen G H d ⊆ Gen G H e := by
  rintro p ⟨W, i, F, J, w, r, h1, h2, h3⟩
  exact ⟨W, i, F, J, w, r, h1, h2.trans h, h3⟩
lemma ite_mul_ite' (A B : Prop) [Decidable A] [Decidable B] [Decidable (A ∧ B)]
    (a b : Hyperreal) :
    (if A then a else 0) * (if B then b else 0) = if A ∧ B then a * b else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
lemma rhom_mul (X : SimpleGraph (Fin n)) {W U : Type} [Fintype W] [Fintype U]
    (F : SimpleGraph W) (J : Finset W) (e : W → ℕ) (r : ℕ)
    (F' : SimpleGraph U) (J' : Finset U) (e' : U → ℕ) (r' : ℕ) :
    rhom X F J e r * rhom X F' J' e' r'
      = rhom X (F ⊕g F') (J.disjSum J') (Sum.elim e e') (r + r') := by
  funext i
  simp only [Pi.mul_apply, rhom]
  rw [mul_mul_mul_comm, ← pow_add]
  congr 1
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.sumArrowEquivProdArrow W U _).sum_comp]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ψ _ => ?_
  have hc : ((∀ a b, (F ⊕g F').Adj a b → X.Adj (ψ a) (ψ b)) ∧
      ∀ a ∈ J.disjSum J', X.Adj i (ψ a)) ↔
      ((∀ a b, F.Adj a b → X.Adj (ψ (.inl a)) (ψ (.inl b))) ∧ ∀ a ∈ J, X.Adj i (ψ (.inl a))) ∧
      ((∀ a b, F'.Adj a b → X.Adj (ψ (.inr a)) (ψ (.inr b))) ∧
        ∀ a ∈ J', X.Adj i (ψ (.inr a))) := by
    simp only [Sum.forall, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      SimpleGraph.sum_adj]
    simp
    tauto
  rw [ite_cond_congr (propext hc), Fintype.prod_sum_type]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl,
    Sum.elim_inr]
  exact ite_mul_ite' _ _ _ _
lemma Gen.mul {d e : ℕ} {p q : (Fin n → Hyperreal) × (Fin n → Hyperreal)}
    (hp : p ∈ Gen G H d) (hq : q ∈ Gen G H e) : p * q ∈ Gen G H (d + e) := by
  obtain ⟨W, _, F, J, w, r, h1, h2, rfl⟩ := hp
  obtain ⟨U, _, F', J', w', r', h1', h2', rfl⟩ := hq
  refine ⟨W ⊕ U, inferInstance, F ⊕g F', J.disjSum J', Sum.elim w w', r + r', ?_, ?_, ?_⟩
  · rintro (a | a)
    · exact h1 a
    · exact h1' a
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    omega
  · rw [Prod.mk_mul_mk, rhom_mul, rhom_mul]
noncomputable def adjL (G H : SimpleGraph (Fin n)) :
    ((Fin n → Hyperreal) × (Fin n → Hyperreal)) →ₗ[Hyperreal]
      ((Fin n → Hyperreal) × (Fin n → Hyperreal)) where
  toFun p := (fun i => ∑ j, aE Hyperreal G i j * (xs G j * p.1 j),
    fun i => ∑ j, aE Hyperreal H i j * (xs H j * p.2 j))
  map_add' p q := by
    ext i <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun j _ => by ring
lemma rhom_adj (X : SimpleGraph (Fin n)) {W : Type} [Fintype W]
    (F : SimpleGraph W) (J : Finset W) (e : W → ℕ) (r : ℕ) :
    (fun i => ∑ j, aE Hyperreal X i j * (xs X j * rhom X F J e r j))
      = rhom X (ext F J) {none} (fun a => a.elim (r + 1) e) 0 := by
  funext i
  have h := root_in X F J e r (fun j => X.Adj i j)
  simp only [rhom, pow_zero, one_mul, Finset.mem_singleton, forall_eq]
  refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl))
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold aE rhom
  split_ifs <;> simp
lemma Gen.adj {d : ℕ} {p : (Fin n → Hyperreal) × (Fin n → Hyperreal)} (hp : p ∈ Gen G H d) :
    adjL G H p ∈ Gen G H (d + 1) := by
  obtain ⟨W, _, F, J, w, r, h1, h2, rfl⟩ := hp
  refine ⟨Option W, inferInstance, ext F J, {none}, fun a => a.elim (r + 1) w, 0, ?_, ?_, ?_⟩
  · rintro (_ | a)
    · exact Nat.succ_le_succ (Nat.zero_le r)
    · exact h1 a
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    omega
  · rw [← rhom_adj, ← rhom_adj]; rfl
lemma Gen.root (r : ℕ) : ((fun i => xs G i ^ r, fun i => xs H i ^ r) :
    (Fin n → Hyperreal) × (Fin n → Hyperreal)) ∈ Gen G H r := by
  refine ⟨Empty, inferInstance, ⊥, ∅, fun _ => 1, r, fun _ => le_rfl, by simp, ?_⟩
  ext i <;> simp [rhom]
lemma prof_span {d : ℕ} {u u' : Fin n → Hyperreal} (h : Prof G H d u u') :
    (u, u') ∈ Submodule.span Hyperreal (Gen G H d) := by
  have hmul : ∀ (d e : ℕ) (p q : (Fin n → Hyperreal) × (Fin n → Hyperreal)),
      p ∈ Submodule.span Hyperreal (Gen G H d) → q ∈ Submodule.span Hyperreal (Gen G H e) →
      p * q ∈ Submodule.span Hyperreal (Gen G H (d + e)) := by
    intro d e p q hp hq
    have h1 := Submodule.mul_mem_mul hp hq
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Gen.mul ha hb
  refine h (fun d u u' => (u, u') ∈ Submodule.span Hyperreal (Gen G H d)) ?_ ?_ ?_ ?_ ?_ ?_
  · have := Gen.root (G := G) (H := H) 0
    simp only [pow_zero] at this
    exact Submodule.subset_span this
  · intro d u u' hu
    have := Gen.root (G := G) (H := H) 1
    simp only [pow_one] at this
    rw [add_comm]
    exact hmul 1 d _ _ (Submodule.subset_span this) hu
  · intro d e u u' v v' hu hv
    exact hmul d e _ _ hu hv
  · intro d u u' hu
    have h1 : adjL G H (u, u') ∈ (Submodule.span Hyperreal (Gen G H d)).map (adjL G H) :=
      Submodule.mem_map_of_mem hu
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨a, ha, rfl⟩
    exact Gen.adj ha
  · intro d u u' v v' c hu hv
    exact Submodule.add_mem _ hu (Submodule.smul_mem _ c hv)
  · intro d e u u' hde hu
    exact Submodule.span_mono (Gen.mono hde) hu
noncomputable def totL (G H : SimpleGraph (Fin n)) :
    ((Fin n → Hyperreal) × (Fin n → Hyperreal)) →ₗ[Hyperreal] Hyperreal where
  toFun p := ∑ i, xs G i * p.1 i - ∑ i, xs H i * p.2 i
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
lemma rhom_total (X : SimpleGraph (Fin n)) {W : Type} [Fintype W]
    (F : SimpleGraph W) (J : Finset W) (e : W → ℕ) (r : ℕ) :
    ∑ i, xs X i * rhom X F J e r i
      = ∑ ψ : Option W → Fin n, if (∀ a b, (ext F J).Adj a b → X.Adj (ψ a) (ψ b)) then
          ∏ a, xs X (ψ a) ^ (a.elim (r + 1) e : ℕ) else 0 := by
  have h := root_in X F J e r (fun _ => True)
  simp only [and_true, ite_true] at h
  exact h.symm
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
end P95
open P95
namespace P97
open Classical Polynomial
open Recon.Checked.L_kelly_weighted_counts (IsInd ad ad_symm deg_al xv xv_al xv_pos gp gp_eval
  gp_al indSum out)
lemma gp_edge {n : ℕ} (X : SimpleGraph (Fin n)) (x : Fin n → ℝ) (c : ℝ) :
    (gp (⊤ : SimpleGraph (Fin 2)) X x).eval c
      = ∑ a, ∑ b, ad X a b * (x a * x b * ∏ l ∈ (Finset.univ.erase a).erase b, (1 + x l * c)) := by
  rw [gp_eval, indSum, ← Fintype.sum_prod_type', ← (finTwoArrowEquiv (Fin n)).sum_comp]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun φ _ => ?_
  have h1 : IsInd (⊤ : SimpleGraph (Fin 2)) X φ ↔ X.Adj (φ 0) (φ 1) := by
    constructor
    · intro h
      exact (h.2 0 1).mpr (by simp)
    · intro h
      refine ⟨fun a b hab => ?_, fun a b => ?_⟩
      · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h.ne | exact absurd hab h.ne'
      · fin_cases a <;> fin_cases b <;> simp [h, h.symm]
  have h2 : out φ = (Finset.univ.erase (φ 0)).erase (φ 1) := by
    ext l
    simp only [out, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Set.mem_range,
      Fin.exists_fin_two, not_or, and_true]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun e => h' e.symm, fun e => h e.symm⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun e => h' e.symm, fun e => h e.symm⟩
  change _ = ad X (φ 0) (φ 1) * (x (φ 0) * x (φ 1) *
    ∏ l ∈ (Finset.univ.erase (φ 0)).erase (φ 1), (1 + x l * c))
  rw [← h2, Fin.prod_univ_two]
  by_cases h : X.Adj (φ 0) (φ 1)
  · rw [ite_eq_left (h1.mpr h), ad, ite_eq_left h, one_mul]
  · rw [ite_eq_right (fun h' => h (h1.mp h')), ad, ite_eq_right h, zero_mul]
lemma cross_sum {ι : Type} [Fintype ι] (T : ι → ι → ℝ) (i : ι) (hs : ∀ a b, T a b = T b a)
    (hd : T i i = 0) (h0 : ∀ a b, a ≠ i → b ≠ i → T a b = 0) (h : ∑ a, ∑ b, T a b = 0) :
    ∑ b, T i b = 0 := by
  have h1 : ∀ a, a ≠ i → ∑ b, T a b = T i a := fun a ha => by
    rw [Finset.sum_eq_single i (fun b _ hb => h0 a b ha hb) (fun h => absurd (Finset.mem_univ _) h),
      hs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  rw [Finset.sum_congr rfl fun a ha => h1 a (Finset.ne_of_mem_erase ha)] at h
  have h2 := Finset.add_sum_erase Finset.univ (fun a => T i a) (Finset.mem_univ i)
  simp only [hd, zero_add] at h2
  rw [h2] at h
  linarith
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
lemma dM_germ (G H : SimpleGraph (Fin n)) (i j : Fin n) :
    (dM G H i j : Hyperreal) = seqHom (fun _ => ad G i j - ad H i j) := by
  rw [dM, Int.cast_sub, aE_intCast, aE_intCast, aE_hyper, aE_hyper, ← map_sub]
  rfl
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
theorem recip (hP : Pair G H) (i : Fin n) :
    ∑ j, (dM G H i j : Hyperreal) / (xs G i - xs G j) = 0 := by
  have hne : ∀ j, j ≠ i → xs G i - xs G j ≠ 0 := fun j hj =>
    sub_ne_zero.mpr fun h => hj (pair_inj hP h).symm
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
  have h2 := recip_cleared hP i
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_sub_distrib, dM_row hP,
    sub_zero, ← Finset.mul_sum] at h2
  exact ((mul_eq_zero.mp h2).resolve_left hD |> mul_eq_zero.mp).resolve_left (xs_pos G i).ne'
end P97
open P97
namespace P98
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
theorem cprof_one (G H : SimpleGraph (Fin n)) : CProf G H 0 (fun _ => 1) := Prof.one G H
theorem cprof_mulx (hP : Pair G H) {d : ℕ} {W : Fin n → Hyperreal} (h : CProf G H d W) :
    CProf G H (d + 1) (fun i => xs G i * W i) := by
  have h1 := Prof.mulx h
  rwa [← pair_xs hP] at h1
theorem cprof_mul {d e : ℕ} {U W : Fin n → Hyperreal} (hU : CProf G H d U)
    (hW : CProf G H e W) : CProf G H (d + e) (fun i => U i * W i) := Prof.mul hU hW
theorem cprof_lin {d : ℕ} {U W : Fin n → Hyperreal} (hU : CProf G H d U) (hW : CProf G H d W)
    (c : Hyperreal) : CProf G H d (fun i => U i + c * W i) := Prof.lin hU hW c
theorem cprof_mono {d e : ℕ} {U : Fin n → Hyperreal} (hU : CProf G H d U) (hde : d ≤ e) :
    CProf G H e U := Prof.mono hU hde
end P98
open P98
namespace P99
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma vander_BP {F : Type*} [Field F] {ι : Type} (T : Finset ι) (u c : ι → F)
    (hu : Function.Injective u) (h : ∀ a < T.card, ∑ j ∈ T, c j * u j ^ a = 0) :
    ∀ j ∈ T, c j = 0 := by
  intro i hi
  set P : Polynomial F := ∏ k ∈ T.erase i, (X - C (u k)) with hP
  have hd : P.natDegree < T.card := by
    rw [hP, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_lt_of_mem hi
  have h1 : ∑ j ∈ T, c j * P.eval (u j) = 0 := by
    simp only [eval_eq_sum_range' hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have h2 := h a (Finset.mem_range.mp ha)
    calc ∑ j ∈ T, c j * (P.coeff a * u j ^ a) = P.coeff a * ∑ j ∈ T, c j * u j ^ a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  rw [Finset.sum_eq_single i] at h1
  · refine (mul_eq_zero.mp h1).resolve_right ?_
    rw [hP, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hk (hu h).symm
  · intro j hj hji
    rw [hP, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩), mul_zero]
    simp
  · exact fun h => absurd hi h
lemma exists_BP (hP : Pair G H) : ∃ a < (chg G H).card, mxp G H a ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ := (pair_chg hP).1
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  have h := vander_BP (chg G H) (xs G) (fun j => (dM G H i j : Hyperreal)) (pair_inj hP)
    (fun a ha => by
      have h1 := congrFun (hno a ha) i
      simp only [mxp, Pi.zero_apply] at h1
      rw [← h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have : dM G H i k = 0 := by
        by_contra hne; exact hk ((pair_chg hP).2 i k hne).2
      rw [this]; simp) j ((pair_chg hP).2 i j hj).2
  exact hj (by exact_mod_cast h)
theorem pIdx_spec (hP : Pair G H) :
    mxp G H (pIdx G H) ≠ 0 ∧ ∀ a, a < pIdx G H → mxp G H a = 0 := by
  obtain ⟨a, _, ha⟩ := exists_BP hP
  refine ⟨Nat.sInf_mem (s := {a | mxp G H a ≠ 0}) ⟨a, ha⟩, fun b hb => ?_⟩
  by_contra hne
  exact Nat.notMem_of_lt_sInf hb hne
theorem pIdx_bounds (hP : Pair G H) : 2 ≤ pIdx G H ∧ pIdx G H + 1 ≤ (chg G H).card := by
  obtain ⟨a, ha, hne⟩ := exists_BP hP
  have h1 : pIdx G H ≤ a := Nat.sInf_le hne
  have h2 := (pIdx_spec hP).1
  have h3 := pair_mxp_low hP
  refine ⟨?_, by omega⟩
  by_contra hlt
  have : pIdx G H = 0 ∨ pIdx G H = 1 := by omega
  rcases this with h | h
  · rw [h] at h2; exact h2 h3.1
  · rw [h] at h2; exact h2 h3.2
lemma cprof_pow_BP (hP : Pair G H) (a : ℕ) : CProf G H a (fun i => xs G i ^ a) := by
  induction a with
  | zero => simpa using cprof_one G H
  | succ a ih => simpa only [pow_succ'] using cprof_mulx hP ih
lemma comm_BP (f g : Fin n → Hyperreal) :
    ∑ i, ∑ j, f i * (dM G H i j : Hyperreal) * g j =
      ∑ j, g j * ∑ i, (dM G H j i : Hyperreal) * f i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dM_symm G H i j]; ring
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
lemma off_BP (hP : Pair G H) (a : ℕ) (i : Fin n) (hi : i ∉ chg G H) : mxp G H a i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have : dM G H i j = 0 := by
    by_contra hne; exact hi ((pair_chg hP).2 i j hne).1
  rw [this]; simp
theorem p_ge (hP : Pair G H) : n + (dS G H).card ≤ pIdx G H + (chg G H).card := by
  obtain ⟨_, hp⟩ := pIdx_bounds hP
  have hS : (chg G H).card ≤ n := by
    simpa using Finset.card_le_univ (chg G H)
  set p := pIdx G H with hpd
  have hsub : ∀ f : Fin n → Hyperreal, (∀ i, i ∉ chg G H → f i = 0) →
      ∑ i : {i // i ∈ chg G H}, f i = ∑ i, f i := fun f hf => by
    rw [Finset.sum_coe_sort (chg G H) f]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i hi
  have h := sign_test_classes (ι := {i // i ∈ chg G H}) (fun i => xs G i)
    (fun a b hab => Subtype.ext (pair_inj hP hab)) (fun i => mxp G H p i)
    (fun h0 => (pIdx_spec hP).1 (by
      funext i
      by_cases hi : i ∈ chg G H
      · exact congrFun h0 ⟨i, hi⟩
      · exact off_BP hP p i hi)) (n - 1 - p)
    (fun j hj => by
      rw [hsub (fun i => mxp G H p i * xs G i ^ j) fun i hi => by rw [off_BP hP p i hi, zero_mul],
        ← pow_form hP j p (by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mxp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring)
    (fun i => (G.degree i : ℤ))
    (fun i i' hi => xs_lt_of_degree_lt G i i' (by exact_mod_cast hi))
    (fun b => by
      rw [Finset.sum_filter,
        hsub (fun i => if (G.degree i : ℤ) = b then mxp G H p i else 0) fun i hi => by
          rw [off_BP hP p i hi, ite_self]]
      have h1 : ∀ i, (if (G.degree i : ℤ) = b then mxp G H p i else 0) =
          ∑ j, (if (G.degree i : ℤ) = b then 1 else 0) * (dM G H i j : Hyperreal) * xs G j ^ p := by
        intro i
        split_ifs
        · simp [mxp]
        · simp
      simp only [h1]
      rw [comm_BP (fun i => if (G.degree i : ℤ) = b then (1 : Hyperreal) else 0)
        fun j => xs G j ^ p]
      refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
      by_cases hb : 0 ≤ b
      · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hb
        have h2 := congrArg (Int.cast : ℤ → Hyperreal) (deg_balance hP c j)
        rw [Int.cast_sum, Int.cast_zero] at h2
        refine Eq.trans ?_ h2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Int.cast_mul, ind]
        simp
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_eq_right (by omega), mul_zero])
  have h2 : (Finset.univ.image fun i : {i // i ∈ chg G H} => (G.degree i : ℤ)).card =
      (dS G H).card := by
    rw [dS, ← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))]
    congr 1
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_and_eq_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  rw [h2, Fintype.card_coe] at h
  omega
lemma asym_Xpow_BP (G : SimpleGraph (Fin n)) (a : ℕ) (i : Fin n) :
    Asym (Xv G i ^ a) (Xf G i ^ a) := by
  induction a with
  | zero => simpa using asym_C 1
  | succ a ih => rw [pow_succ, pow_succ]; exact asym_mul ih (asym_X G i)
lemma asym_sum_BP {ι : Type} (s : Finset ι) (z : ι → Hyperreal) (f : ι → PowerSeries ℝ)
    (h : ∀ i, Asym (z i) (f i)) : Asym (∑ i ∈ s, z i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using asym_C 0
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact asym_add (h i) ih
lemma coeff_Xf_BP (G : SimpleGraph (Fin n)) (a k : ℕ) (i : Fin n) :
    PowerSeries.coeff k (Xf G i ^ a) = (Xc G a k i : ℝ) := by
  induction a generalizing k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, Xc]
    split_ifs <;> simp
  | succ a ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Xc,
      Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, Int.cast_mul, Xf, PowerSeries.coeff_mk]
lemma M_Xv_BP (hP : Pair G H) (a : ℕ) (ha : a < pIdx G H) (i : Fin n) :
    ∑ j, (dM G H i j : Hyperreal) * Xv G j ^ a = 0 := by
  have h1 : ∀ j, (dM G H i j : Hyperreal) * Xv G j ^ a =
      ∑ m ∈ Finset.range (a + 1), (Hyperreal.omega ^ 2) ^ m * (-Hyperreal.omega) ^ (a - m) *
        (a.choose m : Hyperreal) * ((dM G H i j : Hyperreal) * xs G j ^ m) := by
    intro j
    rw [Xv, sub_eq_add_neg, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [← Finset.mul_sum]
  have h2 := congrFun ((pIdx_spec hP).2 m (by have := Finset.mem_range.mp hm; omega)) i
  simp only [mxp, Pi.zero_apply] at h2
  rw [h2, mul_zero]
theorem M_Xc (hP : Pair G H) (a : ℕ) (ha : a < pIdx G H) (k : ℕ) : kerM G H (Xc G a k) := by
  intro i
  have h1 := asym_sum_BP Finset.univ (fun j => (dM G H i j : Hyperreal) * Xv G j ^ a)
    (fun j => PowerSeries.C (dM G H i j : ℝ) * Xf G j ^ a) fun j => by
      have := asym_mul (asym_C (dM G H i j : ℝ)) (asym_Xpow_BP G a j)
      rwa [coe_intCast_hyper] at this
  rw [M_Xv_BP hP a ha i] at h1
  have h2 := congrArg (PowerSeries.coeff k) (asym_zero h1)
  rw [map_sum, map_zero] at h2
  simp only [PowerSeries.coeff_C_mul, coeff_Xf_BP] at h2
  exact_mod_cast h2
end P99
open P99
namespace P102
open Classical Polynomial
lemma mom_poly_B41a {F : Type*} [Field F] {ι : Type} [Fintype ι] (u w : ι → F) (k : ℕ)
    (h : ∀ j < k, ∑ i, w i * u i ^ j = 0) (P : Polynomial F) (hP : P.natDegree < k) :
    ∑ i, w i * P.eval (u i) = 0 := by
  simp only [eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 := h j (by have := Finset.mem_range.mp hj; omega)
  calc ∑ i, w i * (P.coeff j * u i ^ j) = P.coeff j * ∑ i, w i * u i ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h1, mul_zero]
lemma scale_B41a (α β : Hyperreal) (h : α ≠ 0 ∨ β ≠ 0) :
    ∃ κ : Hyperreal, κ ≠ 0 ∧ 0 ≤ ArchimedeanClass.mk (κ * α) ∧ 0 ≤ ArchimedeanClass.mk (κ * β) ∧
      (ArchimedeanClass.stdPart (κ * α) = 1 ∨ ArchimedeanClass.stdPart (κ * β) = 1) := by
  have key : ∀ a b : Hyperreal, |b| ≤ |a| → a ≠ 0 → 0 ≤ ArchimedeanClass.mk (a⁻¹ * b) := by
    intro a b hab ha
    have h1 : |a⁻¹ * b| ≤ |(1 : Hyperreal)| := by
      rw [abs_mul, abs_inv, abs_one, inv_mul_le_iff₀ (abs_pos.mpr ha), mul_one]
      exact hab
    simpa using ArchimedeanClass.mk_le_mk_of_abs h1
  rcases le_total |β| |α| with hle | hle
  · have ha : α ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hle
      rcases h with h | h
      · exact h rfl
      · exact h (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    refine ⟨α⁻¹, inv_ne_zero ha, ?_, key α β hle ha, Or.inl ?_⟩
    · rw [inv_mul_cancel₀ ha]; simp
    · rw [inv_mul_cancel₀ ha, ArchimedeanClass.stdPart_one]
  · have hb : β ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hle
      rcases h with h | h
      · exact h (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
      · exact h rfl
    refine ⟨β⁻¹, inv_ne_zero hb, key β α hle hb, ?_, Or.inr ?_⟩
    · rw [inv_mul_cancel₀ hb]; simp
    · rw [inv_mul_cancel₀ hb, ArchimedeanClass.stdPart_one]
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma Xinj_B41a (hP : Pair G H) : Function.Injective (Xv G) := by
  intro a b h
  refine pair_inj hP ?_
  unfold Xv at h
  exact mul_left_cancel₀ (pow_ne_zero 2 Hyperreal.omega_ne_zero) (sub_left_inj.mp h)
lemma ker_mxp_B41a (g : Fin n → ℤ) (hg : kerM G H g) (a : ℕ) :
    ∑ i, (g i : Hyperreal) * mxp G H a i = 0 := by
  simp only [mxp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : (((∑ i, dM G H j i * g i : ℤ)) : Hyperreal) = 0 := by rw [hg j]; simp
  push_cast at h1
  calc ∑ i, (g i : Hyperreal) * ((dM G H i j : Hyperreal) * xs G j ^ a)
      = (∑ i, (dM G H j i : Hyperreal) * (g i : Hyperreal)) * xs G j ^ a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [dM_symm G H i j]; ring
    _ = 0 := by rw [h1, zero_mul]
lemma shape_B41a (hP : Pair G H) (h2 : pIdx G H = 2) :
    chg G H = Finset.univ ∧ (dS G H).card = 2 := by
  have h3 := p_ge hP
  have h4 : 1 ≤ (dS G H).card := Finset.card_pos.mpr ((pair_chg hP).1.image _)
  have h5 : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h6 := two_degrees hP (by omega)
  refine ⟨Finset.eq_univ_of_card _ ?_, by omega⟩
  rw [Fintype.card_fin]; omega
theorem lem41_lin (hP : Pair G H) (h2 : pIdx G H = 2) :
    ∃ c lam : Hyperreal, c ≠ 0 ∧ 0 ≤ ArchimedeanClass.mk lam ∧
      (∀ i, ArchimedeanClass.stdPart lam ≠ (G.degree i : ℝ)) ∧
      ∀ i, (∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j)) * mxp G H 2 i = c * (Xv G i - lam) := by
  obtain ⟨hS, hD⟩ := shape_B41a hP h2
  have hn := hP.1
  have hX := Xinj_B41a hP
  obtain ⟨du, dw, huw, hdS⟩ := Finset.card_eq_two.mp hD
  have hdeg : ∀ i, G.degree i = du ∨ G.degree i = dw := fun i => by
    have : G.degree i ∈ dS G H := Finset.mem_image_of_mem _ (by rw [hS]; exact Finset.mem_univ i)
    simpa [hdS] using this
  have hmul : ∀ d ∈ dS G H, 2 ≤ (Finset.univ.filter fun i => G.degree i = d).card := by
    intro d hd
    obtain ⟨i, hi, hid⟩ := Finset.mem_image.mp hd
    obtain ⟨j, _, hji, hj⟩ := class_two hP _ (deg_balance hP d) i hi hid
    exact Finset.one_lt_card.mpr ⟨i, by simpa using hid, j, by simpa using hj, hji.symm⟩
  have ha2 := hmul du (by simp [hdS])
  have hb2 := hmul dw (by simp [hdS])
  have hmom : ∀ j < n - 2, ∑ i, mxp G H 2 i * xs G i ^ j = 0 := fun j hj => by
    rw [← pow_form hP j 2 (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mxp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hmomX : ∀ j < n - 2, ∑ i, mxp G H 2 i * Xv G i ^ j = 0 := fun j hj => by
    have h1 := mom_poly_B41a (xs G) (mxp G H 2) (n - 2) hmom
      ((C (Hyperreal.omega ^ 2) * X + C (-Hyperreal.omega)) ^ j) (by
        refine lt_of_le_of_lt (natDegree_pow_le.trans
          (Nat.mul_le_mul_left j natDegree_linear_le)) (by omega))
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, Xv]
    ring
  obtain ⟨L, hL0, hL2⟩ := interp_moments (Xv G) hX (mxp G H 2) (n - 2) hmomX
  have hL1 : ∀ i, L.eval (Xv G i) =
      mxp G H 2 i * ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j) := fun i => by convert hL0 i
  rw [Fintype.card_fin] at hL2
  have hLdeg : L.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr fun d hd => hL2 d (by omega)
  obtain ⟨α, β, hLab⟩ : ∃ α β, L = C α * X + C β := ⟨_, _, eq_X_add_C_of_natDegree_le_one hLdeg⟩
  have hev : ∀ i, L.eval (Xv G i) = α * Xv G i + β := fun i => by rw [hLab]; simp
  have hprod : ∀ i, ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hX h).symm
  have hab : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine (pIdx_spec hP).1 ?_
    rw [h2]
    funext i
    have h3 := hL1 i
    rw [hev, hcon.1, hcon.2, zero_mul, zero_add] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_right (hprod i)
  obtain ⟨κ, hκ0, hα, hβ, hone⟩ := scale_B41a α β hab
  have hfin : ∀ i, 0 ≤ ArchimedeanClass.mk (Xv G i) := fun i => (asym_st (asym_X G i)).1
  have hst : ∀ i, ArchimedeanClass.stdPart (Xv G i) = (G.degree i : ℝ) := stdPart_Xv G
  have hCX : ∀ k, 0 ≤ ArchimedeanClass.mk ((C (κ * α) * X + C (κ * β)).coeff k) := fun k => by
    rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    refine (le_min ?_ ?_).trans (ArchimedeanClass.min_le_mk_add _ _) <;> split_ifs
    · rw [mul_one]; exact hα
    · simp
    · exact hβ
    · simp
  have h1f : ∀ k, 0 ≤ ArchimedeanClass.mk ((C 1 : Polynomial Hyperreal).coeff k) := fun k => by
    rw [coeff_C]; split_ifs <;> simp
  have himg : Finset.univ.image (fun i => ArchimedeanClass.stdPart (Xv G i)) =
      {(du : ℝ), (dw : ℝ)} := by
    have h3 : Finset.univ.image (fun i => G.degree i) = {du, dw} := by rw [← hdS, dS, hS]
    have h4 := congrArg (Finset.image (Nat.cast : ℕ → ℝ)) h3
    rw [Finset.image_image, Finset.image_insert, Finset.image_singleton] at h4
    simp only [hst]
    exact h4
  have hcard : ∀ d : ℕ, (Finset.univ.filter
      fun i => ArchimedeanClass.stdPart (Xv G i) = (d : ℝ)).card =
        (Finset.univ.filter fun i => G.degree i = d).card := fun d => by
    congr 1; ext i; simp [hst]
  have huw' : (du : ℝ) ≠ dw := by exact_mod_cast huw
  have hstC : stP (C 1 : Polynomial Hyperreal) = 1 := by
    rw [(stP_C_X 1).1, ArchimedeanClass.stdPart_one, C_1]
  have hres := (cluster_residue (Xv G) hX hfin (C (κ * α) * X + C (κ * β)) (C 1) hCX h1f
    (du : ℝ) (by rw [hstC]; simp) (by rw [himg]; simp)).2
  have hzero : clSum (Xv G) (C (κ * α) * X + C (κ * β)) (C 1) (du : ℝ) = 0 := by
    have h3 := ker_mxp_B41a _ (deg_balance hP du) 2
    have h4 : ∀ i, (C (κ * α) * X + C (κ * β)).eval (Xv G i) / ((C 1 : Polynomial Hyperreal).eval
        (Xv G i) * ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j)) = κ * mxp G H 2 i := fun i => by
      have h5 := hL1 i
      rw [hev] at h5
      rw [div_eq_iff (by simpa using hprod i)]
      simp only [eval_add, eval_mul, eval_C, eval_X, one_mul]
      linear_combination κ * h5
    rw [clSum]
    refine (Finset.sum_congr (g := fun i => κ * mxp G H 2 i) rfl
      fun i _ => by convert h4 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_filter]
    have h6 : ∑ i, (if ArchimedeanClass.stdPart (Xv G i) = (du : ℝ) then mxp G H 2 i else 0) =
        ∑ i, ((ind (fun j => G.degree j = du) i : ℤ) : Hyperreal) * mxp G H 2 i :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h7 : G.degree i = du <;> simp [ind, hst, h7]
    rw [h6, h3, mul_zero]
  rw [hzero, ArchimedeanClass.stdPart_zero, hstC, one_mul, himg, hcard] at hres
  have hden : lvlDen {(du : ℝ), (dw : ℝ)} (fun b => (Finset.univ.filter
      fun i => ArchimedeanClass.stdPart (Xv G i) = b).card) (du : ℝ) =
        (X - C (dw : ℝ)) ^ (Finset.univ.filter fun i => G.degree i = dw).card := by
    have h3 : ({(du : ℝ), (dw : ℝ)} : Finset ℝ).erase (du : ℝ) = {(dw : ℝ)} := by
      rw [Finset.erase_insert]; simpa using huw'
    rw [lvlDen, h3, Finset.prod_singleton, hcard]
  have hX0 : ∀ k, 0 ≤ ArchimedeanClass.mk ((X : Polynomial Hyperreal).coeff k) := fun k => by
    rw [coeff_X]; split_ifs <;> simp
  have hCf : ∀ c : Hyperreal, 0 ≤ ArchimedeanClass.mk c →
      ∀ k, 0 ≤ ArchimedeanClass.mk ((C c).coeff k) := fun c hc k => by
    rw [coeff_C]; split_ifs <;> simp [hc]
  rw [hden, stP_add _ _ (stP_mul _ _ (hCf _ hα) hX0).1 (hCf _ hβ), (stP_mul _ _ (hCf _ hα) hX0).2,
    (stP_C_X _).1, (stP_C_X (κ * β)).1, (stP_C_X 0).2] at hres
  have hlin := (resid_two (du : ℝ) (dw : ℝ) huw' _ _ (by omega) (by omega) _ _).mp hres.symm
  set a := (Finset.univ.filter fun i => G.degree i = du).card with ha
  set b := (Finset.univ.filter fun i => G.degree i = dw).card with hb
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  set sα := ArchimedeanClass.stdPart (κ * α) with hsα
  set sβ := ArchimedeanClass.stdPart (κ * β) with hsβ
  have hsα0 : sα ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hlin
    rcases hone with h | h
    · rw [h0] at h; exact zero_ne_one h
    · rw [hlin] at h; exact zero_ne_one h
  have hα0 : κ * α ≠ 0 := fun h0 => hsα0 (by rw [hsα, h0, ArchimedeanClass.stdPart_zero])
  have hα1 : α ≠ 0 := right_ne_zero_of_mul hα0
  have hmα : ArchimedeanClass.mk (κ * α) = 0 := by
    by_contra hcon
    exact hsα0 (ArchimedeanClass.stdPart_eq_zero.mpr hcon)
  have hstl : ArchimedeanClass.stdPart (-(κ * β) / (κ * α)) =
      (du : ℝ) + ((a : ℝ) - 1) / ((a : ℝ) + b - 2) * (dw - du) := by
    rw [ArchimedeanClass.stdPart_div (by simpa using hβ) (by rw [hmα]; simp),
      ArchimedeanClass.stdPart_neg, div_eq_iff hsα0]
    linear_combination -hlin
  refine ⟨α, -(κ * β) / (κ * α), hα1, ?_, ?_, ?_⟩
  · rw [ArchimedeanClass.mk_div, hmα, sub_zero, ArchimedeanClass.mk_neg]; exact hβ
  · intro i
    rw [hstl]
    have hs : (a : ℝ) + b - 2 ≠ 0 := by intro h; linarith
    have hd : (dw : ℝ) - du ≠ 0 := sub_ne_zero.mpr huw'.symm
    rcases hdeg i with h | h <;> rw [h] <;> intro h3
    · have h4 : ((a : ℝ) - 1) / ((a : ℝ) + b - 2) * (dw - du) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · rcases div_eq_zero_iff.mp h5 with h6 | h6
        · linarith
        · exact hs h6
      · exact hd h5
    · have h4 : (((a : ℝ) - 1) / ((a : ℝ) + b - 2) - 1) * (dw - du) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · have h6 := (div_eq_one_iff_eq hs).mp (sub_eq_zero.mp h5)
        linarith
      · exact hd h5
  · intro i
    have h5 := hL1 i
    rw [hev] at h5
    rw [mul_comm, ← h5]
    field_simp
    ring
end P102
open P102
namespace P104
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma prof_star_B41b (G H : SimpleGraph (Fin n)) (a j : ℕ) :
    Prof G H (a + 2 * j) (fun i => xs G i ^ a * Yv G i ^ j) (fun i => xs H i ^ a * Yv H i ^ j) := by
  have hY : Prof G H 2 (Yv G) (Yv H) := by
    have h := Prof.adj (Prof.mulx (Prof.one G H))
    convert h using 1 <;> funext i <;>
      exact Finset.sum_congr rfl fun k _ => by ring
  have hYj : Prof G H (2 * j) (fun i => Yv G i ^ j) (fun i => Yv H i ^ j) := by
    induction j with
    | zero => simpa using Prof.one G H
    | succ j ih =>
      have h := Prof.mul ih hY
      rw [show 2 * (j + 1) = 2 * j + 2 by ring]
      simpa only [pow_succ] using h
  induction a with
  | zero => simpa using hYj
  | succ a ih =>
    have h := Prof.mulx ih
    rw [show a + 1 + 2 * j = a + 2 * j + 1 by ring]
    convert h using 1 <;> funext i <;> ring
lemma star_mom_B41b (hP : Pair G H) (a j : ℕ) (h : a + 2 * j + 2 ≤ n) :
    ∑ i, xs G i * (Yv G i ^ j - Yv H i ^ j) * xs G i ^ a = 0 := by
  have h1 := tree_total hP (prof_star_B41b G H a j) h
  rw [← pair_xs hP, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma mxp_two_B41b (hP : Pair G H) (i : Fin n) : mxp G H 2 i = Yv G i - Yv H i := by
  simp only [mxp, Yv, ← pair_xs hP, dM, Int.cast_sub, aE_intCast, sub_mul, Finset.sum_sub_distrib]
lemma lin_x_B41b (hP : Pair G H) (h2 : pIdx G H = 2) :
    ∃ c μ : Hyperreal, c ≠ 0 ∧ μ ≠ 0 ∧ (∀ i, xs G i ≠ μ) ∧
      ∀ i, (Yv G i - Yv H i) * ∏ j ∈ Finset.univ.erase i, (xs G i - xs G j) =
        c * (xs G i - μ) := by
  obtain ⟨c, lam, hc, hfin, hst, h⟩ := lem41_lin hP h2
  have hw : Hyperreal.omega ≠ 0 := Hyperreal.omega_ne_zero
  have hX : ∀ i, Xv G i - lam =
      Hyperreal.omega ^ 2 * (xs G i - (lam + Hyperreal.omega) / Hyperreal.omega ^ 2) := fun i => by
    unfold Xv; field_simp; ring
  refine ⟨c * Hyperreal.omega ^ 2 / (Hyperreal.omega ^ 2) ^ (n - 1),
    (lam + Hyperreal.omega) / Hyperreal.omega ^ 2,
    div_ne_zero (mul_ne_zero hc (pow_ne_zero _ hw)) (pow_ne_zero _ (pow_ne_zero _ hw)), ?_, ?_, ?_⟩
  · intro h0
    have h1 : lam = -Hyperreal.omega := by
      rcases div_eq_zero_iff.mp h0 with h1 | h1
      · linear_combination h1
      · exact absurd h1 (pow_ne_zero _ hw)
    rw [h1, ArchimedeanClass.mk_neg] at hfin
    exact absurd hfin (not_le.mpr Hyperreal.archimedeanClassMk_omega_neg)
  · intro i h0
    have h1 := hX i
    rw [← h0, sub_self, mul_zero, sub_eq_zero] at h1
    exact hst i (by rw [← h1, stdPart_Xv])
  · intro i
    have h1 := h i
    have h3 : ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j) =
        (Hyperreal.omega ^ 2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (xs G i - xs G j) := by
      have h4 : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [← h4, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by unfold Xv; ring
    rw [h3, hX, mxp_two_B41b hP] at h1
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hw))]
    linear_combination h1
theorem lem41_false (hP : Pair G H) (h2 : pIdx G H = 2) : False := by
  obtain ⟨c, μ, hc, hμ, hxμ, hlin⟩ := lin_x_B41b hP h2
  have hn := hP.1
  have hinj := pair_inj hP
  have hx0 : ∀ i, xs G i ≠ 0 := fun i => (xs_pos G i).ne'
  have hint : ∀ j, 2 * j + 2 ≤ n → ∃ Q : Polynomial Hyperreal, Q.natDegree ≤ 2 * j ∧
      ∀ i, Q.eval (xs G i) = xs G i * (Yv G i ^ j - Yv H i ^ j) *
        ∏ k ∈ Finset.univ.erase i, (xs G i - xs G k) := by
    intro j hj
    obtain ⟨Q, hQ1, hQ2⟩ := interp_moments (xs G) hinj
      (fun i => xs G i * (Yv G i ^ j - Yv H i ^ j)) (n - 1 - 2 * j)
      fun a ha => star_mom_B41b hP a j (by omega)
    rw [Fintype.card_fin] at hQ2
    exact ⟨Q, natDegree_le_iff_coeff_eq_zero.mpr fun d hd => hQ2 d (by omega),
      fun i => by convert hQ1 i⟩
  obtain ⟨Q, hQd, hQ⟩ := hint 2 (by omega)
  obtain ⟨R, hRd, hR⟩ := hint 3 (by omega)
  obtain ⟨T, hTd, hT⟩ := hint 4 (by omega)
  set Hh : Polynomial Hyperreal := C c * (X * (X - C μ)) with hHh
  have hHd : Hh.natDegree ≤ 2 := by
    rw [hHh]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X, natDegree_X_sub_C]
  have hHe : ∀ i, Hh.eval (xs G i) = xs G i * ((Yv G i - Yv H i) *
      ∏ k ∈ Finset.univ.erase i, (xs G i - xs G k)) := fun i => by
    rw [hlin]; simp only [hHh, eval_mul, eval_C, eval_X, eval_sub]; ring
  have hH0 : ∀ i, Hh.eval (xs G i) ≠ 0 := fun i => by
    simp only [hHh, eval_mul, eval_C, eval_X, eval_sub]
    exact mul_ne_zero hc (mul_ne_zero (hx0 i) (sub_ne_zero.mpr (hxμ i)))
  have hQ' : ∀ i, Q.eval (xs G i) = Hh.eval (xs G i) * (Yv G i + Yv H i) := fun i => by
    rw [hQ, hHe]; ring
  have hR' : ∀ i, R.eval (xs G i) = Hh.eval (xs G i) *
      ((Yv G i + Yv H i) ^ 2 - Yv G i * Yv H i) := fun i => by rw [hR, hHe]; ring
  have hT' : ∀ i, T.eval (xs G i) = Hh.eval (xs G i) *
      ((Yv G i + Yv H i) ^ 3 - 2 * (Yv G i + Yv H i) * (Yv G i * Yv H i)) := fun i => by
    rw [hT, hHe]; ring
  have hzero : T * Hh ^ 2 - C 2 * (Q * R * Hh) + Q ^ 3 = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun i => ?_) ?_
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, hQ', hR', hT']; ring
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt ?_ (show 12 < n by omega)
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
      · refine natDegree_mul_le.trans ?_
        have := natDegree_pow_le (p := Hh) (n := 2)
        omega
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have := natDegree_mul_le (p := Q) (q := R)
        omega
      · have := natDegree_pow_le (p := Q) (n := 3)
        omega
  have hroot : ∀ z, Hh.eval z = 0 → Q.eval z = 0 := fun z hz => by
    have h3 := congrArg (eval z) hzero
    simp only [eval_add, eval_sub, eval_mul, eval_pow, hz, eval_zero] at h3
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination h3)
  have hd1 : (X : Polynomial Hyperreal) ∣ Q := by
    have := dvd_iff_isRoot.mpr (hroot 0 (by simp [hHh]))
    simpa using this
  have hd2 : (X - C μ) ∣ Q := dvd_iff_isRoot.mpr (hroot μ (by simp [hHh]))
  have hcop : IsCoprime (X : Polynomial Hyperreal) (X - C μ) := by
    have := isCoprime_X_sub_C_of_isUnit_sub (R := Hyperreal) (a := 0) (b := μ)
      (by simpa using hμ)
    simpa using this
  obtain ⟨q, hq⟩ := hcop.mul_dvd hd1 hd2
  have hqe : ∀ i, c * (Yv G i + Yv H i) = q.eval (xs G i) := fun i => by
    have h3 := hQ' i
    rw [hq] at h3
    simp only [hHh, eval_mul, eval_C, eval_X, eval_sub] at h3
    have h4 := mul_ne_zero (hx0 i) (sub_ne_zero.mpr (hxμ i))
    exact mul_left_cancel₀ h4 (by linear_combination -h3)
  have hqd : q.natDegree ≤ 2 := by
    rcases eq_or_ne q 0 with h0 | h0
    · simp [h0]
    · have h3 : (X * (X - C μ) : Polynomial Hyperreal) ≠ 0 :=
        mul_ne_zero X_ne_zero (X_sub_C_ne_zero μ)
      have h4 := natDegree_mul h3 h0
      rw [← hq, natDegree_mul X_ne_zero (X_sub_C_ne_zero μ), natDegree_X, natDegree_X_sub_C] at h4
      omega
  have hcast : ∀ i j, (((aE ℝ G i j + aE ℝ H i j) / 2 : ℝ) : Hyperreal) =
      (aE Hyperreal G i j + aE Hyperreal H i j) / 2 := fun i j => by
    rw [Hyperreal.coe_div, Hyperreal.coe_add]
    unfold aE
    split_ifs <;> norm_num
  refine rigidity G (by rw [Fintype.card_fin]; omega) hinj
    (fun i j => (aE ℝ G i j + aE ℝ H i j) / 2) (fun i => ?_)
    ⟨q.coeff 2 / (2 * c), q.coeff 1 / (2 * c), q.coeff 0 / (2 * c), fun i => ?_⟩
  · have h3 := xs_isWalkVec G i
    have h4 := xs_isWalkVec H i
    rw [← pair_xs hP] at h4
    simp only [hcast, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    linear_combination (h3 + h4) / 2
  · have h3 := hqe i
    rw [eval_eq_sum_range' (show q.natDegree < 3 by omega)] at h3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h3
    simp only [hcast, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    have h4 : Yv H i = ∑ j, aE Hyperreal H i j * xs G j ^ 2 := by rw [pair_xs hP]; rfl
    rw [← h4]
    change (Yv G i + Yv H i) / 2 = _
    field_simp
    linear_combination h3
end P104
open P104
namespace P105
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem lem41 (hP : Pair G H) : 3 ≤ pIdx G H := by
  have h1 := (pIdx_bounds hP).1
  have h2 : pIdx G H ≠ 2 := fun h => lem41_false hP h
  omega
end P105
open P105
namespace P106
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem lem42 (hP : Pair G H) : 2 * pIdx G H + 5 ≤ (chg G H).card := by
  obtain ⟨⟨i0, hi0⟩, hS⟩ := pair_chg hP
  have hne : Nonempty {i // i ∈ chg G H} := ⟨⟨i0, hi0⟩⟩
  have hsum : ∀ (i : Fin n) (f : Fin n → Hyperreal), (∀ j, dM G H i j = 0 → f j = 0) →
      ∑ j : {j // j ∈ chg G H}, f j = ∑ j, f j := by
    intro i f hf
    rw [← Finset.sum_subtype (chg G H) (fun _ => Iff.rfl) f]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_
    by_contra hh
    exact hj (hS i j hh).2
  have hR : RowSys (fun i : {i // i ∈ chg G H} => xs G i) (fun i j => dM G H i j) (pIdx G H) := by
    refine ⟨fun a b hab => Subtype.ext (pair_inj hP hab), fun i j => dM_symm G H i j,
      fun i => dM_self G H i, fun i j => dM_cases G H i j, fun i => ?_, lem41 hP,
      fun a ha i => ?_, fun i => ?_⟩
    · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp i.2).2
      exact ⟨⟨j, (hS i j hj).2⟩, hj⟩
    · rw [hsum i (fun j => (dM G H i j : Hyperreal) * xs G j ^ a) fun j hj => by simp [hj]]
      exact congrFun ((pIdx_spec hP).2 a ha) i
    · rw [hsum i (fun j => (dM G H i j : Hyperreal) / (xs G i - xs G j)) fun j hj => by simp [hj]]
      exact recip hP i
  have h1 := row_sys_card _ _ _ hR
  rwa [Fintype.card_coe] at h1
end P106
open P106
namespace P108
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
noncomputable def rIdx (G H : SimpleGraph (Fin n)) : ℕ := pIdx G H + (chg G H).card - n
def IsH (G H : SimpleGraph (Fin n)) (Hh : Polynomial Hyperreal) : Prop :=
  Hh ≠ 0 ∧ Hh.natDegree ≤ rIdx G H ∧
    ((chg G H).filter fun i => Hh.eval (xs G i) = 0).card + 1 ≤ rIdx G H ∧
    ∀ (d0 : ℕ) (W : Fin n → Hyperreal), CProf G H d0 W →
      ∃ Q : Polynomial Hyperreal, Q.natDegree ≤ rIdx G H + d0 ∧
        ∀ i ∈ chg G H, Q.eval (xs G i) = Hh.eval (xs G i) * W i
end P108
open P108
namespace P109
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma mxp_off_B51a (hP : Pair G H) (a : ℕ) (i : Fin n) (hi : i ∉ chg G H) : mxp G H a i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have : dM G H i j = 0 := by
    by_contra h
    exact hi ((pair_chg hP).2 i j h).1
  rw [this]; simp
lemma sum_chg_B51a (hP : Pair G H) (a : ℕ) (f : Fin n → Hyperreal) :
    ∑ i : {i // i ∈ chg G H}, f i * mxp G H a i = ∑ i, f i * mxp G H a i := by
  rw [Finset.sum_coe_sort (chg G H) fun i => f i * mxp G H a i]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [mxp_off_B51a hP a i hi, mul_zero]
lemma cprof_pow_B51a (hP : Pair G H) (a : ℕ) : CProf G H a (fun i => xs G i ^ a) := by
  induction a with
  | zero => simpa using cprof_one G H
  | succ a ih =>
    have h := cprof_mulx hP ih
    convert h using 1
    funext i; ring
theorem exists_H (hP : Pair G H) : ∃ Hh, IsH G H Hh := by
  have hp := pIdx_spec hP
  have hp2 := (pIdx_bounds hP).1
  have hge := p_ge hP
  have hD : 1 ≤ (dS G H).card := Finset.card_pos.mpr ((pair_chg hP).1.image _)
  have hm : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  set p := pIdx G H with hpdef
  set m := (chg G H).card with hmdef
  have hr : rIdx G H = p + m - n := rfl
  have hcard : Fintype.card {i // i ∈ chg G H} = m := Fintype.card_coe _
  set u : {i // i ∈ chg G H} → Hyperreal := fun i => xs G i with hu
  have huinj : Function.Injective u := fun i j h => Subtype.ext (pair_inj hP h)
  have hmom : ∀ j < n - p, ∑ i : {i // i ∈ chg G H}, mxp G H p i * u i ^ j = 0 := fun j hj => by
    have h1 := sum_chg_B51a hP p fun i => xs G i ^ j
    have h2 := pow_form hP j p (by omega)
    calc _ = ∑ i : {i // i ∈ chg G H}, xs G i ^ j * mxp G H p i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ i, xs G i ^ j * mxp G H p i := h1
      _ = 0 := by
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mxp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨L, hL1, hL2⟩ := interp_moments u huinj (fun i => mxp G H p i) (n - p) hmom
  rw [hcard] at hL2
  have hLd : L.natDegree ≤ rIdx G H - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun d hd => hL2 d (by omega)
  have hL0 : L ≠ 0 := by
    intro h0
    refine hp.1 ?_
    funext i
    by_cases hi : i ∈ chg G H
    · have h1 := hL1 ⟨i, hi⟩
      rw [h0, eval_zero] at h1
      refine (mul_eq_zero.mp h1.symm).resolve_right ?_
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (@Finset.ne_of_mem_erase _ (fun a b => propDecidable (a = b))
          _ _ _ hj) (huinj h).symm
    · exact mxp_off_B51a hP p i hi
  refine ⟨X * L, mul_ne_zero X_ne_zero hL0, ?_, ?_, ?_⟩
  · rw [natDegree_mul X_ne_zero hL0, natDegree_X]; omega
  · have h1 : ((chg G H).filter fun i => (X * L).eval (xs G i) = 0).card ≤ L.natDegree := by
      refine le_trans ?_ ((Multiset.toFinset_card_le L.roots).trans (card_roots' L))
      refine Finset.card_le_card_of_injOn (xs G) (fun i hi => ?_) (pair_inj hP).injOn
      have h2 := (Finset.mem_filter.mp hi).2
      rw [eval_mul, eval_X] at h2
      have h3 := (mul_eq_zero.mp h2).resolve_left (xs_pos G i).ne'
      simpa [hL0] using h3
    omega
  · intro d0 W hW
    have hmomW : ∀ j < n - p - 1 - d0,
        ∑ i : {i // i ∈ chg G H}, (xs G i * W i * mxp G H p i) * u i ^ j = 0 := fun j hj => by
      have h1 := sum_chg_B51a hP p fun i => xs G i ^ j * (xs G i * W i)
      have h2 := prof_pairing hP (cprof_mul (cprof_pow_B51a hP j) hW)
        (cprof_pow_B51a hP (p - 1)) (by omega)
      calc _ = ∑ i : {i // i ∈ chg G H}, xs G i ^ j * (xs G i * W i) * mxp G H p i :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, xs G i ^ j * (xs G i * W i) * mxp G H p i := h1
        _ = 0 := by
          rw [← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mxp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h3 : xs G k ^ p = xs G k * xs G k ^ (p - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [h3]; ring
    obtain ⟨Q, hQ1, hQ2⟩ := interp_moments u huinj (fun i => xs G i * W i * mxp G H p i)
      (n - p - 1 - d0) hmomW
    rw [hcard] at hQ2
    refine ⟨Q, natDegree_le_iff_coeff_eq_zero.mpr fun d hd => hQ2 d (by omega), fun i hi => ?_⟩
    have h1 := hQ1 ⟨i, hi⟩
    have h2 := hL1 ⟨i, hi⟩
    simp only [hu] at h1 h2
    rw [h1, eval_mul, eval_X, h2]; ring
theorem cprof_Ypow (hP : Pair G H) (j : ℕ) : CProf G H (2 * j) (fun i => Yv G i ^ j) := by
  have hYY : Yv H = Yv G := by
    funext i
    have h1 := congrFun ((pIdx_spec hP).2 2 (by have := lem41 hP; omega)) i
    simp only [mxp, dM, Int.cast_sub, aE_intCast, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply] at h1
    have h2 : Yv H i = ∑ j, aE Hyperreal H i j * xs G j ^ 2 := by rw [pair_xs hP]; rfl
    rw [h2]
    exact (sub_eq_zero.mp h1).symm
  have hY : Prof G H 2 (Yv G) (Yv H) := by
    have h := Prof.adj (Prof.mulx (Prof.one G H))
    convert h using 1 <;> funext i <;>
      exact Finset.sum_congr rfl fun k _ => by ring
  rw [hYY] at hY
  induction j with
  | zero => simpa using cprof_one G H
  | succ j ih =>
    have h := cprof_mul ih hY
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    simpa only [pow_succ] using h
end P109
open P109
namespace P111
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem rat_form (hP : Pair G H) (Hh : Polynomial Hyperreal) (hH : IsH G H Hh) :
    ∃ B Cc : Polynomial Hyperreal, IsCoprime B Cc ∧ Cc ≠ 0 ∧ Cc.natDegree ≤ 1 ∧
      B.natDegree ≤ 3 ∧ ∀ i ∈ chg G H, Hh.eval (xs G i) ≠ 0 →
        Cc.eval (xs G i) ≠ 0 ∧ Yv G i * Cc.eval (xs G i) = B.eval (xs G i) := by
  have hm : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h42 := lem42 hP
  have hr : rIdx G H = pIdx G H + (chg G H).card - n := rfl
  obtain ⟨B, Cc, h1, h2, h3, h4, h5⟩ := rational_form (ι := {i // i ∈ chg G H})
    (fun i => xs G i) (fun i j h => Subtype.ext (pair_inj hP h)) (fun i => Yv G i) Hh hH.1
    (rIdx G H) hH.2.1 (by rw [Fintype.card_coe]; omega) fun j => by
      obtain ⟨Q, hQ1, hQ2⟩ := hH.2.2.2 (2 * j) _ (cprof_Ypow hP j)
      exact ⟨Q, hQ1, fun i => hQ2 i i.2⟩
  exact ⟨B, Cc, h1, h2, h3, h4, fun i hi => h5 ⟨i, hi⟩⟩
end P111
open P111
namespace P113
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma cprof_sep_B51c (hP : Pair G H) {d : ℕ} {W : Fin n → Hyperreal} (hW : CProf G H d W)
    (s : Finset (Fin n)) :
    CProf G H (s.card + d) (fun i => (∏ z ∈ s, (xs G i - xs G z)) * W i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hW
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, show s.card + 1 + d = s.card + d + 1 by ring]
    have h := cprof_lin (cprof_mulx hP ih) (cprof_mono ih (Nat.le_succ _)) (-xs G a)
    convert h using 1
    funext i
    rw [Finset.prod_insert ha]; ring
lemma col_zero_B51c (hP : Pair G H) (i : Fin n) (k : ℕ) (hk : (chg G H).card < 2 * k)
    (h : ∀ a < k, ∑ j, (dM G H j i : Hyperreal) * xs G j ^ a = 0) : ∀ j, dM G H j i = 0 := by
  have hm := (pair_chg hP).1.card_pos
  set σ : Fin n → ℤ := fun j => dM G H j i with hσ
  have hc : ∀ j, σ j = 0 ∨ σ j = 1 ∨ σ j = -1 := fun j => dM_cases G H j i
  have h0 : ∑ j, σ j = 0 := by
    have h1 := h 0 (by omega)
    simp only [pow_zero, mul_one] at h1
    exact_mod_cast h1
  have h1 : ∑ j, σ j = ((Finset.univ.filter fun j => σ j = 1).card : ℤ) -
      (Finset.univ.filter fun j => σ j = -1).card := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hc j with h | h | h <;> rw [h] <;> norm_num
  have h2 : (Finset.univ.filter fun j => σ j = 1).card +
      (Finset.univ.filter fun j => σ j = -1).card ≤ (chg G H).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun j hj => ?_
      refine ((pair_chg hP).2 j i ?_).1
      change σ j ≠ 0
      rcases Finset.mem_union.mp hj with h | h <;> rw [(Finset.mem_filter.mp h).2] <;> norm_num
    · rw [Finset.disjoint_left]
      intro j h3 h4
      have h5 := (Finset.mem_filter.mp h3).2
      rw [(Finset.mem_filter.mp h4).2] at h5
      norm_num at h5
  have hpoly : sgnPoly (xs G) σ 1 - sgnPoly (xs G) σ (-1) = 0 := by
    ext d
    rw [coeff_zero]
    refine newton_coeff (xs G) σ hc k (by omega) h d ?_
    have : (Finset.univ.filter fun j => σ j = 1).card < k := by omega
    refine lt_of_le_of_lt (le_of_eq ?_) (Nat.lt_add_left d this)
    congr
  have hroot : ∀ c : ℤ, ∀ j, (sgnPoly (xs G) σ c).eval (xs G j) = 0 ↔ σ j = c := by
    intro c j
    rw [sgnPoly, eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨k, hk, hk0⟩
      simp only [eval_sub, eval_X, eval_C] at hk0
      rw [pair_inj hP (sub_eq_zero.mp hk0)]
      exact (Finset.mem_filter.mp hk).2
    · intro hj
      exact ⟨j, by simpa using hj, by simp⟩
  have heq := sub_eq_zero.mp hpoly
  intro j
  rcases hc j with h3 | h3 | h3
  · exact h3
  · have h4 := (hroot 1 j).mpr h3
    rw [heq, hroot, h3] at h4
    norm_num at h4
  · have h4 := (hroot (-1) j).mpr h3
    rw [← heq, hroot, h3] at h4
    norm_num at h4
theorem remove_exc (hP : Pair G H) (Hh : Polynomial Hyperreal) (hH : IsH G H Hh)
    (W : Fin n → Hyperreal) (hW : CProf G H (max (n - (chg G H).card + 2) 3) W)
    (h0 : ∀ i ∈ chg G H, Hh.eval (xs G i) ≠ 0 → W i = 0) : ∀ i ∈ chg G H, W i = 0 := by
  have hm : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h42 := lem42 hP
  have hr : rIdx G H = pIdx G H + (chg G H).card - n := rfl
  intro i hi
  by_contra hWi
  set Z := (chg G H).filter fun i => Hh.eval (xs G i) = 0 with hZ
  have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨hi, by
    by_contra h
    exact hWi (h0 i hi h)⟩
  have hZc : Z.card + 1 ≤ rIdx G H := hH.2.2.1
  have hZe : (Z.erase i).card + 1 = Z.card := Finset.card_erase_add_one hiZ
  set V : Fin n → Hyperreal := fun k => (∏ z ∈ Z.erase i, (xs G k - xs G z)) * W k with hV
  have hVc : CProf G H (pIdx G H + 1) V :=
    cprof_mono (cprof_sep_B51c hP hW (Z.erase i)) (by omega)
  have hVi : V i ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hz) (pair_inj hP h).symm) hWi
  have hV0 : ∀ k ∈ chg G H, k ≠ i → V k = 0 := by
    intro k hk hki
    by_cases hkZ : k ∈ Z
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, hkZ⟩)
        (sub_self _)) _
    · refine mul_eq_zero_of_right _ (h0 k hk fun h => hkZ (Finset.mem_filter.mpr ⟨hk, h⟩))
  have hcol : ∀ j, dM G H j i = 0 := by
    refine col_zero_B51c hP i (n - pIdx G H - 2) (by omega) fun a ha => ?_
    cases a with
    | zero =>
      have h1 := congrFun (pair_mxp_low hP).1 i
      simp only [mxp, pow_zero, Pi.zero_apply] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [dM_symm, pow_zero]
    | succ a =>
      have h1 := prof_pairing hP (cprof_pow_B51a hP a) hVc (by omega)
      have h2 : ∀ k, ∑ j, xs G k * xs G k ^ a * (dM G H k j : Hyperreal) * (xs G j * V j) =
          ((dM G H k i : Hyperreal) * xs G k ^ (a + 1)) * (xs G i * V i) := by
        intro k
        rw [Finset.sum_eq_single i]
        · ring
        · intro j _ hj
          by_cases hd : dM G H k j = 0
          · rw [hd]; simp
          · rw [hV0 j ((pair_chg hP).2 k j hd).2 hj]; simp
        · intro h; exact absurd (Finset.mem_univ i) h
      simp only [h2] at h1
      rw [← Finset.sum_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (xs_pos G i).ne' hVi)
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  rw [dM_symm] at hj
  exact hj (hcol j)
end P113
open P113
namespace P115
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem binary_const (hP : Pair G H) (W : Fin n → Hyperreal)
    (hW : CProf G H (n - (chg G H).card + 2) W) (hb : ∀ i ∈ chg G H, W i = 0 ∨ W i = 1) :
    ∃ c : Hyperreal, ∀ i ∈ chg G H, W i = c := by
  have hm : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h42 := lem42 hP
  have hr : rIdx G H = pIdx G H + (chg G H).card - n := rfl
  have hge := p_ge hP
  obtain ⟨Hh, hH⟩ := exists_H hP
  obtain ⟨Q, hQ1, hQ2⟩ := hH.2.2.2 _ W hW
  have hz : Q * (Q - Hh) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((chg G H).image (xs G))
      (fun z hz => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_mul, eval_sub, hQ2 i hi]
      rcases hb i hi with h | h <;> rw [h] <;> ring
    · rw [Finset.card_image_of_injective _ (pair_inj hP)]
      have h1 := natDegree_mul_le (p := Q) (q := Q - Hh)
      have h2 := natDegree_sub_le Q Hh
      have h3 := hH.2.1
      have h4 : (Q - Hh).natDegree ≤ rIdx G H + (n - (chg G H).card + 2) :=
        h2.trans (max_le hQ1 (by omega))
      omega
  rcases mul_eq_zero.mp hz with h | h
  · refine ⟨0, remove_exc hP Hh hH W (cprof_mono hW (le_max_left _ _)) fun i hi hne => ?_⟩
    have h1 := hQ2 i hi
    rw [h, eval_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hne
  · refine ⟨1, fun i hi => ?_⟩
    have h1 := remove_exc hP Hh hH (fun i => W i + (-1) * 1)
      (cprof_mono (cprof_lin hW (cprof_mono (cprof_one G H) (Nat.zero_le _)) (-1))
        (le_max_left _ _)) (fun i hi hne => ?_) i hi
    · linear_combination h1
    · have h1 := hQ2 i hi
      rw [sub_eq_zero.mp h] at h1
      have h2 : Hh.eval (xs G i) * (W i - 1) = 0 := by linear_combination -h1
      have h3 := (mul_eq_zero.mp h2).resolve_left hne
      linear_combination h3
end P115
open P115
namespace P117
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
noncomputable def uv_B51e {n : ℕ} (i : Fin n) : Fin n → Hyperreal := fun j => if j = i then 1 else 0
lemma cprof_smul_B51e {d : ℕ} {W : Fin n → Hyperreal} (hW : CProf G H d W) (c : Hyperreal) :
    CProf G H d (fun i => c * W i) := by
  have h := cprof_lin hW hW (c - 1)
  convert h using 1
  funext i; ring
lemma cprof_sum_B51e {d : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → Hyperreal)
    (h : ∀ k ∈ s, CProf G H d (f k)) : CProf G H d (fun i => ∑ k ∈ s, f k i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 := cprof_smul_B51e (cprof_mono (cprof_one G H) (Nat.zero_le d)) 0
    simpa using h1
  | insert a s ha ih =>
    have h1 := cprof_lin (h a (Finset.mem_insert_self a s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) 1
    convert h1 using 1
    funext i
    rw [Finset.sum_insert ha, one_mul]
lemma cprof_unit_B51e (hP : Pair G H) {d : ℕ} {W : Fin n → Hyperreal} (hW : CProf G H d W)
    (T : Finset (Fin n)) (h0 : ∀ j, j ∉ T → W j = 0) (h1 : ∀ j ∈ T, W j ≠ 0) (i : Fin n)
    (hi : i ∈ T) : CProf G H (T.card - 1 + d) (uv_B51e i) := by
  have h2 := cprof_sep_B51c hP hW (T.erase i)
  rw [Finset.card_erase_of_mem hi] at h2
  have hc : (∏ z ∈ T.erase i, (xs G i - xs G z)) * W i ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz =>
      sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hz) (pair_inj hP h).symm) (h1 i hi)
  have h3 := cprof_smul_B51e h2 ((∏ z ∈ T.erase i, (xs G i - xs G z)) * W i)⁻¹
  convert h3 using 1
  funext j
  by_cases hj : j = i
  · subst hj; rw [inv_mul_cancel₀ hc]; simp [uv_B51e]
  · have h4 : (∏ z ∈ T.erase i, (xs G j - xs G z)) * W j = 0 := by
      by_cases hjT : j ∈ T
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, hjT⟩) (sub_self _), zero_mul]
      · rw [h0 j hjT, mul_zero]
    rw [h4, mul_zero]; simp [uv_B51e, hj]
lemma cprof_col_B51e (hP : Pair G H) {d : ℕ} (i : Fin n) (hi : i ∉ chg G H)
    (h : CProf G H d (uv_B51e i)) : CProf G H (d + 1) (fun k => aE Hyperreal G k i) := by
  have h1 := Prof.adj (cprof_smul_B51e h (xs G i)⁻¹)
  have hx := (xs_pos G i).ne'
  have h2 : ∀ k, aE Hyperreal H k i = aE Hyperreal G k i := fun k => by
    have h3 : dM G H k i = 0 := by
      by_contra h3
      exact hi ((pair_chg hP).2 k i h3).2
    have h4 := congrArg (Int.cast : ℤ → Hyperreal) h3
    simp only [dM, Int.cast_sub, aE_intCast, Int.cast_zero] at h4
    exact (sub_eq_zero.mp h4).symm
  have key : ∀ X : SimpleGraph (Fin n), ∀ k,
      ∑ j, aE Hyperreal X k j * (xs G j * ((xs G i)⁻¹ * uv_B51e i j)) = aE Hyperreal X k i := by
    intro X k
    rw [Finset.sum_eq_single i]
    · simp only [uv_B51e, ite_true]; field_simp
    · intro j _ hj; simp [uv_B51e, hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← pair_xs hP] at h1
  simp only [key, h2] at h1
  exact h1
theorem no_quadratic (hP : Pair G H)
    (h : ∃ f0 f1 f2 : Hyperreal, ∀ i ∈ chg G H,
      Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2) : False := by
  obtain ⟨f0, f1, f2, hq⟩ := h
  have hm : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h42 := lem42 hP
  have hoffc : ∀ R : Finset (Fin n), (∀ i ∈ R, i ∉ chg G H) → R.card + (chg G H).card ≤ n := by
    intro R hR
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hR)]
    simpa using Finset.card_le_univ (R ∪ chg G H)
  set Good : Finset (Fin n) → Prop := fun R => (∀ i ∈ R, i ∉ chg G H) ∧
    (∀ i ∈ R, CProf G H (1 + R.card) (uv_B51e i)) ∧
      ∀ i, i ∉ R → Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 with hGood
  have hex : ∃ R, Good R := by
    set D : Fin n → Hyperreal := fun i => Yv G i - (f0 + f1 * xs G i + f2 * xs G i ^ 2) with hD
    have hDc : CProf G H 2 D := by
      have k0 := cprof_mono (cprof_one G H) (show 0 ≤ 2 by norm_num)
      have k1 := cprof_mono (cprof_mulx hP (cprof_one G H)) (show 0 + 1 ≤ 2 by norm_num)
      have k2 := cprof_mulx hP (cprof_mulx hP (cprof_one G H))
      have h1 := cprof_lin (cprof_lin (cprof_lin (cprof_Ypow hP 1) k0 (-f0)) k1 (-f1)) k2 (-f2)
      convert h1 using 1
      funext i
      simp only [hD]; ring
    refine ⟨Finset.univ.filter fun i => D i ≠ 0, ?_, ?_, ?_⟩
    · intro i hi hS
      exact (Finset.mem_filter.mp hi).2 (sub_eq_zero.mpr (hq i hS))
    · intro i hi
      have h1 := cprof_unit_B51e hP hDc (Finset.univ.filter fun i => D i ≠ 0)
        (fun j hj => by simpa using hj) (fun j hj => (Finset.mem_filter.mp hj).2) i hi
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
    have hA := cprof_col_B51e hP i (hR1 i hi) (hR2 i hi)
    obtain ⟨η, hη⟩ := binary_const hP _ (cprof_mono hA (by omega)) fun k _ => by
      unfold aE; split_ifs <;> simp
    obtain ⟨k0, hk0⟩ := (pair_chg hP).1
    refine ⟨η, by rw [← hη k0 hk0]; exact aE_nonneg G k0 i, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨k1, hk1, hk1'⟩ := hcon
    set D : Fin n → Hyperreal := fun k => aE Hyperreal G k i - η -
      ∑ l ∈ R, (aE Hyperreal G l i - η) * uv_B51e l k with hD
    have hsum : ∀ k, ∑ l ∈ R, (aE Hyperreal G l i - η) * uv_B51e l k =
        if k ∈ R then aE Hyperreal G k i - η else 0 := fun k => by
      simp only [uv_B51e, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have hDR : ∀ k ∈ R, D k = 0 := fun k hk => by
      simp only [hD]; rw [hsum, ite_eq_left hk, sub_self]
    have hDn : ∀ k, k ∉ R → D k = aE Hyperreal G k i - η := fun k hk => by
      simp only [hD]; rw [hsum, ite_eq_right hk, sub_zero]
    have hDc : CProf G H (1 + R.card + 1) D := by
      have h1 := cprof_sum_B51e R (fun l k => (aE Hyperreal G l i - η) * uv_B51e l k)
        fun l hl => cprof_smul_B51e (cprof_mono (hR2 l hl) (Nat.le_succ _)) _
      have h2 := cprof_lin (cprof_lin hA (cprof_mono (cprof_one G H) (Nat.zero_le _)) (-η)) h1 (-1)
      convert h2 using 1
      funext k
      simp only [hD]
      rw [mul_one, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    set T := Finset.univ.filter fun k => D k ≠ 0 with hT
    have hTR : Disjoint R T := Finset.disjoint_left.mpr fun k hk hkT =>
      (Finset.mem_filter.mp hkT).2 (hDR k hk)
    have hk1T : k1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hDn k1 hk1]; exact sub_ne_zero.mpr hk1'⟩
    have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨k1, hk1T⟩
    have hcU : (R ∪ T).card = R.card + T.card := Finset.card_union_of_disjoint hTR
    have hgood : Good (R ∪ T) := by
      refine ⟨?_, ?_, ?_⟩
      · intro k hk hkS
        rcases Finset.mem_union.mp hk with h1 | h1
        · exact hR1 k h1 hkS
        · refine (Finset.mem_filter.mp h1).2 ?_
          rw [hDn k fun h2 => hR1 k h2 hkS, hη k hkS, sub_self]
      · intro k hk
        rw [hcU]
        rcases Finset.mem_union.mp hk with h1 | h1
        · exact cprof_mono (hR2 k h1) (by omega)
        · exact cprof_mono (cprof_unit_B51e hP hDc T (fun j hj => by simpa [hT] using hj)
            (fun j hj => (Finset.mem_filter.mp hj).2) k h1) (by omega)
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
  have hcardK : 3 ≤ Fintype.card {k // k ∉ R} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
  have hcast : ∀ i j, ((aE ℝ B0 i j : ℝ) : Hyperreal) = aE Hyperreal B0 i j := fun i j => by
    unfold aE
    split_ifs <;> norm_num
  refine rigidity B0 hcardK ?_ (fun i j => aE ℝ B0 i j) (fun i => ?_)
    ⟨f2, f1 / lam, (f0 - ∑ i ∈ R, η i * xs G i ^ 2) / lam ^ 2, fun k => ?_⟩
  · intro i j hij
    rw [hxg] at hij
    simp only [hg] at hij
    exact Subtype.ext (pair_inj hP ((div_left_inj₀ hlpos.ne').mp hij))
  · simp only [hcast]
    exact xs_isWalkVec B0 i
  · simp only [hcast]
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
end P117
open P117
namespace P119
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma cube_pow_B51f (hP : Pair G H) (f0 f1 f2 f3 : Hyperreal) (h3 : f3 ≠ 0)
    (h : ∀ i ∈ chg G H, Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + f3 * xs G i ^ 3) (a : ℕ) :
    ∃ W, CProf G H ((2 * a + 2) / 3) W ∧ ∀ i ∈ chg G H, W i = xs G i ^ a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    match a, ih with
    | 0, _ => exact ⟨_, cprof_one G H, fun i _ => by simp⟩
    | 1, _ => exact ⟨_, cprof_mulx hP (cprof_one G H), fun i _ => by simp⟩
    | 2, _ => exact ⟨_, cprof_mulx hP (cprof_mulx hP (cprof_one G H)), fun i _ => by ring⟩
    | a + 3, ih =>
      obtain ⟨W0, hW0, e0⟩ := ih a (by omega)
      obtain ⟨W1, hW1, e1⟩ := ih (a + 1) (by omega)
      obtain ⟨W2, hW2, e2⟩ := ih (a + 2) (by omega)
      set d := (2 * (a + 3) + 2) / 3 with hd
      have hY := cprof_mul hW0 (cprof_Ypow hP 1)
      have c0 : CProf G H d W0 := cprof_mono hW0 (by omega)
      have c1 : CProf G H d W1 := cprof_mono hW1 (by omega)
      have c2 : CProf G H d W2 := cprof_mono hW2 (by omega)
      have cY := cprof_mono hY (show _ ≤ d by omega)
      have hz := cprof_lin c0 c0 (-1)
      have hs := cprof_lin hz (cprof_lin (cprof_lin (cprof_lin cY c2 (-f2)) c1 (-f1)) c0 (-f0)) f3⁻¹
      refine ⟨_, hs, fun i hi => ?_⟩
      simp only [pow_one]
      rw [e0 i hi, e1 i hi, e2 i hi, h i hi]
      field_simp
      ring
theorem no_cubic (hP : Pair G H)
    (h : ∃ f0 f1 f2 f3 : Hyperreal, f3 ≠ 0 ∧ ∀ i ∈ chg G H,
      Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + f3 * xs G i ^ 3) : False := by
  obtain ⟨f0, f1, f2, f3, hf3, h⟩ := h
  have hm : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h42 := lem42 hP
  have hp2 := (pIdx_bounds hP).1
  have hcp := cube_pow_B51f hP f0 f1 f2 f3 hf3 h
  have hoff : ∀ i, i ∉ chg G H → mxp G H (pIdx G H) i = 0 := fun i hi => by
    refine Finset.sum_eq_zero fun j _ => ?_
    have : dM G H i j = 0 := by
      by_contra h
      exact hi ((pair_chg hP).2 i j h).1
    rw [this]; simp
  have hmom : ∀ a < (chg G H).card, ∑ i, mxp G H (pIdx G H) i * xs G i ^ a = 0 := by
    intro a ha
    cases a with
    | zero =>
      have h1 := pow_form hP 0 (pIdx G H) (by omega)
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mxp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    | succ a =>
      obtain ⟨U, hU, eU⟩ := hcp a
      obtain ⟨V, hV, eV⟩ := hcp (pIdx G H - 1)
      rw [← prof_pairing hP hU hV (by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mxp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hd : dM G H i k = 0
      · rw [hd]; simp
      · have h1 := (pair_chg hP).2 i k hd
        have h3 : xs G k ^ pIdx G H = xs G k * xs G k ^ (pIdx G H - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [eU i h1.1, eV k h1.2, h3]; ring
  obtain ⟨L, hL1, hL2⟩ := interp_moments (ι := {i // i ∈ chg G H}) (fun i => xs G i)
    (fun i j h => Subtype.ext (pair_inj hP h)) (fun i => mxp G H (pIdx G H) i) (chg G H).card
    fun a ha => by
      rw [← hmom a ha, Finset.sum_coe_sort (chg G H)
        fun i => mxp G H (pIdx G H) i * xs G i ^ a]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hoff i hi, zero_mul]
  have hL0 : L = 0 := by
    ext d
    rw [coeff_zero]
    exact hL2 d (by rw [Fintype.card_coe]; omega)
  refine (pIdx_spec hP).1 ?_
  funext i
  by_cases hi : i ∈ chg G H
  · have h1 := hL1 ⟨i, hi⟩
    rw [hL0, eval_zero] at h1
    refine (mul_eq_zero.mp h1.symm).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (@Finset.ne_of_mem_erase _ (fun a b => propDecidable (a = b))
        _ _ _ hj) (Subtype.ext (pair_inj hP h)).symm)
  · exact hoff i hi
end P119
open P119
namespace P121
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem pole_raw (hP : Pair G H) :
    ∃ ρ f0 f1 f2 c : Hyperreal, c ≠ 0 ∧ ∀ i ∈ chg G H, xs G i ≠ ρ ∧
      Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + c / (xs G i - ρ) := by
  obtain ⟨Hh, hH⟩ := exists_H hP
  obtain ⟨B, Cc, hcop, hC0, hCd, hBd, hrat⟩ := rat_form hP Hh hH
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
    have x1 := cprof_mulx hP h1
    have x2 := cprof_mulx hP x1
    have x3 := cprof_mulx hP x2
    have hY := cprof_Ypow hP 1
    have hxY := cprof_mulx hP hY
    have k0 := cprof_mono h1 (show 0 ≤ 3 by norm_num)
    have k1 := cprof_mono x1 (show 0 + 1 ≤ 3 by norm_num)
    have k2 := cprof_mono x2 (show 0 + 1 + 1 ≤ 3 by norm_num)
    have kY := cprof_mono hY (show 2 * 1 ≤ 3 by norm_num)
    have h := cprof_lin (cprof_lin (cprof_lin (cprof_lin (cprof_lin (cprof_lin
      (cprof_lin k0 k0 (-1)) hxY c1) kY c0) k0 (-B.coeff 0)) k1 (-B.coeff 1)) k2 (-B.coeff 2))
      x3 (-B.coeff 3)
    convert h using 1
    funext i
    rw [hCv, hBv]; ring
  have hW := remove_exc hP Hh hH _ (cprof_mono hWc (le_max_right _ _)) fun i hi hne => by
    rw [(hrat i hi hne).2, sub_self]
  have hCne : ∀ i ∈ chg G H, Cc.eval (xs G i) ≠ 0 := by
    intro i hi h0
    have h1 := hW i hi
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    obtain ⟨a, b, hab⟩ := hcop
    have h2 := congrArg (eval (xs G i)) hab
    rw [eval_add, eval_mul, eval_mul, h0, h1, eval_one, mul_zero, mul_zero, add_zero] at h2
    exact zero_ne_one h2
  have hW' : ∀ i ∈ chg G H, Yv G i * (c1 * xs G i + c0) = B.coeff 0 + B.coeff 1 * xs G i +
      B.coeff 2 * xs G i ^ 2 + B.coeff 3 * xs G i ^ 3 := fun i hi => by
    rw [← hCv, ← hBv]; exact sub_eq_zero.mp (hW i hi)
  by_cases hc1 : c1 = 0
  · exfalso
    have hc0 : c0 ≠ 0 := by
      rintro rfl
      exact hC0 (by rw [hCe, hc1]; simp)
    have hY : ∀ i ∈ chg G H, Yv G i = B.coeff 0 / c0 + B.coeff 1 / c0 * xs G i +
        B.coeff 2 / c0 * xs G i ^ 2 + B.coeff 3 / c0 * xs G i ^ 3 := fun i hi => by
      have h1 := hW' i hi
      rw [hc1, zero_mul, zero_add] at h1
      field_simp
      linear_combination h1
    by_cases h3 : B.coeff 3 = 0
    · refine no_quadratic hP ⟨B.coeff 0 / c0, B.coeff 1 / c0, B.coeff 2 / c0, fun i hi => ?_⟩
      rw [hY i hi, h3]; ring
    · exact no_cubic hP ⟨_, _, _, _, div_ne_zero h3 hc0, hY⟩
  · set ρ := -c0 / c1 with hρ
    have hc0 : c0 = -(c1 * ρ) := by rw [hρ]; field_simp
    have hne : ∀ i ∈ chg G H, xs G i - ρ ≠ 0 := fun i hi h0 => hCne i hi (by
      rw [hCv, hc0]; linear_combination c1 * h0)
    have hY : ∀ i ∈ chg G H, Yv G i =
        (B.coeff 1 + B.coeff 2 * ρ + B.coeff 3 * ρ ^ 2) / c1 +
          (B.coeff 2 + B.coeff 3 * ρ) / c1 * xs G i + B.coeff 3 / c1 * xs G i ^ 2 +
            (B.eval ρ / c1) / (xs G i - ρ) := fun i hi => by
      have h1 := hW' i hi
      have h2 := hne i hi
      rw [hc0] at h1
      rw [hBv]
      field_simp
      linear_combination h1
    refine ⟨ρ, _, _, _, B.eval ρ / c1, ?_, fun i hi => ⟨sub_ne_zero.mp (hne i hi), hY i hi⟩⟩
    intro h0
    refine no_quadratic hP ⟨(B.coeff 1 + B.coeff 2 * ρ + B.coeff 3 * ρ ^ 2) / c1,
      (B.coeff 2 + B.coeff 3 * ρ) / c1, B.coeff 3 / c1, fun i hi => ?_⟩
    rw [hY i hi, h0, zero_div, add_zero]
end P121
open P121
namespace P123
open Classical Polynomial
lemma cramer_B51r {F : Type*} [Field F] (S : Subfield F) {m : ℕ} (N : Fin m → Fin m → F)
    (b k : Fin m → F) (hN : ∀ i j, N i j ∈ S) (hb : ∀ i, b i ∈ S)
    (hker : ∀ v : Fin m → F, (∀ i, ∑ j, N i j * v j = 0) → v = 0)
    (hk : ∀ i, ∑ j, N i j * k j = b i) : ∀ j, k j ∈ S := by
  set N0 : Matrix (Fin m) (Fin m) S := fun i j => ⟨N i j, hN i j⟩ with hN0
  set b0 : Fin m → S := fun i => ⟨b i, hb i⟩ with hb0
  have hdet : N0.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv0 ?_
    have h1 := hker (fun j => (v j : F)) fun i => by
      have h2 := congrArg (Subtype.val) (congrFun hv i)
      simpa [Matrix.mulVec, dotProduct, hN0] using h2
    funext j
    exact Subtype.ext (congrFun h1 j)
  have hsol : N0.mulVec (N0⁻¹.mulVec b0) = b0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have h1 := hker (fun j => k j - ((N0⁻¹.mulVec b0) j : F)) fun i => by
    have h2 : ∑ j, N i j * ((N0⁻¹.mulVec b0) j : F) = b i := by
      have h3 := congrArg (Subtype.val) (congrFun hsol i)
      rw [Matrix.mulVec, dotProduct] at h3
      push_cast at h3
      exact h3
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hk, h2, sub_self]
  intro j
  rw [sub_eq_zero.mp (congrFun h1 j)]
  exact Subtype.property _
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
lemma Yv_mem_B51r (G : SimpleGraph (Fin n)) (i : Fin n) : Yv G i ∈ ratSub := by
  refine sum_mem fun j _ => mul_mem ?_ (pow_mem (xs_mem_ratSub G j) 2)
  unfold aE
  split_ifs
  · exact one_mem _
  · exact zero_mem _
theorem pole_rat (hP : Pair G H) (ρ f0 f1 f2 c : Hyperreal) (hc : c ≠ 0)
    (h : ∀ i ∈ chg G H, xs G i ≠ ρ ∧
      Yv G i = f0 + f1 * xs G i + f2 * xs G i ^ 2 + c / (xs G i - ρ)) :
    ρ ∈ ratSub ∧ f0 ∈ ratSub ∧ f1 ∈ ratSub ∧ f2 ∈ ratSub ∧ c ∈ ratSub := by
  have h42 := lem42 hP
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 5 ≤ (chg G H).card by omega)
  set e : Fin 5 → Fin n := fun k => (T.orderEmbOfFin hT) k with he
  have heinj : Function.Injective e := (T.orderEmbOfFin hT).injective
  have heS : ∀ k, e k ∈ chg G H := fun k => hTS (Finset.orderEmbOfFin_mem T hT k)
  have hne : ∀ k, xs G (e k) - ρ ≠ 0 := fun k => sub_ne_zero.mpr (h _ (heS k)).1
  have hYe : ∀ k, Yv G (e k) * (xs G (e k) - ρ) =
      (f0 + f1 * xs G (e k) + f2 * xs G (e k) ^ 2) * (xs G (e k) - ρ) + c := fun k => by
    rw [(h _ (heS k)).2, add_mul, div_mul_cancel₀ _ (hne k)]
  have hmem := cramer_B51r ratSub
    (fun i j => (![1, xs G (e i), xs G (e i) ^ 2, xs G (e i) ^ 3, Yv G (e i)] : Fin 5 → Hyperreal) j)
    (fun i => xs G (e i) * Yv G (e i))
    ![c - ρ * f0, f0 - ρ * f1, f1 - ρ * f2, f2, ρ] ?_ ?_ ?_ ?_
  · have m0 := hmem 0
    have m1 := hmem 1
    have m2 := hmem 2
    have m3 := hmem 3
    have m4 := hmem 4
    simp only [Matrix.cons_val] at m0 m1 m2 m3 m4
    have g1 : f1 ∈ ratSub := by
      have := add_mem m2 (mul_mem m4 m3); rwa [sub_add_cancel] at this
    have g0 : f0 ∈ ratSub := by
      have := add_mem m1 (mul_mem m4 g1); rwa [sub_add_cancel] at this
    have gc : c ∈ ratSub := by
      have := add_mem m0 (mul_mem m4 g0); rwa [sub_add_cancel] at this
    exact ⟨m4, g0, g1, m3, gc⟩
  · intro i j
    have hx := xs_mem_ratSub G (e i)
    fin_cases j
    · exact one_mem _
    · exact hx
    · exact pow_mem hx 2
    · exact pow_mem hx 3
    · exact Yv_mem_B51r G (e i)
  · exact fun i => mul_mem (xs_mem_ratSub G (e i)) (Yv_mem_B51r G (e i))
  · intro v hv
    have hv' : ∀ i, v 0 + xs G (e i) * v 1 + xs G (e i) ^ 2 * v 2 + xs G (e i) ^ 3 * v 3 +
        Yv G (e i) * v 4 = 0 := fun i => by
      have h1 := hv i
      simp only [Fin.sum_univ_five, Matrix.cons_val, one_mul] at h1
      exact h1
    set K : Polynomial Hyperreal := C (v 0 + v 4 * f0) + C (v 1 + v 4 * f1) * X +
      C (v 2 + v 4 * f2) * X ^ 2 + C (v 3) * X ^ 3 with hK
    have hKd : K.natDegree ≤ 3 := by rw [hK]; compute_degree
    have hz : K * (X - C ρ) + C (v 4 * c) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (fun i j hij => heinj (pair_inj hP hij) : Function.Injective fun i => xs G (e i))
        (fun i => ?_) ?_
      · simp only [hK, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X]
        linear_combination (xs G (e i) - ρ) * hv' i - v 4 * hYe i
      · rw [Fintype.card_fin]
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_C]; norm_num))
        refine lt_of_le_of_lt natDegree_mul_le ?_
        rw [natDegree_X_sub_C]; omega
    have h4 : v 4 = 0 := by
      have h1 := congrArg (eval ρ) hz
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_self, mul_zero, zero_add,
        eval_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hc
    have hK0 : K = 0 := by
      rw [h4, zero_mul, C_0, add_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_right (X_sub_C_ne_zero ρ)
    have hco : ∀ d, K.coeff d = 0 := fun d => by rw [hK0, coeff_zero]
    have k0 := hco 0
    have k1 := hco 1
    have k2 := hco 2
    have k3 := hco 3
    simp [hK, h4, coeff_X, coeff_C, coeff_X_pow] at k0 k1 k2 k3
    funext j
    fin_cases j
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact h4
  · intro i
    simp only [Fin.sum_univ_five, Matrix.cons_val, one_mul]
    linear_combination -hYe i
end P123
open P123
namespace P124
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
theorem pole51 (hP : Pair G H) : ∃ ρ, PoleData G H ρ := by
  obtain ⟨ρ, f0, f1, f2, c, hc, h⟩ := pole_raw hP
  obtain ⟨h1, h2, h3, h4, h5⟩ := pole_rat hP ρ f0 f1 f2 c hc h
  exact ⟨ρ, h1, f0, f1, f2, c, h2, h3, h4, h5, hc, h⟩
end P124
open P124
namespace P126
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
theorem pole_profile (hP : Pair G H) (hρ : PoleData G H ρ) :
    ∃ U : Fin n → Hyperreal, CProf G H 2 U ∧ ∀ i ∈ chg G H, U i = (xs G i - ρ)⁻¹ := by
  obtain ⟨_, f0, f1, f2, c, _, _, _, _, hc, h⟩ := hρ
  have h1 : CProf G H 2 (fun _ => 1) := cprof_mono (cprof_one G H) (by omega)
  have hx : CProf G H 1 (fun i => xs G i * 1) := cprof_mulx hP (cprof_one G H)
  have hx2 : CProf G H 2 (fun i => xs G i * (xs G i * 1)) := cprof_mulx hP hx
  have hx1 : CProf G H 2 (fun i => xs G i * 1) := cprof_mono hx (by omega)
  have hY : CProf G H 2 (fun i => Yv G i ^ 1) := cprof_Ypow hP 1
  have hZ := cprof_lin (cprof_lin (cprof_lin hY h1 (-f0)) hx1 (-f1)) hx2 (-f2)
  refine ⟨_, cprof_lin (cprof_lin h1 h1 (-1)) hZ c⁻¹, fun i hi => ?_⟩
  obtain ⟨h2, h3⟩ := h i hi
  have h4 : xs G i - ρ ≠ 0 := sub_ne_zero.mpr h2
  simp only [h3]
  field_simp
  ring
lemma poly_mom_B6a {ι : Type} (T : Finset ι) (w u : ι → Hyperreal) (Q : Polynomial Hyperreal)
    (h : ∀ a, Q.coeff a ≠ 0 → ∑ i ∈ T, w i * u i ^ a = 0) : ∑ i ∈ T, w i * Q.eval (u i) = 0 := by
  simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : Q.coeff a = 0
  · simp [ha]
  · calc _ = Q.coeff a * ∑ i ∈ T, w i * u i ^ a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h a ha, mul_zero]
theorem sIdx_spec (hP : Pair G H) (hρ : PoleData G H ρ) :
    1 ≤ sIdx G H ρ ∧ mrp G H ρ (sIdx G H ρ) ≠ 0 ∧
      ∀ a, 1 ≤ a → a < sIdx G H ρ → mrp G H ρ a = 0 := by
  have hne : {a | 1 ≤ a ∧ mrp G H ρ a ≠ 0}.Nonempty := by
    by_contra hno
    have h0 : ∀ a, 1 ≤ a → mrp G H ρ a = 0 := fun a ha => by
      by_contra h
      exact hno ⟨a, ha, h⟩
    obtain ⟨i, hi⟩ := (pair_chg hP).1
    obtain ⟨j, hij⟩ := (Finset.mem_filter.mp hi).2
    have hj := ((pair_chg hP).2 i j hij).2
    have hnρ : ∀ k ∈ chg G H, xs G k - ρ ≠ 0 := fun k hk => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hρ
      exact sub_ne_zero.mpr (h k hk).1
    set u : Fin n → Hyperreal := fun k => (xs G k - ρ)⁻¹ with hu
    set Q : Polynomial Hyperreal := X * ∏ k ∈ (chg G H).erase j, (X - C (u k)) with hQ
    have h1 := poly_mom_B6a Finset.univ (fun k => (dM G H i k : Hyperreal)) u Q (fun a ha => by
      rcases Nat.eq_zero_or_pos a with h | h
      · exact absurd (by rw [h, hQ]; simp) ha
      · exact congrFun (h0 a h) i)
    rw [Finset.sum_eq_single j] at h1
    · rcases mul_eq_zero.mp h1 with h | h
      · exact hij (by exact_mod_cast h)
      · rw [hQ, eval_mul, eval_X, eval_prod] at h
        rcases mul_eq_zero.mp h with h | h
        · exact inv_ne_zero (hnρ j hj) h
        · obtain ⟨k, hk, h⟩ := Finset.prod_eq_zero_iff.mp h
          rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
          have h5 := inv_injective h
          exact Finset.ne_of_mem_erase hk (pair_inj hP (sub_left_injective h5)).symm
    · intro k _ hk
      by_cases hd : dM G H i k = 0
      · simp [hd]
      · have hkS := ((pair_chg hP).2 i k hd).2
        have : Q.eval (u k) = 0 := by
          rw [hQ, eval_mul, eval_prod,
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, hkS⟩) (by simp), mul_zero]
        simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := Nat.sInf_mem hne
  refine ⟨h1.1, h1.2, fun a ha has => ?_⟩
  by_contra h
  exact Nat.notMem_of_lt_sInf has ⟨ha, h⟩
theorem row_data (hP : Pair G H) (hρ : PoleData G H ρ) (i : Fin n) (hi : i ∈ chg G H) :
    RowData (xs G) (dM G H i) ρ (pIdx G H) (sIdx G H ρ) := by
  have hs := sIdx_spec hP hρ
  refine ⟨pair_inj hP, dM_cases G H i, (Finset.mem_filter.mp hi).2, fun j hj => ?_,
    le_trans (by omega) (pIdx_bounds hP).1, hs.1,
    fun a ha => congrFun ((pIdx_spec hP).2 a ha) i, fun a h1 h2 => congrFun (hs.2.2 a h1 h2) i⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hρ
  exact (h j ((pair_chg hP).2 i j hj).2).1
lemma image_spec_B6a (hP : Pair G H) (f : Fin n → Hyperreal) :
    (∀ i, i ∉ chg G H → ∑ j, (dM G H i j : Hyperreal) * f j = 0) ∧
      ∀ g : Fin n → ℤ, kerM G H g →
        ∑ i, (g i : Hyperreal) * ∑ j, (dM G H i j : Hyperreal) * f j = 0 := by
  constructor
  · intro i hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : dM G H i j = 0 := by
      by_contra h
      exact hi ((pair_chg hP).2 i j h).1
    simp [this]
  · intro g hg
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : ∑ i, (dM G H j i : Hyperreal) * (g i : Hyperreal) = 0 := by exact_mod_cast hg j
    calc _ = f j * ∑ i, (dM G H j i : Hyperreal) * (g i : Hyperreal) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [dM_symm G H i j]; ring
      _ = 0 := by rw [h1, mul_zero]
theorem vsel_spec (hP : Pair G H) (hρ : PoleData G H ρ) :
    vsel G H ρ ≠ 0 ∧ (∀ i, i ∉ chg G H → vsel G H ρ i = 0) ∧
      ∀ g : Fin n → ℤ, kerM G H g → ∑ i, (g i : Hyperreal) * vsel G H ρ i = 0 := by
  unfold vsel
  split_ifs with h
  · exact ⟨(pIdx_spec hP).1, image_spec_B6a hP _⟩
  · exact ⟨(sIdx_spec hP hρ).2.1, image_spec_B6a hP _⟩
end P126
open P126
namespace P127
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
theorem row_bounds (hP : Pair G H) (hρ : PoleData G H ρ) (i : Fin n) (hi : i ∈ chg G H) :
    sIdx G H ρ ≤ lrow G H i ∧ pIdx G H + sIdx G H ρ ≤ lrow G H i + 2 ∧
      (ExtPole G H ρ → pIdx G H + sIdx G H ρ ≤ lrow G H i + 1) := by
  have h := row_bound (xs G) (dM G H i) ρ _ _ (row_data hP hρ i hi)
  refine ⟨h.1, h.2.1, fun hE => h.2.2 ?_⟩
  rcases hE with hE | hE
  · exact Or.inl fun j hj => hE j ((pair_chg hP).2 i j hj).2
  · exact Or.inr fun j hj => hE j ((pair_chg hP).2 i j hj).2
end P127
open P127
namespace P128
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma two_l_B61 (hP : Pair G H) (i : Fin n) (hi : i ∈ chg G H) :
    2 * sl (dM G H i) + 1 ≤ (chg G H).card := by
  have h0 : ∑ j, dM G H i j = 0 := by simpa [wc] using pair_ker_wc hP 0 i
  have h1 : ∀ j, dM G H i j = (if dM G H i j = 1 then 1 else 0) - if dM G H i j = -1 then 1 else 0 := by
    intro j
    rcases dM_cases G H i j with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole] at h0
  have h2 : (Finset.univ.filter fun j => dM G H i j = 1).card =
      (Finset.univ.filter fun j => dM G H i j = -1).card := by
    have := sub_eq_zero.mp h0
    exact_mod_cast this
  have hd : Disjoint (Finset.univ.filter fun j => dM G H i j = 1)
      (Finset.univ.filter fun j => dM G H i j = -1) := by
    rw [Finset.disjoint_filter]
    intro j _ h3 h4
    rw [h3] at h4
    exact absurd h4 (by norm_num)
  have hsub : (Finset.univ.filter fun j => dM G H i j = 1) ∪
      (Finset.univ.filter fun j => dM G H i j = -1) ⊆ (chg G H).erase i := by
    intro j hj
    have h3 : dM G H i j ≠ 0 := by
      rcases Finset.mem_union.mp hj with h | h <;> rw [(Finset.mem_filter.mp h).2] <;> norm_num
    refine Finset.mem_erase.mpr ⟨fun h => h3 (by rw [h, dM_self]), ((pair_chg hP).2 i j h3).2⟩
  have h5 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, ← h2, Finset.card_erase_of_mem hi] at h5
  have h6 : 0 < (chg G H).card := Finset.card_pos.mpr ⟨i, hi⟩
  unfold sl
  omega
theorem lem61 (hP : Pair G H) (hρ : PoleData G H ρ) (hE : ExtPole G H ρ) :
    2 * pIdx G H + 2 * sIdx G H ρ + 1 ≤ (chg G H).card := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (chg G H) (xs G) (pair_chg hP).1
  have hS : ∀ j, dM G H i j ≠ 0 → j ∈ chg G H := fun j hj => ((pair_chg hP).2 i j hj).2
  have h := extreme_row (xs G) (dM G H i) ρ _ _ (row_data hP hρ i hi) i (dM_self G H i)
    (recip hP i) ?_ (Or.inl fun j hj => lt_of_le_of_ne (hmin j (hS j hj)) fun h => hj ?_)
  · have := two_l_B61 hP i hi
    omega
  · rcases hE with hE | hE
    · exact Or.inl ⟨hE i hi, fun j hj => hE j (hS j hj)⟩
    · exact Or.inr ⟨hE i hi, fun j hj => hE j (hS j hj)⟩
  · rw [← pair_inj hP h, dM_self]
end P128
open P128
namespace P130
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma cprof_xpow_B611 (hP : Pair G H) (a : ℕ) : CProf G H a (fun i => xs G i ^ a) := by
  induction a with
  | zero => simpa using cprof_one G H
  | succ a ih => simpa only [pow_succ'] using cprof_mulx hP ih
lemma cprof_pow_B611 {d : ℕ} {U : Fin n → Hyperreal} (h : CProf G H d U) (a : ℕ) :
    CProf G H (d * a) (fun i => U i ^ a) := by
  induction a with
  | zero => simpa using cprof_one G H
  | succ a ih => simpa only [pow_succ, Nat.mul_succ] using cprof_mul ih h
lemma exists_W_B611 (hP : Pair G H) (hρ : PoleData G H ρ) :
    ∃ (W : Fin n → Hyperreal) (κ : Hyperreal), CProf G H (qIdx G H ρ - 1) W ∧ κ ≠ 0 ∧
      ∀ i, ∑ j, (dM G H i j : Hyperreal) * (xs G j * W j) = κ * vsel G H ρ i := by
  have hp := (pIdx_bounds hP).1
  by_cases h : pIdx G H = qIdx G H ρ
  · refine ⟨_, 1, cprof_xpow_B611 hP (qIdx G H ρ - 1), one_ne_zero, fun i => ?_⟩
    rw [vsel, ite_eq_left h, one_mul, mxp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_succ', ← h, Nat.sub_add_cancel (by omega)]
  · obtain ⟨U, hU, hUS⟩ := pole_profile hP hρ
    obtain ⟨hs1, hs2, hs3⟩ := sIdx_spec hP hρ
    have hnρ : ∀ k ∈ chg G H, xs G k - ρ ≠ 0 := fun k hk => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hρ
      exact sub_ne_zero.mpr (h k hk).1
    have hred : ∀ (i : Fin n) (f g : Fin n → Hyperreal), (∀ j ∈ chg G H, f j = g j) →
        ∑ j, (dM G H i j : Hyperreal) * f j = ∑ j, (dM G H i j : Hyperreal) * g j := by
      intro i f g hfg
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hd : dM G H i j = 0
      · simp [hd]
      · rw [hfg j ((pair_chg hP).2 i j hd).2]
    have hq : qIdx G H ρ = 2 * sIdx G H ρ + 1 + if ρ = 0 then 2 else 0 := by
      unfold qIdx at h ⊢
      omega
    by_cases h0 : ρ = 0
    · rw [ite_eq_left h0] at hq
      refine ⟨_, 1, cprof_mono (cprof_pow_B611 hU (sIdx G H ρ + 1)) (by omega), one_ne_zero,
        fun i => ?_⟩
      rw [vsel, ite_eq_right h, one_mul, mrp]
      refine hred i _ _ fun j hj => ?_
      have := hnρ j hj
      rw [hUS j hj, pow_succ]
      subst h0
      rw [sub_zero] at this ⊢
      field_simp
    · rw [ite_eq_right h0] at hq
      refine ⟨_, ρ, cprof_mono (cprof_pow_B611 hU (sIdx G H ρ)) (by omega), h0, fun i => ?_⟩
      rw [vsel, ite_eq_right h, mrp]
      obtain ⟨s, hs⟩ : ∃ s, sIdx G H ρ = s + 1 := ⟨sIdx G H ρ - 1, by omega⟩
      have hz : ∑ j, (dM G H i j : Hyperreal) * ((xs G j - ρ)⁻¹) ^ s = 0 := by
        rcases Nat.eq_zero_or_pos s with h1 | h1
        · rw [h1]; simpa [mxp] using congrFun (pair_mxp_low hP).1 i
        · exact congrFun (hs3 s h1 (by omega)) i
      rw [hred i _ (fun j => ((xs G j - ρ)⁻¹) ^ s + ρ * ((xs G j - ρ)⁻¹) ^ (sIdx G H ρ))
        fun j hj => ?_]
      · simp only [mul_add, Finset.sum_add_distrib]
        rw [hz, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · have := hnρ j hj
        rw [hUS j hj, hs, pow_succ]
        field_simp
        ring
lemma pair_vsel_B611 (hP : Pair G H) (hρ : PoleData G H ρ) {d : ℕ} {U : Fin n → Hyperreal}
    (hU : CProf G H d U) (hd : d + qIdx G H ρ + 1 < n) :
    ∑ i, xs G i * U i * vsel G H ρ i = 0 := by
  obtain ⟨W, κ, hW, hκ, hv⟩ := exists_W_B611 hP hρ
  have hq : 1 ≤ qIdx G H ρ := by
    have := (pIdx_bounds hP).1
    unfold qIdx
    omega
  have h := prof_pairing hP hU hW (by omega)
  refine (mul_eq_zero.mp (?_ : κ * _ = 0)).resolve_left hκ
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, ← hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem moments11 (hP : Pair G H) (hρ : PoleData G H ρ) :
    (∀ a, a + qIdx G H ρ + 1 ≤ n → ∑ i, vsel G H ρ i * xs G i ^ a = 0) ∧
      ∀ j, 1 ≤ j → j ≤ Jn G H ρ →
        ∑ i, xs G i * vsel G H ρ i * ((xs G i - ρ)⁻¹) ^ j = 0 := by
  constructor
  · intro a ha
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      have := (vsel_spec hP hρ).2.2 (wc G 0) (pair_ker_wc hP 0)
      simpa [wc] using this
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [← pair_vsel_B611 hP hρ (cprof_xpow_B611 hP b) (by omega)]
      exact Finset.sum_congr rfl fun i _ => by ring
  · intro j h1 h2
    obtain ⟨U, hU, hUS⟩ := pole_profile hP hρ
    unfold Jn at h2
    rw [← pair_vsel_B611 hP hρ (cprof_pow_B611 hU j) (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ chg G H
    · rw [hUS i hi]; ring
    · rw [(vsel_spec hP hρ).2.1 i hi]; ring
end P130
open P130
namespace P132
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma sum_sub_B612 (T : Finset (Fin n)) (f : Fin n → Hyperreal) (hf : ∀ i, i ∉ T → f i = 0) :
    ∑ i : T, f i = ∑ i, f i := by
  rw [Finset.sum_coe_sort T f]
  exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi => hf i hi
lemma prod_erase_B612 (T : Finset (Fin n)) (_ : DecidableEq T) (i : T) (f : Fin n → Hyperreal) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j ∈ T.erase i, f j := by
  refine Finset.prod_bij (fun j _ => (j : Fin n)) (fun j hj => ?_) (fun j _ k _ h => Subtype.ext h)
    (fun j hj => ?_) fun j _ => rfl
  · exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (Subtype.ext h), j.2⟩
  · exact ⟨⟨j, Finset.mem_of_mem_erase hj⟩, Finset.mem_erase.mpr
      ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
theorem lam12 (hP : Pair G H) (hρ : PoleData G H ρ) :
    ∃ L : Polynomial Hyperreal, L ≠ 0 ∧
      L.natDegree + (n - (chg G H).card) + 1 ≤ qIdx G H ρ ∧
      (∀ i ∈ chg G H, L.eval (xs G i) =
        (∏ j ∈ (chg G H).erase i, (xs G i - xs G j)) * vsel G H ρ i) ∧
      (X - C ρ) ^ Jn G H ρ ∣ X * L := by
  obtain ⟨hv0, hvS, _⟩ := vsel_spec hP hρ
  obtain ⟨hm1, hm2⟩ := moments11 hP hρ
  have hpb := (pIdx_bounds hP).2
  have hqp : qIdx G H ρ ≤ pIdx G H := min_le_left _ _
  have hmn : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have hinj : Function.Injective fun i : chg G H => xs G i :=
    fun a b h => Subtype.ext (pair_inj hP h)
  have hcard : Fintype.card (chg G H) = (chg G H).card := Fintype.card_coe _
  obtain ⟨L, hL1, hL2⟩ := interp_moments (fun i : chg G H => xs G i) hinj
    (fun i => vsel G H ρ i) (n - qIdx G H ρ) (fun j hj => by
      rw [← hm1 j (by omega)]
      exact sum_sub_B612 _ (fun i => vsel G H ρ i * xs G i ^ j) fun i hi => by simp [hvS i hi])
  rw [hcard] at hL2
  have hLe : ∀ i ∈ chg G H, L.eval (xs G i) =
      (∏ j ∈ (chg G H).erase i, (xs G i - xs G j)) * vsel G H ρ i := fun i hi => by
    rw [hL1 ⟨i, hi⟩, mul_comm]
    exact congrArg (· * _) (prod_erase_B612 _ _ ⟨i, hi⟩ fun j => xs G i - xs G j)
  have hL0 : L ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have hiS : i ∈ chg G H := by
      by_contra h
      exact hi (hvS i h)
    have h := hLe i hiS
    rw [eval_zero] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.mp h
      exact Finset.ne_of_mem_erase hj (pair_inj hP (sub_eq_zero.mp h)).symm
    · exact hi h
  have hdeg : L.natDegree + (n - qIdx G H ρ) + 1 ≤ (chg G H).card := by
    by_contra h
    exact hL0 (leadingCoeff_eq_zero.mp (hL2 L.natDegree (by omega)))
  refine ⟨L, hL0, by omega, hLe, ?_⟩
  have hnρ : ∀ i : chg G H, xs G i ≠ ρ := fun i => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hρ
    exact (h i i.2).1
  have hdiv := recip_div (fun i : chg G H => xs G i) (fun i => xs G i * vsel G H ρ i) ρ hnρ
    (Jn G H ρ) (fun j h1 h2 => by
      rw [← hm2 j h1 h2]
      exact sum_sub_B612 _ (fun i => xs G i * vsel G H ρ i * ((xs G i - ρ)⁻¹) ^ j)
        fun i hi => by simp [hvS i hi])
  convert hdiv using 1
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hinj (fun i => ?_) ?_
  · rw [eval_mul, eval_X, hL1, eval_finsetSum, Finset.sum_eq_single i]
    · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      ring
    · intro k _ hk
      rw [eval_mul, eval_prod]
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero ((@Finset.mem_erase _ (_) _ _ _).mpr ⟨hk.symm, Finset.mem_univ i⟩) (by simp))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hcard]
    refine max_lt ?_ ?_
    · rw [natDegree_X_mul hL0]; omega
    · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := (chg G H).card - 1) _ _
        fun i _ => ?_) (by omega)
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
      simp [Finset.card_erase_of_mem]
theorem m_upper (hP : Pair G H) (hρ : PoleData G H ρ) (h0 : ρ ≠ 0) :
    (chg G H).card + 3 * (n - (chg G H).card) ≤ 3 * qIdx G H ρ + 1 := by
  obtain ⟨L, hL0, hdeg, _, hdiv⟩ := lam12 hP hρ
  have hmn : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have hco : IsCoprime ((X - C ρ) ^ Jn G H ρ) (X : Polynomial Hyperreal) := by
    refine IsCoprime.pow_left ?_
    have := isCoprime_X_sub_C_of_isUnit_sub (R := Hyperreal) (a := ρ) (b := 0)
      (by simpa using h0)
    simpa using this
  have h1 := natDegree_le_of_dvd (hco.dvd_of_dvd_mul_left hdiv) hL0
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h1
  unfold Jn at h1
  omega
end P132
open P132
namespace P134
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma shifted_B62a (hP : Pair G H) (hρ : PoleData G H ρ) :
    (∀ a, a + qIdx G H ρ + 1 ≤ n → ∑ i, vsel G H ρ i * (xs G i - ρ) ^ a = 0) ∧
      ∀ j, 1 ≤ j → j + (if ρ = 0 then 1 else 0) ≤ Jn G H ρ →
        ∑ i, vsel G H ρ i * ((xs G i - ρ)⁻¹) ^ j = 0 := by
  obtain ⟨h1, h2⟩ := moments11 hP hρ
  obtain ⟨_, hvS, _⟩ := vsel_spec hP hρ
  have hnρ : ∀ i ∈ chg G H, xs G i - ρ ≠ 0 := fun i hi => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hρ
    exact sub_ne_zero.mpr (h i hi).1
  have hpos : ∀ a, a + qIdx G H ρ + 1 ≤ n → ∑ i, vsel G H ρ i * (xs G i - ρ) ^ a = 0 := by
    intro a ha
    simp only [sub_eq_add_neg, add_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    calc _ = ((-ρ) ^ (a - k) * (a.choose k : Hyperreal)) * ∑ i, vsel G H ρ i * xs G i ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h1 k (by omega), mul_zero]
  refine ⟨hpos, ?_⟩
  have hq : ∀ j, 1 ≤ j → j ≤ Jn G H ρ → qIdx G H ρ + 1 ≤ n := by
    intro j hj hJ
    unfold Jn at hJ
    omega
  by_cases h0 : ρ = 0
  · intro j hj hJ
    rw [ite_eq_left h0] at hJ
    rw [← h2 (j + 1) (by omega) hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ chg G H
    · have := hnρ i hi
      subst h0
      rw [sub_zero] at this ⊢
      rw [pow_succ]
      field_simp
    · rw [hvS i hi]; ring
  · have hst : ∀ j, ρ * ∑ i, vsel G H ρ i * ((xs G i - ρ)⁻¹) ^ (j + 1) =
        ∑ i, xs G i * vsel G H ρ i * ((xs G i - ρ)⁻¹) ^ (j + 1) -
          ∑ i, vsel G H ρ i * ((xs G i - ρ)⁻¹) ^ j := by
      intro j
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ chg G H
      · have := hnρ i hi
        rw [pow_succ]
        field_simp
        ring
      · rw [hvS i hi]; ring
    intro j hj
    rw [ite_eq_right h0, add_zero]
    induction j, hj using Nat.le_induction with
    | base =>
      intro hJ
      have h4 := hpos 0 (by have := hq 1 le_rfl hJ; omega)
      simp only [pow_zero] at h4
      refine (mul_eq_zero.mp ((hst 0).trans ?_)).resolve_left h0
      rw [h2 (0 + 1) le_rfl hJ]
      simp only [pow_zero]
      rw [h4, sub_zero]
    | succ j hj ih =>
      intro hJ
      refine (mul_eq_zero.mp ((hst j).trans ?_)).resolve_left h0
      rw [h2 (j + 1) (by omega) hJ, ih (by omega), sub_zero]
lemma ext_test_B62a (hP : Pair G H) (hρ : PoleData G H ρ) (hE : ExtPole G H ρ) (T : Finset (Fin n))
    (hTS : T ⊆ chg G H) (hT : ∀ i, i ∉ T → vsel G H ρ i = 0) (hq : qIdx G H ρ + 1 ≤ n) :
    (Jn G H ρ - if ρ = 0 then 1 else 0) + (n - 1 - qIdx G H ρ) +
      (T.image fun i => G.degree i).card + 1 ≤ T.card := by
  obtain ⟨hv0, _, hker⟩ := vsel_spec hP hρ
  obtain ⟨h1, h2⟩ := shifted_B62a hP hρ
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ i ∈ chg G H, 0 < (σ : Hyperreal) * (xs G i - ρ) := by
    rcases hE with hE | hE
    · exact ⟨1, Or.inl rfl, fun i hi => by simpa using hE i hi⟩
    · exact ⟨-1, Or.inr rfl, fun i hi => by simpa using hE i hi⟩
  have hσ0 : (σ : Hyperreal) ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ1 : Function.Injective fun m : ℕ => σ * (m : ℤ) := by
    intro a b hab
    rcases hσ with h | h <;> simp only [h] at hab <;> omega
  have hcard : Fintype.card T = T.card := Fintype.card_coe _
  have him : (Finset.univ.image fun i : T => σ * (G.degree i : ℤ)).card =
      (T.image fun i => G.degree i).card := by
    rw [← Finset.card_image_of_injective _ hσ1]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_exists_and_eq_and]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e⟩, fun ⟨a, h, e⟩ => ⟨a, h, e⟩⟩
  rw [← hcard, ← him]
  refine laurent_test_classes (fun i : T => (σ : Hyperreal) * (xs G i - ρ)) ?_ ?_
    (fun i => vsel G H ρ i) ?_ _ _ ?_ _ ?_ ?_
  · intro a b hab
    exact Subtype.ext (pair_inj hP (sub_left_injective (mul_left_cancel₀ hσ0 hab)))
  · exact fun i => hpos i (hTS i.2)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have hiT : i ∈ T := by
      by_contra h
      exact hi (hT i h)
    exact Function.ne_iff.mpr ⟨⟨i, hiT⟩, hi⟩
  · intro k hk1 hk2
    have key : ∑ i, vsel G H ρ i * (xs G i - ρ) ^ k = 0 := by
      rcases le_or_gt 0 k with h | h
      · lift k to ℕ using h
        simp only [zpow_natCast]
        exact h1 k (by omega)
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by omega⟩
        simp only [zpow_neg, zpow_natCast, ← inv_pow]
        exact h2 j (by omega) (by omega)
    rw [sum_sub_B612 T (fun i => vsel G H ρ i * ((σ : Hyperreal) * (xs G i - ρ)) ^ k)
      fun i hi => by simp [hT i hi]]
    calc _ = (σ : Hyperreal) ^ k * ∑ i, vsel G H ρ i * (xs G i - ρ) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_zpow]; ring
      _ = 0 := by rw [key, mul_zero]
  · intro i i' h
    rcases hσ with h3 | h3 <;> simp only [h3] at h ⊢
    · have := xs_lt_of_degree_lt G i i' (by omega)
      simpa using this
    · have := xs_lt_of_degree_lt G i' i (by omega)
      simpa using this
  · intro b
    rw [Finset.sum_filter,
      sum_sub_B612 T (fun i => if σ * (G.degree i : ℤ) = b then vsel G H ρ i else 0)
        fun i hi => by simp [hT i hi]]
    by_cases hb : ∃ m : ℕ, σ * (m : ℤ) = b
    · obtain ⟨m, rfl⟩ := hb
      refine Eq.trans ?_ (hker _ (deg_balance hP m))
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : G.degree i = m
      · simp [ind, h]
      · have : ¬ σ * (G.degree i : ℤ) = σ * (m : ℤ) := fun h' => h (hσ1 h')
        simp [ind, h, this]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun h => hb ⟨_, h⟩]
theorem ext_cases (hP : Pair G H) (hρ : PoleData G H ρ) (hE : ExtPole G H ρ) :
    ρ = 0 ∧ (((chg G H).card = n ∧ (dS G H).card = 2) ∨
      ((chg G H).card = n ∧ (dS G H).card = 3) ∨
      ((chg G H).card + 1 = n ∧ (dS G H).card = 2)) := by
  have hmn : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h42 := lem42 hP
  have h61 := lem61 hP hρ hE
  have hp2 := (pIdx_bounds hP).1
  have hs1 := (sIdx_spec hP hρ).1
  have hq : qIdx G H ρ = min (pIdx G H) (2 * sIdx G H ρ + 1 + if ρ = 0 then 2 else 0) := rfl
  have ht := ext_test_B62a hP hρ hE _ subset_rfl (vsel_spec hP hρ).2.1 (by omega)
  have hD1 : 1 ≤ (dS G H).card :=
    Finset.card_pos.mpr ((pair_chg hP).1.image _)
  have hD2 := two_degrees hP
  change (Jn G H ρ - if ρ = 0 then 1 else 0) + (n - 1 - qIdx G H ρ) + (dS G H).card + 1 ≤ _ at ht
  have hJ : Jn G H ρ = (n - qIdx G H ρ - 2) / 2 := rfl
  by_cases h0 : ρ = 0
  · simp only [h0, ite_true] at hq ht hJ h61
    refine ⟨h0, ?_⟩
    omega
  · simp only [h0, ite_false] at hq ht
    omega
end P134
open P134
namespace P136
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma row_sum_B62b (K : SimpleGraph (Fin n)) (i : Fin n) :
    ∑ j, aE Hyperreal K i j = (K.degree i : Hyperreal) := by
  simp [aE, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
lemma deg_profile_B62b (hP : Pair G H) (hρ : PoleData G H ρ) (h0 : ρ = 0)
    (he : n ≤ (chg G H).card + 1) :
    CProf G H (3 + (n - (chg G H).card)) (fun i => (G.degree i : Hyperreal)) := by
  obtain ⟨U, hU, hUS⟩ := pole_profile hP hρ
  have hmn : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have hxU : ∀ j ∈ chg G H, xs G j * U j = 1 := fun j hj => by
    rw [hUS j hj, h0, sub_zero, mul_inv_cancel₀ (xs_pos G j).ne']
  have hdeg : ∀ i, (H.degree i : Hyperreal) = (G.degree i : Hyperreal) := fun i => by
    have h := congrFun (pair_wc hP 1) i
    rw [wc_one, wc_one] at h
    exact_mod_cast h.symm
  have hA := Prof.adj hU
  rw [← pair_xs hP] at hA
  rcases Nat.lt_or_ge (chg G H).card n with hlt | hge
  · obtain ⟨r, hr⟩ : ∃ r, (chg G H)ᶜ = {r} := by
      rw [← Finset.card_eq_one, Finset.card_compl, Fintype.card_fin]
      omega
    have hr' : ∀ j, j ≠ r → j ∈ chg G H := fun j hj => by
      by_contra h
      have := Finset.mem_compl.mpr h
      rw [hr, Finset.mem_singleton] at this
      exact hj this
    have hB := Prof.adj (cprof_lin (cprof_mulx hP hU)
      (cprof_mono (cprof_one G H) (show 0 ≤ 2 + 1 by omega)) (-1))
    rw [← pair_xs hP] at hB
    have hC := Prof.lin (Prof.mono hA (show 2 + 1 ≤ 2 + 1 + 1 by omega)) hB (-(xs G r)⁻¹)
    have key : ∀ (K : SimpleGraph (Fin n)) (i : Fin n),
        ∑ j, aE Hyperreal K i j * (xs G j * U j) + -(xs G r)⁻¹ *
          ∑ j, aE Hyperreal K i j * (xs G j * (xs G j * U j + -1 * 1)) = K.degree i := by
      intro K i
      rw [← row_sum_B62b, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = r
      · subst hj
        have := (xs_pos G j).ne'
        field_simp
        ring
      · rw [hxU j (hr' j hj)]; ring
    simp only [key, hdeg] at hC
    rw [show 3 + (n - (chg G H).card) = 2 + 1 + 1 by omega]
    exact hC
  · have hall : ∀ j, j ∈ chg G H := fun j => by
      have : chg G H = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      rw [this]; exact Finset.mem_univ j
    have key : ∀ (K : SimpleGraph (Fin n)) (i : Fin n),
        ∑ j, aE Hyperreal K i j * (xs G j * U j) = K.degree i := by
      intro K i
      rw [← row_sum_B62b]
      exact Finset.sum_congr rfl fun j _ => by rw [hxU j (hall j), mul_one]
    simp only [key, hdeg] at hA
    exact cprof_mono hA (by omega)
lemma interp_profile_B62b {c : ℕ} {f : Fin n → Hyperreal} (hf : CProf G H c f) (b : ℕ)
    (A : Finset ℕ) : CProf G H (c * A.card)
      (fun i => ∏ k ∈ A, ((b : Hyperreal) - k)⁻¹ * (f i - k)) := by
  induction A using Finset.induction_on with
  | empty => simpa using cprof_one G H
  | insert k A hk ih =>
    have h1 : CProf G H c (fun _ => 1) := cprof_mono (cprof_one G H) (by omega)
    have h2 := cprof_lin (cprof_lin h1 h1 (((b : Hyperreal) - k)⁻¹ * (-k) - 1)) hf
      (((b : Hyperreal) - k)⁻¹)
    have h3 := cprof_mul h2 ih
    rw [Finset.card_insert_of_notMem hk, show c * (A.card + 1) = c + c * A.card by ring]
    simp only [Finset.prod_insert hk]
    convert h3 using 3; ring
theorem ext_zero_false (hP : Pair G H) (hρ : PoleData G H ρ) (hE : ExtPole G H ρ) (h0 : ρ = 0) :
    False := by
  have hcases := (ext_cases hP hρ hE).2
  have hmn : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h42 := lem42 hP
  have h61 := lem61 hP hρ hE
  have hp2 := (pIdx_bounds hP).1
  have hs1 := (sIdx_spec hP hρ).1
  have hq : qIdx G H ρ = min (pIdx G H) (2 * sIdx G H ρ + 1 + if ρ = 0 then 2 else 0) := rfl
  have hJ : Jn G H ρ = (n - qIdx G H ρ - 2) / 2 := rfl
  rw [ite_eq_left h0] at hq
  obtain ⟨hv0, hvS, hker⟩ := vsel_spec hP hρ
  have ht := ext_test_B62a hP hρ hE _ subset_rfl hvS (by omega)
  change _ + _ + (dS G H).card + 1 ≤ _ at ht
  rw [ite_eq_left h0] at ht
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (dS G H)
    (fun b => ((chg G H).filter fun i => G.degree i = b).card) ((pair_chg hP).1.image _)
  set Cs := (chg G H).filter fun i => G.degree i = b with hCs
  have hsum : (dS G H).card * Cs.card ≤ (chg G H).card := by
    have h1 := Finset.card_eq_sum_card_image (fun i => G.degree i) (chg G H)
    have h2 := Finset.card_nsmul_le_sum (dS G H) _ _ hbmin
    rw [smul_eq_mul] at h2
    exact h2.trans h1.symm.le
  have hC2 : 2 ≤ Cs.card := by
    obtain ⟨i, hi, hib⟩ := Finset.mem_image.mp hb
    obtain ⟨j, hj, hji, hjb⟩ := class_two hP _ (deg_balance hP b) i hi hib
    exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hib⟩, j,
      Finset.mem_filter.mpr ⟨hj, hjb⟩, hji.symm⟩
  have hI := interp_profile_B62b (deg_profile_B62b hP hρ h0 (by omega)) b ((dS G H).erase b)
  rw [Finset.card_erase_of_mem hb] at hI
  set c := (3 + (n - (chg G H).card)) * ((dS G H).card - 1) with hc
  have hIS : ∀ i ∈ chg G H, ∏ k ∈ (dS G H).erase b, ((b : Hyperreal) - k)⁻¹ *
      ((G.degree i : Hyperreal) - k) = if G.degree i = b then 1 else 0 := by
    intro i hi
    split_ifs with h
    · refine Finset.prod_eq_one fun k hk => ?_
      rw [h]
      refine inv_mul_cancel₀ (sub_ne_zero.mpr fun h' => ?_)
      exact Finset.ne_of_mem_erase hk (by exact_mod_cast h'.symm)
    · refine Finset.prod_eq_zero (i := G.degree i)
        (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem _ hi⟩) ?_
      rw [sub_self, mul_zero]
  have hmom : ∀ a, a + c + qIdx G H ρ + 1 ≤ n → ∑ i ∈ Cs, vsel G H ρ i * xs G i ^ a = 0 := by
    intro a ha
    have hext : ∑ i ∈ Cs, vsel G H ρ i * xs G i ^ a =
        ∑ i, if G.degree i = b then vsel G H ρ i * xs G i ^ a else 0 := by
      rw [hCs, Finset.sum_filter]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hvS i hi]
    rw [hext]
    rcases Nat.eq_zero_or_pos a with h1 | h1
    · refine Eq.trans ?_ (hker _ (deg_balance hP b))
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : G.degree i = b <;> simp [ind, h, h1]
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      refine Eq.trans ?_ (pair_vsel_B611 hP hρ (cprof_mul (cprof_xpow_B611 hP a') hI) (by omega))
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ chg G H
      · rw [hIS i hi]
        split_ifs <;> ring
      · simp [hvS i hi]
  have hbud : Cs.card + c + qIdx G H ρ ≤ n := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hsum ht
      rw [h2, show n - (chg G H).card = 0 by omega] at hc
      omega
    · rw [h2] at hsum ht
      rw [h2, show n - (chg G H).card = 0 by omega] at hc
      omega
    · rw [h2] at hsum ht
      rw [h2, show n - (chg G H).card = 1 by omega] at hc
      omega
  have hvC : ∀ i ∈ Cs, vsel G H ρ i = 0 := by
    intro i hi
    have h1 := poly_mom_B6a Cs (vsel G H ρ) (xs G) (∏ k ∈ Cs.erase i, (X - C (xs G k)))
      (fun a ha => by
        have h2 := le_natDegree_of_ne_zero ha
        rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _] at h2
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hi] at h2
        exact hmom a (by omega))
    rw [Finset.sum_eq_single i] at h1
    · refine (mul_eq_zero.mp h1).resolve_right ?_
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k hk h => ?_
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
      exact Finset.ne_of_mem_erase hk (pair_inj hP h).symm
    · intro k hk hki
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, hk⟩) (by simp), mul_zero]
    · intro h; exact absurd hi h
  have hsub : Cs ⊆ chg G H := Finset.filter_subset _ _
  have ht2 := ext_test_B62a hP hρ hE (chg G H \ Cs) Finset.sdiff_subset (fun i hi => by
    by_cases h : i ∈ chg G H
    · refine hvC i ?_
      by_contra h'
      exact hi (Finset.mem_sdiff.mpr ⟨h, h'⟩)
    · exact hvS i h) (by omega)
  have him : (chg G H \ Cs).image (fun i => G.degree i) = (dS G H).erase b := by
    ext k
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_erase, dS, hCs, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨hi, h1⟩, rfl⟩
      exact ⟨fun h => h1 ⟨hi, h⟩, i, hi, rfl⟩
    · rintro ⟨h, i, hi, rfl⟩
      exact ⟨i, ⟨hi, fun h1 => h h1.2⟩, rfl⟩
  rw [him, Finset.card_erase_of_mem hb, Finset.card_sdiff_of_subset hsub, ite_eq_left h0] at ht2
  obtain ⟨hD, hpq, hm3⟩ : (dS G H).card = 2 ∧ pIdx G H = qIdx G H ρ ∧
      (chg G H).card + 1 ≤ 3 * qIdx G H ρ := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hsum ht ht2 ⊢ <;> omega
  obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp
    (show ((dS G H).erase b).card = 1 by rw [Finset.card_erase_of_mem hb]; omega)
  have hbb : b' ≠ b := Finset.ne_of_mem_erase (hb' ▸ Finset.mem_singleton_self b')
  have hdeg : ∀ j ∈ chg G H, j ∉ Cs → G.degree j = b' := fun j hj hjC => by
    have : G.degree j ∈ (dS G H).erase b := Finset.mem_erase.mpr
      ⟨fun h => hjC (Finset.mem_filter.mpr ⟨hj, h⟩), Finset.mem_image_of_mem _ hj⟩
    rwa [hb', Finset.mem_singleton] at this
  have hCne : Cs.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hext⟩ : ∃ i ∈ Cs, (∀ j ∈ chg G H, j ≠ i → xs G i < xs G j) ∨
      (∀ j ∈ chg G H, j ≠ i → xs G j < xs G i) := by
    rcases lt_or_gt_of_ne hbb with h | h
    · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Cs (xs G) hCne
      refine ⟨i, hi, Or.inr fun j hj hji => ?_⟩
      by_cases hjC : j ∈ Cs
      · exact lt_of_le_of_ne (hm j hjC) fun h' => hji (pair_inj hP h')
      · refine xs_lt_of_degree_lt G j i ?_
        rw [hdeg j hj hjC, (Finset.mem_filter.mp hi).2]; exact h
    · obtain ⟨i, hi, hm⟩ := Finset.exists_min_image Cs (xs G) hCne
      refine ⟨i, hi, Or.inl fun j hj hji => ?_⟩
      by_cases hjC : j ∈ Cs
      · exact lt_of_le_of_ne (hm j hjC) fun h' => hji (pair_inj hP h').symm
      · refine xs_lt_of_degree_lt G i j ?_
        rw [hdeg j hj hjC, (Finset.mem_filter.mp hi).2]; exact h
  have hiS := hsub hi
  have hvi := hvC i hi
  rw [vsel, ite_eq_left hpq] at hvi
  have hS : ∀ j, dM G H i j ≠ 0 → j ∈ chg G H := fun j hj => ((pair_chg hP).2 i j hj).2
  have hji : ∀ j, dM G H i j ≠ 0 → j ≠ i := fun j hj h => hj (by rw [h, dM_self])
  obtain ⟨r1, r2, r3, r4, _, r6, r7, r8⟩ := row_data hP hρ i hiS
  have hrow : RowData (xs G) (dM G H i) ρ (pIdx G H + 1) (sIdx G H ρ) := by
    refine ⟨r1, r2, r3, r4, by omega, r6, fun a ha => ?_, r8⟩
    rcases Nat.lt_or_ge a (pIdx G H) with h | h
    · exact r7 a h
    · obtain rfl : a = pIdx G H := by omega
      exact hvi
  have hfin := extreme_row (xs G) (dM G H i) ρ _ _ hrow i (dM_self G H i) (recip hP i)
    (by
      rcases hE with hE | hE
      · exact Or.inl ⟨hE i hiS, fun j hj => hE j (hS j hj)⟩
      · exact Or.inr ⟨hE i hiS, fun j hj => hE j (hS j hj)⟩)
    (by
      rcases hext with h | h
      · exact Or.inl fun j hj => h j (hS j hj) (hji j hj)
      · exact Or.inr fun j hj => h j (hS j hj) (hji j hj))
  have h2l := two_l_B61 hP i hiS
  omega
end P136
open P136
namespace P137
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
theorem lem62 (hP : Pair G H) (hρ : PoleData G H ρ) : ¬ ExtPole G H ρ :=
  fun hE => ext_zero_false hP hρ hE (ext_cases hP hρ hE).1
theorem rho_ne_zero (hP : Pair G H) (hρ : PoleData G H ρ) : ρ ≠ 0 := by
  intro h0
  refine lem62 hP hρ (Or.inl fun i _ => ?_)
  rw [h0]
  exact xs_pos G i
end P137
open P137
namespace P138
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
theorem q_le (hP : Pair G H) (hρ : PoleData G H ρ) :
    qIdx G H ρ ≤ pIdx G H ∧ qIdx G H ρ ≤ 2 * sIdx G H ρ + 1 := by
  have h0 := rho_ne_zero hP hρ
  unfold qIdx
  simp only [h0, ite_false, add_zero]
  exact ⟨min_le_left _ _, min_le_right _ _⟩
theorem q_ge_five (hP : Pair G H) (hρ : PoleData G H ρ) : 5 ≤ qIdx G H ρ := by
  have h1 := m_upper hP hρ (rho_ne_zero hP hρ)
  have h2 : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  have h3 := hP.1
  omega
theorem p_s_ge (hP : Pair G H) (hρ : PoleData G H ρ) : 5 ≤ pIdx G H ∧ 2 ≤ sIdx G H ρ := by
  have h1 := q_ge_five hP hρ
  have h2 := q_le hP hρ
  omega
end P138
open P138
namespace P139
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
theorem lem71 (hP : Pair G H) (hρ : PoleData G H ρ) (i : Fin n) (hi : i ∈ chg G H)
    (hend : ((chg G H).filter fun j => xs G j < xs G i).card ≤ 1 ∨
      ((chg G H).filter fun j => xs G i < xs G j).card ≤ 1) :
    pIdx G H + sIdx G H ρ ≤ lrow G H i + 1 := by
  have hS : ∀ j, dM G H i j ≠ 0 → j ∈ chg G H := fun j hj => ((pair_chg hP).2 i j hj).2
  have hne : xs G i ≠ ρ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hρ
    exact (h i hi).1
  refine end_row (xs G) (dM G H i) ρ _ _ (row_data hP hρ i hi) (p_s_ge hP hρ).2 i (dM_self G H i)
    hne (recip hP i) ?_
  rcases hend with h | h
  · refine Or.inl ((Finset.card_le_card fun j hj => ?_).trans h)
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hS j h1, h2⟩
  · refine Or.inr ((Finset.card_le_card fun j hj => ?_).trans h)
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hS j h1, h2⟩
end P139
open P139
namespace P141
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma supp_B715 (hP : Pair G H) (i : Fin n) :
    (Finset.univ.filter fun j => dM G H i j ≠ 0).card = 2 * lrow G H i := by
  have h0 : ∑ j, dM G H i j = 0 := by simpa [wc] using pair_ker_wc hP 0 i
  have h1 : ((Finset.univ.filter fun j => dM G H i j ≠ 0).card : ℤ) =
      ∑ j, (2 * (if dM G H i j = 1 then 1 else 0) - dM G H i j) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases dM_cases G H i j with h | h | h <;> simp [h]
  rw [Finset.sum_sub_distrib, h0, ← Finset.mul_sum, Finset.sum_boole] at h1
  unfold lrow
  have h2 : ((Finset.univ.filter fun j => dM G H i j ≠ 0).card : ℤ) =
    ((2 * (Finset.univ.filter fun j => dM G H i j = 1).card : ℕ) : ℤ) := by
    rw [h1]; push_cast; ring
  exact_mod_cast h2
lemma supp_sub_B715 (hP : Pair G H) (i : Fin n) :
    (Finset.univ.filter fun j => dM G H i j ≠ 0) ⊆ (chg G H).erase i := fun j hj => by
  have h := (Finset.mem_filter.mp hj).2
  refine Finset.mem_erase.mpr ⟨?_, ((pair_chg hP).2 i j h).2⟩
  rintro rfl
  exact h (dM_self G H j)
lemma parity_B715 (hP : Pair G H) (i : Fin n) (hi : i ∈ chg G H)
    (hf : 2 * lrow G H i + 1 = (chg G H).card) (b : ℕ) :
    Even (((chg G H).erase i).filter fun j => G.degree j = b).card := by
  have he : (Finset.univ.filter fun j => dM G H i j ≠ 0) = (chg G H).erase i := by
    refine Finset.eq_of_subset_of_card_le (supp_sub_B715 hP i) ?_
    rw [supp_B715 hP i, Finset.card_erase_of_mem hi]
    omega
  have h0 : ∑ j ∈ ((chg G H).erase i).filter (fun j => G.degree j = b), dM G H i j = 0 := by
    rw [← deg_balance hP b i, ← he, Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ind
    by_cases h1 : dM G H i j = 0 <;> by_cases h2 : G.degree j = b <;> simp [h1, h2]
  set T := ((chg G H).erase i).filter fun j => G.degree j = b with hT
  have h1 : ∑ j ∈ T, dM G H i j = ∑ j ∈ T, (1 - 2 * (if dM G H i j = -1 then 1 else 0) : ℤ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2 := (Finset.mem_filter.mp hj).1
    rw [← he] at h2
    rcases dM_cases G H i j with h | h | h
    · exact absurd h (Finset.mem_filter.mp h2).2
    · simp [h]
    · simp [h]
  rw [h0, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact ⟨(T.filter fun j => dM G H i j = -1).card, by omega⟩
theorem narrow15 (hP : Pair G H) (hρ : PoleData G H ρ) :
    chg G H = Finset.univ ∧ 2 * pIdx G H + 2 * sIdx G H ρ ≤ n ∧ n ≤ 3 * qIdx G H ρ + 1 ∧
      (∀ i, pIdx G H + sIdx G H ρ ≤ G.degree i + 1 ∧
        G.degree i + pIdx G H + sIdx G H ρ ≤ n) ∧
      2 ≤ (dS G H).card ∧ (dS G H).card + 2 * pIdx G H + 2 * sIdx G H ρ ≤ n + 2 := by
  have hmu := m_upper hP hρ (rho_ne_zero hP hρ)
  obtain ⟨hq1, hq2⟩ := q_le hP hρ
  have hmn : (chg G H).card ≤ n := by simpa using Finset.card_le_univ (chg G H)
  obtain ⟨a, ha, hamin⟩ := (chg G H).exists_min_image (xs G) (pair_chg hP).1
  obtain ⟨z, hz, hzmax⟩ := (chg G H).exists_max_image (xs G) (pair_chg hP).1
  have hla := lem71 hP hρ a ha (Or.inl (by
    rw [Finset.filter_eq_empty_iff.mpr fun j hj => not_lt.mpr (hamin j hj)]; simp))
  have hlz := lem71 hP hρ z hz (Or.inr (by
    rw [Finset.filter_eq_empty_iff.mpr fun j hj => not_lt.mpr (hzmax j hj)]; simp))
  have hlen : ∀ i ∈ chg G H, 2 * lrow G H i + 1 ≤ (chg G H).card := fun i hi => by
    have h := Finset.card_le_card (supp_sub_B715 hP i)
    rw [supp_B715 hP i, Finset.card_erase_of_mem hi] at h
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hla' := hlen a ha
  have hlz' := hlen z hz
  have hda : ∀ i ∈ chg G H, G.degree a ≤ G.degree i := fun i hi => by
    by_contra h
    exact absurd (xs_lt_of_degree_lt G i a (not_le.mp h)) (not_lt.mpr (hamin i hi))
  have hdz : ∀ i ∈ chg G H, G.degree i ≤ G.degree z := fun i hi => by
    by_contra h
    exact absurd (xs_lt_of_degree_lt G z i (not_le.mp h)) (not_lt.mpr (hzmax i hi))
  have hD := two_degrees hP (by omega)
  have hne : G.degree a ≠ G.degree z := fun h => by
    have h1 : dS G H ⊆ {G.degree a} := fun d hd => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      have h2 := hda i hi
      have h3 := hdz i hi
      exact Finset.mem_singleton.mpr (by omega)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_singleton] at h2
    omega
  have hm : 2 * pIdx G H + 2 * sIdx G H ρ ≤ (chg G H).card := by
    by_contra hlt
    have p1 := parity_B715 hP a ha (by omega) (G.degree a)
    have p2 := parity_B715 hP z hz (by omega) (G.degree a)
    rw [Finset.filter_erase, Finset.card_erase_of_mem
      (a := a) (Finset.mem_filter.mpr ⟨ha, rfl⟩ :
        a ∈ (chg G H).filter fun j => G.degree j = G.degree a)] at p1
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem
      (fun h => hne (Finset.mem_filter.mp h).2.symm)] at p2
    have h3 : 0 < ((chg G H).filter fun j => G.degree j = G.degree a).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    obtain ⟨u, hu⟩ := p1
    obtain ⟨v, hv⟩ := p2
    omega
  have hcn : (chg G H).card = n := by omega
  have huniv : chg G H = Finset.univ := (Finset.card_eq_iff_eq_univ _).mp (by simpa using hcn)
  have hmem : ∀ i, i ∈ chg G H := fun i => by rw [huniv]; exact Finset.mem_univ i
  have hlow : lrow G H a ≤ G.degree a := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun j hj => ?_
    have h := (Finset.mem_filter.mp hj).2
    rw [SimpleGraph.mem_neighborFinset]
    by_contra h2
    unfold dM aE at h
    rw [ite_eq_right h2] at h
    split_ifs at h <;> omega
  have hhigh : G.degree z + lrow G H z + 1 ≤ n := by
    have h1 : (Finset.univ.filter fun j => dM G H z j = -1).card = lrow G H z := by
      have h2 := supp_B715 hP z
      have h3 : (Finset.univ.filter fun j => dM G H z j ≠ 0) =
          (Finset.univ.filter fun j => dM G H z j = 1) ∪
            (Finset.univ.filter fun j => dM G H z j = -1) := by
        ext j
        rcases dM_cases G H z j with h | h | h <;> simp [h]
      rw [h3, Finset.card_union_of_disjoint] at h2
      · unfold lrow at h2 ⊢; omega
      · rw [Finset.disjoint_left]
        intro j h4 h5
        have h6 := (Finset.mem_filter.mp h4).2
        have h7 := (Finset.mem_filter.mp h5).2
        omega
    have hzn : z ∉ G.neighborFinset z := by simp
    have h4 : Disjoint (insert z (G.neighborFinset z))
        (Finset.univ.filter fun j => dM G H z j = -1) := by
      rw [Finset.disjoint_left]
      intro j h5 h6
      have h6 := (Finset.mem_filter.mp h6).2
      rcases Finset.mem_insert.mp h5 with rfl | h5
      · rw [dM_self] at h6; omega
      · rw [SimpleGraph.mem_neighborFinset] at h5
        unfold dM aE at h6
        rw [ite_eq_left h5] at h6
        split_ifs at h6 <;> omega
    have h5 := Finset.card_le_univ ((insert z (G.neighborFinset z)) ∪
      (Finset.univ.filter fun j => dM G H z j = -1))
    rw [Finset.card_union_of_disjoint h4, Finset.card_insert_of_notMem hzn, h1,
      SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_fin] at h5
    omega
  have hwin : ∀ i, pIdx G H + sIdx G H ρ ≤ G.degree i + 1 ∧
      G.degree i + pIdx G H + sIdx G H ρ ≤ n := fun i => by
    have h1 := hda i (hmem i)
    have h2 := hdz i (hmem i)
    omega
  refine ⟨huniv, by omega, by omega, hwin, hD, ?_⟩
  have hsub : dS G H ⊆ Finset.Icc (pIdx G H + sIdx G H ρ - 1) (n - pIdx G H - sIdx G H ρ) :=
    fun d hd => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
      have := hwin i
      exact Finset.mem_Icc.mpr (by omega)
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 := (p_s_ge hP hρ).1
  omega
end P141
open P141
namespace P143
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma unch_B716 (hP : Pair G H) (P : Fin n → Prop) (hk : kerM G H (ind P)) (i : Fin n) :
    |2 * nb G (Finset.univ.filter P) i - (Finset.univ.filter P).card + (if P i then 1 else 0)| +
      |2 * (G.degree i - nb G (Finset.univ.filter P) i) - (n - (Finset.univ.filter P).card) +
        (if P i then 0 else 1)| ≤ (n : ℤ) - 1 - 2 * lrow G H i := by
  have h0 : ∑ j, dM G H i j = 0 := by simpa [wc] using pair_ker_wc hP 0 i
  have hc : ((Finset.univ.filter P).card : ℤ) = ∑ j, if P j then 1 else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  have hn : (n : ℤ) = ∑ _j : Fin n, 1 := by simp
  have hnb : nb G (Finset.univ.filter P) i = ∑ j, if P j then aE ℤ G i j else 0 := by
    rw [nb, Finset.sum_filter]
  have hd : (G.degree i : ℤ) = ∑ j, aE ℤ G i j := by
    rw [← wc_one]; simp [wc]
  have hi1 : (if P i then 1 else 0 : ℤ) = ∑ j, if j = i then (if P j then 1 else 0) else 0 := by
    simp
  have hi2 : (if P i then 0 else 1 : ℤ) = ∑ j, if j = i then (if P j then 0 else 1) else 0 := by
    simp
  have hl : (lrow G H i : ℤ) = ∑ j, if dM G H i j = 1 then 1 else 0 := by
    rw [lrow, Finset.card_filter]; push_cast; rfl
  have hk' : ∑ j, dM G H i j * (if P j then 1 else 0) = 0 := hk i
  have hone : (1 : ℤ) = ∑ j, if j = i then 1 else 0 := by simp
  have e1 : 2 * nb G (Finset.univ.filter P) i - (Finset.univ.filter P).card +
      (if P i then 1 else 0) = ∑ j, (2 * (if P j then aE ℤ G i j else 0) - (if P j then 1 else 0)
        + (if j = i then (if P j then 1 else 0) else 0)
        - dM G H i j * (if P j then 1 else 0)) := by
    rw [Finset.sum_sub_distrib, hk', Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← hnb, ← hc, ← hi1, sub_zero]
  have e2 : 2 * (G.degree i - nb G (Finset.univ.filter P) i) - (n - (Finset.univ.filter P).card) +
      (if P i then 0 else 1) = ∑ j, (2 * (aE ℤ G i j - (if P j then aE ℤ G i j else 0))
        - (1 - (if P j then 1 else 0)) + (if j = i then (if P j then 0 else 1) else 0)
        - (dM G H i j - dM G H i j * (if P j then 1 else 0))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib (f := fun j => dM G H i j), hk', h0,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← hnb, ← hd, Finset.sum_sub_distrib, ← hc, ← hn, ← hi2, sub_zero, sub_zero]
  have e3 : (n : ℤ) - 1 - 2 * lrow G H i = ∑ j, (1 - (if j = i then 1 else 0) -
      (2 * (if dM G H i j = 1 then 1 else 0) - dM G H i j)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h0,
      ← Finset.mul_sum, ← hl, ← hn, ← hone, sub_zero]
  rw [e1, e2, e3]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    by_cases h : P j <;> simp [h, dM_self, aE]
  · by_cases h : P j <;> by_cases h1 : G.Adj i j <;> by_cases h2 : H.Adj i j <;>
      simp [h, hj, h1, h2, aE, dM]
theorem spread16 (hP : Pair G H) (hρ : PoleData G H ρ) (P : Fin n → Prop)
    (hk : kerM G H (ind P)) (i i' : Fin n) (hd : G.degree i = G.degree i') (hm : P i ↔ P i') :
    2 * |nb G (Finset.univ.filter P) i - nb G (Finset.univ.filter P) i'| ≤
      (n : ℤ) + 3 - 2 * pIdx G H - 2 * sIdx G H ρ := by
  have hu := (narrow15 hP hρ).1
  have h1 := (row_bounds hP hρ i (by rw [hu]; exact Finset.mem_univ i)).2.1
  have h2 := (row_bounds hP hρ i' (by rw [hu]; exact Finset.mem_univ i')).2.1
  have h3 := unch_B716 hP P hk i
  have h4 := unch_B716 hP P hk i'
  rw [← hd] at h4
  simp only [← hm] at h4
  generalize nb G (Finset.univ.filter P) i = a at *
  generalize nb G (Finset.univ.filter P) i' = b at *
  generalize ((Finset.univ.filter P).card : ℤ) = c at *
  have h5 : ∀ x : ℤ, x ≤ |x| ∧ -x ≤ |x| := fun x => ⟨le_abs_self x, neg_le_abs x⟩
  have a1 := h5 (2 * a - c + if P i then 1 else 0)
  have a2 := h5 (2 * (G.degree i - a) - (n - c) + if P i then 0 else 1)
  have a3 := h5 (2 * b - c + if P i then 1 else 0)
  have a4 := h5 (2 * (G.degree i - b) - (n - c) + if P i then 0 else 1)
  rcases abs_cases (a - b) with h6 | h6 <;> omega
end P143
open P143
namespace P145
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
lemma om_ne_B717 : Hyperreal.omega ≠ 0 := Hyperreal.omega_pos.ne'
lemma om_eps_B717 : Hyperreal.omega * Hyperreal.epsilon = 1 := by
  rw [← Hyperreal.inv_omega]; exact mul_inv_cancel₀ om_ne_B717
lemma eps_mem_B717 : Hyperreal.epsilon ∈ ratSub := by
  rw [← Hyperreal.inv_omega]; exact inv_mem omega_mem_ratSub
lemma x_of_X_B717 (G : SimpleGraph (Fin n)) (i : Fin n) :
    xs G i = Hyperreal.epsilon ^ 2 * Xv G i + Hyperreal.epsilon := by
  unfold Xv
  linear_combination (-(xs G i) * (Hyperreal.omega * Hyperreal.epsilon + 1) + Hyperreal.epsilon) *
    om_eps_B717
lemma sub_R_B717 (G : SimpleGraph (Fin n)) (ρ : Hyperreal) (i : Fin n) :
    Xv G i - Rr ρ = Hyperreal.omega ^ 2 * (xs G i - ρ) := by
  unfold Xv Rr; ring
theorem Yv_expand (G : SimpleGraph (Fin n)) (i : Fin n) :
    Hyperreal.omega ^ 2 * Yv G i = 2 * Xv G i - (G.degree i : Hyperreal) +
      Hyperreal.epsilon ^ 2 * ∑ j, aE Hyperreal G i j * Xv G j ^ 2 := by
  have hd : (G.degree i : Hyperreal) = ∑ j, aE Hyperreal G i j := by
    have h := wc_one G i
    have h2 : ((wc G 1 i : ℤ) : Hyperreal) = (G.degree i : Hyperreal) := by rw [h]; simp
    rw [← h2]
    simp [wc, aE_intCast]
  have hw : Hyperreal.omega * xs G i = 1 + ∑ j, aE Hyperreal G i j * xs G j := xs_isWalkVec G i
  have h1 : Hyperreal.omega ^ 2 * Yv G i = Hyperreal.epsilon ^ 2 *
      ∑ j, aE Hyperreal G i j * Xv G j ^ 2 + 2 * Hyperreal.omega *
        ∑ j, aE Hyperreal G i j * xs G j - ∑ j, aE Hyperreal G i j := by
    unfold Yv
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Xv
    have h := om_eps_B717
    have h2 : Hyperreal.epsilon ^ 2 * (Hyperreal.omega ^ 2 * xs G j - Hyperreal.omega) ^ 2 =
        (Hyperreal.omega * Hyperreal.epsilon) ^ 2 * (Hyperreal.omega * xs G j - 1) ^ 2 := by ring
    linear_combination (-(aE Hyperreal G i j)) * h2 - (aE Hyperreal G i j *
      (Hyperreal.omega * xs G j - 1) ^ 2 * (Hyperreal.omega * Hyperreal.epsilon + 1)) * h
  rw [h1, ← hd]
  unfold Xv
  linear_combination (-2 * Hyperreal.omega) * hw
theorem pole17 (hP : Pair G H) (hρ : PoleData G H ρ) :
    ∃ α β γ τ : Hyperreal, α ∈ ratSub ∧ β ∈ ratSub ∧ γ ∈ ratSub ∧ τ ∈ ratSub ∧ τ ≠ 0 ∧
      ∀ i, Xv G i ≠ Rr ρ ∧ Hyperreal.omega ^ 2 * Yv G i =
        α * Xv G i ^ 2 + β * Xv G i + γ + τ / (Xv G i - Rr ρ) := by
  have hu := (narrow15 hP hρ).1
  obtain ⟨_, f0, f1, f2, c, h0, h1, h2, h3, hc, h⟩ := hρ
  have ho := omega_mem_ratSub
  have he := eps_mem_B717
  have htwo : (2 : Hyperreal) ∈ ratSub := ofNat_mem ratSub 2
  refine ⟨Hyperreal.epsilon ^ 2 * f2, f1 + 2 * Hyperreal.epsilon * f2,
    Hyperreal.omega ^ 2 * f0 + Hyperreal.omega * f1 + f2, Hyperreal.omega ^ 4 * c,
    mul_mem (pow_mem he 2) h2, add_mem h1 (mul_mem (mul_mem htwo he) h2),
    add_mem (add_mem (mul_mem (pow_mem ho 2) h0) (mul_mem ho h1)) h2, mul_mem (pow_mem ho 4) h3,
    mul_ne_zero (pow_ne_zero _ om_ne_B717) hc, fun i => ?_⟩
  obtain ⟨hne, hY⟩ := h i (by rw [hu]; exact Finset.mem_univ i)
  have hne' : xs G i - ρ ≠ 0 := sub_ne_zero.mpr hne
  have ho2 : Hyperreal.omega ^ 2 ≠ 0 := pow_ne_zero _ om_ne_B717
  refine ⟨fun h' => mul_ne_zero ho2 hne' ?_, ?_⟩
  · rw [← sub_R_B717, h', sub_self]
  · have e1 : Hyperreal.omega ^ 4 * c / (Xv G i - Rr ρ) =
        Hyperreal.omega ^ 2 * (c / (xs G i - ρ)) := by
      rw [sub_R_B717, show Hyperreal.omega ^ 4 * c = Hyperreal.omega ^ 2 *
        (Hyperreal.omega ^ 2 * c) by ring, mul_div_mul_left _ _ ho2, mul_div_assoc]
    rw [hY, e1]
    have h := om_eps_B717
    have hx := x_of_X_B717 G i
    generalize c / (xs G i - ρ) = T
    generalize Xv G i = X at *
    rw [hx]
    have h5 : Hyperreal.omega ^ 2 * Hyperreal.epsilon ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
    linear_combination (f1 * X + f2 * (Hyperreal.epsilon ^ 2 * X ^ 2 + 2 * Hyperreal.epsilon * X
      + 1)) * h5 + (Hyperreal.omega * f1) * h
theorem R_spec (hP : Pair G H) (hρ : PoleData G H ρ) :
    Rr ρ ∈ ratSub ∧ 0 ≤ ArchimedeanClass.mk (Rr ρ) ∧
      ∀ i, ∑ j, (dM G H i j : Hyperreal) * (Xv G j - Rr ρ)⁻¹ = 0 := by
  have hfin : ∀ i, ∃ k : ℕ, 0 ≤ Xv G i ∧ Xv G i ≤ k := fun i => by
    obtain ⟨h0, h1⟩ := Xv_expand G 0 i
    refine ⟨2 * n, by simpa using h0, ?_⟩
    simpa using h1
  have hE := lem62 hP hρ
  unfold ExtPole at hE
  push Not at hE
  obtain ⟨⟨i, _, hi⟩, ⟨j, _, hj⟩⟩ := hE
  have ho : 0 < Hyperreal.omega ^ 2 := pow_pos Hyperreal.omega_pos 2
  have hi' : Xv G i ≤ Rr ρ := by
    have := sub_R_B717 G ρ i
    nlinarith
  have hj' : Rr ρ ≤ Xv G j := by
    have := sub_R_B717 G ρ j
    nlinarith
  refine ⟨sub_mem (mul_mem (pow_mem omega_mem_ratSub 2) hρ.1) omega_mem_ratSub, ?_, fun a => ?_⟩
  · obtain ⟨_, h1, _⟩ := hfin i
    obtain ⟨k, _, h2⟩ := hfin j
    exact (ArchimedeanClass.mk_natCast_nonneg k).trans
      (ArchimedeanClass.mk_antitoneOn (h1.trans hi') ((h1.trans hi').trans (hj'.trans h2))
        (hj'.trans h2))
  · have h := congrFun ((sIdx_spec hP hρ).2.2 1 le_rfl (p_s_ge hP hρ).2) a
    simp only [mrp, pow_one, Pi.zero_apply] at h
    simp only [sub_R_B717, mul_inv]
    rw [← mul_zero (Hyperreal.omega ^ 2)⁻¹, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
theorem row_data_X (hP : Pair G H) (hρ : PoleData G H ρ) (i : Fin n) (hi : i ∈ chg G H) :
    RowData (Xv G) (dM G H i) (Rr ρ) (pIdx G H) (sIdx G H ρ) ∧
      ∑ j, (dM G H i j : Hyperreal) / (Xv G i - Xv G j) = 0 := by
  have ho2 : Hyperreal.omega ^ 2 ≠ 0 := pow_ne_zero _ om_ne_B717
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := row_data hP hρ i hi
  refine ⟨⟨fun a b h => r1 ?_, r2, r3, fun j hj h => r4 j hj ?_, r5, r6, fun a ha => ?_,
    fun a h1 h2 => ?_⟩, ?_⟩
  · rw [x_of_X_B717, x_of_X_B717, h]
  · have h1 := sub_R_B717 G ρ j
    rw [h, sub_self] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left ho2)
  · have e : ∀ j, (dM G H i j : Hyperreal) * Xv G j ^ a = ∑ m ∈ Finset.range (a + 1),
        ((Hyperreal.omega ^ 2) ^ m * (-Hyperreal.omega) ^ (a - m) * (a.choose m : Hyperreal)) *
          ((dM G H i j : Hyperreal) * xs G j ^ m) := fun j => by
      unfold Xv
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [← Finset.mul_sum, r7 m (by have := Finset.mem_range.mp hm; omega), mul_zero]
  · simp only [sub_R_B717, mul_inv, mul_pow]
    rw [← mul_zero ((Hyperreal.omega ^ 2)⁻¹ ^ a), ← r8 a h1 h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [inv_pow]; ring
  · have e : ∀ j, Xv G i - Xv G j = Hyperreal.omega ^ 2 * (xs G i - xs G j) := fun j => by
      unfold Xv; ring
    simp only [e]
    rw [← mul_zero (Hyperreal.omega ^ 2)⁻¹, ← recip hP i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
end P145
open P145
namespace P147
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal}
theorem lam18 (hP : Pair G H) (hρ : PoleData G H ρ) : ∃ Lam, IsLam G H ρ Lam := by
  have hu := (narrow15 hP hρ).1
  obtain ⟨L, hL0, hdeg, hev, hdiv⟩ := lam12 hP hρ
  have hco : IsCoprime ((X - C ρ) ^ Jn G H ρ) (X : Polynomial Hyperreal) := by
    refine IsCoprime.pow_left ?_
    have := isCoprime_X_sub_C_of_isUnit_sub (R := Hyperreal) (a := ρ) (b := 0)
      (by simpa using rho_ne_zero hP hρ)
    simpa using this
  obtain ⟨N, hN⟩ := hco.dvd_of_dvd_mul_left hdiv
  have hN0 : N ≠ 0 := by rintro rfl; exact hL0 (by rw [hN, mul_zero])
  set w := Hyperreal.omega with hw
  set ep := Hyperreal.epsilon with hep
  have hw0 : w ≠ 0 := Hyperreal.omega_pos.ne'
  have he0 : ep ≠ 0 := Hyperreal.epsilon_ne_zero
  have hwe : w * ep = 1 := by
    rw [hep, ← Hyperreal.inv_omega]; exact mul_inv_cancel₀ hw0
  have hlin : (C (ep ^ 2) * X + C ep : Polynomial Hyperreal).natDegree = 1 :=
    natDegree_linear (pow_ne_zero 2 he0)
  have hcomp : (N.comp (C (ep ^ 2) * X + C ep)).natDegree = N.natDegree := by
    rw [natDegree_comp, hlin, mul_one]
  refine ⟨N.comp (C (ep ^ 2) * X + C ep), ?_, ?_, fun g hg => ?_⟩
  · intro h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hN0 h
    · rw [h, natDegree_C] at hlin
      exact absurd hlin (by norm_num)
  · rw [hcomp]
    have h1 := congrArg natDegree hN
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero ρ)) hN0, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1
    omega
  · have hv := (vsel_spec hP hρ).2.2 g hg
    have key : ∀ i, (Xv G i - Rr ρ) ^ Jn G H ρ * (N.comp (C (ep ^ 2) * X + C ep)).eval (Xv G i) /
        ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j) =
        (w ^ 2) ^ Jn G H ρ / (w ^ 2) ^ (n - 1) * vsel G H ρ i := fun i => by
      have h1 := hev i (by rw [hu]; exact Finset.mem_univ i)
      rw [hu, hN, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
      have h2 : ep ^ 2 * Xv G i + ep = xs G i := by
        unfold Xv
        linear_combination (xs G i * (w * ep + 1) - ep) * hwe
      have h3 : Xv G i - Rr ρ = w ^ 2 * (xs G i - ρ) := by unfold Xv Rr; ring
      have h4 : ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j) =
          (w ^ 2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (xs G i - xs G j) := by
        have h5 : (Finset.univ.erase i).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [← h5, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by unfold Xv; ring
      have h6 : ∏ j ∈ Finset.univ.erase i, (xs G i - xs G j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
          Finset.ne_of_mem_erase hj (pair_inj hP h).symm
      rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, h2, h3, h4, mul_pow, mul_assoc,
        h1, mul_left_comm, ← mul_assoc, mul_comm ((w ^ 2) ^ (n - 1)), mul_assoc, mul_div_mul_left _ _ h6]
      ring
    simp only [key]
    rw [← mul_zero ((w ^ 2) ^ Jn G H ρ / (w ^ 2) ^ (n - 1)), ← hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
end P147
open P147
namespace P149
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
noncomputable def tcl (G : SimpleGraph (Fin n)) (k : ℕ) (i0 : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j < k, wc G (j + 1) i = wc G (j + 1) i0
noncomputable def lvls (G : SimpleGraph (Fin n)) (k : ℕ) (i0 : Fin n) : Finset ℝ :=
  (tcl G k i0).image fun i => (wc G (k + 1) i : ℝ)
noncomputable def lmul (G : SimpleGraph (Fin n)) (k : ℕ) (i0 : Fin n) (c : ℝ) : ℕ :=
  ((tcl G k i0).filter fun i => (wc G (k + 1) i : ℝ) = c).card
noncomputable def Ltr (G : SimpleGraph (Fin n)) (k : ℕ) (i0 : Fin n) : Hyperreal :=
  ∑ j ∈ Finset.range k, (wc G (j + 1) i0 : Hyperreal) * Hyperreal.epsilon ^ j
noncomputable def numP (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) (Lam : Polynomial Hyperreal)
    (k : ℕ) (i0 : Fin n) : Polynomial Hyperreal :=
  (C (Ltr G k i0 - Rr ρ) + C (Hyperreal.epsilon ^ k) * X) ^ Jn G H ρ *
    Lam.comp (C (Ltr G k i0) + C (Hyperreal.epsilon ^ k) * X)
end P149
open P149
namespace P150
open Classical Polynomial
namespace P151
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
noncomputable def b8S (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) : Hyperreal :=
  ∑ j ∈ Finset.range k, (wc G (j + 1) v : Hyperreal) * Hyperreal.epsilon ^ j
noncomputable def b8Y (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) : Hyperreal :=
  (Xv G v - b8S G k v) / Hyperreal.epsilon ^ k
lemma b8_eps (k : ℕ) : Hyperreal.epsilon ^ k ≠ 0 := pow_ne_zero _ Hyperreal.epsilon_ne_zero
lemma b8_eps_mk {k : ℕ} (hk : 1 ≤ k) : 0 < ArchimedeanClass.mk (Hyperreal.epsilon ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one]; exact Hyperreal.archimedeanClassMk_epsilon_pos
  | succ k _ ih =>
    rw [pow_succ, ArchimedeanClass.mk_mul]
    exact ih.trans_le (le_add_of_nonneg_right Hyperreal.archimedeanClassMk_epsilon_pos.le)
lemma b8_X (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) :
    Xv G v = b8S G k v + Hyperreal.epsilon ^ k * b8Y G k v := by
  rw [b8Y, mul_div_cancel₀ _ (b8_eps k)]; ring
lemma b8_Y (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) :
    0 ≤ ArchimedeanClass.mk (b8Y G k v) ∧
      ArchimedeanClass.stdPart (b8Y G k v) = (wc G (k + 1) v : ℝ) := by
  obtain ⟨h0, h1⟩ := Xv_expand G (k + 1) v
  rw [Finset.sum_range_succ] at h0 h1
  change 0 ≤ Xv G v - (b8S G k v + _) at h0
  change Xv G v - (b8S G k v + _) ≤ _ at h1
  set r := b8Y G k v - (wc G (k + 1) v : Hyperreal) with hr
  have hp : 0 < Hyperreal.epsilon ^ k := pow_pos Hyperreal.epsilon_pos k
  have e : Xv G v - (b8S G k v + (wc G (k + 1) v : Hyperreal) * Hyperreal.epsilon ^ k) =
      Hyperreal.epsilon ^ k * r := by
    rw [hr, b8_X G k v]; ring
  rw [e] at h0 h1
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right h0 hp
  have hr1 : r ≤ ((2 * n ^ (k + 2) : ℕ) : Hyperreal) * Hyperreal.epsilon := by
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hp
    push_cast
    rw [Fintype.card_fin]
    ring
  have hrp : 0 < ArchimedeanClass.mk r := by
    refine lt_of_lt_of_le ?_ (ArchimedeanClass.mk_antitoneOn hr0 (hr0.trans hr1) hr1)
    rw [ArchimedeanClass.mk_mul]
    exact Hyperreal.archimedeanClassMk_epsilon_pos.trans_le
      (le_add_of_nonneg_left (ArchimedeanClass.mk_natCast_nonneg _))
  have hY : b8Y G k v = r + (wc G (k + 1) v : Hyperreal) := by rw [hr]; ring
  have hc : 0 ≤ ArchimedeanClass.mk ((wc G (k + 1) v : ℤ) : Hyperreal) :=
    ArchimedeanClass.mk_intCast_nonneg _
  rw [hY, ArchimedeanClass.stdPart_add_eq_right hrp, ArchimedeanClass.stdPart_intCast]
  exact ⟨(le_min hrp.le hc).trans (ArchimedeanClass.min_le_mk_add _ _), rfl⟩
lemma b8_S_congr {k : ℕ} {v w : Fin n} (h : ∀ j < k, wc G (j + 1) v = wc G (j + 1) w) :
    b8S G k v = b8S G k w :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
lemma b8_inj (hP : Pair G H) : Function.Injective (Xv G) := by
  intro v w h
  have key : ∀ k, wc G (k + 1) v = wc G (k + 1) w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have h1 : b8Y G k v = b8Y G k w := by rw [b8Y, b8Y, b8_S_congr ih, h]
      have h2 := (b8_Y G k v).2
      rw [h1, (b8_Y G k w).2] at h2
      exact_mod_cast h2.symm
  refine hP.2.2.1 v w fun k => ?_
  cases k with
  | zero => rfl
  | succ k => exact key k
lemma b8_out (k : ℕ) (i0 j : Fin n) (hj : j ∉ tcl G k i0) :
    Ltr G k i0 - Xv G j ≠ 0 ∧
      0 < ArchimedeanClass.mk (Hyperreal.epsilon ^ k / (Ltr G k i0 - Xv G j)) := by
  have hex : ∃ h, h < k ∧ wc G (h + 1) j ≠ wc G (h + 1) i0 := by
    by_contra hcon
    push Not at hcon
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)
  obtain ⟨h, ⟨hk, hne⟩, hmin⟩ : ∃ h, (h < k ∧ wc G (h + 1) j ≠ wc G (h + 1) i0) ∧
      ∀ l < h, wc G (l + 1) j = wc G (l + 1) i0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl => by
      have h1 := Nat.find_min hex hl
      have h2 := (Nat.find_spec hex).1
      by_contra h3
      exact h1 ⟨hl.trans h2, h3⟩⟩
  have hpos : 0 < ArchimedeanClass.mk (Hyperreal.epsilon ^ (k - h) * b8Y G k i0) := by
    rw [ArchimedeanClass.mk_mul]
    exact add_pos_of_pos_of_nonneg (b8_eps_mk (by omega)) (b8_Y G k i0).1
  set W := b8Y G h i0 - b8Y G h j - Hyperreal.epsilon ^ (k - h) * b8Y G k i0 with hW
  have hsW : ArchimedeanClass.stdPart W ≠ 0 := by
    rw [hW, ArchimedeanClass.stdPart_sub_eq_left hpos,
      ArchimedeanClass.stdPart_sub (b8_Y G h i0).1 (b8_Y G h j).1, (b8_Y G h i0).2, (b8_Y G h j).2]
    exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hmW : ArchimedeanClass.mk W = 0 := by
    by_contra hcon
    exact hsW (ArchimedeanClass.stdPart_eq_zero.mpr hcon)
  have hW0 : W ≠ 0 := fun h0 => hsW (by rw [h0, ArchimedeanClass.stdPart_zero])
  have hek : Hyperreal.epsilon ^ k = Hyperreal.epsilon ^ h * Hyperreal.epsilon ^ (k - h) := by
    rw [← pow_add]; congr 1; omega
  have e : Ltr G k i0 - Xv G j = Hyperreal.epsilon ^ h * W := by
    have h1 := b8_X G k i0
    have h2 := b8_X G h i0
    have h3 := b8_X G h j
    rw [b8_S_congr hmin] at h3
    change b8S G k i0 - _ = _
    rw [hek] at h1
    rw [hW]
    linear_combination h2 - h1 - h3
  refine ⟨by rw [e]; exact mul_ne_zero (b8_eps h) hW0, ?_⟩
  rw [e, hek, mul_div_mul_left _ _ (b8_eps h), ArchimedeanClass.mk_div, hmW, sub_zero]
  exact b8_eps_mk (by omega)
lemma b8_Q (s : Finset (Fin n)) (δ : Fin n → Hyperreal)
    (h : ∀ j ∈ s, 0 < ArchimedeanClass.mk (δ j)) :
    (∀ d, 0 ≤ ArchimedeanClass.mk ((∏ j ∈ s, (C 1 + C (δ j) * X)).coeff d)) ∧
      stP (∏ j ∈ s, (C 1 + C (δ j) * X)) = 1 := by
  have hC : ∀ c : Hyperreal, 0 ≤ ArchimedeanClass.mk c →
      ∀ d, 0 ≤ ArchimedeanClass.mk ((C c).coeff d) := fun c hc d => by
    rw [coeff_C]; split_ifs <;> simp [hc]
  have hX : ∀ d, 0 ≤ ArchimedeanClass.mk ((X : Polynomial Hyperreal).coeff d) := fun d => by
    rw [coeff_X]; split_ifs <;> simp
  have h1 : 0 ≤ ArchimedeanClass.mk (1 : Hyperreal) := by simp
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← C_1]
    exact ⟨hC 1 h1, by rw [(stP_C_X 1).1, ArchimedeanClass.stdPart_one, C_1]⟩
  | insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hd := h i (Finset.mem_insert_self i s)
    obtain ⟨m1, m2⟩ := stP_mul (C (δ i)) X (hC _ hd.le) hX
    have a1 : ∀ d, 0 ≤ ArchimedeanClass.mk ((C 1 + C (δ i) * X).coeff d) := fun d => by
      rw [coeff_add]
      exact (le_min (hC 1 h1 d) (m1 d)).trans (ArchimedeanClass.min_le_mk_add _ _)
    have a2 : stP (C 1 + C (δ i) * X) = 1 := by
      rw [stP_add _ _ (hC 1 h1) m1, m2, (stP_C_X 1).1, (stP_C_X (δ i)).1,
        ArchimedeanClass.stdPart_eq_zero.mpr hd.ne', ArchimedeanClass.stdPart_one]
      simp
    obtain ⟨p1, p2⟩ := stP_mul _ _ a1 ih1
    rw [Finset.prod_insert hi]
    exact ⟨p1, by rw [p2, a2, ih2, one_mul]⟩
lemma b8_prod_sub (s : Finset (Fin n)) (i : s) (g : Fin n → Hyperreal) :
    Finset.prod ((Finset.univ : Finset s).erase i) (fun j => g j.1) = ∏ j ∈ s.erase (i : Fin n), g j := by
  refine Finset.prod_nbij (fun j => (j : Fin n)) (fun j hj => ?_)
    (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ?_) (fun _ _ => rfl)
  · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hj
    exact ⟨⟨j, h2⟩, by simpa [Subtype.ext_iff] using h1, rfl⟩
lemma b8_sum_sub {M : Type} [AddCommMonoid M] (s : Finset (Fin n)) (p : Fin n → Prop)
    (g : Fin n → M) :
    Finset.sum (Finset.univ.filter fun j : s => p j.1) (fun j => g j.1) = ∑ j ∈ s.filter p, g j := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort s fun j => if p j then g j else 0
theorem split_test (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam) (k : ℕ)
    (i0 : Fin n)
    (hker : ∀ c : ℤ, kerM G H (ind fun i => i ∈ tcl G k i0 ∧ wc G (k + 1) i = c))
    (κ : Hyperreal)
    (hκ : ∀ d, 0 ≤ ArchimedeanClass.mk ((C κ * numP G H ρ Lam k i0).coeff d))
    (a : ℝ) (ha : a ∈ lvls G k i0) :
    resid (stP (C κ * numP G H ρ Lam k i0)) (lvlDen (lvls G k i0) (lmul G k i0) a) a
      (lmul G k i0 a) = 0 := by
  set T := tcl G k i0 with hT
  set L := Ltr G k i0 with hLdef
  set e := Hyperreal.epsilon ^ k with he
  have he0 : e ≠ 0 := b8_eps k
  have hmem : ∀ i ∈ T, Xv G i = L + e * b8Y G k i := fun i hi => by
    have h1 := b8_X G k i
    rwa [b8_S_congr (Finset.mem_filter.mp hi).2] at h1
  set Z : T → Hyperreal := fun i => b8Y G k i with hZdef
  have hst : ∀ i : T, ArchimedeanClass.stdPart (Z i) = (wc G (k + 1) i : ℝ) :=
    fun i => (b8_Y G k i).2
  have hZ : Function.Injective Z := fun i j h => by
    refine Subtype.ext (b8_inj hP ?_)
    have h' : b8Y G k i = b8Y G k j := h
    rw [hmem i i.2, hmem j j.2, h']
  set δ : Fin n → Hyperreal := fun j => e / (L - Xv G j) with hδ
  set Q : Polynomial Hyperreal := ∏ j ∈ Finset.univ \ T, (C 1 + C (δ j) * X) with hQ
  obtain ⟨hQ1, hQ2⟩ := b8_Q (Finset.univ \ T) δ fun j hj =>
    (b8_out k i0 j (Finset.mem_sdiff.mp hj).2).2
  have hlv : Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i)) = lvls G k i0 := by
    simp only [hst]
    ext x
    simp only [lvls, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  have hmu : ∀ b : ℝ, (Finset.univ.filter
      (fun i => ArchimedeanClass.stdPart (Z i) = b)).card = lmul G k i0 b := fun b => by
    simp only [hst, lmul]
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact b8_sum_sub T (fun i => (wc G (k + 1) i : ℝ) = b) fun _ => 1
  have hcrl := (cluster_residue Z hZ (fun i => (b8_Y G k i).1) (C κ * numP G H ρ Lam k i0) Q hκ
    hQ1 a (by rw [hQ2]; simp) (by rw [hlv]; exact ha)).2
  rw [hQ2, one_mul, hlv, hmu, funext hmu] at hcrl
  rw [← hcrl]
  have hzero : clSum Z (C κ * numP G H ρ Lam k i0) Q a = 0 := by
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp ha
    have h0 := hL.2.2 _ (hker (wc G (k + 1) i1))
    set F : Fin n → Hyperreal := fun i => (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i) /
      ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j) with hF
    have h1 : ∑ i ∈ T.filter (fun i => (wc G (k + 1) i : ℝ) = (wc G (k + 1) i1 : ℝ)), F i = 0 := by
      have hfil : T.filter (fun i => (wc G (k + 1) i : ℝ) = (wc G (k + 1) i1 : ℝ)) =
          Finset.univ.filter (fun i => i ∈ T ∧ wc G (k + 1) i = wc G (k + 1) i1) := by
        ext i; simp
      rw [← h0, hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ind]
      split_ifs <;> simp [hF]
    set K := κ * (∏ j ∈ Finset.univ \ T, (L - Xv G j)) * e ^ (T.card - 1) with hK
    have hterm : ∀ i : T, (C κ * numP G H ρ Lam k i0).eval (Z i) /
        (Q.eval (Z i) * ∏ j ∈ Finset.univ.erase i, (Z i - Z j)) = K * F i := fun i => by
      have hnum : (numP G H ρ Lam k i0).eval (Z i) =
          (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i) := by
        have hX : L + e * Z i = Xv G i := (hmem i i.2).symm
        simp only [numP, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_comp, ← hLdef, ← he]
        rw [hX, ← hX]; ring_nf
      have hout : ∏ j ∈ Finset.univ \ T, (Xv G i - Xv G j) =
          (∏ j ∈ Finset.univ \ T, (L - Xv G j)) * Q.eval (Z i) := by
        rw [hQ, eval_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne := (b8_out k i0 j (Finset.mem_sdiff.mp hj).2).1
        simp only [eval_add, eval_mul, eval_C, eval_X, hδ]
        rw [hmem i i.2, mul_add, ← mul_assoc, mul_div_cancel₀ _ hne]
        change _ = _ + e * b8Y G k i
        ring
      have hin : ∏ j ∈ T.erase (i : Fin n), (Xv G i - Xv G j) =
          e ^ (T.card - 1) * ∏ j ∈ Finset.univ.erase i, (Z i - Z j) := by
        rw [b8_prod_sub T i fun j => b8Y G k i - b8Y G k j, ← Finset.card_erase_of_mem i.2,
          ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [hmem i i.2, hmem j (Finset.mem_of_mem_erase hj)]; ring
      have hsplit : ∏ j ∈ Finset.univ.erase (i : Fin n), (Xv G i - Xv G j) =
          (∏ j ∈ Finset.univ \ T, (Xv G i - Xv G j)) *
            ∏ j ∈ T.erase (i : Fin n), (Xv G i - Xv G j) := by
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
      have hne1 : ∏ j ∈ Finset.univ \ T, (L - Xv G j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => (b8_out k i0 j (Finset.mem_sdiff.mp hj).2).1
      have hne2 : e ^ (T.card - 1) ≠ 0 := pow_ne_zero _ he0
      simp only [hF]
      rw [hsplit, hout, hin, eval_mul, eval_C, hnum, hK]
      set P1 := ∏ j ∈ Finset.univ \ T, (L - Xv G j)
      set E1 := e ^ (T.card - 1)
      set N1 := (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i)
      rw [show P1 * Q.eval (Z i) * (E1 * ∏ j ∈ Finset.univ.erase i, (Z i - Z j)) =
        (P1 * E1) * (Q.eval (Z i) * ∏ j ∈ Finset.univ.erase i, (Z i - Z j)) by ring,
        ← mul_div_assoc, show κ * P1 * E1 * N1 = (P1 * E1) * (κ * N1) by ring,
        mul_div_mul_left _ _ (mul_ne_zero hne1 hne2)]
    rw [clSum]
    refine (Finset.sum_congr (g := fun i : T => K * F i.1) rfl fun i _ => by convert hterm i).trans ?_
    rw [← Finset.mul_sum]
    simp only [hst]
    rw [b8_sum_sub T (fun i => (wc G (k + 1) i : ℝ) = (wc G (k + 1) i1 : ℝ)) F, h1, mul_zero]
  rw [hzero, ArchimedeanClass.stdPart_zero]
end P151
open P151
end P150
open P150 P150.P151
namespace P153
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma tcl_B83a (G : SimpleGraph (Fin n)) (i0 : Fin n) : tcl G 0 i0 = Finset.univ := by
  simp [tcl]
lemma wc_B83a (G : SimpleGraph (Fin n)) (i : Fin n) : (wc G (0 + 1) i : ℝ) = (G.degree i : ℝ) := by
  rw [zero_add, wc_one]; simp
lemma lvls_B83a (hu : chg G H = Finset.univ) (i0 : Fin n) :
    (lvls G 0 i0).card = (dS G H).card := by
  have h : lvls G 0 i0 = (dS G H).image fun d : ℕ => (d : ℝ) := by
    rw [lvls, tcl_B83a, dS, hu, Finset.image_image]
    exact Finset.image_congr fun i _ => wc_B83a G i
  rw [h, Finset.card_image_of_injective _ Nat.cast_injective]
lemma mem_lvls_B83a (G : SimpleGraph (Fin n)) (i0 : Fin n) (a : ℝ) :
    a ∈ lvls G 0 i0 ↔ ∃ i, (G.degree i : ℝ) = a := by
  rw [lvls, tcl_B83a, Finset.mem_image]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, (wc_B83a G i).symm.trans h⟩,
    fun ⟨i, h⟩ => ⟨i, Finset.mem_univ i, (wc_B83a G i).trans h⟩⟩
lemma lmul_pos_B83a (G : SimpleGraph (Fin n)) (i0 : Fin n) (a : ℝ) (ha : a ∈ lvls G 0 i0) :
    1 ≤ lmul G 0 i0 a := by
  obtain ⟨i, hi, h⟩ := Finset.mem_image.mp ha
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
lemma sum_lmul_B83a (G : SimpleGraph (Fin n)) (i0 : Fin n) :
    ∑ a ∈ lvls G 0 i0, lmul G 0 i0 a = n := by
  have h := Finset.card_eq_sum_card_image (fun i => (wc G (0 + 1) i : ℝ)) (tcl G 0 i0)
  rw [tcl_B83a, Finset.card_univ, Fintype.card_fin] at h
  rw [lvls, tcl_B83a]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans h.symm
  rw [lmul, tcl_B83a]
lemma stP_pow_B83a (R : Hyperreal) (hR : 0 ≤ ArchimedeanClass.mk R) (J : ℕ) :
    (∀ d, 0 ≤ ArchimedeanClass.mk (((X - C R) ^ J).coeff d)) ∧
      stP ((X - C R) ^ J) = (X - C (ArchimedeanClass.stdPart R)) ^ J := by
  have hC : ∀ c : Hyperreal, 0 ≤ ArchimedeanClass.mk c →
      ∀ d, 0 ≤ ArchimedeanClass.mk ((C c).coeff d) := fun c hc d => by
    rw [coeff_C]; split_ifs <;> simp [hc]
  have hX : ∀ d, 0 ≤ ArchimedeanClass.mk ((X : Polynomial Hyperreal).coeff d) := fun d => by
    rw [coeff_X]; split_ifs <;> simp
  have hR' : 0 ≤ ArchimedeanClass.mk (-R) := by rwa [ArchimedeanClass.mk_neg]
  have e : (X - C R : Polynomial Hyperreal) = X + C (-R) := by rw [C_neg]; ring
  have a1 : ∀ d, 0 ≤ ArchimedeanClass.mk ((X - C R : Polynomial Hyperreal).coeff d) := fun d => by
    rw [e, coeff_add]
    exact (le_min (hX d) (hC _ hR' d)).trans (ArchimedeanClass.min_le_mk_add _ _)
  have a2 : stP (X - C R) = X - C (ArchimedeanClass.stdPart R) := by
    rw [e, stP_add _ _ hX (hC _ hR'), (stP_C_X (-R)).1, (stP_C_X R).2, ArchimedeanClass.stdPart_neg,
      C_neg]
    ring
  induction J with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1]
    exact ⟨hC 1 (by simp), by rw [(stP_C_X 1).1, ArchimedeanClass.stdPart_one, C_1]⟩
  | succ J ih =>
    obtain ⟨p1, p2⟩ := stP_mul _ _ ih.1 a1
    rw [pow_succ]
    exact ⟨p1, by rw [p2, ih.2, a2, pow_succ]⟩
lemma res_zero_B83a (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (i0 : Fin n) (a : ℝ) (ha : a ∈ lvls G 0 i0) :
    Jn G H ρ + 1 = qIdx G H ρ ∧
      resid ((X - C (ArchimedeanClass.stdPart (Rr ρ))) ^ Jn G H ρ)
        (lvlDen (lvls G 0 i0) (lmul G 0 i0) a) a (lmul G 0 i0 a) = 0 := by
  have hn := (narrow15 hP hρ).2.2.1
  have hq := q_ge_five hP hρ
  have hJ : Jn G H ρ + 1 = qIdx G H ρ := by unfold Jn; omega
  refine ⟨hJ, ?_⟩
  have hd : Lam.natDegree = 0 := by have := hL.2.1; omega
  obtain ⟨c, hc⟩ : ∃ c, Lam = C c := ⟨_, eq_C_of_natDegree_eq_zero hd⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hL.1 (by rw [hc, C_0])
  have hnum : C c⁻¹ * numP G H ρ Lam 0 i0 = (X - C (Rr ρ)) ^ Jn G H ρ := by
    have h1 : Ltr G 0 i0 = 0 := by simp [Ltr]
    have h2 : (C (c⁻¹) * C c : Polynomial Hyperreal) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    have h3 : (C (0 - Rr ρ) + 1 * X : Polynomial Hyperreal) = X - C (Rr ρ) := by
      rw [zero_sub, C_neg]; ring
    rw [numP, hc, C_comp, h1, pow_zero, C_1, h3, mul_left_comm, h2, mul_one]
  obtain ⟨s1, s2⟩ := stP_pow_B83a (Rr ρ) (R_spec hP hρ).2.1 (Jn G H ρ)
  have h := split_test hP hρ hL 0 i0 (fun c => ?_) c⁻¹ (by rw [hnum]; exact s1) a ha
  · rwa [hnum, s2] at h
  · intro i
    rcases lt_or_ge c 0 with h0 | h0
    · refine Finset.sum_eq_zero fun j _ => ?_
      unfold ind
      rw [ite_eq_right, mul_zero]
      rintro ⟨_, h1⟩
      rw [zero_add, wc_one] at h1
      omega
    · have h1 := deg_balance hP c.toNat i
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      have key : (j ∈ tcl G 0 i0 ∧ wc G (0 + 1) j = c) ↔ G.degree j = c.toNat := by
        rw [tcl_B83a, zero_add, wc_one]
        simp only [Finset.mem_univ, true_and]
        omega
      by_cases h2 : G.degree j = c.toNat
      · simp only [ind, ite_eq_left h2, ite_eq_left (key.mpr h2)]
      · simp only [ind, ite_eq_right h2, ite_eq_right (mt key.mp h2)]
theorem R0_three (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (hD : 3 ≤ (dS G H).card) : ∃ i, ArchimedeanClass.stdPart (Rr ρ) = (G.degree i : ℝ) := by
  by_contra hne
  obtain ⟨hu, _, hn, _, _, hDn⟩ := narrow15 hP hρ
  have hq := q_le hP hρ
  have hq5 := q_ge_five hP hρ
  have h14 := hP.1
  have i0 : Fin n := ⟨0, by omega⟩
  have h9 : 3 * qIdx G H ρ ≤ n := by omega
  have hcard := lvls_B83a hu i0
  have hJ : Jn G H ρ + 1 = qIdx G H ρ :=
    (res_zero_B83a hP hρ hL h9 i0 (G.degree i0) ((mem_lvls_B83a G i0 _).mpr ⟨i0, rfl⟩)).1
  have h := resid_lemma81 (lvls G 0 i0) (by omega) (lmul G 0 i0) (lmul_pos_B83a G i0)
    (Jn G H ρ) (by rw [sum_lmul_B83a]; omega) (ArchimedeanClass.stdPart (Rr ρ))
    (fun hm => by
      obtain ⟨i, hi⟩ := (mem_lvls_B83a G i0 _).mp hm
      exact hne ⟨i, hi.symm⟩)
    (fun a ha => (res_zero_B83a hP hρ hL h9 i0 a ha).2)
  have := h.2.1
  omega
end P153
open P153
namespace P155
open Classical Polynomial
namespace P156
def St_B83b (z : Hyperreal) (r : ℝ) : Prop :=
  0 ≤ ArchimedeanClass.mk z ∧ ArchimedeanClass.stdPart z = r
lemma St_add_B83b {z w : Hyperreal} {r s : ℝ} (hz : St_B83b z r) (hw : St_B83b w s) :
    St_B83b (z + w) (r + s) :=
  ⟨(le_min hz.1 hw.1).trans (ArchimedeanClass.min_le_mk_add _ _), by
    rw [ArchimedeanClass.stdPart_add hz.1 hw.1, hz.2, hw.2]⟩
lemma St_mul_B83b {z w : Hyperreal} {r s : ℝ} (hz : St_B83b z r) (hw : St_B83b w s) :
    St_B83b (z * w) (r * s) :=
  ⟨by rw [ArchimedeanClass.mk_mul]; exact add_nonneg hz.1 hw.1, by
    rw [ArchimedeanClass.stdPart_mul hz.1 hw.1, hz.2, hw.2]⟩
lemma St_int_B83b (m : ℤ) : St_B83b (m : Hyperreal) m :=
  ⟨ArchimedeanClass.mk_intCast_nonneg _, ArchimedeanClass.stdPart_intCast _⟩
lemma St_pow_B83b {z : Hyperreal} {r : ℝ} (hz : St_B83b z r) (k : ℕ) :
    St_B83b (z ^ k) (r ^ k) := by
  induction k with
  | zero => simpa using St_int_B83b 1
  | succ k ih => rw [pow_succ, pow_succ]; exact St_mul_B83b ih hz
lemma St_eps_B83b : St_B83b Hyperreal.epsilon 0 :=
  ⟨Hyperreal.archimedeanClassMk_epsilon_pos.le,
    ArchimedeanClass.stdPart_eq_zero.mpr Hyperreal.archimedeanClassMk_epsilon_pos.ne'⟩
lemma St_ne_B83b {z : Hyperreal} {r : ℝ} (hz : St_B83b z r) (hr : r ≠ 0) :
    ArchimedeanClass.mk z = 0 ∧ z ≠ 0 := by
  refine ⟨?_, fun h => hr ?_⟩
  · by_contra h
    exact hr (hz.2.symm.trans (ArchimedeanClass.stdPart_eq_zero.mpr h))
  · rw [← hz.2, h, ArchimedeanClass.stdPart_zero]
lemma St_inv_B83b {z : Hyperreal} {r : ℝ} (hz : St_B83b z r) (hr : r ≠ 0) :
    St_B83b z⁻¹ r⁻¹ := by
  refine ⟨?_, by rw [ArchimedeanClass.stdPart_inv, hz.2]⟩
  rw [ArchimedeanClass.mk_inv, (St_ne_B83b hz hr).1, neg_zero]
lemma St_sum_B83b {ι : Type} (s : Finset ι) (z : ι → Hyperreal) (r : ι → ℝ)
    (h : ∀ i ∈ s, St_B83b (z i) (r i)) : St_B83b (∑ i ∈ s, z i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using St_int_B83b 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact St_add_B83b (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma X_step_B83b {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ y : Hyperreal, Xv G v = ((G.degree v : ℤ) : Hyperreal) + Hyperreal.epsilon * y ∧
      St_B83b y (wc G 2 v) := by
  obtain ⟨h0, h1⟩ := Xv_expand G 2 v
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, mul_one, zero_add, pow_one,
    wc_one, one_add_one_eq_two] at h0 h1
  have hp := Hyperreal.epsilon_pos
  have hp0 := Hyperreal.epsilon_ne_zero
  set y := (Xv G v - ((G.degree v : ℤ) : Hyperreal)) / Hyperreal.epsilon with hy
  have hX : Xv G v = ((G.degree v : ℤ) : Hyperreal) + Hyperreal.epsilon * y := by
    rw [hy]; field_simp; ring
  refine ⟨y, hX, ?_⟩
  set r := y - (wc G 2 v : Hyperreal) with hr
  have e : Xv G v - (((G.degree v : ℤ) : Hyperreal) + (wc G 2 v : Hyperreal) * Hyperreal.epsilon)
      = Hyperreal.epsilon * r := by rw [hr, hX]; ring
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
  have h2 := St_add_B83b ⟨hrp.le, ArchimedeanClass.stdPart_eq_zero.mpr hrp.ne'⟩
    (St_int_B83b (wc G 2 v))
  rwa [zero_add, hr, sub_add_cancel] at h2
end P156
open P156
namespace P157
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma ker_lin_B83b {g g1 g2 g3 : Fin n → ℤ} (h1 : kerM G H g1) (h2 : kerM G H g2)
    (h3 : kerM G H g3) (t a b c : ℤ) (ht : t ≠ 0)
    (h : ∀ j, t * g j = a * g1 j + b * g2 j + c * g3 j) : kerM G H g := by
  intro i
  refine (mul_eq_zero.mp ?_).resolve_left ht
  have e : t * ∑ j, dM G H i j * g j = a * ∑ j, dM G H i j * g1 j +
      b * ∑ j, dM G H i j * g2 j + c * ∑ j, dM G H i j * g3 j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination dM G H i j * h j
  rw [e, h1 i, h2 i, h3 i]; ring
lemma ker_sum_B83b {ι : Type} (s : Finset ι) (g : ι → Fin n → ℤ) (c : ι → ℤ)
    (h : ∀ k ∈ s, kerM G H (g k)) : kerM G H (fun j => ∑ k ∈ s, c k * g k j) := by
  intro i
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have := h k hk i
  calc _ = c k * ∑ j, dM G H i j * g k j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [this, mul_zero]
lemma interp_B83b (P : Fin n → Prop) (g : Fin n → ℤ) (m : ℕ)
    (hm : ((Finset.univ.filter P).image g).card ≤ m)
    (h : ∀ k < m, kerM G H (fun i => if P i then g i ^ k else 0)) (c : ℤ) :
    kerM G H (ind fun i => P i ∧ g i = c) := by
  set L := (Finset.univ.filter P).image g with hL
  by_cases hc : c ∈ L
  · set Q : Polynomial ℤ := ∏ v ∈ L.erase c, (X - C v) with hQ
    have hdeg : Q.natDegree < m := by
      rw [hQ, natDegree_prod_of_monic _ _ fun v _ => monic_X_sub_C v]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_lt_of_mem hc).trans_le hm
    have hQc : Q.eval c ≠ 0 := by
      rw [hQ, eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
    have h1 := ker_sum_B83b (Finset.range m) (fun k i => if P i then g i ^ k else 0) Q.coeff
      fun k hk => h k (Finset.mem_range.mp hk)
    refine ker_lin_B83b h1 h1 h1 (Q.eval c) 1 0 0 hQc fun j => ?_
    have h2 : ∑ k ∈ Finset.range m, Q.coeff k * (if P j then g j ^ k else 0) =
        if P j then Q.eval (g j) else 0 := by
      split_ifs
      · rw [eval_eq_sum_range' hdeg]
      · simp
    simp only [h2, ind]
    by_cases hP : P j
    · by_cases hg : g j = c
      · simp [hP, hg]
      · have : Q.eval (g j) = 0 := by
          rw [hQ, eval_prod]
          refine Finset.prod_eq_zero (i := g j) (Finset.mem_erase.mpr ⟨hg, ?_⟩) (by simp)
          exact Finset.mem_image_of_mem g (by simpa using hP)
        simp [hP, hg, this]
    · simp [hP]
  · intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ (P j ∧ g j = c) := fun ⟨h1, h2⟩ =>
      hc (h2 ▸ Finset.mem_image_of_mem g (by simpa using h1))
    simp [ind, this]
lemma window_B83b (s : Finset (Fin n)) (g : Fin n → ℤ) (t : ℕ)
    (h : ∀ i ∈ s, ∀ i' ∈ s, |g i - g i'| ≤ t) : (s.image g).card ≤ t + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨m, hm, hmin⟩ := s.exists_min_image g hs
    have : s.image g ⊆ Finset.Icc (g m) (g m + t) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have h1 := (abs_le.mp (h i hi m hm)).2
      exact Finset.mem_Icc.mpr ⟨hmin i hi, by linarith⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Int.card_Icc]; omega
lemma levels_B83b (P : Fin n → Prop) (g h : Fin n → ℤ) (t : ℕ) (a b : ℤ)
    (hg : ∀ i, P i → g i = a * h i + b)
    (hh : ∀ i i', P i → P i' → |h i - h i'| ≤ t) :
    ((Finset.univ.filter P).image g).card ≤ t + 1 := by
  refine le_trans ?_ (window_B83b (Finset.univ.filter P) h t fun i hi i' hi' =>
    hh i i' (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2)
  have : (Finset.univ.filter P).image g =
      ((Finset.univ.filter P).image h).image (fun x => a * x + b) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun i hi => hg i (by simpa using hi)
  rw [this]
  exact Finset.card_image_le
noncomputable def nbP_B83b (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (i : Fin n) : ℤ :=
  ∑ j, aE ℤ G i j * ind P j
lemma nb_eq_B83b (P : Fin n → Prop) (i : Fin n) :
    nb G (Finset.univ.filter P) i = nbP_B83b G P i := by
  rw [nb, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by simp [ind]
lemma spread_B83b (hP : Pair G H) (hρ : PoleData G H ρ) (P : Fin n → Prop)
    (hk : kerM G H (ind P)) (i i' : Fin n) (hd : G.degree i = G.degree i') (hm : P i ↔ P i') :
    2 * |nbP_B83b G P i - nbP_B83b G P i'| ≤
      (n : ℤ) + 3 - 2 * pIdx G H - 2 * sIdx G H ρ := by
  rw [← nb_eq_B83b, ← nb_eq_B83b]
  exact spread16 hP hρ P hk i i' hd hm
lemma two_deg_B83b (hP : Pair G H) (hρ : PoleData G H ρ) (hD : (dS G H).card = 2) :
    ∃ u w : ℤ, u ≠ w ∧ ∀ i, (G.degree i : ℤ) = u ∨ (G.degree i : ℤ) = w := by
  obtain ⟨u, w, huw, h⟩ := Finset.card_eq_two.mp hD
  refine ⟨u, w, by exact_mod_cast huw, fun i => ?_⟩
  have : G.degree i ∈ dS G H := by
    rw [dS, (narrow15 hP hρ).1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [h] at this
  simpa using this
lemma wc2_B83b {u w : ℤ} (hd : ∀ i, (G.degree i : ℤ) = u ∨ (G.degree i : ℤ) = w) (i : Fin n) :
    wc G 2 i = (u - w) * nbP_B83b G (fun j => (G.degree j : ℤ) = u) i +
      w * (G.degree i : ℤ) := by
  have h1 : (G.degree i : ℤ) = ∑ j, aE ℤ G i j * wc G 0 j := (wc_one G i).symm
  rw [nbP_B83b, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wc_one]
  simp only [wc, ind]
  by_cases h : (G.degree j : ℤ) = u
  · rw [ite_eq_left h, h]; ring
  · rw [ite_eq_right h, (hd j).resolve_left h]; ring
lemma M_poly_B83b (hP : Pair G H) (Q : Polynomial Hyperreal) (hQ : Q.natDegree < pIdx G H)
    (i : Fin n) : ∑ j, (dM G H i j : Hyperreal) * Q.eval (Xv G j) = 0 := by
  set T := Q.comp (C (Hyperreal.omega ^ 2) * X + C (-Hyperreal.omega)) with hT
  have hdeg : T.natDegree < pIdx G H := by
    refine lt_of_le_of_lt (natDegree_comp_le.trans ?_) hQ
    exact (Nat.mul_le_mul_left _ natDegree_linear_le).trans (by rw [mul_one])
  have h1 : ∀ j, Q.eval (Xv G j) = ∑ k ∈ Finset.range (pIdx G H), T.coeff k * xs G j ^ k := by
    intro j
    rw [← eval_eq_sum_range' hdeg, hT, eval_comp]
    simp [Xv, sub_eq_add_neg]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have h2 := congrFun ((pIdx_spec hP).2 k (Finset.mem_range.mp hk)) i
  calc _ = T.coeff k * mxp G H k i := by
        rw [mxp, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h2]; simp
lemma M_div_B83b (hP : Pair G H) (hρ : PoleData G H ρ) (F : Polynomial Hyperreal)
    (hF : F.natDegree ≤ pIdx G H) (i : Fin n) :
    ∑ j, (dM G H i j : Hyperreal) * (F.eval (Xv G j) / (Xv G j - Rr ρ)) = 0 := by
  have h5 := (p_s_ge hP hρ).1
  obtain ⟨_, _, _, _, _, _, _, _, _, hne⟩ := pole17 hP hρ
  set Q := F /ₘ (X - C (Rr ρ)) with hQ
  have hdeg : Q.natDegree < pIdx G H := by
    rw [hQ, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]; omega
  have hdiv : ∀ j, F.eval (Xv G j) / (Xv G j - Rr ρ) =
      Q.eval (Xv G j) + F.eval (Rr ρ) * (Xv G j - Rr ρ)⁻¹ := by
    intro j
    have h0 := sub_ne_zero.mpr (hne j).1
    have h1 := congrArg (eval (Xv G j)) (modByMonic_add_div F (X - C (Rr ρ)))
    rw [modByMonic_X_sub_C_eq_C_eval] at h1
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at h1
    rw [← h1]
    field_simp
    ring
  simp only [hdiv, mul_add, Finset.sum_add_distrib]
  rw [M_poly_B83b hP Q hdeg i, zero_add]
  have h2 := (R_spec hP hρ).2.2 i
  calc _ = F.eval (Rr ρ) * ∑ j, (dM G H i j : Hyperreal) * (Xv G j - Rr ρ)⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h2, mul_zero]
lemma sq_B83b (hP : Pair G H) (hρ : PoleData G H ρ)
    (hN : ∀ i, ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ)) {u w : ℤ} (huw : u ≠ w)
    (hd : ∀ i, (G.degree i : ℤ) = u ∨ (G.degree i : ℤ) = w) :
    kerM G H (fun i => if (G.degree i : ℤ) = u then wc G 2 i ^ 2 else 0) := by
  by_cases hex : ∃ i, (G.degree i : ℤ) = u
  swap
  · intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only []
    rw [ite_eq_right fun h => hex ⟨j, h⟩, mul_zero]
  obtain ⟨i0, hi0⟩ := hex
  have h5 := (p_s_ge hP hρ).1
  set F : Polynomial Hyperreal := (X - C (u : Hyperreal)) ^ 2 * (X - C (w : Hyperreal)) ^ 3
    with hF
  have hFd : F.natDegree ≤ pIdx G H := by
    refine le_trans (natDegree_mul_le.trans (add_le_add (natDegree_pow_le.trans ?_)
      (natDegree_pow_le.trans ?_))) h5 (b := 2 + 3) <;>
      rw [natDegree_X_sub_C]
  have hRs : St_B83b (Rr ρ) (ArchimedeanClass.stdPart (Rr ρ)) := ⟨(R_spec hP hρ).2.1, rfl⟩
  set R0 := ArchimedeanClass.stdPart (Rr ρ) with hR0
  have huR : (u : ℝ) - R0 ≠ 0 := by
    have h := hN i0
    rw [sub_ne_zero, ← hi0]
    exact_mod_cast h.symm
  have huw' : ((u : ℝ) - w) ^ 3 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast huw))
  have hep := Hyperreal.epsilon_ne_zero
  set t : ℝ := ((u : ℝ) - w) ^ 3 * ((u : ℝ) - R0)⁻¹ with ht
  have ht0 : t ≠ 0 := mul_ne_zero huw' (inv_ne_zero huR)
  have hsub : ∀ {z y : Hyperreal} {r s : ℝ}, St_B83b z r → St_B83b y s →
      St_B83b (z - y) (r - s) := fun {z y r s} hz hy => by
    have := St_add_B83b hz (St_mul_B83b (St_int_B83b (-1)) hy)
    convert this using 1 <;> push_cast <;> ring
  have hlim : ∀ j, St_B83b (F.eval (Xv G j) / (Xv G j - Rr ρ) * (Hyperreal.epsilon ^ 2)⁻¹)
      (((if (G.degree j : ℤ) = u then wc G 2 j ^ 2 else 0 : ℤ) : ℝ) * t) := by
    intro j
    obtain ⟨y, hX, hy⟩ := X_step_B83b G j
    have hXs : St_B83b (Xv G j) ((G.degree j : ℤ) : ℝ) := by
      have := St_add_B83b (St_int_B83b (G.degree j : ℤ)) (St_mul_B83b St_eps_B83b hy)
      rwa [zero_mul, add_zero, ← hX] at this
    have hjR : ((G.degree j : ℤ) : ℝ) - R0 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (hN j).symm
    have hinv := St_inv_B83b (hsub hXs hRs) hjR
    by_cases hj : (G.degree j : ℤ) = u
    · rw [ite_eq_left hj]
      have h1 := St_mul_B83b (St_pow_B83b hy 2)
        (St_mul_B83b (St_pow_B83b (hsub hXs (St_int_B83b w)) 3) hinv)
      rw [hj] at h1
      convert h1 using 1
      · have : Xv G j - (u : Hyperreal) = Hyperreal.epsilon * y := by rw [hX, hj]; ring
        simp only [hF, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        rw [this, div_eq_mul_inv]
        field_simp
      · push_cast; rw [ht]
    · rw [ite_eq_right hj]
      have hjw := (hd j).resolve_left hj
      have h1 := St_mul_B83b (St_mul_B83b St_eps_B83b (St_pow_B83b hy 3))
        (St_mul_B83b (St_pow_B83b (hsub hXs (St_int_B83b u)) 2) hinv)
      convert h1 using 1
      · have : Xv G j - (w : Hyperreal) = Hyperreal.epsilon * y := by rw [hX, hjw]; ring
        simp only [hF, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        rw [this, div_eq_mul_inv]
        field_simp
      · push_cast; ring
  intro i
  have h1 := St_sum_B83b Finset.univ _ _ fun j _ =>
    St_mul_B83b (St_int_B83b (dM G H i j)) (hlim j)
  have h2 : ∑ j, (dM G H i j : Hyperreal) *
      (F.eval (Xv G j) / (Xv G j - Rr ρ) * (Hyperreal.epsilon ^ 2)⁻¹) = 0 := by
    have h3 := M_div_B83b hP hρ F hFd i
    calc _ = (∑ j, (dM G H i j : Hyperreal) * (F.eval (Xv G j) / (Xv G j - Rr ρ))) *
          (Hyperreal.epsilon ^ 2)⁻¹ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h3, zero_mul]
  rw [h2] at h1
  have h3 := h1.2
  rw [ArchimedeanClass.stdPart_zero] at h3
  have h4 : ((∑ j, dM G H i j * (if (G.degree j : ℤ) = u then wc G 2 j ^ 2 else 0) : ℤ) : ℝ) * t
      = 0 := by
    rw [h3]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact_mod_cast (mul_eq_zero.mp h4).resolve_right ht0
lemma ker_u_B83b (hP : Pair G H) (hρ : PoleData G H ρ)
    (hN : ∀ i, ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ)) {u w : ℤ} (huw : u ≠ w)
    (hd : ∀ i, (G.degree i : ℤ) = u ∨ (G.degree i : ℤ) = w) (c : ℤ) :
    kerM G H (ind fun i => (G.degree i : ℤ) = u ∧ wc G 2 i = c) := by
  have h5 := (p_s_ge hP hρ).1
  have hq := q_le hP hρ
  obtain ⟨_, hn1, hn2, _, _, _⟩ := narrow15 hP hρ
  have hk : ∀ a : ℤ, kerM G H (ind fun j => (G.degree j : ℤ) = a) := by
    intro a
    rcases lt_or_ge a 0 with ha | ha
    · intro i
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ ((G.degree j : ℤ) = a) := by omega
      simp [ind, this]
    · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le ha
      simpa using deg_balance hP b
  refine interp_B83b (fun i => (G.degree i : ℤ) = u) (wc G 2) 3 ?_ (fun k hk3 => ?_) c
  · refine levels_B83b _ _ (nbP_B83b G fun j => (G.degree j : ℤ) = u) 2 (u - w) (w * u)
      (fun i hi => by rw [wc2_B83b hd i, hi]) fun i i' hi hi' => ?_
    have := spread_B83b hP hρ _ (hk u) i i' (by omega) (by rw [hi, hi'])
    push_cast
    omega
  · interval_cases k
    · intro i; simpa [ind] using hk u i
    · have hl := pair_ker_wc hP 2
      have hdl := M_Xc hP 2 (by omega) 1
      refine ker_lin_B83b hdl hl hl (2 * (u - w)) 1 (-2 * w) 0
        (mul_ne_zero two_ne_zero (sub_ne_zero.mpr huw)) fun j => ?_
      have e : Xc G 2 1 j = 2 * (G.degree j : ℤ) * wc G 2 j := by
        simp [Xc, Finset.sum_range_succ, wc_one]; ring
      rw [e]
      rcases hd j with h | h
      · rw [ite_eq_left h, h]; ring
      · rw [ite_eq_right (by rw [h]; exact huw.symm), h]; ring
    · intro i; simpa using sq_B83b hP hρ hN huw hd i
theorem first_split_ker (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (hD : (dS G H).card = 2) (hN : ∀ i, ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ))
    (a c : ℤ) : kerM G H (ind fun i => (G.degree i : ℤ) = a ∧ wc G 2 i = c) := by
  obtain ⟨u, w, huw, hd⟩ := two_deg_B83b hP hρ hD
  by_cases hu : a = u
  · subst hu; exact ker_u_B83b hP hρ hN huw hd c
  by_cases hw : a = w
  · subst hw; exact ker_u_B83b hP hρ hN huw.symm (fun i => (hd i).symm) c
  intro i
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ¬ ((G.degree j : ℤ) = a) := fun h => by
    rcases hd j with h1 | h1 <;> omega
  simp [ind, this]
end P157
open P157
end P155
open P155 P155.P156 P155.P157
namespace P158
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
def SplitShape (G : SimpleGraph (Fin n)) (Lam : Polynomial Hyperreal) : Prop :=
  ∃ (i1 i2 : Fin n) (c lam : Hyperreal),
    G.degree i1 = G.degree i2 ∧ wc G 2 i1 < wc G 2 i2 ∧
    (∀ i, G.degree i = G.degree i1 → wc G 2 i = wc G 2 i1 ∨ wc G 2 i = wc G 2 i2) ∧
    (∀ i i', G.degree i ≠ G.degree i1 → G.degree i' = G.degree i → wc G 2 i' = wc G 2 i) ∧
    c ≠ 0 ∧ Lam = C c * (X - C lam) ∧
    0 ≤ ArchimedeanClass.mk ((lam - (G.degree i1 : Hyperreal)) * Hyperreal.omega) ∧
    (wc G 2 i1 : ℝ) <
      ArchimedeanClass.stdPart ((lam - (G.degree i1 : Hyperreal)) * Hyperreal.omega) ∧
    ArchimedeanClass.stdPart ((lam - (G.degree i1 : Hyperreal)) * Hyperreal.omega) <
      (wc G 2 i2 : ℝ)
end P158
open P158
namespace P159
open Classical Polynomial
namespace P161
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma ker_deg_B83c (hP : Pair G H) (a : ℤ) : kerM G H (ind fun j => (G.degree j : ℤ) = a) := by
  rcases lt_or_ge a 0 with ha | ha
  · intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ ((G.degree j : ℤ) = a) := by omega
    simp [ind, this]
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    simpa using deg_balance hP b
lemma no_equi_B83c (hP : Pair G H) (f : Fin n → ℤ) (T : Finset ℤ) (hT : ∀ i, f i ∈ T)
    (hc : T.card < n) (h : ∀ i i', f i = f i' → ∀ b ∈ T,
      nbP_B83b G (fun j => f j = b) i = nbP_B83b G (fun j => f j = b) i') : False := by
  obtain ⟨i, _, i', _, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := T) (f := f) (by simpa using hc)
    fun i _ => hT i
  have hcard : ∀ (i : Fin n) (b : ℤ),
      ((Finset.univ.filter fun j => G.Adj i j ∧ f j = b).card : ℤ) =
        nbP_B83b G (fun j => f j = b) i := by
    intro i b
    rw [Finset.card_filter, nbP_B83b]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : G.Adj i j <;> by_cases h2 : f j = b <;> simp [aE, ind, h1, h2]
  refine hne (hP.2.2.1 i i' fun k => equitable_walks G f (fun a a' ha b => ?_) k i i' he)
  by_cases hb : b ∈ T
  · have h1 := h a a' ha b hb
    rw [← hcard, ← hcard] at h1
    convert (Nat.cast_injective h1 : _) using 2
  · rw [Finset.filter_eq_empty_iff.mpr, Finset.filter_eq_empty_iff.mpr]
    · rintro j _ ⟨_, hj⟩; exact hb (hj ▸ hT j)
    · rintro j _ ⟨_, hj⟩; exact hb (hj ▸ hT j)
lemma lam_le_B83c (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam) :
    Lam.natDegree ≤ 1 := by
  have h := hL.2.1
  have hq := q_le hP hρ
  obtain ⟨_, hn1, hn2, _, _, _⟩ := narrow15 hP hρ
  unfold Jn at h
  omega
lemma lam_tight_B83c (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    {c1 c0 : Hyperreal} (hLam : Lam = C c1 * X + C c0) (hc : c1 ≠ 0) :
    n = 2 * pIdx G H + 2 * sIdx G H ρ := by
  have h := hL.2.1
  have h1 : Lam.natDegree = 1 := by rw [hLam]; exact natDegree_linear hc
  have hq := q_le hP hρ
  obtain ⟨_, hn1, hn2, _, _, _⟩ := narrow15 hP hρ
  unfold Jn at h
  omega
def StP_B83c (F : Polynomial Hyperreal) (f : Polynomial ℝ) : Prop :=
  (∀ d, 0 ≤ ArchimedeanClass.mk (F.coeff d)) ∧ stP F = f
lemma StP_mul_B83c {F K : Polynomial Hyperreal} {f g : Polynomial ℝ} (hF : StP_B83c F f)
    (hK : StP_B83c K g) : StP_B83c (F * K) (f * g) := by
  obtain ⟨h1, h2⟩ := stP_mul F K hF.1 hK.1
  exact ⟨h1, by rw [h2, hF.2, hK.2]⟩
lemma StP_add_B83c {F K : Polynomial Hyperreal} {f g : Polynomial ℝ} (hF : StP_B83c F f)
    (hK : StP_B83c K g) : StP_B83c (F + K) (f + g) :=
  ⟨fun d => by
    rw [coeff_add]; exact (le_min (hF.1 d) (hK.1 d)).trans (ArchimedeanClass.min_le_mk_add _ _),
    by rw [stP_add F K hF.1 hK.1, hF.2, hK.2]⟩
lemma StP_C_B83c {z : Hyperreal} {r : ℝ} (hz : St_B83b z r) : StP_B83c (C z) (C r) :=
  ⟨fun d => by rw [coeff_C]; split_ifs <;> simp [hz.1], by rw [(stP_C_X z).1, hz.2]⟩
lemma StP_X_B83c : StP_B83c (X : Polynomial Hyperreal) X :=
  ⟨fun d => by rw [coeff_X]; split_ifs <;> simp, (stP_C_X 0).2⟩
lemma StP_pow_B83c {F : Polynomial Hyperreal} {f : Polynomial ℝ} (hF : StP_B83c F f) (k : ℕ) :
    StP_B83c (F ^ k) (f ^ k) := by
  induction k with
  | zero =>
    have := StP_C_B83c (St_int_B83b 1)
    simpa using this
  | succ k ih => rw [pow_succ, pow_succ]; exact StP_mul_B83c ih hF
lemma Ltr_st_B83c (G : SimpleGraph (Fin n)) (k : ℕ) (hk : 1 ≤ k) (i0 : Fin n) :
    St_B83b (Ltr G k i0) (G.degree i0) := by
  have h := St_sum_B83b (Finset.range k)
    (fun j => (wc G (j + 1) i0 : Hyperreal) * Hyperreal.epsilon ^ j)
    (fun j => (wc G (j + 1) i0 : ℝ) * 0 ^ j)
    fun j _ => St_mul_B83b (St_int_B83b _) (St_pow_B83b St_eps_B83b j)
  have h2 : ∑ j ∈ Finset.range k, (wc G (j + 1) i0 : ℝ) * 0 ^ j = (G.degree i0 : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp [wc_one]
  rw [h2] at h
  exact h
lemma num_st_B83c (hP : Pair G H) (hρ : PoleData G H ρ) {c1 c0 : Hyperreal}
    (hLam : Lam = C c1 * X + C c0) (k : ℕ) (hk : 1 ≤ k) (i0 : Fin n) (κ : Hyperreal) {α β : ℝ}
    (hα : St_B83b (κ * (c1 * Hyperreal.epsilon ^ k)) α)
    (hβ : St_B83b (κ * (c1 * Ltr G k i0 + c0)) β) :
    StP_B83c (C κ * numP G H ρ Lam k i0)
      (C (((G.degree i0 : ℝ) - ArchimedeanClass.stdPart (Rr ρ)) ^ Jn G H ρ) *
        (C α * X + C β)) := by
  have hR : St_B83b (Ltr G k i0 - Rr ρ)
      ((G.degree i0 : ℝ) - ArchimedeanClass.stdPart (Rr ρ)) := by
    have hRs : St_B83b (Rr ρ) (ArchimedeanClass.stdPart (Rr ρ)) := ⟨(R_spec hP hρ).2.1, rfl⟩
    have := St_add_B83b (Ltr_st_B83c G k hk i0) (St_mul_B83b (St_int_B83b (-1)) hRs)
    convert this using 1 <;> push_cast <;> ring
  have he : St_B83b (Hyperreal.epsilon ^ k) 0 := by
    have := St_pow_B83b St_eps_B83b k
    rwa [zero_pow (by omega)] at this
  have h1 := StP_mul_B83c
    (StP_pow_B83c (StP_add_B83c (StP_C_B83c hR) (StP_mul_B83c (StP_C_B83c he) StP_X_B83c))
      (Jn G H ρ))
    (StP_add_B83c (StP_mul_B83c (StP_C_B83c hα) StP_X_B83c) (StP_C_B83c hβ))
  convert h1 using 1
  · rw [numP, hLam]
    simp only [add_comp, mul_comp, C_comp, X_comp, C_mul, C_add, C_sub]
    ring
  · simp
lemma lmul_pos_B83c (k : ℕ) (i0 : Fin n) (a : ℝ) (ha : a ∈ lvls G k i0) :
    1 ≤ lmul G k i0 a := by
  obtain ⟨i, hi, h⟩ := Finset.mem_image.mp ha
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
lemma no_split_B83c (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (hN : ∀ i, ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ)) {c1 c0 : Hyperreal}
    (hLam : Lam = C c1 * X + C c0) (k : ℕ) (hk : 1 ≤ k) (i0 : Fin n)
    (hker : ∀ c : ℤ, kerM G H (ind fun i => i ∈ tcl G k i0 ∧ wc G (k + 1) i = c))
    (hB : c1 * Ltr G k i0 + c0 ≠ 0)
    (hA : St_B83b ((c1 * Ltr G k i0 + c0)⁻¹ * (c1 * Hyperreal.epsilon ^ k)) 0)
    (i i' : Fin n) (hi : i ∈ tcl G k i0) (hi' : i' ∈ tcl G k i0) :
    wc G (k + 1) i = wc G (k + 1) i' := by
  by_contra hne
  have h2 : 2 ≤ (lvls G k i0).card := by
    refine Finset.one_lt_card.mpr ⟨_, Finset.mem_image_of_mem _ hi, _,
      Finset.mem_image_of_mem _ hi', ?_⟩
    exact_mod_cast hne
  have h1 : St_B83b ((c1 * Ltr G k i0 + c0)⁻¹ * (c1 * Ltr G k i0 + c0)) 1 := by
    rw [inv_mul_cancel₀ hB]; simpa using St_int_B83b 1
  have h3 := num_st_B83c hP hρ hLam k hk i0 _ hA h1
  have he : ((G.degree i0 : ℝ) - ArchimedeanClass.stdPart (Rr ρ)) ^ Jn G H ρ ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (hN i0).symm)
  obtain ⟨a, ha, h4⟩ := resid_const (lvls G k i0) h2 (lmul G k i0) (lmul_pos_B83c k i0) _ he
  refine h4 ?_
  have h5 := split_test hP hρ hL k i0 hker _ h3.1 a ha
  rw [h3.2] at h5
  simpa using h5
theorem first_split_shape (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (hD : (dS G H).card = 2) (hN : ∀ i, ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ)) :
    SplitShape G Lam := by
  obtain ⟨u, w, huw, hd⟩ := two_deg_B83b hP hρ hD
  have hep := Hyperreal.epsilon_ne_zero
  have htcl : ∀ i0 i, i ∈ tcl G 1 i0 ↔ (G.degree i : ℤ) = (G.degree i0 : ℤ) := by
    intro i0 i
    simp [tcl, wc_one]
  have hker : ∀ i0, ∀ c : ℤ, kerM G H (ind fun i => i ∈ tcl G 1 i0 ∧ wc G (1 + 1) i = c) := by
    intro i0 c
    simp only [htcl]
    exact first_split_ker hP hρ hL hD hN _ c
  have hLtr : ∀ i0, Ltr G 1 i0 = ((G.degree i0 : ℤ) : Hyperreal) := by
    intro i0; simp [Ltr, wc_one]
  obtain ⟨i1, i2, hdeg, hlt⟩ : ∃ i1 i2, G.degree i1 = G.degree i2 ∧ wc G 2 i1 < wc G 2 i2 := by
    by_contra hcon
    push Not at hcon
    have hconst : ∀ i i', (G.degree i : ℤ) = G.degree i' → wc G 2 i = wc G 2 i' := fun i i' h =>
      le_antisymm (hcon i' i (by exact_mod_cast h.symm)) (hcon i i' (by exact_mod_cast h))
    refine no_equi_B83c hP (fun i => (G.degree i : ℤ)) {u, w} (fun i => by simpa using hd i)
      (Finset.card_le_two.trans_lt (by have := hP.1; omega)) fun i i' h b hb => ?_
    have h' : (G.degree i : ℤ) = G.degree i' := h
    have h2 := hconst i i' h'
    rcases (by simpa using hb : b = u ∨ b = w) with rfl | rfl
    · rw [wc2_B83b hd i, wc2_B83b hd i', h'] at h2
      exact mul_left_cancel₀ (sub_ne_zero.mpr huw) (add_right_cancel h2)
    · rw [wc2_B83b (fun i => (hd i).symm) i, wc2_B83b (fun i => (hd i).symm) i', h'] at h2
      exact mul_left_cancel₀ (sub_ne_zero.mpr huw.symm) (add_right_cancel h2)
  obtain ⟨c1, c0, hLam⟩ := exists_eq_X_add_C_of_natDegree_le_one (lam_le_B83c hP hρ hL)
  have mem1 : i1 ∈ tcl G 1 i1 := (htcl i1 i1).mpr rfl
  have mem2 : i2 ∈ tcl G 1 i1 := (htcl i1 i2).mpr (by exact_mod_cast hdeg.symm)
  have hns : ∀ hB : c1 * Ltr G 1 i1 + c0 ≠ 0,
      ¬ 0 < ArchimedeanClass.mk ((c1 * Ltr G 1 i1 + c0)⁻¹ * (c1 * Hyperreal.epsilon ^ 1)) :=
    fun hB h => hlt.ne (no_split_B83c hP hρ hL hN hLam 1 le_rfl i1 (hker i1) hB
      ⟨h.le, ArchimedeanClass.stdPart_eq_zero.mpr h.ne'⟩ i1 i2 mem1 mem2)
  have hc1 : c1 ≠ 0 := by
    rintro rfl
    have hc0 : c0 ≠ 0 := by
      rintro rfl; exact hL.1 (by rw [hLam]; simp)
    exact hns (by simpa using hc0) (by simp)
  set A := c1 * Hyperreal.epsilon ^ 1 with hA
  set B := c1 * Ltr G 1 i1 + c0 with hB
  have hA0 : A ≠ 0 := mul_ne_zero hc1 (pow_ne_zero _ hep)
  have hfin : 0 ≤ ArchimedeanClass.mk (A⁻¹ * B) := by
    by_cases hB0 : B = 0
    · rw [hB0]; simp
    · have h1 := not_lt.mp (hns hB0)
      have h2 : A⁻¹ * B * (B⁻¹ * A) = 1 := by field_simp
      have h3 := congrArg ArchimedeanClass.mk h2
      rw [ArchimedeanClass.mk_mul, ArchimedeanClass.mk_one] at h3
      rw [← h3]
      exact (add_le_add le_rfl h1).trans (add_zero _).le
  set β := ArchimedeanClass.stdPart (A⁻¹ * B) with hβ
  have hBs : St_B83b (A⁻¹ * B) β := ⟨hfin, rfl⟩
  have hBe : B = A * (A⁻¹ * B) := by rw [mul_inv_cancel_left₀ hA0]
  have hn := lam_tight_B83c hP hρ hL hLam hc1
  have hsp : ∀ i i', (G.degree i : ℤ) = G.degree i' →
      |nbP_B83b G (fun j => (G.degree j : ℤ) = u) i -
        nbP_B83b G (fun j => (G.degree j : ℤ) = u) i'| ≤ 1 := by
    intro i i' h
    have := spread_B83b hP hρ _ (ker_deg_B83c hP u) i i' (by exact_mod_cast h)
      (by simp only [h])
    omega
  have htwo : ∀ i, G.degree i = G.degree i1 → wc G 2 i = wc G 2 i1 ∨ wc G 2 i = wc G 2 i2 := by
    intro i hi
    have e1 : (G.degree i : ℤ) = G.degree i1 := by exact_mod_cast hi
    have e2 : (G.degree i2 : ℤ) = G.degree i1 := by exact_mod_cast hdeg.symm
    have a1 := abs_le.mp (hsp i i1 e1)
    have a2 := abs_le.mp (hsp i i2 (e1.trans e2.symm))
    have a3 := abs_le.mp (hsp i1 i2 e2.symm)
    have hne := hlt.ne
    have w0 := wc2_B83b hd i
    have w1 := wc2_B83b hd i1
    have w2 := wc2_B83b hd i2
    rw [e1] at w0
    rw [e2] at w2
    have hne' : nbP_B83b G (fun j => (G.degree j : ℤ) = u) i1 ≠
        nbP_B83b G (fun j => (G.degree j : ℤ) = u) i2 := fun h => hne (by rw [w1, w2, h])
    have : nbP_B83b G (fun j => (G.degree j : ℤ) = u) i =
        nbP_B83b G (fun j => (G.degree j : ℤ) = u) i1 ∨
        nbP_B83b G (fun j => (G.degree j : ℤ) = u) i =
        nbP_B83b G (fun j => (G.degree j : ℤ) = u) i2 := by omega
    rcases this with h | h
    · left; rw [w0, w1, h]
    · right; rw [w0, w2, h]
  set l1 : ℝ := (wc G 2 i1 : ℝ) with hl1
  set l2 : ℝ := (wc G 2 i2 : ℝ) with hl2
  have hl : l1 < l2 := by rw [hl1, hl2]; exact_mod_cast hlt
  have hlv : lvls G 1 i1 = {l1, l2} := by
    ext x
    simp only [lvls, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases htwo i (by exact_mod_cast (htcl i1 i).mp hi) with h | h
      · left; rw [hl1, ← h]
      · right; rw [hl2, ← h]
    · rintro (rfl | rfl)
      · exact ⟨i1, mem1, rfl⟩
      · exact ⟨i2, mem2, rfl⟩
  have hmul : ∀ i ∈ tcl G 1 i1, 2 ≤ lmul G 1 i1 (wc G 2 i : ℝ) := by
    intro i hi
    obtain ⟨j, _, hj, hj1, hj2⟩ := class_two hP _ (hker i1 (wc G 2 i)) i
      (by rw [(narrow15 hP hρ).1]; exact Finset.mem_univ i) ⟨hi, rfl⟩
    refine Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, j,
      Finset.mem_filter.mpr ⟨hj1, ?_⟩, hj.symm⟩
    exact_mod_cast hj2
  have hm1 : 2 ≤ lmul G 1 i1 l1 := hmul i1 mem1
  have hm2 : 2 ≤ lmul G 1 i1 l2 := hmul i2 mem2
  have hnum := num_st_B83c hP hρ hLam 1 le_rfl i1 A⁻¹ (α := 1)
    (by rw [← hA, inv_mul_cancel₀ hA0]; simpa using St_int_B83b 1) hBs
  have he : ((G.degree i1 : ℝ) - ArchimedeanClass.stdPart (Rr ρ)) ^ Jn G H ρ ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (hN i1).symm)
  have hres := split_test hP hρ hL 1 i1 (hker i1) _ hnum.1 l1 (by rw [hlv]; simp)
  have hden : lvlDen (lvls G 1 i1) (lmul G 1 i1) l1 = (X - C l2) ^ lmul G 1 i1 l2 := by
    have : ({l1, l2} : Finset ℝ).erase l1 = {l2} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨by rw [h]; exact hl.ne', Or.inr h⟩⟩
    rw [lvlDen, hlv, this, Finset.prod_singleton]
  rw [hnum.2, hden] at hres
  have hr0 := resid_lin 0 (C 1 * X + C β) ((X - C l2) ^ lmul G 1 i1 l2)
    (((G.degree i1 : ℝ) - ArchimedeanClass.stdPart (Rr ρ)) ^ Jn G H ρ) l1 (lmul G 1 i1 l1)
  rw [zero_add, hres] at hr0
  have hz : resid 0 ((X - C l2) ^ lmul G 1 i1 l2) l1 (lmul G 1 i1 l1) = 0 := by simp [resid]
  rw [hz, zero_add] at hr0
  have hroot := (resid_two l1 l2 hl.ne _ _ (by omega) (by omega) 1 β).mp
    ((mul_eq_zero.mp hr0.symm).resolve_left he)
  set a : ℝ := (lmul G 1 i1 l1 : ℝ)
  set b : ℝ := (lmul G 1 i1 l2 : ℝ)
  have ha : (2 : ℝ) ≤ a := Nat.ofNat_le_cast.mpr hm1
  have hb : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr hm2
  have hq0 : 0 < (a - 1) / (a + b - 2) := div_pos (by linarith) (by linarith)
  have hq1 : (a - 1) / (a + b - 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hmu : (-c0 / c1 - (G.degree i1 : Hyperreal)) * Hyperreal.omega = -(A⁻¹ * B) := by
    rw [hA, hB, hLtr, ← Hyperreal.inv_epsilon]
    push_cast
    field_simp
    ring
  have hst : ArchimedeanClass.stdPart ((-c0 / c1 - (G.degree i1 : Hyperreal)) * Hyperreal.omega)
      = -β := by rw [hmu, ArchimedeanClass.stdPart_neg]
  refine ⟨i1, i2, c1, -c0 / c1, hdeg, hlt, htwo, fun i i' hi hi' => ?_, hc1, ?_, ?_, ?_, ?_⟩
  ·
    have hne : ((G.degree i : ℤ) : ℝ) - ((G.degree i1 : ℤ) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hi)
    have h1 : St_B83b (((G.degree i : ℤ) : Hyperreal) - ((G.degree i1 : ℤ) : Hyperreal) +
        Hyperreal.epsilon * (A⁻¹ * B)) (((G.degree i : ℤ) : ℝ) - ((G.degree i1 : ℤ) : ℝ)) := by
      have := St_add_B83b (St_int_B83b ((G.degree i : ℤ) - (G.degree i1 : ℤ)))
        (St_mul_B83b St_eps_B83b hBs)
      convert this using 1 <;> push_cast <;> ring
    have h2 : c1 * Ltr G 1 i + c0 = c1 * (((G.degree i : ℤ) : Hyperreal) -
        ((G.degree i1 : ℤ) : Hyperreal) + Hyperreal.epsilon * (A⁻¹ * B)) := by
      have h3 : c1 * (Hyperreal.epsilon * (A⁻¹ * B)) = B := by
        conv_rhs => rw [hBe]
        rw [hA]; ring
      rw [mul_add, h3, hB, hLtr, hLtr]; ring
    have h4 := (St_ne_B83b h1 hne).2
    refine no_split_B83c hP hρ hL hN hLam 1 le_rfl i (hker i) (by rw [h2]; exact mul_ne_zero hc1 h4)
      ?_ i' i ((htcl i i').mpr (by exact_mod_cast hi')) ((htcl i i).mpr rfl)
    have h5 := St_mul_B83b (St_inv_B83b h1 hne) St_eps_B83b
    rw [mul_zero] at h5
    convert h5 using 1
    rw [h2]
    field_simp
  · rw [hLam, mul_sub, ← C_mul, show c1 * (-c0 / c1) = -c0 by field_simp, C_neg, sub_neg_eq_add]
  · rw [hmu, ArchimedeanClass.mk_neg]; exact hfin
  · rw [hst]; nlinarith
  · rw [hst]; nlinarith
end P161
open P161
end P159
open P159 P159.P161
namespace P163
open Classical Polynomial
namespace P165
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma comb_B83d (P1 P2 P3 : Fin n → Prop) (g : Fin n → ℤ) (a b c : ℤ)
    (h : ∀ j, g j = a * ind P1 j + b * ind P2 j + c * ind P3 j) (i : Fin n) :
    ∑ j, aE ℤ G i j * g j =
      a * nbP_B83b G P1 i + b * nbP_B83b G P2 i + c * nbP_B83b G P3 i := by
  simp only [nbP_B83b, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]; ring
theorem R0_two_next (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (hD : (dS G H).card = 2) (hN : ∀ i, ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ))
    (hS : SplitShape G Lam) : False := by
  obtain ⟨i1, i2, c, lam, hdeg, hlt, hlv, hothers, hc, hLam', hfin, hlo, hhi⟩ := hS
  have h5 := (p_s_ge hP hρ).1
  have hep := Hyperreal.epsilon_ne_zero
  have hLam : Lam = C c * X + C (-(c * lam)) := by rw [hLam', C_neg, C_mul]; ring
  have hn := lam_tight_B83c hP hρ hL hLam hc
  obtain ⟨w, huw, hd⟩ : ∃ w : ℤ, (G.degree i1 : ℤ) ≠ w ∧
      ∀ i, (G.degree i : ℤ) = G.degree i1 ∨ (G.degree i : ℤ) = w := by
    obtain ⟨u, w, huw, hd⟩ := two_deg_B83b hP hρ hD
    rcases hd i1 with h | h
    · exact ⟨w, h ▸ huw, fun i => by rw [h]; exact hd i⟩
    · exact ⟨u, h ▸ huw.symm, fun i => by rw [h]; exact (hd i).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (G.degree i1 : ℤ) = u := ⟨_, rfl⟩
  rw [hu] at huw hd
  obtain ⟨l1, hl1⟩ : ∃ l, wc G 2 i1 = l := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l, wc G 2 i2 = l := ⟨_, rfl⟩
  have hl : l1 ≠ l2 := by rw [← hl1, ← hl2]; exact hlt.ne
  have hlv' : ∀ i, (G.degree i : ℤ) = u → wc G 2 i = l1 ∨ wc G 2 i = l2 := by
    intro i hi
    rw [← hl1, ← hl2]
    exact hlv i (by rw [← hu] at hi; exact_mod_cast hi)
  obtain ⟨l3, hl3⟩ : ∃ l3, ∀ i, (G.degree i : ℤ) = w → wc G 2 i = l3 := by
    by_cases hex : ∃ i, (G.degree i : ℤ) = w
    · obtain ⟨i0, h0⟩ := hex
      refine ⟨wc G 2 i0, fun i hi => hothers i0 i ?_ ?_⟩
      · intro h
        have : (G.degree i0 : ℤ) = G.degree i1 := by exact_mod_cast h
        omega
      · have : (G.degree i : ℤ) = G.degree i0 := by omega
        exact_mod_cast this
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hex⟩
  obtain ⟨P1, hP1⟩ : ∃ P : Fin n → Prop, P = fun i => (G.degree i : ℤ) = u ∧ wc G 2 i = l1 :=
    ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : Fin n → Prop, P = fun i => (G.degree i : ℤ) = u ∧ wc G 2 i = l2 :=
    ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ P : Fin n → Prop, P = fun i => (G.degree i : ℤ) = w := ⟨_, rfl⟩
  have K1 : kerM G H (ind P1) := by rw [hP1]; exact first_split_ker hP hρ hL hD hN u l1
  have K2 : kerM G H (ind P2) := by rw [hP2]; exact first_split_ker hP hρ hL hD hN u l2
  have K3 : kerM G H (ind P3) := by rw [hP3]; exact ker_deg_B83c hP w
  have cov : ∀ j, ((G.degree j : ℤ) = u ∧ wc G 2 j = l1 ∧ ind P1 j = 1 ∧ ind P2 j = 0 ∧
        ind P3 j = 0) ∨
      ((G.degree j : ℤ) = u ∧ wc G 2 j = l2 ∧ ind P1 j = 0 ∧ ind P2 j = 1 ∧ ind P3 j = 0) ∨
      ((G.degree j : ℤ) = w ∧ wc G 2 j = l3 ∧ ind P1 j = 0 ∧ ind P2 j = 0 ∧ ind P3 j = 1) := by
    intro j
    rw [hP1, hP2, hP3]
    rcases hd j with h | h
    · rcases hlv' j h with h' | h'
      · left; simp [ind, h, h', huw, hl]
      · right; left; simp [ind, h, h', huw, hl.symm]
    · right; right; simp [ind, h, hl3 j h, huw.symm]
  have E1 : ∀ i, (G.degree i : ℤ) = nbP_B83b G P1 i + nbP_B83b G P2 i + nbP_B83b G P3 i := by
    intro i
    have h := comb_B83d (G := G) P1 P2 P3 (wc G 0) 1 1 1 (fun j => by
      rcases cov j with ⟨_, _, a, b, c⟩ | ⟨_, _, a, b, c⟩ | ⟨_, _, a, b, c⟩ <;>
        rw [a, b, c] <;> simp [wc]) i
    rw [← wc_one, one_mul, one_mul, one_mul] at *
    exact h
  have E2 : ∀ i, wc G 2 i = u * nbP_B83b G P1 i + u * nbP_B83b G P2 i + w * nbP_B83b G P3 i :=
    comb_B83d (G := G) P1 P2 P3 (wc G 1) u u w fun j => by
      rcases cov j with ⟨d, _, a, b, c⟩ | ⟨d, _, a, b, c⟩ | ⟨d, _, a, b, c⟩ <;>
        rw [wc_one, a, b, c, d] <;> ring
  have E3 : ∀ i, wc G 3 i = l1 * nbP_B83b G P1 i + l2 * nbP_B83b G P2 i + l3 * nbP_B83b G P3 i :=
    comb_B83d (G := G) P1 P2 P3 (wc G 2) l1 l2 l3 fun j => by
      rcases cov j with ⟨_, d, a, b, c⟩ | ⟨_, d, a, b, c⟩ | ⟨_, d, a, b, c⟩ <;>
        rw [a, b, c, d] <;> ring
  have N3 : ∀ i i', (G.degree i : ℤ) = G.degree i' → wc G 2 i = wc G 2 i' →
      nbP_B83b G P3 i = nbP_B83b G P3 i' := by
    intro i i' h1 h2
    have a1 := E1 i; have a2 := E1 i'; have b1 := E2 i; have b2 := E2 i'
    refine mul_left_cancel₀ (sub_ne_zero.mpr huw) ?_
    linear_combination u * (h1 - a1 + a2) - (h2 - b1 + b2)
  have Kf := pair_ker_wc hP 3
  have Kh := pair_ker_wc hP 4
  have K22 := M_Xc hP 2 (by omega) 2
  have K23 := M_Xc hP 2 (by omega) 3
  have K33 := M_Xc hP 3 (by omega) 3
  have x22 : ∀ j, Xc G 2 2 j = 2 * (G.degree j : ℤ) * wc G 3 j + wc G 2 j ^ 2 := by
    intro j; simp [Xc, Finset.sum_range_succ, wc_one]; ring
  have x23 : ∀ j, Xc G 2 3 j = 2 * (G.degree j : ℤ) * wc G 4 j + 2 * wc G 2 j * wc G 3 j := by
    intro j; simp [Xc, Finset.sum_range_succ, wc_one]; ring
  have x33 : ∀ j, Xc G 3 3 j = 3 * (G.degree j : ℤ) ^ 2 * wc G 4 j +
      6 * (G.degree j : ℤ) * wc G 2 j * wc G 3 j + wc G 2 j ^ 3 := by
    intro j; simp [Xc, Finset.sum_range_succ, wc_one]; ring
  have Kl2 : kerM G H (fun j => wc G 2 j ^ 2) :=
    ker_lin_B83b K1 K2 K3 1 (l1 ^ 2) (l2 ^ 2) (l3 ^ 2) one_ne_zero fun j => by
      rcases cov j with ⟨_, d, a, b, c⟩ | ⟨_, d, a, b, c⟩ | ⟨_, d, a, b, c⟩ <;>
        rw [a, b, c, d] <;> ring
  have Kl3 : kerM G H (fun j => wc G 2 j ^ 3) :=
    ker_lin_B83b K1 K2 K3 1 (l1 ^ 3) (l2 ^ 3) (l3 ^ 3) one_ne_zero fun j => by
      rcases cov j with ⟨_, d, a, b, c⟩ | ⟨_, d, a, b, c⟩ | ⟨_, d, a, b, c⟩ <;>
        rw [a, b, c, d] <;> ring
  have Kf3 : kerM G H (fun j => ind P3 j * wc G 3 j) :=
    ker_lin_B83b K22 Kl2 Kf (2 * (w - u)) 1 (-1) (-2 * u)
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr huw.symm)) fun j => by
      rw [x22]
      rcases cov j with ⟨e, _, _, _, c⟩ | ⟨e, _, _, _, c⟩ | ⟨e, _, _, _, c⟩ <;>
        rw [c, e] <;> ring
  have KT : kerM G H (fun j => (G.degree j : ℤ) ^ 2 * wc G 4 j +
      2 * (G.degree j : ℤ) * wc G 2 j * wc G 3 j) :=
    ker_lin_B83b K33 Kl3 Kl3 3 1 (-1) 0 three_ne_zero fun j => by rw [x33]; ring
  have KG : kerM G H (fun j => (2 * (G.degree j : ℤ) - (u + w)) * wc G 2 j * wc G 3 j) :=
    ker_lin_B83b KT K23 Kh 2 2 (-(u + w)) (2 * (u * w)) two_ne_zero fun j => by
      rw [x23]
      rcases hd j with e | e <;> rw [e] <;> ring
  have Klf : kerM G H (fun j => wc G 2 j * wc G 3 j) :=
    ker_lin_B83b KG Kf3 Kf3 (u - w) 1 (2 * (u - w) * l3) 0 (sub_ne_zero.mpr huw) fun j => by
      rcases cov j with ⟨e, d, _, _, c⟩ | ⟨e, d, _, _, c⟩ | ⟨e, d, _, _, c⟩ <;>
        rw [c, d, e] <;> ring
  have Kf1 : kerM G H (fun j => ind P1 j * wc G 3 j) :=
    ker_lin_B83b Klf Kf Kf3 (l1 - l2) 1 (-l2) (-(l3 - l2)) (sub_ne_zero.mpr hl) fun j => by
      rcases cov j with ⟨_, d, a, _, c⟩ | ⟨_, d, a, _, c⟩ | ⟨_, d, a, _, c⟩ <;>
        rw [a, c, d] <;> ring
  have Kf2 : kerM G H (fun j => ind P2 j * wc G 3 j) :=
    ker_lin_B83b Klf Kf Kf3 (l2 - l1) 1 (-l1) (-(l3 - l1)) (sub_ne_zero.mpr hl.symm) fun j => by
      rcases cov j with ⟨_, d, _, b, c⟩ | ⟨_, d, _, b, c⟩ | ⟨_, d, _, b, c⟩ <;>
        rw [b, c, d] <;> ring
  have joint : ∀ P : Fin n → Prop, kerM G H (ind P) → kerM G H (fun j => ind P j * wc G 3 j) →
      (∀ i i', P i → P i' → (G.degree i : ℤ) = G.degree i' ∧ wc G 2 i = wc G 2 i') →
      ∀ c, kerM G H (ind fun i => P i ∧ wc G 3 i = c) := by
    intro P h0 h1 hcl c
    refine interp_B83b P (wc G 3) 2 ?_ (fun k hk => ?_) c
    · by_cases hex : ∃ i, P i
      · obtain ⟨i0, hi0⟩ := hex
        refine levels_B83b P _ (nbP_B83b G P1) 1 (l1 - l2)
          (wc G 3 i0 - (l1 - l2) * nbP_B83b G P1 i0) (fun i hi => ?_) fun i i' hi hi' => ?_
        · obtain ⟨a1, a2⟩ := hcl i i0 hi hi0
          linear_combination E3 i - E3 i0 + (l3 - l2) * N3 i i0 a1 a2 +
            l2 * (a1 - E1 i + E1 i0)
        · obtain ⟨a1, a2⟩ := hcl i i' hi hi'
          have := spread_B83b hP hρ P1 K1 i i' (by exact_mod_cast a1)
            (by rw [hP1]; simp only [a1, a2])
          push_cast
          omega
      · have : Finset.univ.filter P = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ hi => hex ⟨i, hi⟩
        rw [this]; simp
    · intro i
      interval_cases k
      · simpa [ind] using h0 i
      · simpa [ind] using h1 i
  have J1 := joint P1 K1 Kf1 (by rw [hP1]; exact fun i i' h h' => ⟨by rw [h.1, h'.1], by rw [h.2, h'.2]⟩)
  have J2 := joint P2 K2 Kf2 (by rw [hP2]; exact fun i i' h h' => ⟨by rw [h.1, h'.1], by rw [h.2, h'.2]⟩)
  have J3 := joint P3 K3 Kf3 (by
    rw [hP3]
    intro i i' h h'
    have h : (G.degree i : ℤ) = w := h
    have h' : (G.degree i' : ℤ) = w := h'
    exact ⟨by rw [h, h'], by rw [hl3 i h, hl3 i' h']⟩)
  have htcl : ∀ i0 i, i ∈ tcl G 2 i0 ↔
      (G.degree i : ℤ) = G.degree i0 ∧ wc G 2 i = wc G 2 i0 := by
    intro i0 i
    simp only [tcl, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      rw [zero_add, wc_one, wc_one] at h0
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ j hj
      interval_cases j
      · rw [zero_add, wc_one, wc_one]; exact h0
      · exact h1
  have hker : ∀ i0, ∀ c : ℤ, kerM G H (ind fun i => i ∈ tcl G 2 i0 ∧ wc G (2 + 1) i = c) := by
    intro i0 c
    simp only [htcl]
    rcases hd i0 with h | h
    · rcases hlv' i0 h with h' | h'
      · have := J1 c
        rw [hP1] at this
        rw [h, h']; exact this
      · have := J2 c
        rw [hP2] at this
        rw [h, h']; exact this
    · have := J3 c
      rw [hP3] at this
      convert this using 4 with i
      rw [h, hl3 i0 h]
      exact ⟨fun h => h.1, fun h => ⟨h, hl3 i h⟩⟩
  set μ := (lam - (G.degree i1 : Hyperreal)) * Hyperreal.omega with hμ
  have hμs : St_B83b μ (ArchimedeanClass.stdPart μ) := ⟨hfin, rfl⟩
  have hlam : lam = (u : Hyperreal) + Hyperreal.epsilon * μ := by
    have h1 : (G.degree i1 : Hyperreal) = (u : Hyperreal) := by rw [← hu]; push_cast; rfl
    rw [hμ, h1, ← Hyperreal.inv_epsilon]
    field_simp
    ring
  rw [hl1] at hlo
  rw [hl2] at hhi
  have hf : ∀ i i', (G.degree i : ℤ) = G.degree i' → wc G 2 i = wc G 2 i' →
      wc G 3 i = wc G 3 i' := by
    intro i i' h1 h2
    have hLt : Ltr G 2 i' = ((G.degree i' : ℤ) : Hyperreal) +
        Hyperreal.epsilon * (wc G 2 i' : Hyperreal) := by
      simp [Ltr, Finset.sum_range_succ, wc_one]; ring
    have hdiff : St_B83b ((wc G 2 i' : Hyperreal) - μ)
        ((wc G 2 i' : ℝ) - ArchimedeanClass.stdPart μ) := by
      have := St_add_B83b (St_int_B83b (wc G 2 i')) (St_mul_B83b (St_int_B83b (-1)) hμs)
      convert this using 1 <;> push_cast <;> ring
    have key : c * Ltr G 2 i' + -(c * lam) ≠ 0 ∧
        St_B83b ((c * Ltr G 2 i' + -(c * lam))⁻¹ * (c * Hyperreal.epsilon ^ 2)) 0 := by
      rcases hd i' with h | h
      · have hne : (wc G 2 i' : ℝ) - ArchimedeanClass.stdPart μ ≠ 0 := by
          rcases hlv' i' h with h' | h' <;> rw [h']
          · exact (sub_neg.mpr hlo).ne
          · exact (sub_pos.mpr hhi).ne'
        have h4 := (St_ne_B83b hdiff hne).2
        have h3 : c * Ltr G 2 i' + -(c * lam) =
            c * Hyperreal.epsilon * ((wc G 2 i' : Hyperreal) - μ) := by
          rw [hLt, hlam, h]; ring
        rw [h3]
        refine ⟨mul_ne_zero (mul_ne_zero hc hep) h4, ?_⟩
        have h6 := St_mul_B83b (St_inv_B83b hdiff hne) St_eps_B83b
        rw [mul_zero] at h6
        convert h6 using 1
        field_simp
      · have hne : (w : ℝ) - u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast huw.symm)
        have hs : St_B83b ((w : Hyperreal) - u + Hyperreal.epsilon *
            ((wc G 2 i' : Hyperreal) - μ)) ((w : ℝ) - u) := by
          have := St_add_B83b (St_int_B83b (w - u)) (St_mul_B83b St_eps_B83b hdiff)
          convert this using 1 <;> push_cast <;> ring
        have h4 := (St_ne_B83b hs hne).2
        have h3 : c * Ltr G 2 i' + -(c * lam) =
            c * ((w : Hyperreal) - u + Hyperreal.epsilon * ((wc G 2 i' : Hyperreal) - μ)) := by
          rw [hLt, hlam, h]; ring
        rw [h3]
        refine ⟨mul_ne_zero hc h4, ?_⟩
        have h6 := St_mul_B83b (St_inv_B83b hs hne) (St_pow_B83b St_eps_B83b 2)
        rw [zero_pow two_ne_zero, mul_zero] at h6
        convert h6 using 1
        field_simp
    exact no_split_B83c hP hρ hL hN hLam 2 (by omega) i' (hker i') key.1 key.2 i i'
      ((htcl i' i).mpr ⟨h1, h2⟩) ((htcl i' i').mpr ⟨rfl, rfl⟩)
  obtain ⟨f, hfdef⟩ : ∃ f : Fin n → ℤ, f = fun j => ind P2 j + 2 * ind P3 j := ⟨_, rfl⟩
  have fcov : ∀ j, f j = 0 ∨ f j = 1 ∨ f j = 2 := fun j => by
    rw [hfdef]
    rcases cov j with ⟨_, _, _, b, c⟩ | ⟨_, _, _, b, c⟩ | ⟨_, _, _, b, c⟩ <;> simp [b, c]
  have fcl : ∀ i i', f i = f i' → (G.degree i : ℤ) = G.degree i' ∧ wc G 2 i = wc G 2 i' := by
    intro i i' h
    rw [hfdef] at h
    rcases cov i with ⟨e, d, _, b, c⟩ | ⟨e, d, _, b, c⟩ | ⟨e, d, _, b, c⟩ <;>
    rcases cov i' with ⟨e', d', _, b', c'⟩ | ⟨e', d', _, b', c'⟩ | ⟨e', d', _, b', c'⟩ <;>
    simp only [b, c, b', c'] at h <;>
    first
      | (exfalso; omega)
      | exact ⟨by rw [e, e'], by rw [d, d']⟩
  have find : ∀ j, ind (fun j => f j = 0) j = ind P1 j ∧ ind (fun j => f j = 1) j = ind P2 j ∧
      ind (fun j => f j = 2) j = ind P3 j := by
    intro j
    rw [hfdef]
    rcases cov j with ⟨_, _, a, b, c⟩ | ⟨_, _, a, b, c⟩ | ⟨_, _, a, b, c⟩ <;>
      rw [a, b, c] <;> simp [ind] <;>
      simp [ind] at b c <;> simp [b, c]
  refine no_equi_B83c hP f {0, 1, 2} (fun i => by simpa using fcov i)
    (Finset.card_le_three.trans_lt (by have := hP.1; omega)) fun i i' h b hb => ?_
  obtain ⟨a1, a2⟩ := fcl i i' h
  have a3 := hf i i' a1 a2
  have n3 := N3 i i' a1 a2
  have n1 : nbP_B83b G P1 i = nbP_B83b G P1 i' := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr hl) ?_
    linear_combination a3 - E3 i + E3 i' - l2 * (a1 - E1 i + E1 i') + (l2 - l3) * n3
  have n2 : nbP_B83b G P2 i = nbP_B83b G P2 i' := by
    linear_combination a1 - E1 i + E1 i' - n1 - n3
  rcases (by simpa using hb : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
  · simpa only [nbP_B83b, fun j => (find j).1] using n1
  · simpa only [nbP_B83b, fun j => (find j).2.1] using n2
  · simpa only [nbP_B83b, fun j => (find j).2.2] using n3
end P165
open P165
end P163
open P163 P163.P165
namespace P166
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
theorem R0_degree (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam) :
    ∃ i, ArchimedeanClass.stdPart (Rr ρ) = (G.degree i : ℝ) := by
  by_contra hne
  have hN : ∀ i, ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ) := fun i h => hne ⟨i, h⟩
  have hD := (narrow15 hP hρ).2.2.2.2.1
  rcases Nat.lt_or_ge (dS G H).card 3 with h3 | h3
  · have hD2 : (dS G H).card = 2 := by omega
    exact R0_two_next hP hρ hL hD2 hN (first_split_shape hP hρ hL hD2 hN)
  · obtain ⟨i, hi⟩ := R0_three hP hρ hL h3
    exact hN i hi
end P166
open P166
namespace P168
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma lvlDen_ne_B90 (A : Finset ℝ) (m : ℝ → ℕ) (a : ℝ) : (lvlDen A m a).eval a ≠ 0 := by
  rw [lvlDen, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
lemma lvlDen_split_B90 (A : Finset ℝ) (m : ℝ → ℕ) (a u : ℝ) (hu : u ∈ A) (hau : a ≠ u) :
    lvlDen A m a = lvlDen (A.erase u) m a * (X - C u) ^ m u := by
  rw [lvlDen, lvlDen, Finset.erase_right_comm,
    Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hau.symm, hu⟩)]
theorem sec9_open (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (i0 : Fin n)
    (h0 : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i0 : ℝ)) :
    (Finset.univ.filter fun i => G.degree i = G.degree i0).card ≤ Jn G H ρ ∧
      ((dS G H).card = 2 ∨ ((dS G H).card = 3 ∧ (∃ i, G.degree i < G.degree i0) ∧
        ∃ i, G.degree i0 < G.degree i)) := by
  obtain ⟨hu, _, hn, _, hD, _⟩ := narrow15 hP hρ
  have hq5 := q_ge_five hP hρ
  have hcard := lvls_B83a hu i0
  set A := lvls G 0 i0 with hA
  set m := lmul G 0 i0 with hm
  set u : ℝ := (G.degree i0 : ℝ) with hudef
  set J := Jn G H ρ with hJdef
  have huA : u ∈ A := (mem_lvls_B83a G i0 _).mpr ⟨i0, rfl⟩
  have hJ : J + 1 = qIdx G H ρ := (res_zero_B83a hP hρ hL h9 i0 u huA).1
  have hres : ∀ a ∈ A, resid ((X - C u) ^ J) (lvlDen A m a) a (m a) = 0 := fun a ha => by
    have h := (res_zero_B83a hP hρ hL h9 i0 a ha).2
    rwa [h0] at h
  have hpos : ∀ a ∈ A, 1 ≤ m a := lmul_pos_B83a G i0
  have hsum : ∑ a ∈ A, m a = n := sum_lmul_B83a G i0
  have hmu : (Finset.univ.filter fun i => G.degree i = G.degree i0).card = m u := by
    rw [hm, lmul, tcl_B83a]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wc_B83a, hudef]
    exact Nat.cast_inj.symm
  have hev : ∀ a : ℝ, a ≠ u → ∀ k, ((X - C u) ^ k : Polynomial ℝ).eval a ≠ 0 := fun a ha k => by
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr ha)
  have hb : m u ≤ J := by
    by_contra hlt
    push Not at hlt
    set m' : ℝ → ℕ := Function.update m u (m u - J) with hm'
    have hm'u : m' u = m u - J := Function.update_self _ _ _
    have hm'a : ∀ a, a ≠ u → m' a = m a := fun a ha => Function.update_of_ne ha _ _
    have hden : ∀ a, lvlDen (A.erase u) m' a = lvlDen (A.erase u) m a := fun a =>
      Finset.prod_congr rfl fun b hb => by
        rw [hm'a b (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))]
    obtain ⟨a, ha, hne⟩ := resid_const A (by omega) m' (fun a ha => by
      by_cases h : a = u
      · rw [h, hm'u]; omega
      · rw [hm'a a h]; exact hpos a ha) 1 one_ne_zero
    refine hne ?_
    have hr := hres a ha
    rw [C_1]
    by_cases h : a = u
    · rw [h] at hr ⊢
      have h1 : lvlDen A m' u = lvlDen A m u := Finset.prod_congr rfl fun b hb => by
        rw [hm'a b (Finset.ne_of_mem_erase hb)]
      rw [← mul_one ((X - C u) ^ J), resid_shift _ _ _ _ _ (by omega), ite_eq_left hlt] at hr
      rw [h1, hm'u]
      exact hr
    · have h1 : lvlDen A m a = (lvlDen A m' a) * (X - C u) ^ J := by
        rw [lvlDen_split_B90 A m a u huA h, lvlDen_split_B90 A m' a u huA h, hden, hm'u, mul_assoc,
          ← pow_add]
        congr 2
        omega
      have h2 := resid_cancel 1 (lvlDen A m' a) ((X - C u) ^ J) a (m a) (lvlDen_ne_B90 A m' a)
        (hev a h J)
      rw [one_mul] at h2
      rw [h1, h2] at hr
      rw [hm'a a h]
      exact hr
  rw [hmu]
  refine ⟨hb, ?_⟩
  by_cases h3 : (dS G H).card = 2
  · exact Or.inl h3
  right
  have hcA : (A.erase u).card + 1 = A.card := Finset.card_erase_add_one huA
  have hsA := Finset.add_sum_erase A m huA
  obtain ⟨_, h2, x, hx, y, hy, hxu, huy⟩ := resid_lemma81 (A.erase u) (by omega) m
    (fun a ha => hpos a (Finset.mem_of_mem_erase ha)) (J - m u) (by omega) u
    (Finset.notMem_erase u A) (fun a ha => by
      have h := Finset.ne_of_mem_erase ha
      have hr := hres a (Finset.mem_of_mem_erase ha)
      rw [lvlDen_split_B90 A m a u huA h, show J = (J - m u) + m u by omega, pow_add,
        resid_cancel _ _ _ _ _ (lvlDen_ne_B90 _ m a) (hev a h (m u))] at hr
      exact hr)
  obtain ⟨i, hi⟩ := (mem_lvls_B83a G i0 x).mp (Finset.mem_of_mem_erase hx)
  obtain ⟨j, hj⟩ := (mem_lvls_B83a G i0 y).mp (Finset.mem_of_mem_erase hy)
  refine ⟨by omega, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · rw [← hi, hudef] at hxu; exact_mod_cast hxu
  · rw [← hj, hudef] at huy; exact_mod_cast huy
end P168
open P168
namespace P170
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma fin_C_B9t {c : Hyperreal} (hc : 0 ≤ ArchimedeanClass.mk c) (d : ℕ) :
    0 ≤ ArchimedeanClass.mk ((C c).coeff d) := by
  rw [coeff_C]; split_ifs <;> simp [hc]
lemma fin_X_B9t (d : ℕ) : 0 ≤ ArchimedeanClass.mk ((X : Polynomial Hyperreal).coeff d) := by
  rw [coeff_X]; split_ifs <;> simp
lemma stP_lin_pow_B9t (x y : Hyperreal) (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) (J : ℕ) :
    (∀ d, 0 ≤ ArchimedeanClass.mk (((C x + C y * X) ^ J).coeff d)) ∧
      stP ((C x + C y * X) ^ J) =
        (C (ArchimedeanClass.stdPart x) + C (ArchimedeanClass.stdPart y) * X) ^ J := by
  obtain ⟨m1, m2⟩ := stP_mul (C y) X (fin_C_B9t hy) fin_X_B9t
  have a1 : ∀ d, 0 ≤ ArchimedeanClass.mk ((C x + C y * X).coeff d) := fun d => by
    rw [coeff_add]
    exact (le_min (fin_C_B9t hx d) (m1 d)).trans (ArchimedeanClass.min_le_mk_add _ _)
  have a2 : stP (C x + C y * X) =
      C (ArchimedeanClass.stdPart x) + C (ArchimedeanClass.stdPart y) * X := by
    rw [stP_add _ _ (fin_C_B9t hx) m1, m2, (stP_C_X x).1, (stP_C_X y).1, (stP_C_X 0).2]
  induction J with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1]
    exact ⟨fin_C_B9t (by simp), by rw [(stP_C_X 1).1, ArchimedeanClass.stdPart_one, C_1]⟩
  | succ J ih =>
    obtain ⟨p1, p2⟩ := stP_mul _ _ ih.1 a1
    rw [pow_succ, pow_succ]
    exact ⟨p1, by rw [p2, ih.2, a2]⟩
lemma Ltr_st_B9t (G : SimpleGraph (Fin n)) (k : ℕ) (hk : 1 ≤ k) (i0 : Fin n) :
    0 < ArchimedeanClass.mk (Ltr G k i0 - (G.degree i0 : Hyperreal)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hs : ∀ m, 0 ≤ ArchimedeanClass.mk
      (∑ j ∈ Finset.range m, (wc G (j + 1 + 1) i0 : Hyperreal) * Hyperreal.epsilon ^ j) := by
    intro m
    refine Finset.sum_induction _ (fun z => 0 ≤ ArchimedeanClass.mk z)
      (fun a b ha hb => (le_min ha hb).trans (ArchimedeanClass.min_le_mk_add _ _)) (by simp) ?_
    intro j _
    rw [ArchimedeanClass.mk_mul, ArchimedeanClass.mk_pow]
    exact add_nonneg (ArchimedeanClass.mk_intCast_nonneg _)
      (nsmul_nonneg Hyperreal.archimedeanClassMk_epsilon_pos.le _)
  have e : Ltr G (m + 1) i0 - (G.degree i0 : Hyperreal) = Hyperreal.epsilon *
      ∑ j ∈ Finset.range m, (wc G (j + 1 + 1) i0 : Hyperreal) * Hyperreal.epsilon ^ j := by
    rw [Ltr, Finset.sum_range_succ', zero_add, wc_one, Finset.mul_sum]
    push_cast
    rw [pow_zero, mul_one, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, ArchimedeanClass.mk_mul]
  exact add_pos_of_pos_of_nonneg Hyperreal.archimedeanClassMk_epsilon_pos (hs m)
lemma lam_const_B9t (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) : ∃ c : Hyperreal, c ≠ 0 ∧ Lam = C c := by
  have h1 := (narrow15 hP hρ).2.2.1
  have h2 := hL.2.1
  have h3 := q_ge_five hP hρ
  have h4 : Lam.natDegree = 0 := by
    unfold Jn at h2
    omega
  refine ⟨Lam.coeff 0, fun h => hL.1 ?_, eq_C_of_natDegree_eq_zero h4⟩
  rw [eq_C_of_natDegree_eq_zero h4, h, C_0]
theorem no_split9 (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (k : ℕ) (hk : 1 ≤ k) (i0 : Fin n)
    (hlv : (lvls G k i0).card = 2 ∨ (lvls G k i0).card = 3)
    (hker : ∀ c : ℤ, kerM G H (ind fun i => i ∈ tcl G k i0 ∧ wc G (k + 1) i = c)) : False := by
  obtain ⟨c, hc, rfl⟩ := lam_const_B9t hP hρ hL h9
  have hm : ∀ a ∈ lvls G k i0, 1 ≤ lmul G k i0 a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have he : Hyperreal.epsilon ^ k ≠ 0 := pow_ne_zero _ Hyperreal.epsilon_ne_zero
  have hek : 0 < ArchimedeanClass.mk (Hyperreal.epsilon ^ k) := by
    rw [ArchimedeanClass.mk_pow]
    exact nsmul_pos Hyperreal.archimedeanClassMk_epsilon_pos (by omega)
  set L := Ltr G k i0 with hLd
  set e := Hyperreal.epsilon ^ k with hed
  have key : ∀ κ x y : Hyperreal, 0 ≤ ArchimedeanClass.mk x → 0 ≤ ArchimedeanClass.mk y →
      C κ * numP G H ρ (C c) k i0 = (C x + C y * X) ^ Jn G H ρ →
      ∀ a ∈ lvls G k i0, resid
        ((C (ArchimedeanClass.stdPart x) + C (ArchimedeanClass.stdPart y) * X) ^ Jn G H ρ)
        (lvlDen (lvls G k i0) (lmul G k i0) a) a (lmul G k i0 a) = 0 := by
    intro κ x y hx hy hE a ha
    obtain ⟨p1, p2⟩ := stP_lin_pow_B9t x y hx hy (Jn G H ρ)
    have := split_test hP hρ hL k i0 hker κ (by rw [hE]; exact p1) a ha
    rwa [hE, p2] at this
  have hsc : ∀ s : Hyperreal, s ≠ 0 → C ((s ^ Jn G H ρ * c)⁻¹) * numP G H ρ (C c) k i0 =
      (C ((L - Rr ρ) / s) + C (e / s) * X) ^ Jn G H ρ := by
    intro s hs
    have e1 : C (L - Rr ρ) + C e * X = C s * (C ((L - Rr ρ) / s) + C (e / s) * X) := by
      rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
    rw [numP, C_comp, ← hLd, ← hed, e1, mul_pow, ← C_pow]
    rw [show ∀ P : Polynomial Hyperreal, C ((s ^ Jn G H ρ * c)⁻¹) *
      (C (s ^ Jn G H ρ) * P * C c) = C ((s ^ Jn G H ρ * c)⁻¹ * (s ^ Jn G H ρ * c)) * P from
      fun P => by rw [C_mul, C_mul]; ring,
      inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hs) hc), C_1, one_mul]
  by_cases hθ : 0 ≤ ArchimedeanClass.mk ((L - Rr ρ) / e)
  ·
    have hLR : 0 < ArchimedeanClass.mk (L - Rr ρ) := by
      rw [← mul_div_cancel₀ (L - Rr ρ) he, ArchimedeanClass.mk_mul]
      exact add_pos_of_pos_of_nonneg hek hθ
    have hR : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i0 : ℝ) := by
      have e1 : Rr ρ = ((L - (G.degree i0 : Hyperreal)) - (L - Rr ρ)) + (G.degree i0 : Hyperreal) :=
        by ring
      rw [e1, ArchimedeanClass.stdPart_add_eq_right, ArchimedeanClass.stdPart_natCast]
      rw [sub_eq_add_neg]
      refine lt_of_lt_of_le (lt_min (Ltr_st_B9t G k hk i0) ?_) (ArchimedeanClass.min_le_mk_add _ _)
      rwa [ArchimedeanClass.mk_neg]
    have hcard := (sec9_open hP hρ hL h9 i0 hR).1
    have hsum : ∑ a ∈ lvls G k i0, lmul G k i0 a ≤ Jn G H ρ := by
      refine le_trans (le_of_eq ?_) ((Finset.card_le_card (s := tcl G k i0) ?_).trans hcard)
      · exact (Finset.card_eq_sum_card_image (fun i => (wc G (k + 1) i : ℝ)) (tcl G k i0)).symm
      · intro i hi
        have := (Finset.mem_filter.mp hi).2 0 (by omega)
        rw [zero_add, wc_one, wc_one] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast this⟩
    have hee : e / e = 1 := div_self he
    have h1 := key _ _ _ hθ (by rw [hee]; simp) (hsc e he)
    rw [hee, ArchimedeanClass.stdPart_one, C_1, one_mul] at h1
    obtain ⟨a, ha, hne⟩ := resid_lemma82 (lvls G k i0) (by omega) (by omega) (lmul G k i0) hm
      (-ArchimedeanClass.stdPart ((L - Rr ρ) / e)) (Jn G H ρ) hsum
    refine hne ?_
    rw [C_neg, sub_neg_eq_add, add_comm]
    exact h1 a ha
  ·
    have hs : L - Rr ρ ≠ 0 := fun h => hθ (by rw [h]; simp)
    have hee : (L - Rr ρ) / (L - Rr ρ) = 1 := div_self hs
    have hi : 0 < ArchimedeanClass.mk (e / (L - Rr ρ)) := by
      by_contra hcon
      have h1 := add_le_of_nonpos_right (a := ArchimedeanClass.mk ((L - Rr ρ) / e)) (not_lt.mp hcon)
      rw [← ArchimedeanClass.mk_mul, div_mul_div_cancel₀ he, hee, ArchimedeanClass.mk_one] at h1
      exact hθ h1
    have h1 := key _ _ _ (by rw [hee]; simp) hi.le (hsc _ hs)
    rw [hee, ArchimedeanClass.stdPart_one, ArchimedeanClass.stdPart_eq_zero.mpr hi.ne', C_0,
      zero_mul, add_zero, ← C_pow, one_pow] at h1
    obtain ⟨a, ha, hne⟩ := resid_const (lvls G k i0) (by omega) (lmul G k i0) hm 1 one_ne_zero
    exact hne (h1 a ha)
end P170
open P170
namespace P172
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
def Cl_B91 (z : Hyperreal) (r : ℝ) : Prop :=
  0 ≤ ArchimedeanClass.mk z ∧ ArchimedeanClass.stdPart z = r
lemma cl_add_B91 {z w : Hyperreal} {r s : ℝ} (hz : Cl_B91 z r) (hw : Cl_B91 w s) :
    Cl_B91 (z + w) (r + s) :=
  ⟨(le_min hz.1 hw.1).trans (ArchimedeanClass.min_le_mk_add _ _),
    by rw [ArchimedeanClass.stdPart_add hz.1 hw.1, hz.2, hw.2]⟩
lemma cl_sub_B91 {z w : Hyperreal} {r s : ℝ} (hz : Cl_B91 z r) (hw : Cl_B91 w s) :
    Cl_B91 (z - w) (r - s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact cl_add_B91 hz ⟨by rw [ArchimedeanClass.mk_neg]; exact hw.1,
    by rw [ArchimedeanClass.stdPart_neg, hw.2]⟩
lemma cl_mul_B91 {z w : Hyperreal} {r s : ℝ} (hz : Cl_B91 z r) (hw : Cl_B91 w s) :
    Cl_B91 (z * w) (r * s) :=
  ⟨by rw [ArchimedeanClass.mk_mul]; exact add_nonneg hz.1 hw.1,
    by rw [ArchimedeanClass.stdPart_mul hz.1 hw.1, hz.2, hw.2]⟩
lemma cl_ne_B91 {z : Hyperreal} {r : ℝ} (hz : Cl_B91 z r) (hr : r ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hr (by rw [← hz.2, ArchimedeanClass.stdPart_zero])
lemma cl_div_B91 {z w : Hyperreal} {r s : ℝ} (hz : Cl_B91 z r) (hw : Cl_B91 w s)
    (hs : s ≠ 0) : Cl_B91 (z / w) (r / s) := by
  have hm : ArchimedeanClass.mk w = 0 := by
    by_contra hne
    exact hs (by rw [← hw.2, ArchimedeanClass.stdPart_eq_zero.mpr hne])
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact cl_mul_B91 hz ⟨by rw [ArchimedeanClass.mk_inv, hm, neg_zero],
    by rw [ArchimedeanClass.stdPart_inv, hw.2]⟩
lemma cl_nat_B91 (m : ℕ) : Cl_B91 (m : Hyperreal) (m : ℝ) :=
  ⟨ArchimedeanClass.mk_natCast_nonneg _, ArchimedeanClass.stdPart_natCast _⟩
lemma cl_int_B91 (m : ℤ) : Cl_B91 (m : Hyperreal) (m : ℝ) :=
  ⟨ArchimedeanClass.mk_intCast_nonneg _, ArchimedeanClass.stdPart_intCast _⟩
lemma cl_eps_B91 : Cl_B91 Hyperreal.epsilon 0 :=
  ⟨Hyperreal.archimedeanClassMk_epsilon_pos.le, Hyperreal.stdPart_epsilon⟩
lemma cl_eps_mul_B91 {z : Hyperreal} (hz : 0 ≤ ArchimedeanClass.mk z) :
    Cl_B91 (Hyperreal.epsilon * z) 0 := by
  have := cl_mul_B91 cl_eps_B91 (⟨hz, rfl⟩ : Cl_B91 z _)
  rwa [zero_mul] at this
lemma cl_X_B91 (G : SimpleGraph (Fin n)) (i : Fin n) : Cl_B91 (Xv G i) (G.degree i : ℝ) := by
  refine ⟨?_, stdPart_Xv G i⟩
  simpa using asym_X G i 0
lemma vander_B91 {F : Type*} [Field F] {ι : Type} (T : Finset ι) (u c : ι → F)
    (hu : Function.Injective u) (h : ∀ a < T.card, ∑ j ∈ T, c j * u j ^ a = 0) :
    ∀ j ∈ T, c j = 0 := by
  intro i hi
  set P : Polynomial F := ∏ k ∈ T.erase i, (X - C (u k)) with hP
  have hd : P.natDegree < T.card := by
    rw [hP, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_lt_of_mem hi
  have h1 : ∑ j ∈ T, c j * P.eval (u j) = 0 := by
    simp only [eval_eq_sum_range' hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have h2 := h a (Finset.mem_range.mp ha)
    calc ∑ j ∈ T, c j * (P.coeff a * u j ^ a) = P.coeff a * ∑ j ∈ T, c j * u j ^ a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  rw [Finset.sum_eq_single i] at h1
  · refine (mul_eq_zero.mp h1).resolve_right ?_
    rw [hP, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hk (hu h).symm
  · intro j hj hji
    rw [hP, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩), mul_zero]
    simp
  · exact fun h => absurd hi h
lemma lev_B91 (P : Fin n → Prop) (f : Fin n → ℤ) (S : Finset ℤ) (hS : ∀ i, P i → f i ∈ S)
    (hm : ∀ a < S.card, kerM G H (fun i => if P i then f i ^ a else 0)) (c : ℤ) :
    kerM G H (ind fun i => P i ∧ f i = c) := by
  intro i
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
    have h1 : ∑ j, dM G H i j * (if P j then g.eval (f j) else 0) = 0 := by
      have h2 : ∀ j, dM G H i j * (if P j then g.eval (f j) else 0) =
          ∑ a ∈ Finset.range S.card, g.coeff a * (dM G H i j * (if P j then f j ^ a else 0)) := by
        intro j
        split_ifs
        · rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        · simp
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [← Finset.mul_sum, hm a (Finset.mem_range.mp ha) i, mul_zero]
    have h3 : ∀ j, dM G H i j * (if P j then g.eval (f j) else 0) =
        g.eval c * (dM G H i j * ind (fun i => P i ∧ f i = c) j) := by
      intro j
      simp only [ind]
      by_cases hP : P j
      · by_cases hf : f j = c
        · simp [hP, hf]; ring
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
    simp [ind, this]
lemma cell_B91 (hP : Pair G H) (k : ℕ) (i0 : Fin n) (κ : Hyperreal)
    (hκ : ∀ d, 0 ≤ ArchimedeanClass.mk ((C κ * numP G H ρ Lam k i0).coeff d))
    (a : ℝ) (ha : a ∈ lvls G k i0) :
    Cl_B91 (κ * (∏ j ∈ Finset.univ \ tcl G k i0, (Ltr G k i0 - Xv G j)) *
        (Hyperreal.epsilon ^ k) ^ ((tcl G k i0).card - 1) *
        ∑ i ∈ (tcl G k i0).filter (fun i => (wc G (k + 1) i : ℝ) = a),
          (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i) /
            ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j))
      (resid (stP (C κ * numP G H ρ Lam k i0)) (lvlDen (lvls G k i0) (lmul G k i0) a) a
        (lmul G k i0 a)) := by
  set T := tcl G k i0 with hT
  set L := Ltr G k i0 with hLdef
  set e := Hyperreal.epsilon ^ k with he
  have he0 : e ≠ 0 := b8_eps k
  have hmem : ∀ i ∈ T, Xv G i = L + e * b8Y G k i := fun i hi => by
    have h1 := b8_X G k i
    rwa [b8_S_congr (Finset.mem_filter.mp hi).2] at h1
  set Z : T → Hyperreal := fun i => b8Y G k i with hZdef
  have hst : ∀ i : T, ArchimedeanClass.stdPart (Z i) = (wc G (k + 1) i : ℝ) :=
    fun i => (b8_Y G k i).2
  have hZ : Function.Injective Z := fun i j h => by
    refine Subtype.ext (b8_inj hP ?_)
    have h' : b8Y G k i = b8Y G k j := h
    rw [hmem i i.2, hmem j j.2, h']
  set δ : Fin n → Hyperreal := fun j => e / (L - Xv G j) with hδ
  set Q : Polynomial Hyperreal := ∏ j ∈ Finset.univ \ T, (C 1 + C (δ j) * X) with hQ
  obtain ⟨hQ1, hQ2⟩ := b8_Q (Finset.univ \ T) δ fun j hj =>
    (b8_out k i0 j (Finset.mem_sdiff.mp hj).2).2
  have hlv : Finset.univ.image (fun i => ArchimedeanClass.stdPart (Z i)) = lvls G k i0 := by
    simp only [hst]
    ext x
    simp only [lvls, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  have hmu : ∀ b : ℝ, (Finset.univ.filter
      (fun i => ArchimedeanClass.stdPart (Z i) = b)).card = lmul G k i0 b := fun b => by
    simp only [hst, lmul]
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact b8_sum_sub T (fun i => (wc G (k + 1) i : ℝ) = b) fun _ => 1
  have hcrl := (cluster_residue Z hZ (fun i => (b8_Y G k i).1) (C κ * numP G H ρ Lam k i0) Q hκ
    hQ1 a (by rw [hQ2]; simp) (by rw [hlv]; exact ha))
  rw [hQ2, one_mul, hlv, hmu, funext hmu] at hcrl
  set F : Fin n → Hyperreal := fun i => (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i) /
    ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j) with hF
  set K := κ * (∏ j ∈ Finset.univ \ T, (L - Xv G j)) * e ^ (T.card - 1) with hK
  have hterm : ∀ i : T, (C κ * numP G H ρ Lam k i0).eval (Z i) /
      (Q.eval (Z i) * ∏ j ∈ Finset.univ.erase i, (Z i - Z j)) = K * F i := fun i => by
    have hnum : (numP G H ρ Lam k i0).eval (Z i) =
        (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i) := by
      have hX : L + e * Z i = Xv G i := (hmem i i.2).symm
      simp only [numP, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_comp, ← hLdef, ← he]
      rw [hX, ← hX]; ring_nf
    have hout : ∏ j ∈ Finset.univ \ T, (Xv G i - Xv G j) =
        (∏ j ∈ Finset.univ \ T, (L - Xv G j)) * Q.eval (Z i) := by
      rw [hQ, eval_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne := (b8_out k i0 j (Finset.mem_sdiff.mp hj).2).1
      simp only [eval_add, eval_mul, eval_C, eval_X, hδ]
      rw [hmem i i.2, mul_add, ← mul_assoc, mul_div_cancel₀ _ hne]
      change _ = _ + e * b8Y G k i
      ring
    have hin : ∏ j ∈ T.erase (i : Fin n), (Xv G i - Xv G j) =
        e ^ (T.card - 1) * ∏ j ∈ Finset.univ.erase i, (Z i - Z j) := by
      rw [b8_prod_sub T i fun j => b8Y G k i - b8Y G k j, ← Finset.card_erase_of_mem i.2,
        ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hmem i i.2, hmem j (Finset.mem_of_mem_erase hj)]; ring
    have hsplit : ∏ j ∈ Finset.univ.erase (i : Fin n), (Xv G i - Xv G j) =
        (∏ j ∈ Finset.univ \ T, (Xv G i - Xv G j)) *
          ∏ j ∈ T.erase (i : Fin n), (Xv G i - Xv G j) := by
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
    have hne1 : ∏ j ∈ Finset.univ \ T, (L - Xv G j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => (b8_out k i0 j (Finset.mem_sdiff.mp hj).2).1
    have hne2 : e ^ (T.card - 1) ≠ 0 := pow_ne_zero _ he0
    simp only [hF]
    rw [hsplit, hout, hin, eval_mul, eval_C, hnum, hK]
    set P1 := ∏ j ∈ Finset.univ \ T, (L - Xv G j)
    set E1 := e ^ (T.card - 1)
    set N1 := (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i)
    rw [show P1 * Q.eval (Z i) * (E1 * ∏ j ∈ Finset.univ.erase i, (Z i - Z j)) =
      (P1 * E1) * (Q.eval (Z i) * ∏ j ∈ Finset.univ.erase i, (Z i - Z j)) by ring,
      ← mul_div_assoc, show κ * P1 * E1 * N1 = (P1 * E1) * (κ * N1) by ring,
      mul_div_mul_left _ _ (mul_ne_zero hne1 hne2)]
  have hsum : clSum Z (C κ * numP G H ρ Lam k i0) Q a =
      K * ∑ i ∈ T.filter (fun i => (wc G (k + 1) i : ℝ) = a), F i := by
    rw [clSum]
    refine (Finset.sum_congr (g := fun i : T => K * F i.1) rfl
      fun i _ => by convert hterm i).trans ?_
    rw [← Finset.mul_sum]
    simp only [hst]
    rw [b8_sum_sub T (fun i => (wc G (k + 1) i : ℝ) = a) F]
  rw [← hsum]
  exact hcrl
lemma cl_sum_B91 {ι : Type} (s : Finset ι) (z : ι → Hyperreal) (r : ι → ℝ)
    (h : ∀ i ∈ s, Cl_B91 (z i) (r i)) : Cl_B91 (∑ i ∈ s, z i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cl_nat_B91 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact cl_add_B91 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma cl_prod_B91 {ι : Type} (s : Finset ι) (z : ι → Hyperreal) (r : ι → ℝ)
    (h : ∀ i ∈ s, Cl_B91 (z i) (r i)) : Cl_B91 (∏ i ∈ s, z i) (∏ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cl_nat_B91 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact cl_mul_B91 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma cl_coe_B91 (x : ℝ) : Cl_B91 (x : Hyperreal) x :=
  ⟨ArchimedeanClass.mk_map_nonneg_of_archimedean Hyperreal.coeRingHom x,
    ArchimedeanClass.stdPart_map_real Hyperreal.coeRingHom x⟩
lemma mem_tcl_B91 (G : SimpleGraph (Fin n)) (i m : Fin n) :
    m ∈ tcl G 1 i ↔ G.degree m = G.degree i := by
  simp [tcl, wc_one]
lemma Ltr_one_B91 (G : SimpleGraph (Fin n)) (i : Fin n) :
    Ltr G 1 i = (G.degree i : Hyperreal) := by
  simp [Ltr, wc_one]
noncomputable def Fv_B91 (G H : SimpleGraph (Fin n)) (ρ : Hyperreal) (Lam : Polynomial Hyperreal)
    (i : Fin n) : Hyperreal :=
  (Xv G i - Rr ρ) ^ Jn G H ρ * Lam.eval (Xv G i) / ∏ j ∈ Finset.univ.erase i, (Xv G i - Xv G j)
noncomputable def Po_B91 (G : SimpleGraph (Fin n)) (i0 : Fin n) : Hyperreal :=
  ∏ j ∈ Finset.univ \ tcl G 1 i0, ((G.degree i0 : Hyperreal) - Xv G j)
lemma cl_Po_B91 (G : SimpleGraph (Fin n)) (i0 : Fin n) :
    ∃ r : ℝ, r ≠ 0 ∧ Cl_B91 (Po_B91 G i0) r := by
  refine ⟨_, ?_, cl_prod_B91 _ _ (fun j => (G.degree i0 : ℝ) - G.degree j) fun j _ =>
    cl_sub_B91 (cl_nat_B91 _) (cl_X_B91 G j)⟩
  refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_sdiff.mp hj).2 ((mem_tcl_B91 G i0 j).mpr (by exact_mod_cast h.symm))
lemma cell1_B91 (hP : Pair G H) (i0 : Fin n) (c s : Hyperreal) (hc : c ≠ 0) (hs : s ≠ 0)
    (x y : ℝ) (hx : Cl_B91 (((G.degree i0 : Hyperreal) - Rr ρ) / s) x)
    (hy : Cl_B91 (Hyperreal.epsilon / s) y) (a : ℝ) (ha : a ∈ lvls G 1 i0) :
    Cl_B91 ((s ^ Jn G H ρ * c)⁻¹ * Po_B91 G i0 *
        Hyperreal.epsilon ^ ((tcl G 1 i0).card - 1) *
        ∑ i ∈ (tcl G 1 i0).filter (fun i => (wc G 2 i : ℝ) = a), Fv_B91 G H ρ (C c) i)
      (resid ((C x + C y * X) ^ Jn G H ρ) (lvlDen (lvls G 1 i0) (lmul G 1 i0) a) a
        (lmul G 1 i0 a)) := by
  have hsc : C ((s ^ Jn G H ρ * c)⁻¹) * numP G H ρ (C c) 1 i0 =
      (C (((G.degree i0 : Hyperreal) - Rr ρ) / s) + C (Hyperreal.epsilon / s) * X) ^
        Jn G H ρ := by
    have e1 : C ((G.degree i0 : Hyperreal) - Rr ρ) + C Hyperreal.epsilon * X =
        C s * (C (((G.degree i0 : Hyperreal) - Rr ρ) / s) + C (Hyperreal.epsilon / s) * X) := by
      rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
    rw [numP, C_comp, Ltr_one_B91, pow_one, e1, mul_pow, ← C_pow]
    rw [show ∀ P : Polynomial Hyperreal, C ((s ^ Jn G H ρ * c)⁻¹) *
      (C (s ^ Jn G H ρ) * P * C c) = C ((s ^ Jn G H ρ * c)⁻¹ * (s ^ Jn G H ρ * c)) * P from
      fun P => by rw [C_mul, C_mul]; ring,
      inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hs) hc), C_1, one_mul]
  obtain ⟨p1, p2⟩ := stP_lin_pow_B9t _ _ hx.1 hy.1 (Jn G H ρ)
  have := cell_B91 hP 1 i0 (ρ := ρ) (Lam := C c) ((s ^ Jn G H ρ * c)⁻¹)
    (by rw [hsc]; exact p1) a ha
  rw [hsc, p2, hx.2, hy.2, pow_one, Ltr_one_B91] at this
  exact this
lemma level_sum_B91 (G : SimpleGraph (Fin n)) (i0 : Fin n) (F : Fin n → Hyperreal)
    (K : Hyperreal) (m : ℕ) :
    K * ∑ i ∈ tcl G 1 i0, (wc G 2 i : Hyperreal) ^ m * F i =
      ∑ a ∈ lvls G 1 i0, ((a : ℝ) : Hyperreal) ^ m *
        (K * ∑ i ∈ (tcl G 1 i0).filter (fun i => (wc G 2 i : ℝ) = a), F i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := lvls G 1 i0) (g := fun i => (wc G 2 i : ℝ))
    (fun i hi => Finset.mem_image_of_mem _ hi), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, Finset.mul_sum (a := ((a : ℝ) : Hyperreal) ^ m)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2, coe_intCast_hyper]
lemma ker_two_B91 (hP : Pair G H) (h5 : 5 ≤ pIdx G H) (u w : ℕ) (huw : u ≠ w)
    (hdeg : ∀ j, G.degree j = u ∨ G.degree j = w) :
    kerM G H (fun j => if G.degree j = u then wc G 2 j else 0) ∧
      kerM G H (fun j => wc G 2 j ^ 2) := by
  have hne : (u : ℤ) - w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast huw)
  have X21 : ∀ j, Xc G 2 1 j = 2 * (G.degree j : ℤ) * wc G 2 j := fun j => by
    simp [Xc, Finset.sum_range_succ, wc_one]; ring
  have X12 : ∀ j, Xc G 1 2 j = wc G 3 j := fun j => by
    simp [Xc, Finset.sum_range_succ]
  have X22 : ∀ j, Xc G 2 2 j = 2 * (G.degree j : ℤ) * wc G 3 j + wc G 2 j ^ 2 := fun j => by
    simp [Xc, Finset.sum_range_succ, wc_one]; ring
  have X32 : ∀ j, Xc G 3 2 j = 3 * (G.degree j : ℤ) ^ 2 * wc G 3 j +
      3 * (G.degree j : ℤ) * wc G 2 j ^ 2 := fun j => by
    simp [Xc, Finset.sum_range_succ, wc_one]; ring
  have X42 : ∀ j, Xc G 4 2 j = 4 * (G.degree j : ℤ) ^ 3 * wc G 3 j +
      6 * (G.degree j : ℤ) ^ 2 * wc G 2 j ^ 2 := fun j => by
    simp [Xc, Finset.sum_range_succ, wc_one]; ring
  constructor
  · intro i
    have h1 := pair_ker_wc hP 2 i
    have h2 := M_Xc hP 2 (by omega) 1 i
    have h3 : (2 * ((u : ℤ) - w)) * ∑ j, dM G H i j * (if G.degree j = u then wc G 2 j else 0) =
        ∑ j, dM G H i j * Xc G 2 1 j - 2 * (w : ℤ) * ∑ j, dM G H i j * wc G 2 j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [X21]
      rcases hdeg j with h | h
      · rw [h]; simp; ring
      · rw [h]; simp [huw.symm]; ring
    rw [h1, h2, mul_zero, sub_zero] at h3
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero hne)
  · intro i
    have h1 := M_Xc hP 1 (by omega) 2 i
    have h2 := M_Xc hP 2 (by omega) 2 i
    have h3 := M_Xc hP 3 (by omega) 2 i
    have h4 := M_Xc hP 4 (by omega) 2 i
    have h6 : ((u : ℤ) - w) ^ 2 * ∑ j, dM G H i j * wc G 2 j ^ 2 =
        ∑ j, dM G H i j * Xc G 4 2 j - 2 * ((u : ℤ) + w) * ∑ j, dM G H i j * Xc G 3 2 j +
        (((u : ℤ) + w) ^ 2 + 2 * u * w) * ∑ j, dM G H i j * Xc G 2 2 j -
        2 * u * w * ((u : ℤ) + w) * ∑ j, dM G H i j * Xc G 1 2 j := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [X12, X22, X32, X42]
      rcases hdeg j with h | h <;> rw [h] <;> ring
    rw [h1, h2, h3, h4] at h6
    simp only [mul_zero, sub_zero, add_zero] at h6
    exact (mul_eq_zero.mp h6).resolve_left (pow_ne_zero _ hne)
lemma wc2_B91 (G : SimpleGraph (Fin n)) (u w : ℕ) (huw : u ≠ w)
    (hdeg : ∀ j, G.degree j = u ∨ G.degree j = w) (i : Fin n) :
    wc G 2 i = (w : ℤ) * G.degree i +
      ((u : ℤ) - w) * nb G (Finset.univ.filter fun j => G.degree j = u) i := by
  have h1 : (G.degree i : ℤ) = ∑ j, aE ℤ G i j := by rw [← wc_one]; simp [wc]
  have h2 : wc G 2 i = ∑ j, aE ℤ G i j * (G.degree j : ℤ) := by
    change ∑ j, aE ℤ G i j * wc G 1 j = _
    simp only [wc_one]
  rw [h2, h1, nb, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hdeg j with h | h
  · rw [h]; simp; ring
  · rw [h]; simp [huw.symm]; ring
lemma lvls_le_B91 (hP : Pair G H) (hρ : PoleData G H ρ) (h9 : 3 * qIdx G H ρ ≤ n) (u w : ℕ)
    (huw : u ≠ w) (hdeg : ∀ j, G.degree j = u ∨ G.degree j = w) (i0 : Fin n) :
    (lvls G 1 i0).card ≤ 3 := by
  set P : Finset (Fin n) := Finset.univ.filter fun j => G.degree j = u with hPd
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (tcl G 1 i0) (nb G P)
    ⟨i0, (mem_tcl_B91 G i0 i0).mpr rfl⟩
  have h1 := (narrow15 hP hρ).2.2.1
  have h2 := q_le hP hρ
  have hsub : lvls G 1 i0 ⊆ ({(wc G 2 m : ℝ), (wc G 2 m : ℝ) + ((u : ℝ) - w),
      (wc G 2 m : ℝ) + 2 * ((u : ℝ) - w)} : Finset ℝ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hd : G.degree i = G.degree m :=
      ((mem_tcl_B91 G i0 i).mp hi).trans ((mem_tcl_B91 G i0 m).mp hm).symm
    have h3 : 2 * |nb G P i - nb G P m| ≤ (n : ℤ) + 3 - 2 * pIdx G H - 2 * sIdx G H ρ := by
      convert spread16 hP hρ (fun j => G.degree j = u) (deg_balance hP u) i m hd (by rw [hd])
    have h4 := hmin i hi
    rw [abs_of_nonneg (sub_nonneg.mpr h4)] at h3
    have e1 : (wc G 2 i : ℝ) = wc G 2 m + ((u : ℝ) - w) * ((nb G P i - nb G P m : ℤ) : ℝ) := by
      rw [wc2_B91 G u w huw hdeg i, wc2_B91 G u w huw hdeg m, hd]
      push_cast; ring
    have h5 : nb G P i - nb G P m = 0 ∨ nb G P i - nb G P m = 1 ∨ nb G P i - nb G P m = 2 := by
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change (wc G 2 i : ℝ) = _ ∨ (wc G 2 i : ℝ) = _ ∨ (wc G 2 i : ℝ) = _
    rw [e1]
    rcases h5 with h | h | h <;> rw [h]
    · left; simp
    · right; left; simp
    · right; right; push_cast; ring
  exact (Finset.card_le_card hsub).trans Finset.card_le_three
lemma const_of_card_B91 (G : SimpleGraph (Fin n)) (i0 i i' : Fin n)
    (h : (lvls G 1 i0).card ≤ 1) (hi : G.degree i = G.degree i0) (hi' : G.degree i' = G.degree i0) :
    wc G 2 i = wc G 2 i' := by
  have h1 := Finset.card_le_one.mp h (wc G 2 i : ℝ)
    (Finset.mem_image_of_mem _ ((mem_tcl_B91 G i0 i).mpr hi)) (wc G 2 i' : ℝ)
    (Finset.mem_image_of_mem _ ((mem_tcl_B91 G i0 i').mpr hi'))
  exact_mod_cast h1
lemma no_split_W_B91 (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (i0 iw : Fin n)
    (h0 : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i0 : ℝ)) (huw : G.degree i0 ≠ G.degree iw)
    (hdeg : ∀ j, G.degree j = G.degree i0 ∨ G.degree j = G.degree iw) :
    (lvls G 1 iw).card ≤ 1 := by
  by_contra hcard
  obtain ⟨c, hc, rfl⟩ := lam_const_B9t hP hρ hL h9
  have hb := (sec9_open hP hρ hL h9 i0 h0).1
  have hbe : (Finset.univ.filter fun i => G.degree i = G.degree i0) = tcl G 1 i0 := by
    ext m; simp [mem_tcl_B91]
  rw [hbe] at hb
  have hb1 : 1 ≤ (tcl G 1 i0).card := Finset.card_pos.mpr ⟨i0, (mem_tcl_B91 G i0 i0).mpr rfl⟩
  have ha1 : 1 ≤ (tcl G 1 iw).card := Finset.card_pos.mpr ⟨iw, (mem_tcl_B91 G iw iw).mpr rfl⟩
  obtain ⟨hRs, hRf, -⟩ := R_spec hP hρ
  have hR : Cl_B91 (Rr ρ) (G.degree i0 : ℝ) := ⟨hRf, h0⟩
  have hwr : (G.degree iw : ℝ) - G.degree i0 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast huw.symm)
  have hwR := cl_sub_B91 (cl_nat_B91 (G.degree iw)) hR
  have hwR0 := cl_ne_B91 hwR hwr
  have he := Hyperreal.epsilon_ne_zero
  have heps : Cl_B91 Hyperreal.epsilon 0 := cl_eps_B91
  have hW := fun a ha => cell1_B91 (ρ := ρ) hP iw c _ hc hwR0 1 0
    (by rw [div_self hwR0]; simpa using cl_nat_B91 1)
    (by simpa using cl_div_B91 heps hwR hwr) a ha
  have hr := (ratSub_step _ hRs hRf).2
  rw [h0, coe_natCast_hyper] at hr
  have hC := fun a ha => cell1_B91 (ρ := ρ) hP i0 c _ hc he
    (ArchimedeanClass.stdPart (((G.degree i0 : Hyperreal) - Rr ρ) / Hyperreal.epsilon)) 1
    ⟨by
      rw [← neg_sub, neg_div, ArchimedeanClass.mk_neg, div_eq_mul_inv, Hyperreal.inv_epsilon]
      exact hr, rfl⟩
    (by rw [div_self he]; simpa using cl_nat_B91 1) a ha
  set KW := (((G.degree iw : Hyperreal) - Rr ρ) ^ Jn G H ρ * c)⁻¹ * Po_B91 G iw *
    Hyperreal.epsilon ^ ((tcl G 1 iw).card - 1) with hKW
  set KC := (Hyperreal.epsilon ^ Jn G H ρ * c)⁻¹ * Po_B91 G i0 *
    Hyperreal.epsilon ^ ((tcl G 1 i0).card - 1) with hKC
  set r : ℝ → ℝ := fun a => resid ((C 1 + C 0 * X) ^ Jn G H ρ)
    (lvlDen (lvls G 1 iw) (lmul G 1 iw) a) a (lmul G 1 iw a) with hrdef
  have hsmall : Cl_B91 (KW * ∑ i ∈ tcl G 1 i0, (wc G 2 i : Hyperreal) ^ 2 *
      Fv_B91 G H ρ (C c) i) 0 := by
    obtain ⟨rC, hrC⟩ : ∃ rC : ℝ → ℝ, ∀ a ∈ lvls G 1 i0, Cl_B91 (KC *
        ∑ i ∈ (tcl G 1 i0).filter (fun i => (wc G 2 i : ℝ) = a), Fv_B91 G H ρ (C c) i) (rC a) :=
      ⟨_, hC⟩
    have h1 : Cl_B91 (KC * ∑ i ∈ tcl G 1 i0, (wc G 2 i : Hyperreal) ^ 2 *
        Fv_B91 G H ρ (C c) i) (∑ a ∈ lvls G 1 i0, a * a * rC a) := by
      rw [level_sum_B91]
      exact cl_sum_B91 _ _ _ fun a ha => cl_mul_B91
        (by rw [pow_two]; exact cl_mul_B91 (cl_coe_B91 a) (cl_coe_B91 a)) (hrC a ha)
    obtain ⟨rw', hrw, hPw⟩ := cl_Po_B91 G iw
    obtain ⟨rc, hrc, hPc⟩ := cl_Po_B91 G i0
    have hPc0 := cl_ne_B91 hPc hrc
    have h2 := cl_div_B91 (cl_prod_B91 (Finset.range (Jn G H ρ + (tcl G 1 iw).card -
      (tcl G 1 i0).card)) (fun _ => Hyperreal.epsilon) (fun _ => 0) fun _ _ => heps)
      (cl_prod_B91 (Finset.range (Jn G H ρ)) (fun _ => (G.degree iw : Hyperreal) - Rr ρ)
        (fun _ => (G.degree iw : ℝ) - G.degree i0) fun _ _ => hwR)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => hwr)
    have h3 := cl_mul_B91 h1 (cl_mul_B91 h2 (cl_div_B91 hPw hPc hrc))
    simp only [Finset.prod_const, Finset.card_range] at h3
    rw [zero_pow (by omega), zero_div, zero_mul, mul_zero] at h3
    convert h3 using 1
    have e1 : Hyperreal.epsilon ^ ((tcl G 1 i0).card - 1) *
        Hyperreal.epsilon ^ (Jn G H ρ + (tcl G 1 iw).card - (tcl G 1 i0).card) =
        Hyperreal.epsilon ^ Jn G H ρ * Hyperreal.epsilon ^ ((tcl G 1 iw).card - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have e2 : KW = KC * (Hyperreal.epsilon ^ (Jn G H ρ + (tcl G 1 iw).card -
        (tcl G 1 i0).card) / ((G.degree iw : Hyperreal) - Rr ρ) ^ Jn G H ρ *
        (Po_B91 G iw / Po_B91 G i0)) := by
      have n1 : Hyperreal.epsilon ^ Jn G H ρ ≠ 0 := pow_ne_zero _ he
      have n2 : ((G.degree iw : Hyperreal) - Rr ρ) ^ Jn G H ρ ≠ 0 := pow_ne_zero _ hwR0
      rw [hKW, hKC]
      generalize Hyperreal.epsilon ^ ((tcl G 1 i0).card - 1) = x1 at *
      generalize Hyperreal.epsilon ^ (Jn G H ρ + (tcl G 1 iw).card - (tcl G 1 i0).card) = x2 at *
      generalize Hyperreal.epsilon ^ Jn G H ρ = x3 at *
      generalize Hyperreal.epsilon ^ ((tcl G 1 iw).card - 1) = x4 at *
      generalize ((G.degree iw : Hyperreal) - Rr ρ) ^ Jn G H ρ = x5 at *
      field_simp
      linear_combination (-Po_B91 G iw) * e1
    rw [e2]; ring
  obtain ⟨k1, k2⟩ := ker_two_B91 hP (p_s_ge hP hρ).1 (G.degree iw) (G.degree i0) huw.symm
    fun j => (hdeg j).symm
  have hF : ∀ g : Fin n → ℤ, kerM G H g → ∑ i, (g i : Hyperreal) * Fv_B91 G H ρ (C c) i = 0 :=
    hL.2.2
  have hres : ∀ g : Fin n → ℤ, ∑ i ∈ tcl G 1 iw, (g i : Hyperreal) * Fv_B91 G H ρ (C c) i =
      ∑ i, ((if G.degree i = G.degree iw then g i else 0 : ℤ) : Hyperreal) *
        Fv_B91 G H ρ (C c) i := by
    intro g
    have : tcl G 1 iw = Finset.univ.filter fun i => G.degree i = G.degree iw := by
      ext m; simp [mem_tcl_B91]
    rw [this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hmom : ∀ m < 3, Cl_B91 (KW * ∑ i ∈ tcl G 1 iw, (wc G 2 i : Hyperreal) ^ m *
      Fv_B91 G H ρ (C c) i) 0 := by
    intro m hm
    have hz : Cl_B91 (0 : Hyperreal) 0 := by simpa using cl_nat_B91 0
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · have h1 := hres fun _ => 1
      have h2 := hF _ (deg_balance hP (G.degree iw))
      replace h1 := Eq.trans (c := (0 : Hyperreal)) h1 (by convert h2; simp [ind])
      simp only [Int.cast_one] at h1
      simp only [pow_zero, h1, mul_zero]
      exact hz
    · have h1 := hres (wc G 2)
      rw [hF _ k1] at h1
      simp only [pow_one, h1, mul_zero]
      exact hz
    · have h1 := hF _ k2
      have hdis : Disjoint (tcl G 1 iw) (tcl G 1 i0) := by
        rw [Finset.disjoint_left]
        intro m h2 h3
        exact huw (((mem_tcl_B91 G i0 m).mp h3).symm.trans ((mem_tcl_B91 G iw m).mp h2))
      have hun : tcl G 1 iw ∪ tcl G 1 i0 = Finset.univ := by
        ext m
        simpa [mem_tcl_B91] using (hdeg m).symm
      rw [← hun, Finset.sum_union hdis] at h1
      push_cast at h1
      rw [eq_neg_of_add_eq_zero_left h1, mul_neg]
      have := cl_sub_B91 hz hsmall
      simpa using this
  have hzero : ∀ a ∈ lvls G 1 iw, r a = 0 := by
    refine vander_B91 (lvls G 1 iw) id r Function.injective_id fun m hm => ?_
    have hle := lvls_le_B91 hP hρ h9 _ _ huw hdeg iw
    have h1 := hmom m (by omega)
    rw [level_sum_B91] at h1
    have h2 := cl_sum_B91 (lvls G 1 iw) _ (fun a => a ^ m * r a) fun a ha => cl_mul_B91
      (by
        have := cl_prod_B91 (Finset.range m) (fun _ => ((a : ℝ) : Hyperreal)) (fun _ => a)
          fun _ _ => cl_coe_B91 a
        simpa using this) (hW a ha)
    have h3 := h2.2.symm.trans h1.2
    rw [← h3]
    exact Finset.sum_congr rfl fun a _ => by rw [id, mul_comm]
  obtain ⟨a, ha, hne⟩ := resid_const (lvls G 1 iw) (by omega) (lmul G 1 iw)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩) 1 one_ne_zero
  refine hne ?_
  have := hzero a ha
  simp only [hrdef] at this
  rwa [C_0, zero_mul, add_zero, ← C_pow, one_pow] at this
theorem sec9_two (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (hD : (dS G H).card = 2) : False := by
  obtain ⟨i0, h0⟩ := R0_degree hP hρ hL
  have hu := (narrow15 hP hρ).1
  have hmem : ∀ i, G.degree i ∈ dS G H := fun i =>
    Finset.mem_image_of_mem _ (by rw [hu]; exact Finset.mem_univ i)
  obtain ⟨w, hw, hw0⟩ := Finset.exists_mem_ne (by omega : 1 < (dS G H).card) (G.degree i0)
  obtain ⟨iw, -, rfl⟩ := Finset.mem_image.mp hw
  have hS : dS G H = {G.degree i0, G.degree iw} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hD, Finset.card_pair hw0.symm])).symm
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmem i0
    · rw [Finset.mem_singleton.mp hx]; exact hmem iw
  have hdeg : ∀ j, G.degree j = G.degree i0 ∨ G.degree j = G.degree iw := fun j => by
    have := hmem j
    rw [hS] at this
    simpa using this
  have hWc := no_split_W_B91 hP hρ hL h9 i0 iw h0 hw0.symm hdeg
  obtain ⟨k1, k2⟩ := ker_two_B91 hP (p_s_ge hP hρ).1 (G.degree i0) (G.degree iw) hw0.symm hdeg
  have hCc : (lvls G 1 i0).card ≤ 1 := by
    by_contra hcon
    have hle := lvls_le_B91 hP hρ h9 _ _ hw0.symm hdeg i0
    refine no_split9 hP hρ hL h9 1 le_rfl i0 (by omega) fun c => ?_
    set S : Finset ℤ := (tcl G 1 i0).image (wc G 2) with hSd
    have hSc : S.card ≤ 3 := by
      refine le_trans (le_of_eq ?_) hle
      rw [← Finset.card_image_of_injective S (Int.cast_injective (α := ℝ)), hSd,
        Finset.image_image]
      rfl
    have hlev := lev_B91 (G := G) (H := H) (fun m => G.degree m = G.degree i0) (wc G 2) S
      (fun m hm => Finset.mem_image_of_mem _ ((mem_tcl_B91 G i0 m).mpr hm)) ?_ c
    · simpa only [mem_tcl_B91] using hlev
    · intro a ha x
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · simpa [ind] using deg_balance hP (G.degree i0) x
      · simpa using k1 x
      · have h1 := k2 x
        have h2 := deg_balance hP (G.degree iw) x
        have h3 : ∑ j, dM G H x j * (if G.degree j = G.degree i0 then wc G 2 j ^ 2 else 0) =
            ∑ j, dM G H x j * wc G 2 j ^ 2 - wc G 2 iw ^ 2 *
              ∑ j, dM G H x j * ind (fun j => G.degree j = G.degree iw) j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases hdeg j with h | h
          · simp [ind, h, hw0.symm]
          · have h4 := const_of_card_B91 G iw j iw hWc h rfl
            simp [ind, h, hw0, h4]; ring
        rw [h2, mul_zero, sub_zero] at h3
        convert h3.trans h1
  have hconst : ∀ i i', G.degree i = G.degree i' → wc G 2 i = wc G 2 i' := by
    intro i i' h
    rcases hdeg i with h1 | h1
    · exact const_of_card_B91 G i0 i i' hCc h1 (h ▸ h1)
    · exact const_of_card_B91 G iw i i' hWc h1 (h ▸ h1)
  have hsuw : ((G.degree i0 : ℤ) - G.degree iw) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hw0.symm)
  have hnb : ∀ i i', G.degree i = G.degree i' →
      (Finset.univ.filter fun j => G.Adj i j ∧ G.degree j = G.degree i0).card =
        (Finset.univ.filter fun j => G.Adj i' j ∧ G.degree j = G.degree i0).card := by
    intro i i' h
    have e : ∀ i, nb G (Finset.univ.filter fun j => G.degree j = G.degree i0) i =
        ((Finset.univ.filter fun j => G.Adj i j ∧ G.degree j = G.degree i0).card : ℤ) := by
      intro i
      rw [nb, Finset.sum_filter, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : G.Adj i j <;> by_cases h2 : G.degree j = G.degree i0 <;> simp [aE, h1, h2]
    have h1 := hconst i i' h
    rw [wc2_B91 G _ _ hw0.symm hdeg i, wc2_B91 G _ _ hw0.symm hdeg i', h, e, e] at h1
    exact_mod_cast mul_left_cancel₀ hsuw (add_left_cancel h1)
  have hsplit : ∀ i, (Finset.univ.filter fun j => G.Adj i j ∧ G.degree j = G.degree i0).card +
      (Finset.univ.filter fun j => G.Adj i j ∧ G.degree j = G.degree iw).card = G.degree i := by
    intro i
    refine Eq.trans ?_ (G.card_neighborFinset_eq_degree i)
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      have := hdeg j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      tauto
    · rw [Finset.disjoint_left]
      intro j h1 h2
      exact hw0 ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
  have heq := equitable_walks G (fun i => (G.degree i : ℤ)) (by
    intro i i' h b
    have h' : G.degree i = G.degree i' := by exact_mod_cast h
    have h1 := hnb i i' h'
    have h2 := hsplit i
    have h3 := hsplit i'
    by_cases hb : b = (G.degree i0 : ℤ)
    · subst hb
      simpa only [Nat.cast_inj] using h1
    · by_cases hb' : b = (G.degree iw : ℤ)
      · subst hb'
        simp only [Nat.cast_inj]
        omega
      · have hz : ∀ i, (Finset.univ.filter fun j => G.Adj i j ∧ (G.degree j : ℤ) = b) = ∅ := by
          intro i
          refine Finset.filter_eq_empty_iff.mpr fun j _ hj => ?_
          rcases hdeg j with h | h
          · exact hb (by rw [← hj.2, h])
          · exact hb' (by rw [← hj.2, h])
        rw [hz, hz])
  have hinj : Function.Injective fun i => G.degree i := fun i i' h =>
    hP.2.2.1 i i' fun k => heq k i i' (by exact_mod_cast h)
  have hcard : (dS G H).card = n := by
    rw [dS, hu, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have := hP.1
  omega
end P172
open P172
namespace P174
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma cl_X1_B92a (G : SimpleGraph (Fin n)) (i : Fin n) :
    Cl_B91 ((Xv G i - (G.degree i : Hyperreal)) * Hyperreal.omega) (wc G 2 i : ℝ) := by
  have h := asym_X G i 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Xf, PowerSeries.coeff_mk, zero_add,
    pow_zero, mul_one, pow_one, wc_one, coe_intCast_hyper] at h
  have e : (Xv G i - (G.degree i : Hyperreal)) * Hyperreal.omega = Hyperreal.epsilon *
      ((Xv G i - (((G.degree i : ℤ) : Hyperreal) + (wc G (1 + 1) i : Hyperreal) *
        Hyperreal.epsilon)) * Hyperreal.omega ^ 2) + (wc G 2 i : Hyperreal) := by
    have h1 := Hyperreal.epsilon_mul_omega
    push_cast
    linear_combination (-(Xv G i - (G.degree i : Hyperreal)) * Hyperreal.omega +
      (wc G 2 i : Hyperreal) * (Hyperreal.epsilon * Hyperreal.omega + 1)) * h1
  rw [e]
  simpa using cl_add_B91 (cl_eps_mul_B91 h) (cl_int_B91 (wc G 2 i))
lemma fin_S_B92a (G : SimpleGraph (Fin n)) (i : Fin n) :
    0 ≤ ArchimedeanClass.mk (∑ j, aE Hyperreal G i j * Xv G j ^ 2) := by
  refine Finset.sum_induction _ (fun z => 0 ≤ ArchimedeanClass.mk z)
    (fun a b ha hb => (le_min ha hb).trans (ArchimedeanClass.min_le_mk_add _ _)) (by simp) ?_
  intro j _
  rw [← aE_intCast]
  have h := cl_mul_B91 (cl_int_B91 (aE ℤ G i j)) (cl_mul_B91 (cl_X_B91 G j) (cl_X_B91 G j))
  rw [← pow_two] at h
  exact h.1
noncomputable def eE_B92a (G : SimpleGraph (Fin n)) (ρ : Hyperreal) (i : Fin n) : Hyperreal :=
  (Xv G i - Rr ρ) * (Hyperreal.omega ^ 2 * Yv G i - Xv G i)
lemma cl_e_B92a (hP : Pair G H) (hρ : PoleData G H ρ) (i : Fin n) :
    Cl_B91 (eE_B92a G ρ i) 0 := by
  have hR : Cl_B91 (Rr ρ) _ := ⟨(R_spec hP hρ).2.1, rfl⟩
  have h1 := cl_sub_B91 (cl_X_B91 G i) (cl_nat_B91 (G.degree i))
  have h2 := cl_eps_mul_B91 (cl_eps_mul_B91 (fin_S_B92a G i)).1
  have h3 := cl_mul_B91 (cl_sub_B91 (cl_X_B91 G i) hR) (cl_add_B91 h1 h2)
  rw [sub_self, add_zero, mul_zero] at h3
  have e : eE_B92a G ρ i = (Xv G i - Rr ρ) * (Xv G i - (G.degree i : Hyperreal) +
      Hyperreal.epsilon * (Hyperreal.epsilon * ∑ j, aE Hyperreal G i j * Xv G j ^ 2)) := by
    rw [eE_B92a, Yv_expand]; ring
  rwa [e]
lemma cl_slope_B92a (hP : Pair G H) (hρ : PoleData G H ρ) (i i' : Fin n)
    (hd : G.degree i = G.degree i') (hne : wc G 2 i ≠ wc G 2 i') :
    Xv G i - Xv G i' ≠ 0 ∧ Cl_B91 ((eE_B92a G ρ i - eE_B92a G ρ i') / (Xv G i - Xv G i'))
      ((G.degree i : ℝ) - ArchimedeanClass.stdPart (Rr ρ)) := by
  have hR : Cl_B91 (Rr ρ) _ := ⟨(R_spec hP hρ).2.1, rfl⟩
  have hl : (wc G 2 i : ℝ) - wc G 2 i' ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hw := cl_sub_B91 (cl_X1_B92a G i) (cl_X1_B92a G i')
  have ew : (Xv G i - (G.degree i : Hyperreal)) * Hyperreal.omega -
      (Xv G i' - (G.degree i' : Hyperreal)) * Hyperreal.omega =
      (Xv G i - Xv G i') * Hyperreal.omega := by rw [hd]; ring
  rw [ew] at hw
  have hD : Xv G i - Xv G i' ≠ 0 := left_ne_zero_of_mul (cl_ne_B91 hw hl)
  refine ⟨hD, ?_⟩
  set S := ∑ j, aE Hyperreal G i j * Xv G j ^ 2 with hS
  set S' := ∑ j, aE Hyperreal G i' j * Xv G j ^ 2 with hS'
  have h1 := cl_sub_B91 (cl_X_B91 G i) (cl_nat_B91 (G.degree i))
  have h2 := cl_eps_mul_B91 (cl_eps_mul_B91 (fin_S_B92a G i)).1
  have hSS := cl_sub_B91 (⟨fin_S_B92a G i, rfl⟩ : Cl_B91 S _) (⟨fin_S_B92a G i', rfl⟩ : Cl_B91 S' _)
  have h3 := cl_eps_mul_B91 (cl_div_B91 hSS hw hl).1
  have h4 := cl_mul_B91 (cl_sub_B91 (cl_X_B91 G i') hR) (cl_add_B91 (cl_nat_B91 1) h3)
  have h5 := cl_add_B91 (cl_add_B91 h1 h2) h4
  rw [← hd] at h5
  have e : (eE_B92a G ρ i - eE_B92a G ρ i') / (Xv G i - Xv G i') =
      Xv G i - (G.degree i : Hyperreal) + Hyperreal.epsilon * (Hyperreal.epsilon * S) +
      (Xv G i' - Rr ρ) * (((1 : ℕ) : Hyperreal) + Hyperreal.epsilon *
        ((S - S') / ((Xv G i - Xv G i') * Hyperreal.omega))) := by
    rw [div_eq_iff hD, eE_B92a, eE_B92a, Yv_expand, Yv_expand, ← hS, ← hS', ← hd,
      ← Hyperreal.inv_omega]
    have := Hyperreal.omega_ne_zero
    push_cast
    field_simp
    ring
  rw [e]
  convert h5 using 1
  push_cast
  ring
lemma cl_alpha_B92a (hP : Pair G H) (hρ : PoleData G H ρ) (α β γ τ : Hyperreal)
    (h : ∀ i, Xv G i ≠ Rr ρ ∧ Hyperreal.omega ^ 2 * Yv G i =
        α * Xv G i ^ 2 + β * Xv G i + γ + τ / (Xv G i - Rr ρ))
    (i i' j k : Fin n) (hd : G.degree i = G.degree i') (hne : wc G 2 i ≠ wc G 2 i')
    (hij : G.degree i ≠ G.degree j) (hik : G.degree i ≠ G.degree k)
    (hjk : G.degree j ≠ G.degree k) :
    Cl_B91 α (((G.degree i : ℝ) - ArchimedeanClass.stdPart (Rr ρ)) /
      (((G.degree i : ℝ) - G.degree j) * ((G.degree i : ℝ) - G.degree k))) := by
  have hE : ∀ i, eE_B92a G ρ i =
      (α * Xv G i ^ 2 + β * Xv G i + γ - Xv G i) * (Xv G i - Rr ρ) + τ := fun i => by
    have h1 := sub_ne_zero.mpr (h i).1
    rw [eE_B92a, (h i).2]
    field_simp
    ring
  obtain ⟨hD, hs⟩ := cl_slope_B92a hP hρ i i' hd hne
  have nij : (G.degree i : ℝ) - G.degree j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have nik : (G.degree i : ℝ) - G.degree k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik)
  have njk : (G.degree j : ℝ) - G.degree k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
  have xij := cl_sub_B91 (cl_X_B91 G i) (cl_X_B91 G j)
  have xik := cl_sub_B91 (cl_X_B91 G i) (cl_X_B91 G k)
  have xjk := cl_sub_B91 (cl_X_B91 G j) (cl_X_B91 G k)
  have xij' := cl_sub_B91 (cl_X_B91 G i') (cl_X_B91 G j)
  have xik' := cl_sub_B91 (cl_X_B91 G i') (cl_X_B91 G k)
  rw [← hd] at xij' xik'
  have e1 := cl_div_B91 (cl_sub_B91 (cl_e_B92a hP hρ i') (cl_e_B92a hP hρ j)) xij' nij
  have e2 := cl_div_B91 (cl_sub_B91 (cl_e_B92a hP hρ j) (cl_e_B92a hP hρ k)) xjk njk
  have e3 := cl_div_B91 (cl_sub_B91 e1 e2) xik' nik
  have e4 := cl_div_B91 (cl_sub_B91 (cl_sub_B91 hs e1) (cl_mul_B91 xij e3))
    (cl_mul_B91 xij xik) (mul_ne_zero nij nik)
  simp only [sub_self, zero_div, mul_zero, sub_zero] at e4
  have n1 := cl_ne_B91 xij nij
  have n2 := cl_ne_B91 xik nik
  have n3 := cl_ne_B91 xjk njk
  have n4 := cl_ne_B91 xij' nij
  have n5 := cl_ne_B91 xik' nik
  have e : α = ((eE_B92a G ρ i - eE_B92a G ρ i') / (Xv G i - Xv G i') -
      (eE_B92a G ρ i' - eE_B92a G ρ j) / (Xv G i' - Xv G j) -
      (Xv G i - Xv G j) * (((eE_B92a G ρ i' - eE_B92a G ρ j) / (Xv G i' - Xv G j) -
        (eE_B92a G ρ j - eE_B92a G ρ k) / (Xv G j - Xv G k)) / (Xv G i' - Xv G k))) /
      ((Xv G i - Xv G j) * (Xv G i - Xv G k)) := by
    rw [hE, hE, hE, hE]
    generalize Xv G i = a at *
    generalize Xv G i' = a' at *
    generalize Xv G j = b at *
    generalize Xv G k = c at *
    generalize Rr ρ = R at *
    have s1 : ∀ a b : Hyperreal, a - b ≠ 0 →
        ((α * a ^ 2 + β * a + γ - a) * (a - R) + τ - ((α * b ^ 2 + β * b + γ - b) * (b - R) + τ)) /
          (a - b) = α * (a ^ 2 + a * b + b ^ 2) + (β - 1 - α * R) * (a + b) + γ - (β - 1) * R := by
      intro a b hab
      rw [div_eq_iff hab]; ring
    rw [s1 a a' hD, s1 a' b n4, s1 b c n3]
    rw [show (α * (a' ^ 2 + a' * b + b ^ 2) + (β - 1 - α * R) * (a' + b) + γ - (β - 1) * R -
      (α * (b ^ 2 + b * c + c ^ 2) + (β - 1 - α * R) * (b + c) + γ - (β - 1) * R)) / (a' - c) =
      α * (a' + b + c) + (β - 1 - α * R) by rw [div_eq_iff n5]; ring]
    rw [eq_div_iff (mul_ne_zero n1 n2)]
    ring
  rw [e]
  exact e4
theorem sec9_one_split (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (hD : (dS G H).card = 3) (i i' j j' : Fin n)
    (hd : G.degree i = G.degree i') (hne : wc G 2 i ≠ wc G 2 i')
    (hd' : G.degree j = G.degree j') (hne' : wc G 2 j ≠ wc G 2 j') :
    G.degree i = G.degree j := by
  by_contra hij
  obtain ⟨α, β, γ, τ, -, -, -, -, -, h⟩ := pole17 hP hρ
  have hu := (narrow15 hP hρ).1
  have hmem : ∀ a, G.degree a ∈ dS G H := fun a =>
    Finset.mem_image_of_mem _ (by rw [hu]; exact Finset.mem_univ a)
  have hsub : ({G.degree i, G.degree j} : Finset ℕ) ⊆ dS G H := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmem i
    · rw [Finset.mem_singleton.mp hx]; exact hmem j
  obtain ⟨d, hd1, hd2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun he => by rw [← he, Finset.card_pair hij] at hD; omega⟩)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hd1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd2
  have h1 := (cl_alpha_B92a hP hρ α β γ τ h i i' j k hd hne hij (Ne.symm hd2.1)
    (Ne.symm hd2.2)).2
  have h2 := (cl_alpha_B92a hP hρ α β γ τ h j j' i k hd' hne' (Ne.symm hij) (Ne.symm hd2.2)
    (Ne.symm hd2.1)).2
  rw [h1] at h2
  obtain ⟨i0, h0⟩ := R0_degree hP hρ hL
  have hall : G.degree i0 = G.degree i ∨ G.degree i0 = G.degree j ∨ G.degree i0 = G.degree k := by
    by_contra hcon
    simp only [not_or] at hcon
    have h4 : ({G.degree i0, G.degree i, G.degree j, G.degree k} : Finset ℕ) ⊆ dS G H := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hmem _
    have h5 := Finset.card_le_card h4
    rw [Finset.card_insert_of_notMem (by simp [hcon]),
      Finset.card_insert_of_notMem (by simp [hij, Ne.symm hd2.1]),
      Finset.card_pair (Ne.symm hd2.2)] at h5
    omega
  rw [h0] at h2
  have n1 : (G.degree i : ℝ) - G.degree j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have n1' : (G.degree j : ℝ) - G.degree i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hij)
  have n2 : (G.degree i : ℝ) - G.degree k ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast Ne.symm hd2.1)
  have n3 : (G.degree j : ℝ) - G.degree k ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast Ne.symm hd2.2)
  rw [div_eq_div_iff (mul_ne_zero n1 n2) (mul_ne_zero n1' n3)] at h2
  rcases hall with e | e | e <;> rw [e] at h2
  · have : ((G.degree j : ℝ) - G.degree i) * ((G.degree i : ℝ) - G.degree j) *
      ((G.degree i : ℝ) - G.degree k) = 0 := by linear_combination -h2
    exact mul_ne_zero (mul_ne_zero n1' n1) n2 this
  · have : ((G.degree i : ℝ) - G.degree j) * ((G.degree j : ℝ) - G.degree i) *
      ((G.degree j : ℝ) - G.degree k) = 0 := by linear_combination h2
    exact mul_ne_zero (mul_ne_zero n1 n1') n3 this
  · have : ((G.degree i : ℝ) - G.degree k) * ((G.degree j : ℝ) - G.degree i) *
      ((G.degree j : ℝ) - G.degree k) = 0 := by linear_combination h2 / 2
    exact mul_ne_zero (mul_ne_zero n2 n1') n3 this
end P174
open P174
namespace P176
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma ker_deg_B92b (hP : Pair G H) (F : ℕ → ℤ) : kerM G H (fun j => F (G.degree j)) := by
  intro i
  have h : ∀ j, dM G H i j * F (G.degree j) = ∑ b ∈ Finset.univ.image (fun j => G.degree j),
      F b * (dM G H i j * ind (fun j => G.degree j = b) j) := by
    intro j
    rw [Finset.sum_eq_single (G.degree j)]
    · simp [ind]; ring
    · intro b _ hb
      simp [ind, hb.symm]
    · intro h
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ j)) h
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum, deg_balance hP b i, mul_zero]
lemma three_levels_B92b (hP : Pair G H) (hρ : PoleData G H ρ) (i1 i2 i3 j k : Fin n)
    (h1 : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i1 : ℝ))
    (d2 : G.degree i2 = G.degree i1) (d3 : G.degree i3 = G.degree i1)
    (n12 : wc G 2 i1 ≠ wc G 2 i2) (n13 : wc G 2 i1 ≠ wc G 2 i3) (n23 : wc G 2 i2 ≠ wc G 2 i3)
    (hij : G.degree i1 ≠ G.degree j) (hik : G.degree i1 ≠ G.degree k)
    (hjk : G.degree j ≠ G.degree k) : False := by
  obtain ⟨α, β, γ, τ, -, -, -, -, -, h⟩ := pole17 hP hρ
  have hα := cl_alpha_B92a hP hρ α β γ τ h i1 i2 j k d2.symm n12 hij hik hjk
  rw [h1, sub_self, zero_div] at hα
  obtain ⟨hRs, hRf, -⟩ := R_spec hP hρ
  have hr : Cl_B91 _ _ := ⟨(ratSub_step _ hRs hRf).2, rfl⟩
  rw [h1] at hr
  set r0 := ArchimedeanClass.stdPart ((Rr ρ - ((G.degree i1 : ℝ) : Hyperreal)) * Hyperreal.omega)
  rw [coe_natCast_hyper] at hr
  set u : Hyperreal := (G.degree i1 : Hyperreal) with hu
  set r := (Rr ρ - u) * Hyperreal.omega with hrd
  have y1 := cl_X1_B92a G i1
  have y2 := cl_X1_B92a G i2
  have y3 := cl_X1_B92a G i3
  rw [d2] at y2
  rw [d3] at y3
  rw [← hu] at y1 y2 y3
  have heo := Hyperreal.epsilon_mul_omega
  have hX : ∀ i, Xv G i = u + Hyperreal.epsilon * ((Xv G i - u) * Hyperreal.omega) := fun i => by
    linear_combination (-(Xv G i - u)) * heo
  have hRr : Rr ρ = u + Hyperreal.epsilon * r := by
    rw [hrd]; linear_combination (-(Rr ρ - u)) * heo
  have hp : ∀ i, G.degree i = G.degree i1 → Cl_B91 ((Xv G i - u) * Hyperreal.omega) (wc G 2 i) →
      ∃ p, Cl_B91 p (((wc G 2 i : ℝ) - r0) * (wc G 2 i : ℝ)) ∧
        eE_B92a G ρ i = Hyperreal.epsilon ^ 2 * p := by
    intro i hd hy
    have hS := cl_eps_mul_B91 (fin_S_B92a G i)
    refine ⟨((Xv G i - u) * Hyperreal.omega - r) * ((Xv G i - u) * Hyperreal.omega +
      Hyperreal.epsilon * ∑ j, aE Hyperreal G i j * Xv G j ^ 2), ?_, ?_⟩
    · have := cl_mul_B91 (cl_sub_B91 hy hr) (cl_add_B91 hy hS)
      rwa [add_zero] at this
    · rw [eE_B92a, Yv_expand, hd, ← hu]
      have e1 : Xv G i - Rr ρ = Hyperreal.epsilon * ((Xv G i - u) * Hyperreal.omega - r) := by
        linear_combination hX i - hRr
      have e2 : 2 * Xv G i - u + Hyperreal.epsilon ^ 2 * ∑ j, aE Hyperreal G i j * Xv G j ^ 2 -
          Xv G i = Hyperreal.epsilon * ((Xv G i - u) * Hyperreal.omega + Hyperreal.epsilon *
            ∑ j, aE Hyperreal G i j * Xv G j ^ 2) := by
        linear_combination hX i
      rw [e1, e2]; ring
  obtain ⟨p1, c1, q1⟩ := hp i1 rfl y1
  obtain ⟨p2, c2, q2⟩ := hp i2 d2 y2
  obtain ⟨p3, c3, q3⟩ := hp i3 d3 y3
  have m12 : (wc G 2 i1 : ℝ) - wc G 2 i2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast n12)
  have m13 : (wc G 2 i1 : ℝ) - wc G 2 i3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast n13)
  have m23 : (wc G 2 i2 : ℝ) - wc G 2 i3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast n23)
  have t12 := cl_div_B91 (cl_sub_B91 c1 c2) (cl_sub_B91 y1 y2) m12
  have t23 := cl_div_B91 (cl_sub_B91 c2 c3) (cl_sub_B91 y2 y3) m23
  have t := cl_div_B91 (cl_sub_B91 t12 t23) (cl_sub_B91 y1 y3) m13
  obtain ⟨D23, s23⟩ := cl_slope_B92a hP hρ i2 i3 (d2.trans d3.symm) n23
  rw [d2, h1, sub_self] at s23
  have nij : (G.degree i1 : ℝ) - G.degree j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have x1j := cl_sub_B91 (cl_X_B91 G i1) (cl_X_B91 G j)
  have x2j := cl_sub_B91 (cl_X_B91 G i2) (cl_X_B91 G j)
  have x3j := cl_sub_B91 (cl_X_B91 G i3) (cl_X_B91 G j)
  rw [d2] at x2j
  rw [d3] at x3j
  have s3j := cl_div_B91 (cl_sub_B91 (cl_e_B92a hP hρ i3) (cl_e_B92a hP hρ j)) x3j nij
  have s := cl_add_B91 (cl_div_B91 (cl_sub_B91 s23 s3j) x2j nij) (cl_mul_B91 hα x1j)
  have hE : ∀ i, eE_B92a G ρ i =
      (α * Xv G i ^ 2 + β * Xv G i + γ - Xv G i) * (Xv G i - Rr ρ) + τ := fun i => by
    have h1 := sub_ne_zero.mpr (h i).1
    rw [eE_B92a, (h i).2]
    field_simp
    ring
  have dd : ∀ a b, Xv G a - Xv G b ≠ 0 → (eE_B92a G ρ a - eE_B92a G ρ b) / (Xv G a - Xv G b) =
      α * (Xv G a ^ 2 + Xv G a * Xv G b + Xv G b ^ 2) +
        (β - 1 - α * Rr ρ) * (Xv G a + Xv G b) + γ - (β - 1) * Rr ρ := by
    intro a b hab
    rw [hE, hE, div_eq_iff hab]; ring
  obtain ⟨D12, -⟩ := cl_slope_B92a hP hρ i1 i2 d2.symm n12
  obtain ⟨D13, -⟩ := cl_slope_B92a hP hρ i1 i3 d3.symm n13
  have X3j := cl_ne_B91 x3j nij
  have X2j := cl_ne_B91 x2j nij
  have hL : ((eE_B92a G ρ i2 - eE_B92a G ρ i3) / (Xv G i2 - Xv G i3) -
      (eE_B92a G ρ i3 - eE_B92a G ρ j) / (Xv G i3 - Xv G j)) / (Xv G i2 - Xv G j) +
      α * (Xv G i1 - Xv G j) = α * (Xv G i1 + Xv G i2 + Xv G i3) + (β - 1 - α * Rr ρ) := by
    rw [dd _ _ D23, dd _ _ X3j, ← eq_sub_iff_add_eq, div_eq_iff X2j]; ring
  have he := Hyperreal.epsilon_ne_zero
  have hw := Hyperreal.omega_ne_zero
  have conv : ∀ a b : Fin n, (Xv G a - u) * Hyperreal.omega - (Xv G b - u) * Hyperreal.omega =
      (Xv G a - Xv G b) * Hyperreal.omega := fun a b => by ring
  have hM : ((p1 - p2) / ((Xv G i1 - u) * Hyperreal.omega - (Xv G i2 - u) * Hyperreal.omega) -
      (p2 - p3) / ((Xv G i2 - u) * Hyperreal.omega - (Xv G i3 - u) * Hyperreal.omega)) /
      ((Xv G i1 - u) * Hyperreal.omega - (Xv G i3 - u) * Hyperreal.omega) =
      α * (Xv G i1 + Xv G i2 + Xv G i3) + (β - 1 - α * Rr ρ) := by
    have conv2 : ∀ (a b : Fin n) (p p' : Hyperreal), Xv G a - Xv G b ≠ 0 →
        eE_B92a G ρ a = Hyperreal.epsilon ^ 2 * p → eE_B92a G ρ b = Hyperreal.epsilon ^ 2 * p' →
        (p - p') / ((Xv G a - Xv G b) * Hyperreal.omega) =
          Hyperreal.omega * ((eE_B92a G ρ a - eE_B92a G ρ b) / (Xv G a - Xv G b)) := by
      intro a b p p' hab ha hb
      rw [ha, hb, ← Hyperreal.inv_omega]
      field_simp
    rw [conv, conv, conv, conv2 _ _ _ _ D12 q1 q2, conv2 _ _ _ _ D23 q2 q3, dd _ _ D12, dd _ _ D23,
      div_eq_iff (mul_ne_zero D13 hw)]
    ring
  rw [hM] at t
  rw [hL] at s
  have hfin := t.2.symm.trans s.2
  simp only [sub_self, zero_div, zero_mul, add_zero] at hfin
  rw [div_eq_iff m13, zero_mul, div_sub_div _ _ m12 m23, div_eq_iff (mul_ne_zero m12 m23),
    zero_mul] at hfin
  refine mul_ne_zero (mul_ne_zero m12 m23) m13 ?_
  linear_combination hfin
theorem sec9_mid (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (hD : (dS G H).card = 3) (i i' : Fin n)
    (hi : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i : ℝ))
    (hd : G.degree i' = G.degree i) (hne : wc G 2 i ≠ wc G 2 i')
    (hoth : ∀ j j', G.degree j ≠ G.degree i → G.degree j' = G.degree j →
      wc G 2 j' = wc G 2 j) : False := by
  have hu := (narrow15 hP hρ).1
  have hmem : G.degree i ∈ dS G H :=
    Finset.mem_image_of_mem _ (by rw [hu]; exact Finset.mem_univ i)
  have hc2 : 1 < ((dS G H).erase (G.degree i)).card := by
    rw [Finset.card_erase_of_mem hmem, hD]; norm_num
  obtain ⟨b, hb, b', hb', hbb⟩ := Finset.one_lt_card.mp hc2
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb')
  have hij := (Finset.ne_of_mem_erase hb).symm
  have hik := (Finset.ne_of_mem_erase hb').symm
  have htwo : ∀ m, G.degree m = G.degree i → wc G 2 m = wc G 2 i ∨ wc G 2 m = wc G 2 i' := by
    intro m hm
    by_contra hcon
    simp only [not_or] at hcon
    exact three_levels_B92b hP hρ i i' m j k hi hd hm hne (Ne.symm hcon.1) (Ne.symm hcon.2)
      hij hik hbb
  have htcl : ∀ m, m ∈ tcl G 1 i ↔ G.degree m = G.degree i := by
    intro m
    simp [tcl, wc_one]
  have hlv : lvls G 1 i = {(wc G 2 i : ℝ), (wc G 2 i' : ℝ)} := by
    ext x
    simp only [lvls, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, htcl]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases htwo m hm with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · rintro (rfl | rfl)
      · exact ⟨i, rfl, rfl⟩
      · exact ⟨i', hd, rfl⟩
  refine no_split9 hP hρ hL h9 1 le_rfl i (Or.inl ?_) fun c => ?_
  · rw [hlv, Finset.card_pair (by exact_mod_cast hne)]
  · have hlev := lev_B91 (G := G) (H := H) (fun m => G.degree m = G.degree i) (wc G 2)
      {wc G 2 i, wc G 2 i'} (fun m hm => by simpa using htwo m hm) ?_ c
    · simpa only [htcl] using hlev
    · rw [Finset.card_pair hne]
      intro a ha x
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simpa [ind] using deg_balance hP (G.degree i) x
      · set F : ℕ → ℤ := fun b => if h : b ≠ G.degree i ∧ ∃ m, G.degree m = b then
          wc G 2 h.2.choose else 0 with hF
        have h1 := pair_ker_wc hP 2 x
        have h2 := ker_deg_B92b hP F x
        have h4 : ∑ m, (dM G H x m * wc G 2 m - dM G H x m * F (G.degree m)) = 0 := by
          rw [Finset.sum_sub_distrib, h1]
          exact sub_eq_zero.mpr h2.symm
        refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h4
        by_cases hm : G.degree m = G.degree i
        · simp [hF, hm]
        · have hex : G.degree m ≠ G.degree i ∧ ∃ m', G.degree m' = G.degree m := ⟨hm, m, rfl⟩
          have h3 : F (G.degree m) = wc G 2 m := by
            simp only [hF]
            rw [dite_eq_left hex]
            exact hoth m _ hm hex.2.choose_spec
          simp [h3, hm]
end P176
open P176
namespace P178
lemma dec2_B92c : ∀ U ∈ (Finset.range 5).powerset, 4 ≤ U.card →
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ¬ (4 : ℤ) ∣ ((x : ℤ) - y) * ((x : ℤ) - z) * ((y : ℤ) - z) := by decide
set_option maxRecDepth 100000 in
lemma dec3_B92c : ∀ U ∈ (Finset.range 7).powerset, 4 ≤ U.card →
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ¬ (9 : ℤ) ∣ ((x : ℤ) - y) * ((x : ℤ) - z) * ((y : ℤ) - z) := by decide
open Classical Polynomial
lemma levels_B92c (T : Finset ℤ) (e : ℤ) (he : e = 2 ∨ e = 3)
    (hs : ∀ x ∈ T, ∀ y ∈ T, x - y ≤ 2 * e)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      e ^ 2 ∣ (x - y) * (x - z) * (y - z)) : T.card ≤ 3 := by
  by_contra hc
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  set m := T.min' hne with hm
  have hmT : m ∈ T := T.min'_mem hne
  have hle : ∀ x ∈ T, m ≤ x := fun x hx => T.min'_le x hx
  set U := T.image fun t => (t - m).toNat with hU
  have hUc : U.card = T.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
    have h1 := hle x hx
    have h2 := hle y hy
    have h3 : (x - m).toNat = (y - m).toNat := hxy
    omega
  have key : ∀ x ∈ U, ((x : ℤ) + m) ∈ T := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have h1 := hle t ht
    rwa [show (((t - m).toNat : ℕ) : ℤ) + m = t by omega]
  have fin : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      e ^ 2 ∣ ((x : ℤ) - y) * ((x : ℤ) - z) * ((y : ℤ) - z) := by
    intro x hx y hy z hz h1 h2 h3
    have := hd _ (key x hx) _ (key y hy) _ (key z hz) (by omega) (by omega) (by omega)
    simpa using this
  have hsub : ∀ x ∈ U, (x : ℤ) ≤ 2 * e := by
    intro x hx
    have := hs _ (key x hx) _ hmT
    omega
  rcases he with rfl | rfl
  · obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4⟩ := dec2_B92c U
      (Finset.mem_powerset.mpr fun x hx => by have := hsub x hx; simp; omega) (by omega)
    exact h4 (by simpa using fin x hx y hy z hz h1 h2 h3)
  · obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4⟩ := dec3_B92c U
      (Finset.mem_powerset.mpr fun x hx => by have := hsub x hx; simp; omega) (by omega)
    exact h4 (by simpa using fin x hx y hy z hz h1 h2 h3)
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma ker_add_B92c {f g : Fin n → ℤ} (hf : kerM G H f) (hg : kerM G H g) :
    kerM G H (fun j => f j + g j) := fun i => by
  simp only [mul_add, Finset.sum_add_distrib, hf i, hg i, add_zero]
lemma ker_smul_B92c {f : Fin n → ℤ} (hf : kerM G H f) (c : ℤ) :
    kerM G H (fun j => c * f j) := fun i => by
  have : ∀ j, dM G H i j * (c * f j) = c * (dM G H i j * f j) := fun j => by ring
  simp only [this, ← Finset.mul_sum, hf i, mul_zero]
lemma ker_sum_B92c {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ)
    (hf : ∀ k ∈ s, kerM G H (f k)) : kerM G H (fun j => ∑ k ∈ s, f k j) := fun i => by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k hk => hf k hk i
lemma ker_interp_B92c (h g : Fin n → ℤ) (S : Finset ℤ) (hS : ∀ i, h i ≠ 0 → g i ∈ S)
    (hk : ∀ m < S.card, kerM G H (fun i => g i ^ m * h i)) (c : ℤ) :
    kerM G H (fun i => if g i = c then h i else 0) := by
  by_cases hc : c ∈ S
  swap
  · intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases eq_or_ne (h j) 0 with h0 | h0
    · simp [h0]
    · have : g j ≠ c := fun e => hc (by rw [← e]; exact hS j h0)
      simp [this]
  set P : Polynomial ℤ := ∏ k ∈ S.erase c, (X - C k) with hP
  have hd : P.natDegree < S.card := by
    rw [hP, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_lt_of_mem hc
  have hne : P.eval c ≠ 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hk).symm
  have h1 : kerM G H (fun j => ∑ m ∈ Finset.range S.card, P.coeff m * (g j ^ m * h j)) :=
    ker_sum_B92c _ (fun m j => P.coeff m * (g j ^ m * h j)) fun m hm =>
      ker_smul_B92c (hk m (Finset.mem_range.mp hm)) _
  intro i
  have h2 := h1 i
  have h3 : ∀ j, ∑ m ∈ Finset.range S.card, P.coeff m * (g j ^ m * h j) =
      P.eval c * (if g j = c then h j else 0) := by
    intro j
    have e : ∑ m ∈ Finset.range S.card, P.coeff m * (g j ^ m * h j) = P.eval (g j) * h j := by
      rw [eval_eq_sum_range' hd, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    split_ifs with hj
    · rw [hj]
    · rcases eq_or_ne (h j) 0 with h0 | h0
      · simp [h0]
      · have : P.eval (g j) = 0 := by
          rw [hP, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, hS j h0⟩) (by simp)
        rw [this]; simp
  simp only [h3] at h2
  have h4 : ∀ j, dM G H i j * (P.eval c * (if g j = c then h j else 0)) =
      P.eval c * (dM G H i j * (if g j = c then h j else 0)) := fun j => by ring
  simp only [h4, ← Finset.mul_sum] at h2
  exact (mul_eq_zero.mp h2).resolve_left hne
lemma ker_deg_B92c (hP : Pair G H) (g : Fin n → ℤ)
    (hg : ∀ j j', G.degree j = G.degree j' → g j = g j') : kerM G H g := by
  have h1 := ker_sum_B92c (G := G) (H := H) (Finset.univ.image fun i => G.degree i)
    (fun b j => (if h : ∃ i, G.degree i = b then g h.choose else 0) *
      ind (fun j => G.degree j = b) j) fun b _ => ker_smul_B92c (deg_balance hP b) _
  have h2 : g = fun j => ∑ b ∈ Finset.univ.image fun i => G.degree i,
      (if h : ∃ i, G.degree i = b then g h.choose else 0) * ind (fun j => G.degree j = b) j := by
    funext j
    rw [Finset.sum_eq_single (G.degree j)]
    · have hex : ∃ i, G.degree i = G.degree j := ⟨j, rfl⟩
      rw [dite_eq_left hex]
      simp only [ind, ite_true, mul_one]
      exact hg _ _ hex.choose_spec.symm
    · intro b _ hb
      simp [ind, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ j)) h
  rw [h2]; exact h1
lemma ker_real_B92c {g : Fin n → ℤ} (hg : kerM G H g) (i : Fin n) :
    ∑ j, (dM G H i j : ℝ) * (g j : ℝ) = 0 := by exact_mod_cast hg i
noncomputable def cf_B92c (k : ℕ) (f : PowerSeries ℝ) : ℝ := PowerSeries.coeff k f
lemma cf_add_B92c (k : ℕ) (f g : PowerSeries ℝ) : cf_B92c k (f + g) = cf_B92c k f + cf_B92c k g :=
  map_add _ _ _
lemma cf0_mul_B92c (f g : PowerSeries ℝ) : cf_B92c 0 (f * g) = cf_B92c 0 f * cf_B92c 0 g := by
  simp [cf_B92c, PowerSeries.coeff_mul]
lemma cf1_mul_B92c (f g : PowerSeries ℝ) :
    cf_B92c 1 (f * g) = cf_B92c 0 f * cf_B92c 1 g + cf_B92c 1 f * cf_B92c 0 g := by
  simp [cf_B92c, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
lemma cf2_mul_B92c (f g : PowerSeries ℝ) :
    cf_B92c 2 (f * g) =
      cf_B92c 0 f * cf_B92c 2 g + cf_B92c 1 f * cf_B92c 1 g + cf_B92c 2 f * cf_B92c 0 g := by
  simp [cf_B92c, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
lemma cf0_C_B92c (c : ℝ) : cf_B92c 0 (PowerSeries.C c) = c := by simp [cf_B92c]
lemma cf1_C_B92c (c : ℝ) : cf_B92c 1 (PowerSeries.C c) = 0 := by
  simp [cf_B92c]
lemma cf2_C_B92c (c : ℝ) : cf_B92c 2 (PowerSeries.C c) = 0 := by
  simp [cf_B92c]
lemma cf0_X_B92c : cf_B92c 0 (PowerSeries.X) = 0 := by simp [cf_B92c]
lemma cf1_X_B92c : cf_B92c 1 (PowerSeries.X) = 1 := by simp [cf_B92c]
lemma cf2_X_B92c : cf_B92c 2 (PowerSeries.X) = 0 := by simp [cf_B92c, PowerSeries.coeff_X]
lemma cf_Xf_B92c (k : ℕ) (j : Fin n) : cf_B92c k (Xf G j) = (wc G (k + 1) j : ℝ) := by
  simp [cf_B92c, Xf]
lemma asym_sum_B92c {ι : Type} (s : Finset ι) (z : ι → Hyperreal) (f : ι → PowerSeries ℝ)
    (h : ∀ i ∈ s, Asym (z i) (f i)) : Asym (∑ i ∈ s, z i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using asym_C 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact asym_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
lemma asym_sub_B92c {z w : Hyperreal} {f g : PowerSeries ℝ} (hz : Asym z f) (hw : Asym w g) :
    Asym (z + ((-1 : ℝ) : Hyperreal) * w) (f + PowerSeries.C (-1) * g) :=
  asym_add hz (asym_mul (asym_C _) hw)
lemma asym_eq_B92c {z w : Hyperreal} {f g : PowerSeries ℝ} (hz : Asym z f) (hw : Asym w g)
    (e : z = w) : f = g := by
  have h := asym_sub_B92c hz hw
  rw [show z + ((-1 : ℝ) : Hyperreal) * w = 0 by rw [e]; push_cast; ring] at h
  have h1 := asym_zero h
  rw [map_neg, map_one] at h1
  linear_combination h1
lemma asym_rat_B92c (z : Hyperreal) (hz : z ∈ ratSub) (hf : 0 ≤ ArchimedeanClass.mk z) :
    ∃ f, Asym z f := by
  let F : {z : Hyperreal // z ∈ ratSub ∧ 0 ≤ ArchimedeanClass.mk z} →
      {z : Hyperreal // z ∈ ratSub ∧ 0 ≤ ArchimedeanClass.mk z} := fun w =>
    ⟨(w.1 - (ArchimedeanClass.stdPart w.1 : ℝ)) * Hyperreal.omega, ratSub_step w.1 w.2.1 w.2.2⟩
  let w : ℕ → {z : Hyperreal // z ∈ ratSub ∧ 0 ≤ ArchimedeanClass.mk z} :=
    fun k => F^[k] ⟨z, hz, hf⟩
  refine ⟨PowerSeries.mk fun k => ArchimedeanClass.stdPart (w k).1, fun N => ?_⟩
  have key : (z - ∑ j ∈ Finset.range N, ((PowerSeries.coeff j (PowerSeries.mk fun k =>
      ArchimedeanClass.stdPart (w k).1) : ℝ) : Hyperreal) * Hyperreal.epsilon ^ j)
      * Hyperreal.omega ^ N = (w N).1 := by
    simp only [PowerSeries.coeff_mk]
    induction N with
    | zero => simp [w]
    | succ N ih =>
      have e : (w (N + 1)).1 = ((w N).1 - (ArchimedeanClass.stdPart (w N).1 : ℝ)) *
          Hyperreal.omega := by
        simp only [w, Function.iterate_succ', Function.comp]
        rfl
      have h1 : Hyperreal.epsilon ^ N * Hyperreal.omega ^ N = 1 := by
        rw [← mul_pow, ← Hyperreal.inv_omega, inv_mul_cancel₀ Hyperreal.omega_ne_zero, one_pow]
      rw [e, Finset.sum_range_succ]
      linear_combination Hyperreal.omega * ih - (((ArchimedeanClass.stdPart (w N).1 : ℝ) : Hyperreal) *
        Hyperreal.omega) * h1
  rw [key]
  exact (w N).2.2
lemma M_coeff_B92c (z : Fin n → Hyperreal) (f : Fin n → PowerSeries ℝ)
    (hz : ∀ j, Asym (z j) (f j)) (h : ∀ i, ∑ j, (dM G H i j : Hyperreal) * z j = 0) (k : ℕ)
    (i : Fin n) : ∑ j, (dM G H i j : ℝ) * cf_B92c k (f j) = 0 := by
  have h1 : Asym (∑ j, ((dM G H i j : ℝ) : Hyperreal) * z j)
      (∑ j, PowerSeries.C (dM G H i j : ℝ) * f j) :=
    asym_sum_B92c _ _ _ fun j _ => asym_mul (asym_C _) (hz j)
  simp only [coe_intCast_hyper, h i] at h1
  have h2 := congrArg (PowerSeries.coeff k) (asym_zero h1)
  simpa [cf_B92c, map_sum, PowerSeries.coeff_C_mul] using h2
noncomputable def Bq_B92c (G : SimpleGraph (Fin n)) (i : Fin n) : ℤ :=
  ∑ j, aE ℤ G i j * wc G 1 j ^ 2
noncomputable def YS_B92c (G : SimpleGraph (Fin n)) (i : Fin n) : PowerSeries ℝ :=
  PowerSeries.C 2 * Xf G i + PowerSeries.C (-(wc G 1 i : ℝ)) + PowerSeries.X * (PowerSeries.X *
    ∑ j, PowerSeries.C ((aE ℤ G i j : ℤ) : ℝ) * (Xf G j * Xf G j))
lemma asym_Y_B92c (i : Fin n) : Asym (Hyperreal.omega ^ 2 * Yv G i) (YS_B92c G i) := by
  have h : Asym (((2 : ℝ) : Hyperreal) * Xv G i + ((-(wc G 1 i : ℝ) : ℝ) : Hyperreal) +
      Hyperreal.epsilon * (Hyperreal.epsilon *
        ∑ j, (((aE ℤ G i j : ℤ) : ℝ) : Hyperreal) * (Xv G j * Xv G j))) (YS_B92c G i) :=
    asym_add (asym_add (asym_mul (asym_C _) (asym_X G i)) (asym_C _))
      (asym_mul asym_eps (asym_mul asym_eps (asym_sum_B92c _ _ _ fun j _ =>
        asym_mul (asym_C _) (asym_mul (asym_X G j) (asym_X G j)))))
  convert h using 1
  rw [Yv_expand]
  simp only [coe_intCast_hyper, Hyperreal.coe_neg]
  simp only [aE_intCast, wc_one, pow_two]
  push_cast
  ring_nf
lemma cf_sum_B92c {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → PowerSeries ℝ) :
    cf_B92c k (∑ j ∈ s, f j) = ∑ j ∈ s, cf_B92c k (f j) := map_sum _ _ _
lemma cf_Y_B92c (i : Fin n) : cf_B92c 0 (YS_B92c G i) = (wc G 1 i : ℝ) ∧
    cf_B92c 1 (YS_B92c G i) = 2 * (wc G 2 i : ℝ) ∧
    cf_B92c 2 (YS_B92c G i) = 2 * (wc G 3 i : ℝ) + (Bq_B92c G i : ℝ) := by
  have h : (Bq_B92c G i : ℝ) = ∑ j, ((aE ℤ G i j : ℤ) : ℝ) * ((wc G 1 j : ℝ) * (wc G 1 j : ℝ)) := by
    simp [Bq_B92c, pow_two]
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [YS_B92c, cf_add_B92c, cf0_mul_B92c, cf1_mul_B92c, cf2_mul_B92c, cf0_C_B92c,
    cf1_C_B92c, cf2_C_B92c, cf0_X_B92c, cf1_X_B92c, cf2_X_B92c, cf_Xf_B92c, cf_sum_B92c] <;>
  ring_nf
def MK_B92c (G H : SimpleGraph (Fin n)) (z : Fin n → Hyperreal) : Prop :=
  ∀ i, ∑ j, (dM G H i j : Hyperreal) * z j = 0
lemma MK_lin_B92c {z w : Fin n → Hyperreal} (hz : MK_B92c G H z) (hw : MK_B92c G H w)
    (c : Hyperreal) : MK_B92c G H (fun j => z j + c * w j) := fun i => by
  have : ∀ j, (dM G H i j : Hyperreal) * (z j + c * w j) =
      (dM G H i j : Hyperreal) * z j + c * ((dM G H i j : Hyperreal) * w j) := fun j => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hz i, hw i, mul_zero, add_zero]
def RK_B92c (G H : SimpleGraph (Fin n)) (z : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, (dM G H i j : ℝ) * z j = 0
lemma RK_lin_B92c {z w : Fin n → ℝ} (hz : RK_B92c G H z) (hw : RK_B92c G H w)
    (c : ℝ) : RK_B92c G H (fun j => z j + c * w j) := fun i => by
  have : ∀ j, (dM G H i j : ℝ) * (z j + c * w j) =
      (dM G H i j : ℝ) * z j + c * ((dM G H i j : ℝ) * w j) := fun j => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hz i, hw i, mul_zero, add_zero]
lemma pow_MK_B92c (hP : Pair G H) (hρ : PoleData G H ρ) (a : ℕ) (ha : a < 5) :
    MK_B92c G H (fun j => Xv G j ^ a) := fun i => by
  have hi : i ∈ chg G H := by rw [(narrow15 hP hρ).1]; exact Finset.mem_univ i
  obtain ⟨-, -, -, -, -, -, h, -⟩ := (row_data_X hP hρ i hi).1
  exact h a (lt_of_lt_of_le ha (p_s_ge hP hρ).1)
lemma order_two_B92c (hP : Pair G H) (hρ : PoleData G H ρ) :
    RK_B92c G H (fun j => (Bq_B92c G j : ℝ)) ∧
    RK_B92c G H (fun j => (wc G 1 j : ℝ) * Bq_B92c G j + 1 / 2 * (wc G 2 j : ℝ) ^ 2) ∧
    RK_B92c G H (fun j => (wc G 1 j : ℝ) ^ 2 * Bq_B92c G j +
      (wc G 1 j : ℝ) * (wc G 2 j : ℝ) ^ 2) := by
  obtain ⟨α, β, γ, τ, -, -, -, -, -, h17⟩ := pole17 hP hρ
  have hV : MK_B92c G H (fun j => (Xv G j - Rr ρ)⁻¹) := (R_spec hP hρ).2.2
  have h0 := pow_MK_B92c hP hρ 0 (by norm_num)
  have h1 := pow_MK_B92c hP hρ 1 (by norm_num)
  have h2 := pow_MK_B92c hP hρ 2 (by norm_num)
  have h3 := pow_MK_B92c hP hρ 3 (by norm_num)
  have h4 := pow_MK_B92c hP hρ 4 (by norm_num)
  have hz : MK_B92c G H (fun _ => 0) := fun i => by simp
  have hne : ∀ j, Xv G j - Rr ρ ≠ 0 := fun j => sub_ne_zero.mpr (h17 j).1
  have y0 : MK_B92c G H (fun j => Hyperreal.omega ^ 2 * Yv G j) := by
    convert MK_lin_B92c (MK_lin_B92c (MK_lin_B92c (MK_lin_B92c hz h2 α) h1 β) h0 γ) hV τ using 2
      with j
    rw [(h17 j).2, div_eq_mul_inv]; ring
  have y1 : MK_B92c G H (fun j => Xv G j * (Hyperreal.omega ^ 2 * Yv G j)) := by
    convert MK_lin_B92c (MK_lin_B92c (MK_lin_B92c (MK_lin_B92c (MK_lin_B92c hz h3 α) h2 β) h1 γ)
      h0 τ) hV (τ * Rr ρ) using 2 with j
    rw [(h17 j).2]
    have := hne j
    field_simp
    ring
  have y2 : MK_B92c G H (fun j => Xv G j * (Xv G j * (Hyperreal.omega ^ 2 * Yv G j))) := by
    convert MK_lin_B92c (MK_lin_B92c (MK_lin_B92c (MK_lin_B92c (MK_lin_B92c (MK_lin_B92c hz h4 α)
      h3 β) h2 γ) h1 τ) h0 (τ * Rr ρ)) hV (τ * Rr ρ ^ 2) using 2 with j
    rw [(h17 j).2]
    have := hne j
    field_simp
    ring
  have e0 : RK_B92c G H _ := M_coeff_B92c _ _ (fun j => asym_Y_B92c j) y0 2
  have e1 : RK_B92c G H _ :=
    M_coeff_B92c _ _ (fun j => asym_mul (asym_X G j) (asym_Y_B92c j)) y1 2
  have e2 : RK_B92c G H _ := M_coeff_B92c _ _
    (fun j => asym_mul (asym_X G j) (asym_mul (asym_X G j) (asym_Y_B92c j))) y2 2
  have p1 : RK_B92c G H _ := M_coeff_B92c _ _ (fun j => asym_X G j)
    (by simpa [MK_B92c] using h1) 2
  have p2 : RK_B92c G H _ := M_coeff_B92c _ _ (fun j => asym_mul (asym_X G j) (asym_X G j))
    (by simpa [MK_B92c, pow_two] using h2) 2
  have p3 : RK_B92c G H _ := M_coeff_B92c _ _
    (fun j => asym_mul (asym_X G j) (asym_mul (asym_X G j) (asym_X G j)))
    (by simpa [MK_B92c, pow_succ, mul_assoc] using h3) 2
  simp only [cf0_mul_B92c, cf1_mul_B92c, cf2_mul_B92c, cf_Xf_B92c, (cf_Y_B92c _).1,
    (cf_Y_B92c _).2.1, (cf_Y_B92c _).2.2, Nat.reduceAdd] at e0 e1 e2 p1 p2 p3
  refine ⟨?_, ?_, ?_⟩
  · convert RK_lin_B92c e0 p1 (-2) using 2 with j; ring
  · convert RK_lin_B92c e1 p2 (-3 / 2) using 2 with j; ring
  · convert RK_lin_B92c e2 p3 (-4 / 3) using 2 with j; ring
lemma fin_sub_B92c {z w : Hyperreal} (hz : 0 ≤ ArchimedeanClass.mk z)
    (hw : 0 ≤ ArchimedeanClass.mk w) : 0 ≤ ArchimedeanClass.mk (z - w) :=
  (le_min hz hw).trans (ArchimedeanClass.min_le_mk_sub z w)
lemma fin_mul_B92c {z w : Hyperreal} (hz : 0 ≤ ArchimedeanClass.mk z)
    (hw : 0 ≤ ArchimedeanClass.mk w) : 0 ≤ ArchimedeanClass.mk (z * w) := by
  rw [ArchimedeanClass.mk_mul]; exact add_nonneg hz hw
lemma unit_B92c {z : Hyperreal} {f : PowerSeries ℝ} (h : Asym z f) (h0 : cf_B92c 0 f ≠ 0) :
    ArchimedeanClass.mk z = 0 := by
  by_contra hne
  have h1 := ArchimedeanClass.stdPart_eq_zero.mpr hne
  rw [(asym_st h).2] at h1
  exact h0 (by simpa [cf_B92c] using h1)
lemma fin_of_mul_B92c {z w : Hyperreal} (h : 0 ≤ ArchimedeanClass.mk (z * w))
    (hw : ArchimedeanClass.mk w = 0) : 0 ≤ ArchimedeanClass.mk z := by
  rwa [ArchimedeanClass.mk_mul, hw, add_zero] at h
lemma asym_shift_B92c {z : Hyperreal} {f : PowerSeries ℝ} (h : Asym z f) (h0 : cf_B92c 0 f = 0) :
    Asym (z * Hyperreal.omega) (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f) := by
  intro N
  have h1 := h (N + 1)
  have hw : Hyperreal.epsilon * Hyperreal.omega = 1 := by
    rw [← Hyperreal.inv_omega, inv_mul_cancel₀ Hyperreal.omega_ne_zero]
  have h0' : PowerSeries.coeff 0 f = 0 := h0
  rw [Finset.sum_range_succ', h0'] at h1
  convert h1 using 2
  simp only [PowerSeries.coeff_mk, Hyperreal.coe_zero, zero_mul, add_zero, pow_succ _ N]
  have : ∑ j ∈ Finset.range N, ((PowerSeries.coeff (j + 1) f : ℝ) : Hyperreal) *
      (Hyperreal.epsilon ^ j * Hyperreal.epsilon) = (∑ j ∈ Finset.range N,
        ((PowerSeries.coeff (j + 1) f : ℝ) : Hyperreal) * Hyperreal.epsilon ^ j) *
          Hyperreal.epsilon := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [pow_succ]
  rw [this]
  linear_combination (Hyperreal.omega ^ N * ∑ j ∈ Finset.range N,
    ((PowerSeries.coeff (j + 1) f : ℝ) : Hyperreal) * Hyperreal.epsilon ^ j) * hw
lemma quad_fin_B92c (t2 t1 t0 a b c : Hyperreal) (ha : 0 ≤ ArchimedeanClass.mk a)
    (hb : 0 ≤ ArchimedeanClass.mk b) (_ : 0 ≤ ArchimedeanClass.mk c)
    (hab : ArchimedeanClass.mk (a - b) = 0) (hac : ArchimedeanClass.mk (a - c) = 0)
    (hbc : ArchimedeanClass.mk (b - c) = 0)
    (va : 0 ≤ ArchimedeanClass.mk (t2 * a ^ 2 + t1 * a + t0))
    (vb : 0 ≤ ArchimedeanClass.mk (t2 * b ^ 2 + t1 * b + t0))
    (vc : 0 ≤ ArchimedeanClass.mk (t2 * c ^ 2 + t1 * c + t0)) :
    0 ≤ ArchimedeanClass.mk t2 ∧ 0 ≤ ArchimedeanClass.mk t1 ∧ 0 ≤ ArchimedeanClass.mk t0 := by
  have dab : 0 ≤ ArchimedeanClass.mk (t2 * (a + b) + t1) := by
    refine fin_of_mul_B92c (w := a - b) ?_ hab
    convert fin_sub_B92c va vb using 2; ring
  have dac : 0 ≤ ArchimedeanClass.mk (t2 * (a + c) + t1) := by
    refine fin_of_mul_B92c (w := a - c) ?_ hac
    convert fin_sub_B92c va vc using 2; ring
  have h2 : 0 ≤ ArchimedeanClass.mk t2 := by
    refine fin_of_mul_B92c (w := b - c) ?_ hbc
    convert fin_sub_B92c dab dac using 2; ring
  have h1 : 0 ≤ ArchimedeanClass.mk t1 := by
    convert fin_sub_B92c (fin_sub_B92c dab (fin_mul_B92c h2 ha)) (fin_mul_B92c h2 hb) using 2; ring
  refine ⟨h2, h1, ?_⟩
  convert fin_sub_B92c (fin_sub_B92c va (fin_mul_B92c h2 (fin_mul_B92c ha ha)))
    (fin_mul_B92c h1 ha) using 2; ring
lemma X_rat_B92c (i : Fin n) : Xv G i ∈ ratSub :=
  sub_mem (mul_mem (pow_mem omega_mem_ratSub 2) (xs_mem_ratSub G i)) omega_mem_ratSub
lemma quad21_B92c (hP : Pair G H) (hρ : PoleData G H ρ) (a e b c : Fin n)
    (hR : ArchimedeanClass.stdPart (Rr ρ) = (wc G 1 b : ℝ)) (he : wc G 1 e = wc G 1 a)
    (hl : wc G 2 e ≠ wc G 2 a) (hab : wc G 1 a ≠ wc G 1 b) (hac : wc G 1 a ≠ wc G 1 c)
    (hbc : wc G 1 b ≠ wc G 1 c) :
    ∃ β γ : ℝ, ∀ j, wc G 1 j = wc G 1 a → (Bq_B92c G j : ℝ) =
      (wc G 2 j : ℝ) ^ 2 / ((wc G 1 a : ℝ) - wc G 1 c) + β * wc G 2 j + γ := by
  obtain ⟨α, β, γ, τ, mα, mβ, mγ, mτ, -, h17⟩ := pole17 hP hρ
  obtain ⟨mR, fR, -⟩ := R_spec hP hρ
  have hw : Hyperreal.epsilon * Hyperreal.omega = 1 := by
    rw [← Hyperreal.inv_omega, inv_mul_cancel₀ Hyperreal.omega_ne_zero]
  set Xa := Xv G a with hXa
  set Xb := Xv G b with hXb
  set Xc := Xv G c with hXc
  have mXa : Xa ∈ ratSub := X_rat_B92c a
  have mXb : Xb ∈ ratSub := X_rat_B92c b
  have mXc : Xc ∈ ratSub := X_rat_B92c c
  have mw := omega_mem_ratSub
  set t2 := (β - Rr ρ * α - 1 + α * (Xa + Xb + Xc)) * Hyperreal.omega with ht2
  set t1 := (γ - Rr ρ * β + Rr ρ - α * (Xa * Xb + Xa * Xc + Xb * Xc)) * Hyperreal.omega with ht1
  set t0 := (τ - Rr ρ * γ + α * (Xa * Xb * Xc)) * Hyperreal.omega with ht0
  have m2 : t2 ∈ ratSub := mul_mem (add_mem (sub_mem (sub_mem mβ (mul_mem mR mα)) (one_mem _))
    (mul_mem mα (add_mem (add_mem mXa mXb) mXc))) mw
  have m1 : t1 ∈ ratSub := mul_mem (sub_mem (add_mem (sub_mem mγ (mul_mem mR mβ)) mR)
    (mul_mem mα (add_mem (add_mem (mul_mem mXa mXb) (mul_mem mXa mXc)) (mul_mem mXb mXc)))) mw
  have m0 : t0 ∈ ratSub := mul_mem (add_mem (sub_mem mτ (mul_mem mR mγ))
    (mul_mem mα (mul_mem (mul_mem mXa mXb) mXc))) mw
  have key : ∀ j, (Hyperreal.omega ^ 2 * Yv G j - Xv G j) * (Xv G j - Rr ρ) =
      α * ((Xv G j - Xa) * ((Xv G j - Xb) * (Xv G j - Xc))) +
        Hyperreal.epsilon * (t2 * (Xv G j * Xv G j) + t1 * Xv G j + t0) := by
    intro j
    have hne : Xv G j - Rr ρ ≠ 0 := sub_ne_zero.mpr (h17 j).1
    have h1 : (Hyperreal.omega ^ 2 * Yv G j - Xv G j) * (Xv G j - Rr ρ) =
        (α * Xv G j ^ 2 + β * Xv G j + γ - Xv G j) * (Xv G j - Rr ρ) + τ := by
      rw [(h17 j).2]; field_simp; ring
    rw [h1, ht2, ht1, ht0]
    linear_combination (-((β - Rr ρ * α - 1 + α * (Xa + Xb + Xc)) * Xv G j ^ 2 +
      (γ - Rr ρ * β + Rr ρ - α * (Xa * Xb + Xa * Xc + Xb * Xc)) * Xv G j +
      (τ - Rr ρ * γ + α * (Xa * Xb * Xc)))) * hw
  have fX : ∀ j, 0 ≤ ArchimedeanClass.mk (Xv G j) := fun j => (asym_st (asym_X G j)).1
  have aD : ∀ j k, Asym (Xv G j - Xv G k) (Xf G j + PowerSeries.C (-1) * Xf G k) := by
    intro j k
    convert asym_sub_B92c (asym_X G j) (asym_X G k) using 1
    push_cast; ring
  have aY : ∀ j, Asym (Hyperreal.omega ^ 2 * Yv G j - Xv G j)
      (YS_B92c G j + PowerSeries.C (-1) * Xf G j) := by
    intro j
    convert asym_sub_B92c (asym_Y_B92c j) (asym_X G j) using 1
    push_cast; ring
  have unitD : ∀ j k, wc G 1 j ≠ wc G 1 k → ArchimedeanClass.mk (Xv G j - Xv G k) = 0 := by
    intro j k hjk
    refine unit_B92c (aD j k) ?_
    simp only [cf_add_B92c, cf0_mul_B92c, cf0_C_B92c, cf_Xf_B92c, zero_add]
    have : (wc G 1 j : ℝ) ≠ wc G 1 k := by exact_mod_cast hjk
    intro h; exact this (by linarith)
  have fs : ∀ j, 0 ≤ ArchimedeanClass.mk
      (((Hyperreal.omega ^ 2 * Yv G j - Xv G j) * (Xv G j - Rr ρ)) * Hyperreal.omega) := by
    intro j
    have h1 := (asym_st (asym_shift_B92c (aY j) (by
      simp only [cf_add_B92c, cf0_mul_B92c, cf0_C_B92c, cf_Xf_B92c, (cf_Y_B92c _).1, zero_add]
      ring))).1
    convert fin_mul_B92c h1 (fin_sub_B92c (fX j) fR) using 2; ring
  have val : ∀ j, t2 * Xv G j ^ 2 + t1 * Xv G j + t0 =
      (((Hyperreal.omega ^ 2 * Yv G j - Xv G j) * (Xv G j - Rr ρ)) * Hyperreal.omega) -
        α * ((Xv G j - Xa) * Hyperreal.omega * ((Xv G j - Xb) * (Xv G j - Xc))) := by
    intro j
    rw [key j]
    linear_combination (-(t2 * Xv G j ^ 2 + t1 * Xv G j + t0)) * hw
  obtain ⟨f2, f1, f0⟩ := quad_fin_B92c t2 t1 t0 Xa Xb Xc (fX a) (fX b) (fX c)
    (unitD a b hab) (unitD a c hac) (unitD b c hbc)
    (by rw [val a]; simpa [hXa] using fs a) (by rw [val b]; simpa [hXb] using fs b)
    (by rw [val c]; simpa [hXc] using fs c)
  have fα : 0 ≤ ArchimedeanClass.mk α := by
    have u1 : ArchimedeanClass.mk ((Xv G e - Xa) * Hyperreal.omega) = 0 := by
      have he' : (wc G 1 e : ℝ) = wc G 1 a := by exact_mod_cast he
      refine unit_B92c (asym_shift_B92c (aD e a) ?_) ?_
      · simp only [cf_add_B92c, cf0_mul_B92c, cf0_C_B92c, cf_Xf_B92c, zero_add, he']; ring
      · have h1 : cf_B92c 1 (Xf G e + PowerSeries.C (-1) * Xf G a) ≠ 0 := by
          simp only [cf_add_B92c, cf1_mul_B92c, cf0_C_B92c, cf1_C_B92c, cf_Xf_B92c, Nat.reduceAdd]
          have : (wc G 2 e : ℝ) ≠ wc G 2 a := by exact_mod_cast hl
          intro h; exact this (by linarith)
        simpa [cf_B92c] using h1
    refine fin_of_mul_B92c
      (w := (Xv G e - Xa) * Hyperreal.omega * ((Xv G e - Xb) * (Xv G e - Xc))) ?_ ?_
    · have h1 := val e
      have h2 : α * ((Xv G e - Xa) * Hyperreal.omega * ((Xv G e - Xb) * (Xv G e - Xc))) =
          (((Hyperreal.omega ^ 2 * Yv G e - Xv G e) * (Xv G e - Rr ρ)) * Hyperreal.omega) -
          t2 * (Xv G e * Xv G e) - t1 * Xv G e - t0 := by linear_combination h1
      rw [h2]
      exact fin_sub_B92c (fin_sub_B92c (fin_sub_B92c (fs e)
        (fin_mul_B92c f2 (fin_mul_B92c (fX e) (fX e)))) (fin_mul_B92c f1 (fX e))) f0
    · rw [ArchimedeanClass.mk_mul, u1, ArchimedeanClass.mk_mul,
        unitD e b (by rw [he]; exact hab), unitD e c (by rw [he]; exact hac)]; simp
  obtain ⟨A, hA⟩ := asym_rat_B92c α mα fα
  obtain ⟨R, hRs⟩ := asym_rat_B92c _ mR fR
  obtain ⟨T2, hT2⟩ := asym_rat_B92c _ m2 f2
  obtain ⟨T1, hT1⟩ := asym_rat_B92c _ m1 f1
  obtain ⟨T0, hT0⟩ := asym_rat_B92c _ m0 f0
  have hR0 : cf_B92c 0 R = wc G 1 b := by
    rw [← hR, (asym_st hRs).2]; simp [cf_B92c]
  have ser : ∀ j, (YS_B92c G j + PowerSeries.C (-1) * Xf G j) * (Xf G j + PowerSeries.C (-1) * R) =
      A * ((Xf G j + PowerSeries.C (-1) * Xf G a) * ((Xf G j + PowerSeries.C (-1) * Xf G b) *
        (Xf G j + PowerSeries.C (-1) * Xf G c))) +
      PowerSeries.X * (T2 * (Xf G j * Xf G j) + T1 * Xf G j + T0) := by
    intro j
    have h1 : Asym (Xv G j - Rr ρ) (Xf G j + PowerSeries.C (-1) * R) := by
      convert asym_sub_B92c (asym_X G j) hRs using 1
      push_cast; ring
    exact asym_eq_B92c (asym_mul (aY j) h1)
      (asym_add (asym_mul hA (asym_mul (aD j a) (asym_mul (aD j b) (aD j c))))
        (asym_mul asym_eps (asym_add (asym_add (asym_mul hT2 (asym_mul (asym_X G j) (asym_X G j)))
          (asym_mul hT1 (asym_X G j))) hT0))) (key j)
  have hp : (wc G 1 a : ℝ) - wc G 1 b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hq : (wc G 1 a : ℝ) - wc G 1 c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hac)
  have c1 : ∀ j, wc G 1 j = wc G 1 a → _ := fun j (hj : wc G 1 j = wc G 1 a) => by
    have h := congrArg (cf_B92c 1) (ser j)
    have hj' : (wc G 1 j : ℝ) = wc G 1 a := by exact_mod_cast hj
    simp only [cf_add_B92c, cf0_mul_B92c, cf1_mul_B92c, cf0_C_B92c, cf1_C_B92c, cf0_X_B92c,
      cf1_X_B92c, cf_Xf_B92c, (cf_Y_B92c _).1, (cf_Y_B92c _).2.1, Nat.reduceAdd, zero_add, hR0,
      hj'] at h
    exact h
  have c2 : ∀ j, wc G 1 j = wc G 1 a → _ := fun j (hj : wc G 1 j = wc G 1 a) => by
    have h := congrArg (cf_B92c 2) (ser j)
    have hj' : (wc G 1 j : ℝ) = wc G 1 a := by exact_mod_cast hj
    simp only [cf_add_B92c, cf0_mul_B92c, cf1_mul_B92c, cf2_mul_B92c, cf0_C_B92c, cf1_C_B92c,
      cf2_C_B92c, cf0_X_B92c, cf1_X_B92c, cf2_X_B92c, cf_Xf_B92c, (cf_Y_B92c _).1,
      (cf_Y_B92c _).2.1, (cf_Y_B92c _).2.2, Nat.reduceAdd, zero_add, hR0, hj'] at h
    exact h
  have hA0 : cf_B92c 0 A = 1 / ((wc G 1 a : ℝ) - wc G 1 c) := by
    have h1 := c1 a rfl
    have h2 := c1 e he
    have hle : (wc G 2 e : ℝ) - wc G 2 a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl)
    have h3 : ((wc G 2 e : ℝ) - wc G 2 a) * ((wc G 1 a : ℝ) - wc G 1 b) *
        (cf_B92c 0 A * ((wc G 1 a : ℝ) - wc G 1 c) - 1) = 0 := by
      linear_combination h1 - h2
    have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hle hp)
    rw [eq_div_iff hq]; linarith
  have hA0' : cf_B92c 0 A * ((wc G 1 a : ℝ) - wc G 1 c) = 1 := by
    rw [hA0, one_div, inv_mul_cancel₀ hq]
  set p := (wc G 1 a : ℝ) - wc G 1 b with hpd
  set q := (wc G 1 a : ℝ) - wc G 1 c with hqd
  refine ⟨(cf_B92c 1 R + cf_B92c 1 A * p * q -
      cf_B92c 0 A * ((wc G 2 a + wc G 2 b) * q + p * (wc G 2 a + wc G 2 c)) +
      2 * wc G 1 a * cf_B92c 0 T2 + cf_B92c 0 T1) / p,
    (-(wc G 3 a : ℝ) * p - cf_B92c 1 A * wc G 2 a * p * q +
      cf_B92c 0 A * (wc G 2 a * wc G 2 b * q + p * wc G 2 a * wc G 2 c) +
      cf_B92c 1 T2 * wc G 1 a ^ 2 + cf_B92c 1 T1 * wc G 1 a + cf_B92c 1 T0) / p, fun j hj => ?_⟩
  have h := c2 j hj
  have h5 : (wc G 2 j : ℝ) ^ 2 / q = cf_B92c 0 A * wc G 2 j ^ 2 := by rw [hA0]; ring
  rw [h5, div_mul_eq_mul_div, add_assoc, ← add_div, ← sub_eq_iff_eq_add', eq_div_iff hp]
  rw [hpd, hqd] at *
  linear_combination h + ((wc G 1 a - wc G 1 b : ℝ) * (wc G 3 j - wc G 3 a) +
    (wc G 2 j : ℝ) ^ 2) * hA0'
lemma degs_B92c (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (hD : (dS G H).card = 3) (i0 : Fin n)
    (h0 : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i0 : ℝ)) :
    ∃ l h, G.degree l < G.degree i0 ∧ G.degree i0 < G.degree h ∧ G.degree h ≤ G.degree l + 3 ∧
      ∀ j, G.degree j = G.degree l ∨ G.degree j = G.degree i0 ∨ G.degree j = G.degree h := by
  have h15 := narrow15 hP hρ
  have hq := q_le hP hρ
  obtain ⟨-, h | ⟨-, ⟨l, hl⟩, h, hh⟩⟩ := sec9_open hP hρ hL h9 i0 h0
  · omega
  refine ⟨l, h, hl, hh, ?_, fun j => ?_⟩
  · have h1 := (h15.2.2.2.1 l).1
    have h2 := (h15.2.2.2.1 h).2
    have h3 := h15.2.2.1
    omega
  · have mem : ∀ k, G.degree k ∈ dS G H := fun k =>
      Finset.mem_image_of_mem _ (by rw [h15.1]; exact Finset.mem_univ k)
    have hsub : ({G.degree l, G.degree i0, G.degree h} : Finset ℕ) ⊆ dS G H := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem _
    have hc : ({G.degree l, G.degree i0, G.degree h} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hl.ne, (hl.trans hh).ne, hh.ne, rfl⟩
    have he := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hj := mem j
    rw [← he] at hj
    simpa using hj
noncomputable def nd_B92c (G : SimpleGraph (Fin n)) (b : ℤ) (i : Fin n) : ℤ :=
  nb G (Finset.univ.filter fun j => wc G 1 j = b) i
lemma count_B92c (x y z : ℤ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hall : ∀ j, wc G 1 j = x ∨ wc G 1 j = y ∨ wc G 1 j = z) (φ : ℤ → ℤ) (i : Fin n) :
    ∑ j, aE ℤ G i j * φ (wc G 1 j) =
      φ x * nd_B92c G x i + φ y * nd_B92c G y i + φ z * nd_B92c G z i := by
  simp only [nd_B92c, nb, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hall j with h | h | h <;> rw [h]
  · simp [hxy, hxz, mul_comm]
  · simp [hxy.symm, hyz, mul_comm]
  · simp [hxz.symm, hyz.symm, mul_comm]
lemma spread_B92c (hP : Pair G H) (hρ : PoleData G H ρ) (b : ℤ) (i i' : Fin n)
    (hd : wc G 1 i = wc G 1 i') : |nd_B92c G b i - nd_B92c G b i'| ≤ 2 := by
  have hd' : G.degree i = G.degree i' := by rw [wc_one, wc_one] at hd; exact_mod_cast hd
  have hk : kerM G H (ind fun j => wc G 1 j = b) := ker_deg_B92c hP _ fun j j' h => by
    simp only [ind, wc_one, h]
  have h1 := spread16 hP hρ (fun j => wc G 1 j = b) hk i i' hd' (by rw [hd])
  have h15 := narrow15 hP hρ
  have hq := q_le hP hρ
  have h3 := h15.2.2.1
  have h4 : 2 * |nd_B92c G b i - nd_B92c G b i'| ≤
      (n : ℤ) + 3 - 2 * pIdx G H - 2 * sIdx G H ρ := by
    unfold nd_B92c; convert h1
  omega
lemma ker_of_real_B92c {g : Fin n → ℤ} (hg : RK_B92c G H (fun j => (g j : ℝ))) :
    kerM G H g := fun i => by
  have h := hg i
  beta_reduce at h
  exact_mod_cast h
lemma second_B92c (hP : Pair G H) (hρ : PoleData G H ρ) (a e b c : Fin n)
    (hR : ArchimedeanClass.stdPart (Rr ρ) = (wc G 1 b : ℝ)) (he : wc G 1 e = wc G 1 a)
    (hl : wc G 2 e ≠ wc G 2 a) (hab : wc G 1 a ≠ wc G 1 b) (hac : wc G 1 a ≠ wc G 1 c)
    (hbc : wc G 1 b ≠ wc G 1 c)
    (hall : ∀ j, wc G 1 j = wc G 1 a ∨ wc G 1 j = wc G 1 b ∨ wc G 1 j = wc G 1 c)
    (hsc : 3 * (wc G 1 a - wc G 1 b) + (wc G 1 a - wc G 1 c) ≠ 0)
    (hoth : ∀ j j', wc G 1 j ≠ wc G 1 a → wc G 1 j' = wc G 1 j → wc G 2 j' = wc G 2 j)
    (h1 : kerM G H (fun j => if wc G 1 j = wc G 1 a then wc G 2 j else 0)) :
    kerM G H (fun j => if wc G 1 j = wc G 1 a then wc G 2 j ^ 2 else 0) := by
  obtain ⟨β, γ, h21⟩ := quad21_B92c hP hρ a e b c hR he hl hab hac hbc
  obtain ⟨m0, m1, m2⟩ := order_two_B92c hP hρ
  set v : ℤ := wc G 1 a with hv
  set u : ℤ := wc G 1 b with hu
  set w : ℤ := wc G 1 c with hw
  have hq : (v : ℝ) - w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hac)
  have hdeg : ∀ g : Fin n → ℤ, (∀ j j', wc G 1 j = wc G 1 j' → g j = g j') →
      RK_B92c G H (fun j => (g j : ℝ)) := fun g hg =>
    ker_real_B92c (ker_deg_B92c hP g fun j j' h => hg j j' (by rw [wc_one, wc_one, h]))
  have hI := hdeg (fun j => if wc G 1 j = v then 1 else 0) (fun j j' h => by rw [h])
  have hg' := hdeg (fun j => if wc G 1 j = v then 0 else (2 * wc G 1 j - u - w) * wc G 2 j ^ 2)
    (fun j j' h => by
      by_cases hj : wc G 1 j' = v
      · simp [h, hj]
      · simp only [h, hj, ite_false]; rw [hoth j' j hj h])
  have hL1 : RK_B92c G H (fun j => ((if wc G 1 j = v then wc G 2 j else 0 : ℤ) : ℝ)) :=
    ker_real_B92c h1
  set K : ℝ := ((v : ℝ) - u) * (v - w) with hK
  have hz : RK_B92c G H (fun _ => 0) := fun i => by simp
  have tot := RK_lin_B92c (RK_lin_B92c (RK_lin_B92c (RK_lin_B92c (RK_lin_B92c (RK_lin_B92c hz
    m2 2) m1 (-2 * (u + w))) m0 (2 * u * w)) hg' (-1)) hL1 (-2 * K * β)) hI (-2 * K * γ)
  have hs : 3 * ((v : ℝ) - u) + (v - w) ≠ 0 := by exact_mod_cast hsc
  have fin := RK_lin_B92c hz tot (1 / (3 * ((v : ℝ) - u) + (v - w)))
  refine ker_of_real_B92c ?_
  convert fin using 2 with j
  rw [zero_add, eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hs]
  rcases hall j with h | h | h
  · have h2 := h21 j h
    simp only [h, ite_true]
    have h3 : (Bq_B92c G j : ℝ) * (v - w) =
        (wc G 2 j : ℝ) ^ 2 + (β * wc G 2 j + γ) * (v - w) := by
      rw [h2]; field_simp; ring
    push_cast
    rw [hK]
    linear_combination 2 * ((v : ℝ) - u) * h3
  · simp only [h, hab.symm, ite_false]
    push_cast; ring
  · simp only [h, hac.symm, ite_false]
    push_cast; ring
theorem sec9_outer (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (hD : (dS G H).card = 3) (i i' : Fin n)
    (hi : ArchimedeanClass.stdPart (Rr ρ) ≠ (G.degree i : ℝ))
    (hd : G.degree i' = G.degree i) (hne : wc G 2 i ≠ wc G 2 i')
    (hoth : ∀ j j', G.degree j ≠ G.degree i → G.degree j' = G.degree j →
      wc G 2 j' = wc G 2 j) : False := by
  obtain ⟨b, hb⟩ := R0_degree hP hρ hL
  obtain ⟨l, h, hlb, hbh, hlh, hdeg⟩ := degs_B92c hP hρ hL h9 hD b hb
  have hib : G.degree i ≠ G.degree b := fun e => hi (by rw [hb, e])
  obtain ⟨c, hc⟩ : ∃ c, (∀ j, G.degree j = G.degree i ∨ G.degree j = G.degree b ∨
      G.degree j = G.degree c) ∧
      ((G.degree i < G.degree b ∧ G.degree b < G.degree c ∧ G.degree c ≤ G.degree i + 3) ∨
        (G.degree c < G.degree b ∧ G.degree b < G.degree i ∧ G.degree i ≤ G.degree c + 3)) := by
    rcases hdeg i with e | e | e
    · exact ⟨h, fun j => by have := hdeg j; omega, Or.inl (by omega)⟩
    · exact absurd e hib
    · exact ⟨l, fun j => by have := hdeg j; omega, Or.inr (by omega)⟩
  obtain ⟨hall', hord'⟩ := hc
  have hall : ∀ j, wc G 1 j = wc G 1 i ∨ wc G 1 j = wc G 1 b ∨ wc G 1 j = wc G 1 c := by
    intro j; simp only [wc_one]; exact_mod_cast hall' j
  have hord : (wc G 1 i < wc G 1 b ∧ wc G 1 b < wc G 1 c ∧ wc G 1 c ≤ wc G 1 i + 3) ∨
      (wc G 1 c < wc G 1 b ∧ wc G 1 b < wc G 1 i ∧ wc G 1 i ≤ wc G 1 c + 3) := by
    simp only [wc_one]; exact_mod_cast hord'
  have hR : ArchimedeanClass.stdPart (Rr ρ) = (wc G 1 b : ℝ) := by
    rw [hb, wc_one]; simp
  have hdw : wc G 1 i' = wc G 1 i := by rw [wc_one, wc_one, hd]
  have hothw : ∀ j j', wc G 1 j ≠ wc G 1 i → wc G 1 j' = wc G 1 j → wc G 2 j' = wc G 2 j := by
    intro j j' h1 h2
    rw [wc_one, wc_one] at h1 h2
    exact hoth j j' (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hab : wc G 1 i ≠ wc G 1 b := by omega
  have hac : wc G 1 i ≠ wc G 1 c := by omega
  have hbc : wc G 1 b ≠ wc G 1 c := by omega
  have cnt := fun φ j => count_B92c (G := G) _ _ _ hab hac hbc hall φ j
  have n0 : ∀ j, wc G 1 j = nd_B92c G (wc G 1 i) j + nd_B92c G (wc G 1 b) j +
      nd_B92c G (wc G 1 c) j := fun j => by
    have := cnt (fun _ => 1) j
    simp only [one_mul] at this
    rw [← this]; rfl
  have n1 : ∀ j, wc G 2 j = wc G 1 i * nd_B92c G (wc G 1 i) j + wc G 1 b * nd_B92c G (wc G 1 b) j +
      wc G 1 c * nd_B92c G (wc G 1 c) j := fun j => cnt (fun x => x) j
  have n2 : ∀ j, Bq_B92c G j = wc G 1 i ^ 2 * nd_B92c G (wc G 1 i) j +
      wc G 1 b ^ 2 * nd_B92c G (wc G 1 b) j + wc G 1 c ^ 2 * nd_B92c G (wc G 1 c) j :=
    fun j => cnt (fun x => x ^ 2) j
  have sp := fun x j k (hjk : wc G 1 j = wc G 1 k) => abs_le.mp (spread_B92c hP hρ x j k hjk)
  obtain ⟨β, γ, h21⟩ := quad21_B92c hP hρ i i' b c hR hdw hne.symm hab hac hbc
  have hq : (wc G 1 i : ℝ) - wc G 1 c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hac)
  set T : Finset ℤ := (Finset.univ.filter fun j => wc G 1 j = wc G 1 i).image (wc G 2) with hT
  have hT3 : T.card ≤ 3 := by
    refine levels_B92c T |wc G 1 c - wc G 1 i| ?_ ?_ ?_
    · rcases hord with h | h
      · rw [abs_of_pos (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    · intro x hx y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      have hj' := (Finset.mem_filter.mp hj).2
      have hk' := (Finset.mem_filter.mp hk).2
      have s1 := sp (wc G 1 i) j k (by omega)
      have s2 := sp (wc G 1 c) j k (by omega)
      have e : wc G 2 j - wc G 2 k = (wc G 1 i - wc G 1 b) *
          (nd_B92c G (wc G 1 i) j - nd_B92c G (wc G 1 i) k) + (wc G 1 c - wc G 1 b) *
          (nd_B92c G (wc G 1 c) j - nd_B92c G (wc G 1 c) k) := by
        rw [n1 j, n1 k]
        linear_combination wc G 1 b * (n0 k - n0 j + hj' - hk')
      rw [e]
      rcases hord with h | h
      · rw [abs_of_pos (by omega)]; nlinarith
      · rw [abs_of_neg (by omega)]; nlinarith
    · intro x hx y hy z hz _ _ _
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
      have cw : ∀ j, wc G 1 j = wc G 1 i → (wc G 2 j : ℝ) ^ 2 =
          ((wc G 1 i : ℝ) - wc G 1 c) * (nd_B92c G (wc G 1 c) j *
            ((wc G 1 c - wc G 1 b) * (wc G 1 c - wc G 1 i)) +
            (wc G 1 b + wc G 1 i - β) * wc G 2 j - wc G 1 b * wc G 1 i * wc G 1 i - γ) := by
        intro j hj
        have e : Bq_B92c G j = nd_B92c G (wc G 1 c) j *
            ((wc G 1 c - wc G 1 b) * (wc G 1 c - wc G 1 i)) +
            (wc G 1 b + wc G 1 i) * wc G 2 j - wc G 1 b * wc G 1 i * wc G 1 i := by
          rw [n2 j, n1 j]
          linear_combination wc G 1 b * wc G 1 i * (n0 j - hj)
        have e' : (Bq_B92c G j : ℝ) = nd_B92c G (wc G 1 c) j *
            ((wc G 1 c - wc G 1 b) * (wc G 1 c - wc G 1 i)) +
            (wc G 1 b + wc G 1 i) * wc G 2 j - wc G 1 b * wc G 1 i * wc G 1 i := by
          exact_mod_cast e
        have h2 := h21 j hj
        rw [e'] at h2
        field_simp at h2
        linear_combination -h2
      refine ⟨-(wc G 1 c - wc G 1 b) * (nd_B92c G (wc G 1 c) j * (wc G 2 k - wc G 2 m) -
        nd_B92c G (wc G 1 c) k * (wc G 2 j - wc G 2 m) +
        nd_B92c G (wc G 1 c) m * (wc G 2 j - wc G 2 k)), ?_⟩
      rw [sq_abs]
      have a1 := cw j (Finset.mem_filter.mp hj).2
      have a2 := cw k (Finset.mem_filter.mp hk).2
      have a3 := cw m (Finset.mem_filter.mp hm).2
      have : ((wc G 2 j - wc G 2 k : ℝ)) * (wc G 2 j - wc G 2 m) * (wc G 2 k - wc G 2 m) =
          (wc G 1 c - wc G 1 i) ^ 2 * (-(wc G 1 c - wc G 1 b) *
          (nd_B92c G (wc G 1 c) j * (wc G 2 k - wc G 2 m) -
          nd_B92c G (wc G 1 c) k * (wc G 2 j - wc G 2 m) +
          nd_B92c G (wc G 1 c) m * (wc G 2 j - wc G 2 k))) := by
        linear_combination ((wc G 2 k : ℝ) - wc G 2 m) * a1 - ((wc G 2 j : ℝ) - wc G 2 m) * a2 +
          ((wc G 2 j : ℝ) - wc G 2 k) * a3
      exact_mod_cast this
  have hT2 : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨wc G 2 i,
    Finset.mem_image_of_mem _ (by simp), wc G 2 i', Finset.mem_image_of_mem _ (by simp [hdw]), hne⟩
  have htcl : tcl G 1 i = Finset.univ.filter fun j => wc G 1 j = wc G 1 i := by
    ext j; simp [tcl]
  have hlv : (lvls G 1 i).card = T.card := by
    have : lvls G 1 i = T.image fun x : ℤ => (x : ℝ) := by
      rw [lvls, htcl, hT, Finset.image_image]; rfl
    rw [this, Finset.card_image_of_injective _ Int.cast_injective]
  have k1 : kerM G H (fun j => if wc G 1 j = wc G 1 i then wc G 2 j else 0) := by
    have h1 : kerM G H (fun j => if wc G 1 j = wc G 1 i then 0 else wc G 2 j) :=
      ker_deg_B92c hP _ fun j j' h => by
        have h' : wc G 1 j = wc G 1 j' := by rw [wc_one, wc_one, h]
        by_cases hj : wc G 1 j' = wc G 1 i
        · simp [h', hj]
        · simp only [h', hj, ite_false]; exact hothw j' j hj h'
    convert ker_add_B92c (pair_ker_wc hP 2) (ker_smul_B92c h1 (-1)) using 2 with j
    split_ifs <;> simp
  have k0 : kerM G H (ind fun j => wc G 1 j = wc G 1 i) :=
    ker_deg_B92c hP _ fun j j' h => by simp only [ind, wc_one, h]
  have k2 := second_B92c hP hρ i i' b c hR hdw hne.symm hab hac hbc hall (by omega) hothw k1
  refine no_split9 hP hρ hL h9 1 le_rfl i (by omega) fun x => ?_
  have hint := ker_interp_B92c (G := G) (H := H) (ind fun j => wc G 1 j = wc G 1 i) (wc G 2) T
    (fun j hj => Finset.mem_image_of_mem _ (by
      simp only [ind] at hj
      simpa using hj)) (fun m hm => by
      have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simpa using k0
      · simpa [ind] using k1
      · simpa [ind] using k2) x
  convert hint using 2 with j
  simp only [ind, htcl, Finset.mem_filter, Finset.mem_univ, true_and, Nat.reduceAdd]
  by_cases h1 : wc G 1 j = wc G 1 i <;> by_cases h2 : wc G 2 j = x <;> simp [h1, h2]
end P178
open P178
namespace P180
open Classical Polynomial
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma ker_div_B92d {f : Fin n → ℤ} {c : ℤ} (hc : c ≠ 0) (hf : kerM G H (fun j => c * f j)) :
    kerM G H f := fun i => by
  have h := hf i
  have e : ∀ j, dM G H i j * (c * f j) = c * (dM G H i j * f j) := fun j => by ring
  simp only [e, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hc
lemma moments_B92d (hP : Pair G H) (hρ : PoleData G H ρ)
    (hc : ∀ i i', G.degree i = G.degree i' → wc G 2 i = wc G 2 i') (m : ℕ) (hm : m < 3) :
    kerM G H (fun j => wc G 1 j ^ m * wc G 3 j) := by
  have hp := (p_s_ge hP hρ).1
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl | rfl
  · simpa using pair_ker_wc hP 3
  · refine ker_div_B92d (c := 2) two_ne_zero ?_
    have h1 := M_Xc hP 2 (by omega) 2
    have h2 := ker_deg_B92c hP (fun j => -(wc G 2 j ^ 2)) fun j j' h => by rw [hc j j' h]
    convert ker_add_B92c h1 h2 using 2 with j
    simp [Xc, Finset.sum_range_succ]; ring
  · refine ker_div_B92d (c := 3) three_ne_zero ?_
    have h1 := M_Xc hP 3 (by omega) 2
    have h2 := ker_deg_B92c hP (fun j => -(3 * wc G 1 j * wc G 2 j ^ 2)) fun j j' h => by
      rw [hc j j' h, wc_one, wc_one, h]
    convert ker_add_B92c h1 h2 using 2 with j
    simp [Xc, Finset.sum_range_succ]; ring
lemma step_B92d (k : ℕ) (m a b c : ℤ)
    (h : ∀ j, m * wc G k j = a + b * wc G 1 j + c * wc G 2 j) (i : Fin n) :
    m * wc G (k + 1) i = a * wc G 1 i + b * wc G 2 i + c * wc G 3 i := by
  have e1 : wc G 1 i = ∑ j, aE ℤ G i j * 1 := rfl
  have e2 : wc G 2 i = ∑ j, aE ℤ G i j * wc G 1 j := rfl
  have e3 : wc G 3 i = ∑ j, aE ℤ G i j * wc G 2 j := rfl
  have e4 : wc G (k + 1) i = ∑ j, aE ℤ G i j * wc G k j := rfl
  rw [e1, e2, e3, e4]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination aE ℤ G i j * h j
lemma invariant_B92d (l u h : Fin n) (hlh : wc G 1 l ≠ wc G 1 h)
    (hall : ∀ j, wc G 1 j = wc G 1 l ∨ wc G 1 j = wc G 1 u ∨ wc G 1 j = wc G 1 h)
    (h2 : ∀ i i', wc G 1 i = wc G 1 i' → wc G 2 i = wc G 2 i')
    (h3 : ∀ i i', wc G 1 i = wc G 1 i' → wc G 3 i = wc G 3 i') (k : ℕ) :
    ∀ i i', wc G 1 i = wc G 1 i' → wc G k i = wc G k i' := by
  have hlh' : wc G 1 h - wc G 1 l ≠ 0 := sub_ne_zero.mpr hlh.symm
  by_cases hD : (wc G 1 u - wc G 1 l) * (wc G 2 h - wc G 2 l) -
      (wc G 1 h - wc G 1 l) * (wc G 2 u - wc G 2 l) = 0
  · have hl : ∀ j, (wc G 1 h - wc G 1 l) * wc G 2 j = ((wc G 1 h - wc G 1 l) * wc G 2 l -
        (wc G 2 h - wc G 2 l) * wc G 1 l) + (wc G 2 h - wc G 2 l) * wc G 1 j := by
      intro j
      rcases hall j with e | e | e <;> rw [h2 j _ e, e]
      · ring
      · linear_combination -hD
      · ring
    have key : ∃ m a b : ℤ, m ≠ 0 ∧ ∀ j, m * wc G k j = a + b * wc G 1 j := by
      induction k with
      | zero => exact ⟨1, 1, 0, one_ne_zero, fun j => by simp [wc]⟩
      | succ k ih =>
        obtain ⟨m, a, b, hm, hk⟩ := ih
        refine ⟨(wc G 1 h - wc G 1 l) * m, b * ((wc G 1 h - wc G 1 l) * wc G 2 l -
          (wc G 2 h - wc G 2 l) * wc G 1 l), (wc G 1 h - wc G 1 l) * a +
          b * (wc G 2 h - wc G 2 l), mul_ne_zero hlh' hm, fun j => ?_⟩
        have h4 := step_B92d k m a b 0 (fun j => by rw [hk j]; ring) j
        linear_combination (wc G 1 h - wc G 1 l) * h4 + b * hl j
    obtain ⟨m, a, b, hm, hk⟩ := key
    intro i i' hi
    exact mul_left_cancel₀ hm (by rw [hk i, hk i', hi])
  · induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      set c := (wc G 1 u - wc G 1 l) * (wc G k h - wc G k l) -
        (wc G 1 h - wc G 1 l) * (wc G k u - wc G k l) with hc
      set b := (wc G k u - wc G k l) * (wc G 2 h - wc G 2 l) -
        (wc G k h - wc G k l) * (wc G 2 u - wc G 2 l) with hb
      have h4 := step_B92d (G := G) k ((wc G 1 u - wc G 1 l) * (wc G 2 h - wc G 2 l) -
        (wc G 1 h - wc G 1 l) * (wc G 2 u - wc G 2 l)) (((wc G 1 u - wc G 1 l) * (wc G 2 h - wc G 2 l) -
        (wc G 1 h - wc G 1 l) * (wc G 2 u - wc G 2 l)) * wc G k l - b * wc G 1 l - c * wc G 2 l)
        b c (fun j => by
          rcases hall j with e | e | e <;> rw [h2 j _ e, ih j _ e, e, hb, hc] <;> ring)
      intro i i' hi
      exact mul_left_cancel₀ hD (by rw [h4 i, h4 i', hi, h2 i i' hi, h3 i i' hi])
theorem sec9_third (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (hD : (dS G H).card = 3)
    (hc : ∀ i i', G.degree i = G.degree i' → wc G 2 i = wc G 2 i') : False := by
  obtain ⟨u, hu⟩ := R0_degree hP hρ hL
  obtain ⟨l, h, hlu', huh', hlh', hdeg⟩ := degs_B92c hP hρ hL h9 hD u hu
  have hcw : ∀ i i', wc G 1 i = wc G 1 i' → wc G 2 i = wc G 2 i' := fun i i' e =>
    hc i i' (by rw [wc_one, wc_one] at e; exact_mod_cast e)
  have hall : ∀ j, wc G 1 j = wc G 1 l ∨ wc G 1 j = wc G 1 u ∨ wc G 1 j = wc G 1 h := by
    intro j; simp only [wc_one]; exact_mod_cast hdeg j
  have hlu : wc G 1 l < wc G 1 u := by simp only [wc_one]; exact_mod_cast hlu'
  have huh : wc G 1 u < wc G 1 h := by simp only [wc_one]; exact_mod_cast huh'
  have hlh : wc G 1 h ≤ wc G 1 l + 3 := by simp only [wc_one]; exact_mod_cast hlh'
  have cnt := fun φ j => count_B92c (G := G) _ _ _ hlu.ne (hlu.trans huh).ne huh.ne hall φ j
  have n0 : ∀ j, wc G 1 j = nd_B92c G (wc G 1 l) j + nd_B92c G (wc G 1 u) j +
      nd_B92c G (wc G 1 h) j := fun j => by
    have := cnt (fun _ => 1) j
    simp only [one_mul] at this
    rw [← this]; rfl
  have n1 : ∀ j, wc G 2 j = wc G 1 l * nd_B92c G (wc G 1 l) j + wc G 1 u * nd_B92c G (wc G 1 u) j +
      wc G 1 h * nd_B92c G (wc G 1 h) j := fun j => cnt (fun x => x) j
  have rel : ∀ j k, wc G 1 j = wc G 1 k → (wc G 1 u - wc G 1 l) *
      (nd_B92c G (wc G 1 u) j - nd_B92c G (wc G 1 u) k) + (wc G 1 h - wc G 1 l) *
      (nd_B92c G (wc G 1 h) j - nd_B92c G (wc G 1 h) k) = 0 := by
    intro j k hjk
    have a1 := n0 j
    have a2 := n0 k
    have b1 := n1 j
    have b2 := n1 k
    have b3 := hcw j k hjk
    linear_combination b3 - b1 + b2 + wc G 1 l * (a1 - a2 - hjk)
  have sp := fun j k (hjk : wc G 1 j = wc G 1 k) =>
    abs_le.mp (spread_B92c hP hρ (wc G 1 u) j k hjk)
  have shape : (wc G 1 u - wc G 1 l = 1 ∧ wc G 1 h - wc G 1 l = 2) ∨
      (wc G 1 u - wc G 1 l = 1 ∧ wc G 1 h - wc G 1 l = 3) ∨
      (wc G 1 u - wc G 1 l = 2 ∧ wc G 1 h - wc G 1 l = 3) := by omega
  have close : ∀ j k, wc G 1 j = wc G 1 k →
      -1 ≤ nd_B92c G (wc G 1 h) j - nd_B92c G (wc G 1 h) k ∧
        nd_B92c G (wc G 1 h) j - nd_B92c G (wc G 1 h) k ≤ 1 := by
    intro j k hjk
    have h1 := rel j k hjk
    have h2 := sp j k hjk
    rcases shape with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h1 <;> omega
  have same : ∀ j k, wc G 1 j = wc G 1 k → nd_B92c G (wc G 1 h) j = nd_B92c G (wc G 1 h) k →
      wc G 3 j = wc G 3 k := by
    intro j k hjk hn
    have h1 := rel j k hjk
    rw [hn, sub_self, mul_zero, add_zero] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (by omega)
    have h3 := n0 j
    have h4 := n0 k
    have e : ∀ i, wc G 3 i = wc G 2 l * nd_B92c G (wc G 1 l) i +
        wc G 2 u * nd_B92c G (wc G 1 u) i + wc G 2 h * nd_B92c G (wc G 1 h) i := by
      intro i
      have := cnt (fun x => if x = wc G 1 l then wc G 2 l else
        if x = wc G 1 u then wc G 2 u else wc G 2 h) i
      simp only [ite_true, hlu.ne', huh.ne', (hlu.trans huh).ne', ite_false] at this
      rw [← this]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rcases hall m with e | e | e <;> rw [e] <;>
        simp [hcw m _ e, hlu.ne', huh.ne', (hlu.trans huh).ne']
    rw [e j, e k, hn, show nd_B92c G (wc G 1 u) j = nd_B92c G (wc G 1 u) k by omega,
      show nd_B92c G (wc G 1 l) j = nd_B92c G (wc G 1 l) k by omega]
  have hf : ∀ i i', wc G 1 i = wc G 1 i' → wc G 3 i = wc G 3 i' := by
    intro i i' hd
    by_contra hne
    set T : Finset ℤ := (Finset.univ.filter fun j => wc G 1 j = wc G 1 i).image (wc G 3) with hT
    have hT3 : T.card ≤ 2 := by
      by_contra hcard
      obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (not_le.mp hcard)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc'
      have hj' := (Finset.mem_filter.mp hj).2
      have hk' := (Finset.mem_filter.mp hk).2
      have hm' := (Finset.mem_filter.mp hm).2
      have s1 := close j k (by omega)
      have s2 := close j m (by omega)
      have s3 := close k m (by omega)
      have t1 : nd_B92c G (wc G 1 h) j ≠ nd_B92c G (wc G 1 h) k := fun e =>
        hab (same j k (by omega) e)
      have t2 : nd_B92c G (wc G 1 h) j ≠ nd_B92c G (wc G 1 h) m := fun e =>
        hac (same j m (by omega) e)
      have t3 : nd_B92c G (wc G 1 h) k ≠ nd_B92c G (wc G 1 h) m := fun e =>
        hbc (same k m (by omega) e)
      omega
    have hT2 : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨wc G 3 i,
      Finset.mem_image_of_mem _ (by simp), wc G 3 i', Finset.mem_image_of_mem _ (by simp [hd]), hne⟩
    have htcl : tcl G 2 i = Finset.univ.filter fun j => wc G 1 j = wc G 1 i := by
      ext j
      simp only [tcl, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h 0 (by norm_num), fun h m hm => ?_⟩
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · exact h
      · exact hcw j i h
    have hlv : (lvls G 2 i).card = T.card := by
      have : lvls G 2 i = T.image fun x : ℤ => (x : ℝ) := by
        rw [lvls, htcl, hT, Finset.image_image]; rfl
      rw [this, Finset.card_image_of_injective _ Int.cast_injective]
    have k0 : kerM G H (ind fun j => wc G 1 j = wc G 1 i) :=
      ker_deg_B92c hP _ fun j j' h => by simp only [ind, wc_one, h]
    have hS : ({wc G 1 l, wc G 1 u, wc G 1 h} : Finset ℤ).card ≤ 3 := Finset.card_le_three
    have k1 := ker_interp_B92c (G := G) (H := H) (wc G 3) (wc G 1)
      {wc G 1 l, wc G 1 u, wc G 1 h} (fun j _ => by simpa using hall j)
      (fun m hm => moments_B92d hP hρ hc m (by omega)) (wc G 1 i)
    refine no_split9 hP hρ hL h9 2 (by norm_num) i (by omega) fun x => ?_
    have hint := ker_interp_B92c (G := G) (H := H) (ind fun j => wc G 1 j = wc G 1 i) (wc G 3) T
      (fun j hj => Finset.mem_image_of_mem _ (by
        simp only [ind] at hj
        simpa using hj)) (fun m hm => by
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl
        · simpa using k0
        · simpa [ind] using k1) x
    convert hint using 2 with j
    simp only [ind, htcl, Finset.mem_filter, Finset.mem_univ, true_and, Nat.reduceAdd]
    by_cases h1 : wc G 1 j = wc G 1 i <;> by_cases h2 : wc G 3 j = x <;> simp [h1, h2]
  have hcard : ({wc G 1 l, wc G 1 u, wc G 1 h} : Finset ℤ).card <
      (Finset.univ : Finset (Fin n)).card := by
    have h1 : ({wc G 1 l, wc G 1 u, wc G 1 h} : Finset ℤ).card ≤ 3 := Finset.card_le_three
    have h2 := hP.1
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, -, i', -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := wc G 1) (fun j _ => by simpa using hall j)
  exact hne (hP.2.2.1 i i' fun k => invariant_B92d l u h (hlu.trans huh).ne hall
    hcw hf k i i' he)
end P180
open P180
namespace P181
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
theorem sec9_three (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) (hD : (dS G H).card = 3) : False := by
  by_cases hc : ∀ i i', G.degree i = G.degree i' → wc G 2 i = wc G 2 i'
  · exact sec9_third hP hρ hL h9 hD hc
  · obtain ⟨i, i', hd, hne⟩ : ∃ i i', G.degree i = G.degree i' ∧ wc G 2 i ≠ wc G 2 i' := by
      by_contra h
      exact hc fun i i' hd => by_contra fun hne => h ⟨i, i', hd, hne⟩
    have hoth : ∀ j j', G.degree j ≠ G.degree i → G.degree j' = G.degree j →
        wc G 2 j' = wc G 2 j := by
      intro j j' hj hjj'
      by_contra hne'
      exact hj (sec9_one_split hP hρ hL h9 hD i i' j j' hd hne hjj'.symm
        (fun h => hne' h.symm)).symm
    by_cases hi : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i : ℝ)
    · exact sec9_mid hP hρ hL h9 hD i i' hi hd.symm hne hoth
    · exact sec9_outer hP hρ hL h9 hD i i' hi hd.symm hne hoth
theorem sec9 (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h9 : 3 * qIdx G H ρ ≤ n) : False := by
  obtain ⟨i0, h0⟩ := R0_degree hP hρ hL
  rcases (sec9_open hP hρ hL h9 i0 h0).2 with hD | ⟨hD, -, -⟩
  · exact sec9_two hP hρ hL h9 hD
  · exact sec9_three hP hρ hL h9 hD
end P181
open P181
namespace P183
open Classical Polynomial
namespace P184
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma params_B101 (hP : Pair G H) (hρ : PoleData G H ρ) (h10 : n + 1 = 3 * qIdx G H ρ) :
    chg G H = Finset.univ ∧ n = 2 * (pIdx G H + sIdx G H ρ) ∧
      (∀ i, G.degree i + 1 = pIdx G H + sIdx G H ρ ∨ G.degree i = pIdx G H + sIdx G H ρ) ∧
      ∃ i j, G.degree i < G.degree j := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := narrow15 hP hρ
  obtain ⟨h7, h8⟩ := q_le hP hρ
  have hn : n = 2 * (pIdx G H + sIdx G H ρ) := by omega
  refine ⟨h1, hn, fun i => ?_, ?_⟩
  · have := h4 i
    omega
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (dS G H).card by omega)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨i, j, h⟩
    · exact ⟨j, i, h⟩
lemma cast_B101 (σ : Fin n → ℤ) (hσ : ∀ j, σ j = 0 ∨ σ j = 1 ∨ σ j = -1) (P : Fin n → Prop)
    (h : ∑ j, σ j * ind P j = 0) :
    (Finset.univ.filter fun j => σ j = 1 ∧ P j).card =
      (Finset.univ.filter fun j => σ j = -1 ∧ P j).card := by
  have h1 : ∀ j, σ j * ind P j =
      (if σ j = 1 ∧ P j then 1 else 0) - if σ j = -1 ∧ P j then 1 else 0 := by
    intro j
    unfold ind
    by_cases hp : P j <;> rcases hσ j with h | h | h <;> simp [h, hp]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole] at h
  exact_mod_cast sub_eq_zero.mp h
lemma pm_B101 (σ : Fin n → ℤ) (P : Fin n → Prop) :
    (Finset.univ.filter fun j => σ j = 1 ∧ P j).card +
      (Finset.univ.filter fun j => σ j = -1 ∧ P j).card =
      (Finset.univ.filter fun j => (σ j = 1 ∨ σ j = -1) ∧ P j).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_filter]
    rintro j - ⟨h3, -⟩ ⟨h4, -⟩
    rw [h3] at h4
    exact absurd h4 (by norm_num)
lemma two_l_B101 (hP : Pair G H) (i : Fin n) : 2 * lrow G H i + 1 ≤ n := by
  have h0 : ∑ j, dM G H i j * ind (fun _ => True) j = 0 := by
    have := pair_ker_wc hP 0 i
    simpa [wc, ind] using this
  have h1 := cast_B101 _ (dM_cases G H i) _ h0
  have h2 := pm_B101 (dM G H i) fun _ => True
  rw [← h1] at h2
  have h3 : (Finset.univ.filter fun j => (dM G H i j = 1 ∨ dM G H i j = -1) ∧ True).card ≤
      (Finset.univ.erase i).card := Finset.card_le_card fun j hj => by
    have h4 := (Finset.mem_filter.mp hj).2.1
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
    rw [h, dM_self] at h4
    norm_num at h4
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h3
  simp only [and_true] at h2 h3
  have h5 : lrow G H i = (Finset.univ.filter fun j => dM G H i j = 1).card := rfl
  have := i.2
  omega
lemma Xv_lt_B101 {a b : Fin n} : Xv G a < Xv G b ↔ xs G a < xs G b := by
  unfold Xv
  have := pow_pos Hyperreal.omega_pos 2
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by linarith) this.le
  · intro h
    have := mul_lt_mul_of_pos_left h this
    linarith
theorem lem101 (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h10 : n + 1 = 3 * qIdx G H ρ) (i0 : Fin n)
    (h0 : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i0 : ℝ)) :
    2 * sIdx G H ρ ≤ (Finset.univ.filter fun i => G.degree i = G.degree i0).card := by
  obtain ⟨hS, hn, hdeg, i1, i2, hlt⟩ := params_B101 hP hρ h10
  have hmem : ∀ i, i ∈ chg G H := fun i => by rw [hS]; exact Finset.mem_univ i
  have hle : ∀ i j, xs G i ≤ xs G j → G.degree i ≤ G.degree j := fun i j h => by
    by_contra hcon
    exact absurd (xs_lt_of_degree_lt G j i (not_le.mp hcon)) (not_lt.mpr h)
  obtain ⟨i, hid, hex, hend⟩ : ∃ i, G.degree i ≠ G.degree i0 ∧
      ((∀ j, xs G i ≤ xs G j) ∨ (∀ j, xs G j ≤ xs G i)) ∧
      (((chg G H).filter fun j => xs G j < xs G i).card ≤ 1 ∨
        ((chg G H).filter fun j => xs G i < xs G j).card ≤ 1) := by
    have : Nonempty (Fin n) := ⟨i0⟩
    rcases hdeg i0 with h | h
    · obtain ⟨i, hi⟩ := Finite.exists_max (xs G)
      refine ⟨i, ?_, Or.inr hi, Or.inr ?_⟩
      · have h1 := hle _ _ (hi i2)
        have h2 := hdeg i1
        omega
      · rw [Finset.filter_eq_empty_iff.mpr fun j _ => not_lt.mpr (hi j)]; simp
    · obtain ⟨i, hi⟩ := Finite.exists_min (xs G)
      refine ⟨i, ?_, Or.inl hi, Or.inl ?_⟩
      · have h1 := hle _ _ (hi i1)
        have h2 := hdeg i2
        omega
      · rw [Finset.filter_eq_empty_iff.mpr fun j _ => not_lt.mpr (hi j)]; simp
  obtain ⟨hrow, hrec⟩ := row_data_X hP hρ i (hmem i)
  have hbal : (Finset.univ.filter fun j => dM G H i j = 1 ∧ G.degree j = G.degree i0).card =
      (Finset.univ.filter fun j => dM G H i j = -1 ∧ G.degree j = G.degree i0).card := by
    convert cast_B101 _ (dM_cases G H i) _ (deg_balance hP (G.degree i0) i)
  have hst : ∀ j, ArchimedeanClass.stdPart (Xv G j) = (G.degree i0 : ℝ) ↔
      G.degree j = G.degree i0 := fun j => by rw [stdPart_Xv]; exact Nat.cast_inj
  have hl : sl (dM G H i) + 1 = pIdx G H + sIdx G H ρ := by
    have h1 := lem71 hP hρ i (hmem i) hend
    have h2 := two_l_B101 hP i
    change lrow G H i + 1 = _
    omega
  have hne : ∀ j, dM G H i j ≠ 0 → xs G i ≠ xs G j := fun j hj h => hj (by
    rw [← pair_inj hP h, dM_self])
  have key := pole_class_row (Xv G) (dM G H i) (Rr ρ) _ _ hrow (G.degree i0 : ℝ) (G.degree i : ℝ)
    (fun h => hid (Nat.cast_injective h).symm) (fun j => (asym_st (asym_X G j)).1)
    (fun j => by
      rw [stdPart_Xv, Nat.cast_inj, Nat.cast_inj]
      have h1 := hdeg j
      have h2 := hdeg i
      have h3 := hdeg i0
      omega)
    (R_spec hP hρ).2.1 h0 hl i (dM_self G H i) (stdPart_Xv G i) hrec
    (by
      rcases hex with h | h
      · exact Or.inl fun j hj => Xv_lt_B101.mpr (lt_of_le_of_ne (h j) (hne j hj))
      · exact Or.inr fun j hj => Xv_lt_B101.mpr (lt_of_le_of_ne (h j) (hne j hj).symm))
    (by simp only [hst]; exact hbal)
  simp only [hst] at key
  have h1 : (Finset.univ.filter fun j => dM G H i j = 1 ∧ G.degree j = G.degree i0).card +
      (Finset.univ.filter fun j => dM G H i j = -1 ∧ G.degree j = G.degree i0).card =
      (Finset.univ.filter fun j => (dM G H i j = 1 ∨ dM G H i j = -1) ∧
        G.degree j = G.degree i0).card := by
    convert pm_B101 (dM G H i) fun j => G.degree j = G.degree i0
  rw [← hbal] at h1
  have h2 : (Finset.univ.filter fun j => (dM G H i j = 1 ∨ dM G H i j = -1) ∧
      G.degree j = G.degree i0).card ≤
      (Finset.univ.filter fun i => G.degree i = G.degree i0).card :=
    Finset.card_le_card fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
  omega
end P184
open P184
end P183
open P183 P183.P184
namespace P186
open Classical Polynomial
lemma Sn_neg_B102 {z : Hyperreal} {r : ℝ} (hz : St_B83b z r) : St_B83b (-z) (-r) :=
  ⟨by rw [ArchimedeanClass.mk_neg]; exact hz.1, by rw [ArchimedeanClass.stdPart_neg, hz.2]⟩
lemma Sn_sub_B102 {z w : Hyperreal} {r s : ℝ} (hz : St_B83b z r) (hw : St_B83b w s) :
    St_B83b (z - w) (r - s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact St_add_B83b hz (Sn_neg_B102 hw)
lemma Sn_ne_B102 {z : Hyperreal} {r : ℝ} (hz : St_B83b z r) (hr : r ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hr (by rw [← hz.2, ArchimedeanClass.stdPart_zero])
lemma Sn_inv_B102 {z : Hyperreal} {r : ℝ} (hz : St_B83b z r) (hr : r ≠ 0) : St_B83b z⁻¹ r⁻¹ := by
  have h : ArchimedeanClass.mk z = 0 := by
    by_contra h
    exact hr (by rw [← hz.2, ArchimedeanClass.stdPart_eq_zero.mpr h])
  exact ⟨by rw [ArchimedeanClass.mk_inv, h, neg_zero], by rw [ArchimedeanClass.stdPart_inv, hz.2]⟩
lemma Sn_div_B102 {z w : Hyperreal} {r s : ℝ} (hz : St_B83b z r) (hw : St_B83b w s)
    (hs : s ≠ 0) : St_B83b (z / w) (r / s) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact St_mul_B83b hz (Sn_inv_B102 hw hs)
lemma Sn_coe_B102 (r : ℝ) : St_B83b (r : Hyperreal) r :=
  ⟨Hyperreal.archimedeanClassMk_coe_nonneg r, ArchimedeanClass.stdPart_map_real Hyperreal.coeRingHom r⟩
lemma Sn_int_B102 (m : ℤ) : St_B83b (m : Hyperreal) m := by
  rw [← coe_intCast_hyper]; exact Sn_coe_B102 _
lemma Sn_eps_B102 : St_B83b Hyperreal.epsilon 0 :=
  ⟨Hyperreal.archimedeanClassMk_epsilon_pos.le, Hyperreal.stdPart_epsilon⟩
lemma Sn_congr_B102 {z w : Hyperreal} {r s : ℝ} (hz : St_B83b z r) (h : w = z) (h' : s = r) :
    St_B83b w s := by rw [h, h']; exact hz
lemma Sn_uniq_B102 {z : Hyperreal} {r s : ℝ} (hz : St_B83b z r) (hz' : St_B83b z s) : r = s :=
  hz.2.symm.trans hz'.2
lemma Sn_sum_B102 {ι : Type} (s : Finset ι) (f : ι → Hyperreal) (g : ι → ℝ)
    (h : ∀ i ∈ s, St_B83b (f i) (g i)) : St_B83b (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Sn_int_B102 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact St_add_B83b (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
namespace P187
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma Sn_X_B102 (G : SimpleGraph (Fin n)) (i : Fin n) : St_B83b (Xv G i) (G.degree i) :=
  ⟨(asym_st (asym_X G i)).1, stdPart_Xv G i⟩
lemma Sn_X1_B102 (G : SimpleGraph (Fin n)) (i : Fin n) :
    St_B83b ((Xv G i - (G.degree i : Hyperreal)) * Hyperreal.omega) (wc G 2 i) := by
  have h := asym_X G i 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Xf, PowerSeries.coeff_mk, zero_add,
    pow_zero, mul_one, pow_one, wc_one, Nat.reduceAdd, coe_intCast_hyper] at h
  set z := (Xv G i - (((G.degree i : ℤ) : Hyperreal) +
    (wc G 2 i : Hyperreal) * Hyperreal.epsilon)) * Hyperreal.omega ^ 2 with hz
  have h1 : St_B83b z (ArchimedeanClass.stdPart z) := ⟨h, rfl⟩
  refine Sn_congr_B102 (St_add_B83b (Sn_int_B102 (wc G 2 i)) (St_mul_B83b h1 Sn_eps_B102)) ?_
    (by ring)
  have he := Hyperreal.epsilon_mul_omega
  rw [hz]
  push_cast
  linear_combination (-(Xv G i - (G.degree i : Hyperreal)) * Hyperreal.omega +
    (wc G 2 i : Hyperreal) * (1 + Hyperreal.epsilon * Hyperreal.omega)) * he
lemma Sn_ox_B102 (G : SimpleGraph (Fin n)) (i : Fin n) :
    St_B83b (Hyperreal.omega * xs G i) 1 ∧ St_B83b (xs G i) 0 := by
  have he := Hyperreal.epsilon_mul_omega
  have h1 : St_B83b (Hyperreal.omega * xs G i) 1 := by
    refine Sn_congr_B102 (St_add_B83b (Sn_int_B102 1)
      (St_mul_B83b Sn_eps_B102 (Sn_X_B102 G i))) ?_ (by push_cast; ring)
    unfold Xv
    push_cast
    linear_combination (1 - Hyperreal.omega * xs G i) * he
  refine ⟨h1, Sn_congr_B102 (St_mul_B83b Sn_eps_B102 h1) ?_ (by ring)⟩
  linear_combination -(xs G i) * he
def Leaf_B102 (G H : SimpleGraph (Fin n)) (i r : Fin n) (η : ℤ) : Prop :=
  (η = 1 ∨ η = -1) ∧ ∀ j, 2 * aE ℤ G i j =
    1 + dM G H i j - (if j = i then 1 else 0) + η * if j = r then 1 else 0
lemma leaf_exists_B102 (hP : Pair G H) (i : Fin n) (h : n ≤ 2 * (lrow G H i + 1)) :
    (∃ r η, Leaf_B102 G H i r η) ∨ n ≤ 2 * lrow G H i + 1 := by
  have h0 : ∑ j, dM G H i j = 0 := by simpa [wc] using pair_ker_wc hP 0 i
  have h1 : ∀ j, dM G H i j =
      2 * (if dM G H i j = 1 then 1 else 0) - 1 + if dM G H i j = 0 then 1 else 0 := by
    intro j
    rcases dM_cases G H i j with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole] at h0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
  have hl : lrow G H i = (Finset.univ.filter fun j => dM G H i j = 1).card := rfl
  rw [← hl] at h0
  set Z := Finset.univ.filter fun j => dM G H i j = 0 with hZ
  have hi : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, dM_self G H i⟩
  have hc := Finset.card_erase_of_mem hi
  have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨i, hi⟩
  rcases Nat.lt_or_ge n (2 * lrow G H i + 2) with h2 | h2
  · right; omega
  left
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show (Z.erase i).card = 1 by omega)
  have hmem : ∀ j, j ≠ i → (dM G H i j = 0 ↔ j = r) := fun j hj => by
    have : j ∈ Z.erase i ↔ j ∈ ({r} : Finset (Fin n)) := by rw [hr]
    simpa [hZ, hj] using this
  have hri : r ≠ i := by
    have : r ∈ Z.erase i := by rw [hr]; exact Finset.mem_singleton_self r
    exact (Finset.mem_erase.mp this).1
  have ha : ∀ (Y : SimpleGraph (Fin n)) (j : Fin n), aE ℤ Y i j = 0 ∨ aE ℤ Y i j = 1 := by
    intro Y j
    unfold aE
    split_ifs <;> simp
  refine ⟨r, 2 * aE ℤ G i r - 1, ?_, fun j => ?_⟩
  · rcases ha G r with h | h <;> rw [h] <;> norm_num
  · by_cases hj : j = i
    · subst hj
      rw [dM_self, ite_eq_left rfl, ite_eq_right hri.symm]
      simp [aE]
    · rw [ite_eq_right hj]
      by_cases hjr : j = r
      · subst hjr
        rw [(hmem j hj).mpr rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hjr]
        have h3 := mt (hmem j hj).mp hjr
        unfold dM at h3 ⊢
        rcases ha G j with h | h <;> rcases ha H j with h' | h' <;> rw [h, h'] at h3 ⊢ <;>
          revert h3 <;> norm_num
lemma leaf_sum_B102 {i r : Fin n} {η : ℤ} (h : Leaf_B102 G H i r η) {R : Type} [CommRing R]
    (f : Fin n → R) (hf : ∑ j, (dM G H i j : R) * f j = 0) :
    2 * ∑ j, ((aE ℤ G i j : ℤ) : R) * f j = ∑ j, f j - f i + (η : R) * f r := by
  have h1 : ∀ j, 2 * (((aE ℤ G i j : ℤ) : R) * f j) = f j + (dM G H i j : R) * f j -
      (if j = i then f j else 0) + (η : R) * if j = r then f j else 0 := by
    intro j
    have h2 := congrArg (fun m : ℤ => (m : R)) (h.2 j)
    push_cast at h2
    rw [← mul_assoc, h2]
    split_ifs <;> ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hf, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ r]
  simp
lemma two_min_B102 (g : Fin n → Hyperreal) (v w : Fin n) (hvw : v ≠ w) :
    ∃ i k, i ≠ k ∧ (∀ l, g i ≤ g l) ∧ ∀ l, l ≠ i → g k ≤ g l := by
  have : Nonempty (Fin n) := ⟨v⟩
  obtain ⟨i, hi⟩ := Finite.exists_min g
  have hne : (Finset.univ.erase i).Nonempty := by
    by_cases h : v = i
    · exact ⟨w, Finset.mem_erase.mpr ⟨fun h' => hvw (h.trans h'.symm), Finset.mem_univ _⟩⟩
    · exact ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image _ g hne
  exact ⟨i, k, (Finset.ne_of_mem_erase hk).symm, hi, fun l hl =>
    hk' l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)⟩
lemma leaf_pair_B102 (hP : Pair G H) (hρ : PoleData G H ρ) (h10 : n + 1 = 3 * qIdx G H ρ)
    (v : Fin n) : ∃ i k ri rk η, i ≠ k ∧ G.degree i = G.degree v ∧ G.degree k = G.degree v ∧
      Leaf_B102 G H i ri η ∧ Leaf_B102 G H k rk η ∧ G.degree ri = G.degree rk := by
  obtain ⟨hS, h2, -, h4, -, -⟩ := narrow15 hP hρ
  obtain ⟨h7, h8⟩ := q_le hP hρ
  have hn : n = 2 * (pIdx G H + sIdx G H ρ) := by omega
  have hmem : ∀ i, i ∈ chg G H := fun i => by rw [hS]; exact Finset.mem_univ i
  have hle : ∀ i j, xs G i ≤ xs G j → G.degree i ≤ G.degree j := fun i j h => by
    by_contra hcon
    exact absurd (xs_lt_of_degree_lt G j i (not_le.mp hcon)) (not_lt.mpr h)
  have hdeg : ∀ i, G.degree i + 1 = pIdx G H + sIdx G H ρ ∨
      G.degree i = pIdx G H + sIdx G H ρ := fun i => by
    have := h4 i
    omega
  obtain ⟨w, -, hwv, hw⟩ := class_two hP (fun j => G.degree j = G.degree v)
    (by convert deg_balance hP (G.degree v)) v (hmem v) rfl
  obtain ⟨i, k, hik, hdi, hdk, hei, hek⟩ : ∃ i k, i ≠ k ∧ G.degree i = G.degree v ∧
      G.degree k = G.degree v ∧ pIdx G H + sIdx G H ρ ≤ lrow G H i + 1 ∧
      pIdx G H + sIdx G H ρ ≤ lrow G H k + 1 := by
    have hone : ∀ (k i : Fin n) (P : Fin n → Prop), (∀ l, P l → l = i) →
        ((chg G H).filter P).card ≤ 1 := fun k i P h =>
      (Finset.card_le_card (t := {i}) fun l hl =>
        Finset.mem_singleton.mpr (h l (Finset.mem_filter.mp hl).2)).trans (by simp)
    rcases hdeg v with hv | hv
    · obtain ⟨i, k, hik, hi, hk⟩ := two_min_B102 (xs G) v w hwv.symm
      have hk1 : G.degree k ≤ G.degree v := by
        by_cases h : v = i
        · rw [← hw]; exact hle _ _ (hk w fun h' => hwv (h'.trans h.symm))
        · exact hle _ _ (hk v h)
      have hi1 := hle _ _ (hi v)
      have h5 := hdeg i
      have h6 := hdeg k
      refine ⟨i, k, hik, by omega, by omega, lem71 hP hρ i (hmem i) (Or.inl (hone i i _ ?_)),
        lem71 hP hρ k (hmem k) (Or.inl (hone k i _ ?_))⟩
      · exact fun l hl => absurd hl (not_lt.mpr (hi l))
      · exact fun l hl => by_contra fun h => absurd hl (not_lt.mpr (hk l h))
    · obtain ⟨i, k, hik, hi, hk⟩ := two_min_B102 (fun j => -xs G j) v w hwv.symm
      have hi' : ∀ l, xs G l ≤ xs G i := fun l => neg_le_neg_iff.mp (hi l)
      have hk' : ∀ l, l ≠ i → xs G l ≤ xs G k := fun l h => neg_le_neg_iff.mp (hk l h)
      have hk1 : G.degree v ≤ G.degree k := by
        by_cases h : v = i
        · rw [← hw]; exact hle _ _ (hk' w fun h' => hwv (h'.trans h.symm))
        · exact hle _ _ (hk' v h)
      have hi1 := hle _ _ (hi' v)
      have h5 := hdeg i
      have h6 := hdeg k
      refine ⟨i, k, hik, by omega, by omega, lem71 hP hρ i (hmem i) (Or.inr (hone i i _ ?_)),
        lem71 hP hρ k (hmem k) (Or.inr (hone k i _ ?_))⟩
      · exact fun l hl => absurd hl (not_lt.mpr (hi' l))
      · exact fun l hl => by_contra fun h => absurd hl (not_lt.mpr (hk' l h))
  have hev : ∀ i, pIdx G H + sIdx G H ρ ≤ lrow G H i + 1 → ∃ r η, Leaf_B102 G H i r η := by
    intro i hi
    rcases leaf_exists_B102 hP i (by omega) with h | h
    · exact h
    · exfalso
      have h0 : ∑ j, dM G H i j = 0 := by simpa [wc] using pair_ker_wc hP 0 i
      have h1 : ∀ j, dM G H i j =
          2 * (if dM G H i j = 1 then 1 else 0) - 1 + if dM G H i j = 0 then 1 else 0 := by
        intro j
        rcases dM_cases G H i j with h | h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole] at h0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
      have hl : lrow G H i = (Finset.univ.filter fun j => dM G H i j = 1).card := rfl
      have hpos : 0 < (Finset.univ.filter fun j => dM G H i j = 0).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dM_self G H i⟩⟩
      omega
  obtain ⟨ri, η, hli⟩ := hev i hei
  obtain ⟨rk, η', hlk⟩ := hev k hek
  have hdd : ∀ {i r η}, Leaf_B102 G H i r η → 2 * (G.degree i : ℤ) = n - 1 + η := by
    intro i r η hl
    have h := leaf_sum_B102 hl (fun _ => (1 : ℤ)) (by simpa [wc] using pair_ker_wc hP 0 i)
    have h1 := wc_one G i
    simp only [wc, mul_one] at h1
    simp only [Int.cast_id, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [← h1]; exact h
  have hηη : η' = η := by
    have h1 := hdd hli
    have h2 := hdd hlk
    rw [hdi] at h1
    rw [hdk] at h2
    omega
  rw [hηη] at hlk
  refine ⟨i, k, ri, rk, η, hik, hdi, hdk, hli, hlk, ?_⟩
  set f : Fin n → ℤ := ind fun j => G.degree j = G.degree v with hf
  have hfM : ∀ i, ∑ j, ((dM G H i j : ℤ) : ℤ) * f j = 0 := fun i => by
    have := deg_balance hP (G.degree v) i
    convert this
  have e1 := leaf_sum_B102 hli f (hfM i)
  have e2 := leaf_sum_B102 hlk f (hfM k)
  have f1 : f i = 1 := ite_eq_left hdi
  have f2 : f k = 1 := ite_eq_left hdk
  rw [f1] at e1
  rw [f2] at e2
  have f3 : ∀ r, (f r = 1 ∧ G.degree r = G.degree v) ∨ (f r = 0 ∧ G.degree r ≠ G.degree v) :=
    fun r => by
      by_cases h : G.degree r = G.degree v
      · exact Or.inl ⟨ite_eq_left h, h⟩
      · exact Or.inr ⟨ite_eq_right h, h⟩
  simp only [Int.cast_id] at e1 e2
  have h5 := hdeg ri
  have h6 := hdeg rk
  have h7 := hdeg v
  rcases f3 ri with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases f3 rk with ⟨g3, g4⟩ | ⟨g3, g4⟩
  · omega
  · exfalso
    rw [g1] at e1; rw [g3] at e2
    rcases hli.1 with h | h <;> rw [h] at e1 e2 <;> omega
  · exfalso
    rw [g1] at e1; rw [g3] at e2
    rcases hli.1 with h | h <;> rw [h] at e1 e2 <;> omega
  · omega
lemma leaf_wc_B102 (hP : Pair G H) {i k ri rk : Fin n} {η : ℤ} (hd : G.degree i = G.degree k)
    (hi : Leaf_B102 G H i ri η) (hk : Leaf_B102 G H k rk η) (hr : G.degree ri = G.degree rk) :
    wc G 2 i = wc G 2 k := by
  have e1 := leaf_sum_B102 hi (wc G 1) (by simpa using pair_ker_wc hP 1 i)
  have e2 := leaf_sum_B102 hk (wc G 1) (by simpa using pair_ker_wc hP 1 k)
  simp only [Int.cast_id] at e1 e2
  change 2 * wc G 2 i = _ at e1
  change 2 * wc G 2 k = _ at e2
  rw [wc_one G i, wc_one G ri, hd, hr] at e1
  rw [wc_one G k, wc_one G rk] at e2
  linarith
lemma leaf_slope_B102 (hP : Pair G H) (hp : 2 < pIdx G H) {i k ri rk : Fin n} {η : ℤ}
    (hik : i ≠ k) (hi : Leaf_B102 G H i ri η) (hk : Leaf_B102 G H k rk η) :
    St_B83b ((Hyperreal.omega ^ 2 * Yv G i - Hyperreal.omega ^ 2 * Yv G k) /
      (Xv G i - Xv G k)) 2 := by
  have m1 : ∀ i, ∑ j, ((dM G H i j : ℤ) : Hyperreal) * xs G j = 0 := fun i => by
    simpa [mxp] using congrFun (pair_mxp_low hP).2 i
  have m2 : ∀ i, ∑ j, ((dM G H i j : ℤ) : Hyperreal) * xs G j ^ 2 = 0 := fun i => by
    simpa [mxp] using congrFun ((pIdx_spec hP).2 2 hp) i
  have a1 := leaf_sum_B102 hi (xs G) (m1 i)
  have a2 := leaf_sum_B102 hk (xs G) (m1 k)
  have b1 := leaf_sum_B102 hi (fun j => xs G j ^ 2) (m2 i)
  have b2 := leaf_sum_B102 hk (fun j => xs G j ^ 2) (m2 k)
  simp only [aE_intCast] at a1 a2 b1 b2
  change 2 * Yv G i = _ at b1
  change 2 * Yv G k = _ at b2
  have c1 := xs_isWalkVec G i
  have c2 := xs_isWalkVec G k
  have key : 2 * (Yv G i - Yv G k) = (xs G i - xs G k) *
      ((2 * Hyperreal.omega + 1) * (xs G ri + xs G rk) - (xs G i + xs G k)) := by
    linear_combination b1 - b2 + (xs G ri + xs G rk) * (-2 * c1 + 2 * c2 - a1 + a2)
  have hx : xs G i - xs G k ≠ 0 := sub_ne_zero.mpr fun h => hik (pair_inj hP h)
  have hw : Hyperreal.omega ^ 2 ≠ 0 := pow_ne_zero _ Hyperreal.omega_ne_zero
  have hS : (Hyperreal.omega ^ 2 * Yv G i - Hyperreal.omega ^ 2 * Yv G k) / (Xv G i - Xv G k) =
      (Hyperreal.omega * xs G ri + Hyperreal.omega * xs G rk) +
        ((1 / 2 : ℝ) : Hyperreal) * (xs G ri + xs G rk - (xs G i + xs G k)) := by
    have h1 : Xv G i - Xv G k = Hyperreal.omega ^ 2 * (xs G i - xs G k) := by unfold Xv; ring
    have h2 : ((1 / 2 : ℝ) : Hyperreal) * 2 = 1 := by
      have : ((1 / 2 : ℝ) : Hyperreal) * ((2 : ℝ) : Hyperreal) = ((1 : ℝ) : Hyperreal) := by
        rw [← Hyperreal.coe_mul]; norm_num
      exact this
    rw [h1, div_eq_iff (mul_ne_zero hw hx)]
    linear_combination Hyperreal.omega ^ 2 * ((1 / 2 : ℝ) : Hyperreal) * key +
      (Hyperreal.omega ^ 2 * (xs G i - xs G k) * (Hyperreal.omega * xs G ri +
        Hyperreal.omega * xs G rk) - Hyperreal.omega ^ 2 * (Yv G i - Yv G k)) * h2
  obtain ⟨p1, p2⟩ := Sn_ox_B102 G ri
  obtain ⟨q1, q2⟩ := Sn_ox_B102 G rk
  exact Sn_congr_B102 (St_add_B83b (St_add_B83b p1 q1) (St_mul_B83b (Sn_coe_B102 _)
    (Sn_sub_B102 (St_add_B83b p2 q2) (St_add_B83b (Sn_ox_B102 G i).2 (Sn_ox_B102 G k).2)))) hS
    (by norm_num)
lemma Y_form_B102 (G : SimpleGraph (Fin n)) (i : Fin n) : ∃ (F : Hyperreal) (c : ℝ), St_B83b F c ∧
    Hyperreal.omega ^ 2 * Yv G i = 2 * Xv G i - (G.degree i : Hyperreal) +
      Hyperreal.epsilon ^ 2 * F := by
  refine ⟨_, _, Sn_sum_B102 Finset.univ _
    (fun j => ((aE ℤ G i j : ℤ) : ℝ) * ((G.degree j : ℝ) * G.degree j)) fun j _ => ?_,
    Yv_expand G i⟩
  rw [← aE_intCast, pow_two]
  exact St_mul_B83b (Sn_int_B102 _) (St_mul_B83b (Sn_X_B102 G j) (Sn_X_B102 G j))
lemma slope_one_B102 (G : SimpleGraph (Fin n)) {i u : Fin n} (h : G.degree i ≠ G.degree u) :
    St_B83b ((Hyperreal.omega ^ 2 * Yv G i - Hyperreal.omega ^ 2 * Yv G u) /
      (Xv G i - Xv G u)) 1 := by
  have hY : ∀ i, St_B83b (Hyperreal.omega ^ 2 * Yv G i) (G.degree i) := fun i => by
    obtain ⟨F, c, hF, h1⟩ := Y_form_B102 G i
    refine Sn_congr_B102 (St_add_B83b (Sn_sub_B102 (St_mul_B83b (Sn_int_B102 2) (Sn_X_B102 G i))
      (Sn_int_B102 (G.degree i))) (St_mul_B83b (St_mul_B83b Sn_eps_B102 Sn_eps_B102) hF)) ?_
      (by push_cast; ring)
    rw [h1]; push_cast; ring
  have hne : (G.degree i : ℝ) - G.degree u ≠ 0 := sub_ne_zero.mpr fun h' => h (Nat.cast_injective h')
  exact Sn_congr_B102 (Sn_div_B102 (Sn_sub_B102 (hY i) (hY u))
    (Sn_sub_B102 (Sn_X_B102 G i) (Sn_X_B102 G u)) hne) rfl (div_self hne).symm
lemma slope_two_B102 (G : SimpleGraph (Fin n)) {i h : Fin n} (hd : G.degree i = G.degree h)
    (hl : wc G 2 i ≠ wc G 2 h) :
    St_B83b ((Hyperreal.omega ^ 2 * Yv G i - Hyperreal.omega ^ 2 * Yv G h) /
      (Xv G i - Xv G h)) 2 := by
  obtain ⟨F, c, hF, h1⟩ := Y_form_B102 G i
  obtain ⟨F', c', hF', h2⟩ := Y_form_B102 G h
  have hz := Sn_sub_B102 (Sn_X1_B102 G i) (Sn_X1_B102 G h)
  have hne : (wc G 2 i : ℝ) - wc G 2 h ≠ 0 := sub_ne_zero.mpr fun h' => hl (Int.cast_injective h')
  have hz0 := Sn_ne_B102 hz hne
  have he := Hyperreal.epsilon_mul_omega
  rw [← hd] at h2 hz hz0
  have e : (Xv G i - (G.degree i : Hyperreal)) * Hyperreal.omega -
      (Xv G h - (G.degree i : Hyperreal)) * Hyperreal.omega =
      (Xv G i - Xv G h) * Hyperreal.omega := by ring
  rw [e] at hz hz0
  have hX : Xv G i - Xv G h ≠ 0 := left_ne_zero_of_mul hz0
  refine Sn_congr_B102 (St_add_B83b (Sn_int_B102 2) (St_mul_B83b Sn_eps_B102
    (Sn_div_B102 (Sn_sub_B102 hF hF') hz hne))) ?_ (by push_cast; ring)
  rw [h1, h2]
  have hw := Hyperreal.omega_ne_zero
  field_simp
  push_cast
  linear_combination (Hyperreal.epsilon * (F - F')) * he
theorem lem102 (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h10 : n + 1 = 3 * qIdx G H ρ) (i i' : Fin n)
    (hi : ArchimedeanClass.stdPart (Rr ρ) = (G.degree i : ℝ))
    (hd : G.degree i' = G.degree i) : wc G 2 i' = wc G 2 i := by
  obtain ⟨v, hv⟩ : ∃ v, G.degree v ≠ G.degree i := by
    by_contra hcon
    push Not at hcon
    have h1 := (narrow15 hP hρ).2.2.2.2.1
    have h2 : dS G H ⊆ {G.degree i} := fun d hd => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_singleton.mpr (hcon j)
    have h3 := Finset.card_le_card h2
    rw [Finset.card_singleton] at h3
    omega
  have hp : 2 < pIdx G H := by have := (p_s_ge hP hρ).1; omega
  obtain ⟨a, k, ra, rk, η, hak, hda, hdk, hla, hlk, hr⟩ := leaf_pair_B102 hP hρ h10 i
  obtain ⟨u, w, ru, rw', η', huw, hdu, hdw, hlu, hlw, -⟩ := leaf_pair_B102 hP hρ h10 v
  have hℓ : wc G 2 a = wc G 2 k := leaf_wc_B102 hP (hda.trans hdk.symm) hla hlk hr
  suffices hall : ∀ h, G.degree h = G.degree i → wc G 2 h = wc G 2 a from
    (hall i' hd).trans (hall i rfl).symm
  intro h hh
  by_contra hne
  obtain ⟨α, β, γ, τ, -, -, -, -, -, hpole⟩ := pole17 hP hρ
  obtain ⟨hR1, hR2, -⟩ := R_spec hP hρ
  set Y : Fin n → Hyperreal := fun j => Hyperreal.omega ^ 2 * Yv G j with hY
  set D : Fin n → Hyperreal := fun j => Xv G j - Rr ρ with hDdef
  have hD0 : ∀ j, D j ≠ 0 := fun j => sub_ne_zero.mpr (hpole j).1
  have hD : ∀ j, St_B83b (D j) ((G.degree j : ℝ) - G.degree i) := fun j =>
    Sn_sub_B102 (Sn_X_B102 G j) ⟨hR2, hi⟩
  have hXne : ∀ {j l}, j ≠ l → Xv G j - Xv G l ≠ 0 := fun {j l} hjl h0 => by
    have h1 : Hyperreal.omega ^ 2 * (xs G j - xs G l) = 0 := by rw [← h0]; unfold Xv; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact pow_ne_zero 2 Hyperreal.omega_ne_zero h2
    · exact hjl (pair_inj hP (sub_eq_zero.mp h2))
  have hS : ∀ {j l}, j ≠ l → (Y j - Y l) / (Xv G j - Xv G l) =
      α * (Xv G j + Xv G l) + β - τ / (D j * D l) := fun {j l} hjl => by
    have h1 := hD0 j
    have h2 := hD0 l
    rw [div_eq_iff (hXne hjl)]
    simp only [hY]
    rw [(hpole j).2, (hpole l).2]
    change _ + τ / D j - (_ + τ / D l) = _
    have h3 : Xv G j - Xv G l = D j - D l := by simp only [hDdef]; ring
    have h4 : τ / D j - τ / D l = -(τ / (D j * D l)) * (Xv G j - Xv G l) := by
      rw [h3]; field_simp; ring
    linear_combination h4
  have hne' : (G.degree v : ℝ) - G.degree i ≠ 0 := sub_ne_zero.mpr fun h' => hv (Nat.cast_injective h')
  have hau : G.degree a ≠ G.degree u := by rw [hda, hdu]; exact hv.symm
  have hkw : G.degree k ≠ G.degree w := by rw [hdk, hdw]; exact hv.symm
  have s1 := leaf_slope_B102 hP hp hak hla hlk
  have s2 := leaf_slope_B102 hP hp huw hlu hlw
  have s3 := slope_one_B102 G hau
  have s4 := slope_one_B102 G hkw
  have s5 := slope_two_B102 G (hda.trans hh.symm) (Ne.symm hne)
  have hah : a ≠ h := fun h' => hne (by rw [h'])
  rw [show (Hyperreal.omega ^ 2 * Yv G a - Hyperreal.omega ^ 2 * Yv G k) = Y a - Y k from rfl,
    hS hak] at s1
  rw [show (Hyperreal.omega ^ 2 * Yv G u - Hyperreal.omega ^ 2 * Yv G w) = Y u - Y w from rfl,
    hS huw] at s2
  rw [show (Hyperreal.omega ^ 2 * Yv G a - Hyperreal.omega ^ 2 * Yv G u) = Y a - Y u from rfl,
    hS fun h' => hau (by rw [h'])] at s3
  rw [show (Hyperreal.omega ^ 2 * Yv G k - Hyperreal.omega ^ 2 * Yv G w) = Y k - Y w from rfl,
    hS fun h' => hkw (by rw [h'])] at s4
  rw [show (Hyperreal.omega ^ 2 * Yv G a - Hyperreal.omega ^ 2 * Yv G h) = Y a - Y h from rfl,
    hS hah] at s5
  have da : St_B83b (D a) 0 := Sn_congr_B102 (hD a) rfl (by rw [hda, sub_self])
  have dk : St_B83b (D k) 0 := Sn_congr_B102 (hD k) rfl (by rw [hdk, sub_self])
  have du : St_B83b (D u) ((G.degree v : ℝ) - G.degree i) := Sn_congr_B102 (hD u) rfl (by rw [hdu])
  have dw : St_B83b (D w) ((G.degree v : ℝ) - G.degree i) := Sn_congr_B102 (hD w) rfl (by rw [hdw])
  have a0 := hD0 a
  have k0 := hD0 k
  have u0 := hD0 u
  have w0 := hD0 w
  have h00 := hD0 h
  set e := (G.degree v : ℝ) - G.degree i with he
  have t1 : St_B83b (τ / (D a * D k)) (-2) := by
    have n1 : St_B83b (D u - D k) e := Sn_congr_B102 (Sn_sub_B102 du dk) rfl (by ring)
    have n2 : St_B83b (D w - D a) e := Sn_congr_B102 (Sn_sub_B102 dw da) rfl (by ring)
    have n3 := St_mul_B83b n1 n2
    have z1 := Sn_ne_B102 n1 hne'
    have z2 := Sn_ne_B102 n2 hne'
    refine Sn_congr_B102 (St_mul_B83b (Sn_neg_B102 (Sn_sub_B102 (Sn_sub_B102 (St_add_B83b s1 s2)
      s3) s4)) (Sn_div_B102 (St_mul_B83b du dw) n3 (mul_ne_zero hne' hne'))) ?_ ?_
    · have h3 : -(α * (Xv G a + Xv G k) + β - τ / (D a * D k) +
          (α * (Xv G u + Xv G w) + β - τ / (D u * D w)) -
          (α * (Xv G a + Xv G u) + β - τ / (D a * D u)) -
          (α * (Xv G k + Xv G w) + β - τ / (D k * D w))) =
          τ / (D a * D k) * ((D u - D k) * (D w - D a) / (D u * D w)) := by
        field_simp
        ring
      rw [h3]
      field_simp
    · rw [div_self (mul_ne_zero hne' hne')]; norm_num
  obtain ⟨α0, t2⟩ : ∃ α0, St_B83b α α0 := by
    have n1 := Sn_sub_B102 (Sn_X_B102 G w) (Sn_X_B102 G a)
    rw [hdw, hda] at n1
    have z1 := Sn_ne_B102 n1 hne'
    have n2 : St_B83b (α * (Xv G w - Xv G a)) 1 := by
      have m1 := St_mul_B83b t1 (Sn_div_B102 dk dw hne')
      have m2 := St_mul_B83b t1 (Sn_div_B102 dk du hne')
      refine Sn_congr_B102 (Sn_sub_B102 (St_add_B83b (Sn_sub_B102 s2 s3)
        (St_mul_B83b m1 (Sn_div_B102 da du hne'))) m2) ?_ (by ring)
      field_simp
      ring
    exact ⟨_, Sn_congr_B102 (Sn_div_B102 n2 n1 hne') (by field_simp) rfl⟩
  have t3 : St_B83b (D k / D h - 1) 0 := by
    have n1 := Sn_sub_B102 (Sn_X_B102 G h) (Sn_X_B102 G k)
    rw [hh, hdk, sub_self] at n1
    refine Sn_congr_B102 (Sn_div_B102 (Sn_sub_B102 (St_mul_B83b t2 n1) (Sn_sub_B102 s5 s1)) t1
      (by norm_num)) ?_ (by norm_num)
    have hτ : τ / (D a * D k) ≠ 0 := Sn_ne_B102 t1 (by norm_num)
    have hτ0 : τ ≠ 0 := fun h' => hτ (by rw [h', zero_div])
    rw [eq_div_iff hτ]
    field_simp
    ring
  have t4 := (ratSub_step _ hR1 hR2).2
  rw [hi] at t4
  have t5 := Sn_sub_B102 (Sn_X1_B102 G h) ⟨t4, rfl⟩
  have t6 := St_mul_B83b t3 t5
  have t7 := Sn_sub_B102 (Sn_X1_B102 G k) (Sn_X1_B102 G h)
  rw [hh] at t5 t6 t7
  rw [hdk] at t7
  have hcast : ((G.degree i : ℝ) : Hyperreal) = (G.degree i : Hyperreal) := coe_natCast_hyper _
  rw [hcast] at t6
  have e1 : (D k / D h - 1) * ((Xv G h - (G.degree i : Hyperreal)) * Hyperreal.omega -
      (Rr ρ - (G.degree i : Hyperreal)) * Hyperreal.omega) =
      (Xv G k - (G.degree i : Hyperreal)) * Hyperreal.omega -
        (Xv G h - (G.degree i : Hyperreal)) * Hyperreal.omega := by
    have h3 : (Xv G h - (G.degree i : Hyperreal)) * Hyperreal.omega -
      (Rr ρ - (G.degree i : Hyperreal)) * Hyperreal.omega = D h * Hyperreal.omega := by
      simp only [hDdef]; ring
    have h4 : (Xv G k - (G.degree i : Hyperreal)) * Hyperreal.omega -
        (Xv G h - (G.degree i : Hyperreal)) * Hyperreal.omega = (D k - D h) * Hyperreal.omega := by
      simp only [hDdef]; ring
    rw [h3, h4]
    field_simp
  rw [e1] at t6
  have h5 := Sn_uniq_B102 t7 t6
  rw [zero_mul, sub_eq_zero] at h5
  exact hne (by rw [hℓ]; exact (Int.cast_injective h5).symm)
end P187
open P187
end P186
open P186 P186.P187
namespace P189
open Classical Polynomial
def Sp_B103 (F : Polynomial Hyperreal) (f : Polynomial ℝ) : Prop :=
  (∀ k, 0 ≤ ArchimedeanClass.mk (F.coeff k)) ∧ stP F = f
lemma Sp_C_B103 {z : Hyperreal} {r : ℝ} (h : St_B83b z r) : Sp_B103 (C z) (C r) :=
  ⟨fun k => by rw [coeff_C]; split_ifs <;> simp [h.1], by rw [(stP_C_X z).1, h.2]⟩
lemma Sp_X_B103 : Sp_B103 X X :=
  ⟨fun k => by rw [coeff_X]; split_ifs <;> simp, (stP_C_X 0).2⟩
lemma Sp_mul_B103 {F1 F2 : Polynomial Hyperreal} {f1 f2 : Polynomial ℝ} (h1 : Sp_B103 F1 f1)
    (h2 : Sp_B103 F2 f2) : Sp_B103 (F1 * F2) (f1 * f2) := by
  obtain ⟨h3, h4⟩ := stP_mul F1 F2 h1.1 h2.1
  exact ⟨h3, by rw [h4, h1.2, h2.2]⟩
lemma Sp_add_B103 {F1 F2 : Polynomial Hyperreal} {f1 f2 : Polynomial ℝ} (h1 : Sp_B103 F1 f1)
    (h2 : Sp_B103 F2 f2) : Sp_B103 (F1 + F2) (f1 + f2) :=
  ⟨fun k => by
    rw [coeff_add]
    exact (le_min (h1.1 k) (h2.1 k)).trans (ArchimedeanClass.min_le_mk_add _ _), by
    rw [stP_add F1 F2 h1.1 h2.1, h1.2, h2.2]⟩
lemma Sp_pow_B103 {F : Polynomial Hyperreal} {f : Polynomial ℝ} (h : Sp_B103 F f) (J : ℕ) :
    Sp_B103 (F ^ J) (f ^ J) := by
  induction J with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, ← C_1]
    exact Sp_C_B103 ⟨by simp, ArchimedeanClass.stdPart_one⟩
  | succ J ih => rw [pow_succ, pow_succ]; exact Sp_mul_B103 ih h
lemma scale_B103 (Lam : Polynomial Hyperreal) (h0 : Lam ≠ 0) (h1 : Lam.natDegree ≤ 1) :
    ∃ (κ c1 c0 : Hyperreal) (r1 r0 : ℝ), Lam = C c1 * X + C c0 ∧ St_B83b (κ * c1) r1 ∧
      St_B83b (κ * c0) r0 ∧ (r1 ≠ 0 ∨ r0 ≠ 0) := by
  obtain ⟨c1, c0, h⟩ := exists_eq_X_add_C_of_natDegree_le_one h1
  have hone : ∀ c : Hyperreal, c ≠ 0 → St_B83b (c⁻¹ * c) 1 := fun c hc => by
    rw [inv_mul_cancel₀ hc]
    exact ⟨by simp, ArchimedeanClass.stdPart_one⟩
  have hfin : ∀ c d : Hyperreal, c ≠ 0 → |d| ≤ |c| → 0 ≤ ArchimedeanClass.mk (c⁻¹ * d) := by
    intro c d hc hcd
    have h2 : |c⁻¹ * d| ≤ |(1 : Hyperreal)| := by
      rw [abs_mul, abs_inv, abs_one, inv_mul_le_one₀ (abs_pos.mpr hc)]
      exact hcd
    have h3 := ArchimedeanClass.mk_le_mk_of_abs h2
    rwa [ArchimedeanClass.mk_one] at h3
  by_cases hle : |c0| ≤ |c1|
  · have hc : c1 ≠ 0 := by
      rintro rfl
      rw [abs_zero, abs_nonpos_iff] at hle
      exact h0 (by rw [h, hle]; simp)
    exact ⟨c1⁻¹, c1, c0, 1, _, h, hone c1 hc, ⟨hfin c1 c0 hc hle, rfl⟩, Or.inl one_ne_zero⟩
  · have hlt := not_le.mp hle
    have hc : c0 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt hlt)
    exact ⟨c0⁻¹, c1, c0, _, 1, h, ⟨hfin c0 c1 hc hlt.le, rfl⟩, hone c0 hc, Or.inr one_ne_zero⟩
namespace P190
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {ρ : Hyperreal} {Lam : Polynomial Hyperreal}
lemma numP_B103 (G H : SimpleGraph (Fin n)) (ρ κ c1 c0 : Hyperreal) (r1 r0 l a e : ℝ)
    (k : ℕ) (i0 : Fin n) (h1 : St_B83b (κ * c1) r1) (h0 : St_B83b (κ * c0) r0)
    (hL : St_B83b (Ltr G k i0) l) (hR : St_B83b (Rr ρ) a)
    (he : St_B83b (Hyperreal.epsilon ^ k) e) :
    Sp_B103 (C κ * numP G H ρ (C c1 * X + C c0) k i0)
      ((C (l - a) + C e * X) ^ Jn G H ρ * (C r1 * (C l + C e * X) + C r0)) := by
  have h2 : C κ * numP G H ρ (C c1 * X + C c0) k i0 =
      (C (Ltr G k i0 - Rr ρ) + C (Hyperreal.epsilon ^ k) * X) ^ Jn G H ρ *
        (C (κ * c1) * (C (Ltr G k i0) + C (Hyperreal.epsilon ^ k) * X) + C (κ * c0)) := by
    unfold numP
    rw [add_comp, mul_comp, C_comp, C_comp, X_comp, C_mul, C_mul]
    ring
  have h3 : St_B83b (Ltr G k i0 - Rr ρ) (l - a) :=
    ⟨(le_min hL.1 hR.1).trans (ArchimedeanClass.min_le_mk_sub _ _), by
      rw [ArchimedeanClass.stdPart_sub hL.1 hR.1, hL.2, hR.2]⟩
  rw [h2]
  have h4 := Sp_mul_B103 (Sp_C_B103 he) Sp_X_B103
  exact Sp_mul_B103 (Sp_pow_B103 (Sp_add_B103 (Sp_C_B103 h3) h4) _)
    (Sp_add_B103 (Sp_mul_B103 (Sp_C_B103 h1) (Sp_add_B103 (Sp_C_B103 hL) h4)) (Sp_C_B103 h0))
lemma nb_card_B103 (G : SimpleGraph (Fin n)) (a : ℕ) (i : Fin n) :
    nb G (Finset.univ.filter fun j => G.degree j = a) i =
      (Finset.univ.filter fun j => G.Adj i j ∧ (G.degree j : ℤ) = a).card := by
  unfold nb aE
  rw [Finset.sum_boole, Finset.filter_filter]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_inj]
  tauto
lemma solve_B103 {a b x y x' y' : ℤ} (hab : a ≠ b) (h1 : x + y = x' + y')
    (h2 : a * x + b * y = a * x' + b * y') : x = x' ∧ y = y' := by
  have h3 : x = x' := mul_left_cancel₀ (sub_ne_zero.mpr hab) (by linear_combination h2 - b * h1)
  exact ⟨h3, by rw [h3] at h1; exact add_left_cancel h1⟩
lemma wc_nb_B103 (G : SimpleGraph (Fin n)) (a b : ℕ) (hab : a ≠ b)
    (h : ∀ j, G.degree j = a ∨ G.degree j = b) (i : Fin n) :
    (G.degree i : ℤ) = nb G (Finset.univ.filter fun j => G.degree j = a) i +
        nb G (Finset.univ.filter fun j => G.degree j = b) i ∧
      wc G 2 i = a * nb G (Finset.univ.filter fun j => G.degree j = a) i +
        b * nb G (Finset.univ.filter fun j => G.degree j = b) i := by
  have h1 : (G.degree i : ℤ) = ∑ j, aE ℤ G i j := by rw [← wc_one]; simp [wc]
  have h2 : wc G 2 i = ∑ j, aE ℤ G i j * (G.degree j : ℤ) := by
    change ∑ j, aE ℤ G i j * wc G 1 j = _
    exact Finset.sum_congr rfl fun j _ => by rw [wc_one]
  rw [h1, h2]
  unfold nb
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_congr rfl fun j _ => ?_
    rcases h j with h | h
    · simp [h, hab]
    · simp [h, hab.symm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rcases h j with h | h
    · simp [h, hab]; ring
    · simp [h, hab.symm]; ring
lemma level_ker_B103 (hP : Pair G H) (a b : ℕ) (ca x1 x2 : ℤ)
    (h : ∀ j, (G.degree j = a ∧ G.degree j ≠ b ∧ wc G 2 j = ca) ∨
      (G.degree j = b ∧ G.degree j ≠ a ∧ (wc G 2 j = x1 ∨ wc G 2 j = x2)))
    (h12 : x1 ≠ x2) : kerM G H (ind fun j => G.degree j = b ∧ wc G 2 j = x1) := by
  intro i
  have h1 := pair_ker_wc hP 2 i
  have h2 : ∑ j, dM G H i j * ind (fun j => G.degree j = a) j = 0 := by
    have := deg_balance hP a i
    convert this
  have h3 : ∑ j, dM G H i j * ind (fun j => G.degree j = b) j = 0 := by
    have := deg_balance hP b i
    convert this
  have h4 : (x1 - x2) * ∑ j, dM G H i j * ind (fun j => G.degree j = b ∧ wc G 2 j = x1) j =
      ∑ j, dM G H i j * wc G 2 j - ca * ∑ j, dM G H i j * ind (fun j => G.degree j = a) j -
        x2 * ∑ j, dM G H i j * ind (fun j => G.degree j = b) j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ind
    rcases h j with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3 | g3⟩
    · rw [ite_eq_right fun h => g2 h.1, ite_eq_left g1, ite_eq_right g2, g3]; ring
    · rw [ite_eq_left ⟨g1, g3⟩, ite_eq_right g2, ite_eq_left g1, g3]; ring
    · rw [ite_eq_right fun h => h12 (h.2.symm.trans g3), ite_eq_right g2, ite_eq_left g1, g3]; ring
  rw [h1, h2, h3] at h4
  have h5 := sub_ne_zero.mpr h12
  simpa [h5] using h4
lemma ker_empty_B103 (P : Fin n → Prop) (h : ∀ j, ¬ P j) : kerM G H (ind P) := fun i =>
  Finset.sum_eq_zero fun j _ => by rw [ind, ite_eq_right (h j), mul_zero]
theorem sec10 (hP : Pair G H) (hρ : PoleData G H ρ) (hL : IsLam G H ρ Lam)
    (h10 : n + 1 = 3 * qIdx G H ρ) : False := by
  obtain ⟨hS, n2, -, n4, n5, -⟩ := narrow15 hP hρ
  obtain ⟨n7, n8⟩ := q_le hP hρ
  have n9 := q_ge_five hP hρ
  obtain ⟨i0, h0⟩ := R0_degree hP hρ hL
  have hmem : ∀ i, i ∈ chg G H := fun i => by rw [hS]; exact Finset.mem_univ i
  obtain ⟨v, hv⟩ : ∃ v, G.degree v ≠ G.degree i0 := by
    by_contra hcon
    push Not at hcon
    have h2 : dS G H ⊆ {G.degree i0} := fun d hd => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_singleton.mpr (hcon j)
    have h3 := Finset.card_le_card h2
    rw [Finset.card_singleton] at h3
    omega
  have hma := lem101 hP hρ hL h10 i0 h0
  have hla : ∀ j, G.degree j = G.degree i0 → wc G 2 j = wc G 2 i0 := fun j hj =>
    lem102 hP hρ hL h10 i0 j h0 hj
  have n4v := n4 v
  have n4i := n4 i0
  have hwin : ∀ j, G.degree j = G.degree i0 ∨ G.degree j = G.degree v := fun j => by
    have := n4 j
    omega
  have hdiff : (G.degree i0 : ℤ) - G.degree v = 1 ∨ (G.degree i0 : ℤ) - G.degree v = -1 := by omega
  have hJ : Jn G H ρ + 1 = 2 * sIdx G H ρ := by unfold Jn; omega
  set a := G.degree i0 with ha
  set b := G.degree v with hb
  have hnb := wc_nb_B103 G a b hv.symm hwin
  by_cases hc : ∀ j, G.degree j = b → wc G 2 j = wc G 2 v
  ·
    have hconst : ∀ i i', G.degree i = G.degree i' → wc G 2 i = wc G 2 i' := fun i i' hd => by
      rcases hwin i with h | h
      · rw [hla i h, hla i' (hd ▸ h)]
      · rw [hc i h, hc i' (hd ▸ h)]
    have heq := equitable_walks G (fun j => (G.degree j : ℤ)) (fun i i' hd c => by
      have hd' : G.degree i = G.degree i' := Int.ofNat_inj.mp hd
      obtain ⟨e1, e2⟩ := hnb i
      obtain ⟨e3, e4⟩ := hnb i'
      rw [hconst i i' hd', e4] at e2
      rw [hd', e3] at e1
      have e5 := solve_B103 (by exact_mod_cast hv.symm) e1 e2
      rw [nb_card_B103, nb_card_B103, nb_card_B103, nb_card_B103, Nat.cast_inj, Nat.cast_inj] at e5
      by_cases hca : c = a
      · rw [hca]; exact e5.1.symm
      · by_cases hcb : c = b
        · rw [hcb]; exact e5.2.symm
        · have hz : ∀ i, (Finset.univ.filter fun j => G.Adj i j ∧ (G.degree j : ℤ) = c).card = 0 := by
            intro i
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro j - ⟨-, h⟩
            rcases hwin j with h' | h'
            · exact hca (by rw [← h, h'])
            · exact hcb (by rw [← h, h'])
          rw [hz, hz])
    obtain ⟨w, -, hwv, hw⟩ := class_two hP (fun j => G.degree j = b)
      (by convert deg_balance hP b) v (hmem v) rfl
    exact hwv (hP.2.2.1 w v fun k => heq k w v (by rw [hw]))
  push Not at hc
  obtain ⟨u, hu, huv⟩ := hc
  have hspread : ∀ i i', G.degree i = b → G.degree i' = b → |wc G 2 i - wc G 2 i'| ≤ 1 := by
    intro i i' hi hi'
    have h1 := spread16 hP hρ (fun j => G.degree j = a) (by convert deg_balance hP a) i i'
      (hi.trans hi'.symm) (by rw [hi, hi'])
    have h2 : |nb G (Finset.univ.filter fun j => G.degree j = a) i -
        nb G (Finset.univ.filter fun j => G.degree j = a) i'| ≤ 1 := by
      have h3 : 2 * |nb G (Finset.univ.filter fun j => G.degree j = a) i -
        nb G (Finset.univ.filter fun j => G.degree j = a) i'| ≤
        (n : ℤ) + 3 - 2 * pIdx G H - 2 * sIdx G H ρ := by convert h1
      omega
    obtain ⟨e1, e2⟩ := hnb i
    obtain ⟨e3, e4⟩ := hnb i'
    rw [hi] at e1
    rw [hi'] at e3
    have e5 : wc G 2 i - wc G 2 i' = ((a : ℤ) - b) *
        (nb G (Finset.univ.filter fun j => G.degree j = a) i -
          nb G (Finset.univ.filter fun j => G.degree j = a) i') := by
      rw [e2, e4]; linear_combination (b : ℤ) * e3 - b * e1
    rw [e5, abs_mul]
    rcases hdiff with h | h <;> rw [h] <;> simpa using h2
  have hlev : ∀ j, G.degree j = b → wc G 2 j = wc G 2 u ∨ wc G 2 j = wc G 2 v := by
    intro j hj
    have h1 := abs_le.mp (hspread j u hj hu)
    have h2 := abs_le.mp (hspread j v hj rfl)
    have h3 := abs_le.mp (hspread u v hu rfl)
    omega
  have hcls : ∀ j, (G.degree j = a ∧ G.degree j ≠ b ∧ wc G 2 j = wc G 2 i0) ∨
      (G.degree j = b ∧ G.degree j ≠ a ∧ (wc G 2 j = wc G 2 u ∨ wc G 2 j = wc G 2 v)) := by
    intro j
    rcases hwin j with h | h
    · exact Or.inl ⟨h, by rw [h]; exact hv.symm, hla j h⟩
    · exact Or.inr ⟨h, by rw [h]; exact hv, hlev j h⟩
  have htcl : ∀ j, j ∈ tcl G 1 v ↔ G.degree j = b := fun j => by
    simp only [tcl, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_one_iff, forall_eq,
      zero_add, wc_one, Nat.cast_inj, hb]
  have hker1 : ∀ c : ℤ, kerM G H (ind fun i => i ∈ tcl G 1 v ∧ wc G (1 + 1) i = c) := by
    intro c
    simp only [htcl]
    by_cases h1 : c = wc G 2 u
    · rw [h1]
      convert level_ker_B103 hP a b _ _ _ hcls huv
    · by_cases h2 : c = wc G 2 v
      · rw [h2]
        convert level_ker_B103 hP a b _ _ _ (fun j => by
          rcases hcls j with h | ⟨h3, h4, h5⟩
          · exact Or.inl h
          · exact Or.inr ⟨h3, h4, h5.symm⟩) huv.symm
      · exact ker_empty_B103 _ fun j hj => by
          rcases hlev j hj.1 with h | h
          · exact h1 (hj.2.symm.trans h)
          · exact h2 (hj.2.symm.trans h)
  obtain ⟨κ, c1, c0, r1, r0, hLam, hr1, hr0, hr⟩ := scale_B103 Lam hL.1 (by
    have := hL.2.1
    omega)
  have hR : St_B83b (Rr ρ) a := ⟨(R_spec hP hρ).2.1, h0⟩
  have hroot : r1 * b + r0 = 0 := by
    by_contra hne
    have hLt : St_B83b (Ltr G 1 v) b := by
      have : Ltr G 1 v = ((b : ℤ) : Hyperreal) := by simp [Ltr, wc_one, hb]
      rw [this]
      exact ⟨ArchimedeanClass.mk_intCast_nonneg _, by rw [ArchimedeanClass.stdPart_intCast]; simp⟩
    have he : St_B83b (Hyperreal.epsilon ^ 1) 0 := by
      rw [pow_one]
      exact ⟨Hyperreal.archimedeanClassMk_epsilon_pos.le, Hyperreal.stdPart_epsilon⟩
    have hN := numP_B103 G H ρ κ c1 c0 r1 r0 b a 0 1 v hr1 hr0 hLt hR he
    rw [← hLam] at hN
    have hNC : (C ((b : ℝ) - a) + C 0 * X) ^ Jn G H ρ * (C r1 * (C (b : ℝ) + C 0 * X) + C r0) =
        C (((b : ℝ) - a) ^ Jn G H ρ * (r1 * b + r0)) := by
      simp only [C_0, zero_mul, add_zero, C_mul, C_pow, C_add]
    rw [hNC] at hN
    have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr fun h => hv (Nat.cast_injective h)
    have hmemv : v ∈ tcl G 1 v := (htcl v).mpr rfl
    have hmemu : u ∈ tcl G 1 v := (htcl u).mpr hu
    obtain ⟨x, hx, hx'⟩ := resid_const (lvls G 1 v) (Finset.one_lt_card.mpr
      ⟨_, Finset.mem_image_of_mem _ hmemu, _, Finset.mem_image_of_mem _ hmemv,
        fun h => huv (Int.cast_injective h)⟩) (lmul G 1 v) (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩) _
      (mul_ne_zero (pow_ne_zero (Jn G H ρ) hba) hne)
    have h1 := split_test hP hρ hL 1 v hker1 κ hN.1 x hx
    rw [hN.2] at h1
    exact hx' h1
  have hr1' : r1 ≠ 0 := by
    rcases hr with h | h
    · exact h
    · rintro rfl
      exact h (by simpa using hroot)
  have hker0 : ∀ c : ℤ, kerM G H (ind fun i => i ∈ tcl G 0 v ∧ wc G (0 + 1) i = c) := by
    intro c
    have h1 : ∀ i, i ∈ tcl G 0 v := fun i => by simp [tcl]
    simp only [h1, true_and, zero_add, wc_one]
    cases c with
    | ofNat d =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_inj]
      convert deg_balance hP d
    | negSucc d => exact ker_empty_B103 _ fun j hj => by omega
  have hN : Sp_B103 (C κ * numP G H ρ Lam 0 v)
      ((X - C (a : ℝ)) ^ Jn G H ρ * (C r1 * (X - C (b : ℝ)))) := by
    have hLt : St_B83b (Ltr G 0 v) 0 := by
      have : Ltr G 0 v = 0 := by simp [Ltr]
      rw [this]
      exact ⟨by simp, ArchimedeanClass.stdPart_zero⟩
    have he : St_B83b (Hyperreal.epsilon ^ 0) 1 := by
      rw [pow_zero]
      exact ⟨by simp, ArchimedeanClass.stdPart_one⟩
    have h1 := numP_B103 G H ρ κ c1 c0 r1 r0 0 a 1 0 v hr1 hr0 hLt hR he
    rw [← hLam] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    have h2 : r0 = -(r1 * b) := by linarith
    rw [h2]
    simp only [C_0, C_1, C_neg, C_mul, C_sub]
    ring
  have hab : (a : ℝ) ≠ b := fun h => hv (Nat.cast_injective h).symm
  have hlv : lvls G 0 v = {(a : ℝ), (b : ℝ)} := by
    ext x
    simp only [lvls, tcl, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, zero_add, wc_one, Int.cast_natCast]
    constructor
    · rintro ⟨j, -, rfl⟩
      rcases hwin j with h | h <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨i0, by simp, rfl⟩
      · exact ⟨v, by simp, rfl⟩
  have hmul : ∀ d : ℕ, lmul G 0 v d = (Finset.univ.filter fun j => G.degree j = d).card := by
    intro d
    simp only [lmul, tcl, zero_add, wc_one, Int.cast_natCast, Nat.cast_inj]
    congr 1
    ext j
    simp
  have hma' : Jn G H ρ < lmul G 0 v a := by rw [hmul]; omega
  have hmb' : 1 < lmul G 0 v b := by
    rw [hmul]
    obtain ⟨w, -, hwv, hw⟩ := class_two hP (fun j => G.degree j = b)
      (by convert deg_balance hP b) v (hmem v) rfl
    exact Finset.one_lt_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, v,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hwv⟩
  have ta := split_test hP hρ hL 0 v hker0 κ hN.1 a (by rw [hlv]; simp)
  have tb := split_test hP hρ hL 0 v hker0 κ hN.1 b (by rw [hlv]; simp)
  rw [hN.2, hlv] at ta tb
  have era : ({(a : ℝ), (b : ℝ)} : Finset ℝ).erase a = {(b : ℝ)} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨by rw [h]; exact hab.symm, Or.inr h⟩⟩
  have erb : ({(a : ℝ), (b : ℝ)} : Finset ℝ).erase b = {(a : ℝ)} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2.resolve_right h.1, fun h => ⟨by rw [h]; exact hab, Or.inl h⟩⟩
  set ma := lmul G 0 v a
  set mb := lmul G 0 v b
  have eab : (X - C (b : ℝ)).eval (a : ℝ) ≠ 0 := by simpa using sub_ne_zero.mpr hab
  have eba : (X - C (a : ℝ)).eval (b : ℝ) ≠ 0 := by simpa using sub_ne_zero.mpr hab.symm
  rw [lvlDen, era, Finset.prod_singleton, resid_shift _ _ _ _ _ (by omega), ite_eq_left hma',
    show (X - C (b : ℝ)) ^ mb = (X - C (b : ℝ)) ^ (mb - 1) * (X - C (b : ℝ)) by
      rw [← pow_succ]; congr 1; omega,
    resid_cancel _ _ _ _ _ (by rw [eval_pow]; exact pow_ne_zero _ eab) eab] at ta
  rw [lvlDen, erb, Finset.prod_singleton,
    show (X - C (a : ℝ)) ^ Jn G H ρ * (C r1 * (X - C (b : ℝ))) =
      (X - C (b : ℝ)) ^ 1 * (C r1 * (X - C (a : ℝ)) ^ Jn G H ρ) by ring,
    resid_shift _ _ _ _ _ (by omega), ite_eq_left hmb',
    show (X - C (a : ℝ)) ^ ma = (X - C (a : ℝ)) ^ (ma - Jn G H ρ) * (X - C (a : ℝ)) ^ Jn G H ρ by
      rw [← pow_add]; congr 1; omega,
    resid_cancel _ _ _ _ _ (by rw [eval_pow]; exact pow_ne_zero _ eba)
      (by rw [eval_pow]; exact pow_ne_zero _ eba)] at tb
  obtain ⟨x, hx, hx'⟩ := resid_const {(a : ℝ), (b : ℝ)} (by rw [Finset.card_pair hab])
    (fun x => if x = a then ma - Jn G H ρ else mb - 1) (fun x _ => by
      split_ifs <;> omega) r1 hr1'
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [lvlDen, era, Finset.prod_singleton, ite_eq_left rfl, ite_eq_right hab.symm] at hx'
    exact hx' ta
  · rw [Finset.mem_singleton.mp hx, lvlDen, erb, Finset.prod_singleton, ite_eq_left rfl,
      ite_eq_right hab.symm] at hx'
    exact hx' tb
end P190
open P190
end P189
open P189 P189.P190
theorem main {n : ℕ} {G H : SimpleGraph (Fin n)} (hP : Pair G H) : False := by
  obtain ⟨ρ, hρ⟩ := pole51 hP
  obtain ⟨Lam, hL⟩ := lam18 hP hρ
  have h15 := narrow15 hP hρ
  have hq := q_le hP hρ
  rcases Nat.lt_or_ge n (3 * qIdx G H ρ) with h | h
  · exact sec10 hP hρ hL (by omega)
  · exact sec9 hP hρ hL h
lemma wc_succ_indicator {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (x : V) :
    wc G (k + 1) x = ∑ y, Set.indicator (G.neighborSet x) (wc G k) y := by
  show ∑ j, aE ℤ G x j * wc G k j = _
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y <;> simp [aE, Set.indicator, h]
theorem rutz : Recon.ClassReconstructible (fun n G => 14 ≤ n ∧ ∀ w : ℕ → Fin n → ℤ,
    (∀ x : Fin n, w 0 x = 1) →
    (∀ k : ℕ, ∀ x : Fin n, w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) →
    ∀ a b : Fin n, (∀ k : ℕ, w k a = w k b) → a = b) := by
  intro n _ G hG H hGH
  obtain ⟨h14, hw⟩ := hG
  by_contra hni
  have hwc : ∀ a b, (∀ k, wc G k a = wc G k b) → a = b :=
    hw (wc G) (fun _ => rfl) (fun k x => wc_succ_indicator G k x)
  obtain ⟨H', hP⟩ := pair_of_hyp h14 G H hwc hGH hni
  exact main hP

theorem final : Recon.Statements.S_found_distinct_walks := by
  exact rutz
end Recon.Checked.R_found_distinct_walks_r1

theorem Recon.Checked.R_found_distinct_walks_r1 : Recon.Statements.S_found_distinct_walks__walk_rigidity → Recon.Statements.S_found_distinct_walks__signed_system → Recon.Statements.S_found_distinct_walks__sign_rows → Recon.Statements.S_found_distinct_walks__residue_powers → Recon.Statements.S_found_distinct_walks :=
  fun h1 h2 h3 h4 =>
    haveI := Fact.mk h1
    haveI := Fact.mk h2
    haveI := Fact.mk h3
    haveI := Fact.mk h4
    Recon.Checked.R_found_distinct_walks_r1.final
