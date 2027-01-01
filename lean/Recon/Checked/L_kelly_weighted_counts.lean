import Mathlib
import Recon.Basic
import Recon.Statements.S_kelly_weighted_counts
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one

/-!
Weighted Kelly lemma (round 92)

Source of the argument: L. Rutz, zenodo 25721868, Lemmas 2.1 and 2.2 (UNVERIFIED preprint).
For a graph `G` on `V` and a real `t > |V|`, `xv t G` is the walk vector `(t I - A)⁻¹ 1`.
-/

namespace Recon.Checked.L_kelly_weighted_counts

open SimpleGraph Classical Polynomial

variable {V W : Type} [Fintype V] [Fintype W]

/-- Real adjacency entries. -/
noncomputable def ad (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The walk vector `(t I - A)⁻¹ 1`. -/
noncomputable def xv (t : ℝ) (G : SimpleGraph V) : V → ℝ :=
  ((t • (1 : Matrix V V ℝ) - Matrix.of (ad G))⁻¹).mulVec (fun _ => 1)

lemma ad_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ ad G u v := by
  unfold ad; split_ifs <;> norm_num

lemma ad_le (G : SimpleGraph V) (u v : V) : ad G u v ≤ 1 := by
  unfold ad; split_ifs <;> norm_num

lemma ad_symm (G : SimpleGraph V) (u v : V) : ad G u v = ad G v u := by
  simp only [ad, G.adj_comm]

/-- Strict diagonal dominance. -/
lemma dom (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t) (y : V → ℝ)
    (h : ∀ v, t * y v = ∑ u, ad G v u * y u) : y = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
  have : Nonempty V := ⟨w⟩
  obtain ⟨v, hv⟩ := Finite.exists_max (fun v => |y v|)
  have hpos : 0 < |y v| := lt_of_lt_of_le (abs_pos.mpr hw) (hv w)
  have h1 : |t * y v| ≤ Fintype.card V * |y v| := by
    rw [h v]
    calc |∑ u, ad G v u * y u| ≤ ∑ u, |ad G v u * y u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, |y v| := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [abs_mul, abs_of_nonneg (ad_nonneg G v u)]
        nlinarith [ad_le G v u, ad_nonneg G v u, hv u, abs_nonneg (y u)]
      _ = _ := by simp
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) ht
  rw [abs_mul, abs_of_pos ht0] at h1
  nlinarith

lemma mulVec_eq (G : SimpleGraph V) (t : ℝ) (y : V → ℝ) (v : V) :
    (t • (1 : Matrix V V ℝ) - Matrix.of (ad G)).mulVec y v
      = t * y v - ∑ u, ad G v u * y u := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct]

lemma isUnit_mat (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t) :
    IsUnit (t • (1 : Matrix V V ℝ) - Matrix.of (ad G)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y z hyz
  have := dom G ht (y - z) (fun v => by
    have h := congrFun hyz v
    simp only [mulVec_eq] at h
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith)
  exact sub_eq_zero.mp this

/-- The walk equation. -/
lemma xv_eq (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t) (v : V) :
    t * xv t G v = 1 + ∑ u, ad G v u * xv t G u := by
  have h := mulVec_eq G t (xv t G) v
  have h' : (t • (1 : Matrix V V ℝ) - Matrix.of (ad G)).mulVec (xv t G) = fun _ => 1 := by
    rw [xv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mat G ht)), Matrix.one_mulVec]
  rw [h'] at h
  linarith

lemma xv_unique (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t) (y : V → ℝ)
    (h : ∀ v, t * y v = 1 + ∑ u, ad G v u * y u) : y = xv t G := by
  refine sub_eq_zero.mp (dom G ht (y - xv t G) fun v => ?_)
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  linarith [h v, xv_eq G ht v]

lemma xv_pos (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t) (v : V) :
    0 < xv t G v := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨m, hm⟩ := Finite.exists_min (xv t G)
  refine lt_of_lt_of_le ?_ (hm v)
  by_contra hle
  push Not at hle
  have h1 : Fintype.card V * xv t G m ≤ ∑ u, ad G m u * xv t G u := by
    calc (Fintype.card V : ℝ) * xv t G m = ∑ _u : V, xv t G m := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun u _ => ?_
        nlinarith [ad_le G m u, ad_nonneg G m u, hm u]
  have h2 := xv_eq G ht m
  nlinarith

/-! Induced embeddings as functions -/

/-- `φ` is an induced embedding of `F` in `G`. -/
def IsInd (F : SimpleGraph W) (G : SimpleGraph V) (φ : W → V) : Prop :=
  Function.Injective φ ∧ ∀ a b, G.Adj (φ a) (φ b) ↔ F.Adj a b

/-- Sum of `f` over the induced embeddings of `F` in `G`. -/
noncomputable def indSum {R : Type*} [AddCommMonoid R] (F : SimpleGraph W) (G : SimpleGraph V)
    (f : (W → V) → R) : R :=
  ∑ φ : W → V, if IsInd F G φ then f φ else 0

/-- Weighted count with weights `x` and exponents `e`. -/
noncomputable def wt (F : SimpleGraph W) (G : SimpleGraph V) (x : V → ℝ) (e : W → ℕ) : ℝ :=
  indSum F G fun φ => ∏ a, x (φ a) ^ e a

/-- `F` with a new vertex adjacent to exactly `J`. -/
def ext (F : SimpleGraph W) (J : Finset W) : SimpleGraph (Option W) where
  Adj p q := match p, q with
    | some a, some b => F.Adj a b
    | some a, none => a ∈ J
    | none, some b => b ∈ J
    | none, none => False
  symm := ⟨fun p q h => by
    rcases p with _ | p <;> rcases q with _ | q
    · exact h
    · exact h
    · exact h
    · exact (F.adj_comm _ _).mp h⟩
  loopless := ⟨fun p h => by
    rcases p with _ | p
    · exact h
    · exact F.irrefl h⟩

/-- Extension of a map by the image of the new vertex. -/
def cons (φ : W → V) (i : V) : Option W → V := fun o => o.elim i φ

/-- Attachment set of an outside vertex. -/
noncomputable def att (G : SimpleGraph V) (φ : W → V) (i : V) : Finset W :=
  Finset.univ.filter (fun a => G.Adj (φ a) i)

lemma isInd_cons (F : SimpleGraph W) (G : SimpleGraph V) (J : Finset W) (φ : W → V) (i : V) :
    IsInd (ext F J) G (cons φ i) ↔ IsInd F G φ ∧ i ∉ Set.range φ ∧ J = att G φ i := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun a b hab => ?_, fun a b => h2 (some a) (some b)⟩, ?_, ?_⟩
    · exact Option.some_injective _ (h1 (a₁ := some a) (a₂ := some b) hab)
    · rintro ⟨a, ha⟩
      have := h1 (a₁ := some a) (a₂ := none) ha
      cases this
    · ext a
      rw [att, Finset.mem_filter]
      have := h2 (some a) none
      exact ⟨fun h => ⟨Finset.mem_univ _, this.mpr h⟩, fun h => this.mp h.2⟩
  · rintro ⟨⟨h1, h2⟩, h3, rfl⟩
    constructor
    · intro p q hpq
      rcases p with _ | p <;> rcases q with _ | q
      · rfl
      · exact absurd ⟨q, hpq.symm⟩ h3
      · exact absurd ⟨p, hpq⟩ h3
      · exact congrArg some (h1 hpq)
    · intro p q
      have hm : ∀ a, a ∈ att G φ i ↔ G.Adj (φ a) i := fun a => by simp [att]
      rcases p with _ | p <;> rcases q with _ | q
      · exact ⟨fun h => (G.irrefl h).elim, fun h => h.elim⟩
      · exact (G.adj_comm _ _).trans (hm q).symm
      · exact (hm p).symm
      · exact h2 p q

lemma sum_cons {R : Type*} [AddCommMonoid R] [DecidableEq (Option W)] (f : (Option W → V) → R) :
    ∑ ψ, f ψ = ∑ φ : W → V, ∑ i : V, f (cons φ i) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.piOptionEquivProd (β := fun _ => V)).trans
    (Equiv.prodComm _ _)) _ _ fun ψ => ?_
  congr 1
  funext o
  rcases o with _ | a <;> rfl

/-- Summing over all one-vertex extensions is summing over outside vertices. -/
lemma sum_ext {R : Type*} [CommSemiring R] (F : SimpleGraph W) (G : SimpleGraph V)
    (c : Finset W → R) (f : (Option W → V) → R) :
    ∑ J : Finset W, c J * indSum (ext F J) G f
      = indSum F G fun φ =>
          ∑ i : V, (if i ∉ Set.range φ then c (att G φ i) * f (cons φ i) else 0) := by
  unfold indSum
  simp_rw [sum_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_comm]
  by_cases h : IsInd F G φ
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ Set.range φ
    · rw [ite_eq_left hi, Finset.sum_eq_single (att G φ i)]
      · rw [ite_eq_left ((isInd_cons F G _ φ i).mpr ⟨h, hi, rfl⟩)]
      · intro J _ hJ
        rw [ite_eq_right (fun h' => hJ ((isInd_cons F G _ φ i).mp h').2.2), mul_zero]
      · simp
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun J _ => ?_
      rw [ite_eq_right (fun h' => hi ((isInd_cons F G _ φ i).mp h').2.1), mul_zero]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun J _ => ?_
    rw [ite_eq_right (fun h' => h ((isInd_cons F G _ φ i).mp h').1), mul_zero]

/-- Split a sum over `V` along the image of an injection. -/
lemma sum_split {R : Type*} [AddCommMonoid R] {φ : W → V} (hφ : Function.Injective φ)
    (f : V → R) :
    ∑ i, f i = ∑ a, f (φ a) + ∑ i, if i ∉ Set.range φ then f i else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (g := φ) (fun a _ b _ h => hφ h),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Set.range φ)]
  congr 2
  ext i
  simp

/-- The walk equation at an image vertex. -/
lemma xv_at (F : SimpleGraph W) (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t)
    {φ : W → V} (h : IsInd F G φ) (a : W) :
    t * xv t G (φ a) = 1 + ∑ b, ad F a b * xv t G (φ b)
      + ∑ i, if i ∉ Set.range φ then ad G (φ a) i * xv t G i else 0 := by
  rw [xv_eq G ht, sum_split h.1, add_assoc]
  congr 3
  funext b
  simp only [ad, h.2 a b]

/-- Identity behind the unit recurrence. -/
lemma gamma (F : SimpleGraph W) (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t)
    (hF : (Fintype.card W : ℝ) < t) {φ : W → V} (h : IsInd F G φ) :
    ∑ i, xv t G i - ∑ a, xv t F a
      = ∑ i, if i ∉ Set.range φ then (1 + ∑ a ∈ att G φ i, xv t F a) * xv t G i else 0 := by
  have h1 : ∑ a, xv t G (φ a) = ∑ a, xv t F a
      + ∑ a, xv t F a * ∑ i, (if i ∉ Set.range φ then ad G (φ a) i * xv t G i else 0) := by
    have e1 : ∑ a, xv t F a * (t * xv t G (φ a)) = ∑ a, xv t F a
        + ∑ a, ∑ b, xv t F a * (ad F a b * xv t G (φ b))
        + ∑ a, xv t F a * ∑ i, (if i ∉ Set.range φ then ad G (φ a) i * xv t G i else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [xv_at F G ht h, mul_add, mul_add, mul_one, Finset.mul_sum]
    have e2 : ∑ a, xv t F a * (t * xv t G (φ a)) = ∑ a, xv t G (φ a)
        + ∑ a, ∑ b, xv t F a * (ad F a b * xv t G (φ b)) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := xv_eq F hF a
      calc xv t F a * (t * xv t G (φ a)) = (t * xv t F a) * xv t G (φ a) := by ring
        _ = _ := by
          rw [this, add_mul, one_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [ad_symm F a b]; ring
    linarith
  rw [sum_split h.1 (xv t G), h1]
  have h2 : ∑ a, xv t F a * ∑ i, (if i ∉ Set.range φ then ad G (φ a) i * xv t G i else 0)
      = ∑ i, if i ∉ Set.range φ then (∑ a ∈ att G φ i, xv t F a) * xv t G i else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ Set.range φ
    · simp only [ite_eq_left hi, att, Finset.sum_filter, Finset.sum_mul, ad]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    · simp only [ite_eq_right hi, mul_zero, Finset.sum_const_zero]
  rw [h2]
  have h3 : ∀ i, (if i ∉ Set.range φ then (1 + ∑ a ∈ att G φ i, xv t F a) * xv t G i else 0)
      = (if i ∉ Set.range φ then xv t G i else 0)
        + (if i ∉ Set.range φ then (∑ a ∈ att G φ i, xv t F a) * xv t G i else 0) := by
    intro i; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib]
  ring

lemma prod_cons (x : V → ℝ) (φ : W → V) (i : V) (e : Option W → ℕ) :
    ∏ o, x (cons φ i o) ^ e o = x i ^ e none * ∏ a, x (φ a) ^ e (some a) := by
  rw [Fintype.prod_option]; rfl

/-- Recurrence (1): unit exponents. -/
lemma rec_unit (F : SimpleGraph W) (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t)
    (hF : (Fintype.card W : ℝ) < t) :
    (∑ i, xv t G i - ∑ a, xv t F a) * wt F G (xv t G) (fun _ => 1)
      = ∑ J : Finset W, (1 + ∑ a ∈ J, xv t F a) * wt (ext F J) G (xv t G) (fun _ => 1) := by
  unfold wt
  rw [sum_ext F G (fun J => 1 + ∑ a ∈ J, xv t F a)]
  unfold indSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : IsInd F G φ
  · rw [ite_eq_left h, ite_eq_left h, gamma F G ht hF h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ Set.range φ
    · rw [ite_eq_left hi, ite_eq_left hi, prod_cons]; ring
    · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Recurrence (2): raise one exponent. -/
lemma rec_exp (F : SimpleGraph W) (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t)
    (e : W → ℕ) (a : W) :
    t * wt F G (xv t G) (e + Pi.single a 1)
      = wt F G (xv t G) e + ∑ b, ad F a b * wt F G (xv t G) (e + Pi.single b 1)
        + ∑ J : Finset W, (if a ∈ J then 1 else 0) *
            wt (ext F J) G (xv t G) (fun o => o.elim 1 e) := by
  have hs : ∀ (φ : W → V) (b : W), ∏ c, xv t G (φ c) ^ (e + Pi.single b 1 : W → ℕ) c
      = xv t G (φ b) * ∏ c, xv t G (φ c) ^ e c := by
    intro φ b
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single b]
    · simp
    · intro c _ hc; simp [Pi.single_eq_of_ne hc]
    · simp
  unfold wt
  rw [sum_ext F G (fun J => if a ∈ J then (1 : ℝ) else 0)]
  unfold indSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := W)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : IsInd F G φ
  · simp only [ite_eq_left h, hs, prod_cons, Option.elim]
    rw [← mul_assoc, xv_at F G ht h a, add_mul, add_mul, one_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∉ Set.range φ
      · simp only [ite_eq_left hi, att, Finset.mem_filter, Finset.mem_univ, true_and, ad, pow_one]
        ring
      · simp only [ite_eq_right hi, zero_mul]
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero, add_zero]

/-! Matched pairs of graphs -/

open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one in
/-- Aligned Hagos: equal walk counts at every vertex. -/
lemma walks_al {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) (k : ℕ) (v : Fin n) :
    ww (G.adjMatrix ℤ) k v = ww (K.adjMatrix ℤ) k v := by
  have hgG := good (G.adjMatrix ℤ) (G.isSymm_adjMatrix)
  have hgK := good (K.adjMatrix ℤ) (K.isSymm_adjMatrix)
  have e1 : (fun k v => tr (del (K.adjMatrix ℤ) v) k) = (fun k v => tr (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v).some k).1
  have e2 : (fun k v => WW (del (K.adjMatrix ℤ) v) k) = (fun k v => WW (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v).some k).2
  rw [e1, e2] at hgK
  exact (hagos_induction (by simpa using hn) _ _ _ _ _ _ _ _ _ _ hgG hgK k).2.2.2 v

open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one in
/-- Real walk counts. -/
noncomputable def wr {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) : ℝ :=
  (ww (G.adjMatrix ℤ) k v : ℝ)

lemma wr_zero {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : wr G 0 v = 1 := by
  simp [wr, Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one.ww,
    Matrix.one_apply]

lemma wr_succ {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) :
    wr G (k + 1) v = ∑ u, ad G v u * wr G k u := by
  unfold wr
  rw [Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one.ww_succ]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [ad, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Row sums of the two adjacency matrices agree. -/
lemma deg_al {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) (v : Fin n) :
    ∑ u, ad G v u = ∑ u, ad K v u := by
  have h1 := wr_succ G 0 v
  have h2 := wr_succ K 0 v
  simp only [wr_zero, mul_one] at h1 h2
  rw [← h1, ← h2, wr, wr, walks_al hn G K g]

/-- Target 1, aligned. -/
lemma xv_al {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) {t : ℝ} (ht : (n : ℝ) < t) :
    xv t G = xv t K := by
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  have hw : ∀ k, wr G k = wr K k := fun k => funext fun v => by
    rw [wr, wr, walks_al hn G K g]
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (wr G))
  let A : SimpleGraph (Fin n) → (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := fun X => (Matrix.of (ad X)).mulVecLin
  have hA : ∀ X y v, A X y v = ∑ u, ad X v u * y u := fun X y v => by
    simp [A, Matrix.mulVec, dotProduct]
  have hAw : ∀ X k, A X (wr X k) = wr X (k + 1) := fun X k => funext fun v => by
    rw [hA, wr_succ]
  have hAS : ∀ y ∈ S, A G y ∈ S ∧ A G y = A K y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      refine ⟨by rw [hAw]; exact Submodule.subset_span ⟨k + 1, rfl⟩, ?_⟩
      rw [hAw, hw k, hAw, hw]
    | zero => simp
    | add y z _ _ h1 h2 =>
      rw [map_add, map_add, h1.2, h2.2]
      exact ⟨S.add_mem (h1.2 ▸ h1.1) (h2.2 ▸ h2.1), rfl⟩
    | smul c y _ h1 =>
      rw [map_smul, map_smul, h1.2]
      exact ⟨S.smul_mem c (h1.2 ▸ h1.1), rfl⟩
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := t • LinearMap.id - A G
  have hL : ∀ y v, L y v = t * y v - ∑ u, ad G v u * y u := fun y v => by
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hA]
  have hLS : ∀ y ∈ S, L y ∈ S := fun y hy =>
    S.sub_mem (S.smul_mem t hy) (hAS y hy).1
  have hinj : Function.Injective (L.restrict hLS) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext
    refine dom G ht' y.1 fun v => ?_
    have h := congrFun (congrArg Subtype.val hy) v
    rw [LinearMap.coe_restrict_apply, hL] at h
    have h0 : ((0 : S) : Fin n → ℝ) v = 0 := rfl
    rw [h0] at h
    linarith
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj
    ⟨wr G 0, Submodule.subset_span ⟨0, rfl⟩⟩
  have hy1 : ∀ v, t * y.1 v = 1 + ∑ u, ad G v u * y.1 u := fun v => by
    have h := congrFun (congrArg Subtype.val hy) v
    rw [LinearMap.coe_restrict_apply, hL] at h
    change _ = wr G 0 v at h
    rw [wr_zero] at h
    linarith
  rw [← xv_unique G ht' y.1 hy1]
  refine xv_unique K ht' y.1 fun v => ?_
  rw [hy1 v, ← hA, ← hA, (hAS y.1 y.2).2]

/-- Kelly at one omitted vertex. -/
lemma kelly_v {R : Type*} [AddCommMonoid R] {n : ℕ} (F : SimpleGraph W)
    (G K : SimpleGraph (Fin n)) (v : Fin n) (e : Recon.card G v ≃g Recon.card K v) (c : R) :
    ∑ φ : W → Fin n, (if IsInd F G φ ∧ v ∉ Set.range φ then c else 0)
      = ∑ φ : W → Fin n, (if IsInd F K φ ∧ v ∉ Set.range φ then c else 0) := by
  obtain ⟨p, hp, hadj⟩ : ∃ p : Fin n ≃ Fin n, p v = v ∧
      ∀ x y, x ≠ v → y ≠ v → (K.Adj (p x) (p y) ↔ G.Adj x y) :=
    ⟨Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric.extE e,
      Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric.extE_a e,
      Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric.extE_adj e⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl W) p) _ _ fun φ => ?_
  have hc : (Equiv.arrowCongr (Equiv.refl W) p) φ = p ∘ φ := rfl
  rw [hc]
  have hr : v ∉ Set.range (p ∘ φ) ↔ v ∉ Set.range φ := by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, p.injective (by rw [hp]; exact ha)⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [Function.comp_apply, ha, hp]⟩
  have hi : (IsInd F G φ ∧ v ∉ Set.range φ) ↔ (IsInd F K (p ∘ φ) ∧ v ∉ Set.range (p ∘ φ)) := by
    rw [hr]
    refine and_congr_left fun hv => ?_
    have hne : ∀ a, φ a ≠ v := fun a h => hv ⟨a, h⟩
    refine and_congr (p.injective.of_comp_iff φ).symm ?_
    refine forall_congr' fun a => forall_congr' fun b => ?_
    rw [Function.comp_apply, Function.comp_apply, hadj _ _ (hne a) (hne b)]
  exact if_congr hi rfl rfl

/-- Kelly for data depending only on the omitted vertex. -/
lemma kelly_sum {R : Type*} [AddCommMonoid R] {n : ℕ} (F : SimpleGraph W)
    (G K : SimpleGraph (Fin n)) (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v))
    (c : Fin n → R) :
    (indSum F G fun φ => ∑ i, if i ∉ Set.range φ then c i else 0)
      = indSum F K fun φ => ∑ i, if i ∉ Set.range φ then c i else 0 := by
  have h : ∀ X : SimpleGraph (Fin n),
      (indSum F X fun φ => ∑ i, if i ∉ Set.range φ then c i else 0)
        = ∑ i, ∑ φ : W → Fin n, if IsInd F X φ ∧ i ∉ Set.range φ then c i else 0 := by
    intro X
    unfold indSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases hX : IsInd F X φ <;> simp [hX]
  rw [h, h]
  exact Finset.sum_congr rfl fun i _ => kelly_v F G K i (g i).some _

/-! The generating polynomial in `c` -/

/-- Outside vertices of `φ`. -/
noncomputable def out (φ : W → V) : Finset V := Finset.univ.filter (fun i => i ∉ Set.range φ)

/-- `Σ_φ Π_a x(φ a) · Π_{i outside} (1 + x_i X)`. -/
noncomputable def gp (F : SimpleGraph W) (G : SimpleGraph V) (x : V → ℝ) : ℝ[X] :=
  indSum F G fun φ => C (∏ a, x (φ a)) * ∏ i ∈ out φ, (1 + C (x i) * X)

lemma gp_eval (F : SimpleGraph W) (G : SimpleGraph V) (x : V → ℝ) (c : ℝ) :
    (gp F G x).eval c = indSum F G fun φ => (∏ a, x (φ a)) * ∏ i ∈ out φ, (1 + x i * c) := by
  unfold gp indSum
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  split_ifs
  · simp [Polynomial.eval_prod]
  · simp

lemma gp_zero (F : SimpleGraph W) (G : SimpleGraph V) (x : V → ℝ) :
    (gp F G x).eval 0 = wt F G x fun _ => 1 := by
  rw [gp_eval]; simp [wt]

lemma out_cons (φ : W → V) (i : V) : out (cons φ i) = (out φ).erase i := by
  ext j
  simp only [out, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Set.mem_range,
    not_exists]
  constructor
  · intro h
    exact ⟨fun e => h none e.symm, fun a => h (some a)⟩
  · rintro ⟨h1, h2⟩ (_ | a)
    · exact fun e => h1 e.symm
    · exact h2 a

lemma gp_deriv (F : SimpleGraph W) (G : SimpleGraph V) (x : V → ℝ) :
    derivative (gp F G x) = ∑ J : Finset W, gp (ext F J) G x := by
  have h := sum_ext F G (fun _ => (1 : ℝ[X]))
    (fun ψ => C (∏ a, x (ψ a)) * ∏ i ∈ out ψ, (1 + C (x i) * X))
  simp only [one_mul] at h
  unfold gp
  rw [h]
  unfold indSum
  rw [Polynomial.derivative_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  split_ifs
  · beta_reduce
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset, Finset.mul_sum,
      ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [out_cons, Fintype.prod_option]
    simp only [cons, Option.elim, derivative_add, derivative_one, derivative_C_mul, derivative_X,
      mul_one, zero_add, C_mul]
    ring
  · simp

/-- An injection from a set of size `n - 1` misses exactly one vertex. -/
lemma miss {φ : W → V} (hφ : Function.Injective φ) (hW : Fintype.card W + 1 = Fintype.card V) :
    ∃ v, out φ = {v} := by
  have h : out φ = (Finset.univ.image φ)ᶜ := by ext i; simp [out]
  rw [← Finset.card_eq_one, h, Finset.card_compl, Finset.card_image_of_injective _ hφ,
    Finset.card_univ]
  omega

/-- Contribution of the omitted vertex `i` for patterns of order `n - 1`. -/
noncomputable def bs (x : V → ℝ) (i : V) : ℝ[X] :=
  C (∏ j ∈ Finset.univ.erase i, x j) * (1 + C (x i) * X)

lemma gp_base_form (F : SimpleGraph W) (G : SimpleGraph V) (x : V → ℝ)
    (hW : Fintype.card W + 1 = Fintype.card V) :
    gp F G x = indSum F G fun φ => ∑ i, if i ∉ Set.range φ then bs x i else 0 := by
  unfold gp indSum bs
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : IsInd F G φ
  · rw [ite_eq_left h, ite_eq_left h]
    beta_reduce
    rw [← Finset.sum_filter]
    obtain ⟨v, hv⟩ := miss h.1 hW
    change _ = ∑ i ∈ out φ, _
    rw [hv, Finset.sum_singleton, Finset.prod_singleton]
    congr 2
    rw [← Finset.prod_image (f := x) (g := φ) (s := Finset.univ) fun a _ b _ e => h.1 e]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    have hi : i ∈ out φ ↔ i = v := by rw [hv, Finset.mem_singleton]
    simp only [out, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [Ne, ← hi, not_not]
  · rw [ite_eq_right h, ite_eq_right h]

lemma gp_base {n : ℕ} (F : SimpleGraph W) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) (x : Fin n → ℝ)
    (hW : Fintype.card W + 1 = n) : gp F G x = gp F K x := by
  rw [gp_base_form F G x (by simpa using hW), gp_base_form F K x (by simpa using hW)]
  convert kelly_sum F G K g (bs x)

/-- A zero factor in (1) means there is no embedding. -/
lemma wt_zero (F : SimpleGraph W) (G : SimpleGraph V) {t : ℝ} (ht : (Fintype.card V : ℝ) < t)
    (hW : Fintype.card W < Fintype.card V) (h0 : ∑ i, xv t G i - ∑ a, xv t F a = 0)
    (e : W → ℕ) : wt F G (xv t G) e = 0 := by
  have hF : (Fintype.card W : ℝ) < t := lt_trans (by exact_mod_cast hW) ht
  unfold wt indSum
  refine Finset.sum_eq_zero fun φ _ => ?_
  rw [ite_eq_right]
  intro h
  rw [gamma F G ht hF h] at h0
  have hpos : ∀ i, 0 < (1 + ∑ a ∈ att G φ i, xv t F a) * xv t G i := fun i =>
    mul_pos (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun a _ => (xv_pos F hF a).le)) (xv_pos G ht i)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    split_ifs
    · exact le_rfl
    · exact (hpos i).le).mp h0
  have hs : Function.Surjective φ := by
    intro i
    by_contra hi
    have := h1 i (Finset.mem_univ _)
    rw [ite_eq_left (show i ∉ Set.range φ from hi)] at this
    exact (hpos i).ne' this
  exact absurd (Fintype.card_le_of_surjective φ hs) (by omega)

/-- Target 2, aligned. -/
lemma unit_al {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) {t : ℝ} (ht : (n : ℝ) < t) (d : ℕ) :
    ∀ (W : Type) [Fintype W] (F : SimpleGraph W), Fintype.card W + (d + 1) = n →
      wt F G (xv t G) (fun _ => 1) = wt F K (xv t K) (fun _ => 1) := by
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  have hx := xv_al hn G K g ht
  induction d with
  | zero =>
    intro W _ F hW
    rw [← gp_zero, ← gp_zero, hx, gp_base F G K g _ hW]
  | succ d ih =>
    intro W _ F hW
    have hlt : Fintype.card W < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have hF : (Fintype.card W : ℝ) < t := lt_trans (by exact_mod_cast hlt) ht'
    have h1 := rec_unit F G ht' hF
    have h2 := rec_unit F K ht' hF
    have h3 : ∀ J : Finset W, wt (ext F J) G (xv t G) (fun _ => 1)
        = wt (ext F J) K (xv t K) (fun _ => 1) := fun J =>
      ih (Option W) (ext F J) (by rw [Fintype.card_option]; omega)
    simp_rw [h3] at h1
    rw [← h2, hx] at h1
    by_cases h0 : ∑ i, xv t K i - ∑ a, xv t F a = 0
    · rw [wt_zero F G ht' hlt (by rw [hx]; exact h0), wt_zero F K ht' hlt h0]
    · rw [hx]; exact mul_left_cancel₀ h0 h1

/-- Target 3, aligned, by induction on the excess. -/
lemma exp_al {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) {t : ℝ} (ht : (n : ℝ) < t) (E : ℕ) :
    ∀ (W : Type) [Fintype W] (F : SimpleGraph W) (e : W → ℕ), (∀ a, 1 ≤ e a) →
      ∑ a, e a = Fintype.card W + E → ∑ a, e a < n →
      wt F G (xv t G) e = wt F K (xv t K) e := by
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  induction E with
  | zero =>
    intro W _ F e he hE hlt
    have h1 : e = fun _ => 1 := by
      have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ : W => 1) (g := e)
        fun a _ => he a).mp (by rw [hE]; simp)
      exact funext fun a => (h a (Finset.mem_univ _)).symm
    subst h1
    refine unit_al hn G K g ht (n - Fintype.card W - 1) W F ?_
    simp at hlt
    omega
  | succ E ih =>
    intro W _ F e' he hE hlt
    obtain ⟨a, ha⟩ : ∃ a, 2 ≤ e' a := by
      by_contra hno
      push Not at hno
      have : ∑ a, e' a ≤ ∑ _a : W, 1 := Finset.sum_le_sum fun a _ => by have := hno a; omega
      simp at this
      omega
    let e : W → ℕ := e' - Pi.single a 1
    have hee : e' = e + Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [e]; omega
      · simp [e, Pi.single_eq_of_ne hb]
    have he1 : ∀ b, 1 ≤ e b := by
      intro b
      by_cases hb : b = a
      · subst hb; simp [e]; omega
      · simpa [e, Pi.single_eq_of_ne hb] using he b
    have hs : ∑ b, e' b = ∑ b, e b + 1 := by
      rw [hee]; simp [Finset.sum_add_distrib]
    have hW : Fintype.card W < n := by
      have : ∑ _a : W, 1 ≤ ∑ a, e' a := Finset.sum_le_sum fun a _ => he a
      simp at this
      omega
    have hF : (Fintype.card W : ℝ) < t := lt_trans (by exact_mod_cast hW) ht
    have h1 := ih W F e he1 (by omega) (by omega)
    have h2 : ∀ J : Finset W, wt (ext F J) G (xv t G) (fun o => o.elim 1 e)
        = wt (ext F J) K (xv t K) (fun o => o.elim 1 e) := fun J => by
      have hso : ∑ o : Option W, o.elim 1 e = 1 + ∑ b, e b := by rw [Fintype.sum_option]; rfl
      refine ih (Option W) (ext F J) _ ?_ ?_ ?_
      · rintro (_ | b)
        · exact le_rfl
        · exact he1 b
      · rw [hso, Fintype.card_option]; omega
      · rw [hso]; omega
    have h3 := dom F hF (fun b => wt F G (xv t G) (e + Pi.single b 1)
      - wt F K (xv t K) (e + Pi.single b 1)) fun b => by
        have hG := rec_exp F G ht' e b
        have hK := rec_exp F K ht' e b
        simp_rw [h1, h2] at hG
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith
    rw [hee]
    exact sub_eq_zero.mp (congrFun h3 a)

/-- Target 5, aligned: the generating polynomials agree. -/
lemma gp_al {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) {t : ℝ} (ht : (n : ℝ) < t) (d : ℕ) :
    ∀ (W : Type) [Fintype W] (F : SimpleGraph W), Fintype.card W + (d + 1) = n →
      gp F G (xv t G) = gp F K (xv t K) := by
  have hx := xv_al hn G K g ht
  induction d with
  | zero =>
    intro W _ F hW
    rw [hx, gp_base F G K g _ hW]
  | succ d ih =>
    intro W _ F hW
    have h1 : derivative (gp F G (xv t G) - gp F K (xv t K)) = 0 := by
      rw [derivative_sub, gp_deriv, gp_deriv, sub_eq_zero]
      exact Finset.sum_congr rfl fun J _ =>
        ih (Option W) (ext F J) (by rw [Fintype.card_option]; omega)
    have h2 : (gp F G (xv t G) - gp F K (xv t K)).eval 0 = 0 := by
      rw [eval_sub, gp_zero, gp_zero, unit_al hn G K g ht (d + 1) W F hW, sub_self]
    have h3 := Polynomial.eq_C_of_derivative_eq_zero h1
    rw [h3, eval_C] at h2
    rw [h2, C_0] at h3
    exact sub_eq_zero.mp h3

/-! Transfer to an arbitrary matching and to embeddings -/

lemma finsum_emb (F : SimpleGraph W) (G : SimpleGraph V) (f : (W → V) → ℝ) :
    ∑ᶠ φ : F ↪g G, f φ = indSum F G f := by
  let E : (F ↪g G) ≃ {φ : W → V // IsInd F G φ} :=
    { toFun := fun φ => ⟨φ, φ.injective, fun _ _ => φ.map_rel_iff⟩
      invFun := fun φ => ⟨⟨φ.1, φ.2.1⟩, fun {a b} => φ.2.2 a b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv E.symm, finsum_eq_sum_of_fintype, indSum, ← Finset.sum_filter]
  exact (Finset.sum_subtype (p := IsInd F G) _ (fun φ => by simp) f).symm

lemma indSum_comap {n : ℕ} (F : SimpleGraph W) (H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (f : (W → Fin n) → ℝ) :
    indSum F (H.comap σ) (fun φ => f (σ ∘ φ)) = indSum F H f := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl W) σ) _ _ fun φ => ?_
  have hc : (Equiv.arrowCongr (Equiv.refl W) σ) φ = σ ∘ φ := rfl
  rw [hc]
  refine if_congr (and_congr (σ.injective.of_comp_iff φ).symm Iff.rfl) rfl rfl

lemma xv_comap {n : ℕ} (H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) {t : ℝ} (ht : (n : ℝ) < t)
    (v : Fin n) : xv t (H.comap σ) v = xv t H (σ v) := by
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  refine (congrFun (xv_unique (H.comap σ) ht' (fun v => xv t H (σ v)) fun v => ?_) v).symm
  rw [xv_eq H ht', ← Equiv.sum_comp σ]
  rfl

lemma align {n : ℕ} (G H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : ∀ v, Nonempty (Recon.card G v ≃g Recon.card H (σ v))) (v : Fin n) :
    Nonempty (Recon.card G v ≃g Recon.card (H.comap σ) v) :=
  ⟨(hσ v).some.trans (Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric.isoOn
    (G := H.comap σ) (H := H) σ ({v}ᶜ : Set (Fin n)) ({σ v}ᶜ : Set (Fin n))
    (fun a => by simp) (fun a b _ _ => Iff.rfl)).symm⟩

/-- **Target 1.** Matched vertices have equal walk values. -/
theorem walk_value_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : ∀ v, Nonempty (Recon.card G v ≃g Recon.card H (σ v))) (t : ℝ) (ht : (n : ℝ) < t)
    (v : Fin n) : xv t H (σ v) = xv t G v := by
  rw [← xv_comap H σ ht, xv_al hn G _ (align G H σ hσ) ht]

/-- **Targets 2 and 3.** The weighted Kelly lemma: exponents at least one, total below `n`. -/
theorem weighted_kelly {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hGH : Recon.Hypomorphic G H) (t : ℝ) (ht : (n : ℝ) < t) {W : Type} [Fintype W]
    (F : SimpleGraph W) (e : W → ℕ) (he : ∀ a, 1 ≤ e a) (hlt : ∑ a, e a < n) :
    ∑ᶠ φ : F ↪g G, ∏ a, xv t G (φ a) ^ e a = ∑ᶠ φ : F ↪g H, ∏ a, xv t H (φ a) ^ e a := by
  obtain ⟨σ, hσ⟩ := hGH
  rw [finsum_emb F G fun φ => ∏ a, xv t G (φ a) ^ e a,
    finsum_emb F H fun φ => ∏ a, xv t H (φ a) ^ e a, ← indSum_comap F H σ]
  have hc : Fintype.card W ≤ ∑ a, e a := by
    have : ∑ _a : W, 1 ≤ ∑ a, e a := Finset.sum_le_sum fun a _ => he a
    simpa using this
  have h := exp_al hn G _ (align G H σ hσ) ht (∑ a, e a - Fintype.card W) W F e he (by omega) hlt
  simp only [wt, xv_comap H σ ht] at h
  exact h

/-- **Target 2**, unit exponents, pattern of order `k < n`. -/
theorem weighted_kelly_unit {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hGH : Recon.Hypomorphic G H) (t : ℝ) (ht : (n : ℝ) < t) {k : ℕ} (hk : k < n)
    (F : SimpleGraph (Fin k)) :
    ∑ᶠ φ : F ↪g G, ∏ a, xv t G (φ a) = ∑ᶠ φ : F ↪g H, ∏ a, xv t H (φ a) := by
  have h := weighted_kelly hn G H hGH t ht F (fun _ => 1) (fun _ => le_rfl) (by simpa using hk)
  simpa using h

/-- **Target 5.** The pole form `U_F(t, c)` for real `c ≥ 0`. -/
theorem weighted_kelly_pole {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hGH : Recon.Hypomorphic G H) (t : ℝ) (ht : (n : ℝ) < t) (c : ℝ) (hc : 0 ≤ c)
    {W : Type} [Fintype W] (F : SimpleGraph W) (hW : Fintype.card W < n) :
    ∑ᶠ φ : F ↪g G, ∏ a, ((xv t G (φ a))⁻¹ + c)⁻¹
      = ∑ᶠ φ : F ↪g H, ∏ a, ((xv t H (φ a))⁻¹ + c)⁻¹ := by
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  have key : ∀ X : SimpleGraph (Fin n),
      (indSum F X fun φ => ∏ a, ((xv t X (φ a))⁻¹ + c)⁻¹) * ∏ i, (1 + xv t X i * c)
        = (gp F X (xv t X)).eval c := by
    intro X
    rw [gp_eval]
    unfold indSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h : IsInd F X φ
    · rw [ite_eq_left h, ite_eq_left h]
      have hp : ∏ i, (1 + xv t X i * c)
          = (∏ a, (1 + xv t X (φ a) * c)) * ∏ i ∈ out φ, (1 + xv t X i * c) := by
        rw [← Finset.prod_image (f := fun i => 1 + xv t X i * c) (g := φ) (s := Finset.univ)
            fun a _ b _ e => h.1 e, ← Finset.prod_compl_mul_prod (out φ)]
        congr 1
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext i; simp [out]
      rw [hp, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      have hx := xv_pos X ht' (φ a)
      have h1 : 0 < 1 + xv t X (φ a) * c := by positivity
      have h2 : (xv t X (φ a))⁻¹ + c = (1 + xv t X (φ a) * c) / xv t X (φ a) := by
        field_simp
      rw [h2, inv_div, div_mul_cancel₀ _ h1.ne']
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  obtain ⟨σ, hσ⟩ := hGH
  have hx := xv_al hn G _ (align G H σ hσ) ht
  have h := gp_al hn G _ (align G H σ hσ) ht (n - Fintype.card W - 1) W F (by omega)
  have h1 := key G
  have h2 := key (H.comap σ)
  rw [h, ← h2, hx] at h1
  have hpos : (∏ i, (1 + xv t (H.comap σ) i * c)) ≠ 0 :=
    (Finset.prod_pos fun i _ => by have := xv_pos (H.comap σ) ht' i; positivity).ne'
  have h3 := mul_right_cancel₀ hpos h1
  rw [finsum_emb F G fun φ => ∏ a, ((xv t G (φ a))⁻¹ + c)⁻¹,
    finsum_emb F H fun φ => ∏ a, ((xv t H (φ a))⁻¹ + c)⁻¹, ← indSum_comap F H σ, hx]
  simp only [xv_comap H σ ht] at h3 ⊢
  exact h3

/-! The edge consequence -/

lemma wt_edge (G : SimpleGraph V) (x : V → ℝ) (a b : ℕ) :
    wt (⊤ : SimpleGraph Bool) G x (fun o => bif o then b else a)
      = ∑ u, ∑ v, x u ^ a * ad G u v * x v ^ b := by
  unfold wt indSum
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun (u v : V) => x u ^ a * ad G u v * x v ^ b), Finset.univ_product_univ]
  refine Finset.sum_equiv (Equiv.boolArrowEquivProd V) (by simp) fun φ _ => ?_
  have h : IsInd (⊤ : SimpleGraph Bool) G φ ↔ G.Adj (φ false) (φ true) := by
    constructor
    · intro h; exact (h.2 false true).mpr (by simp)
    · intro h
      refine ⟨?_, ?_⟩
      · rintro (_ | _) (_ | _) e
        · rfl
        · exact absurd e h.ne
        · exact absurd e h.ne'
        · rfl
      · rintro (_ | _) (_ | _)
        · simp
        · simpa using h
        · simpa using h.symm
        · simp
  change _ = x (φ false) ^ a * ad G (φ false) (φ true) * x (φ true) ^ b
  by_cases hA : G.Adj (φ false) (φ true)
  · rw [ite_eq_left (h.mpr hA), ad, ite_eq_left hA]
    beta_reduce
    rw [Fintype.prod_bool]
    simp only [Bool.cond_true, Bool.cond_false]; ring
  · rw [ite_eq_right (fun h' => hA (h.mp h')), ad, ite_eq_right hA]; ring

/-- **Target 4.** With `M = A_G - A_H` in matched coordinates, `(x^a)ᵀ M x^b = 0`
whenever `a + b < n`. -/
theorem edge_form_zero {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : ∀ v, Nonempty (Recon.card G v ≃g Recon.card H (σ v))) (t : ℝ) (ht : (n : ℝ) < t)
    (a b : ℕ) (hab : a + b < n) :
    ∑ u, ∑ v, xv t G u ^ a * (ad G u v - ad H (σ u) (σ v)) * xv t G v ^ b = 0 := by
  have g := align G H σ hσ
  have hx := xv_al hn G _ g ht
  have hK : ∀ u v, ad H (σ u) (σ v) = ad (H.comap σ) u v := fun u v => rfl
  simp_rw [hK]
  have hd := deg_al hn G _ g
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine Finset.sum_eq_zero fun u _ => ?_
    simp only [pow_zero, mul_one]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hd u, sub_self, mul_zero]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [pow_zero, one_mul]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    simp_rw [ad_symm _ _ v]
    rw [hd v, sub_self, zero_mul]
  have h := exp_al hn G _ g ht (a + b - 2) Bool ⊤ (fun o => bif o then b else a)
    (by rintro (_ | _) <;> simp <;> omega) (by simp; omega) (by simp; omega)
  rw [wt_edge, wt_edge, ← hx] at h
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h, sub_self]

end Recon.Checked.L_kelly_weighted_counts

theorem Recon.Checked.L_kelly_weighted_counts : Recon.Statements.S_kelly_weighted_counts := by
  classical
  intro n hn G H hGH t ht x y hx hy k F e he hlt
  have ht' : (Fintype.card (Fin n) : ℝ) < t := by simpa using ht
  have key : ∀ (X : SimpleGraph (Fin n)) (z : Fin n → ℝ),
      (∀ v : Fin n, t * z v = 1 + ∑ u : Fin n, Set.indicator (X.neighborSet v) z u) →
      z = Recon.Checked.L_kelly_weighted_counts.xv t X := by
    intro X z hz
    refine sub_eq_zero.mp (Recon.Checked.L_kelly_weighted_counts.dom X ht' _ fun v => ?_)
    have h1 := hz v
    have h2 := Recon.Checked.L_kelly_weighted_counts.xv_eq X ht' v
    have h3 : ∑ u : Fin n, Set.indicator (X.neighborSet v) z u
        = ∑ u : Fin n, Recon.Checked.L_kelly_weighted_counts.ad X v u * z u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : X.Adj v u <;>
        simp [Set.indicator, Recon.Checked.L_kelly_weighted_counts.ad, h]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith
  rw [key G x hx, key H y hy]
  exact Recon.Checked.L_kelly_weighted_counts.weighted_kelly hn G H hGH t ht F e he hlt

