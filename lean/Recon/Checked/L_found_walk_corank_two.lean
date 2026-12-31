import Mathlib
import Recon.Basic
import Recon.Statements.S_found_walk_corank_two
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one

namespace Recon.Checked.L_found_walk_corank_two

namespace R89N

open SimpleGraph

/-- Walk span over the rationals. -/
noncomputable def walkSpan {n : ℕ} (G : SimpleGraph (Fin n)) : Submodule ℚ (Fin n → ℚ) := by
  classical
  exact Submodule.span ℚ (Set.range fun k : ℕ => (G.adjMatrix ℚ ^ k).mulVec (fun _ => 1))

/-- Walk corank exactly two. -/
def CorankTwo (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  Module.finrank ℚ (walkSpan G) + 2 = n

/-- The two graphs differ by the switch `a bᵀ + b aᵀ`. -/
def BiSwitch {V : Type*} (G K : SimpleGraph V) (a b : V → ℤ) : Prop :=
  (∀ v, a v = 0 ∨ a v = 1 ∨ a v = -1) ∧ (∀ v, b v = 0 ∨ b v = 1 ∨ b v = -1) ∧
  (∀ v, a v = 0 ∨ b v = 0) ∧
  (∀ v w, a v * b w + b v * a w = 0 → (K.Adj v w ↔ G.Adj v w)) ∧
  (∀ v w, a v * b w + b v * a w ≠ 0 →
    (G.Adj v w ↔ a v * b w + b v * a w = -1) ∧ (K.Adj v w ↔ a v * b w + b v * a w = 1))

/-- `f` is a card map from `G - x` to `K - x`. -/
def IsCardMap {n : ℕ} (G K : SimpleGraph (Fin n)) (x : Fin n) (f : Equiv.Perm (Fin n)) : Prop :=
  f x = x ∧ ∀ v w, v ≠ x → w ≠ x → (K.Adj (f v) (f w) ↔ G.Adj v w)

/-- TARGET (statement only). -/
def CorankTwoReconstructible : Prop := Recon.ClassReconstructible CorankTwo

/-- Integrality step: if the reflection in `b` (norm `2q`, `q ≥ 3`) inverts the permutation `P`,
then `P` is an involution and keeps `b` up to one global sign. -/
theorem involution_of_reflection {V : Type*} [DecidableEq V] (P : Equiv.Perm V) (b : V → ℤ) (q : ℤ)
    (hq : 3 ≤ q) (hb : ∀ v, b v = 0 ∨ b v = 1 ∨ b v = -1)
    (h : ∀ i j, q * ((if P (P i) = j then 1 else 0) - (if i = j then 1 else 0))
      = b (P i) * b (P.symm j) - b i * b j) :
    (∀ i, P (P i) = i) ∧ ((∀ i, b (P i) = b i) ∨ (∀ i, b (P i) = - b i)) := by
  have h1 : ∀ i, P (P i) = i := by
    intro i
    by_contra hne
    have := h i (P (P i))
    rw [ite_eq_left rfl, ite_eq_right (fun e => hne e.symm)] at this
    rcases hb (P i) with e1 | e1 | e1 <;> rcases hb (P.symm (P (P i))) with e2 | e2 | e2 <;>
      rcases hb i with e3 | e3 | e3 <;> rcases hb (P (P i)) with e4 | e4 | e4 <;>
      rw [e1, e2, e3, e4] at this <;> omega
  refine ⟨h1, ?_⟩
  have h2 : ∀ i j, b (P i) * b (P j) = b i * b j := by
    intro i j
    have := h i j
    rw [h1 i, sub_self, mul_zero] at this
    have e : P.symm j = P j := by rw [Equiv.symm_apply_eq, h1]
    rw [e] at this
    linarith
  by_cases h0 : ∀ i, b i = 0
  · left; intro i; rw [h0, h0]
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hii := h2 i i
    rcases hb i with e | e | e
    · exact absurd e hi
    · rcases hb (P i) with e' | e' | e'
      · rw [e, e'] at hii; norm_num at hii
      · left; intro j; have := h2 i j; rw [e, e'] at this; linarith
      · right; intro j; have := h2 i j; rw [e, e'] at this; linarith
    · rcases hb (P i) with e' | e' | e'
      · rw [e, e'] at hii; norm_num at hii
      · right; intro j; have := h2 i j; rw [e, e'] at this; linarith
      · left; intro j; have := h2 i j; rw [e, e'] at this; linarith

end R89N

namespace R90B

open SimpleGraph Matrix R89N

/-- Rational adjacency matrix. -/
noncomputable def adjQ {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℚ := by
  classical
  exact G.adjMatrix ℚ

/-- Orthogonal to every walk vector `A_G ^ k 1`. -/
def WalkOrth {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℚ) : Prop :=
  ∀ k : ℕ, d ⬝ᵥ (adjQ G ^ k).mulVec (fun _ => 1) = 0

lemma adjQ_one {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} (h : G.Adj v w) : adjQ G v w = 1 := by
  classical
  simp [adjQ, h]

lemma adjQ_zero {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} (h : ¬ G.Adj v w) :
    adjQ G v w = 0 := by
  classical
  simp [adjQ, h]

lemma adjQ_symm {n : ℕ} (G : SimpleGraph (Fin n)) : (adjQ G).transpose = adjQ G := by
  classical
  exact G.isSymm_adjMatrix

lemma walkOrth_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℚ) :
    WalkOrth G d ↔ ∀ y ∈ walkSpan G, d ⬝ᵥ y = 0 := by
  constructor
  · intro h y hy
    unfold walkSpan at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact h k
    | zero => simp
    | add y z _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
    | smul c y _ h1 => rw [dotProduct_smul, h1, smul_zero]
  · intro h k
    exact h _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Orthogonal complement of the walk space. -/
def perp {n : ℕ} (G : SimpleGraph (Fin n)) : Submodule ℚ (Fin n → ℚ) where
  carrier := {d | WalkOrth G d}
  zero_mem' := fun k => by simp
  add_mem' := fun {x y} hx hy k => by rw [add_dotProduct, hx k, hy k, add_zero]
  smul_mem' := fun c x hx k => by rw [smul_dotProduct, hx k, smul_zero]

lemma finrank_perp {n : ℕ} {G : SimpleGraph (Fin n)} (h : CorankTwo n G) :
    Module.finrank ℚ (perp G) = 2 := by
  classical
  have e : perp G = (walkSpan G).dualAnnihilator.comap
      (dotProductEquiv ℚ (Fin n)).toLinearMap := by
    ext d
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    exact walkOrth_iff G d
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (walkSpan G)
  have h2 : Module.finrank ℚ (perp G) = Module.finrank ℚ (walkSpan G).dualAnnihilator := by
    rw [e]
    exact LinearEquiv.finrank_eq ((dotProductEquiv ℚ (Fin n)).ofSubmodule' _)
  rw [Module.finrank_fin_fun] at h1
  unfold CorankTwo at h
  omega

/-- In corank two, two walk-orthogonal vectors with a triangular pattern span the complement. -/
lemma perp_span {n : ℕ} {G : SimpleGraph (Fin n)} (h : CorankTwo n G) {r s : Fin n → ℚ}
    (hr : WalkOrth G r) (hs : WalkOrth G s) {u v : Fin n} (h1 : r u = 0) (h2 : r v ≠ 0)
    (h3 : s u ≠ 0) (h4 : s v = 0) {d : Fin n → ℚ} (hd : WalkOrth G d) :
    ∃ α β : ℚ, ∀ w, d w = α * r w + β * s w := by
  have li : LinearIndependent ℚ ![r, s] := by
    rw [LinearIndependent.pair_iff]
    intro α β e
    have e1 := congrFun e u
    have e2 := congrFun e v
    simp [h1, h3] at e1
    simp [h2, h4] at e2
    exact ⟨e2, e1⟩
  have hle : Submodule.span ℚ (Set.range ![r, s]) ≤ perp G := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hr
    · exact hs
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card li, finrank_perp h]; simp)
  have hd' : d ∈ Submodule.span ℚ (Set.range ![r, s]) := by rw [heq]; exact hd
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hd'
  obtain ⟨α, β, e⟩ := hd'
  exact ⟨α, β, fun w => by rw [← e]; simp⟩

namespace Tie

open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one

/-- Aligned walk tie: the rows of `A_K - A_G` are orthogonal to the walk vectors of `G`. -/
theorem row_tie {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (hg : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) (u : Fin n) :
    WalkOrth G (fun w => adjQ K u w - adjQ G u w) := by
  classical
  have g : ∀ x, G.induce ({x}ᶜ : Set (Fin n)) ≃g K.induce ({x}ᶜ : Set (Fin n)) := fun x => (hg x).some
  have hgG := good (G.adjMatrix ℤ) (G.isSymm_adjMatrix)
  have hgK := good (K.adjMatrix ℤ) (K.isSymm_adjMatrix)
  have e1 : (fun k v => tr (del (K.adjMatrix ℤ) v) k) = (fun k v => tr (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v) k).1
  have e2 : (fun k v => WW (del (K.adjMatrix ℤ) v) k) = (fun k v => WW (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v) k).2
  rw [e1, e2] at hgK
  have hH := hagos_induction (by simpa using hn) _ _ _ _ _ _ _ _ _ _ hgG hgK
  have hww : ∀ k v, ww (G.adjMatrix ℤ) k v = ww (K.adjMatrix ℤ) k v := fun k v => (hH k).2.2.2 v
  have hr1 : ∀ k : ℕ, ∑ x : Fin n, (K.adjMatrix ℤ u x - G.adjMatrix ℤ u x) * ww (G.adjMatrix ℤ) k x = 0 := by
    intro k
    simp only [sub_mul, Finset.sum_sub_distrib]
    have q : ∑ x, K.adjMatrix ℤ u x * ww (G.adjMatrix ℤ) k x
        = ∑ x, K.adjMatrix ℤ u x * ww (K.adjMatrix ℤ) k x :=
      Finset.sum_congr rfl fun x _ => by rw [hww]
    rw [q, ← ww_succ, ← ww_succ, hww]
    ring
  have cast : ∀ (H : SimpleGraph (Fin n)) (v w : Fin n), adjQ H v w = ((H.adjMatrix ℤ v w : ℤ) : ℚ) := by
    intro H v w
    by_cases h : H.Adj v w
    · rw [adjQ_one h]; simp [h]
    · rw [adjQ_zero h]; simp [h]
  have hw : ∀ k x, (adjQ G ^ k).mulVec (fun _ => 1) x = ((ww (G.adjMatrix ℤ) k x : ℤ) : ℚ) := by
    intro k
    induction k with
    | zero => intro x; simp [ww, Matrix.one_apply]
    | succ k ih =>
      intro x
      rw [pow_succ', ← Matrix.mulVec_mulVec, ww_succ]
      simp only [Matrix.mulVec, dotProduct] at ih ⊢
      push_cast
      exact Finset.sum_congr rfl fun y _ => by rw [ih, cast]
  intro k
  have := congrArg (Int.cast : ℤ → ℚ) (hr1 k)
  push_cast at this
  rw [← this]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun y _ => by rw [hw, cast, cast]

end Tie

open Tie

lemma tri_mul {s t : ℤ} (hs : s = 0 ∨ s = 1 ∨ s = -1) (ht : t = 0 ∨ t = 1 ∨ t = -1) :
    s * t = 0 ∨ s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> norm_num

/-- `BiSwitch` in matrix form. -/
lemma biSwitch_mat {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hs : BiSwitch G K a b)
    (v w : Fin n) : adjQ K v w = adjQ G v w + ((a v : ℚ) * b w + b v * a w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have key : ((a v : ℚ) * b w + b v * a w) = ((a v * b w + b v * a w : ℤ) : ℚ) := by push_cast; ring
  rw [key]
  by_cases h : a v * b w + b v * a w = 0
  · rw [h]
    by_cases hG : G.Adj v w
    · rw [adjQ_one hG, adjQ_one ((h4 v w h).mpr hG)]; simp
    · rw [adjQ_zero hG, adjQ_zero (fun e => hG ((h4 v w h).mp e))]; simp
  · obtain ⟨g1, g2⟩ := h5 v w h
    have : a v * b w + b v * a w = 1 ∨ a v * b w + b v * a w = -1 := by
      rcases h3 v with e | e
      · rw [e, zero_mul, zero_add] at h ⊢
        exact (tri_mul (h2 v) (h1 w)).resolve_left h
      · rw [e, zero_mul, add_zero] at h ⊢
        exact (tri_mul (h1 v) (h2 w)).resolve_left h
    rcases this with e | e
    · rw [adjQ_one (g2.mpr e), adjQ_zero (fun c => by have := g1.mp c; omega), e]; simp
    · rw [adjQ_one (g1.mpr e), adjQ_zero (fun c => by have := g2.mp c; omega), e]; simp

/-- THEOREM 1: normal form in walk corank two. -/
theorem normal_form {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) (hc : CorankTwo n G)
    (hg : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) (hne : K ≠ G) :
    ∃ a b : Fin n → ℤ, BiSwitch G K a b ∧ WalkOrth G (fun v => (a v : ℚ)) ∧
      WalkOrth G (fun v => (b v : ℚ)) := by
  classical
  let D : Fin n → Fin n → ℤ := fun v w => K.adjMatrix ℤ v w - G.adjMatrix ℤ v w
  have hD : ∀ v w, (D v w : ℚ) = adjQ K v w - adjQ G v w := by
    intro v w; simp only [D, adjQ, adjMatrix_apply]; push_cast; rfl
  have hval : ∀ v w, D v w = 0 ∨ D v w = 1 ∨ D v w = -1 := by
    intro v w
    simp only [D, adjMatrix_apply]
    split_ifs <;> simp
  have h0 : ∀ v w, D v w = 0 → (K.Adj v w ↔ G.Adj v w) := by
    intro v w h
    simp only [D, adjMatrix_apply] at h
    split_ifs at h <;> simp_all
  have hnz : ∀ v w, D v w ≠ 0 → (G.Adj v w ↔ D v w = -1) ∧ (K.Adj v w ↔ D v w = 1) := by
    intro v w h
    simp only [D, adjMatrix_apply] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  have hsym : ∀ v w, D v w = D w v := by
    intro v w; simp only [D, adjMatrix_apply, G.adj_comm, K.adj_comm]
  have hdiag : ∀ v, D v v = 0 := by intro v; simp [D]
  have hrow : ∀ v, WalkOrth G (fun w => (D v w : ℚ)) := by
    intro v
    have := row_tie hn G K hg v
    simpa only [hD] using this
  obtain ⟨u, v, huv⟩ : ∃ u v, D u v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext u v
    exact h0 u v (h u v)
  have hsq : D u v * D u v = 1 := by rcases hval u v with e | e | e <;> simp_all
  have hrep : ∀ x w, D x w = D u v * (D v x * D u w + D u x * D v w) := by
    intro x w
    obtain ⟨α, β, e⟩ := perp_span hc (hrow u) (hrow v) (u := u) (v := v) (by simp [hdiag])
      (by exact_mod_cast huv) (by rw [hsym]; exact_mod_cast huv) (by simp [hdiag]) (hrow x)
    have eu := e u
    have ev := e v
    have ew := e w
    simp only [hdiag, Int.cast_zero, mul_zero, zero_add, add_zero] at eu ev ew
    rw [hsym v u] at eu
    rw [hsym x u] at eu
    rw [hsym x v] at ev
    have hsq' : (D u v : ℚ) * D u v = 1 := by exact_mod_cast hsq
    have : (D x w : ℚ) = D u v * (D v x * D u w + D u x * D v w) := by
      rw [ew, eu, ev]
      linear_combination (-(α * D u w) - β * D v w) * hsq'
    exact_mod_cast this
  refine ⟨fun w => D u w, fun w => D u v * D v w, ⟨fun w => hval u w, ?_, ?_, ?_, ?_⟩, hrow u, ?_⟩
  · intro w
    exact tri_mul (hval u v) (hval v w)
  · intro w
    have := hrep w w
    rw [hdiag] at this
    have h2 : D u w * (D u v * D v w) = 0 := by linarith
    exact mul_eq_zero.mp h2
  · intro x w h
    apply h0
    rw [hrep]; linarith
  · intro x w h
    have e : D u x * (D u v * D v w) + D u v * D v x * D u w = D x w := by rw [hrep x w]; ring
    simp only at h ⊢
    rw [e] at h ⊢
    exact hnz x w h
  · intro k
    have : (fun w => ((D u v * D v w : ℤ) : ℚ)) = (D u v : ℚ) • (fun w => (D v w : ℚ)) := by
      ext w; simp
    rw [this, smul_dotProduct, hrow v k, smul_zero]

lemma walk_mulVec {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℚ} (hd : WalkOrth G d) :
    WalkOrth G ((adjQ G).mulVec d) := by
  intro k
  have := hd (k + 1)
  rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    adjQ_symm] at this
  exact this

lemma walk_sum {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℚ} (hd : WalkOrth G d) :
    ∑ v, d v = 0 := by
  have := hd 0
  simpa [dotProduct] using this

/-- `BiSwitch` with `K ≠ G`: both vectors are non-zero. -/
lemma biSwitch_ne {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hs : BiSwitch G K a b)
    (hne : K ≠ G) : (∃ v, a v ≠ 0) ∧ ∃ v, b v ≠ 0 := by
  constructor <;>
  · by_contra h
    push Not at h
    apply hne
    ext v w
    exact hs.2.2.2.1 v w (by simp [h])

lemma biSwitch_symm {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hs : BiSwitch G K a b) :
    BiSwitch G K b a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨h2, h1, fun v => (h3 v).symm, fun v w h => h4 v w (by linarith), fun v w h => ?_⟩
  have e : b v * a w + a v * b w = a v * b w + b v * a w := add_comm _ _
  rw [e] at h ⊢
  exact h5 v w h

/-- The switch vectors span the complement of the walk space. -/
lemma switch_span {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) {d : Fin n → ℚ} (hd : WalkOrth G d) :
    ∃ α β : ℚ, ∀ w, d w = α * a w + β * b w := by
  obtain ⟨⟨v, hv⟩, u, hu⟩ := biSwitch_ne hs hne
  have h1 : a u = 0 := (hs.2.2.1 u).resolve_right hu
  have h2 : b v = 0 := (hs.2.2.1 v).resolve_left hv
  exact perp_span hc ha hb (u := u) (v := v) (by simp [h1]) (by exact_mod_cast hv)
    (by exact_mod_cast hu) (by simp [h2]) hd

/-- Half the squared norm of a switch vector. -/
noncomputable def half {n : ℕ} (b : Fin n → ℤ) : ℕ := {v | b v = 1}.ncard

lemma sum_sq {n : ℕ} {b : Fin n → ℤ} (hb : ∀ v, b v = 0 ∨ b v = 1 ∨ b v = -1)
    (h0 : ∑ v, (b v : ℚ) = 0) : ∑ v, (b v : ℚ) * b v = 2 * half b := by
  classical
  have e : ∀ v, (b v : ℚ) * b v = 2 * (if b v = 1 then 1 else 0) - b v := by
    intro v; rcases hb v with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_sub_distrib, h0, ← Finset.mul_sum,
    Finset.sum_boole, half, Set.ncard_eq_toFinset_card']
  simp

lemma half_pos {n : ℕ} {b : Fin n → ℤ} (hb : ∀ v, b v = 0 ∨ b v = 1 ∨ b v = -1)
    (h0 : ∑ v, (b v : ℚ) = 0) (hne : ∃ v, b v ≠ 0) : (0 : ℚ) < half b := by
  obtain ⟨v, hv⟩ := hne
  have h := sum_sq hb h0
  have : 0 < ∑ v, (b v : ℚ) * b v :=
    Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨v, Finset.mem_univ v, mul_self_pos.mpr (by exact_mod_cast hv)⟩
  linarith

/-- `A_G b = - q a + μ b`. -/
theorem switch_eigen {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) :
    ∃ μ : ℚ, ∀ w, (adjQ G).mulVec (fun v => (b v : ℚ)) w = - half b * a w + μ * b w := by
  obtain ⟨α, β, e⟩ := switch_span hc hs hne ha hb (walk_mulVec hb)
  obtain ⟨⟨v, hv⟩, -⟩ := biSwitch_ne hs hne
  have hbv : b v = 0 := (hs.2.2.1 v).resolve_left hv
  have ev := e v
  have hterm : ∀ w, adjQ G v w * b w = -(a v : ℚ) / 2 * ((b w : ℚ) * b w) + b w / 2 := by
    intro w
    have h45 := hs.2.2.2.2 v w
    rw [hbv, zero_mul, add_zero] at h45
    rcases hs.2.1 w with h | h | h
    · rw [h]; simp
    · rcases hs.1 v with h' | h' | h'
      · exact absurd h' hv
      · rw [adjQ_zero (fun c => by have := (h45 (by rw [h, h']; norm_num)).1.mp c; rw [h, h'] at this; norm_num at this), h, h']; norm_num
      · rw [adjQ_one ((h45 (by rw [h, h']; norm_num)).1.mpr (by rw [h, h']; norm_num)), h, h']; norm_num
    · rcases hs.1 v with h' | h' | h'
      · exact absurd h' hv
      · rw [adjQ_one ((h45 (by rw [h, h']; norm_num)).1.mpr (by rw [h, h']; norm_num)), h, h']; norm_num
      · rw [adjQ_zero (fun c => by have := (h45 (by rw [h, h']; norm_num)).1.mp c; rw [h, h'] at this; norm_num at this), h, h']; norm_num
  have hsum : (adjQ G).mulVec (fun v => (b v : ℚ)) v = - half b * a v := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_sq hs.2.1 (walk_sum hb), ← Finset.sum_div, walk_sum hb]
    ring
  rw [hsum, hbv, Int.cast_zero, mul_zero, add_zero] at ev
  have hα : α = - half b := by
    have hv' : (a v : ℚ) ≠ 0 := by exact_mod_cast hv
    exact (mul_right_cancel₀ hv' ev).symm
  exact ⟨β, fun w => by rw [e w, hα]⟩

/-- The matrix of the card `G - x`, padded by zeros in row and column `x`. -/
noncomputable def cardMat {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun v w => if v = x ∨ w = x then 0 else adjQ G v w

/-- The reflection `1 - b bᵀ / q`, where `2 q` is the squared norm of `b`. -/
noncomputable def refl {n : ℕ} (b : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun v w => (if v = w then 1 else 0) - (b v : ℚ) * b w / half b

lemma refl_eq {n : ℕ} (b : Fin n → ℤ) :
    refl b = 1 - (1 / (half b : ℚ)) • vecMulVec (fun v => (b v : ℚ)) (fun v => (b v : ℚ)) := by
  ext v w
  simp only [refl, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

lemma refl_mulVec {n : ℕ} (b : Fin n → ℤ) (y : Fin n → ℚ) (v : Fin n) :
    (refl b).mulVec y v = y v - b v * (∑ w, (b w : ℚ) * y w) / half b := by
  simp only [refl, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun w _ => by ring

lemma refl_symm {n : ℕ} (b : Fin n → ℤ) : (refl b).transpose = refl b := by
  ext v w
  simp only [refl, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  ring

lemma refl_sq {n : ℕ} {b : Fin n → ℤ} (hb : ∀ v, b v = 0 ∨ b v = 1 ∨ b v = -1)
    (h0 : ∑ v, (b v : ℚ) = 0) (hne : ∃ v, b v ≠ 0) : refl b * refl b = 1 := by
  have hq := (half_pos hb h0 hne).ne'
  have hsq := sum_sq hb h0
  have hd : (fun v => (b v : ℚ)) ⬝ᵥ (fun v => (b v : ℚ)) = 2 * half b := hsq
  rw [refl_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hd]
  ext v w
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_one, Matrix.one_mul]
  field_simp
  ring

lemma cardMat_mulVec {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (y : Fin n → ℚ) (hy : y x = 0)
    (v : Fin n) : (cardMat G x).mulVec y v = if v = x then 0 else (adjQ G).mulVec y v := by
  simp only [Matrix.mulVec, dotProduct, cardMat, Matrix.of_apply]
  split_ifs with h
  · simp [h]
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w = x
    · rw [hw, hy, mul_zero, mul_zero]
    · simp [h, hw]

lemma cardMat_symm {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    (cardMat G x).transpose = cardMat G x := by
  ext v w
  have := congrFun (congrFun (adjQ_symm G) v) w
  rw [Matrix.transpose_apply] at this
  simp only [Matrix.transpose_apply, cardMat, Matrix.of_apply, this, or_comm]

lemma conj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (B a' : Fin n → ℚ) (q μ : ℚ) (hq : q ≠ 0)
    (hM : M.transpose = M) (hMB : ∀ v, M.mulVec B v = - q * a' v + μ * B v)
    (hdis : ∀ v, B v * a' v = 0) (hsq : ∑ v, B v * B v = 2 * q) (v w : Fin n) :
    ((1 - (1 / q) • vecMulVec B B) * M * (1 - (1 / q) • vecMulVec B B)) v w
      = M v w + (a' v * B w + B v * a' w) := by
  have hBM : ∀ v, (B ᵥ* M) v = - q * a' v + μ * B v := by
    intro v
    rw [← Matrix.mulVec_transpose, hM, hMB]
  have hBMB : (B ᵥ* M) ⬝ᵥ B = μ * (2 * q) := by
    rw [← hsq, Finset.mul_sum]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hBM]
    linear_combination (-q) * hdis v
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, vecMulVec_mul, mul_vecMulVec,
    vecMulVec_mul_vecMulVec, hBMB]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [hMB, hBM]
  field_simp
  ring

/-- THEOREM 2: the reflection in `b` carries the card matrix of `G - x` to that of `K - x`
for every `x` off the support of `b` (in particular whenever `a x ≠ 0`), and fixes the all-ones
vector, both on `V` and on `V - x`. Symmetry and orthogonality are `refl_symm`, `refl_sq`. -/
theorem reflection_step {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (x : Fin n) (hx : a x ≠ 0) :
    refl b * cardMat G x * refl b = cardMat K x ∧ (refl b).mulVec (fun _ => 1) = (fun _ => 1) ∧
      (refl b).mulVec (fun v => if v = x then 0 else 1) = (fun v => if v = x then 0 else 1) := by
  have h0 := walk_sum hb
  have hbx : b x = 0 := (hs.2.2.1 x).resolve_left hx
  have hq := (half_pos hs.2.1 h0 (biSwitch_ne hs hne).2).ne'
  have hsq := sum_sq hs.2.1 h0
  obtain ⟨μ, hμ⟩ := switch_eigen hc hs hne ha hb
  refine ⟨?_, ?_, ?_⟩
  · let a' : Fin n → ℚ := fun v => if v = x then 0 else (a v : ℚ)
    ext v w
    rw [refl_eq, conj_apply (cardMat G x) (fun v => (b v : ℚ)) a' (half b) μ hq (cardMat_symm G x)
      ?_ ?_ hsq]
    · simp only [cardMat, Matrix.of_apply, biSwitch_mat hs v w, a']
      by_cases h1 : v = x <;> by_cases h2 : w = x <;> simp [h1, h2, hbx]
    · intro v
      rw [cardMat_mulVec G x _ (by simp [hbx])]
      by_cases h : v = x
      · simp [h, a', hbx]
      · simp only [h, a', hμ, ite_false]
    · intro v
      rcases hs.2.2.1 v with h | h <;> simp [a', h]
  · ext v
    rw [refl_mulVec]
    simp [h0]
  · ext v
    have e : ∑ w, (b w : ℚ) * (if w = x then 0 else 1) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : w = x <;> simp [h, hbx]
    rw [refl_mulVec, e]
    simp

/-- `commutant_involution` with two fixed vectors `u`, `u'` and one free vector `v`. -/
theorem commutant_involution_two {m : ℕ} (T C : Matrix (Fin m) (Fin m) ℚ) (u u' v : Fin m → ℚ)
    (hT : T.transpose = T) (hC : C * T = T * C) (ho : C.transpose * C = 1) (hu : C.mulVec u = u)
    (hu' : C.mulVec u' = u')
    (hcyc : ∀ d : Fin m → ℚ, (∀ k : ℕ, d ⬝ᵥ (T ^ k).mulVec u = 0) →
      (∀ k : ℕ, d ⬝ᵥ (T ^ k).mulVec u' = 0) → (∀ k : ℕ, d ⬝ᵥ (T ^ k).mulVec v = 0) → d = 0) :
    C.transpose = C := by
  have hC' : C.transpose * T = T * C.transpose := by
    have := congrArg Matrix.transpose hC
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT] at this
    exact this.symm
  have hk : ∀ k : ℕ, C * T ^ k = T ^ k * C := fun k => ((show Commute C T from hC).pow_right k).eq
  have hk' : ∀ k : ℕ, C.transpose * T ^ k = T ^ k * C.transpose :=
    fun k => ((show Commute C.transpose T from hC').pow_right k).eq
  have hTk : ∀ k : ℕ, (T ^ k).transpose = T ^ k := by
    intro k; rw [Matrix.transpose_pow, hT]
  have adj : ∀ (M : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ),
      M.mulVec x ⬝ᵥ y = x ⬝ᵥ M.transpose.mulVec y := by
    intro M x y
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  have fixed : ∀ u : Fin m → ℚ, C.mulVec u = u → ∀ (y : Fin m → ℚ) (k : ℕ),
      (C.mulVec y - C.transpose.mulVec y) ⬝ᵥ (T ^ k).mulVec u = 0 := by
    intro u hu y k
    have hu' : C.transpose.mulVec u = u := by
      conv_lhs => rw [← hu]
      rw [Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]
    rw [sub_dotProduct, adj, adj, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hk, hk', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, hu',
      sub_self]
  have hv : C.mulVec v - C.transpose.mulVec v = 0 := by
    apply hcyc _ (fixed u hu v) (fixed u' hu' v)
    intro k
    rw [sub_dotProduct, adj, Matrix.mulVec_mulVec, hk', ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hTk, dotProduct_comm, sub_self]
  have key : ∀ y, C.mulVec y - C.transpose.mulVec y = 0 := by
    intro y
    apply hcyc _ (fixed u hu y) (fixed u' hu' y)
    intro k
    rw [sub_dotProduct, adj, adj, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hk, hk', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      sub_eq_zero.mp hv, sub_self]
  ext i j
  have := congrFun (sub_eq_zero.mp (key (Pi.single j 1))) i
  simpa using this.symm

/-- Joint cyclicity on the padded card: `1`, `e_x` and `A e_x` generate everything. -/
lemma card_cyclic {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) {x : Fin n} (hx : a x ≠ 0) (d : Fin n → ℚ)
    (h1 : ∀ k : ℕ, d ⬝ᵥ (cardMat G x ^ k).mulVec (fun _ => 1) = 0)
    (h2 : ∀ k : ℕ, d ⬝ᵥ (cardMat G x ^ k).mulVec (Pi.single x 1) = 0)
    (h3 : ∀ k : ℕ, d ⬝ᵥ (cardMat G x ^ k).mulVec ((adjQ G).mulVec (Pi.single x 1)) = 0) :
    d = 0 := by
  have hq := (half_pos hs.2.1 (walk_sum hb) (biSwitch_ne hs hne).2).ne'
  have hbx : b x = 0 := (hs.2.2.1 x).resolve_left hx
  have hx' : (a x : ℚ) ≠ 0 := by exact_mod_cast hx
  have expand : ∀ y : Fin n → ℚ, (adjQ G).mulVec y = (cardMat G x).mulVec y
      + (y x) • (adjQ G).mulVec (Pi.single x 1)
      + ((adjQ G).mulVec y x - y x * adjQ G x x) • (Pi.single x 1 : Fin n → ℚ) := by
    intro y
    ext v
    have e : (cardMat G x).mulVec y v = if v = x then 0 else (adjQ G).mulVec y v - adjQ G v x * y x := by
      split_ifs with h
      · simp [Matrix.mulVec, dotProduct, cardMat, h]
      · simp only [Matrix.mulVec, dotProduct, cardMat, Matrix.of_apply, h, false_or]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun w => adjQ G v w * y w) (Finset.mem_univ x)]
        simp only [ite_true, zero_mul, zero_add, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun w hw => by rw [ite_eq_right (Finset.ne_of_mem_erase hw)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases h : v = x
    · subst h; simp
    · simp [h]; ring
  have inv : ∀ y : Fin n → ℚ, (∀ k : ℕ, d ⬝ᵥ (cardMat G x ^ k).mulVec y = 0) →
      ∀ k : ℕ, d ⬝ᵥ (cardMat G x ^ k).mulVec ((adjQ G).mulVec y) = 0 := by
    intro y hy k
    rw [expand y, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, h2 k, h3 k,
      Matrix.mulVec_mulVec, ← pow_succ, hy (k + 1)]
    simp
  have hd : WalkOrth G d := by
    intro j
    have : ∀ k : ℕ, d ⬝ᵥ (cardMat G x ^ k).mulVec ((adjQ G ^ j).mulVec (fun _ => 1)) = 0 := by
      induction j with
      | zero => simpa using h1
      | succ j ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact inv _ ih
    simpa using this 0
  obtain ⟨α, β, e⟩ := switch_span hc hs hne ha hb hd
  obtain ⟨μ, hμ⟩ := switch_eigen hc hs hne ha hb
  have dx : d x = 0 := by
    have := h2 0
    rwa [pow_zero, Matrix.one_mulVec, dotProduct_single_one] at this
  have hα : α = 0 := by
    rw [e x, hbx, Int.cast_zero, mul_zero, add_zero] at dx
    exact (mul_eq_zero.mp dx).resolve_right hx'
  have hdA : (adjQ G).mulVec d x = 0 := by
    have := h3 0
    rw [pow_zero, Matrix.one_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      adjQ_symm] at this
    simpa using this
  have hdb : d = β • (fun v => (b v : ℚ)) := by
    ext v; rw [e v, hα]; simp
  rw [hdb, Matrix.mulVec_smul, Pi.smul_apply, hμ, hbx, smul_eq_mul, Int.cast_zero, mul_zero,
    add_zero] at hdA
  have hβ : β = 0 := (mul_eq_zero.mp hdA).resolve_right (mul_ne_zero (neg_ne_zero.mpr hq) hx')
  rw [hdb, hβ, zero_smul]

lemma cardMat_map {n : ℕ} {G K : SimpleGraph (Fin n)} {x : Fin n} {f : Equiv.Perm (Fin n)}
    (hf : IsCardMap G K x f) (v w : Fin n) : cardMat K x (f v) (f w) = cardMat G x v w := by
  have hfx : ∀ v, f v = x ↔ v = x := fun v => by
    constructor
    · intro h; exact f.injective (h.trans hf.1.symm)
    · intro h; rw [h, hf.1]
  simp only [cardMat, Matrix.of_apply, hfx]
  by_cases h : v = x ∨ w = x
  · simp [h]
  · simp only [h, ite_false]
    push Not at h
    have := hf.2 v w h.1 h.2
    by_cases hG : G.Adj v w
    · rw [adjQ_one hG, adjQ_one (this.mpr hG)]
    · rw [adjQ_zero hG, adjQ_zero (fun c => hG (this.mp c))]

/-- Card maps at a vertex of the support of `a`, for given switch vectors. -/
theorem card_maps {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (x : Fin n) (hx : a x ≠ 0)
    (h3 : 3 ≤ {v | b v = 1}.ncard) (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) :
    (∀ v, f (f v) = v) ∧ (∀ v, b (f v) = - b v) ∧ (∀ v, v ≠ x → a (f v) = a v) := by
  have hbx : b x = 0 := (hs.2.2.1 x).resolve_left hx
  have h0 := walk_sum hb
  have hq := (half_pos hs.2.1 h0 (biSwitch_ne hs hne).2).ne'
  have hfx : ∀ v, f v = x ↔ v = x := fun v => by
    constructor
    · intro h; exact f.injective (h.trans hf.1.symm)
    · intro h; rw [h, hf.1]
  obtain ⟨hU, hU1, -⟩ := reflection_step G K a b hc hs hne ha hb x hx
  have hUU := refl_sq hs.2.1 h0 (biSwitch_ne hs hne).2
  have hUT : refl b * cardMat G x = cardMat K x * refl b := by
    rw [← hU, Matrix.mul_assoc _ (refl b) (refl b), hUU, Matrix.mul_one]
  let C : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => refl b (f i) j
  have hCv : ∀ y : Fin n → ℚ, ∀ i, C.mulVec y i = (refl b).mulVec y (f i) := fun y i => rfl
  have hCsymm : C.transpose = C := by
    refine commutant_involution_two (cardMat G x) C (fun _ => 1) (Pi.single x 1)
      ((adjQ G).mulVec (Pi.single x 1)) (cardMat_symm G x) ?_ ?_ ?_ ?_
      (card_cyclic hc hs hne ha hb hx)
    · ext i j
      have e := congrFun (congrFun hUT (f i)) j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp f (fun k => cardMat K x (f i) k * _)] at e
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [cardMat_map hf] at e
      exact e
    · ext i j
      have e := congrFun (congrFun hUU i) j
      rw [Matrix.mul_apply, ← Equiv.sum_comp f (fun k => refl b i k * _)] at e
      rw [Matrix.mul_apply, ← e]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun (refl_symm b) i) (f k)
      rw [Matrix.transpose_apply] at this
      rw [Matrix.transpose_apply, ← this]
      rfl
    · ext i; rw [hCv, hU1]
    · ext i
      rw [hCv, refl_mulVec]
      simp [Pi.single_apply, hbx, hfx]
  have hinv := involution_of_reflection f b (half b) (by exact_mod_cast h3) hs.2.1 (by
    intro i j
    have e := congrFun (congrFun hCsymm i) (f.symm j)
    simp only [C, Matrix.transpose_apply, Matrix.of_apply, refl, Equiv.apply_symm_apply] at e
    have e1 : (f i = f.symm j) ↔ f (f i) = j := by rw [Equiv.eq_symm_apply]
    simp only [e1, eq_comm (a := j) (b := i)] at e
    have e2 : (half b : ℚ) * ((if f (f i) = j then 1 else 0) - (if i = j then 1 else 0))
        = b (f i) * b (f.symm j) - b i * b j := by
      field_simp at e
      linear_combination -e
    exact_mod_cast e2)
  obtain ⟨hff, hsign⟩ := hinv
  obtain ⟨μ, hμ⟩ := switch_eigen hc hs hne ha hb
  have hsq := sum_sq hs.2.1 h0
  have hKb : ∀ u, u ≠ x → (cardMat K x).mulVec (fun v => (b v : ℚ)) u = half b * a u + μ * b u := by
    intro u hu
    have hab : ∑ w, (a w : ℚ) * b w = 0 := Finset.sum_eq_zero fun w _ => by
      rcases hs.2.2.1 w with h | h <;> simp [h]
    rw [cardMat_mulVec K x _ (by simp [hbx]), ite_eq_right hu]
    have : (adjQ K).mulVec (fun v => (b v : ℚ)) u = (adjQ G).mulVec (fun v => (b v : ℚ)) u
        + a u * (∑ w, (b w : ℚ) * b w) + b u * (∑ w, (a w : ℚ) * b w) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [biSwitch_mat hs u w]; ring
    rw [this, hμ, hsq, hab]; ring
  have hKf : ∀ v, (cardMat K x).mulVec (fun v => (b v : ℚ)) (f v)
      = (cardMat G x).mulVec (fun v => (b (f v) : ℚ)) v := by
    intro v
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp f]
    exact Finset.sum_congr rfl fun w _ => by rw [cardMat_map hf]
  have hGb : ∀ v, v ≠ x → (cardMat G x).mulVec (fun v => (b v : ℚ)) v = - half b * a v + μ * b v := by
    intro v hv
    rw [cardMat_mulVec G x _ (by simp [hbx]), ite_eq_right hv, hμ]
  rcases hsign with h | h
  · exfalso
    have key : ∀ v, v ≠ x → (a (f v) : ℚ) = - a v := by
      intro v hv
      have e := hKf v
      simp only [h] at e
      rw [hKb _ (fun c => hv ((hfx v).mp c)), hGb v hv, h] at e
      have : (half b : ℚ) * (a (f v) + a v) = 0 := by linear_combination e
      have := (mul_eq_zero.mp this).resolve_left hq
      linarith
    have s0 := walk_sum ha
    have s1 : ∑ v, (a (f v) : ℚ) = 0 := by
      rw [Equiv.sum_comp f (fun v => (a v : ℚ))]; exact s0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at s0 s1
    rw [Finset.sum_congr rfl fun v hv => key v (Finset.ne_of_mem_erase hv),
      Finset.sum_neg_distrib, hf.1] at s1
    apply hx
    have : (a x : ℚ) = 0 := by linarith
    exact_mod_cast this
  · refine ⟨hff, h, fun v hv => ?_⟩
    have e := hKf v
    have hneg : (fun v => (b (f v) : ℚ)) = - (fun v => (b v : ℚ)) := by
      ext v; simp [h]
    rw [hneg, Matrix.mulVec_neg, Pi.neg_apply, hKb _ (fun c => hv ((hfx v).mp c)), hGb v hv, h] at e
    push_cast at e
    have : (half b : ℚ) * (a (f v) - a v) = 0 := by linear_combination e
    have := (mul_eq_zero.mp this).resolve_left hq
    have : (a (f v) : ℚ) = a v := by linarith
    exact_mod_cast this

lemma ncard_neg {n : ℕ} {a : Fin n → ℤ} (h : ∀ v, a v = 0 ∨ a v = 1 ∨ a v = -1)
    (h0 : ∑ v, (a v : ℚ) = 0) : {v | a v = -1}.ncard = {v | a v = 1}.ncard := by
  classical
  have e : ∀ v, (a v : ℚ) = (if a v = 1 then 1 else 0) - (if a v = -1 then 1 else 0) := by
    intro v; rcases h v with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole] at h0
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have : ((Finset.univ.filter fun v => a v = -1).card : ℚ) = (Finset.univ.filter fun v => a v = 1).card := by
    linarith
  simpa using (by exact_mod_cast this :
    (Finset.univ.filter fun v => a v = -1).card = (Finset.univ.filter fun v => a v = 1).card)

/-- Size one on the `a` side: exchanging the two vertices of the support is an isomorphism. -/
theorem iso_of_one_left {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (h1 : {v | a v = 1}.ncard = 1) :
    Nonempty (G ≃g K) := by
  have h2 := (ncard_neg hs.1 (walk_sum ha)).trans h1
  obtain ⟨μ, hμ⟩ := switch_eigen hc (biSwitch_symm hs) hne hb ha
  have hhalf : (half a : ℚ) = 1 := by unfold half; exact_mod_cast h1
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h2
  have hx' : ∀ v, a v = 1 ↔ v = x := fun v => Set.ext_iff.mp hx v
  have hy' : ∀ v, a v = -1 ↔ v = y := fun v => Set.ext_iff.mp hy v
  have ax : a x = 1 := (hx' x).mpr rfl
  have ay : a y = -1 := (hy' y).mpr rfl
  have hxy : x ≠ y := by intro h; rw [h, ay] at ax; norm_num at ax
  have bx : b x = 0 := (hs.2.2.1 x).resolve_left (by rw [ax]; norm_num)
  have bz : b y = 0 := (hs.2.2.1 y).resolve_left (by rw [ay]; norm_num)
  have a0 : ∀ v, v ≠ x → v ≠ y → a v = 0 := by
    intro v h h'
    rcases hs.1 v with e | e | e
    · exact e
    · exact absurd ((hx' v).mp e) h
    · exact absurd ((hy' v).mp e) h'
  have hva : (fun v => (a v : ℚ)) = Pi.single x 1 - Pi.single y 1 := by
    ext v
    by_cases h : v = x
    · subst h; simp [ax, hxy]
    · by_cases h' : v = y
      · subst h'; simp [ay, h]
      · simp [a0 v h h', h, h']
  have hrow : ∀ v, v ≠ x → v ≠ y → adjQ G v x - adjQ G v y = - b v := by
    intro v h h'
    have := hμ v
    rw [hva, Matrix.mulVec_sub, hhalf, a0 v h h'] at this
    simpa using this
  have sG : ∀ v w, adjQ G v w = adjQ G w v := fun v w => (congrFun (congrFun (adjQ_symm G) v) w).symm
  have sK : ∀ v w, adjQ K v w = adjQ K w v := fun v w => (congrFun (congrFun (adjQ_symm K) v) w).symm
  have c1 : ∀ v, v ≠ x → v ≠ y → adjQ K v x = adjQ G v y := by
    intro v h h'
    rw [biSwitch_mat hs, ax, bx]; push_cast; linear_combination hrow v h h'
  have c2 : ∀ v, v ≠ x → v ≠ y → adjQ K v y = adjQ G v x := by
    intro v h h'
    rw [biSwitch_mat hs, ay, bz]; push_cast; linear_combination - hrow v h h'
  have c3 : adjQ K x y = adjQ G x y := by rw [biSwitch_mat hs, bx, bz]; simp
  have dG : ∀ v, adjQ G v v = 0 := fun v => adjQ_zero (G.irrefl)
  have dK : ∀ v, adjQ K v v = 0 := fun v => adjQ_zero (K.irrefl)
  have hmat : ∀ v w, adjQ K (Equiv.swap x y v) (Equiv.swap x y w) = adjQ G v w := by
    intro v w
    by_cases h1 : v = x
    · subst h1
      rw [Equiv.swap_apply_left]
      by_cases h3 : w = v
      · subst h3; rw [Equiv.swap_apply_left, dG, dK]
      by_cases h4 : w = y
      · subst h4; rw [Equiv.swap_apply_right, sK, c3]
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4, sK, c2 w h3 h4, sG]
    by_cases h2 : v = y
    · subst h2
      rw [Equiv.swap_apply_right]
      by_cases h3 : w = x
      · subst h3; rw [Equiv.swap_apply_left, c3, sG]
      by_cases h4 : w = v
      · subst h4; rw [Equiv.swap_apply_right, dG, dK]
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4, sK, c1 w h3 h4, sG]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    by_cases h3 : w = x
    · subst h3; rw [Equiv.swap_apply_left, c2 v h1 h2]
    by_cases h4 : w = y
    · subst h4; rw [Equiv.swap_apply_right, c1 v h1 h2]
    rw [Equiv.swap_apply_of_ne_of_ne h3 h4, biSwitch_mat hs, a0 v h1 h2, a0 w h3 h4]
    simp
  refine ⟨⟨Equiv.swap x y, ?_⟩⟩
  intro v w
  change K.Adj (Equiv.swap x y v) (Equiv.swap x y w) ↔ G.Adj v w
  have := hmat v w
  by_cases hG : G.Adj v w <;> by_cases hK : K.Adj (Equiv.swap x y v) (Equiv.swap x y w)
  · simp [hG, hK]
  · rw [adjQ_one hG, adjQ_zero hK] at this; norm_num at this
  · rw [adjQ_zero hG, adjQ_one hK] at this; norm_num at this
  · simp [hG, hK]

/-- THEOREM 4: if one of the four switched sets has size one then `G ≅ K`. -/
theorem iso_of_size_one {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ)))
    (h1 : {v | a v = 1}.ncard = 1 ∨ {v | a v = -1}.ncard = 1 ∨ {v | b v = 1}.ncard = 1 ∨
      {v | b v = -1}.ncard = 1) : Nonempty (G ≃g K) := by
  rw [ncard_neg hs.1 (walk_sum ha), ncard_neg hs.2.1 (walk_sum hb)] at h1
  rcases h1 with h | h | h | h
  · exact iso_of_one_left G K a b hc hs hne ha hb h
  · exact iso_of_one_left G K a b hc hs hne ha hb h
  · exact iso_of_one_left G K b a hc (biSwitch_symm hs) hne hb ha h
  · exact iso_of_one_left G K b a hc (biSwitch_symm hs) hne hb ha h

end R90B

namespace R90C

open SimpleGraph Matrix R89N R90B

/-- `A_K a = p b + μ a` once `A_G a = - p b + μ a`. -/
lemma eigen_K {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hs : BiSwitch G K a b)
    (ha : WalkOrth G (fun v => (a v : ℚ))) (μ : ℚ)
    (hμ : ∀ w, (adjQ G).mulVec (fun v => (a v : ℚ)) w = - half a * b w + μ * a w) (w : Fin n) :
    (adjQ K).mulVec (fun v => (a v : ℚ)) w = half a * b w + μ * a w := by
  have hsq := sum_sq hs.1 (walk_sum ha)
  have hab : ∀ u, (b u : ℚ) * a u = 0 := by
    intro u
    rcases hs.2.2.1 u with h | h <;> rw [h] <;> simp
  have e : (adjQ K).mulVec (fun v => (a v : ℚ)) w
      = (adjQ G).mulVec (fun v => (a v : ℚ)) w + (a w : ℚ) * ∑ u, (b u : ℚ) * a u
        + (b w : ℚ) * ∑ u, (a u : ℚ) * a u := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [biSwitch_mat hs]
    ring
  rw [e, hμ w, hsq, Finset.sum_congr rfl fun u _ => hab u]
  simp
  ring

lemma adjQ_eq_iff {n : ℕ} {G K : SimpleGraph (Fin n)} {v w v' w' : Fin n} :
    adjQ K v' w' = adjQ G v w ↔ (K.Adj v' w' ↔ G.Adj v w) := by
  by_cases hG : G.Adj v w <;> by_cases hK : K.Adj v' w'
  · simp [adjQ_one hG, adjQ_one hK, hG, hK]
  · simp [adjQ_one hG, adjQ_zero hK, hG, hK]
  · simp [adjQ_zero hG, adjQ_one hK, hG, hK]
  · simp [adjQ_zero hG, adjQ_zero hK, hG, hK]

/-- CLOSING STEP.  A card map at `x ∈ supp a` that flips `b` and keeps `a` off `x` extends, by
`x ↦ x`, to an isomorphism `G ≃g K`. -/
theorem iso_of_card_map {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (x : Fin n) (hx : a x ≠ 0) (f : Equiv.Perm (Fin n))
    (hf : IsCardMap G K x f) (hflip : ∀ v, b (f v) = - b v)
    (hkeep : ∀ v, v ≠ x → a (f v) = a v) : Nonempty (G ≃g K) := by
  obtain ⟨μ, hμ⟩ := switch_eigen hc (biSwitch_symm hs) hne hb ha
  have hK := eigen_K hs ha μ hμ
  have key : ∀ v, v ≠ x → adjQ K (f v) x = adjQ G v x := by
    intro v hv
    have h1 := hK (f v)
    have h2 := hμ v
    have e : (adjQ K).mulVec (fun v => (a v : ℚ)) (f v)
        = (adjQ G).mulVec (fun v => (a v : ℚ)) v + (adjQ K (f v) x - adjQ G v x) * a x := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp f (fun u => adjQ K (f v) u * (a u : ℚ))]
      have t : ∀ u, adjQ K (f v) (f u) * (a (f u) : ℚ)
          = adjQ G v u * (a u : ℚ) + (if u = x then (adjQ K (f v) x - adjQ G v x) * a x else 0) := by
        intro u
        by_cases hu : u = x
        · subst hu; rw [hf.1]; simp only [ite_true]; ring
        · simp only [hu, ite_false, add_zero]; rw [hkeep u hu, adjQ_eq_iff.mpr (hf.2 v u hv hu)]
      rw [Finset.sum_congr rfl fun u _ => t u, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [e, h2, hflip v, hkeep v hv] at h1
    have hx' : (a x : ℚ) ≠ 0 := by exact_mod_cast hx
    have h3 : (adjQ K (f v) x - adjQ G v x) * a x = 0 := by push_cast at h1; linarith
    have h4 := (mul_eq_zero.mp h3).resolve_right hx'
    linarith
  have sG : ∀ v w, adjQ G v w = adjQ G w v := fun v w => (congrFun (congrFun (adjQ_symm G) v) w).symm
  have sK : ∀ v w, adjQ K v w = adjQ K w v := fun v w => (congrFun (congrFun (adjQ_symm K) v) w).symm
  refine ⟨⟨f, ?_⟩⟩
  intro v w
  change K.Adj (f v) (f w) ↔ G.Adj v w
  by_cases hv : v = x
  · by_cases hw : w = x
    · rw [hv, hw]; simp
    · rw [hv, hf.1, ← adjQ_eq_iff, sK, sG]; exact key w hw
  · by_cases hw : w = x
    · rw [hw, hf.1, ← adjQ_eq_iff]; exact key v hv
    · exact hf.2 v w hv hw

/-- A card isomorphism gives a card map. -/
lemma exists_cardMap {n : ℕ} (G K : SimpleGraph (Fin n)) (x : Fin n)
    (g : Recon.card G x ≃g Recon.card K x) : ∃ f : Equiv.Perm (Fin n), IsCardMap G K x f := by
  classical
  let e : Equiv.Perm {v : Fin n // v ∈ ({x}ᶜ : Set (Fin n))} := g.toEquiv
  refine ⟨Equiv.Perm.ofSubtype e, ?_, ?_⟩
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem e (by simp)
  · intro v w hv hw
    have mv : v ∈ ({x}ᶜ : Set (Fin n)) := by simpa using hv
    have mw : w ∈ ({x}ᶜ : Set (Fin n)) := by simpa using hw
    rw [Equiv.Perm.ofSubtype_apply_of_mem e mv, Equiv.Perm.ofSubtype_apply_of_mem e mw]
    exact g.map_rel_iff' (a := ⟨v, mv⟩) (b := ⟨w, mw⟩)

/-- Aligned form: with a switched set of size at least three, or of size one, `G ≅ K`. -/
theorem iso_of_not_two_two {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ)
    (hc : CorankTwo n G) (hg : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K x))
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ)))
    (h22 : ¬ ({v | a v = 1}.ncard = 2 ∧ {v | b v = 1}.ncard = 2)) : Nonempty (G ≃g K) := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := biSwitch_ne hs hne
  by_cases h3 : 3 ≤ {v | b v = 1}.ncard
  · obtain ⟨f, hf⟩ := exists_cardMap G K x (hg x).some
    obtain ⟨-, h2, h3'⟩ := card_maps G K a b hc hs hne ha hb x hx h3 f hf
    exact iso_of_card_map G K a b hc hs hne ha hb x hx f hf h2 h3'
  by_cases h3a : 3 ≤ {v | a v = 1}.ncard
  · obtain ⟨f, hf⟩ := exists_cardMap G K y (hg y).some
    obtain ⟨-, h2, h3'⟩ := card_maps G K b a hc (biSwitch_symm hs) hne hb ha y hy h3a f hf
    exact iso_of_card_map G K b a hc (biSwitch_symm hs) hne hb ha y hy f hf h2 h3'
  have pa : 0 < {v | a v = 1}.ncard := by
    have := half_pos hs.1 (walk_sum ha) ⟨x, hx⟩
    unfold half at this
    exact_mod_cast this
  have pb : 0 < {v | b v = 1}.ncard := by
    have := half_pos hs.2.1 (walk_sum hb) ⟨y, hy⟩
    unfold half at this
    exact_mod_cast this
  apply iso_of_size_one G K a b hc hs hne ha hb
  omega

/-- The part of the set left open: both switched sets have size exactly two. -/
def ResidualTwoTwo : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ G K : SimpleGraph (Fin n), CorankTwo n G →
    (∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) → K ≠ G →
    ∀ a b : Fin n → ℤ, BiSwitch G K a b → WalkOrth G (fun v => (a v : ℚ)) →
      WalkOrth G (fun v => (b v : ℚ)) → {v | a v = 1}.ncard = 2 → {v | b v = 1}.ncard = 2 →
      Nonempty (G ≃g K)

/-- REDUCTION (not a closure): the corank-two set is reconstructible once the `2 + 2` residual
is. -/
theorem corankTwo_of_residual (hres : ResidualTwoTwo) : CorankTwoReconstructible := by
  intro n hn G hc H ⟨σ, hσ⟩
  classical
  let K : SimpleGraph (Fin n) := H.comap σ
  have eKH : K ≃g H := { toEquiv := σ, map_rel_iff' := Iff.rfl }
  have hg : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K x) := by
    intro x
    refine ⟨(hσ x).some.trans (?_ : Recon.card H (σ x) ≃g Recon.card K x)⟩
    exact
      { toEquiv := (σ.subtypeEquiv (p := fun v => v ∈ ({x}ᶜ : Set (Fin n)))
          (q := fun w => w ∈ ({σ x}ᶜ : Set (Fin n))) (fun v => by simp)).symm
        map_rel_iff' := by
          intro v w
          change H.Adj (σ (σ.symm v.1)) (σ (σ.symm w.1)) ↔ H.Adj v.1 w.1
          simp }
  by_cases hne : K = G
  · exact ⟨hne ▸ eKH⟩
  obtain ⟨a, b, hs, ha, hb⟩ := normal_form hn G K hc hg hne
  by_cases h22 : {v | a v = 1}.ncard = 2 ∧ {v | b v = 1}.ncard = 2
  · exact ⟨(hres n hn G K hc hg hne a b hs ha hb h22.1 h22.2).some.trans eKH⟩
  · exact ⟨(iso_of_not_two_two G K a b hc hg hs hne ha hb h22).some.trans eKH⟩

/-- `A_K y = A_G y` for `y` orthogonal to both switch vectors. -/
lemma mulVec_K {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hs : BiSwitch G K a b)
    (y : Fin n → ℚ) (h1 : ∑ u, (a u : ℚ) * y u = 0) (h2 : ∑ u, (b u : ℚ) * y u = 0) :
    (adjQ K).mulVec y = (adjQ G).mulVec y := by
  ext v
  have e : (adjQ K).mulVec y v
      = (adjQ G).mulVec y v + (a v : ℚ) * ∑ u, (b u : ℚ) * y u + (b v : ℚ) * ∑ u, (a u : ℚ) * y u := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [biSwitch_mat hs]
    ring
  rw [e, h1, h2]; simp

/-- The two graphs have the same walk vectors. -/
lemma walk_K {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ} (hs : BiSwitch G K a b)
    (ha : WalkOrth G (fun v => (a v : ℚ))) (hb : WalkOrth G (fun v => (b v : ℚ))) (k : ℕ) :
    (adjQ K ^ k).mulVec (fun _ => (1 : ℚ)) = (adjQ G ^ k).mulVec (fun _ => 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ', ← Matrix.mulVec_mulVec]
    exact mulVec_K hs _ (ha k) (hb k)

/-- An isomorphism carries walk vectors to walk vectors. -/
lemma walk_iso {n : ℕ} {G K : SimpleGraph (Fin n)} (φ : G ≃g K) (k : ℕ) (v : Fin n) :
    (adjQ K ^ k).mulVec (fun _ => (1 : ℚ)) (φ v) = (adjQ G ^ k).mulVec (fun _ => 1) v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp φ.toEquiv]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : adjQ K (φ v) (φ.toEquiv u) = adjQ G v u := adjQ_eq_iff.mpr φ.map_rel_iff'
    have h2 := ih u
    simp only [Matrix.mulVec, dotProduct] at h2
    rw [h1]
    congr 1

/-- PROFILE STEP.  With both switched sets of size at least two, `G` and `K` are not isomorphic:
an isomorphism would fix every vertex, because no difference of two basis vectors is a combination
of the switch vectors. -/
theorem not_iso_of_two_two {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ)
    (hc : CorankTwo n G) (hs : BiSwitch G K a b) (hne : K ≠ G)
    (ha : WalkOrth G (fun v => (a v : ℚ))) (hb : WalkOrth G (fun v => (b v : ℚ)))
    (h2a : 2 ≤ {v | a v = 1}.ncard) (h2b : 2 ≤ {v | b v = 1}.ncard) : ¬ Nonempty (G ≃g K) := by
  rintro ⟨φ⟩
  have hfix : ∀ v, φ v = v := by
    intro v
    by_contra hv
    let d : Fin n → ℚ := fun w => (if w = φ v then 1 else 0) - (if w = v then 1 else 0)
    have hd : WalkOrth G d := by
      intro k
      have e : d ⬝ᵥ (adjQ G ^ k).mulVec (fun _ => 1)
          = (adjQ G ^ k).mulVec (fun _ => (1 : ℚ)) (φ v) - (adjQ G ^ k).mulVec (fun _ => 1) v := by
        simp only [dotProduct, d, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [e, ← walk_K hs ha hb k, walk_iso φ k v, walk_K hs ha hb k, sub_self]
    obtain ⟨α, β, e⟩ := switch_span hc hs hne ha hb hd
    have dv : d v = -1 := by simp [d, Ne.symm hv]
    have dφ : d (φ v) = 1 := by simp [d, hv]
    have d0 : ∀ w, w ≠ v → w ≠ φ v → d w = 0 := by intro w h h'; simp [d, h, h']
    -- a coefficient is zero as soon as its vector has two entries equal to one
    have zero_of : ∀ (c : Fin n → ℤ) (γ : ℚ), (∀ w, c w = 1 → d w = γ) → 2 ≤ {w | c w = 1}.ncard →
        γ = 0 := by
      intro c γ hγ h2
      obtain ⟨w1, w2, m1, m2, h12⟩ := (Set.one_lt_ncard_iff).mp (by omega : 1 < {w | c w = 1}.ncard)
      have g1 := hγ w1 m1
      have g2 := hγ w2 m2
      by_contra hne0
      have n1 : d w1 ≠ 0 := by rw [g1]; exact hne0
      have n2 : d w2 ≠ 0 := by rw [g2]; exact hne0
      have c1 : w1 = v ∨ w1 = φ v := by
        by_contra h; push Not at h; exact n1 (d0 w1 h.1 h.2)
      have c2 : w2 = v ∨ w2 = φ v := by
        by_contra h; push Not at h; exact n2 (d0 w2 h.1 h.2)
      rcases c1 with r1 | r1 <;> rcases c2 with r2 | r2
      · exact h12 (r1.trans r2.symm)
      · rw [r1, dv] at g1; rw [r2, dφ] at g2; linarith
      · rw [r1, dφ] at g1; rw [r2, dv] at g2; linarith
      · exact h12 (r1.trans r2.symm)
    have hα : α = 0 := by
      apply zero_of a α _ h2a
      intro w hw
      have hw' : a w = 1 := hw
      have bw : b w = 0 := (hs.2.2.1 w).resolve_left (by rw [hw']; norm_num)
      rw [e w, hw', bw]; simp
    have hβ : β = 0 := by
      apply zero_of b β _ h2b
      intro w hw
      have hw' : b w = 1 := hw
      have aw : a w = 0 := (hs.2.2.1 w).resolve_right (by rw [hw']; norm_num)
      rw [e w, hw', aw]; simp
    have := e v
    rw [dv, hα, hβ] at this
    norm_num at this
  apply hne
  ext v w
  have := φ.map_rel_iff' (a := v) (b := w)
  change K.Adj (φ v) (φ w) ↔ G.Adj v w at this
  rwa [hfix v, hfix w] at this

/-- The residual in contradiction form: an aligned pair with both switched sets of size two. -/
def ResidualTwoTwoFalse : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ G K : SimpleGraph (Fin n), CorankTwo n G →
    (∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) → K ≠ G →
    ∀ a b : Fin n → ℤ, BiSwitch G K a b → WalkOrth G (fun v => (a v : ℚ)) →
      WalkOrth G (fun v => (b v : ℚ)) → {v | a v = 1}.ncard = 2 → {v | b v = 1}.ncard = 2 → False

/-- The two forms of the residual are equivalent. -/
theorem residual_iff : ResidualTwoTwo ↔ ResidualTwoTwoFalse := by
  constructor
  · intro h n hn G K hc hg hne a b hs ha hb h1 h2
    exact not_iso_of_two_two G K a b hc hs hne ha hb (by omega) (by omega)
      (h n hn G K hc hg hne a b hs ha hb h1 h2)
  · intro h n hn G K hc hg hne a b hs ha hb h1 h2
    exact (h n hn G K hc hg hne a b hs ha hb h1 h2).elim

end R90C

namespace R90R

open SimpleGraph Matrix R89N R90B R90C

/-- Symmetry of `Pᵀ U_b` for a card map at a vertex of `A` (the first half of BUILD's `card_maps`,
which does not use `3 ≤ |B⁺|`). -/
theorem card_symm {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (x : Fin n) (hx : a x ≠ 0)
    (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) (i j : Fin n) :
    R90B.refl b (f i) j = R90B.refl b (f j) i := by
  have hbx : b x = 0 := (hs.2.2.1 x).resolve_left hx
  have h0 := walk_sum hb
  have hfx : ∀ v, f v = x ↔ v = x := fun v => by
    constructor
    · intro h; exact f.injective (h.trans hf.1.symm)
    · intro h; rw [h, hf.1]
  obtain ⟨hU, hU1, -⟩ := reflection_step G K a b hc hs hne ha hb x hx
  have hUU := refl_sq hs.2.1 h0 (biSwitch_ne hs hne).2
  have hUT : refl b * cardMat G x = cardMat K x * refl b := by
    rw [← hU, Matrix.mul_assoc _ (refl b) (refl b), hUU, Matrix.mul_one]
  let C : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => refl b (f i) j
  have hCv : ∀ y : Fin n → ℚ, ∀ i, C.mulVec y i = (refl b).mulVec y (f i) := fun y i => rfl
  have hCsymm : C.transpose = C := by
    refine commutant_involution_two (cardMat G x) C (fun _ => 1) (Pi.single x 1)
      ((adjQ G).mulVec (Pi.single x 1)) (cardMat_symm G x) ?_ ?_ ?_ ?_
      (card_cyclic hc hs hne ha hb hx)
    · ext i j
      have e := congrFun (congrFun hUT (f i)) j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp f (fun k => cardMat K x (f i) k * _)] at e
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [cardMat_map hf] at e
      exact e
    · ext i j
      have e := congrFun (congrFun hUU i) j
      rw [Matrix.mul_apply, ← Equiv.sum_comp f (fun k => refl b i k * _)] at e
      rw [Matrix.mul_apply, ← e]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun (refl_symm b) i) (f k)
      rw [Matrix.transpose_apply] at this
      rw [Matrix.transpose_apply, ← this]
      rfl
    · ext i; rw [hCv, hU1]
    · ext i
      rw [hCv, refl_mulVec]
      simp [Pi.single_apply, hbx, hfx]
  have e := congrFun (congrFun hCsymm i) j
  simp only [C, Matrix.transpose_apply, Matrix.of_apply] at e
  exact e.symm

/-- The integer form of `card_symm`. -/
theorem card_symm_int {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (x : Fin n) (hx : a x ≠ 0)
    (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) (i j : Fin n) :
    (half b : ℤ) * ((if f i = j then 1 else 0) - (if f j = i then 1 else 0))
      = b (f i) * b j - b (f j) * b i := by
  have hq := (half_pos hs.2.1 (walk_sum hb) (biSwitch_ne hs hne).2).ne'
  have e := card_symm G K a b hc hs hne ha hb x hx f hf i j
  simp only [R90B.refl, Matrix.of_apply] at e
  have e2 : (half b : ℚ) * ((if f i = j then 1 else 0) - (if f j = i then 1 else 0))
      = b (f i) * b j - b (f j) * b i := by
    field_simp at e
    linear_combination e
  exact_mod_cast e2

/-- INTEGRALITY STEP for `q = 2` (pure).  If `2 (P - Pᵀ) = (P b) bᵀ - b (P b)ᵀ` then either `P` is an
involution keeping `b` up to one global sign, or `P²` is the identity off the support of `b` and
`P` keeps the support of `b` with `b ∘ P² = - b` there. -/
theorem shape_of_symm {V : Type*} [DecidableEq V] (f : Equiv.Perm V) (b : V → ℤ)
    (hb : ∀ v, b v = 0 ∨ b v = 1 ∨ b v = -1)
    (h : ∀ i j, (2 : ℤ) * ((if f i = j then 1 else 0) - (if f j = i then 1 else 0))
      = b (f i) * b j - b (f j) * b i) :
    ((∀ i, f (f i) = i) ∧ ((∀ i, b (f i) = b i) ∨ (∀ i, b (f i) = - b i))) ∨
    ((∀ v, b v = 0 → f (f v) = v) ∧ (∀ v, b v ≠ 0 → b (f v) ≠ 0 ∧ b (f (f v)) = - b v)) := by
  -- a point moved by `f²` lies in the support, with its image, and `f²` flips its sign
  have key : ∀ i, f (f i) ≠ i → b i ≠ 0 ∧ b (f i) ≠ 0 ∧ b (f (f i)) = - b i := by
    intro i hne
    have := h i (f i)
    rw [ite_eq_left rfl, ite_eq_right hne] at this
    rcases hb i with e1 | e1 | e1 <;> rcases hb (f i) with e2 | e2 | e2 <;>
      rcases hb (f (f i)) with e3 | e3 | e3 <;> rw [e1, e2, e3] at this ⊢ <;> omega
  by_cases hinv : ∀ i, f (f i) = i
  · left
    refine ⟨hinv, ?_⟩
    have h2 : ∀ i j, b (f i) * b j = b (f j) * b i := by
      intro i j
      have := h i j
      have e : (f j = i) ↔ (f i = j) := by
        constructor
        · intro e; rw [← e, hinv]
        · intro e; rw [← e, hinv]
      simp only [e, sub_self, mul_zero] at this
      linarith
    by_cases h0 : ∀ i, b i = 0
    · left; intro i; rw [h0, h0]
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      have hii := h2 i (f i)
      rw [hinv] at hii
      rcases hb i with e | e | e
      · exact absurd e hi
      · rcases hb (f i) with e' | e' | e'
        · rw [e, e'] at hii; norm_num at hii
        · left; intro j; have := h2 i j; rw [e, e'] at this; linarith
        · right; intro j; have := h2 i j; rw [e, e'] at this; linarith
      · rcases hb (f i) with e' | e' | e'
        · rw [e, e'] at hii; norm_num at hii
        · right; intro j; have := h2 i j; rw [e, e'] at this; linarith
        · left; intro j; have := h2 i j; rw [e, e'] at this; linarith
  · right
    push Not at hinv
    obtain ⟨i0, hi0⟩ := hinv
    obtain ⟨k1, k2, k3⟩ := key i0 hi0
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · by_contra hne
      exact (key v hne).1 hv
    · have hmov : f (f v) ≠ v := by
        intro hfix
        have e : ∀ w, (f w = v) ↔ (f v = w) := by
          intro w
          constructor
          · intro e; exact f.injective (hfix.trans e.symm)
          · intro e; rw [← e, hfix]
        have t1 := h v i0
        have t2 := h v (f i0)
        simp only [e, sub_self, mul_zero] at t1 t2
        rw [k3] at t2
        rcases hb i0 with e1 | e1 | e1 <;> rcases hb (f i0) with e2 | e2 | e2 <;>
          rcases hb v with e3 | e3 | e3 <;> rcases hb (f v) with e4 | e4 | e4 <;>
          rw [e1, e2, e3, e4] at t1 t2 <;> first | omega | exact hv e3 | exact k1 e1 | exact k2 e2
      obtain ⟨-, m2, m3⟩ := key v hmov
      exact ⟨m2, m3⟩

/-- TRANSPORT of `b` through a card map at `x ∈ A`: the `b ∘ f`-weighted neighbourhood sum in `G`
at `v ≠ x` is `q a(f v) + μ b(f v)`, with `μ` the constant of `switch_eigen`. -/
theorem transport_b {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ)
    (hs : BiSwitch G K a b) (hb : WalkOrth G (fun v => (b v : ℚ))) (x : Fin n) (hx : a x ≠ 0)
    (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) (μ : ℚ)
    (hμ : ∀ w, (adjQ G).mulVec (fun v => (b v : ℚ)) w = - half b * a w + μ * b w)
    (v : Fin n) (hv : v ≠ x) :
    (adjQ G).mulVec (fun w => (b (f w) : ℚ)) v = half b * a (f v) + μ * b (f v) := by
  have hbx : b x = 0 := (hs.2.2.1 x).resolve_left hx
  have h0 := walk_sum hb
  have hsq := sum_sq hs.2.1 h0
  have hfx : f v ≠ x := fun c => hv (f.injective (c.trans hf.1.symm))
  have hab : ∑ w, (a w : ℚ) * b w = 0 := Finset.sum_eq_zero fun w _ => by
    rcases hs.2.2.1 w with h | h <;> simp [h]
  have hK : (cardMat K x).mulVec (fun v => (b v : ℚ)) (f v) = half b * a (f v) + μ * b (f v) := by
    rw [cardMat_mulVec K x _ (by simp [hbx]), ite_eq_right hfx]
    have : (adjQ K).mulVec (fun v => (b v : ℚ)) (f v) = (adjQ G).mulVec (fun v => (b v : ℚ)) (f v)
        + a (f v) * (∑ w, (b w : ℚ) * b w) + b (f v) * (∑ w, (a w : ℚ) * b w) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [biSwitch_mat hs (f v) w]; ring
    rw [this, hμ, hsq, hab]; ring
  have hKf : (cardMat K x).mulVec (fun v => (b v : ℚ)) (f v)
      = (cardMat G x).mulVec (fun v => (b (f v) : ℚ)) v := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp f]
    exact Finset.sum_congr rfl fun w _ => by rw [cardMat_map hf]
  rw [← hK, hKf, cardMat_mulVec G x _ (by simp [hf.1, hbx]), ite_eq_right hv]

/-- The obligation `TwoTwoCardMaps` of `Close.lean`, together with the transport identity. -/
theorem twoTwo_shape {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (h2a : 2 ≤ {v | a v = 1}.ncard)
    (h2b : {v | b v = 1}.ncard = 2) (x : Fin n) (hx : a x ≠ 0)
    (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) :
    (∀ v, b v = 0 → f (f v) = v) ∧ (∀ v, b v ≠ 0 → b (f v) ≠ 0 ∧ b (f (f v)) = - b v) ∧
      (∀ v, v ≠ x → a v ≠ 0 → a (f v) = 0 ∧ b (f v) = 0) := by
  classical
  have hbx : b x = 0 := (hs.2.2.1 x).resolve_left hx
  have h0 := walk_sum hb
  have hq := (half_pos hs.2.1 h0 (biSwitch_ne hs hne).2).ne'
  have hhalf : (half b : ℤ) = 2 := by unfold half; rw [h2b]; rfl
  have hhalfQ : (half b : ℚ) = 2 := by unfold half; rw [h2b]; rfl
  obtain ⟨μ, hμ⟩ := switch_eigen hc hs hne ha hb
  have htr := transport_b G K a b hs hb x hx f hf μ hμ
  have hsym : ∀ i j, (2 : ℤ) * ((if f i = j then 1 else 0) - (if f j = i then 1 else 0))
      = b (f i) * b j - b (f j) * b i := by
    intro i j
    rw [← hhalf]
    exact card_symm_int G K a b hc hs hne ha hb x hx f hf i j
  rcases shape_of_symm f b hs.2.1 hsym with ⟨hff, hsign⟩ | ⟨s1, s2⟩
  · exfalso
    rcases hsign with h | h
    · have key : ∀ v, v ≠ x → (a (f v) : ℚ) = - a v := by
        intro v hv
        have e := htr v hv
        simp only [h] at e
        rw [hμ v] at e
        have : (half b : ℚ) * (a (f v) + a v) = 0 := by linear_combination -e
        have := (mul_eq_zero.mp this).resolve_left hq
        linarith
      have s0 := walk_sum ha
      have s1 : ∑ v, (a (f v) : ℚ) = 0 := by
        rw [Equiv.sum_comp f (fun v => (a v : ℚ))]; exact s0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at s0 s1
      rw [Finset.sum_congr rfl fun v hv => key v (Finset.ne_of_mem_erase hv),
        Finset.sum_neg_distrib, hf.1] at s1
      apply hx
      have : (a x : ℚ) = 0 := by linarith
      exact_mod_cast this
    · have hkeep : ∀ v, v ≠ x → a (f v) = a v := by
        intro v hv
        have e := htr v hv
        have hneg : (fun v => (b (f v) : ℚ)) = - (fun v => (b v : ℚ)) := by
          ext v; simp [h]
        rw [hneg, Matrix.mulVec_neg, Pi.neg_apply, hμ v, h] at e
        push_cast at e
        have : (half b : ℚ) * (a (f v) - a v) = 0 := by linear_combination -e
        have := (mul_eq_zero.mp this).resolve_left hq
        have : (a (f v) : ℚ) = a v := by linarith
        exact_mod_cast this
      exact not_iso_of_two_two G K a b hc hs hne ha hb h2a (by omega)
        (iso_of_card_map G K a b hc hs hne ha hb x hx f hf h hkeep)
  · refine ⟨s1, s2, fun v hv hav => ?_⟩
    have hbv : b v = 0 := (hs.2.2.1 v).resolve_left hav
    -- the support of `b` is kept in both directions
    have hsupp : ∀ w, b w = 0 → b (f w) = 0 := by
      intro w hw
      by_contra hne'
      have := (s2 (f w) hne').1
      rw [s1 w hw] at this
      exact this hw
    have hbf : b (f v) = 0 := hsupp v hbv
    refine ⟨?_, hbf⟩
    -- the two sums of `b ∘ f` over the sets of `b` vanish
    have hS : ∑ w, (b w : ℚ) * b (f w) = 0 := by
      have e1 : ∑ w, (b (f w) : ℚ) * b (f (f w)) = ∑ w, (b w : ℚ) * b (f w) :=
        Equiv.sum_comp f (fun w => (b w : ℚ) * b (f w))
      have e2 : ∑ w, (b (f w) : ℚ) * b (f (f w)) = - ∑ w, (b w : ℚ) * b (f w) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : b w = 0
        · rw [hsupp w hw, hw]; simp
        · rw [(s2 w hw).2]; push_cast; ring
      linarith
    have hT : ∑ w, (b (f w) : ℚ) = 0 := by
      rw [Equiv.sum_comp f (fun w => (b w : ℚ))]; exact h0
    have e := htr v hv
    have hterm : ∀ w, adjQ G v w * (b (f w) : ℚ)
        = (1 / 2) * (b (f w) : ℚ) - (a v : ℚ) / 2 * ((b w : ℚ) * b (f w)) := by
      intro w
      by_cases hw : b w = 0
      · rw [hsupp w hw, hw]; simp
      · have hne0 : a v * b w + b v * a w ≠ 0 := by
          rw [hbv, zero_mul, add_zero]; exact mul_ne_zero hav hw
        have h45 := (hs.2.2.2.2 v w hne0).1
        rw [hbv, zero_mul, add_zero] at h45
        have hadj : adjQ G v w = (1 - (a v : ℚ) * b w) / 2 := by
          by_cases hG : G.Adj v w
          · rw [adjQ_one hG]
            have := h45.mp hG
            have : (a v : ℚ) * b w = -1 := by exact_mod_cast this
            rw [this]; norm_num
          · rw [adjQ_zero hG]
            have : a v * b w = 1 := by
              rcases hs.1 v with h' | h' | h' <;> rcases hs.2.1 w with h'' | h'' | h'' <;>
                rw [h', h''] at h45 hne0 ⊢ <;> simp_all
            have : (a v : ℚ) * b w = 1 := by exact_mod_cast this
            rw [this]; norm_num
        rw [hadj]
        have hbb : (b w : ℚ) * b w = 1 := by
          rcases hs.2.1 w with h'' | h'' | h'' <;> rw [h''] <;> simp_all
        ring
    have hzero : (adjQ G).mulVec (fun w => (b (f w) : ℚ)) v = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hS, hT]
      ring
    rw [hzero, hbf] at e
    have : (half b : ℚ) * (a (f v)) = 0 := by push_cast at e; linarith
    have := (mul_eq_zero.mp this).resolve_left hq
    exact_mod_cast this

end R90R

namespace R90R

open SimpleGraph Matrix R89N R90B R90C

/-- ASYMMETRY.  With both switched sets of size at least two, every automorphism of `G` is the
identity (the profile argument of `not_iso_of_two_two`, for `G` itself). -/
theorem aut_trivial {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ)
    (hc : CorankTwo n G) (hs : BiSwitch G K a b) (hne : K ≠ G)
    (ha : WalkOrth G (fun v => (a v : ℚ))) (hb : WalkOrth G (fun v => (b v : ℚ)))
    (h2a : 2 ≤ {v | a v = 1}.ncard) (h2b : 2 ≤ {v | b v = 1}.ncard)
    (θ : Equiv.Perm (Fin n)) (hθ : ∀ v w, G.Adj (θ v) (θ w) ↔ G.Adj v w) : θ = 1 := by
  let φ : G ≃g G := ⟨θ, fun {v w} => hθ v w⟩
  ext v
  by_contra hv
  have hv' : φ v ≠ v := fun e => hv (by simpa [φ] using congrArg Fin.val e)
  let d : Fin n → ℚ := fun w => (if w = φ v then 1 else 0) - (if w = v then 1 else 0)
  have hd : WalkOrth G d := by
    intro k
    have e : d ⬝ᵥ (adjQ G ^ k).mulVec (fun _ => 1)
        = (adjQ G ^ k).mulVec (fun _ => (1 : ℚ)) (φ v) - (adjQ G ^ k).mulVec (fun _ => 1) v := by
      simp only [dotProduct, d, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e, walk_iso φ k v, sub_self]
  obtain ⟨α, β, e⟩ := switch_span hc hs hne ha hb hd
  have dv : d v = -1 := by simp [d, Ne.symm hv']
  have dφ : d (φ v) = 1 := by simp [d, hv']
  have d0 : ∀ w, w ≠ v → w ≠ φ v → d w = 0 := by intro w h h'; simp [d, h, h']
  have zero_of : ∀ (c : Fin n → ℤ) (γ : ℚ), (∀ w, c w = 1 → d w = γ) → 2 ≤ {w | c w = 1}.ncard →
      γ = 0 := by
    intro c γ hγ h2
    obtain ⟨w1, w2, m1, m2, h12⟩ := (Set.one_lt_ncard_iff).mp (by omega : 1 < {w | c w = 1}.ncard)
    have g1 := hγ w1 m1
    have g2 := hγ w2 m2
    by_contra hne0
    have n1 : d w1 ≠ 0 := by rw [g1]; exact hne0
    have n2 : d w2 ≠ 0 := by rw [g2]; exact hne0
    have c1 : w1 = v ∨ w1 = φ v := by
      by_contra h; push Not at h; exact n1 (d0 w1 h.1 h.2)
    have c2 : w2 = v ∨ w2 = φ v := by
      by_contra h; push Not at h; exact n2 (d0 w2 h.1 h.2)
    rcases c1 with r1 | r1 <;> rcases c2 with r2 | r2
    · exact h12 (r1.trans r2.symm)
    · rw [r1, dv] at g1; rw [r2, dφ] at g2; linarith
    · rw [r1, dφ] at g1; rw [r2, dv] at g2; linarith
    · exact h12 (r1.trans r2.symm)
  have hα : α = 0 := by
    apply zero_of a α _ h2a
    intro w hw
    have hw' : a w = 1 := hw
    have bw : b w = 0 := (hs.2.2.1 w).resolve_left (by rw [hw']; norm_num)
    rw [e w, hw', bw]; simp
  have hβ : β = 0 := by
    apply zero_of b β _ h2b
    intro w hw
    have hw' : b w = 1 := hw
    have aw : a w = 0 := (hs.2.2.1 w).resolve_right (by rw [hw']; norm_num)
    rw [e w, hw', aw]; simp
  have := e v
  rw [dv, hα, hβ] at this
  norm_num at this

/-- NEXT OBLIGATION (statement only).  In the residual there is a non-trivial automorphism of `G`.
Paper construction (`r90/residual.md`): the flip of `A` and the flip of `B` that are not squares of
card-map rotations, the identity on the common image `F` of the card maps, and
`f_{x₂} f_{x₁} h_{y₂} h_{y₁}` on the rest of the hub.  As a bare proposition this is equivalent to
`ResidualTwoTwoFalse` (see `residual_of_theta`); it is not a smaller statement, it only fixes the
form of the contradiction. -/
def ThetaExists : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ G K : SimpleGraph (Fin n), CorankTwo n G →
    (∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) → K ≠ G →
    ∀ a b : Fin n → ℤ, BiSwitch G K a b → WalkOrth G (fun v => (a v : ℚ)) →
      WalkOrth G (fun v => (b v : ℚ)) → {v | a v = 1}.ncard = 2 → {v | b v = 1}.ncard = 2 →
      ∃ θ : Equiv.Perm (Fin n), θ ≠ 1 ∧ ∀ v w, G.Adj (θ v) (θ w) ↔ G.Adj v w

/-- The residual follows from a non-trivial automorphism. -/
theorem residual_of_theta (h : ThetaExists) : ResidualTwoTwoFalse := by
  intro n hn G K hc hg hne a b hs ha hb h1 h2
  obtain ⟨θ, hθ, hadj⟩ := h n hn G K hc hg hne a b hs ha hb h1 h2
  exact hθ (aut_trivial G K a b hc hs hne ha hb (by omega) (by omega) θ hadj)

/-- A card map at `x ∈ A` keeps the support of `b` in both directions (`q = 2`). -/
theorem supp_iff {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (h2a : 2 ≤ {v | a v = 1}.ncard)
    (h2b : {v | b v = 1}.ncard = 2) (x : Fin n) (hx : a x ≠ 0)
    (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) (w : Fin n) : b (f w) = 0 ↔ b w = 0 := by
  obtain ⟨s1, s2, -⟩ := twoTwo_shape G K a b hc hs hne ha hb h2a h2b x hx f hf
  constructor
  · intro h
    by_contra hw
    exact (s2 w hw).1 h
  · intro hw
    by_contra hne'
    have := (s2 (f w) hne').1
    rw [s1 w hw] at this
    exact this hw

/-- HUB TRANSPORT.  For a card map `f` at `x ∈ A` and a hub vertex `r`: the sum of `b ∘ f` over the
neighbours of `r` is `2 a(f r)`. -/
theorem hub_transport {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) (h2a : 2 ≤ {v | a v = 1}.ncard)
    (h2b : {v | b v = 1}.ncard = 2) (x : Fin n) (hx : a x ≠ 0)
    (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) (r : Fin n) (har : a r = 0) (hbr : b r = 0) :
    (adjQ G).mulVec (fun w => (b (f w) : ℚ)) r = 2 * a (f r) := by
  obtain ⟨μ, hμ⟩ := switch_eigen hc hs hne ha hb
  have hrx : r ≠ x := fun e => hx (e ▸ har)
  have h := transport_b G K a b hs hb x hx f hf μ hμ r hrx
  have hb0 : b (f r) = 0 := (supp_iff G K a b hc hs hne ha hb h2a h2b x hx f hf r).mpr hbr
  have hhalf : (half b : ℚ) = 2 := by unfold half; rw [h2b]; rfl
  rw [h, hb0, hhalf]; simp

/-- EDGE TRANSFER.  A card map at `x` carries adjacency in `G` to adjacency in `G` for every pair
off `x` whose images are not split between the two switched sets. -/
theorem adj_transfer {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hs : BiSwitch G K a b)
    (x : Fin n) (f : Equiv.Perm (Fin n)) (hf : IsCardMap G K x f) (v w : Fin n) (hv : v ≠ x)
    (hw : w ≠ x) (h : a (f v) * b (f w) + b (f v) * a (f w) = 0) :
    G.Adj (f v) (f w) ↔ G.Adj v w := by
  rw [← hf.2 v w hv hw]
  exact (hs.2.2.2.1 (f v) (f w) h).symm

end R90R

namespace R90T

/-- signs of the four labels -/
def sg : Fin 4 → ℤ := ![1, 1, -1, -1]
/-- the rotation `0 → 1 → 2 → 3 → 0` -/
def rot : Fin 4 → Fin 4 := ![1, 2, 3, 0]
def rot' : Fin 4 → Fin 4 := ![3, 0, 1, 2]
def ros : Fin 4 → Fin 4 := ![1, 3, 0, 2]
def ros' : Fin 4 → Fin 4 := ![2, 0, 3, 1]

/-- weighted sum over a pattern -/
def wt (β : Fin 4 → Bool) (c : Fin 4 → ℤ) : ℤ := ∑ j, if β j then c j else 0
/-- the pattern with exactly the labels `i`, `k` -/
def pr (i k : Fin 4) : Fin 4 → Bool := fun j => decide (j = i) || decide (j = k)

set_option maxRecDepth 100000 in
lemma rho_cases : ∀ ρ : Fin 4 → Fin 4, (∀ i j, ρ i = ρ j → i = j) → (∀ j, sg (ρ (ρ j)) = - sg j) →
    ρ = rot ∨ ρ = rot' ∨ ρ = ros ∨ ρ = ros' := by decide

lemma pat_rot : ∀ β : Fin 4 → Bool, wt β sg = 0 →
    (wt β (fun j => sg (rot j)) = 2 → β = pr 0 3) ∧ (wt β (fun j => sg (rot j)) = -2 → β = pr 1 2) ∧
    (wt β (fun j => sg (rot' j)) = 2 → β = pr 1 2) ∧ (wt β (fun j => sg (rot' j)) = -2 → β = pr 0 3) := by
  decide

lemma pat_ros : ∀ β : Fin 4 → Bool, wt β sg = 0 →
    (wt β (fun j => sg (ros j)) = 2 ∨ wt β (fun j => sg (ros j)) = -2 → β = pr 0 2 ∨ β = pr 1 3) ∧
    (wt β (fun j => sg (ros' j)) = 2 ∨ wt β (fun j => sg (ros' j)) = -2 → β = pr 0 2 ∨ β = pr 1 3) := by
  decide

lemma wt_vals : wt (pr 0 3) (fun j => sg (rot j)) = 2 ∧ wt (pr 1 2) (fun j => sg (rot j)) = -2 ∧
    wt (pr 0 2) (fun j => sg (rot j)) = 0 ∧ wt (pr 1 3) (fun j => sg (rot j)) = 0 ∧
    wt (pr 0 2) (fun j => sg (ros j)) ≠ 0 ∧ wt (pr 1 3) (fun j => sg (ros j)) ≠ 0 ∧
    wt (pr 0 2) (fun j => sg (ros' j)) ≠ 0 ∧ wt (pr 1 3) (fun j => sg (ros' j)) ≠ 0 := by decide

lemma pat_shift : ∀ β γ : Fin 4 → Bool, (∀ j, γ (rot j) = β j) →
    (β = pr 0 2 → γ = pr 1 3) ∧ (β = pr 1 3 → γ = pr 0 2) := by decide

lemma pr_ne : pr 0 2 ≠ pr 1 3 ∧ pr 0 3 ≠ pr 1 2 := by decide

variable {V : Type*}

open Classical in
/-- neighbourhood pattern of `r` on a labelled set -/
noncomputable def pat (G : SimpleGraph V) (x : Fin 4 → V) (r : V) : Fin 4 → Bool :=
  fun j => decide (G.Adj r (x j))

lemma pat_iff {G : SimpleGraph V} {x : Fin 4 → V} {r : V} {j : Fin 4} :
    pat G x r j = true ↔ G.Adj r (x j) := by simp [pat]

lemma pat_congr {G : SimpleGraph V} {x y : Fin 4 → V} {r s : V} {i j : Fin 4}
    (h : G.Adj r (x i) ↔ G.Adj s (y j)) : pat G x r i = pat G y s j := by
  rw [Bool.eq_iff_iff, pat_iff, pat_iff]; exact h

/-- labelling of the support of `a` -/
def Lab (a : V → ℤ) (x : Fin 4 → V) : Prop :=
  Function.Injective x ∧ (∀ i, a (x i) = sg i) ∧ ∀ v, a v ≠ 0 → ∃ i, x i = v

/-- a card map at the hole `u` in the support of `a` -/
def Hole (G : SimpleGraph V) (a b : V → ℤ) (y : Fin 4 → V) (u : V) (f : Equiv.Perm V) : Prop :=
  f u = u ∧ (∀ v, b v = 0 → f (f v) = v) ∧ (∀ v, b v ≠ 0 → b (f v) ≠ 0 ∧ b (f (f v)) = - b v) ∧
  (∀ v, v ≠ u → a v ≠ 0 → a (f v) = 0 ∧ b (f v) = 0) ∧
  (∀ v w, v ≠ u → w ≠ u → a (f v) * b (f w) + b (f v) * a (f w) = 0 →
    (G.Adj (f v) (f w) ↔ G.Adj v w)) ∧
  (∀ r, a r = 0 → b r = 0 → wt (pat G y r) (fun j => b (f (y j))) = 2 * a (f r))

/-- the data of one side -/
def Pack (G : SimpleGraph V) (a b : V → ℤ) (x y : Fin 4 → V) (f : Fin 4 → Equiv.Perm V) : Prop :=
  (∀ v, a v = 0 ∨ b v = 0) ∧ Lab a x ∧ Lab b y ∧
  (∀ r, a r = 0 → b r = 0 → wt (pat G x r) sg = 0) ∧
  (∀ r, a r = 0 → b r = 0 → wt (pat G y r) sg = 0) ∧
  (∀ i, Hole G a b y (x i) (f i)) ∧ ∀ j, f 0 (y j) = y (rot j)

/-- which of the three image vertices is hit by hole `i` at label `k ≠ i` -/
def tau (e1 e2 e3 : Bool) : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, bif e1 then 2 else 1, bif e1 then 1 else 2],
    ![bif e2 then 2 else 1, bif e2 then 1 else 2, 0, 0],
    ![bif e3 then 2 else 1, bif e3 then 1 else 2, 0, 0]]

lemma sg_ne : ∀ i, sg i ≠ 0 := by decide
lemma sg_pm : ∀ i, sg i = 1 ∨ sg i = -1 := by decide

lemma three_absurd {T : V → Prop} {g : V → V} {t1 t2 t3 : V} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3)
    (h23 : t2 ≠ t3) (hT : ∀ r, T r → r = t1 ∨ r = t2 ∨ r = t3) (m1 : T t1) (m2 : T t2) (m3 : T t3)
    (hg : ∀ r, T r → T (g r)) (hn : ∀ r, T r → g r ≠ r) (hi : ∀ r, T r → g (g r) = r) : False := by
  have i1 := hi _ m1
  have i2 := hi _ m2
  have i3 := hi _ m3
  have n1 := hn _ m1
  have n2 := hn _ m2
  have n3 := hn _ m3
  rcases hT _ (hg _ m1) with e1 | e1 | e1 <;> rcases hT _ (hg _ m2) with e2 | e2 | e2 <;>
    rcases hT _ (hg _ m3) with e3 | e3 | e3 <;> simp_all

lemma three_others : ∀ i : Fin 4, ∃ k1 k2 k3 : Fin 4, k1 ≠ i ∧ k2 ≠ i ∧ k3 ≠ i ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧
    k2 ≠ k3 ∧ ∀ k, k ≠ i → k = k1 ∨ k = k2 ∨ k = k3 := by decide

variable {G : SimpleGraph V} {a b : V → ℤ} {x y : Fin 4 → V} {f : Fin 4 → Equiv.Perm V}

lemma hole_b0 {u : V} {g : Equiv.Perm V} (h : Hole G a b y u g) {r : V} (hr : b r = 0) :
    b (g r) = 0 := by
  by_contra hne
  have := (h.2.2.1 _ hne).1
  rw [h.2.1 r hr] at this
  exact this hr

/-- images of the other labels are hub vertices -/
lemma img_hub (P : Pack G a b x y f) {i k : Fin 4} (hk : k ≠ i) :
    a (f i (x k)) = 0 ∧ b (f i (x k)) = 0 := by
  obtain ⟨-, hx, -, -, -, hf, -⟩ := P
  exact (hf i).2.2.2.1 _ (fun e => hk (hx.1 e)) (by rw [hx.2.1]; exact sg_ne k)

lemma img_inv (P : Pack G a b x y f) (i k : Fin 4) : f i (f i (x k)) = x k := by
  obtain ⟨hd, hx, -, -, -, hf, -⟩ := P
  exact (hf i).2.1 _ ((hd _).resolve_left (by rw [hx.2.1]; exact sg_ne k))

/-- a hub vertex sent into `A` is an image -/
lemma hub_of_img (P : Pack G a b x y f) {i : Fin 4} {r : V} (ha : a r = 0) (hb : b r = 0)
    (h : a (f i r) ≠ 0) : ∃ k, k ≠ i ∧ f i (x k) = r ∧ a (f i r) = sg k := by
  obtain ⟨hd, hx, -, -, -, hf, -⟩ := P
  obtain ⟨k, hk⟩ := hx.2.2 _ h
  have e : f i (x k) = r := by rw [hk, (hf i).2.1 r hb]
  refine ⟨k, ?_, e, by rw [← hk, hx.2.1]⟩
  rintro rfl
  rw [(hf k).1] at e
  rw [← e, hx.2.1] at ha
  exact sg_ne k ha

/-- the action on `B` in labels -/
lemma exists_rho (P : Pack G a b x y f) (i : Fin 4) : ∃ ρ : Fin 4 → Fin 4,
    (∀ j, f i (y j) = y (ρ j)) ∧ (ρ = rot ∨ ρ = rot' ∨ ρ = ros ∨ ρ = ros') := by
  obtain ⟨hd, hx, hy, -, -, hf, -⟩ := P
  have h1 : ∀ j, ∃ k, y k = f i (y j) := fun j =>
    hy.2.2 _ ((hf i).2.2.1 _ (by rw [hy.2.1]; exact sg_ne j)).1
  choose ρ hρ using h1
  refine ⟨ρ, fun j => (hρ j).symm, rho_cases ρ ?_ ?_⟩
  · intro j k e
    exact hy.1 ((f i).injective (by rw [← hρ, ← hρ, e]))
  · intro j
    have := ((hf i).2.2.1 (y j) (by rw [hy.2.1]; exact sg_ne j)).2
    rwa [← hρ, ← hρ, hy.2.1, hy.2.1] at this

lemma hub_sum (P : Pack G a b x y f) {i : Fin 4} {ρ : Fin 4 → Fin 4} (hρ : ∀ j, f i (y j) = y (ρ j))
    {r : V} (ha : a r = 0) (hb : b r = 0) :
    wt (pat G y r) (fun j => sg (ρ j)) = 2 * a (f i r) := by
  obtain ⟨-, -, hy, -, -, hf, -⟩ := P
  rw [← (hf i).2.2.2.2.2 r ha hb]
  congr 1; ext j; rw [hρ, hy.2.1]

lemma img_sum (P : Pack G a b x y f) {i k : Fin 4} {ρ : Fin 4 → Fin 4}
    (hρ : ∀ j, f i (y j) = y (ρ j)) (hk : k ≠ i) :
    wt (pat G y (f i (x k))) (fun j => sg (ρ j)) = 2 * sg k := by
  rw [hub_sum P hρ (img_hub P hk).1 (img_hub P hk).2, img_inv P, P.2.1.2.1]

/-- hub vertices of the types not used by hole `0` are permuted without fixed point -/
lemma no_ros (P : Pack G a b x y f) (i : Fin 4) {ρ : Fin 4 → Fin 4} (hρ : ∀ j, f i (y j) = y (ρ j))
    (h : ρ = ros ∨ ρ = ros') : False := by
  obtain ⟨k1, k2, k3, n1, n2, n3, n12, n13, n23, hall⟩ := three_others i
  have hinj : ∀ k l, k ≠ l → f i (x k) ≠ f i (x l) := fun k l hkl e =>
    hkl (P.2.1.1 ((f i).injective e))
  let T : V → Prop := fun r => a r = 0 ∧ b r = 0 ∧ (pat G y r = pr 0 2 ∨ pat G y r = pr 1 3)
  have hT : ∀ k, k ≠ i → T (f i (x k)) := by
    intro k hk
    obtain ⟨h1, h2⟩ := img_hub P hk
    refine ⟨h1, h2, ?_⟩
    have hs := img_sum P hρ hk
    have hb := P.2.2.2.2.1 _ h1 h2
    have h3 : 2 * sg k = 2 ∨ 2 * sg k = -2 := by rcases sg_pm k with e | e <;> rw [e] <;> simp
    rw [← hs] at h3
    rcases h with rfl | rfl
    · exact (pat_ros _ hb).1 h3
    · exact (pat_ros _ hb).2 h3
  have h0 : ∀ r, T r → T (f 0 r) ∧ f 0 r ≠ r := by
    rintro r ⟨h1, h2, h3⟩
    have hs := hub_sum P P.2.2.2.2.2.2 h1 h2
    have e0 : a (f 0 r) = 0 := by
      rcases h3 with e | e <;> rw [e] at hs
      · rw [wt_vals.2.2.1] at hs; omega
      · rw [wt_vals.2.2.2.1] at hs; omega
    have e1 := hole_b0 (P.2.2.2.2.2.1 0) h2
    have hr : r ≠ x 0 := fun e => sg_ne 0 (by rw [← P.2.1.2.1 0, ← e, h1])
    have hsh := pat_shift (pat G y r) (pat G y (f 0 r)) (by
      intro j
      apply pat_congr
      rw [← P.2.2.2.2.2.2 j]
      refine (P.2.2.2.2.2.1 0).2.2.2.2.1 r (y j) hr ?_ (by rw [e0, e1]; ring)
      intro e
      have := P.2.2.1.2.1 j
      rw [e, (P.1 _).resolve_left (by rw [P.2.1.2.1]; exact sg_ne 0)] at this
      exact sg_ne j this.symm)
    rcases h3 with e | e
    · exact ⟨⟨e0, e1, Or.inr (hsh.1 e)⟩, fun c => pr_ne.1 (by rw [← e, ← hsh.1 e, c])⟩
    · exact ⟨⟨e0, e1, Or.inl (hsh.2 e)⟩, fun c => pr_ne.1 (by rw [← e, ← hsh.2 e, c])⟩
  refine three_absurd (T := T) (g := f 0) (hinj _ _ n12) (hinj _ _ n13) (hinj _ _ n23) ?_ (hT _ n1)
    (hT _ n2) (hT _ n3) (fun r hr => (h0 r hr).1) (fun r hr => (h0 r hr).2)
    (fun r hr => (P.2.2.2.2.2.1 0).2.1 r hr.2.1)
  rintro r ⟨h1, h2, h3⟩
  have hs := hub_sum P hρ h1 h2
  have hne : a (f i r) ≠ 0 := by
    intro e
    rw [e, mul_zero] at hs
    obtain ⟨-, -, -, -, w1, w2, w3, w4⟩ := wt_vals
    rcases h with rfl | rfl <;> rcases h3 with e' | e' <;> rw [e'] at hs
    exacts [w1 hs, w2 hs, w3 hs, w4 hs]
  obtain ⟨k, hk, e, -⟩ := hub_of_img P h1 h2 hne
  rcases hall k hk with rfl | rfl | rfl <;> simp [e]

/-- types of the image vertices of hole `0`, and completeness -/
lemma zero_types (P : Pack G a b x y f) :
    pat G y (f 0 (x 1)) = pr 0 3 ∧ pat G y (f 0 (x 2)) = pr 1 2 ∧ pat G y (f 0 (x 3)) = pr 1 2 ∧
    (∀ r, a r = 0 → b r = 0 → pat G y r = pr 0 3 → r = f 0 (x 1)) ∧
    (∀ r, a r = 0 → b r = 0 → pat G y r = pr 1 2 → r = f 0 (x 2) ∨ r = f 0 (x 3)) := by
  have h0 := P.2.2.2.2.2.2
  have hb := P.2.2.2.2.1
  have m1 := img_hub P (i := 0) (k := 1) (by decide)
  have m2 := img_hub P (i := 0) (k := 2) (by decide)
  have m3 := img_hub P (i := 0) (k := 3) (by decide)
  refine ⟨(pat_rot _ (hb _ m1.1 m1.2)).1 (by rw [img_sum P h0 (by decide)]; decide),
    (pat_rot _ (hb _ m2.1 m2.2)).2.1 (by rw [img_sum P h0 (by decide)]; decide),
    (pat_rot _ (hb _ m3.1 m3.2)).2.1 (by rw [img_sum P h0 (by decide)]; decide), ?_, ?_⟩
  · intro r h1 h2 h3
    have hs := hub_sum P h0 h1 h2
    rw [h3, wt_vals.1] at hs
    obtain ⟨k, hk, e, e'⟩ := hub_of_img P (i := 0) h1 h2 (by omega)
    have : sg k = 1 := by omega
    have : k = 1 := by clear e e'; revert k; decide
    rw [← e, this]
  · intro r h1 h2 h3
    have hs := hub_sum P h0 h1 h2
    rw [h3, wt_vals.2.1] at hs
    obtain ⟨k, hk, e, e'⟩ := hub_of_img P (i := 0) h1 h2 (by omega)
    have : sg k = -1 := by omega
    have : k = 2 ∨ k = 3 := by clear e e'; revert k; decide
    rcases this with rfl | rfl <;> simp [e]

/-- hole `1` rotates like hole `0`, holes `2`, `3` inversely (`SameRotation`) -/
lemma rotations (P : Pack G a b x y f) : (∀ j, f 1 (y j) = y (rot j)) ∧
    (∀ j, f 2 (y j) = y (rot' j)) ∧ ∀ j, f 3 (y j) = y (rot' j) := by
  obtain ⟨-, -, -, z4, -⟩ := zero_types P
  have hb := P.2.2.2.2.1
  -- two images of one hole cannot both have the type of `f 0 (x 1)`
  have two : ∀ i k l, k ≠ i → l ≠ i → k ≠ l → pat G y (f i (x k)) = pr 0 3 →
      pat G y (f i (x l)) = pr 0 3 → False := by
    intro i k l hk hl hkl e1 e2
    have m1 := img_hub P hk
    have m2 := img_hub P hl
    exact hkl (P.2.1.1 ((f i).injective ((z4 _ m1.1 m1.2 e1).trans (z4 _ m2.1 m2.2 e2).symm)))
  have bal : ∀ i k, k ≠ i → wt (pat G y (f i (x k))) sg = 0 := fun i k hk =>
    hb _ (img_hub P hk).1 (img_hub P hk).2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ρ, hρ, h | h | h⟩ := exists_rho P 1
    · rw [h] at hρ; exact hρ
    · exfalso
      rw [h] at hρ
      exact two 1 2 3 (by decide) (by decide) (by decide)
        ((pat_rot _ (bal 1 2 (by decide))).2.2.2 (by rw [img_sum P hρ (by decide)]; decide))
        ((pat_rot _ (bal 1 3 (by decide))).2.2.2 (by rw [img_sum P hρ (by decide)]; decide))
    · exact (no_ros P 1 hρ h).elim
  · obtain ⟨ρ, hρ, h | h | h⟩ := exists_rho P 2
    · exfalso
      rw [h] at hρ
      exact two 2 0 1 (by decide) (by decide) (by decide)
        ((pat_rot _ (bal 2 0 (by decide))).1 (by rw [img_sum P hρ (by decide)]; decide))
        ((pat_rot _ (bal 2 1 (by decide))).1 (by rw [img_sum P hρ (by decide)]; decide))
    · rw [h] at hρ; exact hρ
    · exact (no_ros P 2 hρ h).elim
  · obtain ⟨ρ, hρ, h | h | h⟩ := exists_rho P 3
    · exfalso
      rw [h] at hρ
      exact two 3 0 1 (by decide) (by decide) (by decide)
        ((pat_rot _ (bal 3 0 (by decide))).1 (by rw [img_sum P hρ (by decide)]; decide))
        ((pat_rot _ (bal 3 1 (by decide))).1 (by rw [img_sum P hρ (by decide)]; decide))
    · rw [h] at hρ; exact hρ
    · exact (no_ros P 3 hρ h).elim

/-- the common image set, listed -/
noncomputable def img (x : Fin 4 → V) (f : Fin 4 → Equiv.Perm V) : Fin 3 → V :=
  ![f 0 (x 1), f 0 (x 2), f 0 (x 3)]

/-- COMMON IMAGE. -/
lemma common_image (P : Pack G a b x y f) :
    ∃ e1 e2 e3 : Bool, ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k) := by
  obtain ⟨-, -, -, z4, z5⟩ := zero_types P
  obtain ⟨r1, r2, r3⟩ := rotations P
  have bal : ∀ i k, k ≠ i → wt (pat G y (f i (x k))) sg = 0 := fun i k hk =>
    P.2.2.2.2.1 _ (img_hub P hk).1 (img_hub P hk).2
  have g4 : ∀ i k, k ≠ i → pat G y (f i (x k)) = pr 0 3 → f i (x k) = f 0 (x 1) := fun i k hk e =>
    z4 _ (img_hub P hk).1 (img_hub P hk).2 e
  have g5 : ∀ i k, k ≠ i → pat G y (f i (x k)) = pr 1 2 →
      f i (x k) = f 0 (x 2) ∨ f i (x k) = f 0 (x 3) := fun i k hk e =>
    z5 _ (img_hub P hk).1 (img_hub P hk).2 e
  have pair : ∀ i k l, k ≠ l → (f i (x k) = f 0 (x 2) ∨ f i (x k) = f 0 (x 3)) →
      (f i (x l) = f 0 (x 2) ∨ f i (x l) = f 0 (x 3)) → ∃ e : Bool,
      f i (x k) = img x f (bif e then 2 else 1) ∧ f i (x l) = img x f (bif e then 1 else 2) := by
    intro i k l hkl h1 h2
    have hn : f i (x k) ≠ f i (x l) := fun e => hkl (P.2.1.1 ((f i).injective e))
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · exact absurd (e1.trans e2.symm) hn
    · exact ⟨false, e1, e2⟩
    · exact ⟨true, e1, e2⟩
    · exact absurd (e1.trans e2.symm) hn
  have a10 := g4 1 0 (by decide) ((pat_rot _ (bal 1 0 (by decide))).1
    (by rw [img_sum P r1 (by decide)]; decide))
  have a23 := g4 2 3 (by decide) ((pat_rot _ (bal 2 3 (by decide))).2.2.2
    (by rw [img_sum P r2 (by decide)]; decide))
  have a32 := g4 3 2 (by decide) ((pat_rot _ (bal 3 2 (by decide))).2.2.2
    (by rw [img_sum P r3 (by decide)]; decide))
  obtain ⟨e1, p12, p13⟩ := pair 1 2 3 (by decide)
    (g5 1 2 (by decide) ((pat_rot _ (bal 1 2 (by decide))).2.1
      (by rw [img_sum P r1 (by decide)]; decide)))
    (g5 1 3 (by decide) ((pat_rot _ (bal 1 3 (by decide))).2.1
      (by rw [img_sum P r1 (by decide)]; decide)))
  obtain ⟨e2, p20, p21⟩ := pair 2 0 1 (by decide)
    (g5 2 0 (by decide) ((pat_rot _ (bal 2 0 (by decide))).2.2.1
      (by rw [img_sum P r2 (by decide)]; decide)))
    (g5 2 1 (by decide) ((pat_rot _ (bal 2 1 (by decide))).2.2.1
      (by rw [img_sum P r2 (by decide)]; decide)))
  obtain ⟨e3, p30, p31⟩ := pair 3 0 1 (by decide)
    (g5 3 0 (by decide) ((pat_rot _ (bal 3 0 (by decide))).2.2.1
      (by rw [img_sum P r3 (by decide)]; decide)))
    (g5 3 1 (by decide) ((pat_rot _ (bal 3 1 (by decide))).2.2.1
      (by rw [img_sum P r3 (by decide)]; decide)))
  refine ⟨e1, e2, e3, fun i k hk => ?_⟩
  fin_cases i <;> fin_cases k <;> first
    | exact absurd rfl hk
    | rfl
    | exact a10
    | exact p12
    | exact p13
    | exact p20
    | exact p21
    | exact a23
    | exact p30
    | exact p31
    | exact a32

end R90T

namespace R90T

variable {V : Type*} {G : SimpleGraph V} {a b : V → ℤ} {x y : Fin 4 → V} {f : Fin 4 → Equiv.Perm V}

lemma tau_sym : ∀ e1 e2 e3 i, ∀ m, ∃ k, k ≠ i ∧ tau e1 e2 e3 i k = m := by decide
lemma tau_inj : ∀ e1 e2 e3 i, ∀ k l, k ≠ i → l ≠ i →
    (tau e1 e2 e3 i k = tau e1 e2 e3 i l ↔ k = l) := by decide

/-- the six balanced types -/
def ty : Fin 6 → Fin 4 → Bool :=
  ![fun _ => false, fun _ => true, pr 0 2, pr 1 3, pr 0 3, pr 1 2]
lemma bal_ty : ∀ β : Fin 4 → Bool, wt β sg = 0 → ∃ c, β = ty c := by decide

lemma bal_pr : ∀ β : Fin 4 → Bool, wt β sg = 0 → ∀ i k, k ≠ i →
    (∀ j, j ≠ i → β j = decide (j = k)) → β = pr i k := by decide

lemma img_inj (P : Pack G a b x y f) : Function.Injective (img x f) := by
  have h : ∀ k l, k ≠ l → f 0 (x k) ≠ f 0 (x l) := fun k l hkl e =>
    hkl (P.2.1.1 ((f 0).injective e))
  intro m m' e
  by_contra hm
  fin_cases m <;> fin_cases m' <;> first
    | exact hm rfl
    | exact h _ _ (by decide) e

lemma img_hub' (P : Pack G a b x y f) (m : Fin 3) : a (img x f m) = 0 ∧ b (img x f m) = 0 := by
  fin_cases m
  exacts [img_hub P (i := 0) (k := 1) (by decide), img_hub P (i := 0) (k := 2) (by decide),
    img_hub P (i := 0) (k := 3) (by decide)]

/-- the hub without the common image -/
def Rest (a b : V → ℤ) (F : Fin 3 → V) (w : V) : Prop := a w = 0 ∧ b w = 0 ∧ ∀ m, w ≠ F m

/-- adjacency transfer between hub vertices or a hub vertex and `A` or `B` -/
lemma tr (P : Pack G a b x y f) (i : Fin 4) {v w : V} (hv : a v = 0) (hw : w ≠ x i)
    (h1 : a (f i v) = 0) (h2 : b (f i v) = 0) : G.Adj (f i v) (f i w) ↔ G.Adj v w := by
  refine (P.2.2.2.2.2.1 i).2.2.2.2.1 v w ?_ hw (by rw [h1, h2]; ring)
  rintro rfl
  exact sg_ne i (by rw [← P.2.1.2.1 i, hv])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- the finite check of step 4 with the count of step 5 -/
lemma finite_check : ∀ c0 c1 c2 : Fin 6, ∀ e1 e2 e3 : Bool,
    (∀ i j k, j ≠ i → k ≠ i → ty (![c0, c1, c2] (tau e1 e2 e3 i k)) j =
      ty (![c0, c1, c2] (tau e1 e2 e3 i j)) k) →
    (Finset.univ.filter fun m => ![c0, c1, c2] m = 5).card =
      (Finset.univ.filter fun m => ![c0, c1, c2] m = 4).card + 1 →
    c0 = 5 ∧ (c1 = 4 → c2 = 5 ∧ e1 = false) ∧ (c2 = 4 → c1 = 5 ∧ e1 = true) := by
  decide

lemma ty_iff : ∀ c, (ty c = pr 1 2 ↔ c = 5) ∧ (ty c = pr 0 3 ↔ c = 4) := by decide

variable {e1 e2 e3 : Bool}

lemma f_img (P : Pack G a b x y f)
    (hF : ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k))
    {i k : Fin 4} (hk : k ≠ i) : f i (img x f (tau e1 e2 e3 i k)) = x k := by
  rw [← hF i k hk, img_inv P]

lemma rest_map (P : Pack G a b x y f)
    (hF : ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k))
    (i : Fin 4) {w : V} (hw : Rest a b (img x f) w) : Rest a b (img x f) (f i w) := by
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨?_, hole_b0 (P.2.2.2.2.2.1 i) h2, fun m e => ?_⟩
  · by_contra h
    obtain ⟨k, hk, e, -⟩ := hub_of_img P h1 h2 h
    exact h3 _ (by rw [← e, hF i k hk])
  · obtain ⟨k, hk, rfl⟩ := tau_sym e1 e2 e3 i m
    rw [← hF i k hk] at e
    have := (f i).injective e
    rw [this, P.2.1.2.1] at h1
    exact sg_ne k h1

/-- on the rest of the hub, hole `i` exchanges `A`-adjacency and image-adjacency -/
lemma rest_adj1 (P : Pack G a b x y f)
    (hF : ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k))
    (i k : Fin 4) (hk : k ≠ i) {w : V} (hw : Rest a b (img x f) w) :
    (G.Adj (f i w) (img x f (tau e1 e2 e3 i k)) ↔ G.Adj w (x k)) ∧
    (G.Adj (f i w) (x k) ↔ G.Adj w (img x f (tau e1 e2 e3 i k))) := by
  have hr := rest_map P hF i hw
  constructor
  · rw [← hF i k hk]
    exact tr P i hw.1 (fun e => hk (P.2.1.1 e)) hr.1 hr.2.1
  · have := tr P i (w := img x f (tau e1 e2 e3 i k)) hw.1 (fun e => sg_ne i (by
      rw [← P.2.1.2.1 i, ← e, (img_hub' P _).1])) hr.1 hr.2.1
    rwa [f_img P hF hk] at this

/-- symmetry of the `A`-neighbourhoods of the image -/
lemma img_sym (P : Pack G a b x y f)
    (hF : ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k))
    (i j k : Fin 4) (hj : j ≠ i) (hk : k ≠ i) :
    pat G x (img x f (tau e1 e2 e3 i k)) j = pat G x (img x f (tau e1 e2 e3 i j)) k := by
  apply pat_congr
  have h := tr P i (v := img x f (tau e1 e2 e3 i k)) (w := x j)
  have h' := (P.2.2.2.2.2.1 i).2.2.2.2.1 (x k) (img x f (tau e1 e2 e3 i j))
    (fun e => hk (P.2.1.1 e)) (fun e => sg_ne i (by rw [← P.2.1.2.1 i, ← e, (img_hub' P _).1]))
    (by rw [(img_hub P hk).1, (img_hub P hk).2]; ring)
  rw [f_img P hF hj, hF i k hk] at h'
  rw [h', G.adj_comm]

open Classical in
/-- COUNT on the rest of the hub. -/
lemma count_eq [Fintype V] (P : Pack G a b x y f)
    (hF : ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k))
    (i k : Fin 4) (hk : k ≠ i) :
    (Finset.univ.filter fun w => Rest a b (img x f) w ∧ pat G x w = pr i k).card =
    (Finset.univ.filter fun w => Rest a b (img x f) w ∧
      ∀ m, G.Adj w (img x f m) ↔ m = tau e1 e2 e3 i k).card := by
  have inv : ∀ w, Rest a b (img x f) w → f i (f i w) = w := fun w hw =>
    (P.2.2.2.2.2.1 i).2.1 w hw.2.1
  refine Finset.card_bij' (fun w _ => f i w) (fun w _ => f i w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨rest_map P hF i hw.1, fun m => ?_⟩
    obtain ⟨l, hl, rfl⟩ := tau_sym e1 e2 e3 i m
    rw [(rest_adj1 P hF i l hl hw.1).1, tau_inj _ _ _ _ _ _ hl hk, ← pat_iff, hw.2]
    simp [pr, hl]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hr := rest_map P hF i hw.1
    refine ⟨hr, bal_pr _ (P.2.2.2.1 _ hr.1 hr.2.1) i k hk fun j hj => ?_⟩
    rw [Bool.eq_iff_iff, pat_iff, (rest_adj1 P hF i j hj hw.1).2, hw.2, tau_inj _ _ _ _ _ _ hj hk]
    simp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact inv w hw.1
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact inv w hw.1

open Classical in
/-- the two types `{0,3}` and `{1,2}` are equally frequent on the rest of the hub -/
lemma count_opp [Fintype V] (P : Pack G a b x y f)
    (hF : ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k))
    :
    (Finset.univ.filter fun w => Rest a b (img x f) w ∧ pat G x w = pr 0 3).card =
    (Finset.univ.filter fun w => Rest a b (img x f) w ∧ pat G x w = pr 1 2).card := by
  have s : ∀ i k, pr i k = pr k i := by decide
  have h02 := count_eq P hF 0 2 (by decide)
  have h03 := count_eq P hF 0 3 (by decide)
  have h12 := count_eq P hF 1 2 (by decide)
  have h13 := count_eq P hF 1 3 (by decide)
  have h20 := count_eq P hF 2 0 (by decide)
  have h21 := count_eq P hF 2 1 (by decide)
  have h30 := count_eq P hF 3 0 (by decide)
  have h31 := count_eq P hF 3 1 (by decide)
  rw [s 2 0] at h20
  rw [s 2 1] at h21
  rw [s 3 0] at h30
  rw [s 3 1] at h31
  have t0 : tau e1 e2 e3 0 2 = 1 ∧ tau e1 e2 e3 0 3 = 2 := ⟨rfl, rfl⟩
  rw [t0.1] at h02
  rw [t0.2] at h03
  have t1 : tau e1 e2 e3 1 2 = (bif e1 then 2 else 1) ∧ tau e1 e2 e3 1 3 = (bif e1 then 1 else 2) :=
    ⟨rfl, rfl⟩
  have t2 : tau e1 e2 e3 2 0 = (bif e2 then 2 else 1) ∧ tau e1 e2 e3 2 1 = (bif e2 then 1 else 2) :=
    ⟨rfl, rfl⟩
  have t3 : tau e1 e2 e3 3 0 = (bif e3 then 2 else 1) ∧ tau e1 e2 e3 3 1 = (bif e3 then 1 else 2) :=
    ⟨rfl, rfl⟩
  rw [t1.1] at h12
  rw [t1.2] at h13
  rw [t2.1] at h20
  rw [t2.2] at h21
  rw [t3.1] at h30
  rw [t3.2] at h31
  clear t0 t1 t2 t3 s hF
  cases e1 <;> cases e2 <;> cases e3 <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> omega

open Classical in
/-- the same count on the image itself, once the hub counts of the two types are known -/
lemma count_img [Fintype V] (P : Pack G a b x y f)
    (hF : ∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k))
    {t u u' : V} (hu : u ≠ u') (at' : a t = 0 ∧ b t = 0)
    (au : a u = 0 ∧ b u = 0) (au' : a u' = 0 ∧ b u' = 0)
    (pt : pat G x t = pr 0 3) (pu : pat G x u = pr 1 2) (pu' : pat G x u' = pr 1 2)
    (ht : ∀ r, a r = 0 → b r = 0 → pat G x r = pr 0 3 → r = t)
    (huu : ∀ r, a r = 0 → b r = 0 → pat G x r = pr 1 2 → r = u ∨ r = u') :
    (Finset.univ.filter fun m => pat G x (img x f m) = pr 1 2).card =
    (Finset.univ.filter fun m => pat G x (img x f m) = pr 0 3).card + 1 := by
  have split : ∀ q : Fin 4 → Bool,
      (Finset.univ.filter fun w => (a w = 0 ∧ b w = 0) ∧ pat G x w = q).card =
      (Finset.univ.filter fun w => Rest a b (img x f) w ∧ pat G x w = q).card +
      (Finset.univ.filter fun m => pat G x (img x f m) = q).card := by
    intro q
    rw [← Finset.card_image_of_injective (Finset.univ.filter fun m => pat G x (img x f m) = q)
      (img_inj P), ← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨h, h'⟩
        by_cases hm : ∃ m, img x f m = w
        · obtain ⟨m, rfl⟩ := hm; exact Or.inr ⟨m, h', rfl⟩
        · push Not at hm; exact Or.inl ⟨⟨h.1, h.2, fun m => (hm m).symm⟩, h'⟩
      · rintro (⟨h, h'⟩ | ⟨m, h', rfl⟩)
        · exact ⟨⟨h.1, h.2.1⟩, h'⟩
        · exact ⟨img_hub' P m, h'⟩
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at h1 h2
      obtain ⟨m, -, rfl⟩ := h2
      exact h1.1.2.2 m rfl
  have c1 : (Finset.univ.filter fun w => (a w = 0 ∧ b w = 0) ∧ pat G x w = pr 0 3).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨t, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ht w h.1.1 h.1.2 h.2, ?_⟩
    rintro rfl
    exact ⟨at', pt⟩
  have c2 : (Finset.univ.filter fun w => (a w = 0 ∧ b w = 0) ∧ pat G x w = pr 1 2).card = 2 := by
    rw [Finset.card_eq_two]
    refine ⟨u, u', hu, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_insert]
    refine ⟨fun h => huu w h.1.1 h.1.2 h.2, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨au, pu⟩, ⟨au', pu'⟩]
  have := count_opp P hF
  rw [split] at c1 c2
  omega

end R90T

namespace R90T

variable {V : Type*} {G : SimpleGraph V} {a b : V → ℤ} {x y : Fin 4 → V}
  {f h : Fin 4 → Equiv.Perm V}

/-- one side: the finite check applied to the image types, given the dual side -/
lemma side_check [Fintype V] (P : Pack G a b x y f) (Q : Pack G b a y x h) :
    ∃ e1 e2 e3 : Bool, (∀ i k, k ≠ i → f i (x k) = img x f (tau e1 e2 e3 i k)) ∧
      pat G x (f 0 (x 1)) = pr 1 2 ∧
      (pat G x (f 0 (x 2)) = pr 0 3 → pat G x (f 0 (x 3)) = pr 1 2 ∧ e1 = false) ∧
      (pat G x (f 0 (x 3)) = pr 0 3 → pat G x (f 0 (x 2)) = pr 1 2 ∧ e1 = true) := by
  classical
  obtain ⟨e1, e2, e3, hF⟩ := common_image P
  refine ⟨e1, e2, e3, hF, ?_⟩
  obtain ⟨q1, q2, q3, q4, q5⟩ := zero_types Q
  have m1 := img_hub Q (i := 0) (k := 1) (by decide)
  have m2 := img_hub Q (i := 0) (k := 2) (by decide)
  have m3 := img_hub Q (i := 0) (k := 3) (by decide)
  have hcount := count_img P hF (t := h 0 (y 1)) (u := h 0 (y 2)) (u' := h 0 (y 3))
    (fun e => by have := Q.2.1.1 ((h 0).injective e); revert this; decide)
    m1.symm m2.symm m3.symm q1 q2 q3 (fun r h1 h2 => q4 r h2 h1) (fun r h1 h2 => q5 r h2 h1)
  have bal : ∀ m, ∃ c, pat G x (img x f m) = ty c := fun m =>
    bal_ty _ (P.2.2.2.1 _ (img_hub' P m).1 (img_hub' P m).2)
  obtain ⟨c0, hc0⟩ := bal 0
  obtain ⟨c1, hc1⟩ := bal 1
  obtain ⟨c2, hc2⟩ := bal 2
  have hc : ∀ m, pat G x (img x f m) = ty (![c0, c1, c2] m) := by
    intro m; fin_cases m
    exacts [hc0, hc1, hc2]
  have := finite_check c0 c1 c2 e1 e2 e3
    (fun i j k hj hk => by rw [← hc, ← hc]; exact img_sym P hF i j k hj hk)
    (by simpa only [hc, ty_iff] using hcount)
  have e0 : pat G x (f 0 (x 1)) = ty c0 := hc0
  have e1' : pat G x (f 0 (x 2)) = ty c1 := hc1
  have e2' : pat G x (f 0 (x 3)) = ty c2 := hc2
  rw [e0, e1', e2']
  simpa only [ty_iff] using this

/-- hub vertices off the three image vertices -/
def Off (a b : V → ℤ) (p q z w : V) : Prop := a w = 0 ∧ b w = 0 ∧ w ≠ p ∧ w ≠ q ∧ w ≠ z

/-- THE CORE (step 6), one side. -/
lemma side_core [Fintype V] (P : Pack G a b x y f) (Q : Pack G b a y x h) :
    ∃ p q z : V, f 0 (x 1) = p ∧ f 0 (x 2) = z ∧ f 0 (x 3) = q ∧
      f 1 (x 0) = p ∧ f 1 (x 2) = q ∧ f 1 (x 3) = z ∧
      pat G x p = pr 1 2 ∧ pat G x q = pr 0 3 ∧ pat G x z = pr 1 2 ∧
      pat G y p = pr 0 3 ∧ pat G y q = pr 1 2 ∧ pat G y z = pr 1 2 := by
  obtain ⟨e1, e2, e3, hF, c0, c1, c2⟩ := side_check P Q
  obtain ⟨-, -, -, -, d0, -⟩ := side_check Q P
  obtain ⟨p1, p2, p3, p4, p5⟩ := zero_types P
  obtain ⟨q1, -⟩ := zero_types Q
  have m1 := img_hub Q (i := 0) (k := 1) (by decide)
  have h10 : f 1 (x 0) = f 0 (x 1) := hF 1 0 (by decide)
  have h12 : f 1 (x 2) = img x f (bif e1 then 2 else 1) := hF 1 2 (by decide)
  have h13 : f 1 (x 3) = img x f (bif e1 then 1 else 2) := hF 1 3 (by decide)
  rcases p5 _ m1.2 m1.1 d0 with e | e <;> rw [e] at q1
  · obtain ⟨c, rfl⟩ := c1 q1
    -- here `f 0 (x 2)` would be the vertex `q`; the check at hole `0` excludes it
    exfalso
    have s := img_sym P hF 0 1 2 (by decide) (by decide)
    change pat G x (f 0 (x 2)) 1 = pat G x (f 0 (x 1)) 2 at s
    rw [q1, c0] at s
    revert s; decide
  · obtain ⟨c, rfl⟩ := c2 q1
    exact ⟨_, _, _, rfl, rfl, rfl, h10, h12, h13, c0, q1, c, p1, p3, p2⟩

/-- the action of one hole on the rest of the hub -/
lemma step (P : Pack G a b x y f) (i : Fin 4) {p q z : V} {k1 k2 k3 : Fin 4}
    (e1 : f i (x k1) = p) (e2 : f i (x k2) = z) (e3 : f i (x k3) = q)
    (n1 : k1 ≠ i) (n2 : k2 ≠ i) (n3 : k3 ≠ i) (hk : ∀ k, k ≠ i → k = k1 ∨ k = k2 ∨ k = k3)
    {w : V} (hw : Off a b p q z w) :
    Off a b p q z (f i w) ∧
    (G.Adj (f i w) p ↔ G.Adj w (x k1)) ∧ (G.Adj (f i w) z ↔ G.Adj w (x k2)) ∧
    (G.Adj (f i w) q ↔ G.Adj w (x k3)) ∧ (G.Adj (f i w) (x k1) ↔ G.Adj w p) ∧
    (G.Adj (f i w) (x k2) ↔ G.Adj w z) ∧ (G.Adj (f i w) (x k3) ↔ G.Adj w q) ∧
    (∀ j, G.Adj (f i w) (f i (y j)) ↔ G.Adj w (y j)) ∧
    ∀ v, Off a b p q z v → (G.Adj (f i w) (f i v) ↔ G.Adj w v) := by
  have ax : ∀ k, a (x k) ≠ 0 := fun k => by rw [P.2.1.2.1]; exact sg_ne k
  have off : ∀ {w : V}, Off a b p q z w → Off a b p q z (f i w) := by
    rintro w ⟨h1, h2, h3, h4, h5⟩
    have nk : ∀ k, f i w ≠ f i (x k) := fun k e => ax k (by rw [← (f i).injective e, h1])
    refine ⟨?_, hole_b0 (P.2.2.2.2.2.1 i) h2, e1 ▸ nk k1, e3 ▸ nk k3, e2 ▸ nk k2⟩
    by_contra hh
    obtain ⟨k, hki, e, -⟩ := hub_of_img P h1 h2 hh
    rcases hk k hki with rfl | rfl | rfl
    exacts [h3 (by rw [← e, e1]), h5 (by rw [← e, e2]), h4 (by rw [← e, e3])]
  have hr := off hw
  have key : ∀ v, v ≠ x i → (G.Adj (f i w) (f i v) ↔ G.Adj w v) := fun v hv =>
    tr P i hw.1 hv hr.1 hr.2.1
  have kx : ∀ k u, k ≠ i → f i (x k) = u → (G.Adj (f i w) u ↔ G.Adj w (x k)) ∧
      (G.Adj (f i w) (x k) ↔ G.Adj w u) := by
    rintro k u hki rfl
    refine ⟨key _ fun e => hki (P.2.1.1 e), ?_⟩
    have := key (f i (x k)) (fun e => ax i (by rw [← e, (img_hub P hki).1]))
    rwa [img_inv P] at this
  refine ⟨hr, (kx _ _ n1 e1).1, (kx _ _ n2 e2).1, (kx _ _ n3 e3).1, (kx _ _ n1 e1).2,
    (kx _ _ n2 e2).2, (kx _ _ n3 e3).2, fun j => key _ ?_, fun v hv => key v ?_⟩
  · intro e
    have := P.2.2.1.2.1 j
    rw [e, (P.1 _).resolve_left (ax i)] at this
    exact sg_ne j this.symm
  · intro e; exact ax i (by rw [← e, hv.1])

/-- the type of a vertex on the rest of the hub -/
def TP (G : SimpleGraph V) (x y : Fin 4 → V) (p q z w : V) (A1 A2 B1 B2 P Z : Prop) : Prop :=
  ((G.Adj w (x 0) ↔ A1) ∧ (G.Adj w (x 1) ↔ A2) ∧ (G.Adj w (x 2) ↔ A1) ∧ (G.Adj w (x 3) ↔ A2)) ∧
  ((G.Adj w (y 0) ↔ B1) ∧ (G.Adj w (y 1) ↔ B2) ∧ (G.Adj w (y 2) ↔ B1) ∧ (G.Adj w (y 3) ↔ B2)) ∧
  (G.Adj w p ↔ P) ∧ (G.Adj w q ↔ P) ∧ (G.Adj w z ↔ Z)

lemma bal_two : ∀ β : Fin 4 → Bool, wt β sg = 0 → β ≠ pr 0 3 → β ≠ pr 1 2 →
    β 0 = β 2 ∧ β 1 = β 3 := by decide

lemma pat_two {r : V} (h0 : pat G x r 0 = pat G x r 2 ∧ pat G x r 1 = pat G x r 3) :
    (G.Adj r (x 0) ↔ G.Adj r (x 2)) ∧ (G.Adj r (x 1) ↔ G.Adj r (x 3)) := by
  obtain ⟨h1, h2⟩ := h0
  rw [Bool.eq_iff_iff, pat_iff, pat_iff] at h1 h2
  exact ⟨h1, h2⟩

end R90T

namespace R90T

variable {V : Type*} {G : SimpleGraph V} {a b : V → ℤ} {x y : Fin 4 → V}
  {f h : Fin 4 → Equiv.Perm V}

lemma pat_flip {r : V} : ∀ {i k : Fin 4}, (i = 1 ∧ k = 2 ∨ i = 0 ∧ k = 3) → pat G x r = pr i k →
    ∀ j, G.Adj r (x (Fin.rev j)) ↔ G.Adj r (x j) := by
  intro i k hik h j
  rw [← pat_iff, ← pat_iff, h]
  rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide

/-- STEPS 7 AND 8: the automorphism. -/
theorem theta_lab [Fintype V] (P : Pack G a b x y f) (Q : Pack G b a y x h)
    (hA : ∀ i j, G.Adj (x (Fin.rev i)) (x (Fin.rev j)) ↔ G.Adj (x i) (x j))
    (hB : ∀ i j, G.Adj (y (Fin.rev i)) (y (Fin.rev j)) ↔ G.Adj (y i) (y j))
    (hAB : ∀ i j, G.Adj (x i) (y j) ↔ sg i * sg j = -1) (hf1 : ∀ j, f 1 (y j) = y (rot j)) :
    ∃ θ : Equiv.Perm V, θ ≠ 1 ∧ ∀ v w, G.Adj (θ v) (θ w) ↔ G.Adj v w := by
  classical
  obtain ⟨p, q, z, f1, f2, f3, g0, g2, g3, xp, xq, xz, yp, yq, yz⟩ := side_core P Q
  obtain ⟨p', q', z', h1, h2, h3, -, -, -, yp', yq', yz', xp', xq', xz'⟩ := side_core Q P
  obtain ⟨-, -, -, P4, P5⟩ := zero_types P
  obtain ⟨-, -, -, Q4, Q5⟩ := zero_types Q
  rw [f1] at P4
  rw [f2, f3] at P5
  rw [h1] at Q4
  rw [h2, h3] at Q5
  have mp : a p = 0 ∧ b p = 0 := f1 ▸ img_hub P (i := 0) (k := 1) (by decide)
  have mz : a z = 0 ∧ b z = 0 := f2 ▸ img_hub P (i := 0) (k := 2) (by decide)
  have mq : a q = 0 ∧ b q = 0 := f3 ▸ img_hub P (i := 0) (k := 3) (by decide)
  have mq' : b q' = 0 ∧ a q' = 0 := h3 ▸ img_hub Q (i := 0) (k := 3) (by decide)
  have npz : p ≠ z := fun e => pr_ne.2 (by rw [← yp, ← yz, e])
  have npq : p ≠ q := fun e => pr_ne.2 (by rw [← yp, ← yq, e])
  have nqz : q ≠ z := fun e => pr_ne.2 (by rw [← xq, ← xz, e])
  obtain rfl : q = p' := Q4 q mq.2 mq.1 xq
  obtain rfl : q' = p := P4 q' mq'.2 mq'.1 yq'
  obtain rfl : z = z' := (Q5 z mz.2 mz.1 xz).resolve_right (Ne.symm npz)
  clear yp' yq' yz' xp' xq' xz' mq'
  -- the hub off the core
  have two : ∀ w, Off a b q' q z w → (((G.Adj w (x 0) ↔ G.Adj w (x 2)) ∧
      (G.Adj w (x 1) ↔ G.Adj w (x 3))) ∧ ((G.Adj w (y 0) ↔ G.Adj w (y 2)) ∧
      (G.Adj w (y 1) ↔ G.Adj w (y 3)))) := by
    rintro w ⟨w1, w2, w3, w4, w5⟩
    exact ⟨pat_two (bal_two _ (P.2.2.2.1 w w1 w2) (fun e => w4 (Q4 w w2 w1 e))
        (fun e => (Q5 w w2 w1 e).elim w5 w3)),
      pat_two (bal_two _ (P.2.2.2.2.1 w w1 w2) (fun e => w3 (P4 w w1 w2 e))
        (fun e => (P5 w w1 w2 e).elim w5 w4))⟩
  have sw : ∀ {w}, Off a b q' q z w ↔ Off b a q' q z w := by
    intro w; unfold Off; tauto
  have F0 := fun w hw => step P 0 f1 f2 f3 (by decide) (by decide) (by decide) (by decide) (w := w) hw
  have F1 := fun w hw => step P 1 g0 g3 g2 (by decide) (by decide) (by decide) (by decide) (w := w) hw
  have H0 := fun w hw => step Q 0 h3 h2 h1 (by decide) (by decide) (by decide) (by decide) (w := w)
    (sw.mp hw)
  -- the three type rules
  have R0 : ∀ w A1 A2 B1 B2 C Z, Off a b q' q z w → TP G x y q' q z w A1 A2 B1 B2 C Z →
      TP G x y q' q z (f 0 w) Z C B2 B1 A2 A1 := by
    rintro w A1 A2 B1 B2 C Z hw ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, c1, c2, c3⟩
    obtain ⟨o, s1, s2, s3, s4, s5, s6, s7, -⟩ := F0 w hw
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := two _ o
    have j0 := s7 0
    have j1 := s7 1
    have j2 := s7 2
    have j3 := s7 3
    rw [P.2.2.2.2.2.2] at j0 j1 j2 j3
    exact ⟨⟨t1.trans (s5.trans c3), s4.trans c1, s5.trans c3, s6.trans c2⟩,
      ⟨j3.trans b3, j0.trans b0, j1.trans b1, j2.trans b2⟩, s1.trans a1, s3.trans a3, s2.trans a2⟩
  have R1 : ∀ w A1 A2 B1 B2 C Z, Off a b q' q z w → TP G x y q' q z w A1 A2 B1 B2 C Z →
      TP G x y q' q z (f 1 w) C Z B2 B1 A1 A2 := by
    rintro w A1 A2 B1 B2 C Z hw ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, c1, c2, c3⟩
    obtain ⟨o, s1, s2, s3, s4, s5, s6, s7, -⟩ := F1 w hw
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := two _ o
    have j0 := s7 0
    have j1 := s7 1
    have j2 := s7 2
    have j3 := s7 3
    rw [hf1] at j0 j1 j2 j3
    exact ⟨⟨s4.trans c1, t2.trans (s5.trans c3), s6.trans c2, s5.trans c3⟩,
      ⟨j3.trans b3, j0.trans b0, j1.trans b1, j2.trans b2⟩, s1.trans a0, s3.trans a2, s2.trans a3⟩
  have R2 : ∀ w A1 A2 B1 B2 C Z, Off a b q' q z w → TP G x y q' q z w A1 A2 B1 B2 C Z →
      TP G x y q' q z (h 0 w) A2 A1 Z C B2 B1 := by
    rintro w A1 A2 B1 B2 C Z hw ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, c1, c2, c3⟩
    obtain ⟨o, s1, s2, s3, s4, s5, s6, s7, -⟩ := H0 w hw
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := two _ (sw.mpr o)
    have j0 := s7 0
    have j1 := s7 1
    have j2 := s7 2
    have j3 := s7 3
    rw [Q.2.2.2.2.2.2] at j0 j1 j2 j3
    exact ⟨⟨j3.trans a3, j0.trans a0, j1.trans a1, j2.trans a2⟩,
      ⟨t3.trans (s5.trans c3), s6.trans c2, s5.trans c3, s4.trans c1⟩,
      s1.trans b3, s3.trans b1, s2.trans b2⟩
  -- the word on the rest of the hub
  let W : Equiv.Perm V := h 0 * f 1 * f 0 * h 0
  have W1 : ∀ w, Off a b q' q z w → Off a b q' q z (W w) := fun w hw =>
    sw.mpr (H0 _ (F1 _ (F0 _ (sw.mpr (H0 w hw).1)).1).1).1
  have W2 : ∀ v w, Off a b q' q z v → Off a b q' q z w → (G.Adj (W v) (W w) ↔ G.Adj v w) := by
    intro v w hv hw
    have v1 := sw.mpr (H0 v hv).1
    have w1 := sw.mpr (H0 w hw).1
    have v2 := (F0 _ v1).1
    have w2 := (F0 _ w1).1
    have v3 := (F1 _ v2).1
    have w3 := (F1 _ w2).1
    have k1 := (H0 v hv).2.2.2.2.2.2.2.2 w (sw.mp hw)
    have k2 := (F0 _ v1).2.2.2.2.2.2.2.2 _ w1
    have k3 := (F1 _ v2).2.2.2.2.2.2.2.2 _ w2
    have k4 := (H0 _ v3).2.2.2.2.2.2.2.2 _ (sw.mp w3)
    exact k4.trans (k3.trans (k2.trans k1))
  have W3 : ∀ w, Off a b q' q z w → TP G x y q' q z (W w) (G.Adj w (x 1)) (G.Adj w (x 0))
      (G.Adj w (y 1)) (G.Adj w (y 0)) (G.Adj w q') (G.Adj w z) := by
    intro w hw
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := two w hw
    have hpq : G.Adj w q ↔ G.Adj w q' := by
      -- read off from the type of `f 0 w`
      obtain ⟨o, -, -, -, s4, -, s6, -⟩ := F0 w hw
      exact s6.symm.trans ((two _ o).1.2.symm.trans s4)
    have v1 := sw.mpr (H0 w hw).1
    have v2 := (F0 _ v1).1
    have v3 := (F1 _ v2).1
    have T0 : TP G x y q' q z w (G.Adj w (x 0)) (G.Adj w (x 1)) (G.Adj w (y 0)) (G.Adj w (y 1))
        (G.Adj w q') (G.Adj w z) :=
      ⟨⟨Iff.rfl, Iff.rfl, t1.symm, t2.symm⟩, ⟨Iff.rfl, Iff.rfl, t3.symm, t4.symm⟩, Iff.rfl, hpq,
        Iff.rfl⟩
    exact R2 _ _ _ _ _ _ _ v3 (R1 _ _ _ _ _ _ _ v2 (R0 _ _ _ _ _ _ _ v1 (R2 _ _ _ _ _ _ _ hw T0)))
  have W4 : ∀ w, Off a b q' q z (W w) ↔ Off a b q' q z w := by
    intro w
    refine ⟨fun hw => ?_, W1 w⟩
    have := Equiv.Perm.perm_symm_on_of_perm_on_finite (f := W) (p := Off a b q' q z) W1 hw
    rwa [Equiv.symm_apply_apply] at this
  -- the core
  let c : Fin 4 ⊕ Fin 4 ⊕ Fin 3 → V := Sum.elim x (Sum.elim y ![q', q, z])
  have ax : ∀ i, a (x i) ≠ 0 := fun i => by rw [P.2.1.2.1]; exact sg_ne i
  have byy : ∀ i, b (y i) ≠ 0 := fun i => by rw [P.2.2.1.2.1]; exact sg_ne i
  have ay : ∀ i, a (y i) = 0 := fun i => (P.1 _).resolve_right (byy i)
  have hubF : ∀ m : Fin 3, a ((![q', q, z] : Fin 3 → V) m) = 0 ∧ b ((![q', q, z] : Fin 3 → V) m) = 0 := by
    intro m; fin_cases m
    exacts [mp, mq, mz]
  have injF : Function.Injective (![q', q, z] : Fin 3 → V) := by
    intro m m' e
    fin_cases m <;> fin_cases m' <;> first
      | rfl
      | exact absurd e npq
      | exact absurd e npz
      | exact absurd e nqz
      | exact absurd e.symm npq
      | exact absurd e.symm npz
      | exact absurd e.symm nqz
  have hc : Function.Injective c := by
    rintro (i | i | i) (j | j | j) e
    · rw [P.2.1.1 e]
    · exact (ax i ((congrArg a e).trans (ay j))).elim
    · exact (ax i ((congrArg a e).trans (hubF j).1)).elim
    · exact (ax j ((congrArg a e).symm.trans (ay i))).elim
    · rw [P.2.2.1.1 e]
    · exact (byy i ((congrArg b e).trans (hubF j).2)).elim
    · exact (ax j ((congrArg a e).symm.trans (hubF i).1)).elim
    · exact (byy j ((congrArg b e).symm.trans (hubF i).2)).elim
    · rw [injF e]
  have hcOff : ∀ i, ¬ Off a b q' q z (c i) := by
    rintro (i | i | i) ⟨o1, o2, o3, o4, o5⟩
    · exact ax i o1
    · exact byy i o2
    · fin_cases i
      exacts [o3 rfl, o4 rfl, o5 rfl]
  have cover : ∀ v, (∃ i, v = c i) ∨ Off a b q' q z v := by
    intro v
    by_cases h1 : a v = 0
    · by_cases h2 : b v = 0
      · by_cases h3 : v = q'
        · exact Or.inl ⟨.inr (.inr 0), h3⟩
        by_cases h4 : v = q
        · exact Or.inl ⟨.inr (.inr 1), h4⟩
        by_cases h5 : v = z
        · exact Or.inl ⟨.inr (.inr 2), h5⟩
        exact Or.inr ⟨h1, h2, h3, h4, h5⟩
      · obtain ⟨i, hi⟩ := P.2.2.1.2.2 v h2; exact Or.inl ⟨.inr (.inl i), hi.symm⟩
    · obtain ⟨i, hi⟩ := P.2.1.2.2 v h1; exact Or.inl ⟨.inl i, hi.symm⟩
  let κ : Equiv.Perm (Fin 4 ⊕ Fin 4 ⊕ Fin 3) :=
    Equiv.sumCongr Fin.revPerm (Equiv.sumCongr Fin.revPerm (Equiv.refl _))
  let θ : Equiv.Perm V := (W.subtypePerm (p := Off a b q' q z) W4).ofSubtype *
    κ.extendDomain (Equiv.ofInjective c hc)
  have θc : ∀ i, θ (c i) = c (κ i) := by
    intro i
    have e : κ.extendDomain (Equiv.ofInjective c hc) (c i) = c (κ i) :=
      κ.extendDomain_apply_image (Equiv.ofInjective c hc) i
    change (W.subtypePerm (p := Off a b q' q z) W4).ofSubtype (κ.extendDomain _ (c i)) = _
    rw [e]
    exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (hcOff _)
  have θw : ∀ w, Off a b q' q z w → θ w = W w := by
    intro w hw
    have e : κ.extendDomain (Equiv.ofInjective c hc) w = w := by
      apply Equiv.Perm.extendDomain_apply_not_subtype
      rintro ⟨i, rfl⟩
      exact hcOff i hw
    change (W.subtypePerm (p := Off a b q' q z) W4).ofSubtype (κ.extendDomain _ w) = _
    rw [e]
    exact Equiv.Perm.ofSubtype_apply_of_mem (p := Off a b q' q z) _ hw
  have sgr : ∀ i j, (sg (Fin.rev i) * sg (Fin.rev j) = -1 ↔ sg i * sg j = -1) := by decide
  have xF : ∀ m i, G.Adj ((![q', q, z] : Fin 3 → V) m) (x (Fin.rev i)) ↔
      G.Adj ((![q', q, z] : Fin 3 → V) m) (x i) := by
    intro m i; fin_cases m
    exacts [pat_flip (Or.inl ⟨rfl, rfl⟩) xp i, pat_flip (Or.inr ⟨rfl, rfl⟩) xq i,
      pat_flip (Or.inl ⟨rfl, rfl⟩) xz i]
  have yF : ∀ m i, G.Adj ((![q', q, z] : Fin 3 → V) m) (y (Fin.rev i)) ↔
      G.Adj ((![q', q, z] : Fin 3 → V) m) (y i) := by
    intro m i; fin_cases m
    exacts [pat_flip (Or.inr ⟨rfl, rfl⟩) yp i, pat_flip (Or.inl ⟨rfl, rfl⟩) yq i,
      pat_flip (Or.inl ⟨rfl, rfl⟩) yz i]
  have cc : ∀ i j, G.Adj (c (κ i)) (c (κ j)) ↔ G.Adj (c i) (c j) := by
    rintro (i | i | i) (j | j | j)
    · exact hA i j
    · exact (hAB _ _).trans ((sgr i j).trans (hAB i j).symm)
    · exact (G.adj_comm _ _).trans ((xF j i).trans (G.adj_comm _ _))
    · exact (G.adj_comm _ _).trans (((hAB _ _).trans ((sgr j i).trans (hAB j i).symm)).trans
        (G.adj_comm _ _))
    · exact hB i j
    · exact (G.adj_comm _ _).trans ((yF j i).trans (G.adj_comm _ _))
    · exact xF i j
    · exact yF i j
    · exact Iff.rfl
  have wc : ∀ w i, Off a b q' q z w → (G.Adj (W w) (c (κ i)) ↔ G.Adj w (c i)) := by
    intro w i hw
    obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, c1, c2, c3⟩ := W3 w hw
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := two w hw
    have hpq : G.Adj w q ↔ G.Adj w q' := by
      obtain ⟨o, -, -, -, s4, -, s6, -⟩ := F0 w hw
      exact s6.symm.trans ((two _ o).1.2.symm.trans s4)
    rcases i with i | i | i <;> fin_cases i
    exacts [a3, a2, a1.trans t1, a0.trans t2, b3, b2, b1.trans t3, b0.trans t4, c1,
      c2.trans hpq.symm, c3]
  refine ⟨θ, ?_, ?_⟩
  · intro e
    have := θc (.inl 0)
    rw [e] at this
    have := hc (show c (.inl 0) = c (.inl 3) from this)
    revert this; decide
  · intro v w
    rcases cover v with ⟨i, rfl⟩ | hv <;> rcases cover w with ⟨j, rfl⟩ | hw
    · rw [θc, θc]; exact cc i j
    · rw [θc, θw w hw, G.adj_comm, G.adj_comm (c i)]; exact wc w i hw
    · rw [θc, θw v hv]; exact wc v j hv
    · rw [θw v hv, θw w hw]; exact W2 v w hv hw

end R90T

namespace R90T

open SimpleGraph Matrix R89N R90B R90C R90R

/-- a rotation of the support of `a` gives a labelling in which it is `rot` -/
lemma exists_lab {n : ℕ} {a : Fin n → ℤ} (h01 : ∀ v, a v = 0 ∨ a v = 1 ∨ a v = -1)
    (h0 : ∑ v, (a v : ℚ) = 0) (h2 : {v | a v = 1}.ncard = 2) (g : Equiv.Perm (Fin n))
    (hg : ∀ v, a v ≠ 0 → a (g v) ≠ 0 ∧ a (g (g v)) = - a v) :
    ∃ x : Fin 4 → Fin n, Lab a x ∧ ∀ j, g (x j) = x (rot j) := by
  have h2' : {v | a v = -1}.ncard = 2 := by rw [ncard_neg h01 h0]; exact h2
  have full : ∀ (s : ℤ) (u w : Fin n), {v | a v = s}.ncard = 2 → a u = s → a w = s → u ≠ w →
      ∀ v, a v = s → v = u ∨ v = w := by
    intro s u w hs hu hw huw v hv
    have e : ({u, w} : Set (Fin n)) = {v | a v = s} := by
      apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
      · rintro v (rfl | rfl)
        exacts [hu, hw]
      · rw [hs, Set.ncard_pair huw]
    have : v ∈ ({u, w} : Set (Fin n)) := by rw [e]; exact hv
    simpa using this
  have start : ∃ v, a v = 1 ∧ a (g v) = 1 := by
    obtain ⟨u, w, huw, e⟩ := Set.ncard_eq_two.mp h2
    have hu : a u = 1 := by have : u ∈ {v | a v = 1} := by rw [e]; simp
                            exact this
    have hw : a w = 1 := by have : w ∈ {v | a v = 1} := by rw [e]; simp
                            exact this
    by_contra hno
    push Not at hno
    obtain ⟨u1, u2⟩ := hg u (by rw [hu]; decide)
    obtain ⟨w1, w2⟩ := hg w (by rw [hw]; decide)
    have hgu : a (g u) = -1 := ((h01 _).resolve_left u1).resolve_left (hno u hu)
    have hgw : a (g w) = -1 := ((h01 _).resolve_left w1).resolve_left (hno w hw)
    rcases full (-1) (g u) (g w) h2' hgu hgw (fun e => huw (g.injective e)) (g (g u))
      (by rw [u2, hu]) with e' | e'
    · rw [g.injective e', hu] at hgu; norm_num at hgu
    · rw [g.injective e', hw] at hgu; norm_num at hgu
  obtain ⟨v, v0, v1⟩ := start
  have v2 : a (g (g v)) = -1 := by rw [(hg v (by rw [v0]; decide)).2, v0]
  have v3 : a (g (g (g v))) = -1 := by rw [(hg (g v) (by rw [v1]; decide)).2, v1]
  have v4 : a (g (g (g (g v)))) = 1 := by rw [(hg (g (g v)) (by rw [v2]; decide)).2, v2]; rfl
  have n01 : v ≠ g v := fun e => by
    have : g (g v) = v := by rw [← e, ← e]
    rw [this, v0] at v2; norm_num at v2
  have c1 := full 1 v (g v) h2 v0 v1 n01
  have c2 := full (-1) (g (g v)) (g (g (g v))) h2' v2 v3
    (fun e => n01 (g.injective (g.injective e)))
  have e4 : g (g (g (g v))) = v := by
    refine (c1 _ v4).resolve_right fun e => ?_
    rw [g.injective e, v0] at v3; norm_num at v3
  refine ⟨![v, g v, g (g v), g (g (g v))], ⟨?_, ?_, ?_⟩, ?_⟩
  · have sgn : ∀ i, a ((![v, g v, g (g v), g (g (g v))] : Fin 4 → Fin n) i) = sg i := by
      intro i; fin_cases i
      exacts [v0, v1, v2, v3]
    intro i j e
    have es : sg i = sg j := by rw [← sgn, ← sgn, e]
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd es (by decide)
      | exact absurd e n01
      | exact absurd e.symm n01
      | exact absurd (g.injective (g.injective e)) n01
      | exact absurd (g.injective (g.injective e)).symm n01
  · intro i; fin_cases i
    exacts [v0, v1, v2, v3]
  · intro w hw
    rcases (h01 w).resolve_left hw with e | e
    · rcases c1 w e with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases c2 w e with rfl | rfl
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  · intro j; fin_cases j
    exacts [rfl, rfl, rfl, e4]

/-- a weighted neighbourhood sum supported on a labelled set -/
lemma sum_lab {n : ℕ} (G : SimpleGraph (Fin n)) {a : Fin n → ℤ} {x : Fin 4 → Fin n} (hx : Lab a x)
    (c : Fin n → ℤ) (hc : ∀ v, a v = 0 → c v = 0) (r : Fin n) :
    (adjQ G).mulVec (fun v => (c v : ℚ)) r = (wt (pat G x r) (fun j => c (x j)) : ℤ) := by
  classical
  have e : (adjQ G).mulVec (fun v => (c v : ℚ)) r = ∑ j, adjQ G r (x j) * (c (x j) : ℚ) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_image (s := Finset.univ) (g := x) (f := fun v => adjQ G r v * (c v : ℚ))
      (fun i _ j _ e => hx.1 e)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have : a v = 0 := by
      by_contra h
      obtain ⟨i, hi⟩ := hx.2.2 v h
      exact hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [hc v this]; simp
  rw [e, wt]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj r (x j)
  · rw [adjQ_one h, ite_eq_left (pat_iff.mpr h), one_mul]
  · rw [adjQ_zero h, ite_eq_right (fun e => h (pat_iff.mp e)), zero_mul]

lemma sq_sym (M : Fin 4 → Fin 4 → Bool) (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = false)
    (h : ∀ i j, sg i * wt (M i) sg = sg j * wt (M j) sg) :
    ∀ i j, M (Fin.rev i) (Fin.rev j) = M i j := by
  have key : ∀ m01 m02 m03 m12 m13 m23 : Bool,
      1 * wt ![false, m01, m02, m03] sg = 1 * wt ![m01, false, m12, m13] sg →
      1 * wt ![false, m01, m02, m03] sg = -1 * wt ![m02, m12, false, m23] sg →
      1 * wt ![false, m01, m02, m03] sg = -1 * wt ![m03, m13, m23, false] sg →
      m01 = m23 ∧ m02 = m13 := by decide
  have r0 : M 0 = ![false, M 0 1, M 0 2, M 0 3] := by
    funext j; fin_cases j
    exacts [hd 0, rfl, rfl, rfl]
  have r1 : M 1 = ![M 0 1, false, M 1 2, M 1 3] := by
    funext j; fin_cases j
    exacts [hs 1 0, hd 1, rfl, rfl]
  have r2 : M 2 = ![M 0 2, M 1 2, false, M 2 3] := by
    funext j; fin_cases j
    exacts [hs 2 0, hs 2 1,
      hd 2, rfl]
  have r3 : M 3 = ![M 0 3, M 1 3, M 2 3, false] := by
    funext j; fin_cases j
    exacts [hs 3 0, hs 3 1,
      hs 3 2, hd 3]
  have h1 := h 0 1
  have h2 := h 0 2
  have h3 := h 0 3
  rw [r0, r1] at h1
  rw [r0, r2] at h2
  rw [r0, r3] at h3
  obtain ⟨k1, k2⟩ := key _ _ _ _ _ _ h1 h2 h3
  intro i j
  fin_cases i <;> fin_cases j
  exacts [(hd 3).trans (hd 0).symm, (hs 3 2).trans k1.symm, (hs 3 1).trans k2.symm, hs 3 0,
    k1.symm.trans (hs 0 1), (hd 2).trans (hd 1).symm, hs 2 1, (hs 2 0).trans k2,
    k2.symm.trans (hs 0 2), hs 1 2, (hd 1).trans (hd 2).symm, (hs 1 0).trans k1,
    hs 0 3, k2.trans (hs 1 3), k1.trans (hs 2 3), (hd 0).trans (hd 3).symm]

variable {n : ℕ} {G K : SimpleGraph (Fin n)} {a b : Fin n → ℤ}

/-- balance at hub vertices, and the invariance of `G[A]` under the reversal of labels -/
lemma lab_eigen (hc : CorankTwo n G) (hs : BiSwitch G K a b) (hne : K ≠ G)
    (ha : WalkOrth G (fun v => (a v : ℚ))) (hb : WalkOrth G (fun v => (b v : ℚ)))
    {x : Fin 4 → Fin n} (hx : Lab a x) :
    (∀ r, a r = 0 → b r = 0 → wt (pat G x r) sg = 0) ∧
    ∀ i j, G.Adj (x (Fin.rev i)) (x (Fin.rev j)) ↔ G.Adj (x i) (x j) := by
  obtain ⟨μ, hμ⟩ := switch_eigen hc (biSwitch_symm hs) hne hb ha
  have e : ∀ r, ((wt (pat G x r) sg : ℤ) : ℚ) = - half a * b r + μ * a r := by
    intro r
    rw [← hμ r, sum_lab G hx a (fun v h => h) r]
    congr 2; ext j; exact (hx.2.1 j).symm
  refine ⟨fun r h1 h2 => ?_, fun i j => ?_⟩
  · have := e r
    rw [h1, h2] at this
    have : ((wt (pat G x r) sg : ℤ) : ℚ) = 0 := by rw [this]; simp
    exact_mod_cast this
  · have hm : ∀ i, ((sg i * wt (pat G x (x i)) sg : ℤ) : ℚ) = μ := by
      intro i
      have hbx : b (x i) = 0 := (hs.2.2.1 _).resolve_left (by rw [hx.2.1]; exact sg_ne i)
      push_cast
      rw [e, hbx, hx.2.1]
      rcases sg_pm i with h | h <;> rw [h] <;> push_cast <;> ring
    have := sq_sym (fun i => pat G x (x i)) (fun i j => pat_congr (G.adj_comm _ _))
      (fun i => by simp [pat]) (fun i j => by exact_mod_cast (hm i).trans (hm j).symm) i j
    rw [← pat_iff, ← pat_iff (r := x i)]
    exact Bool.eq_iff_iff.mp this

/-- a card map at a vertex of `A` is a hole map in the sense of `CoreA` -/
lemma hole_of_card (hc : CorankTwo n G) (hs : BiSwitch G K a b) (hne : K ≠ G)
    (ha : WalkOrth G (fun v => (a v : ℚ))) (hb : WalkOrth G (fun v => (b v : ℚ)))
    (h2a : {v | a v = 1}.ncard = 2) (h2b : {v | b v = 1}.ncard = 2)
    {y : Fin 4 → Fin n} (hy : Lab b y) {u : Fin n} (hu : a u ≠ 0) {f : Equiv.Perm (Fin n)}
    (hf : IsCardMap G K u f) : Hole G a b y u f := by
  obtain ⟨s1, s2, s3⟩ := twoTwo_shape G K a b hc hs hne ha hb h2a.ge h2b u hu f hf
  refine ⟨hf.1, s1, s2, s3, fun v w hv hw h => adj_transfer G K a b hs u f hf v w hv hw h,
    fun r h1 h2 => ?_⟩
  have t := hub_transport G K a b hc hs hne ha hb h2a.ge h2b u hu f hf r h1 h2
  rw [sum_lab G hy (fun w => b (f w))
    (fun v h => (supp_iff G K a b hc hs hne ha hb h2a.ge h2b u hu f hf v).mpr h) r] at t
  exact_mod_cast t

/-- `ThetaExists` holds. -/
theorem thetaExists : ThetaExists := by
  intro n _ G K hc hg hne a b hs ha hb h2a h2b
  have hs' := biSwitch_symm hs
  have hmaps : ∀ u, ∃ f : Equiv.Perm (Fin n), IsCardMap G K u f := fun u =>
    exists_cardMap G K u (hg u).some
  choose F hF using hmaps
  -- label `A` by the card map at a vertex of `B⁺`
  obtain ⟨y0, hy0⟩ : ∃ y0, b y0 = 1 := by
    have : {v | b v = 1}.Nonempty := (Set.ncard_pos).mp (by omega)
    exact this
  have hy0' : b y0 ≠ 0 := by rw [hy0]; decide
  obtain ⟨-, t2, -⟩ := twoTwo_shape G K b a hc hs' hne hb ha h2b.ge h2a y0 hy0' _ (hF y0)
  obtain ⟨x, hx, hxr⟩ := exists_lab hs.1 (walk_sum ha) h2a _ t2
  -- label `B` by the card map at `x 0`
  have ax : ∀ i, a (x i) ≠ 0 := fun i => by rw [hx.2.1]; exact sg_ne i
  obtain ⟨-, t2', -⟩ := twoTwo_shape G K a b hc hs hne ha hb h2a.ge h2b (x 0) (ax 0) _ (hF (x 0))
  obtain ⟨y, hy, hyr⟩ := exists_lab hs.2.1 (walk_sum hb) h2b _ t2'
  have byy : ∀ i, b (y i) ≠ 0 := fun i => by rw [hy.2.1]; exact sg_ne i
  obtain ⟨balA, hA⟩ := lab_eigen hc hs hne ha hb hx
  obtain ⟨balB, hB⟩ := lab_eigen hc hs' hne hb ha hy
  have P : Pack G a b x y (fun i => F (x i)) :=
    ⟨hs.2.2.1, hx, hy, balA, fun r h1 h2 => balB r h2 h1,
      fun i => hole_of_card hc hs hne ha hb h2a h2b hy (ax i) (hF _), hyr⟩
  have mkQ : ∀ y' : Fin 4 → Fin n, Lab b y' → (∀ j, F (y' 0) (x j) = x (rot j)) →
      Pack G b a y' x (fun i => F (y' i)) := fun y' hy' h0 =>
    ⟨hs'.2.2.1, hy', hx, (lab_eigen hc hs' hne hb ha hy').1, fun r h1 h2 => balA r h2 h1,
      fun i => hole_of_card hc hs' hne hb ha h2b h2a hx (by rw [hy'.2.1]; exact sg_ne i) (hF _), h0⟩
  have hQ0 : ∀ j, F (y 0) (x j) = x (rot j) := by
    obtain ⟨i, hi⟩ := hy.2.2 y0 hy0'
    have hsi : sg i = 1 := by rw [← hy.2.1, hi, hy0]
    have hi' : i = 0 ∨ i = 1 := by clear hi; revert i; decide
    rcases hi' with rfl | rfl
    · rw [hi]; exact hxr
    · have hsw : ∀ k, sg (Equiv.swap (0 : Fin 4) 1 k) = sg k := by decide
      have hy' : Lab b (y ∘ Equiv.swap (0 : Fin 4) 1) :=
        ⟨hy.1.comp (Equiv.injective _), fun k => (hy.2.1 _).trans (hsw k), fun v hv => by
          obtain ⟨k, hk⟩ := hy.2.2 v hv
          exact ⟨Equiv.swap (0 : Fin 4) 1 k, by simp [hk]⟩⟩
      have e0 : (y ∘ Equiv.swap (0 : Fin 4) 1) 0 = y0 := by
        rw [Function.comp_apply, Equiv.swap_apply_left, hi]
      have e1 : (y ∘ Equiv.swap (0 : Fin 4) 1) 1 = y 0 := by
        rw [Function.comp_apply, Equiv.swap_apply_right]
      have := (rotations (mkQ _ hy' (by rw [e0]; exact hxr))).1
      intro j
      have h := this j
      simp only [e1] at h
      exact h
  refine theta_lab P (mkQ y hy hQ0) hA hB (fun i j => ?_) (rotations P).1
  have b0 : b (x i) = 0 := (hs.2.2.1 _).resolve_left (ax i)
  have e : a (x i) * b (y j) + b (x i) * a (y j) = sg i * sg j := by
    rw [b0, hx.2.1, hy.2.1]; ring
  have := (hs.2.2.2.2 (x i) (y j) (by rw [e]; exact mul_ne_zero (sg_ne i) (sg_ne j))).1
  rwa [e] at this

/-- The corank-two set is reconstructible. -/
theorem corankTwo_reconstructible : CorankTwoReconstructible :=
  corankTwo_of_residual (residual_iff.mpr (residual_of_theta thetaExists))

end R90T

/-- the elementary description of the walk vectors gives `CorankTwo` -/
lemma corankTwo_of_elementary {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ w : ℕ → Fin n → ℚ, (∀ x : Fin n, w 0 x = 1) →
      (∀ k : ℕ, ∀ x : Fin n, w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) →
      Module.finrank ℚ (Submodule.span ℚ (Set.range w)) + 2 = n) : R89N.CorankTwo n G := by
  classical
  have h := hG (fun k => (G.adjMatrix ℚ ^ k).mulVec (fun _ => 1)) (fun x => by simp) (fun k x => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : G.Adj x y
    · rw [Set.indicator_of_mem (show y ∈ G.neighborSet x from hxy), SimpleGraph.adjMatrix_apply, ite_eq_left hxy, one_mul]; rfl
    · rw [Set.indicator_of_notMem (show y ∉ G.neighborSet x from hxy), SimpleGraph.adjMatrix_apply, ite_eq_right hxy, zero_mul])
  unfold R89N.CorankTwo R89N.walkSpan
  convert h

end Recon.Checked.L_found_walk_corank_two

/-- Graphs whose walk vectors span a space of dimension exactly `n - 2` are reconstructible. -/
theorem Recon.Checked.L_found_walk_corank_two : Recon.Statements.S_found_walk_corank_two := by
  intro n hn G hG
  exact Recon.Checked.L_found_walk_corank_two.R90T.corankTwo_reconstructible n hn G (Recon.Checked.L_found_walk_corank_two.corankTwo_of_elementary G hG)
