import Mathlib
import Recon.Checked.L_kelly_hom_count
import Recon.Checked.L_found_matching_twist_normal_form
/-! Local r25d3. Definitions and one-step twist/even-power proofs from b2_window_r25d2.lean:5–123,129–240. -/
namespace ProductPatternRing
open SimpleGraph

/-- Ring setting with a side condition `P p q e f` on the ring parameters and a conclusion
`K n G τ Q suppA suppC e f` that sees the vertex lists of the A- and C-routes only. Vocabulary
verbatim from `PureCoreTarget.PureCoreFixedPointFree` (twist as in the checked
`S_found_matching_twist_normal_form`). The ring of two digons R(p,q;e,f) is given by its six
routes in M: A-routes `A s : a ⟶ b` (length p), C-routes `C t : c ⟶ d` (length q), connectors
`E : b ⟶ c`, `F : d ⟶ a` (length 0 forces the ends to coincide). Internal disjointness of all
routes is exactly: both digons and all four winding walks are cycles. -/
def RingSettingFEmpty (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (K : ∀ n : ℕ, SimpleGraph (Fin n) → (Fin n ≃ Fin n) → Finset (Sym2 (Fin n)) →
      (Bool → List (Fin n)) → (Bool → List (Fin n)) → ℕ → ℕ → Prop) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n),
  (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) → (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) →
  (∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) →
    (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
    ∀ f : Fin n → ℤ, (∀ k, ∑ x, f x * w k x = 0) →
    (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
    ∀ x, f (τ x) = -f x) →
  let rep := fun x : Fin n => min x (τ x)
  let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
  let twist := fun Q : Finset (Sym2 (Fin n)) =>
    let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
    (G \ D) ⊔ (D \ G)
  let cut := fun S : Finset (Fin n) =>
    (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset
  ∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ M.edgeSet →
    (∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist Q) v)) →
    (∀ S : Finset (Fin n), Q ≠ cut S) →
    ∀ (a b c d : Fin n) (A : Bool → M.Walk a b) (C : Bool → M.Walk c d)
      (E : M.Walk b c) (F : M.Walk d a),
    let W := fun s t : Bool => (A s).append (E.append ((C t).append F))
    P (A true).length (C true).length E.length F.length →
    (A false).length = (A true).length → (C false).length = (C true).length →
    2 ≤ (A true).length → 2 ≤ (C true).length →
    ((A true).append (A false).reverse).IsCycle →
    ((C true).append (C false).reverse).IsCycle →
    (∀ s t, (W s t).IsCycle) →
    (∀ s t, Odd ((W s t).edges.toFinset ∩ Q).card) →
    (∀ (v : Fin n) (z : M.Walk v v), z.IsCycle → Odd (z.edges.toFinset ∩ Q).card →
      (W true true).length ≤ z.length) →
    (∀ (v : Fin n) (z : M.Walk v v), z.IsCycle → Odd (z.edges.toFinset ∩ Q).card →
      z.length = (W true true).length → ∃ s t, z.edges.toFinset = (W s t).edges.toFinset) →
    K n G τ Q (fun s => (A s).support) (fun t => (C t).support) E.length F.length

/-- Twin difference of a pair of length-2 routes (vertex lists `[end, middle, end]`): +1 on the
τ-orbit of the middle vertex of the `true` route, −1 on that of the `false` route. -/
def twinDiff {n : ℕ} (τ : Fin n ≃ Fin n) (R : Bool → List (Fin n)) : Fin n → ℝ :=
  fun x => (if (R true)[1]? = some (min x (τ x)) then 1 else 0) -
    (if (R false)[1]? = some (min x (τ x)) then 1 else 0)

open Classical in
/-- Joint moments on a ring R(2,2;e,f) (statement only): the twin differences are
A_G^m-orthogonal for all m ≤ `range e f`. `RingJointMoments (fun e f => min e f + 2)` is
arf C4.10(a) (theta-graph tests, paper only). `RingJointMoments (fun e f => e + f + 2)` is
the candidate that would close the window of O4.1 in the case r = N (OPEN; for
m > min e f + 2 the notebook expects correction terms from longer Q-odd cycles). -/
def RingJointMoments (range : ℕ → ℕ → ℕ) : Prop :=
  RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ _ RA RC e f => ∀ m ≤ range e f,
      twinDiff τ RA ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec (twinDiff τ RC) = 0)

end ProductPatternRing

namespace B2Window
open SimpleGraph
open Classical
noncomputable section

abbrev walkEntry {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) := (G.adjMatrix ℝ) ^ k

def evenE {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (k : ℕ)
    (x y : Fin n) : ℝ := (walkEntry G k x y + walkEntry G k x (τ y)) / 2

def oddE {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (k : ℕ)
    (x y : Fin n) : ℝ := (walkEntry G k x y - walkEntry G k x (τ y)) / 2

/-- The two signed branches have lengths `i,j`; the free branch has length `r`.
Here all sums are over original vertices, not one representative per pair. -/
def sector {n : ℕ} (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (i j r : ℕ) : ℝ := ∑ x, ∑ y, evenE G τ r x y *
      (oddE K τ i x y * oddE K τ j x y - oddE G τ i x y * oddE G τ j x y)

def matching {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) :=
  SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))

def mask {n : ℕ} (τ : Equiv.Perm (Fin n)) (Q : Finset (Sym2 (Fin n))) :=
  (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap (fun x => min x (τ x))

def twist {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (Q : Finset (Sym2 (Fin n))) :=
  (G \ mask τ Q) ⊔ (mask τ Q \ G)

/-- Exact correction identity, specialized to a matching twist and proper-size theta tests.
Positive branch lengths; its pattern has `a+b+m-1` vertices. No girth cutoff. -/
def ThetaBalance : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
  (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) → ∀ Q : Finset (Sym2 (Fin n)),
  (Q : Set _) ⊆ (matching G τ).edgeSet →
  (∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) →
  ∀ a b m : ℕ, 0 < a → 0 < b → 0 < m → a + b + m - 1 < n →
    let h := sector G (twist G τ Q) τ
    h a b m + h a m b + h b m a = 0

/-- The assigned B2 target, not a theorem. -/
abbrev B2 : Prop := ProductPatternRing.RingJointMoments (fun e f => e + f + 2)

/-- Only overlength signed sectors. In particular at a tie with the shortest length the
sector belongs to the leading term, not to this remainder. Statement only. -/
def LongSectorCancellation : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ Q _ _ e f => ∀ m : ℕ, min e f + 2 < m → m ≤ e + f + 2 →
      let a := e + 2
      let b := f + 2
      let h := sector G (twist G τ Q) τ
      (if a + b < a + m then h a m b else 0) +
        (if a + b < b + m then h b m a else 0) = 0)

lemma walkEntry_invariant {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (k) (x y) :
    walkEntry G k (τ x) (τ y) = walkEntry G k x y := by
  induction k generalizing x y with
  | zero => simp [walkEntry, Matrix.one_apply]
  | succ k ih =>
    simp only [walkEntry, pow_succ', Matrix.mul_apply]
    rw [← Equiv.sum_comp τ (fun z => G.adjMatrix ℝ (τ x) z * walkEntry G k z (τ y))]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih, adjMatrix_apply, adjMatrix_apply, ha]

lemma evenE_succ {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (k x y) :
    evenE G τ (k+1) x y = ∑ z, G.adjMatrix ℝ x z * evenE G τ k z y := by
  simp only [evenE, walkEntry, pow_succ', Matrix.mul_apply, ← Finset.sum_add_distrib,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma oddE_succ {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (k x y) :
    oddE G τ (k+1) x y = ∑ z, oddE G τ 1 x z * oddE G τ k z y := by
  change ∀ x, τ (τ x) = x at ht
  have h (z : Fin n) : oddE G τ k (τ z) y = -oddE G τ k z y := by
    have h1 := walkEntry_invariant G τ ha k z (τ y)
    rw [ht] at h1
    rw [oddE, oddE, h1, walkEntry_invariant G τ ha]
    ring
  have hs : ∑ z, G.adjMatrix ℝ x (τ z) * oddE G τ k z y =
      - ∑ z, G.adjMatrix ℝ x z * oddE G τ k z y := by
    rw [← Equiv.sum_comp τ (fun z => G.adjMatrix ℝ x (τ z) * oddE G τ k z y)]
    simp only [ht, h, mul_neg, Finset.sum_neg_distrib]
  have hleft : oddE G τ (k+1) x y = ∑ z, G.adjMatrix ℝ x z * oddE G τ k z y := by
    simp only [oddE, walkEntry, pow_succ', Matrix.mul_apply, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hright : (∑ z, oddE G τ 1 x z * oddE G τ k z y) =
      ((∑ z, G.adjMatrix ℝ x z * oddE G τ k z y) -
       (∑ z, G.adjMatrix ℝ x (τ z) * oddE G τ k z y)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp only [oddE, walkEntry, pow_one]
    ring
  rw [hleft, hright, hs]; ring

lemma mask_right {n} (τ : Equiv.Perm (Fin n)) (Q : Finset (Sym2 (Fin n)))
    (ht : Function.Involutive τ) (x y : Fin n) :
    (mask τ Q).Adj x (τ y) ↔ (mask τ Q).Adj x y := by
  change ∀ x, τ (τ x) = x at ht
  simp only [mask, comap_adj, ht, min_comm (τ y) y]

/-- Adjacency of the twist at one endpoint: a mask edge exchanges the two columns.
Representative bookkeeping adapted from `L_found_matching_twist_iso_cut.orbit_of_twist`. -/
lemma twist_adj {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (x y) :
    (twist G τ Q).Adj x y ↔ G.Adj x (if (mask τ Q).Adj x y then τ y else y) := by
  change ∀ x, τ (τ x) = x at ht
  let d := fun x y => ¬ (G.Adj x y ↔ G.Adj x (τ y))
  have cross (u v) : G.Adj (τ u) v ↔ G.Adj u (τ v) := by simpa only [ht] using ha u (τ v)
  have ds (u v) : d u v ↔ d v u := by
    change (¬ (_ ↔ _)) ↔ ¬ (_ ↔ _)
    rw [adj_comm (u := v) (v := u), adj_comm (u := v) (v := τ u), cross]
  have dl (u v) : d (τ u) v ↔ d u v := by simp only [d, ha, cross]; tauto
  have dr (u v) : d u (τ v) ↔ d u v := by simp only [d, ht]; tauto
  have dc (u v) : d (min u (τ u)) (min v (τ v)) ↔ d u v := by
    rcases le_total u (τ u) with hu | hu <;> rcases le_total v (τ v) with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv, dl, dr, iff_self]
  change ((G.Adj x y ∧ ¬ _) ∨ ((mask τ Q).Adj x y ∧ ¬ G.Adj x y)) ↔ _
  by_cases hm : (mask τ Q).Adj x y
  · have hM : (matching G τ).Adj (min x (τ x)) (min y (τ y)) := hQ hm.1
    have hd : d x y := (dc x y).mp (hM.2.elim (fun h => h.2.2) (fun h => (ds _ _).mpr h.2.2))
    dsimp only [d] at hd
    simp only [hm, ite_true, not_true_eq_false, and_false, true_and, false_or]; tauto
  · simp [hm]

lemma twist_auto {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (x y) :
    (twist G τ Q).Adj (τ x) (τ y) ↔ (twist G τ Q).Adj x y := by
  change ∀ x, τ (τ x) = x at ht
  simp only [twist, sup_adj, sdiff_adj, mask, comap_adj, ht, min_comm (τ x) x,
    min_comm (τ y) y, ha]

lemma evenE_twist {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (k x y) :
    evenE (twist G τ Q) τ k x y = evenE G τ k x y := by
  change ∀ x, τ (τ x) = x at ht
  induction k generalizing x y with
  | zero => simp [evenE, walkEntry]
  | succ k ih =>
    rw [evenE_succ, evenE_succ]
    let t := fun z => if (mask τ Q).Adj x z then τ z else z
    have inv : Function.Involutive t := by
      intro z
      by_cases h : (mask τ Q).Adj x z <;> simp only [t, h, mask_right τ Q ht, ht, ite_true, ite_false]
    let p : Equiv.Perm (Fin n) := ⟨t,t,inv,inv⟩
    rw [← Equiv.sum_comp p (fun z => G.adjMatrix ℝ x z * evenE G τ k z y)]
    apply Finset.sum_congr rfl
    intro z _
    have he : evenE G τ k (τ z) y = evenE G τ k z y := by
      have h := walkEntry_invariant G τ ha k z (τ y)
      rw [ht] at h
      simp only [evenE, h, walkEntry_invariant G τ ha]; ring
    simp only [ih, adjMatrix_apply, twist_adj G τ ht ha Q hQ]
    change _ = (if G.Adj x (t z) then 1 else 0) * evenE G τ k (t z) y
    by_cases h : (mask τ Q).Adj x z <;> simp [h, t, he]


/-- The imbalance of two signed arms, before testing against the free-arm weight. -/
def imbalance {n} (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (i j : ℕ)
    (x y : Fin n) : ℝ := oddE K τ i x y * oddE K τ j x y - oddE G τ i x y * oddE G τ j x y

-- Transfer the integral adjacency powers to exactly the real walkEntry used by sector.
lemma cast_int_walk {n} (G : SimpleGraph (Fin n)) (k : ℕ) (x y : Fin n) :
    (((G.adjMatrix ℤ ^ k) x y : ℤ) : ℝ) = walkEntry G k x y := by
  induction k generalizing x y with
  | zero => simp [walkEntry, Matrix.one_apply]
  | succ k ih =>
    simp only [walkEntry, pow_succ, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih]
    simp only [SimpleGraph.adjMatrix_apply]; split <;> simp

-- Invoke just the diagonal-walk output of checked Hagos, via the actual aligned cards.
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one in
lemma aligned_diagonal {n} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n))
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) (k) (x) :
    walkEntry K k x x = walkEntry G k x x := by
  have hg := good (G.adjMatrix ℤ) G.isSymm_adjMatrix
  have hk := good (K.adjMatrix ℤ) K.isSymm_adjMatrix
  have e1 : (fun k v => tr (del (K.adjMatrix ℤ) v) k) = (fun k v => tr (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (hc v).some k).1
  have e2 : (fun k v => WW (del (K.adjMatrix ℤ) v) k) = (fun k v => WW (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (hc v).some k).2
  rw [e1, e2] at hk
  have hn' : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hd : cc (G.adjMatrix ℤ) k x = cc (K.adjMatrix ℤ) k x :=
    (hagos_induction hn' _ _ _ _ _ _ _ _ _ _ hg hk k).2.2.1 x
  rw [← cast_int_walk, ← cast_int_walk]; exact_mod_cast hd.symm

lemma walkEntry_symm {n} (G : SimpleGraph (Fin n)) (i) (x y : Fin n) :
    walkEntry G i y x = walkEntry G i x y := (G.isSymm_adjMatrix.pow i).apply x y

lemma oddE_symm {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i x y) : oddE G τ i y x = oddE G τ i x y := by
  have h := walkEntry_invariant G τ ha i (τ y) x
  rw [ht] at h
  simp only [oddE, h]
  rw [walkEntry_symm G i x y, walkEntry_symm G i x (τ y)]

lemma oddE_gram {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i j x) :
    ∑ y, oddE G τ i x y * oddE G τ j x y = oddE G τ (i+j) x x := by
  change ∀ x, τ (τ x) = x at ht
  have raw (z : Fin n) : ∑ y, walkEntry G i x y * walkEntry G j y z = walkEntry G (i+j) x z := by
    simp only [walkEntry, pow_add, Matrix.mul_apply]
  have main (y : Fin n) : oddE G τ j x (τ y) = -oddE G τ j x y := by
    simp only [oddE, ht]; ring
  have flip := Equiv.sum_comp τ (fun y => walkEntry G i x (τ y) * oddE G τ j x y)
  simp only [ht, main, mul_neg, Finset.sum_neg_distrib] at flip
  calc
    _ = ((∑ y, walkEntry G i x y * oddE G τ j x y) -
         ∑ y, walkEntry G i x (τ y) * oddE G τ j x y) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by unfold oddE; ring
    _ = ∑ y, walkEntry G i x y * oddE G τ j y x := by
      rw [← flip]; simp only [oddE_symm G τ ht ha j x]; ring
    _ = _ := by
      unfold oddE
      rw [← raw x, ← raw (τ x), ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring

lemma oddE_diag_twist {n} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) (k x) :
    oddE (twist G τ Q) τ k x x = oddE G τ k x x := by
  have he := evenE_twist G τ ht ha Q hQ k x x
  have hd := aligned_diagonal hn G _ hc k x
  dsimp only [evenE, oddE] at he ⊢; linarith

/-- Per-endpoint cancellation. No length budget, no projection of the free-arm *interaction*,
and no claim of an individual weighted sector vanishing. -/
lemma aligned_imbalance_rows {n} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) (i j x) :
    ∑ y, imbalance G (twist G τ Q) τ i j x y = 0 := by
  simp only [imbalance, Finset.sum_sub_distrib, oddE_gram G τ ht ha,
    oddE_gram _ τ ht (twist_auto G τ ht ha Q), oddE_diag_twist hn G τ ht ha Q hQ hc, sub_self]


/-! Opening the free path at a cut vertex leaves two *independent* tips. The graph
below counts this test without any assumption on which sheets or vertices a hom hits.
Reusable chain APIs copied from b2_window_r25d2.lean:269–299,318–343,380–386. -/
def links {V : Type*} (R : V → V → Prop) : {k : ℕ} → V → V → (Fin k → V) → Prop
  | 0, x, y, _ => R x y
  | k+1, x, y, t => R x (t 0) ∧ links R (t 0) y (fun i : Fin k => t i.succ)

/-- Directed consecutive pairs in `[x,t₀,...,t_last,y]`. -/
def arc {V : Type*} : {k : ℕ} → V → V → (Fin k → V) → V → V → Prop
  | 0, x, y, _, u, v => u = x ∧ v = y
  | k+1, x, y, t, u, v => (u = x ∧ v = t 0) ∨ arc (t 0) y (fun i : Fin k => t i.succ) u v

lemma arc_spec {V W : Type*} (R : W → W → Prop) (h : V → W) {k : ℕ} (x y : V) (t : Fin k → V) :
    (∀ u v, arc x y t u v → R (h u) (h v)) ↔ links R (h x) (h y) (fun z => h (t z)) := by
  induction k generalizing x y with
  | zero => simp [arc, links]
  | succ k ih =>
    simp only [arc, links, ← ih (t 0) y (fun i => t i.succ)]
    constructor
    · intro H; exact ⟨H _ _ (.inl ⟨rfl,rfl⟩), fun u v huv => H u v (.inr huv)⟩
    · rintro ⟨h0,h1⟩ _ _ (⟨rfl,rfl⟩ | he)
      · exact h0
      · exact h1 _ _ he

lemma arc_ne {V : Type*} {k} {x y : V} {t : Fin k → V} (hxy : x ≠ y)
    (hinj : Function.Injective t) (hx : ∀ i, x ≠ t i) (hy : ∀ i, t i ≠ y) :
    ∀ u v, arc x y t u v → u ≠ v := by
  induction k generalizing x y with
  | zero => rintro _ _ ⟨rfl,rfl⟩; exact hxy
  | succ k ih =>
    rintro u v (⟨rfl,rfl⟩ | he)
    · exact hx 0
    · exact ih (hy 0) (hinj.comp (Fin.succ_injective _)) (fun i h => Fin.succ_ne_zero i (hinj h).symm)
        (fun i => hy i.succ) u v he

abbrev Chain {n} (G : SimpleGraph (Fin n)) (x y : Fin n) (k : ℕ) :=
  {t : Fin k → Fin n // links G.Adj x y t}

def consChain {n} (G : SimpleGraph (Fin n)) (x y : Fin n) (k : ℕ) :
    Chain G x y (k+1) ≃ Σ z : G.neighborSet x, Chain G z y k where
  toFun t := ⟨⟨t.1 0,t.2.1⟩, ⟨fun i => t.1 i.succ,t.2.2⟩⟩
  invFun | ⟨z,t⟩ => ⟨Fin.cons z.1 t.1, by simp only [links, Fin.cons_zero, Fin.cons_succ]; exact ⟨z.2,t.2⟩⟩
  left_inv t := by apply Subtype.ext; funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  right_inv := by rintro ⟨z,t⟩; rfl

lemma card_chain {n} (G : SimpleGraph (Fin n)) (k : ℕ) (x y : Fin n) :
    (Nat.card (Chain G x y k) : ℝ) = walkEntry G (k+1) x y := by
  induction k generalizing x with
  | zero =>
    simp only [walkEntry, zero_add, pow_one, adjMatrix_apply]
    by_cases h : G.Adj x y
    · rw [ite_eq_left_iff.mpr (fun nh => (nh h).elim), Nat.card_of_subsingleton (⟨Fin.elim0,h⟩ : Chain G x y 0)]; simp
    · let _ : IsEmpty (Chain G x y 0) := ⟨fun t => h t.2⟩
      simp [h]
  | succ k ih =>
    rw [Nat.card_congr (consChain G x y k), Nat.card_sigma, Nat.cast_sum]
    simp only [ih, walkEntry, pow_succ' _ (k+1), adjMatrix_mul_apply]
    rw [neighborFinset_def]
    symm
    apply Finset.sum_toFinset_eq_subtype

def sourceEquiv {U V W : Type*} {A : SimpleGraph U} {B : SimpleGraph V} (e : A ≃g B)
    (H : SimpleGraph W) : (A →g H) ≃ (B →g H) where
  toFun h := h.comp e.symm.toHom
  invFun h := h.comp e.toHom
  left_inv h := DFunLike.ext _ _ fun x => by change h (e.symm (e x)) = h x; simp
  right_inv h := DFunLike.ext _ _ fun x => by change h (e (e.symm x)) = h x; simp


abbrev OpenNodes (i j p q : ℕ) := Fin 4 ⊕ Fin i ⊕ Fin j ⊕ Fin p ⊕ Fin q
abbrev pole {i j p q} (b : Fin 4) : OpenNodes i j p q := .inl b
abbrev oi {i j p q} (u : Fin i) : OpenNodes i j p q := .inr (.inl u)
abbrev oj {i j p q} (u : Fin j) : OpenNodes i j p q := .inr (.inr (.inl u))
abbrev op {i j p q} (u : Fin p) : OpenNodes i j p q := .inr (.inr (.inr (.inl u)))
abbrev oq {i j p q} (u : Fin q) : OpenNodes i j p q := .inr (.inr (.inr (.inr u)))

def openAdj (i j p q) (u v : OpenNodes i j p q) :=
  arc (pole 0) (pole 1) oi u v ∨ arc (pole 0) (pole 1) oj u v ∨
    arc (pole 0) (pole 2) op u v ∨ arc (pole 1) (pole 3) oq u v

def openGraph (i j p q) := SimpleGraph.fromRel (openAdj i j p q)
lemma openAdj_ne {i j p q} {u v : OpenNodes i j p q} (h : openAdj i j p q u v) : u ≠ v := by
  rcases h with h | h | h | h <;>
    apply arc_ne (hinj := by intro a b hab; simpa using hab) (by simp [pole]) (by simp) (by simp) u v h

def openPack {V : Type*} {i j p q} (x y z w : V) (u : Fin i → V) (v : Fin j → V)
    (s : Fin p → V) (t : Fin q → V) : OpenNodes i j p q → V :=
  Sum.elim ![x,y,z,w] (Sum.elim u (Sum.elim v (Sum.elim s t)))

def openEquiv {n} (G : SimpleGraph (Fin n)) (i j p q : ℕ) : (openGraph i j p q →g G) ≃
    (Σ x : Fin n, Σ y : Fin n, Σ z : Fin n, Σ w : Fin n,
      Chain G x y i × Chain G x y j × Chain G x z p × Chain G y w q) where
  toFun h := by
    have H (u v) (hr : openAdj i j p q u v) : G.Adj (h u) (h v) :=
      h.map_rel ⟨openAdj_ne hr, Or.inl hr⟩
    exact ⟨h (pole 0), h (pole 1), h (pole 2), h (pole 3),
      ⟨_,(arc_spec G.Adj h (pole 0) (pole 1) oi).mp (fun u v hr => H u v (.inl hr))⟩,
      ⟨_,(arc_spec G.Adj h (pole 0) (pole 1) oj).mp (fun u v hr => H u v (.inr (.inl hr)))⟩,
      ⟨_,(arc_spec G.Adj h (pole 0) (pole 2) op).mp (fun u v hr => H u v (.inr (.inr (.inl hr))))⟩,
      ⟨_,(arc_spec G.Adj h (pole 1) (pole 3) oq).mp (fun u v hr => H u v (.inr (.inr (.inr hr))))⟩⟩
  invFun := by
    rintro ⟨x,y,z,w,u,v,s,t⟩
    let h := openPack x y z w u.1 v.1 s.1 t.1
    have H (a b) (hr : openAdj i j p q a b) : G.Adj (h a) (h b) := by
      rcases hr with h₁ | h₂ | h₃ | h₄
      · exact (arc_spec G.Adj h (pole 0) (pole 1) oi).mpr u.2 _ _ h₁
      · exact (arc_spec G.Adj h (pole 0) (pole 1) oj).mpr v.2 _ _ h₂
      · exact (arc_spec G.Adj h (pole 0) (pole 2) op).mpr s.2 _ _ h₃
      · exact (arc_spec G.Adj h (pole 1) (pole 3) oq).mpr t.2 _ _ h₄
    exact ⟨h, fun {a b} hab => hab.2.elim (H a b) (fun hba => (H b a hba).symm)⟩
  left_inv h := by
    apply DFunLike.ext; rintro (b|u|v|s|t) <;> try rfl
    fin_cases b <;> rfl
  right_inv := by rintro ⟨x,y,z,w,u,v,s,t⟩; rfl

def walkRow {n} (G : SimpleGraph (Fin n)) (k : ℕ) (x : Fin n) : ℝ := ∑ y, walkEntry G k x y

def openValue {n} (G : SimpleGraph (Fin n)) (i j p q : ℕ) : ℝ := ∑ x, ∑ y,
  walkRow G p x * walkRow G q y * (walkEntry G i x y * walkEntry G j x y)

lemma openValue_eq_card {n} (G : SimpleGraph (Fin n)) (i j p q) :
    openValue G (i+1) (j+1) (p+1) (q+1) = Nat.card (openGraph i j p q →g G) := by
  rw [Nat.card_congr (openEquiv G i j p q)]
  simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul, card_chain, openValue]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  simp only [walkRow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro w _; ring

lemma kelly_openValue {n} (G K : SimpleGraph (Fin n))
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) (i j p q : ℕ)
    (hs : i+j+p+q+4 < n) :
    openValue G (i+1) (j+1) (p+1) (q+1) = openValue K (i+1) (j+1) (p+1) (q+1) := by
  let U := OpenNodes i j p q
  let e := Fintype.equivFin U
  let F := openGraph i j p q
  let iso : F ≃g F.map e.toEmbedding := SimpleGraph.Iso.map _ _
  have hs' : Fintype.card U < n := by simp [U,OpenNodes]; omega
  have hk := Recon.Checked.L_kelly_hom_count n _ G K (F.map e.toEmbedding) hs' ⟨Equiv.refl _,hc⟩
  have hcard := (Nat.card_congr (sourceEquiv iso G)).trans (hk.trans (Nat.card_congr (sourceEquiv iso K)).symm)
  rw [openValue_eq_card, openValue_eq_card]; exact_mod_cast hcard


lemma walkRow_invariant {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (k x) : walkRow G k (τ x) = walkRow G k x := by
  unfold walkRow
  rw [← Equiv.sum_comp τ (walkEntry G k (τ x))]; simp only [walkEntry_invariant G τ ha]

lemma evenE_row {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (k x) :
    ∑ y, evenE G τ k x y = walkRow G k x := by
  simp only [evenE, ← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp τ (walkEntry G k x), walkRow]
  ring

lemma walkRow_twist {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (k x) :
    walkRow (twist G τ Q) k x = walkRow G k x := by
  rw [← evenE_row (twist G τ Q) τ, ← evenE_row G τ]; simp only [evenE_twist G τ ht ha Q hQ]

lemma openValue_avg {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i j p q) :
    openValue G i j p q = ∑ x, ∑ y, walkRow G p x * walkRow G q y *
      (evenE G τ i x y * evenE G τ j x y + oddE G τ i x y * oddE G τ j x y) := by
  apply Finset.sum_congr rfl; intro x _
  let t := fun y => walkRow G p x * walkRow G q y * (walkEntry G i x y * walkEntry G j x y)
  change ∑ y, t y = _
  calc _ = ((∑ y, t y) + ∑ y, t (τ y)) / 2 := by rw [Equiv.sum_comp τ t]; ring
       _ = _ := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by dsimp [t, evenE, oddE]; rw [walkRow_invariant G τ ha]; ring

/-- The imbalance annihilates this genuinely two-ended product. Uses a different source
from the closed theta: the tips of the pendant paths are not identified. -/
theorem opened_weight_zero {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) {i j p q : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hp : 0 < p) (hq : 0 < q) (hs : i+j+p+q < n) :
    ∑ x, ∑ y, walkRow G p x * walkRow G q y * imbalance G (twist G τ Q) τ i j x y = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hv := kelly_openValue G _ hc i j p q (by omega)
  rw [openValue_avg G τ ha, openValue_avg _ τ (twist_auto G τ ht ha Q)] at hv
  simp only [walkRow_twist G τ ht ha Q hQ, evenE_twist G τ ht ha Q hQ, mul_add,
    Finset.sum_add_distrib] at hv
  simp only [imbalance, mul_sub, Finset.sum_sub_distrib]; linarith

lemma imbalance_symm {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (i j x y) :
    imbalance G (twist G τ Q) τ i j y x = imbalance G (twist G τ Q) τ i j x y := by
  unfold imbalance
  rw [oddE_symm _ τ ht (twist_auto G τ ht ha Q) i x y, oddE_symm _ τ ht (twist_auto G τ ht ha Q) j x y,
    oddE_symm G τ ht ha i x y, oddE_symm G τ ht ha j x y]

lemma aligned_weight_left {n} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) (i j) (u : Fin n → ℝ) :
    ∑ x, ∑ y, u x * imbalance G (twist G τ Q) τ i j x y = 0 := by
  simp only [← Finset.mul_sum, aligned_imbalance_rows hn G τ ht ha Q hQ hc, mul_zero, Finset.sum_const_zero]

lemma aligned_weight_right {n} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) (i j) (u : Fin n → ℝ) :
    ∑ x, ∑ y, u y * imbalance G (twist G τ Q) τ i j x y = 0 := by
  rw [Finset.sum_comm]; convert aligned_weight_left hn G τ ht ha Q hQ hc i j u using 1
  apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro x _
  rw [imbalance_symm G τ ht ha Q i j x y]


lemma evenE_symm {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i x y) : evenE G τ i y x = evenE G τ i x y := by
  have h := walkEntry_invariant G τ ha i (τ y) x
  rw [ht] at h
  simp only [evenE, h]; rw [walkEntry_symm G i x y, walkEntry_symm G i x (τ y)]

lemma evenE_gram {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i j x y) :
    ∑ z, evenE G τ i x z * evenE G τ j y z = evenE G τ (i+j) x y := by
  change ∀ x, τ (τ x) = x at ht
  have raw (w : Fin n) : ∑ z, walkEntry G i x z * walkEntry G j z w = walkEntry G (i+j) x w := by
    simp only [walkEntry, pow_add, Matrix.mul_apply]
  have main (z : Fin n) : evenE G τ j y (τ z) = evenE G τ j y z := by simp [evenE, ht, add_comm]
  have flip := Equiv.sum_comp τ (fun z => walkEntry G i x (τ z) * evenE G τ j y z)
  simp only [ht, main] at flip
  calc
    _ = ((∑ z, walkEntry G i x z * evenE G τ j y z) +
         ∑ z, walkEntry G i x (τ z) * evenE G τ j y z) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => by unfold evenE; ring
    _ = ∑ z, walkEntry G i x z * evenE G τ j z y := by
      rw [← flip]; simp only [evenE_symm G τ ht ha j y]; ring
    _ = _ := by
      unfold evenE
      rw [← raw y, ← raw (τ y), ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring

/-- Difference of two even rows, centered over the possible intermediate full vertices. -/
def centeredDiff {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (p : ℕ) (x y z : Fin n) : ℝ :=
  evenE G τ p x z - evenE G τ p y z - (walkRow G p x - walkRow G p y) / n

def covWeight {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (p q : ℕ) (x y : Fin n) : ℝ :=
  ∑ z, centeredDiff G τ p x y z * centeredDiff G τ q x y z

lemma covWeight_eval {n} (hn : 0 < n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (p q x y) :
    covWeight G τ p q x y = evenE G τ (p+q) x x + evenE G τ (p+q) y y - 2*evenE G τ (p+q) x y -
      (walkRow G p x - walkRow G p y) * (walkRow G q x - walkRow G q y) / n := by
  let dp := (walkRow G p x - walkRow G p y) / n
  let dq := (walkRow G q x - walkRow G q y) / n
  have expand (z : Fin n) : centeredDiff G τ p x y z * centeredDiff G τ q x y z =
      evenE G τ p x z * evenE G τ q x z + evenE G τ p y z * evenE G τ q y z -
      evenE G τ p x z * evenE G τ q y z - evenE G τ p y z * evenE G τ q x z -
      ((evenE G τ p x z - evenE G τ p y z) * dq) - dp * (evenE G τ q x z - evenE G τ q y z) + dp*dq := by
    unfold centeredDiff; change (_ - dp) * (_ - dq) = _; ring
  simp only [covWeight, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, evenE_gram G τ ht ha, evenE_row, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, evenE_symm G τ ht ha (p+q) x y]
  dsimp only [dp,dq]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']; ring

/-- The remaining covariance contributes only a genuinely two-ended, spatially centered
part of the even-arm weight. `p` and `q` are positive lengths summing to the free-arm length. -/
def covSector {n} (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (i j p q : ℕ) : ℝ :=
  ∑ x, ∑ y, covWeight G τ p q x y * imbalance G K τ i j x y

lemma sector_covariance {n} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) {i j p q : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hp : 0 < p) (hq : 0 < q) (hs : i+j+p+q < n) :
    covSector G (twist G τ Q) τ i j p q = -2 * sector G (twist G τ Q) τ i j (p+q) := by
  let D := imbalance G (twist G τ Q) τ i j
  let ep := evenE G τ (p+q)
  let u := walkRow G p
  let v := walkRow G q
  have hl := aligned_weight_left hn G τ ht ha Q hQ hc i j (fun x => ep x x - u x * v x / n)
  have hr := aligned_weight_right hn G τ ht ha Q hQ hc i j (fun y => ep y y - u y * v y / n)
  have huv := opened_weight_zero G τ ht ha Q hQ hc hi hj hp hq hs
  have hvu := opened_weight_zero G τ ht ha Q hQ hc hi hj hq hp (by omega)
  change ∑ x, ∑ y, (ep x x - u x * v x / n) * D x y = 0 at hl
  change ∑ x, ∑ y, (ep y y - u y * v y / n) * D x y = 0 at hr
  change ∑ x, ∑ y, u x * v y * D x y = 0 at huv
  change ∑ x, ∑ y, v x * u y * D x y = 0 at hvu
  have hpoint (x y : Fin n) : covWeight G τ p q x y * D x y =
      (ep x x - u x * v x / n) * D x y + (ep y y - u y * v y / n) * D x y +
        (u x * v y * D x y + v x * u y * D x y) / n - 2 * (ep x y * D x y) := by
    rw [covWeight_eval (by omega) G τ ht ha]; dsimp only [ep,u,v]; ring
  change (∑ x, ∑ y, covWeight G τ p q x y * D x y) = -2 * ∑ x, ∑ y, ep x y * D x y
  simp only [← Finset.mul_sum] at hl
  simp only [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    hl, hr, huv, hvu]; ring


lemma covWeight_mate {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (p q x) : covWeight G τ p q x (τ x) = 0 := by
  have he (k z) : evenE G τ k (τ x) z = evenE G τ k x z := by
    have h := walkEntry_invariant G τ ha k x (τ z)
    rw [ht] at h
    simp only [evenE, h, walkEntry_invariant G τ ha]; ring
  simp [covWeight, centeredDiff, he, walkRow_invariant G τ ha]

-- Local cycle-size helper copied from b2_window_r25d2.lean, used only to pay for the open test.
lemma twice_cycle_length_le {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) {v} (w : (matching G τ).Walk v v) (hw : w.IsCycle) :
    2 * w.length ≤ n := by
  let r := fun j : Fin w.length => w.getVert j
  have hinj : Function.Injective r := by
    intro j k h
    apply Fin.ext
    exact hw.getVert_injOn' (by change j.val ≤ _; omega) (by change k.val ≤ _; omega) h
  have hrep (i : Fin w.length) : r i < τ (r i) :=
    (w.adj_getVert_succ i.isLt).2.elim (fun h => h.1) (fun h => h.2.1)
  let u := fun z : Bool × Fin w.length => if z.1 then τ (r z.2) else r z.2
  have hu : Function.Injective u := by
    rintro ⟨s,i⟩ ⟨t,j⟩ h
    have hi := hrep i
    have hj := hrep j
    cases s <;> cases t <;> simp only [u, Bool.false_eq_true, ite_false, ite_true] at h
    · simp [hinj h]
    · have h' : τ (r i) = r j := (congrArg τ h).trans (ht _)
      order
    · have h' : r i = τ (r j) := (ht _).symm.trans (congrArg τ h)
      order
    · simp [hinj (τ.injective h)]
  simpa using Fintype.card_le_of_injective u hu


/-- The outstanding signed covariance, not asserted to vanish by this file. Split each
free branch as 1 plus the remaining length, keeping *all* intermediate vertices. -/
def longerCov {n} (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (a b m : ℕ) : ℝ :=
  (if a+b < a+m then covSector G K τ a m 1 (b-1) else 0) +
  (if a+b < b+m then covSector G K τ b m 1 (a-1) else 0)

/-- Still missing. Independent-tip tests give zero for products of walk-row weights,
not for this covariance between two differences evaluated at a *common* tip. -/
def StrictCovarianceCancellation : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ Q _ _ e f => ∀ m : ℕ, min e f + 2 < m → m ≤ e+f+2 →
      longerCov G (twist G τ Q) τ (e+2) (f+2) m = 0)

/-- In precisely the original overlength window, remove the endpoint-only and
independent-tip pieces. This identity does not use three-arm theta balance. -/
theorem ring_strict_covariance :
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ Q _ _ e f => ∀ m : ℕ, min e f + 2 < m → m ≤ e + f + 2 →
      let a := e + 2
      let b := f + 2
      let h := sector G (twist G τ Q) τ
      longerCov G (twist G τ Q) τ a b m = -2 *
        ((if a + b < a + m then h a m b else 0) +
         (if a + b < b + m then h b m a else 0))) := by
  intro n hn G τ ht _ ha _ rep M T cut Q hQ hc _ u v w z A C E F W hlen _ _ _ _ _ _ hcyc _ _ _ m hm hb
  have hwl : (W true true).length = E.length + F.length + 4 := by
    simp only [W, Walk.length_append, hlen.1, hlen.2]; omega
  have size : 2 * (W true true).length ≤ n := twice_cycle_length_le G τ ht (W true true) (hcyc true true)
  rw [hwl] at size
  dsimp only
  have he := sector_covariance hn G τ ht ha Q hQ hc (i := E.length+2) (j := m) (p := 1) (q := F.length+1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf := sector_covariance hn G τ ht ha Q hQ hc (i := F.length+2) (j := m) (p := 1) (q := E.length+1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show 1+(F.length+1) = F.length+2 by omega] at he
  rw [show 1+(E.length+1) = E.length+2 by omega] at hf
  simp only [longerCov, show F.length+2-1 = F.length+1 by omega, show E.length+2-1 = E.length+1 by omega, he, hf]
  split_ifs <;> ring

/-- Terms with coincident endpoint orbits cancel in the *original* signed-arm product too;
this makes no restriction on steps inside either signed arm or the even arm. -/
lemma aligned_imbalance_same_orbit {n} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) (i j x y) (hy : y = x ∨ y = τ x) :
    imbalance G (twist G τ Q) τ i j x y = 0 := by
  have flip (H : SimpleGraph (Fin n)) (k : ℕ) : oddE H τ k x (τ x) = -oddE H τ k x x := by
    simp only [oddE, ht x]; ring
  rcases hy with rfl | rfl <;> simp only [imbalance, flip, oddE_diag_twist hn G τ ht ha Q hQ hc, sub_self]

end
end B2Window
#print axioms B2Window.cast_int_walk
#print axioms B2Window.aligned_diagonal
#print axioms B2Window.oddE_gram
#print axioms B2Window.aligned_imbalance_rows
#print axioms B2Window.openEquiv
#print axioms B2Window.openValue_eq_card
#print axioms B2Window.kelly_openValue
#print axioms B2Window.opened_weight_zero
#print axioms B2Window.aligned_weight_left
#print axioms B2Window.aligned_weight_right
#print axioms B2Window.evenE_gram
#print axioms B2Window.covWeight_eval
#print axioms B2Window.covWeight_mate
#print axioms B2Window.sector_covariance
#print axioms B2Window.ring_strict_covariance
#print axioms B2Window.aligned_imbalance_same_orbit
