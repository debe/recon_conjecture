import Mathlib
import Recon.Checked.L_kelly_hom_count

/- Canonical definitions and one-step parity expansion from the r25d3 reviewer
probe (itself based on r25d2). Recompiled here; no Scratch imports. -/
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


def LeadingSectorVanishing : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ Q _ _ e f => ∀ m : ℕ,
      e + 2 < m → f + 2 < m → m ≤ e + f + 2 →
      B2Window.sector G (B2Window.twist G τ Q) τ (e + 2) (f + 2) m = 0)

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

/-- Mark a within-orbit signed step by `t`. At `t=1` retain every step; at `t=0`
remove only within-orbit steps. Neither value prunes backtracks or long cycles. -/
def markedStep {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (t : ℝ) (x y : Fin n) : ℝ :=
  oddE G τ 1 x y * (if min x (τ x) = min y (τ y) then t else 1)

/-- Signed sum of length `k+1` branches of Q-parity `p`. Each use of a mask edge toggles
parity, including repeated uses. `t` marks internal-orbit steps, not all diagonal entries
of the full adjacency (which are zero). -/
def parityPath {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (Q : Finset (Sym2 (Fin n)))
    (t : ℝ) : ℕ → Bool → Fin n → Fin n → ℝ
  | 0, p, x, y => if decide ((mask τ Q).Adj x y) = p then markedStep G τ t x y else 0
  | k+1, p, x, y => ∑ z, markedStep G τ t x z *
      parityPath G τ Q t k (if (mask τ Q).Adj x z then !p else p) z y

lemma oddE_twist_one {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (x y) :
    oddE (twist G τ Q) τ 1 x y = if (mask τ Q).Adj x y then -oddE G τ 1 x y else oddE G τ 1 x y := by
  change ∀ x, τ (τ x) = x at ht
  simp only [oddE, walkEntry, pow_one, adjMatrix_apply, twist_adj G τ ht ha Q hQ, mask_right τ Q ht, ht]
  by_cases h : (mask τ Q).Adj x y <;> simp only [h, ite_true, ite_false]; ring

lemma parityPath_spec {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (k x y) :
    let P := parityPath G τ Q 1 k
    oddE G τ (k+1) x y = P false x y + P true x y ∧
      oddE (twist G τ Q) τ (k+1) x y = P false x y - P true x y := by
  dsimp only
  have step (u v) : markedStep G τ 1 u v = oddE G τ 1 u v := by simp [markedStep]
  induction k generalizing x y with
  | zero =>
    rw [zero_add, oddE_twist_one G τ ht ha Q hQ]; by_cases h : (mask τ Q).Adj x y <;>
      simp [parityPath, h, step]
  | succ k ih =>
    rw [oddE_succ G τ ht ha, oddE_succ _ τ ht (twist_auto G τ ht ha Q)]
    simp only [parityPath, step, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    constructor <;> apply Finset.sum_congr rfl <;> intro z _
    · rw [(ih z y).1]; by_cases h : (mask τ Q).Adj x z <;> simp [h] <;> ring
    · rw [(ih z y).2, oddE_twist_one G τ ht ha Q hQ]; by_cases h : (mask τ Q).Adj x z <;>
        simp [h] <;> ring

/-- Exactly one of the two signed branches has odd Q-parity. `i,j` count INTERNAL
vertices, `r` is the LENGTH of the unsigned branch. `t=1` includes all inner-edge
terms; `t=0` counts the part with no inner steps on either signed branch. -/
def mixed {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (Q : Finset (Sym2 (Fin n)))
    (t : ℝ) (i j r : ℕ) : ℝ := ∑ x, ∑ y, evenE G τ r x y *
      (parityPath G τ Q t i false x y * parityPath G τ Q t j true x y +
       parityPath G τ Q t i true x y * parityPath G τ Q t j false x y)

theorem sector_eq_mixed {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (i j r) :
    sector G (twist G τ Q) τ (i+1) (j+1) r = -2 * mixed G τ Q 1 i j r := by
  simp only [sector, mixed, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  obtain ⟨hi,hi'⟩ := parityPath_spec G τ ht ha Q hQ i x y
  obtain ⟨hj,hj'⟩ := parityPath_spec G τ ht ha Q hQ j x y
  rw [hi,hi',hj,hj']; ring

/-- Direct attempt on the candidate: identify a contributing pair of opposite-parity
branches, before shortest-cycle extraction. This diagnostic intentionally leaves the goal open. -/
example : LeadingSectorVanishing := by
  intro n hn G τ ht hfree ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm
  rw [sector_eq_mixed G τ ht ha Q hQ (E.length+1) (F.length+1) m]
  by_contra hnz
  have hnz' : mixed G τ Q 1 (E.length+1) (F.length+1) m ≠ 0 := by
    intro h; exact hnz (by rw [h, mul_zero])
  unfold mixed at hnz'
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz'
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hfreeWeight := left_ne_zero_of_mul hy
  have hopposite := right_ne_zero_of_mul hy
  -- Minimality and exhaustiveness are for cycles, not recursive signed walk sums.

end
end B2Window
