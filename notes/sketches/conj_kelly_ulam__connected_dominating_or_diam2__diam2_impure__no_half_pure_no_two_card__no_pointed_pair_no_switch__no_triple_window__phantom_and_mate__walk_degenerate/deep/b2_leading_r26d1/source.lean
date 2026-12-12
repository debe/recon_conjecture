import Mathlib
import Recon.Checked.L_kelly_hom_count
import Recon.Checked.L_found_matching_twist_normal_form

/- Canonical definitions and twist helpers from the r25d3 reviewer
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

lemma oddE_twist_one {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (x y) :
    oddE (twist G τ Q) τ 1 x y = if (mask τ Q).Adj x y then -oddE G τ 1 x y else oddE G τ 1 x y := by
  change ∀ x, τ (τ x) = x at ht
  simp only [oddE, walkEntry, pow_one, adjMatrix_apply, twist_adj G τ ht ha Q hQ, mask_right τ Q ht, ht]
  by_cases h : (mask τ Q).Adj x y <;> simp only [h, ite_true, ite_false]; ring

-- Even-power comparison, copied from the r25d3 source.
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

end
end B2Window

namespace B2Leading
open SimpleGraph B2Window Classical
noncomputable section

/-- Count marked traversals with multiplicity. For a cycle this is the marked edge-set size. -/
def traversals {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V} {x y : V}
    (p : M.Walk x y) : ℕ := p.edges.countP (fun e => e ∈ Q)

lemma traversals_append {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V}
    {x y z : V} (p : M.Walk x y) (q : M.Walk y z) :
    traversals Q (p.append q) = traversals Q p + traversals Q q := by
  simp [traversals]

lemma traversals_reverse {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V}
    {x y : V} (p : M.Walk x y) : traversals Q p.reverse = traversals Q p := by
  simp [traversals]

lemma traversals_cycle {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V}
    {x : V} {p : M.Walk x x} (hp : p.IsCycle) : traversals Q p = (p.edges.toFinset ∩ Q).card := by
  have h := List.Nodup.card_eq_countP (P := fun e => e ∈ Q) hp.isTrail.edges_nodup
  simpa only [Finset.filter_mem_eq_inter, traversals] using h.symm

/-- A non-path contains a positive-length closed stretch that can be cut out. -/
lemma cut_repetition {V : Type*} {M : SimpleGraph V} {x y : V} (p : M.Walk x y) (h : ¬ p.IsPath) :
    ∃ (u : V) (l : M.Walk x u) (c : M.Walk u u) (r : M.Walk u y),
      0 < c.length ∧ p = l.append (c.append r) := by
  induction p with
  | nil => simp at h
  | @cons a b z hab q ih =>
    by_cases hm : a ∈ q.support
    · obtain ⟨l,r,he⟩ := Walk.mem_support_iff_exists_append.mp hm
      refine ⟨a,.nil,.cons hab l,r,by simp,?_⟩
      rw [he]; rfl
    · obtain ⟨u,l,c,r,hc,he⟩ := ih (fun hp => h ((Walk.cons_isPath_iff ..).mpr ⟨hp,hm⟩))
      exact ⟨u,.cons hab l,c,r,hc,by rw [he]; rfl⟩

lemma not_odd_two {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V}
    {x : V} (p : M.Walk x x) (h : p.length ≤ 2) : ¬ Odd (traversals Q p) := by
  cases p with
  | nil => simp [traversals]
  | @cons _ y _ hxy q =>
    cases q with
    | nil => exact False.elim (hxy.ne rfl)
    | @cons _ z _ hyz r =>
      have hr : r.length = 0 := by simp only [Walk.length_cons] at h; omega
      have he := r.eq_of_length_eq_zero hr
      subst z
      have he : r = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hr)
      subst r
      rw [traversals, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil, Sym2.eq_swap (a := y) (b := x)]
      by_cases he : s(x,y) ∈ Q <;> simp [he]

/-- If an odd closed walk is not a cycle, splitting a vertex repetition yields
an odd closed walk of strictly smaller length (not necessarily at the same vertex). -/
lemma shorter_odd {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V}
    {x : V} (p : M.Walk x x) (ho : Odd (traversals Q p)) (hn : ¬ p.IsCycle) :
    ∃ (v : V) (b : M.Walk v v), b.length < p.length ∧ Odd (traversals Q b) := by
  have hthree : 3 ≤ p.length := by by_contra! h; exact not_odd_two Q p (by omega) ho
  cases p with
  | nil => simp at hthree
  | @cons x y _ hxy q =>
    have hnp : ¬ q.IsPath := by
      intro hp
      exact hn (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp,hthree⟩)
    obtain ⟨u,l,c,r,hc,h⟩ := cut_repetition q hnp
    subst q
    have hl : (Walk.cons hxy (l.append r)).length < (Walk.cons hxy (l.append (c.append r))).length := by
      simp; omega
    have hs : c.length < (Walk.cons hxy (l.append (c.append r))).length := by simp; omega
    have he : traversals Q (Walk.cons hxy (l.append (c.append r))) =
        traversals Q (Walk.cons hxy (l.append r)) + traversals Q c := by
      simp [traversals, List.countP_cons]; omega
    rw [he, Nat.odd_iff] at ho
    by_cases hco : Odd (traversals Q c)
    · exact ⟨u,c,hs,hco⟩
    · exact ⟨x,.cons hxy (l.append r),hl,by rw [Nat.odd_iff] at *; omega⟩

lemma odd_cycle_le {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V}
    {x : V} (p : M.Walk x x) (ho : Odd (traversals Q p)) :
    ∃ (v : V) (z : M.Walk v v), z.IsCycle ∧ Odd (z.edges.toFinset ∩ Q).card ∧ z.length ≤ p.length := by
  by_cases hp : p.IsCycle
  · exact ⟨x,p,hp,traversals_cycle Q hp ▸ ho,le_rfl⟩
  · obtain ⟨v,b,hl,hb⟩ := shorter_odd Q p ho hp
    obtain ⟨u,z,hz,hq,hlen⟩ := odd_cycle_le Q b hb
    exact ⟨u,z,hz,hq,hlen.trans hl.le⟩
termination_by p.length

/-- At the girth bound no deletion of a closed stretch was possible. -/
lemma shortest_odd {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) {M : SimpleGraph V}
    (L : ℕ) (hmin : ∀ (v : V) (z : M.Walk v v), z.IsCycle → Odd (z.edges.toFinset ∩ Q).card → L ≤ z.length)
    {v : V} (p : M.Walk v v) (hp : Odd (traversals Q p)) (hl : p.length ≤ L) :
    p.IsCycle ∧ p.length = L := by
  have bnd {u : V} (w : M.Walk u u) (h : Odd (traversals Q w)) : L ≤ w.length := by
    obtain ⟨i,z,hz,hq,he⟩ := odd_cycle_le Q w h
    exact (hmin i z hz hq).trans he
  refine ⟨?_, hl.antisymm (bnd p hp)⟩
  by_contra hn
  obtain ⟨u,w,hw,hq⟩ := shorter_odd Q p hp hn
  have := bnd w hq
  omega

/-- Lower sheet representatives; no fixed points in the target. -/
abbrev Low {n : ℕ} (τ : Equiv.Perm (Fin n)) := {x : Fin n // x < τ x}

lemma sum_on_sheets {n : ℕ} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (g : Fin n → ℝ) (hg : ∀ x, g (τ x) = g x) :
    ∑ x, g x = 2 * ∑ x : Low τ, g x := by
  let lift := fun a : Low τ × Bool => if a.2 then τ (a.1 : Fin n) else (a.1 : Fin n)
  have bi : Function.Bijective lift := by
    constructor
    · rintro ⟨i,s⟩ ⟨j,t⟩ he
      have hi := i.prop
      have hj := j.prop
      cases s <;> cases t <;> simp only [lift, Bool.false_eq_true, ite_false, ite_true] at he
      · exact Prod.ext (Subtype.ext he) rfl
      · have he' : τ (i : Fin n) = (j : Fin n) := (congrArg τ he).trans (ht _)
        order
      · have he' : (i : Fin n) = τ (j : Fin n) := (ht _).symm.trans (congrArg τ he)
        order
      · exact Prod.ext (Subtype.ext (τ.injective he)) rfl
    · intro x
      by_cases h : x < τ x
      · exact ⟨(⟨x,h⟩,false),rfl⟩
      · exact ⟨(⟨τ x,by rw [ht]; exact lt_of_le_of_ne (le_of_not_gt h) (hf x)⟩,true), ht x⟩
  let e := Equiv.ofBijective lift bi
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  change (∑ b : Bool, g (lift (x,b))) = _
  simp [lift, hg, two_mul]

lemma odd_right {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (k x y) : oddE G τ k x (τ y) = - oddE G τ k x y := by
  simp only [oddE,ht y]; ring

lemma odd_left {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (k x y) : oddE G τ k (τ x) y = - oddE G τ k x y := by
  have h := walkEntry_invariant G τ ha k x (τ y)
  rw [ht] at h
  simp only [oddE,h,walkEntry_invariant G τ ha]; ring

lemma even_right {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (k x y) : evenE G τ k x (τ y) = evenE G τ k x y := by simp only [evenE,ht y]; ring

lemma even_left {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (k x y) : evenE G τ k (τ x) y = evenE G τ k x y := by
  have h := walkEntry_invariant G τ ha k x (τ y)
  rw [ht] at h
  simp only [evenE,h,walkEntry_invariant G τ ha]; ring

-- Aligned diagonal and Gram helpers from the r25d3 source (lines 233-314).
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

/-- A signed step on the representatives. The diagonal is included. -/
def J {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (x y : Low τ) : ℝ :=
  2 * oddE G τ 1 x y

/-- Product along the chain with the listed interior labels. -/
def along {V : Type*} (g : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], y => g x y
  | z :: zs, y => g x z * along g z zs y

lemma rep_expansion {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (k : ℕ) (x y : Low τ) : 2 * oddE G τ (k+1) x y =
       ∑ u : Fin k → Low τ, along (J G τ) x (List.ofFn u) y := by
  induction k generalizing x with
  | zero => simp [along,J]
  | succ k ih =>
    rw [oddE_succ G τ ht ha]
    rw [sum_on_sheets τ ht hf _ (fun z => by rw [odd_right G τ ht, odd_left G τ ht ha]; ring)]
    let c := Fin.consEquiv (fun _ : Fin (k+1) => Low τ)
    rw [← Equiv.sum_comp c (fun u => along (J G τ) x (List.ofFn u) y), Fintype.sum_prod_type]
    simp only [c, Fin.consEquiv_apply, List.ofFn_cons, along, ← Finset.mul_sum, ← ih]
    simp only [J, Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring

/-- The ordered list of undirected representative edges, before dropping diagonal steps. -/
def keys {n} {τ : Equiv.Perm (Fin n)} (x : Low τ) : List (Low τ) → Low τ → List (Sym2 (Fin n))
  | [], y => [s((x:Fin n),(y:Fin n))]
  | z::zs, y => s((x:Fin n),(z:Fin n)) :: keys z zs y

lemma keys_length {n} {τ : Equiv.Perm (Fin n)} (x y : Low τ) (u : List (Low τ)) :
    (keys x u y).length = u.length + 1 := by induction u generalizing x <;> simp [keys, *]

def markedCount {V : Type*} [DecidableEq V] (Q : Finset (Sym2 V)) (l : List (Sym2 V)) : ℕ :=
  l.countP (fun e => e ∈ Q)

lemma mask_low {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (x y : Low τ) :
    (mask τ Q).Adj (x : Fin n) (y : Fin n) ↔ s((x:Fin n),(y:Fin n)) ∈ Q := by
  simp only [mask,comap_adj,min_eq_left x.2.le,min_eq_left y.2.le,fromEdgeSet_adj,Finset.mem_coe]
  exact ⟨And.left,fun h => ⟨h,(show (matching G τ).Adj (x:Fin n) (y:Fin n) from hQ h).ne⟩⟩

lemma along_twist {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (x y : Low τ) (u : List (Low τ)) : along (J (twist G τ Q) τ) x u y =
      (-1 : ℝ) ^ markedCount Q (keys x u y) * along (J G τ) x u y := by
  have step (i j : Low τ) : J (twist G τ Q) τ i j =
      (if s((i:Fin n),(j:Fin n)) ∈ Q then -1 else 1) * J G τ i j := by
    simp only [J,oddE_twist_one G τ ht ha Q hQ,mask_low G τ Q hQ]
    split_ifs <;> ring
  induction u generalizing x with
  | nil => by_cases he : s((x:Fin n),(y:Fin n)) ∈ Q <;> simp [along,keys,step,markedCount,he]
  | cons z zs ih =>
    simp only [along,keys,step,ih,markedCount,List.countP_cons]
    by_cases he : s((x:Fin n),(z:Fin n)) ∈ Q <;> simp [he,pow_succ] <;> ring

lemma matching_of_J_ne {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (x y : Low τ) (hxy : (x:Fin n) ≠ y) (hj : J G τ x y ≠ 0) :
    (matching G τ).Adj (x:Fin n) (y:Fin n) := by
  refine ⟨hxy,Or.inl ⟨x.2,y.2,?_⟩⟩
  intro he
  exact hj (by simp [J,oddE,walkEntry,adjMatrix_apply,he])

/-- The projection keeps every off-diagonal step of a nonzero signed word, in order,
and discards only diagonal steps. No girth hypothesis is needed to do this. -/
lemma project_word {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (x y : Low τ)
    (u : List (Low τ)) (hw : along (J G τ) x u y ≠ 0) :
    ∃ p : (matching G τ).Walk (x:Fin n) (y:Fin n),
      p.edges = (keys x u y).filter (fun e => !decide e.IsDiag) := by
  induction u generalizing x with
  | nil =>
    by_cases h : x = y
    · subst y; exact ⟨.nil,by simp [keys,Sym2.mk_isDiag_iff]⟩
    · have h' : (x:Fin n) ≠ y := fun he => h (Subtype.ext he)
      exact ⟨.cons (matching_of_J_ne G τ x y h' hw) .nil,by simp [keys,Sym2.mk_isDiag_iff,h']⟩
  | cons z zs ih =>
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hw
    obtain ⟨p,hp⟩ := ih z h2
    by_cases h : x = z
    · subst x; exact ⟨p,by simpa [keys,Sym2.mk_isDiag_iff] using hp⟩
    · have h' : (x:Fin n) ≠ z := fun he => h (Subtype.ext he)
      exact ⟨.cons (matching_of_J_ne G τ x z h' h1) p,by simp [keys,Sym2.mk_isDiag_iff,h',hp]⟩

lemma count_nondiag {n} {M : SimpleGraph (Fin n)} {Q : Finset (Sym2 (Fin n))}
    (hQ : (Q : Set _) ⊆ M.edgeSet) (l : List (Sym2 (Fin n))) :
    markedCount Q (l.filter (fun e => !decide e.IsDiag)) = markedCount Q l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases hd : e.IsDiag
    · have hn : e ∉ Q := fun he => M.not_isDiag_of_mem_edgeSet (hQ he) hd
      simp [hd,markedCount,hn] at ih ⊢; exact ih
    · simp [hd,markedCount,List.countP_cons] at ih ⊢; rw [ih]

/-- For an actual matching edge this is its signed transfer on the lower sheets. -/
def edgeSign {n} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ G.edgeSet then 1 else -1

lemma J_of_matching {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (x y : Low τ) (hm : (matching G τ).Adj (x:Fin n) (y:Fin n)) :
    J G τ x y = edgeSign G s((x:Fin n),(y:Fin n)) := by
  have hn : ¬ (G.Adj (x:Fin n) (y:Fin n) ↔ G.Adj x (τ y)) := by
    rcases hm.2 with h|h
    · exact h.2.2
    · intro he; apply h.2.2
      have flip := ha (x:Fin n) (τ y)
      rw [ht] at flip
      simpa only [adj_comm (u := (y:Fin n)) (v := (x:Fin n)),adj_comm (u := (y:Fin n)) (v := τ x),flip] using he
  simp only [J,oddE,walkEntry,pow_one,adjMatrix_apply,edgeSign,mem_edgeSet]
  by_cases h : G.Adj (x:Fin n) (y:Fin n)
  · have h' : ¬ G.Adj (x:Fin n) (τ y) := fun h' => hn ⟨fun _ => h',fun _ => h⟩
    norm_num [h,h']
  · have h' : G.Adj (x:Fin n) (τ y) := by tauto
    norm_num [h,h']

lemma along_matching {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (x y : Low τ) (u : List (Low τ)) (hs : ∀ e ∈ keys x u y, e ∈ (matching G τ).edgeSet) :
    along (J G τ) x u y = ((keys x u y).map (edgeSign G)).prod := by
  induction u generalizing x with
  | nil => simpa [along,keys] using J_of_matching G τ ht ha x y (hs s((x:Fin n),(y:Fin n)) (by simp [keys]))
  | cons z zs ih =>
    simp only [along,keys,List.map_cons,List.prod_cons]
    rw [J_of_matching G τ ht ha x z (hs s((x:Fin n),(z:Fin n)) (by simp [keys])),ih z (fun _ he => hs _ (List.mem_cons_of_mem _ he))]

/-- The two arms are now oriented consecutively, from `x` to `y` and back. -/
def roundKeys {n} {τ : Equiv.Perm (Fin n)} (x y : Low τ) (u v : List (Low τ)) :=
  keys x u y ++ keys y v x

/-- Actual extraction from a nonzero opposite-parity pair, including the split vertex.
At or below the shortest length no diagonal traversal or vertex repetition survives. -/
theorem extract_pair {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (L : ℕ)
    (hmin : ∀ a (p : (matching G τ).Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → L ≤ p.length)
    (x y : Low τ) (u v : List (Low τ)) (hlen : (roundKeys x y u v).length ≤ L)
    (ho : Odd (markedCount Q (roundKeys x y u v)))
    (hg : along (J G τ) x u y * along (J G τ) y v x ≠ 0) :
    ∃ z : (matching G τ).Walk (x:Fin n) (x:Fin n), z.IsCycle ∧ z.length = L ∧
      z.edges = roundKeys x y u v ∧ z.getVert (u.length+1) = y := by
  obtain ⟨p,hp⟩ := project_word G τ x y u (left_ne_zero_of_mul hg)
  obtain ⟨q,hq⟩ := project_word G τ y x v (right_ne_zero_of_mul hg)
  let z := p.append q
  have hz : z.edges = (roundKeys x y u v).filter (fun e => !decide e.IsDiag) := by
    simp only [z,roundKeys,Walk.edges_append,hp,hq,List.filter_append]
  have sub : z.edges.Sublist (roundKeys x y u v) := hz ▸ List.filter_sublist
  have lb : z.length ≤ L := (z.length_edges ▸ sub.length_le).trans hlen
  have hpq : Odd (traversals Q z) := by
    change Odd (markedCount Q z.edges)
    rwa [hz,count_nondiag hQ]
  obtain ⟨hc,he⟩ := shortest_odd Q L hmin z hpq lb
  have hz' : z.edges = roundKeys x y u v := sub.eq_of_length_le (by rw [Walk.length_edges,he]; exact hlen)
  have bound₁ : p.length ≤ u.length+1 := by
    rw [← Walk.length_edges,hp,← keys_length x y u]; exact List.filter_sublist.length_le
  have bound₂ : q.length ≤ v.length+1 := by
    rw [← Walk.length_edges,hq,← keys_length y x v]; exact List.filter_sublist.length_le
  have hl := congrArg List.length hz'
  simp only [z,Walk.length_edges,Walk.length_append,roundKeys,List.length_append,keys_length] at hl
  exact ⟨z,hc,he,hz',by rw [show u.length+1 = p.length by omega]; simp [z,Walk.getVert_append]⟩

/-- This predicate on edge sets has no orientation or rooting multiplicities. -/
def cyclePool {n} (M : SimpleGraph (Fin n)) (Q : Finset (Sym2 (Fin n))) (L : ℕ) :=
  Finset.univ.filter (fun S : Finset (Sym2 (Fin n)) => ∃ a : Fin n, ∃ z : M.Walk a a,
    z.IsCycle ∧ z.length = L ∧ z.edges.toFinset = S ∧ Odd (S ∩ Q).card)

lemma mem_cyclePool {n} (M : SimpleGraph (Fin n)) (Q : Finset (Sym2 (Fin n))) (L : ℕ) (S) :
    S ∈ cyclePool M Q L ↔ ∃ a : Fin n, ∃ z : M.Walk a a,
    z.IsCycle ∧ z.length = L ∧ z.edges.toFinset = S ∧ Odd (S ∩ Q).card := by simp [cyclePool]

def signSet {n} (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n))) : ℝ := S.prod (edgeSign G)

/-- No walk weight remains in the coefficient. At the shortest degree a rooted pair
contributes either zero or minus twice the sign of its simple cycle's edge set. -/
theorem word_slice {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (L : ℕ)
    (hmin : ∀ a (p : (matching G τ).Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → L ≤ p.length)
    (x y : Low τ) (u v : List (Low τ)) (hlen : (roundKeys x y u v).length = L) :
    let l := roundKeys x y u v
    along (J (twist G τ Q) τ) x u y * along (J (twist G τ Q) τ) y v x -
      along (J G τ) x u y * along (J G τ) y v x =
      if l.toFinset ∈ cyclePool (matching G τ) Q L then -2 * signSet G l.toFinset else 0 := by
  let l := roundKeys x y u v
  let g := along (J G τ) x u y * along (J G τ) y v x
  have hi : along (J (twist G τ Q) τ) x u y * along (J (twist G τ Q) τ) y v x =
      (-1:ℝ) ^ markedCount Q l * g := by
    simp only [along_twist G τ ht ha Q hQ,l,roundKeys,markedCount,List.countP_append,pow_add,g]; ring
  dsimp only
  rw [hi]; change _ * g - g = if l.toFinset ∈ _ then -2 * signSet G l.toFinset else 0
  by_cases hm : l.toFinset ∈ cyclePool (matching G τ) Q L
  · rw [ite_eq_left hm]
    obtain ⟨a,z,hc,hz,he,hodd⟩ := (mem_cyclePool ..).mp hm
    have hl : l.Nodup := by
      apply List.nodup_iff_length_dedup_eq.mpr
      rw [← List.card_toFinset,← he,List.toFinset_card_of_nodup hc.isTrail.edges_nodup,Walk.length_edges,hz]
      exact hlen.symm
    have ho : Odd (markedCount Q l) := by
      simpa only [markedCount,← hl.card_eq_countP (P := fun e => e ∈ Q),Finset.filter_mem_eq_inter] using hodd
    have hs (e) (h : e ∈ l) : e ∈ (matching G τ).edgeSet := by
      apply z.edges_subset_edgeSet
      apply List.mem_toFinset.mp
      rw [he]; exact List.mem_toFinset.mpr h
    have hprod : g = signSet G l.toFinset := by
      rw [signSet,List.prod_toFinset _ hl]
      simp only [l,roundKeys,List.map_append,List.prod_append,g]
      rw [along_matching G τ ht ha x y u (fun e he => hs e (List.mem_append_left _ he)),
        along_matching G τ ht ha y x v (fun e he => hs e (List.mem_append_right _ he))]
    rw [ho.neg_one_pow,hprod]; ring
  · rw [ite_eq_right hm]
    by_cases hz : g = 0
    · rw [hz]; ring
    · have hnot : ¬ Odd (markedCount Q l) := by
        intro ho
        obtain ⟨z,hc,hL,he,_⟩ := extract_pair G τ Q hQ L hmin x y u v hlen.le ho hz
        apply hm; apply (mem_cyclePool ..).mpr
        refine ⟨x,z,hc,hL,congrArg List.toFinset he,?_⟩
        rw [← congrArg List.toFinset he,← traversals_cycle Q hc]
        simpa only [traversals,he,markedCount,l] using ho
      rw [(Nat.not_odd_iff_even.mp hnot).neg_one_pow]; ring

/-- A label counts once per ordered pair of interior words with these endpoints, not
once per vertex set. The edge-set test will be used only for a simple cycle of the
full combined length. Its cardinal counts rooted, oriented choices of both arms. -/
abbrev InteriorPair {n} (τ : Equiv.Perm (Fin n)) (i j : ℕ) := (Fin i → Low τ) × (Fin j → Low τ)

def tag {n i j} {τ : Equiv.Perm (Fin n)} (x y : Low τ) (p : InteriorPair τ i j) :=
  (roundKeys x y (List.ofFn p.1) (List.ofFn p.2)).toFinset

def slotCount {n} (τ : Equiv.Perm (Fin n)) (S : Finset (Sym2 (Fin n)))
    (i j : ℕ) (x y : Low τ) : ℕ := (Finset.univ.filter (fun p : InteriorPair τ i j => tag x y p = S)).card

lemma group_tags {I A : Type*} [Fintype I] [DecidableEq A] (T : I → A) (s : Finset A) (v : A → ℝ) :
    (∑ i, if T i ∈ s then v (T i) else 0) =
      ∑ a ∈ s, v a * ((Finset.univ.filter (fun i : I => T i = a)).card : ℝ) := by
  calc
    _ = ∑ i, ∑ a ∈ s, if a = T i then v a else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      have h (i : I) : (if a = T i then v a else 0) = v a * (if T i = a then 1 else 0) := by
        by_cases he : T i = a
        · simp [he]
        · simp [he,Ne.symm he]
      simp only [h,← Finset.mul_sum,Finset.sum_boole]

lemma arm_product {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (i j : ℕ) (x y : Low τ) :
    (2 * oddE G τ (i+1) x y) * (2 * oddE G τ (j+1) x y) = ∑ p : InteriorPair τ i j,
      along (J G τ) x (List.ofFn p.1) y * along (J G τ) y (List.ofFn p.2) x := by
  rw [← oddE_symm G τ ht ha (j+1) x y,rep_expansion G τ ht hf ha i x y,rep_expansion G τ ht hf ha j y x]
  simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The factor 4 here is on a *fixed pair* of lower representatives. -/
theorem leading_entries {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (i j : ℕ)
    (hmin : ∀ a (p : (matching G τ).Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → i+j+2 ≤ p.length)
    (x y : Low τ) :
    let K := twist G τ Q
    4 * (oddE K τ (i+1) x y * oddE K τ (j+1) x y - oddE G τ (i+1) x y * oddE G τ (j+1) x y) =
      -2 * ∑ S ∈ cyclePool (matching G τ) Q (i+j+2), signSet G S * (slotCount τ S i j x y : ℝ) := by
  dsimp only
  let K := twist G τ Q
  have hK := twist_auto G τ ht ha Q
  let pool := cyclePool (matching G τ) Q (i+j+2)
  calc
    _ = (2 * oddE K τ (i+1) x y) * (2 * oddE K τ (j+1) x y) -
        (2 * oddE G τ (i+1) x y) * (2 * oddE G τ (j+1) x y) := by dsimp only [K]; ring
    _ = ∑ p : InteriorPair τ i j, if tag x y p ∈ pool then -2 * signSet G (tag x y p) else 0 := by
      rw [arm_product K τ ht hf hK,arm_product G τ ht hf ha,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _
      exact word_slice G τ ht ha Q hQ _ hmin x y _ _ (by simp [roundKeys,keys_length]; omega)
    _ = _ := by
      rw [group_tags (tag (i := i) (j := j) x y) pool (fun S => -2 * signSet G S)]
      simp only [slotCount,pool,Finset.mul_sum,mul_assoc]

lemma endpoint_sheets {n} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x)
    (w : Fin n → Fin n → ℝ) (hx : ∀ x y, w (τ x) y = w x y) (hy : ∀ x y, w x (τ y) = w x y) :
    (∑ x, ∑ y, w x y) = ∑ p : Low τ × Low τ, 4 * w p.1 p.2 := by
  rw [Fintype.sum_prod_type,sum_on_sheets τ ht hf _ (fun x => by simp only [hx]),Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [sum_on_sheets τ ht hf _ (hy x)]
  simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring

/-- Unsigned free-arm weight of all rooted, oriented placements of the two cuts on S.
Both endpoints range over the lower sheets, including vertices on the connectors. -/
def chordMass {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (S : Finset (Sym2 (Fin n))) (i j m : ℕ) : ℝ :=
  ∑ p : Low τ × Low τ, evenE G τ m p.1 p.2 * (slotCount τ S i j p.1 p.2 : ℝ)

/-- No longer odd cycle or within-orbit signed step contributes to this formula.
The even free arm is unchanged and unpruned at every length. -/
theorem sector_slice {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (i j m : ℕ)
    (hmin : ∀ a (p : (matching G τ).Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → i+j+2 ≤ p.length) :
    sector G (twist G τ Q) τ (i+1) (j+1) m =
      -2 * ∑ S ∈ cyclePool (matching G τ) Q (i+j+2), signSet G S * chordMass G τ S i j m := by
  let K := twist G τ Q
  have hK := twist_auto G τ ht ha Q
  let w (x y : Fin n) := evenE G τ m x y *
    (oddE K τ (i+1) x y * oddE K τ (j+1) x y - oddE G τ (i+1) x y * oddE G τ (j+1) x y)
  have hx (x y) : w (τ x) y = w x y := by simp only [w,even_left G τ ht ha,odd_left G τ ht ha,odd_left K τ ht hK,neg_mul_neg]
  have hy (x y) : w x (τ y) = w x y := by simp only [w,even_right G τ ht,odd_right G τ ht,odd_right K τ ht,neg_mul_neg]
  change (∑ x, ∑ y, w x y) = _
  rw [endpoint_sheets τ ht hf w hx hy]
  let pool := cyclePool (matching G τ) Q (i+j+2)
  calc
    _ = ∑ p : Low τ × Low τ, evenE G τ m p.1 p.2 *
          (-2 * ∑ S ∈ pool, signSet G S * (slotCount τ S i j p.1 p.2 : ℝ)) := by
      apply Finset.sum_congr rfl; intro p _
      dsimp only [w,K]; rw [mul_left_comm 4,leading_entries G τ ht hf ha Q hQ i j hmin]
    _ = _ := by
      simp only [chordMass,Finset.mul_sum,pool]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro S _
      apply Finset.sum_congr rfl; intro p _; ring

lemma sign_cases {n} (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n))) :
    signSet G S = 1 ∨ signSet G S = -1 := by
  unfold signSet
  induction S using Finset.induction_on with
  | empty => simp
  | insert e s he ih =>
    rw [Finset.prod_insert he]
    rcases ih with h | h <;> rw [h] <;> by_cases he' : e ∈ G.edgeSet <;> simp [edgeSign,he']

/-- The two sums retain the positive and the negative cycle edge sets separately. -/
def side {n} (G : SimpleGraph (Fin n)) (pool : Finset (Finset (Sym2 (Fin n)))) (b : Bool) :=
  pool.filter (fun S => signSet G S = if b then 1 else -1)

lemma sign_split {n} (G : SimpleGraph (Fin n)) (pool : Finset (Finset (Sym2 (Fin n)))) (f : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ S ∈ pool, signSet G S * f S = ∑ S ∈ side G pool true, f S - ∑ S ∈ side G pool false, f S := by
  simp only [side,Bool.false_eq_true,ite_true,ite_false,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro S _
  rcases sign_cases G S with h | h <;> norm_num [h]

lemma pool_eq_windings {n} (M : SimpleGraph (Fin n)) (Q : Finset (Sym2 (Fin n))) (L : ℕ) {u : Fin n}
    (W : Bool → Bool → M.Walk u u) (hl : ∀ s t, (W s t).length = L) (hc : ∀ s t, (W s t).IsCycle)
    (ho : ∀ s t, Odd ((W s t).edges.toFinset ∩ Q).card)
    (hexh : ∀ a (p : M.Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → p.length = L →
       ∃ s t, p.edges.toFinset = (W s t).edges.toFinset) :
    cyclePool M Q L = Finset.univ.image (fun st : Bool × Bool => (W st.1 st.2).edges.toFinset) := by
  ext S; rw [mem_cyclePool]
  constructor
  · rintro ⟨a,p,hp,hL,rfl,hq⟩
    obtain ⟨s,t,he⟩ := hexh a p hp hq hL
    exact Finset.mem_image.mpr ⟨(s,t),Finset.mem_univ _,he.symm⟩
  · intro hm
    obtain ⟨⟨s,t⟩,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨u,W s t,hc s t,hl s t,rfl,ho s t⟩

/-- With the root fixed but the other endpoint unweighted, aligned cards give equal
counts of positive and negative placements. For the weighted identity both endpoints matter. -/
theorem rooted_slot_balance {n} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist G τ Q) v)) (i j : ℕ)
    (hmin : ∀ a (p : (matching G τ).Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → i+j+2 ≤ p.length)
    (x : Low τ) :
    let pool := cyclePool (matching G τ) Q (i+j+2)
    ∑ S ∈ side G pool true, ∑ y : Low τ, slotCount τ S i j x y =
      ∑ S ∈ side G pool false, ∑ y : Low τ, slotCount τ S i j x y := by
  let K := twist G τ Q
  let D := imbalance G K τ (i+1) (j+1) x
  let pool := cyclePool (matching G τ) Q (i+j+2)
  have rows : ∑ y, D y = 0 := aligned_imbalance_rows hn G τ ht ha Q hQ hc _ _ x
  have hy (y) : D (τ y) = D y := by simp only [D,imbalance,odd_right G τ ht,odd_right K τ ht,neg_mul_neg]
  rw [sum_on_sheets τ ht hf D hy] at rows
  have zero : ∑ y : Low τ, 4 * D y = 0 := by rw [← Finset.mul_sum]; linarith
  calc
    _ = _ := by
      apply Nat.cast_injective (R := ℝ)
      simp only [Nat.cast_sum]
      apply sub_eq_zero.mp
      rw [← sign_split,show (∑ S ∈ pool, signSet G S * ∑ y : Low τ, (slotCount τ S i j x y : ℝ)) =
        ∑ y : Low τ, ∑ S ∈ pool, signSet G S * (slotCount τ S i j x y : ℝ) by simp only [Finset.mul_sum]; rw [Finset.sum_comm]]
      have entry (y : Low τ) : 4 * D y = -2 * ∑ S ∈ pool, signSet G S * (slotCount τ S i j x y : ℝ) :=
        leading_entries G τ ht hf ha Q hQ i j hmin x y
      simp only [entry,← Finset.mul_sum] at zero; linarith

lemma chordMass_nonneg {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (S) (i j m : ℕ) :
    0 ≤ chordMass G τ S i j m := by
  have hw (k : ℕ) (x y : Fin n) : 0 ≤ walkEntry G k x y := by
    induction k generalizing x with
    | zero => simp [walkEntry,Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      simp only [walkEntry,pow_succ',Matrix.mul_apply]
      apply Finset.sum_nonneg; intro z _
      exact mul_nonneg (by rw [adjMatrix_apply]; split <;> norm_num) (ih z)
  apply Finset.sum_nonneg; intro p _
  exact mul_nonneg (div_nonneg (add_nonneg (hw ..) (hw ..)) (by norm_num)) (Nat.cast_nonneg _)

/-- `e,f` here are the connector lengths, not internal signed-arm sizes. -/
def sideMass {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (Q : Finset (Sym2 (Fin n)))
    (e f m : ℕ) (positive : Bool) : ℝ :=
  let U := cyclePool (matching G τ) Q (e+f+4)
  ∑ S ∈ side G U positive, chordMass G τ S (e+1) (f+1) m

/-- The remaining candidate, with unsigned free-arm weights on the two classes of
shortest cycles only. This is a proposition, not evidence that the two masses agree. -/
def WindingMassBalance : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ Q _ _ e f => ∀ m : ℕ, e + 2 < m → f + 2 < m → m ≤ e + f + 2 →
       sideMass G τ Q e f m true = sideMass G τ Q e f m false)

theorem ring_packet :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ G τ Q _ _ e f =>
        let pool := cyclePool (matching G τ) Q (e+f+4)
        pool.card ≤ 4 ∧
          (∀ x : Low τ, ∑ S ∈ side G pool true, ∑ y : Low τ, slotCount τ S (e+1) (f+1) x y =
             ∑ S ∈ side G pool false, ∑ y : Low τ, slotCount τ S (e+1) (f+1) x y) ∧
          ∀ m : ℕ, sector G (twist G τ Q) τ (e+2) (f+2) m =
            -2 * (sideMass G τ Q e f m true - sideMass G τ Q e f m false)) := by
  intro n hn G τ ht hf ha _ rep M T cut Q hQ hc _ u v w z A C E F W hlen hA hC _ _ _ _ hcyc hodd hmin hexh
  let L := E.length + F.length + 4
  have hl (s t : Bool) : (W s t).length = L := by
    cases s <;> cases t <;> simp only [W,Walk.length_append,hA,hC,hlen.1,hlen.2,L] <;> omega
  have hi : E.length+1+(F.length+1)+2 = L := by dsimp [L]; omega
  have hmin' (a) (p : M.Walk a a) (hp : p.IsCycle) (ho : Odd (p.edges.toFinset ∩ Q).card) :
      E.length+1+(F.length+1)+2 ≤ p.length := by simpa only [hi,hl] using hmin a p hp ho
  have hpool : cyclePool M Q L = Finset.univ.image (fun st : Bool × Bool => (W st.1 st.2).edges.toFinset) :=
    pool_eq_windings M Q L W hl hcyc hodd (fun a p hp ho he => hexh a p hp ho (he.trans (hl true true).symm))
  refine ⟨?_,?_,?_⟩
  · change (cyclePool M Q L).card ≤ 4
    rw [hpool]; exact Finset.card_image_le.trans (by decide)
  · intro x
    simpa only [hi,L] using rooted_slot_balance hn G τ ht hf ha Q hQ hc (E.length+1) (F.length+1) hmin' x
  · intro m
    have h := sector_slice G τ ht hf ha Q hQ (E.length+1) (F.length+1) m hmin'
    rw [sign_split] at h
    simpa only [sideMass,hi,L] using h

lemma leading_window_nonempty (e f : ℕ) :
    (∃ m : ℕ, e + 2 < m ∧ f + 2 < m ∧ m ≤ e + f + 2) ↔ 0 < e ∧ 0 < f := by
  constructor
  · rintro ⟨m,ha,hb,hc⟩; omega
  · intro h; exact ⟨e+f+2,by omega,by omega,le_rfl⟩

/-- The equivalence consumes the shortest-layer extraction; neither side is assumed
by the extraction itself. -/
theorem leading_iff_mass : B2Window.LeadingSectorVanishing ↔ WindingMassBalance := by
  constructor <;> intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm <;>
    have he := (ring_packet n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh).2.2 m <;>
    have h := H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm <;>
    linarith

end
end B2Leading

#print axioms B2Leading.odd_cycle_le
#print axioms B2Leading.shortest_odd
#print axioms B2Leading.sum_on_sheets
#print axioms B2Leading.rep_expansion
#print axioms B2Leading.along_twist
#print axioms B2Leading.project_word
#print axioms B2Leading.extract_pair
#print axioms B2Leading.word_slice
#print axioms B2Leading.leading_entries
#print axioms B2Leading.sector_slice
#print axioms B2Leading.pool_eq_windings
#print axioms B2Leading.aligned_diagonal
#print axioms B2Leading.aligned_imbalance_rows
#print axioms B2Leading.rooted_slot_balance
#print axioms B2Leading.chordMass_nonneg
#print axioms B2Leading.ring_packet
#print axioms B2Leading.leading_window_nonempty
#print axioms B2Leading.leading_iff_mass
