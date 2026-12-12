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


/- Copied verbatim from b2_cancel_r25d3.lean:316-504 (opened two-tip test). -/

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

/- ===== r26d2 additions ===== -/


/-- Relabel an edge set by a vertex permutation. -/
def relab {n} (σ : Equiv.Perm (Fin n)) (S : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  S.image (Sym2.map σ)

lemma keys_map {n} {τ : Equiv.Perm (Fin n)} (σ : Equiv.Perm (Fin n)) (σL : Equiv.Perm (Low τ))
    (hσ : ∀ x : Low τ, ((σL x : Low τ) : Fin n) = σ x) (x y : Low τ) (u : List (Low τ)) :
    keys (σL x) (u.map σL) (σL y) = (keys x u y).map (Sym2.map σ) := by
  induction u generalizing x with
  | nil => simp [keys, hσ]
  | cons z zs ih => simp [keys, hσ, ih]

lemma tag_map {n i j} {τ : Equiv.Perm (Fin n)} (σ : Equiv.Perm (Fin n)) (σL : Equiv.Perm (Low τ))
    (hσ : ∀ x : Low τ, ((σL x : Low τ) : Fin n) = σ x) (x y : Low τ) (p : InteriorPair τ i j) :
    tag (σL x) (σL y) ((σL ∘ p.1, σL ∘ p.2) : InteriorPair τ i j) = relab σ (tag x y p) := by
  simp only [tag, roundKeys, relab, ← List.map_ofFn, keys_map σ σL hσ, ← List.map_append]
  ext e; simp [or_and_right, exists_or]

lemma slot_relabel {n} {τ : Equiv.Perm (Fin n)} (σ : Equiv.Perm (Fin n)) (σL : Equiv.Perm (Low τ))
    (hσ : ∀ x : Low τ, ((σL x : Low τ) : Fin n) = σ x) (S : Finset (Sym2 (Fin n))) (i j : ℕ)
    (x y : Low τ) : slotCount τ (relab σ S) i j (σL x) (σL y) = slotCount τ S i j x y := by
  symm
  unfold slotCount
  let e : InteriorPair τ i j → InteriorPair τ i j := fun p => (σL ∘ p.1, σL ∘ p.2)
  have he : Function.Bijective e := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun p => (σL.symm ∘ p.1, σL.symm ∘ p.2), ?_, ?_⟩
    · intro p; ext k <;> simp [e]
    · intro p; ext k <;> simp [e]
  apply Finset.card_bijective e he
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
  rw [tag_map σ σL hσ]
  exact (Finset.image_injective (Sym2.map.injective σ.injective)).eq_iff.symm

lemma key_head {n} {τ : Equiv.Perm (Fin n)} (x y : Low τ) (u : List (Low τ)) :
    ∃ z : Fin n, s((x:Fin n), z) ∈ keys x u y := by
  cases u with
  | nil => exact ⟨y, by simp [keys]⟩
  | cons z zs => exact ⟨z, by simp [keys]⟩

lemma slot_support {n} {τ : Equiv.Perm (Fin n)} (S : Finset (Sym2 (Fin n))) (i j : ℕ) (x y : Low τ)
    (h : slotCount τ S i j x y ≠ 0) :
    (∃ e ∈ S, (x : Fin n) ∈ e) ∧ (∃ e ∈ S, (y : Fin n) ∈ e) := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  have hp' : tag x y p = S := (Finset.mem_filter.mp hp).2
  subst hp'
  obtain ⟨z, hz⟩ := key_head x y (List.ofFn p.1)
  obtain ⟨z', hz'⟩ := key_head y x (List.ofFn p.2)
  exact ⟨⟨_, by simp only [tag, roundKeys, List.mem_toFinset, List.mem_append]; exact Or.inl hz,
      Sym2.mem_mk_left _ _⟩,
    ⟨_, by simp only [tag, roundKeys, List.mem_toFinset, List.mem_append]; exact Or.inr hz',
      Sym2.mem_mk_left _ _⟩⟩

/-- Weighted mass of the rooted, oriented placements on an edge set, for an arbitrary weight. -/
def mass {n} (τ : Equiv.Perm (Fin n)) (w : Low τ → Low τ → ℝ) (S : Finset (Sym2 (Fin n)))
    (i j : ℕ) : ℝ := ∑ p : Low τ × Low τ, w p.1 p.2 * (slotCount τ S i j p.1 p.2 : ℝ)

lemma mass_relabel {n} {τ : Equiv.Perm (Fin n)} (σ : Equiv.Perm (Fin n)) (σL : Equiv.Perm (Low τ))
    (hσ : ∀ x : Low τ, ((σL x : Low τ) : Fin n) = σ x) (w : Low τ → Low τ → ℝ)
    (S : Finset (Sym2 (Fin n))) (i j : ℕ) :
    mass τ w (relab σ S) i j = mass τ (fun x y => w (σL x) (σL y)) S i j := by
  unfold mass
  rw [← Equiv.sum_comp (Equiv.prodCongr σL σL)]
  apply Finset.sum_congr rfl; intro p _
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, slot_relabel σ σL hσ]

lemma swap_low {n} {τ : Equiv.Perm (Fin n)} (p q x : Low τ) :
    ((Equiv.swap p q x : Low τ) : Fin n) = Equiv.swap (p : Fin n) (q : Fin n) (x : Fin n) := by
  simp only [Equiv.swap_apply_def, ← Subtype.ext_iff]
  split_ifs <;> rfl

/- ----- walk level ----- -/

lemma two_walk {V : Type*} {M : SimpleGraph V} {x y : V} (p : M.Walk x y) (h : p.length = 2) :
    ∃ z, M.Adj x z ∧ p.support = [x, z, y] ∧ p.edges = [s(x, z), s(z, y)] := by
  cases p with
  | nil => simp at h
  | cons h1 q =>
    cases q with
    | nil => simp at h
    | cons h2 r =>
      cases r with
      | nil => exact ⟨_, h1, by simp, by simp⟩
      | cons h3 r' => simp at h

lemma edges_map_fix {V : Type*} {M : SimpleGraph V} {x y : V} (p : M.Walk x y) (σ : V → V)
    (h : ∀ w ∈ p.support, σ w = w) : p.edges.map (Sym2.map σ) = p.edges := by
  induction p with
  | nil => simp
  | cons hxy q ih =>
    simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [Walk.edges_cons, List.map_cons, Sym2.map_mk, h.1, ih h.2,
      h.2 _ q.start_mem_support]

lemma list_facts {α : Type*} (x b y d : α) (l1 l2 : List α)
    (h : ([x, b] ++ (l1 ++ ([y, d] ++ l2))).Nodup) :
    x ∉ b :: l1 ∧ x ∉ d :: l2 ∧ y ∉ b :: l1 ∧ y ∉ d :: l2 ∧ x ≠ y := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append,
    List.cons_append, List.nil_append] at h ⊢
  grind

lemma relab_toFinset {n} (σ : Equiv.Perm (Fin n)) (l : List (Sym2 (Fin n))) :
    relab σ l.toFinset = (l.map (Sym2.map σ)).toFinset := by
  ext e; simp [relab]

/-- The four windings as relabelings of one another, with the middle vertices named. -/
theorem winding_data {n} (τ : Equiv.Perm (Fin n)) (M : SimpleGraph (Fin n))
    (hLow : ∀ x y, M.Adj x y → x < τ x)
    {a b c d : Fin n} (A : Bool → M.Walk a b) (C : Bool → M.Walk c d) (E : M.Walk b c)
    (F : M.Walk d a) (hA2 : ∀ s, (A s).length = 2) (hC2 : ∀ t, (C t).length = 2)
    (hDA : ((A true).append (A false).reverse).IsCycle)
    (hDC : ((C true).append (C false).reverse).IsCycle)
    (hcyc : ∀ s t, ((A s).append (E.append ((C t).append F))).IsCycle) :
    ∃ pA pC : Bool → Low τ,
      (∀ s, (A s).support = [a, (pA s : Fin n), b]) ∧
      (∀ t, (C t).support = [c, (pC t : Fin n), d]) ∧
      (∀ t, ((A false).append (E.append ((C t).append F))).edges.toFinset =
        relab (Equiv.swap (pA true : Fin n) (pA false))
          ((A true).append (E.append ((C t).append F))).edges.toFinset) ∧
      (∀ s, ((A s).append (E.append ((C false).append F))).edges.toFinset =
        relab (Equiv.swap (pC true : Fin n) (pC false))
          ((A s).append (E.append ((C true).append F))).edges.toFinset) ∧
      (∀ s t, ∀ e ∈ ((A s).append (E.append ((C t).append F))).edges.toFinset,
        (pA (!s) : Fin n) ∉ e ∧ (pC (!t) : Fin n) ∉ e) ∧
      (∀ s t, pA s ≠ pC t) ∧
      (∀ s t, (pA s : Fin n) ∈ ((A s).append (E.append ((C t).append F))).support ∧
        (pC t : Fin n) ∈ ((A s).append (E.append ((C t).append F))).support) := by
  choose xA hxA using fun s => two_walk (A s) (hA2 s)
  choose yC hyC using fun t => two_walk (C t) (hC2 t)
  have hE : E.support = b :: E.support.tail := E.cons_tail_support.symm
  have hF : F.support = d :: F.support.tail := F.cons_tail_support.symm
  have hsup (s t : Bool) : ((A s).append (E.append ((C t).append F))).support =
      a :: ([xA s, b] ++ (E.support.tail ++ ([yC t, d] ++ F.support.tail))) := by
    rw [← Walk.cons_tail_support, Walk.tail_support_append, Walk.tail_support_append,
      Walk.tail_support_append, (hxA s).2.1, (hyC t).2.1]; rfl
  have hed (s t : Bool) : ((A s).append (E.append ((C t).append F))).edges =
      [s(a, xA s), s(xA s, b)] ++ (E.edges ++ ([s(c, yC t), s(yC t, d)] ++ F.edges)) := by
    rw [Walk.edges_append, Walk.edges_append, Walk.edges_append, (hxA s).2.2, (hyC t).2.2]
  have facts (s t : Bool) : xA s ∉ E.support ∧ xA s ∉ F.support ∧ yC t ∉ E.support ∧ yC t ∉ F.support ∧
      xA s ≠ yC t := by
    have h := (hcyc s t).support_nodup
    rw [hsup, List.tail_cons] at h
    rw [hE, hF]
    exact list_facts _ _ _ _ _ _ h
  have hxx : xA true ≠ xA false := by
    have h := hDA.support_nodup
    rw [Walk.tail_support_append, Walk.support_reverse, (hxA true).2.1, (hxA false).2.1] at h
    simp at h; tauto
  have hyy : yC true ≠ yC false := by
    have h := hDC.support_nodup
    rw [Walk.tail_support_append, Walk.support_reverse, (hyC true).2.1, (hyC false).2.1] at h
    simp at h; tauto
  have ha : a ∈ F.support := F.end_mem_support
  have hb : b ∈ E.support := E.start_mem_support
  have hc : c ∈ E.support := E.end_mem_support
  have hd : d ∈ F.support := F.start_mem_support
  have hxAne (s s' : Bool) (z : Fin n) (hz : z ∈ E.support ∨ z ∈ F.support) : z ≠ xA s := by
    rintro rfl; rcases hz with h | h
    · exact (facts s s').1 h
    · exact (facts s s').2.1 h
  have hyCne (t t' : Bool) (z : Fin n) (hz : z ∈ E.support ∨ z ∈ F.support) : z ≠ yC t := by
    rintro rfl; rcases hz with h | h
    · exact (facts t' t).2.2.1 h
    · exact (facts t' t).2.2.2.1 h
  have fixA (z : Fin n) (hz : z ∈ E.support ∨ z ∈ F.support) :
      Equiv.swap (xA true) (xA false) z = z :=
    Equiv.swap_apply_of_ne_of_ne (hxAne true true z hz) (hxAne false true z hz)
  have fixC (z : Fin n) (hz : z ∈ E.support ∨ z ∈ F.support) :
      Equiv.swap (yC true) (yC false) z = z :=
    Equiv.swap_apply_of_ne_of_ne (hyCne true true z hz) (hyCne false true z hz)
  have fixAy (t : Bool) : Equiv.swap (xA true) (xA false) (yC t) = yC t :=
    Equiv.swap_apply_of_ne_of_ne (facts true t).2.2.2.2.symm (facts false t).2.2.2.2.symm
  have fixCx (s : Bool) : Equiv.swap (yC true) (yC false) (xA s) = xA s :=
    Equiv.swap_apply_of_ne_of_ne (facts s true).2.2.2.2 (facts s false).2.2.2.2
  refine ⟨fun s => ⟨xA s, hLow _ _ (hxA s).1.symm⟩, fun t => ⟨yC t, hLow _ _ (hyC t).1.symm⟩,
    fun s => (hxA s).2.1, fun t => (hyC t).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [relab_toFinset, hed, hed]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, Sym2.map_mk,
      edges_map_fix E _ (fun w hw => fixA w (Or.inl hw)),
      edges_map_fix F _ (fun w hw => fixA w (Or.inr hw)),
      fixA a (Or.inr ha), fixA b (Or.inl hb), fixA c (Or.inl hc), fixA d (Or.inr hd), fixAy,
      Equiv.swap_apply_left]
  · intro s
    rw [relab_toFinset, hed, hed]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, Sym2.map_mk,
      edges_map_fix E _ (fun w hw => fixC w (Or.inl hw)),
      edges_map_fix F _ (fun w hw => fixC w (Or.inr hw)),
      fixC a (Or.inr ha), fixC b (Or.inl hb), fixC c (Or.inl hc), fixC d (Or.inr hd), fixCx,
      Equiv.swap_apply_left]
  · intro s t e he
    have he' := List.mem_toFinset.mp he
    have key (z : Fin n) (hz : z ∉ ((A s).append (E.append ((C t).append F))).support) : z ∉ e :=
      fun hze => hz (Walk.mem_support_of_mem_edges he' hze)
    have hxs : xA (!s) ≠ xA s := by cases s <;> simp [hxx, hxx.symm]
    have hyt : yC (!t) ≠ yC t := by cases t <;> simp [hyy, hyy.symm]
    have f1 := facts (!s) t
    have f2 := facts s (!t)
    rw [hE, hF] at f1 f2
    constructor <;> apply key <;> rw [hsup] <;>
      simp only [List.mem_cons, List.mem_append, List.cons_append, List.nil_append, not_or] at f1 f2 ⊢
    · have := hxAne (!s) t a (Or.inr ha)
      refine ⟨this.symm, hxs, f1.1.1, f1.1.2, f1.2.2.2.2, f1.2.1.1, f1.2.1.2⟩
    · have := hyCne (!t) s a (Or.inr ha)
      refine ⟨this.symm, f2.2.2.2.2.symm, f2.2.2.1.1, f2.2.2.1.2, hyt, f2.2.2.2.1.1, f2.2.2.2.1.2⟩
  · intro s t h
    exact (facts s t).2.2.2.2 (congrArg Subtype.val h)
  · intro s t
    rw [hsup]
    constructor <;> simp

/- ----- positivity of rooted placements on a closed walk ----- -/

lemma keys_append {n} {τ : Equiv.Perm (Fin n)} (x y z : Low τ) (u v : List (Low τ)) :
    keys x (u ++ y :: v) z = keys x u y ++ keys y v z := by
  induction u generalizing x with
  | nil => simp [keys]
  | cons w ws ih => simp [keys, ih]

lemma walk_word {n} (τ : Equiv.Perm (Fin n)) (M : SimpleGraph (Fin n))
    (hLow : ∀ x y, M.Adj x y → x < τ x) {x y : Fin n} (p : M.Walk x y) (hx : x < τ x)
    (hy : y < τ y) (hp : 0 < p.length) :
    ∃ u : List (Low τ), u.length + 1 = p.length ∧ keys ⟨x, hx⟩ u ⟨y, hy⟩ = p.edges := by
  induction p with
  | nil => simp at hp
  | @cons x z y h q ih =>
    by_cases hq : q.length = 0
    · have he := q.eq_of_length_eq_zero hq
      subst he
      have hn : q = .nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hq)
      subst hn
      exact ⟨[], by simp, by simp [keys]⟩
    · obtain ⟨u, hu, hk⟩ := ih (hLow _ _ h.symm) hy (by omega)
      exact ⟨⟨z, hLow _ _ h.symm⟩ :: u, by simp [hu], by simp [keys, hk]⟩

lemma ofFn_of_length {α : Type*} (l : List α) (k : ℕ) (h : l.length = k) :
    ∃ g : Fin k → α, List.ofFn g = l := by
  subst h; exact ⟨l.get, List.ofFn_get l⟩

lemma slot_pos {n} (τ : Equiv.Perm (Fin n)) (M : SimpleGraph (Fin n))
    (hLow : ∀ x y, M.Adj x y → x < τ x) {v : Fin n} (z : M.Walk v v) (i j : ℕ)
    (hl : z.length = i + j + 2) (r : Low τ) (hr : (r : Fin n) ∈ z.support) :
    ∃ y : Low τ, slotCount τ z.edges.toFinset i j r y ≠ 0 := by
  let z' := z.rotate (r : Fin n) hr
  have hl' : z'.length = i + j + 2 := by simp [z', hl]
  have hed : z'.edges.toFinset = z.edges.toFinset :=
    List.toFinset_eq_of_perm _ _ (z.rotate_edges (r : Fin n) hr).perm
  obtain ⟨u, hu, hk⟩ := walk_word τ M hLow z' r.2 r.2 (by omega)
  have hi : i < u.length := by omega
  obtain ⟨g1, hg1⟩ := ofFn_of_length (u.take i) i (by simp; omega)
  obtain ⟨g2, hg2⟩ := ofFn_of_length (u.drop (i+1)) j (by simp; omega)
  refine ⟨u[i], Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr ⟨(g1, g2), ?_⟩)⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold tag roundKeys
  dsimp only
  rw [hg1, hg2, ← keys_append, ← hed, ← hk]
  congr 2
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

lemma evenE_symm {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (k x y) : evenE G τ k y x = evenE G τ k x y := by
  have h := walkEntry_invariant G τ ha k (τ x) y
  rw [ht] at h
  simp only [evenE]
  rw [walkEntry_symm G k x y, h, walkEntry_symm G k y (τ x)]


/- ----- assembly ----- -/

lemma sign_opp (σ1 σ2 g1 g2 : ℝ) (h1 : σ1 = 1 ∨ σ1 = -1) (h2 : σ2 = 1 ∨ σ2 = -1)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (h : σ1 * g1 + σ2 * g2 = 0) : σ2 = -σ1 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    first | (exfalso; linarith) | norm_num


/-- Exact alternating mass for an arbitrary weight (no symmetry assumed): only placements
whose two cut points are the two middle vertices survive, in either order. -/
theorem alt_mass_gen {n} {τ : Equiv.Perm (Fin n)} (w : Low τ → Low τ → ℝ) (i j : ℕ)
    (S : Bool → Bool → Finset (Sym2 (Fin n))) (pA pC : Bool → Low τ)
    (hA : ∀ t, S false t = relab (Equiv.swap (pA true : Fin n) (pA false)) (S true t))
    (hC : ∀ s, S s false = relab (Equiv.swap (pC true : Fin n) (pC false)) (S s true))
    (hnA : ∀ e ∈ S true true, (pA false : Fin n) ∉ e)
    (hnC : ∀ e ∈ S true true, (pC false : Fin n) ∉ e)
    (hne : ∀ s t, pA s ≠ pC t) :
    mass τ w (S true true) i j + mass τ w (S false false) i j -
      mass τ w (S true false) i j - mass τ w (S false true) i j =
      (w (pA true) (pC true) + w (pA false) (pC false) -
        w (pA true) (pC false) - w (pA false) (pC true)) *
        (slotCount τ (S true true) i j (pA true) (pC true) : ℝ) +
      (w (pC true) (pA true) + w (pC false) (pA false) -
        w (pC false) (pA true) - w (pC true) (pA false)) *
        (slotCount τ (S true true) i j (pC true) (pA true) : ℝ) := by
  rw [hA false, hC true, hA true]
  rw [mass_relabel _ (Equiv.swap (pA true) (pA false)) (swap_low _ _),
    mass_relabel _ (Equiv.swap (pC true) (pC false)) (swap_low _ _),
    mass_relabel _ (Equiv.swap (pC true) (pC false)) (swap_low _ _),
    mass_relabel _ (Equiv.swap (pA true) (pA false)) (swap_low _ _)]
  unfold mass
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have h1 := hne true true
  have h2 := hne true false
  have h3 := hne false true
  have h4 := hne false false
  set Δ := w (pA true) (pC true) + w (pA false) (pC false) -
        w (pA true) (pC false) - w (pA false) (pC true) with hΔ
  set Δ' := w (pC true) (pA true) + w (pC false) (pA false) -
        w (pC false) (pA true) - w (pC true) (pA false) with hΔ'
  have term (p : Low τ × Low τ) :
      w p.1 p.2 * (slotCount τ (S true true) i j p.1 p.2 : ℝ) +
        w ((Equiv.swap (pA true) (pA false)) ((Equiv.swap (pC true) (pC false)) p.1))
          ((Equiv.swap (pA true) (pA false)) ((Equiv.swap (pC true) (pC false)) p.2)) *
          (slotCount τ (S true true) i j p.1 p.2 : ℝ) -
        w ((Equiv.swap (pC true) (pC false)) p.1) ((Equiv.swap (pC true) (pC false)) p.2) *
          (slotCount τ (S true true) i j p.1 p.2 : ℝ) -
        w ((Equiv.swap (pA true) (pA false)) p.1) ((Equiv.swap (pA true) (pA false)) p.2) *
          (slotCount τ (S true true) i j p.1 p.2 : ℝ) =
      Δ * (if p = (pA true, pC true) then (slotCount τ (S true true) i j p.1 p.2 : ℝ) else 0) +
        Δ' * (if p = (pC true, pA true) then (slotCount τ (S true true) i j p.1 p.2 : ℝ) else 0) := by
    obtain ⟨x, y⟩ := p
    dsimp only
    by_cases hN : slotCount τ (S true true) i j x y = 0
    · simp [hN]
    obtain ⟨⟨e, he, hxe⟩, ⟨e', he', hye⟩⟩ := slot_support _ i j x y hN
    have hxA : x ≠ pA false := fun h => hnA e he (h ▸ hxe)
    have hxC : x ≠ pC false := fun h => hnC e he (h ▸ hxe)
    have hyA : y ≠ pA false := fun h => hnA e' he' (h ▸ hye)
    have hyC : y ≠ pC false := fun h => hnC e' he' (h ▸ hye)
    by_cases hA' : x = pA true ∨ y = pA true
    · by_cases hC' : x = pC true ∨ y = pC true
      · rcases hA' with rfl | rfl <;> rcases hC' with hc | hc
        · exact absurd hc h1
        · subst hc
          simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm,
            Prod.ext_iff, hΔ]
          ring
        · subst hc
          simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm,
            Prod.ext_iff, hΔ']
          ring
        · exact absurd hc h1
      · push Not at hC'
        simp [Equiv.swap_apply_of_ne_of_ne, hC'.1, hC'.2, hxC, hyC, Prod.ext_iff]
    · push Not at hA'
      have e1 : Equiv.swap (pA true) (pA false) x = x := Equiv.swap_apply_of_ne_of_ne hA'.1 hxA
      have e2 : Equiv.swap (pA true) (pA false) y = y := Equiv.swap_apply_of_ne_of_ne hA'.2 hyA
      have e3 (z : Low τ) (hz1 : z ≠ pA true) (hz2 : z ≠ pA false) :
          Equiv.swap (pA true) (pA false) (Equiv.swap (pC true) (pC false) z) =
            Equiv.swap (pC true) (pC false) z := by
        apply Equiv.swap_apply_of_ne_of_ne
        · rw [Equiv.swap_apply_def]; split_ifs <;> first | exact hz1 | exact h2.symm | exact h1.symm
        · rw [Equiv.swap_apply_def]; split_ifs <;> first | exact hz2 | exact h4.symm | exact h3.symm
      rw [e1, e2, e3 x hA'.1 hxA, e3 y hA'.2 hyA]
      simp [Prod.ext_iff, hA'.1, hA'.2]
  rw [Finset.sum_congr rfl (fun p _ => term p), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Symmetric-weight form of `alt_mass_gen`. -/
theorem alt_mass_eq {n} {τ : Equiv.Perm (Fin n)} (w : Low τ → Low τ → ℝ)
    (hsym : ∀ x y, w x y = w y x) (i j : ℕ)
    (S : Bool → Bool → Finset (Sym2 (Fin n))) (pA pC : Bool → Low τ)
    (hA : ∀ t, S false t = relab (Equiv.swap (pA true : Fin n) (pA false)) (S true t))
    (hC : ∀ s, S s false = relab (Equiv.swap (pC true : Fin n) (pC false)) (S s true))
    (hnA : ∀ e ∈ S true true, (pA false : Fin n) ∉ e)
    (hnC : ∀ e ∈ S true true, (pC false : Fin n) ∉ e)
    (hne : ∀ s t, pA s ≠ pC t) :
    mass τ w (S true true) i j + mass τ w (S false false) i j -
      mass τ w (S true false) i j - mass τ w (S false true) i j =
      (w (pA true) (pC true) + w (pA false) (pC false) -
        w (pA true) (pC false) - w (pA false) (pC true)) *
      ((slotCount τ (S true true) i j (pA true) (pC true) : ℝ) +
        (slotCount τ (S true true) i j (pC true) (pA true) : ℝ)) := by
  rw [alt_mass_gen w i j S pA pC hA hC hnA hnC hne, hsym (pC true) (pA true),
    hsym (pC false) (pA false), hsym (pC false) (pA true), hsym (pC true) (pA false)]
  ring

lemma two_walk_edges {V : Type*} {M : SimpleGraph V} {x y : V} (p : M.Walk x y)
    (h : p.length = 2) (z : V) (hs : p.support = [x, z, y]) :
    p.edges = [s(x, z), s(z, y)] ∧ M.Adj x z ∧ M.Adj z y := by
  obtain ⟨z', _, hs', he'⟩ := two_walk p h
  rw [hs'] at hs
  have hz : z' = z := by simpa using hs
  subst hz
  exact ⟨he', p.adj_of_mem_edges (by simp [he']), p.adj_of_mem_edges (by simp [he'])⟩

/-- Explicit placement on a winding whose two cut points are the two middle vertices. -/
lemma twin_slot {n} (τ : Equiv.Perm (Fin n)) (M : SimpleGraph (Fin n))
    (hLow : ∀ x y, M.Adj x y → x < τ x) {a b c d : Fin n} (E : M.Walk b c) (F : M.Walk d a)
    (x y : Low τ) (S : Finset (Sym2 (Fin n))) (hE : 0 < E.length) (hF : 0 < F.length)
    (ha : a < τ a) (hb : b < τ b) (hc : c < τ c) (hd : d < τ d)
    (hS : S = ([s(a, (x : Fin n)), s((x : Fin n), b)] ++
      (E.edges ++ ([s(c, (y : Fin n)), s((y : Fin n), d)] ++ F.edges))).toFinset) :
    slotCount τ S (E.length + 1) (F.length + 1) x y ≠ 0 := by
  obtain ⟨uE, hE1, hE2⟩ := walk_word τ M hLow E hb hc hE
  obtain ⟨uF, hF1, hF2⟩ := walk_word τ M hLow F hd ha hF
  obtain ⟨g1, hg1⟩ := ofFn_of_length ((⟨b, hb⟩ : Low τ) :: (uE ++ [(⟨c, hc⟩ : Low τ)]))
    (E.length + 1) (by simp; omega)
  obtain ⟨g2, hg2⟩ := ofFn_of_length ((⟨d, hd⟩ : Low τ) :: (uF ++ [(⟨a, ha⟩ : Low τ)]))
    (F.length + 1) (by simp; omega)
  apply Nat.pos_iff_ne_zero.mp
  apply Finset.card_pos.mpr
  refine ⟨(g1, g2), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold tag roundKeys
  dsimp only
  rw [hg1, hg2, hS]
  simp only [keys, keys_append, hE2, hF2]
  ext e
  simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- The four edge sets are pairwise distinct: each contains its own two middle vertices and
misses the other two. -/
lemma four_inj {n} {τ : Equiv.Perm (Fin n)} (i j : ℕ)
    (S : Bool → Bool → Finset (Sym2 (Fin n))) (pA pC : Bool → Low τ)
    (hnot : ∀ s t, ∀ e ∈ S s t, (pA (!s) : Fin n) ∉ e ∧ (pC (!t) : Fin n) ∉ e)
    (hposA : ∀ s t, ∃ y, slotCount τ (S s t) i j (pA s) y ≠ 0)
    (hposC : ∀ s t, ∃ y, slotCount τ (S s t) i j (pC t) y ≠ 0) :
    Function.Injective (fun st : Bool × Bool => S st.1 st.2) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  dsimp only at h
  have e1 : s = s' := by
    by_contra hne'
    obtain ⟨y, hy⟩ := hposA s t
    obtain ⟨⟨e, he, hx⟩, _⟩ := slot_support _ i j _ y hy
    rw [h] at he
    have hs : s = !s' := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hne'
    subst hs
    exact (hnot s' t' e he).1 hx
  have e2 : t = t' := by
    by_contra hne'
    obtain ⟨y, hy⟩ := hposC s t
    obtain ⟨⟨e, he, hx⟩, _⟩ := slot_support _ i j _ y hy
    rw [h] at he
    have hs : t = !t' := by cases t <;> cases t' <;> first | rfl | exact absurd rfl hne'
    subst hs
    exact (hnot s' t' e he).2 hx
  rw [e1, e2]

/-- Sign pattern forced by the rooted unweighted balance at the three roots `pA true`,
`pC true`, `pA false`: the sign of `S s t` depends only on `s xor t`, and it alternates.
In particular no degenerate pattern (all four on one side, or a split by `s` only or by
`t` only) occurs. -/
theorem four_signs {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (i j : ℕ)
    (pool : Finset (Finset (Sym2 (Fin n)))) (S : Bool → Bool → Finset (Sym2 (Fin n)))
    (pA pC : Bool → Low τ)
    (hpool : pool = Finset.univ.image (fun st : Bool × Bool => S st.1 st.2))
    (hnot : ∀ s t, ∀ e ∈ S s t, (pA (!s) : Fin n) ∉ e ∧ (pC (!t) : Fin n) ∉ e)
    (hposA : ∀ s t, ∃ y, slotCount τ (S s t) i j (pA s) y ≠ 0)
    (hposC : ∀ s t, ∃ y, slotCount τ (S s t) i j (pC t) y ≠ 0)
    (hbal : ∀ x : Low τ, ∑ S' ∈ side G pool true, ∑ y : Low τ, slotCount τ S' i j x y =
      ∑ S' ∈ side G pool false, ∑ y : Low τ, slotCount τ S' i j x y) :
    signSet G (S true false) = -signSet G (S true true) ∧
      signSet G (S false true) = -signSet G (S true true) ∧
      signSet G (S false false) = signSet G (S true true) := by
  subst hpool
  have hinj := four_inj i j S pA pC hnot hposA hposC
  let g := fun (r : Low τ) (s t : Bool) => ∑ y : Low τ, (slotCount τ (S s t) i j r y : ℝ)
  have gzero (r : Low τ) (s t : Bool) (h : ∀ e ∈ S s t, (r : Fin n) ∉ e) : g r s t = 0 := by
    apply Finset.sum_eq_zero; intro y _
    by_contra hy
    obtain ⟨⟨e, he, hx⟩, _⟩ := slot_support (S s t) i j r y (by exact_mod_cast hy)
    exact h e he hx
  have gpos (r : Low τ) (s t : Bool) (h : ∃ y, slotCount τ (S s t) i j r y ≠ 0) : 0 < g r s t := by
    obtain ⟨y, hy⟩ := h
    exact Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
      ⟨y, Finset.mem_univ _, by exact_mod_cast Nat.pos_of_ne_zero hy⟩
  have hbalR (r : Low τ) : signSet G (S true true) * g r true true +
      signSet G (S true false) * g r true false + (signSet G (S false true) * g r false true +
      signSet G (S false false) * g r false false) = 0 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hbal r)
    push_cast at h
    have h2 := sign_split G (Finset.univ.image (fun st : Bool × Bool => S st.1 st.2))
      (fun S' => ∑ y : Low τ, (slotCount τ S' i j r y : ℝ))
    rw [Finset.sum_image (fun x _ y _ h => hinj h)] at h2
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h2
    simp only [g]
    rw [h2]; linarith
  have s1 : signSet G (S true false) = -signSet G (S true true) := by
    have h := hbalR (pA true)
    rw [gzero (pA true) false true (fun e he => (hnot false true e he).1),
      gzero (pA true) false false (fun e he => (hnot false false e he).1)] at h
    exact sign_opp _ _ _ _ (sign_cases G _) (sign_cases G _) (gpos _ _ _ (hposA true true))
      (gpos _ _ _ (hposA true false)) (by linarith)
  have s2 : signSet G (S false true) = -signSet G (S true true) := by
    have h := hbalR (pC true)
    rw [gzero (pC true) true false (fun e he => (hnot true false e he).2),
      gzero (pC true) false false (fun e he => (hnot false false e he).2)] at h
    exact sign_opp _ _ _ _ (sign_cases G _) (sign_cases G _) (gpos _ _ _ (hposC true true))
      (gpos _ _ _ (hposC false true)) (by linarith)
  have s3 : signSet G (S false false) = -signSet G (S false true) := by
    have h := hbalR (pA false)
    rw [gzero (pA false) true true (fun e he => (hnot true true e he).1),
      gzero (pA false) true false (fun e he => (hnot true false e he).1)] at h
    exact sign_opp _ _ _ _ (sign_cases G _) (sign_cases G _) (gpos _ _ _ (hposA false true))
      (gpos _ _ _ (hposA false false)) (by linarith)
  exact ⟨s1, s2, by rw [s3, s2, neg_neg]⟩

/-- Census form of the sign pattern: four shortest cycles, two of each sign. -/
theorem four_census {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (i j : ℕ)
    (pool : Finset (Finset (Sym2 (Fin n)))) (S : Bool → Bool → Finset (Sym2 (Fin n)))
    (pA pC : Bool → Low τ)
    (hpool : pool = Finset.univ.image (fun st : Bool × Bool => S st.1 st.2))
    (hnot : ∀ s t, ∀ e ∈ S s t, (pA (!s) : Fin n) ∉ e ∧ (pC (!t) : Fin n) ∉ e)
    (hposA : ∀ s t, ∃ y, slotCount τ (S s t) i j (pA s) y ≠ 0)
    (hposC : ∀ s t, ∃ y, slotCount τ (S s t) i j (pC t) y ≠ 0)
    (hbal : ∀ x : Low τ, ∑ S' ∈ side G pool true, ∑ y : Low τ, slotCount τ S' i j x y =
      ∑ S' ∈ side G pool false, ∑ y : Low τ, slotCount τ S' i j x y) :
    pool.card = 4 ∧ (side G pool true).card = 2 ∧ (side G pool false).card = 2 := by
  obtain ⟨s1, s2, s3⟩ := four_signs G τ i j pool S pA pC hpool hnot hposA hposC hbal
  subst hpool
  have hinj := four_inj i j S pA pC hnot hposA hposC
  refine ⟨by rw [Finset.card_image_of_injective _ hinj]; rfl, ?_, ?_⟩ <;>
    rw [side, Finset.filter_image, Finset.card_image_of_injective _ hinj] <;>
    rcases sign_cases G (S true true) with h | h
  · have : (Finset.univ.filter (fun st : Bool × Bool =>
        signSet G (S st.1 st.2) = if true = true then 1 else -1)) =
        {(true, true), (false, false)} := by
      ext ⟨s, t⟩; cases s <;> cases t <;> simp [s1, s2, s3, h] <;> norm_num
    rw [this]; rfl
  · have : (Finset.univ.filter (fun st : Bool × Bool =>
        signSet G (S st.1 st.2) = if true = true then 1 else -1)) =
        {(true, false), (false, true)} := by
      ext ⟨s, t⟩; cases s <;> cases t <;> simp [s1, s2, s3, h] <;> norm_num
    rw [this]; rfl
  · have : (Finset.univ.filter (fun st : Bool × Bool =>
        signSet G (S st.1 st.2) = if false = true then 1 else -1)) =
        {(true, false), (false, true)} := by
      ext ⟨s, t⟩; cases s <;> cases t <;> simp [s1, s2, s3, h] <;> norm_num
    rw [this]; rfl
  · have : (Finset.univ.filter (fun st : Bool × Bool =>
        signSet G (S st.1 st.2) = if false = true then 1 else -1)) =
        {(true, true), (false, false)} := by
      ext ⟨s, t⟩; cases s <;> cases t <;> simp [s1, s2, s3, h] <;> norm_num
    rw [this]; rfl

/-- Exact shortest-layer extraction for an arbitrary weight on ordered pairs of lower-sheet
vertices: the signed mass difference only sees the two middle-vertex chords. -/
theorem four_extract_gen {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (i j : ℕ)
    (w : Low τ → Low τ → ℝ)
    (pool : Finset (Finset (Sym2 (Fin n)))) (S : Bool → Bool → Finset (Sym2 (Fin n)))
    (pA pC : Bool → Low τ)
    (hpool : pool = Finset.univ.image (fun st : Bool × Bool => S st.1 st.2))
    (hrA : ∀ t, S false t = relab (Equiv.swap (pA true : Fin n) (pA false)) (S true t))
    (hrC : ∀ s, S s false = relab (Equiv.swap (pC true : Fin n) (pC false)) (S s true))
    (hnot : ∀ s t, ∀ e ∈ S s t, (pA (!s) : Fin n) ∉ e ∧ (pC (!t) : Fin n) ∉ e)
    (hne : ∀ s t, pA s ≠ pC t)
    (hposA : ∀ s t, ∃ y, slotCount τ (S s t) i j (pA s) y ≠ 0)
    (hposC : ∀ s t, ∃ y, slotCount τ (S s t) i j (pC t) y ≠ 0)
    (hbal : ∀ x : Low τ, ∑ S' ∈ side G pool true, ∑ y : Low τ, slotCount τ S' i j x y =
      ∑ S' ∈ side G pool false, ∑ y : Low τ, slotCount τ S' i j x y) :
    ∑ S' ∈ side G pool true, mass τ w S' i j - ∑ S' ∈ side G pool false, mass τ w S' i j =
      signSet G (S true true) *
        ((w (pA true) (pC true) + w (pA false) (pC false) -
          w (pA true) (pC false) - w (pA false) (pC true)) *
          (slotCount τ (S true true) i j (pA true) (pC true) : ℝ) +
        (w (pC true) (pA true) + w (pC false) (pA false) -
          w (pC false) (pA true) - w (pC true) (pA false)) *
          (slotCount τ (S true true) i j (pC true) (pA true) : ℝ)) := by
  obtain ⟨s1, s2, s3⟩ := four_signs G τ i j pool S pA pC hpool hnot hposA hposC hbal
  subst hpool
  have hinj := four_inj i j S pA pC hnot hposA hposC
  have hch : signSet G (S true true) * mass τ w (S true true) i j +
      signSet G (S true false) * mass τ w (S true false) i j +
      (signSet G (S false true) * mass τ w (S false true) i j +
      signSet G (S false false) * mass τ w (S false false) i j) =
      ∑ S' ∈ side G (Finset.univ.image (fun st : Bool × Bool => S st.1 st.2)) true,
        mass τ w S' i j -
      ∑ S' ∈ side G (Finset.univ.image (fun st : Bool × Bool => S st.1 st.2)) false,
        mass τ w S' i j := by
    have h2 := sign_split G (Finset.univ.image (fun st : Bool × Bool => S st.1 st.2))
      (fun S' => mass τ w S' i j)
    rw [Finset.sum_image (fun x _ y _ h => hinj h)] at h2
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h2
    exact h2
  have hm := alt_mass_gen w i j S pA pC hrA hrC (fun e he => (hnot true true e he).1)
    (fun e he => (hnot true true e he).2) hne
  rw [s1, s2, s3] at hch
  rw [← hch]
  linear_combination signSet G (S true true) * hm

/-- Exact shortest-sector extraction (abstract form): the signed mass difference is the twin
second difference of the even weight, times a nonzero constant independent of the weight. -/
theorem four_extract {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i j m : ℕ)
    (pool : Finset (Finset (Sym2 (Fin n)))) (S : Bool → Bool → Finset (Sym2 (Fin n)))
    (pA pC : Bool → Low τ)
    (hpool : pool = Finset.univ.image (fun st : Bool × Bool => S st.1 st.2))
    (hrA : ∀ t, S false t = relab (Equiv.swap (pA true : Fin n) (pA false)) (S true t))
    (hrC : ∀ s, S s false = relab (Equiv.swap (pC true : Fin n) (pC false)) (S s true))
    (hnot : ∀ s t, ∀ e ∈ S s t, (pA (!s) : Fin n) ∉ e ∧ (pC (!t) : Fin n) ∉ e)
    (hne : ∀ s t, pA s ≠ pC t)
    (hposA : ∀ s t, ∃ y, slotCount τ (S s t) i j (pA s) y ≠ 0)
    (hposC : ∀ s t, ∃ y, slotCount τ (S s t) i j (pC t) y ≠ 0)
    (hκ : slotCount τ (S true true) i j (pA true) (pC true) ≠ 0)
    (hbal : ∀ x : Low τ, ∑ S' ∈ side G pool true, ∑ y : Low τ, slotCount τ S' i j x y =
      ∑ S' ∈ side G pool false, ∑ y : Low τ, slotCount τ S' i j x y) :
    ∃ c : ℝ, c ≠ 0 ∧
    ∑ S' ∈ side G pool true, chordMass G τ S' i j m -
      ∑ S' ∈ side G pool false, chordMass G τ S' i j m =
      c * (evenE G τ m (pA true) (pC true) + evenE G τ m (pA false) (pC false) -
        evenE G τ m (pA true) (pC false) - evenE G τ m (pA false) (pC true)) := by
  have h : ∑ S' ∈ side G pool true, chordMass G τ S' i j m -
      ∑ S' ∈ side G pool false, chordMass G τ S' i j m = _ :=
    four_extract_gen G τ i j (fun x y : Low τ => evenE G τ m x y) pool S pA pC hpool hrA hrC hnot
      hne hposA hposC hbal
  refine ⟨signSet G (S true true) * ((slotCount τ (S true true) i j (pA true) (pC true) : ℝ) +
    (slotCount τ (S true true) i j (pC true) (pA true) : ℝ)), ?_, ?_⟩
  · apply mul_ne_zero
    · rcases sign_cases G (S true true) with h | h <;> rw [h] <;> norm_num
    · have h1 : (0 : ℝ) < (slotCount τ (S true true) i j (pA true) (pC true) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hκ
      have h2 : (0 : ℝ) ≤ (slotCount τ (S true true) i j (pC true) (pA true) : ℝ) :=
        Nat.cast_nonneg _
      linarith
  · rw [h]
    beta_reduce
    rw [evenE_symm G τ ht ha m (pA true) (pC true), evenE_symm G τ ht ha m (pA false) (pC false),
      evenE_symm G τ ht ha m (pA true) (pC false), evenE_symm G τ ht ha m (pA false) (pC true)]
    ring

/-- Sign census in the ring setting with p = q = 2, any connector lengths: exactly four
shortest Q-odd cycle edge sets, two of each edge sign. No degenerate pattern occurs. -/
theorem ring_sign_census :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ G τ Q _ _ e f =>
        let pool := cyclePool (matching G τ) Q (e+f+4)
        pool.card = 4 ∧ (side G pool true).card = 2 ∧ (side G pool false).card = 2) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  have hpk := ring_packet n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, hrA, hrC, hnot, hne, hin⟩ :=
    winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  let L := E.length + F.length + 4
  have hl (s t : Bool) : (W s t).length = L := by
    simp only [W, Walk.length_append, hA2, hC2, L]; omega
  have hpool : cyclePool M Q L =
      Finset.univ.image (fun st : Bool × Bool => (W st.1 st.2).edges.toFinset) :=
    pool_eq_windings M Q L W hl hcyc hodd
      (fun a p hp ho he => hexh a p hp ho (he.trans (hl true true).symm))
  exact four_census G τ (E.length + 1) (F.length + 1) (cyclePool M Q L)
    (fun s t => (W s t).edges.toFinset) pA pC hpool hnot
    (fun s t => slot_pos τ M hLow (W s t) _ _ (by rw [hl]; omega) (pA s) (hin s t).1)
    (fun s t => slot_pos τ M hLow (W s t) _ _ (by rw [hl]; omega) (pC t) (hin s t).2)
    hpk.2.1

open Classical in
/-- The single twin chord: the even walk weight between the middle vertices of the A-routes
and of the C-routes has vanishing mixed second difference on the leading window.
A Prop, not a theorem. -/
def TwinChordBalance : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun n G τ _ RA RC e f => ∀ m : ℕ, e + 2 < m → f + 2 < m → m ≤ e + f + 2 →
      ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
        (RC true)[1]? = some yt → (RC false)[1]? = some yf →
        evenE G τ m xt yt + evenE G τ m xf yf = evenE G τ m xt yf + evenE G τ m xf yt)

open Classical in
/-- Exact shortest-sector extraction in the ring setting with p = q = 2 and both connectors
of positive length: the middle vertices exist, and both the signed mass difference and the
leading sector are nonzero multiples of the twin second difference of the even weight. -/
theorem ring_extract :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G τ Q RA RC e f => 0 < e → 0 < f →
        ∃ xt xf yt yf : Fin n, (RA true)[1]? = some xt ∧ (RA false)[1]? = some xf ∧
          (RC true)[1]? = some yt ∧ (RC false)[1]? = some yf ∧
          ∀ m : ℕ, ∃ c : ℝ, c ≠ 0 ∧
            sideMass G τ Q e f m true - sideMass G τ Q e f m false =
              c * (evenE G τ m xt yt + evenE G τ m xf yf - evenE G τ m xt yf - evenE G τ m xf yt) ∧
            sector G (twist G τ Q) τ (e + 2) (f + 2) m =
              -2 * c * (evenE G τ m xt yt + evenE G τ m xf yf - evenE G τ m xt yf -
                evenE G τ m xf yt)) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF
  have hpk := ring_packet n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, hrA, hrC, hnot, hne, hin⟩ :=
    winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  let L := E.length + F.length + 4
  have hl (s t : Bool) : (W s t).length = L := by
    simp only [W, Walk.length_append, hA2, hC2, L]; omega
  have hpool : cyclePool M Q L =
      Finset.univ.image (fun st : Bool × Bool => (W st.1 st.2).edges.toFinset) :=
    pool_eq_windings M Q L W hl hcyc hodd
      (fun a p hp ho he => hexh a p hp ho (he.trans (hl true true).symm))
  obtain ⟨heA, hadA1, hadA2⟩ := two_walk_edges (A true) (hA2 true) _ (hsA true)
  obtain ⟨heC, hadC1, hadC2⟩ := two_walk_edges (C true) (hC2 true) _ (hsC true)
  have hκ : slotCount τ (W true true).edges.toFinset (E.length + 1) (F.length + 1)
      (pA true) (pC true) ≠ 0 :=
    twin_slot τ M hLow E F (pA true) (pC true) _ hE hF (hLow _ _ hadA1) (hLow _ _ hadA2.symm)
      (hLow _ _ hadC1) (hLow _ _ hadC2.symm)
      (by simp only [W, Walk.edges_append, heA, heC])
  refine ⟨pA true, pA false, pC true, pC false, by simp [hsA], by simp [hsA], by simp [hsC],
    by simp [hsC], fun m => ?_⟩
  obtain ⟨c, hc0, hceq⟩ := four_extract G τ ht ha (E.length + 1) (F.length + 1) m (cyclePool M Q L)
    (fun s t => (W s t).edges.toFinset) pA pC hpool hrA hrC hnot hne
    (fun s t => slot_pos τ M hLow (W s t) _ _ (by rw [hl]; omega) (pA s) (hin s t).1)
    (fun s t => slot_pos τ M hLow (W s t) _ _ (by rw [hl]; omega) (pC t) (hin s t).2)
    hκ hpk.2.1
  refine ⟨c, hc0, hceq, ?_⟩
  rw [hpk.2.2 m]
  have hceq' : sideMass G τ Q E.length F.length m true - sideMass G τ Q E.length F.length m false =
      c * (evenE G τ m (pA true) (pC true) + evenE G τ m (pA false) (pC false) -
        evenE G τ m (pA true) (pC false) - evenE G τ m (pA false) (pC true)) := hceq
  rw [hceq']; ring

theorem mass_of_twin : TwinChordBalance → WindingMassBalance := by
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm
  have hΔ := H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm
  obtain ⟨xt, xf, yt, yf, e1, e2, e3, e4, hex⟩ := ring_extract n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh (by omega) (by omega)
  obtain ⟨c, _, hceq, _⟩ := hex m
  have h := hΔ xt xf yt yf e1 e2 e3 e4
  apply sub_eq_zero.mp
  rw [hceq]
  have : evenE G τ m xt yt + evenE G τ m xf yf - evenE G τ m xt yf - evenE G τ m xf yt = 0 := by
    linarith
  rw [this, mul_zero]

theorem twin_of_mass : WindingMassBalance → TwinChordBalance := by
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm xt xf yt yf h1' h2' h3' h4'
  have hM := H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm
  obtain ⟨xt', xf', yt', yf', e1, e2, e3, e4, hex⟩ := ring_extract n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh (by omega) (by omega)
  obtain ⟨c, hc0, hceq, _⟩ := hex m
  have q1 : xt' = xt := Option.some.inj (e1.symm.trans h1')
  have q2 : xf' = xf := Option.some.inj (e2.symm.trans h2')
  have q3 : yt' = yt := Option.some.inj (e3.symm.trans h3')
  have q4 : yf' = yf := Option.some.inj (e4.symm.trans h4')
  subst q1 q2 q3 q4
  rw [hM, sub_self] at hceq
  have := (mul_eq_zero.mp hceq.symm).resolve_left hc0
  linarith

theorem mass_iff_twin : WindingMassBalance ↔ TwinChordBalance := ⟨twin_of_mass, mass_of_twin⟩

/-- The leading sector of the theta identity vanishes on the window exactly when the twin
chord balance holds there. Both sides are open candidates. -/
theorem leading_iff_twin : B2Window.LeadingSectorVanishing ↔ TwinChordBalance :=
  leading_iff_mass.trans mass_iff_twin


/- ----- product weights: the two-tip test on the shortest layer ----- -/

/-- `sector_slice` for an arbitrary sheet-invariant weight in place of the even free arm. -/
theorem weight_slice {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (i j : ℕ)
    (hmin : ∀ a (p : (matching G τ).Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → i+j+2 ≤ p.length)
    (ω : Fin n → Fin n → ℝ) (hωx : ∀ x y, ω (τ x) y = ω x y) (hωy : ∀ x y, ω x (τ y) = ω x y) :
    ∑ x, ∑ y, ω x y * imbalance G (twist G τ Q) τ (i+1) (j+1) x y =
      -2 * ∑ S ∈ cyclePool (matching G τ) Q (i+j+2),
        signSet G S * mass τ (fun x y : Low τ => ω x y) S i j := by
  let K := twist G τ Q
  have hK := twist_auto G τ ht ha Q
  let w (x y : Fin n) := ω x y *
    (oddE K τ (i+1) x y * oddE K τ (j+1) x y - oddE G τ (i+1) x y * oddE G τ (j+1) x y)
  have hx (x y) : w (τ x) y = w x y := by simp only [w,hωx,odd_left G τ ht ha,odd_left K τ ht hK,neg_mul_neg]
  have hy (x y) : w x (τ y) = w x y := by simp only [w,hωy,odd_right G τ ht,odd_right K τ ht,neg_mul_neg]
  change (∑ x, ∑ y, w x y) = _
  rw [endpoint_sheets τ ht hf w hx hy]
  let pool := cyclePool (matching G τ) Q (i+j+2)
  calc
    _ = ∑ p : Low τ × Low τ, ω p.1 p.2 *
          (-2 * ∑ S ∈ pool, signSet G S * (slotCount τ S i j p.1 p.2 : ℝ)) := by
      apply Finset.sum_congr rfl; intro p _
      dsimp only [w,K]; rw [mul_left_comm 4,leading_entries G τ ht hf ha Q hQ i j hmin]
    _ = _ := by
      simp only [mass,Finset.mul_sum,pool]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro S _
      apply Finset.sum_congr rfl; intro p _; ring

/-- Pure algebra: a positive-weighted symmetrised product relation on a down-closed budget
forces every product in the budget to vanish (take the first nonzero index of each). -/
lemma product_dichotomy (α γ : ℕ → ℝ) (κ1 κ2 : ℝ) (hκ1 : 0 < κ1) (hκ2 : 0 ≤ κ2) (B : ℕ)
    (h : ∀ p q, 0 < p → 0 < q → p + q < B → κ1 * (α p * γ q) + κ2 * (γ p * α q) = 0) :
    ∀ p q, 0 < p → 0 < q → p + q < B → α p * γ q = 0 := by
  intro p q hp hq hB
  by_contra hne
  have hαp : α p ≠ 0 := left_ne_zero_of_mul hne
  have hγq : γ q ≠ 0 := right_ne_zero_of_mul hne
  have exα : ∃ k, 0 < k ∧ α k ≠ 0 := ⟨p, hp, hαp⟩
  have exγ : ∃ k, 0 < k ∧ γ k ≠ 0 := ⟨q, hq, hγq⟩
  have hp0 := Nat.find_spec exα
  have hq0 := Nat.find_spec exγ
  have hp0le : Nat.find exα ≤ p := Nat.find_min' exα ⟨hp, hαp⟩
  have hq0le : Nat.find exγ ≤ q := Nat.find_min' exγ ⟨hq, hγq⟩
  have key := h (Nat.find exα) (Nat.find exγ) hp0.1 hq0.1 (by omega)
  have hprod : α (Nat.find exα) * γ (Nat.find exγ) ≠ 0 := mul_ne_zero hp0.2 hq0.2
  rcases lt_trichotomy (Nat.find exα) (Nat.find exγ) with hlt | heq | hgt
  · have hz : γ (Nat.find exα) = 0 := by
      by_contra hc; exact Nat.find_min exγ hlt ⟨hp0.1, hc⟩
    rw [hz, zero_mul, mul_zero, add_zero] at key
    exact hprod ((mul_eq_zero.mp key).resolve_left hκ1.ne')
  · rw [← heq] at key hprod
    have hz : (κ1 + κ2) * (α (Nat.find exα) * γ (Nat.find exα)) = 0 := by
      linear_combination key
    exact hprod ((mul_eq_zero.mp hz).resolve_left (by linarith))
  · have hz : α (Nat.find exγ) = 0 := by
      by_contra hc; exact Nat.find_min exα hgt ⟨hq0.1, hc⟩
    rw [hz, mul_zero, mul_zero, add_zero] at key
    exact hprod ((mul_eq_zero.mp key).resolve_left hκ1.ne')

open Classical in
/-- Walk-twin dichotomy in the ring setting with p = q = 2 and both connectors of positive
length: within the vertex budget of the two-tip test, the middle vertices of the A-routes
and of the C-routes are never both distinguished by their walk counts. -/
theorem ring_walk_twin :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G τ _ RA RC e f => 0 < e → 0 < f →
        ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
          (RC true)[1]? = some yt → (RC false)[1]? = some yf →
          ∀ p q : ℕ, 0 < p → 0 < q → e + f + 4 + p + q < n →
            (walkRow G p xt - walkRow G p xf) * (walkRow G q yt - walkRow G q yf) = 0) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf yt yf e1 e2 e3 e4
  have hpk := ring_packet n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, hrA, hrC, hnot, hne, hin⟩ :=
    winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  let L := E.length + F.length + 4
  have hl (s t : Bool) : (W s t).length = L := by
    simp only [W, Walk.length_append, hA2, hC2, L]; omega
  have hi : E.length+1+(F.length+1)+2 = L := by dsimp [L]; omega
  have hmin' (a) (p : M.Walk a a) (hp : p.IsCycle) (ho : Odd (p.edges.toFinset ∩ Q).card) :
      E.length+1+(F.length+1)+2 ≤ p.length := by simpa only [hi,hl] using hmin a p hp ho
  have hpool : cyclePool M Q L =
      Finset.univ.image (fun st : Bool × Bool => (W st.1 st.2).edges.toFinset) :=
    pool_eq_windings M Q L W hl hcyc hodd
      (fun a p hp ho he => hexh a p hp ho (he.trans (hl true true).symm))
  obtain ⟨heA, hadA1, hadA2⟩ := two_walk_edges (A true) (hA2 true) _ (hsA true)
  obtain ⟨heC, hadC1, hadC2⟩ := two_walk_edges (C true) (hC2 true) _ (hsC true)
  have hκ : slotCount τ (W true true).edges.toFinset (E.length + 1) (F.length + 1)
      (pA true) (pC true) ≠ 0 :=
    twin_slot τ M hLow E F (pA true) (pC true) _ hE hF (hLow _ _ hadA1) (hLow _ _ hadA2.symm)
      (hLow _ _ hadC1) (hLow _ _ hadC2.symm)
      (by simp only [W, Walk.edges_append, heA, heC])
  have q1 : (pA true : Fin n) = xt := by simpa [hsA] using e1
  have q2 : (pA false : Fin n) = xf := by simpa [hsA] using e2
  have q3 : (pC true : Fin n) = yt := by simpa [hsC] using e3
  have q4 : (pC false : Fin n) = yf := by simpa [hsC] using e4
  subst q1 q2 q3 q4
  intro p q hp' hq' hB
  refine product_dichotomy (fun k => walkRow G k (pA true) - walkRow G k (pA false))
    (fun k => walkRow G k (pC true) - walkRow G k (pC false))
    (slotCount τ (W true true).edges.toFinset (E.length + 1) (F.length + 1) (pA true) (pC true) : ℝ)
    (slotCount τ (W true true).edges.toFinset (E.length + 1) (F.length + 1) (pC true) (pA true) : ℝ)
    (by exact_mod_cast Nat.pos_of_ne_zero hκ) (Nat.cast_nonneg _) (n - (E.length + F.length + 4))
    ?_ p q hp' hq' (by omega)
  intro p q hp' hq' hB
  have h0 : ∑ x, ∑ y, walkRow G p x * walkRow G q y *
      imbalance G (twist G τ Q) τ (E.length+1+1) (F.length+1+1) x y = 0 :=
    opened_weight_zero G τ ht ha Q hQ hc (by omega) (by omega) hp' hq' (by omega)
  have hsl := weight_slice G τ ht hf ha Q hQ (E.length+1) (F.length+1) hmin'
    (fun x y => walkRow G p x * walkRow G q y)
    (fun x y => by simp only [walkRow_invariant G τ ha])
    (fun x y => by simp only [walkRow_invariant G τ ha])
  rw [h0, sign_split] at hsl
  have hx := four_extract_gen G τ (E.length + 1) (F.length + 1)
    (fun x y : Low τ => walkRow G p x * walkRow G q y) (cyclePool M Q L)
    (fun s t => (W s t).edges.toFinset) pA pC hpool hrA hrC hnot hne
    (fun s t => slot_pos τ M hLow (W s t) _ _ (by rw [hl]; omega) (pA s) (hin s t).1)
    (fun s t => slot_pos τ M hLow (W s t) _ _ (by rw [hl]; omega) (pC t) (hin s t).2)
    hpk.2.1
  simp only [hi] at hsl
  have h3 := hsl.trans (congrArg (fun t : ℝ => -2 * t) hx)
  beta_reduce at h3
  have h4 := (mul_eq_zero.mp h3.symm).resolve_left (by norm_num)
  have hσ : signSet G (W true true).edges.toFinset ≠ 0 := by
    rcases sign_cases G (W true true).edges.toFinset with h | h <;> rw [h] <;> norm_num
  have hfin := (mul_eq_zero.mp h4).resolve_left hσ
  beta_reduce
  linear_combination hfin

/- ----- integral H1 on the twin indicator (integer test function, no real bridge) ----- -/

/-- Integer walk counts, by exactly the recurrence in the H1 hypothesis. -/
def walkZ {n} (G : SimpleGraph (Fin n)) : ℕ → Fin n → ℤ
  | 0 => fun _ => 1
  | k+1 => fun x => ∑ y, Set.indicator (G.neighborSet x) (walkZ G k) y

lemma walkZ_cast {n} (G : SimpleGraph (Fin n)) (k : ℕ) (x : Fin n) :
    ((walkZ G k x : ℤ) : ℝ) = walkRow G k x := by
  induction k generalizing x with
  | zero => simp [walkZ, walkRow, walkEntry, Matrix.one_apply]
  | succ k ih =>
    have hr : walkRow G (k+1) x = ∑ z, G.adjMatrix ℝ x z * walkRow G k z := by
      simp only [walkRow, walkEntry, pow_succ', Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hr]
    simp only [walkZ, Int.cast_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [← ih z, adjMatrix_apply]
    by_cases hz : G.Adj x z
    · simp [Set.indicator_apply, hz]
    · simp [Set.indicator_apply, hz]

/-- Integer indicator difference of two τ-orbits, given by their lower representatives. -/
def twinInd {n} (τ : Equiv.Perm (Fin n)) (a b : Low τ) : Fin n → ℤ :=
  fun x => (if min x (τ x) = (a : Fin n) then 1 else 0) - (if min x (τ x) = (b : Fin n) then 1 else 0)

lemma twinInd_inv {n} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (a b : Low τ)
    (x : Fin n) : twinInd τ a b (τ x) = twinInd τ a b x := by
  simp only [twinInd, ht x, min_comm (τ x) x]

lemma twinInd_low {n} (τ : Equiv.Perm (Fin n)) (a b x : Low τ) :
    twinInd τ a b x = (if x = a then 1 else 0) - (if x = b then 1 else 0) := by
  simp only [twinInd, min_eq_left x.2.le, Subtype.ext_iff]

lemma twin_pair_sum {n} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x)
    (a b : Low τ) (r : Fin n → ℝ) (hr : ∀ x, r (τ x) = r x) :
    ∑ x, ((twinInd τ a b x : ℤ) : ℝ) * r x = 2 * (r a - r b) := by
  rw [sum_on_sheets τ ht hf _ (fun x => by rw [twinInd_inv τ ht, hr])]
  congr 1
  simp only [twinInd_low, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

lemma deg_inv {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (x : Fin n) :
    (G.neighborSet (τ x)).ncard = (G.neighborSet x).ncard := by
  have h : G.neighborSet (τ x) = τ '' G.neighborSet x := by
    ext y
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro h
      refine ⟨τ y, ?_, ht y⟩
      have := ha x (τ y)
      rw [ht y] at this
      exact this.mp h
    · rintro ⟨z, hz, rfl⟩; exact (ha x z).mpr hz
  rw [h, Set.ncard_image_of_injective _ τ.injective]

/-- Integral H1, applied to the integer twin indicator: two distinct τ-orbits are separated
by some walk count or by the degree. No real-coefficient version of H1 is used. -/
theorem h1_split {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (h1 : ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) →
      (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
      ∀ f : Fin n → ℤ, (∀ k, ∑ x, f x * w k x = 0) →
      (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
      ∀ x, f (τ x) = -f x)
    (a b : Low τ) (hab : a ≠ b) :
    (∃ k, walkRow G k a ≠ walkRow G k b) ∨
      (G.neighborSet (a : Fin n)).ncard ≠ (G.neighborSet (b : Fin n)).ncard := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hw, hd⟩ := hcon
  have key := h1 (walkZ G) (fun x => rfl) (fun k x => rfl) (twinInd τ a b) ?_ ?_ a
  · rw [twinInd_inv τ ht, twinInd_low] at key
    simp [hab] at key
  · intro k
    apply Int.cast_injective (α := ℝ)
    push_cast
    simp only [walkZ_cast]
    rw [twin_pair_sum τ ht hf a b (walkRow G k) (walkRow_invariant G τ ha k), hw k]
    ring
  · intro j
    apply Int.cast_injective (α := ℝ)
    have hx (x : Fin n) : ((Set.indicator {y : Fin n | (G.neighborSet y).ncard = j}
        (twinInd τ a b) x : ℤ) : ℝ) =
        ((twinInd τ a b x : ℤ) : ℝ) * (if (G.neighborSet x).ncard = j then 1 else 0) := by
      by_cases h : (G.neighborSet x).ncard = j
      · rw [Set.indicator_of_mem (show x ∈ {y : Fin n | (G.neighborSet y).ncard = j} from h),
          if_pos h, mul_one]
      · rw [Set.indicator_of_notMem (show x ∉ {y : Fin n | (G.neighborSet y).ncard = j} from h),
          if_neg h, mul_zero, Int.cast_zero]
    rw [Int.cast_sum, Finset.sum_congr rfl (fun x _ => hx x),
      twin_pair_sum τ ht hf a b (fun x => if (G.neighborSet x).ncard = j then 1 else 0)
        (fun x => by simp only [deg_inv G τ ht ha]), hd]
    simp

open Classical in
/-- In the ring setting with p = q = 2 the two middle vertices of the A-routes, and those of
the C-routes, are each separated by a walk count or by the degree. -/
theorem ring_h1_split :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G _ _ RA RC _ _ =>
        ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
          (RC true)[1]? = some yt → (RC false)[1]? = some yf →
          ((∃ k, walkRow G k xt ≠ walkRow G k xf) ∨
            (G.neighborSet xt).ncard ≠ (G.neighborSet xf).ncard) ∧
          ((∃ k, walkRow G k yt ≠ walkRow G k yf) ∨
            (G.neighborSet yt).ncard ≠ (G.neighborSet yf).ncard)) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh xt xf yt yf e1 e2 e3 e4
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, hrA, hrC, hnot, hne, hin⟩ :=
    winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  have hinE (s t : Bool) : (∃ e ∈ (W s t).edges.toFinset, (pA s : Fin n) ∈ e) ∧
      (∃ e ∈ (W s t).edges.toFinset, (pC t : Fin n) ∈ e) := by
    have hl : (W s t).length = E.length + F.length + 2 + 2 := by
      simp only [W, Walk.length_append, hA2, hC2]; omega
    obtain ⟨y, hy⟩ := slot_pos τ M hLow (W s t) E.length (F.length + 2) (by rw [hl]; omega)
      (pA s) (hin s t).1
    obtain ⟨y', hy'⟩ := slot_pos τ M hLow (W s t) E.length (F.length + 2) (by rw [hl]; omega)
      (pC t) (hin s t).2
    exact ⟨(slot_support _ _ _ _ _ hy).1, (slot_support _ _ _ _ _ hy').1⟩
  have hAA : pA true ≠ pA false := by
    intro h
    obtain ⟨e, he, hx⟩ := (hinE false true).1
    exact (hnot false true e he).1 (h ▸ hx)
  have hCC : pC true ≠ pC false := by
    intro h
    obtain ⟨e, he, hx⟩ := (hinE true false).2
    exact (hnot true false e he).2 (h ▸ hx)
  have q1 : (pA true : Fin n) = xt := by simpa [hsA] using e1
  have q2 : (pA false : Fin n) = xf := by simpa [hsA] using e2
  have q3 : (pC true : Fin n) = yt := by simpa [hsC] using e3
  have q4 : (pC false : Fin n) = yf := by simpa [hsC] using e4
  subst q1 q2 q3 q4
  exact ⟨h1_split G τ ht hf ha h1 (pA true) (pA false) hAA,
    h1_split G τ ht hf ha h1 (pC true) (pC false) hCC⟩

lemma walkRow_one {n} (G : SimpleGraph (Fin n)) (x : Fin n) :
    walkRow G 1 x = ((G.neighborSet x).ncard : ℝ) := by
  have h : G.neighborSet x = ↑(Finset.univ.filter (fun y => G.Adj x y)) := by ext y; simp
  rw [h, Set.ncard_coe_finset]
  simp [walkRow, walkEntry, adjMatrix_apply]

open Classical in
/-- Separation budget in the ring setting with p = q = 2 and both connectors of positive
length: each twin pair is separated by a positive-length walk count (integral H1), and no
two separating lengths fit into the vertex budget of the two-tip test. -/
theorem ring_twin_budget :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G _ _ RA RC e f => 0 < e → 0 < f →
        ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
          (RC true)[1]? = some yt → (RC false)[1]? = some yf →
          (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ walkRow G p xt ≠ walkRow G p xf ∧
            walkRow G q yt ≠ walkRow G q yf) ∧
          ∀ p q : ℕ, 0 < p → 0 < q → walkRow G p xt ≠ walkRow G p xf →
            walkRow G q yt ≠ walkRow G q yf → n ≤ e + f + 4 + p + q) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf yt yf e1 e2 e3 e4
  have hs := ring_h1_split n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh xt xf yt yf e1 e2 e3 e4
  have hd := ring_walk_twin n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf yt yf e1 e2 e3 e4
  have sep : ∀ a b : Fin n, ((∃ k, walkRow G k a ≠ walkRow G k b) ∨
      (G.neighborSet a).ncard ≠ (G.neighborSet b).ncard) →
      ∃ k, 0 < k ∧ walkRow G k a ≠ walkRow G k b := by
    rintro a b (⟨k, hk⟩ | hdeg)
    · refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
      rintro rfl
      exact hk (by simp [walkRow, walkEntry, Matrix.one_apply])
    · exact ⟨1, one_pos, by rw [walkRow_one, walkRow_one]; exact_mod_cast hdeg⟩
  obtain ⟨p, hp0, hpn⟩ := sep _ _ hs.1
  obtain ⟨q, hq0, hqn⟩ := sep _ _ hs.2
  refine ⟨⟨p, q, hp0, hq0, hpn, hqn⟩, ?_⟩
  intro p q hp0 hq0 hpn hqn
  by_contra hlt
  push Not at hlt
  exact (mul_ne_zero (sub_ne_zero.mpr hpn) (sub_ne_zero.mpr hqn)) (hd p q hp0 hq0 hlt)

open Classical in
/-- Candidate (a Prop, not a theorem): some pair of separating walk lengths fits the budget. -/
def RingSeparationBudget : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun n G _ _ RA RC e f => 0 < e → 0 < f →
      ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
        (RC true)[1]? = some yt → (RC false)[1]? = some yf →
        ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ walkRow G p xt ≠ walkRow G p xf ∧
          walkRow G q yt ≠ walkRow G q yf ∧ e + f + 4 + p + q < n)

/-- Under the candidate budget the ring setting with p = q = 2 and positive connectors has
no instance. -/
theorem ring_empty_of_budget : RingSeparationBudget →
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False) := by
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, -⟩ := winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  obtain ⟨p, q, hp0, hq0, hpn, hqn, hlt⟩ := H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF (pA true) (pA false) (pC true) (pC false) (by simp [hsA]) (by simp [hsA]) (by simp [hsC]) (by simp [hsC])
  have hb := (ring_twin_budget n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF (pA true) (pA false) (pC true) (pC false) (by simp [hsA]) (by simp [hsA]) (by simp [hsC]) (by simp [hsC])).2 p q hp0 hq0 hpn hqn
  omega

/- ----- the twin chord is the twin moment of `RingJointMoments` ----- -/

open ProductPatternRing in
lemma twinDiff_inv {n} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (R : Bool → List (Fin n)) (x : Fin n) : twinDiff τ R (τ x) = twinDiff τ R x := by
  simp only [twinDiff, ht x, min_comm (τ x) x]

open ProductPatternRing in
lemma twinDiff_low {n} (τ : Equiv.Perm (Fin n)) (R : Bool → List (Fin n)) (a b : Low τ)
    (ha : (R true)[1]? = some (a : Fin n)) (hb : (R false)[1]? = some (b : Fin n)) (x : Low τ) :
    twinDiff τ R x = (if a = x then 1 else 0) - (if b = x then 1 else 0) := by
  simp only [twinDiff, ha, hb, min_eq_left x.2.le, Option.some.injEq, Subtype.ext_iff]

lemma ind_sum {α : Type*} [Fintype α] [DecidableEq α] (a b c d : α) (f : α → α → ℝ) :
    ∑ p : α × α, 4 * (((if a = p.1 then 1 else 0) - (if b = p.1 then 1 else 0)) * f p.1 p.2 *
      ((if c = p.2 then 1 else 0) - (if d = p.2 then 1 else 0))) =
      4 * (f a c + f b d - f a d - f b c) := by
  rw [Fintype.sum_prod_type]
  simp only [sub_mul, mul_sub, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

open ProductPatternRing in
/-- The twin moment of `RingJointMoments` is four times the twin second difference of the
even weight at the (lower-sheet) middle vertices. -/
theorem twin_moment_eq {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (RA RC : Bool → List (Fin n)) (m : ℕ) (xt xf yt yf : Low τ)
    (h1 : (RA true)[1]? = some (xt : Fin n)) (h2 : (RA false)[1]? = some (xf : Fin n))
    (h3 : (RC true)[1]? = some (yt : Fin n)) (h4 : (RC false)[1]? = some (yf : Fin n)) :
    twinDiff τ RA ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec (twinDiff τ RC) =
      4 * (evenE G τ m xt yt + evenE G τ m xf yf - evenE G τ m xt yf - evenE G τ m xf yt) := by
  have hy (x : Fin n) : ∑ y, walkEntry G m x y * twinDiff τ RC y =
      ∑ y, evenE G τ m x y * twinDiff τ RC y := by
    have flip := Equiv.sum_comp τ (fun y => walkEntry G m x y * twinDiff τ RC y)
    simp only [twinDiff_inv τ ht] at flip
    have h : ∑ y, evenE G τ m x y * twinDiff τ RC y =
        (∑ y, walkEntry G m x y * twinDiff τ RC y +
          ∑ y, walkEntry G m x (τ y) * twinDiff τ RC y) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by unfold evenE; ring
    rw [h, flip]; ring
  calc
    _ = ∑ x, ∑ y, twinDiff τ RA x * evenE G τ m x y * twinDiff τ RC y := by
      simp only [dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl; intro x _
      have h := hy x
      simp only [walkEntry] at h
      rw [h, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _; ring
    _ = ∑ p : Low τ × Low τ, 4 * (twinDiff τ RA p.1 * evenE G τ m p.1 p.2 * twinDiff τ RC p.2) :=
      endpoint_sheets τ ht hf (fun x y => twinDiff τ RA x * evenE G τ m x y * twinDiff τ RC y)
        (fun x y => by simp only [twinDiff_inv τ ht, even_left G τ ht ha])
        (fun x y => by simp only [twinDiff_inv τ ht, even_right G τ ht])
    _ = _ := by
      simp only [twinDiff_low τ RA xt xf h1 h2, twinDiff_low τ RC yt yf h3 h4]
      exact ind_sum xt xf yt yf (fun x y : Low τ => evenE G τ m x y)

open Classical in
/-- The window part of `B2 = RingJointMoments (fun e f => e + f + 2)`, verbatim twin-moment
form, restricted to max e f + 2 < m ≤ e + f + 2. A Prop, not a theorem. -/
def TwinMomentWindow : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ _ RA RC e f => ∀ m : ℕ, e + 2 < m → f + 2 < m → m ≤ e + f + 2 →
      ProductPatternRing.twinDiff τ RA ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec
        (ProductPatternRing.twinDiff τ RC) = 0)

theorem twin_iff_moment : TwinChordBalance ↔ TwinMomentWindow := by
  constructor <;> intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm <;>
    have hH := H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm <;>
    have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1) <;>
    have hA2 : ∀ s, (A s).length = 2 := (by intro s; cases s <;> simp [hA, hlen.1]) <;>
    have hC2 : ∀ t, (C t).length = 2 := (by intro t; cases t <;> simp [hC, hlen.2]) <;>
    obtain ⟨pA, pC, hsA, hsC, -⟩ := winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc <;>
    have key := twin_moment_eq G τ ht hf ha (fun s => (A s).support) (fun t => (C t).support) m
      (pA true) (pA false) (pC true) (pC false) (by simp [hsA]) (by simp [hsA]) (by simp [hsC])
      (by simp [hsC])
  · have h := hH (pA true) (pA false) (pC true) (pC false) (by simp [hsA]) (by simp [hsA])
      (by simp [hsC]) (by simp [hsC])
    rw [key]; linarith
  · intro xt xf yt yf e1 e2 e3 e4
    have q1 : (pA true : Fin n) = xt := by simpa [hsA] using e1
    have q2 : (pA false : Fin n) = xf := by simpa [hsA] using e2
    have q3 : (pC true : Fin n) = yt := by simpa [hsC] using e3
    have q4 : (pC false : Fin n) = yf := by simpa [hsC] using e4
    subst q1 q2 q3 q4
    rw [key] at hH; linarith

/-- The leading sector vanishes on the window exactly when the window part of the twin
moments of `B2` vanishes. Both sides are open candidates; this is the shortest-sector and
sign extraction only. -/
theorem leading_iff_moment : B2Window.LeadingSectorVanishing ↔ TwinMomentWindow :=
  leading_iff_twin.trans twin_iff_moment


/-- The window statement is literally a restriction of `B2`. -/
theorem window_of_B2 :
    ProductPatternRing.RingJointMoments (fun e f => e + f + 2) → TwinMomentWindow := by
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m _ _ hm
  exact H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m hm

/-- A sufficient (not known to be necessary) route to the window part of `B2`. -/
theorem window_of_budget : RingSeparationBudget → TwinMomentWindow := by
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm
  exact (ring_empty_of_budget H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh (by omega) (by omega)).elim


end
end B2Leading

/- ===== r27d1 additions: is the ring setting inhabited? ===== -/
namespace B2Ring
open SimpleGraph B2Window B2Leading Classical
noncomputable section

lemma walkRow_succ {n} (G : SimpleGraph (Fin n)) (k : ℕ) (x : Fin n) :
    walkRow G (k+1) x = ∑ z, G.adjMatrix ℝ x z * walkRow G k z := by
  simp only [walkRow, walkEntry, pow_succ', Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Walk counts are isomorphism invariants. -/
lemma walkRow_iso {n} (G K : SimpleGraph (Fin n)) (φ : G ≃g K) (k : ℕ) (x : Fin n) :
    walkRow K k (φ x) = walkRow G k x := by
  induction k generalizing x with
  | zero => simp [walkRow, walkEntry, Matrix.one_apply]
  | succ k ih =>
    rw [walkRow_succ, walkRow_succ, ← Equiv.sum_comp φ.toEquiv]
    apply Finset.sum_congr rfl; intro z _
    have h : K.Adj (φ x) (φ z) ↔ G.Adj x z := φ.map_rel_iff
    simp only [adjMatrix_apply, RelIso.coe_fn_toEquiv, h, ih]

lemma low_min {n} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x)
    (x : Fin n) : min x (τ x) < τ (min x (τ x)) := by
  rcases lt_or_gt_of_ne (hf x) with h | h
  · rw [min_eq_right h.le, ht x]; exact h
  · rw [min_eq_left h.le]; exact h

lemma inv_min {n} {α : Type*} (τ : Equiv.Perm (Fin n)) (r : Fin n → α) (hr : ∀ x, r (τ x) = r x)
    (x : Fin n) : r (min x (τ x)) = r x := by
  rcases le_total x (τ x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hr]

lemma fib_cases {n} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (a b : Fin n)
    (h : min a (τ a) = min b (τ b)) : a = b ∨ a = τ b := by
  rcases le_total a (τ a) with h1 | h1 <;> rcases le_total b (τ b) with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] at h
  · exact Or.inl h
  · exact Or.inr h
  · right; rw [← h, ht a]
  · left; exact τ.injective h

/-- Under integral H1 (used only through `h1_split` on integer twin indicators), an
isomorphism from `G` to a matching twist preserves every τ-orbit: walk counts and degrees
of the twist agree with those of `G`, and they separate distinct orbits. -/
theorem iso_fiber {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (h1 : ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) →
      (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
      ∀ f : Fin n → ℤ, (∀ k, ∑ x, f x * w k x = 0) →
      (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
      ∀ x, f (τ x) = -f x)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (φ : G ≃g twist G τ Q) (x : Fin n) : min (φ x) (τ (φ x)) = min x (τ x) := by
  by_contra hne
  let a : Low τ := ⟨min (φ x) (τ (φ x)), low_min τ ht hf _⟩
  let b : Low τ := ⟨min x (τ x), low_min τ ht hf _⟩
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have hw (k : ℕ) : walkRow G k a = walkRow G k b := by
    change walkRow G k (min (φ x) (τ (φ x))) = walkRow G k (min x (τ x))
    rw [inv_min τ (walkRow G k) (walkRow_invariant G τ ha k),
      inv_min τ (walkRow G k) (walkRow_invariant G τ ha k),
      ← walkRow_twist G τ ht ha Q hQ k (φ x), walkRow_iso G _ φ k x]
  rcases h1_split G τ ht hf ha h1 a b hab with ⟨k, hk⟩ | hd
  · exact hk (hw k)
  · apply hd
    have h := hw 1
    rw [walkRow_one, walkRow_one] at h
    exact_mod_cast h

/-- Integral-H1 version of Prop ISO (compare the checked `S_found_matching_twist_iso_cut`,
which assumes real H1): a matching twist isomorphic to `G` is the twist on a cut. -/
theorem iso_twist_cut {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (h1 : ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) →
      (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
      ∀ f : Fin n → ℤ, (∀ k, ∑ x, f x * w k x = 0) →
      (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
      ∀ x, f (τ x) = -f x)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet)
    (φ : G ≃g twist G τ Q) :
    ∃ S : Finset (Fin n), Q = (matching G τ ⊓
      SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset := by
  have ht' : ∀ x, τ (τ x) = x := ht
  have hfib := iso_fiber G τ ht hf ha h1 Q hQ φ
  let S : Finset (Fin n) := Finset.univ.filter (fun i => φ i = τ i)
  have hS (i : Fin n) : i ∈ S ↔ φ i = τ i := by simp [S]
  have cross (u v) : G.Adj (τ u) v ↔ G.Adj u (τ v) := by simpa only [ht'] using ha u (τ v)
  have key (i j : Fin n) (hi : i < τ i) (hj : j < τ j) (hne : i ≠ j)
      (hd : ¬ (G.Adj i j ↔ G.Adj i (τ j))) :
      s(i, j) ∈ Q ↔ ((i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S)) := by
    have hφ : (twist G τ Q).Adj (φ i) (φ j) ↔ G.Adj i j := φ.map_rel_iff
    rw [twist_adj G τ ht ha Q hQ] at hφ
    have hmask : (mask τ Q).Adj (φ i) (φ j) ↔ s(i, j) ∈ Q := by
      simp only [mask, comap_adj, fromEdgeSet_adj, hfib, min_eq_left hi.le, min_eq_left hj.le,
        Finset.mem_coe, ne_eq, hne, not_false_eq_true, and_true]
    have hi' := fib_cases τ ht (φ i) i (by rw [hfib])
    have hj' := fib_cases τ ht (φ j) j (by rw [hfib])
    have c2 := ha i j
    have c1 := cross i j
    rw [hS, hS]
    by_cases hq : s(i, j) ∈ Q
    · rw [if_pos (hmask.mpr hq)] at hφ
      rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;>
        simp only [hi', hj', ht'] at hφ ⊢ <;>
        simp only [hq, true_iff, (hf i).symm, (hf j).symm, hf i, hf j, not_true_eq_false,
          not_false_eq_true, and_true, and_false, or_false, false_or, true_and, false_and] <;>
        tauto
    · rw [if_neg (fun h => hq (hmask.mp h))] at hφ
      rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;>
        simp only [hi', hj', ht'] at hφ ⊢ <;>
        simp only [hq, false_iff, (hf i).symm, (hf j).symm, hf i, hf j, not_true_eq_false,
          not_false_eq_true, and_true, and_false, or_false, false_or, true_and, false_and] <;>
        tauto
  refine ⟨S, ?_⟩
  ext e
  induction e using Sym2.ind with | _ i j => ?_
  simp only [Set.Finite.mem_toFinset, mem_edgeSet, inf_adj, fromRel_adj]
  constructor
  · intro hq
    have hM : (matching G τ).Adj i j := hQ hq
    have hM' := hM
    simp only [matching, fromRel_adj] at hM'
    obtain ⟨hne, h | h⟩ := hM'
    · exact ⟨hM, hne, (key i j h.1 h.2.1 hne h.2.2).mp hq⟩
    · have := (key j i h.1 h.2.1 hne.symm h.2.2).mp (by rwa [Sym2.eq_swap])
      exact ⟨hM, hne, this.symm⟩
  · rintro ⟨hM, hne, hs⟩
    have hM' := hM
    simp only [matching, fromRel_adj] at hM'
    obtain ⟨-, h | h⟩ := hM'
    · exact (key i j h.1 h.2.1 hne h.2.2).mpr hs
    · have := (key j i h.1 h.2.1 hne.symm h.2.2).mpr hs.symm
      rwa [Sym2.eq_swap]

/-- ANSWER, part 1 (every side condition `P`, every connector length): in the ring setting
the matching twist is not isomorphic to `G`. -/
theorem ring_not_iso (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    ProductPatternRing.RingSettingFEmpty P
      (fun _ G τ Q _ _ _ _ => ¬ Nonempty (G ≃g twist G τ Q)) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  rintro ⟨φ⟩
  obtain ⟨S, hS⟩ := iso_twist_cut G τ ht hf ha h1 Q hQ φ
  exact hnc S hS

/-- ANSWER, part 2: every instance of the ring setting is a non-reconstructible graph on at
least three vertices, i.e. a counterexample to the Kelly–Ulam conjecture. -/
theorem ring_not_reconstructible (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    ProductPatternRing.RingSettingFEmpty P
      (fun _ G _ _ _ _ _ _ => ¬ Recon.Reconstructible G) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hR
  exact ring_not_iso P n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
    (hR (twist G τ Q) ⟨Equiv.refl _, hc⟩)

/-- Emptiness of the whole ring setting is implied by the conjecture itself. This settles the
vacuity question only; it is circular as a route to the conjecture and must not be used as one. -/
theorem ring_empty_of_conjecture (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    Recon.ReconstructionConjecture →
      ProductPatternRing.RingSettingFEmpty P (fun _ _ _ _ _ _ _ _ => False) := by
  intro hRC n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  exact ring_not_reconstructible P n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh (hRC n hn G)

/-- Emptiness of the positive-connector ring setting gives the window of `B2` in twin-moment
form (the cases e = 0 or f = 0 have an empty window, `leading_window_nonempty`). -/
theorem window_of_empty :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False) → TwinMomentWindow := by
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m ha' hb' hm
  have hpos := (leading_window_nonempty E.length F.length).mp ⟨m, ha', hb', hm⟩
  exact (H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hpos.1 hpos.2).elim

theorem twin_chord_of_empty :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False) → TwinChordBalance :=
  fun H => twin_iff_moment.mpr (window_of_empty H)

theorem leading_of_empty :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False) → B2Window.LeadingSectorVanishing :=
  fun H => leading_iff_moment.mpr (window_of_empty H)

end
end B2Ring


/- ===== r27d1 additions, part 2: order bound and Krylov bound ===== -/
namespace B2Ring
open SimpleGraph B2Window B2Leading Classical
noncomputable section

lemma card_low {n} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) :
    n = 2 * Fintype.card (Low τ) := by
  have h := sum_on_sheets τ ht hf (fun _ => 1) (fun _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- A cycle of the matching graph together with two further lower vertices off the cycle:
all of them and their mates are distinct. Injection as in `B2Window.twice_cycle_length_le`
(`notes/sketches/<s>/deep/b2_window_r25d2/source.lean:467`, compiled locally there),
adapted to the lower sheet. -/
lemma cycle_plus_two {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) {v} (w : (matching G τ).Walk v v)
    (hw : w.IsCycle) (x y : Low τ) (hxy : x ≠ y) (hx : (x : Fin n) ∉ w.support)
    (hy : (y : Fin n) ∉ w.support) : 2 * (w.length + 2) ≤ n := by
  let r : Fin w.length → Low τ := fun j => ⟨w.getVert j,
    (w.adj_getVert_succ j.isLt).2.elim (fun h => h.1) (fun h => h.2.1)⟩
  have hinj : Function.Injective r := by
    intro j k h
    apply Fin.ext
    exact hw.getVert_injOn' (by change j.val ≤ _; omega) (by change k.val ≤ _; omega)
      (congrArg Subtype.val h)
  have hys : y ∉ Finset.univ.image r := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact hy (by rw [← hj]; exact w.getVert_mem_support _)
  have hxs : x ∉ insert y (Finset.univ.image r) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨hxy, ?_⟩
    intro j hj
    exact hx (by rw [← hj]; exact w.getVert_mem_support _)
  have hcard : (insert x (insert y (Finset.univ.image r))).card = w.length + 2 := by
    rw [Finset.card_insert_of_notMem hxs, Finset.card_insert_of_notMem hys,
      Finset.card_image_of_injective _ hinj]
    simp
  have h1 := Finset.card_le_univ (insert x (insert y (Finset.univ.image r)))
  have h2 := card_low τ ht hf
  omega

/-- Order bound in the ring setting with p = q = 2 (any connector lengths): the four windings
use `e + f + 6` lower vertices, so `2 (e + f + 6) ≤ n`. -/
theorem ring_order_bound :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n _ _ _ _ _ e f => 2 * (e + f + 6) ≤ n) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, hrA, hrC, hnot, hne, hin⟩ :=
    winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  have hl : (W true true).length = E.length + F.length + 4 := by
    simp only [W, Walk.length_append, hA2, hC2]; omega
  have hnil : ¬ (W true true).Nil := by
    rw [Walk.not_nil_iff_lt_length, hl]; omega
  have hoff (r : Low τ) (hr : ∀ e ∈ (W true true).edges.toFinset, (r : Fin n) ∉ e) :
      (r : Fin n) ∉ (W true true).support := by
    intro hmem
    obtain ⟨e, he, hre⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hmem
    exact hr e (List.mem_toFinset.mpr he) hre
  have key := cycle_plus_two G τ ht hf (W true true) (hcyc true true) (pA false) (pC false)
    (hne false false) (hoff _ (fun e he => (hnot true true e he).1))
    (hoff _ (fun e he => (hnot true true e he).2))
  change 2 * ((W true true).length + 2) ≤ n at key
  rw [hl] at key
  omega

/-- Splitting a sum over all vertices into the two sheets (no invariance needed). -/
lemma sum_two_sheets {n : ℕ} (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (g : Fin n → ℝ) :
    ∑ x, g x = ∑ x : Low τ, (g x + g (τ x)) := by
  have h := sum_on_sheets τ ht hf (fun x => (g x + g (τ x)) / 2)
    (fun x => by simp only [ht x]; ring)
  have h2 : ∑ x, (g x + g (τ x)) / 2 = ∑ x, g x := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp τ g]; ring
  rw [← h2, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Quotient matrix on the lower sheet. -/
def quotMat {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) : Matrix (Low τ) (Low τ) ℝ :=
  fun i j => G.adjMatrix ℝ i j + G.adjMatrix ℝ i (τ j)

lemma walkRow_quot {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (k : ℕ) (i : Low τ) :
    walkRow G k i = ((quotMat G τ) ^ k).mulVec (fun _ => 1) i := by
  induction k generalizing i with
  | zero => simp [walkRow, walkEntry, Matrix.one_apply]
  | succ k ih =>
    rw [walkRow_succ, sum_two_sheets τ ht hf, pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro j _
    have hj := ih j
    simp only [Matrix.mulVec, dotProduct] at hj
    rw [walkRow_invariant G τ ha, hj, quotMat]; ring

/-- Cayley–Hamilton closure: a functional that kills `B^k v` for all `k` below the size of
the matrix kills it for every `k`. -/
lemma krylov_closure {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (c v : ι → ℝ)
    (h : ∀ k < Fintype.card ι, c ⬝ᵥ (B ^ k).mulVec v = 0) (k : ℕ) :
    c ⬝ᵥ (B ^ k).mulVec v = 0 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp [dotProduct]
  have hmon := B.charpoly_monic
  have hne : B.charpoly ≠ 1 := by
    intro h1
    have := B.charpoly_natDegree_eq_dim
    rw [h1, Polynomial.natDegree_one] at this
    omega
  have hdeg := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hmon hne
  rw [B.charpoly_natDegree_eq_dim] at hdeg
  have hsplit := Polynomial.modByMonic_add_div (Polynomial.X ^ k) B.charpoly
  have hev : B ^ k = Polynomial.aeval B (Polynomial.X ^ k %ₘ B.charpoly) := by
    have := congrArg (Polynomial.aeval B) hsplit
    simp only [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero, map_pow,
      Polynomial.aeval_X] at this
    exact this.symm
  rw [hev, Polynomial.aeval_eq_sum_range' hdeg, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Matrix.smul_mulVec, dotProduct_smul, h i (Finset.mem_range.mp hi), smul_zero]

/-- Krylov bound for walk counts: two vertices whose walk counts agree for all lengths
`k` with `2 (k + 1) ≤ n` (i.e. `k ≤ n/2 − 1`) have all walk counts equal. -/
theorem walk_krylov {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (a b : Low τ) (h : ∀ k, 2 * (k + 1) ≤ n → walkRow G k a = walkRow G k b) (k : ℕ) :
    walkRow G k a = walkRow G k b := by
  have hn := card_low τ ht hf
  have hc (k : ℕ) : (Pi.single a 1 - Pi.single b 1 : Low τ → ℝ) ⬝ᵥ
      ((quotMat G τ) ^ k).mulVec (fun _ => 1) = walkRow G k a - walkRow G k b := by
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul,
      ← walkRow_quot G τ ht hf ha, ← walkRow_quot G τ ht hf ha]
  have key := krylov_closure (quotMat G τ) (Pi.single a 1 - Pi.single b 1) (fun _ => 1)
    (fun k hk => by rw [hc, h k (by omega), sub_self]) k
  rw [hc] at key
  exact sub_eq_zero.mp key

/-- STRUCTURE of every instance of the ring setting with p = q = 2 and both connectors of
positive length (with N = n/2 orbits and L = e + f + 4):
 (1) `G` is not reconstructible;
 (2) `2 (L + 2) ≤ n`;
 (3) each twin pair is separated by a walk count of some length in `[1, n/2 − 1]`;
 (4) any two separating lengths satisfy `n ≤ L + p + q`;
 (5) the two twins of each pair have equal walk counts for every length `k` with
     `2 (k + L) ≤ n`, in particular (by (2)) for `k = 1, 2`: equal degrees. -/
theorem ring_structure :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G _ _ RA RC e f => 0 < e → 0 < f →
        ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
          (RC true)[1]? = some yt → (RC false)[1]? = some yf →
          ¬ Recon.Reconstructible G ∧
          2 * (e + f + 6) ≤ n ∧
          (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ 2 * (p + 1) ≤ n ∧ 2 * (q + 1) ≤ n ∧
            walkRow G p xt ≠ walkRow G p xf ∧ walkRow G q yt ≠ walkRow G q yf) ∧
          (∀ p q : ℕ, 0 < p → 0 < q → walkRow G p xt ≠ walkRow G p xf →
            walkRow G q yt ≠ walkRow G q yf → n ≤ e + f + 4 + p + q) ∧
          (∀ k : ℕ, 2 * (k + (e + f + 4)) ≤ n →
            walkRow G k xt = walkRow G k xf ∧ walkRow G k yt = walkRow G k yf) ∧
          (G.neighborSet xt).ncard = (G.neighborSet xf).ncard ∧
          (G.neighborSet yt).ncard = (G.neighborSet yf).ncard) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf yt yf e1 e2 e3 e4
  have hrec := ring_not_reconstructible (fun p q _ _ => p = 2 ∧ q = 2) n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  have hord := ring_order_bound n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  obtain ⟨⟨p0, q0, hp0, hq0, hpn0, hqn0⟩, hbud⟩ := ring_twin_budget n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf yt yf e1 e2 e3 e4
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, -⟩ := winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  have q1 : (pA true : Fin n) = xt := by simpa [hsA] using e1
  have q2 : (pA false : Fin n) = xf := by simpa [hsA] using e2
  have q3 : (pC true : Fin n) = yt := by simpa [hsC] using e3
  have q4 : (pC false : Fin n) = yf := by simpa [hsC] using e4
  subst q1 q2 q3 q4
  have hzero (x y : Fin n) : walkRow G 0 x = walkRow G 0 y := by
    simp [walkRow, walkEntry, Matrix.one_apply]
  -- Krylov-bounded separators
  have sepA : ∃ p, 0 < p ∧ 2 * (p + 1) ≤ n ∧
      walkRow G p (pA true) ≠ walkRow G p (pA false) := by
    by_contra hcon
    push Not at hcon
    refine hpn0 (walk_krylov G τ ht hf ha (pA true) (pA false) (fun k hk => ?_) p0)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hzero _ _
    · exact hcon k hk0 hk
  have sepC : ∃ q, 0 < q ∧ 2 * (q + 1) ≤ n ∧
      walkRow G q (pC true) ≠ walkRow G q (pC false) := by
    by_contra hcon
    push Not at hcon
    refine hqn0 (walk_krylov G τ ht hf ha (pC true) (pC false) (fun k hk => ?_) q0)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hzero _ _
    · exact hcon k hk0 hk
  obtain ⟨p, hp1, hp2, hp3⟩ := sepA
  obtain ⟨q, hq1, hq2, hq3⟩ := sepC
  have hagree : ∀ k : ℕ, 2 * (k + (E.length + F.length + 4)) ≤ n →
      walkRow G k (pA true) = walkRow G k (pA false) ∧
        walkRow G k (pC true) = walkRow G k (pC false) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨hzero _ _, hzero _ _⟩
    constructor
    · by_contra hne
      have := hbud k q hk0 hq1 hne hq3
      omega
    · by_contra hne
      have := hbud p k hp1 hk0 hp3 hne
      omega
  have hdeg := hagree 1 (by omega)
  rw [walkRow_one, walkRow_one, walkRow_one, walkRow_one] at hdeg
  exact ⟨hrec, hord, ⟨p, q, hp1, hq1, hp2, hq2, hp3, hq3⟩, hbud, hagree,
    by exact_mod_cast hdeg.1, by exact_mod_cast hdeg.2⟩

end
end B2Ring


/- ===== r27d1 additions, part 3: Krylov closure of the twin moments (second idea) ===== -/
namespace B2Ring
open SimpleGraph B2Window B2Leading Classical
noncomputable section

lemma mulVec_even {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (g : Fin n → ℝ) (hg : ∀ x, g (τ x) = g x)
    (k : ℕ) (x : Fin n) :
    ((G.adjMatrix ℝ) ^ k).mulVec g (τ x) = ((G.adjMatrix ℝ) ^ k).mulVec g x := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp τ]
  apply Finset.sum_congr rfl; intro y _
  rw [hg]
  exact congrArg (fun t : ℝ => t * g y) (walkEntry_invariant G τ ha k x y)

lemma quot_step {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (h : Fin n → ℝ) (hh : ∀ x, h (τ x) = h x)
    (i : Low τ) :
    (G.adjMatrix ℝ).mulVec h i = (quotMat G τ).mulVec (fun j : Low τ => h j) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_two_sheets τ ht hf]
  apply Finset.sum_congr rfl; intro j _
  rw [hh, quotMat]; ring

lemma mulVec_quot {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (g : Fin n → ℝ) (hg : ∀ x, g (τ x) = g x) (k : ℕ) (i : Low τ) :
    ((G.adjMatrix ℝ) ^ k).mulVec g i = ((quotMat G τ) ^ k).mulVec (fun j : Low τ => g j) i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, quot_step G τ ht hf _ (mulVec_even G τ ha g hg k),
      pow_succ', ← Matrix.mulVec_mulVec]
    exact congrArg (fun v => (quotMat G τ).mulVec v i) (funext ih)

/-- A moment of two τ-even vectors is twice the corresponding moment of the quotient matrix
on the lower sheet. -/
theorem even_moment_quot {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (u w : Fin n → ℝ) (hu : ∀ x, u (τ x) = u x) (hw : ∀ x, w (τ x) = w x) (m : ℕ) :
    u ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec w =
      2 * ((fun i : Low τ => u i) ⬝ᵥ ((quotMat G τ) ^ m).mulVec (fun i : Low τ => w i)) := by
  rw [dotProduct, dotProduct,
    sum_on_sheets τ ht hf _ (fun x => by rw [hu, mulVec_even G τ ha w hw])]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [mulVec_quot G τ ht hf ha w hw]

/-- Cayley–Hamilton closure for τ-even vectors: the threshold is the number `n/2` of orbits. -/
theorem even_moment_closure {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (u w : Fin n → ℝ) (hu : ∀ x, u (τ x) = u x) (hw : ∀ x, w (τ x) = w x)
    (h : ∀ m, 2 * (m + 1) ≤ n → u ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec w = 0) (m : ℕ) :
    u ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec w = 0 := by
  have hn := card_low τ ht hf
  rw [even_moment_quot G τ ht hf ha u w hu hw,
    krylov_closure (quotMat G τ) _ _ (fun k hk => ?_) m, mul_zero]
  have hk' := h k (by omega)
  rw [even_moment_quot G τ ht hf ha u w hu hw] at hk'
  linarith

/-- Krylov closure of the twin moments in the ring setting (p = q = 2): vanishing for all
`m ≤ n/2 − 1` gives vanishing for all `m`. By `ring_order_bound`, `n/2 − 1 ≥ e + f + 5`,
so the hypothesis reaches at least three lengths beyond the top `e + f + 2` of the window. -/
theorem twin_moment_closure :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G τ _ RA RC e f => 2 * (e + f + 6) ≤ n ∧
        ((∀ m : ℕ, 2 * (m + 1) ≤ n →
          ProductPatternRing.twinDiff τ RA ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec
            (ProductPatternRing.twinDiff τ RC) = 0) →
        ∀ m : ℕ, ProductPatternRing.twinDiff τ RA ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec
            (ProductPatternRing.twinDiff τ RC) = 0)) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh
  exact ⟨ring_order_bound n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh,
    even_moment_closure G τ ht hf ha _ _ (twinDiff_inv τ ht _) (twinDiff_inv τ ht _)⟩

end
end B2Ring


/- ===== r27d1 additions, part 4: what a Krylov dimension bound on a twin difference costs ===== -/
namespace B2Ring
open SimpleGraph B2Window B2Leading Classical
noncomputable section

open ProductPatternRing in
/-- The all-ones functional reads the walk-count difference of a twin pair off its Krylov
sequence. -/
lemma ones_twin_moment {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (R : Bool → List (Fin n)) (a b : Low τ)
    (h1 : (R true)[1]? = some (a : Fin n)) (h2 : (R false)[1]? = some (b : Fin n)) (k : ℕ) :
    (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ ((G.adjMatrix ℝ) ^ k).mulVec (twinDiff τ R) =
      2 * (walkRow G k a - walkRow G k b) := by
  have e1 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ ((G.adjMatrix ℝ) ^ k).mulVec (twinDiff τ R) =
      ∑ y, walkRow G k y * twinDiff τ R y := by
    simp only [dotProduct, Matrix.mulVec, one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [walkRow, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    exact congrArg (fun t : ℝ => t * twinDiff τ R y) (walkEntry_symm G k y x)
  rw [e1, sum_on_sheets τ ht hf _
    (fun x => by rw [walkRow_invariant G τ ha, twinDiff_inv τ ht])]
  congr 1
  simp only [twinDiff_low τ R a b h1 h2, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Second idea, formal determination. Suppose the Krylov sequence of the C-twin difference
closes at threshold `d` (this is what `finrank (span {A^k w}) ≤ d` gives by Cayley–Hamilton).
Then the C-twins are separated by a walk count of length `< d`, and the order is bounded:
`n + 4 ≤ 2 (e + f + 4 + d)`. For `d = e + f + 3` this reads `n ≤ 4 (e + f) + 10`. So the
dimension bound `e + f + 3` is not a consequence of the setting unless `n ≤ 4 (e + f) + 10`
is. -/
theorem closure_threshold_cost :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G τ _ _ RC e f => 0 < e → 0 < f → ∀ d : ℕ,
        (∀ c : Fin n → ℝ,
          (∀ k < d, c ⬝ᵥ ((G.adjMatrix ℝ) ^ k).mulVec (ProductPatternRing.twinDiff τ RC) = 0) →
          ∀ k, c ⬝ᵥ ((G.adjMatrix ℝ) ^ k).mulVec (ProductPatternRing.twinDiff τ RC) = 0) →
        ∀ yt yf : Fin n, (RC true)[1]? = some yt → (RC false)[1]? = some yf →
          (∃ q : ℕ, 0 < q ∧ q < d ∧ walkRow G q yt ≠ walkRow G q yf) ∧
            n + 4 ≤ 2 * (e + f + 4 + d)) := by
  intro n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF d hcl yt yf e3 e4
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, -⟩ := winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  have q3 : (pC true : Fin n) = yt := by simpa [hsC] using e3
  have q4 : (pC false : Fin n) = yf := by simpa [hsC] using e4
  subst q3 q4
  obtain ⟨-, -, ⟨p, q0, hp1, hq1, hp2, hq2, hp3, hq3⟩, hbud, -⟩ :=
    ring_structure n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF (pA true) (pA false) (pC true) (pC false) (by simp [hsA]) (by simp [hsA]) (by simp [hsC]) (by simp [hsC])
  have hone (k : ℕ) := ones_twin_moment G τ ht hf ha (fun t => (C t).support) (pC true) (pC false)
    (by simp [hsC]) (by simp [hsC]) k
  have sep : ∃ q : ℕ, 0 < q ∧ q < d ∧ walkRow G q (pC true) ≠ walkRow G q (pC false) := by
    by_contra hcon
    push Not at hcon
    have hall := hcl (fun _ => 1) (fun k hk => by
      rw [hone k]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [walkRow, walkEntry, Matrix.one_apply]
      · rw [hcon k hk0 hk, sub_self, mul_zero]) q0
    rw [hone q0] at hall
    exact hq3 (by linarith)
  obtain ⟨q, hq0, hqd, hqn⟩ := sep
  refine ⟨⟨q, hq0, hqd, hqn⟩, ?_⟩
  have := hbud p q hp1 hq0 hp3 hqn
  omega

end
end B2Ring


/- ===== r27d1 additions, part 5: the next blocker, one-sided ===== -/
namespace B2Ring
open SimpleGraph B2Window B2Leading Classical
noncomputable section

/-- NEXT BLOCKER (a Prop, not a theorem; equivalent to emptiness by `agreement_iff_empty`):
the two A-twins have equal walk counts for every length up to `n/2 − 1`. `ring_structure`
gives this for lengths `k` with `2 (k + (e + f + 4)) ≤ n`; the missing lengths are the
`e + f + 3` values `n/2 − (e + f + 4) < k ≤ n/2 − 1`. -/
def RingTwinAgreement : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun n G _ _ RA _ e f => 0 < e → 0 < f →
      ∀ xt xf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
        ∀ k : ℕ, 2 * (k + 1) ≤ n → walkRow G k xt = walkRow G k xf)

theorem ring_empty_of_agreement : RingTwinAgreement →
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False) := by
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF
  have hLow : ∀ x y, M.Adj x y → x < τ x := fun x y h => h.2.elim (fun h => h.1) (fun h => h.2.1)
  have hA2 : ∀ s, (A s).length = 2 := by intro s; cases s <;> simp [hA, hlen.1]
  have hC2 : ∀ t, (C t).length = 2 := by intro t; cases t <;> simp [hC, hlen.2]
  obtain ⟨pA, pC, hsA, hsC, -⟩ := winding_data τ M hLow A C E F hA2 hC2 hDA hDC hcyc
  have hag := H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF (pA true) (pA false) (by simp [hsA]) (by simp [hsA])
  obtain ⟨⟨p, q, -, -, hpn, -⟩, -⟩ := ring_twin_budget n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF (pA true) (pA false) (pC true) (pC false) (by simp [hsA]) (by simp [hsA]) (by simp [hsC]) (by simp [hsC])
  exact hpn (walk_krylov G τ ht hf ha (pA true) (pA false) hag p)

theorem agreement_iff_empty : RingTwinAgreement ↔
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False) := by
  refine ⟨ring_empty_of_agreement, ?_⟩
  intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF
  exact (H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF).elim

theorem window_of_agreement : RingTwinAgreement → TwinMomentWindow :=
  fun H => window_of_empty (ring_empty_of_agreement H)

end
end B2Ring


/- ===== r27d1 red-team review probe ===== -/
-- R1: the names resolve to the trusted Basic definitions (no local look-alike).
example : Recon.ReconstructionConjecture =
    (∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), Recon.Reconstructible G) := rfl
example {n : ℕ} (G : SimpleGraph (Fin n)) : Recon.Reconstructible G =
    (∀ H : SimpleGraph (Fin n), Recon.Hypomorphic G H → Nonempty (G ≃g H)) := rfl
-- R2: the setting's let-bound twist is definitionally the B2Window twist used in ring_not_iso.
example {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (Q : Finset (Sym2 (Fin n))) :
    B2Window.twist G τ Q =
      (let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap (fun x => min x (τ x))
       (G \ D) ⊔ (D \ G)) := rfl
-- R3: RingTwinAgreement is the negation of a compiled consequence of the setting:
-- under the setting, the A-twins are separated at some length k with 2(k+1) ≤ n
-- (ring_structure item 3), so the Prop asserts exactly the absence of that separation.
theorem review_agreement_is_negated_separation :
    B2Ring.RingTwinAgreement ↔
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G _ _ RA _ e f => 0 < e → 0 < f →
        ∀ xt xf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
        ¬ ∃ k : ℕ, 2 * (k + 1) ≤ n ∧ B2Leading.walkRow G k xt ≠ B2Leading.walkRow G k xf) := by
  constructor
  · intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf e1 e2 ⟨k, hk, hne⟩
    exact hne (H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf e1 e2 k hk)
  · intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc hnc u v w z A C E F W hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf e1 e2 k hk
    by_contra hne
    exact H n hn G τ ht hf ha h1 Q hQ hc hnc u v w z A C E F hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh hE hF xt xf e1 e2 ⟨k, hk, hne⟩
#print axioms B2Ring.ring_empty_of_conjecture
#print axioms review_agreement_is_negated_separation
