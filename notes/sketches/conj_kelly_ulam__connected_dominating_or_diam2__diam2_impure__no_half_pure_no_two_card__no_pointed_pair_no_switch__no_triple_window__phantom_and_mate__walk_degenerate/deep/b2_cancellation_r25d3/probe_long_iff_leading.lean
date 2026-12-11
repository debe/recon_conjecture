import Mathlib
import Recon.Checked.L_kelly_hom_count

/-! Scratch only. The three target definitions below are copied verbatim from
`deep_product_pattern_ring_r25d_1.lean` in this directory (r25d_1). No prior theorem is imported. -/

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

/-- The unprojected theta walk tensor. All three paths have independent interiors. -/
def thetaValue {n : ℕ} (G : SimpleGraph (Fin n)) (a b m : ℕ) : ℝ :=
  ∑ x, ∑ y, walkEntry G a x y * walkEntry G b x y * walkEntry G m x y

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

/-- All branch lengths, before imposing proper-size Kelly. The factor 1/2 for sheet
averaging is inside `evenE,oddE`; no additional factor on the full vertex set. -/
theorem theta_difference {n} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) (hQ : (Q : Set _) ⊆ (matching G τ).edgeSet) (a b m : ℕ) :
    let K := twist G τ Q
    thetaValue K a b m - thetaValue G a b m =
      sector G K τ a b m + sector G K τ a m b + sector G K τ b m a := by
  dsimp only
  have avg (H : SimpleGraph (Fin n)) : thetaValue H a b m = ∑ x, ∑ y,
      (evenE H τ a x y * evenE H τ b x y * evenE H τ m x y +
       evenE H τ m x y * oddE H τ a x y * oddE H τ b x y +
       evenE H τ b x y * oddE H τ a x y * oddE H τ m x y +
       evenE H τ a x y * oddE H τ b x y * oddE H τ m x y) := by
    apply Finset.sum_congr rfl
    intro x _
    let v := fun y => walkEntry H a x y * walkEntry H b x y * walkEntry H m x y
    change (∑ y, v y) = _
    have hv := Equiv.sum_comp τ v
    calc (∑ y, v y) = ((∑ y, v y) + ∑ y, v (τ y)) / 2 := by rw [hv]; ring
      _ = _ := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [v, evenE, oddE]; ring
  rw [avg, avg]
  simp only [evenE_twist G τ ht ha Q hQ, sector, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! The theta is an actual simple graph, rather than a hom-count premise for three walks.
`i,j,k` below are the numbers of INTERNAL vertices (the lengths are their successors). -/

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

abbrev Nodes (i j k : ℕ) := Bool ⊕ Fin i ⊕ Fin j ⊕ Fin k
abbrev leftV {i j k} : Nodes i j k := .inl false
abbrev rightV {i j k} : Nodes i j k := .inl true
abbrev arm₁ {i j k} (t : Fin i) : Nodes i j k := .inr (.inl t)
abbrev arm₂ {i j k} (t : Fin j) : Nodes i j k := .inr (.inr (.inl t))
abbrev arm₃ {i j k} (t : Fin k) : Nodes i j k := .inr (.inr (.inr t))

def thetaAdj (i j k) (u v : Nodes i j k) : Prop :=
  arc leftV rightV arm₁ u v ∨ arc leftV rightV arm₂ u v ∨ arc leftV rightV arm₃ u v

def thetaGraph (i j k : ℕ) := SimpleGraph.fromRel (thetaAdj i j k)

lemma thetaAdj_ne {i j k} {u v : Nodes i j k} (h : thetaAdj i j k u v) : u ≠ v := by
  rcases h with h | h | h <;>
    apply arc_ne (hinj := by intro a b hab; simpa using hab) (by simp [leftV,rightV]) (by simp) (by simp) u v h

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

/-- Pack the two endpoints and the three independent interior assignments into one map. -/
def unpack {W : Type*} {i j k} (x y : W) (u : Fin i → W) (v : Fin j → W) (w : Fin k → W) :
    Nodes i j k → W := Sum.elim (fun b => if b then y else x) (Sum.elim u (Sum.elim v w))

def thetaEquiv {n} (G : SimpleGraph (Fin n)) (i j k : ℕ) : (thetaGraph i j k →g G) ≃
    (Σ x : Fin n, Σ y : Fin n, Chain G x y i × Chain G x y j × Chain G x y k) where
  toFun h := by
    have H (u v) (hr : thetaAdj i j k u v) : G.Adj (h u) (h v) :=
      h.map_rel ⟨thetaAdj_ne hr, Or.inl hr⟩
    exact ⟨h leftV, h rightV,
      ⟨_,(arc_spec G.Adj h leftV rightV arm₁).mp (fun u v hr => H u v (.inl hr))⟩,
      ⟨_,(arc_spec G.Adj h leftV rightV arm₂).mp (fun u v hr => H u v (.inr (.inl hr)))⟩,
      ⟨_,(arc_spec G.Adj h leftV rightV arm₃).mp (fun u v hr => H u v (.inr (.inr hr)))⟩⟩
  invFun := by
    rintro ⟨x,y,u,v,w⟩
    let h := unpack x y u.1 v.1 w.1
    have H (p q) (hr : thetaAdj i j k p q) : G.Adj (h p) (h q) := by
      rcases hr with h₁ | h₂ | h₃
      · exact (arc_spec G.Adj h leftV rightV arm₁).mpr u.2 _ _ h₁
      · exact (arc_spec G.Adj h leftV rightV arm₂).mpr v.2 _ _ h₂
      · exact (arc_spec G.Adj h leftV rightV arm₃).mpr w.2 _ _ h₃
    exact ⟨h, fun {p q} hpq => hpq.2.elim (H p q) (fun hqp => (H q p hqp).symm)⟩
  left_inv h := by
    apply DFunLike.ext; rintro (b|u|v|w) <;> try rfl
    cases b <;> rfl
  right_inv := by rintro ⟨x,y,u,v,w⟩; rfl

lemma thetaValue_eq_card {n} (G : SimpleGraph (Fin n)) (i j k : ℕ) :
    thetaValue G (i+1) (j+1) (k+1) = Nat.card (thetaGraph i j k →g G) := by
  rw [Nat.card_congr (thetaEquiv G i j k)]
  simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul, card_chain, thetaValue,
    mul_assoc]

/-- Source relabeling for the checked Kelly theorem, which takes `Fin k` source labels. -/
def sourceEquiv {U V W : Type*} {A : SimpleGraph U} {B : SimpleGraph V} (e : A ≃g B)
    (H : SimpleGraph W) : (A →g H) ≃ (B →g H) where
  toFun h := h.comp e.symm.toHom
  invFun h := h.comp e.toHom
  left_inv h := DFunLike.ext _ _ fun x => by change h (e.symm (e x)) = h x; simp
  right_inv h := DFunLike.ext _ _ fun x => by change h (e (e.symm x)) = h x; simp

theorem theta_balance : ThetaBalance := by
  intro n G τ ht ha Q hQ hc a b m h₁ h₂ h₃ hsize
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₂.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₃.ne'
  let U := Nodes i j k
  let E := Fintype.equivFin U
  let F := thetaGraph i j k
  let e : F ≃g F.map E.toEmbedding := SimpleGraph.Iso.map _ _
  have hs : Fintype.card U < n := by simp [U,Nodes]; omega
  let K := twist G τ Q
  have hh : Recon.Hypomorphic G K := ⟨Equiv.refl _,hc⟩
  have hk := Recon.Checked.L_kelly_hom_count n _ G K (F.map E.toEmbedding) hs hh
  have hcard : Nat.card (F →g G) = Nat.card (F →g K) :=
    (Nat.card_congr (sourceEquiv e G)).trans (hk.trans
      (Nat.card_congr (sourceEquiv e K)).symm)
  have hv : thetaValue G (i+1) (j+1) (k+1) = thetaValue K (i+1) (j+1) (k+1) := by
    rw [thetaValue_eq_card, thetaValue_eq_card]; exact_mod_cast hcard
  exact (theta_difference G τ ht ha Q hQ _ _ _).symm.trans (sub_eq_zero.mpr hv.symm)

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

/-- One winding cycle suffices to pay for the theta test: its vertices and their mates
are distinct in the original graph, since all vertices incident to a matching are lower reps. -/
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

/-- Exact ring identity in the requested window for positive `m`. The left side retains
ALL subshort/shortest signed sectors (including ties); the right side is the longer
Q-odd correction, evaluated with the inner-step marker at ONE. No sign product or
shortest-cycle extraction is used. -/
theorem ring_corrected_theta :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ G τ Q _ _ e f => ∀ m : ℕ, 0 < m → m ≤ e + f + 2 →
        let a := e + 2
        let b := f + 2
        let h := sector G (twist G τ Q) τ
        h a b m + (if m ≤ b then h a m b else 0) + (if m ≤ a then h b m a else 0) =
          2 * ((if b < m then mixed G τ Q 1 (e+1) (m-1) b else 0) +
               (if a < m then mixed G τ Q 1 (f+1) (m-1) a else 0))) := by
  intro n _ G τ ht _ ha _ rep M T cut Q hQ hc _ u v w z A C E F W hlen _ _ _ _ _ _ hcyc _ _ _ m hm hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hwl : (W true true).length = E.length + F.length + 4 := by
    simp only [W, Walk.length_append, hlen.1, hlen.2]; omega
  have size : 2 * (W true true).length ≤ n := twice_cycle_length_le G τ ht (W true true) (hcyc true true)
  rw [hwl] at size
  have hsum := theta_balance n G τ ht ha Q hQ hc (E.length+2) (F.length+2) (k+1)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at hsum ⊢
  have he := sector_eq_mixed G τ ht ha Q hQ (E.length+1) k (F.length+2)
  have hf := sector_eq_mixed G τ ht ha Q hQ (F.length+1) k (E.length+2)
  by_cases h₁ : k+1 ≤ F.length+2 <;> by_cases h₂ : k+1 ≤ E.length+2 <;>
    simp only [show k.succ - 1 = k by omega, h₁, h₂, lt_iff_not_ge, ite_true, ite_false,
      not_true_eq_false, not_false_eq_true] <;> linarith


/-- Reviewer probe: above both halves, the strict long-sector sum is exactly the
negative of the leading sector h(a,b;m), by the compiled theta balance alone. -/
theorem long_iff_leading :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ G τ Q _ _ e f => ∀ m : ℕ, e + 2 < m → f + 2 < m → m ≤ e + f + 2 →
        let a := e + 2
        let b := f + 2
        let h := sector G (twist G τ Q) τ
        ((if a + b < a + m then h a m b else 0) +
          (if a + b < b + m then h b m a else 0) = 0) ↔ h a b m = 0) := by
  intro n _ G τ ht _ ha _ rep M T cut Q hQ hc _ u v w z A C E F W hlen _ _ _ _ _ _ hcyc _ _ _ m hm1 hm2 hb
  have hwl : (W true true).length = E.length + F.length + 4 := by
    simp only [W, Walk.length_append, hlen.1, hlen.2]; omega
  have size : 2 * (W true true).length ≤ n := twice_cycle_length_le G τ ht (W true true) (hcyc true true)
  rw [hwl] at size
  have hsum := theta_balance n G τ ht ha Q hQ hc (E.length+2) (F.length+2) m
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at hsum ⊢
  rw [if_pos (by omega), if_pos (by omega)]
  constructor <;> intro h <;> linarith

end
end B2Window
#print axioms B2Window.long_iff_leading
