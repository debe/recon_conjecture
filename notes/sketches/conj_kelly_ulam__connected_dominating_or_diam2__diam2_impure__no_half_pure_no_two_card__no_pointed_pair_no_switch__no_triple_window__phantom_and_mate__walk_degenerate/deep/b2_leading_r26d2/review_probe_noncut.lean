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

/- Reviewer probe (r26d2 red team): the non-cut hypothesis of `RingSettingFEmpty` is
implied by the odd-winding hypothesis, so it carries no information in this setting. -/
namespace NonCutProbe
open SimpleGraph

/-- `RingSettingFEmpty` with the non-cut binder deleted; everything else verbatim. -/
def RingSettingNoCut (P : ℕ → ℕ → ℕ → ℕ → Prop)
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
  ∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ M.edgeSet →
    (∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist Q) v)) →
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

/-- Crossing parity: a walk crosses `S` an even number of times iff its ends agree on `S`. -/
lemma cross_parity {V : Type*} [DecidableEq V] (M : SimpleGraph V) (S : Finset V)
    (X : Set (Sym2 V)) [DecidablePred (· ∈ X)]
    (hX : ∀ u w, M.Adj u w → (s(u, w) ∈ X ↔ ¬ (u ∈ S ↔ w ∈ S))) :
    ∀ {u v : V} (p : M.Walk u v),
      (Even (p.edges.filter (fun e => decide (e ∈ X))).length ↔ (u ∈ S ↔ v ∈ S)) := by
  intro u v p
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have hx := hX _ _ h
    by_cases hm : s(a, b) ∈ X
    · simp only [Walk.edges_cons, List.filter_cons, hm, decide_true, ite_true,
        List.length_cons, Nat.even_add_one, ih]
      tauto
    · simp only [Walk.edges_cons, List.filter_cons, hm, decide_false, Bool.false_eq_true,
        ite_false, ih]
      tauto

/-- A cycle meets every cut of `M` evenly. -/
lemma cycle_cut_even {n : ℕ} (M : SimpleGraph (Fin n)) (S : Finset (Fin n)) {v : Fin n}
    (z : M.Walk v v) (hz : z.IsCycle) :
    ¬ Odd (z.edges.toFinset ∩
      (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset).card := by
  classical
  set X := (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet
  have hX : ∀ u w, M.Adj u w → (s(u, w) ∈ X ↔ ¬ (u ∈ S ↔ w ∈ S)) := by
    intro u w h
    simp only [X, mem_edgeSet, inf_adj, fromRel_adj, h, true_and, ne_eq]
    constructor
    · rintro ⟨_, h1 | h1⟩ <;> tauto
    · intro h2; refine ⟨M.ne_of_adj h, ?_⟩; tauto
  have hpar := cross_parity M S X hX z
  have hnd : z.edges.Nodup := hz.edges_nodup
  have heq : z.edges.toFinset ∩ X.toFinite.toFinset =
      (z.edges.filter (fun e => decide (e ∈ X))).toFinset := by
    ext e
    simp only [Finset.mem_inter, List.mem_toFinset, Set.Finite.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
  rw [heq, List.toFinset_card_of_nodup (hnd.filter _)]
  intro ho
  exact (Nat.not_even_iff_odd.mpr ho) (hpar.mpr Iff.rfl)

/-- The non-cut binder is redundant: the two settings are equivalent for every `P`, `K`. -/
theorem noncut_redundant (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (K : ∀ n : ℕ, SimpleGraph (Fin n) → (Fin n ≃ Fin n) → Finset (Sym2 (Fin n)) →
      (Bool → List (Fin n)) → (Bool → List (Fin n)) → ℕ → ℕ → Prop) :
    ProductPatternRing.RingSettingFEmpty P K ↔ RingSettingNoCut P K := by
  constructor
  · intro H n hn G τ ht hf ha h1 rep M T Q hQ hc a b c d A C E F W hP hA hC hp hq hDA hDC hcyc hodd hmin hexh
    refine H n hn G τ ht hf ha h1 Q hQ hc ?_ a b c d A C E F hP hA hC hp hq hDA hDC hcyc hodd hmin hexh
    intro S hS
    have h := hodd true true
    rw [hS] at h
    exact cycle_cut_even _ S (W true true) (hcyc true true) h
  · intro H n hn G τ ht hf ha h1 rep M T cut Q hQ hc _ a b c d A C E F W hP hA hC hp hq hDA hDC hcyc hodd hmin hexh
    exact H n hn G τ ht hf ha h1 Q hQ hc a b c d A C E F hP hA hC hp hq hDA hDC hcyc hodd hmin hexh

end NonCutProbe

#print axioms NonCutProbe.noncut_redundant
