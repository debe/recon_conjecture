import Mathlib
import Recon.Checked.L_found_matching_twist_normal_form
import Recon.Checked.L_found_orbit_deletion_separation
import Recon.Statements.S_found_matching_twist_iso_cut
import Recon.Statements.S_found_matching_twist_iso_cut

namespace Recon.Checked.L_found_matching_twist_iso_cut

open SimpleGraph

lemma row_sum_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℝ) (u v : Fin n) (p q : Equiv.Perm (Fin n))
    (h : ∀ y, G.Adj u (p y) ↔ G.Adj v (q y)) (hf : ∀ y, f (p y) = f (q y)) :
    (G.adjMatrix ℝ).mulVec f u = (G.adjMatrix ℝ).mulVec f v := by
  change (∑ y, G.adjMatrix ℝ u y * f y) = ∑ y, G.adjMatrix ℝ v y * f y
  rw [← Equiv.sum_comp p (fun y => G.adjMatrix ℝ u y * f y),
    ← Equiv.sum_comp q (fun y => G.adjMatrix ℝ v y * f y)]
  exact Finset.sum_congr rfl fun y _ => by simp only [adjMatrix_apply, h, hf]

lemma orbit_of_twist {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (hspan : ∀ f : Fin n → ℝ, (∀ x, f (τ x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0))) :
    let rep := fun x : Fin n => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    let twist := fun Q : Finset (Sym2 (Fin n)) =>
      let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
      (G \ D) ⊔ (D \ G)
    ∀ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet → ∀ e : twist Q ≃g G,
      ∀ x, e x = x ∨ e x = τ x := by
  classical
  intro rep M twist Q hQ e
  change ∀ y, τ (τ y) = y at ht
  let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
  have rep_tau (y) : rep (τ y) = rep y := by simp only [rep, ht, min_comm (τ y) y]
  have dinv (x y) : D.Adj x (τ y) ↔ D.Adj x y := by simp only [D, comap_adj, rep_tau]
  let d := fun x y => ¬ (G.Adj x y ↔ G.Adj x (τ y))
  have cross (x y) : G.Adj (τ x) y ↔ G.Adj x (τ y) := by simpa only [ht] using ha x (τ y)
  have ds (x y) : d x y ↔ d y x := by
    change (¬ (_ ↔ _)) ↔ ¬ (_ ↔ _)
    rw [adj_comm (u := y) (v := x), adj_comm (u := y) (v := τ x), cross]
  have dl (x y) : d (τ x) y ↔ d x y := by simp only [d, ha, cross]; tauto
  have dr (x y) : d x (τ y) ↔ d x y := by simp only [d, ht]; tauto
  have dc (x y) : d (rep x) (rep y) ↔ d x y := by
    change d (min x (τ x)) (min y (τ y)) ↔ _
    rcases le_total x (τ x) with hx | hx <;> rcases le_total y (τ y) with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy, dl, dr, iff_self]
  have diff (x y) (h : D.Adj x y) : d x y := by
    have hm : M.Adj (rep x) (rep y) := hQ h.1
    apply (dc x y).mp
    rcases hm.2 with hm | hm
    · exact hm.2.2
    · exact (ds _ _).mpr hm.2.2
  let sw := fun x y => if D.Adj x y then τ y else y
  have swinv (x) : Function.Involutive (sw x) := by
    intro y
    by_cases h : D.Adj x y <;> simp only [sw, dinv, h, ht, ite_true, ite_false]
  let p (x) : Equiv.Perm (Fin n) := ⟨sw x, sw x, swinv x, swinv x⟩
  have ep (x y) : G.Adj (e x) (e y) ↔ G.Adj x (p x y) := by
    rw [e.map_rel_iff]
    change ((G.Adj x y ∧ ¬ D.Adj x y) ∨ (D.Adj x y ∧ ¬ G.Adj x y)) ↔
      G.Adj x (if D.Adj x y then τ y else y)
    by_cases h : D.Adj x y
    · have h' := diff x y h
      change ¬ (G.Adj x y ↔ G.Adj x (τ y)) at h'
      simp only [h, ite_true, not_true_eq_false, and_false, true_and, false_or]; tauto
    · simp [h]
  let w := fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))
  have inv (k) : (∀ x, w k (τ x) = w k x) ∧ (∀ x, w k (e x) = w k x) := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      have step : w (k+1) = (G.adjMatrix ℝ).mulVec (w k) := by
        dsimp only [w]
        rw [pow_succ', ← Matrix.mulVec_mulVec]
      rw [step]
      constructor
      · intro x
        exact row_sum_eq G _ _ _ τ (Equiv.refl _) (ha x) ih.1
      · intro x
        apply row_sum_eq G _ _ _ e.toEquiv (p x) (ep x)
        intro y
        change w k (e y) = w k (if D.Adj x y then τ y else y)
        rw [ih.2]; split_ifs <;> simp [ih.1]
  intro x
  have deg : G.degree (e x) = G.degree x := by
    have he := (inv 1).2 x
    change ((G.adjMatrix ℝ)^1).mulVec (Function.const _ (1 : ℝ)) (e x) =
      ((G.adjMatrix ℝ)^1).mulVec (Function.const _ (1 : ℝ)) x at he
    simpa only [pow_one, adjMatrix_mulVec_const_apply, mul_one, Nat.cast_inj] using he
  have orbs := Recon.Checked.L_found_orbit_deletion_separation.orbit_sep G τ ht w hspan (e x) x
    (fun k => (inv k).2 x) deg
  have mem : e x ∈ ({x, τ x} : Finset (Fin n)) := orbs ▸ Finset.mem_insert_self _ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using mem

end Recon.Checked.L_found_matching_twist_iso_cut

namespace Recon.Checked.L_found_matching_twist_iso_cut

open SimpleGraph

lemma cut_of_orbit {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) :
    let rep := fun x : Fin n => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    let twist := fun Q : Finset (Sym2 (Fin n)) =>
      let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
      (G \ D) ⊔ (D \ G)
    let cut := fun S : Finset (Fin n) =>
      (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset
    ∀ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet → ∀ e : twist Q ≃g G,
      (∀ x, e x = x ∨ e x = τ x) →
      ∃ S : Finset (Fin n), Q = cut S ∧ ∀ x, e x = if rep x ∈ S then τ x else x := by
  classical
  intro rep M twist cut Q hQ e horb
  let S := Finset.univ.filter (fun x => e x ≠ x)
  have moved (x) : e (τ x) ≠ τ x ↔ e x ≠ x := by
    rcases horb x with hx | hx <;> rcases horb (τ x) with hy | hy
    · simp [hx, hy]
    · have h : τ x = x := e.injective (by rw [hy, ht, hx])
      rw [h]
    · have h : τ x = x := e.injective (by rw [hy, hx])
      rw [h]
    · rw [hy, hx, ht, ne_comm]
  have memS (x) : rep x ∈ S ↔ e x ≠ x := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rep, min_def]
    split_ifs <;> first | exact Iff.rfl | exact moved x
  have swap (x) : e x = if rep x ∈ S then τ x else x := by
    by_cases h : e x = x
    · simpa only [ite_eq_right (fun hs => ((memS x).mp hs) h)] using h
    · simpa only [ite_eq_left ((memS x).mpr h)] using (horb x).resolve_left h
  refine ⟨S, ?_, swap⟩
  have graph_eq : twist Q = twist (cut S) := by
    calc
      twist Q = G.comap (fun x => if rep x ∈ S then τ x else x) := by
        ext x y
        change (twist Q).Adj x y ↔
          G.Adj (if rep x ∈ S then τ x else x) (if rep y ∈ S then τ y else y)
        rw [← swap x, ← swap y]
        exact e.map_rel_iff.symm
      _ = twist (cut S) := (Recon.Checked.L_found_matching_twist_normal_form.switch_clause G τ ht ha S).1
  ext a
  obtain ⟨i,j⟩ := a
  by_cases hm : M.Adj i j
  · have hi : i < τ i ∧ j < τ j := by
      rcases hm.2 with h | h
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.2.1, h.1⟩
    have he := Iff.of_eq (congrArg (fun K : SimpleGraph (Fin n) => K.Adj i j) graph_eq)
    change (twist Q).Adj i j ↔ (twist (cut S)).Adj i j at he
    have hne : i ≠ j := hm.ne
    change s(i,j) ∈ Q ↔ s(i,j) ∈ cut S
    simp only [twist, sup_adj, sdiff_adj, comap_adj, fromEdgeSet_adj, rep,
      min_eq_left hi.1.le, min_eq_left hi.2.le, Finset.mem_coe] at he
    tauto
  · have hn : s(i,j) ∉ Q := fun h => hm (hQ h)
    simp only [hn, cut, Set.Finite.mem_toFinset, mem_edgeSet, inf_adj, hm, false_and]

end Recon.Checked.L_found_matching_twist_iso_cut
theorem Recon.Checked.L_found_matching_twist_iso_cut : Recon.Statements.S_found_matching_twist_iso_cut := by
  open Recon.Checked.L_found_matching_twist_iso_cut in
  intro n G _ τ ht ha hspan rep M twist cut Q hQ e
  exact cut_of_orbit G τ ht ha Q hQ e (orbit_of_twist G τ ht ha hspan Q hQ e)
