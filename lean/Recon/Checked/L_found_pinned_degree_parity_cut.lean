import Mathlib
import Recon.Checked.L_found_pinned_normal_form
import Recon.Statements.S_found_pinned_degree_parity_cut

namespace Recon.Checked.L_found_pinned_degree_parity_cut

lemma orbit_no_jump {X : Type*} {Xg : SimpleGraph X} (κ : Xg ≃g Xg)
    (T : X → X) (A J : X → Prop) (hOdd : Odd (orderOf κ))
    (hInv : ∀ x, κ (T (κ x)) = T x) (hJT : ∀ x, J (T x) ↔ J x)
    (hJS : ∀ x, J x → ¬ (A x ↔ A (T x)))
    (hAttach : ∀ x, A (κ.symm x) ↔ ¬ (A x ↔ J x))
    (hSplit : ∀ x, (¬ (A (κ x) ↔ A (T (κ x)))) ↔ ¬ (A x ↔ A (T x))) :
    ∀ x, ¬ J x := by
  classical
  have step (x : X) (hx : J x) : J (κ x) ∧ (A (κ x) ↔ ¬ A x) := by
    have hs := hJS x hx
    have hs' := (hSplit x).2 hs
    have ha := hAttach (κ x)
    rw [RelIso.symm_apply_apply] at ha
    have hb := hAttach (T x)
    have he : κ.symm (T x) = T (κ x) := by rw [← hInv x, RelIso.symm_apply_apply]
    rw [he] at hb
    have hj := (hJT x).2 hx
    tauto
  intro x hx
  have heven (n : ℕ) : J ((κ ^ (2*n)) x) ∧ (A ((κ ^ (2*n)) x) ↔ A x) := by
    induction n with
    | zero => simpa using And.intro hx (Iff.rfl : A x ↔ A x)
    | succ n ih =>
      obtain ⟨hj, ha⟩ := step _ ih.1
      obtain ⟨hj', ha'⟩ := step _ hj
      rw [show 2 * (n+1) = (2*n+1)+1 by omega, pow_succ', pow_succ' κ (2*n)]
      change J (κ (κ ((κ ^ (2*n)) x))) ∧ (A (κ (κ ((κ ^ (2*n)) x))) ↔ A x)
      exact ⟨hj', by have := ih.2; tauto⟩
  obtain ⟨n, hn⟩ := hOdd
  obtain ⟨hj, ha⟩ := heven n
  have hb := (step _ hj).2
  have hback : κ ((κ ^ (2*n)) x) = x := by
    change ((κ * κ ^ (2*n)) : Xg ≃g Xg) x = x
    rw [← pow_succ', ← hn, pow_orderOf_eq_one]
    rfl
  rw [hback] at hb
  tauto

end Recon.Checked.L_found_pinned_degree_parity_cut

namespace Recon.Checked.L_found_pinned_degree_parity_cut
open Recon.Checked.L_found_pair_deletion_descent

lemma degreeSplit {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {t : Equiv.Perm (Fin n)} (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) (u : Fin n) (hu : t u ≠ u)
    (κ : G.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _))
    (dp : ∀ x, G.degree (κ x).val % 2 = G.degree x.val % 2) :
    let T := aut ht G hg _ (invU ht (atO t u))
    let A := fun x : V (U t (atO t u)) => G.Adj (t u) x.val
    ∀ x, (¬ (A (κ x) ↔ A (T (κ x)))) ↔ ¬ (A x ↔ A (T x)) := by
  let W := U t (atO t u)
  let X := G.induce (W : Set _)
  have count {α : Type} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (v : α) :
      H.degree v = ∑ y, (if H.Adj v y then 1 else 0 : ℕ) := by
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  have split (x : V W) : G.degree x.val =
      (if G.Adj u x.val then 1 else 0) + (if G.Adj (t u) x.val then 1 else 0) + X.degree x := by
    rw [count G, ← Finset.sum_add_sum_compl (orb t u), Finset.sum_pair hu.symm, count X]
    simp only [G.adj_comm x.val u, G.adj_comm x.val (t u)]
    congr 1
    exact (Finset.sum_coe_sort (s := W) (f := fun y => if G.Adj x.val y then 1 else 0)).symm
  intro T A x
  change (¬ (G.Adj (t u) (κ x).val ↔ G.Adj (t u) (t (κ x).val))) ↔ ¬ (G.Adj (t u) x.val ↔ G.Adj (t u) (t x.val))
  rw [hg, hg]
  have h := dp x
  rw [split, split x] at h
  have d : X.degree (κ x) = X.degree x := κ.degree_eq x
  rw [d] at h
  by_cases a : G.Adj u (κ x).val <;> by_cases b : G.Adj (t u) (κ x).val <;>
    by_cases c : G.Adj u x.val <;> by_cases e : G.Adj (t u) x.val <;> simp [a,b,c,e] at h ⊢ <;> omega

end Recon.Checked.L_found_pinned_degree_parity_cut

namespace Recon.Checked.L_found_pinned_degree_parity_cut

open Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form

lemma fullCut {n : ℕ} {t : Equiv.Perm (Fin n)} {G : SimpleGraph (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {u : Fin n} {Q : O t → O t → Prop} {S : Set (O t)} (sym : ∀ a b, Q a b → Q b a)
    (hm : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (hi : atO t u ∉ S)
    (off : ∀ x y, atO t x ≠ atO t u → atO t y ≠ atO t u → apexMatch t G x y →
      (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S)))
    (empty : ∀ x : V (U t (atO t u)), ¬ apexJ G u Q S x.val) :
    ∀ x y, Q (atO t x) (atO t y) ↔ apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S) := by
  classical
  have row {x y : Fin n} (hx : atO t x = atO t u) (m : apexMatch t G x y) :
      Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S) := by
    have m' := (apexMatchLeft ht hg hx).mp m
    have ej := empty ⟨y, (memU ht).mpr m'.1.symm⟩
    change ¬ (apexMatch t G u y ∧ ¬ (Q (atO t u) (atO t y) ↔ atO t y ∈ S)) at ej
    rw [hx]; tauto
  intro x y
  by_cases m : apexMatch t G x y
  · rw [and_iff_right m]
    by_cases hx : atO t x = atO t u
    · exact row hx m
    by_cases hy : atO t y = atO t u
    · have cross : G.Adj (t x) y ↔ G.Adj x (t y) := by simpa only [ht y] using hg x (t y)
      have m' : apexMatch t G y x := ⟨m.1.symm, m.2.2.1, m.2.1, fun h => m.2.2.2
        ((G.adj_comm x y).trans (h.trans ((G.adj_comm y (t x)).trans cross)))⟩
      exact (Iff.intro (sym _ _) (sym _ _)).trans ((row hy m').trans (not_congr iff_comm))
    · exact off x y hx hy m
  · exact ⟨fun h => (m (hm x y h)).elim, fun h => (m h.1).elim⟩

end Recon.Checked.L_found_pinned_degree_parity_cut

open Recon.Checked.L_found_pinned_degree_parity_cut Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form

theorem Recon.Checked.L_found_pinned_degree_parity_cut : Recon.Statements.S_found_pinned_degree_parity_cut := by
  classical
  intro n G K _ t ht hg orb Ω atO' block' matching Q hsym hmatch tw u hu i W X qa f p hpin dp
  obtain ⟨S, k, hS, hodd, hinv, hoff, ha, _⟩ :=
    Recon.Checked.L_found_pinned_normal_form n G K t ht hg Q hsym hmatch tw u hu qa f hpin
  let T := aut ht G hg W (invU ht i)
  let A (x : V W) := G.Adj (t u) x.val
  let J (x : V W) := apexJ G u Q S x.val
  have inv (x : V W) : k (T (k x)) = T x := Subtype.ext (hinv x _ rfl)
  have jt (x : V W) : J (T x) ↔ J x := by
    change apexJ G u Q S (t x.val) ↔ apexJ G u Q S x.val
    simp only [apexJ, apexMatch, ot ht, ht x.val]
    rw [ne_comm (a := x.val) (b := t x.val), iff_comm (a := G.Adj u (t x.val)) (b := G.Adj u x.val)]
  have js (x : V W) (h : J x) : ¬ (A x ↔ A (T x)) := by
    have cross : G.Adj (t u) x.val ↔ G.Adj u (t x.val) := by simpa only [ht x.val] using hg u (t x.val)
    intro eq
    exact h.1.2.2.2 ((hg u x.val).symm.trans (eq.symm.trans cross))
  have hsplit := degreeSplit ht hg u hu k (dp k hodd hinv)
  exact ⟨S, fullCut ht hg hsym hmatch (fun h => (hS i h).1 rfl) hoff
    (orbit_no_jump k T A J hodd inv jt js ha hsplit)⟩
