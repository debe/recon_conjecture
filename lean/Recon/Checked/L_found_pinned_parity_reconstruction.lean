import Mathlib
import Recon.Checked.L_found_matching_twist_normal_form
import Recon.Checked.L_found_pinned_degree_parity_cut
import Recon.Statements.S_found_pinned_parity_reconstruction

namespace Recon.Checked.L_found_pinned_parity_reconstruction

open Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form

lemma alignedTwist {n : ℕ} (hn : 3 ≤ n) {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {t : Equiv.Perm (Fin n)} (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hspan : ∀ f : Fin n → ℝ, (∀ x, f (t x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0)))
    (cards : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) :
    ∃ Q : O t → O t → Prop, (∀ p q, Q p q → Q q p) ∧
      (∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) ∧ Tw (G := G) (K := K) Q := by
  classical
  let r := fun u x => K.adjMatrix ℤ u x - G.adjMatrix ℤ u x
  have right (u x : Fin n) : r u (t x) = -r u x := by
    apply Recon.Checked.L_found_matching_twist_normal_form.pm_rows hn G K t _ (fun v => (cards v).some)
    intro w hw0 hs f hwalk hdeg z
    let F : Fin n → ℝ := fun v => f v
    let A := G.adjMatrix ℝ
    have walk (k : ℕ) : (A^k).mulVec (fun _ => (1 : ℝ)) = fun x => (w k x : ℝ) := by
      induction k with
      | zero => ext x; simp [hw0]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        ext x
        rw [hs, Int.cast_sum]
        unfold Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : G.Adj x y <;> simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborSet, h]
    let v : Fin n → ℝ := Pi.single z 1 + Pi.single (t z) 1
    have hv : ∀ x, v (t x) = v x := by
      intro x
      have a : t x = z ↔ x = t z := ⟨fun h => (ht x).symm.trans (congrArg t h), fun h => h ▸ ht z⟩
      simp only [v, Pi.add_apply, Pi.single_apply, a, t.injective.eq_iff]
      apply add_comm
    have orth : dotProduct F v = 0 := by
      apply Submodule.span_induction (p := fun b _ => dotProduct F b = 0) _ _ _ _ (hspan v hv)
      · intro b hb
        rcases hb with ⟨k,rfl⟩ | ⟨d,rfl⟩
        · change dotProduct F ((A^k).mulVec (fun _ => 1)) = 0
          rw [walk]
          simpa only [dotProduct, F, Int.cast_sum, Int.cast_mul, Int.cast_zero] using
            congrArg (fun m : ℤ => (m : ℝ)) (hwalk k)
        · have h := hdeg d
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, SimpleGraph.ncard_neighborSet] at h
          unfold dotProduct F
          simp_rw [mul_ite, mul_one, mul_zero]
          exact_mod_cast h
      · simp
      · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
      · intro a b _ h; rw [dotProduct_smul, h, smul_zero]
    simp only [v, dotProduct_add, dotProduct_single_one, F] at orth
    exact_mod_cast (show (f (t z) : ℝ) = -(f z : ℝ) by linarith)
  have sym (x y) : r x y = r y x := by simp [r, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have left (x y) : r (t x) y = -r x y := by rw [sym, right, sym y x]
  have diag (x) : r x x = 0 := by simp [r]
  let Q (p q : O t) := ∃ x y, atO t x = p ∧ atO t y = q ∧ r x y ≠ 0
  have qual (x y) : Q (atO t x) (atO t y) ↔ r x y ≠ 0 := by
    refine ⟨?_, fun h => ⟨x,y,rfl,rfl,h⟩⟩
    rintro ⟨a,b,ha,hb,h⟩
    rcases (same ht).mp ha with rfl | rfl <;> rcases (same ht).mp hb with rfl | rfl <;>
      simpa only [left, right, neg_ne_zero] using h
  have flipped (x y) (hnz : r x y ≠ 0) : (K.Adj x y ↔ G.Adj x (t y)) ∧ ¬ (G.Adj x y ↔ G.Adj x (t y)) := by
    have h := right x y
    simp only [r, SimpleGraph.adjMatrix_apply] at h hnz
    by_cases a : G.Adj x y <;> by_cases b : K.Adj x y <;> by_cases c : G.Adj x (t y) <;>
      by_cases d : K.Adj x (t y) <;> simp_all
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro p q ⟨x,y,hx,hy,h⟩; exact ⟨y,x,hy,hx,by rwa [sym]⟩
  · intro x y h
    have nz := (qual x y).mp h
    apply (apexMatchOfDistinct hg ?_).mpr (flipped x y nz).2
    intro eq
    rcases (same ht).mp eq with rfl | rfl <;> simp only [left, diag, neg_zero] at nz <;> exact nz rfl
  · intro x y
    refine ⟨fun h => (flipped x y ((qual x y).mp h)).1, ?_⟩
    intro h
    have e : r x y = 0 := Classical.byContradiction (fun hh => h ((qual x y).mpr hh))
    simp only [r, SimpleGraph.adjMatrix_apply] at e
    by_cases a : K.Adj x y <;> by_cases b : G.Adj x y <;> simp_all

end Recon.Checked.L_found_pinned_parity_reconstruction

namespace Recon.Checked.L_found_pinned_parity_reconstruction

open Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form

lemma pairIso {n : ℕ} {t : Equiv.Perm (Fin n)} {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hspan : ∀ f : Fin n → ℝ, (∀ x, f (t x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0)))
    {Q : O t → O t → Prop} (qs : ∀ p q, Q p q → Q q p)
    (qm : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (tw : Tw (G := G) (K := K) Q)
    (cards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v))
    {i : O t} (hi : i.val.card = 2)
    (qa : ∀ d : D t i ≃ D t i, (∀ p, p.val.val.card = (d p).val.val.card) →
      (∀ p q, block t G p.val q.val = block t G (d p).val (d q).val) → ∀ p, d p = p) :
    Nonempty (K.induce (U t i : Set _) ≃g G.induce (U t i : Set _)) := by
  classical
  have hk (x y) : K.Adj (t x) (t y) ↔ K.Adj x y := by
    have H := tw (t x) (t y)
    rw [ot ht, ot ht] at H
    by_cases h : Q (atO t x) (atO t y)
    · exact (H.1 h).trans ((hg x (t y)).trans ((tw x y).1 h).symm)
    · exact (H.2 h).trans ((hg x y).trans ((tw x y).2 h).symm)
  have co (e : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _)) (he : Com (t := t) e) (x) :
      atO t (e x).val = atO t x.val := by
    obtain ⟨d,hd,hs,hb⟩ := descend ht e he
    exact (hd x).symm.trans (congrArg Subtype.val (qa d hs hb _))
  obtain ⟨e,_⟩ := (Recon.Checked.L_found_pair_deletion_descent n G K t ht hg hk hspan Q qs qm tw cards i hi).1 co
  exact ⟨e⟩

end Recon.Checked.L_found_pinned_parity_reconstruction

namespace Recon.Checked.L_found_pinned_parity_reconstruction

open Recon.Checked.L_found_pair_deletion_descent

variable {n : ℕ} {t : Equiv.Perm (Fin n)} {u : Fin n}

def pinFlat (ht : Function.Involutive t) (hu : t u ≠ u) (J : SimpleGraph (Fin n)) :
    Recon.card (Recon.card J u) ⟨t u, hu⟩ ≃g J.induce (U t (atO t u) : Set _) := by
  have mem (x : Fin n) : x ∈ U t (atO t u) ↔ x ≠ u ∧ x ≠ t u := by
    simp only [memU ht, ne_eq, same ht, not_or]
  refine { toEquiv := {
             toFun := fun x => ⟨x.val.val, (mem _).2 ⟨x.val.property, fun h => x.property (Subtype.ext h)⟩⟩
             invFun := fun x => ⟨⟨x.val, ((mem _).1 x.property).1⟩,
               fun h => ((mem _).1 x.property).2 (congrArg Subtype.val h)⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }
           map_rel_iff' := Iff.rfl }

lemma pinOfCard {G K : SimpleGraph (Fin n)} (ht : Function.Involutive t) (hu : t u ≠ u)
    (e : K.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _))
    (f : Recon.card K u ≃g Recon.card G u)
    (pin : ∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g
      Recon.card (Recon.card G u) ⟨t u, hu⟩) → b = ⟨t u, hu⟩) :
    (f ⟨t u, hu⟩).val = t u := by
  let a : ({u}ᶜ : Set (Fin n)) := ⟨t u, hu⟩
  let r : Recon.card (Recon.card K u) a ≃g Recon.card (Recon.card G u) (f a) :=
    f.induce ((Set.bijOn_singleton.mpr rfl).compl f.bijective)
  exact congrArg Subtype.val (pin (f a) ⟨r.symm.trans ((pinFlat ht hu K).trans
    (e.trans (pinFlat ht hu G).symm))⟩)

end Recon.Checked.L_found_pinned_parity_reconstruction

namespace Recon.Checked.L_found_pinned_parity_reconstruction

open Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form

lemma isoOfGlobalCut {n : ℕ} {t : Equiv.Perm (Fin n)} (ht : Function.Involutive t)
    {G K : SimpleGraph (Fin n)} (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {Q : O t → O t → Prop} (tw : Tw (G := G) (K := K) Q)
    (cut : ∃ S : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
      apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S)) : Nonempty (G ≃g K) := by
  classical
  obtain ⟨S, hcut⟩ := cut
  have inv : Function.Involutive (apexSw t S) := by
    intro x
    by_cases h : atO t x ∈ S <;> simp [apexSw, h, ot ht, ht x]
  have hq x y (h : Q (atO t x) (atO t y)) := ((hcut x y).mp h).1
  let e : K ≃g G := {
    toEquiv := ⟨apexSw t S, apexSw t S, inv, inv⟩
    map_rel_iff' := by
      intro x y
      apply Iff.symm
      apply Classical.byContradiction
      intro h
      obtain ⟨hm, hn⟩ := (apexDiscrepancy ht hg hq tw S x y).mp h
      exact hn ((hcut x y).trans (and_iff_right hm)) }
  exact ⟨e.symm⟩

lemma reconstructibleOfAligned {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ K : SimpleGraph (Fin n), (∀ x, Nonempty (Recon.card G x ≃g Recon.card K x)) →
      Nonempty (G ≃g K)) : Recon.Reconstructible G := by
  rintro H ⟨σ, cards⟩
  let K := H.comap σ
  have aligned (v) : Nonempty (Recon.card G v ≃g Recon.card K v) := by
    let e := Equiv.subtypeEquiv σ (p := fun x => x ∈ ({v}ᶜ : Set (Fin n)))
      (q := fun y => y ∈ ({σ v}ᶜ : Set (Fin n))) (fun x => by simp)
    let iso : Recon.card K v ≃g Recon.card H (σ v) := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact ⟨(cards v).some.trans iso.symm⟩
  exact ⟨(h K aligned).some.trans (SimpleGraph.Iso.comap σ H)⟩

end Recon.Checked.L_found_pinned_parity_reconstruction

open Recon.Checked.L_found_pinned_parity_reconstruction Recon.Checked.L_found_pair_deletion_descent

theorem Recon.Checked.L_found_pinned_parity_reconstruction : Recon.Statements.S_found_pinned_parity_reconstruction := by
  classical
  intro n hn G _ t ht hg hspan orb Ω atO' block' u hu i W X qa a unique dp
  apply reconstructibleOfAligned
  intro K cards
  obtain ⟨Q, qs, qm, tw⟩ := alignedTwist hn ht hg hspan cards
  have hi : i.val.card = 2 := Finset.card_pair hu.symm
  obtain ⟨e⟩ := pairIso ht hg hspan qs qm tw cards hi qa
  let f := (cards u).some.symm
  have pin : (f a).val = t u := pinOfCard ht hu e f unique
  have hp : (if h : t u = u then u else (f ⟨t u,h⟩).val) = t u := by
    simpa only [dite_eq_right hu] using pin
  exact isoOfGlobalCut ht hg tw (Recon.Checked.L_found_pinned_degree_parity_cut n G K t ht hg Q qs qm tw u hu qa f hp dp)
