import Mathlib
import Recon.Checked.L_found_pinned_parity_reconstruction
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__y

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__y

open SimpleGraph
open Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form
  Recon.Checked.L_found_pinned_parity_reconstruction
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h (cut_of_flag apexMatch_symm RigidAt glue_aux MOff)

variable {n : ℕ}

abbrev InL (G : SimpleGraph (Fin n)) (t : Equiv.Perm (Fin n)) (v : Fin n)
    (J : V (U t (atO t v)) → Prop) : Prop :=
  (∀ x y : V (U t (atO t v)), t x.val = y.val → (J x ↔ J y)) ∧
  (∀ x : V (U t (atO t v)), J x → ¬ (G.Adj v x.val ↔ G.Adj (t v) x.val))

abbrev Obs (G : SimpleGraph (Fin n)) (t : Equiv.Perm (Fin n)) (v : Fin n)
    (κ : G.induce (U t (atO t v) : Set _) ≃g G.induce (U t (atO t v) : Set _))
    (J : V (U t (atO t v)) → Prop) : Prop :=
  Odd (orderOf κ) ∧
  (∀ x y : V (U t (atO t v)), t (κ x).val = y.val → (κ y).val = t x.val) ∧
  (∀ x : V (U t (atO t v)), G.Adj (t v) (κ.symm x).val ↔ ¬ (G.Adj (t v) x.val ↔ J x))

abbrev JConst (G : SimpleGraph (Fin n)) (t : Equiv.Perm (Fin n)) (v : Fin n)
    (J : V (U t (atO t v)) → Prop) : Prop :=
  ∀ x x' : V (U t (atO t v)), apexMatch t G v x.val → apexMatch t G v x'.val → (J x ↔ J x')

abbrev PinAt (G : SimpleGraph (Fin n)) (t : Equiv.Perm (Fin n)) (v : Fin n) (hv : t v ≠ v) :
    Prop :=
  ∀ b : ({v}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G v) b ≃g
    Recon.card (Recon.card G v) ⟨t v, hv⟩) → b = ⟨t v, hv⟩

abbrev Compat (G : SimpleGraph (Fin n)) (t : Equiv.Perm (Fin n)) (u y : Fin n)
    (J₁ : V (U t (atO t u)) → Prop) (J₂ : V (U t (atO t y)) → Prop) : Prop :=
  ∃ (D : Fin n → Prop) (α β : Prop), (∀ a, D (t a) ↔ D a) ∧
    (∀ a b, apexMatch t G a b → atO t a ≠ atO t u → atO t a ≠ atO t y → atO t b ≠ atO t u →
      atO t b ≠ atO t y → (D a ↔ D b)) ∧
    (∀ x : V (U t (atO t u)), apexMatch t G u x.val → atO t x.val ≠ atO t y →
      (J₁ x ↔ (α ↔ D x.val))) ∧
    (∀ x : V (U t (atO t y)), apexMatch t G y x.val → atO t x.val ≠ atO t u →
      (J₂ x ↔ (β ↔ D x.val))) ∧
    (∀ (a : V (U t (atO t u))) (b : V (U t (atO t y))), a.val = y → b.val = u →
      apexMatch t G u y → ((J₁ a ↔ J₂ b) ↔ (α ↔ β)))

abbrev YCond (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Equiv.Perm (Fin n))
    (u : Fin n) : Prop :=
  ∀ (κ₁ : G.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _))
    (J₁ : V (U t (atO t u)) → Prop), InL G t u J₁ → Obs G t u κ₁ J₁ →
    JConst G t u J₁ ∨
    ∃ (y : Fin n) (hy : t y ≠ y), atO t u ≠ atO t y ∧ RigidAt t G (atO t y) ∧
      ∀ J₂ : V (U t (atO t y)) → Prop, InL G t y J₂ →
        (PinAt G t y hy → ∃ κ₂ : G.induce (U t (atO t y) : Set _) ≃g
          G.induce (U t (atO t y) : Set _), Obs G t y κ₂ J₂) →
        Compat G t u y J₁ J₂ → JConst G t y J₂

theorem c1_aux (M Q I X X' : Prop) (hm : M) (h : Q ↔ ¬ (I ↔ X')) :
    (M ∧ ¬ (Q ↔ X)) ↔ (I ↔ (X ↔ X')) := by
  tauto

theorem c2_aux (M Q I X X' : Prop) (hm : M) (h : Q ↔ ¬ (I ↔ X)) :
    (M ∧ ¬ (Q ↔ X')) ↔ (I ↔ (X ↔ X')) := by
  tauto

theorem c3_aux (M M' Q Q' α β : Prop) (hm : M) (hm' : M') (hq : Q ↔ Q') :
    ((M ∧ ¬ (Q ↔ β)) ↔ (M' ∧ ¬ (Q' ↔ α))) ↔ (α ↔ β) := by
  tauto

theorem const_aux (M M' R R' : Prop) (hm : M) (hm' : M') (h : (M ∧ ¬ R) ↔ (M' ∧ ¬ R')) :
    R ↔ R' := by
  tauto

theorem apexJ_inL {G : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (v : Fin n) (Q : O t → O t → Prop) (S : Set (O t)) :
    InL G t v (fun x : V (U t (atO t v)) => apexJ G v Q S x.val) := by
  constructor
  · intro x y h
    change apexJ G v Q S x.val ↔ apexJ G v Q S y.val
    rw [← h]
    simp only [apexJ, apexMatch, ot ht, ht x.val]
    rw [ne_comm (a := x.val) (b := t x.val),
      iff_comm (a := G.Adj v (t x.val)) (b := G.Adj v x.val)]
  · intro x h
    have cross : G.Adj (t v) x.val ↔ G.Adj v (t x.val) := by
      simpa only [ht x.val] using hg v (t x.val)
    intro eq
    exact h.1.2.2.2 (eq.trans cross)

theorem cut_of_const {G : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {Q : O t → O t → Prop} (qs : ∀ p q, Q p q → Q q p)
    (qm : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (v : Fin n) (S : Set (O t))
    (hS : ∀ x y, atO t x ≠ atO t v → atO t y ≠ atO t v → apexMatch t G x y →
      (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S)))
    (hc : JConst G t v (fun x : V (U t (atO t v)) => apexJ G v Q S x.val)) :
    ∃ S2 : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
      apexMatch t G x y ∧ ¬ (atO t x ∈ S2 ↔ atO t y ∈ S2) := by
  apply cut_of_flag ht hg qs qm v S hS
  intro x x' hx hx'
  have h := hc ⟨x, (memU ht).mpr (fun e => hx.1 e.symm)⟩
    ⟨x', (memU ht).mpr (fun e => hx'.1 e.symm)⟩ hx hx'
  exact const_aux _ _ _ _ hx hx' h

theorem twist_inv {G K : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {Q : O t → O t → Prop} (tw : Tw (G := G) (K := K) Q) (x y : Fin n) :
    K.Adj (t x) (t y) ↔ K.Adj x y := by
  have H := tw (t x) (t y)
  rw [ot ht, ot ht] at H
  by_cases h : Q (atO t x) (atO t y)
  · exact (H.1 h).trans ((hg x (t y)).trans ((tw x y).1 h).symm)
  · exact (H.2 h).trans ((hg x y).trans ((tw x y).2 h).symm)

theorem compat_of_offcuts {G : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {Q : O t → O t → Prop} (qs : ∀ p q, Q p q → Q q p) (u y : Fin n)
    (hne : atO t u ≠ atO t y) (S S₂ : Set (O t))
    (hS : ∀ a b, atO t a ≠ atO t u → atO t b ≠ atO t u → apexMatch t G a b →
      (Q (atO t a) (atO t b) ↔ ¬ (atO t a ∈ S ↔ atO t b ∈ S)))
    (hS₂ : ∀ a b, atO t a ≠ atO t y → atO t b ≠ atO t y → apexMatch t G a b →
      (Q (atO t a) (atO t b) ↔ ¬ (atO t a ∈ S₂ ↔ atO t b ∈ S₂))) :
    Compat G t u y (fun x : V (U t (atO t u)) => apexJ G u Q S x.val)
      (fun x : V (U t (atO t y)) => apexJ G y Q S₂ x.val) := by
  refine ⟨fun a => (atO t a ∈ S ↔ atO t a ∈ S₂), atO t u ∈ S₂, atO t y ∈ S, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    show (atO t (t a) ∈ S ↔ atO t (t a) ∈ S₂) ↔ (atO t a ∈ S ↔ atO t a ∈ S₂)
    rw [ot ht]
  · intro a b hm ha1 ha2 hb1 hb2
    exact glue_aux _ _ _ _ _ (hS a b ha1 hb1 hm) (hS₂ a b ha2 hb2 hm)
  · intro x hm hxy
    exact c1_aux _ _ _ _ _ hm (hS₂ u x.val hne hxy hm)
  · intro x hm hxu
    exact c2_aux _ _ _ _ _ hm (hS y x.val (fun e => hne e.symm) hxu hm)
  · intro a b ha hb hm
    show ((apexMatch t G u a.val ∧ ¬ (Q (atO t u) (atO t a.val) ↔ atO t a.val ∈ S)) ↔
      (apexMatch t G y b.val ∧ ¬ (Q (atO t y) (atO t b.val) ↔ atO t b.val ∈ S₂))) ↔ _
    rw [ha, hb]
    exact c3_aux _ _ _ _ _ _ hm (apexMatch_symm ht hg hm) ⟨qs _ _, qs _ _⟩

theorem two_card_cut {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {t : Equiv.Perm (Fin n)} (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hspan : ∀ f : Fin n → ℝ, (∀ x, f (t x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0)))
    {Q : O t → O t → Prop} (qs : ∀ p q, Q p q → Q q p)
    (qm : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (tw : Tw (G := G) (K := K) Q)
    (cards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v))
    (u : Fin n) (hu : t u ≠ u) (qa : RigidAt t G (atO t u))
    (f : Recon.card K u ≃g Recon.card G u) (hf : (f ⟨t u, hu⟩).val = t u)
    (hY : YCond G t u) :
    ∃ S : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
      apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S) := by
  classical
  have hk := twist_inv ht hg tw
  have hp : (if h : t u = u then u else (f ⟨t u, h⟩).val) = t u := by
    simpa only [dite_eq_right hu] using hf
  obtain ⟨S, k, _, hodd, hinv, hoff, ha, _⟩ :=
    Recon.Checked.L_found_pinned_normal_form n G K t ht hg Q qs qm tw u hu qa f hp
  have hoff : ∀ a b, atO t a ≠ atO t u → atO t b ≠ atO t u → apexMatch t G a b →
      (Q (atO t a) (atO t b) ↔ ¬ (atO t a ∈ S ↔ atO t b ∈ S)) := hoff
  rcases hY k (fun x => apexJ G u Q S x.val) (apexJ_inL ht hg u Q S) ⟨hodd, hinv, ha⟩ with
    hc | ⟨y, hy, hne, qy, hY2⟩
  · exact cut_of_const ht hg qs qm u S hoff hc
  · have finish : ∀ S₂ : Set (O t),
        (∀ a b, atO t a ≠ atO t y → atO t b ≠ atO t y → apexMatch t G a b →
          (Q (atO t a) (atO t b) ↔ ¬ (atO t a ∈ S₂ ↔ atO t b ∈ S₂))) →
        (PinAt G t y hy → ∃ κ₂ : G.induce (U t (atO t y) : Set _) ≃g
          G.induce (U t (atO t y) : Set _),
          Obs G t y κ₂ (fun x : V (U t (atO t y)) => apexJ G y Q S₂ x.val)) →
        ∃ S' : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
          apexMatch t G x y ∧ ¬ (atO t x ∈ S' ↔ atO t y ∈ S') := by
      intro S₂ hoff₂ hobs
      exact cut_of_const ht hg qs qm y S₂ hoff₂
        (hY2 _ (apexJ_inL ht hg y Q S₂) hobs
          (compat_of_offcuts ht hg qs u y hne S S₂ hoff hoff₂))
    have hi₂ : (atO t y).val.card = 2 := Finset.card_pair hy.symm
    by_cases p2 : PinAt G t y hy
    · obtain ⟨e⟩ := pairIso ht hg hspan qs qm tw cards hi₂ qy
      have pin : (((cards y).some.symm) ⟨t y, hy⟩).val = t y :=
        pinOfCard ht hy e (cards y).some.symm p2
      have hpy : (if h : t y = y then y else (((cards y).some.symm) ⟨t y, h⟩).val) = t y := by
        simpa only [dite_eq_right hy] using pin
      obtain ⟨S₂, k₂, _, hodd₂, hinv₂, hoff₂, ha₂, _⟩ :=
        Recon.Checked.L_found_pinned_normal_form n G K t ht hg Q qs qm tw y hy qy
          (cards y).some.symm hpy
      exact finish S₂ hoff₂ (fun _ => ⟨k₂, hodd₂, hinv₂, ha₂⟩)
    · obtain ⟨S₂, hoff₂⟩ := (Recon.Checked.L_found_pair_deletion_descent n G K t ht hg hk hspan
        Q qs qm tw cards (atO t y) hi₂).2 qy
      exact finish S₂ hoff₂ (fun h => absurd h p2)

def IntH1 {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n ≃ Fin n) : Prop :=
  (∀ x : Fin n, t (t x) = x) ∧
  (∀ x y : Fin n, G.Adj (t x) (t y) ↔ G.Adj x y) ∧
  (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) →
    (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) →
    ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) →
    (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
    ∀ x : Fin n, f (t x) = -f x)

def PinObsY : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => by
    classical
    exact ∃ t : Fin n ≃ Fin n, IntH1 G t ∧ ∃ (u : Fin n) (hu : t u ≠ u),
      RigidAt t G (atO t u) ∧ PinAt G t u hu ∧ YCond G t u

theorem pinObsY_reconstructible : Recon.ClassReconstructible PinObsY := by
  classical
  intro n hn G hC
  obtain ⟨t, ⟨hinv, hg, hH1⟩, u, hu, qa, p2, hY⟩ := hC
  have ht : Function.Involutive t := hinv
  have hspan := Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p.real_of_integral G t hinv hH1
  apply reconstructibleOfAligned
  intro K cards
  obtain ⟨Q, qs, qm, tw⟩ := alignedTwist hn ht hg hspan cards
  obtain ⟨e⟩ := pairIso ht hg hspan qs qm tw cards (Finset.card_pair hu.symm) qa
  have pin : (((cards u).some.symm) ⟨t u, hu⟩).val = t u :=
    pinOfCard ht hu e (cards u).some.symm p2
  exact isoOfGlobalCut ht hg tw
    (two_card_cut ht hg hspan qs qm tw cards u hu qa (cards u).some.symm pin hY)

def PinObsYS : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => (by classical exact (∃ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ (let orb := fun x : Fin n => ({x, τ x} : Finset (Fin n)); let Ω := ↥(Set.range orb); let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω); let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y; let matching := fun x y : Fin n => atO x ≠ atO y ∧ τ x ≠ x ∧ τ y ≠ y ∧ ¬ (G.Adj x y ↔ G.Adj x (τ y)); let rigidAt := fun i : Ω => ∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) → (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p; let W := fun v : Fin n => (((atO v).valᶜ : Finset (Fin n)) : Set (Fin n)); let inL := fun (v : Fin n) (J : ↥(W v) → Prop) => (∀ x y : ↥(W v), τ x.val = y.val → (J x ↔ J y)) ∧ (∀ x : ↥(W v), J x → ¬ (G.Adj v x.val ↔ G.Adj (τ v) x.val)); let obs := fun (v : Fin n) (κ : G.induce (W v) ≃g G.induce (W v)) (J : ↥(W v) → Prop) => Odd (orderOf κ) ∧ (∀ x y : ↥(W v), τ (κ x).val = y.val → (κ y).val = τ x.val) ∧ (∀ x : ↥(W v), G.Adj (τ v) (κ.symm x).val ↔ ¬ (G.Adj (τ v) x.val ↔ J x)); let const := fun (v : Fin n) (J : ↥(W v) → Prop) => ∀ x x' : ↥(W v), matching v x.val → matching v x'.val → (J x ↔ J x'); ∃ (u : Fin n) (hu : τ u ≠ u), rigidAt (atO u) ∧ (∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g Recon.card (Recon.card G u) (⟨τ u, hu⟩ : ({u}ᶜ : Set (Fin n)))) → b = ⟨τ u, hu⟩) ∧ ∀ (κ₁ : G.induce (W u) ≃g G.induce (W u)) (J₁ : ↥(W u) → Prop), inL u J₁ → obs u κ₁ J₁ → const u J₁ ∨ ∃ (y : Fin n) (hy : τ y ≠ y), atO u ≠ atO y ∧ rigidAt (atO y) ∧ ∀ J₂ : ↥(W y) → Prop, inL y J₂ → ((∀ b : ({y}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G y) b ≃g Recon.card (Recon.card G y) (⟨τ y, hy⟩ : ({y}ᶜ : Set (Fin n)))) → b = ⟨τ y, hy⟩) → ∃ κ₂ : G.induce (W y) ≃g G.induce (W y), obs y κ₂ J₂) → (∃ (D : Fin n → Prop) (α β : Prop), (∀ a : Fin n, D (τ a) ↔ D a) ∧ (∀ a b : Fin n, matching a b → atO a ≠ atO u → atO a ≠ atO y → atO b ≠ atO u → atO b ≠ atO y → (D a ↔ D b)) ∧ (∀ x : ↥(W u), matching u x.val → atO x.val ≠ atO y → (J₁ x ↔ (α ↔ D x.val))) ∧ (∀ x : ↥(W y), matching y x.val → atO x.val ≠ atO u → (J₂ x ↔ (β ↔ D x.val))) ∧ (∀ (a : ↥(W u)) (b : ↥(W y)), a.val = y → b.val = u → matching u y → ((J₁ a ↔ J₂ b) ↔ (α ↔ β)))) → const y J₂)))

theorem pinObsYS_iff (n : ℕ) (G : SimpleGraph (Fin n)) : PinObsYS n G ↔ PinObsY n G :=
  Iff.rfl

theorem pinObsYS_reconstructible : Recon.ClassReconstructible PinObsYS :=
  fun n hn G h => pinObsY_reconstructible n hn G ((pinObsYS_iff n G).mp h)



end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__y

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__y : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__y :=
  Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__y.pinObsYS_reconstructible
