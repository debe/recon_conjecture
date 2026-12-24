import Mathlib
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h
import Recon.Checked.L_found_pinned_parity_reconstruction
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p

/-! Child h of the round-48 reduction of the no_rigid_connected__r step: the family RigidHub
is reconstructible.  Helpers are the round-48 core, moved into the gate namespace. -/

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h
open SimpleGraph
open Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form
  Recon.Checked.L_found_pinned_parity_reconstruction

variable {n : ℕ}

/-- The matching relation is symmetric. -/
theorem apexMatch_symm {t : Equiv.Perm (Fin n)} {G : SimpleGraph (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) {x y : Fin n}
    (h : apexMatch t G x y) : apexMatch t G y x := by
  obtain ⟨hd, hx, hy, hm⟩ := h
  refine ⟨fun e => hd e.symm, hy, hx, ?_⟩
  intro h'
  apply hm
  have h3 : G.Adj (t x) y ↔ G.Adj x (t y) := by
    have := hg x (t y)
    rwa [ht y] at this
  rw [G.adj_comm x y, h', G.adj_comm y (t x)]
  exact h3

/-- The matching relation does not depend on the representative of the second orbit. -/
theorem apexMatch_right {t : Equiv.Perm (Fin n)} {G : SimpleGraph (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) {u x y : Fin n}
    (h : atO t x = atO t y) (hm : apexMatch t G u x) : apexMatch t G u y :=
  apexMatch_symm ht hg ((apexMatchLeft ht hg h).mp (apexMatch_symm ht hg hm))

/-- The matching graph on vertices with the orbits of `u` and `u'` removed, plus the edges
inside orbits (so that reachability is reachability between orbits). -/
abbrev MOff (t : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u u' : Fin n) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b : Fin n => a = t b ∨ (apexMatch t G a b ∧ atO t a ≠ atO t u ∧
    atO t a ≠ atO t u' ∧ atO t b ≠ atO t u ∧ atO t b ≠ atO t u'))

/-- Rigidity of the decorated quotient with the orbit `i` deleted. -/
abbrev RigidAt (t : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : O t) : Prop :=
  ∀ d : D t i ≃ D t i, (∀ p, p.val.val.card = (d p).val.val.card) →
    (∀ p q, block t G p.val q.val = block t G (d p).val (d q).val) → ∀ p, d p = p

/-- One gluing step between two matching neighbours `a`, `b` of the hub `u`: same orbit, or a
second rigid orbit `u'` (different from the orbits of `u`, `a`, `b`) such that `a` and `b`
are joined in the matching graph minus the orbits of `u` and `u'`. -/
abbrev Step (t : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u a b : Fin n) : Prop :=
  apexMatch t G u a ∧ apexMatch t G u b ∧ (atO t a = atO t b ∨ ∃ u' : Fin n, t u' ≠ u' ∧
    atO t u ≠ atO t u' ∧ atO t a ≠ atO t u' ∧ atO t b ≠ atO t u' ∧ RigidAt t G (atO t u') ∧
    (MOff t G u u').Reachable a b)

theorem glue_aux (Q A B A' B' : Prop) (h1 : Q ↔ ¬ (A ↔ B)) (h2 : Q ↔ ¬ (A' ↔ B')) :
    (A ↔ A') ↔ (B ↔ B') := by
  tauto

theorem step_aux (Qa Qb I A A' B B' : Prop) (ha : Qa ↔ ¬ (I ↔ A')) (hb : Qb ↔ ¬ (I ↔ B'))
    (hd : (A ↔ A') ↔ (B ↔ B')) : (Qa ↔ A) ↔ (Qb ↔ B) := by
  tauto

theorem flag_aux (Q0 Y0 Q Y : Prop) (h : (Q0 ↔ Y0) ↔ (Q ↔ Y)) : Q ↔ ¬ (¬ (Q0 ↔ Y0) ↔ Y) := by
  tauto

/-- **Closing a star.**  If `Q` is a cut (witness `S`) off the orbit of `u`, and the
discrepancy `Q(u, y) ↔ y ∈ S` is the same at all matching neighbours `y` of `u`, then `Q` is
a cut of the full matching graph.  Pure logic: no card, no H1. -/
theorem cut_of_flag {G : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {Q : O t → O t → Prop} (qs : ∀ p q, Q p q → Q q p)
    (qm : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (u : Fin n) (S : Set (O t))
    (hS : ∀ x y, atO t x ≠ atO t u → atO t y ≠ atO t u → apexMatch t G x y →
      (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S)))
    (hρ : ∀ x y, apexMatch t G u x → apexMatch t G u y →
      ((Q (atO t u) (atO t x) ↔ atO t x ∈ S) ↔ (Q (atO t u) (atO t y) ↔ atO t y ∈ S))) :
    ∃ S2 : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
      apexMatch t G x y ∧ ¬ (atO t x ∈ S2 ↔ atO t y ∈ S2) := by
  classical
  have hflag : ∃ b : Prop, ∀ y, apexMatch t G u y →
      (Q (atO t u) (atO t y) ↔ ¬ (b ↔ atO t y ∈ S)) := by
    by_cases h : ∃ x0, apexMatch t G u x0
    · obtain ⟨x0, hx0⟩ := h
      exact ⟨¬ (Q (atO t u) (atO t x0) ↔ atO t x0 ∈ S), fun y hy =>
        flag_aux _ _ _ _ (hρ x0 y hx0 hy)⟩
    · exact ⟨True, fun y hy => absurd ⟨y, hy⟩ h⟩
  obtain ⟨b, hb⟩ := hflag
  let S2 : Set (O t) := {p | (p = atO t u ∧ b) ∨ (p ≠ atO t u ∧ p ∈ S)}
  have mem_i : ∀ x, atO t x = atO t u → (atO t x ∈ S2 ↔ b) := by
    intro x hx
    show ((atO t x = atO t u ∧ b) ∨ (atO t x ≠ atO t u ∧ atO t x ∈ S)) ↔ _
    constructor
    · rintro (h | h)
      · exact h.2
      · exact absurd hx h.1
    · exact fun h => Or.inl ⟨hx, h⟩
  have mem_o : ∀ x, atO t x ≠ atO t u → (atO t x ∈ S2 ↔ atO t x ∈ S) := by
    intro x hx
    show ((atO t x = atO t u ∧ b) ∨ (atO t x ≠ atO t u ∧ atO t x ∈ S)) ↔ _
    constructor
    · rintro (h | h)
      · exact absurd h.1 hx
      · exact h.2
    · exact fun h => Or.inr ⟨hx, h⟩
  have hstar : ∀ x y, atO t x = atO t u → apexMatch t G x y →
      (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S2 ↔ atO t y ∈ S2)) := by
    intro x y hx hm
    have hmu : apexMatch t G u y := (apexMatchLeft ht hg hx).mp hm
    have hyu : atO t y ≠ atO t u := fun e => hm.1 (hx.trans e.symm)
    rw [mem_i x hx, mem_o y hyu, hx]
    exact hb y hmu
  refine ⟨S2, fun x y => ?_⟩
  constructor
  · intro hq
    have hm := qm x y hq
    refine ⟨hm, ?_⟩
    by_cases hx : atO t x = atO t u
    · exact (hstar x y hx hm).mp hq
    · by_cases hy : atO t y = atO t u
      · have h := (hstar y x hy (apexMatch_symm ht hg hm)).mp (qs _ _ hq)
        exact fun e => h e.symm
      · rw [mem_o x hx, mem_o y hy]
        exact (hS x y hx hy hm).mp hq
  · rintro ⟨hm, hne2⟩
    by_cases hx : atO t x = atO t u
    · exact (hstar x y hx hm).mpr hne2
    · by_cases hy : atO t y = atO t u
      · exact qs _ _ ((hstar y x hy (apexMatch_symm ht hg hm)).mpr (fun e => hne2 e.symm))
      · rw [mem_o x hx, mem_o y hy] at hne2
        exact (hS x y hx hy hm).mpr hne2

/-- **Rigid hub.**  `K` a matching twist of `G` along `Q`, identically card-aligned; `u` a
moved vertex whose decorated quotient deletion is asymmetric; any two matching neighbours of
`u` are linked by a chain of gluing steps.  Then `Q` is a cut of the full matching graph.
Uses the checked `found_pair_deletion_descent` (part b) at the orbit of `u` and at each
auxiliary rigid orbit. -/
theorem cut_of_rigid_hub {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {t : Equiv.Perm (Fin n)} (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hspan : ∀ f : Fin n → ℝ, (∀ x, f (t x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0)))
    {Q : O t → O t → Prop} (qs : ∀ p q, Q p q → Q q p)
    (qm : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (tw : Tw (G := G) (K := K) Q)
    (cards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v))
    (u : Fin n) (hu : t u ≠ u) (qa : RigidAt t G (atO t u))
    (hconn : ∀ x y, apexMatch t G u x → apexMatch t G u y →
      Relation.TransGen (Step t G u) x y) :
    ∃ S : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
      apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S) := by
  classical
  have hk (x y) : K.Adj (t x) (t y) ↔ K.Adj x y := by
    have H := tw (t x) (t y)
    rw [ot ht, ot ht] at H
    by_cases h : Q (atO t x) (atO t y)
    · exact (H.1 h).trans ((hg x (t y)).trans ((tw x y).1 h).symm)
    · exact (H.2 h).trans ((hg x y).trans ((tw x y).2 h).symm)
  have hi : (atO t u).val.card = 2 := Finset.card_pair hu.symm
  obtain ⟨S, hS⟩ := (Recon.Checked.L_found_pair_deletion_descent n G K t ht hg hk hspan Q qs qm tw
    cards (atO t u) hi).2 qa
  have hS : ∀ x y, atO t x ≠ atO t u → atO t y ≠ atO t u → apexMatch t G x y →
      (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S)) := hS
  -- one gluing step preserves the discrepancy
  have hstep : ∀ a b, Step t G u a b →
      ((Q (atO t u) (atO t a) ↔ atO t a ∈ S) ↔ (Q (atO t u) (atO t b) ↔ atO t b ∈ S)) := by
    rintro a b ⟨hma, hmb, hab | ⟨u', hu', hne, hau', hbu', qa', hreach⟩⟩
    · rw [hab]
    · have hi' : (atO t u').val.card = 2 := Finset.card_pair hu'.symm
      obtain ⟨S', hS'⟩ := (Recon.Checked.L_found_pair_deletion_descent n G K t ht hg hk hspan Q qs
        qm tw cards (atO t u') hi').2 qa'
      have hS' : ∀ x y, atO t x ≠ atO t u' → atO t y ≠ atO t u' → apexMatch t G x y →
          (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S' ↔ atO t y ∈ S')) := hS'
      let d : Fin n → Prop := fun x => (atO t x ∈ S ↔ atO t x ∈ S')
      have hedge : ∀ x y, (MOff t G u u').Adj x y → (d x ↔ d y) := by
        intro x y hxy
        rw [SimpleGraph.fromRel_adj] at hxy
        rcases hxy.2 with (h | ⟨hm, hx, hx', hy, hy'⟩) | (h | ⟨hm, hy, hy', hx, hx'⟩)
        · show (atO t x ∈ S ↔ atO t x ∈ S') ↔ (atO t y ∈ S ↔ atO t y ∈ S')
          rw [h, ot ht]
        · exact glue_aux _ _ _ _ _ (hS x y hx hy hm) (hS' x y hx' hy' hm)
        · show (atO t x ∈ S ↔ atO t x ∈ S') ↔ (atO t y ∈ S ↔ atO t y ∈ S')
          rw [h, ot ht]
        · exact (glue_aux _ _ _ _ _ (hS y x hy hx hm) (hS' y x hy' hx' hm)).symm
      have hwalk : ∀ v w, (MOff t G u u').Reachable v w → (d v ↔ d w) := by
        intro v w hvw
        obtain ⟨p⟩ := hvw
        induction p with
        | nil => exact Iff.rfl
        | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
      have hd : d a ↔ d b := hwalk a b hreach
      exact step_aux _ _ _ _ _ _ _ (hS' u a hne hau' hma) (hS' u b hne hbu' hmb) hd
  have hρ : ∀ x y, apexMatch t G u x → apexMatch t G u y →
      ((Q (atO t u) (atO t x) ↔ atO t x ∈ S) ↔ (Q (atO t u) (atO t y) ↔ atO t y ∈ S)) := by
    have hchain : ∀ v w, Relation.TransGen (Step t G u) v w →
        ((Q (atO t u) (atO t v) ↔ atO t v ∈ S) ↔ (Q (atO t u) (atO t w) ↔ atO t w ∈ S)) := by
      intro v w h
      induction h with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact ih.trans (hstep _ _ h)
    exact fun x y hx hy => hchain x y (hconn x y hx hy)
  exact cut_of_flag ht hg qs qm u S hS hρ

/-- **The graph family `RigidHub`** (statement style, no checked-library abbreviations).
`G` has an involutive automorphism `t` with integral H1 and a moved vertex `u` such that
* the decorated quotient (orbit sizes, all block edge counts) minus the orbit of `u` is
  asymmetric;
* any two matching neighbours of `u` are linked by a chain of matching neighbours of `u` in
  which consecutive ones lie in one orbit, or are joined in the matching graph minus the
  orbits of `u` and of a second moved vertex `u'` (other than the orbits of the two
  neighbours) whose decorated quotient deletion is asymmetric too. -/
def RigidHub : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => by
    classical
    exact ∃ t : Fin n ≃ Fin n, ((∀ x : Fin n, t (t x) = x) ∧
      (∀ x y : Fin n, G.Adj (t x) (t y) ↔ G.Adj x y) ∧
      (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) →
        (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) →
        ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) →
        (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
        ∀ x : Fin n, f (t x) = -f x)) ∧
      (let orb := fun x : Fin n => ({x, t x} : Finset (Fin n))
       let Ω := ↥(Set.range orb)
       let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω)
       let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y
       let matching := fun x y : Fin n =>
         atO x ≠ atO y ∧ t x ≠ x ∧ t y ≠ y ∧ ¬ (G.Adj x y ↔ G.Adj x (t y))
       let rigidAt := fun i : Ω => ∀ e : Equiv.Perm {p : Ω // p ≠ i},
         (∀ p, p.val.val.card = (e p).val.val.card) →
         (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p
       ∃ u : Fin n, t u ≠ u ∧ rigidAt (atO u) ∧
         ∀ x y : Fin n, matching u x → matching u y →
           Relation.TransGen (fun a b : Fin n => matching u a ∧ matching u b ∧
             (atO a = atO b ∨ ∃ u' : Fin n, t u' ≠ u' ∧ atO u ≠ atO u' ∧ atO a ≠ atO u' ∧
               atO b ≠ atO u' ∧ rigidAt (atO u') ∧
               (SimpleGraph.fromRel (fun c e : Fin n => c = t e ∨ (matching c e ∧
                 atO c ≠ atO u ∧ atO c ≠ atO u' ∧ atO e ≠ atO u ∧ atO e ≠ atO u'))).Reachable
                 a b)) x y)

/-- Every graph of the family `RigidHub` is reconstructible. -/
theorem rigidHub_reconstructible : Recon.ClassReconstructible RigidHub := by
  classical
  intro n hn G hC
  obtain ⟨t, ⟨hinv, hg, hH1⟩, u, hu, qa, hconn⟩ := hC
  have ht : Function.Involutive t := hinv
  have hspan := Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p.real_of_integral G t hinv hH1
  apply reconstructibleOfAligned
  intro K cards
  obtain ⟨Q, qs, qm, tw⟩ := alignedTwist hn ht hg hspan cards
  exact isoOfGlobalCut ht hg tw (cut_of_rigid_hub ht hg hspan qs qm tw cards u hu qa hconn)

/-- **The graph family `TwoRigid`**: the two-orbit special case of `RigidHub`, the shape met by the
cycle powers minus a vertex.  `u`, `u'` are moved vertices in different orbits, the block
between their orbits is not a perfect matching, both decorated quotient deletions are
asymmetric, and all matching neighbours of `u` lie in one component of the matching graph
with both orbits removed. -/
def TwoRigid : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => by
    classical
    exact ∃ t : Fin n ≃ Fin n, ((∀ x : Fin n, t (t x) = x) ∧
      (∀ x y : Fin n, G.Adj (t x) (t y) ↔ G.Adj x y) ∧
      (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) →
        (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) →
        ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) →
        (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
        ∀ x : Fin n, f (t x) = -f x)) ∧
      (let orb := fun x : Fin n => ({x, t x} : Finset (Fin n))
       let Ω := ↥(Set.range orb)
       let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω)
       let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y
       let matching := fun x y : Fin n =>
         atO x ≠ atO y ∧ t x ≠ x ∧ t y ≠ y ∧ ¬ (G.Adj x y ↔ G.Adj x (t y))
       let rigidAt := fun i : Ω => ∀ e : Equiv.Perm {p : Ω // p ≠ i},
         (∀ p, p.val.val.card = (e p).val.val.card) →
         (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p
       ∃ u u' : Fin n, t u ≠ u ∧ t u' ≠ u' ∧ atO u ≠ atO u' ∧ ¬ matching u u' ∧
         rigidAt (atO u) ∧ rigidAt (atO u') ∧
         ∀ x y : Fin n, matching u x → matching u y →
           (SimpleGraph.fromRel (fun c e : Fin n => matching c e ∧ atO c ≠ atO u ∧
             atO c ≠ atO u' ∧ atO e ≠ atO u ∧ atO e ≠ atO u')).Reachable x y)

/-- `TwoRigid` is contained in `RigidHub`. -/
theorem rigidHub_of_twoRigid (n : ℕ) (G : SimpleGraph (Fin n)) (h : TwoRigid n G) :
    RigidHub n G := by
  classical
  obtain ⟨t, ⟨hinv, hg, hH1⟩, u, u', hu, hu', hne, hnm, qa, qa', hconn⟩ := h
  have ht : Function.Involutive t := hinv
  refine ⟨t, ⟨hinv, hg, hH1⟩, u, hu, qa, fun x y hx hy => ?_⟩
  have off : ∀ z, apexMatch t G u z → atO t z ≠ atO t u' := fun z hz e =>
    hnm (apexMatch_right ht hg e hz)
  refine Relation.TransGen.single ⟨hx, hy, Or.inr ⟨u', hu', hne, off x hx, off y hy, qa', ?_⟩⟩
  refine (hconn x y hx hy).mono ?_
  intro a b hab
  rw [SimpleGraph.fromRel_adj] at hab ⊢
  exact ⟨hab.1, hab.2.imp Or.inr Or.inr⟩

/-- Every graph of the family `TwoRigid` is reconstructible. -/
theorem twoRigid_reconstructible : Recon.ClassReconstructible TwoRigid :=
  fun n hn G h => rigidHub_reconstructible n hn G (rigidHub_of_twoRigid n G h)

end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h :=
  Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__h.rigidHub_reconstructible
