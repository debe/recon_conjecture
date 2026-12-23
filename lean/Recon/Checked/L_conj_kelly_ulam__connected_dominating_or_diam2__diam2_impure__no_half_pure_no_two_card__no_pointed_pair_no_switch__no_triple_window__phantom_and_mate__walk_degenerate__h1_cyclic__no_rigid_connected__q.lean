import Mathlib
import Recon.Basic
import Recon.Statements.S_found_matching_twist_normal_form
import Recon.Checked.L_found_matching_twist_normal_form
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__h1_rigid_connected
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__q

/-!
Round 39 draft (Scratch, not checked).  Candidate child `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__q`
(one tau-fixed vertex whose card has no unsigned quotient symmetry).

`bridge_twist`: the bridge of the rigid-connected sibling, with the local twist form added.
`glue_of_quotient_rigid`: if the card at one tau-fixed vertex x has only orbitwise
unsigned-type-preserving tau-commuting permutations, a card isomorphism K - x -> G - x
gives an isomorphism K -> G.  No rigid pair part, no second fixed vertex, no hypothesis
on the matching graph.
-/

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__q

open SimpleGraph
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__h1_rigid_connected

theorem matching_orbit {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (hinv : ∀ x, τ (τ x) = x) (haut : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i j : Fin n)
    (h : ¬ (G.Adj i j ↔ G.Adj i (τ j))) (a b : Fin n) (ha : a = i ∨ a = τ i)
    (hb : b = j ∨ b = τ j) : ¬ (G.Adj a b ↔ G.Adj a (τ b)) := by
  have h1 : G.Adj (τ i) j ↔ G.Adj i (τ j) := by
    have h3 := haut (τ i) j
    rw [hinv] at h3
    exact h3.symm
  have h2 : G.Adj (τ i) (τ j) ↔ G.Adj i j := haut i j
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · exact h
  · rw [hinv]
    exact fun h' => h h'.symm
  · rw [h1, h2]
    exact fun h' => h h'.symm
  · rw [h2, hinv, h1]
    exact h

theorem rep_mem {n : ℕ} (τ : Equiv.Perm (Fin n)) (hinv : ∀ x, τ (τ x) = x) (a : Fin n) :
    a = min a (τ a) ∨ a = τ (min a (τ a)) := by
  rcases min_choice a (τ a) with h | h
  · exact Or.inl h.symm
  · right
    rw [h, hinv]

theorem lt_aux (Kab Kab' Gab Gab' D : Prop) (e1 : Kab ↔ ((Gab ∧ ¬ D) ∨ (D ∧ ¬ Gab)))
    (e2 : Kab' ↔ ((Gab' ∧ ¬ D) ∨ (D ∧ ¬ Gab'))) (hD : D → ¬ (Gab ↔ Gab')) :
    ((Kab ↔ Gab) ∧ (Kab' ↔ Gab')) ∨ ((Kab ↔ Gab') ∧ (Kab' ↔ Gab)) := by
  by_cases h : D
  · have hne := hD h
    right
    constructor
    · rw [e1]; tauto
    · rw [e2]; tauto
  · left
    constructor
    · rw [e1]; tauto
    · rw [e2]; tauto

theorem bridge_twist (n : ℕ) (hn : 3 ≤ n) (G H : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (hinv : ∀ x, τ (τ x) = x) (haut : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (hH1 : ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) →
      (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
      ∀ f : Fin n → ℤ, (∀ k, ∑ x, f x * w k x = 0) →
      (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
      ∀ x, f (τ x) = -f x)
    (hhyp : Recon.Hypomorphic G H) :
    ∃ K : SimpleGraph (Fin n), Nonempty (K ≃g H) ∧ (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) ∧
      (∀ a b, τ a = a → (K.Adj a b ↔ G.Adj a b)) ∧
      (∀ x, Nonempty (Recon.card K x ≃g Recon.card G x)) ∧
      (∀ a b, ((K.Adj a b ↔ G.Adj a b) ∧ (K.Adj a (τ b) ↔ G.Adj a (τ b))) ∨
        ((K.Adj a b ↔ G.Adj a (τ b)) ∧ (K.Adj a (τ b) ↔ G.Adj a b))) := by
  obtain ⟨σ, hσ⟩ := hhyp
  have hcK : ∀ x, Nonempty (Recon.card G x ≃g Recon.card (H.comap σ) x) := fun x =>
    ⟨(hσ x).some.trans (Bridge.cardTransport H σ x).symm⟩
  have NF := Recon.Checked.L_found_matching_twist_normal_form n hn G τ hinv haut hH1
  obtain ⟨Q, hQM, hKQ⟩ := NF.1 (H.comap σ) hcK
  have hrep : ∀ x, min (τ x) (τ (τ x)) = min x (τ x) := by
    intro x
    rw [hinv x, min_comm]
  have hKadj : ∀ a b, (H.comap σ).Adj a b ↔
      ((G.Adj a b ∧ ¬ (s(min a (τ a), min b (τ b)) ∈ (Q : Set (Sym2 (Fin n))) ∧
          min a (τ a) ≠ min b (τ b))) ∨
        ((s(min a (τ a), min b (τ b)) ∈ (Q : Set (Sym2 (Fin n))) ∧
          min a (τ a) ≠ min b (τ b)) ∧ ¬ G.Adj a b)) := by
    intro a b
    rw [hKQ]
    simp only [sup_adj, sdiff_adj, comap_adj, fromEdgeSet_adj]
  have hmatch : ∀ a b, s(min a (τ a), min b (τ b)) ∈ (Q : Set (Sym2 (Fin n))) →
      ¬ (G.Adj a b ↔ G.Adj a (τ b)) := by
    intro a b hm
    have hM := hQM hm
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at hM
    have hij : ¬ (G.Adj (min a (τ a)) (min b (τ b)) ↔ G.Adj (min a (τ a)) (τ (min b (τ b)))) := by
      rcases hM with ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
      · exact h
      · intro h'
        apply h
        rw [G.adj_comm, G.adj_comm (min b (τ b))]
        have h3 := haut (τ (min a (τ a))) (min b (τ b))
        rw [hinv] at h3
        exact h'.trans h3
    exact matching_orbit G τ hinv haut _ _ hij a b (rep_mem τ hinv a) (rep_mem τ hinv b)
  refine ⟨H.comap σ, ⟨Bridge.comapIso H σ⟩, ?_, ?_, fun x => ⟨(hcK x).some.symm⟩, ?_⟩
  · intro a b
    rw [hKQ]
    simp only [sup_adj, sdiff_adj, comap_adj, fromEdgeSet_adj, hrep, haut]
  · intro a b ha
    have hD : ¬ (s(min a (τ a), min b (τ b)) ∈ (Q : Set (Sym2 (Fin n)))) := by
      intro hm
      have hM := hQM hm
      rw [ha, min_self] at hM
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at hM
      rw [ha] at hM
      rcases hM with ⟨_, h | h⟩
      · exact lt_irrefl a h.1
      · exact lt_irrefl a h.2.1
    rw [hKQ]
    simp only [sup_adj, sdiff_adj, comap_adj, fromEdgeSet_adj]
    tauto
  · intro a b
    have e2 := hKadj a (τ b)
    rw [hrep b] at e2
    exact lt_aux _ _ _ _ _ (hKadj a b) e2 (fun hD => hmatch a b hD.1)

theorem glue_of_quotient_rigid (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (hτ : Function.Involutive τ)
    (hG : ∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) (hK : ∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b)
    (hagree : ∀ a b, τ a = a → (K.Adj a b ↔ G.Adj a b))
    (hLT : ∀ a b, ((K.Adj a b ↔ G.Adj a b) ∧ (K.Adj a (τ b) ↔ G.Adj a (τ b))) ∨
        ((K.Adj a b ↔ G.Adj a (τ b)) ∧ (K.Adj a (τ b) ↔ G.Adj a b)))
    (x : Fin n) (hx : τ x = x)
    (hQR : ∀ e : Equiv.Perm (Fin n), e x = x → (∀ v, e (τ v) = τ (e v)) →
        (∀ a b, a ≠ x → b ≠ x →
          ((G.Adj (e a) (e b) ∧ G.Adj (e a) (τ (e b))) ↔ (G.Adj a b ∧ G.Adj a (τ b))) ∧
          ((G.Adj (e a) (e b) ∨ G.Adj (e a) (τ (e b))) ↔ (G.Adj a b ∨ G.Adj a (τ b)))) →
        ∀ v, e v = v ∨ e v = τ v)
    (hφ : Nonempty (Recon.card K x ≃g Recon.card G x)) : Nonempty (K ≃g G) := by
  have hτx : ∀ b, b ≠ x → τ b ≠ x := fun b hb h => hb (τ.injective (h.trans hx.symm))
  rcases CarrierDichotomy.carrier_dichotomy n G K τ hτ hG hK x hx hφ with
    ⟨g, hg⟩ | ⟨w, _, heq, hex, hcount⟩
  · obtain ⟨h, hhx, hhc, hha⟩ := PairPart.carrier_perm G K τ x hx g hg
    have horb : ∀ v, h v = v ∨ h v = τ v := by
      apply hQR h hhx hhc
      intro a b ha hb
      have e1 := hha a b ha hb
      have e2 := hha a (τ b) ha (hτx b hb)
      rw [hhc b] at e2
      rw [e1, e2]
      rcases hLT a b with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [k1, k2]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · rw [k1, k2]
        exact ⟨and_comm, or_comm⟩
    have hxadj : ∀ b, G.Adj x (h b) ↔ K.Adj x b := by
      intro b
      rw [hagree x b hx]
      rcases horb b with hb | hb
      · rw [hb]
      · rw [hb]
        exact PairPart.adj_fixed_tau G τ hG x b hx
    refine ⟨{ toEquiv := h, map_rel_iff' := ?_ }⟩
    intro a b
    change G.Adj (h a) (h b) ↔ K.Adj a b
    by_cases ha : a = x
    · rw [ha, hhx]
      exact hxadj b
    · by_cases hb : b = x
      · rw [hb, hhx, G.adj_comm, K.adj_comm]
        exact hxadj a
      · exact hha a b ha hb
  · exfalso
    obtain ⟨v, hv1, hv2⟩ := ExoticMovesNeighbourhood.exotic_moves_an_orbit n τ x hx w hcount hex
    have hcomm : ∀ u, ExoticMovesNeighbourhood.extPerm x w.toEquiv (τ u) =
        τ (ExoticMovesNeighbourhood.extPerm x w.toEquiv u) := by
      intro u
      change ExoticMovesNeighbourhood.extFun x w.toEquiv (τ u) =
        τ (ExoticMovesNeighbourhood.extFun x w.toEquiv u)
      by_cases hu : u = x
      · rw [hu, hx, ExoticMovesNeighbourhood.extFun_self, hx]
      · rw [ExoticMovesNeighbourhood.extFun_ne x _ (τ u) (hτx u hu),
          ExoticMovesNeighbourhood.extFun_ne x _ u hu]
        exact heq ⟨u, hu⟩ ⟨τ u, hτx u hu⟩ rfl
    have hval : ∀ u : ({x}ᶜ : Set (Fin n)),
        ExoticMovesNeighbourhood.extPerm x w.toEquiv u.1 = (w u).1 :=
      fun u => ExoticMovesNeighbourhood.extFun_coe x w.toEquiv u
    have horb := hQR (ExoticMovesNeighbourhood.extPerm x w.toEquiv)
      (ExoticMovesNeighbourhood.extFun_self x _) hcomm (by
        intro a b ha hb
        rw [← hcomm b, hval ⟨a, ha⟩, hval ⟨b, hb⟩, hval ⟨τ b, hτx b hb⟩]
        have e1 : G.Adj (w ⟨a, ha⟩).1 (w ⟨b, hb⟩).1 ↔ G.Adj a b :=
          w.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
        have e2 : G.Adj (w ⟨a, ha⟩).1 (w ⟨τ b, hτx b hb⟩).1 ↔ G.Adj a (τ b) :=
          w.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨τ b, hτx b hb⟩)
        rw [e1, e2]
        exact ⟨Iff.rfl, Iff.rfl⟩) v.1
    rw [hval v] at horb
    rcases horb with h | h
    · exact hv1 h
    · exact hv2 h

theorem main_thm : Recon.ClassReconstructible (fun n G => (∃ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ ∃ x : Fin n, τ x = x ∧ (∀ e : Equiv.Perm (Fin n), e x = x → (∀ v, e (τ v) = τ (e v)) → (∀ a b, a ≠ x → b ≠ x → ((G.Adj (e a) (e b) ∧ G.Adj (e a) (τ (e b))) ↔ (G.Adj a b ∧ G.Adj a (τ b))) ∧ ((G.Adj (e a) (e b) ∨ G.Adj (e a) (τ (e b))) ↔ (G.Adj a b ∨ G.Adj a (τ b)))) → ∀ v, e v = v ∨ e v = τ v))) := by
  intro n hn G hC H hhyp
  obtain ⟨τ, ⟨hinv, haut, hH1⟩, x, hx, hQR⟩ := hC
  obtain ⟨K, ⟨eKH⟩, hKs, hagree, hcards, hLT⟩ := bridge_twist n hn G H τ hinv haut hH1 hhyp
  obtain ⟨eKG⟩ := glue_of_quotient_rigid n G K τ hinv haut hKs hagree hLT x hx hQR (hcards x)
  exact ⟨eKG.symm.trans eKH⟩

end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__q

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__q : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__q :=
  Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__q.main_thm
