import Mathlib
import Recon.Basic
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__h1_rigid_connected
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__g

/-!
Round 39 draft (Scratch, not checked).  Candidate child `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__g`
(rigid pair part, two fixed vertices, no exotic card involution).

`carrier_or_exotic`: with a rigid pair part, at a tau-fixed vertex x either a tau-equivariant
card isomorphism K - x -> G - x exists, or G - x carries an explicit exotic involution pi.
`main_thm`: H1 + rigid pair part + two fixed vertices + no exotic involution is reconstructible.
Neither the cut-connectedness of the matching graph nor the bound F <= P is assumed.
-/

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__g

open SimpleGraph
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__h1_rigid_connected

/-- The exotic datum at a tau-fixed vertex x: a nontrivial involutive automorphism pi of the
card G - x which fixes every tau-moved vertex, moving exactly as many vertices as there are
tau-moved vertices outside a tau-invariant set S of moved vertices with no matching edge
leaving it. -/
def ExoticAt {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (x : Fin n) : Prop :=
  ∃ π : Fin n ≃ Fin n, (∀ v, π (π v) = v) ∧ (∀ v, τ v ≠ v → π v = v) ∧ π x = x ∧ (∃ f, π f ≠ f) ∧ (∀ a b, a ≠ x → b ≠ x → (G.Adj (π a) (π b) ↔ G.Adj a b)) ∧ ∃ S : Set (Fin n), (∀ a ∈ S, τ a ≠ a) ∧ (∀ a ∈ S, τ a ∈ S) ∧ (∀ a ∈ S, ∀ b, τ b ≠ b → b ∉ S → (G.Adj a b ↔ G.Adj a (τ b))) ∧ {b : Fin n | τ b ≠ b ∧ b ∉ S}.ncard = {f : Fin n | π f ≠ f}.ncard

theorem carrier_or_exotic (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (hτ : Function.Involutive τ)
    (hG : ∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) (hK : ∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b)
    (hCOP : ∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) →
        (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) →
        ∀ v, g v = v ∨ g v = τ v)
    (x : Fin n) (hx : τ x = x) (hφ : Nonempty (Recon.card K x ≃g Recon.card G x)) :
    (∃ g : Recon.card K x ≃g Recon.card G x,
        ∀ v u : ({x}ᶜ : Set (Fin n)), u.1 = τ v.1 → (g u).1 = τ (g v).1) ∨ ExoticAt G τ x := by
  rcases CarrierDichotomy.carrier_dichotomy n G K τ hτ hG hK x hx hφ with
    h | ⟨w, hw, heq, hex, hcount⟩
  · exact Or.inl h
  · right
    have horb := PairPart.pair_part_orbitwise n G τ hτ hCOP x hx w heq
    have hne : ∀ a, τ a ≠ a → a ≠ x := fun a h ha => h (by rw [ha]; exact hx)
    have hτmoved : ∀ a, τ a ≠ a → τ (τ a) ≠ τ a := fun a h h' => h (τ.injective h')
    have hc := ExoticMovesNeighbourhood.exotic_count n τ x w hcount
    have hwF : ∀ v : ({x}ᶜ : Set (Fin n)), τ v.1 = v.1 → τ (w v).1 = (w v).1 :=
      fun v h => (heq v v h.symm).symm
    classical
    let pf : Fin n → Fin n := fun v => if h : τ v = v ∧ v ≠ x then (w ⟨v, h.2⟩).1 else v
    have pf_fix : ∀ v : ({x}ᶜ : Set (Fin n)), τ v.1 = v.1 → pf v.1 = (w v).1 := by
      intro v h
      have h' : τ v.1 = v.1 ∧ v.1 ≠ x := ⟨h, v.2⟩
      change (if h : τ v.1 = v.1 ∧ v.1 ≠ x then (w ⟨v.1, h.2⟩).1 else v.1) = (w v).1
      split
      · rfl
      · contradiction
    have pf_else : ∀ v, ¬ (τ v = v ∧ v ≠ x) → pf v = v := by
      intro v h
      change (if h : τ v = v ∧ v ≠ x then (w ⟨v, h.2⟩).1 else v) = v
      split
      · contradiction
      · rfl
    have pf_mov : ∀ v, τ v ≠ v → pf v = v := fun v h => pf_else v (fun h' => h h'.1)
    have pf_x : pf x = x := pf_else x (fun h' => h'.2 rfl)
    have pf_inv : Function.Involutive pf := by
      intro v
      by_cases h : τ v = v ∧ v ≠ x
      · rw [pf_fix ⟨v, h.2⟩ h.1, pf_fix (w ⟨v, h.2⟩) (hwF ⟨v, h.2⟩ h.1), hw]
      · rw [pf_else v h, pf_else v h]
    have pf_ne : ∀ f, pf f ≠ f ↔ ∃ hf : f ≠ x, τ f = f ∧ w ⟨f, hf⟩ ≠ ⟨f, hf⟩ := by
      intro f
      constructor
      · intro h
        by_cases h' : τ f = f ∧ f ≠ x
        · refine ⟨h'.2, h'.1, fun hwf => h ?_⟩
          rw [pf_fix ⟨f, h'.2⟩ h'.1, hwf]
        · exact (h (pf_else f h')).elim
      · rintro ⟨hf, hτf, hwf⟩ h
        apply hwf
        apply Subtype.ext
        rw [← pf_fix ⟨f, hf⟩ hτf]
        exact h
    -- the set where w acts as tau
    have hS2 : ∀ a ∈ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a},
        τ a ∈ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a} := by
      rintro a ⟨h, hwa⟩
      refine ⟨hτmoved a h, ?_⟩
      rw [heq ⟨a, hne a h⟩ ⟨τ a, hne _ (hτmoved a h)⟩ rfl, hwa]
    have hwb : ∀ b (hb : τ b ≠ b),
        b ∉ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a} →
        (w ⟨b, hne b hb⟩).1 = b := by
      intro b hb hbS
      rcases horb ⟨b, hne b hb⟩ hb with h | h
      · exact h
      · exact (hbS ⟨hb, h⟩).elim
    have hcut : ∀ a ∈ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a},
        ∀ b, τ b ≠ b → b ∉ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a} →
          (G.Adj a b ↔ G.Adj a (τ b)) := by
      rintro a ⟨ha, hwa⟩ b hb hbS
      have h1 : G.Adj (w ⟨a, hne a ha⟩).1 (w ⟨b, hne b hb⟩).1 ↔ G.Adj a b :=
        w.map_rel_iff (a := ⟨a, hne a ha⟩) (b := ⟨b, hne b hb⟩)
      rw [hwa, hwb b hb hbS] at h1
      have h2 : G.Adj (τ a) b ↔ G.Adj a (τ b) := by
        have h3 := hG (τ a) b
        rw [hτ a] at h3
        exact h3.symm
      exact h1.symm.trans h2
    -- a fixed vertex and a moved vertex: pi preserves adjacency
    have hfm : ∀ a b : Fin n, a ≠ x → τ a = a → τ b ≠ b → (G.Adj (pf a) (pf b) ↔ G.Adj a b) := by
      intro a b hax ha hb
      rw [pf_fix ⟨a, hax⟩ ha, pf_mov b hb]
      have h1 : G.Adj (w ⟨a, hax⟩).1 (w ⟨b, hne b hb⟩).1 ↔ G.Adj a b :=
        w.map_rel_iff (a := ⟨a, hax⟩) (b := ⟨b, hne b hb⟩)
      rcases horb ⟨b, hne b hb⟩ hb with h | h
      · rw [h] at h1
        exact h1
      · rw [h, PairPart.adj_fixed_tau G τ hG _ b (hwF ⟨a, hax⟩ ha)] at h1
        exact h1
    refine ⟨pf_inv.toPerm pf, pf_inv, pf_mov, pf_x, ?_, ?_,
      {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a}, fun a ha => ha.1, hS2, hcut, ?_⟩
    · -- some vertex is moved by pi
      by_contra hno
      have hall : ∀ f, pf f = f := fun f => by
        by_contra hf
        exact hno ⟨f, hf⟩
      have hempty2 : {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1 ∧ w v ≠ v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hv
        apply Subtype.ext
        rw [← pf_fix v hv]
        exact hall v.1
      rw [hempty2, Set.ncard_empty] at hc
      have hempty : {v : ({x}ᶜ : Set (Fin n)) | w v = v ∧ τ v.1 ≠ v.1} = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hc
      obtain ⟨v, hv⟩ := hex
      apply hv
      by_cases hfix : τ v.1 = v.1
      · rw [← pf_fix v hfix, hall v.1, hfix]
      · rcases horb v hfix with h | h
        · have hmem : v ∈ {v : ({x}ᶜ : Set (Fin n)) | w v = v ∧ τ v.1 ≠ v.1} :=
            ⟨Subtype.ext h, hfix⟩
          rw [hempty] at hmem
          exact hmem.elim
        · exact h
    · -- pi is an automorphism of the card
      intro a b hax hbx
      change G.Adj (pf a) (pf b) ↔ G.Adj a b
      by_cases ha : τ a = a
      · by_cases hb : τ b = b
        · rw [pf_fix ⟨a, hax⟩ ha, pf_fix ⟨b, hbx⟩ hb]
          exact w.map_rel_iff (a := ⟨a, hax⟩) (b := ⟨b, hbx⟩)
        · exact hfm a b hax ha hb
      · by_cases hb : τ b = b
        · rw [G.adj_comm, G.adj_comm a b]
          exact hfm b a hbx hb ha
        · rw [pf_mov a ha, pf_mov b hb]
    · -- the count
      have hL : {v : ({x}ᶜ : Set (Fin n)) | w v = v ∧ τ v.1 ≠ v.1}.ncard =
          {b : Fin n | τ b ≠ b ∧
            b ∉ {a : Fin n | ∃ h : τ a ≠ a, (w ⟨a, hne a h⟩).1 = τ a}}.ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        congr 1
        ext b
        constructor
        · rintro ⟨v, ⟨hwv, hv⟩, rfl⟩
          refine ⟨hv, ?_⟩
          rintro ⟨_, h⟩
          apply hv
          rw [← h]
          exact congrArg Subtype.val hwv
        · rintro ⟨hb, hbS⟩
          exact ⟨⟨b, hne b hb⟩, ⟨Subtype.ext (hwb b hb hbS), hb⟩, rfl⟩
      have hR : {v : ({x}ᶜ : Set (Fin n)) | τ v.1 = v.1 ∧ w v ≠ v}.ncard =
          {f : Fin n | pf f ≠ f}.ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        congr 1
        ext f
        constructor
        · rintro ⟨v, ⟨hv, hwv⟩, rfl⟩
          exact (pf_ne v.1).mpr ⟨v.2, hv, hwv⟩
        · intro hf
          obtain ⟨hfx, hτf, hwf⟩ := (pf_ne f).mp hf
          exact ⟨⟨f, hfx⟩, ⟨hτf, hwf⟩, rfl⟩
      exact hL.symm.trans (hc.trans hR)

theorem main_thm : Recon.ClassReconstructible (fun n G => (∃ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ (∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) → (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) → ∀ v, g v = v ∨ g v = τ v) ∧ (∃ x y, x ≠ y ∧ τ x = x ∧ τ y = y) ∧ ¬ (∃ x : Fin n, τ x = x ∧ ∃ π : Fin n ≃ Fin n, (∀ v, π (π v) = v) ∧ (∀ v, τ v ≠ v → π v = v) ∧ π x = x ∧ (∃ f, π f ≠ f) ∧ (∀ a b, a ≠ x → b ≠ x → (G.Adj (π a) (π b) ↔ G.Adj a b)) ∧ ∃ S : Set (Fin n), (∀ a ∈ S, τ a ≠ a) ∧ (∀ a ∈ S, τ a ∈ S) ∧ (∀ a ∈ S, ∀ b, τ b ≠ b → b ∉ S → (G.Adj a b ↔ G.Adj a (τ b))) ∧ {b : Fin n | τ b ≠ b ∧ b ∉ S}.ncard = {f : Fin n | π f ≠ f}.ncard))) := by
  intro n hn G hC H hhyp
  obtain ⟨τ, ⟨hinv, haut, hH1⟩, hCO, h2, hnoex⟩ := hC
  obtain ⟨K, ⟨eKH⟩, hKs, hagree, hcards⟩ := Bridge.bridge n hn G H τ hinv haut hH1 hhyp
  obtain ⟨eKG⟩ := PairPart.gluing_at_fixed n G K τ hinv haut hKs hagree hCO h2
    (fun x hx => (carrier_or_exotic n G K τ hinv haut hKs hCO x hx (hcards x)).resolve_right
      (fun hex => hnoex ⟨x, hx, hex⟩))
  exact ⟨eKG.symm.trans eKH⟩

/-- The hypotheses of the checked rigid-connected sibling (cut-connected matching graph,
F at most P) exclude the exotic datum, so `main_thm` covers every graph that sibling covers. -/
theorem no_exotic_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hM : ∀ S : Set (Fin n), (∀ a ∈ S, τ a ≠ a) → (∀ a ∈ S, τ a ∈ S) → S.Nonempty → (∃ b, τ b ≠ b ∧ b ∉ S) → ∃ a ∈ S, ∃ b, τ b ≠ b ∧ b ∉ S ∧ ¬ (G.Adj a b ↔ G.Adj a (τ b)))
    (hF : {v : Fin n | τ v = v}.ncard ≤ {v : Fin n | τ v ≠ v}.ncard) :
    ¬ (∃ x : Fin n, τ x = x ∧ ∃ π : Fin n ≃ Fin n, (∀ v, π (π v) = v) ∧ (∀ v, τ v ≠ v → π v = v) ∧ π x = x ∧ (∃ f, π f ≠ f) ∧ (∀ a b, a ≠ x → b ≠ x → (G.Adj (π a) (π b) ↔ G.Adj a b)) ∧ ∃ S : Set (Fin n), (∀ a ∈ S, τ a ≠ a) ∧ (∀ a ∈ S, τ a ∈ S) ∧ (∀ a ∈ S, ∀ b, τ b ≠ b → b ∉ S → (G.Adj a b ↔ G.Adj a (τ b))) ∧ {b : Fin n | τ b ≠ b ∧ b ∉ S}.ncard = {f : Fin n | π f ≠ f}.ncard) := by
  rintro ⟨x, hx, π, hπ, hπP, hπx, ⟨f, hf⟩, -, S, hS1, hS2, hcut, hcount⟩
  have hsub : {f : Fin n | π f ≠ f} ⊆ {v : Fin n | τ v = v} \ {x} := by
    intro g hg
    refine ⟨?_, ?_⟩
    · by_contra hτg
      exact hg (hπP g hτg)
    · intro hgx
      exact hg (by rw [Set.mem_singleton_iff.mp hgx]; exact hπx)
  have h1 : {f : Fin n | π f ≠ f}.ncard + 1 ≤ {v : Fin n | τ v = v}.ncard := by
    rw [← Set.ncard_sdiff_singleton_add_one (show x ∈ {v : Fin n | τ v = v} from hx)]
    exact Nat.add_le_add_right (Set.ncard_le_ncard hsub (Set.toFinite _)) 1
  by_cases hSne : S.Nonempty
  · by_cases hB : ∃ b, τ b ≠ b ∧ b ∉ S
    · obtain ⟨a, ha, b, hb, hbS, hab⟩ := hM S hS1 hS2 hSne hB
      exact hab (hcut a ha b hb hbS)
    · have hempty : {b : Fin n | τ b ≠ b ∧ b ∉ S} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hb => hB ⟨b, hb⟩
      rw [hempty, Set.ncard_empty] at hcount
      have h0 : {f : Fin n | π f ≠ f} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hcount.symm
      have hmem : f ∈ {f : Fin n | π f ≠ f} := hf
      rw [h0] at hmem
      exact hmem
  · have hall : {b : Fin n | τ b ≠ b ∧ b ∉ S} = {v : Fin n | τ v ≠ v} := by
      ext b
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, fun hbS => hSne ⟨b, hbS⟩⟩
    rw [hall] at hcount
    omega

end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__g

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__g : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__g :=
  Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__g.main_thm
