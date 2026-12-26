import Mathlib
import Recon.Checked.L_kelly_edge_count
import Recon.Checked.L_kelly_card_edges_add_degree
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__pr

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__pr
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric (extE extE_a extE_ne extE_adj deg_extE deg_T0 ncard_sum)

/-! Part B: marked pair-card rigidity (no gap needed; any isolated degree value marks). -/

/-- Core (no deck, no degrees).  `p` is an isomorphism off `z`, `q` an isomorphism off `s`,
`p r = q s`, `p z = q v`.  Then `q⁻¹ ∘ p` restricts to an isomorphism of 2-cards
`G - z - r → G - v - s`. -/
lemma coreIso {n : ℕ} {G H : SimpleGraph (Fin n)} {z s r v : Fin n} (p q : Fin n ≃ Fin n)
    (hp : ∀ a b : Fin n, a ≠ z → b ≠ z → (H.Adj (p a) (p b) ↔ G.Adj a b))
    (hq : ∀ a b : Fin n, a ≠ s → b ≠ s → (H.Adj (q a) (q b) ↔ G.Adj a b))
    (hr : p r = q s) (hv : p z = q v) :
    ∃ f : G.induce ({z, r}ᶜ : Set (Fin n)) ≃g G.induce ({v, s}ᶜ : Set (Fin n)),
      ∀ w : ({z, r}ᶜ : Set (Fin n)), (f w).1 = q.symm (p w.1) := by
  have fr : q.symm (p r) = s := by rw [hr]; simp
  have fz : q.symm (p z) = v := by rw [hv]; simp
  have hfs : ∀ w : Fin n, q.symm (p w) = s ↔ w = r := by
    intro w
    rw [← fr]
    exact ⟨fun h => p.injective (q.symm.injective h), fun h => by rw [h]⟩
  have hfv : ∀ w : Fin n, q.symm (p w) = v ↔ w = z := by
    intro w
    rw [← fz]
    exact ⟨fun h => p.injective (q.symm.injective h), fun h => by rw [h]⟩
  have hmem : ∀ w : Fin n, w ∈ ({z, r}ᶜ : Set (Fin n)) ↔
      (p.trans q.symm) w ∈ ({v, s}ᶜ : Set (Fin n)) := by
    intro w
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Equiv.trans_apply,
      not_or]
    rw [hfs, hfv]
  have hmem' : ∀ w : Fin n, w ∈ ({z, r}ᶜ : Set (Fin n)) ↔ w ≠ z ∧ w ≠ r := by
    intro w
    simp
  refine ⟨{ toEquiv := (p.trans q.symm).subtypeEquiv hmem, map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro a b
  have ha := (hmem' a.1).1 a.2
  have hb := (hmem' b.1).1 b.2
  have h1 := hq (q.symm (p a.1)) (q.symm (p b.1)) (fun h => ha.2 ((hfs a.1).1 h))
    (fun h => hb.2 ((hfs b.1).1 h))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  exact h1.symm.trans (hp a.1 b.1 ha.1 hb.1)

/-- Main lemma of part B.  `G`, `H` hypomorphic through `σ`, `φ`; `z`, `s`, `r` with `s ≠ z`
and the filled card map at `z` sending `r` to `σ s`.  If the 2-card isomorphisms
`G - z - r → G - v - s` that respect the degree window of `r` and preserve every isolated
degree value are rigid at `z` off the isolated degree values, then `G ≅ H`. -/
lemma mainB {n : ℕ} (hn : 3 ≤ n) {G H : SimpleGraph (Fin n)} (σ : Fin n ≃ Fin n)
    (φ : ∀ v : Fin n, Recon.card G v ≃g Recon.card H (σ v)) (hGH : Recon.Hypomorphic G H)
    (z s r : Fin n) (hsz : s ≠ z) (hprs : extE (φ z) r = σ s)
    (hrig : ∀ v : Fin n, v ≠ s → (G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨ (G.neighborSet r).ncard = (G.neighborSet s).ncard + 1) → (¬ G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨ (G.neighborSet r).ncard + 1 = (G.neighborSet s).ncard) → ∀ f : G.induce ({z, r}ᶜ : Set (Fin n)) ≃g G.induce ({v, s}ᶜ : Set (Fin n)), (∀ w : ({z, r}ᶜ : Set (Fin n)), (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w.1).ncard + 1 ∧ (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w.1).ncard) → (G.neighborSet (f w).1).ncard = (G.neighborSet w.1).ncard) → ∀ w : ({z, r}ᶜ : Set (Fin n)), ¬ (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w.1).ncard + 1 ∧ (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w.1).ncard) → (G.Adj v (f w).1 ↔ G.Adj z w.1)) :
    Nonempty (G ≃g H) := by
  classical
  have hσdeg : ∀ v : Fin n, (H.neighborSet (σ v)).ncard = (G.neighborSet v).ncard :=
    fun v => deg_T0 hn hGH (φ v).symm
  have hpz : extE (φ z) z = σ z := extE_a (φ z)
  have hqs : extE (φ s) s = σ s := extE_a (φ s)
  have hrz : r ≠ z := by
    intro h
    rw [h, hpz] at hprs
    exact hsz (σ.injective hprs).symm
  have hpadj : ∀ a b : Fin n, a ≠ z → b ≠ z →
      (H.Adj (extE (φ z) a) (extE (φ z) b) ↔ G.Adj a b) := fun a b ha hb => extE_adj (φ z) a b ha hb
  have hqadj : ∀ a b : Fin n, a ≠ s → b ≠ s →
      (H.Adj (extE (φ s) a) (extE (φ s) b) ↔ G.Adj a b) := fun a b ha hb => extE_adj (φ s) a b ha hb
  -- isolation of a degree value transfers to `H`
  have hisoH : ∀ e : ℕ, (∀ u : Fin n, (G.neighborSet u).ncard ≠ e + 1 ∧
      (G.neighborSet u).ncard + 1 ≠ e) → ∀ u' : Fin n, (H.neighborSet u').ncard ≠ e + 1 ∧
      (H.neighborSet u').ncard + 1 ≠ e := by
    intro e he u'
    have h4 := hσdeg (σ.symm u')
    rw [Equiv.apply_symm_apply] at h4
    rw [h4]
    exact he _
  -- a card map preserves an isolated degree value, forwards and backwards
  have L1 : ∀ v0 w : Fin n, w ≠ v0 →
      (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w).ncard + 1 ∧
        (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w).ncard) →
      (H.neighborSet (extE (φ v0) w)).ncard = (G.neighborSet w).ncard := by
    intro v0 w hwv hiso
    have h := hisoH _ hiso (extE (φ v0) w)
    have hd := deg_extE (φ v0) w hwv
    split_ifs at hd <;> omega
  have L1' : ∀ v0 w : Fin n, w ≠ v0 →
      (∀ u : Fin n, (G.neighborSet u).ncard ≠ (H.neighborSet (extE (φ v0) w)).ncard + 1 ∧
        (G.neighborSet u).ncard + 1 ≠ (H.neighborSet (extE (φ v0) w)).ncard) →
      (G.neighborSet w).ncard = (H.neighborSet (extE (φ v0) w)).ncard := by
    intro v0 w hwv hiso
    have h := hiso w
    have hd := deg_extE (φ v0) w hwv
    split_ifs at hd <;> omega
  -- equal degrees give the missing bit
  have L2 : ∀ v0 w : Fin n, w ≠ v0 →
      (H.neighborSet (extE (φ v0) w)).ncard = (G.neighborSet w).ncard →
      (H.Adj (σ v0) (extE (φ v0) w) ↔ G.Adj v0 w) := by
    intro v0 w hwv hw
    have hd := deg_extE (φ v0) w hwv
    by_cases h1 : G.Adj v0 w <;> by_cases h2 : H.Adj (σ v0) (extE (φ v0) w)
    · exact ⟨fun _ => h1, fun _ => h2⟩
    · rw [ite_eq_left h1, ite_eq_right h2] at hd; omega
    · rw [ite_eq_right h1, ite_eq_left h2] at hd; omega
    · exact ⟨fun h => (h2 h).elim, fun h => (h1 h).elim⟩
  -- the 2-card isomorphism
  have hv : extE (φ z) z = extE (φ s) ((extE (φ s)).symm (σ z)) := by
    rw [Equiv.apply_symm_apply]; exact hpz
  have hvs : (extE (φ s)).symm (σ z) ≠ s := by
    intro h
    have h2 := congrArg (extE (φ s)) h
    rw [Equiv.apply_symm_apply, hqs] at h2
    exact hsz (σ.injective h2).symm
  obtain ⟨f, hf⟩ := coreIso (extE (φ z)) (extE (φ s)) hpadj hqadj (hprs.trans hqs.symm) hv
  have hmem' : ∀ w : Fin n, w ∈ ({z, r}ᶜ : Set (Fin n)) ↔ w ≠ z ∧ w ≠ r := by
    intro w
    simp
  have hfs : ∀ w : ({z, r}ᶜ : Set (Fin n)), (f w).1 ≠ s := by
    intro w h
    have h2 := (f w).2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2
    exact h2.2 h
  have hqf : ∀ w : ({z, r}ᶜ : Set (Fin n)), extE (φ s) (f w).1 = extE (φ z) w.1 := by
    intro w
    rw [hf, Equiv.apply_symm_apply]
  -- the degree window of `r`
  have hwin := deg_extE (φ z) r hrz
  rw [hprs, hσdeg s] at hwin
  have hwin1 : G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨
      (G.neighborSet r).ncard = (G.neighborSet s).ncard + 1 := by
    intro h
    rw [ite_eq_left h] at hwin
    split_ifs at hwin <;> omega
  have hwin2 : ¬ G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨
      (G.neighborSet r).ncard + 1 = (G.neighborSet s).ncard := by
    intro h
    rw [ite_eq_right h] at hwin
    split_ifs at hwin <;> omega
  -- the marking: `f` preserves isolated degree values
  have hmark : ∀ w : ({z, r}ᶜ : Set (Fin n)),
      (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w.1).ncard + 1 ∧
        (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w.1).ncard) →
      (G.neighborSet (f w).1).ncard = (G.neighborSet w.1).ncard := by
    intro w hiso
    have hw := (hmem' w.1).1 w.2
    have h1 := L1 z w.1 hw.1 hiso
    have h2 := L1' s (f w).1 (hfs w)
    rw [hqf w, h1] at h2
    exact h2 hiso
  have hconc := hrig _ hvs hwin1 hwin2 f hmark
  -- adjacency to `z` off `r`
  have hoff : ∀ w : Fin n, w ≠ z → w ≠ r →
      (H.Adj (extE (φ z) z) (extE (φ z) w) ↔ G.Adj z w) := by
    intro w hwz hwr
    by_cases hiso : ∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w).ncard + 1 ∧
        (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w).ncard
    · rw [hpz]
      exact L2 z w hwz (L1 z w hwz hiso)
    · have h1 := hconc ⟨w, (hmem' w).2 ⟨hwz, hwr⟩⟩ hiso
      have h2 := hqadj ((extE (φ s)).symm (σ z)) (f ⟨w, (hmem' w).2 ⟨hwz, hwr⟩⟩).1 hvs (hfs _)
      rw [hqf, Equiv.apply_symm_apply] at h2
      rw [hpz]
      exact h2.trans h1
  -- adjacency to `z` at `r`, by counting the degree of `z`
  have hatr : H.Adj (extE (φ z) z) (extE (φ z) r) ↔ G.Adj z r := by
    have e1 := ncard_sum H (σ z)
    have e2 := ncard_sum G z
    rw [← Equiv.sum_comp (extE (φ z)) (fun y => if H.Adj (σ z) y then (1 : ℤ) else 0),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at e1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at e2
    have hrest : ∑ y ∈ Finset.univ.erase r, (if H.Adj (σ z) (extE (φ z) y) then (1 : ℤ) else 0) =
        ∑ y ∈ Finset.univ.erase r, (if G.Adj z y then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hyr := Finset.ne_of_mem_erase hy
      by_cases hyz : y = z
      · rw [hyz, hpz, ite_eq_right (H.loopless.irrefl _), ite_eq_right (G.loopless.irrefl _)]
      · have h3 := hoff y hyz hyr
        rw [hpz] at h3
        simp only [h3]
    rw [hrest] at e1
    have e3 : ((H.neighborSet (σ z)).ncard : ℤ) = ((G.neighborSet z).ncard : ℤ) := by
      rw [hσdeg z]
    rw [hpz]
    by_cases h1 : G.Adj z r <;> by_cases h2 : H.Adj (σ z) (extE (φ z) r)
    · exact ⟨fun _ => h1, fun _ => h2⟩
    · rw [ite_eq_right h2] at e1; rw [ite_eq_left h1] at e2; omega
    · rw [ite_eq_left h2] at e1; rw [ite_eq_right h1] at e2; omega
    · exact ⟨fun h => (h2 h).elim, fun h => (h1 h).elim⟩
  have hall : ∀ w : Fin n, w ≠ z → (H.Adj (extE (φ z) z) (extE (φ z) w) ↔ G.Adj z w) := by
    intro w hwz
    by_cases hwr : w = r
    · rw [hwr]; exact hatr
    · exact hoff w hwz hwr
  refine ⟨{ toEquiv := extE (φ z), map_rel_iff' := ?_ }⟩
  intro a b
  by_cases ha : a = z
  · by_cases hb : b = z
    · rw [ha, hb]
      exact ⟨fun h => (H.loopless.irrefl _ h).elim, fun h => (G.loopless.irrefl _ h).elim⟩
    · rw [ha]; exact hall b hb
  · by_cases hb : b = z
    · rw [hb, H.adj_comm, G.adj_comm]; exact hall a ha
    · exact hpadj a b ha hb

/-- Fixed target hole `s`: marked pair-card rigidity at `(s, z)` gives reconstruction. -/
theorem mprS_reconstructible : Recon.ClassReconstructible (fun n G => (∃ s z : Fin n, s ≠ z ∧ ∀ r v : Fin n, r ≠ z → v ≠ s → (G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨ (G.neighborSet r).ncard = (G.neighborSet s).ncard + 1) → (¬ G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨ (G.neighborSet r).ncard + 1 = (G.neighborSet s).ncard) → ∀ f : G.induce ({z, r}ᶜ : Set (Fin n)) ≃g G.induce ({v, s}ᶜ : Set (Fin n)), (∀ w : ({z, r}ᶜ : Set (Fin n)), (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w.1).ncard + 1 ∧ (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w.1).ncard) → (G.neighborSet (f w).1).ncard = (G.neighborSet w.1).ncard) → ∀ w : ({z, r}ᶜ : Set (Fin n)), ¬ (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w.1).ncard + 1 ∧ (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w.1).ncard) → (G.Adj v (f w).1 ↔ G.Adj z w.1))) := by
  classical
  intro n hn G hG H hGH
  obtain ⟨s, z, hsz, hrig⟩ := hG
  have hGH' := hGH
  obtain ⟨σ, hσ⟩ := hGH
  let φ : ∀ v : Fin n, Recon.card G v ≃g Recon.card H (σ v) := fun v => (hσ v).some
  have hprs : extE (φ z) ((extE (φ z)).symm (σ s)) = σ s := Equiv.apply_symm_apply _ _
  have hrz : (extE (φ z)).symm (σ s) ≠ z := by
    intro h
    rw [h, extE_a] at hprs
    exact hsz (σ.injective hprs).symm
  exact mainB hn σ φ hGH' z s _ hsz hprs (fun v hv => hrig _ v hrz hv)

/-- Fixed source hole `r`: marked pair-card rigidity at `(r, z)` gives reconstruction. -/
theorem mprR_reconstructible : Recon.ClassReconstructible (fun n G => (∃ r z : Fin n, r ≠ z ∧ ∀ s v : Fin n, s ≠ z → v ≠ s → (G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨ (G.neighborSet r).ncard = (G.neighborSet s).ncard + 1) → (¬ G.Adj z r → (G.neighborSet r).ncard = (G.neighborSet s).ncard ∨ (G.neighborSet r).ncard + 1 = (G.neighborSet s).ncard) → ∀ f : G.induce ({z, r}ᶜ : Set (Fin n)) ≃g G.induce ({v, s}ᶜ : Set (Fin n)), (∀ w : ({z, r}ᶜ : Set (Fin n)), (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w.1).ncard + 1 ∧ (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w.1).ncard) → (G.neighborSet (f w).1).ncard = (G.neighborSet w.1).ncard) → ∀ w : ({z, r}ᶜ : Set (Fin n)), ¬ (∀ u : Fin n, (G.neighborSet u).ncard ≠ (G.neighborSet w.1).ncard + 1 ∧ (G.neighborSet u).ncard + 1 ≠ (G.neighborSet w.1).ncard) → (G.Adj v (f w).1 ↔ G.Adj z w.1))) := by
  classical
  intro n hn G hG H hGH
  obtain ⟨r, z, hrz, hrig⟩ := hG
  have hGH' := hGH
  obtain ⟨σ, hσ⟩ := hGH
  let φ : ∀ v : Fin n, Recon.card G v ≃g Recon.card H (σ v) := fun v => (hσ v).some
  have hprs : extE (φ z) r = σ (σ.symm (extE (φ z) r)) := (Equiv.apply_symm_apply _ _).symm
  have hsz : σ.symm (extE (φ z) r) ≠ z := by
    intro h
    have h2 := congrArg σ h
    rw [Equiv.apply_symm_apply] at h2
    exact hrz ((extE (φ z)).injective (h2.trans (extE_a (φ z)).symm))
  exact mainB hn σ φ hGH' z _ r hsz hprs (fun v hv => hrig _ v hsz hv)

/-- The degree-free special case: plain pair-card rigidity at `(s, z)`. -/
theorem pairRigid_reconstructible : Recon.ClassReconstructible (fun n G => (∃ s z : Fin n, s ≠ z ∧ ∀ r v : Fin n, r ≠ z → v ≠ s → ∀ f : G.induce ({z, r}ᶜ : Set (Fin n)) ≃g G.induce ({v, s}ᶜ : Set (Fin n)), ∀ w : ({z, r}ᶜ : Set (Fin n)), G.Adj v (f w).1 ↔ G.Adj z w.1)) := by
  intro n hn G hG
  obtain ⟨s, z, hsz, hrig⟩ := hG
  exact mprS_reconstructible n hn G
    ⟨s, z, hsz, fun r v hr hv _ _ f _ w _ => hrig r v hr hv f w⟩

end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__pr

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__pr : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__pr := by
  intro n hn G hG
  exact hG.elim (Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__pr.mprS_reconstructible n hn G) (Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__pr.mprR_reconstructible n hn G)
