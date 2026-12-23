import Mathlib
import Recon.Basic
import Recon.Statements.S_found_pinned_parity_reconstruction
import Recon.Checked.L_found_pinned_parity_reconstruction
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p

/-!
Round 39 draft (Scratch, not checked).  Candidate child `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p`
(pinned pair deletion, by the checked `found_pinned_parity_reconstruction`).  Bridge: integral H1 (kernel form, as in the frozen
statements below `walk_degenerate`) gives real H1 (span form, as in the checked `found_pinned_*`,
`found_matching_twist_iso_cut`, `found_pair_deletion_descent`, `found_orbit_deletion_separation`).
-/

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p

open SimpleGraph

noncomputable def wI {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ → Fin n → ℤ
  | 0 => fun _ => 1
  | k + 1 => fun x => ∑ y, Set.indicator (G.neighborSet x) (wI G k) y

theorem walk_cast {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ)) = fun x => (wI G k x : ℝ) := by
  induction k with
  | zero =>
    ext x
    simp [wI]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext x
    have hs : wI G (k + 1) x = ∑ y, Set.indicator (G.neighborSet x) (wI G k) y := rfl
    rw [hs, Int.cast_sum]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : G.Adj x y <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborSet, h]

theorem real_of_integral {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) (hinv : ∀ x, τ (τ x) = x)
    (hH1 : ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) →
      (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
      ∀ f : Fin n → ℤ, (∀ k, ∑ x, f x * w k x = 0) →
      (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
      ∀ x, f (τ x) = -f x) :
    ∀ f : Fin n → ℝ, (∀ x, f (τ x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0)) := by
  classical
  have key : ∀ a : Fin n, (Pi.single a (1 : ℚ) + Pi.single (τ a) (1 : ℚ) : Fin n → ℚ) ∈
      Submodule.span ℚ (Set.range (fun k : ℕ => fun x : Fin n => ((wI G k x : ℤ) : ℚ)) ∪
        Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℚ) else 0)) := by
    intro a
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    have hφv : ∀ v : Fin n → ℚ, φ v = ∑ i, v i * φ (Pi.single i 1) := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have hNne : ((∏ x : Fin n, (φ (Pi.single x 1)).den : ℕ) : ℚ) ≠ 0 := by
      have h : (∏ x : Fin n, (φ (Pi.single x 1)).den) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun x _ => (φ (Pi.single x 1)).den_ne_zero)
      exact_mod_cast h
    have hfZ : ∀ x : Fin n, ∃ m : ℤ, (m : ℚ) =
        ((∏ x : Fin n, (φ (Pi.single x 1)).den : ℕ) : ℚ) * φ (Pi.single x 1) := by
      intro x
      have hd : (φ (Pi.single x 1)).den ∣ ∏ x : Fin n, (φ (Pi.single x 1)).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
      obtain ⟨c, hc⟩ := hd
      refine ⟨(φ (Pi.single x 1)).num * c, ?_⟩
      rw [hc]
      push_cast
      rw [← Rat.mul_den_eq_num (φ (Pi.single x 1))]
      ring
    choose fZ hfZ using hfZ
    have horth : ∀ vZ : Fin n → ℤ, (fun x => (vZ x : ℚ)) ∈
        (Set.range (fun k : ℕ => fun x : Fin n => ((wI G k x : ℤ) : ℚ)) ∪
        Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℚ) else 0)) →
        ∑ x, fZ x * vZ x = 0 := by
      intro vZ hv
      have h0 := hφ _ (Submodule.subset_span hv)
      rw [hφv] at h0
      have h1 : ((∑ x, fZ x * vZ x : ℤ) : ℚ) = 0 := by
        push_cast
        simp_rw [hfZ]
        calc ∑ x, ((∏ x : Fin n, (φ (Pi.single x 1)).den : ℕ) : ℚ) * φ (Pi.single x 1) * (vZ x : ℚ)
            = ((∏ x : Fin n, (φ (Pi.single x 1)).den : ℕ) : ℚ) *
                ∑ x, (vZ x : ℚ) * φ (Pi.single x 1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              ring
          _ = 0 := by rw [h0, mul_zero]
      exact_mod_cast h1
    have hanti := hH1 (wI G) (fun _ => rfl) (fun _ _ => rfl) fZ
      (fun k => horth (wI G k) (Or.inl ⟨k, rfl⟩))
      (fun j => by
        have h := horth (fun x => if G.degree x = j then 1 else 0)
          (Or.inr ⟨j, by ext x; by_cases h : G.degree x = j <;> simp [h]⟩)
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, SimpleGraph.ncard_neighborSet]
        simpa [mul_ite] using h)
    have hg : φ (Pi.single (τ a) 1) = - φ (Pi.single a 1) := by
      have h' : ((fZ (τ a) : ℤ) : ℚ) = ((-fZ a : ℤ) : ℚ) := by rw [hanti a]
      rw [Int.cast_neg, hfZ, hfZ, ← mul_neg] at h'
      exact mul_left_cancel₀ hNne h'
    rw [map_add, hg]
    ring
  have cast_mem : ∀ v : Fin n → ℚ, v ∈ Submodule.span ℚ
      (Set.range (fun k : ℕ => fun x : Fin n => ((wI G k x : ℤ) : ℚ)) ∪
        Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℚ) else 0)) →
      (fun x => (v x : ℝ)) ∈ Submodule.span ℝ
        (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
         Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      apply Submodule.subset_span
      rcases hv with ⟨k, rfl⟩ | ⟨d, rfl⟩
      · left
        refine ⟨k, ?_⟩
        change ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ)) =
          fun x => (((wI G k x : ℤ) : ℚ) : ℝ)
        rw [walk_cast]
        ext x
        simp
      · right
        refine ⟨d, ?_⟩
        ext x
        change (if G.degree x = d then (1 : ℝ) else 0) =
          (((if G.degree x = d then (1 : ℚ) else 0) : ℚ) : ℝ)
        by_cases h : G.degree x = d <;> simp [h]
    | zero =>
      have h : (fun x : Fin n => (((0 : Fin n → ℚ) x : ℚ) : ℝ)) = 0 := by
        ext x
        simp
      rw [h]
      exact Submodule.zero_mem _
    | add v w _ _ ihv ihw =>
      have h : (fun x => ((v + w) x : ℝ)) = (fun x => (v x : ℝ)) + (fun x => (w x : ℝ)) := by
        ext x
        simp
      rw [h]
      exact Submodule.add_mem _ ihv ihw
    | smul r v _ ih =>
      have h : (fun x => ((r • v) x : ℝ)) = (r : ℝ) • (fun x => (v x : ℝ)) := by
        ext x
        simp
      rw [h]
      exact Submodule.smul_mem _ _ ih
  intro f hf
  have hsum : f = ∑ a, (f a / 2) •
      (fun x => (((Pi.single a (1 : ℚ) + Pi.single (τ a) (1 : ℚ) : Fin n → ℚ) x : ℚ) : ℝ)) := by
    ext x
    have h1 : ∑ a, f a / 2 * (if x = a then (1 : ℝ) else 0) = f x / 2 := by simp
    have h2 : ∑ a, f a / 2 * (if x = τ a then (1 : ℝ) else 0) = f x / 2 := by
      rw [← Equiv.sum_comp τ]
      simp [hinv, hf]
    have hcast : ∀ a : Fin n,
        (((Pi.single a (1 : ℚ) + Pi.single (τ a) (1 : ℚ) : Fin n → ℚ) x : ℚ) : ℝ) =
          (if x = a then (1 : ℝ) else 0) + (if x = τ a then (1 : ℝ) else 0) := by
      intro a
      simp only [Pi.add_apply, Pi.single_apply, Rat.cast_add]
      congr 1 <;> split_ifs <;> simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcast, mul_add,
      Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  rw [hsum]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (cast_mem _ (key a)))

theorem main_thm : Recon.ClassReconstructible (fun n G => (by classical exact (∃ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ (let orb := fun x : Fin n => ({x, τ x} : Finset (Fin n)); let Ω := ↥(Set.range orb); let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω); let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y; ∃ (u : Fin n) (hu : τ u ≠ u), let i := atO u; let U := (i.valᶜ : Finset (Fin n)); let X := G.induce (U : Set _); (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) → (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) ∧ (let a := (⟨τ u, hu⟩ : ({u}ᶜ : Set (Fin n))); ∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g Recon.card (Recon.card G u) a) → b = a) ∧ (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), τ (κ x).val = y.val → (κ y).val = τ x.val) → ∀ x : ↥(U : Set _), G.degree (κ x).val % 2 = G.degree x.val % 2))))) := by
  classical
  intro n hn G hC
  obtain ⟨τ, ⟨hinv, haut, hH1⟩, u, hu, h1, h2, h3⟩ := hC
  exact Recon.Checked.L_found_pinned_parity_reconstruction n hn G τ hinv haut
    (real_of_integral G τ hinv hH1) u hu h1 h2 h3

end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p :=
  Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p.main_thm
