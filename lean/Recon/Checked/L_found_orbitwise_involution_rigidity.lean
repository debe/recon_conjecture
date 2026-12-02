import Mathlib
import Recon.Statements.S_found_orbitwise_involution_rigidity

namespace Recon.Checked.L_found_orbitwise_involution_rigidity

private abbrev fixSet {A : Type} (f : A → A) : Set A := {a | f a = a}

private lemma fixed_count {A B : Type} (e : A ≃ B) {f : A → A} {g : B → B}
    (h : ∀ a, e (f a) = g (e a)) : (fixSet f).ncard = (fixSet g).ncard := by
  apply Set.ncard_congr' (e.subtypeEquiv _)
  intro a
  change f a = a ↔ g (e a) = e a
  rw [← h, e.injective.eq_iff]

private lemma orbitwise {A : Type} [Finite A] {t k : A → A}
    (hk : ∀ a, k a = a ∨ k a = t a) :
    (fixSet t).ncard ≤ (fixSet k).ncard ∧
      ((fixSet k).ncard = (fixSet t).ncard → ∀ a, k a = t a) := by
  have sub : fixSet t ⊆ fixSet k := by
    intro a ha
    exact (hk a).elim id (fun h => h.trans ha)
  refine ⟨Set.ncard_le_ncard sub, fun he => ?_⟩
  have hs := Set.eq_of_subset_of_ncard_le sub he.le
  intro a
  rcases hk a with ha | ha
  · have h : a ∈ fixSet t := hs.symm ▸ (show a ∈ fixSet k from ha)
    exact ha.trans h.symm
  · exact ha

private lemma parity {A : Type} [Finite A] (f : A → A) (hf : Function.Involutive f) :
    Nat.card A ≡ (fixSet f).ncard [MOD 2] := by
  classical
  let _ := Fintype.ofFinite A
  have hi : f^[2 ^ 1] = id := by funext a; exact hf a
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hi
  change Nat.card A ≡ Nat.card (Function.fixedPoints f) [MOD 2]
  simpa only [← Nat.card_eq_fintype_card] using h

private lemma coset_mem {G : Type} [Group G] (C : Subgroup G) (θ μ : G) :
    θ • (QuotientGroup.mk μ : G ⧸ C) = QuotientGroup.mk μ ↔ μ⁻¹ * θ * μ ∈ C := by
  change QuotientGroup.mk (θ * μ) = (QuotientGroup.mk μ : G ⧸ C) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

private lemma coset_involutive {V : Type} {Y : SimpleGraph V} (C : Subgroup (Y ≃g Y))
    (θ : Y ≃g Y) (hθ : Function.Involutive θ) :
    Function.Involutive (fun x : (Y ≃g Y) ⧸ C => θ • x) := by
  have hs : θ * θ = 1 := RelIso.ext hθ
  intro x
  change θ • θ • x = x
  rw [← mul_smul, hs, one_smul]

end Recon.Checked.L_found_orbitwise_involution_rigidity

open Recon.Checked.L_found_orbitwise_involution_rigidity

theorem Recon.Checked.L_found_orbitwise_involution_rigidity : Recon.Statements.S_found_orbitwise_involution_rigidity := by
  classical
  intro V _ Y τ hτ C hCO
  let _ : Finite (Y ≃g Y) := Finite.of_injective (fun g : Y ≃g Y => (g : V → V))
    (fun _ _ h => RelIso.ext (congrFun h))
  let q₀ : (Y ≃g Y) ⧸ C := QuotientGroup.mk 1
  have htmem : τ ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl τ)
  have uniqueCoset : fixSet (fun x : (Y ≃g Y) ⧸ C => τ • x) = {q₀} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · apply (coset_mem C τ 1).2
      simpa using htmem
    · intro x
      obtain ⟨μ, rfl⟩ := QuotientGroup.mk_surjective x
      intro hx
      have hm := (coset_mem C τ μ).1 hx
      have hc := fixed_count μ.toEquiv (f := (μ⁻¹ * τ * μ : Y ≃g Y)) (g := τ)
        (fun a => by simp [RelIso.mul_apply])
      have he : μ⁻¹ * τ * μ = τ := RelIso.ext ((orbitwise ((hCO _).1 hm)).2 hc)
      have hμ : μ ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr (by
        change μ * τ = τ * μ
        calc
          μ * τ = μ * (μ⁻¹ * τ * μ) := congrArg (μ * ·) he.symm
          _ = τ * μ := by group)
      apply Eq.symm
      apply QuotientGroup.eq.mpr
      simpa using hμ
  have hpar := parity _ (coset_involutive C τ hτ)
  rw [uniqueCoset, Set.ncard_singleton] at hpar
  have ho : Odd C.index := by
    change Odd (Nat.card ((Y ≃g Y) ⧸ C))
    change Nat.card ((Y ≃g Y) ⧸ C) % 2 = 1 at hpar
    exact Nat.odd_iff.mpr hpar
  have conjInto : ∀ θ : Y ≃g Y, Function.Involutive θ → ∃ μ : Y ≃g Y, μ⁻¹ * θ * μ ∈ C := by
    intro θ hθ
    let F := fixSet (fun x : (Y ≃g Y) ⧸ C => θ • x)
    have hp := parity _ (coset_involutive C θ hθ)
    change Nat.card ((Y ≃g Y) ⧸ C) % 2 = F.ncard % 2 at hp
    have hpos : 0 < F.ncard := by
      change Nat.card ((Y ≃g Y) ⧸ C) % 2 = 1 at hpar
      omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    obtain ⟨μ, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨μ, (coset_mem C θ μ).1 hx⟩
  refine ⟨ho, conjInto, ?_⟩
  intro W _ X σ hσ φ
  let θ := (φ.symm.trans σ).trans φ
  have hθ : Function.Involutive θ := by
    intro x
    change φ (σ (φ.symm (φ (σ (φ.symm x))))) = x
    rw [RelIso.symm_apply_apply, hσ, RelIso.apply_symm_apply]
  obtain ⟨μ, hm⟩ := conjInto θ hθ
  let e := φ.trans μ.symm
  let k := μ⁻¹ * θ * μ
  have inter : ∀ w, e (σ w) = k (e w) := by
    intro w
    change μ.symm (φ (σ w)) = μ.symm (φ (σ (φ.symm (μ (μ.symm (φ w))))))
    rw [RelIso.apply_symm_apply, RelIso.symm_apply_apply]
  have hc := fixed_count e.toEquiv inter
  have hr := orbitwise ((hCO k).1 hm)
  refine ⟨hr.1.trans_eq hc.symm, fun h => ?_⟩
  have he := hr.2 (hc.symm.trans h)
  exact ⟨μ⁻¹, fun w => (inter w).trans (he (e w))⟩
