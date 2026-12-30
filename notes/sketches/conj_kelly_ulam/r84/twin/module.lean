import Mathlib

/-!
# Round 84, line TWIN: the tree filtration does not see what is outside a module

Compiler artifact only; nothing here is a gate verdict or a checked result.

`treeFilt A k` is `𝒫_k` of arf_card_sums C4.5/C4.9: the span of the rooted tree counts with at most
`k` edges, defined as the least family of subspaces that contains `1` at level `0`, is increasing,
is mapped one level up by `A`, and is closed under pointwise products with levels adding.

`treeFilt_module`: if the vertex set is `U ⊕ X` and every vertex of `X` is joined to all of `U` or to
none of it (`U` is a module; the `U`–`X` block of `A` is `fun _ z => c z`), then the restriction of
`𝒫_k(A)` to `U` is exactly `𝒫_k(A_U)`.  Hence the twin depths `k_A`, `k_C` of two orbits inside a
module, and the dimensions of the filtration up to `|X|`, are those of the module alone:
no argument about the filtration can use a property of `G` that is created by the vertices
outside a module, such as "both diameters are at most 2" (substitute into `C₅`).
-/

namespace Recon.Scratch.R84Twin

open Finset

section Def

variable {V : Type*} [Fintype V]

/-- A family of subspaces closed under the tree operations. -/
def TreeClosed (A : Matrix V V ℝ) (F : ℕ → Submodule ℝ (V → ℝ)) : Prop :=
  (fun _ => (1 : ℝ)) ∈ F 0 ∧ (∀ k, F k ≤ F (k + 1)) ∧
    (∀ k f, f ∈ F k → A.mulVec f ∈ F (k + 1)) ∧
    (∀ a b f g, f ∈ F a → g ∈ F b → f * g ∈ F (a + b))

/-- `𝒫_k`: the least tree-closed family, evaluated at `k`. -/
def treeFilt (A : Matrix V V ℝ) (k : ℕ) : Submodule ℝ (V → ℝ) :=
  sInf {S | ∃ F, TreeClosed A F ∧ S = F k}

theorem treeFilt_le (A : Matrix V V ℝ) (F : ℕ → Submodule ℝ (V → ℝ)) (hF : TreeClosed A F)
    (k : ℕ) : treeFilt A k ≤ F k :=
  sInf_le ⟨F, hF, rfl⟩

theorem treeFilt_closed (A : Matrix V V ℝ) : TreeClosed A (treeFilt A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [treeFilt, Submodule.mem_sInf]
    rintro S ⟨F, hF, rfl⟩
    exact hF.1
  · intro k f hf
    rw [treeFilt, Submodule.mem_sInf]
    rintro S ⟨F, hF, rfl⟩
    exact hF.2.1 k (treeFilt_le A F hF k hf)
  · intro k f hf
    rw [treeFilt, Submodule.mem_sInf]
    rintro S ⟨F, hF, rfl⟩
    exact hF.2.2.1 k f (treeFilt_le A F hF k hf)
  · intro a b f g hf hg
    rw [treeFilt, Submodule.mem_sInf]
    rintro S ⟨F, hF, rfl⟩
    exact hF.2.2.2 a b f g (treeFilt_le A F hF a hf) (treeFilt_le A F hF b hg)

theorem const_mem_treeFilt (A : Matrix V V ℝ) (k : ℕ) (r : ℝ) :
    (fun _ => r) ∈ treeFilt A k := by
  induction k with
  | zero =>
    have h := (treeFilt A 0).smul_mem r (treeFilt_closed A).1
    have e : (r • fun _ : V => (1 : ℝ)) = fun _ => r := by funext v; simp
    rwa [e] at h
  | succ k ih => exact (treeFilt_closed A).2.1 k ih

end Def

section Module

variable {U X : Type*} [Fintype U] [Fintype X] [DecidableEq U] [DecidableEq X]

/-- Restriction of a function on `U ⊕ X` to `U`. -/
def restr : (U ⊕ X → ℝ) →ₗ[ℝ] (U → ℝ) := LinearMap.funLeft ℝ ℝ Sum.inl

theorem restr_apply (f : U ⊕ X → ℝ) (u : U) : restr (X := X) f u = f (Sum.inl u) := rfl

/-- The adjacency-type matrix of a graph on `U ⊕ X` in which `U` is a module. -/
def modMat (AU : Matrix U U ℝ) (c : X → ℝ) (C : Matrix X U ℝ) (D : Matrix X X ℝ) :
    Matrix (U ⊕ X) (U ⊕ X) ℝ :=
  Matrix.fromBlocks AU (Matrix.of fun _ z => c z) C D

theorem restr_mulVec (AU : Matrix U U ℝ) (c : X → ℝ) (C : Matrix X U ℝ) (D : Matrix X X ℝ)
    (f : U ⊕ X → ℝ) :
    restr ((modMat AU c C D).mulVec f)
      = AU.mulVec (restr f) + fun _ => ∑ z, c z * f (Sum.inr z) := by
  funext u
  simp [restr_apply, modMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Module lemma for the tree filtration.**  The restriction of `𝒫_k(G)` to a module `U` is
`𝒫_k(G[U])`. -/
theorem treeFilt_module (AU : Matrix U U ℝ) (c : X → ℝ) (C : Matrix X U ℝ) (D : Matrix X X ℝ)
    (k : ℕ) : (treeFilt (modMat AU c C D) k).map restr = treeFilt AU k := by
  apply le_antisymm
  · -- restrictions of tree counts of `G` are tree counts of `G[U]`
    rw [Submodule.map_le_iff_le_comap]
    refine treeFilt_le _ (fun k => (treeFilt AU k).comap restr) ⟨?_, ?_, ?_, ?_⟩ k
    · exact (treeFilt_closed AU).1
    · intro k f hf
      exact (treeFilt_closed AU).2.1 k hf
    · intro k f hf
      rw [Submodule.mem_comap, restr_mulVec]
      exact (treeFilt AU (k + 1)).add_mem ((treeFilt_closed AU).2.2.1 k _ hf)
        (const_mem_treeFilt AU (k + 1) _)
    · intro a b f g hf hg
      exact (treeFilt_closed AU).2.2.2 a b _ _ hf hg
  · -- and conversely
    refine treeFilt_le _ (fun k => (treeFilt (modMat AU c C D) k).map restr) ⟨?_, ?_, ?_, ?_⟩ k
    · exact ⟨fun _ => 1, (treeFilt_closed _).1, rfl⟩
    · intro k
      exact Submodule.map_mono ((treeFilt_closed _).2.1 k)
    · rintro k _ ⟨f, hf, rfl⟩
      refine ⟨(modMat AU c C D).mulVec f - fun _ => ∑ z, c z * f (Sum.inr z), ?_, ?_⟩
      · exact (treeFilt _ (k + 1)).sub_mem ((treeFilt_closed _).2.2.1 k f hf)
          (const_mem_treeFilt _ (k + 1) _)
      · rw [map_sub, restr_mulVec]
        funext u
        simp [restr_apply]
    · rintro a b _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨f * g, (treeFilt_closed _).2.2.2 a b f g hf hg, rfl⟩

/-- Twin depths inside a module are those of the module: two vertices of `U` are separated by
`𝒫_k(G)` iff they are separated by `𝒫_k(G[U])`. -/
theorem twin_depth_module (AU : Matrix U U ℝ) (c : X → ℝ) (C : Matrix X U ℝ) (D : Matrix X X ℝ)
    (k : ℕ) (u u' : U) :
    (∀ f ∈ treeFilt (modMat AU c C D) k, f (Sum.inl u) = f (Sum.inl u'))
      ↔ ∀ g ∈ treeFilt AU k, g u = g u' := by
  rw [← treeFilt_module AU c C D k]
  constructor
  · rintro h _ ⟨f, hf, rfl⟩
    exact h f hf
  · intro h f hf
    exact h (restr f) ⟨f, hf, rfl⟩

/-- The filtration of `G` is at most `|X|` dimensions larger than that of the module. -/
theorem finrank_treeFilt_le (AU : Matrix U U ℝ) (c : X → ℝ) (C : Matrix X U ℝ) (D : Matrix X X ℝ)
    (k : ℕ) :
    Module.finrank ℝ (treeFilt (modMat AU c C D) k)
      ≤ Module.finrank ℝ (treeFilt AU k) + Fintype.card X := by
  have hmem : ∀ f : treeFilt (modMat AU c C D) k, restr (f : U ⊕ X → ℝ) ∈ treeFilt AU k := by
    intro f
    rw [← treeFilt_module AU c C D k]
    exact ⟨f, f.2, rfl⟩
  let φ : treeFilt (modMat AU c C D) k →ₗ[ℝ] (treeFilt AU k) × (X → ℝ) :=
    LinearMap.prod
      (LinearMap.codRestrict (treeFilt AU k) (restr.comp (Submodule.subtype _)) hmem)
      ((LinearMap.funLeft ℝ ℝ Sum.inr).comp (Submodule.subtype _))
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 : restr (f : U ⊕ X → ℝ) = 0 := congrArg Subtype.val (congrArg Prod.fst hf)
    have h2 : (fun z => (f : U ⊕ X → ℝ) (Sum.inr z)) = 0 := congrArg Prod.snd hf
    apply Subtype.ext
    funext v
    rcases v with u | z
    · exact congrFun h1 u
    · exact congrFun h2 z
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  simpa [Module.finrank_prod] using h

/-- **Twin depths do not see the outside of a module.**  Two outside structures `(X, c, C, D)`
and `(X', c', C', D')` around the same module give the same twin separation at every level.
Use: `X'` = `X` minus one vertex `f` (the card at an outside vertex), or `X'` = `X` plus the 8
frame vertices of the round 84 frame substitution. -/
theorem twin_depth_outside_indep {X' : Type*} [Fintype X'] [DecidableEq X']
    (AU : Matrix U U ℝ) (c : X → ℝ) (C : Matrix X U ℝ) (D : Matrix X X ℝ)
    (c' : X' → ℝ) (C' : Matrix X' U ℝ) (D' : Matrix X' X' ℝ) (k : ℕ) (u u' : U) :
    (∀ f ∈ treeFilt (modMat AU c C D) k, f (Sum.inl u) = f (Sum.inl u'))
      ↔ ∀ f ∈ treeFilt (modMat AU c' C' D') k, f (Sum.inl u) = f (Sum.inl u') :=
  (twin_depth_module AU c C D k u u').trans (twin_depth_module AU c' C' D' k u u').symm

/-- **The thin-filtration bound survives substitution.**  If the module satisfies
`dim 𝒫_k ≤ k + F + s`, the whole graph satisfies it with `F + |X|` in place of `F`.
For the frame substitution `|X| = 8` and the number of fixed vertices grows by exactly 8. -/
theorem thin_bound_module (AU : Matrix U U ℝ) (c : X → ℝ) (C : Matrix X U ℝ) (D : Matrix X X ℝ)
    (k F s : ℕ) (h : Module.finrank ℝ (treeFilt AU k) ≤ k + F + s) :
    Module.finrank ℝ (treeFilt (modMat AU c C D) k) ≤ k + (F + Fintype.card X) + s := by
  have := finrank_treeFilt_le AU c C D k
  omega

end Module

end Recon.Scratch.R84Twin

#print axioms Recon.Scratch.R84Twin.treeFilt_module
#print axioms Recon.Scratch.R84Twin.twin_depth_module
#print axioms Recon.Scratch.R84Twin.finrank_treeFilt_le
#print axioms Recon.Scratch.R84Twin.twin_depth_outside_indep
#print axioms Recon.Scratch.R84Twin.thin_bound_module
