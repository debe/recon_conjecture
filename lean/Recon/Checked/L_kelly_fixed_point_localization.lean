import Mathlib
import Recon.Checked.L_kelly_fixed_point_parity
import Recon.Statements.S_kelly_fixed_point_localization

namespace Recon.Checked.L_kelly_fixed_point_localization

end Recon.Checked.L_kelly_fixed_point_localization

theorem Recon.Checked.L_kelly_fixed_point_localization : Recon.Statements.S_kelly_fixed_point_localization := by
  classical
  intro n G H h τ hi hG hH U hcard hU onlyU
  let X := G.induce (U : Set (Fin n))
  let e : (U : Set (Fin n)) ≃ Fin U.card := Fintype.equivFinOfCardEq (by simp)
  let F := X.map e
  let i : X ≃g F := SimpleGraph.Iso.map e X
  let copies := fun J : SimpleGraph (Fin n) => {W : Finset (Fin n) | W.map τ.toEmbedding = W ∧ Nonempty (J.induce (W : Set (Fin n)) ≃g F)}
  have parity : (copies G).ncard % 2 = (copies H).ncard % 2 :=
    Recon.Checked.L_kelly_fixed_point_parity n G H h τ hi hG hH U.card hcard F
  have one : copies G = {U} := by
    ext W
    constructor
    · rintro ⟨hw, ⟨j⟩⟩
      exact onlyU W hw (Or.inl ⟨j.trans i.symm⟩)
    · rintro (rfl : W = U)
      exact ⟨hU, ⟨i⟩⟩
  by_contra absent
  have zero : copies H = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro W ⟨hw, ⟨j⟩⟩
    have iso := j.trans i.symm
    have he := onlyU W hw (Or.inr ⟨iso⟩)
    subst W
    exact absent ⟨iso⟩
  rw [one, zero] at parity
  simp at parity
