import Mathlib
import Recon.Statements.S_kelly_fixed_point_parity
import Recon.Checked.L_conj_kelly_ulam__disconnected__kelly_induced_count

namespace Recon.Checked.L_kelly_fixed_point_parity

lemma count {n k : ℕ} (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin k))
    (τ : Equiv.Perm (Fin n)) (hi : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) :
    {S : Finset (Fin n) | S.map τ.toEmbedding = S ∧ Nonempty (G.induce (S : Set (Fin n)) ≃g F)}.ncard % 2 =
    {S : Finset (Fin n) | Nonempty (G.induce (S : Set (Fin n)) ≃g F)}.ncard % 2 := by
  classical
  let C : Set (Finset (Fin n)) := {S | Nonempty (G.induce (S : Set (Fin n)) ≃g F)}
  let B : Set (Finset (Fin n)) := {S | S.map τ.toEmbedding = S ∧ S ∈ C}
  let a : G ≃g G := { toEquiv := τ, map_rel_iff' := ha _ _ }
  let f : C → C := fun S => ⟨S.val.map τ.toEmbedding, by
    have hb : Set.BijOn a (S.val : Set (Fin n)) (S.val.map τ.toEmbedding : Set (Fin n)) := by
      change Set.BijOn τ _ _
      rw [Finset.coe_map]
      exact τ.injective.bijOn_image
    exact ⟨(a.induce hb).symm.trans S.property.some⟩⟩
  have twice : Function.Involutive f := by
    intro S
    apply Subtype.ext
    change (S.val.map τ.toEmbedding).map τ.toEmbedding = S.val
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [hi z] using hz
    · intro hx
      exact ⟨τ x, ⟨x, hx, rfl⟩, hi x⟩
  have iter : f^[2 ^ 1] = id := by funext x; exact twice x
  let e : f.fixedPoints ≃ B := {
    toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property, x.val.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.2⟩, Subtype.ext x.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := Equiv.Perm.card_fixedPoints_modEq iter
  change Fintype.card C % 2 = Fintype.card f.fixedPoints % 2 at h
  rw [Fintype.card_congr e, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at h
  exact h.symm

end Recon.Checked.L_kelly_fixed_point_parity

theorem Recon.Checked.L_kelly_fixed_point_parity : Recon.Statements.S_kelly_fixed_point_parity := by
  intro n G H h τ hi hG hH k hk F
  rw [Recon.Checked.L_kelly_fixed_point_parity.count G F τ hi hG,
    Recon.Checked.L_kelly_fixed_point_parity.count H F τ hi hH,
    Recon.Checked.L_conj_kelly_ulam__disconnected__kelly_induced_count n G H h k hk F]
