import Mathlib
import Recon.Statements.S_found_intertwining_card_extension

namespace Recon.Checked.L_found_intertwining_card_extension

open SimpleGraph

variable {n : ℕ} {K G : SimpleGraph (Fin n)} {x x' : Fin n}

def fill (f : Recon.card K x ≃g Recon.card G x') (y : Fin n) : Fin n :=
  if h : y = x then x' else (f ⟨y, h⟩).val

lemma fillHole (f : Recon.card K x ≃g Recon.card G x') : fill f x = x' := by
  simp [fill]

lemma fillInverse (f : Recon.card K x ≃g Recon.card G x') :
    Function.LeftInverse (fill f.symm) (fill f) := by
  intro y
  by_cases hy : y = x
  · subst y
    rw [fillHole, fillHole]
  · let z := f ⟨y, hy⟩
    have hz : z.val ≠ x' := z.property
    change fill f.symm (fill f y) = y
    rw [show fill f y = z.val by simp [fill, hy, z]]
    simpa only [fill, dite_eq_right hz] using congrArg Subtype.val (f.symm_apply_apply ⟨y, hy⟩)

lemma fillBijective (f : Recon.card K x ≃g Recon.card G x') : Function.Bijective (fill f) :=
  ⟨(fillInverse f).injective, (fillInverse f.symm).surjective⟩

lemma cardAdj (f : Recon.card K x ≃g Recon.card G x') {a b : Fin n} (ha : a ≠ x) (hb : b ≠ x) :
    G.Adj (fill f a) (fill f b) ↔ K.Adj a b := by
  simp only [fill, dite_eq_right ha, dite_eq_right hb]
  exact f.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

lemma extendOfNeighbors (f : Recon.card K x ≃g Recon.card G x')
    (h : ∀ y, G.Adj x' (fill f y) ↔ K.Adj x y) :
    ∃ e : K ≃g G, ∀ y, e y = fill f y := by
  let e := Equiv.ofBijective (fill f) (fillBijective f)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro a b
  change G.Adj (fill f a) (fill f b) ↔ K.Adj a b
  by_cases ha : a = x
  · subst a
    rw [fillHole]
    exact h b
  by_cases hb : b = x
  · subst b
    simpa only [fillHole, G.adj_comm (fill f a), K.adj_comm a] using h a
  exact cardAdj f ha hb

lemma partnerImage (J : SimpleGraph (Fin n)) (τ : Fin n → Fin n) (ht : Function.Involutive τ)
    (hm : ∀ a b, J.Adj (τ a) (τ b) ↔ J.Adj a b) (x : Fin n) :
    τ '' {v | J.Adj (τ x) v ∧ v ≠ x} = {v | J.Adj x v ∧ v ≠ τ x} := by
  ext v
  obtain ⟨y, rfl⟩ := ht.surjective v
  rw [ht.injective.mem_set_image]
  change (J.Adj (τ x) y ∧ y ≠ x) ↔ (J.Adj x (τ y) ∧ τ y ≠ τ x)
  rw [ht.injective.ne_iff, ← hm (τ x) y, ht x]

lemma pinned (τ : K ≃g K) (ht : Function.Involutive τ)
    (hg : ∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b)
    (f : Recon.card K x ≃g Recon.card G x) (hx : τ x ≠ x)
    (hpin : fill f (τ x) = τ x) (hpair : K.Adj x (τ x) ↔ G.Adj x (τ x))
    (hset : fill f '' (τ '' {y | K.Adj (τ x) y ∧ y ≠ x}) =
      τ '' (fill f '' {y | K.Adj (τ x) y ∧ y ≠ x})) :
    ∃ e : K ≃g G, ∀ y, e y = fill f y := by
  have hb := fillBijective f
  have hA : fill f '' {y | K.Adj (τ x) y ∧ y ≠ x} = {z | G.Adj (τ x) z ∧ z ≠ x} := by
    ext z
    obtain ⟨y, rfl⟩ := hb.surjective z
    rw [hb.injective.mem_set_image]
    change (K.Adj (τ x) y ∧ y ≠ x) ↔ (G.Adj (τ x) (fill f y) ∧ fill f y ≠ x)
    have hne : fill f y ≠ x ↔ y ≠ x := by
      simpa only [fillHole] using (hb.injective.ne_iff (x := y) (y := x))
    rw [hne]
    by_cases hy : y = x
    · simp [hy]
    · have h := cardAdj f hx hy
      rw [hpin] at h
      rw [h]
  rw [partnerImage K τ ht (fun _ _ => τ.map_rel_iff) x, hA, partnerImage G τ ht hg x] at hset
  apply extendOfNeighbors f
  intro y
  by_cases hy : y = τ x
  · simpa only [hy, hpin] using hpair.symm
  · have hne : fill f y ≠ τ x := by rwa [← hpin, hb.injective.ne_iff]
    have h := Set.ext_iff.mp hset (fill f y)
    rw [hb.injective.mem_set_image] at h
    change (K.Adj x y ∧ y ≠ τ x) ↔ (G.Adj x (fill f y) ∧ fill f y ≠ τ x) at h
    exact ⟨fun hG => (h.mpr ⟨hG, hne⟩).1, fun hK => (h.mp ⟨hK, hy⟩).1⟩

lemma intertwined (α : K ≃g K) (β : G ≃g G) (f : Recon.card K x ≃g Recon.card G x')
    (hx : α x ≠ x) (hpin : fill f (α x) = β x')
    (hcomm : ∀ y, K.Adj x y → y ≠ α.symm x → fill f (α y) = β (fill f y))
    (hexc : K.Adj x (α.symm x) ↔ G.Adj x' (fill f (α.symm x)))
    (hdeg : (K.neighborSet x).ncard = (G.neighborSet x').ncard) :
    ∃ e : K ≃g G, ∀ y, e y = fill f y := by
  have hi := (fillBijective f).injective
  have hsub : fill f '' K.neighborSet x ⊆ G.neighborSet x' := by
    rintro z ⟨y, hy, rfl⟩
    by_cases he : y = α.symm x
    · subst y
      exact hexc.mp hy
    · have hay : α y ≠ x := fun h => he (by rw [← h, α.symm_apply_apply])
      have h := (cardAdj f hx hay).mpr (α.map_rel_iff.mpr hy)
      rw [hpin, hcomm y hy he] at h
      exact β.map_rel_iff.mp h
  have hEq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_image_of_injective _ hi, hdeg])
  apply extendOfNeighbors f
  intro y
  have h := Set.ext_iff.mp hEq (fill f y)
  rw [hi.mem_set_image] at h
  exact h.symm

end Recon.Checked.L_found_intertwining_card_extension

theorem Recon.Checked.L_found_intertwining_card_extension : Recon.Statements.S_found_intertwining_card_extension := by
  intro n K G
  constructor
  · intro τ ht hg x f
    dsimp only
    intro hx hpin hpair
    constructor
    · intro hcomm
      apply Recon.Checked.L_found_intertwining_card_extension.pinned τ ht hg f hx hpin hpair
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr hcomm
    · exact Recon.Checked.L_found_intertwining_card_extension.pinned τ ht hg f hx hpin hpair
  · intro α β x x' f
    exact Recon.Checked.L_found_intertwining_card_extension.intertwined α β f
