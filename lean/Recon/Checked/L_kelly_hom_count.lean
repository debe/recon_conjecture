import Mathlib
import Recon.Statements.S_kelly_hom_count
import Recon.Checked.L_conj_kelly_ulam__disconnected__kelly_induced_count
import Recon.Checked.L_conj_kelly_ulam__disconnected__iso_of_component_counts

namespace Recon.Checked.L_kelly_hom_count

open SimpleGraph

abbrev Proper (n : ℕ) := {S : Finset (Fin n) // S.card < n}

lemma card_of_iso {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {F : SimpleGraph (Fin k)} (h : Nonempty (G.induce (S : Set (Fin n)) ≃g F)) :
    S.card = k := by
  obtain ⟨e⟩ := h
  simpa using Fintype.card_congr e.toEquiv

lemma copy_card {n k : ℕ} (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin k))
    (hk : k < n) :
    Nat.card {S : Proper n // Nonempty (G.induce (S.1 : Set (Fin n)) ≃g F)} =
      {S : Finset (Fin n) | Nonempty (G.induce (S : Set (Fin n)) ≃g F)}.ncard := by
  classical
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  exact {
    toFun := fun S => ⟨S.1.1, S.2⟩
    invFun := fun S => ⟨⟨S.1, by rw [card_of_iso S.2]; exact hk⟩, S.2⟩
    left_inv := fun S => rfl
    right_inv := fun S => rfl }

lemma matching {n : ℕ} (G H : SimpleGraph (Fin n)) (h : Recon.Hypomorphic G H) :
    ∃ e : Proper n ≃ Proper n,
      ∀ S, Nonempty (G.induce (S.1 : Set (Fin n)) ≃g H.induce ((e S).1 : Set (Fin n))) := by
  classical
  let r : Proper n → Proper n → Prop := fun S T =>
    Nonempty (G.induce (S.1 : Set (Fin n)) ≃g G.induce (T.1 : Set (Fin n)))
  let s : Proper n → Proper n → Prop := fun S T =>
    Nonempty (G.induce (S.1 : Set (Fin n)) ≃g H.induce (T.1 : Set (Fin n)))
  have counts : ∀ k (hk : k < n) (F : SimpleGraph (Fin k)),
      Nat.card {S : Proper n // Nonempty (G.induce (S.1 : Set (Fin n)) ≃g F)} =
      Nat.card {S : Proper n // Nonempty (H.induce (S.1 : Set (Fin n)) ≃g F)} := by
    intro k hk F
    rw [copy_card G F hk, copy_card H F hk]
    exact Recon.Checked.L_conj_kelly_ulam__disconnected__kelly_induced_count n G H h k hk F
  have hc : ∀ S, Nat.card {T // r T S} = Nat.card {T // s S T} := by
    intro S
    let F := (G.induce (S.1 : Set (Fin n))).map (Fintype.equivFin (S.1 : Set (Fin n)))
    let i : G.induce (S.1 : Set (Fin n)) ≃g F := Iso.map _ _
    have hj : Fintype.card (S.1 : Set (Fin n)) < n := by simpa using S.2
    let e1 : {T : Proper n // Nonempty (G.induce (T.1 : Set (Fin n)) ≃g F)} ≃
        {T // r T S} := Equiv.subtypeEquivRight (fun T =>
      ⟨fun ⟨j⟩ => ⟨j.trans i.symm⟩, fun ⟨j⟩ => ⟨j.trans i⟩⟩)
    let e2 : {T : Proper n // Nonempty (H.induce (T.1 : Set (Fin n)) ≃g F)} ≃
        {T // s S T} := Equiv.subtypeEquivRight (fun T =>
      ⟨fun ⟨j⟩ => ⟨i.trans j.symm⟩, fun ⟨j⟩ => ⟨j.symm.trans i⟩⟩)
    exact (Nat.card_congr e1.symm).trans ((counts _ hj F).trans (Nat.card_congr e2))
  have hs : ∀ T, ∃ S, s S T := by
    intro T
    let F := (H.induce (T.1 : Set (Fin n))).map (Fintype.equivFin (T.1 : Set (Fin n)))
    let i : H.induce (T.1 : Set (Fin n)) ≃g F := Iso.map _ _
    have hj : Fintype.card (T.1 : Set (Fin n)) < n := by simpa using T.2
    obtain ⟨e⟩ := Finite.card_eq.mp (counts _ hj F)
    let S := e.symm ⟨T, ⟨i⟩⟩
    refine ⟨S.1, ?_⟩
    obtain ⟨j⟩ := S.2
    exact ⟨j.trans i.symm⟩
  have hr : Equivalence r :=
    ⟨fun S => ⟨Iso.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩
  have h1 : ∀ S S' T, s S T → s S' T → r S S' :=
    fun _ _ _ ⟨i⟩ ⟨j⟩ => ⟨i.trans j.symm⟩
  have h2 : ∀ S S' T, r S S' → s S' T → s S T :=
    fun _ _ _ ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩
  exact Recon.Checked.L_conj_kelly_ulam__disconnected__iso_of_component_counts.match_fibres
    r s hr h1 h2 hs hc

abbrev Onto {U V : Type*} (F : SimpleGraph U) (G : SimpleGraph V) :=
  {f : F →g G // Function.Surjective f}

noncomputable def ontoCongr {U V W : Type*} (F : SimpleGraph U)
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Onto F G ≃ Onto F H where
  toFun f := ⟨e.toHom.comp f.1, e.toEquiv.surjective.comp f.2⟩
  invFun f := ⟨e.symm.toHom.comp f.1, e.toEquiv.symm.surjective.comp f.2⟩
  left_inv f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro v
    exact e.toEquiv.symm_apply_apply (f.1 v)
  right_inv f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro v
    exact e.toEquiv.apply_symm_apply (f.1 v)

noncomputable def homImage {n k : ℕ} (hk : k < n)
    {F : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)} (f : F →g G) : Proper n :=
  ⟨Finset.univ.image f, by
    have hc : (Finset.univ.image f).card ≤ k := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := (f : Fin k → Fin n)))
    exact lt_of_le_of_lt hc hk⟩

lemma mem_homImage {n k : ℕ} (hk : k < n)
    {F : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)} (f : F →g G) (v : Fin n) :
    v ∈ (homImage hk f).1 ↔ ∃ x, f x = v := by
  simp [homImage]

noncomputable def restrictHom {n k : ℕ} (hk : k < n)
    {F : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)} {S : Proper n}
    (f : F →g G) (he : homImage hk f = S) : F →g G.induce (S.1 : Set (Fin n)) where
  toFun x := ⟨f x, by
    have hx : f x ∈ (homImage hk f).1 := (mem_homImage hk f _).mpr ⟨x, rfl⟩
    simpa [he] using hx⟩
  map_rel' h := f.map_rel h

lemma restrict_surjective {n k : ℕ} (hk : k < n)
    {F : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)} {S : Proper n}
    (f : F →g G) (he : homImage hk f = S) : Function.Surjective (restrictHom hk f he) := by
  intro ⟨v, hv⟩
  have hx : v ∈ (homImage hk f).1 := by simpa [he] using hv
  obtain ⟨x, hx⟩ := (mem_homImage hk f v).mp hx
  exact ⟨x, Subtype.ext hx⟩

noncomputable def fiberOntoEquiv {n k : ℕ} (hk : k < n)
    (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (S : Proper n) :
    {f : F →g G // homImage hk f = S} ≃ Onto F (G.induce (S.1 : Set (Fin n))) where
  toFun f := ⟨restrictHom hk f.1 f.2, restrict_surjective hk f.1 f.2⟩
  invFun f := ⟨(Embedding.induce (S.1 : Set (Fin n))).toHom.comp f.1, by
    apply Subtype.ext
    apply Finset.ext
    intro v
    rw [mem_homImage]
    change (∃ x, (f.1 x).1 = v) ↔ v ∈ S.1
    constructor
    · rintro ⟨x, rfl⟩
      exact (f.1 x).2
    · intro hv
      obtain ⟨x, hx⟩ := f.2 ⟨v, hv⟩
      exact ⟨x, congrArg Subtype.val hx⟩⟩
  left_inv f := by
    apply Subtype.ext
    exact DFunLike.ext _ _ (fun x => rfl)
  right_inv f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    exact Subtype.ext rfl

noncomputable def homDecomp {n k : ℕ} (hk : k < n)
    (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) :
    (F →g G) ≃ (Σ S : Proper n, Onto F (G.induce (S.1 : Set (Fin n)))) :=
  (Equiv.sigmaFiberEquiv (homImage hk (F := F) (G := G))).symm.trans
    (Equiv.sigmaCongrRight (fiberOntoEquiv hk F G))

end Recon.Checked.L_kelly_hom_count

theorem Recon.Checked.L_kelly_hom_count : Recon.Statements.S_kelly_hom_count := by
  intro n k G H F hk h
  classical
  obtain ⟨e, he⟩ := Recon.Checked.L_kelly_hom_count.matching G H h
  let E : (Σ S : Recon.Checked.L_kelly_hom_count.Proper n,
      Recon.Checked.L_kelly_hom_count.Onto F (G.induce (S.1 : Set (Fin n)))) ≃
      (Σ S : Recon.Checked.L_kelly_hom_count.Proper n,
      Recon.Checked.L_kelly_hom_count.Onto F (H.induce (S.1 : Set (Fin n)))) :=
    Equiv.sigmaCongr e (fun S => Recon.Checked.L_kelly_hom_count.ontoCongr F (he S).some)
  exact Nat.card_congr (((Recon.Checked.L_kelly_hom_count.homDecomp hk F G).trans E).trans
    (Recon.Checked.L_kelly_hom_count.homDecomp hk F H).symm)
