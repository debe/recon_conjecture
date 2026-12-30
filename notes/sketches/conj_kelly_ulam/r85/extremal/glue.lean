import Mathlib
import Recon.Basic

/-!
# Round 85, line EXTREMAL: Kocay's lemma for two glued patterns (order `n`)

Compiler artifact only; nothing here is a gate verdict or a checked result.

Patterns are relations `R₁` on `U₁`, `R₂` on `U₂`; an `R`-hom into `Y` is a function `f` with
`R a b → Y.Adj (f a) (f b)`.  `glueCount R₁ R₂ Y` is the number of `(f₁, f₂, u, v)` with
`f₁ u = f₂ v`, i.e. the sum over all gluings `u = v` of the hom counts of the glued pattern.
`glue_count_eq`: for graphs with aligned cards and `|U₁| + |U₂| ≤ n + 1`, `|U₁|, |U₂| < n`, the
glued count is the same.  For `|U₁| + |U₂| = n + 1` the glued patterns have exactly `n` vertices,
so this is deck information of order `n` (Kocay 1981; proof: a pair with spanning joint image
and a collision is a pair of injective maps meeting in one vertex).
-/

namespace Recon.Scratch.R85Glue

open Classical
noncomputable section

variable {n : ℕ} {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂]

/-- `R`-homs as a predicate on functions. -/
def IsHomR {U : Type} (R : U → U → Prop) (Y : SimpleGraph (Fin n)) (f : U → Fin n) : Prop :=
  ∀ a b, R a b → Y.Adj (f a) (f b)

/-- Image of a map, as a finset. -/
def im {U α : Type} [Fintype U] (f : U → α) : Finset α := Finset.univ.image f

lemma mem_im {U α : Type} [Fintype U] (f : U → α) (y : α) : y ∈ im f ↔ ∃ u, f u = y := by
  simp [im]

lemma im_card_le {U α : Type} [Fintype U] (f : U → α) : (im f).card ≤ Fintype.card U := by
  simpa [im] using Finset.card_image_le (s := Finset.univ) (f := f)

lemma im_card_of_inj {U α : Type} [Fintype U] (f : U → α) (h : Function.Injective f) :
    (im f).card = Fintype.card U := by
  rw [im, Finset.card_image_of_injective _ h, Finset.card_univ]

lemma inj_of_im_card {U α : Type} [Fintype U] (f : U → α) (h : (im f).card = Fintype.card U) :
    Function.Injective f := by
  rw [im, ← Finset.card_univ] at h
  exact fun a b hab => Finset.card_image_iff.mp h (by simp) (by simp) hab

/-- The colliding pairs. -/
def collSet {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) : Finset (U₁ × U₂) :=
  Finset.univ.filter (fun p : U₁ × U₂ => f₁ p.1 = f₂ p.2)

lemma mem_collSet {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) (p : U₁ × U₂) :
    p ∈ collSet f₁ f₂ ↔ f₁ p.1 = f₂ p.2 := by simp [collSet]

/-- Number of cross collisions. -/
def coll {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) : ℕ := (collSet f₁ f₂).card

/-- Joint image. -/
def joint {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) : Finset α := im f₁ ∪ im f₂

/-- Common image. -/
def meet {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) : Finset α := im f₁ ∩ im f₂

lemma mem_joint {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) (y : α) :
    y ∈ joint f₁ f₂ ↔ y ∈ im f₁ ∨ y ∈ im f₂ := by simp [joint]

lemma mem_meet {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) (y : α) :
    y ∈ meet f₁ f₂ ↔ y ∈ im f₁ ∧ y ∈ im f₂ := by simp [meet]

lemma joint_add_meet {α : Type} (f₁ : U₁ → α) (f₂ : U₂ → α) :
    (joint f₁ f₂).card + (meet f₁ f₂).card = (im f₁).card + (im f₂).card :=
  Finset.card_union_add_card_inter _ _

/-- The glued count. -/
def glueCount (R₁ : U₁ → U₁ → Prop) (R₂ : U₂ → U₂ → Prop) (Y : SimpleGraph (Fin n)) : ℝ :=
  ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
    if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ then (coll f₁ f₂ : ℝ) else 0

lemma coll_comp {α β : Type} (g : α → β) (hg : Function.Injective g) (f₁ : U₁ → α) (f₂ : U₂ → α) :
    coll (g ∘ f₁) (g ∘ f₂) = coll f₁ f₂ := by
  simp only [coll, collSet, Function.comp_apply, hg.eq_iff]

lemma joint_comp {α β : Type} (g : α → β) (hg : Function.Injective g) (f₁ : U₁ → α) (f₂ : U₂ → α) :
    (joint (g ∘ f₁) (g ∘ f₂)).card = (joint f₁ f₂).card := by
  have : joint (g ∘ f₁) (g ∘ f₂) = (joint f₁ f₂).image g := by
    simp only [joint, im, Finset.image_union, Finset.image_image]
  rw [this, Finset.card_image_of_injective _ hg]

lemma mem_joint_comp {α : Type} (g : Equiv.Perm α) (f₁ : U₁ → α) (f₂ : U₂ → α) (z : α)
    (hz : g z = z) : z ∈ joint (g ∘ f₁) (g ∘ f₂) ↔ z ∈ joint f₁ f₂ := by
  simp only [mem_joint, mem_im, Function.comp_apply]
  constructor
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact Or.inl ⟨u, g.injective (hu.trans hz.symm)⟩
    · exact Or.inr ⟨u, g.injective (hu.trans hz.symm)⟩
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact Or.inl ⟨u, by rw [hu, hz]⟩
    · exact Or.inr ⟨u, by rw [hu, hz]⟩

/-- A card isomorphism at `z` as a permutation of the vertices fixing `z`. -/
lemma perm_of_card (G K : SimpleGraph (Fin n)) (z : Fin n)
    (e : Recon.card G z ≃g Recon.card K z) :
    ∃ σ : Equiv.Perm (Fin n), σ z = z ∧
      ∀ v w, v ≠ z → w ≠ z → (K.Adj (σ v) (σ w) ↔ G.Adj v w) := by
  let p : Fin n → Prop := fun a => a ∈ ({z}ᶜ : Set (Fin n))
  let σ : Equiv.Perm (Fin n) :=
    Equiv.Perm.subtypeCongr (p := p) e.toEquiv (Equiv.refl {a // ¬ p a})
  have hz : ¬ p z := by simp [p]
  have hne : ∀ v, v ≠ z → p v := fun v hv => by simpa [p] using hv
  refine ⟨σ, ?_, ?_⟩
  · have := Equiv.Perm.subtypeCongr.right_apply (p := p) e.toEquiv (Equiv.refl {a // ¬ p a}) hz
    simpa [σ] using this
  · intro v w hv hw
    have e1 : σ v = (e ⟨v, hne v hv⟩ : Fin n) :=
      Equiv.Perm.subtypeCongr.left_apply (p := p) e.toEquiv (Equiv.refl {a // ¬ p a}) (hne v hv)
    have e2 : σ w = (e ⟨w, hne w hw⟩ : Fin n) :=
      Equiv.Perm.subtypeCongr.left_apply (p := p) e.toEquiv (Equiv.refl {a // ¬ p a}) (hne w hw)
    rw [e1, e2]
    exact e.map_rel_iff (a := ⟨v, hne v hv⟩) (b := ⟨w, hne w hw⟩)

lemma isHomR_comp {U : Type} [Fintype U] (R : U → U → Prop) (G K : SimpleGraph (Fin n)) (z : Fin n)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ v w, v ≠ z → w ≠ z → (K.Adj (σ v) (σ w) ↔ G.Adj v w))
    (f : U → Fin n) (hf : ∀ u, f u ≠ z) : IsHomR R K (σ ∘ f) ↔ IsHomR R G f := by
  constructor
  · intro h a b hab; exact (hσ _ _ (hf a) (hf b)).mp (h a b hab)
  · intro h a b hab; exact (hσ _ _ (hf a) (hf b)).mpr (h a b hab)

/-- Transport of a sum over pairs of homs that avoid `z`. -/
lemma avoid_sum_eq (R₁ : U₁ → U₁ → Prop) (R₂ : U₂ → U₂ → Prop) (G K : SimpleGraph (Fin n))
    (z : Fin n) (e : Recon.card G z ≃g Recon.card K z)
    (h : (U₁ → Fin n) → (U₂ → Fin n) → ℝ)
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) f₁ f₂, h (σ ∘ f₁) (σ ∘ f₂) = h f₁ f₂) :
    (∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
      if IsHomR R₁ G f₁ ∧ IsHomR R₂ G f₂ ∧ z ∉ joint f₁ f₂ then h f₁ f₂ else 0) =
    ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
      if IsHomR R₁ K f₁ ∧ IsHomR R₂ K f₂ ∧ z ∉ joint f₁ f₂ then h f₁ f₂ else 0 := by
  obtain ⟨σ, hz, hσ⟩ := perm_of_card G K z e
  let E₁ : (U₁ → Fin n) ≃ (U₁ → Fin n) := Equiv.arrowCongr (Equiv.refl U₁) σ
  let E₂ : (U₂ → Fin n) ≃ (U₂ → Fin n) := Equiv.arrowCongr (Equiv.refl U₂) σ
  rw [← Equiv.sum_comp E₁ (fun f₁ => ∑ f₂ : U₂ → Fin n,
      if IsHomR R₁ K f₁ ∧ IsHomR R₂ K f₂ ∧ z ∉ joint f₁ f₂ then h f₁ f₂ else 0)]
  apply Finset.sum_congr rfl; intro f₁ _
  rw [← Equiv.sum_comp E₂ (fun f₂ =>
      if IsHomR R₁ K (E₁ f₁) ∧ IsHomR R₂ K f₂ ∧ z ∉ joint (E₁ f₁) f₂ then h (E₁ f₁) f₂ else 0)]
  apply Finset.sum_congr rfl; intro f₂ _
  have e1 : E₁ f₁ = σ ∘ f₁ := by funext u; simp [E₁, Equiv.arrowCongr]
  have e2 : E₂ f₂ = σ ∘ f₂ := by funext u; simp [E₂, Equiv.arrowCongr]
  rw [e1, e2, hinv]
  have hj := mem_joint_comp σ f₁ f₂ z hz
  by_cases hzj : z ∈ joint f₁ f₂
  · have : z ∈ joint (σ ∘ f₁) (σ ∘ f₂) := hj.mpr hzj
    simp [hzj, this]
  · have hzj' : z ∉ joint (σ ∘ f₁) (σ ∘ f₂) := fun hc => hzj (hj.mp hc)
    have a1 : ∀ u, f₁ u ≠ z := fun u hu =>
      hzj ((mem_joint f₁ f₂ z).mpr (Or.inl ((mem_im f₁ z).mpr ⟨u, hu⟩)))
    have a2 : ∀ u, f₂ u ≠ z := fun u hu =>
      hzj ((mem_joint f₁ f₂ z).mpr (Or.inr ((mem_im f₂ z).mpr ⟨u, hu⟩)))
    simp only [isHomR_comp R₁ G K z σ hσ f₁ a1, isHomR_comp R₂ G K z σ hσ f₂ a2, hzj, hzj',
      not_false_eq_true, and_true]

lemma count_avoid (S : Finset (Fin n)) :
    (∑ z : Fin n, if z ∉ S then (1 : ℝ) else 0) = (n : ℝ) - S.card := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_sub]
  simpa using Finset.card_le_univ S

/-- Double counting over the avoided vertex. -/
lemma weighted_sum_eq (R₁ : U₁ → U₁ → Prop) (R₂ : U₂ → U₂ → Prop) (G K : SimpleGraph (Fin n))
    (hc : ∀ z, Nonempty (Recon.card G z ≃g Recon.card K z))
    (h : (U₁ → Fin n) → (U₂ → Fin n) → ℝ)
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) f₁ f₂, h (σ ∘ f₁) (σ ∘ f₂) = h f₁ f₂) :
    (∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
      if IsHomR R₁ G f₁ ∧ IsHomR R₂ G f₂ then h f₁ f₂ * ((n : ℝ) - (joint f₁ f₂).card) else 0) =
    ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
      if IsHomR R₁ K f₁ ∧ IsHomR R₂ K f₂ then h f₁ f₂ * ((n : ℝ) - (joint f₁ f₂).card) else 0 := by
  have key : ∀ Y : SimpleGraph (Fin n),
      (∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
        if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ then h f₁ f₂ * ((n : ℝ) - (joint f₁ f₂).card) else 0) =
      ∑ z : Fin n, ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
        if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ ∧ z ∉ joint f₁ f₂ then h f₁ f₂ else 0 := by
    intro Y
    symm
    calc _ = ∑ f₁ : U₁ → Fin n, ∑ z : Fin n, ∑ f₂ : U₂ → Fin n,
              if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ ∧ z ∉ joint f₁ f₂ then h f₁ f₂ else 0 :=
            Finset.sum_comm
      _ = ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n, ∑ z : Fin n,
              if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ ∧ z ∉ joint f₁ f₂ then h f₁ f₂ else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro f₁ _
        apply Finset.sum_congr rfl; intro f₂ _
        by_cases hh : IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂
        · rw [if_pos hh, ← count_avoid (joint f₁ f₂), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z _
          by_cases hz : z ∈ joint f₁ f₂ <;> simp [hh.1, hh.2, hz]
        · rw [if_neg hh]
          apply Finset.sum_eq_zero; intro z _
          rw [if_neg]
          rintro ⟨a, b, -⟩
          exact hh ⟨a, b⟩
  rw [key G, key K]
  apply Finset.sum_congr rfl; intro z _
  exact avoid_sum_eq R₁ R₂ G K z (hc z).some h hinv

/-! ### One pattern -/

lemma avoid_sum_eq₁ (R : U₁ → U₁ → Prop) (G K : SimpleGraph (Fin n))
    (z : Fin n) (e : Recon.card G z ≃g Recon.card K z)
    (h : (U₁ → Fin n) → ℝ) (hinv : ∀ (σ : Equiv.Perm (Fin n)) f, h (σ ∘ f) = h f) :
    (∑ f : U₁ → Fin n, if IsHomR R G f ∧ z ∉ im f then h f else 0) =
    ∑ f : U₁ → Fin n, if IsHomR R K f ∧ z ∉ im f then h f else 0 := by
  obtain ⟨σ, hz, hσ⟩ := perm_of_card G K z e
  let E : (U₁ → Fin n) ≃ (U₁ → Fin n) := Equiv.arrowCongr (Equiv.refl U₁) σ
  rw [← Equiv.sum_comp E (fun f => if IsHomR R K f ∧ z ∉ im f then h f else 0)]
  apply Finset.sum_congr rfl; intro f _
  have e1 : E f = σ ∘ f := by funext u; simp [E, Equiv.arrowCongr]
  rw [e1, hinv]
  have hj : z ∈ im (σ ∘ f) ↔ z ∈ im f := by
    simp only [mem_im, Function.comp_apply]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u, σ.injective (hu.trans hz.symm)⟩
    · rintro ⟨u, hu⟩; exact ⟨u, by rw [hu, hz]⟩
  by_cases hzj : z ∈ im f
  · have := hj.mpr hzj; simp only [hzj, this, not_true_eq_false, and_false, if_false]
  · have hzj' : z ∉ im (σ ∘ f) := fun hc => hzj (hj.mp hc)
    have a1 : ∀ u, f u ≠ z := fun u hu => hzj ((mem_im f z).mpr ⟨u, hu⟩)
    simp only [isHomR_comp R G K z σ hσ f a1, hzj, hzj', not_false_eq_true, and_true]

/-- Injective homs. -/
def injCount (R : U₁ → U₁ → Prop) (Y : SimpleGraph (Fin n)) : ℝ :=
  ∑ f : U₁ → Fin n, if IsHomR R Y f ∧ Function.Injective f then 1 else 0

/-- Injective homs through `y`. -/
def through (R : U₁ → U₁ → Prop) (Y : SimpleGraph (Fin n)) (y : Fin n) : ℝ :=
  ∑ f : U₁ → Fin n,
    if IsHomR R Y f ∧ Function.Injective f ∧ y ∈ im f then 1 else 0

lemma through_eq (R : U₁ → U₁ → Prop) (G K : SimpleGraph (Fin n))
    (hc : ∀ z, Nonempty (Recon.card G z ≃g Recon.card K z)) (hk : Fintype.card U₁ < n)
    (y : Fin n) : through R G y = through R K y := by
  let h : (U₁ → Fin n) → ℝ := fun f => if Function.Injective f then 1 else 0
  have hinv : ∀ (σ : Equiv.Perm (Fin n)) f, h (σ ∘ f) = h f := by
    intro σ f; simp only [h, Function.Injective.of_comp_iff σ.injective]
  have hav := fun z => avoid_sum_eq₁ R G K z (hc z).some h hinv
  have tot : ∀ Y : SimpleGraph (Fin n), ((n : ℝ) - Fintype.card U₁) * injCount R Y =
      ∑ z : Fin n, ∑ f : U₁ → Fin n,
        if IsHomR R Y f ∧ z ∉ im f then h f else 0 := by
    intro Y
    rw [Finset.sum_comm, injCount, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _
    by_cases hh : IsHomR R Y f
    · by_cases hi : Function.Injective f
      · have hcard : (im f).card = Fintype.card U₁ := im_card_of_inj f hi
        rw [← hcard, ← count_avoid (im f)]
        simp only [hh, hi, and_self, if_true, mul_one, true_and, h]
      · simp [hh, hi, h]
    · simp [hh]
  have htot : injCount R G = injCount R K := by
    have h1 : ((n : ℝ) - Fintype.card U₁) * injCount R G =
        ((n : ℝ) - Fintype.card U₁) * injCount R K := by
      rw [tot G, tot K]; exact Finset.sum_congr rfl fun z _ => hav z
    have hne : ((n : ℝ) - Fintype.card U₁) ≠ 0 := by
      have : (Fintype.card U₁ : ℝ) < n := by exact_mod_cast hk
      linarith
    exact mul_left_cancel₀ hne h1
  have dec : ∀ Y : SimpleGraph (Fin n), through R Y y = injCount R Y -
      ∑ f : U₁ → Fin n, if IsHomR R Y f ∧ y ∉ im f then h f else 0 := by
    intro Y
    rw [through, injCount, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro f _
    by_cases hh : IsHomR R Y f <;> by_cases hi : Function.Injective f <;>
      by_cases hy : y ∈ im f <;> simp only [hh, hi, hy, h] <;> simp
  rw [dec G, dec K, htot, hav y]

/-! ### Spanning pairs with a collision -/

lemma span_inj (f₁ : U₁ → Fin n) (f₂ : U₂ → Fin n) (hj : (joint f₁ f₂).card = n)
    (hc : coll f₁ f₂ ≠ 0) (h12 : Fintype.card U₁ + Fintype.card U₂ ≤ n + 1) :
    Function.Injective f₁ ∧ Function.Injective f₂ := by
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  have huv' : f₁ u = f₂ v := (mem_collSet f₁ f₂ (u, v)).mp huv
  have hint : 0 < (meet f₁ f₂).card :=
    Finset.card_pos.mpr ⟨f₁ u, (mem_meet f₁ f₂ _).mpr
      ⟨(mem_im f₁ _).mpr ⟨u, rfl⟩, (mem_im f₂ _).mpr ⟨v, huv'.symm⟩⟩⟩
  have hui := joint_add_meet f₁ f₂
  have l1 := im_card_le f₁
  have l2 := im_card_le f₂
  exact ⟨inj_of_im_card f₁ (by omega), inj_of_im_card f₂ (by omega)⟩

lemma coll_inj (f₁ : U₁ → Fin n) (f₂ : U₂ → Fin n) (h1 : Function.Injective f₁)
    (h2 : Function.Injective f₂) :
    (coll f₁ f₂ : ℝ) = ∑ y : Fin n, (if y ∈ im f₁ then (1 : ℝ) else 0) *
      (if y ∈ im f₂ then 1 else 0) := by
  have hcard : coll f₁ f₂ = (meet f₁ f₂).card := by
    apply Finset.card_bij (fun p _ => f₁ p.1)
    · intro p hp
      have hp' : f₁ p.1 = f₂ p.2 := (mem_collSet f₁ f₂ p).mp hp
      exact (mem_meet f₁ f₂ _).mpr ⟨(mem_im f₁ _).mpr ⟨p.1, rfl⟩, (mem_im f₂ _).mpr ⟨p.2, hp'.symm⟩⟩
    · intro p hp p' hp' he
      have a := (mem_collSet f₁ f₂ p).mp hp
      have a' := (mem_collSet f₁ f₂ p').mp hp'
      exact Prod.ext (h1 he) (h2 (a.symm.trans (he.trans a')))
    · intro y hy
      obtain ⟨hy1, hy2⟩ := (mem_meet f₁ f₂ y).mp hy
      obtain ⟨u, hu⟩ := (mem_im f₁ y).mp hy1
      obtain ⟨v, hv⟩ := (mem_im f₂ y).mp hy2
      exact ⟨(u, v), (mem_collSet f₁ f₂ (u, v)).mpr (hu.trans hv.symm), hu⟩
  rw [hcard]
  have : ∀ y : Fin n, (if y ∈ im f₁ then (1 : ℝ) else 0) * (if y ∈ im f₂ then 1 else 0) =
      if y ∈ meet f₁ f₂ then 1 else 0 := by
    intro y
    by_cases a : y ∈ im f₁ <;> by_cases b : y ∈ im f₂ <;>
      simp only [mem_meet, a, b] <;> simp
  simp only [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma inj_pairs (R₁ : U₁ → U₁ → Prop) (R₂ : U₂ → U₂ → Prop) (Y : SimpleGraph (Fin n)) :
    (∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
      if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ then
        (if Function.Injective f₁ ∧ Function.Injective f₂ then (coll f₁ f₂ : ℝ) else 0) else 0) =
    ∑ y : Fin n, through R₁ Y y * through R₂ Y y := by
  symm
  calc ∑ y : Fin n, through R₁ Y y * through R₂ Y y
      = ∑ y : Fin n, ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
          (if IsHomR R₁ Y f₁ ∧ Function.Injective f₁ ∧ y ∈ im f₁ then (1 : ℝ) else 0) *
          (if IsHomR R₂ Y f₂ ∧ Function.Injective f₂ ∧ y ∈ im f₂ then 1 else 0) := by
        simp only [through, Finset.sum_mul_sum]
    _ = ∑ f₁ : U₁ → Fin n, ∑ y : Fin n, ∑ f₂ : U₂ → Fin n,
          (if IsHomR R₁ Y f₁ ∧ Function.Injective f₁ ∧ y ∈ im f₁ then (1 : ℝ) else 0) *
          (if IsHomR R₂ Y f₂ ∧ Function.Injective f₂ ∧ y ∈ im f₂ then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n, ∑ y : Fin n,
          (if IsHomR R₁ Y f₁ ∧ Function.Injective f₁ ∧ y ∈ im f₁ then (1 : ℝ) else 0) *
          (if IsHomR R₂ Y f₂ ∧ Function.Injective f₂ ∧ y ∈ im f₂ then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro f₁ _
        apply Finset.sum_congr rfl; intro f₂ _
        by_cases H : (IsHomR R₁ Y f₁ ∧ Function.Injective f₁) ∧
            (IsHomR R₂ Y f₂ ∧ Function.Injective f₂)
        · obtain ⟨⟨a, b⟩, c, d⟩ := H
          simp only [a, b, c, d, true_and, and_self, if_true]
          exact (coll_inj f₁ f₂ b d).symm
        · have hz : ∀ y : Fin n,
              (if IsHomR R₁ Y f₁ ∧ Function.Injective f₁ ∧ y ∈ im f₁
                then (1 : ℝ) else 0) *
              (if IsHomR R₂ Y f₂ ∧ Function.Injective f₂ ∧ y ∈ im f₂
                then 1 else 0) = 0 := by
            intro y
            by_cases a : IsHomR R₁ Y f₁ ∧ Function.Injective f₁
            · have c : ¬ (IsHomR R₂ Y f₂ ∧ Function.Injective f₂) := fun c => H ⟨a, c⟩
              have c' : ¬ (IsHomR R₂ Y f₂ ∧ Function.Injective f₂ ∧ y ∈ im f₂) :=
                fun hc => c ⟨hc.1, hc.2.1⟩
              rw [if_neg c', mul_zero]
            · have a' : ¬ (IsHomR R₁ Y f₁ ∧ Function.Injective f₁ ∧ y ∈ im f₁) :=
                fun hc => a ⟨hc.1, hc.2.1⟩
              rw [if_neg a', zero_mul]
          rw [Finset.sum_eq_zero fun y _ => hz y]
          by_cases a : IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂
          · rw [if_pos a, if_neg (fun hc => H ⟨⟨a.1, hc.1⟩, a.2, hc.2⟩)]
          · rw [if_neg a]

/-- **Kocay's lemma for two patterns, order `n` included.**  For graphs with aligned cards and
patterns with `|U₁| + |U₂| ≤ n + 1`, `|U₁| < n`, `|U₂| < n`, the glued count agrees. -/
theorem glue_count_eq (R₁ : U₁ → U₁ → Prop) (R₂ : U₂ → U₂ → Prop) (G K : SimpleGraph (Fin n))
    (hc : ∀ z, Nonempty (Recon.card G z ≃g Recon.card K z))
    (h12 : Fintype.card U₁ + Fintype.card U₂ ≤ n + 1)
    (h1 : Fintype.card U₁ < n) (h2 : Fintype.card U₂ < n) :
    glueCount R₁ R₂ G = glueCount R₁ R₂ K := by
  let J : (U₁ → Fin n) → (U₂ → Fin n) → ℝ := fun f₁ f₂ =>
    if Function.Injective f₁ ∧ Function.Injective f₂ then (coll f₁ f₂ : ℝ) else 0
  let h : (U₁ → Fin n) → (U₂ → Fin n) → ℝ := fun f₁ f₂ =>
    if (joint f₁ f₂).card < n then
      ((coll f₁ f₂ : ℝ) - J f₁ f₂) / ((n : ℝ) - (joint f₁ f₂).card) else 0
  have hinv : ∀ (σ : Equiv.Perm (Fin n)) f₁ f₂, h (σ ∘ f₁) (σ ∘ f₂) = h f₁ f₂ := by
    intro σ f₁ f₂
    simp only [h, J, joint_comp σ σ.injective, coll_comp σ σ.injective,
      Function.Injective.of_comp_iff σ.injective]
  have P1 : ∀ (f₁ : U₁ → Fin n) (f₂ : U₂ → Fin n),
      (coll f₁ f₂ : ℝ) = h f₁ f₂ * ((n : ℝ) - (joint f₁ f₂).card) + J f₁ f₂ := by
    intro f₁ f₂
    have hle : (joint f₁ f₂).card ≤ n := by simpa using Finset.card_le_univ (joint f₁ f₂)
    by_cases hlt : (joint f₁ f₂).card < n
    · have hne : ((n : ℝ) - (joint f₁ f₂).card) ≠ 0 := by
        have : ((joint f₁ f₂).card : ℝ) < n := by exact_mod_cast hlt
        linarith
      simp only [h, if_pos hlt]
      rw [div_mul_cancel₀ _ hne]; ring
    · have heq : (joint f₁ f₂).card = n := by omega
      simp only [h, if_neg hlt, zero_mul, zero_add, J]
      by_cases hc0 : coll f₁ f₂ = 0
      · simp [hc0]
      · rw [if_pos (span_inj f₁ f₂ heq hc0 h12)]
  have split : ∀ Y : SimpleGraph (Fin n), glueCount R₁ R₂ Y =
      (∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
        if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ then
          h f₁ f₂ * ((n : ℝ) - (joint f₁ f₂).card) else 0) +
      ∑ y : Fin n, through R₁ Y y * through R₂ Y y := by
    intro Y
    rw [← inj_pairs R₁ R₂ Y, ← Finset.sum_add_distrib, glueCount]
    apply Finset.sum_congr rfl; intro f₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f₂ _
    by_cases hh : IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂
    · simp only [if_pos hh]; exact P1 f₁ f₂
    · simp only [if_neg hh, add_zero]
  rw [split G, split K, weighted_sum_eq R₁ R₂ G K hc h hinv]
  congr 1
  apply Finset.sum_congr rfl; intro y _
  rw [through_eq R₁ G K hc h1 y, through_eq R₂ G K hc h2 y]

end
end Recon.Scratch.R85Glue

#print axioms Recon.Scratch.R85Glue.glue_count_eq
