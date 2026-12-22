import Mathlib
import Recon.Basic

/-!
Round 36, line construction: local Lean draft of notebook Claim 1
(`notes/sketches/<leaf>/r36_chirality/construction/notebook.md`).

Content: a Kelly-achiral bicoloured graph `(K; A, C)` is achiral if the reconstruction
conjecture holds.  Route: pad `K` by `a` false twins on `A` and `c` false twins on `C`;
coloured card maps lift to the padding (`pad_hypomorphic`); for large unequal levels an
isomorphism of the padded graphs gives an exchanging automorphism (`achiral_of_pad_iso`);
induction on `a + c` (`pad_iso_of_reconstructionConjecture`).

Status: this file compiles locally without gaps.  It is NOT checked: it is a Scratch draft,
the statements are not frozen steps and have had no fidelity review, and the definitions
`KellyAchiral`, `Achiral`, `pad` below are this draft's own.
-/

namespace Recon.Scratch.R36

open SimpleGraph

universe u

variable {V : Type u}

/-- `(K; A, C)` and `(K; A', C')` have isomorphic ordered-coloured cards at `z` and `w`. -/
def ColouredCardIso (K : SimpleGraph V) (A C A' C' : Set V) (z w : V) : Prop :=
  ∃ e : card K z ≃g card K w,
    (∀ p : ({z}ᶜ : Set V), (p : V) ∈ A ↔ ((e p : ({w}ᶜ : Set V)) : V) ∈ A') ∧
    (∀ p : ({z}ᶜ : Set V), (p : V) ∈ C ↔ ((e p : ({w}ᶜ : Set V)) : V) ∈ C')

/-- `(K; A, C)` and `(K; C, A)` have the same ordered-coloured deck. -/
def KellyAchiral (K : SimpleGraph V) (A C : Set V) : Prop :=
  ∃ σ : V ≃ V, ∀ z : V, ColouredCardIso K A C C A z (σ z)

/-- Some automorphism of `K` maps `A` onto `C` and `C` onto `A`. -/
def Achiral (K : SimpleGraph V) (A C : Set V) : Prop :=
  ∃ e : K ≃g K, (∀ v, v ∈ A ↔ e v ∈ C) ∧ (∀ v, v ∈ C ↔ e v ∈ A)

/-- The relation generating the twin padding: old edges, `a` new vertices joined to `A`,
`c` new vertices joined to `C`. -/
def padRel (K : SimpleGraph V) (A C : Set V) (a c : ℕ) :
    V ⊕ (Fin a ⊕ Fin c) → V ⊕ (Fin a ⊕ Fin c) → Prop
  | .inl u, .inl v => K.Adj u v
  | .inl u, .inr (.inl _) => u ∈ A
  | .inl u, .inr (.inr _) => u ∈ C
  | _, _ => False

/-- `G(a, c)` of the notebook. -/
def pad (K : SimpleGraph V) (A C : Set V) (a c : ℕ) : SimpleGraph (V ⊕ (Fin a ⊕ Fin c)) :=
  SimpleGraph.fromRel (padRel K A C a c)

/-- An isomorphism induces isomorphisms of cards. -/
def cardIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (x : V) :
    card G x ≃g card H (φ x) where
  toEquiv := φ.toEquiv.subtypeEquiv (fun a => by simp)
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, Equiv.subtypeEquiv_apply,
      RelIso.coe_fn_toEquiv]
    exact φ.map_rel_iff

/-- Hypomorphism is invariant under isomorphism on both sides, for arbitrary vertex types. -/
theorem hypomorphic_of_iso {V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (φ : G ≃g G') (ψ : H ≃g H')
    (h : Hypomorphic G H) : Hypomorphic G' H' := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨(φ.symm.toEquiv.trans σ).trans ψ.toEquiv, fun x => ?_⟩
  obtain ⟨e⟩ := hσ (φ.symm x)
  exact ⟨((cardIso φ.symm x).trans e).trans (cardIso ψ (σ (φ.symm x)))⟩

/-- Reconstructibility up to order `N`, transported from `Fin n` to any finite vertex type. -/
theorem iso_of_reconstructible_upTo {N : ℕ}
    (hRC : ∀ n : ℕ, 3 ≤ n → n ≤ N → ∀ G : SimpleGraph (Fin n), Reconstructible G) {α : Type}
    [Fintype α] (G H : SimpleGraph α) (h3 : 3 ≤ Fintype.card α) (hN : Fintype.card α ≤ N)
    (h : Hypomorphic G H) : Nonempty (G ≃g H) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have h' : Hypomorphic (G.map e.toEmbedding) (H.map e.toEmbedding) :=
    hypomorphic_of_iso (SimpleGraph.Iso.map e G) (SimpleGraph.Iso.map e H) h
  obtain ⟨f⟩ := hRC _ h3 hN (G.map e.toEmbedding) (H.map e.toEmbedding) h'
  exact ⟨((SimpleGraph.Iso.map e G).trans f).trans (SimpleGraph.Iso.map e H).symm⟩

/-- Level `(0, 0)`: both paddings are `K`. -/
theorem pad_zero_iso (K : SimpleGraph V) (A C : Set V) :
    Nonempty (pad K A C 0 0 ≃g pad K C A 0 0) := by
  refine ⟨⟨Equiv.refl _, ?_⟩⟩
  intro x y
  rcases x with u | i | i
  · rcases y with v | j | j
    · simp [pad, padRel, SimpleGraph.fromRel_adj]
    · exact j.elim0
    · exact j.elim0
  · exact i.elim0
  · exact i.elim0

/-- The padding is functorial in colour-respecting isomorphisms of the core. -/
def padCongr {V₁ V₂ : Type*} {K₁ : SimpleGraph V₁} {K₂ : SimpleGraph V₂} (e : K₁ ≃g K₂)
    {A₁ C₁ : Set V₁} {A₂ C₂ : Set V₂} (hA : ∀ v, v ∈ A₁ ↔ e v ∈ A₂)
    (hC : ∀ v, v ∈ C₁ ↔ e v ∈ C₂) (a c : ℕ) : pad K₁ A₁ C₁ a c ≃g pad K₂ A₂ C₂ a c where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl _)
  map_rel_iff' := by
    intro x y
    rcases x with u | i | i <;> rcases y with v | j | j <;>
      simp [pad, padRel, SimpleGraph.fromRel_adj, hA, hC, e.map_rel_iff]

/-- Deleting an old vertex commutes with padding. -/
def cardPadOld (K : SimpleGraph V) (A C : Set V) (a c : ℕ) (z : V) :
    card (pad K A C a c) (Sum.inl z) ≃g
      pad (card K z) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' C) a c where
  toEquiv :=
    { toFun := fun p => match p with
        | ⟨.inl u, h⟩ => .inl ⟨u, fun hu => h (by simpa using hu)⟩
        | ⟨.inr t, _⟩ => .inr t
      invFun := fun q => match q with
        | .inl u => ⟨.inl u.1, fun hu => u.2 (by simpa using hu)⟩
        | .inr t => ⟨.inr t, by simp⟩
      left_inv := by rintro ⟨u | t, h⟩ <;> rfl
      right_inv := by rintro (u | t) <;> rfl }
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases x with u | i | i <;> rcases y with v | j | j <;>
      simp [pad, padRel, SimpleGraph.fromRel_adj]

/-- Deleting a twin of the first kind lowers the first level by one. -/
noncomputable def cardPadFst (K : SimpleGraph V) (A C : Set V) (a c : ℕ) (i : Fin (a + 1)) :
    pad K A C a c ≃g card (pad K A C (a + 1) c) (Sum.inr (Sum.inl i)) where
  toEquiv := Equiv.ofBijective
    (fun q => match q with
      | .inl u => ⟨.inl u, by simp⟩
      | .inr (.inl j) => ⟨.inr (.inl (i.succAbove j)), by simp [Fin.succAbove_ne]⟩
      | .inr (.inr l) => ⟨.inr (.inr l), by simp⟩)
    (by
      constructor
      · rintro (u | j | l) (v | j' | l') h <;> simp_all [Subtype.ext_iff]
      · rintro ⟨u | j | l, h⟩
        · exact ⟨.inl u, rfl⟩
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (by simpa using h)
          exact ⟨.inr (.inl j'), rfl⟩
        · exact ⟨.inr (.inr l), rfl⟩)
  map_rel_iff' := by
    intro x y
    rcases x with u | i' | i' <;> rcases y with v | j | j <;>
      simp [pad, padRel, SimpleGraph.fromRel_adj, Equiv.ofBijective]

/-- Deleting a twin of the second kind lowers the second level by one. -/
noncomputable def cardPadSnd (K : SimpleGraph V) (A C : Set V) (a c : ℕ) (i : Fin (c + 1)) :
    pad K A C a c ≃g card (pad K A C a (c + 1)) (Sum.inr (Sum.inr i)) where
  toEquiv := Equiv.ofBijective
    (fun q => match q with
      | .inl u => ⟨.inl u, by simp⟩
      | .inr (.inl l) => ⟨.inr (.inl l), by simp⟩
      | .inr (.inr j) => ⟨.inr (.inr (i.succAbove j)), by simp [Fin.succAbove_ne]⟩)
    (by
      constructor
      · rintro (u | l | j) (v | l' | j') h <;> simp_all [Subtype.ext_iff]
      · rintro ⟨u | l | j, h⟩
        · exact ⟨.inl u, rfl⟩
        · exact ⟨.inr (.inl l), rfl⟩
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (by simpa using h)
          exact ⟨.inr (.inr j'), rfl⟩)
  map_rel_iff' := by
    intro x y
    rcases x with u | i' | i' <;> rcases y with v | j | j <;>
      simp [pad, padRel, SimpleGraph.fromRel_adj, Equiv.ofBijective]

/-- Claim 1(a), the part at old vertices and the bookkeeping at new ones, in one statement:
if `(K; A, C)` is Kelly-achiral and the lower levels (those that exist) are isomorphic to
their reversals, the level `(a, c)` is hypomorphic to its reversal. -/
theorem pad_hypomorphic (K : SimpleGraph V) (A C : Set V) (a c : ℕ)
    (h : KellyAchiral K A C)
    (h₁ : ∀ a', a = a' + 1 → Nonempty (pad K A C a' c ≃g pad K C A a' c))
    (h₂ : ∀ c', c = c' + 1 → Nonempty (pad K A C a c' ≃g pad K C A a c')) :
    Hypomorphic (pad K A C a c) (pad K C A a c) := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨Equiv.sumCongr π (Equiv.refl _), ?_⟩
  rintro (z | i | l)
  · obtain ⟨e, hA, hC⟩ := hπ z
    exact ⟨((cardPadOld K A C a c z).trans
      (padCongr (A₂ := Subtype.val ⁻¹' C) (C₂ := Subtype.val ⁻¹' A) e hA hC a c)).trans
      (cardPadOld K C A a c (π z)).symm⟩
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have := i.2; omega⟩
    obtain ⟨f⟩ := h₁ a' rfl
    exact ⟨((cardPadFst K A C a' c i).symm.trans f).trans (cardPadFst K C A a' c i)⟩
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := l.2; omega⟩
    obtain ⟨f⟩ := h₂ c' rfl
    exact ⟨((cardPadSnd K A C a c' l).symm.trans f).trans (cardPadSnd K C A a c' l)⟩

theorem nbr_fst (K : SimpleGraph V) (A C : Set V) (a c : ℕ) (i : Fin a) :
    (pad K A C a c).neighborSet (.inr (.inl i)) = Sum.inl '' A := by
  ext t
  rcases t with v | j | j <;> simp [pad, padRel, SimpleGraph.fromRel_adj]

theorem nbr_snd (K : SimpleGraph V) (A C : Set V) (a c : ℕ) (l : Fin c) :
    (pad K A C a c).neighborSet (.inr (.inr l)) = Sum.inl '' C := by
  ext t
  rcases t with v | j | j <;> simp [pad, padRel, SimpleGraph.fromRel_adj]

theorem pad_adj_inl (K : SimpleGraph V) (A C : Set V) (a c : ℕ) (u v : V) :
    (pad K A C a c).Adj (.inl u) (.inl v) ↔ K.Adj u v := by
  simp only [pad, padRel, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨by simpa using h.ne, Or.inl h⟩

theorem nbr_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (t : V) :
    H.neighborSet (φ t) = φ '' G.neighborSet t := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro h
    exact ⟨φ.symm y, φ.map_rel_iff.mp (by simpa using h), by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact φ.map_rel_iff.mpr hx

theorem pigeon₁ {α β γ : Type*} [Fintype α] [Fintype γ] {m : ℕ} (f : Fin m → α ⊕ (β ⊕ γ))
    (hf : Function.Injective f) (h : Fintype.card α + Fintype.card γ < m) :
    ∃ i b, f i = .inr (.inl b) := by
  classical
  by_contra hne
  push Not at hne
  have h' : ∀ i, ∃ s : α ⊕ γ, f i = Sum.map id Sum.inr s := by
    intro i
    rcases hfi : f i with v | b | l
    · exact ⟨.inl v, rfl⟩
    · exact absurd hfi (hne i b)
    · exact ⟨.inr l, rfl⟩
  choose g hg using h'
  have hginj : Function.Injective g := fun i j hij => hf (by rw [hg i, hg j, hij])
  have := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin, Fintype.card_sum] at this
  omega

theorem pigeon₂ {α β : Type*} [Fintype α] {m : ℕ} (f : Fin m → α ⊕ β)
    (hf : Function.Injective f) (h : Fintype.card α < m) : ∃ i b, f i = .inr b := by
  classical
  by_contra hne
  push Not at hne
  have h' : ∀ i, ∃ s : α, f i = .inl s := by
    intro i
    rcases hfi : f i with v | b
    · exact ⟨v, rfl⟩
    · exact absurd hfi (hne i b)
  choose g hg using h'
  have hginj : Function.Injective g := fun i j hij => hf (by rw [hg i, hg j, hij])
  have := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin] at this
  omega

/-- Core of Claim 1(b): if an isomorphism of the padded graphs maps some twin of the first
kind to a twin of the first kind and some twin of the second kind to a new vertex, and
`A ≠ C`, then some automorphism of `K` exchanges `A` and `C`. -/
theorem achiral_of_pad_iso_core [Fintype V] (K : SimpleGraph V) (A C : Set V) (a c : ℕ)
    (φ : pad K A C a c ≃g pad K C A a c) (hEq : A ≠ C)
    (H1 : ∃ i j, φ (.inr (.inl i)) = .inr (.inl j))
    (H2 : ∃ l s, φ (.inr (.inr l)) = .inr s) :
    Achiral K A C := by
  classical
  have hφinj : Function.Injective φ := φ.injective
  have ha0 : 0 < a := by
    obtain ⟨i, -, -⟩ := H1
    exact i.pos
  have hc0 : 0 < c := by
    obtain ⟨l, -, -⟩ := H2
    exact l.pos
  have hAC : φ '' (Sum.inl '' A) = Sum.inl '' C := by
    obtain ⟨i, j, hij⟩ := H1
    have := nbr_iso φ (.inr (.inl i))
    rw [hij, nbr_fst, nbr_fst] at this
    exact this.symm
  have hCA : φ '' (Sum.inl '' C) = Sum.inl '' A := by
    obtain ⟨l, s, hls⟩ := H2
    have := nbr_iso φ (.inr (.inr l))
    rw [hls, nbr_snd] at this
    rcases s with j | l'
    · rw [nbr_fst] at this
      exfalso
      apply hEq
      have h2 : φ '' (Sum.inl '' A) = φ '' (Sum.inl '' C) := by
        rw [hAC]
        exact this
      exact Set.image_injective.mpr Sum.inl_injective (Set.image_injective.mpr hφinj h2)
    · rw [nbr_snd] at this
      exact this.symm
  have key₁ : ∀ s : Fin a ⊕ Fin c, (pad K C A a c).neighborSet (φ (.inr s)) =
      (pad K C A a c).neighborSet (.inr s) := by
    rintro (i | l)
    · rw [nbr_iso φ, nbr_fst, nbr_fst, hAC]
    · rw [nbr_iso φ, nbr_snd, nbr_snd, hCA]
  have fib : ∀ N : Set (V ⊕ (Fin a ⊕ Fin c)),
      Fintype.card {v : V // (pad K C A a c).neighborSet (φ (.inl v)) = N} =
      Fintype.card {w : V // (pad K C A a c).neighborSet (.inl w) = N} := by
    intro N
    have e1 : Fintype.card {t : V ⊕ (Fin a ⊕ Fin c) //
          (pad K C A a c).neighborSet (φ t) = N} =
        Fintype.card {t : V ⊕ (Fin a ⊕ Fin c) // (pad K C A a c).neighborSet t = N} :=
      Fintype.card_congr (φ.toEquiv.subtypeEquiv (fun t => Iff.rfl))
    have e2 := Fintype.card_congr (Equiv.subtypeSum
      (p := fun t : V ⊕ (Fin a ⊕ Fin c) => (pad K C A a c).neighborSet (φ t) = N))
    have e3 := Fintype.card_congr (Equiv.subtypeSum
      (p := fun t : V ⊕ (Fin a ⊕ Fin c) => (pad K C A a c).neighborSet t = N))
    have e4 : Fintype.card {s : Fin a ⊕ Fin c //
          (pad K C A a c).neighborSet (φ (.inr s)) = N} =
        Fintype.card {s : Fin a ⊕ Fin c // (pad K C A a c).neighborSet (.inr s) = N} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun s => by rw [key₁ s]))
    rw [Fintype.card_sum] at e2 e3
    omega
  let eN : ∀ N : Set (V ⊕ (Fin a ⊕ Fin c)),
      {v : V // (pad K C A a c).neighborSet (φ (.inl v)) = N} ≃
      {w : V // (pad K C A a c).neighborSet (.inl w) = N} :=
    fun N => Fintype.equivOfCardEq (fib N)
  let ψ : V ≃ V := Equiv.ofFiberEquiv eN
  have hψ : ∀ v, (pad K C A a c).neighborSet (.inl (ψ v)) =
      (pad K C A a c).neighborSet (φ (.inl v)) := fun v => Equiv.ofFiberEquiv_map eN v
  have twin : ∀ (v : V) (t : V ⊕ (Fin a ⊕ Fin c)),
      (pad K C A a c).Adj t (.inl (ψ v)) ↔ (pad K C A a c).Adj t (φ (.inl v)) := by
    intro v t
    rw [SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborSet, hψ v, SimpleGraph.mem_neighborSet,
      SimpleGraph.adj_comm]
  have memC : ∀ u : V, u ∈ C ↔ (pad K C A a c).Adj (.inr (.inl ⟨0, ha0⟩)) (.inl u) := by
    intro u
    rw [← SimpleGraph.mem_neighborSet, nbr_fst, Sum.inl_injective.mem_set_image]
  have memA : ∀ u : V, u ∈ A ↔ (pad K C A a c).Adj (.inr (.inr ⟨0, hc0⟩)) (.inl u) := by
    intro u
    rw [← SimpleGraph.mem_neighborSet, nbr_snd, Sum.inl_injective.mem_set_image]
  have imgA : ∀ v : V, (pad K C A a c).Adj (.inr (.inl ⟨0, ha0⟩)) (φ (.inl v)) ↔ v ∈ A := by
    intro v
    rw [← SimpleGraph.mem_neighborSet, nbr_fst, ← hAC, hφinj.mem_set_image,
      Sum.inl_injective.mem_set_image]
  have imgC : ∀ v : V, (pad K C A a c).Adj (.inr (.inr ⟨0, hc0⟩)) (φ (.inl v)) ↔ v ∈ C := by
    intro v
    rw [← SimpleGraph.mem_neighborSet, nbr_snd, ← hCA, hφinj.mem_set_image,
      Sum.inl_injective.mem_set_image]
  refine ⟨⟨ψ, ?_⟩, ?_, ?_⟩
  · intro v w
    show K.Adj (ψ v) (ψ w) ↔ K.Adj v w
    rw [← pad_adj_inl K C A a c (ψ v) (ψ w), twin w, SimpleGraph.adj_comm, twin v,
      φ.map_rel_iff, pad_adj_inl, SimpleGraph.adj_comm]
  · intro v
    show v ∈ A ↔ ψ v ∈ C
    rw [memC, twin, imgA]
  · intro v
    show v ∈ C ↔ ψ v ∈ A
    rw [memA, twin, imgC]

/-- Claim 1(b): with twin classes larger than `K` and of different sizes, an isomorphism of
the padded graphs gives an exchanging automorphism. -/
theorem achiral_of_pad_iso [Fintype V] (K : SimpleGraph V) (A C : Set V) (a c : ℕ)
    (hc : Fintype.card V < c) (ha : c + Fintype.card V < a)
    (h : Nonempty (pad K A C a c ≃g pad K C A a c)) :
    Achiral K A C := by
  classical
  obtain ⟨φ⟩ := h
  by_cases hEq : A = C
  · subst hEq
    exact ⟨SimpleGraph.Iso.refl, by simp, by simp⟩
  exact achiral_of_pad_iso_core K A C a c φ hEq
    (pigeon₁ (fun i : Fin a => φ (.inr (.inl i)))
      (fun i j hij => by simpa using φ.injective hij) (by rw [Fintype.card_fin]; omega))
    (pigeon₂ (fun l : Fin c => φ (.inr (.inr l)))
      (fun i j hij => by simpa using φ.injective hij) hc)

/-- Claim 2(ii), the isomorphism step at level `(3, 2)`: if the only pairs of distinct
vertices with equal neighbour sets in the padded graph are pairs of added twins of the same
kind (the padded seed graph `S` has no false twins), an isomorphism at level `(3, 2)` gives an
exchanging automorphism. -/
theorem achiral_of_pad_iso_twinfree [Fintype V] (K : SimpleGraph V) (A C : Set V)
    (TF : ∀ s t : V ⊕ (Fin 3 ⊕ Fin 2), s ≠ t →
      (pad K C A 3 2).neighborSet s = (pad K C A 3 2).neighborSet t →
      (∃ i j, s = .inr (.inl i) ∧ t = .inr (.inl j)) ∨
      (∃ l l', s = .inr (.inr l) ∧ t = .inr (.inr l')))
    (h : Nonempty (pad K A C 3 2 ≃g pad K C A 3 2)) :
    Achiral K A C := by
  classical
  obtain ⟨φ⟩ := h
  have hφinj : Function.Injective φ := φ.injective
  have hEq : A ≠ C := by
    intro hAC
    have hn : (pad K C A 3 2).neighborSet (.inr (.inl 0)) =
        (pad K C A 3 2).neighborSet (.inr (.inr 0)) := by
      rw [nbr_fst, nbr_snd, hAC]
    rcases TF _ _ (by simp) hn with ⟨i, j, h1, h2⟩ | ⟨l, l', h1, h2⟩
    · simp at h2
    · simp at h1
  have tw : ∀ i i' : Fin 3, (pad K C A 3 2).neighborSet (φ (.inr (.inl i))) =
      (pad K C A 3 2).neighborSet (φ (.inr (.inl i'))) := by
    intro i i'
    rw [nbr_iso φ, nbr_iso φ, nbr_fst, nbr_fst]
  have ne : ∀ i i' : Fin 3, i ≠ i' → φ (.inr (.inl i)) ≠ φ (.inr (.inl i')) :=
    fun i i' hne h => hne (by simpa using hφinj h)
  have H1 : ∃ i j, φ (.inr (.inl i)) = .inr (.inl j) := by
    rcases TF _ _ (ne 0 1 (by decide)) (tw 0 1) with ⟨i, j, h1, h2⟩ | ⟨l, l', h1, h2⟩
    · exact ⟨0, i, h1⟩
    · rcases TF _ _ (ne 0 2 (by decide)) (tw 0 2) with ⟨i, j, h3, h4⟩ | ⟨m, m', h3, h4⟩
      · exact ⟨0, i, h3⟩
      · exfalso
        have d1 : l ≠ l' := fun e => ne 0 1 (by decide) (by rw [h1, h2, e])
        have d2 : l ≠ m' := fun e => ne 0 2 (by decide) (by rw [h1, h4, e])
        have d3 : l' ≠ m' := fun e => ne 1 2 (by decide) (by rw [h2, h4, e])
        have b1 := l.2
        have b2 := l'.2
        have b3 := m'.2
        rw [Ne, Fin.ext_iff] at d1 d2 d3
        omega
  have tw2 : (pad K C A 3 2).neighborSet (φ (.inr (.inr 0))) =
      (pad K C A 3 2).neighborSet (φ (.inr (.inr 1))) := by
    rw [nbr_iso φ, nbr_iso φ, nbr_snd, nbr_snd]
  have H2 : ∃ l s, φ (.inr (.inr l)) = .inr s := by
    rcases TF _ _ (fun h => by simpa using hφinj h) tw2 with ⟨i, j, h1, h2⟩ | ⟨l, l', h1, h2⟩
    · exact ⟨0, .inl i, h1⟩
    · exact ⟨0, .inr l, h1⟩
  exact achiral_of_pad_iso_core K A C 3 2 φ hEq H1 H2

/-- Every level `(a, c)` with `card V + a + c ≤ N` is isomorphic to its reversal, if all graphs
of order at most `N` are reconstructible (induction on `a + c`, i.e. the minimal failing level
of the notebook). -/
theorem pad_iso_of_reconstructible_upTo {N : ℕ}
    (hRC : ∀ n : ℕ, 3 ≤ n → n ≤ N → ∀ G : SimpleGraph (Fin n), Reconstructible G)
    {V : Type} [Fintype V] (K : SimpleGraph V) (A C : Set V) (hV : 2 ≤ Fintype.card V)
    (h : KellyAchiral K A C) :
    ∀ s a c : ℕ, a + c = s → Fintype.card V + s ≤ N →
      Nonempty (pad K A C a c ≃g pad K C A a c) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a c hs hN
    have hyp : Hypomorphic (pad K A C a c) (pad K C A a c) :=
      pad_hypomorphic K A C a c h
        (fun a' ha' => ih (a' + c) (by omega) a' c rfl (by omega))
        (fun c' hc' => ih (a + c') (by omega) a c' rfl (by omega))
    by_cases h0 : s = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
      exact pad_zero_iso K A C
    · refine iso_of_reconstructible_upTo hRC _ _ ?_ ?_ hyp
      · simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      · simp only [Fintype.card_sum, Fintype.card_fin]
        omega

/-- Claim 1(c) with its size bound: if every graph on at most `4 k + 3` vertices is
reconstructible, then a Kelly-achiral `(K; A, C)` on `k ≥ 2` vertices is achiral (no
connectedness and no orbit hypothesis needed). -/
theorem achiral_of_reconstructible_upTo {V : Type} [Fintype V]
    (hRC : ∀ n : ℕ, 3 ≤ n → n ≤ 4 * Fintype.card V + 3 →
      ∀ G : SimpleGraph (Fin n), Reconstructible G)
    (K : SimpleGraph V) (A C : Set V) (hV : 2 ≤ Fintype.card V)
    (h : KellyAchiral K A C) : Achiral K A C :=
  achiral_of_pad_iso K A C (2 * Fintype.card V + 2) (Fintype.card V + 1) (by omega) (by omega)
    (pad_iso_of_reconstructible_upTo hRC K A C hV h _ _ _ rfl (by omega))

/-- Claim 2 with its size bound: if the padded seed graph has no false twins (hypothesis `TF`,
stated at level `(3, 2)`) and every graph on at most `k + 5` vertices is reconstructible, then
a Kelly-achiral `(K; A, C)` on `k ≥ 2` vertices is achiral. -/
theorem achiral_of_reconstructible_upTo_twinfree {V : Type} [Fintype V]
    (hRC : ∀ n : ℕ, 3 ≤ n → n ≤ Fintype.card V + 5 →
      ∀ G : SimpleGraph (Fin n), Reconstructible G)
    (K : SimpleGraph V) (A C : Set V) (hV : 2 ≤ Fintype.card V)
    (TF : ∀ s t : V ⊕ (Fin 3 ⊕ Fin 2), s ≠ t →
      (pad K C A 3 2).neighborSet s = (pad K C A 3 2).neighborSet t →
      (∃ i j, s = .inr (.inl i) ∧ t = .inr (.inl j)) ∨
      (∃ l l', s = .inr (.inr l) ∧ t = .inr (.inr l')))
    (h : KellyAchiral K A C) : Achiral K A C :=
  achiral_of_pad_iso_twinfree K A C TF
    (pad_iso_of_reconstructible_upTo hRC K A C hV h 5 3 2 rfl (by omega))

/-- Collapse every positive level onto level `(1, 1)`, i.e. onto `S = K + x(A) + y(C)`. -/
def collapse {a c : ℕ} : V ⊕ (Fin (a + 1) ⊕ Fin (c + 1)) → V ⊕ (Fin 1 ⊕ Fin 1)
  | .inl u => .inl u
  | .inr (.inl _) => .inr (.inl 0)
  | .inr (.inr _) => .inr (.inr 0)

theorem collapse_adj (K : SimpleGraph V) (A C : Set V) (a c : ℕ)
    (s t : V ⊕ (Fin (a + 1) ⊕ Fin (c + 1))) :
    (pad K A C 1 1).Adj (collapse s) (collapse t) ↔ (pad K A C (a + 1) (c + 1)).Adj s t := by
  rcases s with u | i | i <;> rcases t with v | j | j <;>
    simp [collapse, pad, padRel, SimpleGraph.fromRel_adj]

/-- If `S` has no false twins, the only false twins of a padded graph are added twins of the
same kind. -/
theorem twinfree_lift (K : SimpleGraph V) (A C : Set V) (a c : ℕ)
    (h : ∀ s t : V ⊕ (Fin 1 ⊕ Fin 1), s ≠ t →
      (pad K A C 1 1).neighborSet s ≠ (pad K A C 1 1).neighborSet t) :
    ∀ s t : V ⊕ (Fin (a + 1) ⊕ Fin (c + 1)), s ≠ t →
      (pad K A C (a + 1) (c + 1)).neighborSet s = (pad K A C (a + 1) (c + 1)).neighborSet t →
      (∃ i j, s = .inr (.inl i) ∧ t = .inr (.inl j)) ∨
      (∃ l l', s = .inr (.inr l) ∧ t = .inr (.inr l')) := by
  intro s t hst hn
  have hc : (collapse s : V ⊕ (Fin 1 ⊕ Fin 1)) = collapse t := by
    by_contra hne
    apply h _ _ hne
    ext r
    obtain ⟨r', rfl⟩ : ∃ r' : V ⊕ (Fin (a + 1) ⊕ Fin (c + 1)), collapse r' = r := by
      rcases r with u | i | i
      · exact ⟨.inl u, rfl⟩
      · exact ⟨.inr (.inl 0), by rw [Subsingleton.elim i 0]; rfl⟩
      · exact ⟨.inr (.inr 0), by rw [Subsingleton.elim i 0]; rfl⟩
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, collapse_adj, collapse_adj,
      ← SimpleGraph.mem_neighborSet, hn, SimpleGraph.mem_neighborSet]
  rcases s with u | i | i <;> rcases t with v | j | j <;> simp [collapse] at hc
  · exact absurd (by rw [hc]) hst
  · exact Or.inl ⟨i, j, rfl, rfl⟩
  · exact Or.inr ⟨i, j, rfl, rfl⟩

/-- Claim 2 in its final form: if `S = K + x(C) + y(A)` (level `(1, 1)`) has no two distinct
vertices with equal neighbour sets, and every graph on at most `k + 5` vertices is
reconstructible, then a Kelly-achiral `(K; A, C)` on `k ≥ 2` vertices is achiral.  No orbit
hypothesis and no connectedness are needed. -/
theorem achiral_of_reconstructible_upTo_of_twinfree_seed {V : Type} [Fintype V]
    (hRC : ∀ n : ℕ, 3 ≤ n → n ≤ Fintype.card V + 5 →
      ∀ G : SimpleGraph (Fin n), Reconstructible G)
    (K : SimpleGraph V) (A C : Set V) (hV : 2 ≤ Fintype.card V)
    (hS : ∀ s t : V ⊕ (Fin 1 ⊕ Fin 1), s ≠ t →
      (pad K C A 1 1).neighborSet s ≠ (pad K C A 1 1).neighborSet t)
    (h : KellyAchiral K A C) : Achiral K A C :=
  achiral_of_reconstructible_upTo_twinfree hRC K A C hV (twinfree_lift K C A 2 1 hS) h

/-- Transfer principle, induction part: if at every level `(a, c)` with `a + c ≤ S` a
hypomorphism between the padded graph and its reversal forces an isomorphism (for example
because the padded graphs lie in a reconstructible class), then every such level is isomorphic
to its reversal. -/
theorem pad_iso_of_levels (K : SimpleGraph V) (A C : Set V) (h : KellyAchiral K A C) (S : ℕ)
    (hrec : ∀ a c : ℕ, a + c ≤ S → Hypomorphic (pad K A C a c) (pad K C A a c) →
      Nonempty (pad K A C a c ≃g pad K C A a c)) :
    ∀ s a c : ℕ, a + c = s → s ≤ S → Nonempty (pad K A C a c ≃g pad K C A a c) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a c hs hS
    exact hrec a c (by omega) (pad_hypomorphic K A C a c h
      (fun a' ha' => ih (a' + c) (by omega) a' c rfl (by omega))
      (fun c' hc' => ih (a + c') (by omega) a c' rfl (by omega)))

/-- Transfer principle (notebook Claim 3, consequence 2): a Kelly-achiral `(K; A, C)` is achiral
as soon as the padded graphs of levels `a + c ≤ 3 k + 3` are determined by their decks against
their reversals.  No hypothesis on `K`, `A`, `C`, and no reconstruction conjecture. -/
theorem achiral_of_levels [Fintype V] (K : SimpleGraph V) (A C : Set V)
    (h : KellyAchiral K A C)
    (hrec : ∀ a c : ℕ, a + c ≤ 3 * Fintype.card V + 3 →
      Hypomorphic (pad K A C a c) (pad K C A a c) →
      Nonempty (pad K A C a c ≃g pad K C A a c)) : Achiral K A C :=
  achiral_of_pad_iso K A C (2 * Fintype.card V + 2) (Fintype.card V + 1) (by omega) (by omega)
    (pad_iso_of_levels K A C h _ hrec _ _ _ rfl (by omega))

/-- Transfer principle for a twin-free seed graph: levels `a + c ≤ 5` suffice. -/
theorem achiral_of_levels_of_twinfree_seed [Fintype V] (K : SimpleGraph V) (A C : Set V)
    (hS : ∀ s t : V ⊕ (Fin 1 ⊕ Fin 1), s ≠ t →
      (pad K C A 1 1).neighborSet s ≠ (pad K C A 1 1).neighborSet t)
    (h : KellyAchiral K A C)
    (hrec : ∀ a c : ℕ, a + c ≤ 5 → Hypomorphic (pad K A C a c) (pad K C A a c) →
      Nonempty (pad K A C a c ≃g pad K C A a c)) : Achiral K A C :=
  achiral_of_pad_iso_twinfree K A C (twinfree_lift K C A 2 1 hS)
    (pad_iso_of_levels K A C h 5 hrec 5 3 2 rfl (le_refl 5))

/-- Claim 1(c): the reconstruction conjecture implies the chirality statement (no
connectedness and no orbit hypothesis needed).  `2 ≤ card V` excludes the one-point seed,
whose padding is the `n = 2` anchor. -/
theorem achiral_of_reconstructionConjecture (hRC : ReconstructionConjecture)
    {V : Type} [Fintype V] (K : SimpleGraph V) (A C : Set V) (hV : 2 ≤ Fintype.card V)
    (h : KellyAchiral K A C) : Achiral K A C :=
  achiral_of_reconstructible_upTo (fun n h3 _ => hRC n h3) K A C hV h

/-- The chirality statement of the round-36 brief (connected `K`, `A` in the `Aut K`-orbit of
`C`), from the reconstruction conjecture.  Connectedness is not used; the orbit hypothesis is
used only for `card V ≤ 1`. -/
theorem chirality_statement_of_reconstructionConjecture (hRC : ReconstructionConjecture)
    {V : Type} [Fintype V] (K : SimpleGraph V) (A C : Set V) (_hconn : K.Connected)
    (horb : ∃ g : K ≃g K, g '' C = A) (h : KellyAchiral K A C) : Achiral K A C := by
  by_cases hV : 2 ≤ Fintype.card V
  · exact achiral_of_reconstructionConjecture hRC K A C hV h
  · obtain ⟨g, hg⟩ := horb
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hgid : ∀ v, g v = v := fun v => Subsingleton.elim _ _
    have hAC : A = C := by
      rw [← hg]
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [hgid]
      · intro hv
        exact ⟨v, hv, hgid v⟩
    subst hAC
    exact ⟨SimpleGraph.Iso.refl, by simp, by simp⟩

/-- Anchor: the one-point seed.  `(point; {u}, ∅)` is Kelly-achiral and not achiral, so the
hypothesis `2 ≤ card V` of `achiral_of_reconstructionConjecture` cannot be dropped, and the two
definitions are not degenerate. -/
theorem anchor_one_point_seed :
    KellyAchiral (⊥ : SimpleGraph Unit) Set.univ ∅ ∧ ¬ Achiral (⊥ : SimpleGraph Unit) Set.univ ∅ := by
  constructor
  · refine ⟨Equiv.refl _, fun z => ⟨SimpleGraph.Iso.refl, ?_, ?_⟩⟩ <;>
      exact fun p => absurd (Subsingleton.elim _ _) p.2
  · rintro ⟨e, h, -⟩
    exact (h ()).mp (Set.mem_univ _)

/-- Anchor: on two adjacent vertices, the colouring `({0}, {1})` is achiral (the swap). -/
theorem anchor_edge_achiral : Achiral (⊤ : SimpleGraph (Fin 2)) {0} {1} := by
  refine ⟨⟨Equiv.swap 0 1, ?_⟩, ?_, ?_⟩
  · intro u v
    simp
  · intro v
    fin_cases v <;> simp
  · intro v
    fin_cases v <;> simp

/-- Anchor: on the path `0 - 1 - 2`, the colouring `({0}, {1})` (an end against the centre) is
not achiral: `Achiral` is not always true. -/
theorem anchor_path_not_achiral :
    ¬ Achiral (SimpleGraph.fromRel (fun u v : Fin 3 => u.val + 1 = v.val)) {0} {1} := by
  rintro ⟨e, hA, hC⟩
  have h0 : e 0 = 1 := by simpa using (hA 0)
  have h1 : e 1 = 0 := by simpa using (hC 1)
  have h2 : e 2 = 2 := by
    have hinj := e.injective
    have : e 2 ≠ 0 := fun h => by have := hinj (h.trans h1.symm); simp at this
    have : e 2 ≠ 1 := fun h => by have := hinj (h.trans h0.symm); simp at this
    omega
  have hadj : (SimpleGraph.fromRel (fun u v : Fin 3 => u.val + 1 = v.val)).Adj (e 1) (e 2) :=
    e.map_rel_iff.mpr (by simp [SimpleGraph.fromRel_adj])
  rw [h1, h2] at hadj
  simp [SimpleGraph.fromRel_adj] at hadj

/-- Anchor: the same colouring of the path is not Kelly-achiral either: `KellyAchiral` is not
always true (the card at the end `0` has no partner). -/
theorem anchor_path_not_kellyAchiral :
    ¬ KellyAchiral (SimpleGraph.fromRel (fun u v : Fin 3 => u.val + 1 = v.val)) {0} {1} := by
  rintro ⟨σ, hσ⟩
  obtain ⟨e, hA, hC⟩ := hσ 0
  have h1 : ((e ⟨1, by simp⟩ : ({σ 0}ᶜ : Set (Fin 3))) : Fin 3) = 0 := by
    simpa using (hC ⟨1, by simp⟩)
  have h2 : ((e ⟨2, by simp⟩ : ({σ 0}ᶜ : Set (Fin 3))) : Fin 3) ≠ 1 := by
    simpa using (hA ⟨2, by simp⟩)
  have hadj := (e.map_rel_iff (a := ⟨1, by simp⟩) (b := ⟨2, by simp⟩)).mpr
    (by simp [SimpleGraph.fromRel_adj])
  simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.fromRel_adj,
    h1] at hadj
  apply h2
  apply Fin.ext
  have := hadj.2
  simp only [Fin.val_zero, Fin.val_one] at this ⊢
  omega

/-- A candidate step statement in the library's `Fin n` convention with every definition of
this draft inlined (only `Recon.Basic` names occur): for a graph `K` on `n ≥ 2` vertices and
vertex sets `A`, `C`, if all graphs of order between 3 and `4 n + 3` are reconstructible and
the ordered-coloured decks of `(K; A, C)` and `(K; C, A)` agree, then some automorphism of `K`
exchanges `A` and `C`.  Candidate only: not proposed, not reviewed. -/
theorem cs_of_rc_candidate :
    ∀ (n : ℕ) (K : SimpleGraph (Fin n)) (A C : Set (Fin n)), 2 ≤ n →
      (∀ m : ℕ, 3 ≤ m → m ≤ 4 * n + 3 → ∀ G : SimpleGraph (Fin m), Recon.Reconstructible G) →
      (∃ σ : Fin n ≃ Fin n, ∀ z : Fin n, ∃ e : Recon.card K z ≃g Recon.card K (σ z),
        (∀ p : ({z}ᶜ : Set (Fin n)), (p : Fin n) ∈ A ↔ ((e p : ({σ z}ᶜ : Set (Fin n))) : Fin n) ∈ C) ∧
        (∀ p : ({z}ᶜ : Set (Fin n)), (p : Fin n) ∈ C ↔ ((e p : ({σ z}ᶜ : Set (Fin n))) : Fin n) ∈ A)) →
      ∃ e : K ≃g K, (∀ v, v ∈ A ↔ e v ∈ C) ∧ (∀ v, v ∈ C ↔ e v ∈ A) := by
  intro n K A C hn hRC h
  exact achiral_of_reconstructible_upTo (by simpa using hRC) K A C (by simpa using hn) h

/-- The seed graph `S` has no false twins as soon as `A ≠ C`, no uncoloured vertex of `K` has
neighbourhood `A` or `C`, and no two vertices of `K` with the same colours have the same
neighbourhood. -/
theorem twinfree_seed_of (K : SimpleGraph V) (A C : Set V) (hAC : A ≠ C)
    (h2 : ∀ v, v ∉ A → v ∉ C → K.neighborSet v ≠ A ∧ K.neighborSet v ≠ C)
    (h3 : ∀ u v, u ≠ v → (u ∈ A ↔ v ∈ A) → (u ∈ C ↔ v ∈ C) →
      K.neighborSet u ≠ K.neighborSet v) :
    ∀ s t : V ⊕ (Fin 1 ⊕ Fin 1), s ≠ t →
      (pad K C A 1 1).neighborSet s ≠ (pad K C A 1 1).neighborSet t := by
  have mX : ∀ (u : V) (i : Fin 1), (.inr (.inl i) : V ⊕ (Fin 1 ⊕ Fin 1)) ∈
      (pad K C A 1 1).neighborSet (.inl u) ↔ u ∈ C := by
    intro u i
    simp [pad, padRel, SimpleGraph.fromRel_adj, SimpleGraph.mem_neighborSet]
  have mY : ∀ (u : V) (i : Fin 1), (.inr (.inr i) : V ⊕ (Fin 1 ⊕ Fin 1)) ∈
      (pad K C A 1 1).neighborSet (.inl u) ↔ u ∈ A := by
    intro u i
    simp [pad, padRel, SimpleGraph.fromRel_adj, SimpleGraph.mem_neighborSet]
  have mV : ∀ u w : V, (.inl w : V ⊕ (Fin 1 ⊕ Fin 1)) ∈
      (pad K C A 1 1).neighborSet (.inl u) ↔ w ∈ K.neighborSet u := by
    intro u w
    rw [SimpleGraph.mem_neighborSet, pad_adj_inl, SimpleGraph.mem_neighborSet]
  have keyB : ∀ (u : V) (B : Set V),
      (pad K C A 1 1).neighborSet (.inl u) = Sum.inl '' B →
      u ∉ A ∧ u ∉ C ∧ K.neighborSet u = B := by
    intro u B hB
    refine ⟨fun hu => ?_, fun hu => ?_, ?_⟩
    · have := (mY u 0).mpr hu
      rw [hB] at this
      simp at this
    · have := (mX u 0).mpr hu
      rw [hB] at this
      simp at this
    · ext w
      rw [← mV u w, hB, Sum.inl_injective.mem_set_image]
  intro s t hst hn
  rcases s with u | i | i <;> rcases t with v | j | j
  · have huv : u ≠ v := fun e => hst (by rw [e])
    refine h3 u v huv ?_ ?_ ?_
    · rw [← mY u 0, ← mY v 0, hn]
    · rw [← mX u 0, ← mX v 0, hn]
    · ext w
      rw [← mV u w, ← mV v w, hn]
  · rw [nbr_fst] at hn
    obtain ⟨ha, hc, hk⟩ := keyB u C hn
    exact (h2 u ha hc).2 hk
  · rw [nbr_snd] at hn
    obtain ⟨ha, hc, hk⟩ := keyB u A hn
    exact (h2 u ha hc).1 hk
  · rw [nbr_fst] at hn
    obtain ⟨ha, hc, hk⟩ := keyB v C hn.symm
    exact (h2 v ha hc).2 hk
  · exact hst (by rw [Subsingleton.elim i j])
  · rw [nbr_fst, nbr_snd] at hn
    exact hAC (Set.image_injective.mpr Sum.inl_injective hn).symm
  · rw [nbr_snd] at hn
    obtain ⟨ha, hc, hk⟩ := keyB v A hn.symm
    exact (h2 v ha hc).1 hk
  · rw [nbr_fst, nbr_snd] at hn
    exact hAC (Set.image_injective.mpr Sum.inl_injective hn)
  · exact hst (by rw [Subsingleton.elim i j])

/-- Candidate step statement for the twin-free case, `Fin n` convention, every definition of
this draft inlined: for `K` on `n ≥ 2` vertices with `A ≠ C`, no uncoloured vertex with
neighbourhood `A` or `C`, and no two equally coloured vertices with equal neighbourhoods, if
all graphs of order between 3 and `n + 5` are reconstructible and the ordered-coloured decks
of `(K; A, C)` and `(K; C, A)` agree, then some automorphism of `K` exchanges `A` and `C`.
Candidate only: not proposed, not reviewed. -/
theorem cs_twinfree_candidate :
    ∀ (n : ℕ) (K : SimpleGraph (Fin n)) (A C : Set (Fin n)), 2 ≤ n →
      (∀ m : ℕ, 3 ≤ m → m ≤ n + 5 → ∀ G : SimpleGraph (Fin m), Recon.Reconstructible G) →
      A ≠ C →
      (∀ v, v ∉ A → v ∉ C → K.neighborSet v ≠ A ∧ K.neighborSet v ≠ C) →
      (∀ u v, u ≠ v → (u ∈ A ↔ v ∈ A) → (u ∈ C ↔ v ∈ C) →
        K.neighborSet u ≠ K.neighborSet v) →
      (∃ σ : Fin n ≃ Fin n, ∀ z : Fin n, ∃ e : Recon.card K z ≃g Recon.card K (σ z),
        (∀ p : ({z}ᶜ : Set (Fin n)), (p : Fin n) ∈ A ↔ ((e p : ({σ z}ᶜ : Set (Fin n))) : Fin n) ∈ C) ∧
        (∀ p : ({z}ᶜ : Set (Fin n)), (p : Fin n) ∈ C ↔ ((e p : ({σ z}ᶜ : Set (Fin n))) : Fin n) ∈ A)) →
      ∃ e : K ≃g K, (∀ v, v ∈ A ↔ e v ∈ C) ∧ (∀ v, v ∈ C ↔ e v ∈ A) := by
  intro n K A C hn hRC hAC h2 h3 h
  exact achiral_of_reconstructible_upTo_of_twinfree_seed (by simpa using hRC) K A C
    (by simpa using hn) (twinfree_seed_of K A C hAC h2 h3) h

end Recon.Scratch.R36
