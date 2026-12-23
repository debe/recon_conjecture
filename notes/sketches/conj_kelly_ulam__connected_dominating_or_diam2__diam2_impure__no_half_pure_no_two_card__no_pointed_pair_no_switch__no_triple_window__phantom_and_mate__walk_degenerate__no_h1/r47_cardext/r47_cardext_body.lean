/-! # Round 47: leaf members in which every card automorphism extends

Part A is graph theory for an arbitrary vertex type (no finiteness unless stated): one-point
extension of isomorphisms between induced subgraphs.  Part B specialises to `NoCfg0` and to
`CardAutPres` ("every automorphism of every card `G - a` preserves `N(a)`").  Part C feeds
this into the leaf clauses.  The requested contradiction `LeafPred n G → NoCfg0 G → False` is
NOT obtained; it is recorded as the Prop `LeafNoCfg0Empty` (statement only). -/

/-! ## Part A.  One-point extension (any vertex type) -/

lemma castIso_symm_val {V : Type*} (G : SimpleGraph V) {S T : Set V} (h : S = T) (t : T) :
    ((castIso G h).symm t).1 = t.1 := by
  subst h
  rfl

/-- restriction of an automorphism to induced subgraphs (verbatim from r45 `isoSet`) -/
def isoSet {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (S T : Set V)
    (h : ∀ t, t ∈ S ↔ φ t ∈ T) : G.induce S ≃g G.induce T where
  toFun t := ⟨φ t.1, (h t.1).1 t.2⟩
  invFun s := ⟨φ.symm s.1, (h _).2 (by rw [φ.apply_symm_apply]; exact s.2)⟩
  left_inv t := Subtype.ext (φ.symm_apply_apply t.1)
  right_inv s := Subtype.ext (φ.apply_symm_apply s.1)
  map_rel_iff' := φ.map_rel_iff

/-- an automorphism with `φ x = u` restricts to the cards `G - x ≃g G - u` (verbatim r45) -/
def isoCard {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (x u : V) (h : φ x = u) :
    G.induce ({x}ᶜ : Set V) ≃g G.induce ({u}ᶜ : Set V) :=
  isoSet φ _ _ (fun t => by rw [mem_sc, mem_sc, ← h, φ.injective.ne_iff])

open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__pure_degree_class in
/-- re-export of the checked edge count of a card (as in r45) -/
lemma card_add_deg' {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + (G.neighborSet v).ncard = G.edgeSet.ncard :=
  card_add_deg G v

/-- the induced subgraph on a set containing every vertex is the graph -/
def univIso {V : Type*} (G : SimpleGraph V) (A : Set V) (h : ∀ x, x ∈ A) : G.induce A ≃g G where
  toFun t := t.1
  invFun x := ⟨x, h x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **One-point extension.**  An isomorphism `G[S] ≃ G[T]` that carries the trace of `N(u)` on
`S` onto the trace of `N(u')` on `T` extends to `G[S + u] ≃ G[T + u']` by `u ↦ u'`. -/
lemma extPoint {V : Type*} (G : SimpleGraph V) {S T : Set V} {u u' : V} (hu : u ∉ S)
    (hu' : u' ∉ T) (α : G.induce S ≃g G.induce T)
    (hα : ∀ t : S, G.Adj u t.1 ↔ G.Adj u' (α t).1) :
    ∃ β : G.induce (insert u S) ≃g G.induce (insert u' T),
      (β ⟨u, Set.mem_insert u S⟩).1 = u' ∧
      ∀ t : S, (β ⟨t.1, Set.mem_insert_of_mem u t.2⟩).1 = (α t).1 := by
  classical
  have hS : ∀ x : ↥(insert u S), x.1 ≠ u → x.1 ∈ S := fun x hx => x.2.resolve_left hx
  have hT : ∀ y : ↥(insert u' T), y.1 ≠ u' → y.1 ∈ T := fun y hy => y.2.resolve_left hy
  let f : ↥(insert u S) → ↥(insert u' T) := fun x =>
    if hx : x.1 = u then ⟨u', Set.mem_insert u' T⟩
    else ⟨(α ⟨x.1, hS x hx⟩).1, Set.mem_insert_of_mem u' (α ⟨x.1, hS x hx⟩).2⟩
  let g : ↥(insert u' T) → ↥(insert u S) := fun y =>
    if hy : y.1 = u' then ⟨u, Set.mem_insert u S⟩
    else ⟨(α.symm ⟨y.1, hT y hy⟩).1, Set.mem_insert_of_mem u (α.symm ⟨y.1, hT y hy⟩).2⟩
  have fu : ∀ x : ↥(insert u S), x.1 = u → (f x).1 = u' := by
    intro x hx
    simp only [f, dite_eq_left hx]
  have fo : ∀ (x : ↥(insert u S)) (hx : x.1 ≠ u),
      (f x).1 = (α ⟨x.1, hS x hx⟩).1 := by
    intro x hx
    simp only [f, dite_eq_right hx]
  have gu : ∀ y : ↥(insert u' T), y.1 = u' → (g y).1 = u := by
    intro y hy
    simp only [g, dite_eq_left hy]
  have go : ∀ (y : ↥(insert u' T)) (hy : y.1 ≠ u'),
      (g y).1 = (α.symm ⟨y.1, hT y hy⟩).1 := by
    intro y hy
    simp only [g, dite_eq_right hy]
  have fne : ∀ x : ↥(insert u S), x.1 ≠ u → (f x).1 ≠ u' := by
    intro x hx h
    have h2 := (α ⟨x.1, hS x hx⟩).2
    rw [← fo x hx, h] at h2
    exact hu' h2
  have gne : ∀ y : ↥(insert u' T), y.1 ≠ u' → (g y).1 ≠ u := by
    intro y hy h
    have h2 := (α.symm ⟨y.1, hT y hy⟩).2
    rw [← go y hy, h] at h2
    exact hu h2
  have hgf : ∀ x, g (f x) = x := by
    intro x
    apply Subtype.ext
    by_cases hx : x.1 = u
    · rw [gu _ (fu x hx), hx]
    · rw [go _ (fne x hx)]
      have h3 : (⟨(f x).1, hT (f x) (fne x hx)⟩ : T) = α ⟨x.1, hS x hx⟩ :=
        Subtype.ext (fo x hx)
      rw [h3, RelIso.symm_apply_apply]
  have hfg : ∀ y, f (g y) = y := by
    intro y
    apply Subtype.ext
    by_cases hy : y.1 = u'
    · rw [fu _ (gu y hy), hy]
    · rw [fo _ (gne y hy)]
      have h3 : (⟨(g y).1, hS (g y) (gne y hy)⟩ : S) = α.symm ⟨y.1, hT y hy⟩ :=
        Subtype.ext (go y hy)
      rw [h3, RelIso.apply_symm_apply]
  have irr : ∀ a : V, ¬ G.Adj a a := fun a hh => G.loopless.irrefl _ hh
  refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_⟩, fu ⟨u, Set.mem_insert u S⟩ rfl, fun t => ?_⟩
  · intro x y
    show G.Adj (f x).1 (f y).1 ↔ G.Adj x.1 y.1
    by_cases hx : x.1 = u
    · by_cases hy : y.1 = u
      · rw [fu x hx, fu y hy, hx, hy]
        exact ⟨fun h => (irr _ h).elim, fun h => (irr _ h).elim⟩
      · rw [fu x hx, fo y hy, hx]
        exact (hα ⟨y.1, hS y hy⟩).symm
    · by_cases hy : y.1 = u
      · rw [fo x hx, fu y hy, hy, G.adj_comm, G.adj_comm x.1]
        exact (hα ⟨x.1, hS x hx⟩).symm
      · rw [fo x hx, fo y hy]
        exact α.map_rel_iff (a := ⟨x.1, hS x hx⟩) (b := ⟨y.1, hS y hy⟩)
  · exact fo ⟨t.1, Set.mem_insert_of_mem u t.2⟩ (fun h => hu (h ▸ t.2))

/-- **Card isomorphisms that carry `N(u)` onto `N(u')` are induced by automorphisms.** -/
theorem ext1 {V : Type*} (G : SimpleGraph V) {u u' : V}
    (α : G.induce ({u}ᶜ : Set V) ≃g G.induce ({u'}ᶜ : Set V))
    (hα : ∀ t : ({u}ᶜ : Set V), G.Adj u t.1 ↔ G.Adj u' (α t).1) :
    ∃ φ : G ≃g G, φ u = u' ∧ ∀ t : ({u}ᶜ : Set V), φ t.1 = (α t).1 := by
  classical
  obtain ⟨β, hβu, hβ⟩ := extPoint G (S := ({u}ᶜ : Set V)) (T := ({u'}ᶜ : Set V))
    (u := u) (u' := u') (fun h => h rfl) (fun h => h rfl) α hα
  have hA : ∀ x, x ∈ insert u ({u}ᶜ : Set V) := fun x => by
    by_cases hx : x = u
    · exact Or.inl hx
    · exact Or.inr hx
  have hA' : ∀ x, x ∈ insert u' ({u'}ᶜ : Set V) := fun x => by
    by_cases hx : x = u'
    · exact Or.inl hx
    · exact Or.inr hx
  exact ⟨(univIso G _ hA).symm.trans (β.trans (univIso G _ hA')), hβu, fun t => hβ t⟩

lemma nbr_sub_ncard {V : Type*} (G : SimpleGraph V) (u : V) :
    {t : ({u}ᶜ : Set V) | G.Adj u t.1}.ncard = (G.neighborSet u).ncard := by
  have h : Subtype.val '' {t : ({u}ᶜ : Set V) | G.Adj u t.1} = G.neighborSet u := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      exact ⟨⟨x, mem_sc.2 (G.ne_of_adj hx).symm⟩, hx, rfl⟩
  rw [← h]
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm

/-- finite case: a card isomorphism mapping `N(u)` INTO `N(u')` maps it ONTO `N(u')`
(the degrees agree by the checked edge count of a card) -/
lemma pres_iff_of_cardIso {V : Type*} [Fintype V] (G : SimpleGraph V) {u u' : V}
    (α : G.induce ({u}ᶜ : Set V) ≃g G.induce ({u'}ᶜ : Set V))
    (h : ∀ t : ({u}ᶜ : Set V), G.Adj u t.1 → G.Adj u' (α t).1) (t : ({u}ᶜ : Set V)) :
    G.Adj u t.1 ↔ G.Adj u' (α t).1 := by
  classical
  have hdeg : (G.neighborSet u).ncard = (G.neighborSet u').ncard := by
    have h1 := card_add_deg' G u
    have h2 := card_add_deg' G u'
    have h3 := ncard_iso' α
    omega
  have hsub : α '' {t : ({u}ᶜ : Set V) | G.Adj u t.1} ⊆
      {s : ({u'}ᶜ : Set V) | G.Adj u' s.1} := by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  have hcard : {s : ({u'}ᶜ : Set V) | G.Adj u' s.1}.ncard ≤
      (α '' {t : ({u}ᶜ : Set V) | G.Adj u t.1}).ncard := by
    rw [Set.ncard_image_of_injective _ α.injective, nbr_sub_ncard, nbr_sub_ncard, hdeg]
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
  refine ⟨h t, fun ht => ?_⟩
  have h4 : α t ∈ α '' {t : ({u}ᶜ : Set V) | G.Adj u t.1} := by
    rw [heq]
    exact ht
  obtain ⟨a, ha, hat⟩ := h4
  rw [← α.injective hat]
  exact ha

/-- **Extend or move** (finite graphs): a card isomorphism `α : G - u ≃ G - u'` either is the
restriction of an automorphism of `G` mapping `u` to `u'`, or sends some neighbour of `u` to a
non-neighbour of `u'`. -/
theorem cardIso_ext_or_moves {V : Type*} [Fintype V] (G : SimpleGraph V) {u u' : V}
    (α : G.induce ({u}ᶜ : Set V) ≃g G.induce ({u'}ᶜ : Set V)) :
    (∃ φ : G ≃g G, φ u = u' ∧ ∀ t : ({u}ᶜ : Set V), φ t.1 = (α t).1) ∨
    (∃ x : ({u}ᶜ : Set V), G.Adj u x.1 ∧ ¬ G.Adj u' (α x).1) := by
  by_cases hm : ∃ x : ({u}ᶜ : Set V), G.Adj u x.1 ∧ ¬ G.Adj u' (α x).1
  · exact Or.inr hm
  · left
    push Not at hm
    exact ext1 G α (pres_iff_of_cardIso G α hm)

/-! ## Part B.  `NoCfg0` and extension of card automorphisms -/

/-- no `Cfg0` anywhere in `G` -/
def NoCfg0 (G : SimpleGraph (Fin n)) : Prop := ∀ a b c : Fin n, ¬ Cfg0 G a b c

/-- every automorphism of every card `G - a` maps `N(a)` into `N(a)` -/
def CardAutPres {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (a : V) (ψ : G.induce ({a}ᶜ : Set V) ≃g G.induce ({a}ᶜ : Set V)) (t : ({a}ᶜ : Set V)),
    G.Adj a t.1 → G.Adj a (ψ t).1

/-- every `Cfg0` is explained by an automorphism of the card at its apex (`b, c` are similar,
not just removal-similar, in `G - a`) -/
def NoPseudoCross (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (a b c : Fin n) (hc : Cfg0 G a b c),
    ∃ ψ : G.induce ({a}ᶜ : Set (Fin n)) ≃g G.induce ({a}ᶜ : Set (Fin n)),
      (ψ ⟨b, hc.1.symm⟩).1 = c

theorem cardAutPres_of_noCfg0 (G : SimpleGraph (Fin n)) (h : NoCfg0 G) : CardAutPres G := by
  intro a ψ t ht
  by_contra hn
  exact h a t.1 (ψ t).1 (cfg0_of_card_aut G a t.1 (mem_sc.1 t.2) ψ ht hn)

/-- **Exact relation** between `NoCfg0` and "card automorphisms preserve `N(a)`": the latter is
strictly the similar half; the remaining half is `NoPseudoCross`. -/
theorem noCfg0_iff (G : SimpleGraph (Fin n)) : NoCfg0 G ↔ CardAutPres G ∧ NoPseudoCross G := by
  constructor
  · intro h
    exact ⟨cardAutPres_of_noCfg0 G h, fun a b c hc => (h a b c hc).elim⟩
  · rintro ⟨hP, hX⟩ a b c hc
    obtain ⟨ψ, hψ⟩ := hX a b c hc
    have h1 := hP a ψ ⟨b, hc.1.symm⟩ hc.2.2.2.1
    rw [hψ] at h1
    exact hc.2.2.2.2.1 h1

lemma CardAutPres.iff {V : Type*} {G : SimpleGraph V} (h : CardAutPres G) (a : V)
    (ψ : G.induce ({a}ᶜ : Set V) ≃g G.induce ({a}ᶜ : Set V)) (t : ({a}ᶜ : Set V)) :
    G.Adj a t.1 ↔ G.Adj a (ψ t).1 := by
  refine ⟨h a ψ t, fun ht => ?_⟩
  have h1 := h a ψ.symm (ψ t) ht
  rw [RelIso.symm_apply_apply] at h1
  exact h1

/-- **`Aut (G - a) = (Aut G)_a`**: under `CardAutPres` every automorphism of a card is the
restriction of an automorphism of `G` fixing the deleted vertex. -/
theorem cardAut_extends {V : Type*} {G : SimpleGraph V} (h : CardAutPres G) (a : V)
    (ψ : G.induce ({a}ᶜ : Set V) ≃g G.induce ({a}ᶜ : Set V)) :
    ∃ φ : G ≃g G, φ a = a ∧ ∀ t : ({a}ᶜ : Set V), φ t.1 = (ψ t).1 :=
  ext1 G ψ (fun t => h.iff a ψ t)

/-- under `CardAutPres`, a card isomorphism that moves the neighbourhood links two vertices in
different `Aut G`-orbits (a pseudo-similar pair); conversely (no hypothesis, finite) a card
isomorphism between vertices in different orbits moves the neighbourhood. -/
theorem cardIsoMoves_iff_pseudo (G : SimpleGraph (Fin n)) (hP : CardAutPres G) (u u' : Fin n) :
    CardIsoMoves G u u' ↔
      (Nonempty (G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({u'}ᶜ : Set (Fin n))) ∧
        ∀ φ : G ≃g G, φ u ≠ u') := by
  constructor
  · rintro ⟨α, x, hx, hnx⟩
    refine ⟨⟨α⟩, fun φ hφ => hnx ?_⟩
    have h1 := hP u (α.trans (isoCard φ u u' hφ).symm) x hx
    have h2 : ((α.trans (isoCard φ u u' hφ).symm) x).1 = φ.symm (α x).1 := rfl
    rw [h2] at h1
    have h3 := (Iso.map_adj_iff φ).2 h1
    rw [hφ, φ.apply_symm_apply] at h3
    exact h3
  · rintro ⟨⟨α⟩, hφ⟩
    rcases cardIso_ext_or_moves G α with ⟨φ, h1, -⟩ | hm
    · exact (hφ φ h1).elim
    · exact ⟨α, hm⟩

theorem pseudo_cardIsoMoves (G : SimpleGraph (Fin n)) {u u' : Fin n}
    (α : G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({u'}ᶜ : Set (Fin n)))
    (hφ : ∀ φ : G ≃g G, φ u ≠ u') : CardIsoMoves G u u' := by
  rcases cardIso_ext_or_moves G α with ⟨φ, h1, -⟩ | hm
  · exact (hφ φ h1).elim
  · exact ⟨α, hm⟩

/-- **Stabiliser transfer.**  `S + w = V - z`.  Under `CardAutPres`, an automorphism of `G[S]`
preserving `N(w)` extends to the card `G - z` (fixing `w`), hence preserves `N(z)`. -/
theorem stab_transfer {V : Type*} {G : SimpleGraph V} (hP : CardAutPres G) {S : Set V} {w z : V}
    (hw : w ∉ S) (hS : insert w S = ({z}ᶜ : Set V)) (h : G.induce S ≃g G.induce S)
    (hv : ∀ x : S, G.Adj w (h x).1 ↔ G.Adj w x.1) (x : S) :
    G.Adj z (h x).1 ↔ G.Adj z x.1 := by
  obtain ⟨β, -, hβ⟩ := extPoint G hw hw h (fun t => (hv t).symm)
  have h1 := hP.iff z ((castIso G hS).symm.trans (β.trans (castIso G hS)))
    (castIso G hS ⟨x.1, Set.mem_insert_of_mem w x.2⟩)
  have h2 : (((castIso G hS).symm.trans (β.trans (castIso G hS)))
      (castIso G hS ⟨x.1, Set.mem_insert_of_mem w x.2⟩)).1 = (h x).1 := by
    show (castIso G hS (β ((castIso G hS).symm (castIso G hS ⟨x.1, _⟩)))).1 = (h x).1
    rw [RelIso.symm_apply_apply, castIso_val]
    exact hβ x
  rw [h2, castIso_val] at h1
  exact h1.symm

lemma insert_pc_right {V : Type*} {u v : V} (huv : u ≠ v) :
    insert v ({u, v}ᶜ : Set V) = ({u}ᶜ : Set V) := by
  ext t
  simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro (rfl | h)
    · exact huv.symm
    · exact h.1
  · intro h
    by_cases htv : t = v
    · exact Or.inl htv
    · exact Or.inr ⟨h, htv⟩

lemma insert_pc_left {V : Type*} {u v : V} (huv : u ≠ v) :
    insert u ({u, v}ᶜ : Set V) = ({v}ᶜ : Set V) := by
  ext t
  simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro (rfl | h)
    · exact huv
    · exact h.2
  · intro h
    by_cases htu : t = u
    · exact Or.inl htu
    · exact Or.inr ⟨htu, h⟩

/-- 2-card form: under `CardAutPres`, an automorphism of `G - {u, v}` preserves `N(v)` iff it
preserves `N(u)`. -/
theorem stab_pair {V : Type*} {G : SimpleGraph V} (hP : CardAutPres G) {u v : V} (huv : u ≠ v)
    (h : G.induce ({u, v}ᶜ : Set V) ≃g G.induce ({u, v}ᶜ : Set V)) :
    (∀ x : ({u, v}ᶜ : Set V), G.Adj v (h x).1 ↔ G.Adj v x.1) ↔
    (∀ x : ({u, v}ᶜ : Set V), G.Adj u (h x).1 ↔ G.Adj u x.1) :=
  ⟨fun hv x => stab_transfer hP (fun hm => (mem_pc.1 hm).2 rfl) (insert_pc_right huv) h hv x,
   fun hu x => stab_transfer hP (fun hm => (mem_pc.1 hm).1 rfl) (insert_pc_left huv) h hu x⟩

/-- normal form of the two-card witness under `CardAutPres`: the 2-card is unique and every
automorphism of it maps `N(u)` into `N(u)` -/
def TwoCardExt (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ (∀ T : Finset (Fin n),
      Nonempty (G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce (T : Set (Fin n))) →
      (T : Set (Fin n)) = {u, v}ᶜ) ∧
    ∀ (g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)))
      (x : ({u, v}ᶜ : Set (Fin n))), G.Adj u x.1 → G.Adj u (g x).1

/-- **Two-card normal form.**  Under `CardAutPres` the double-coset condition of
`two_card_narrow` collapses: `TwoCardAt G u v ↔ TwoCardExt G u v`. -/
theorem twoCardAt_iff_ext (G : SimpleGraph (Fin n)) (hP : CardAutPres G) (u v : Fin n) :
    TwoCardAt G u v ↔ TwoCardExt G u v := by
  constructor
  · rintro ⟨huv, huniq, hg⟩
    refine ⟨huv, huniq, fun g y hy => ?_⟩
    obtain ⟨h, hv, hu⟩ := hg g
    have hh := (stab_pair hP huv h).1 hv
    have h1 := hu (h.symm y)
    rw [RelIso.apply_symm_apply] at h1
    have h2 := hh (h.symm y)
    rw [RelIso.apply_symm_apply] at h2
    exact h1.2 (h2.1 hy)
  · rintro ⟨huv, huniq, hg⟩
    refine ⟨huv, huniq, fun g => ⟨Iso.refl, fun x => Iff.rfl, fun x => ⟨fun hx => ?_, hg g x⟩⟩⟩
    have h1 := hg g.symm (g x) hx
    rw [RelIso.symm_apply_apply] at h1
    exact h1

/-- finite: an automorphism of `G[S]` mapping the trace of `N(w)` into itself maps it onto
itself -/
lemma into_iff {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    (g : G.induce S ≃g G.induce S) (w : V) (h : ∀ x : S, G.Adj w x.1 → G.Adj w (g x).1)
    (x : S) : G.Adj w (g x).1 ↔ G.Adj w x.1 := by
  have hsub : g '' {x : S | G.Adj w x.1} ⊆ {x : S | G.Adj w x.1} := by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  have hcard : {x : S | G.Adj w x.1}.ncard ≤ (g '' {x : S | G.Adj w x.1}).ncard := by
    rw [Set.ncard_image_of_injective _ g.injective]
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
  refine ⟨fun hx => ?_, h x⟩
  have h4 : g x ∈ g '' {x : S | G.Adj w x.1} := by
    rw [heq]
    exact hx
  obtain ⟨a, ha, hax⟩ := h4
  rw [← g.injective hax]
  exact ha

/-! ## Part C.  The leaf -/

/-- **Leaf, two-card clause under `NoCfg0`.**  For every pair `u ≠ v` of a leaf member without
`Cfg0`: either the 2-card `G - {u, v}` occurs on a second vertex set, or some automorphism of
`G - {u, v}` moves `N(u)` AND (the same automorphism) moves `N(v)`. -/
theorem leaf_noCfg0_twoCard (G : SimpleGraph (Fin n)) (h : LeafPred n G) (h0 : NoCfg0 G)
    (u v : Fin n) (huv : u ≠ v) :
    (∃ T : Finset (Fin n),
        Nonempty (G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce (T : Set (Fin n))) ∧
        (T : Set (Fin n)) ≠ {u, v}ᶜ) ∨
    (∃ g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)),
        (∃ x : ({u, v}ᶜ : Set (Fin n)), G.Adj u x.1 ∧ ¬ G.Adj u (g x).1) ∧
        (∃ x : ({u, v}ᶜ : Set (Fin n)), G.Adj v x.1 ∧ ¬ G.Adj v (g x).1)) := by
  have hP := cardAutPres_of_noCfg0 G h0
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  apply leaf_not_twoCard G h
  refine ⟨u, v, (twoCardAt_iff_ext G hP u v).2 ⟨huv, fun T hT => ?_, ?_⟩⟩
  · exact hc1 T hT
  · intro g x hx
    by_contra hnx
    have hv := into_iff g v (hc2 g ⟨x, hx, hnx⟩)
    exact hnx (((stab_pair hP huv g).1 hv x).2 hx)

/-- **2-card automorphisms extend.**  Under `CardAutPres`, an automorphism of `G - {u, v}`
preserving `N(v)` is the restriction of an automorphism of `G` fixing `u` and `v`. -/
theorem twoCardAut_extends {V : Type*} {G : SimpleGraph V} (hP : CardAutPres G) {u v : V}
    (huv : u ≠ v) (g : G.induce ({u, v}ᶜ : Set V) ≃g G.induce ({u, v}ᶜ : Set V))
    (hv : ∀ x : ({u, v}ᶜ : Set V), G.Adj v (g x).1 ↔ G.Adj v x.1) :
    ∃ φ : G ≃g G, φ u = u ∧ φ v = v ∧ ∀ x : ({u, v}ᶜ : Set V), φ x.1 = (g x).1 := by
  have hw : v ∉ ({u, v}ᶜ : Set V) := fun hm => (mem_pc.1 hm).2 rfl
  have hS := insert_pc_right (V := V) huv
  obtain ⟨β, hβv, hβ⟩ := extPoint G hw hw g (fun t => (hv t).symm)
  obtain ⟨φ, hφu, hφ⟩ := cardAut_extends hP u ((castIso G hS).symm.trans (β.trans (castIso G hS)))
  refine ⟨φ, hφu, ?_, fun x => ?_⟩
  · have h1 := hφ ⟨v, mem_sc.2 huv.symm⟩
    have e1 : (castIso G hS).symm ⟨v, mem_sc.2 huv.symm⟩ = ⟨v, Set.mem_insert v _⟩ :=
      Subtype.ext (castIso_symm_val G hS _)
    have h2 : (((castIso G hS).symm.trans (β.trans (castIso G hS)))
        ⟨v, mem_sc.2 huv.symm⟩).1 = v := by
      show (castIso G hS (β ((castIso G hS).symm ⟨v, mem_sc.2 huv.symm⟩))).1 = v
      rw [castIso_val, e1]
      exact hβv
    exact h1.trans h2
  · have h1 := hφ ⟨x.1, mem_sc.2 (mem_pc.1 x.2).1⟩
    have e1 : (castIso G hS).symm ⟨x.1, mem_sc.2 (mem_pc.1 x.2).1⟩ =
        ⟨x.1, Set.mem_insert_of_mem v x.2⟩ := Subtype.ext (castIso_symm_val G hS _)
    have h2 : (((castIso G hS).symm.trans (β.trans (castIso G hS)))
        ⟨x.1, mem_sc.2 (mem_pc.1 x.2).1⟩).1 = (g x).1 := by
      show (castIso G hS (β ((castIso G hS).symm ⟨x.1, mem_sc.2 (mem_pc.1 x.2).1⟩))).1 = (g x).1
      rw [castIso_val, e1]
      exact hβ x
    exact h1.trans h2

/-! ### Clauses that take a card isomorphism moving a neighbourhood

These two readings hold on the whole leaf (`NoCfg0` is not used): by `cardIso_ext_or_moves`,
"some card isomorphism moves the neighbourhood" is the same as "some card isomorphism is not
induced by an automorphism of `G`". -/

/-- leaf, near-regular clause: if `G` is near-regular with card-homogeneous degree classes then
EVERY card isomorphism is induced by an automorphism of `G` -/
theorem leaf_nearReg_ext (G : SimpleGraph (Fin n)) (h : LeafPred n G) (hr : NearRegHom G)
    {u u' : Fin n} (α : G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({u'}ᶜ : Set (Fin n))) :
    ∃ φ : G ≃g G, φ u = u' ∧ ∀ t : ({u}ᶜ : Set (Fin n)), φ t.1 = (α t).1 := by
  rcases cardIso_ext_or_moves G α with hφ | hm
  · exact hφ
  · exact (leaf_not_nearRegHom G h ⟨hr.1, hr.2, u, u', α, hm⟩).elim

/-- ... hence the degree classes of such a leaf member are `Aut G`-orbits -/
theorem leaf_nearReg_orbits (G : SimpleGraph (Fin n)) (h : LeafPred n G) (hr : NearRegHom G)
    (x y : Fin n) (hd : (G.neighborSet x).ncard = (G.neighborSet y).ncard) :
    ∃ φ : G ≃g G, φ x = y := by
  obtain ⟨α⟩ := hr.2 x y hd
  obtain ⟨φ, hφ, -⟩ := leaf_nearReg_ext G h hr α
  exact ⟨φ, hφ⟩

/-- leaf, walk-linear clause: if the degrees are 2-walk-linear with parameters `(A, B)` and
`A - deg u'` is not an integer eigenvalue, every card isomorphism INTO `G - u'` is induced by an
automorphism of `G` -/
theorem leaf_walkLin_ext (G : SimpleGraph (Fin n)) (h : LeafPred n G) {A B : ℤ}
    (hW : WalkLin G A B) {u u' : Fin n} (hE : NonEig G (A - ((G.neighborSet u').ncard : ℤ)))
    (α : G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({u'}ᶜ : Set (Fin n))) :
    ∃ φ : G ≃g G, φ u = u' ∧ ∀ t : ({u}ᶜ : Set (Fin n)), φ t.1 = (α t).1 := by
  rcases cardIso_ext_or_moves G α with hφ | hm
  · exact hφ
  · exact (leaf_not_walkLin G h ⟨A, B, hW, u', hE, u, α, hm⟩).elim

/-! ### Level data at every vertex, with disjoint pairs -/

/-- **Leaf, half-pure clause under `NoCfg0`.**  Every vertex `u` has a level `j` with an
adjacent pair `{u, y}` (`deg y = j + 1`) and a non-adjacent pair `{u, y}` (`deg y = j`), each
having an impure 2-card coincidence with a DISJOINT pair `{x', y'}` of the same degree type. -/
theorem leaf_noCfg0_levels (G : SimpleGraph (Fin n)) (h : LeafPred n G) (h0 : NoCfg0 G)
    (u : Fin n) :
    ∃ j : ℕ,
      (∃ y x' y' : Fin n, G.Adj u y ∧ (G.neighborSet y).ncard = j + 1 ∧
        (G.neighborSet x').ncard = (G.neighborSet u).ncard ∧ (G.neighborSet y').ncard = j ∧
        x' ≠ y' ∧ ¬ G.Adj x' y' ∧
        Nonempty (G.induce ({u, y}ᶜ : Set (Fin n)) ≃g G.induce ({x', y'}ᶜ : Set (Fin n))) ∧
        u ≠ x' ∧ u ≠ y' ∧ y ≠ x' ∧ y ≠ y') ∧
      (∃ y x' y' : Fin n, y ≠ u ∧ ¬ G.Adj u y ∧ (G.neighborSet y).ncard = j ∧
        (G.neighborSet x').ncard = (G.neighborSet u).ncard ∧ (G.neighborSet y').ncard = j + 1 ∧
        x' ≠ y' ∧ G.Adj x' y' ∧
        Nonempty (G.induce ({u, y}ᶜ : Set (Fin n)) ≃g G.induce ({x', y'}ᶜ : Set (Fin n))) ∧
        u ≠ x' ∧ u ≠ y' ∧ y ≠ x' ∧ y ≠ y') := by
  classical
  have hu : ¬ HalfPureAt G u := fun hh => leaf_not_halfPure G h ⟨u, hh⟩
  unfold HalfPureAt at hu
  push Not at hu
  obtain ⟨j, ⟨y1, hy1, hd1, x1, z1, hdx1, hxz1, ⟨e1⟩, hN1⟩,
    ⟨y2, hy2, hn2, hd2, x2, z2, hdx2, hxz2, ⟨e2⟩, hA2⟩⟩ := hu
  refine ⟨j, ⟨y1, x1, z1, hy1, hd1, hdx1, ?_, hxz1, hN1, ⟨e1⟩,
    disjoint_of_no_cfg0 G h0 (G.ne_of_adj hy1) hxz1 hy1 hN1 ⟨e1⟩⟩,
    ⟨y2, x2, z2, hy2, hn2, hd2, hdx2, ?_, hxz2, hA2, ⟨e2⟩, ?_⟩⟩
  · have b1 := bit_law' G u y1 (G.ne_of_adj hy1).symm
    have b2 := bit_law' G x1 z1 hxz1.symm
    have b3 := ncard_iso' e1
    rw [ite_eq_left hy1] at b1
    rw [ite_eq_right hN1] at b2
    omega
  · have b1 := bit_law' G u y2 hy2
    have b2 := bit_law' G x2 z2 hxz2.symm
    have b3 := ncard_iso' e2
    rw [ite_eq_right hn2] at b1
    rw [ite_eq_left hA2] at b2
    omega
  · obtain ⟨d1, d2, d3, d4⟩ := disjoint_of_no_cfg0 G h0 hxz2 hy2.symm hA2 hn2 ⟨e2.symm⟩
    exact ⟨d1.symm, d3.symm, d2.symm, d4.symm⟩

/-! ### The second disjunct of `leaf_noCfg0_twoCard` is a `Cfg0` of a card -/

lemma mem_tc {V : Type*} {a b c t : V} :
    t ∈ ({a, b, c}ᶜ : Set V) ↔ t ≠ a ∧ t ≠ b ∧ t ≠ c := by simp

/-- `Cfg0` of the card `G - v` at apex `a`, written inside `G` -/
def Cfg1 (G : SimpleGraph (Fin n)) (v a b c : Fin n) : Prop :=
  v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ ¬ G.Adj a c ∧
    Nonempty (G.induce ({v, a, b}ᶜ : Set (Fin n)) ≃g G.induce ({v, a, c}ᶜ : Set (Fin n)))

/-- no card of `G` contains a `Cfg0` -/
def NoCfg1 (G : SimpleGraph (Fin n)) : Prop := ∀ v a b c : Fin n, ¬ Cfg1 G v a b c

/-- an automorphism of `G - {u, v}` moving `N(u)` is a `Cfg0` of the card `G - v` at apex `u` -/
theorem cfg1_of_twoCard_aut (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)))
    (x : ({u, v}ᶜ : Set (Fin n))) (hx : G.Adj u x.1) (hnx : ¬ G.Adj u (g x).1) :
    Cfg1 G v u x.1 (g x).1 := by
  have hx2 := mem_pc.1 x.2
  have hg2 := mem_pc.1 (g x).2
  refine ⟨huv.symm, hx2.2.symm, hg2.2.symm, hx2.1.symm, hg2.1.symm, fun h => hnx (h ▸ hx), hx,
    hnx, ?_⟩
  have hR : ({v, u, x.1}ᶜ : Set (Fin n)) ⊆ ({u, v}ᶜ : Set (Fin n)) := by
    intro t ht
    exact mem_pc.2 ⟨(mem_tc.1 ht).2.1, (mem_tc.1 ht).1⟩
  obtain ⟨f⟩ := restrict_sub G g hR
  have himg : ((fun a : ({u, v}ᶜ : Set (Fin n)) => (g a).1) ''
      {a | a.1 ∈ ({v, u, x.1}ᶜ : Set (Fin n))}) = ({v, u, (g x).1}ᶜ : Set (Fin n)) := by
    ext t
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a.1 ∈ ({v, u, x.1}ᶜ : Set (Fin n)) := ha
      have h1 := mem_pc.1 (g a).2
      refine mem_tc.2 ⟨h1.2, h1.1, fun h => (mem_tc.1 ha').2.2 ?_⟩
      exact congrArg Subtype.val (g.injective (Subtype.ext h))
    · intro ht
      have h1 := mem_tc.1 ht
      have h2 := mem_pc.1 (g.symm ⟨t, mem_pc.2 ⟨h1.2.1, h1.1⟩⟩).2
      refine ⟨g.symm ⟨t, mem_pc.2 ⟨h1.2.1, h1.1⟩⟩, ?_, ?_⟩
      · show (g.symm ⟨t, mem_pc.2 ⟨h1.2.1, h1.1⟩⟩).1 ∈ ({v, u, x.1}ᶜ : Set (Fin n))
        refine mem_tc.2 ⟨h2.2, h2.1, fun h => h1.2.2 ?_⟩
        have h3 : g.symm ⟨t, mem_pc.2 ⟨h1.2.1, h1.1⟩⟩ = x := Subtype.ext h
        rw [← h3, RelIso.apply_symm_apply]
      · show (g (g.symm ⟨t, mem_pc.2 ⟨h1.2.1, h1.1⟩⟩)).1 = t
        rw [RelIso.apply_symm_apply]
  rw [himg] at f
  exact ⟨f⟩

/-- **Two-level corollary.**  In a leaf member with no `Cfg0` in `G` and none in any card of
`G`, EVERY 2-card occurs on a second vertex set. -/
theorem leaf_two_level (G : SimpleGraph (Fin n)) (h : LeafPred n G) (h0 : NoCfg0 G)
    (h1 : NoCfg1 G) (u v : Fin n) (huv : u ≠ v) :
    ∃ T : Finset (Fin n),
      Nonempty (G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce (T : Set (Fin n))) ∧
      (T : Set (Fin n)) ≠ {u, v}ᶜ := by
  rcases leaf_noCfg0_twoCard G h h0 u v huv with hT | ⟨g, ⟨x, hx, hnx⟩, -⟩
  · exact hT
  · exact (h1 v u x.1 (g x).1 (cfg1_of_twoCard_aut G huv g x hx hnx)).elim

/-- under `NoCfg0` and `NoCfg1` every automorphism of every 2-card is the restriction of an
automorphism of `G` fixing the two deleted vertices -/
theorem two_level_aut_extends (G : SimpleGraph (Fin n)) (h0 : NoCfg0 G) (h1 : NoCfg1 G)
    {u v : Fin n} (huv : u ≠ v)
    (g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n))) :
    ∃ φ : G ≃g G, φ u = u ∧ φ v = v ∧ ∀ x : ({u, v}ᶜ : Set (Fin n)), φ x.1 = (g x).1 := by
  have hP := cardAutPres_of_noCfg0 G h0
  have hu : ∀ x : ({u, v}ᶜ : Set (Fin n)), G.Adj u (g x).1 ↔ G.Adj u x.1 :=
    into_iff g u (fun x hx => by
      by_contra hnx
      exact h1 v u x.1 (g x).1 (cfg1_of_twoCard_aut G huv g x hx hnx))
  exact twoCardAut_extends hP huv g ((stab_pair hP huv g).2 hu)

/-! ### T+ and W3 under the two-level hypothesis: the counts, with (iii)/(K) discharged -/

/-- fidelity pin: the leaf's negated T+ clause in the r45 pieces -/
theorem leaf_not_tplus (G : SimpleGraph (Fin n)) (h : LeafPred n G) :
    ¬ ∃ u v : Fin n, u ≠ v ∧ OutWin G u v ∧
      (S1set G u v).ncard < (S2set G u v).ncard ∧ K2 G u v :=
  fun ⟨u, v, a, ⟨b, c⟩, d⟩ => h.1.1.1.1.2.1 ⟨u, v, a, b, c, d⟩

/-- fidelity pin: the leaf's negated W3 clause in the r45 pieces -/
theorem leaf_not_w3 (G : SimpleGraph (Fin n)) (h : LeafPred n G) :
    ¬ ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (T1set G u v w).ncard < (T2set G u v w).ncard ∧ K3 G u v w :=
  h.1.1.1.2

theorem two_level_K2 (G : SimpleGraph (Fin n)) (h0 : NoCfg0 G) (h1 : NoCfg1 G) (u v : Fin n) :
    K2 G u v := by
  rintro x y ⟨hxy, -⟩ g z
  obtain ⟨φ, -, -, hφ⟩ := two_level_aut_extends G h0 h1 hxy g
  rw [← hφ z, deg_aut]

theorem two_level_K3 (G : SimpleGraph (Fin n)) (h0 : NoCfg0 G) (h1 : NoCfg1 G)
    (u v w : Fin n) : K3 G u v w := by
  rintro x y z ⟨hxy, -⟩ g -
  right
  intro t
  obtain ⟨φ, -, -, hφ⟩ := two_level_aut_extends G h0 h1 hxy g
  rw [← hφ t, deg_aut]

/-- **Two-level counts.**  In a leaf member with no `Cfg0` in `G` and none in any card: at every
out-of-window pair the unexplained 2-card coincidences are at least as many as the pointed
class (`|S2| ≤ |S1|`), and at every triple `|T2| ≤ |T1|`. -/
theorem leaf_two_level_counts (G : SimpleGraph (Fin n)) (h : LeafPred n G) (h0 : NoCfg0 G)
    (h1 : NoCfg1 G) :
    (∀ u v : Fin n, u ≠ v → OutWin G u v → (S2set G u v).ncard ≤ (S1set G u v).ncard) ∧
    (∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      (T2set G u v w).ncard ≤ (T1set G u v w).ncard) := by
  constructor
  · intro u v huv hw
    by_contra hlt
    exact leaf_not_tplus G h ⟨u, v, huv, hw, not_le.1 hlt, two_level_K2 G h0 h1 u v⟩
  · intro u v w huv huw hvw
    by_contra hlt
    exact leaf_not_w3 G h ⟨u, v, w, huv, huw, hvw, not_le.1 hlt, two_level_K3 G h0 h1 u v w⟩

/-! ## The exact remaining obligations (STATEMENTS ONLY: Props, not theorems; status unknown) -/

/-- OPEN (the requested contradiction; not obtained): no leaf member is free of `Cfg0`. -/
def LeafNoCfg0Empty : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → LeafPred n G → NoCfg0 G → False

/-- OPEN, smaller: no leaf member is free of `Cfg0` in `G` and in all cards of `G`.  By
`leaf_two_level`, `two_level_aut_extends` and `leaf_two_level_counts` such a member has every
2-card repeated, every 2-card automorphism induced by `Aut G`, and `|S2| ≤ |S1|`, `|T2| ≤ |T1|`. -/
def LeafTwoLevelEmpty : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → LeafPred n G → NoCfg0 G → NoCfg1 G → False

/-- the smaller obligation follows from the larger one (sanity link, trivially) -/
theorem twoLevel_of_noCfg0 (h : LeafNoCfg0Empty) : LeafTwoLevelEmpty :=
  fun n G hn hL h0 _ => h n G hn hL h0

#print axioms extPoint
#print axioms ext1
#print axioms cardIso_ext_or_moves
#print axioms noCfg0_iff
#print axioms cardAut_extends
#print axioms cardIsoMoves_iff_pseudo
#print axioms stab_pair
#print axioms twoCardAt_iff_ext
#print axioms leaf_noCfg0_twoCard
#print axioms twoCardAut_extends
#print axioms leaf_nearReg_ext
#print axioms leaf_nearReg_orbits
#print axioms leaf_walkLin_ext
#print axioms leaf_noCfg0_levels
#print axioms cfg1_of_twoCard_aut
#print axioms leaf_two_level
#print axioms two_level_aut_extends
#print axioms leaf_not_tplus
#print axioms leaf_not_w3
#print axioms leaf_two_level_counts
#print axioms twoLevel_of_noCfg0

end Recon.Scratch.r47_cardext
