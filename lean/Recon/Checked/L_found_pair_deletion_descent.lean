import Mathlib
import Recon.Statements.S_found_pair_deletion_descent
import Recon.Checked.L_found_orbitwise_involution_rigidity
import Recon.Checked.L_found_orbit_deletion_separation
import Recon.Checked.L_kelly_fixed_point_localization

namespace Recon.Checked.L_found_pair_deletion_descent

variable {n : ℕ} (t : Equiv.Perm (Fin n))

abbrev orb (x : Fin n) : Finset (Fin n) := {x, t x}
abbrev O := ↥(Set.range (orb t))
abbrev atO (x : Fin n) : O t := ⟨orb t x, x, rfl⟩
abbrev D (i : O t) := {p : O t // p ≠ i}
abbrev U (i : O t) := i.valᶜ
abbrev V (W : Finset (Fin n)) := ↥(W : Set (Fin n))
abbrev block (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p q : O t) :=
  ∑ x ∈ p.val, ∑ y ∈ q.val, (G.adjMatrix ℕ) x y

variable {t} (ht : Function.Involutive t)

lemma ot (ht : Function.Involutive t) (x : Fin n) : atO t (t x) = atO t x := by
  apply Subtype.ext
  change ({t x, t (t x)} : Finset _) = {x, t x}
  rw [ht, Finset.pair_comm]

lemma memOrb (ht : Function.Involutive t) {x : Fin n} {p : O t} : x ∈ p.val ↔ atO t x = p := by
  obtain ⟨s, y, rfl⟩ := p
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · rfl
    · exact (Finset.mem_singleton.mp h) ▸ ot ht y
  · intro h
    rw [← h]
    exact Finset.mem_insert_self _ _

lemma memU (ht : Function.Involutive t) {x : Fin n} {p : O t} : x ∈ U t p ↔ atO t x ≠ p := by
  simp only [U, Finset.mem_compl, memOrb ht]

lemma same (ht : Function.Involutive t) {x y : Fin n} : atO t x = atO t y ↔ x = y ∨ x = t y := by
  rw [← memOrb ht]; simp [orb]

lemma invU (ht : Function.Involutive t) (i : O t) (x : Fin n) : t x ∈ U t i ↔ x ∈ U t i := by
  rw [memU ht, memU ht, ot ht]

abbrev aut (G : SimpleGraph (Fin n)) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (W : Finset (Fin n)) (hw : ∀ x, t x ∈ W ↔ x ∈ W) : G.induce (W : Set _) ≃g G.induce (W : Set _) where
  toEquiv := { toFun := fun x => ⟨t x, (hw x).2 x.2⟩, invFun := fun x => ⟨t x, (hw x).2 x.2⟩,
               left_inv := fun x => Subtype.ext (ht x), right_inv := fun x => Subtype.ext (ht x) }
  map_rel_iff' := hg _ _

abbrev Com {W T : Finset (Fin n)} (e : V W → V T) := ∀ x y, t x.val = y.val → t (e x).val = (e y).val

lemma descend (ht : Function.Involutive t) {J G : SimpleGraph (Fin n)} [DecidableRel J.Adj] [DecidableRel G.Adj]
    {j i : O t} (e : J.induce (U t j : Set _) ≃g G.induce (U t i : Set _)) (he : Com (t := t) e) :
    ∃ a : D t j ≃ D t i, (∀ x, (a ⟨atO t x.val, (memU ht).1 x.property⟩).val = atO t (e x).val) ∧
      (∀ p, p.val.val.card = (a p).val.val.card) ∧ (∀ p q, block t J p.val q.val = block t G (a p).val (a q).val) := by
  classical
  let loc {s : O t} (x : V (U t s)) : D t s := ⟨atO t x.val, (memU ht).1 x.property⟩
  have onto {s : O t} (p : D t s) : ∃ x : V (U t s), loc x = p := by
    obtain ⟨z, hz⟩ := p.val.property
    have H : atO t z = p.val := Subtype.ext hz
    exact ⟨⟨z, (memU ht).2 (H ▸ p.property)⟩, Subtype.ext H⟩
  let r (p : D t j) := (onto p).choose
  have hr (p : D t j) : loc (r p) = p := (onto p).choose_spec
  have fiber (x y : V (U t j)) : loc (e x) = loc (e y) ↔ loc x = loc y := by
    simp only [loc, Subtype.mk.injEq, same ht]
    let ty : V (U t j) := ⟨t y.val, (invU ht j y).2 y.property⟩
    have h := he y ty rfl
    constructor
    · rintro (a|a)
      · exact Or.inl (congrArg Subtype.val (e.injective (Subtype.ext a)))
      · exact Or.inr (congrArg Subtype.val (e.injective (Subtype.ext (a.trans h))))
    · rintro (a|a)
      · exact Or.inl (congrArg (fun z => (e z).val) (Subtype.ext a : x = y))
      · exact Or.inr ((congrArg (fun z => (e z).val) (Subtype.ext a : x = ty)).trans h.symm)
  let f (p : D t j) := loc (e (r p))
  have hf (x : V (U t j)) : f (loc x) = loc (e x) := (fiber _ _).2 (hr _)
  let a := Equiv.ofBijective f (show Function.Bijective f from ⟨fun p q h => (hr p).symm.trans (((fiber _ _).1 h).trans (hr q)), by
    intro q
    obtain ⟨y, rfl⟩ := onto q
    exact ⟨loc (e.symm y), (hf _).trans (by rw [RelIso.apply_symm_apply])⟩⟩)
  have ha (x : V (U t j)) : a (loc x) = loc (e x) := hf x
  let lift {s : O t} {p : D t s} (x : ↥p.val.val) : V (U t s) :=
    ⟨x.val, (memU ht).2 (fun h => p.property (((memOrb ht).1 x.property).symm.trans h))⟩
  have hl {s : O t} {p : D t s} (x : ↥p.val.val) : loc (lift (p := p) x) = p := Subtype.ext ((memOrb ht).1 x.property)
  let b (p : D t j) : ↥p.val.val ≃ ↥(a p).val.val := {
    toFun x := ⟨(e (lift (p := p) x)).val, (memOrb ht).2 (congrArg Subtype.val ((ha _).symm.trans (congrArg a (hl x))))⟩
    invFun y := ⟨(e.symm (lift (p := a p) y)).val, (memOrb ht).2 (congrArg Subtype.val (a.injective ((ha _).trans (by rw [RelIso.apply_symm_apply]; exact hl (p := a p) y))))⟩
    left_inv x := Subtype.ext (congrArg (fun z : V (U t j) => z.val) (e.symm_apply_apply (lift (p := p) x)))
    right_inv y := Subtype.ext (congrArg (fun z : V (U t i) => z.val) (e.apply_symm_apply (lift (p := a p) y))) }
  refine ⟨a, fun x => congrArg Subtype.val (ha x), fun p => by simpa using Fintype.card_congr (b p), ?_⟩
  intro p q
  have expand (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] (s u : O t) :
      block t A s u = ∑ x : s.val, ∑ y : u.val, (A.adjMatrix ℕ) x.val y.val := by
    simp only [Finset.sum_coe_sort, block]
    exact (Finset.sum_coe_sort (s := s.val) (f := fun x => ∑ y ∈ u.val, (A.adjMatrix ℕ) x y)).symm
  rw [expand, expand]
  apply Fintype.sum_equiv (b p)
  intro x
  apply Fintype.sum_equiv (b q)
  intro y
  have hr : G.Adj ((b p x).val) ((b q y).val) ↔ J.Adj x.val y.val := e.map_rel_iff
  simp only [SimpleGraph.adjMatrix_apply, hr]

lemma corrected (ht : Function.Involutive t) (S : Recon.Statements.S_found_orbitwise_involution_rigidity)
    {G J : SimpleGraph (Fin n)} (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hj : ∀ x y, J.Adj (t x) (t y) ↔ J.Adj x y) {i : O t} (hi : i.val.card = 2)
    (co : ∀ e : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _), Com (t := t) e →
      ∀ x, atO t (e x).val = atO t x.val)
    {W : Finset (Fin n)} (hw : ∀ x, t x ∈ W ↔ x ∈ W)
    (φ : J.induce (W : Set _) ≃g G.induce (U t i : Set _)) :
    (∀ x, t x = x → x ∈ W) ∧ ∃ e : J.induce (W : Set _) ≃g G.induce (U t i : Set _), Com (t := t) e := by
  classical
  let a := aut ht G hg (U t i) (invU ht i)
  let b := aut ht J hj W hw
  have ha : Function.Involutive a := fun x => Subtype.ext (ht x.val)
  have hb : Function.Involutive b := fun x => Subtype.ext (ht x.val)
  have hc (g : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _)) :
      g ∈ Subgroup.centralizer ({a} : Set _) ↔ ∀ x, g x = x ∨ g x = a x := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h x
      have H : Com (t := t) g := by
        intro v w hv
        have he : a v = w := Subtype.ext hv
        rw [← he]
        exact congrArg (fun k : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _) => (k v).val) h.eq.symm
      exact ((same ht).1 (co g H x)).imp Subtype.ext Subtype.ext
    · intro h
      have comm (x) : a (g x) = g (a x) := by
        have hx := h x
        have hy := h (a x)
        rw [ha] at hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · rw [hx, hy]
        · have hz := g.injective (hy.trans hx.symm)
          rw [hx, hy, hz]
        · have hz := g.injective (hy.trans hx.symm)
          rw [hx, hy, hz, hz]
        · rw [hx, hy, ha]
      exact RelIso.ext (fun x => (comm x).symm)
  obtain ⟨hle, hcor⟩ := (S _ _ a ha hc).2.2 _ _ b hb φ
  let F (Z : Finset (Fin n)) : Set (Fin n) := {x | x ∈ Z ∧ t x = x}
  have fc (Z : Finset (Fin n)) (k : V Z → V Z) (hk : ∀ x, (k x).val = t x.val) :
      {x | k x = x}.ncard = (F Z).ncard := by
    apply Set.ncard_congr'
    exact { toFun := fun x => ⟨x.val.val, x.val.property, (hk _).symm.trans (congrArg Subtype.val x.property)⟩
            invFun := fun x => ⟨⟨x.val, x.property.1⟩, Subtype.ext ((hk _).trans x.property.2)⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hall (x : Fin n) (hx : t x = x) : x ∈ U t i := by
    apply (memU ht).2
    rintro rfl
    simp [orb, hx] at hi
  have sub : F W ⊆ F (U t i) := fun x h => ⟨hall x h.2, h.2⟩
  have fa := fc _ a (fun _ => rfl)
  have fb := fc _ b (fun _ => rfl)
  rw [fa, fb] at hle
  have hsets := Set.eq_of_subset_of_ncard_le sub hle
  obtain ⟨g, h⟩ := hcor (fb.trans ((congrArg Set.ncard hsets).trans fa.symm))
  refine ⟨fun x hx => ((hsets.symm ▸ (show x ∈ F (U t i) from ⟨hall x hx, hx⟩)) : x ∈ F W).1, φ.trans g, ?_⟩
  intro x y he
  have he' : b x = y := Subtype.ext he
  exact he' ▸ congrArg Subtype.val (h x).symm

lemma uniqueLocation (ht : Function.Involutive t) (S : Recon.Statements.S_found_orbitwise_involution_rigidity)
    {G J : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel J.Adj]
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hj : ∀ x y, J.Adj (t x) (t y) ↔ J.Adj x y)
    (hb : ∀ p q, block t J p q = block t G p q)
    (sep : ∀ j i : O t, ∀ e : D t j ≃ D t i, (∀ p, p.val.val.card = (e p).val.val.card) →
      (∀ p q, block t G p.val q.val = block t G (e p).val (e q).val) → j = i)
    {i : O t} (hi : i.val.card = 2)
    (co : ∀ e : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _), Com (t := t) e →
      ∀ x, atO t (e x).val = atO t x.val)
    (W : Finset (Fin n)) (hw : ∀ x, t x ∈ W ↔ x ∈ W)
    (φ : J.induce (W : Set _) ≃g G.induce (U t i : Set _)) : W = U t i := by
  classical
  obtain ⟨hall, e, he⟩ := corrected ht S hg hj hi co hw φ
  have hcard : W.card = (U t i).card := (Fintype.card_coe W).symm.trans
    ((Fintype.card_congr φ.toEquiv).trans (Fintype.card_coe (U t i)))
  have hc : Wᶜ.card = 2 := by
    have h₁ := Finset.card_compl_add_card W
    have h₂ := Finset.card_compl_add_card i.val
    change W.card = i.valᶜ.card at hcard
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < Wᶜ.card by omega)
  have hn := Finset.mem_compl.mp hx
  have hne : x ≠ t x := fun h => hn (hall x h.symm)
  have hh : orb t x = Wᶜ := Finset.eq_of_subset_of_card_le (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · rw [Finset.mem_singleton.mp hy]; exact Finset.mem_compl.mpr (fun h => hn ((hw x).1 h)))
    (by rw [hc]; exact (Finset.card_pair hne).ge)
  have eqU : W = U t (atO t x) := by change W = (orb t x)ᶜ; rw [hh, compl_compl]
  clear hh hx hn hw hall hc hcard
  subst W
  obtain ⟨a, _, hs, ha⟩ := descend ht e he
  exact congrArg (U t) (sep _ _ a hs (fun p q => (hb _ _).symm.trans (ha p q)))

lemma stableMap {W : Finset (Fin n)} (h : ∀ x, t x ∈ W ↔ x ∈ W) : W.map t.toEmbedding = W := by
  ext x
  simpa only [Finset.mem_map_equiv, Equiv.apply_symm_apply] using (h (t.symm x)).symm

lemma ofMap {W : Finset (Fin n)} (h : W.map t.toEmbedding = W) (x) : t x ∈ W ↔ x ∈ W := by
  calc t x ∈ W ↔ t x ∈ W.map t.toEmbedding := by rw [h]
       _ ↔ x ∈ W := by simp

abbrev Tw {G K : SimpleGraph (Fin n)} (Q : O t → O t → Prop) := ∀ x y,
  (Q (atO t x) (atO t y) → (K.Adj x y ↔ G.Adj x (t y))) ∧
  (¬ Q (atO t x) (atO t y) → (K.Adj x y ↔ G.Adj x y))

lemma blockTwist (ht : Function.Involutive t) {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel K.Adj]
    {Q : O t → O t → Prop} (h : Tw (G := G) (K := K) Q) (p q : O t) :
    block t K p q = block t G p q := by
  classical
  apply Finset.sum_congr rfl
  intro x hx
  have hp := (memOrb ht).1 hx
  by_cases hq : Q p q
  · let a : ↥q.val ≃ ↥q.val := {
      toFun := fun y => ⟨t y.val, (memOrb ht).2 ((ot ht _).trans ((memOrb ht).1 y.property))⟩
      invFun := fun y => ⟨t y.val, (memOrb ht).2 ((ot ht _).trans ((memOrb ht).1 y.property))⟩
      left_inv := fun y => Subtype.ext (ht _), right_inv := fun y => Subtype.ext (ht _) }
    rw [← Finset.sum_coe_sort (s := q.val) (f := fun y => (K.adjMatrix ℕ) x y),
        ← Finset.sum_coe_sort (s := q.val) (f := fun y => (G.adjMatrix ℕ) x y)]
    apply Fintype.sum_equiv a
    intro y
    have H := (h x y.val).1 (by rwa [hp, (memOrb ht).1 y.property])
    change (K.adjMatrix ℕ) x y.val = (G.adjMatrix ℕ) x (t y.val)
    simp only [SimpleGraph.adjMatrix_apply, H]
  · apply Finset.sum_congr rfl
    intro y hy
    have H := (h x y).2 (by rwa [hp, (memOrb ht).1 hy])
    simp only [SimpleGraph.adjMatrix_apply, H]

lemma cutOfOrbitMap (ht : Function.Involutive t) {G K : SimpleGraph (Fin n)} {i : O t}
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {Q : O t → O t → Prop} (tw : Tw (G := G) (K := K) Q)
    (e : K.induce (U t i : Set _) ≃g G.induce (U t i : Set _)) (he : Com (t := t) e)
    (ho : ∀ x, atO t (e x).val = atO t x.val) :
    ∃ B : Set (O t), ∀ x y, atO t x ≠ i → atO t y ≠ i →
      (atO t x ≠ atO t y ∧ t x ≠ x ∧ t y ≠ y ∧ ¬(G.Adj x y ↔ G.Adj x (t y))) →
      (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ B ↔ atO t y ∈ B)) := by
  classical
  let B : Set (O t) := {p | ∃ x : V (U t i), atO t x.val = p ∧ (e x).val ≠ x.val}
  have memB (x : V (U t i)) : atO t x.val ∈ B ↔ (e x).val ≠ x.val := by
    constructor
    · rintro ⟨y, hy, hn⟩ h
      apply hn
      rcases (same ht).1 hy with hy | hy
      · rcases (Subtype.ext hy : y = x) with rfl
        exact h
      · exact (he x y hy.symm).symm.trans ((congrArg t h).trans hy.symm)
    · exact fun h => ⟨x, rfl, h⟩
  refine ⟨B, ?_⟩
  intro x y hx hy hm
  let X : V (U t i) := ⟨x, (memU ht).2 hx⟩
  let Y : V (U t i) := ⟨y, (memU ht).2 hy⟩
  change Q (atO t X.val) (atO t Y.val) ↔ ¬ (atO t X.val ∈ B ↔ atO t Y.val ∈ B)
  rw [memB, memB]
  change Q (atO t x) (atO t y) ↔ ¬ ((e X).val ≠ x ↔ (e Y).val ≠ y)
  have m : G.Adj (e X).val (e Y).val ↔ K.Adj x y := e.map_rel_iff
  have diag := hg x y
  have cross : G.Adj (t x) y ↔ G.Adj x (t y) := by simpa only [ht y] using hg x (t y)
  have ⟨_, nx, ny, hm⟩ := hm
  have T := tw x y
  have ax : (e X).val = x ∨ (e X).val = t x := (same ht).1 (ho X)
  have ay : (e Y).val = y ∨ (e Y).val = t y := (same ht).1 (ho Y)
  have hr : ¬ (G.Adj x (t y) ↔ G.Adj x y) := fun h => hm h.symm
  have hQ : Q (atO t x) (atO t y) ↔ ¬ (G.Adj (e X).val (e Y).val ↔ G.Adj x y) := by
    rw [m]
    exact ⟨fun h k => hr (((T.1 h).symm).trans k), fun h => Classical.byContradiction (fun k => h (T.2 k))⟩
  rw [hQ]
  rcases ax with a|a <;> rcases ay with b|b <;> simp [a, b, nx, ny, diag, cross, hr]

end Recon.Checked.L_found_pair_deletion_descent

open Recon.Checked.L_found_pair_deletion_descent

theorem Recon.Checked.L_found_pair_deletion_descent : Recon.Statements.S_found_pair_deletion_descent := by
  have S := Recon.Checked.L_found_orbitwise_involution_rigidity
  classical
  intro n G K _ t ht hg hk hspan
  dsimp only
  intro Q _ _ tw cards i hi
  have sep := Recon.Checked.L_found_orbit_deletion_separation n G t ht hg hspan
  have blk := blockTwist ht (G := G) (K := K) (Q := Q) tw
  have part (co : ∀ e : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _), Com (t := t) e →
        ∀ x, atO t (e x).val = atO t x.val) :
      ∃ e : K.induce (U t i : Set _) ≃g G.induce (U t i : Set _), Com (t := t) e := by
    have hc : (U t i).card < n := by
      have hh := Finset.card_compl_add_card i.val
      rw [Fintype.card_fin, hi] at hh
      change i.valᶜ.card < n
      omega
    obtain ⟨φ⟩ := Recon.Checked.L_kelly_fixed_point_localization n G K ⟨Equiv.refl _, cards⟩
      t ht hg hk (U t i) hc (stableMap (invU ht i)) (by
        intro W hW hφ
        rcases hφ with h | h
        · exact uniqueLocation ht S hg hg (fun _ _ => rfl) sep hi co W (ofMap hW) h.some
        · exact uniqueLocation ht S hg hk blk sep hi co W (ofMap hW) h.some)
    exact (corrected ht S hg hk hi co (invU ht i) φ).2
  refine ⟨part, ?_⟩
  intro rigid
  have fixOrbit {J : SimpleGraph (Fin n)} [DecidableRel J.Adj] (hJ : ∀ p q, block t J p q = block t G p q)
      (e : J.induce (U t i : Set _) ≃g G.induce (U t i : Set _)) (he : Com (t := t) e) (x) :
      atO t (e x).val = atO t x.val := by
    obtain ⟨a, ha, hs, hb⟩ := descend ht e he
    have H := rigid a hs (fun p q => (hJ _ _).symm.trans (hb p q))
    exact (ha x).symm.trans (congrArg Subtype.val (H _))
  obtain ⟨e, he⟩ := part (fun g h => fixOrbit (fun _ _ => rfl) g h)
  exact cutOfOrbitMap ht hg tw e he (fixOrbit blk e he)
