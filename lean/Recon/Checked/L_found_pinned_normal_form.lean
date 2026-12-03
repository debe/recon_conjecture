import Mathlib
import Recon.Checked.L_found_pair_deletion_descent
import Recon.Statements.S_found_pinned_normal_form

namespace Recon.Checked.L_found_pinned_normal_form

private lemma oddRotation {G : Type*} [Group G] [Finite G] (a b : G) (haa : a * a = 1)
    (hrigid : ∀ c : G, IsConj a c → Commute c a → c = a) :
    ∃ k : G, Odd (orderOf k) ∧ k * a * k = a ∧ k * b * a = a * k * b := by
  let t := b * a * b⁻¹
  let r := a * t
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_left haa
  have hti : t⁻¹ = t := by simp [t, hai, mul_assoc]
  have har : SemiconjBy a r r⁻¹ := by
    change a * (a * t) = (a * t)⁻¹ * a
    simp [mul_inv_rev, hai, hti, ← mul_assoc, haa, mul_assoc t a a]
  have hp (n : ℕ) : a * r ^ n = (r ^ n)⁻¹ * a := by
    simpa only [inv_pow] using (har.pow_right n).eq
  -- The two reflection families start at a and t, which are conjugate by construction.
  have href (n : ℕ) : IsConj a (a * r ^ n) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa only [pow_zero, mul_one] using IsConj.refl a
    | one =>
      apply isConj_iff.mpr
      exact ⟨b, by simp [r, ← mul_assoc, haa, t]⟩
    | more n ih _ =>
      apply ih.trans
      apply isConj_iff.mpr
      refine ⟨r⁻¹, ?_⟩
      calc
        r⁻¹ * (a * r ^ n) * (r⁻¹)⁻¹ = (r⁻¹ * a) * r ^ n * r := by group
        _ = (a * r) * r ^ n * r := by rw [← har.eq]
        _ = a * r ^ (n + 2) := by group
  -- At even order, the half-turn commutes with a. Its reflection must then equal a.
  have ho : Odd (orderOf r) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨m, hm⟩
    have hpos := orderOf_pos r
    have hsq : r ^ m * r ^ m = 1 := by rw [← pow_add, ← hm, pow_orderOf_eq_one]
    have hinv := inv_eq_of_mul_eq_one_left hsq
    have hac : a * r ^ m = r ^ m * a := by rw [hp, hinv]
    have hc : Commute (a * r ^ m) a := by
      change a * r ^ m * a = a * (a * r ^ m)
      rw [mul_assoc, ← hac]
    have he := hrigid _ (href m) hc
    have hone : r ^ m = 1 := mul_left_cancel (show a * r ^ m = a * 1 by simpa using he)
    have hle := Nat.le_of_dvd (show 0 < m by omega) (orderOf_dvd_of_pow_eq_one hone)
    omega
  obtain ⟨j, hj⟩ := ho
  let k := r ^ (j + 1)
  have hs : k * k = r := by
    change r ^ (j + 1) * r ^ (j + 1) = r
    rw [← pow_add, show j + 1 + (j + 1) = orderOf r + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  have hk : k * a * k = a := by
    rw [mul_assoc, hp (j + 1)]
    change k * (k⁻¹ * a) = a
    group
  have hkt : k * t = a * k := by
    calc
      k * t = k * a * r := by simp [r, ← mul_assoc, mul_assoc k a a, haa]
      _ = a * k := by rw [← hs, ← mul_assoc, hk]
  refine ⟨k, Odd.of_dvd_nat (show Odd (orderOf r) from ⟨j, hj⟩) (orderOf_pow_dvd _), hk, ?_⟩
  calc
    k * b * a = (k * t) * b := by dsimp [t]; group
    _ = a * k * b := by rw [hkt]

lemma oddCorrection {V : Type} [Fintype V] {Y : SimpleGraph V} (a : Y ≃g Y)
    (ha : Function.Involutive a)
    (hCO : ∀ g : Y ≃g Y, g ∈ Subgroup.centralizer ({a} : Set (Y ≃g Y)) ↔
      ∀ v : V, g v = v ∨ g v = a v) (b : Y ≃g Y) :
    ∃ k : Y ≃g Y, Odd (orderOf k) ∧ (∀ x : V, k (a (k x)) = a x) ∧
      ∀ x : V, k (b (a x)) = a (k (b x)) := by
  classical
  let _ : Finite (Y ≃g Y) := Finite.of_injective (fun g : Y ≃g Y => (g : V → V))
    (fun _ _ h => RelIso.ext (congrFun h))
  have rigid (c : Y ≃g Y) (hc : IsConj a c) (hca : Commute c a) : c = a := by
    have hw := (hCO c).1 (Subgroup.mem_centralizer_singleton_iff.mpr hca)
    obtain ⟨e, he⟩ := isConj_iff.mp hc
    let F (d : Y ≃g Y) : Set V := {x | d x = x}
    have hsub : F a ⊆ F c := by
      intro x hx
      exact (hw x).elim id (fun h => h.trans hx)
    have hcard : (F a).ncard = (F c).ncard := by
      apply Set.ncard_congr' (e.toEquiv.subtypeEquiv _)
      intro x
      change a x = x ↔ c (e x) = e x
      rw [← he]
      simp [RelIso.mul_apply]
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard.ge
    apply RelIso.ext
    intro x
    rcases hw x with hx | hx
    · have hax : x ∈ F a := heq.symm ▸ (show x ∈ F c from hx)
      exact hx.trans hax.symm
    · exact hx
  obtain ⟨k, ho, hk, hb⟩ := oddRotation a b (RelIso.ext ha) rigid
  exact ⟨k, ho, fun x => DFunLike.congr_fun hk x, fun x => DFunLike.congr_fun hb x⟩

end Recon.Checked.L_found_pinned_normal_form

namespace Recon.Checked.L_found_pinned_normal_form

open Recon.Checked.L_found_pair_deletion_descent

lemma orbitCorrection {n : ℕ} {t : Equiv.Perm (Fin n)} (ht : Function.Involutive t)
    {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel K.Adj]
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) (hk : ∀ x y, K.Adj (t x) (t y) ↔ K.Adj x y)
    {Q : O t → O t → Prop} (tw : Tw (G := G) (K := K) Q) {i : O t} (hi : i.val.card = 2)
    (qa : ∀ d : D t i ≃ D t i, (∀ p, p.val.val.card = (d p).val.val.card) →
      (∀ p q, block t G p.val q.val = block t G (d p).val (d q).val) → ∀ p, d p = p)
    (φ : K.induce (U t i : Set _) ≃g G.induce (U t i : Set _))
    (oddCor : ∀ (a : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _)), Function.Involutive a →
      (∀ g, g ∈ Subgroup.centralizer ({a} : Set _) ↔ ∀ v, g v = v ∨ g v = a v) →
      ∀ b : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _), ∃ k : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _),
        Odd (orderOf k) ∧ (∀ x, k (a (k x)) = a x) ∧ ∀ x, k (b (a x)) = a (k (b x))) :
    ∃ k : G.induce (U t i : Set _) ≃g G.induce (U t i : Set _), Odd (orderOf k) ∧
      (∀ x, k ((aut ht G hg _ (invU ht i)) (k x)) = (aut ht G hg _ (invU ht i)) x) ∧
      ∀ x, atO t (k (φ x)).val = atO t x.val := by
  classical
  let Y := G.induce (U t i : Set _)
  let a := aut ht G hg _ (invU ht i)
  have ha : Function.Involutive a := fun x => Subtype.ext (ht x.val)
  have fixOrb {J : SimpleGraph (Fin n)} [DecidableRel J.Adj] (hJ : ∀ p q, block t J p q = block t G p q)
      (e : J.induce (U t i : Set _) ≃g Y) (he : Com (t := t) e) (x) : atO t (e x).val = atO t x.val := by
    obtain ⟨d, hd, hs, hb⟩ := descend ht e he
    exact (hd x).symm.trans (congrArg Subtype.val (qa d hs (fun p q => (hJ _ _).symm.trans (hb p q)) _))
  have co (g : Y ≃g Y) (h : Com (t := t) g) := fixOrb (J := G) (fun _ _ => rfl) g h
  have hc (g : Y ≃g Y) : g ∈ Subgroup.centralizer ({a} : Set _) ↔ ∀ x, g x = x ∨ g x = a x := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h x
      have H : Com (t := t) g := by
        intro v w hv
        rw [← (Subtype.ext hv : a v = w)]
        exact congrArg (fun k : Y ≃g Y => (k v).val) h.eq.symm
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
  obtain ⟨e, he⟩ := (corrected ht Recon.Checked.L_found_orbitwise_involution_rigidity hg hk hi co (invU ht i) φ).2
  let b := e.symm.trans φ
  obtain ⟨k, ho, hinv, hcomm⟩ := oddCor a ha hc b
  refine ⟨k, ho, hinv, fixOrb (blockTwist ht (G := G) (K := K) tw) (φ.trans k) ?_⟩
  intro x y hxy
  have hey : a (e x) = e y := Subtype.ext (he x y hxy)
  have H := hcomm (e x)
  rw [hey] at H
  change k (φ (e.symm (e y))) = a (k (φ (e.symm (e x)))) at H
  simp only [RelIso.symm_apply_apply] at H
  exact congrArg Subtype.val H.symm

end Recon.Checked.L_found_pinned_normal_form

namespace Recon.Checked.L_found_pinned_normal_form

open Recon.Checked.L_found_pair_deletion_descent
open Classical

lemma pinRestrict {n : ℕ} {G K : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) {u : Fin n} (hu : t u ≠ u) (f : Recon.card K u ≃g Recon.card G u) :
    let p := fun y : Fin n => if h : y = u then u else (f ⟨y,h⟩).val
    p (t u) = t u →
    let W := U t (atO t u)
    ∃ g : K.induce (W : Set _) ≃g G.induce (W : Set _),
      (∀ x, (g x).val = p x.val) ∧ (∀ x, G.Adj (t u) (g x).val ↔ K.Adj (t u) x.val) := by
  intro p hpin W
  let a : ({u}ᶜ : Set (Fin n)) := ⟨t u,hu⟩
  have fa : f a = a := Subtype.ext (by simpa only [p, dite_eq_right hu] using hpin)
  have mem (x : Fin n) : x ∈ W ↔ x ≠ u ∧ x ≠ t u := by
    simp only [W, memU ht, ne_eq, same ht, not_or]
  let lift (x : V W) : ({u}ᶜ : Set (Fin n)) := ⟨x.val, ((mem x.val).mp x.property).1⟩
  let r (x : V W) : V W := ⟨(f (lift x)).val, (mem _).mpr ⟨(f (lift x)).property, fun h =>
    ((mem _).mp x.property).2 (congrArg Subtype.val (f.injective ((Subtype.ext h : f (lift x) = a).trans fa.symm)))⟩⟩
  have inj : Function.Injective r := by
    intro x y he
    have hv := congrArg (fun z : V W => z.val) he
    exact Subtype.ext (congrArg (fun z : ({u}ᶜ : Set (Fin n)) => z.val) (f.injective (Subtype.ext hv)))
  let g : K.induce (W : Set _) ≃g G.induce (W : Set _) := {
    toEquiv := Equiv.ofBijective r ⟨inj, Finite.surjective_of_injective inj⟩
    map_rel_iff' := fun {x y} => f.map_rel_iff (a := lift x) (b := lift y) }
  refine ⟨g, fun x => ?_, fun x => ?_⟩
  · change (f (lift x)).val = _
    simp only [p, dite_eq_right (((mem _).mp x.property).1), lift]
  · have h := f.map_rel_iff (a := a) (b := lift x)
    rw [fa] at h
    exact h

lemma swapSet {n : ℕ} {G K : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) {i : O t}
    (e : K.induce (U t i : Set _) ≃g G.induce (U t i : Set _))
    (ho : ∀ x, atO t (e x).val = atO t x.val) :
    ∃ S : Set (O t), (∀ j ∈ S, j ≠ i ∧ j.val.card = 2) ∧
      ∀ x : V (U t i), (e x).val = if atO t x.val ∈ S then t x.val else x.val := by
  classical
  let S : Set (O t) := {j | ∃ x : V (U t i), atO t x.val = j ∧ (e x).val ≠ x.val}
  have moves (x : V (U t i)) : (e x).val = x.val ∨ (e x).val = t x.val := (same ht).mp (ho x)
  refine ⟨S, ?_, ?_⟩
  · rintro j ⟨x,rfl,hx⟩
    refine ⟨(memU ht).mp x.property, Finset.card_pair ?_⟩
    exact fun h => hx ((moves x).resolve_left hx |>.trans h.symm)
  · intro x
    split_ifs with h
    · apply (moves x).resolve_left
      intro hfix
      obtain ⟨y,hy,hm⟩ := h
      rcases (same ht).mp hy with he | he
      · obtain rfl : y = x := Subtype.ext he
        exact hm hfix
      · have hy' := (moves y).resolve_left hm
        have heq : e y = e x := Subtype.ext (hy'.trans ((congrArg t he).trans ((ht _).trans hfix.symm)))
        obtain rfl := e.injective heq
        exact hm hfix
    · exact Classical.byContradiction (fun hn => h ⟨x,rfl,hn⟩)

end Recon.Checked.L_found_pinned_normal_form

namespace Recon.Checked.L_found_pinned_normal_form

open Recon.Checked.L_found_pair_deletion_descent

variable {n : ℕ} {t : Equiv.Perm (Fin n)} {G K : SimpleGraph (Fin n)}

abbrev apexMatch (t : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  atO t x ≠ atO t y ∧ t x ≠ x ∧ t y ≠ y ∧ ¬ (G.Adj x y ↔ G.Adj x (t y))

noncomputable def apexSw (t : Equiv.Perm (Fin n)) (S : Set (O t)) (x : Fin n) : Fin n :=
  @ite _ (atO t x ∈ S) (Classical.propDecidable _) (t x) x

abbrev apexJ (G : SimpleGraph (Fin n)) (u : Fin n) (Q : O t → O t → Prop) (S : Set (O t))
    (x : Fin n) : Prop := apexMatch t G u x ∧ ¬ (Q (atO t u) (atO t x) ↔ atO t x ∈ S)

lemma apexMatchOfDistinct
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) {x y : Fin n} (hd : atO t x ≠ atO t y) :
    apexMatch t G x y ↔ ¬ (G.Adj x y ↔ G.Adj x (t y)) := by
  refine ⟨fun h => h.2.2.2, fun h => ⟨hd, ?_, ?_, h⟩⟩
  · intro hx
    exact h (by simpa only [hx] using (hg x y).symm)
  · intro hy
    exact h (by rw [hy])

lemma apexMatchLeft (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) {x u y : Fin n} (h : atO t x = atO t u) :
    apexMatch t G x y ↔ apexMatch t G u y := by
  rcases (same ht).mp h with rfl | rfl
  · rfl
  by_cases hd : atO t u = atO t y
  · simp [apexMatch, ot ht, hd]
  rw [apexMatchOfDistinct hg (by rwa [ot ht] : atO t (t u) ≠ atO t y),
    apexMatchOfDistinct hg hd, hg, show G.Adj (t u) y ↔ G.Adj u (t y) by
      simpa only [ht y] using hg u (t y)]
  exact not_congr iff_comm

lemma apexJSw (ht : Function.Involutive t) (u : Fin n) (Q : O t → O t → Prop)
    (S : Set (O t)) (x : Fin n) : apexJ G u Q S (apexSw t S x) ↔ apexJ G u Q S x := by
  classical
  by_cases hs : atO t x ∈ S
  · simp only [apexSw, hs, ↓reduceIte, apexJ, apexMatch, ot ht, ht x]
    rw [ne_comm (a := x) (b := t x), iff_comm (a := G.Adj u (t x)) (b := G.Adj u x)]
  · simp [apexSw, hs]

lemma apexDiscrepancy (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    {Q : O t → O t → Prop} (hq : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y)
    (tw : Tw (G := G) (K := K) Q) (S : Set (O t)) (x y : Fin n) :
    (¬ (K.Adj x y ↔ G.Adj (apexSw t S x) (apexSw t S y))) ↔
      apexMatch t G x y ∧ ¬ (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S)) := by
  classical
  have diag := hg x y
  have cross : G.Adj (t x) y ↔ G.Adj x (t y) := by simpa only [ht y] using hg x (t y)
  have diff : ¬ (G.Adj x (t y) ↔ G.Adj x y) ↔ ¬ (G.Adj x y ↔ G.Adj x (t y)) := not_congr iff_comm
  by_cases q : Q (atO t x) (atO t y)
  · have m := hq x y q
    have h := (tw x y).1 q
    by_cases a : atO t x ∈ S <;> by_cases b : atO t y ∈ S <;>
      simp [apexSw, a, b, q, h, diag, cross, diff, m.2.2.2] <;> exact m
  · have h := (tw x y).2 q
    by_cases a : atO t x ∈ S <;> by_cases b : atO t y ∈ S
    · simp [apexSw, a, b, q, h, diag]
    · have hd : atO t x ≠ atO t y := fun eq => b (eq ▸ a)
      simp [apexSw, a, b, q, h, cross, apexMatchOfDistinct hg hd]
    · have hd : atO t x ≠ atO t y := fun eq => a (eq.symm ▸ b)
      simp [apexSw, a, b, q, h, apexMatchOfDistinct hg hd]
    · simp [apexSw, a, b, q, h]

variable {Q : O t → O t → Prop} {S : Set (O t)} {u : Fin n}

lemma apexInterior {i : O t} (ht : Function.Involutive t)
    (e : K.induce (U t i : Set _) ≃g G.induce (U t i : Set _))
    (he : ∀ x, (e x).val = apexSw t S x.val) (x y : Fin n)
    (hx : atO t x ≠ i) (hy : atO t y ≠ i) : K.Adj x y ↔ G.Adj (apexSw t S x) (apexSw t S y) := by
  let X : V (U t i) := ⟨x, (memU ht).2 hx⟩
  let Y : V (U t i) := ⟨y, (memU ht).2 hy⟩
  have h : G.Adj (e X).val (e Y).val ↔ K.Adj X.val Y.val := e.map_rel_iff
  exact h.symm.trans (by rw [he, he])

lemma apexCut {i : O t} (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hq : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (tw : Tw (G := G) (K := K) Q)
    (e : K.induce (U t i : Set _) ≃g G.induce (U t i : Set _))
    (he : ∀ x, (e x).val = apexSw t S x.val) (x y : Fin n) (hx : atO t x ≠ i) (hy : atO t y ≠ i)
    (hm : apexMatch t G x y) : Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S) := by
  classical
  exact Classical.byContradiction fun h => (apexDiscrepancy ht hg hq tw S x y).2 ⟨hm, h⟩
    (apexInterior ht e he x y hx hy)

lemma apexFull (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hq : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (tw : Tw (G := G) (K := K) Q)
    (hi : atO t u ∉ S)
    (e : K.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _))
    (he : ∀ x, (e x).val = apexSw t S x.val) (x y : Fin n) :
    K.Adj x y ↔ ¬ (G.Adj (apexSw t S x) (apexSw t S y) ↔
      ((atO t x = atO t u ∧ apexJ G u Q S y) ∨ (atO t y = atO t u ∧ apexJ G u Q S x))) := by
  classical
  have apex (a b : Fin n) (ha : atO t a = atO t u) :
      (¬ (K.Adj a b ↔ G.Adj (apexSw t S a) (apexSw t S b))) ↔ apexJ G u Q S b := by
    rw [apexDiscrepancy ht hg hq tw, apexMatchLeft ht hg ha]
    simp [apexJ, ha, hi]
  have noJ (a : Fin n) (ha : atO t a = atO t u) : ¬ apexJ G u Q S a :=
    fun j => j.1.1 ha.symm
  have xor_form (A B C : Prop) (h : (¬ (A ↔ B)) ↔ C) : A ↔ ¬ (B ↔ C) := by tauto
  apply xor_form
  by_cases hx : atO t x = atO t u
  · simpa only [hx, true_and, noJ x hx, and_false, or_false] using apex x y hx
  by_cases hy : atO t y = atO t u
  · simpa only [hx, false_and, false_or, hy, true_and, K.adj_comm y x,
      G.adj_comm (apexSw t S y) (apexSw t S x)] using apex y x hy
  simp [hx, hy, apexInterior ht e he x y hx hy]

lemma apexParityStar (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hq : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (tw : Tw (G := G) (K := K) Q)
    (hi : atO t u ∉ S)
    (e : K.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _))
    (he : ∀ x, (e x).val = apexSw t S x.val) (x y : Fin n) :
    (¬ (Q (atO t x) (atO t y) ↔ (apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S)))) ↔
      ((atO t x = atO t u ∧ apexJ G u Q S y) ∨ (atO t y = atO t u ∧ apexJ G u Q S x)) := by
  classical
  have recover (A B C : Prop) (h : A ↔ ¬ (B ↔ C)) : (¬ (A ↔ B)) ↔ C := by tauto
  have h := (apexDiscrepancy ht hg hq tw S x y).symm.trans
    (recover _ _ _ (apexFull ht hg hq tw hi e he x y))
  have factor (M D C : Prop) (s : C → M) :
      (¬ (C ↔ M ∧ D)) ↔ M ∧ ¬ (C ↔ D) := by
    by_cases hm : M
    · simp [hm]
    · simp [hm, mt s hm]
  exact (factor _ _ _ (hq x y)).trans h

lemma apexAttachment (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (hq : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) (tw : Tw (G := G) (K := K) Q)
    (hi : atO t u ∉ S)
    (e g : K.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _))
    (he : ∀ x, (e x).val = apexSw t S x.val)
    (k : G.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _))
    (hkg : ∀ x, k (g x) = e x) (ha : ∀ x, G.Adj (t u) (g x).val ↔ K.Adj (t u) x.val)
    (x : V (U t (atO t u))) :
    G.Adj (t u) (k.symm x).val ↔ ¬ (G.Adj (t u) x.val ↔ apexJ G u Q S x.val) := by
  classical
  obtain ⟨z, rfl⟩ := e.surjective x
  have kg : k.symm (e z) = g z := by rw [← hkg, RelIso.symm_apply_apply]
  rw [kg, ha, he]
  have hx := (memU ht).1 z.property
  have hs : apexSw t S (t u) = t u := by simp [apexSw, ot ht, hi]
  simpa only [ot ht, hs, hx, true_and, false_and, or_false, apexJSw ht] using
    apexFull ht hg hq tw hi e he (t u) z.val

end Recon.Checked.L_found_pinned_normal_form

open Recon.Checked.L_found_pinned_normal_form Recon.Checked.L_found_pair_deletion_descent

theorem Recon.Checked.L_found_pinned_normal_form : Recon.Statements.S_found_pinned_normal_form := by
  classical
  intro n G K _ t ht hg orb Ω atO' block' matching Q hsym hmatch tw u hu i W X qa f p hpin
  have hk (x y) : K.Adj (t x) (t y) ↔ K.Adj x y := by
    have H := tw (t x) (t y)
    change ((Q (atO t (t x)) (atO t (t y)) → _) ∧ (¬ Q (atO t (t x)) (atO t (t y)) → _)) at H
    rw [ot ht, ot ht] at H
    by_cases h : Q (atO t x) (atO t y)
    · exact (H.1 h).trans ((hg x (t y)).trans ((tw x y).1 h).symm)
    · exact (H.2 h).trans ((hg x y).trans ((tw x y).2 h).symm)
  obtain ⟨g, gp, ga⟩ := pinRestrict ht hu f hpin
  have hi : i.val.card = 2 := Finset.card_pair hu.symm
  obtain ⟨k, hodd, hinv, horb⟩ := orbitCorrection ht hg hk (Q := Q) tw hi qa g oddCorrection
  let e := g.trans k
  obtain ⟨S, hS, hsw⟩ := swapSet ht e horb
  let sw := fun y : Fin n => if atO t y ∈ S then t y else y
  have eVal (x : V W) : (e x).val = sw x.val := hsw x
  have hiS : atO t u ∉ S := fun h => (hS i h).1 rfl
  have invSw : Function.Involutive sw := by
    intro x
    by_cases h : atO t x ∈ S <;> simp only [sw, h, ot ht, ht x, ite_true, ite_false]
  refine ⟨S, k, hS, hodd, ?_, ?_, ?_, ?_, invSw, ?_⟩
  · intro x y heq
    have h : aut ht G hg W (invU ht i) (k x) = y := Subtype.ext heq
    exact congrArg Subtype.val ((congrArg k h.symm).trans (hinv x))
  · exact apexCut ht hg hmatch tw e (S := S) eVal
  · exact apexAttachment ht hg hmatch tw hiS e g eVal k (fun _ => rfl) ga
  · intro x y h
    have he : k (g x) = y := Subtype.ext ((eVal x).trans h)
    exact (gp x).symm.trans (congrArg Subtype.val (by rw [← he, RelIso.symm_apply_apply] : g x = k.symm y))
  · exact apexFull ht hg hmatch tw hiS e eVal
