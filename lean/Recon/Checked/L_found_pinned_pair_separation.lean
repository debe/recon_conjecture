import Mathlib
import Recon.Checked.L_found_intertwining_card_extension
import Recon.Checked.L_found_matching_twist_iso_cut
import Recon.Statements.S_found_pinned_pair_separation
import Recon.Statements.S_found_pinned_pair_separation

namespace Recon.Checked.L_found_pinned_pair_separation

private lemma sepProjector_apply {X : Type*} [Fintype X] [DecidableEq X]
    (t : Equiv.Perm X) (v : X → ℚ) (x : X) :
    Matrix.mulVec (fun i j : X => (((if i = j then 1 else 0) +
      (if t i = j then 1 else 0)) / 2 : ℚ)) v x = (v x + v (t x)) / 2 := by
  unfold Matrix.mulVec dotProduct
  simp_rw [div_mul_eq_mul_div, add_mul, add_div]
  simp [ite_mul, Finset.sum_add_distrib, ← Finset.sum_div]

lemma sepTransport {X : Type*} [Fintype X] [DecidableEq X]
    (t g : Equiv.Perm X) (ht : Function.Involutive t) (A D : Matrix X X ℚ)
    (hA : ∀ v : X → ℚ, (∀ x, v (t x) = v x) →
      (∀ x, (A.mulVec v) (t x) = A.mulVec v x) ∧ (A.submatrix g g).mulVec v = A.mulVec v)
    (hD : ∀ v : X → ℚ, (∀ x, v (t x) = v x) →
      (∀ x, (D.mulVec v) (t x) = D.mulVec v x) ∧ (D.submatrix g g).mulVec v = D.mulVec v)
    (hP : (fun x y : X => (((if x = y then 1 else 0) + (if t x = y then 1 else 0)) / 2 : ℚ)) ∈
      Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ))) : ∀ x, g (t x) = t (g x) := by
  let good := fun B : Matrix X X ℚ => ∀ v : X → ℚ, (∀ x, v (t x) = v x) →
    (∀ x, (B.mulVec v) (t x) = B.mulVec v x) ∧ (B.submatrix g g).mulVec v = B.mulVec v
  have hall (B : Matrix X X ℚ) (hB : B ∈ Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ))) : good B := by
    induction hB using Algebra.adjoin_induction with
    | mem B h => rcases h with rfl | h <;> first | exact hA | exact Set.mem_singleton_iff.mp h ▸ hD
    | algebraMap r =>
      intro v hv
      have he := (Matrix.reindexAlgEquiv ℚ ℚ g.symm).commutes r
      change (Matrix.submatrix (algebraMap ℚ (Matrix X X ℚ) r) g g) = _ at he
      rw [he, Algebra.algebraMap_eq_smul_one]
      simp [Matrix.smul_mulVec, hv]
    | add B C _ _ hb hc =>
      intro v hv
      obtain ⟨hb₁,hb₂⟩ := hb v hv
      obtain ⟨hc₁,hc₂⟩ := hc v hv
      simp [Matrix.submatrix_add, Matrix.add_mulVec, hb₁, hc₁, hb₂, hc₂]
    | mul B C _ _ hb hc =>
      intro v hv
      obtain ⟨hc₁,hc₂⟩ := hc v hv
      obtain ⟨hb₁,hb₂⟩ := hb (C.mulVec v) hc₁
      rw [Matrix.submatrix_mul B C g g g g.bijective]
      simpa only [← Matrix.mulVec_mulVec, hc₂] using And.intro hb₁ hb₂
  have orbit (x : X) : t (g x) = g x ∨ t (g x) = g (t x) := by
    let v := fun y : X => if y = x ∨ y = t x then (1 : ℚ) else 0
    have hv (y : X) : v (t y) = v y := by
      have : t y = x ↔ y = t x := ⟨fun h => by rw [← h, ht], fun h => by rw [h, ht]⟩
      simp only [v, this, EmbeddingLike.apply_eq_iff_eq, or_comm]
    let P : Matrix X X ℚ := fun i j => ((if i = j then 1 else 0) + (if t i = j then 1 else 0)) / 2
    have he := congrFun ((Matrix.submatrix_mulVec_equiv P v g g).symm.trans ((hall P hP v hv).2)) x
    change P.mulVec (v ∘ g.symm) (g x) = P.mulVec v x at he
    dsimp only [P] at he
    rw [sepProjector_apply, sepProjector_apply, hv] at he
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
    by_contra! h
    have hn₁ : g.symm (t (g x)) ≠ x := fun e => h.1 (g.symm_apply_eq.mp e)
    have hn₂ : g.symm (t (g x)) ≠ t x := fun e => h.2 (g.symm_apply_eq.mp e)
    norm_num [v, hn₁, hn₂] at he
  let F : Set X := {x | t x = x}
  have hf : Set.MapsTo g F F := by
    intro x hx
    change t x = x at hx
    change t (g x) = g x
    simpa [hx] using orbit x
  have hs := ((F.toFinite.injOn_iff_bijOn_of_mapsTo hf).mp g.injective.injOn).surjOn
  intro x
  rcases orbit x with h | h
  · obtain ⟨y, hy, he⟩ := hs (show g x ∈ F from h)
    obtain rfl := g.injective he
    rw [show t y = y from hy, h]
  · exact h.symm

end Recon.Checked.L_found_pinned_pair_separation

namespace Recon.Checked.L_found_pinned_pair_separation

open SimpleGraph

private lemma sepTransportRows {X : Type*} [Fintype X] [DecidableEq X]
    (t g : Equiv.Perm X) (ht : Function.Involutive t) (A : Matrix X X ℚ)
    (htA : ∀ x y, A (t x) (t y) = A x y)
    (s : X → Equiv.Perm X) (hs : ∀ x y, s x y = y ∨ s x y = t y)
    (hgA : ∀ x y, A (g x) (g y) = A x (s x y)) :
    let D := Matrix.diagonal (fun x => ∑ y, A x y)
    (fun x y : X => (((if x = y then 1 else 0) + (if t x = y then 1 else 0)) / 2 : ℚ)) ∈
      Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ)) → ∀ x, g (t x) = t (g x) := by
  intro D hP
  have hA (v : X → ℚ) (hv : ∀ x, v (t x) = v x) :
      (∀ x, A.mulVec v (t x) = A.mulVec v x) ∧ (A.submatrix g g).mulVec v = A.mulVec v := by
    constructor
    · intro x
      change (∑ y, A (t x) y * v y) = ∑ y, A x y * v y
      rw [← Equiv.sum_comp t (fun y => A (t x) y * v y)]
      simp only [htA, hv]
    · funext x
      change (∑ y, A (g x) (g y) * v y) = ∑ y, A x y * v y
      rw [← Equiv.sum_comp (s x) (fun y => A x y * v y)]
      apply Finset.sum_congr rfl
      intro y _
      rw [hgA]
      rcases hs x y with h | h <;> simp only [h, hv]
  let d := fun x => ∑ y, A x y
  have hd₁ (x) : d (t x) = d x := by
    simpa [d, Matrix.mulVec, dotProduct] using (hA (fun _ => 1) (fun _ => rfl)).1 x
  have hd₂ (x) : d (g x) = d x := by
    change (∑ y, A (g x) y) = ∑ y, A x y
    rw [← Equiv.sum_comp g (fun y => A (g x) y)]
    simp only [hgA]
    exact Equiv.sum_comp (s x) (A x)
  apply sepTransport t g ht A D hA _ hP
  intro v hv
  change (∀ x, (Matrix.diagonal d).mulVec v (t x) = (Matrix.diagonal d).mulVec v x) ∧ _
  constructor
  · simp only [Matrix.mulVec_diagonal, hd₁, hv, implies_true]
  · change ((Matrix.diagonal d).submatrix g g).mulVec v = (Matrix.diagonal d).mulVec v
    funext x
    simp only [Matrix.submatrix_diagonal_equiv, Matrix.mulVec_diagonal, Function.comp_apply, hd₂]

lemma comm_of_projector {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) :
    let rep := fun x : Fin n => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    ∀ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet →
    let B := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
    let K := (G \ B) ⊔ (B \ G)
    ∀ u : Fin n, τ u ≠ u → ∀ f : Recon.card K u ≃g Recon.card G u,
    let p := fun y : Fin n => if h : y = u then u else (f ⟨y,h⟩).val
    p (τ u) = τ u →
    let X := {x : Fin n // x ≠ u ∧ x ≠ τ u}
    let A : Matrix X X ℚ := fun x y => if G.Adj x.val y.val then 1 else 0
    let D := Matrix.diagonal (fun x : X => ∑ y : X, A x y)
    let P : Matrix X X ℚ := fun x y => ((if x = y then 1 else 0) + (if τ x.val = y.val then 1 else 0)) / 2
    P ∈ Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ)) →
      ∀ y, K.Adj (τ u) y → y ≠ u → p (τ y) = τ (p y) := by
  classical
  intro rep M Q hQ B K u hu f p hpin X A D P hP
  change ∀ y, τ (τ y) = y at ht
  have rt (y) : rep (τ y) = rep y := by simp only [rep, ht, min_comm (τ y) y]
  have bt (x y) : B.Adj x (τ y) ↔ B.Adj x y := by simp only [B, comap_adj, rt]
  let diff := fun x y => ¬ (G.Adj x y ↔ G.Adj x (τ y))
  have cross (x y) : G.Adj (τ x) y ↔ G.Adj x (τ y) := by simpa only [ht] using ha x (τ y)
  have ds (x y) : diff x y ↔ diff y x := by
    change (¬ (_ ↔ _)) ↔ ¬ (_ ↔ _)
    rw [adj_comm (u := y) (v := x), adj_comm (u := y) (v := τ x), cross]
  have dl (x y) : diff (τ x) y ↔ diff x y := by simp only [diff, ha, cross]; tauto
  have dr (x y) : diff x (τ y) ↔ diff x y := by simp only [diff, ht]; tauto
  have dc (x y) : diff (rep x) (rep y) ↔ diff x y := by
    change diff (min x (τ x)) (min y (τ y)) ↔ _
    rcases le_total x (τ x) with hx | hx <;> rcases le_total y (τ y) with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy, dl, dr, iff_self]
  have bd (x y) (h : B.Adj x y) : diff x y := by
    have hm : M.Adj (rep x) (rep y) := hQ h.1
    apply (dc x y).mp
    rcases hm.2 with hm | hm
    · exact hm.2.2
    · exact (ds _ _).mpr hm.2.2
  let tx (x : X) : X := ⟨τ x.val, fun h => x.property.2 ((ht x.val).symm.trans (congrArg τ h)),
    fun h => x.property.1 (τ.injective h)⟩
  have txi : Function.Involutive tx := fun x => Subtype.ext (ht x.val)
  let t : Equiv.Perm X := ⟨tx,tx,txi,txi⟩
  have fpin : (f ⟨τ u,hu⟩).val = τ u := by simpa only [p, dite_eq_right hu] using hpin
  let cx (x : X) : ({u}ᶜ : Set (Fin n)) := ⟨x.val,x.property.1⟩
  let gx (x : X) : X := ⟨(f (cx x)).val, (f (cx x)).property, fun h =>
    x.property.2 (congrArg Subtype.val (f.injective (Subtype.ext (h.trans fpin.symm))))⟩
  have gi : Function.Injective gx := by
    intro x y he
    have hv := congrArg (fun z : X => z.val) he
    have h : cx x = cx y := f.injective (Subtype.ext hv)
    exact Subtype.ext (congrArg (fun z : ({u}ᶜ : Set (Fin n)) => z.val) h)
  let g : Equiv.Perm X := Equiv.ofBijective gx ⟨gi, Finite.surjective_of_injective gi⟩
  have gp (x : X) : (g x).val = p x.val := by
    change (f (cx x)).val = _
    simp only [p, dite_eq_right x.property.1, cx]
  let sw (x y : X) := if B.Adj x.val y.val then t y else y
  have swi (x) : Function.Involutive (sw x) := by
    intro y
    have hb : B.Adj x.val (t y).val ↔ B.Adj x.val y.val := bt _ _
    by_cases h : B.Adj x.val y.val <;> simp only [sw, h, hb, ite_true, ite_false, show t (t y) = y from txi y]
  let s (x : X) : Equiv.Perm X := ⟨sw x,sw x,swi x,swi x⟩
  have hs (x y : X) : s x y = y ∨ s x y = t y := by
    change sw x y = y ∨ sw x y = t y
    by_cases h : B.Adj x.val y.val <;> simp [sw,h]
  have hg (x y : X) : G.Adj (g x).val (g y).val ↔ G.Adj x.val (s x y).val := by
    have hf : G.Adj (g x).val (g y).val ↔ K.Adj x.val y.val := f.map_rel_iff (a := cx x) (b := cx y)
    rw [hf]
    change ((G.Adj x.val y.val ∧ ¬ B.Adj x.val y.val) ∨ (B.Adj x.val y.val ∧ ¬ G.Adj x.val y.val)) ↔
      G.Adj x.val (if B.Adj x.val y.val then t y else y).val
    by_cases h : B.Adj x.val y.val
    · have h' := bd _ _ h
      change ¬ (G.Adj x.val y.val ↔ G.Adj x.val (t y).val) at h'
      simp only [h, ite_true, not_true_eq_false, and_false, true_and, false_or]; tauto
    · simp [h]
  have hpt : (fun x y : X => (((if x = y then 1 else 0) + (if t x = y then 1 else 0)) / 2 : ℚ)) = P := by
    funext x y
    have h : t x = y ↔ τ x.val = y.val := Subtype.ext_iff
    simp only [P, h]
  have comm := sepTransportRows t g txi A
    (fun x y => by change (if G.Adj (τ x.val) (τ y.val) then _ else _) = _; simp only [A, ha])
    s hs (fun x y => by simp only [A, hg]) (hpt.symm ▸ hP)
  intro y hy hyu
  let x : X := ⟨y,hyu,hy.ne.symm⟩
  have he := congrArg Subtype.val (comm x)
  change (g (t x)).val = τ (g x).val at he
  rw [gp, gp] at he
  exact he

end Recon.Checked.L_found_pinned_pair_separation

namespace Recon.Checked.L_found_pinned_pair_separation

open SimpleGraph

lemma extension_of_comm {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
    (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (Q : Finset (Sym2 (Fin n))) :
    let rep := fun x : Fin n => min x (τ x)
    let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
    let K := (G \ D) ⊔ (D \ G)
    ∀ u : Fin n, τ u ≠ u → ∀ f : Recon.card K u ≃g Recon.card G u,
    let p := fun y : Fin n => if h : y = u then u else (f ⟨y,h⟩).val
    p (τ u) = τ u → (∀ y, K.Adj (τ u) y → y ≠ u → p (τ y) = τ (p y)) →
      ∃ e : K ≃g G, ∀ x, e x = p x := by
  intro rep D K u hu f p hpin hcomm
  have hr (x : Fin n) : rep (τ x) = rep x := by
    change min (τ x) (τ (τ x)) = min x (τ x)
    rw [ht, min_comm]
  have hd (x y : Fin n) : D.Adj (τ x) (τ y) ↔ D.Adj x y := by
    simp only [D, comap_adj, hr]
  let t : K ≃g K := {
    toEquiv := τ
    map_rel_iff' := by
      intro x y
      change K.Adj (τ x) (τ y) ↔ K.Adj x y
      simp only [K, sup_adj, sdiff_adj, ha, hd] }
  have hinner : ¬ D.Adj u (τ u) := by
    rw [show D.Adj u (τ u) ↔ (fromEdgeSet (Q : Set _)).Adj (rep u) (rep u) by
      simp only [D, comap_adj, hr]]
    exact fun h => h.ne rfl
  have hpair : K.Adj u (τ u) ↔ G.Adj u (τ u) := by
    simp [K, hinner]
  exact ((Recon.Checked.L_found_intertwining_card_extension n K G).1 t ht ha u f hu hpin hpair).1
    (fun y hy => hcomm y hy.1 hy.2)

lemma cut_of_extension {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) :
    let rep := fun x : Fin n => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    let twist := fun Q : Finset (Sym2 (Fin n)) =>
      let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
      (G \ D) ⊔ (D \ G)
    let cut := fun S : Finset (Fin n) =>
      (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset
    ∀ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet → ∀ {p : Fin n → Fin n},
    (∀ v : Fin n → ℝ, (∀ x, v (τ x) = v x) → v ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0))) →
    (∃ e : twist Q ≃g G, ∀ x, e x = p x) → ∃ S : Finset (Fin n), Q = cut S := by
  intro rep M twist cut Q hQ p hspan ⟨e, _⟩
  obtain ⟨S, hcut, _⟩ := Recon.Checked.L_found_matching_twist_iso_cut n G τ ht ha hspan Q hQ e
  exact ⟨S, hcut⟩

end Recon.Checked.L_found_pinned_pair_separation

namespace Recon.Checked.L_found_pinned_pair_separation

lemma rational_projector_mem {X : Type*} [Fintype X] [DecidableEq X]
    (A D P : Matrix X X ℚ) (m : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i j, (P i j : ℝ) = ∑ k ∈ Finset.range m, c k * ((A ^ k) i j : ℚ)) :
    P ∈ Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ)) := by
  classical
  let B := Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ))
  change P ∈ B.toSubmodule
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  have exp (Y : Matrix X X ℚ) : (f Y : ℝ) = ∑ i, ∑ j, (Y i j : ℝ) * (f (Matrix.single i j 1) : ℝ) := by
    have h : Y = ∑ i, ∑ j, Y i j • Matrix.single i j (1 : ℚ) := by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single Y
    conv_lhs => rw [h]
    simp only [map_sum, map_smul, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
  have hz (k : ℕ) : f (A ^ k) = 0 := hker (B.pow_mem (Algebra.subset_adjoin (by simp)) k)
  apply hf
  apply Rat.cast_injective (α := ℝ)
  rw [exp]; simp only [Rat.cast_zero]
  simp_rw [hc, Finset.sum_mul, mul_assoc]
  calc
    _ = ∑ k ∈ Finset.range m, c k * (∑ i, ∑ j, ((A ^ k) i j : ℝ) * (f (Matrix.single i j 1) : ℝ)) := by
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
    _ = 0 := by simp_rw [← exp, hz]; simp

end Recon.Checked.L_found_pinned_pair_separation

namespace Recon.Checked.L_found_pinned_pair_separation

private def signedEigen {X : Type*} [Fintype X] (A : Matrix X X ℝ) (t : Equiv.Perm X)
    (s r : ℝ) : Prop := ∃ v : X → ℝ, v ≠ 0 ∧ (∀ x, v (t x) = s * v x) ∧ A.mulVec v = r • v

private lemma splitEigen {X : Type*} [Fintype X] (A : Matrix X X ℝ) (t : Equiv.Perm X)
    (ht : Function.Involutive t) (ha : A.submatrix t t = A) (r : ℝ)
    (hsep : ¬ (signedEigen A t 1 r ∧ signedEigen A t (-1) r))
    (v : X → ℝ) (hv : A.mulVec v = r • v) [Decidable (signedEigen A t 1 r)] :
    ∀ x, (v x + v (t x)) / 2 = (if signedEigen A t 1 r then (1 : ℝ) else 0) * v x := by
  classical
  let w := v ∘ t
  have hw : A.mulVec w = r • w := by
    have he := Matrix.submatrix_mulVec_equiv A w t t
    rw [ha] at he
    have hc : w ∘ t.symm = v := funext fun x => by simp [w]
    rw [hc, hv] at he
    exact he
  by_cases hp : signedEigen A t 1 r
  · have hm : v - w = 0 := by
      by_contra hn
      refine hsep ⟨hp, v - w, hn, ?_, ?_⟩
      · intro x
        simp [w, ht x, neg_sub]
      · rw [Matrix.mulVec_sub, hv, hw, smul_sub]
    intro x
    have he := congrFun hm x
    change v x - v (t x) = 0 at he
    simp only [hp, ↓reduceIte, one_mul]
    linarith
  · have hm : v + w = 0 := by
      by_contra hn
      refine hp ⟨v + w, hn, ?_, ?_⟩
      · intro x
        simp [w, ht x, add_comm]
      · rw [Matrix.mulVec_add, hv, hw, smul_add]
    intro x
    have he := congrFun hm x
    change v x + v (t x) = 0 at he
    simp [he, hp]

private lemma polynomialAction {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (v : X → ℝ) (r : ℝ) (hv : A.mulVec v = r • v)
    (p : Polynomial ℝ) :
    (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • A ^ k).mulVec v = p.eval r • v := by
  have hk (k : ℕ) : (A ^ k).mulVec v = r ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  rw [Matrix.sum_mulVec, Polynomial.eval_eq_sum_range, Finset.sum_smul]
  simp only [Matrix.smul_mulVec, hk, smul_smul]

private lemma spectralProjector {X : Type*} [Fintype X] [DecidableEq X]
    (A D : Matrix X X ℚ) (t : Equiv.Perm X) (ht : Function.Involutive t)
    (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, A (t i) (t j) = A i j)
    (hsep : ∀ r, ¬ (signedEigen (A.map (Rat.castHom ℝ)) t 1 r ∧
      signedEigen (A.map (Rat.castHom ℝ)) t (-1) r)) :
    (fun i j : X => (((if i = j then 1 else 0) + (if t i = j then 1 else 0)) / 2 : ℚ)) ∈
      Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ)) := by
  classical
  let B := A.map (Rat.castHom ℝ)
  have hb : B.IsHermitian := by
    ext i j
    simp only [B, Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial, hs j i]
  have hbt : B.submatrix t t = B := by ext i j; simp [B, ha]
  let val := fun r : ℝ => if signedEigen B t 1 r then (1 : ℝ) else 0
  let nodes := Finset.univ.image hb.eigenvalues
  let p := Lagrange.interpolate nodes id val
  have interp (i : X) : p.eval (hb.eigenvalues i) = val (hb.eigenvalues i) :=
    Lagrange.eval_interpolate_at_node (v := id) val (fun _ _ _ _ h => h)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let P : Matrix X X ℝ := fun i j => ((if i = j then 1 else 0) + (if t i = j then 1 else 0)) / 2
  have act (v : X → ℝ) (x : X) : P.mulVec v x = (v x + v (t x)) / 2 := by
    unfold Matrix.mulVec dotProduct P
    simp_rw [div_mul_eq_mul_div, add_mul, add_div]
    simp [ite_mul, Finset.sum_add_distrib, ← Finset.sum_div]
  have he : P = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • B ^ k := by
    apply Matrix.toEuclideanLin.injective <| hb.eigenvectorBasis.toBasis.ext fun i => ?_
    let v : X → ℝ := ⇑(hb.eigenvectorBasis i)
    have hv : B.mulVec v = hb.eigenvalues i • v := hb.mulVec_eigenvectorBasis i
    apply PiLp.ext fun x => ?_
    change P.mulVec v x = (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • B ^ k).mulVec v x
    rw [act, polynomialAction B v _ hv, interp]
    exact splitEigen B t ht hbt _ (hsep _) v hv x
  apply rational_projector_mem A D _ (p.natDegree + 1) p.coeff
  intro i j
  have hij := congrFun (congrFun he i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B, ← Matrix.map_pow, Matrix.map_apply] at hij
  convert hij using 1 <;> first | rfl | simp [P, apply_ite Rat.cast]

lemma pair_spectral_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (u : Fin n) :
    let X := {x : Fin n // x ≠ u ∧ x ≠ τ u}
    let A : Matrix X X ℚ := fun x y => if G.Adj x.val y.val then 1 else 0
    let D := Matrix.diagonal (fun x : X => ∑ y : X, A x y)
    let P : Matrix X X ℚ := fun x y => ((if x = y then 1 else 0) + (if τ x.val = y.val then 1 else 0)) / 2
    let eigen := fun (sign : ℝ) (r : ℝ) => ∃ v : X → ℝ, v ≠ 0 ∧
      (∀ x y : X, τ x.val = y.val → v y = sign * v x) ∧
      (∀ x : X, ∑ y : X, (A x y : ℝ) * v y = r * v x)
    (∀ r : ℝ, ¬ (eigen 1 r ∧ eigen (-1) r)) → P ∈ Algebra.adjoin ℚ ({A,D} : Set (Matrix X X ℚ)) := by
  intro X A D P eigen hsep
  let tFun (x : X) : X := ⟨τ x.val, fun e => x.property.2 ((ht x.val).symm.trans (congrArg τ e)),
    fun e => x.property.1 (τ.injective e)⟩
  have htf : Function.Involutive tFun := fun x => Subtype.ext (ht x.val)
  let t : Equiv.Perm X := ⟨tFun, tFun, htf, htf⟩
  have liftEigen (s r : ℝ) : signedEigen (A.map (Rat.castHom ℝ)) t s r → eigen s r := by
    rintro ⟨v, hn, hv, he⟩
    refine ⟨v, hn, fun x y h => ?_, fun x => congrFun he x⟩
    rw [← (show t x = y from Subtype.ext h)]
    exact hv x
  have h := spectralProjector A D t htf (fun x y => by simp [A, G.adj_comm])
    (fun x y => by change (if G.Adj (τ x.val) (τ y.val) then _ else _) = _; simp [A, ha])
    (fun r ⟨hp, hm⟩ => hsep r ⟨liftEigen _ _ hp, liftEigen _ _ hm⟩)
  have he (x y : X) : t x = y ↔ τ x.val = y.val := Subtype.ext_iff
  have hP : P = (fun i j : X => (((if i = j then 1 else 0) +
    (if t i = j then 1 else 0)) / 2 : ℚ)) := by ext i j; simp only [P, he]
  rw [hP]
  exact h

end Recon.Checked.L_found_pinned_pair_separation
theorem Recon.Checked.L_found_pinned_pair_separation : Recon.Statements.S_found_pinned_pair_separation := by
  open Recon.Checked.L_found_pinned_pair_separation in
  classical
  intro n G _ τ ht ha rep M twist cut Q hQ K u hu f p hpin X A D P comm extn eigen
  exact ⟨extension_of_comm G τ ht ha Q u hu f hpin, comm_of_projector G τ ht ha Q hQ u hu f hpin, pair_spectral_mem G τ ht ha u, cut_of_extension G τ ht ha Q hQ (p := p)⟩
