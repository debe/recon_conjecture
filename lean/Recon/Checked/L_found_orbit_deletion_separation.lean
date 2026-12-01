import Mathlib
import Recon.Statements.S_found_orbit_deletion_separation
namespace Recon.Checked.L_found_orbit_deletion_separation

lemma missing_weight {ι : Type*} [Fintype ι] (m : ι → ℕ) (v w : ι)
    (e : {i // i ≠ v} ≃ {i // i ≠ w}) (h : ∀ i, m i.val = m (e i).val) : m v = m w := by
  classical
  have split (a : ι) : (∑ i, m i) = m a + ∑ i : {i // i ≠ a}, m i.val := by
    let E := Equiv.sumCompl (fun i => i = a)
    have he := E.sum_comp m
    rw [Fintype.sum_sum_type] at he
    simpa [E, Equiv.sumCompl] using he.symm
  have he := Fintype.sum_equiv e (fun i => m i.val) (fun i => m i.val) h
  have hv := split v
  have hw := split w
  omega

lemma orbit_sep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (walk : ℕ → Fin n → ℝ)
    (hspan : ∀ f : Fin n → ℝ, (∀ z, f (τ z) = f z) → f ∈ Submodule.span ℝ
      (Set.range walk ∪ Set.range (fun d : ℕ => fun z : Fin n => if G.degree z = d then (1 : ℝ) else 0)))
    (x y : Fin n) (hw : ∀ k, walk k x = walk k y) (hd : G.degree x = G.degree y) :
    ({x, τ x} : Finset (Fin n)) = {y, τ y} := by
  classical
  let orb := fun z : Fin n => ({z, τ z} : Finset (Fin n))
  have inv (z) : orb (τ z) = orb z := by simp [orb, ht z, Finset.pair_comm]
  let f := fun z => if orb z = orb x then (1 : ℝ) else 0
  let L : Submodule ℝ (Fin n → ℝ) := {
    carrier := {g | g x = g y}
    add_mem' := fun ha hb => congrArg₂ (· + ·) ha hb
    zero_mem' := rfl
    smul_mem' := fun c _ ha => congrArg (c * ·) ha }
  have le : Submodule.span ℝ (Set.range walk ∪ Set.range
      (fun d : ℕ => fun z : Fin n => if G.degree z = d then (1 : ℝ) else 0)) ≤ L := Submodule.span_le.mpr (by
    intro g hg
    rcases hg with ⟨k, rfl⟩ | ⟨d, rfl⟩
    · exact hw k
    · change (if G.degree x = d then (1 : ℝ) else 0) = _
      rw [hd])
  have eqv : f x = f y := le (hspan f (fun z => by simp [f, inv]))
  by_contra hn
  have hn' : orb y ≠ orb x := Ne.symm hn
  simp [f, hn'] at eqv


open Matrix

private theorem replacedDet {Ω R : Type*} [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (A : Matrix Ω Ω R) (hA : A.IsSymm) (x : Ω → R) (v w : Ω)
    (e : {i : Ω // i ≠ v} ≃ {i : Ω // i ≠ w})
    (ha : ∀ i j, A i.val j.val = A (e i).val (e j).val)
    (hx : ∀ i, A.mulVec x i.val = A.mulVec x (e i).val) :
    x v * A.det * x v = x w * A.det * x w := by
  let D (z : Ω) : Matrix Ω Ω R := (1 : Matrix Ω Ω R).updateRow z x
  let T (z : Ω) := D z * A * (D z)ᵀ
  have hD (z : Ω) : (D z).det = x z := by
    simpa [D] using (cramer_transpose_apply (1 : Matrix Ω Ω R) x z).symm
  have hvec : vecMul x A = A.mulVec x := by
    simpa only [hA.eq] using vecMul_transpose A x
  have hT (z i j : Ω) : T z i j =
      if j = z then (if i = z then dotProduct (A.mulVec x) x else A.mulVec x i)
      else (if i = z then A.mulVec x j else A i j) := by
    simp only [T, D, ← updateCol_transpose, transpose_one, updateRow_mul, one_mul, hvec,
      mul_updateCol, mul_one, updateRow_mulVec, updateCol_apply, updateRow_apply,
      Function.update_apply]
  let p := Equiv.optionSubtypeNe v
  let q := (e.optionCongr).trans (Equiv.optionSubtypeNe w)
  have heq : (T v).submatrix p p = (T w).submatrix q q := by
    ext i j
    cases i with
    | none =>
      cases j with
      | none => simp [submatrix_apply, p, q, hT]
      | some j => simpa [submatrix_apply, p, q, hT, j.property, (e j).property] using hx j
    | some i =>
      cases j with
      | none => simpa [submatrix_apply, p, q, hT, i.property, (e i).property] using hx i
      | some j => simpa [submatrix_apply, p, q, hT, i.property, j.property,
          (e i).property, (e j).property] using ha i j
  simpa only [det_submatrix_equiv_self, T, det_mul, det_transpose, hD] using congrArg det heq

theorem spectralWalkEq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Matrix Ω Ω ℝ) (hB : B.IsSymm) (m : Ω → ℝ) (hm : ∀ i, 0 < m i)
    (v w : Ω) (e : {i : Ω // i ≠ v} ≃ {i : Ω // i ≠ w})
    (hb : ∀ i j, B i.val j.val = B (e i).val (e j).val)
    (he : ∀ i, m i.val = m (e i).val) (hvw : m v = m w) (k : ℕ) :
    (B ^ k).mulVec m v = (B ^ k).mulVec m w := by
  let C := PowerSeries.C (R := ℝ)
  let X := PowerSeries.X (R := ℝ)
  let A : Matrix Ω Ω (PowerSeries ℝ) := 1 - X • C.mapMatrix B
  let x (i : Ω) : PowerSeries ℝ := PowerSeries.mk fun t => (B ^ t).mulVec m i
  have hAx : A.mulVec x = fun i => C (m i) := by
    rw [show A = 1 - X • C.mapMatrix B from rfl, sub_mulVec, one_mulVec, smul_mulVec]
    funext i
    apply sub_eq_iff_eq_add.mpr
    change x i = C (m i) + X * ((C.mapMatrix B).mulVec x i)
    ext t
    cases t with
    | zero => simp [x, X, C, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ t =>
      simp only [x, X, C, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
        Nat.succ_ne_zero, ite_false, zero_add, PowerSeries.coeff_succ_X_mul]
      rw [pow_succ', ← mulVec_mulVec]
      simp [mulVec, dotProduct, PowerSeries.coeff_C_mul]
  have hsym : A.IsSymm := by
    ext i j
    simp [A, Matrix.one_apply, eq_comm, hB.apply i j]
  have ha (i j : {i : Ω // i ≠ v}) : A i.val j.val = A (e i).val (e j).val := by
    have heq : (i.val = j.val) ↔ (e i).val = (e j).val :=
      ⟨fun h => congrArg Subtype.val (congrArg e (Subtype.ext h)),
       fun h => congrArg Subtype.val (e.injective (Subtype.ext h))⟩
    simp [A, Matrix.one_apply, hb i j, heq]
  have hdet : A.det ≠ 0 := by
    have hmap : PowerSeries.constantCoeff.mapMatrix A = (1 : Matrix Ω Ω ℝ) := by
      ext i j
      simp [A, X, Matrix.one_apply, apply_ite]
    intro h
    have H := PowerSeries.constantCoeff.map_det A
    simp [hmap, h] at H
  have H := replacedDet A hsym x v w e ha (fun i => by simp [hAx, he i])
  have H' : (x v - x w) * (x v + x w) * A.det = 0 := by
    linear_combination H
  rcases mul_eq_zero.mp ((mul_eq_zero.mp H').resolve_right hdet) with h | h
  · simpa [x] using congrArg (PowerSeries.coeff k) (sub_eq_zero.mp h)
  · have hh := congrArg PowerSeries.constantCoeff h
    have hmv := hm v
    simp [x, ← hvw] at hh
    linarith


variable {n : ℕ}

abbrev qOrbit (τ : Equiv.Perm (Fin n)) :=
  Set.range (fun x : Fin n => ({x, τ x} : Finset (Fin n)))

def qAt (τ : Equiv.Perm (Fin n)) (x : Fin n) : qOrbit τ := ⟨{x, τ x}, x, rfl⟩

lemma qAt_tau (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (x : Fin n) :
    qAt τ (τ x) = qAt τ x := by
  apply Subtype.ext
  change {τ x, τ (τ x)} = ({x, τ x} : Finset _)
  rw [ht, Finset.pair_comm]

lemma qAt_eq_iff (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ)
    (x : Fin n) (p : qOrbit τ) : qAt τ x = p ↔ x ∈ p.val := by
  constructor
  · rintro rfl
    simp [qAt]
  · obtain ⟨p, y, rfl⟩ := p
    change x ∈ ({y, τ y} : Finset _) → qAt τ x = qAt τ y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · rfl
    · exact qAt_tau τ ht y

noncomputable def qMass {τ : Equiv.Perm (Fin n)} (p : qOrbit τ) : ℝ :=
  Real.sqrt (p.val.card : ℝ)

lemma qMass_pos {τ : Equiv.Perm (Fin n)} (p : qOrbit τ) : 0 < qMass p := by
  obtain ⟨p, x, rfl⟩ := p
  apply Real.sqrt_pos_of_pos
  exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)

lemma qMass_sq {τ : Equiv.Perm (Fin n)} (p : qOrbit τ) : qMass p ^ 2 = p.val.card :=
  Real.sq_sqrt (Nat.cast_nonneg _)

def qBlock (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {τ : Equiv.Perm (Fin n)}
    (p q : qOrbit τ) : ℕ := ∑ x ∈ p.val, ∑ y ∈ q.val, (G.adjMatrix ℕ) x y

noncomputable def qMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) : Matrix (qOrbit τ) (qOrbit τ) ℝ :=
  fun p q => (qBlock G p q : ℝ) / (qMass p * qMass q)

lemma qBlock_comm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {τ : Equiv.Perm (Fin n)} (p q : qOrbit τ) : qBlock G p q = qBlock G q p := by
  unfold qBlock
  refine (Finset.sum_comm (s := p.val) (t := q.val) (f := fun x y => (G.adjMatrix ℕ) x y)).trans ?_
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => (G.isSymm_adjMatrix (α := ℕ)).apply y x

lemma qMatrix_symm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin n)) : (qMatrix G τ).IsSymm := by
  ext p q
  change (qBlock G q p : ℝ) / (qMass q * qMass p) = (qBlock G p q : ℝ) / (qMass p * qMass q)
  rw [mul_comm (qMass q), qBlock_comm G q p]

lemma qMatrix_delete (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {τ : Equiv.Perm (Fin n)} {v w : qOrbit τ}
    (e : {p : qOrbit τ // p ≠ v} ≃ {p : qOrbit τ // p ≠ w})
    (hs : ∀ p, p.val.val.card = (e p).val.val.card)
    (hb : ∀ p q, qBlock G p.val q.val = qBlock G (e p).val (e q).val)
    (p q : {p : qOrbit τ // p ≠ v}) :
    qMatrix G τ p.val q.val = qMatrix G τ (e p).val (e q).val := by
  simp only [qMatrix, qMass, hb, hs]

lemma qRow_tau (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {τ : Equiv.Perm (Fin n)} (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (x : Fin n) (q : qOrbit τ) :
    (∑ y ∈ q.val, (G.adjMatrix ℕ) (τ x) y) = ∑ y ∈ q.val, (G.adjMatrix ℕ) x y := by
  obtain ⟨q, y, rfl⟩ := q
  have hp (s t : Fin n) : (G.adjMatrix ℕ) (τ s) (τ t) = (G.adjMatrix ℕ) s t := by
    simp only [SimpleGraph.adjMatrix_apply, ha]
  change (∑ z ∈ ({y, τ y} : Finset _), _) = ∑ z ∈ ({y, τ y} : Finset _), _
  by_cases hy : y = τ y
  · simpa only [← hy, Finset.pair_eq_singleton, Finset.sum_singleton] using hp x y
  · simp only [Finset.sum_pair hy]
    have hp' := hp x (τ y)
    rw [ht] at hp'
    rw [hp', hp, add_comm]

lemma qBlock_at (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {τ : Equiv.Perm (Fin n)} (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (x : Fin n) (q : qOrbit τ) :
    qBlock G (qAt τ x) q = (qAt τ x).val.card * ∑ y ∈ q.val, (G.adjMatrix ℕ) x y := by
  unfold qBlock
  rw [← Finset.sum_const_nat]
  intro z hz
  change z ∈ ({x, τ x} : Finset _) at hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · rfl
  · obtain rfl := Finset.mem_singleton.mp hz
    exact qRow_tau G ht ha x q

lemma qSum_partition {τ : Equiv.Perm (Fin n)} (ht : Function.Involutive τ)
    (f : Fin n → ℝ) : ∑ x, f x = ∑ q : qOrbit τ, ∑ x ∈ q.val, f x := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (qAt τ) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, qAt_eq_iff τ ht]

lemma qMulVec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {τ : Equiv.Perm (Fin n)} (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (f : qOrbit τ → ℝ) (x : Fin n) :
    (G.adjMatrix ℝ).mulVec (fun y => f (qAt τ y) / qMass (qAt τ y)) x =
      (qMatrix G τ).mulVec f (qAt τ x) / qMass (qAt τ x) := by
  change (∑ y, (G.adjMatrix ℝ) x y * _) = (∑ q, qMatrix G τ (qAt τ x) q * _) / _
  rw [qSum_partition ht, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  calc
    _ = ∑ y ∈ q.val, (G.adjMatrix ℝ) x y * (f q / qMass q) :=
      Finset.sum_congr rfl fun y hy => by rw [(qAt_eq_iff τ ht y q).mpr hy]
    _ = (∑ y ∈ q.val, (G.adjMatrix ℕ) x y : ℕ) * (f q / qMass q) := by
      rw [← Finset.sum_mul, Nat.cast_sum]
      simp only [SimpleGraph.adjMatrix_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = _ := by
      rw [qMatrix, qBlock_at G ht ha, Nat.cast_mul, ← qMass_sq]
      field_simp [ne_of_gt (qMass_pos q), ne_of_gt (qMass_pos (qAt τ x))]

lemma qWalk (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {τ : Equiv.Perm (Fin n)} (ht : Function.Involutive τ)
    (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (k : ℕ) (x : Fin n) :
    ((G.adjMatrix ℝ) ^ k).mulVec (fun _ => (1 : ℝ)) x =
      ((qMatrix G τ) ^ k).mulVec qMass (qAt τ x) / qMass (qAt τ x) := by
  induction k generalizing x with
  | zero => simp [ne_of_gt (qMass_pos (qAt τ x))]
  | succ k ih =>
    rw [pow_succ', pow_succ' (qMatrix G τ), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [funext ih]
    exact qMulVec G ht ha _ x

end Recon.Checked.L_found_orbit_deletion_separation
theorem Recon.Checked.L_found_orbit_deletion_separation : Recon.Statements.S_found_orbit_deletion_separation := by
  open Recon.Checked.L_found_orbit_deletion_separation in
  classical
  intro n G _ τ ht ha
  dsimp only
  intro hspan v w e hs hb
  change qOrbit τ at v w
  have hwgt := missing_weight (fun p : qOrbit τ => p.val.card) v w e hs
  have hm : qMass v = qMass w := by simp only [qMass, hwgt]
  have he : ∀ i, qMass i.val = qMass (e i).val := fun i => by simp only [qMass, hs i]
  have h := spectralWalkEq (qMatrix G τ) (qMatrix_symm G τ) qMass qMass_pos v w e
    (qMatrix_delete G e hs hb) he hm
  obtain ⟨x, hx⟩ := v.property
  obtain ⟨y, hy⟩ := w.property
  have ex : qAt τ x = v := Subtype.ext hx
  have ey : qAt τ y = w := Subtype.ext hy
  have walkEq (k : ℕ) : ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ)) x =
      ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ)) y := by
    rw [qWalk G ht ha, qWalk G ht ha, ex, ey, h k, hm]
  have d := walkEq 1
  simp only [pow_one] at d
  change ((G.adjMatrix ℝ).mulVec (Function.const _ 1)) x = ((G.adjMatrix ℝ).mulVec (Function.const _ 1)) y at d
  simp only [SimpleGraph.adjMatrix_mulVec_const_apply, mul_one] at d
  apply Subtype.ext
  exact hx.symm.trans ((orbit_sep G τ ht _ hspan x y walkEq (by exact_mod_cast d)).trans hy)
