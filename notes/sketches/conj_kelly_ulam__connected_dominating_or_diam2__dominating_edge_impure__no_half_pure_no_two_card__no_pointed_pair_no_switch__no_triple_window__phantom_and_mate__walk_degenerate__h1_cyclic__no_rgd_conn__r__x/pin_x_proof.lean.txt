import Mathlib
import Recon.Checked.L_found_pinned_parity_reconstruction
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__pin_x

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__pin_x

open SimpleGraph
open Recon.Checked.L_found_pair_deletion_descent Recon.Checked.L_found_pinned_normal_form
  Recon.Checked.L_found_pinned_parity_reconstruction Recon.Checked.L_found_pinned_degree_parity_cut

lemma ncard_lt_filter (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    {k : ℕ | k < N ∧ P k}.ncard = ((Finset.range N).filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp

lemma agree_invariant {X : Type*} {Xg : SimpleGraph X} (κ : Xg ≃g Xg)
    (T : X → X) (A J : X → Prop)
    (hInv : ∀ x, κ (T (κ x)) = T x) (hJT : ∀ x, J (T x) ↔ J x)
    (hJS : ∀ x, J x → ¬ (A x ↔ A (T x)))
    (hAttach : ∀ x, A (κ.symm x) ↔ ¬ (A x ↔ J x)) (x : X) :
    ((¬ (A (κ.symm x) ↔ A (T (κ.symm x)))) ∧ ¬ J (κ.symm x)) ↔
      ((¬ (A x ↔ A (T x))) ∧ ¬ J x) := by
  have h1 := hAttach x
  have e : T (κ.symm x) = κ (T x) := by
    have := hInv (κ.symm x)
    rw [RelIso.apply_symm_apply] at this
    exact this.symm
  have h2 := hAttach (κ (T x))
  rw [RelIso.symm_apply_apply] at h2
  have h3 : J (κ (T x)) ↔ J (κ.symm x) := by rw [← e]; exact hJT _
  have h4 := hJS x
  have h5 := hJS (κ.symm x)
  rw [e] at h5 ⊢
  tauto

lemma orbit_even_aux {X : Type*} {Xg : SimpleGraph X} (κ : Xg ≃g Xg) (A J : X → Prop)
    [DecidablePred J]
    (hAttach : ∀ x, A (κ.symm x) ↔ ¬ (A x ↔ J x)) (x : X) (m : ℕ) :
    Even ((Finset.range m).filter (fun k : ℕ => J ((κ⁻¹ ^ k) x))).card ↔
      (A x ↔ A ((κ⁻¹ ^ m) x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : (κ⁻¹ ^ (m + 1)) x = κ.symm ((κ⁻¹ ^ m) x) := by
      rw [pow_succ']; rfl
    have ha := hAttach ((κ⁻¹ ^ m) x)
    rw [Finset.range_add_one, Finset.filter_insert, hs]
    by_cases hj : J ((κ⁻¹ ^ m) x)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), Finset.card_insert_of_notMem (by simp),
        Nat.even_add_one]
      tauto
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
      tauto

lemma orbit_even {X : Type*} {Xg : SimpleGraph X} (κ : Xg ≃g Xg) (A J : X → Prop)
    [DecidablePred J]
    (hAttach : ∀ x, A (κ.symm x) ↔ ¬ (A x ↔ J x)) (x : X) :
    Even ((Finset.range (orderOf κ⁻¹)).filter (fun k : ℕ => J ((κ⁻¹ ^ k) x))).card := by
  rw [orbit_even_aux κ A J hAttach x, pow_orderOf_eq_one]
  rfl

lemma no_jump_of_orbit_count {X : Type*} {Xg : SimpleGraph X} (κ : Xg ≃g Xg)
    (T : X → X) (A J : X → Prop) (hOdd : Odd (orderOf κ))
    (hInv : ∀ x, κ (T (κ x)) = T x) (hJT : ∀ x, J (T x) ↔ J x)
    (hJS : ∀ x, J x → ¬ (A x ↔ A (T x)))
    (hAttach : ∀ x, A (κ.symm x) ↔ ¬ (A x ↔ J x))
    (hW : ∀ (x : X) (m : ℕ), {k : ℕ | k < orderOf κ⁻¹ ∧
      ¬ (A ((κ⁻¹ ^ k) x) ↔ A (T ((κ⁻¹ ^ k) x)))}.ncard ≠ 2 * (m + 1)) :
    ∀ x, ¬ J x := by
  classical
  intro x hx
  have inv (k : ℕ) : ((¬ (A ((κ⁻¹ ^ k) x) ↔ A (T ((κ⁻¹ ^ k) x)))) ∧ ¬ J ((κ⁻¹ ^ k) x)) ↔
      ((¬ (A x ↔ A (T x))) ∧ ¬ J x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : (κ⁻¹ ^ (k + 1)) x = κ.symm ((κ⁻¹ ^ k) x) := by
        rw [pow_succ']; rfl
      rw [hs]
      exact (agree_invariant κ T A J hInv hJT hJS hAttach _).trans ih
  have eq (k : ℕ) : (¬ (A ((κ⁻¹ ^ k) x) ↔ A (T ((κ⁻¹ ^ k) x)))) ↔ J ((κ⁻¹ ^ k) x) := by
    have h1 := inv k
    have h2 := hJS ((κ⁻¹ ^ k) x)
    tauto
  have hset : {k : ℕ | k < orderOf κ⁻¹ ∧ ¬ (A ((κ⁻¹ ^ k) x) ↔ A (T ((κ⁻¹ ^ k) x)))} =
      {k : ℕ | k < orderOf κ⁻¹ ∧ J ((κ⁻¹ ^ k) x)} := by
    ext k
    simp only [Set.mem_ofPred_eq, eq k]
  obtain ⟨c, hc⟩ := orbit_even κ A J hAttach x
  have hpos : 0 < ((Finset.range (orderOf κ⁻¹)).filter (fun k : ℕ => J ((κ⁻¹ ^ k) x))).card := by
    apply Finset.card_pos.mpr
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simpa using hx⟩⟩
    rw [orderOf_inv]
    exact hOdd.pos
  apply hW x (c - 1)
  rw [hset, ncard_lt_filter]
  omega

def NoObstruction {n : ℕ} (G : SimpleGraph (Fin n)) (t : Equiv.Perm (Fin n)) (u : Fin n) : Prop :=
  ∀ κ : G.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _), Odd (orderOf κ) →
    (∀ x y : V (U t (atO t u)), t (κ x).val = y.val → (κ y).val = t x.val) →
    ∀ J : V (U t (atO t u)) → Prop, (∀ x y : V (U t (atO t u)), t x.val = y.val → (J x ↔ J y)) →
    (∀ x : V (U t (atO t u)), J x → ¬ (G.Adj u x.val ↔ G.Adj (t u) x.val)) →
    (∀ x : V (U t (atO t u)), G.Adj (t u) (κ.symm x).val ↔ ¬ (G.Adj (t u) x.val ↔ J x)) →
    ∀ x : V (U t (atO t u)), ¬ J x

def OrbitCount {n : ℕ} (G : SimpleGraph (Fin n)) (t : Equiv.Perm (Fin n)) (u : Fin n) : Prop :=
  ∀ κ : G.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _), Odd (orderOf κ) →
    (∀ x y : V (U t (atO t u)), t (κ x).val = y.val → (κ y).val = t x.val) →
    ∀ (x : V (U t (atO t u))) (m : ℕ), {k : ℕ | k < orderOf κ ∧
      ¬ (G.Adj u ((κ ^ k) x).val ↔ G.Adj (t u) ((κ ^ k) x).val)}.ncard ≠ 2 * (m + 1)

theorem noObstruction_of_orbitCount {n : ℕ} {G : SimpleGraph (Fin n)} {t : Equiv.Perm (Fin n)}
    (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) (u : Fin n)
    (dw : OrbitCount G t u) : NoObstruction G t u := by
  intro κ hodd hinv J hJT hJL hAtt
  let W := U t (atO t u)
  let T := aut ht G hg W (invU ht (atO t u))
  let A (x : V W) := G.Adj (t u) x.val
  have inv (x : V W) : κ (T (κ x)) = T x := Subtype.ext (hinv x _ rfl)
  have jt (x : V W) : J (T x) ↔ J x := (hJT x (T x) rfl).symm
  have js (x : V W) (h : J x) : ¬ (A x ↔ A (T x)) := by
    have h' := hJL x h
    change ¬ (G.Adj (t u) x.val ↔ G.Adj (t u) (t x.val))
    rw [hg]
    exact fun e => h' e.symm
  have hodd' : Odd (orderOf κ⁻¹) := by rwa [orderOf_inv]
  have hinv' : ∀ x y : V W, t ((κ⁻¹) x).val = y.val → ((κ⁻¹) y).val = t x.val := by
    intro x y h
    have h1 : T (κ.symm x) = y := Subtype.ext h
    have h2 := inv (κ.symm x)
    rw [RelIso.apply_symm_apply, h1] at h2
    have h3 : κ.symm y = T x := by rw [← h2, RelIso.symm_apply_apply]
    exact congrArg Subtype.val h3
  refine no_jump_of_orbit_count κ T A J hodd inv jt js hAtt ?_
  intro x m hbad
  apply dw κ⁻¹ hodd' hinv' x m
  rw [← hbad]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  change (¬ (G.Adj u ((κ⁻¹ ^ j) x).val ↔ G.Adj (t u) ((κ⁻¹ ^ j) x).val)) ↔
    ¬ (G.Adj (t u) ((κ⁻¹ ^ j) x).val ↔ G.Adj (t u) (t ((κ⁻¹ ^ j) x).val))
  rw [hg]
  exact not_congr iff_comm

theorem orbitCount_of_degreeParity {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {t : Equiv.Perm (Fin n)} (ht : Function.Involutive t)
    (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) (u : Fin n) (hu : t u ≠ u)
    (dp : ∀ κ : G.induce (U t (atO t u) : Set _) ≃g G.induce (U t (atO t u) : Set _),
      Odd (orderOf κ) →
      (∀ x y : V (U t (atO t u)), t (κ x).val = y.val → (κ y).val = t x.val) →
      ∀ x : V (U t (atO t u)), G.degree (κ x).val % 2 = G.degree x.val % 2) :
    OrbitCount G t u := by
  classical
  intro κ hodd hinv x m
  have hsplit := degreeSplit ht hg u hu κ (dp κ hodd hinv)
  have step (y : V (U t (atO t u))) :
      (¬ (G.Adj u (κ y).val ↔ G.Adj (t u) (κ y).val)) ↔ ¬ (G.Adj u y.val ↔ G.Adj (t u) y.val) := by
    have h := hsplit y
    change (¬ (G.Adj (t u) (κ y).val ↔ G.Adj (t u) (t (κ y).val))) ↔
      ¬ (G.Adj (t u) y.val ↔ G.Adj (t u) (t y.val)) at h
    rw [hg, hg] at h
    tauto
  have all (k : ℕ) : (¬ (G.Adj u ((κ ^ k) x).val ↔ G.Adj (t u) ((κ ^ k) x).val)) ↔
      ¬ (G.Adj u x.val ↔ G.Adj (t u) x.val) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : (κ ^ (k + 1)) x = κ ((κ ^ k) x) := by rw [pow_succ']; rfl
      rw [hs]
      exact (step _).trans ih
  rw [ncard_lt_filter]
  by_cases hx : ¬ (G.Adj u x.val ↔ G.Adj (t u) x.val)
  · rw [Finset.filter_true_of_mem (fun k _ => (all k).mpr hx), Finset.card_range]
    obtain ⟨j, hj⟩ := hodd
    omega
  · rw [Finset.filter_false_of_mem (fun k _ => fun h => hx ((all k).mp h))]
    simp

def S_pinned_no_obstruction_cut : Prop :=
  by
  classical
  exact ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Equiv.Perm (Fin n)),
    Function.Involutive t → (∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) →
    let orb := fun x : Fin n => ({x, t x} : Finset (Fin n))
    let Ω := ↥(Set.range orb)
    let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω)
    let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y
    let matching := fun x y : Fin n => atO x ≠ atO y ∧ t x ≠ x ∧ t y ≠ y ∧ ¬ (G.Adj x y ↔ G.Adj x (t y))
    ∀ Q : Ω → Ω → Prop, (∀ p q, Q p q → Q q p) → (∀ x y, Q (atO x) (atO y) → matching x y) →
    (∀ x y, (Q (atO x) (atO y) → (K.Adj x y ↔ G.Adj x (t y))) ∧ (¬ Q (atO x) (atO y) → (K.Adj x y ↔ G.Adj x y))) →
    ∀ u : Fin n, t u ≠ u →
    let i := atO u
    let U := (i.valᶜ : Finset (Fin n))
    let X := G.induce (U : Set _)
    (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) →
      (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) →
    ∀ f : Recon.card K u ≃g Recon.card G u,
    let p := fun y : Fin n => if h : y = u then u else (f ⟨y,h⟩).val
    p (t u) = t u →
    (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), t (κ x).val = y.val → (κ y).val = t x.val) → ∀ J : ↥(U : Set (Fin n)) → Prop, (∀ x y : ↥(U : Set (Fin n)), t x.val = y.val → (J x ↔ J y)) → (∀ x : ↥(U : Set (Fin n)), J x → ¬ (G.Adj u x.val ↔ G.Adj (t u) x.val)) → (∀ x : ↥(U : Set (Fin n)), G.Adj (t u) (κ.symm x).val ↔ ¬ (G.Adj (t u) x.val ↔ J x)) → ∀ x : ↥(U : Set (Fin n)), ¬ J x) →
    ∃ S : Set Ω, ∀ x y, Q (atO x) (atO y) ↔ matching x y ∧ ¬ (atO x ∈ S ↔ atO y ∈ S)

theorem pinned_no_obstruction_cut : S_pinned_no_obstruction_cut := by
  classical
  intro n G K _ t ht hg orb Ω atO' block' matching Q hsym hmatch tw u hu i W X qa f p hpin dx
  obtain ⟨S, k, hS, hodd, hinv, hoff, ha, _⟩ :=
    Recon.Checked.L_found_pinned_normal_form n G K t ht hg Q hsym hmatch tw u hu qa f hpin
  let J (x : V W) := apexJ G u Q S x.val
  have jt (x y : V W) (h : t x.val = y.val) : J x ↔ J y := by
    change apexJ G u Q S x.val ↔ apexJ G u Q S y.val
    rw [← h]
    simp only [apexJ, apexMatch, ot ht, ht x.val]
    rw [ne_comm (a := x.val) (b := t x.val), iff_comm (a := G.Adj u (t x.val)) (b := G.Adj u x.val)]
  have jl (x : V W) (h : J x) : ¬ (G.Adj u x.val ↔ G.Adj (t u) x.val) := by
    have cross : G.Adj (t u) x.val ↔ G.Adj u (t x.val) := by simpa only [ht x.val] using hg u (t x.val)
    intro eq
    exact h.1.2.2.2 (eq.trans cross)
  exact ⟨S, fullCut ht hg hsym hmatch (fun h => (hS i h).1 rfl) hoff (dx k hodd hinv J jt jl ha)⟩

def S_pinned_orbit_parity_cut : Prop :=
  by
  classical
  exact ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Equiv.Perm (Fin n)),
    Function.Involutive t → (∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) →
    let orb := fun x : Fin n => ({x, t x} : Finset (Fin n))
    let Ω := ↥(Set.range orb)
    let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω)
    let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y
    let matching := fun x y : Fin n => atO x ≠ atO y ∧ t x ≠ x ∧ t y ≠ y ∧ ¬ (G.Adj x y ↔ G.Adj x (t y))
    ∀ Q : Ω → Ω → Prop, (∀ p q, Q p q → Q q p) → (∀ x y, Q (atO x) (atO y) → matching x y) →
    (∀ x y, (Q (atO x) (atO y) → (K.Adj x y ↔ G.Adj x (t y))) ∧ (¬ Q (atO x) (atO y) → (K.Adj x y ↔ G.Adj x y))) →
    ∀ u : Fin n, t u ≠ u →
    let i := atO u
    let U := (i.valᶜ : Finset (Fin n))
    let X := G.induce (U : Set _)
    (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) →
      (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) →
    ∀ f : Recon.card K u ≃g Recon.card G u,
    let p := fun y : Fin n => if h : y = u then u else (f ⟨y,h⟩).val
    p (t u) = t u →
    (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), t (κ x).val = y.val → (κ y).val = t x.val) → ∀ (x : ↥(U : Set (Fin n))) (m : ℕ), {k : ℕ | k < orderOf κ ∧ ¬ (G.Adj u ((κ ^ k) x).val ↔ G.Adj (t u) ((κ ^ k) x).val)}.ncard ≠ 2 * (m + 1)) →
    ∃ S : Set Ω, ∀ x y, Q (atO x) (atO y) ↔ matching x y ∧ ¬ (atO x ∈ S ↔ atO y ∈ S)

theorem pinned_orbit_parity_cut : S_pinned_orbit_parity_cut := by
  classical
  intro n G K _ t ht hg orb Ω atO' block' matching Q hsym hmatch tw u hu i W X qa f p hpin dw
  exact pinned_no_obstruction_cut n G K t ht hg Q hsym hmatch tw u hu qa f hpin
    (noObstruction_of_orbitCount ht hg u dw)

def S_pinned_no_obstruction_reconstruction : Prop :=
  by
  classical
  exact ∀ n : ℕ, 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Equiv.Perm (Fin n)),
    Function.Involutive t → (∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) →
    (∀ f : Fin n → ℝ, (∀ x, f (t x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0))) →
    let orb := fun x : Fin n => ({x, t x} : Finset (Fin n))
    let Ω := ↥(Set.range orb)
    let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω)
    let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y
    ∀ (u : Fin n) (hu : t u ≠ u),
    let i := atO u
    let U := (i.valᶜ : Finset (Fin n))
    let X := G.induce (U : Set _)
    (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) →
      (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) →
    let a := (⟨t u, hu⟩ : ({u}ᶜ : Set (Fin n)))
    (∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g Recon.card (Recon.card G u) a) → b = a) →
    (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), t (κ x).val = y.val → (κ y).val = t x.val) → ∀ J : ↥(U : Set (Fin n)) → Prop, (∀ x y : ↥(U : Set (Fin n)), t x.val = y.val → (J x ↔ J y)) → (∀ x : ↥(U : Set (Fin n)), J x → ¬ (G.Adj u x.val ↔ G.Adj (t u) x.val)) → (∀ x : ↥(U : Set (Fin n)), G.Adj (t u) (κ.symm x).val ↔ ¬ (G.Adj (t u) x.val ↔ J x)) → ∀ x : ↥(U : Set (Fin n)), ¬ J x) →
    Recon.Reconstructible G

theorem pinned_no_obstruction_reconstruction : S_pinned_no_obstruction_reconstruction := by
  classical
  intro n hn G _ t ht hg hspan orb Ω atO' block' u hu i W X qa a unique dx
  apply reconstructibleOfAligned
  intro K cards
  obtain ⟨Q, qs, qm, tw⟩ := alignedTwist hn ht hg hspan cards
  have hi : i.val.card = 2 := Finset.card_pair hu.symm
  obtain ⟨e⟩ := pairIso ht hg hspan qs qm tw cards hi qa
  let f := (cards u).some.symm
  have pin : (f a).val = t u := pinOfCard ht hu e f unique
  have hp : (if h : t u = u then u else (f ⟨t u,h⟩).val) = t u := by
    simpa only [dite_eq_right hu] using pin
  exact isoOfGlobalCut ht hg tw (pinned_no_obstruction_cut n G K t ht hg Q qs qm tw u hu qa f hp dx)

def S_pinned_orbit_parity_reconstruction : Prop :=
  by
  classical
  exact ∀ n : ℕ, 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Equiv.Perm (Fin n)),
    Function.Involutive t → (∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) →
    (∀ f : Fin n → ℝ, (∀ x, f (t x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0))) →
    let orb := fun x : Fin n => ({x, t x} : Finset (Fin n))
    let Ω := ↥(Set.range orb)
    let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω)
    let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y
    ∀ (u : Fin n) (hu : t u ≠ u),
    let i := atO u
    let U := (i.valᶜ : Finset (Fin n))
    let X := G.induce (U : Set _)
    (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) →
      (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) →
    let a := (⟨t u, hu⟩ : ({u}ᶜ : Set (Fin n)))
    (∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g Recon.card (Recon.card G u) a) → b = a) →
    (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), t (κ x).val = y.val → (κ y).val = t x.val) → ∀ (x : ↥(U : Set (Fin n))) (m : ℕ), {k : ℕ | k < orderOf κ ∧ ¬ (G.Adj u ((κ ^ k) x).val ↔ G.Adj (t u) ((κ ^ k) x).val)}.ncard ≠ 2 * (m + 1)) →
    Recon.Reconstructible G

theorem pinned_orbit_parity_reconstruction : S_pinned_orbit_parity_reconstruction := by
  classical
  intro n hn G _ t ht hg hspan orb Ω atO' block' u hu i W X qa a unique dw
  exact pinned_no_obstruction_reconstruction n hn G t ht hg hspan u hu qa unique
    (noObstruction_of_orbitCount ht hg u dw)

def Pin : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => (by classical exact (∃ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ (let orb := fun x : Fin n => ({x, τ x} : Finset (Fin n)); let Ω := ↥(Set.range orb); let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω); let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y; ∃ (u : Fin n) (hu : τ u ≠ u), let i := atO u; let U := (i.valᶜ : Finset (Fin n)); let X := G.induce (U : Set _); (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) → (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) ∧ (let a := (⟨τ u, hu⟩ : ({u}ᶜ : Set (Fin n))); ∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g Recon.card (Recon.card G u) a) → b = a) ∧ (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), τ (κ x).val = y.val → (κ y).val = τ x.val) → ∀ x : ↥(U : Set _), G.degree (κ x).val % 2 = G.degree x.val % 2))))

def PinW : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => (by classical exact (∃ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ (let orb := fun x : Fin n => ({x, τ x} : Finset (Fin n)); let Ω := ↥(Set.range orb); let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω); let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y; ∃ (u : Fin n) (hu : τ u ≠ u), let i := atO u; let U := (i.valᶜ : Finset (Fin n)); let X := G.induce (U : Set _); (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) → (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) ∧ (let a := (⟨τ u, hu⟩ : ({u}ᶜ : Set (Fin n))); ∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g Recon.card (Recon.card G u) a) → b = a) ∧ (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), τ (κ x).val = y.val → (κ y).val = τ x.val) → ∀ (x : ↥(U : Set (Fin n))) (m : ℕ), {k : ℕ | k < orderOf κ ∧ ¬ (G.Adj u ((κ ^ k) x).val ↔ G.Adj (τ u) ((κ ^ k) x).val)}.ncard ≠ 2 * (m + 1)))))

def PinX : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => (by classical exact (∃ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ (let orb := fun x : Fin n => ({x, τ x} : Finset (Fin n)); let Ω := ↥(Set.range orb); let atO := fun x : Fin n => (⟨orb x, x, rfl⟩ : Ω); let block := fun P R : Ω => ∑ x ∈ P.val, ∑ y ∈ R.val, (G.adjMatrix ℕ) x y; ∃ (u : Fin n) (hu : τ u ≠ u), let i := atO u; let U := (i.valᶜ : Finset (Fin n)); let X := G.induce (U : Set _); (∀ e : Equiv.Perm {p : Ω // p ≠ i}, (∀ p, p.val.val.card = (e p).val.val.card) → (∀ p q, block p.val q.val = block (e p).val (e q).val) → ∀ p, e p = p) ∧ (let a := (⟨τ u, hu⟩ : ({u}ᶜ : Set (Fin n))); ∀ b : ({u}ᶜ : Set (Fin n)), Nonempty (Recon.card (Recon.card G u) b ≃g Recon.card (Recon.card G u) a) → b = a) ∧ (∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), τ (κ x).val = y.val → (κ y).val = τ x.val) → ∀ J : ↥(U : Set (Fin n)) → Prop, (∀ x y : ↥(U : Set (Fin n)), τ x.val = y.val → (J x ↔ J y)) → (∀ x : ↥(U : Set (Fin n)), J x → ¬ (G.Adj u x.val ↔ G.Adj (τ u) x.val)) → (∀ x : ↥(U : Set (Fin n)), G.Adj (τ u) (κ.symm x).val ↔ ¬ (G.Adj (τ u) x.val ↔ J x)) → ∀ x : ↥(U : Set (Fin n)), ¬ J x))))

theorem pinX_reconstructible : Recon.ClassReconstructible PinX := by
  classical
  intro n hn G hC
  obtain ⟨τ, ⟨hinv, haut, hH1⟩, u, hu, h1, h2, h3⟩ := hC
  exact pinned_no_obstruction_reconstruction n hn G τ hinv haut
    (Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__p.real_of_integral G τ hinv hH1) u hu h1 h2 h3

theorem pinX_of_pinW (n : ℕ) (G : SimpleGraph (Fin n)) (h : PinW n G) : PinX n G := by
  classical
  obtain ⟨τ, ⟨hinv, haut, hH1⟩, u, hu, h1, h2, h3⟩ := h
  exact ⟨τ, ⟨hinv, haut, hH1⟩, u, hu, h1, h2, noObstruction_of_orbitCount hinv haut u h3⟩

theorem pinW_of_pin (n : ℕ) (G : SimpleGraph (Fin n)) (h : Pin n G) : PinW n G := by
  classical
  obtain ⟨τ, ⟨hinv, haut, hH1⟩, u, hu, h1, h2, h3⟩ := h
  exact ⟨τ, ⟨hinv, haut, hH1⟩, u, hu, h1, h2, orbitCount_of_degreeParity hinv haut u hu h3⟩

theorem pinW_reconstructible : Recon.ClassReconstructible PinW :=
  fun n hn G h => pinX_reconstructible n hn G (pinX_of_pinW n G h)

end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__pin_x

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__pin_x : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__pin_x :=
  Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__pin_x.pinX_reconstructible
