import Mathlib
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one
import Recon.Statements.S_found_matching_twist_normal_form
namespace Recon.Checked.L_found_matching_twist_normal_form

open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one

lemma pm_rows {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel K.Adj] (τ : Fin n ≃ Fin n)
  (hP : ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) →
    (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
    ∀ f : Fin n → ℤ, (∀ k, ∑ x, f x * w k x = 0) →
    (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) →
    ∀ x, f (τ x) = -f x)
  (g : ∀ x, Recon.card G x ≃g Recon.card K x) (u x : Fin n) :
  (K.adjMatrix ℤ u (τ x) - G.adjMatrix ℤ u (τ x)) = -(K.adjMatrix ℤ u x - G.adjMatrix ℤ u x) := by
  have hGK : Recon.Hypomorphic G K := ⟨Equiv.refl _, fun x => ⟨g x⟩⟩
  have hdeg : ∀ x, (K.neighborSet x).ncard = (G.neighborSet x).ncard := fun x =>
    Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric.deg_T0 hn hGK (g x).symm
  set AG := G.adjMatrix ℤ with hAG
  set AK := K.adjMatrix ℤ with hAK
  have hgG := good AG (G.isSymm_adjMatrix)
  have hgK := good AK (K.isSymm_adjMatrix)
  have e1 : (fun k v => tr (del AK v) k) = (fun k v => tr (del AG v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v) k).1
  have e2 : (fun k v => WW (del AK v) k) = (fun k v => WW (del AG v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v) k).2
  rw [e1, e2] at hgK
  have hn' : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hH := hagos_induction hn' _ _ _ _ _ _ _ _ _ _ hgG hgK
  have hww : ∀ k v, ww AG k v = ww AK k v := fun k v => (hH k).2.2.2 v
  have hw0 : ∀ x : Fin n, ww AG 0 x = 1 := hgG.2.1
  have hws : ∀ k : ℕ, ∀ x : Fin n, ww AG (k + 1) x =
      ∑ y : Fin n, Set.indicator (G.neighborSet x) (ww AG k) y := by
    intro k x
    rw [ww_succ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Set.indicator_apply, hAG, SimpleGraph.adjMatrix_apply]
    by_cases h : G.Adj x y
    · have h' : y ∈ G.neighborSet x := h
      simp [h, h']
    · have h' : y ∉ G.neighborSet x := h
      simp [h, h']
  let r : Fin n → Fin n → ℤ := fun u x => AK u x - AG u x
  have hr1 : ∀ u : Fin n, ∀ k : ℕ, ∑ x : Fin n, r u x * ww AG k x = 0 := by
    intro u k
    simp only [r, sub_mul, Finset.sum_sub_distrib]
    have q : ∑ x, AK u x * ww AG k x = ∑ x, AK u x * ww AK k x :=
      Finset.sum_congr rfl fun x _ => by rw [hww]
    rw [q, ← ww_succ, ← ww_succ, hww]
    ring
  have hr2 : ∀ u : Fin n, ∀ j : ℕ,
      ∑ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} (r u) x = 0 := by
    intro u j
    have hb := Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__aligned_switch_kelly4.nbr_bal hdeg u (g u) j
    rw [Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__aligned_switch_kelly4.ncard_eq_filter, Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__aligned_switch_kelly4.ncard_eq_filter] at hb
    have q : ∑ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} (r u) x =
        ∑ x : Fin n, ((if K.Adj u x ∧ (G.neighborSet x).ncard = j then (1 : ℤ) else 0) -
          (if G.Adj u x ∧ (G.neighborSet x).ncard = j then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Set.indicator_apply]
      simp only [r, hAG, hAK, SimpleGraph.adjMatrix_apply, Set.mem_ofPred_eq]
      by_cases h1 : (G.neighborSet x).ncard = j <;> by_cases h2 : K.Adj u x <;>
        by_cases h3 : G.Adj u x <;>
        simp only [h1, h2, h3, ite_true, ite_false, and_true, and_false, true_and, false_and] <;>
        norm_num
    rw [q, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, hb]
    ring
  exact hP _ hw0 hws (r u) (hr1 u) (hr2 u) x

open SimpleGraph

lemma pm_blocks {n : ℕ} (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (τ : Equiv.Perm (Fin n)) (ht : Function.Involutive τ) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (hr : ∀ u x, (K.adjMatrix ℤ u (τ x) - G.adjMatrix ℤ u (τ x)) = -(K.adjMatrix ℤ u x - G.adjMatrix ℤ u x)) :
    let rep := fun x => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    ∃ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet ∧ K =
      let D := (SimpleGraph.fromEdgeSet (Q : Set _)).comap rep
      (G \ D) ⊔ (D \ G) := by
  classical
  dsimp only
  let r := fun u x => K.adjMatrix ℤ u x - G.adjMatrix ℤ u x
  have sym (x y) : r x y = r y x := by simp [r, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have right (x y) : r x (τ y) = -r x y := hr x y
  have left (x y) : r (τ x) y = -r x y := by rw [sym, right, sym y x]
  have diag (x) : r x x = 0 := by simp [r]
  have nz (x y) : r x y ≠ 0 ↔ ¬ (K.Adj x y ↔ G.Adj x y) := by
    simp only [r, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp_all
  let rep := fun x => min x (τ x)
  have rn (x y) : r (rep x) (rep y) ≠ 0 ↔ r x y ≠ 0 := by
    unfold rep; simp only [min_def]; split_ifs <;> simp [right, left]
  let D := SimpleGraph.fromRel (fun x y => r x y ≠ 0)
  have da (x y) : D.Adj x y ↔ r x y ≠ 0 := by
    change (x ≠ y ∧ (r x y ≠ 0 ∨ r y x ≠ 0)) ↔ _
    rw [sym y x]; simp only [or_self, and_iff_right_iff_imp]; exact fun h hxy => h (hxy ▸ diag y)
  let Q := (D ⊓ SimpleGraph.fromRel (fun i j => i < τ i ∧ j < τ j)).edgeSet.toFinite.toFinset
  have qmem (i j) : s(i,j) ∈ Q ↔ r i j ≠ 0 ∧ i < τ i ∧ j < τ j := by
    simp only [Q, Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj, da, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h, _, h' | h'⟩
      · exact ⟨h,h'⟩
      · exact ⟨h,h'.2,h'.1⟩
    · rintro ⟨h, hi, hj⟩
      exact ⟨h, fun eq => h (eq ▸ diag _), Or.inl ⟨hi,hj⟩⟩
  refine ⟨Q, ?_, ?_⟩
  · intro a h; obtain ⟨i,j⟩ := a
    obtain ⟨hne,hi,hj⟩ := (qmem i j).mp h
    have noeq : i ≠ j := by rintro rfl; exact hne (diag _)
    have row := right i j
    have diff : ¬ (G.Adj i j ↔ G.Adj i (τ j)) := by
      intro he; simp only [r, SimpleGraph.adjMatrix_apply] at hne row
      by_cases a : G.Adj i j
      · have d := he.mp a
        by_cases b : K.Adj i j <;> by_cases c : K.Adj i (τ j) <;>
          simp only [a,b,c,d,ite_true,ite_false] at hne row <;> omega
      · have d := mt he.mpr a
        by_cases b : K.Adj i j <;> by_cases c : K.Adj i (τ j) <;>
          simp only [a,b,c,d,ite_true,ite_false] at hne row <;> omega
    exact ⟨noeq, Or.inl ⟨hi,hj,diff⟩⟩
  · ext x y
    have pos (u) (h : u ≠ τ u) : rep u < τ (rep u) := by
      unfold rep; rw [min_def]; split_ifs with hh
      · exact lt_of_le_of_ne hh h
      · rw [ht]; exact lt_of_not_ge hh
    have he : s(rep x,rep y) ∈ Q ↔ r x y ≠ 0 := by
      rw [qmem, rn]; constructor
      · exact And.left
      · intro h; refine ⟨h,pos x ?_,pos y ?_⟩
        · intro hx; have hh := left x y; rw [← hx] at hh; omega
        · intro hy; have hh := right x y; rw [← hy] at hh; omega
    have hn : r x y ≠ 0 → rep x ≠ rep y := by
      intro hh eq; exact (rn x y |>.2 hh) (eq ▸ diag _)
    change K.Adj x y ↔ (G.Adj x y ∧ ¬ ((SimpleGraph.fromEdgeSet (Q : Set _)).Adj (rep x) (rep y))) ∨ ((SimpleGraph.fromEdgeSet (Q : Set _)).Adj (rep x) (rep y) ∧ ¬ G.Adj x y)
    have hn' := fun (h : ¬ (K.Adj x y ↔ G.Adj x y)) => hn ((nz x y).mpr h)
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, he, nz]
    tauto


open SimpleGraph

lemma forest_labels {n : ℕ} (M : SimpleGraph (Fin n)) (hm : M.IsAcyclic)
    (Q : Finset (Sym2 (Fin n))) (hq : (Q : Set _) ⊆ M.edgeSet) :
    ∃ c : Fin n → Prop, ∀ x y, M.Adj x y → (s(x,y) ∈ Q ↔ ¬ (c x ↔ c y)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => False, by simp⟩
  | @insert a Q ha ih =>
    obtain ⟨u,v⟩ := a
    have huv : M.Adj u v := hq (Finset.mem_insert_self _ _)
    obtain ⟨c,hc⟩ := ih (fun _ h => hq (Finset.mem_insert_of_mem h))
    let R := (M.deleteEdges {s(u,v)}).Reachable u
    have hu : R u := Reachable.refl _
    have hv : ¬ R v := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hm huv)
    refine ⟨fun z => ¬ (c z ↔ R z), ?_⟩
    intro x y hxy
    have old := hc x y hxy
    by_cases h : s(x,y) = s(u,v)
    · have hnot : s(x,y) ∉ Q := h ▸ ha
      have hd : ¬ (R x ↔ R y) := by
        rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
      rw [Finset.mem_insert]
      tauto
    · have adj : (M.deleteEdges {s(u,v)}).Adj x y := deleteEdges_adj.mpr ⟨hxy,h⟩
      have eqR : R x ↔ R y := ⟨fun hr => hr.trans adj.reachable, fun hr => hr.trans adj.symm.reachable⟩
      rw [Finset.mem_insert]
      tauto

lemma forest_cut {n : ℕ} (M : SimpleGraph (Fin n)) (hm : M.IsAcyclic)
    (Q : Finset (Sym2 (Fin n))) (hq : (Q : Set _) ⊆ M.edgeSet) :
    ∃ S : Finset (Fin n), Q = (M ⊓ SimpleGraph.fromRel (fun i j => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset := by
  classical
  obtain ⟨c, hc⟩ := forest_labels M hm Q hq
  refine ⟨Finset.univ.filter c, ?_⟩
  ext a
  obtain ⟨x,y⟩ := a
  simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj,
    SimpleGraph.fromRel_adj, Finset.mem_filter, Finset.mem_univ, true_and]
  have sub : s(x,y) ∈ Q → M.Adj x y := fun h => hq h
  by_cases hxy : M.Adj x y
  · have := hc x y hxy
    have := hxy.ne
    tauto
  · tauto


open SimpleGraph

lemma switch_clause {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hi : ∀ x, τ (τ x) = x) (ha : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) :
    let rep := fun x : Fin n => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    let twist := fun Q : Finset (Sym2 (Fin n)) =>
      let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
      (G \ D) ⊔ (D \ G)
    let cut := fun S : Finset (Fin n) =>
      (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset
    ∀ S : Finset (Fin n), G.comap (fun x => if rep x ∈ S then τ x else x) = twist (cut S) ∧
      Nonempty (G ≃g twist (cut S)) := by
  classical
  intro rep M twist cut S
  let d := fun x y => ¬ (G.Adj x y ↔ G.Adj x (τ y))
  have cross (x y) : G.Adj (τ x) y ↔ G.Adj x (τ y) := by simpa only [hi] using ha x (τ y)
  have ds (x y) : d x y ↔ d y x := by
    change (¬ (_ ↔ _)) ↔ ¬ (_ ↔ _)
    rw [adj_comm (u := y) (v := x), adj_comm (u := y) (v := τ x), cross]
  have dl (x y) : d (τ x) y ↔ d x y := by
    simp only [d, ha, cross]; tauto
  have dr (x y) : d x (τ y) ↔ d x y := by
    simp only [d, hi]; tauto
  have dc (x y) : d (rep x) (rep y) ↔ d x y := by
    change d (min x (τ x)) (min y (τ y)) ↔ _
    rcases le_total x (τ x) with hx | hx <;> rcases le_total y (τ y) with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy, dl, dr, iff_self]
  have strict (x y) (hd : d x y) : rep x < τ (rep x) := by
    have hne : x ≠ τ x := by
      intro eq
      have h := (ds x y).mp hd
      exact h (by rw [← eq])
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [rep, min_eq_left h.le] using h
    · simpa only [rep, min_eq_right h.le, hi] using h
  have match_adj (x y) : M.Adj (rep x) (rep y) ↔ rep x ≠ rep y ∧ d x y := by
    change (_ ≠ _ ∧ ((_ ∧ _ ∧ d (rep x) (rep y)) ∨ (_ ∧ _ ∧ d (rep y) (rep x)))) ↔ _
    rw [dc, dc, ← ds x y]
    exact ⟨fun ⟨hne,h⟩ => ⟨hne,h.elim (fun h => h.2.2) (fun h => h.2.2)⟩,
      fun ⟨hne,h⟩ => ⟨hne, Or.inl ⟨strict x y h,strict y x ((ds x y).mp h),h⟩⟩⟩
  let D := (SimpleGraph.fromEdgeSet (cut S : Set (Sym2 (Fin n)))).comap rep
  have delta (x y) : D.Adj x y ↔ d x y ∧ ¬ (rep x ∈ S ↔ rep y ∈ S) := by
    simp only [D, comap_adj, fromEdgeSet_adj, Finset.mem_coe, cut, Set.Finite.mem_toFinset,
      mem_edgeSet, inf_adj, fromRel_adj, match_adj]
    by_cases h : rep x = rep y
    · simp [h]
    · tauto
  let f := fun x => if rep x ∈ S then τ x else x
  have eqG : G.comap f = twist (cut S) := by
    ext x y
    change G.Adj (f x) (f y) ↔ (G.Adj x y ∧ ¬ D.Adj x y) ∨ (D.Adj x y ∧ ¬ G.Adj x y)
    rw [delta]
    by_cases hx : rep x ∈ S <;> by_cases hy : rep y ∈ S <;>
      simp only [f, hx, hy, ite_true, ite_false, ha, cross, d] <;> tauto
  have same (x) : rep (τ x) = rep x := by simp only [rep, hi, min_comm (τ x) x]
  have inv (x) : f (f x) = x := by
    by_cases hx : rep x ∈ S <;> simp [f, hx, same, hi]
  let e : Fin n ≃ Fin n := ⟨f, f, inv, inv⟩
  exact ⟨eqG, eqG ▸ ⟨(SimpleGraph.Iso.comap e G).symm⟩⟩

lemma forest_reconstruct {n : ℕ} (G M : SimpleGraph (Fin n))
    (twist : Finset (Sym2 (Fin n)) → SimpleGraph (Fin n)) (cut : Finset (Fin n) → Finset (Sym2 (Fin n)))
    (hblocks : ∀ K : SimpleGraph (Fin n), (∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) →
      ∃ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet ∧ K = twist Q)
    (hswitch : ∀ S, Nonempty (G ≃g twist (cut S)))
    (hcut : M.IsAcyclic → ∀ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet → ∃ S, Q = cut S) :
    M.IsAcyclic → Recon.Reconstructible G := by
  classical
  rintro hacy H ⟨σ, cards⟩
  let K := H.comap σ
  have aligned (v) : Nonempty (Recon.card G v ≃g Recon.card K v) := by
    let e := Equiv.subtypeEquiv σ (p := fun x => x ∈ ({v}ᶜ : Set (Fin n)))
      (q := fun y => y ∈ ({σ v}ᶜ : Set (Fin n))) (fun x => by simp)
    let iso : Recon.card K v ≃g Recon.card H (σ v) := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact ⟨(cards v).some.trans iso.symm⟩
  obtain ⟨Q,hQ,hK⟩ := hblocks K aligned
  obtain ⟨S,rfl⟩ := hcut hacy Q hQ
  have g : Nonempty (G ≃g K) := hK ▸ hswitch S
  exact ⟨g.some.trans (SimpleGraph.Iso.comap σ H)⟩

end Recon.Checked.L_found_matching_twist_normal_form
theorem Recon.Checked.L_found_matching_twist_normal_form : Recon.Statements.S_found_matching_twist_normal_form := by
  open Recon.Checked.L_found_matching_twist_normal_form in
  classical
  intro n hn G τ ht ha hP rep M twist cut
  have hb : ∀ K : SimpleGraph (Fin n), (∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) →
      ∃ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ M.edgeSet ∧ K = twist Q := by
    intro K hK
    exact pm_blocks G K τ ht ha (pm_rows hn G K τ hP (fun x => (hK x).some))
  have hs := switch_clause G τ ht ha
  exact ⟨hb, hs, forest_reconstruct G M twist cut hb (fun S => (hs S).2) (forest_cut M)⟩
