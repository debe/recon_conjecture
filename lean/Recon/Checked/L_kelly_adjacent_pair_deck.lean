import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_edge_count
import Recon.Checked.L_kelly_card_edges_add_degree
import Recon.Statements.S_kelly_adjacent_pair_deck


namespace Recon.Checked.L_kelly_adjacent_pair_deck

open SimpleGraph

/-- Ordered adjacent pairs with degrees `(a, b)` and two-vertex-deleted subgraph `F`. -/
def adjPairs {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (a b : ℕ) :
    Set (Fin n × Fin n) :=
  {p | G.Adj p.1 p.2 ∧ (G.neighborSet p.1).ncard = a ∧ (G.neighborSet p.2).ncard = b ∧
    Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g F)}

/-- Ordered non-adjacent pairs of distinct vertices, same data. -/
def nonPairs {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (a b : ℕ) :
    Set (Fin n × Fin n) :=
  {p | p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ (G.neighborSet p.1).ncard = a ∧
    (G.neighborSet p.2).ncard = b ∧ Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g F)}

/-- Ordered pairs with `deg u = a` and degree of `v` in the card `G - u` equal to `c`. -/
def cardPairs {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (a c : ℕ) :
    Set (Fin n × Fin n) :=
  {p | p.1 ≠ p.2 ∧ (G.neighborSet p.1).ncard = a ∧ (G.neighborSet p.2 \ {p.1}).ncard = c ∧
    Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g F)}

lemma hypomorphic_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Recon.Hypomorphic G H) : Recon.Hypomorphic H G := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun y => ?_⟩
  have h := hσ (σ.symm y)
  rw [σ.apply_symm_apply] at h
  exact ⟨h.some.symm⟩

lemma card_degree {V : Type*} (G : SimpleGraph V) (u : V) (v : ({u}ᶜ : Set V)) :
    ((Recon.card G u).neighborSet v).ncard = (G.neighborSet v.1 \ {u}).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hx, hxu⟩
    exact ⟨⟨x, hxu⟩, hx, rfl⟩

lemma iso_degree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.mapNeighborSet v)

/-- An isomorphism of cards `G - u`, `H - u'` taking `v` to `v'` restricts to one between
`G - u - v` and `H - u' - v'`. -/
lemma two_card_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {u' : W}
    (e : Recon.card G u ≃g Recon.card H u') (v : ({u}ᶜ : Set V)) :
    Nonempty (G.induce ({u, v.1}ᶜ : Set V) ≃g H.induce ({u', (e v).1}ᶜ : Set W)) := by
  have hu : ∀ x : ({u, v.1}ᶜ : Set V), x.1 ∈ ({u}ᶜ : Set V) := fun x hx => x.2 (Or.inl hx)
  have hu' : ∀ y : ({u', (e v).1}ᶜ : Set W), y.1 ∈ ({u'}ᶜ : Set W) := fun y hy => y.2 (Or.inl hy)
  refine ⟨⟨⟨fun x => ⟨(e ⟨x.1, hu x⟩).1, ?_⟩, fun y => ⟨(e.symm ⟨y.1, hu' y⟩).1, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · rintro (h | h)
    · exact (e ⟨x.1, hu x⟩).2 h
    · have h1 := e.injective (Subtype.ext h)
      exact x.2 (Or.inr (congrArg Subtype.val h1))
  · rintro (h | h)
    · exact (e.symm ⟨y.1, hu' y⟩).2 h
    · have h1 : e.symm ⟨y.1, hu' y⟩ = v := Subtype.ext h
      have h2 : (⟨y.1, hu' y⟩ : ({u'}ᶜ : Set W)) = e v :=
        e.symm_apply_eq.mp h1
      exact y.2 (Or.inr (congrArg Subtype.val h2))
  · intro x
    apply Subtype.ext
    simp
  · intro y
    apply Subtype.ext
    simp
  · intro x y
    exact e.map_rel_iff (a := ⟨x.1, hu x⟩) (b := ⟨y.1, hu y⟩)

lemma cardPairs_le {n m : ℕ} (hn : 3 ≤ n) (F : SimpleGraph (Fin m)) {G H : SimpleGraph (Fin n)}
    (h : Recon.Hypomorphic G H) (a c : ℕ) :
    (cardPairs F G a c).ncard ≤ (cardPairs F H a c).ncard := by
  classical
  have hE := Recon.Checked.L_kelly_edge_count n hn G H h
  obtain ⟨σ, hσ⟩ := h
  have e : ∀ u, Recon.card G u ≃g Recon.card H (σ u) := fun u => (hσ u).some
  have hdeg : ∀ u, (G.neighborSet u).ncard = (H.neighborSet (σ u)).ncard := by
    intro u
    have h1 := Recon.Checked.L_kelly_card_edges_add_degree n G u
    have h2 := Recon.Checked.L_kelly_card_edges_add_degree n H (σ u)
    have h3 := Recon.Checked.L_kelly_edge_count.ncard_eq_of_iso (e u)
    omega
  let f : Fin n × Fin n → Fin n × Fin n := fun p =>
    if hp : p.2 ∈ ({p.1}ᶜ : Set (Fin n)) then (σ p.1, (e p.1 ⟨p.2, hp⟩).1) else p
  have hf : ∀ (u : Fin n) (v : ({u}ᶜ : Set (Fin n))), f (u, v.1) = (σ u, (e u v).1) := by
    intro u v
    exact dite_eq_left v.2
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Set.toFinite _)
  · rintro ⟨u, v⟩ ⟨hne, ha, hc, ⟨i⟩⟩
    have hv : v ∈ ({u}ᶜ : Set (Fin n)) := fun h => hne (Eq.symm h)
    rw [hf u ⟨v, hv⟩]
    refine ⟨fun h => (e u ⟨v, hv⟩).2 h.symm, ?_, ?_, ?_⟩
    · exact (hdeg u).symm.trans ha
    · rw [← card_degree H (σ u) (e u ⟨v, hv⟩), ← iso_degree, card_degree]
      exact hc
    · obtain ⟨j⟩ := two_card_iso (e u) ⟨v, hv⟩
      exact ⟨j.symm.trans i⟩
  · rintro ⟨u, v⟩ ⟨hne, -⟩ ⟨u', v'⟩ ⟨hne', -⟩ hEq
    have hv : v ∈ ({u}ᶜ : Set (Fin n)) := fun h => hne (Eq.symm h)
    have hv' : v' ∈ ({u'}ᶜ : Set (Fin n)) := fun h => hne' (Eq.symm h)
    rw [hf u ⟨v, hv⟩, hf u' ⟨v', hv'⟩] at hEq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    obtain rfl := σ.injective h1
    have h3 := (e u).injective (Subtype.ext h2)
    exact Prod.ext rfl (congrArg Subtype.val h3)

lemma cardPairs_split {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (a c : ℕ) :
    (cardPairs F G a c).ncard = (nonPairs F G a c).ncard + (adjPairs F G a (c + 1)).ncard := by
  rw [← Set.ncard_union_eq]
  · congr 1
    ext ⟨u, v⟩
    by_cases h : G.Adj u v
    · have hd := Set.ncard_sdiff_singleton_add_one (show u ∈ G.neighborSet v from h.symm)
      have hiff : (G.neighborSet v \ {u}).ncard = c ↔ (G.neighborSet v).ncard = c + 1 := by omega
      simp [cardPairs, nonPairs, adjPairs, h, h.ne, hiff]
    · have hd : G.neighborSet v \ {u} = G.neighborSet v :=
        Set.sdiff_singleton_eq_self (fun h' => h (G.adj_symm h'))
      simp [cardPairs, nonPairs, adjPairs, h, hd]
  · rw [Set.disjoint_left]
    rintro p h1 h2
    exact h1.2.1 h2.1

lemma two_card_comm {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (v u : Fin n) :
    Nonempty (G.induce ({v, u}ᶜ : Set (Fin n)) ≃g F) ↔
      Nonempty (G.induce ({u, v}ᶜ : Set (Fin n)) ≃g F) := by
  rw [Set.pair_comm]

lemma adjPairs_swap {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (a b : ℕ) :
    (adjPairs F G a b).ncard = (adjPairs F G b a).ncard := by
  rw [← Set.ncard_image_of_injective (adjPairs F G a b) Prod.swap_injective]
  congr 1
  ext ⟨u, v⟩
  rw [Set.image_swap_eq_preimage_swap]
  simp only [adjPairs, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
    two_card_comm F G v u, G.adj_comm v u]
  tauto

lemma nonPairs_swap {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (a b : ℕ) :
    (nonPairs F G a b).ncard = (nonPairs F G b a).ncard := by
  rw [← Set.ncard_image_of_injective (nonPairs F G a b) Prod.swap_injective]
  congr 1
  ext ⟨u, v⟩
  rw [Set.image_swap_eq_preimage_swap]
  simp only [nonPairs, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
    two_card_comm F G v u, G.adj_comm v u, ne_comm (a := v) (b := u)]
  tauto

lemma adjPairs_zero {n m : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (b : ℕ) :
    (adjPairs F G 0 b).ncard = 0 := by
  rw [Set.ncard_eq_zero]
  ext ⟨u, v⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, h0, -⟩
  rw [Set.ncard_eq_zero] at h0
  exact (h0 ▸ (show v ∈ G.neighborSet u from h) : v ∈ (∅ : Set (Fin n)))

/-- The inversion: induction on the first degree along antidiagonals. -/
lemma adjPairs_eq {n m : ℕ} (hn : 3 ≤ n) (F : SimpleGraph (Fin m)) {G H : SimpleGraph (Fin n)}
    (h : Recon.Hypomorphic G H) (a : ℕ) :
    ∀ b, (adjPairs F G a b).ncard = (adjPairs F H a b).ncard := by
  have hr : ∀ a c, (cardPairs F G a c).ncard = (cardPairs F H a c).ncard := fun a c =>
    le_antisymm (cardPairs_le hn F h a c) (cardPairs_le hn F (hypomorphic_symm h) a c)
  induction a with
  | zero => intro b; rw [adjPairs_zero, adjPairs_zero]
  | succ a ih =>
    intro c
    have h1 := hr a c
    have h2 := hr c a
    rw [cardPairs_split, cardPairs_split] at h1 h2
    rw [nonPairs_swap F G c a, nonPairs_swap F H c a, adjPairs_swap F G c, adjPairs_swap F H c] at h2
    have h3 := ih (c + 1)
    omega

lemma nonPairs_eq {n m : ℕ} (hn : 3 ≤ n) (F : SimpleGraph (Fin m)) {G H : SimpleGraph (Fin n)}
    (h : Recon.Hypomorphic G H) (a b : ℕ) :
    (nonPairs F G a b).ncard = (nonPairs F H a b).ncard := by
  have hr := le_antisymm (cardPairs_le hn F h a b) (cardPairs_le hn F (hypomorphic_symm h) a b)
  rw [cardPairs_split, cardPairs_split, adjPairs_eq hn F h a (b + 1)] at hr
  omega

/-! Anchors. -/

/-- The path on `Fin 3` with centre `c`. -/
def path (c : Fin 3) : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ (x = c ∨ y = c)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma path_degree (c v : Fin 3) :
    ((path c).neighborSet v).ncard = if v = c then 2 else 1 := by
  have h : (path c).neighborSet v =
      ((Finset.univ.filter fun y => v ≠ y ∧ (v = c ∨ y = c) : Finset (Fin 3)) : Set (Fin 3)) := by
    ext y; simp [path]
  rw [h, Set.ncard_coe_finset]
  clear h
  revert c v
  decide

lemma path_two_card (c u v : Fin 3) (h : u ≠ v) :
    Nonempty ((path c).induce ({u, v}ᶜ : Set (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 1))) := by
  have hc : Nat.card ({u, v}ᶜ : Set (Fin 3)) = 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair h]; simp
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.mp hc
  refine ⟨⟨⟨fun _ => 0, fun _ => x, fun y => Subsingleton.elim _ _,
    fun y => Subsingleton.elim _ _⟩, ?_⟩⟩
  intro y z
  simp [Subsingleton.elim y z]

/-- Anchor: at `n = 3` the statement is not vacuous. Two different graphs are hypomorphic, and
for suitable `F`, `a`, `b` both the adjacent and the non-adjacent counts are positive. -/
theorem anchor_three_not_vacuous :
    path 1 ≠ path 0 ∧ Recon.Hypomorphic (path 1) (path 0) ∧
      0 < (adjPairs (⊥ : SimpleGraph (Fin (3 - 2))) (path 1) 1 2).ncard ∧
      0 < (nonPairs (⊥ : SimpleGraph (Fin (3 - 2))) (path 1) 1 1).ncard := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (path 1).Adj 1 2 := ⟨by decide, Or.inl rfl⟩
    rw [h] at h1
    exact absurd h1.2 (by decide)
  · refine ⟨Equiv.swap 0 1, fun x => ⟨⟨(Equiv.swap (0 : Fin 3) 1).subtypeEquiv ?_, ?_⟩⟩⟩
    · intro y; simp
    · rintro ⟨y, hy⟩ ⟨z, hz⟩
      change (Equiv.swap (0 : Fin 3) 1 y ≠ Equiv.swap (0 : Fin 3) 1 z ∧
        (Equiv.swap (0 : Fin 3) 1 y = 0 ∨ Equiv.swap (0 : Fin 3) 1 z = 0)) ↔
          (y ≠ z ∧ (y = 1 ∨ z = 1))
      clear hy hz
      revert y z
      decide
  · rw [Set.ncard_pos]
    refine ⟨(0, 1), ⟨by decide, Or.inr rfl⟩, ?_, ?_, path_two_card 1 0 1 (by decide)⟩
    · rw [path_degree]; decide
    · rw [path_degree]; decide
  · rw [Set.ncard_pos]
    refine ⟨(0, 2), by decide, fun h => absurd h.2 (by decide), ?_, ?_,
      path_two_card 1 0 2 (by decide)⟩
    · rw [path_degree]; decide
    · rw [path_degree]; decide

/-- Anchor: the two halves together are the same claim for either truth value `q` of adjacency. -/
theorem anchor_both_adjacency_values (hS : Recon.Statements.S_kelly_adjacent_pair_deck)
    {n : ℕ} (hn : 3 ≤ n) {G H : SimpleGraph (Fin n)} (h : Recon.Hypomorphic G H)
    (F : SimpleGraph (Fin (n - 2))) (a b : ℕ) (q : Prop) :
    {p : Fin n × Fin n | p.1 ≠ p.2 ∧ (G.Adj p.1 p.2 ↔ q) ∧
        (G.neighborSet p.1).ncard = a ∧ (G.neighborSet p.2).ncard = b ∧
        Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g F)}.ncard =
      {p : Fin n × Fin n | p.1 ≠ p.2 ∧ (H.Adj p.1 p.2 ↔ q) ∧
        (H.neighborSet p.1).ncard = a ∧ (H.neighborSet p.2).ncard = b ∧
        Nonempty (H.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g F)}.ncard := by
  obtain ⟨h1, h2⟩ := hS n hn G H h F a b
  by_cases hq : q
  · have key : ∀ (K : SimpleGraph (Fin n)) (p : Fin n × Fin n) (R : Prop),
        (p.1 ≠ p.2 ∧ (K.Adj p.1 p.2 ↔ q) ∧ R) ↔ (K.Adj p.1 p.2 ∧ R) := fun K p R =>
      ⟨fun t => ⟨t.2.1.mpr hq, t.2.2⟩, fun t => ⟨t.1.ne, iff_of_true t.1 hq, t.2⟩⟩
    simp only [key]
    exact h1
  · simp only [hq, iff_false]
    exact h2

end Recon.Checked.L_kelly_adjacent_pair_deck

theorem Recon.Checked.L_kelly_adjacent_pair_deck : Recon.Statements.S_kelly_adjacent_pair_deck := by
  intro n hn G H h F a b
  exact ⟨Recon.Checked.L_kelly_adjacent_pair_deck.adjPairs_eq hn F h a b,
    Recon.Checked.L_kelly_adjacent_pair_deck.nonPairs_eq hn F h a b⟩
