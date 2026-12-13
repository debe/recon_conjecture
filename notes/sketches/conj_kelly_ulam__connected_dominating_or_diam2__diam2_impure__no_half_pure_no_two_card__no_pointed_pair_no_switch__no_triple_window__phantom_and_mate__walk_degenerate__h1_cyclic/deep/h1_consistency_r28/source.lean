import Mathlib
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic

/-! r28 thinker probe: is integral H1 compatible with the other conjuncts of the class of
`<S>__h1_cyclic` (C)?  Compiler artifact only; nothing here is a gate verdict.

`CBody` is the class predicate of C, copied verbatim; `cbody_faithful` (by `rfl`) pins it to the
frozen statement.  The named pieces (`H1`, `MG`, `DWC1`, `Window2`, `TwoCard`, `PointedPair`) are
`abbrev`s whose bodies are copied from the corresponding conjuncts; `c_necessary` destructures
`CBody` and feeds the conjuncts to lemmas stated with these abbrevs, so a copying error would
fail to elaborate.

Compiled content:
* `dwc1_of_le_one_pair`: H1 with at most one moved pair forces DWC1 (which the class negates).
* `not_dwc1_of_two_pairs`, `not_dwc1_of_h1_cyclic`: an involutive automorphism with two moved
  pairs (in particular: cyclic matching graph) forces ¬DWC1.  So the conjunct ¬DWC1 of C is
  REDUNDANT, not contradictory.
* `w2_kappa`, `window2_residual`: at every moved pair {i, τ i} the swap clause of the window-2
  conjunct holds for free; hence in the class its count clause or its degree clause fails at
  every moved pair.
* `not_two_card_at_of_moved`, `not_two_card_at_pair`, `not_two_card_of_structure`: ¬two_card is
  automatic off τ-invariant pairs and at non-twin τ-pairs.
* `w2count_of_unique`, `c_no_rigid_pair`: a moved pair whose 2-card is unique and degree-rigid
  puts the graph outside the class.
* `pointed_pair_degree_gap`: ¬pointed_pair forces, at every vertex, a neighbour of degree j+1
  and a non-neighbour of degree j (no H1 used).
* `wra_delta_not_anti`: at a τ-fixed apex a walk_rigid_apex witness δ is never τ-antisymmetric.
* `c_necessary`: the bundle, from `CBody` itself.
* `Window2PairBlocker` (statement only) and `closes_of_blocker` (conditional consumer). -/

namespace Recon.Scratch.H1ConsistencyR28

open SimpleGraph

/-- The class predicate of `<S>__h1_cyclic`, verbatim. -/
abbrev CBody : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => (((((G.Connected ∧ Gᶜ.Connected ∧ (∀ u v : Fin n, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2) ∧ ¬ (∃ u : Fin n, ∀ x y x' y' : Fin n, (G.neighborSet x).ncard = (G.neighborSet u).ncard → (G.neighborSet x').ncard = (G.neighborSet u).ncard → x ≠ y → x' ≠ y' → Nonempty (G.induce ({x, y}ᶜ : Set (Fin n)) ≃g G.induce ({x', y'}ᶜ : Set (Fin n))) → (G.Adj x y ↔ G.Adj x' y')) ∧ ¬ (∃ u v : Fin n, u ≠ v ∧ (∀ T : Finset (Fin n), Nonempty (G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce (T : Set (Fin n))) → (T : Set (Fin n)) = {u, v}ᶜ) ∧ ∀ g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)), ∃ h : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)), (∀ x : ({u, v}ᶜ : Set (Fin n)), G.Adj v (h x).1 ↔ G.Adj v x.1) ∧ (∀ x : ({u, v}ᶜ : Set (Fin n)), G.Adj u (g (h x)).1 ↔ G.Adj u x.1)) ∧ ¬ (∃ u : Fin n, ∀ j : ℕ, (∀ y : Fin n, G.Adj u y → (G.neighborSet y).ncard = j + 1 → ∀ x' y' : Fin n, (G.neighborSet x').ncard = (G.neighborSet u).ncard → x' ≠ y' → Nonempty (G.induce ({u, y}ᶜ : Set (Fin n)) ≃g G.induce ({x', y'}ᶜ : Set (Fin n))) → G.Adj x' y') ∨ (∀ y : Fin n, y ≠ u → ¬ G.Adj u y → (G.neighborSet y).ncard = j → ∀ x' y' : Fin n, (G.neighborSet x').ncard = (G.neighborSet u).ncard → x' ≠ y' → Nonempty (G.induce ({u, y}ᶜ : Set (Fin n)) ≃g G.induce ({x', y'}ᶜ : Set (Fin n))) → ¬ G.Adj x' y')) ∧ ¬ ((∃ d : ℕ, ∀ x : Fin n, (G.neighborSet x).ncard = d ∨ (G.neighborSet x).ncard = d + 1) ∧ (∀ x y : Fin n, (G.neighborSet x).ncard = (G.neighborSet y).ncard → Nonempty (G.induce ({x}ᶜ : Set (Fin n)) ≃g G.induce ({y}ᶜ : Set (Fin n)))) ∧ ∃ u u' : Fin n, ∃ α : G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({u'}ᶜ : Set (Fin n)), ∃ x : ({u}ᶜ : Set (Fin n)), G.Adj u x.1 ∧ ¬ G.Adj u' (α x).1)) ∧ ¬ (∃ u v : Fin n, u ≠ v ∧ (G.Adj u v → (G.neighborSet u).ncard + 1 ≠ (G.neighborSet v).ncard ∧ (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) ∧ (¬ G.Adj u v → (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard ∧ (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard + 1) ∧ {p : Fin n × Fin n | p.1 ≠ p.2 ∧ Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n))) ∧ ¬ (p.1 ≠ p.2 ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = v) ∧ ¬ (p.1 ≠ p.2 ∧ ∃ x' y' : Fin n, (x' ≠ y' ∧ ∃ e : G.induce ({x'}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({x'}ᶜ : Set (Fin n)), z.1 = y' → (e z).1 = v) ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({y'}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = x')}.ncard < {p : Fin n × Fin n | (p.1 ≠ p.2 ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = v)}.ncard ∧ ∀ x y : Fin n, (x ≠ y ∧ ∃ e : G.induce ({x}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({x}ᶜ : Set (Fin n)), z.1 = y → (e z).1 = v) → ∀ g : G.induce ({x, y}ᶜ : Set (Fin n)) ≃g G.induce ({x, y}ᶜ : Set (Fin n)), ∀ z : ({x, y}ᶜ : Set (Fin n)), (G.neighborSet (g z).1).ncard = (G.neighborSet z.1).ncard) ∧ ¬ (∃ u v : Fin n, u ≠ v ∧ (∃ κ : G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({v}ᶜ : Set (Fin n)), ∀ z : ({u}ᶜ : Set (Fin n)), z.1 = v → (κ z).1 = u) ∧ {p : Fin n × Fin n | p.1 ≠ p.2 ∧ Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n))) ∧ ¬ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = v}.ncard < {p : Fin n × Fin n | p.1 ≠ p.2 ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = v}.ncard ∧ ∀ g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)), ∀ x : ({u, v}ᶜ : Set (Fin n)), (G.neighborSet (g x).1).ncard = (G.neighborSet x.1).ncard) ∧ ¬ (∃ a b : ℤ, (∀ x : Fin n, ∑ y : Fin n, Set.indicator (G.neighborSet x) (fun y => ((G.neighborSet y).ncard : ℤ)) y = a * ((G.neighborSet x).ncard : ℤ) + b) ∧ ∃ u' : Fin n, (∀ f : Fin n → ℤ, (∀ x : Fin n, ∑ y : Fin n, Set.indicator (G.neighborSet x) f y = (a - ((G.neighborSet u').ncard : ℤ)) * f x) → f = 0) ∧ ∃ u : Fin n, ∃ α : G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({u'}ᶜ : Set (Fin n)), ∃ x : ({u}ᶜ : Set (Fin n)), G.Adj u x.1 ∧ ¬ G.Adj u' (α x).1)) ∧ ¬ (∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ {p : Fin n × Fin n × Fin n | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ (∃ e : G.induce ({p.1, p.2.1}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)), ∀ t : ({p.1, p.2.1}ᶜ : Set (Fin n)), t.1 = p.2.2 → (e t).1 = w) ∧ (G.Adj u v → ((G.neighborSet p.1).ncard + 1 = (G.neighborSet v).ncard ∨ (G.neighborSet p.1).ncard = (G.neighborSet v).ncard)) ∧ (¬ G.Adj u v → ((G.neighborSet p.1).ncard = (G.neighborSet v).ncard ∨ (G.neighborSet p.1).ncard = (G.neighborSet v).ncard + 1)) ∧ ¬ ∃ x' y' z' : Fin n, (x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧ ∃ e : G.induce ({x'}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ t : ({x'}ᶜ : Set (Fin n)), (t.1 = y' → (e t).1 = v) ∧ (t.1 = z' → (e t).1 = w)) ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({y'}ᶜ : Set (Fin n)), ∀ t : ({p.1}ᶜ : Set (Fin n)), (t.1 = p.2.1 → (e t).1 = x') ∧ (t.1 = p.2.2 → (e t).1 = z')}.ncard < {p : Fin n × Fin n × Fin n | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ t : ({p.1}ᶜ : Set (Fin n)), (t.1 = p.2.1 → (e t).1 = v) ∧ (t.1 = p.2.2 → (e t).1 = w)}.ncard ∧ ∀ x y z : Fin n, (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∃ e : G.induce ({x}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ t : ({x}ᶜ : Set (Fin n)), (t.1 = y → (e t).1 = v) ∧ (t.1 = z → (e t).1 = w)) → ∀ g : G.induce ({x, y}ᶜ : Set (Fin n)) ≃g G.induce ({x, y}ᶜ : Set (Fin n)), (∀ t : ({x, y}ᶜ : Set (Fin n)), t.1 = z → (g t).1 = z) → (∀ t : ({x, y}ᶜ : Set (Fin n)), G.Adj x (g t).1 ↔ G.Adj x t.1) ∨ (∀ t : ({x, y}ᶜ : Set (Fin n)), (G.neighborSet (g t).1).ncard = (G.neighborSet t.1).ncard))) ∧ ¬ (∃ u v : Fin n, u ≠ v ∧ ∀ K : SimpleGraph (Fin n), (∃ τ : Fin n ≃ Fin n, ∀ x : Fin n, (G.neighborSet x).ncard = (K.neighborSet (τ x)).ncard ∧ ∑ y : Fin n, Set.indicator (G.neighborSet x) (fun y => ((G.neighborSet y).ncard : ℤ)) y = ∑ y : Fin n, Set.indicator (K.neighborSet (τ x)) (fun y => ((K.neighborSet y).ncard : ℤ)) y) → (∀ r s : Fin n, r ≠ s → Nonempty (G.induce ({r, s}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n))) → {p : Fin n × Fin n | p.1 ≠ p.2 ∧ ∃ e : K.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({r}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = s}.ncard = {p : Fin n × Fin n | p.1 ≠ p.2 ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({r}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = s}.ncard) → {p : Fin n × Fin n | p.1 ≠ p.2 ∧ Nonempty (K.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)))}.ncard = {p : Fin n × Fin n | p.1 ≠ p.2 ∧ Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)))}.ncard → Nonempty (G ≃g K)) ∧ ¬ (∀ D : SimpleGraph (Fin n), (∀ w y : Fin n, D.Adj w y → (∃ y₁ w₁ : Fin n, y₁ ≠ w ∧ y₁ ≠ y ∧ w₁ ≠ w ∧ w₁ ≠ y ∧ (G.Adj w y → (G.Adj w y₁ → (G.neighborSet y₁).ncard = (G.neighborSet y).ncard + 1) ∧ (¬ G.Adj w y₁ → (G.neighborSet y₁).ncard = (G.neighborSet y).ncard) ∧ (G.Adj y w₁ → (G.neighborSet w₁).ncard = (G.neighborSet w).ncard + 1) ∧ (¬ G.Adj y w₁ → (G.neighborSet w₁).ncard = (G.neighborSet w).ncard)) ∧ (¬ G.Adj w y → (G.Adj w y₁ → (G.neighborSet y₁).ncard = (G.neighborSet y).ncard) ∧ (¬ G.Adj w y₁ → (G.neighborSet y₁).ncard + 1 = (G.neighborSet y).ncard) ∧ (G.Adj y w₁ → (G.neighborSet w₁).ncard = (G.neighborSet w).ncard) ∧ (¬ G.Adj y w₁ → (G.neighborSet w₁).ncard + 1 = (G.neighborSet w).ncard)) ∧ Nonempty (G.induce ({w, y₁}ᶜ : Set (Fin n)) ≃g G.induce ({y, w₁}ᶜ : Set (Fin n))))) → (∀ v : Fin n, ∀ k : ℕ, {y : Fin n | D.Adj v y ∧ G.Adj v y ∧ (G.neighborSet y).ncard = k}.ncard = {y : Fin n | D.Adj v y ∧ ¬ G.Adj v y ∧ (G.neighborSet y).ncard = k}.ncard) → (∀ k : ℕ, k ≤ 4 → k < n → ∀ F : SimpleGraph (Fin k), {S : Finset (Fin n) | Nonempty ((symmDiff G D).induce (S : Set (Fin n)) ≃g F)}.ncard = {S : Finset (Fin n) | Nonempty (G.induce (S : Set (Fin n)) ≃g F)}.ncard) → Nonempty (G ≃g symmDiff G D))) ∧ ¬ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ k : ℕ, ∀ x : Fin n, w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f g : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} f x = 0) → (∀ k : ℕ, ∑ x : Fin n, g x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} g x = 0) → ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x : Fin n, a * f x + b * g x = 0) ∧ ¬ (∃ x : Fin n, ∀ w : ℕ → Fin n → ℤ, (∀ y : Fin n, w 0 y = 1) → (∀ k : ℕ, ∀ y : Fin n, w (k + 1) y = ∑ z : Fin n, Set.indicator {z : Fin n | G.Adj y z ∧ y ≠ x ∧ z ≠ x} (w k) z) → ∀ δ : Fin n → ℤ, δ x = 0 → (∀ y : Fin n, G.Adj x y → δ y = 0 ∨ δ y = -1) → (∀ y : Fin n, ¬ G.Adj x y → δ y = 0 ∨ δ y = 1) → (∀ j : ℕ, ∑ y : Fin n, Set.indicator {y : Fin n | {z : Fin n | G.Adj y z ∧ z ≠ x}.ncard = j} δ y = 0) → (∀ k : ℕ, ∑ y : Fin n, δ y * w k y = 0) → δ = 0)) ∧ (∃ τ : Fin n ≃ Fin n, (∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) ∧ ∀ τ : Fin n ≃ Fin n, ((∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)) → ¬ (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))).IsAcyclic

theorem cbody_faithful :
    Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic
      = Recon.ClassReconstructible CBody := rfl

variable {n : ℕ}

/-- Integral H1 (the body under `∃ τ` in C; same as in `S_found_matching_twist_normal_form`). -/
abbrev H1 (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : Prop :=
  (∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)

/-- The matching graph of τ. -/
abbrev MG (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))

/-- walk_degree_corank_one (the class negates it). -/
abbrev DWC1 (G : SimpleGraph (Fin n)) : Prop :=
  ∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ k : ℕ, ∀ x : Fin n, w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f g : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} f x = 0) → (∀ k : ℕ, ∑ x : Fin n, g x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} g x = 0) → ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x : Fin n, a * f x + b * g x = 0

/-- Swap clause of the window-2 conjunct. -/
abbrev W2Kappa (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∃ κ : G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({v}ᶜ : Set (Fin n)), ∀ z : ({u}ᶜ : Set (Fin n)), z.1 = v → (κ z).1 = u

/-- Count clause of the window-2 conjunct. -/
abbrev W2Count (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  {p : Fin n × Fin n | p.1 ≠ p.2 ∧ Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n))) ∧ ¬ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = v}.ncard < {p : Fin n × Fin n | p.1 ≠ p.2 ∧ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({u}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = v}.ncard

/-- Degree clause of the window-2 conjunct. -/
abbrev W2Deg (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∀ g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)), ∀ x : ({u, v}ᶜ : Set (Fin n)), (G.neighborSet (g x).1).ncard = (G.neighborSet x.1).ncard

/-- The window-2 conjunct (the class negates it). -/
abbrev Window2 (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ W2Kappa G u v ∧ W2Count G u v ∧ W2Deg G u v

/-- Body of the two_card conjunct at a pair. -/
abbrev TwoCardAt (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  (∀ T : Finset (Fin n), Nonempty (G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce (T : Set (Fin n))) → (T : Set (Fin n)) = {u, v}ᶜ) ∧ ∀ g : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)), ∃ h : G.induce ({u, v}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n)), (∀ x : ({u, v}ᶜ : Set (Fin n)), G.Adj v (h x).1 ↔ G.Adj v x.1) ∧ (∀ x : ({u, v}ᶜ : Set (Fin n)), G.Adj u (g (h x)).1 ↔ G.Adj u x.1)

/-- The two_card conjunct (the class negates it). -/
abbrev TwoCard (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ TwoCardAt G u v

/-- The pointed_pair conjunct (the class negates it). -/
abbrev PointedPair (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u : Fin n, ∀ j : ℕ, (∀ y : Fin n, G.Adj u y → (G.neighborSet y).ncard = j + 1 → ∀ x' y' : Fin n, (G.neighborSet x').ncard = (G.neighborSet u).ncard → x' ≠ y' → Nonempty (G.induce ({u, y}ᶜ : Set (Fin n)) ≃g G.induce ({x', y'}ᶜ : Set (Fin n))) → G.Adj x' y') ∨ (∀ y : Fin n, y ≠ u → ¬ G.Adj u y → (G.neighborSet y).ncard = j → ∀ x' y' : Fin n, (G.neighborSet x').ncard = (G.neighborSet u).ncard → x' ≠ y' → Nonempty (G.induce ({u, y}ᶜ : Set (Fin n)) ≃g G.induce ({x', y'}ᶜ : Set (Fin n))) → ¬ G.Adj x' y')

/-! ## Invariance under an automorphism -/

lemma deg_inv (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (x : Fin n) :
    (G.neighborSet (τ x)).ncard = (G.neighborSet x).ncard := by
  have h : G.neighborSet (τ x) = τ '' G.neighborSet x := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro hy
      refine ⟨τ.symm y, ?_, by simp⟩
      rw [← haut]
      simpa using hy
    · rintro ⟨z, hz, rfl⟩
      exact (haut x z).mpr hz
  rw [h, Set.ncard_image_of_injective _ τ.injective]

lemma walk_inv (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (w : ℕ → Fin n → ℤ)
    (hw0 : ∀ x : Fin n, w 0 x = 1)
    (hws : ∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) :
    ∀ (k : ℕ) (x : Fin n), w k (τ x) = w k x := by
  classical
  intro k
  induction k with
  | zero => intro x; rw [hw0, hw0]
  | succ k ih =>
    intro x
    rw [hws, hws, ← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Set.indicator_apply, SimpleGraph.mem_neighborSet, haut, ih]

/-- The antisymmetric integer vector `e_p - e_{τ p}`. -/
def av (τ : Fin n ≃ Fin n) (p : Fin n) : Fin n → ℤ :=
  fun x => (if x = p then 1 else 0) - (if x = τ p then 1 else 0)

lemma av_walk (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (w : ℕ → Fin n → ℤ)
    (hw0 : ∀ x : Fin n, w 0 x = 1)
    (hws : ∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y)
    (p : Fin n) (k : ℕ) : ∑ x : Fin n, av τ p x * w k x = 0 := by
  simp only [av, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [walk_inv G τ haut w hw0 hws]
  ring

lemma av_deg (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (p : Fin n) (j : ℕ) :
    ∑ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} (av τ p) x = 0 := by
  have h : ∀ x : Fin n, Set.indicator {x : Fin n | (G.neighborSet x).ncard = j} (av τ p) x =
      (if x = p then (if (G.neighborSet p).ncard = j then (1 : ℤ) else 0) else 0) -
        (if x = τ p then (if (G.neighborSet p).ncard = j then (1 : ℤ) else 0) else 0) := by
    intro x
    have hd := deg_inv G τ haut p
    rw [Set.indicator_apply]
    by_cases h1 : x = p
    · subst h1
      by_cases hj : (G.neighborSet x).ncard = j <;> simp [av, hj]
    · by_cases h2 : x = τ p
      · subst h2
        by_cases hj : (G.neighborSet p).ncard = j <;> simp [av, hj, hd, h1]
      · simp [av, h1, h2]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]

/-! ## DWC1: redundant in C, and the direction check -/

/-- An involutive automorphism with two distinct moved pairs refutes DWC1. -/
theorem not_dwc1_of_two_pairs (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x : Fin n, τ (τ x) = x)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (p q : Fin n) (hp : τ p ≠ p) (hq : τ q ≠ q) (hqp : q ≠ p) (hqp' : q ≠ τ p) :
    ¬ DWC1 G := by
  intro h
  let w : ℕ → Fin n → ℤ := fun k =>
    Nat.rec (fun _ => 1) (fun _ wk x => ∑ y : Fin n, Set.indicator (G.neighborSet x) wk y) k
  have hw0 : ∀ x : Fin n, w 0 x = 1 := fun _ => rfl
  have hws : ∀ (k : ℕ) (x : Fin n),
      w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y := fun _ _ => rfl
  obtain ⟨a, b, hab, hz⟩ := h w hw0 hws (av τ p) (av τ q)
    (av_walk G τ haut w hw0 hws p) (av_deg G τ haut p)
    (av_walk G τ haut w hw0 hws q) (av_deg G τ haut q)
  have hpq' : p ≠ τ q := fun e => hqp' (by rw [e, hinv])
  have ha : a = 0 := by
    have := hz p
    simpa [av, hp.symm, hqp.symm, hpq'] using this
  have hb : b = 0 := by
    have := hz q
    simpa [av, hq.symm, hqp, hqp'] using this
  rcases hab with h | h
  · exact h ha
  · exact h hb

lemma two_pairs_aux (τ : Fin n ≃ Fin n) (hinv : ∀ x : Fin n, τ (τ x) = x) (i j : Fin n)
    (hi : i < τ i) (hj : j < τ j) (hij : i ≠ j) :
    ∃ p q : Fin n, τ p ≠ p ∧ τ q ≠ q ∧ q ≠ p ∧ q ≠ τ p := by
  refine ⟨i, j, hi.ne', hj.ne', hij.symm, fun e => ?_⟩
  subst e
  rw [hinv] at hj
  exact lt_asymm hi hj

/-- A matching graph with a cycle has two distinct moved pairs. -/
lemma two_pairs_of_cyclic (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x : Fin n, τ (τ x) = x) (hc : ¬ (MG G τ).IsAcyclic) :
    ∃ p q : Fin n, τ p ≠ p ∧ τ q ≠ q ∧ q ≠ p ∧ q ≠ τ p := by
  by_contra hno
  apply hc
  have hbot : MG G τ = ⊥ := by
    ext i j
    simp only [SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hij, h | h⟩
    · exact hno (two_pairs_aux τ hinv i j h.1 h.2.1 hij)
    · exact hno (two_pairs_aux τ hinv j i h.1 h.2.1 hij.symm)
  rw [hbot]
  exact SimpleGraph.isAcyclic_bot

/-- The last two conjuncts of C imply its conjunct ¬DWC1: that conjunct is redundant in C. -/
theorem not_dwc1_of_h1_cyclic (G : SimpleGraph (Fin n))
    (hex : ∃ τ : Fin n ≃ Fin n, H1 G τ)
    (hall : ∀ τ : Fin n ≃ Fin n, H1 G τ → ¬ (MG G τ).IsAcyclic) : ¬ DWC1 G := by
  obtain ⟨τ, hτ⟩ := hex
  obtain ⟨p, q, hp, hq, hqp, hqp'⟩ := two_pairs_of_cyclic G τ hτ.1 (hall τ hτ)
  exact not_dwc1_of_two_pairs G τ hτ.1 hτ.2.1 p q hp hq hqp hqp'

/-- Direction check: integral H1 with at most one moved pair FORCES DWC1.  (Only the
antisymmetry clause of H1 is used.) -/
theorem dwc1_of_le_one_pair (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hanti : ∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)
    (p : Fin n) (hone : ∀ x : Fin n, τ x ≠ x → x = p ∨ x = τ p) : DWC1 G := by
  intro w hw0 hws f g hf1 hf2 hg1 hg2
  have af := hanti w hw0 hws f hf1 hf2
  have ag := hanti w hw0 hws g hg1 hg2
  have fix : ∀ (h : Fin n → ℤ), (∀ x, h (τ x) = -h x) → ∀ x, τ x = x → h x = 0 := by
    intro h ah x hx
    have := ah x
    rw [hx] at this
    omega
  by_cases hz : f p = 0 ∧ g p = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, fun x => ?_⟩
    have hfx : f x = 0 := by
      by_cases hx : τ x = x
      · exact fix f af x hx
      · rcases hone x hx with rfl | rfl
        · exact hz.1
        · rw [af, hz.1, neg_zero]
    rw [hfx]
    ring
  · refine ⟨g p, -f p, ?_, fun x => ?_⟩
    · by_contra hcon
      push Not at hcon
      exact hz ⟨by simpa using hcon.2, hcon.1⟩
    · by_cases hx : τ x = x
      · rw [fix f af x hx, fix g ag x hx]
        ring
      · rcases hone x hx with rfl | rfl
        · ring
        · rw [af, ag]
          ring

/-! ## Induced isomorphisms from an automorphism; window 2 -/

/-- An automorphism (given as an `Equiv` preserving adjacency) restricts to induced subgraphs. -/
def induceIso (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (s t : Set (Fin n))
    (h : ∀ a : Fin n, a ∈ s ↔ τ a ∈ t) : G.induce s ≃g G.induce t :=
  { toEquiv := τ.subtypeEquiv h
    map_rel_iff' := by
      intro a b
      exact haut a.1 b.1 }

lemma induceIso_apply (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (s t : Set (Fin n))
    (h : ∀ a : Fin n, a ∈ s ↔ τ a ∈ t) (z : s) : (induceIso G τ haut s t h z).1 = τ z.1 := rfl

/-- The swap clause of window 2 holds at every pair `{i, τ i}`, for any involutive
automorphism. -/
theorem w2_kappa (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x : Fin n, τ (τ x) = x)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i : Fin n) :
    W2Kappa G i (τ i) := by
  refine ⟨induceIso G τ haut ({i}ᶜ) ({τ i}ᶜ) (fun a => by simp), fun z hz => ?_⟩
  rw [induceIso_apply, hz, hinv]

/-- In a graph negating window 2, at every moved pair the count clause or the degree clause
fails. -/
theorem window2_residual (G : SimpleGraph (Fin n)) (hw2 : ¬ Window2 G) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x : Fin n, τ (τ x) = x)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i : Fin n) (hi : τ i ≠ i) :
    ¬ (W2Count G i (τ i) ∧ W2Deg G i (τ i)) :=
  fun h => hw2 ⟨i, τ i, hi.symm, w2_kappa G τ hinv haut i, h.1, h.2⟩

/-- If the 2-card `G - {i, τ i}` occurs only at the pair `{i, τ i}`, the count clause of
window 2 holds there (the left set is empty, the right one contains `(i, τ i)`). -/
theorem w2count_of_unique (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x : Fin n, τ (τ x) = x)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i : Fin n) (hi : τ i ≠ i)
    (huniq : ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
      Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({i, τ i}ᶜ : Set (Fin n))) →
      p = (i, τ i) ∨ p = (τ i, i)) : W2Count G i (τ i) := by
  have hR1 : ∃ e : G.induce ({i}ᶜ : Set (Fin n)) ≃g G.induce ({i}ᶜ : Set (Fin n)),
      ∀ z : ({i}ᶜ : Set (Fin n)), z.1 = τ i → (e z).1 = τ i := ⟨Iso.refl, fun z hz => hz⟩
  have hmem : ∀ a : Fin n, a ∈ ({τ i}ᶜ : Set (Fin n)) ↔ τ a ∈ ({i}ᶜ : Set (Fin n)) := by
    intro a
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h e
      exact h (by rw [← e, hinv])
    · intro h e
      exact h (by rw [e, hinv])
  have hR2 : ∃ e : G.induce ({τ i}ᶜ : Set (Fin n)) ≃g G.induce ({i}ᶜ : Set (Fin n)),
      ∀ z : ({τ i}ᶜ : Set (Fin n)), z.1 = i → (e z).1 = τ i :=
    ⟨induceIso G τ haut _ _ hmem, fun z hz => by rw [induceIso_apply, hz]⟩
  have hL : {p : Fin n × Fin n | p.1 ≠ p.2 ∧ Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({i, τ i}ᶜ : Set (Fin n))) ∧ ¬ ∃ e : G.induce ({p.1}ᶜ : Set (Fin n)) ≃g G.induce ({i}ᶜ : Set (Fin n)), ∀ z : ({p.1}ᶜ : Set (Fin n)), z.1 = p.2 → (e z).1 = τ i} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro p ⟨hne, hiso, hnot⟩
    rcases huniq p hne hiso with rfl | rfl
    · exact hnot hR1
    · exact hnot hR2
  unfold W2Count
  rw [hL, Set.ncard_empty]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨(i, τ i), hi.symm, hR1⟩

/-! ## two_card: its negation is automatic off τ-invariant pairs and at non-twin τ-pairs -/

theorem not_two_card_at_of_moved (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (u v : Fin n)
    (hmv : ({τ u, τ v} : Set (Fin n)) ≠ {u, v}) : ¬ TwoCardAt G u v := by
  rintro ⟨huniq, -⟩
  have hT : ((({τ u, τ v} : Finset (Fin n))ᶜ : Finset (Fin n)) : Set (Fin n)) = {τ u, τ v}ᶜ := by
    ext a
    simp [and_comm]
  have h := huniq (({τ u, τ v} : Finset (Fin n))ᶜ)
    ⟨induceIso G τ haut _ _ (fun a => by
      rw [hT]
      simp [τ.injective.eq_iff])⟩
  rw [hT] at h
  exact hmv (compl_injective h)

theorem not_two_card_at_pair (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x : Fin n, τ (τ x) = x)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (i : Fin n)
    (hnt : ∃ x : Fin n, x ≠ i ∧ x ≠ τ i ∧ ¬ (G.Adj i x ↔ G.Adj (τ i) x)) :
    ¬ TwoCardAt G i (τ i) := by
  rintro ⟨-, haut2⟩
  obtain ⟨x, hxi, hxti, hx⟩ := hnt
  have hmem : ∀ a : Fin n, a ∈ ({i, τ i}ᶜ : Set (Fin n)) ↔ τ a ∈ ({i, τ i}ᶜ : Set (Fin n)) := by
    intro a
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h2 (by rw [← e, hinv]), fun e => h1 (τ.injective e)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h2 (by rw [e]), fun e => h1 (by rw [e, hinv])⟩
  obtain ⟨h, hv, hu⟩ := haut2 (induceIso G τ haut _ _ hmem)
  let z : ({i, τ i}ᶜ : Set (Fin n)) := ⟨x, by simp [hxi, hxti]⟩
  have h1 := hv z
  have h2 := hu z
  rw [induceIso_apply] at h2
  have h3 : G.Adj i (τ (h z).1) ↔ G.Adj (τ i) (h z).1 := by
    rw [← haut i (τ (h z).1), hinv]
  exact hx (h2.symm.trans (h3.trans h1))

/-- ¬two_card is automatic for an involutive automorphism with at most one fixed point and no
twin pair `{i, τ i}`. -/
theorem not_two_card_of_structure (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x : Fin n, τ (τ x) = x)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y)
    (hfix : ∀ u v : Fin n, τ u = u → τ v = v → u = v)
    (hnt : ∀ i : Fin n, τ i ≠ i → ∃ x : Fin n, x ≠ i ∧ x ≠ τ i ∧ ¬ (G.Adj i x ↔ G.Adj (τ i) x)) :
    ¬ TwoCard G := by
  rintro ⟨u, v, huv, h⟩
  by_cases hmv : ({τ u, τ v} : Set (Fin n)) = {u, v}
  · rcases Set.pair_eq_pair_iff.mp hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv (hfix u v h1 h2)
    · subst h1
      exact not_two_card_at_pair G τ hinv haut u (hnt u huv.symm) h
  · exact not_two_card_at_of_moved G τ haut u v hmv h

/-! ## pointed_pair and walk_rigid_apex: what their negations demand -/

/-- ¬pointed_pair forces at every vertex a neighbour of degree `j + 1` and a non-neighbour of
degree `j` (no involution needed). -/
theorem pointed_pair_degree_gap (G : SimpleGraph (Fin n)) (hpp : ¬ PointedPair G) (u : Fin n) :
    ∃ j : ℕ, (∃ y : Fin n, G.Adj u y ∧ (G.neighborSet y).ncard = j + 1) ∧
      (∃ y : Fin n, y ≠ u ∧ ¬ G.Adj u y ∧ (G.neighborSet y).ncard = j) := by
  by_contra hno
  apply hpp
  refine ⟨u, fun j => ?_⟩
  by_cases h1 : ∃ y : Fin n, G.Adj u y ∧ (G.neighborSet y).ncard = j + 1
  · right
    intro y hy hna hdeg
    exact absurd ⟨j, h1, y, hy, hna, hdeg⟩ hno
  · left
    intro y hy hdeg
    exact absurd ⟨y, hy, hdeg⟩ h1

/-- At a τ-fixed apex `x`, a sign-compatible neighbourhood perturbation `δ` (the witness shape
of ¬walk_rigid_apex) is never τ-antisymmetric unless it is zero. -/
theorem wra_delta_not_anti (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (haut : ∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) (x : Fin n) (hx : τ x = x)
    (δ : Fin n → ℤ)
    (hadj : ∀ y : Fin n, G.Adj x y → δ y = 0 ∨ δ y = -1)
    (hnadj : ∀ y : Fin n, ¬ G.Adj x y → δ y = 0 ∨ δ y = 1)
    (hanti : ∀ y : Fin n, δ (τ y) = -δ y) : δ = 0 := by
  funext y
  have hiff : G.Adj x (τ y) ↔ G.Adj x y := by
    have := haut x y
    rwa [hx] at this
  have ha := hanti y
  by_cases hy : G.Adj x y
  · rcases hadj y hy with h | h
    · exact h
    · rcases hadj (τ y) (hiff.mpr hy) with h' | h' <;> simp only [Pi.zero_apply] <;> omega
  · rcases hnadj y hy with h | h
    · exact h
    · rcases hnadj (τ y) (fun c => hy (hiff.mp c)) with h' | h' <;>
        simp only [Pi.zero_apply] <;> omega

/-! ## The bundle from `CBody`, the blocker, and its conditional consumer -/

/-- Necessary conditions on every member of the class of C, from `CBody` itself. -/
theorem c_necessary (G : SimpleGraph (Fin n)) (h : CBody n G) :
    (∃ τ : Fin n ≃ Fin n, H1 G τ) ∧
    (∀ τ : Fin n ≃ Fin n, H1 G τ →
      (∃ p q : Fin n, τ p ≠ p ∧ τ q ≠ q ∧ q ≠ p ∧ q ≠ τ p) ∧
      (∀ i : Fin n, τ i ≠ i → ¬ (W2Count G i (τ i) ∧ W2Deg G i (τ i)))) ∧
    (∀ u : Fin n, ∃ j : ℕ, (∃ y : Fin n, G.Adj u y ∧ (G.neighborSet y).ncard = j + 1) ∧
      (∃ y : Fin n, y ≠ u ∧ ¬ G.Adj u y ∧ (G.neighborSet y).ncard = j)) := by
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, _, hpp, _⟩, _, hw2, _⟩, _⟩, _, _⟩, _, _⟩, hex, hall⟩ := h
  refine ⟨hex, fun τ hτ => ⟨two_pairs_of_cyclic G τ hτ.1 (hall τ hτ), fun i hi => ?_⟩,
    fun u => pointed_pair_degree_gap G hpp u⟩
  exact window2_residual G hw2 τ hτ.1 hτ.2.1 i hi

/-- The class of C contains no graph having, for some H1 involution, a moved pair whose 2-card
is unique and degree-rigid: every member needs an accidental 2-card coincidence or a
degree-changing automorphism of `G - {i, τ i}` at EVERY moved pair. -/
theorem c_no_rigid_pair (G : SimpleGraph (Fin n)) (h : CBody n G) (τ : Fin n ≃ Fin n)
    (hτ : H1 G τ) (i : Fin n) (hi : τ i ≠ i) :
    ¬ ((∀ p : Fin n × Fin n, p.1 ≠ p.2 →
        Nonempty (G.induce ({p.1, p.2}ᶜ : Set (Fin n)) ≃g G.induce ({i, τ i}ᶜ : Set (Fin n))) →
        p = (i, τ i) ∨ p = (τ i, i)) ∧ W2Deg G i (τ i)) := fun hc =>
  ((c_necessary G h).2.1 τ hτ).2 i hi ⟨w2count_of_unique G τ hτ.1 hτ.2.1 i hi hc.1, hc.2⟩

/-- The conjunct ¬DWC1 of `CBody` is re-derived from its last two conjuncts only (`hdwc` is
extracted just to check that the abbrev `DWC1` matches the conjunct; it is not used). -/
theorem c_dwc1_redundant (G : SimpleGraph (Fin n)) (h : CBody n G) : ¬ DWC1 G := by
  obtain ⟨⟨_, hdwc, _⟩, hex, hall⟩ := h
  have _hsame : ¬ DWC1 G := hdwc
  exact not_dwc1_of_h1_cyclic G hex hall

/-- Fidelity pin: the abbrevs `TwoCard` and `PointedPair` are the fifth and sixth conjuncts of
`CBody`. -/
theorem c_two_card_pointed (G : SimpleGraph (Fin n)) (h : CBody n G) :
    ¬ TwoCard G ∧ ¬ PointedPair G := by
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, htwo, hpp, _⟩, _, _, _⟩, _⟩, _, _⟩, _, _⟩, _, _⟩ := h
  exact ⟨htwo, hpp⟩

/-- STATEMENT ONLY (no proof attempted; truth unknown).  The weakest window-2 statement that would
close C: every member of the class has an involutive automorphism and a moved pair at which
the count and degree clauses of window 2 both hold. -/
def Window2PairBlocker : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), CBody n G →
    ∃ (τ : Fin n ≃ Fin n) (i : Fin n), (∀ x : Fin n, τ (τ x) = x) ∧
      (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ τ i ≠ i ∧
      W2Count G i (τ i) ∧ W2Deg G i (τ i)

/-- Conditional consumer: the blocker empties the class, hence gives the frozen statement. -/
theorem closes_of_blocker (hB : Window2PairBlocker) :
    Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic := by
  intro n hn G hG
  exfalso
  obtain ⟨τ, i, hinv, haut, hi, hc, hd⟩ := hB n hn G hG
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, _, _, _⟩, _, hw2, _⟩, _⟩, _, _⟩, _, _⟩, _, _⟩ := hG
  exact window2_residual G hw2 τ hinv haut i hi ⟨hc, hd⟩

end Recon.Scratch.H1ConsistencyR28

#print axioms Recon.Scratch.H1ConsistencyR28.cbody_faithful
#print axioms Recon.Scratch.H1ConsistencyR28.dwc1_of_le_one_pair
#print axioms Recon.Scratch.H1ConsistencyR28.not_dwc1_of_two_pairs
#print axioms Recon.Scratch.H1ConsistencyR28.not_dwc1_of_h1_cyclic
#print axioms Recon.Scratch.H1ConsistencyR28.w2_kappa
#print axioms Recon.Scratch.H1ConsistencyR28.window2_residual
#print axioms Recon.Scratch.H1ConsistencyR28.not_two_card_of_structure
#print axioms Recon.Scratch.H1ConsistencyR28.pointed_pair_degree_gap
#print axioms Recon.Scratch.H1ConsistencyR28.wra_delta_not_anti
#print axioms Recon.Scratch.H1ConsistencyR28.c_necessary
#print axioms Recon.Scratch.H1ConsistencyR28.c_no_rigid_pair
#print axioms Recon.Scratch.H1ConsistencyR28.c_dwc1_redundant
#print axioms Recon.Scratch.H1ConsistencyR28.c_two_card_pointed
#print axioms Recon.Scratch.H1ConsistencyR28.closes_of_blocker
