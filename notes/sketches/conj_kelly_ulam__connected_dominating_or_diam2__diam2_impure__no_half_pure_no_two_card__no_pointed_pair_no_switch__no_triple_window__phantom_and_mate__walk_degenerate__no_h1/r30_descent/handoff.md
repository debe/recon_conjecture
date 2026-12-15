# Round 30 descent sitting: handoff

**Status: stopped at a conclusion, not at the budget** (about one hour of wall clock of the
2.5 hours). Two outcomes, both with compiled Lean:

1. **Clean kill of descent by legal changes.** Lowering the relative support by changing
   the family (card automorphisms, realignment, cocycle composition) is a restatement of
   the leaf, and its move set is empty on a part of the leaf.
2. **A different descent that does compile: descent in the order.** At a minimal pair
   whose common exterior map extends to the cards of the support, the support is a module
   and carries a strictly smaller hypomorphic, nonisomorphic pair. The extra hypothesis
   (`Extends`, or `Coherent` after the legal change) is isolated as the exact blocker.

The frozen leaf is unchanged and open. Nothing here is checked: all files are Scratch
drafts that compile locally (exit 0, axioms within `propext`, `Classical.choice`,
`Quot.sound`). No gate operation, no commit, no ledger change except the lease heartbeat
(`r30-descent`). Rung 3 (`ThreeCycleBothHoles`) and rung 4 were not worked.

## Files and reproduction

```sh
STEP=conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1
cd lean && lake env lean Recon/Scratch/$STEP/r30_descent.lean           # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_descent_barrier.lean   # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_descent_leaf.lean      # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_descent_exterior.lean  # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_descent_latin.lean     # exit 0
```

| Scratch source | archive copy | SHA-256 |
|---|---|---|
| `r30_descent.lean` | `descent.lean.txt` | `0de845bca83ed51f233c87f3cce7b10cd7787306924f0b25da04f1f14b6b4600` |
| `r30_descent_barrier.lean` | `barrier.lean.txt` | `7f4758735c9ad8a953907c591d9716934d775672741b98e6130b7bc4f618f3d6` |
| `r30_descent_leaf.lean` | `leaf.lean.txt` | `dd782cb07c8b8ef23208f4ec68896f79346d6e67e8295362438593a9ae766f65` |
| `r30_descent_exterior.lean` | `exterior.lean.txt` | `b9eec1ba19226c2e66eebda137ec732ae2ff0eb3217b482b40efe5e4e70be790` |
| `r30_descent_latin.lean` | `latin.lean.txt` | `7fc7048ba54e4c71ae4ff7e823804606c659b804e60dcb70bbfe27fb6b23a05e` |
| `r30_descent_axioms.lean` | `descent_axioms.lean.txt` | `8bb1ae1f3e83666e7ee2b24a12fb60c123fb62737c6a00f4f6138991afd26b4a` |
| `r30_descent_barrier_axioms.lean` | `barrier_axioms.lean.txt` | `842130fcf1288e20df9e65b548e50c8072582ae1e964611d0f677e49c5fc07f5` |
| `r30_descent_leaf_axioms.lean` | `leaf_axioms.lean.txt` | `9242d571c20fb273abfcbb17103ba8d69e1e6521ea8f8aa4d1caee2ddbabd86d` |
| `r30_descent_exterior_axioms.lean` | `exterior_axioms.lean.txt` | `ff7f78e54fb5247099213b0605a744d0f043d78a66050a97487f585a21a13b85` |
| `r30_descent_latin_axioms.lean` | `latin_axioms.lean.txt` | `fa6acd38e0bff86fde095b1d2442a3811849d07550911a7f9acbbb05becbc6ab` |

`compile.log` (2026-12-15, 08:13 UTC) holds the commands, hashes, exit codes (all 0, no
warnings) and 76 `#print axioms` lines, none outside the three standard axioms. The
`_axioms` files are the sources plus `#print axioms` lines. Whole proofs compile, not only
statements; no `sorry`, `admit` or `native_decide` in any file.

Imports: `Mathlib`, the leaf statement module (and the parent statement module in the
leaf file), and the checked `L_…__pointed_pair_symmetric` (`extE`, `extE_a`, `extE_ne`,
`extE_adj`, `isoOn`, `deg_extE`, `deg_T0`, `ncard_sum`); the barrier file also imports the
checked `L_kelly_card_edges_add_degree` and `L_kelly_edge_count`. `extend_of_source_aut`
is copied verbatim from the local round 30 fullcard draft (not a checked import). Scratch
files do not import each other; `targetRel` is redefined identically where needed.

Throughout: `p_t := extE (e t)` is the filled map of the card at `t`,
`targetRel e f := (extE f).symm.trans (extE e)`, and
`Finset.card (targetRel (e x) (e y)).support = (Dfin e x y).card` (`support_card`), where
`Dfin e x y` is the set of source vertices at which `p_x` and `p_y` disagree.

---

## Part 1. Descent by legal changes: the kill (`r30_descent.lean`, `_barrier`, `_leaf`)

Namespace `Recon.R30Descent` unless stated.

```lean
def NearIso (G H : SimpleGraph (Fin n)) (x u : Fin n) (p : Equiv.Perm (Fin n)) : Prop :=
  p x = u ∧ ∀ a b, a ≠ x → b ≠ x → (H.Adj (p a) (p b) ↔ G.Adj a b)
theorem nearIso_iff (p : Equiv.Perm (Fin n)) :
    NearIso G H x u p ↔ ∃ e : Recon.card G x ≃g Recon.card H u, extE e = p
def RigidDeck (G : SimpleGraph (Fin n)) : Prop :=
  (∀ x, ∀ a : Recon.card G x ≃g Recon.card G x, a = SimpleGraph.Iso.refl) ∧
  ∀ x y, Nonempty (Recon.card G x ≃g Recon.card G y) → x = y
```

The legal changes are exactly coset translations:

```lean
theorem same_card_change (e e' : Recon.card G x ≃g Recon.card H u) :
    ∃ a : Recon.card G x ≃g Recon.card G x,
      e' = a.trans e ∧ extE e' = (extE a).trans (extE e) ∧ NearIso G G x x (extE a)
theorem realign_change (e : Recon.card G x ≃g Recon.card H u)
    (e' : Recon.card G x ≃g Recon.card H u') :
    ∃ b : Recon.card H u ≃g Recon.card H u',
      e' = e.trans b ∧ extE e' = (extE e).trans (extE b) ∧ NearIso H H u u' (extE b)
theorem pair_extends_to_family …   -- any two card maps with distinct holes on both sides
                                   -- sit in one family, so the potential lives on pairs
theorem transfer_iff_aut (e : Recon.card G x ≃g Recon.card H u) (b : Equiv.Perm (Fin n))
    (hwu : w ≠ u) (hb : NearIso H H w w' b) :
    NearIso G H x (b u) ((extE e).trans b) ↔ ∀ a c, H.Adj (b a) (b c) ↔ H.Adj a c
theorem targetRel_conj …  -- a common correction only conjugates: same support size
```

The kill:

```lean
theorem legalDescent_iff (C) : LegalDescent C ↔ Recon.ClassReconstructible C
theorem minDescent_iff (C) : MinDescent C ↔ Recon.ClassReconstructible C
theorem anyDescent_iff (C) (Φ : ∀ n G H σ, (∀ t, Recon.card G t ≃g Recon.card H (σ t)) → ℕ) :
    (∀ n, 3 ≤ n → ∀ G H, C n G → ¬ Nonempty (G ≃g H) → ∀ σ e,
        ∃ σ' e', Φ n G H σ' e' < Φ n G H σ e) ↔ Recon.ClassReconstructible C
theorem rigid_family_unique (hR : RigidDeck G) (σ σ') (e) (e') :
    σ = σ' ∧ ∀ t, extE (e t) = extE (e' t)
theorem rigid_potential_constant (hR : RigidDeck G) {β : Type*}
    (Φ : (Fin n → Equiv.Perm (Fin n)) → β) (σ σ') (e) (e') :
    Φ (fun t => extE (e t)) = Φ (fun t => extE (e' t))
theorem rigid_no_descent_at_min (hR : RigidDeck G) …   -- no strictly smaller pair exists
theorem one_card_descent_iff (e : Recon.card G x ≃g Recon.card H u)
    (f : Recon.card G y ≃g Recon.card H v) :
    (∃ e' : Recon.card G x ≃g Recon.card H u,
      Finset.card (targetRel e' f).support < Finset.card (targetRel e f).support) ↔
    ∃ b : Equiv.Perm (Fin n), NearIso H H u u b ∧
      Finset.card (b * targetRel e f).support < Finset.card (targetRel e f).support
theorem swap_descent …, inner_twin_descent …, min_inner_distinguisher …  -- twin instance
theorem rigid_iso_iff_collision (hn : 3 ≤ n) (hR : RigidDeck G) (σ) (e) :
    Nonempty (G ≃g H) ↔ ∃ x y, x ≠ y ∧ extE (e x) = extE (e y)
theorem rigid_class_iff_collision (C) : …   -- the rigid part of a class, as a collision
theorem split_by_rigid_deck (C) : …
```

`LegalDescent C`: in every nonisomorphic pair with `C n G`, for every family and pair
`x ≠ y`, some family and pair has strictly smaller relative support. `MinDescent C` asks
this only at a global minimum. Both are equivalent to the class statement with no graph
theory in the proof; so is descent on any ℕ-valued potential.

The leaf (namespace `Recon.R30DescentLeaf`; `ParentPred` and `H1Involution` are pasted
verbatim from the frozen statements and tied to them by `rfl`):

```lean
theorem leaf_statement_eq : Recon.Statements.S_<leaf> =
    Recon.ClassReconstructible (fun n G => ParentPred n G ∧ ¬ H1Involution n G) := rfl
theorem rigid_parent_no_h1 (hP : ParentPred n G) (hR : RigidDeck G) : ¬ H1Involution n G
theorem leaf_covers_rigid_parent : Recon.Statements.S_<leaf> →
    Recon.ClassReconstructible (fun n G => ParentPred n G ∧ RigidDeck G)
```

Seed (namespace `Recon.R30Forcing`, definition byte-identical to
`r30_forcing/barrier.type.lean.txt`): `theorem witnessCorrectionBarrier :
WitnessCorrectionBarrier` compiles, all three conjuncts. It is unreviewed.

Why this is a kill. (a) The descent statement is the leaf. (b) The only moves are card
automorphisms and realignments; a correction found on one card transfers to another only
if it is an automorphism of `H`, and then it only conjugates. (c) With `RigidDeck` the
family is unique and every potential is constant; the leaf contains every rigid-deck
member of its parent class. (d) Where moves exist, the one-card step exists exactly when
a card automorphism shortens the relative map, and the transposition instance is the
equal-trace (twin) case already met at rung 3. Minimality of the support inside one pair
`(G, H)` supplies no induction hypothesis, because the smaller object is not an instance
of the theorem.

---

## Part 2. Descent in the order (`r30_descent_exterior.lean`, namespace `Recon.R30Exterior`)

The smaller object is now an instance of the theorem: a hypomorphic pair on fewer
vertices.

Definitions (all compiled):

```lean
def Dfin (e) (x y : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a => extE (e x) a ≠ extE (e y) a
def Sfin (e) (x y : Fin n) : Finset (Fin n) := (Dfin e x y).image (extE (e x))
def MinPair (e) (x y : Fin n) : Prop :=          -- local minimality, inside the support
  ∀ z z', z ∈ Dfin e x y → z' ∈ Dfin e x y → z ≠ z' →
    Finset.card (targetRel (e x) (e y)).support ≤ Finset.card (targetRel (e z) (e z')).support
def Coherent (e) (x y : Fin n) : Prop :=
  ∀ z, z ∈ Dfin e x y → ∀ a, a ∉ Dfin e x y → extE (e z) a = extE (e x) a
def UniqueExterior (G H) (e) (x y : Fin n) : Prop := ∀ g : Fin n → Fin n,
  (∀ a b, a ∉ Dfin e x y → b ∉ Dfin e x y → g a = g b → a = b) →
  (∀ a b, a ∉ Dfin e x y → b ∉ Dfin e x y → (H.Adj (g a) (g b) ↔ G.Adj a b)) →
  ∀ a, a ∉ Dfin e x y → g a = extE (e x) a
def GlobalMin (e) (x y : Fin n) : Prop :=        -- minimum over all families, same σ
  ∀ (e' : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (z z' : Fin n), z ≠ z' →
    Finset.card (targetRel (e x) (e y)).support ≤ Finset.card (targetRel (e' z) (e' z')).support
def Extends (e) (x y : Fin n) : Prop :=
  ∀ z, z ∈ Dfin e x y → ∃ f : Recon.card G z ≃g Recon.card H (σ z),
    ∀ a, a ∉ Dfin e x y → extE f a = extE (e x) a
```

Theorems (all compiled, variables `{e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)} {x y}`):

```lean
lemma latin (hmin : MinPair e x y) (hA : Coherent e x y) (hz : z ∈ Dfin e x y)
    (hz' : z' ∈ Dfin e x y) (hne : z ≠ z') (ha : a ∈ Dfin e x y) :
    extE (e z) a ≠ extE (e z') a
theorem support_is_module (hmin : MinPair e x y) (hA : Coherent e x y)
    (h3 : 3 ≤ (Dfin e x y).card) (ha : a ∈ Dfin e x y) (ha' : a' ∈ Dfin e x y)
    (hb : b ∉ Dfin e x y) : G.Adj a b ↔ G.Adj a' b
theorem small_hypomorphic (hA : Coherent e x y) :
    Recon.Hypomorphic (G.induce (Dfin e x y : Set (Fin n))) (H.induce (Sfin e x y : Set (Fin n)))
theorem glue (hmin : MinPair e x y) (hA : Coherent e x y) (h3 : 3 ≤ (Dfin e x y).card)
    (ψ : G.induce (Dfin e x y : Set (Fin n)) ≃g H.induce (Sfin e x y : Set (Fin n))) :
    Nonempty (G ≃g H)
theorem card_ge_three (hn : 3 ≤ n) (hxy : x ≠ y) (hmin : MinPair e x y)
    (hA : Coherent e x y) (hnon : ¬ Nonempty (G ≃g H)) : 3 ≤ (Dfin e x y).card

theorem exterior_rigid_descent (hn : 3 ≤ n) (hxy : x ≠ y) (hmin : MinPair e x y)
    (hA : Coherent e x y) (hnon : ¬ Nonempty (G ≃g H)) :
    3 ≤ (Dfin e x y).card ∧
    Recon.Hypomorphic (G.induce (Dfin e x y : Set (Fin n)))
      (H.induce (Sfin e x y : Set (Fin n))) ∧
    ¬ Nonempty (G.induce (Dfin e x y : Set (Fin n)) ≃g H.induce (Sfin e x y : Set (Fin n)))

theorem exterior_rigid_reconstruct (hn : 3 ≤ n) (hxy : x ≠ y) (hmin : MinPair e x y)
    (hA : Coherent e x y)
    (hRC : 3 ≤ (Dfin e x y).card →
      ∀ A : SimpleGraph (Fin (Dfin e x y).card), Recon.Reconstructible A) :
    Nonempty (G ≃g H)
theorem exterior_unique_reconstruct …   -- same with (hU : UniqueExterior G H e x y)
theorem exterior_extend_reconstruct (hn : 3 ≤ n) (hxy : x ≠ y) (hG : GlobalMin e x y)
    (hE : Extends e x y) (hRC : …same…) : Nonempty (G ≃g H)
theorem exterior_induction_step (hn : 3 ≤ n) (hxy : x ≠ y) (hG : GlobalMin e x y)
    (hE : Extends e x y) (hlt : (Dfin e x y).card < n)
    (hIH : ∀ m : ℕ, 3 ≤ m → m < n → ∀ A : SimpleGraph (Fin m), Recon.Reconstructible A) :
    Nonempty (G ≃g H)
theorem exists_globalMin (hn : 2 ≤ n) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) :
    ∃ (e' : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n), x ≠ y ∧ GlobalMin e' x y
theorem extends_of_inner
    (h : ∀ z, z ∈ Dfin e x y → z ≠ x → z ≠ y →
      ∃ f : Recon.card G z ≃g Recon.card H (σ z),
        ∀ a, a ∉ Dfin e x y → extE f a = extE (e x) a) : Extends e x y

theorem min_counterexample_dichotomy (hn : 3 ≤ n) (hxy : x ≠ y) (hG : GlobalMin e x y)
    (hIH : ∀ m : ℕ, 3 ≤ m → m < n → ∀ A : SimpleGraph (Fin m), Recon.Reconstructible A)
    (hnon : ¬ Nonempty (G ≃g H)) :
    ¬ Extends e x y ∨
      ∀ (e' : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (z z' : Fin n), z ≠ z' →
        ∀ a, extE (e' z) a ≠ extE (e' z') a
```

The argument, in the order it is compiled:

1. Coherence makes every card `z` of the support map the support `D` onto `S` and the
   exterior by the common map (`maps_D`).
2. Local minimality then forces any two cards of `D` to disagree on all of `D`
   (`latin`): their disagreement set lies in `D` and has at least `|D|` elements.
3. So for each `a ∈ D` the column `z ↦ p_z a` is a bijection `D → S` (`column`,
   pigeonhole). Reading adjacency to an exterior vertex `b` through the card that sends
   `a` to a given `t ∈ S` gives: every `t ∈ S` has the trace of `a` (`trace`; the one
   excluded target `σ a` is reached through a third vertex of `D`, which is where
   `3 ≤ |D|` is used). Hence `D` is a module of `G` and `S` a module of `H` with the same
   trace (`support_is_module`).
4. The cards `z ∈ D` restrict to isomorphisms `G[D] − z → H[S] − σ z`
   (`small_hypomorphic`); an isomorphism `G[D] ≃ H[S]` glued to the exterior map is an
   isomorphism `G ≃ H` (`glue`).
5. `|D| ≤ 2` is impossible in a nonisomorphic pair (`card_ge_three`, through the copied
   degree-transfer lemma). This recovers rungs 0 to 2 at a coherent pair, and
   `extends_of_inner` shows `Extends` is empty when `D = {x, y}`.
6. Legal change: at a `GlobalMin` pair with `Extends`, replace `e z` for
   `z ∈ D ∖ {x, y}` by the extending maps; the pair `(x, y)` is untouched, the new family
   is coherent, and global minimality gives `MinPair` for it (`exterior_extend_reconstruct`).

Top of the ladder (`r30_descent_latin.lean`, namespace `Recon.R30Latin`, and
`latin_almost_regular` in `r30_descent.lean`). The second branch of the dichotomy
("every family is Latin") is constrained as follows:

```lean
theorem latin_almost_regular (hn : 3 ≤ n) (σ) (e)
    (hL : ∀ x y, x ≠ y → ∀ a, extE (e x) a ≠ extE (e y) a) (a b : Fin n) :
    (H.neighborSet b).ncard ≤ (G.neighborSet a).ncard + 1 ∧
      (G.neighborSet a).ncard ≤ (H.neighborSet b).ncard + 1
theorem latin_two_degree (hn : 3 ≤ n) (e) (hL : …Latin…) (d : ℕ) (a₀ b₀ : Fin n)
    (ha₀ : (G.neighborSet a₀).ncard = d) (hb₀ : (G.neighborSet b₀).ncard = d + 1) :
    ∀ z a, a ≠ z → (H.Adj (σ z) (extE (e z) a) ↔ (G.neighborSet a).ncard = d)
theorem latin_change_trivial (e e') (hL) (hL') (x) (hagree : ∀ z, z ≠ x → e' z = e z) (a) :
    extE (e' x) a = extE (e x) a
theorem latin_all_card_rigid (e)
    (hAll : ∀ e' x y, x ≠ y → ∀ a, extE (e' x) a ≠ extE (e' y) a)
    (x : Fin n) (α : Recon.card G x ≃g Recon.card G x) (v : ({x}ᶜ : Set (Fin n))) : α v = v
```

So in the Latin branch `G` is regular or has exactly the two degrees `d`, `d + 1`; in the
second case every card map sends the low-degree vertices onto the neighbourhood of the
target hole; and every card of `G` has trivial automorphism group, so the Latin branch
lies inside the part of Part 1 where no same-card legal change exists. A Latin family
with two degrees exists in an isomorphic pair (the path on three vertices, checked by
hand), so `latin_two_degree` is not vacuous and gives no contradiction by itself.

Non-vacuity of the descent hypotheses (hand check, sketch): `G = H = 2K₃`, with the
identity family changed on one triangle to a Latin square of card maps; the pair of two
cards of that triangle is locally minimal with `D` = the triangle, coherent, and the
conclusion (the triangle is a module carrying a hypomorphic pair) is correct.

---

## Exact remaining obligation

Legal-change descent: none smaller than the leaf (`minDescent_iff`).

Order descent: with the induction hypothesis on the order, the exact residual is the
negation of both branches of `min_counterexample_dichotomy`. Fully quantified:

```lean
∀ (n : ℕ), 3 ≤ n →
  (∀ m : ℕ, 3 ≤ m → m < n → ∀ A : SimpleGraph (Fin m), Recon.Reconstructible A) →
  ∀ (G H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n),
    x ≠ y → Recon.R30Exterior.GlobalMin e x y → ¬ Nonempty (G ≃g H) →
    Recon.R30Exterior.Extends e x y ∧
      ∃ (e' : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (z z' : Fin n) (a : Fin n),
        z ≠ z' ∧ extE (e' z) a = extE (e' z') a
```

This is a candidate Prop, not a theorem, and it is as strong as the conjecture given the
induction: with `exists_globalMin` and the dichotomy it yields a contradiction. Its two
halves are the two honest blockers:

- **(B1) Extension.** At a global-minimum pair with a nonempty exterior, the common
  exterior map `p_x|E = p_y|E` extends to an isomorphism `G − z → H − σ z` for every
  `z ∈ D ∖ {x, y}`. For `|D| = 3` this is one card and is the rung 3 situation (not
  worked). `UniqueExterior` implies `Coherent` directly (`coherent_of_unique`) but is a
  rigidity hypothesis on the exterior that nothing in the leaf supplies.
- **(B2) Top.** Some family has two cards agreeing at one vertex. Its failure is the
  Latin branch constrained above (near-regular, rigid cards).

Two structural limits on using this inside the current tree:

- The induction hypothesis is reconstructibility at **all** smaller orders `≥ 3`. The
  leaf is a class statement, and the small pair `(G[D], H[S])` need not lie in the leaf's
  class, so `hIH` is not available below the leaf. It would be available only after a
  root-level strong-induction wrapper (`(∀ n, (∀ m < n, RC m) → RC n) → RC`), which is a
  change of the reduction tree and not proposed here.
- In the coherent case `G` has a nontrivial module (`support_is_module`, `3 ≤ |D| < n`),
  so that case lies inside the decomposable graphs treated on paper by
  Brignall, Georgiou and Waters (J. Comb. 3(1), 2012, arXiv:1112.1509; abstract read,
  proofs UNVERIFIED) and listed as line D2/O1 in `notes/literature/`. The order descent
  therefore does not reach prime graphs: there every global-minimum pair fails (B1) or
  is at the top.

## Sanity check against tournaments, hypergraphs, infinite trees

Legal-change part (Part 1):

- Model, coset structure, rigid uniqueness and the three equivalences use no symmetry of
  adjacency and no edge count. They hold verbatim for digraphs and uniform hypergraphs.
  That is the intended behaviour of a kill: for tournaments `legalDescent_iff` reads
  "descent ⇔ tournaments are reconstructible", and the right side is false
  (Stockmeyer 1977), so descent is false there.
- `swap_nearIso` (hence `swap_descent`, `inner_twin_descent`, `min_inner_distinguisher`)
  uses `H.adj_comm` at the swapped pair: a transposition of twins preserves the pair
  between them only when adjacency is symmetric. In a tournament the hypothesis can never
  hold.
- `one_bit` (hence `transfer_iff_aut`, `witnessCorrectionBarrier`, and through
  `extend_of_source_aut` also `rigid_iso_iff_collision`) uses that one unordered pair is
  one bit seen by the finite edge count. This fails for digraphs (reversing one arc keeps
  the arc count) and for `k ≥ 3` (two holes hide `n − 2` or more hyperedges).

Order descent (Part 2):

- Steps 1 to 4 and 6 (`maps_D`, `latin`, `column`, `trace`, `support_is_module`,
  `small_hypomorphic`, `glue`, the legal change) use no symmetry of adjacency (`adj_comm`
  appears only to reorder arguments) and would transfer to digraphs. This is consistent:
  the conclusion is a smaller hypomorphic nonisomorphic pair, which is not absurd for
  tournaments, where such pairs exist (Stockmeyer 1977). What fails there is the
  induction hypothesis `hIH`.
- Step 5 (`card_ge_three`) is the one place that uses undirected structure: it goes
  through `extend_of_source_aut`, that is `deg_extE` and `deg_T0` (two card maps that
  agree off two vertices leave one unordered pair undetermined, and the degree count
  settles that one bit). For tournaments the analogous statement is false already at
  order 3, by a hand check: take the cyclic triangle `0→1→2→0`, the transitive triangle
  `a→b→c`, `a→c`, and the alignment `0↦a, 1↦b, 2↦c`. Every card is one arc, the card
  maps are forced, and the filled maps of the cards at `0` and at `2` coincide
  (`|D| = 0`), yet the two tournaments are not isomorphic: the common map reverses
  exactly the arc between the two holes. So rung 0 itself, hence the dichotomy, fails
  for tournaments, and it fails at the one step that counts an undirected pair as one
  bit.
- Consequently Part 2 cannot prove too much, and any proof of (B1) or (B2) has to use
  undirected structure beyond that one step.
- `k`-uniform hypergraphs, `k ≥ 3` (paper remark, not compiled): the Latin structure
  gives transitivity of the cards of `D` on single vertices of `D`, which controls edges
  meeting `D` in one vertex. Edges meeting `D` in two or more vertices and the exterior
  in at least one are not controlled, so `glue` fails; and the one-bit step fails because
  two holes hide many edges.
- Finiteness is used in `column` and `latin_two_degree` (injective implies surjective),
  in `support_card` and `Finset.eq_of_subset_of_card_le` (cardinality of the support), in
  `exists_globalMin` (ℕ-valued minimum; the support must be finite for the potential to
  exist), and in the degree lemmas. For infinite graphs a column can be injective and not
  surjective, so neither the module property nor the Latin structure follows, in line
  with the failure for infinite trees (Fisher 1969; Bowler et al. 2017, UNVERIFIED).

## Assessment

- **Descent by legal changes is not viable.** It restates the leaf, its move set is
  empty in the rigid-deck part of the leaf, and where moves exist the available step is
  the twin condition of rung 3. I recommend recording the relative-support potential
  under legal changes as a dead end (`missing_lemma`), pointing here.
- **Descent in the order is a real mechanism but does not close the leaf.** It compiles
  as a conditional induction step, and it explains what a small relative support means:
  a coherent minimal pair is a module with the same deck problem inside it. Its
  hypothesis (B1) is an extension property of a partial isomorphism, which is the same
  kind of statement as the leaf's hard clauses, and it only ever lands in non-prime
  graphs. The Latin top (B2) is the rigid-card regime again. So the two blockers are the
  two faces already seen: rung 3 from below and rigidity from above. I do not see a
  further generic move; progress on (B1) needs an argument specific to undirected graphs
  (an edge-count or degree argument on the cards of `D ∖ {x, y}`), and I have none.
- What is new and reusable: `min_counterexample_dichotomy` as a uniform statement in the
  support size `m` (it replaces the rung-by-rung ladder by one statement with one
  hypothesis), `support_is_module`, and the Latin-branch lemmas. If the tree is ever
  re-rooted on a minimum-order counterexample, these are the first lemmas to port.

Literature position, UNVERIFIED unless stated: rigid, pairwise nonisomorphic cards are
not known to give reconstructibility from the deck; Müller and Bollobás use the
corresponding property one or two levels down; Hartman, Pokorná, Trlifaj and Vena
(arXiv:2508.19189) reconstruct from rooted counts, which is more than the deck (abstract
only).
