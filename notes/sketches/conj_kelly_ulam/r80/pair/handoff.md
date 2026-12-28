# r80 PAIR: the pair step, its hypothesis, and the orbit column on the H1 leaf

2026-12-28. **Nothing here is checked.** Tags: [lean] = local `lake env lean`, exit 0, axioms
`propext`, `Classical.choice`, `Quot.sound`; [script] = one script, one evaluator; [derived] =
paper argument, unrefereed. `GColRC` and `ColRC` are unproved hypotheses wherever they appear.

**Verdict.** The pair step compiles in two forms. For a τ-orbit the gauged hypothesis is not
needed: plain `ColRC (n − 2)` suffices. A condition on G alone that makes every card map keep one
orbit exists (`ColWalkFree`, the column form of the r77 walk identity) and its consumer compiles.
It gives no gain on the evidence: every test graph with a free column already has a free row, and
r77's row class is reconstructible with no hypothesis. It does not follow from the positive leaf
conjuncts (A = C19⁵ − v has no free column). I found no reason on the leaf that forces a free
column, and no proof that none exists. **Recommendation: no submission; stop this line.**

## 1. Files and commands

- `lean/Recon/Scratch/r80_pair/Pair.lean` (728 lines; imports `Mathlib`, `Recon.Basic`; copy in
  `Pair.lean.txt`). `cd lean && lake env lean Recon/Scratch/r80_pair/Pair.lean`, about 5 s, exit 0,
  no warnings, 9 axiom reports (`compile_Pair.log`).
- `lean/Recon/Scratch/r80_pair/ColWalk.lean` (7450 lines) = r77_deck.lean lines 1–6643 + the body
  of Pair.lean + `ColWalk_bridge.lean.txt`. Rebuild with `python3 scripts/assemble_colwalk.py`
  from the repository root. Same compile command, exit 0 (`compile_ColWalk.log`; the warnings are
  the old ones of r77_deck.lean). It imports checked modules through r77_deck.lean.
- Scripts in `scripts/`, logs beside this file: `screen.log` (J2106, 10 min), `orbit_naming.log`
  (J2109 and reruns, 10 s each), both through `borg schedule run --label r80p`.
- Not gate-shaped. No ledger, desk, gate, git or borg action was taken.

## 2. Task 1: the pair step [lean]

Card maps are used in permutation form, `CardEq G K z z' F := F z = z' ∧ ∀ a b, a ≠ z → b ≠ z →
(K.Adj (F a) (F b) ↔ G.Adj a b)`; `extCard` converts a card isomorphism of `Recon.Basic`.
Colours: `pairCol G x y v` = [x ~ v] + 2·[y ~ v]; gauge `pairSwap` exchanges 1 and 2.

```lean
theorem pairStep (m : ℕ) (hm : 1 ≤ m) (ih : GColRC pairSwap m)
    (G K : SimpleGraph (Fin (m + 2))) (σ : Fin (m + 2) ≃ Fin (m + 2)) (x y : Fin (m + 2))
    (hxy : x ≠ y)
    (h : ∀ z (hzx : z ≠ x) (hzy : z ≠ y), ∃ e : card G z ≃g card K (σ z),
      (((e ⟨x, Ne.symm hzx⟩).1 = σ x ∧ (e ⟨y, Ne.symm hzy⟩).1 = σ y) ∨
        ((e ⟨x, Ne.symm hzx⟩).1 = σ y ∧ (e ⟨y, Ne.symm hzy⟩).1 = σ x))) :
    Nonempty (G ≃g K)

theorem pairStepTau (m : ℕ) (hm : 2 ≤ m) (ih : ColRC m) (G K : SimpleGraph (Fin (m + 2)))
    (σ τ τ' : Fin (m + 2) ≃ Fin (m + 2)) (hτ : ∀ v, τ (τ v) = v)
    (hτG : ∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) (hτK : ∀ a b, K.Adj (τ' a) (τ' b) ↔ K.Adj a b)
    (hστ : ∀ v, σ (τ v) = τ' (σ v)) (x : Fin (m + 2)) (hx : τ x ≠ x)
    (h : ∀ z (hzx : z ≠ x) (hzy : z ≠ τ x), ∃ e : card G z ≃g card K (σ z),
      (((e ⟨x, Ne.symm hzx⟩).1 = σ x ∧ (e ⟨τ x, Ne.symm hzy⟩).1 = σ (τ x)) ∨
        ((e ⟨x, Ne.symm hzx⟩).1 = σ (τ x) ∧ (e ⟨τ x, Ne.symm hzy⟩).1 = σ x))) :
    Nonempty (G ≃g K)
```
Type-generic cores: `pair_step_type`, `pair_step_tau_type`. Helpers:
- `gColHypo_induce`: restriction of card maps to the complement of any set kept by every card map,
  with any colouring and gauge supplied by the caller. No finiteness, no choice.
- `iso_extend_pair`: a doubly coloured isomorphism of the pair-deleted graphs extends.
- `colHypo_of_cards`: if every card map keeps colours and there are two vertices, the vertex
  bijection keeps colours (count each colour class). This is where the count is used.
- `gColRCType_of_gColRC`, `gColHypo_congr`: transport from `Fin n`.

How the three points of the task are handled:
- **Adjacency between the pair and the rest** is the colour. In `pairStep` no count is needed,
  because `GColHypo` has no clause on the deleted vertex. In `pairStepTau` the clause
  d(σz) = c z of `ColHypo` is recovered by `colHypo_of_cards`.
- **Adjacency inside the pair** comes from one card off the pair, not from an edge count.
- **Swap freedom.** `pairStep` lets the order change from card to card and pays with the gauge.
  `pairStepTau` removes it: a card map F at (z, σz) that swaps the orbit is replaced by τ′ ∘ F, a
  card map at (z, σ(τz)) that fixes it pointwise. The set of vertices whose card has a pointwise
  map is τ-closed, so the new vertex matching is a bijection. Under integral H1 the inputs exist:
  τ′ = στσ⁻¹ is an automorphism of K (`deck_h1`, r77, local compile).
- Only cards off the pair are used. Lower bounds: `GColRC pairSwap m` is false at m = 2 [script]
  and at m = 1 (empty cards) [derived]; `ColRC 2` is false and `ColRC 3` holds (r79 review). So
  both steps say something from order 5 on.

**Against round 14 (t1.md §3.3, Theorem A, Corollary A; paper).** Theorem A has anchors fixed
pointwise, colours N(v) ∩ Z, and the coloured hypothesis; `pointStep` (r79) is Z = {z}.
New here: (i) a compiled set-form restriction (`gColHypo_induce`) and the compiled extension for
|Z| = 2; (ii) anchors kept only as a set, with the order changing from card to card (Theorem A
does not cover this; it needs the gauged hypothesis); (iii) for an orbit of involutive
automorphisms the gauge disappears and Theorem A's own hypothesis `ColRC` is enough;
(iv) a G-only detector for the column (section 4). Not new: the idea of a coloured descent, the
column formulation, and Corollary A ("every vertex is moved by some card").

**Against the literature** (from `notes/literature/coloured_reconstruction_r80.md`, written in
parallel this round; I did not read the primary sources, so UNVERIFIED here). Weinstein 1975,
Lemma 5 and Theorem 8, removes a colour class X whose induced graph is rigid, or has at most two
automorphisms, and passes to a refinement of G − X; for two automorphisms the refinement uses edge
colours. `pairStep` is that step for |X| = 2 in another encoding: a colouring modulo `pairSwap` is
the same data as node colours {0, U, 3} plus the relation "same side" on the vertices of U, i.e.
one extra edge colour [derived]. So (i) and (ii) above should be credited to him. What his
statement, as summarised, does not contain is (iii): when the swap of X is induced by involutive
automorphisms of both graphs matched by σ, vertex colours suffice. Novelty of (iii): UNVERIFIED.

## 3. Task 2: the hypothesis

- **`ColRC` is no longer in doubt as a statement:** the librarian compiled
  `rc_iff_colRC : ReconstructionConjecture ↔ ∀ n, 3 ≤ n → ColRC n` this round (local compile,
  `lean/Recon/Scratch/r80_librarian/colrc_of_rc.lean`; I did not recompile it). It is not order by
  order, so `ColRC (n − 2)` is still a hypothesis in every theorem below.
- **`GColRC` is open.** I did not derive it from the conjecture or from `ColRC`. By the encoding
  above it is an instance of node- and edge-coloured reconstruction, for which the librarian found
  no reduction to the conjecture.
  - The marker gadget (two new vertices p₁, p₂ of a new colour, joined to class 1 and to class 2,
    classes 1 and 2 recoloured alike) turns gauged isomorphism into coloured isomorphism, but
    the card at p₁ is the coloured graph itself with one class marked, so matching it needs the
    conclusion [derived].
  - Twin padding fails as the reviewer says: after one pad is deleted the pad counts are
    (a − 1, a), and a card map with the swap gauge sends a − 1 pads onto a [derived].
  - What does hold: when both sides carry an automorphism realising the gauge, matched by σ, a
    gauged instance is a plain coloured instance. That is the proof of `pair_step_tau_type`.
- **Screen for false instances** [script, `gauged_general.py`, exhaustive over all graphs and
  colourings, one colour-permutation group Γ, each card may use its own element of Γ]:

  | Γ on k colours | orders | deck collisions |
  |---|---|---|
  | pair pattern ⟨(1 2)⟩, k = 4 | 3–7 (4 147 832 structures at 7) | 0; 8 at order 2 |
  | ⟨(0 1)⟩ k = 2; ⟨(0 1)⟩ k = 3; ⟨(0 1)(2 3)⟩; ⟨(0 3)(1 2)⟩ | 3–6 (k = 2 also 7) | 0 |
  | Klein four-group, regular, k = 4 | 3–6 | 0 |
  | S₃ on 3 colours (3–7), S₄ on 4 colours (3–6) | | 0 |
  | pair pattern with a third bit (8 colours) | 3–6 | 0 |
  | **cyclic of order 3 (k = 3), cyclic of order 4 (k = 4)** | 3 | **6 and 8** |
  | the same two | 4–6 | 0 |

  The cyclic failures at order 3 are real: colours (a, a+1, a+1) and (a, a, a+1) on the empty
  graph have the same three cards and are not related by a rotation. Two-vertex cards cannot see
  orientation. The control (Γ trivial, 4 colour names) reproduces r79.
- **Which P(n) carries the induction.** A named vertex keeps the gauge group; a named pair
  doubles it (Γ × ℤ₂). So the family {`GColRC s`} over single involutions is not closed, and the
  closed statement is: P(n) := for every elementary abelian 2-group Γ of colour permutations,
  hypomorphic Γ-gauged coloured graphs of order n are Γ-isomorphic. Plain is the constant colouring,
  coloured is Γ = 1. The statement over all groups is false at n = 3 (table). P(n) is not typed in
  Lean in this generality; only the first doubling (Γ = 1 → ⟨`pairSwap`⟩) is compiled.
- **Skeleton** [lean]: `rc_of_pairColumn : (∀ m ≥ 3, GColRC pairSwap m) → (orders 3, 4) →
  (∀ n ≥ 5, hypomorphic G K → PairColumn G K) → ReconstructionConjecture`. What remains is all of
  it: the first hypothesis must be re-established at every order for multi-coloured gauged
  instances, which no checked class covers, and the trigger is a restatement (section 5).

## 4. Task 3: one orbit kept by every card map

Setting: G integral-H1 with τ, K a hypomorph along σ, F a card map at (w, σw), P = {x, τx} moved.

**4.1 What the named statements give.**
- `card_iso_orbit` (r75): cards of G are isomorphic only inside an orbit. So σ is determined up to
  τ on each orbit. This is the only freedom in the row index, and `pairStepTau` uses exactly it.
- `cardmap_profile` (r73): F joins walk twins at the *deleted* vertex. It controls the row index,
  not the entry F(x).
- `aut_orbit` (r75): automorphisms of G are orbitwise. So for K = G the card maps that move P out
  of itself are exactly the card automorphisms that do not extend.
- `odd_still_iff` (r77): in the one-vertex rebuild model it decides which card of K matches the
  card G − z (row index again), by walks of G − {u, τu} into N(u). It does not constrain where a
  card map sends a third orbit.
- `deck_walk_move` (r77, local compile): the entry is constrained by a G-only identity,
  `WalkMove G w p (σ⁻¹ (F p))`. This is the only compiled statement about the entry.

**4.2 A condition on G alone, and its consumer** [lean, `ColWalk.lean`].
```lean
def ColWalkFree {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : Prop :=
  ∃ x, τ x ≠ x ∧ ∀ t p y, t ≠ x → t ≠ τ x → (p = x ∨ p = τ x) → y ≠ t → y ≠ x → y ≠ τ x →
    ¬ WalkMove G t p y
theorem colWalkFree_reconstructible {n : ℕ} (hn : 4 ≤ n) (hC : ColRC (n - 2))
    (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ) (hfree : ColWalkFree G τ) :
    Recon.Reconstructible G
theorem everyOrbitMoves_of_not_reconstructible ... : ¬ ColWalkFree G τ   -- contrapositive
```
Proof: `deck_walk_move` puts every card map of every hypomorph inside the orbit; `deck_h1` gives
τ′; `pair_step_tau_type` finishes. `ColRC (n − 2)` is an unproved hypothesis. r77 has the row
form with no hypothesis (`walkMoveFree_reconstructible`, `everyVertexMoves_of_noniso`). So for a
non-reconstructible integral-H1 graph the orbit-move matrix has no empty row (r77, unconditional)
and no empty column (here, given `ColRC (n − 2)`).

**4.3 Finer G-only tests** [derived; used only in the script].
- PIN, set form of round 14: if a card map at w sends p ∈ P to z′, then for some x₁ ≠ z′ and
  β ∈ {0, 1}: G − z′ − x₁ ≅ G − w − p, deg z′ = deg p − [w ~ p] + β, deg x₁ − [x₁ ~ z′] = deg w − β.
- The copy (z′, x₁) = (τw, τp) always passes the 2-card test. It is excluded exactly by walks:
  in the aligned hypomorph H the walk and closed-walk numbers of τw in H − w equal those in G − w,
  because A_H = A_G on τ-invariant functions (walk vectors by Hagos, degree-class indicators by the
  neighbour-degree count) and R_ww is a deck invariant. So F(p) = στw forces p and τw to be walk
  twins in the card G − w.
- **Necessary for any G-only condition** (take K = G): N0(P) := every automorphism of every card
  G − w, w ∉ P, maps P onto P.

**4.4 Evidence** [script, `orbit_naming.py`; WalkMove tested at 3 random points mod 2⁶¹ − 1, a
failure is exact]. Eleven graphs, 70 moved orbits.

| graph | orbits | N0 | `ColWalkFree` orbits | free rows (r77) |
|---|---|---|---|---|
| CE12, CE14 | 6, 7 | 1, 1 | 1, 1 | 10 of 12, 12 of 14 |
| hz(4,8) | 9 | 5 | 5 | 14 of 20 |
| K10 | 6 | 6 | 4 | 14 of 16 |
| TW4, W2, DS(8), DT(9,3), DTS(148,3) | 8, 8, 3, 3, 5 | all | all | all vertices |
| A = C19⁵ − v | 9 | 0 | 0 | 0 of 18 |
| half(6) (not diameter 2) | 6 | 0 | 0 | 0 of 12 |

- The test with PIN and the τw rule added holds exactly where N0 holds (70 of 70 orbits). The pure
  walk form misses two orbits of K10.
- On CE12 and CE14 the kept orbit is the unique orbit of top degree. The only cards with an
  automorphism that does not extend are the two cards at that orbit, and it moves the other
  orbits. K10, DS(8), W2, DT(9,3), DTS(148,3) have no card with a non-extending automorphism, so
  N0 is trivial there; in A every card has one.
- **A free column occurs in a test graph iff a free row does.** r77's handoff places CE12, DT, DTS,
  TW4 and DS8 in the checked class WR as well. So the column form shows no gain over the checked
  library or over r77's unconditional side class, and it costs `ColRC (n − 2)`.
- A satisfies the positive conjuncts and has no free column, so "positive conjuncts ⟹
  `ColWalkFree`" is contradicted [script], as its row twin was in r77.

**4.5 The degree version.** Naming P by degree needs: P is the whole class of degree D and no
vertex has degree D ± 1. `DegSep G u` (r72) says no neighbour of u has degree one more than a
non-neighbour of u. Neither implies the other: `DegSep` constrains every degree level across
N(u), the pair condition only the levels D − 1, D, D + 1 and says nothing about N(x). So
`degSep_level_half_pure` does not exclude the degree-named pair. I did not find a conjunct that
does, and did not type the degree version (it is a special case of 4.3 with a degree-only proof).
On the test graphs exactly one orbit is degree-isolated in this sense: (2, 3) of DT(9,3), degree
11 [script, one-off check, not archived]. On CE12 and CE14 the kept orbit is a whole degree class
but the level below is occupied.

**4.6 What forces, what prevents.** Forced: nothing on the leaf that I can derive. A free column is
a property of G (N0 plus the absence of walk coincidences), present in most test graphs and absent
in A. Prevented: by any non-extending card automorphism that moves the orbit, and, given
`ColRC (n − 2)`, in every non-reconstructible graph at every orbit. I have no argument that the
negated conjuncts of the leaf produce a free column, and none that they forbid one.

## 5. Task 4: restatement check

| Residual | G ≅ K makes it automatic? | Verdict |
|---|---|---|
| `PairColumn G K` (some σ, some pair, some maps) | yes, at every pair (`pairColumn_of_iso`) | restatement: `iso_iff_pairColumn` [lean], given `GColRC` |
| some orbit kept by some system of card maps, H1 | yes, every orbit (`deck_iso_orbit`, r77) | restatement, given `ColRC (n − 2)` |
| one orbit kept by **every** card map | no (A: no orbit; CE12: one of six) | not a restatement; needs a G-only cause |
| `ColWalkFree G τ` | stated on G alone | not a restatement; side class `H1 ∧ S`, conditional, ¬S has no consumer |
| `GColRC pairSwap m` | — | open hypothesis; not known to follow from the conjecture |
| P(n) over elementary abelian 2-groups | — | open; larger surface than the conjecture |

σ and the card maps are chosen together with the pair in `PairColumn`, as the review requires; for
a fixed σ the equivalence is false (C5, σ(i) = 2i).

## 6. Where tournaments and 3-uniform hypergraphs break

- **Tournaments.** `iso_extend_pair` is used with the pair in swapped order, and the arc inside the
  pair is then reversed: the two uses of `adj_comm` in `pair_step_type` are the only graph-specific
  lines of `pairStep`. `pairStepTau` is void: a tournament has no involutive automorphism.
  `WalkMove` rests on symmetric matrices (R_wt = R_tw) and on Hagos ties. Besides, the hypothesis
  fails at small orders (Stockmeyer), so nothing is contradicted.
- **3-uniform hypergraphs.** Deleting the pair leaves the two link graphs of x and y on the rest,
  which are 2-uniform structures and not vertex colours; only the link of {x, y} is a colour. The
  class is not closed under the step, so the hypothesis would have to cover mixed ranks, where
  Kocay's examples already refute it.
- **Infinite graphs:** `colHypo_of_cards` counts, and the frame inducts on n. **n = 2:** both
  hypotheses are false at orders 1 and 2.

## 7. Next obligation

None recommended. If the line is reopened, the one missing lemma is on G alone:
```lean
-- candidate Prop, truth unknown, NOT a theorem; C is the class predicate of an H1 leaf
def LeafColumn (C : (n : ℕ) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n, 5 ≤ n → ∀ G : SimpleGraph (Fin n), C n G → ∀ τ : Fin n ≃ Fin n, H1 G τ → ColWalkFree G τ
```
Its consumer is `colWalkFree_reconstructible` plus `ColRC (n − 2)`. Cheapest test before any work:
an integral-H1 graph outside WR with a free column and no free row. None of the eleven test graphs
is one. Without such a graph the column form has no advantage over the row form of r77.

## 8. Limits of this note

- The WalkMove test in the script is randomised (three evaluation points); N0, PIN and the card
  walk test are exact. Card automorphisms were enumerated with VF2, cap 200 000, never reached.
- The claim "free column iff free row" is about eleven graphs, not a theorem; I looked for an
  implication in either direction and found none.
- Section 4.3 and the reasons in section 3 are paper arguments. The PIN rule is from round 14.
- `ColWalk.lean` was compiled as one file with r77_deck.lean; I did not re-read r77's proofs.
- I did not compare `ColWalkFree` with the WR conjunct in Lean, and did not test membership of the
  test graphs in the checked classes myself (taken from r76 and r77 notes).
