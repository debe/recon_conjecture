# r75 / RIGID: does H1 force a rigid triple? (thinker handoff, 2026-12-27)

Status: **nothing here is checked or submitted.** Tags: **[checked]** = record on main;
**[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round; **derived** = my
paper argument, unreviewed; **evidence** = script on explicit graphs. No gate, desk write, git or
borg message; no tracked file edited. `<R>` = this step; the leaf, C-numbers and class names are
those of `r73/leaf/handoff.md`; `RigidTriple`, `W3`, `TT` are those of `r74_tw.lean`.

## 0. Verdict

- **The target `ResidualRigidTriple` is false as typed** (concrete flaw; evidence plus one [local]
  lemma). Twins kill it: `not_rigidTriple_of_four_twins` [local] says a graph with four pairwise
  disjoint twin pairs has no rigid triple, and the explicit graph **TW4** (n = 17, graph6
  `PQYWOKB?~~~~roro}]^feKK{`) has the five positive conjuncts and four twin pairs. TW4 is inside
  W3, so this is a flaw of the residual, not of the route.
- **Corrected residual: `ResidualTameTriple`** (typed, statement only): positive conjuncts ⇒
  `TameTriple` = the automorphism clause of C10 verbatim plus `T1 = ∅`. Consumer
  `w3_of_tameTriple` [local]. It holds on every explicit graph profiled (§3). **Not proved; no
  closure; no gate-shaped file was written.**
- **Idea (a) compiled, and it does not reach the residual.** `aut_orbit`: under H1 every
  automorphism of G is orbitwise. `twoCard_aut_ext`, `twoCard_aut_orbit`: a 2-card automorphism
  preserving the traces of N(u) and N(v) extends and is orbitwise. The 2-card automorphisms that
  matter for C10 are exactly those that do not preserve N(u), and H1 says nothing about them.
- **A pair condition without mates or stabilisers, `WTame`, gives W3 with no H1**
  (`w3_of_wtame` [local]); its contrapositive `exotic_of_c10` [local] is a new existence
  statement on leaf members. Its own residual is **contradicted by A = C19⁵ − v** (evidence: no
  WTame pair, all positive conjuncts). So the mates of C10 are needed, not bookkeeping.
- **Shape of a W3 witness compiled** (`w3_shape`, `selfMate_moved` [local]): a witness triple has
  deg u outside the degree window of (u, v), or is a mate of its own pointed type (under H1: u
  moved, swap-like). A proof of the residual can only use such triples (§4.1).
- Ideas (b) and (c): no identity or contradiction found; reasons in §4. Exact blocker in §5.

## 1. Lean artifact

File `lean/Recon/Scratch/<R>/r75_rigid.lean` (1355 lines) = `r74_tw.lean` verbatim (736 lines,
namespace `Recon.Scratch.R74TW` kept) + the round-75 section (archive of the section:
`r75_add.lean.txt`; of the file: `r75_rigid.lean.txt`). Imports: `Mathlib`, [checked]
`…__walk_degree_corank_one` (imports [checked] `pointed_pair_symmetric`: `extE`, `extE_a`,
`extE_ne`, `extE_adj`, `isoOn`, `deg_extE`), and the trusted statement modules of
`pointed_pair_asymmetric` and `pointed_triple_window`. **Whole proofs compile**; the
`Residual…` items and `WTame`, `TameTriple`, `T1Empty`, `Twin`, `InWindow`, `SelfMate` are
definitions.

```
cd lean && borg schedule run --label r75r -- lake env lean Recon/Scratch/<R>/r75_rigid.lean
exit 0, 0 errors, 0 sorry; 24 `#print axioms` lines, all ⊆ [propext, Classical.choice, Quot.sound]
```
(`compile.log`; 20 warnings: deprecations, unused simp arguments, one unused section variable.
About 5 s.)

| Declaration [local] | Statement |
|---|---|
| `aut_orbit` | `H1w G τ → ∀ φ : G ≃g G, ∀ x, φ x = x ∨ φ x = τ x` |
| `twoCard_aut_ext` | `g : G − {u,v} ≃g G − {u,v}`, `∀ t, G.Adj u (g t) ↔ G.Adj u t`, same for `v` ⇒ `∃ φ : G ≃g G, φ u = u ∧ φ v = v ∧ ∀ t, φ t = g t` (no H1) |
| `twoCard_aut_orbit` | the same hypotheses and `H1w G τ` ⇒ `∀ t, g t = t ∨ g t = τ t` |
| `Twin G a b` | `∀ t, t ≠ a → t ≠ b → (G.Adj a t ↔ G.Adj b t)` |
| `twin_tau` | `H1w G τ → a ≠ b → Twin G a b → τ a = b` |
| **`not_rigidTriple_of_four_twins`** | `a b : Fin 4 → Fin n`, `∀ i, a i ≠ b i`, `∀ i ≠ j, a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ b j`, `∀ i, Twin G (a i) (b i)` ⇒ `¬ RigidTriple n G` (no H1) |
| `twin_auto_clause` | `Twin G a b`, `a ≠ b`, `v ≠ b`, `g ∈ Aut(G − {a,v})` fixing `b` ⇒ `∀ t, G.Adj a (g t) ↔ G.Adj a t` |
| `T1Empty G u v w` | second clause of `RigidTriple`, verbatim |
| `TameTriple n G` | `∃ u v w` distinct, (automorphism clause of `W3`, verbatim, over all `TT G x y z u v w`) `∧ T1Empty G u v w` |
| **`w3_of_tameTriple`** | `TameTriple n G → W3 n G` (no H1; `W3` is `rfl`-equal to the trusted class body) |
| `no_tameTriple_of_C10` | `¬ W3 n G → ¬ TameTriple n G` |
| `WTame G u v` | `∀ p1 p2, p1 ≠ p2 → (window of C10 on deg p1) → ∀ e : G − {p1,p2} ≃g G − {u,v}, ∀ t, G.Adj u (e t) ↔ G.Adj p2 t` |
| `ext2`, `ext2_fst/snd/mem` | a bijection of 2-cards extended to a permutation, `p1 ↦ v`, `p2 ↦ u` |
| `window_of_tt` | a card isomorphism `G − x → G − u` with `y ↦ v` puts `deg y` in the C10 window of `(u, v)` (from [checked] `deg_extE`) |
| `t1Empty_of_wtame` | `u, v, w` distinct, `WTame G u v` ⇒ `T1Empty G u v w` |
| `auto_of_wtame` | `WTame G u v`, `TT G x y z u v w` ⇒ every `g ∈ Aut(G − {x,y})` preserves the trace of `N(x)` |
| **`w3_of_wtame`** | `u, v, w` distinct, `WTame G u v` ⇒ `W3 n G` (no H1) |
| **`exotic_of_c10`** | `¬ W3 n G`, `u, v, w` distinct ⇒ `∃ p1 ≠ p2` in the window, `∃ e : G − {p1,p2} ≃g G − {u,v}, ∃ t, ¬ (G.Adj u (e t) ↔ G.Adj p2 t)` |
| `InWindow G u v p`, `SelfMate G u v w` | the C10 degree window as a condition on `p`; `(u, v, w)` is a mate of a triple of its own pointed type |
| `t1_ge_of_window` | `InWindow G u v u → ¬ SelfMate G u v w → ¬ (\|T1\| < \|T2\|)` at `(u, v, w)` (the two sets verbatim; `T2 ⊆ T1`) |
| **`w3_shape`** | `W3 n G → ∃ u v w` distinct, `¬ InWindow G u v u ∨ SelfMate G u v w` (no H1) |
| `selfMate_moved` | `H1w G τ`, τ an involution, `SelfMate G u v w` ⇒ `τ u ≠ u ∧ ∃ y' ∈ {u, τ u}, ∃ e : G − u ≃g G − y'`, `e v ∈ {u, τ u}`, `e v ≠ y'` |
| `ResidualTameTriple` | **candidate Prop only** (below) |

```
def ResidualTameTriple : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → Gᶜ.Connected →
    (∀ u v : Fin n, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2) →
    (∃ τ : Fin n ≃ Fin n, (∀ x, τ (τ x) = x) ∧ (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ H1w G τ) →
    (∀ τ : Fin n ≃ Fin n, ((∀ x, τ (τ x) = x) ∧ (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ H1w G τ) →
      ¬ (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧
        ¬ (G.Adj i j ↔ G.Adj i (τ j)))).IsAcyclic) →
    TameTriple n G
```
Intended consumer: `w3_of_tameTriple` gives `W3 n G`, which is the negation of leaf conjunct C10
(`r74_forest` `leaf_core22_D`); so `ResidualTameTriple` empties the D leaf. Any of the 22 Core
conjuncts may be added as hypotheses without loss.

## 2. The flaw of `ResidualRigidTriple` (evidence + [local])

- Mechanism (derived, and [local] as `not_rigidTriple_of_four_twins`): with four disjoint twin
  pairs, every 2-card `G − {u, v}` keeps two intact pairs; for every w one of the two twin
  transpositions fixes w and is not the identity. A twin transposition preserves every
  neighbourhood trace and every degree, so it is harmless for C10.
- Twins are compatible with H1: a twin pair is a τ-orbit (`twin_tau` [local]) and an isolated
  vertex of the matching graph (derived).
- **TW4** (`twin4.py`, seed 46; τ = (0 1)(2 3)…(14 15), 16 fixed; four generic moved orbits, four
  twin orbits {8,9}, {10,11}, {12,13}, {14,15}, each joined to every other orbit completely or
  not at all). Round-44 evaluator (`twin4.log`): D2, |Aut G| = 32, one H1 involution, cyclic MG,
  in T+ and in W3 at (0, 1, 8) with |T1| = 0; **RigidTriple representatives 0 of 984**,
  TameTriple representatives 657.
- Independent re-check without the evaluator (`verify_tw4.py`, exact rational arithmetic;
  `verify_tw4.log`): diameters 2 and 2; τ an involutive automorphism; rank of [walk vectors,
  degree indicators] = 9 = number of τ-orbits and its left kernel is τ-antisymmetric (integral
  H1); matching-graph edges (0,2), (0,4), (2,4), (4,6), a triangle; the four twin orbits.
- Not shown in Lean: that TW4 satisfies the hypotheses (H1 for an explicit 17-vertex graph).

## 3. Sanity profile (evidence; `wtame.py`, `wtame.log`; Aut(G)-orbit representatives)

| Graph | n | positive conjuncts | W3 (r44 evaluator) | triples | RigidTriple | TameTriple | ordered pairs | WTame |
|---|---|---|---|---|---|---|---|---|
| K10 | 16 | yes | in, (0,1,12) | 1692 | 1016 | 1052 | 126 | 76 |
| W2 | 19 | yes | in, (0,1,16) | 2910 | 1961 | 1990 | 174 | 118 |
| A = C19⁵ − v | 18 | yes | in, (0,6,1) | 2448 | 388 | 532 | 153 | **0** |
| half(6) | 12 | E line (not D2) | in, (0,2,1) | 660 | 40 | 146 | 66 | **0** |
| halfz(5) | 16 | yes | in, (0,2,1) | 1680 | 304 | 642 | 121 | 40 |
| hz(4, 8) | 20 | yes | in, (0,2,1) | 3420 | 136 | 698 | 191 | 34 |
| TW4 | 17 | yes | in, (0,1,8) | 984 | **0** | 657 | 92 | 60 |

- The RigidTriple counts of K10, W2, A, half(6), halfz(5) reproduce r74 §4.
- `TameTriple` holds on all seven; `RigidTriple` fails on TW4; `WTame` fails on A and half(6).
- Why A has no WTame pair (derived): A = S − v₀ with S vertex-transitive; the reflection of S
  swapping v₀ and u is an automorphism of the card A − u that moves N(u). `WTame G u v` forces
  every automorphism of G − u to preserve N(u) (apply it to `p2 = u`, `p1 = α⁻¹ v`). In A the
  copies produced by these reflections are mates, which `T1Empty` accepts and `WTame` does not.
- W6 was not rerun (r74 has its RigidTriple count: 9719 of 12192).

## 4. What was learned about the route (derived unless tagged)

4.1 **Shape of a W3 witness ([local]: `t1_ge_of_window`, `w3_shape`, `selfMate_moved`).** Fix
distinct (u, v, w); T2 is the pointed-card class of (u, v, w), its swapped classes are the mates.
If deg u is in the window of (u, v) and (u, v, w) is not itself a mate, then T2 ⊆ T1 and the
counting clause fails at this triple. Under H1 "(u, v, w) is a mate" forces u moved and a card
isomorphism from G − u sending v to u or τu (derived reading: v in the Aut(G − u)-orbit of τu).
So W3 can only be witnessed at
  (i) a degree-separated ordered pair (adjacent with deg u ∉ {deg v − 1, deg v}, or non-adjacent
      with deg u ∉ {deg v, deg v + 1}), or
  (ii) a swap-like pair (v in the Aut(G − u)-orbit of τu).
The witnesses of §3 are of both kinds (script check): (0,1,·) in K10, W2, TW4 is a τ-orbit with
equal degrees; A, half(6), halfz(5), hz(4, 8) use a non-adjacent degree-separated pair. In a graph
with Aut(G) = ⟨τ⟩, τ fixed-point free, no twins and rigid cards, only kind (i) is available
(derived).

4.2 **Role of w.** Every 2-card isomorphism onto G − {u, v} sends some vertex to w, so w does not
restrict the copies. It enters only through the stabiliser Γ_w of w in Γ = Aut(G − {u, v}): the
automorphism clause wants Γ_w small, `T1Empty` wants each window copy to agree with a
card-factored isomorphism up to Γ_w. In generic graphs the swap witness is (u, τu, w) with w
τ-fixed (K10, W2) or w a twin vertex (TW4).

4.3 **Why (a) stops.** `twoCard_aut_orbit` controls only automorphisms that already extend to G.
A 2-card automorphism violating C10 moves N(x) by definition. The separation of the vertices of
G − {u, v} by its own walk data would give trivial stabilisers, but it is not implied by H1
(a rank-two Schur update of the resolvent), and twins, exact splitters (r74 §3) and card
reflections (A) are explicit obstructions at many pairs.

4.4 **Why (b) stops.** No Kelly-type identity involves |Aut(G − {u, v})|: Kelly's lemma counts
subgraph copies, and H1 enters 2-cards only through the two Schur series of r74 M3, which do not
control orbits (K10). Averaging over a 2-card class shows only that the largest pointed-card
class must exceed half the window part of the class, which is 4.1.

4.5 **Why (c) stops.** The negated clauses give, at every pair, an exotic 2-card isomorphism
(`exotic_of_c10` [local], next to r74 `exotic_of_c11`). An exotic isomorphism may be an
automorphism of one 2-card, so no count of 2-card classes applies, and PS (`card_iso_orbit`)
restricts only isomorphisms that extend to cards.

4.6 **Every natural strengthening has an explicit obstruction on the positive conjuncts**
(evidence): trivial stabiliser (TW4); 2-card isomorphisms extend to cards (A); 2-card
isomorphism classes lie in one orbit (K10, r74); T+ and orbit-deleted separation (hz(4, 8), r74).
None of these graphs is outside W3. I did not build a combined adversary: a graph outside W3
must defeat every pair of kind (i) or (ii) for every w, which needs at each such first vertex
either exotic non-mate copies in the window or bad automorphisms with no common fixed pair
(for transpositions: three pairwise disjoint near-twin pairs split by the same vertex). I have
no construction and no proof of impossibility.

## 5. Next obligation

- **For a proof (one, fully quantified, statement compiles):** `ResidualTameTriple` (§1). No
  smaller lemma is known to imply it. A proof must supply, at one pair of kind (i) or (ii), a
  2-card analogue of PS: every window isomorphism `G − {p1, p2} → G − {u, v}` factors through
  card isomorphisms up to the stabiliser of w. No compiled or checked lemma restricts 2-card
  isomorphisms under H1 beyond `schur2`.
- **Do not pursue:** `ResidualRigidTriple` (false on TW4); the residual "positive conjuncts ⇒
  ∃ u ≠ v, WTame G u v" (false on A); T+ (r74).
- **For a refutation of the route (one construction):** a graph with the positive conjuncts
  outside W3, with the requirements of 4.6. Without it or a new 2-card tool the W3 route is
  blocked at the same wall as r74: H1 controls 1-card isomorphisms, not 2-card ones.
- Usable as is: `w3_of_wtame` is an H1-free membership test for W3 with a single pair condition
  (holds at 34 to 118 pair representatives on five of the seven graphs).

## 6. Trap list

- **Tournaments / digraphs.** `aut_orbit`, `twin_tau` use PS (`card_iso_orbit`), which needs a
  symmetric adjacency matrix. `twin_swap_adj`, `twoCard_aut_ext`, `t1Empty_of_wtame` use
  `G.adj_comm`. `w3_of_tameTriple`, `w3_of_wtame` are memberships in a class whose
  reconstructibility is the [checked] step; nothing here asserts reconstruction, and nothing is
  claimed for digraphs.
- **k-uniform hypergraphs, k ≥ 3.** `ext2` and `WTame` use that a one-vertex extension of a
  2-card is a vertex subset (the trace of a neighbourhood); for k ≥ 3 it is a family of
  (k−1)-sets. No adjacency matrix or walk vector exists. Not claimed.
- **Infinite graphs.** Everything is on `Fin n`; the pigeonhole of
  `not_rigidTriple_of_four_twins` is `Fin 4 → Fin 3`; the count in `w3_of_tameTriple` uses
  `Set.toFinite`.
- **n = 2.** `TameTriple`, `WTame`-consumers and `exotic_of_c10` need three distinct vertices and
  are unsatisfiable or vacuous at n = 2; no statement asserts reconstruction, so the K₂ / 2K₁
  anchor is untouched. C16 forces n ≥ 6 on the leaf.
- **Vacuity / circularity.** `TameTriple` and `WTame` are satisfiable and the hypotheses of
  `ResidualTameTriple` and of `not_rigidTriple_of_four_twins` are met by explicit graphs
  (evidence, §2–3; not shown in Lean). `ResidualTameTriple` is a Prop, not a theorem;
  `w3_of_tameTriple` does not assume its conclusion. `exotic_of_c10` is unconditional in C10.
- **Polarity.** No new side class is proposed. `TameTriple` and `WTame` are sufficient conditions
  for membership in the checked class W3; `exotic_of_c10` is a consequence of a leaf conjunct.

## 7. Files

- `lean/Recon/Scratch/<R>/r75_rigid.lean`; here: `r75_rigid.lean.txt`, `r75_add.lean.txt`,
  `compile.log` (axiom lines and exit status).
- `twin4.py`, `twin4.log` (TW4; also `weak_rigid_triple`, the TameTriple evaluator; its
  RigidTriple column is "T1 = ∅ and trivial w-stabiliser" and agrees with r74 `residual.py` on
  the five graphs they share);
  `verify_tw4.py`, `verify_tw4.log` (independent re-check, sympy).
- `wtame.py`, `wtame.log` (§3; `WT_FULL=1` adds the W3 and triple counts).
- Commands (repository root): `PYTHONPATH=tools/search python3 notes/sketches/<R>/r75/rigid/twin4.py 4 4 1 300`;
  `python3 notes/sketches/<R>/r75/rigid/verify_tw4.py`;
  `WT_FULL=1 PYTHONPATH=tools/search python3 notes/sketches/<R>/r75/rigid/wtame.py K10 W2 A half6 TW4`.
- Evaluator fidelity: the T+ / W3 / triple-type verdicts rest on the round-44 evaluator
  (`eval_leaf.py`; r44 report §3–4), which I did not re-audit. `WTame` and `TameTriple` counts
  use my transcription in `wtame.py` / `twin4.py`, not cross-checked by a literal brute force.
- Process notes: the [checked] file `…pointed_pair_symmetric.lean` was read with the Read tool,
  and once with a read-only shell `grep` for `deg_extE` (not blocked; disclosed here). For the
  P6 set-up I created symlinks from the scratchpad to `lean/.lake/build/lib/lean/Recon/` and a
  private `.olean` of `r74_tw.lean`; they were not needed (the full file compiles in 5 s) and no
  repository file was touched by them. `r75/det/` was not touched.
