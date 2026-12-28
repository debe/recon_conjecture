# r80 INDUCT handoff: the inductive hypothesis, rooted form

2026-12-28. **Nothing here is checked.** Tags: [lean] = compiles locally (exit 0, axioms `propext`,
`Classical.choice`, `Quot.sound`); [script] = one script, one evaluator; [derived] = paper only.

**Verdict: nothing beyond round-14 Theorem A.** The hypothesis `ColRC` below n has one use that I
can find: a vertex (or a set, pointwise) that the cards name. Tasks 1 and 3 are now compiled, but
their content is round 14 (`t1.md` §3.3, Theorem A at Z = {z}, Lemma PIN, shadow S5). Task 2 gave
only restatements and one calibration. Stopped early, as instructed.

## 1. Lean artifact

`lean/Recon/Scratch/r80_induct/Induct.lean` (755 lines, sha256 `42331c92ac7dbba3…`; copy
`Induct.lean.txt`). Self-contained copy of the r79 definitions; imports `Mathlib`, `Recon.Basic`,
`Recon.Checked.L_kelly_edge_count`, `Recon.Checked.L_kelly_card_edges_add_degree`.
`cd lean && lake env lean Recon/Scratch/r80_induct/Induct.lean` → exit 0 (`compile.log`).
All of the following are theorems with complete proofs, not candidate Props.

| Declaration | Says | Order bound |
|---|---|---|
| `RootedHypo G c H d z z'` (def) | σ with σz = z′, colours kept, and for every x ≠ z a colour-preserving card map sending z to z′. No card at z. | — |
| `rootedStep` | `ColRC n` → `RootedHypo` at order n + 1 → coloured isomorphism with z ↦ z′ | n ≥ 2 (two vertices besides z for the degree count); effective n ≥ 3 since `ColRC 2` is false |
| `rooted_iff`, `rooted_iff_at` | given `ColRC n`: (∃ z z′, `RootedHypo`) ⟺ `ColIso`; pair by pair with `ColIsoAt` | same |
| `rows_differ` | order N ≥ 4, `ColRC` below N, ¬`ColIso` → no rooted deck of G is a rooted deck of H. Uses only `ColRC (N−1)`; does not use that G and H are hypomorphic. | N ≥ 4 |
| `similar_of_rooted` | one graph: vertices with equal rooted decks are similar | n ≥ 2 |
| `two_card_of_moved` | generic half of Lemma PIN: a card map at x moving z to σu gives G − u − t ≅ G − x − z, u ∉ {x, z} | none |
| `moveWitness_of_moved` | Lemma PIN with the degree window (uses the checked edge count) | order ≥ 3 |
| `starPin_step`, `starPin_step_col` | `ColRC n` → every `StarPin` graph of order n + 1 is reconstructible (plain and for every colouring) | n ≥ 2 |
| `degIsolated_step` | smallest instance: some degree at distance ≥ 2 from all others | n ≥ 2 |
| `moved_everywhere` | S5: `ColRC n`, hypomorphic, not isomorphic → every z has a card x with a `MoveWitness` | n ≥ 2 |
| `pointStep'` | r79 `pointStep` as a corollary of the rooted step | n ≥ 2 |
| `rc_of_residual` | shape of an induction-carrying reduction (§3) | — |
| `vertex_data_is_card_data` | a vertex function kept by every hypomorphism G → G is constant on removal-similar vertices | none |

```lean
def MoveWitness {n : ℕ} (G : SimpleGraph (Fin n)) (x z : Fin n) : Prop :=
  ∃ u t : Fin n, u ≠ x ∧ u ≠ z ∧ t ≠ u ∧
    Nonempty (G.induce ({u, t}ᶜ : Set (Fin n)) ≃g G.induce ({x, z}ᶜ : Set (Fin n))) ∧
    ∃ β : ℕ, β ≤ 1 ∧
      (G.neighborSet u).ncard = (G.neighborSet z \ {x}).ncard + β ∧
      (G.neighborSet t \ {u}).ncard + β = (G.neighborSet x).ncard
def StarPin {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ∃ z, ∀ x, x ≠ z → ¬ MoveWitness G x z
```

## 2. Task 2: what the row/column tension forces

F_G(z, T) = number of w with (G − w, z) of rooted type T. Every claim below went through the
triage test.

1. **"Some row of G is a row of K"** is equivalent to G ≅ K given the hypothesis (`rooted_iff`
   [lean]); the pair (z, z′) is not named by G or by the deck. Restatement.
2. **A type T in one row only.** If the column sum of T is 1, the deck names a pair (z_T, z′_T).
   The obligation "their rows agree" is still equivalent to G ≅ K, and I found nothing that forces
   it: with z′_T = σu, u ≠ z_T, all that follows is a `MoveWitness`. No consequence for G alone.
   [derived]
3. **Rooted Kelly counts.** Row z determines every rooted count at z below order n. Rooted counts
   of order ≤ 3 are card data (degree, neighbour degree sum, triangles). Order 4 is not: at
   pseudo-similar pairs u, v (G − u ≅ G − v, not similar; orbit-of-three construction) the rooted
   induced 4-counts differ in 42 of 60 samples of order 8 and 78 of 181 of order 11, the 5-counts
   in 60/60 and 165/181; unrooted counts agree as they must [script, `rooted4_pseudo.py`]. The
   exchange (u v) is a hypomorphism G → G, so no rooted count of order ≥ 4 is kept by every σ
   (`vertex_data_is_card_data` [lean] is the general form). So the first differing rooted count
   cannot be forced small; all one can say is "order ≥ 4". This is the general form of the
   review's C5 remark: σ must be chosen together with z. The atlas run `rooted4.py` (n ≤ 7) is
   vacuous: it found no pair with different counts, and graphs of order ≤ 7 are said to have no
   pseudo-similar vertices (Harary–Palmer, UNVERIFIED).
4. **Extremal z.** A unique vertex of maximum degree is named by every non-neighbour card; the
   neighbour cards need the window. Absorbed by `StarPin`. [derived]
5. **Other colourings, other orders.** Any coloured pair of order < n obtained by restricting card
   maps, and whose isomorphism lifts to G ≅ K, needs the deleted set matched pointwise: that is
   Theorem A. For a set S kept only setwise, G[S] ≅ K[S′] is free (restrict one card map from
   outside S), and if S is a module the cross edges are free too (restrict one card map from inside
   S), so the hypothesis is not needed; otherwise the cross structure is a gauge problem (|S| = 2
   is the pair line, not touched here). [derived]
6. **Side remark.** In `ColHypo` the clause d(σx) = c x follows from the card clauses for n ≥ 2
   (colour multisets of the cards; sum over x). The review called it real content. [derived, not
   compiled]

## 3. Task 3: class and polarity

- **Class.** `StarPin` (defined from G alone) is reconstructible at order n + 1 given `ColRC n`
  [lean]. Smallest instance `DegIsolated`. Neither is new as an idea (round 14, class shadow S5).
- **Coverage.** A degree-isolated z lies in the checked `pure_degree_class` only if no neighbour
  y and non-neighbour y′ have G − z − y ≅ G − z − y′ (read from the leaf text). I have no
  unconditional proof for `DegIsolated` and no membership fact: no leaf member is known, so "meets
  a leaf" cannot be decided. I did not compare with the other checked classes.
- **Polarity.** `rc_of_residual` [lean]: the conjecture follows from the step on the residual (no
  singleton colour class, G ∉ `StarPin`, the coloured family below n as hypothesis). So the class
  shrinks a minimal **coloured** counterexample. It does not shrink a minimal plain one: a minimal
  plain counterexample of order n gives `ColRC` below n only by padding, which uses larger orders.
  The four leaves do not carry the hypothesis, and the root cannot be reduced again. As the review
  says, the residual over all n is equivalent to the coloured family (`colRC_of_residual` one way,
  trivial the other), hence to the conjecture on paper.

## 4. Task 4: where it must fail

- The rooted step is signature-generic (its count at z is a score count). [script,
  `stockmeyer_rooted.py`] For Stockmeyer's B_n, C_n of order 2ⁿ + 1, n = 1, 2, 3 (construction from
  memory, verified by the script: hypomorphic, not isomorphic, equal column sums): the added
  vertices have equal rooted decks, pair (0, 0). So the conclusion of the step fails there and the
  coloured statement fails at order 2ⁿ. Consistent, not a test.
- Graph structure enters at two places only: the base `ColRC 3` (adjacency is symmetric; for
  tournaments the card at the third vertex may reverse the arc) and the degree window of Lemma PIN
  (checked edge count). Neither is inside the core step. **I did not reach a graph-specific step.**
- Kocay's hypergraphs fail at the base as well (a card of order 2 sees no triple). Infinite graphs:
  no induction on n.

## 5. Residuals

| Residual | Equivalent to its target? |
|---|---|
| ∃ z z′, `RootedHypo G c H d z z′` | yes, given `ColRC n` (`rooted_iff`) |
| the step hypothesis of `rc_of_residual`, all n ≥ 4 | yes: equivalent to ∀ n ≥ 3, `ColRC n` |
| `StarPin` reconstructible given `ColRC n` | compiled; no residual |

Next fully quantified missing lemma: none that is smaller than the target. The only open
statement is the hypothesis of `rc_of_residual`.

## 6. Reproduce

- Lean: command in §1; 11 `#print axioms` lines in `compile.log`.
- `python3 scripts/stockmeyer_rooted.py 1 2 3` (seconds; log `stockmeyer_rooted.log`).
- `python3 scripts/rooted4_pseudo.py 300` (about 3 minutes; log `rooted4_pseudo.log`).
- `python3 scripts/rooted4.py 7` (35 s; log `rooted4.log`; vacuous, see §2.3).
