# Round 89, angle SYSTEM: use all n card maps at once

Ideator handoff, 2026-12-30. **Nothing here is checked.** **[local]** = `lake env lean` exit 0, no gap marker,
axioms `propext, Classical.choice, Quot.sound`; **[script]** = explicit witness, one evaluator; **[derived]** =
paper argument, unreviewed. Literature novelty of every item: UNVERIFIED (no search made; nearest known
name: balance equations, Krasikov–Roditty 1987, content UNVERIFIED in this repo).

## 0. Verdict

- One new tool that uses the whole family of card maps: a **localised Kelly lemma** (section 1) [local]. It needs no
  commutation, no pinning, no H1, and does not choose one composite of two maps.
- **No idea here deserves a deep budget for a leaf.** The trigger that would make the tool bite cannot hold at a
  pinned hole [local], and at every blind hole of the two r88 witnesses tested it fails too [script]. Odds of
  leaf progress from this line: about 1 in 100.
- The imported theories (extension theorems, inverse monoids, stability, property testing) give nothing; reasons in
  section 5.

## 1. The mechanism

Let `p z : G − z → K − p_z(z)` be card maps, `z ↦ p_z(z)` a bijection. Let `A` (sets in `G`) and `B` (sets in `K`) be
families of `m`-sets, `0 < m < n`, closed under the holes **inside** the sets: `z ∈ U ∈ A ⟹ p_z(U) ∈ B`, and back.
Then for every isomorphism-invariant `φ`:

    Σ_{U ∈ A} φ(G[U]) = Σ_{W ∈ B} φ(K[W]).

Closure under holes *outside* the sets gives this trivially, term by term. Here no term is matched: `G[U]` and
`K[p_z U]` differ at the star of `z`. For A = B = all m-sets it is Kelly's lemma; the statement says Kelly's
lemma holds separately on every component of the groupoid of the card maps acting on `m`-sets.

Proof: for `U ∈ A` and an `m`-set `W ≠ U`, some `z ∈ U ∖ W` exists; `p_z` moves `(U, W)` to `(p_z U, p_z W)` and
keeps `φ(W)` and `|U ∖ W|`. Weight each such `z` by `1/|U ∖ W|`: the off-diagonal double sums over `A` and `B` agree.
The full double sums are `|A| N(G) = |B| N(K)` by Kelly. The diagonal is what is left.

File `lean/Recon/Scratch/r89_system/LocalKelly.lean` (imports `Mathlib` only; archive `system/LocalKelly.lean.txt`, output
`system/lean_compile.log`). Command, from `lean/`: `lake env lean Recon/Scratch/r89_system/LocalKelly.lean`, exit 0.

| Declaration | Content | Kind |
|---|---|---|
| `local_kelly` | set functions `a, b` transported by `p`; `(A, B)` closed; `k < n`: the `k`-sets containing a member of `A` (with multiplicity) carry the same total as for `B` | proof |
| `local_kelly_self` | the case `k = m`: `Σ_A a = Σ_B b` | proof |
| `parity_trap` | no closed `(A, B)`, `A ≠ ∅`, with `(−1)^{e(G[U])} = c` on `A` and `(−1)^{e(K[W])} = −c` on `B` | proof |
| `labelled_trap` | a finite family of labelled graphs with equal signed `m`-counts has no involutive moves `s_u` (`u ∈ U`, `|U| = m`), each changing only the star of `u` and always the parity of `e(H[U])`. The moves need not commute | proof |
| `loop_trap` | `Z` a set of `m` τ-pairs, `A` its transversals, parity `c` in `G` and `−c` in `K`: the card maps cannot all keep the pairs of `Z` off the hole. The image of the widow is unrestricted | proof |
| `pinned_not_keeps` | one pinned card map at a hole of such a `Z` cannot keep `Z` off the hole | proof |
| `ExoticKeeps` | candidate Prop, truth unknown (section 3) | **statement only** |
| `pinned_hole_of_exoticKeeps` | `ExoticKeeps` ⟹ every odd loop of an aligned hypomorphic pair under H1 has a hole with a pinned card map | proof, conditional |

Reading for the leaves [derived]: if `M[Z]` has all degrees even, the parity is constant on the transversals of `Z`
(switching one pair flips an even number of matching blocks; other blocks are τ-symmetric), and `K = G^Q` has
the opposite parity iff `Z` contains an odd number of `Q`-blocks. Chordless Q-odd cycles are the smallest case.
The script asserts this constancy on up to 200 such `Z` per witness.

## 2. By-product: commuting systems are dead [derived, from the mechanism; not compiled]

Suppose graphs `H_S` (`S ⊆ V`, n ≥ 3) are pairwise hypomorphic, `H_S` and `H_{S △ u}` differ only at the star of `u`,
and `H_{u} ≠ H_∅` for every `u` (toggles that commute). Contradiction:
1. The value of the pair `uv` in `H_S` depends only on `S ∩ {u, v}`. For `U ⊂ V` proper,
   `Σ_{S ⊆ U} (−1)^{|S|} (−1)^{e(H_S[U])} = 0` (alternate Kelly's signed count; sets missing some `u ∈ U` cancel).
2. For `U = {u, v}` this says the value is constant or depends on one of `u, v` alone: that vertex *owns* the pair.
3. Equal edge counts: every vertex owns at least two pairs (one gained, one lost). Take a shortest directed cycle
   `U` of the ownership digraph. It has no chord, so `|U| < n`, and each `u ∈ U` owns exactly one pair in `U`.
4. Toggling `u` flips `e(H_S[U])`, so the sum in 1 is `± 2^{|U|}`. Contradiction.

Step 2 is the graph-specific one: an arc has no invariant sign, so for tournaments the value may be the
exclusive-or of the two toggles; for 3-graphs step 1 at pairs sums over all third vertices.
Consequence for a counterexample, for every choice of card maps: some ownership cycle `U`, `|U| < n`, does not
extend to a cube of hypomorphs. This is a new death criterion next to those of r82. No leaf conjunct gives commutation.

## 3. The one candidate, and its kill test

**Wall addressed: 6** (few blind holes exist): the trap needs every hole of the loop. It also allows unpinned maps, the
case left over by r87 and r88. It does not pass wall 1: all input is counts below n; what is new is that they are
localised by the maps.

**Nearest earlier items.** `deep/arf_card_sums` C1.5(a): `Σ_{Z ∋ i} ± σ(Z) = 0` over the shortest Q-odd cycles at a pair;
that is a tie per vertex, this one is per component of the map system. r87 `triangle_wall`: one *pinned* map. r14
`t1.md` Theorem A and r80: maps that keep a set pointwise named; here the family moves.

**First obligation** (compiles as a statement, exact text in the file):

    ExoticKeeps: H1 (rational form), K τ-symmetric, Z a τ-closed set of m > 0 moved pairs with opposite constant parity on
    transversals, z ∈ Z with a matching neighbour in Z, card z blind, no card map at z pinned
      ⟹ some card map q at z, and its inverse, permute the pairs of Z off the pair of z.

**Consumer.** `pinned_hole_of_exoticKeeps` [local], for loops in which every pair has a matching neighbour in the
loop. On `…__rest__r__r__r__r` (D and E) it would give: every Q-odd loop has a hole with a pinned card map. That does
not close the leaf; the pinned case is where the known half-blind loops live (r85 M3).

**Kill tests run** (`system/keeps_test.py`, log `system/keeps_test.log`, under a minute):
- My first version had no matching-neighbour clause. It is contradicted by r88 `tc_witness` (H1 exact, K ≇ G): 8 blind
  holes, 64 card maps each, none pinned, and none of the 128 odd sets through the pair is kept [script].
  Reason [derived]: with no matching neighbour in `Z`, `Z` minus that pair is itself odd, and one map keeping it is
  already contradictory. The clause was added; the consumer still compiles.
- `d5tc_witness`: 0 odd sets kept at all 8 blind holes. At the 4 pinned holes `pinned_not_keeps` forces this.
- **The repaired version has not been tested on anything**: no blind hole with a matching neighbour and only
  unpinned maps is on record (r88 PINNED iii). If none exists, `ExoticKeeps` is vacuous and its conclusion is
  `PinAtMatch` of r88 in a weaker form.

**Honest odds.** `ExoticKeeps` true for a non-vacuous reason: 5%. Leaf progress through it: 1%. Not recommended.

## 4. Restatement and transfer checks

- Restrict a global isomorphism `g` to the cards: `B = g(A)`, and `local_kelly` is trivially true; the trigger of
  `parity_trap` fails. So the lemma is a necessary condition on every system, not a restatement. But "every
  counterexample carries a closed family of opposite parity" is, by `parity_trap`, the statement that there is no
  counterexample. Any use must produce the family from H1.
- `local_kelly` is pure counting and holds for tournaments and, with induced substructures, for hypergraphs. By
  itself it cannot separate them from graphs. Graph-specific input enters only through the parity and τ.
- A τ-closed family with constant opposite parities never contains a set through a pinned hole [derived, same
  argument as `pinned_not_keeps`]. For pinned maps only the weighted identity `local_kelly_self` remains, where Q-odd
  and Q-even sets mix; no way to evaluate a component is known.

## 5. The other mechanisms of the brief

| Mechanism | Verdict |
|---|---|
| Extension of partial automorphisms (Hrushovski; Herwig–Lascar) | applies to every finite family, hence carries no information (r14 `t4.md`, "vacuous"); a bounded extension is contradicted there |
| Inverse monoid / groupoid of the composites | the cocycle form is `reconstructible_iff_cocycle` and `iso_iff_comp_one` (r14, r77): restatement. Acting on m-sets instead of points gives section 1 |
| Stability: "nearly an automorphism ⟹ near an automorphism" | fails for a vertex-transitive graph minus a vertex: its card maps from the parent move every vertex, with defects at two points. C19^5 − v is on record with H1 and no vertex or τ-orbit kept by every card map (r80) |
| Cocycle rigidity | needs a spectral gap or many commuting maps; section 2 is what full commutation gives |
| Property testing, averaging over holes | averaging the maps gives only a fractional isomorphism (dead, r79) |
| Counting partial symmetries over pairs of holes | every such count below order n is a deck count; section 1 is the refinement by component |

## 6. Handoff

- Usable: `local_kelly`, `labelled_trap` (any later argument that finds a family of sets or labelled graphs closed under
  the moves). A builder could compile section 2 (about 150 lines; `labelled_trap` covers step 4 only).
- Missing statement if someone continues: `ExoticKeeps`. Before any budget: an explicit blind hole with a matching
  neighbour and no pinned map (r88 PINNED iii), since without one the statement cannot be tested.
- No gate, desk, git or borg action; no tracked file edited.


## Correction after review (r90/review.md)
`pinned_hole_of_exoticKeeps` also assumes a matching neighbour in the loop for every pair, K τ-symmetric, and m < n.
