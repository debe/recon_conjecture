# Round 30 direct build: separating simultaneous star lifts

**Status: `missing_lemma` (mathematical).** The frozen target is unchanged and
open. The helper file compiles locally; neither the frozen theorem nor the
next forcing obligation compiles as a theorem. No gate operation or
submission. Base of the mathematical dependencies: CI-green `2113de6`;
`dafeb73` adds no mathematical dependency. The assigned parent holder renewed
successfully at start; there was no subsequent lease-loss signal. Borg was
unavailable per the parent and was not contacted by this worker.

## Target and artifacts

Exact target:
`Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1`.

```sh
STEP=conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1
cd lean && lake env lean "Recon/Scratch/$STEP/r30_fullcard_build.lean"
```

The final file imports exactly `Mathlib`, the target statement module, and
`Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric`.
The checked helpers used from the last import are `extE`, `extE_a`, `extE_adj`,
`deg_T0`, `deg_extE`, and `ncard_sum`. `deg_T0` uses the checked edge count and
card-edge-plus-degree identity. No spectral, H1, or paper dependency. Mathlib
supplies `Iso.comap`, `Iso.mapNeighborSet`, finite sums, swaps, and the
support/three-cycle API. `source.lean.txt` is a copy of the exact final
Scratch source; `compile.log` records its hash, compiler commands, outputs,
and exit codes. `probes.txt` holds the two failing proof attempts, not part of
the compiling file. They elaborate through `simultaneous_separation` and (in
the second probe) `threecycle_noniso_exchange`, then `exact?` fails at `False`.
That failure records a mathematical gap, not evidence that the proposition is
false.

## Complete local proofs

- **`extend_of_source_aut`, `distinct_source_cosets`:** If the filled maps
  satisfy `p(t) = q(a(t))` for a source automorphism `a`, then `p` covers every
  pair avoiding `x` and every pair avoiding `z = a⁻¹(y)`. The deleted target
  vertices are distinct, so `x ≠ z`. At the remaining unordered pair `{x,z}`,
  transfer the degree of `y` by the second card and along `a`, then use the
  one-deleted degree equation for the first card. This yields adjacency
  preservation under `p`. The convention is the orbit of the **right action**
  by precomposition: `q ↦ q ∘ a`. Under the usual multiplication-by-
  composition convention, that orbit is written `q Aut(G)` (a left coset).
- **`distinct_not_one_swap`, `targetRel_support_ge_three`,
  `simultaneous_separation`:** Let `p_x = extE (e x)`,
  `A_x := G.comap p_x.symm`, and `r_xy := p_x ∘ p_y⁻¹` on the **target**.
  The actual card restrictions give `A_x = H` off `σ x` and
  `A_y = A_x.comap r_xy = H` off `σ y`; also `r_xy (σ y) ≠ σ x`.
  In a nonisomorphic pair, for *every* deck alignment and *every* independent
  choice of its whole family, different filled maps lie in different source
  automorphism orbits and their inverses disagree on at least three target
  labels. This support statement is about the actual maps, not a metric on
  cosets. No partition preservation, card rigidity, or coherence is assumed.
  The single-swap case is excluded as follows. If the swap moves a hole, the
  two restrictions already fix the disputed row except for the root pair;
  the transferred degree fixes that pair. If it moves neither hole, the
  moved vertices have equal contributions from outside the two holes. A
  swap in one row changes their degrees by opposite units. The full aligned
  deck preserves the global sum of degree squares; if the first row changed,
  this forces the other row to be unchanged under the swap. One of the two
  filled maps then gives a graph isomorphism.
- **`threecycle_pivots`, `threecycle_traces`, `threecycle_boundary_balance`,
  `equal_traces_threecycle`, `threecycle_noniso_exchange`:** In the case where
  `r_xy` is a three-cycle moving both target holes `u = σ x`, `v = σ y`, its
  orientation is forced: `u ↦ v ↦ z ↦ u`. Write `A = A_x`,
  `W = V \ {u,v,z}`, `X = N_A(u) ∩ W`, `Y = N_A(v) ∩ W`. The exterior
  traces at `(u,v,z)` are `(X,Y,X)` in `A` and `(Y,Y,X)` in `H`. The one
  uncertain interior bit satisfies
  `|X| - |Y| = [H.Adj u v] - [A.Adj u z]`, as integers. If `X = Y`,
  pulling back `A` by the swap of `v,z` gives `H` (equality only after this
  explicit relabelling). Thus a nonisomorphic pair with this relative map
  forces a **distinct trace duplication exchange on the same exterior**.
  This is actual simultaneous restriction data, not separate equality of
  type counts. No involution is assumed; a singleton relative swap was an
  excluded pattern, not a hypothesis on the frozen class.

## One precise remaining formal obstruction

Try the proposition `ThreeCycleBothHoles` in the same Scratch namespace. It
elaborates as a `def` only. With the imports above and the local definitions,
its fully quantified Lean body is:

```lean
∀ (n : ℕ), 3 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
  (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n), x ≠ y →
  (targetRel (e x) (e y)).IsThreeCycle →
  σ x ∈ (targetRel (e x) (e y)).support → σ y ∈ (targetRel (e x) (e y)).support →
  Nonempty (G ≃g H)
```

In English: **can the remaining cards rule out this particular unequal trace
exchange between a nonisomorphic pair**, when two of the maps force exactly
that geometry? The last compiler goal is `⊢ False` with `hnon`, `htrace`,
`hdiff`, every actual map `e`, and the simultaneous separation `hsep` in the
context (verbatim in `compile.log`). The scope is a forbidden pattern in a
hypothetical family, not a favorable class assumption on `G`. In a follow-up,
use the restrictions at roots outside the three targets; do not presume those
restrictions preserve the three marked vertices or their traces. The hand
control below explains why the remaining maps matter. There is no API blocker.

This is incremental, not a kernel-checked reduction: excluding this pattern
need not yield an actual near collision. There is no reason at present why a
hypothetical family for the frozen target must exhibit a three-cycle moving
both holes, or even any relative permutation with support three. Forcing a
source-automorphism collision or one-swap pair under *some* alignment, as an
unqualified last step, would be equivalent to the original reconstruction
claim: the gluing gives an isomorphism, and an isomorphism in turn gives an
alignment with all filled maps equal. No noncircular terminal forcing lemma
was found. Do not ask for cross-card agreement in place of it.

### One hand control (not a deck mate)

Take the common exterior path `a—u₀—v₀—b—c`. Add three independent vertices
`x,y,z`; in `A` attach `x,z` to `u₀` and `y` to `v₀`, and in `H` change only
`x` to attach to `v₀`. The identity matches the cards at `x`. Pulling `A`
back by `(x y z)` agrees with `H` off `y` (so the second match uses source hole
`z`). Both have the same edges *in number* and the same degree multiset;
the alignment of these two roots can be extended to a degree-preserving
bijection by exchanging the degree-3 and degree-4 labels appropriately.
They are nonisomorphic: their unique degree-4 vertices have respectively
three and two leaf neighbours. The full deck condition is absent: deletion
of the unique degree-3 vertex gives component sizes `(4,2,1)` in `A` and
`(5,1,1)` in `H`. Thus the two restrictions and the global degree census do
not suffice for `ThreeCycleBothHoles`. This is not a counterexample to that
proposition or a member of the frozen class. No other graph test/search was
run.

### Analogue check

For tournaments the missing orientation between two holes is not determined
by the number of arcs, and a swap of its direction leaves that count
unchanged. Hence the undirected degree-transfer/one-bit step is not available
from the tournament deck; generic two-hole transport alone is not a gluing
argument. For uniformity at least three, two omitted roots can simultaneously
hide many hyperedges. Even if total edge count fixes their total, it does not
recover their incidence; neither the one-bit argument nor the two-row
squared-degree calculation identifies the missing hyperedge set.
