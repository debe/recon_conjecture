# Round 32 Sol build — actual-family collision count

Start **2026-12-15 16:25:27 UTC**. Base `959c462e24ec05a399a12f411a54103cd658922b`,
matching `origin/main` locally. `STEP` below is the long `…__walk_degenerate__no_h1`
step ID naming this directory. The step is **frozen**. Parent owns `debe/r32-collision`.

## Target and consumer

Target: `Recon.Statements.S_<STEP>`, the frozen class reconstructibility statement.
`Recon.R32Collision.B1` is the fixed `ExtensionAtMinNonIso` formulation from the
local `Recon.R30LatinDescent`. `frozen_class` compiles by `rfl`, identifying the
verbatim `Residual` with the exact predicate of the frozen statement (on **G**).
`GlobalMinAll` is over every alignment, actual family, and distinct pair. No
coherence, Latin, rigidity, marked-set preservation, degree range or balancing
premise was added. The intended consumer is the local round-30
`globalMin_extends_iso` via `coherent_min_iso` and the local Latin lemma, as in
`extensionAtMinNonIso_iff`. Those are not checked dependencies and were neither
imported nor assumed in this build. B1 itself is not a reduction of the leaf.

Imports (complete list):

```lean
import Mathlib
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric
```

From the last module, whose step is checked on main, the proof uses only
`extE`, `extE_a`, `extE_ne`, `extE_adj`, `isoOn`, `ncard_sum`, `deg_extE`,
`deg_T0`; **not** its class theorem. The `support_card` argument was adapted
from the local round-30 exterior source and recompiled here. There are no Scratch
imports or literature premises. The count, control, and local compatibility
lemmas do not use the `no_h1` residual hypotheses. This is general scaffolding,
not a class-specific simplification.

## What compiled

- `sameMap` preserves the edge bit on **two survivors of the same actual map**.
  Set `p_z = extE (e z)` and `t_z = p_z⁻¹ (σ y)`. For `z ∉ {y,a}`,
  `t_z ≠ z` by the diagonal anchor and injectivity of `σ`, and both inputs
  `t_z,a` survive. Thus `b_G(t_z,a) = b_H(σ y,p_z(a))` pointwise in `z`.
- `twoHoleCount` sums the differences and leaves both unsimplified exceptional
  terms. `collisionCount` reindexes using exactly `M(a,c) = ∑ z [p_z(a)=c]`.
  It uses each `p_z`'s bijectivity, not injectivity across holes. The sign and
  orientation in the brief are correct. Neither statement needs `3 ≤ n`.
- `correctedCount` keeps the same exceptional terms and replaces the left side
  by `deg_G(a) − deg_G(y) + E(y,a)` for `3 ≤ n`, using the actual aligned degrees
  and `M−1` on both sums. `degreeDefect` is the source-minus-target version of
  `deg_extE`. In particular `correction_iff_degree` compiles the equivalence
  (for actual families and `y ≠ a`) with
  `E(y,a) = deg_G(p_a⁻¹ (σ y)) − deg_H(p_y(a))`.
  The second boundary term uses the defect for card `a` with source survivor
  `p_a⁻¹ (σ y)`, with both adjacencies reversed by symmetry. Thus the corrected
  sum is **scaffolding only**: it imposes no extra constraint on an actual
  family, and the degree rewrite with the maps fixed is reversible, not a
  new source of boundary information. Keep the boundary-adjacency statement
  and `sameMap` available rather than using the degree wording alone.
- `onePointControl` is one compiled, explicit information-loss control, not a
  graph search or deck-mate test. On the pentagon with identity alignment,
  the permutation for each hole swaps its two neighbors and fixes everything
  else. These permutations fix the designated holes, preserve the hole stars,
  have all degree sums 2, and satisfy **every** displayed `M` count equation.
  They are **not** an actual card family: for hole 0 the edge `(1,2)` goes to
  `(4,2)`, a nonedge. At `(y,a)=(4,2)` the surviving differences from holes 0
  and 1 are `+1` and `−1`. This exhibits a cancellation if the aggregate is
  substituted for the same-map pair constraints, even retaining diagonal and
  degree/defect data. It does not assert insufficiency under global minimality
  of *actual* families or supply a counterexample to B1.
- `exterior_adj` removes all exterior–exterior pairs from the completion test.
  The pivots' common exterior map preserves these pairs: use one card when
  both endpoints survive it; if the endpoints are the two exterior pivot
  holes, then `p_x(y)=p_y(y)=σ y` and the aligned degree plus the hole defect
  supply the edge bit. `completion_iff` then gives an exact two-way translation
  of the requested extension into one supported permutation with a diagonal
  constraint and pair constraints only on pairs meeting `Dfin`.
- `saturated_of_agrees` uses global minimality on actual families: a distinct-hole
  pair in any alignment that agrees on the whole exterior can have no further
  agreement point in `Dfin`. Consequently `extension_avoids_pivots` says any
  actual exterior extender at a third hole must avoid **both** pivot images
  at each interior vertex. It applies minimality to the genuine `Function.update`
  family using that extender. This is a necessary compatibility test **after**
  obtaining a candidate, not an existence argument or permission to change maps.

## One blocker for Astra — `missing_lemma` (mathematical)

Produce the **one simultaneous supported completion** at each nonpivot hole
`z ∈ Dfin`; do not infer a candidate from census cancellation or apply
minimality to a permutation before it satisfies the actual card constraints.
The target is exactly the following elaborated Prop in `Recon.R32Collision`:

```lean
def Completion (e : Family G H σ) (x y z : Fin n) (r : Equiv.Perm (Fin n)) : Prop :=
  (∀ a, a ∉ Dfin e x y → r a = a) ∧
  extE (e x) (r z) = σ z ∧
  ∀ a c, a ≠ z → c ≠ z → a ∈ Dfin e x y ∨ c ∈ Dfin e x y →
    (H.Adj (extE (e x) (r a)) (extE (e x) (r c)) ↔ G.Adj a c)

def ForceCompletion : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ G H : SimpleGraph (Fin n), Residual n G → ¬ Nonempty (G ≃g H) →
    ∀ (σ : Equiv.Perm (Fin n)) (e : Family G H σ) (x y : Fin n),
      x ≠ y → GlobalMinAll e x y → ∀ z, z ∈ Dfin e x y → z ≠ x → z ≠ y →
        ∃ r : Equiv.Perm (Fin n), Completion e x y z r
```

In particular the diagonal requires `p_x⁻¹ (σ z) ∈ Dfin` (r fixes the
exterior, so maps the interior to itself); that alignment is **not** assumed.
The same `r` must work on every cross-cut and interior surviving pair.
`forcing_iff_B1` compiles; its reverse direction matters: `ForceCompletion`
is an exact interface, not a new reduction or an assertion that the count
forces completion. The direct B1 attempt closes `z=x`, `z=y`, and the case
where the supplied `e z` already works. It stops with a specific exterior
point of disagreement for `e z`, a true support lower bound for `(x,z)`, and
the goal `⊢ ∃ f, ∀ a ∉ Dfin e x y, (extE f) a = (extE (e x)) a`.
An exterior mismatch of the supplied map does not give a new legal map.
See `direct.failed.log` for the full compiler context (exit 1) and
`direct.failed.lean.txt` for the attempt. No remaining API error in that attempt.

## Reproduction and status

- Scratch: `lean/Recon/Scratch/<STEP>/r32_build.lean`; byte-for-byte archive
  `source.lean.txt`, SHA-256
  `6efe71c7dbf7c4db71c107bbe33d70469df7c78d1ffccc705e8f60b76fbe3bb1`.
- `cd lean && lake env lean Recon/Scratch/<STEP>/r32_build.lean`: final exit **0**,
  no diagnostics, Lean 4.36.0. `compile.log` records exact commands, outputs,
  source/archive hashes, and final axiom diagnostics. Appending
  `axioms_suffix.lean.txt` via `lake env lean --stdin` also exits **0**, and the
  queries report only `propext`, `Classical.choice`, `Quot.sound`.
- `initial_statement.lean.txt` is the standalone pre-proof statement draft;
  its stdin compile exits **0**. In the final source the two-hole, census,
  correction, information-loss control, and compatibility lemmas are complete
  local proofs. `B1`, `Completion`, `ForceCompletion` are Prop definitions;
  there is no inhabitant of B1 or ForceCompletion in the draft.
- No gate call, submission, checked increment, lease write, worker launch,
  borg, graph enumeration/sampling, protected edit, or shipping. Stop at this
  handoff; extension remains a mathematical gap for the single Astra sitting.

Handoff saved at 2026-12-15 16:33:30 UTC.
