# Round 32 B1 — independent Sol recovery review

**Reviewer:** `r32-collision-review` (Sol/high), not an Astra handoff. **Start:**
2026-12-19 18:40:52 UTC; work cutoff 18:55:52 UTC (15 minutes). I reviewed the
recovered files after the third quota stop (2026-12-18 21:39:22 UTC, exit 1 /
`stopped_usage_limit`, no final worker handoff). The *worker* exit and the
*Lean* exit on the recovered source are different evidence.

**Verdict:** the final Astra source contains a complete local legal-row
cut/realignment argument. It forces reachability, and yields an obstruction
for a hypothetical bad anchor, not a compatible replacement at the fixed
hole. The failed anchor attempt reaches two existential goals that its
respective branches exclude by injectivity and by adjacency preservation.
Neither `AnchorAtMin`, `ForceCompletion`, `B1`, nor the frozen leaf is
inhabited by these files. No substantive B1 case was closed beyond the
builder's pivot/already-compatible cases. No gate submission or checked
increment exists for this round. Recommend **stop/replan**.

## Reproduction and fidelity

[reproduce.log](reproduce.log) has full exact commands, hashes, compiler exits,
types, axiom output, and failed goals. `STEP` here is this directory's parent
step ID. Lean is 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
Review `HEAD`, `origin/main`, and the remote main ref were
`959c462e24ec05a399a12f411a54103cd658922b`; the bare local `main` ref pointed
elsewhere, so I used `origin/main` for ledger provenance. There the leaf is
frozen and the pointed-pair-symmetric dependency is checked.

| Unchanged input | SHA-256 | Lean exit |
|---|---|---|
| `r32_build/source.lean.txt` = `r32_build.lean` in Scratch | `6efe71c7dbf7c4db71c107bbe33d70469df7c78d1ffccc705e8f60b76fbe3bb1` | 0, no diagnostics |
| `r32_astra_continue/source.lean.txt` = `r32_parent/third-stop.lean.txt` = `r32_astra_continue.lean` in Scratch | `2a9c645912af94ff5c5b2b538e536dcbb5649fd6b6c39ba19670a5b7d84d4a3e` | 0, no diagnostics |
| `r32_astra_continue/anchor.failed.lean.txt` = `r32_astra_continue_anchor.lean` in Scratch | `22635f45e1d93a57812a0a9d70c6b6b5d96bc2141fc774bde51cb822594ab66b` | 1, two unsolved goals at 720:2 and 744:2 |
| `r32_build/direct.failed.lean.txt` | `c4edcbf9d556454e3a8abd0b6934d5718c98ff8bb8402e55e21c082585a01c1c` | 1, one unsolved goal at 43:16 |

I ran `(cd lean && lake env lean Recon/Scratch/$STEP/<file>.lean)` on the
three existing Scratch copies, and `(cd lean && lake env lean --stdin)` on
the unchanged direct-failure archive. I piped each final archive concatenated
with its original query suffix (`r32_build/axioms_suffix.lean.txt` and
`r32_astra_continue/checks.lean.txt`, respectively) into
`(cd lean && lake env lean --stdin)`. Both query runs exited **0**; every
reported dependency set is exactly `[propext, Classical.choice, Quot.sound]`.
The Astra suffix includes an actual example of `ForceCompletion → AnchorAtMin`,
not an instance of the premise. No successful file imports either failure.

The first 369 lines of the final Astra archive are byte-for-byte the entire
Sol builder source. The failed anchor file in turn has the full final Astra
source as a byte-identical prefix. The initial Astra archive added only the
`AnchorAtMin` Prop; the resumed passage archive includes the diagonal iff
body and passage interface, and the second-stop archive is an intermediate
with a logged `DecidableEq` failure. Neither intermediate is the final
compilation evidence. In the final source, the suffix in `Recon.R32Astra`
contains the diagonal iff, actual row installation and blocking, the
puncture reachability and transfer, and the `Carry` obstruction. These are
new *relative to the builder baseline*, not claims of mathematical novelty.

The only imports of the two final sources are `Mathlib`, the frozen `S_STEP`
module, and the checked pointed-pair-symmetric module. The graph API used is
`extE`, `extE_a`, `extE_ne`, `extE_adj`, `isoOn`, `ncard_sum`, `deg_extE`,
`deg_T0`; the pointed-pair class theorem is not applied. I found no circular
or paper dependency, no weakened binder, and no use of a failed draft as
an assumption. The actual `frozen_class` `rfl` identifies `ClassReconstructible
Residual` with the frozen leaf: `Residual n G` applies to **G**, not H. `B1`
retains `3 ≤ n`, nonisomorphism, and the distinct pivot pair. `GlobalMinAll`
quantifies every alignment, actual family for it, and distinct comparison
pair. Via `support_card`, target-side relative support and the source
`Dfin` have the same size (the bijection is `extE (e y)`). `Extends` requires
`∀ z ∈ Dfin, ∃ f : card G z ≃g card H (σ z), ∀ a ∉ Dfin, ...`, i.e. one
whole row per hole, not one row per exterior image or survivor pair.

The builder's `completion_iff` uses a single supported permutation `r`,
`p = extE (e x) ∘ r`, and **all** surviving pairs meeting `Dfin`. It recovers
exterior–exterior pairs from `exterior_adj`; the exceptional case where
those endpoints are the two exterior pivot holes uses the aligned degree
and hole defect. The reverse translation takes `r = P⁻¹ ∘ extE f`.
`forcing_iff_B1` supplies the two pivot rows as needed and is an equivalence,
not a reduction. The local round-30 consumer is `globalMin_extends_iso` via
`extends_coherent` and `coherent_min_iso`; `extensionAtMinNonIso_iff` in the
round-30 archive uses existence of a distinct minimum pair and restricts
`GlobalMinAll` to the chosen alignment for that consumer. Those archives are
not checked dependencies, and the recovered source does **not** apply the
consumer.

## Builder count and the pentagon

Write `p_j = extE (e j)` and `t_j = p_j⁻¹(σ y)`. For `j ∉ {y,a}` both
`t_j` and `a` survive deletion of `j`: `t_j = j` would imply `σ y = σ j`.
`sameMap` therefore identifies `b_G(t_j,a)` and `b_H(σ y,p_j(a))` in that
**same** row. The difference of sums is exactly the two omitted differences,
with `t_y = y` and `p_a(a) = σ a`. The `M` reindexing sums over each
permutation's unique preimage/image; it neither assumes a Latin family nor
asserts injectivity across holes. The sign and orientation in the brief
match the Lean identities. These two forms use no `3 ≤ n`.

Subtracting 1 in the two `M` sums gives `deg_G(a) − deg_G(y) + E(y,a)` for
`3 ≤ n` using matched hole degrees. Let `t = p_a⁻¹(σ y)`. The two right-hand
boundary differences are, respectively, `deg_G(a) − deg_H(p_y(a))` and
`deg_G(t) − deg_H(σ y)` (apply the defect at hole `a` to `t`, reversing both
adjacencies). Thus `correction_iff_degree` is reversible, with exact form
`E(y,a) = deg_G(t) − deg_H(p_y(a))` for `y ≠ a` and an actual family. On
that domain this is not extra information independent of the degree form;
the degree rewrite does not recover the dropped per-row survivor tests.

The supplied single pentagon control has `G=H` at the adjacency-bit level,
identity alignment, and swaps the two neighbors of each hole. It meets the
diagonal, hole-star and degree tests and all the displayed aggregate counts.
For hole 0 the survivor edge `(1,2)` goes to nonedge `(4,2)`. At
`(y,a)=(4,2)` the surviving differences for holes 0 and 1 are `+1` and `−1`.
This detects cancellation and refutes the inference from these aggregate
tests to all same-row survivor constraints for arbitrary filled permutations.
It is **not** an actual card family, a way to minimize over actual families,
a counterexample to B1, or a reconstruction counterexample. In particular
it does not rule out methods that also use other actual-family constraints.

## Astra cut and realignment: why it is legal, and where it stops

Use `P = p_x`, `Q = p_y`, `D = Dfin e x y`, and `t = P⁻¹ v`. The actual
`exteriorPunctureReach` hypotheses are a global minimum, `z ∈ D`, `z ≠ x,y`,
and an **arbitrary** target puncture `v ≠ σ x,σ y` with `t ∉ D`. No map
`card G z ≃g card H v` is assumed. The proof is not an illegitimate splice
of arbitrary permutations:

1. `supported_diagonal_iff` is a separate exact equivalence for `z ∈ D`.
   A permutation fixing the exterior cannot send an interior point outside
   (by injectivity). When `P⁻¹(σ z) ∈ D`, swapping `z` with it gives the
   support-and-diagonal part only. It need not preserve any survivor pair.
2. `Mixed` has unconditional equality arcs `Q a = P c`, and mismatch arcs
   for `a,c ≠ z`, `Q a,P c ≠ v`, whose target adjacency bit differs from
   the source bit. `exterior_mask_transparent` removes the target mask on
   **cut-crossing** ordered pairs (`a ≠ y`, `c ≠ x`), not on arbitrary
   pairs. Indeed `P t = Q t = v` and `t ≠ x,y`. If `Q a = v` then `a=t`
   so card `x` compares both images; if `P c=v` then `c=t` so card `y`
   does. In either case there is no mismatch to erase.
3. If `y` is not reachable, let `S` be the set reachable from `x`. It is
   closed under `Mixed`, contains `x` and excludes `y`. Choose `Q` on
   `S` and `P` off it. A cross-side image collision would give an equality
   arc leaving `S`, so the mix is injective and hence bijective on `Fin n`.
   Same-side pairs are legal in the corresponding pivot card (its hole is
   not on that side). Every mixed **survivor** pair is legal by transparency
   and closure, reversing the endpoints by symmetry if needed. The body
   actually calls `rowOfPerm`, using `isoOn` to restrict the resulting
   permutation `p` to the complements of `z` and **`p z`**, and
   `filled_rowOfPerm` recovers the *entire* filled permutation.
4. If `z ∈ S`, compare that row with `Q` at `k=y`; otherwise compare it
   with `P` at `k=x`. In either case the filled maps agree on the entire
   exterior and at the interior point `z`, and injectivity in the chosen
   pivot implies `p z ≠ σ k`. `blocks_realignment` takes `j = σ⁻¹(p z)`.
   Here `k` differs from `z` and `j`. `install_row` swaps the source indices
   `z,j` in the alignment, installs `f : G-z ≃g H-σ j`, and for the
   displaced `j` uses `(e j).trans f.symm` then `.trans (e z)` to land at
   `H-σ z`. The other rows are unchanged except for reindexing, and the
   filled pivot at `k` is unchanged. This really is an actual family.
   `saturated_of_agrees` now applies: the new pair has disagreement
   contained in `D` and misses `z`, contradicting the global bound.

The call to minimality is on that **realigned** family and a potentially
new pair of holes. Fixed-alignment minimality does not justify this call.
In the bad-anchor specialization `v = σ z`, the exterior `t` differs from
`z ∈ D` and `P t = Q t = σ z`, so neither possible `p z` is `σ z`.
The swap is not cosmetic. The argument only needs comparisons for the
constructed swaps and pairs; it does not demonstrate that every imaginable
weakening of `GlobalMinAll` fails. The output is reachability; the mixed row
exists **inside the assumed-no-reachability contradiction**, not in the
actual downstream situation. Its target is `p z`, not the test puncture `v`.

`passage_at_matched_iff` is pointwise and reversible: for the non-equality
branch of `Passage`, both `Q a` and `P c` avoid `σ z`, so both inverse images
in the single `e z` avoid `z`. `extE_adj` identifies the pulled-back source
adjacency with the same target adjacency in H. Thus after rewriting to H
there is no independent pair constraint from the chosen puncture row. The
family still contains `e z` (and installation can use it in the displaced
row); its images are absent from `Mixed`. `puncturedReachAtBadAnchor` applies
the reach theorem with `v = σ z` and transports the relation via the iff.
Its body discards order, `Residual`, nonisomorphism and explicit `x ≠ y`.
Indeed `z ∈ D` already implies the pivots differ. Neither count, correction,
hole-degree identities, connectedness, nor any no_h1-specific exclusion is
used by the new cut/reach/obstruction proofs.

Edge checks at the interface, not additional controls: the two-hole count is
vacuous for `n≤1`; `n=2` needs no matched-degree claim in that count, and is
outside the corrected/exterior-pivot degree theorem. The reach hypotheses
force `x,y,z,t` distinct (including `t ≠ z` by exteriority), so no such bad
anchor case at `n≤3`. For any isomorphic `G,H`, a global isomorphism supplies
an alignment and family with identical filled maps, making the all-alignment
minimum zero and the nonempty-support premise inapplicable. This includes
complete/empty graphs paired with themselves. Disconnected graphs and
isolated vertices require no extra step in the generic cut argument: it
checks adjacency and nonadjacency for every survivor pair without a
connectedness, nonempty-neighborhood or degree assumption.

## What the obstruction and failed branches actually say

Let `L(a,c)` mean `Q a = P c`; the equality-only reachable set from `x` is
its orbit under `P⁻¹ ∘ Q`. `exteriorPunctureObstruction` gives either **(i)**
`y` is in that orbit, or **(ii)** a mismatch arc from `a` in that set to `c`
outside it. In (ii) both source points avoid `z`, both specified target
images avoid `v`, their adjacency bit differs, and the two pair states are
not `EqvGen (Carry e)` related. The proof of (ii) finds an arc leaving the
equality-reachable set using mixed reachability; it cannot be an equality
arc by closure. It gives no mismatch witness in (i).

`Carry e` uses both survivors in **one** chosen row `e j`, allowing an
endpoint swap; the equivalence closure also allows reversing steps and
composing them. This is the whole supplied family, not the collection of
all possible card isomorphisms or realignments. In the inference used here,
`chain_bit` merely propagates the adjacency bit; the no-chain conclusion
follows from the already displayed `hbit`. Enlarging to all legal survivor
transports would still not connect endpoints with different bits. The
relation carries labels and surviving-domain information, but nothing here
makes same-bit pairs connected, makes pairwise choices simultaneous, or
produces any one legal fixed-target row. The obstruction rules out a
separating closed cut under its hypotheses, **not** either alternative for
a bad anchor or any identified subclass of the frozen core. Even the bad
anchor itself is not excluded. `t` being exterior makes it a fixed point
of `P⁻¹ ∘ Q`; that observation does not separate the two pivot orbits.

The failed anchor file starts by assuming exteriority of `P⁻¹(σ z)`, and
collects the count, degree rewrite and punctured reach. They do not discharge
either exported goal:

- **Line 720, equality orbit.** `U(a) := a ≠ y ∧ (a = x ∨ R a = Q a)`
  (`R = p_z`) separates `x` and `y`, so an equality arc `Q a = P c`
  crosses from `U` to its complement. Hence `a ≠ c`. `noJoint` is valid;
  the open goal after `apply noJoint` asks for a single `p_j` with images
  `Q a` and `P c` on those distinct inputs, i.e. asks an injective map to
  repeat an image. Membership in `U` does not force the two selections of
  `R` (in particular `a=x` is unconditional in `U`, and `c∉U` does not
  imply `R c=P c`). The two marginal hits use the distinct rows `y` and
  `x`. The joint witness is **contradicted**, not just missing a lemma.
- **Line 744, mismatch arc.** The one-step lift asks for some `j` with
  `a,c ≠ j` whose ordered **or swapped** survivor image pair is
  `(Q a,P c)`. The marginal hits again use `y` and `x`, not a common row
  with both survivors. `extE_adj` (and target symmetry for a swap) would
  identify the two bits, contrary to `hbit`. In fact any chain would
  preserve the bit and is already excluded. Here too the attempted
  existential is **contradicted**, not a missing fact about actual families.

These failed inferences do not refute `AnchorAtMin`; an argument would have
to exclude the branch configurations by other means, rather than realize a
forbidden coupling while holding the branch data fixed. The original direct
builder failure independently still asks for one actual `G-z ≃g H-σ z` row
matching all exterior images after detecting that the supplied row does not.

## Recovered handoff (reviewer-authored)

Retain `install_row`/`blocks_realignment` as local infrastructure where a
legal candidate already exists, and `exteriorPunctureReach` as a genuine
necessary condition from actual maps and minimality. `supported_diagonal_iff`
identifies exactly the diagonal subgoal; it does not supply the needed support
membership. `exteriorPunctureObstruction` classifies a putative failure but
has no demonstrated route to the downstream `Extends` consumer. There is no
statement-fidelity objection to the fixed local target; the interpretation to
correct is “a new obstruction closed a core B1 case.” It did not. The full
missing obligation remains `ForceCompletion` with the unchanged quantifiers;
even `AnchorAtMin` at an arbitrary nonpivot support hole is open in this
artifact. Do not retry the same marginal-to-joint goal or promote the
obstruction to a smaller reconstruction problem. Stop this line under the
current allocation and re-plan; no new proof campaign or literature check
was undertaken.

**Stop:** 2026-12-19 18:46:06 UTC. Assigned reproduction and review complete; lease ref unchanged at exit. No lease or other shared state writes.
