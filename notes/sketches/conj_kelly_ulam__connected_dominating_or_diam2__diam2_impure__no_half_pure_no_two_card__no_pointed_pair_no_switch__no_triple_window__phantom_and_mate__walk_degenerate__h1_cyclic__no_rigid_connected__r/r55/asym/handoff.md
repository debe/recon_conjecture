# Round 55 handoff, line `asym` (fields_menu §7.2: asymmetric graphs whose deletions are symmetric)

Status: **nothing checked, nothing submitted, no gate or desk command run.** Local compiler
artifacts, three script witnesses, and paper arguments marked as such. Target leaf:
`<R>__x__rest__r` (CutBlocker). `<R>` = this step directory.

## Verdict: **dead** (as proposed); one residual question, not new, **unclear**

The proposed first lemma ("port Schweitzer–Schweitzer to vertex-deletion-critical asymmetric
decorated graphs; the R1 profile is empty when T is small") fails the kill test in every G-only
form I could state:

1. **The method does not port.** Schweitzer–Schweitzer (arXiv:1605.01320, **full text read**)
   define *minimal asymmetric* hereditarily: no proper induced subgraph on ≥ 2 vertices is
   asymmetric. Their proof uses that at every step: primeness (an involution of `G[M]` for a
   homogeneous set `M` extends, §3), P5/co-P5/C5-freeness and `X_i`-freeness of the class 𝒞
   (Fact 6, Lemmas 9–11), and an involution of the 4-vertex-deleted graph in Lemma 8. R1's profile
   constrains only one-vertex deletions; none of these steps survives.
2. **One-level criticality is not a finite phenomenon** (witness W2, script): `B = Cay(ℤ₂⁵, S) − 0`
   with an explicit `S`, 31 vertices, `Aut(B) = 1`, and every `B − a` has the translation `t_a`.
   The family exists for all k with a GRR of ℤ₂ᵏ (existence for k ≥ 5: Imrich, UNVERIFIED citation;
   k = 5 is the script). For 3-uniform hypergraphs even the hereditary statement fails (Jiang–Nešetřil,
   arXiv:2105.10031, search summary only, UNVERIFIED).
3. **The profile itself is non-empty under H1** (witness W1, script). `G = X1 × K₂`, the
   bipartite double cover of the S–S graph `X1` (triangle abc, path b–d–e, pendant c–f), n = 12,
   τ = sheet swap: real H1 holds (rank 6 = number of orbits), `M_τ = X1` is cyclic, the decorated
   quotient is rigid, and **at every orbit** the deletion `G − P_i` has a τ-commuting automorphism
   that is not orbitwise, including a fixed-point-free involution `≠ τ`. So the hypothesis CO of
   the checked `found_pair_deletion_descent` (a) fails at all six orbits, and with it (b). For
   `Q = {ab}`: not a cut, `T = {a, b, c}` (one cycle, the "small T" of the brief). W1 is not a
   hypomorphic pair (aligned cards differ at 12 of 12 vertices; `G^Q = 2·X1`).
   General form (paper): for any graph `X`, every automorphism of `X − v` preserves the all-negative
   signature exactly, so `X × K₂` has branch (α) at every `v` whose deletion has an involution. What
   excludes non-cut twists there is walk data (PM⁺: no Q-odd closed walk can cancel), not asymmetry.

Consequence: **no G-only lemma of the form "H1 ⟹ some orbit off T has a usable (CO / rigid)
deletion" is true**; a positive answer to the literal lemma would not empty R1's profile anyway
(next section). The line as written must not be re-proposed.

## Kill test (a): what an aligned card isomorphism forces on the quotient, exactly

- Pair orbits: the checked `found_pair_deletion_descent` (a) gives a τ-equivariant isomorphism
  `K − P_i → G − P_i` (it covers the twist-carrying `ρ̄_i ∈ Aut(D̄ − i)`) **only under CO at i**
  (every τ-equivariant automorphism of `G − P_i` is orbitwise). Compiled wrapper: `beta_of_co`.
  Tiers, compiled: `RigidAt i → COAt i` (`co_of_rigid`), `COAt i → BetaAt i` for an aligned twist.
- Fixed vertices: the checked `__q` class is the rigid tier (`QR`); a twist-carrying map needs odd
  order of `τ′τ` or NI (notebook C1.7, C1.14; paper, not compiled here).
- So R1's profile is a **disjunction** at each `v ∉ T`: (α) CO fails at `v` (a signed symmetry of the
  deletion; nothing about Q follows), or (β) a twist-carrying `ρ̄_v ≠ id`. "ρ̄_v carries the twist at
  every v ∉ T" is not derivable from aligned cards; W1 is all-(α).

## Kill test (b): the calibration profiles

- i4 #13 (marker necklace) and t5 §2.6 (`Y_m + i`) fit the profile **at one vertex class only**
  (markers `f_v`; the apex `i`). i4 #13 has a symmetric quotient (rotation), t5 §2.6 fails the
  profile at pendant vertices. Neither is a G-only instance of the full profile, so neither
  falsifies the lemma by itself. W1 and W2 do:

| | Aut(D̄) = 1 | H1 | M cyclic | off-T deletions | T |
|---|---|---|---|---|---|
| W1 `X1 × K₂`, n = 12 | yes | **yes** | yes | all (α) | one triangle |
| W2 `Cay(ℤ₂⁵,S) − 0` cover, n = 62 | yes | **no** | yes | 16 (β), 15 (α) | ∅ |

- W2 detail: σ = "s₀-edges inside a hyperplane W are negative", Q = all s₀-edges; `t_a` carries the
  twist exactly for `a ∉ W`. All-(β) is impossible for any regular abelian mechanism (the carried
  twist is a character of the group). **Lemma Z (paper):** no translation-invariant decoration of
  `ℤ₂ᵏ − 0` (k ≥ 3, block types 0/m/2) satisfies H1: the walk-and-degree span has dimension
  ≤ d′ + 1, d′ = number of distinct hyperplane sums of the weight function, and d′ ≤ 2ᵏ − 3 because
  the extreme sums exclude each other on intersecting hyperplanes. So H1 (walk rigidity, a spectral
  condition), not asymmetry, is what removes W2; S–S-type structure theory does not see it.

## Kill test (c): tournaments, hypergraphs, sanity profile

- A G-only asymmetry lemma uses no deck input, so the filter cannot rescue it; W1/W2 are graphs.
- Part B below needs the common involution τ and quotient rigidity from H1
  (`found_orbit_deletion_separation`). Tournaments have no involutive automorphism (t5 §5.1), so
  nothing transfers; the deck enters only through `beta_of_co` (fixed-point Kelly parity).
- Round-54 necklace (random decoration, not hypomorphic): its middle orbits have rigid deletions,
  so `beta_of_co` plus descent (b) would force `Q` off a middle orbit to be a cut, which is false
  there; the pair is correctly excluded. No derived statement holds for it.

## Compiled (`lean/Recon/Scratch/<R>/r55_asym.lean`, 403 lines, exit 0, no `sorry`)

Command: `cd lean && borg schedule run --label r55 -- lake env lean Recon/Scratch/<R>/r55_asym.lean`
(output and sha256 in `compile.log`; copy `r55_asym.lean.txt`). Imports beyond Mathlib: checked
`L_found_pair_deletion_descent`, `L_found_orbit_deletion_separation`. Namespace
`Recon.Scratch.R55Asym`. Axioms of all eight theorems: `propext, Classical.choice, Quot.sound`.
Not gate-shaped (docstrings, `#print`, `def`/`abbrev`).

- Part A (profile tiers): `RigidAt`, `COAt`, `BetaAt` (abbrevs); `co_of_rigid`, `beta_of_co`.
- Part B (first gluing step, notebook C1.10 (b), full proofs):
  - `quot_rigid`: under real H1 every size- and block-preserving permutation of the orbit set is
    the identity.
  - `glue_two`: two block-preserving permutations of the quotient deletions at `i ≠ j` that fix
    each other's orbit and agree elsewhere are the identity.
  - `orbitwise_of_two_beta`, `star_cut_of_two_beta`: two equivariant deletion maps `e_i`, `e_j`
    with that agreement are orbitwise, so `Q` is a cut off `i`.
  - `restrictIso`, `DoubleCO`, `agree_of_doubleCO`, **`cuts_of_two_co`**: for an aligned twist,
    `COAt i`, `COAt j` and `DoubleCO i j` (every τ-equivariant isomorphism
    `G − P_i − P_j′ → G − P_j − P_i′` is orbitwise; G-only) give cuts off `i` and off `j`. This is the
    conclusion of the checked descent (b) at two orbits **without unsigned rigidity**. It uses card
    maps as maps (the test map is `e_j ∘ e_i⁻¹`).
- Part C (candidate Props, **statements only**): `ProfileEmptyCandidate` (the killed lemma;
  contradicted by W1 at script level, not in Lean), `BetaGlueResidual` (below).

`cuts_of_two_co` is a side lemma of the RigidHub kind: a class "signed TwoRigid" would follow by
re-running the round-48 gluing with these cuts. **Not recommended**: same pattern as rounds 48–52,
unknown intersection with the leaf, and it says nothing where CO fails.

## The residual, and why it is not a reduction

```lean
def BetaGlueResidual : Prop :=   -- compiled as a def; truth unknown
  ∀ n G K [DecidableRel G.Adj] t, Involutive t → (t automorphism of G and of K) → (real H1) →
    ∀ Q, symmetric → Q ⊆ matching → Tw Q → (∀ v, Nonempty (card G v ≃g card K v)) →
    (∀ i : O t, i.val.card = 2 → COAt t G i) → ∃ S, Q is the global cut of S
```

This is R1's open problem 1 (glue the `ρ̄_v`) in the checked vocabulary: CutBlocker restricted to
graphs whose every pair-orbit deletion is signed-asymmetric. It is a special case of the leaf, not a
reduction; W1 shows the complementary case (CO fails everywhere) is non-empty at the G-only level,
and that is where the core sits. §7.2 supplies no tool for either half.

## Side observation (script, design search; no claim beyond the cases run)

R5's kill test, run as a design search on CFI-necklace cores (`design_necklace.py`, log beside it):
for ℓ = 3 gadgets with 0–3 fixed vertices and ℓ = 4 with none, **no** decoration (inner edges,
complete blocks, fixed-vertex attachments) gives every middle orbit a non-trivial deletion symmetry
without forcing a global symmetry of the decorated quotient; the search dies after at most five
middle orbits. On these cores asymmetry therefore leaves at least one middle orbit with a rigid
deletion, where the checked descent (b) applies. Script check on the round-53 witness (seed 0,
n = 21): all nine pair-orbit deletions of its decorated quotient are rigid. This is the opposite behaviour to W1: the necklace core has
`Aut(M − x) = Aut(M)_x`, while `X1 − v` gains symmetries that `X1` lacks. No general statement was
found; the all-ℓ version would be a structural lemma about necklace cores only.

## Files

- `r55_asym.lean.txt`, `compile.log`
- `witness_w1.py`, `witness_w1.log` (W1); `witness_w2.py`, `witness_w2.log` (W2)
- `design_necklace.py`, `design_necklace.log` (side observation)

## Sources

- Schweitzer, Schweitzer, *Minimal asymmetric graphs*, arXiv:1605.01320v1 [full text read].
- Jiang, Nešetřil, *Minimal asymmetric hypergraphs*, arXiv:2105.10031 [search summary, UNVERIFIED].
- Imrich on GRRs of elementary abelian 2-groups: UNVERIFIED (not opened); only the k = 5 instance
  of W2 is script-checked.
- In repo: triage §3 R1/R5, `deep/quotient_descent/notebook.md` C1.4–C1.14, t5 §2.6, i4 #13,
  `r41/handoff.md`, `notes/rounds/48.md`, `53.md`, `54.md`.
