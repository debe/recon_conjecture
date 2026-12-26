# r61 pm_leaf handoff: value of the pairing method on the open H1-cyclic leaf

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = one explicit graph, exact
arithmetic. "Sketch" = paper argument. No gate, desk write, git or borg message. `<R>` = this
step id; the leaf is `<R>__x__rest__r__r__r__r` (D line). 2026-12-26.

## Verdict

- **(A) fails as a closing step.** No `leaf ∧ regime → False` (or `→ reconstructible`) is
  available, for three separate reasons.
  1. *Logic.* The pairing-method ties are consequences of card alignment of an actual hypomorph,
     not of the hypotheses of WD/WF (diagonal tie, fractional card tie). So `regime → WD` or
     `regime → WF` cannot come out of the method; the only shape is
     `regime ∧ (stage-1 conclusions for G^Q) → Q cut`, a new G-only statement.
  2. *Pinned route (compiles).* `pin_ceiling`: under integral H1 the stage-1 range for pinned
     generator words of length `L` built from path and star letters, `(L + 1) * max r D + 1 ≤ n`,
     forces `L ≤ 2` (on W7 the range is empty: `2 * 12 + 1 > 20`). The consumer
     `no_bad_of_gen_tie_len` therefore gets at most triangles of the matching graph, for all n.
     This replaces the "sketch arithmetic" of the round-60 handoff. Stage 2 (not compiled) would
     give cycles of length `≤ (n − 1)/s'`. Either way the output is "Q even on short cycles", and
     closing needs a non-numerical G-only condition on the cycle space of MG: another side class.
  3. *Closed-walk ties (script, W7 below).* In the regime, every closed-walk-shaped transported
     tie holds for a non-cut Q: the plain diagonal tie (all lengths), every degree-indicator word
     (the whole range of `deg_ind_tie`, and beyond), every walk-vector word inside the stage-1
     range. So `deg_ind_tie` / `deg_inner_instance_ind` / `cut_of_gen_tie` do not force a cut, WD
     or WF in the regime.
- **What (A) reduces to (compiles as a conditional):** `Stage1Cut → ClassReconstructible
  (fun n G => ∃ τ r D, H1 G τ ∧ Regime n G r D)` (`regime_reconstructible_of_stage1Cut`).
  `Stage1Cut` is a Prop, NOT a theorem, truth unknown: the complete conclusion of `pm_stage1`
  (all rooted patterns on `k` vertices, `k + r ≤ n`, `k + D ≤ n`) forces a cut. W7 does not
  refute it: its five tied twists are separated by rooted `K₄` (4-cliques through a vertex), a
  pattern inside the stage-1 range. No consumer for non-closed-walk patterns exists.
- **(B) not started** (it was conditional on (A)). The numerical remainder is stated:
  `NoRegime n G` (def). Compiled numerics of the regime: `h1_dim_bound`, `regime_facts`.
- **(C) done:** W7, n = 20, section 3.

## 1. Files, commands

| What | Path |
|---|---|
| Lean (round-60 file verbatim + round-61 part after the marker `ROUND 61 ADDITIONS`) | `lean/Recon/Scratch/<R>/r61_pm_leaf.lean`, archive `r61_pm_leaf.lean.txt` here |
| compiler output, sha256 | `compile.log` |
| witness W7 | `witness_w7.py`, `witness_w7.log` (85 s); construction `build_witness.py` (seed 1, f = 4) |
| W2, W6 against the regime | `known_profiles.py`, `.log` |
| s' of W7 | `sprime_w7.py`, `.log` |
| shared encodings | `pmlib.py` (literal Lean encodings of rep, MG, TW, B, H1 rank form, Krylov bound) |

`cd lean && borg schedule run --label r61 -- lake env lean Recon/Scratch/<R>/r61_pm_leaf.lean`
(8 s, exit 0). Imports: `Mathlib`, checked `L_kelly_hom_count`, checked `L_<R>__x__rest__r__walk_diag`.

## 2. Compiled statements (namespace `Recon.Scratch.R61`, proofs, not probes)

`p` below is `(Finset.univ.filter fun x : Fin n => x < τ x).card`; `hD` is
`(Finset.univ.image fun x : Fin n => (((G.neighborSet x).ncard : ℕ) : ℤ)).card ≤ D`.

- `two_reps_le (τ) (hτ : ∀ x, τ (τ x) = x) : 2 * p ≤ n`.
- **`h1_dim_bound`** `(G τ) (h1 : H1 G τ) (r D) (hK : KrylovBound G r) (hD) : n ≤ p + r + D`.
  Proof: otherwise the integer matrix with rows `wv G j` (`j < r`), the degree-class indicators and
  the coordinate functionals of the representatives is wide, so it has a nonzero integer kernel
  vector (`Int.Matrix.exists_ne_zero_int_vec_norm_le`, used only for existence); H1 makes it
  τ-antisymmetric, and it vanishes on representatives, hence it is zero.
  (Sketch, not compiled: the sharp form is `n ≤ p + r + D − 2`, round-60 review.)
- `h1_n_le : n ≤ 2 * (r + D)`.
- **`pin_ceiling`** `… (L : ℕ) (h : (L + 1) * max r D + 1 ≤ n) : L ≤ 2`.
- **`regime_facts`** `… (hreg : 1 + 3 * D + r ≤ n) : 2 * D + 1 ≤ p ∧ D + 1 ≤ r ∧ 4 * D + 2 ≤ n`.
- `colw`, `cw_expand` (a coloured product is the colour-weighted sum over sequences),
  `len_tie_of_no_bad`, **`len_tie_iff_no_bad`** `(c q) (hq : ∀ a b, q a b = 1 ∨ q a b = -1) (L) :
  (∀ xs, xs.length = L → ∀ i, cw (of (q * c)) xs i i = cw (of c) xs i i) ↔ ¬ Bad q c (L + 1)`.
  G-only. Any family of coloured signed ties of length `≤ L` is blind to a Q whose odd closed
  sequences are longer than `L + 1`.
- `Regime n G r D` (def: `KrylovBound G r ∧ hD ∧ 1 + 3 * D + r ≤ n`), `NoRegime n G` (def:
  `∀ r D, KrylovBound G r → hD → n ≤ 3 * D + r`), `Stage1Cut` (Prop, NOT a theorem),
  **`regime_reconstructible_of_stage1Cut`** (uses the compiled `pm_stage1` and the checked
  matching-twist normal form).

## 3. Witness W7 (script; every item is in `witness_w7.log`)

graph6 `S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C`, n = 20, 94 edges, τ = (0 1)(2 3)…(14 15), fixed
16..19. It keeps the signed matching structure of W2 (matrix B on the 8 representatives, MG =
K₄,₄) and re-chooses the homogeneous blocks and the fixed vertices.

- H1 against the Lean definition: τ involutive automorphism; exact nullspace of walk vectors
  (`k ≤ n + 1`) and degree-class indicators has dimension 8 and is τ-antisymmetric. |Aut| = 2, so
  τ is the only H1 involution.
- G and Gᶜ connected, diam G = diam Gᶜ = 2. MG is cyclic (`h1_cyclic` holds); dim W^⊥ = 8.
- Degrees {9, 10}: D = 2; least Krylov bound r = 12 = number of orbits; regime 1 + 3D + r = 19 ≤ 20.
  Range of `deg_ind_tie`: words of length ≤ 3. Stage-1 pattern range: ≤ 8 vertices.
- 5 of the 511 non-cut classes of E(MG) modulo cuts have the full diagonal tie: **WD fails**. Each
  has shortest Q-odd cycle 4 and a twist not isomorphic to G.
- For each of the 5: all degree-indicator words of length 1..6 tie index-wise (vertex form), 0 of
  127 walk-vector words inside the stage-1 range separate (beyond the range, among length-3 words
  with `j < 4`, four classes first separate at a pattern on 11 vertices and one class not at all),
  16 of 20 same-index cards are not fractionally isomorphic.
  **So W7 is in the checked WF class, not in the leaf.** Other leaf clauses were not checked.
- For each of the 5: the only connected rooted pattern on ≤ 4 vertices that separates is `K₄`.
- s' = 4 (`sprime_w7.log`), so the sketched stage 2 would pin 4-cycles on W7 (16 ≤ 19).

W2 (n = 19) and W6 (n = 30) are outside the regime (`known_profiles.log`); there the
degree-indicator words of length 3 do separate the tied twists, but outside `deg_ind_tie`'s range.

## 4. Sketches (NOT compiled)

- Under H1, `TW G τ Q ≅ G` iff Q is a cut (τ-orbits form an equitable partition of G and of
  the twist with the same quotient, so rooted tree counts agree index-wise; an isomorphism
  preserves them, H1 then makes it orbit-preserving, i.e. a switch). Hence a counterexample to
  `Stage1Cut` is a pair of NON-isomorphic graphs with equal rooted counts of all patterns on
  ≤ n − max(r, D) vertices at every vertex, and n − max(r, D) ≥ p, ≥ 3D + 1.
- Why `K₄` sees what closed walks miss: a chord of a cycle pattern carries the τ-symmetric part
  of A (complete/empty blocks), a pair weight; closed-walk words carry only vertex weights.
- Stage 2 in annihilator form (avoids ℚ-spans). `SpanBound G τ s`: a τ-invariant `g` orthogonal
  to `rh P σ G` for all patterns on ≤ s vertices is zero. Claim C(t): rooted counts with `t`
  further roots weighted by τ-invariant vectors agree when `k + (t + 1)(s − 1) ≤ n − 1`. Induction
  on `t`, base `kelly_hom_count`; the step needs the one-point-union bridge with weights.

## 5. Exact blocker, next obligation

Blocker: `Recon.Scratch.R61.Stage1Cut` (typed in the Lean file). Nothing known decides it: the
three profiles in D2 ∧ H1 ∧ ¬WD (W2, W6, W7) are all excluded by `K₄`-type patterns, and no
D2 ∧ H1 ∧ ¬WF graph is known.

Recommendation: do not build `pm_stage2` for the leaf. Its output is a short-cycle class of MG,
which is G-only and non-numerical; `pin_ceiling` and W7 show the closed-walk consumers cannot turn
the regime into a numerical remainder. The one statement that would is `Stage1Cut`; a first
smaller formal obligation toward it is the signed form of the rooted `K₄` tie (4-cliques through a
vertex of `G^Q` versus `G` as a sum over Q-odd 4-cycles of MG weighted by the diagonal blocks).
