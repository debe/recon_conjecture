# r62 SEP handoff: the separation half of `Stage1Cut`

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = one explicit graph, exact
arithmetic. "Sketch" = paper argument. No gate, desk write, git or borg message. `<R>` = this step
id; the leaf is `<R>__x__rest__r__r__r__r` (D line). 2026-12-26.

## Verdict

1. **Lift expansion: compiles**, in bijective form. `rh_diff`: the difference
   `rh F ρ (TW G τ Q) x − rh F ρ G x` is the number of homomorphisms into the twist whose orbit image
   is `Q`-unbalanced minus the number of such homomorphisms into `G`. The balanced ones are matched
   by local switching (`twEquiv`). G-only, no H1.
2. **Separation lemma: dead in the requested form, with witnesses (script).**
   - The converse compiles (`rh_tie_of_even`, `odd_walk_of_sep`): a pattern on `k` vertices sees `Q`
     only if MG has a `Q`-odd closed walk of length ≤ `k`. So `c ≥ 1`.
   - No positivity replaces Roberson's. At the leading size ℓ (= odd girth of `Q`) the difference is
     a signed count of the `Q`-odd ℓ-cycles sorted by chord type (section 4, sketch; script-checked on
     W7 and W8), and it cancels on **W8** (n = 21, diameter 2 and co-diameter 2, H1, regime): no
     pattern on ≤ 4 = ℓ vertices separates, the first separation is at 5 vertices.
   - **W9** (n = 332, H1, regime, `k₀ = 8`, diameter 11): a non-cut `Q` of odd girth 4 for which
     EVERY rooted pattern on ≤ 8 vertices ties at every vertex. So `SepLemma c C` fails there whenever
     `4c + C ≤ 8`, and **the hypothesis of `Stage1Cut` and of `Stage1CutSharp` holds on W9 while the
     conclusion fails** (script only; no negation is compiled or checked). W9 is outside the leaf
     (diameter clause fails, and it is in the WF class).
3. **`odd_girth_of_pm` compiles only as a conditional** on the Prop `SepLemma c C`, whose hypothesis
   the witnesses contradict for small `(c, C)`. What the leaf retains unconditionally is
   `unbalanced_tie_of_pm` (compiles): for every pattern in the stage-1 range the unbalanced
   homomorphisms into `G^Q` and into `G` are equinumerous at every vertex. "All `Q`-odd cycles are
   long" is NOT retained by any compiled route, and nothing compiled consumes it:
   `no_bad_of_gen_tie_len` and `len_tie_iff_no_bad` produce or characterise that statement, and
   `pin_ceiling` bounds their range; none takes it as an input.

**Exact blocker.** `Recon.Scratch.R62SEP.Stage1CutDiam` (typed, a Prop, truth unknown): the stage-1
ties plus the metric clause of the D line force a cut. Its consumer compiles
(`regime_diam_reconstructible_of_stage1CutDiam`). Without the metric clause the statement is false at
script level (W9).

## 1. Files, commands

| What | Path |
|---|---|
| Lean (r61 file verbatim, namespace `R62SEP`, additions after `ROUND 62 ADDITIONS`, line 2360) | `lean/Recon/Scratch/<R>/r62_sep.lean`, archive `r62_sep.lean.txt` here |
| compiler output, sha256 | `compile.log` |
| W8 construction and levels | `build_w8.py`, `build_w8.log` (seed 1, f = 5, vX = 0, vY = 1), `sep_levels.py`, `sep_levels_w8.log` |
| W7 levels (cross-check with round 61) | `sep_levels_w7.log` |
| leading-term formula check | `level_formula.py`, `level_formula_w7.log`, `level_formula_w8.log` |
| W9 construction and full check | `w9_far.py` (seed 1, m = 300, KMAX = 8; 50 s), `w9_far.log`; self-test of its comparison on W8: `w9_selftest_w8.log` |
| shared encodings (copy of round 61) | `pmlib.py` |

`cd lean && borg schedule run --label r62sep -- lake env lean Recon/Scratch/<R>/r62_sep.lean`
(10 s, exit 0). Imports: `Mathlib`, checked `L_kelly_hom_count`, checked `L_<R>__x__rest__r__walk_diag`
(which brings `L_found_matching_twist_normal_form`).

## 2. Compiled statements (namespace `Recon.Scratch.R62SEP`; proofs, not probes)

Notation: `hτ : ∀ x, τ (τ x) = x`, `haut : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y`,
`hQM : (Q : Set (Sym2 (Fin n))) ⊆ (MG G τ).edgeSet`, `q := fun a b => if s(a, b) ∈ Q then (-1 : ℤ) else 1`.

- `tw_adj_in`: `s(min x (τ x), min y (τ y)) ∈ Q → ((TW G τ Q).Adj x y ↔ G.Adj x (τ y))`;
  `tw_adj_out`: outside `Q` the twist is `G`. (The 2-lift view: the twist changes the voltage on `Q`.)
- `sw τ T x := if min x (τ x) ∈ T then τ x else x`; `adj_sw`: if on the orbit pair of `x, y` the set
  `Q` agrees with the coboundary of `T`, then `(TW G τ Q).Adj x y ↔ G.Adj (sw τ T x) (sw τ T y)`.
  Fixed points and the inside of a pair are handled (`hom_block`, `mat_block`).
- `Val G τ Q T U`: `Q` agrees with the coboundary of `T` on the representatives in `U`;
  `Loc G τ Q U := ∃ T, Val G τ Q T U`; `orbs τ f`: representatives of the orbits met by `f`.
- `twEquiv … F ρ x : {φ : F →g TW G τ Q // φ ρ = x ∧ Loc G τ Q (orbs τ (fun u => φ u))} ≃
  {φ : F →g G // φ ρ = x ∧ Loc G τ Q (orbs τ (fun u => φ u))}`.
- **`rh_diff`** `(G τ hτ haut Q hQM) {k} (F : SimpleGraph (Fin k)) (ρ) (x) :
  rh F ρ (TW G τ Q) x - rh F ρ G x =
  (Nat.card {φ : F →g TW G τ Q // φ ρ = x ∧ ¬ Loc G τ Q (orbs τ (fun u => φ u))} : ℤ) -
  (Nat.card {φ : F →g G // φ ρ = x ∧ ¬ Loc G τ Q (orbs τ (fun u => φ u))} : ℤ)`.
- `loc_of_even`: if every closed walk of MG of length ≤ `k` has `dp q p = 1`, then `Loc G τ Q U` for
  every `U` with `U.card ≤ k` (uses the checked `labels_of_no_bad`, `nodup_of_min`, `toWalk`).
- **`rh_tie_of_even`** `(G τ hτ haut Q hQM) (k)
  (hev : ∀ a (p : (MG G τ).Walk a a), p.length ≤ k → dp q p = 1) {k'} (hk : k' ≤ k)
  (F : SimpleGraph (Fin k')) (ρ) (x) : rh F ρ (TW G τ Q) x = rh F ρ G x`.
  This extends `len_tie_of_no_bad` from coloured closed walks to all patterns.
- **`odd_walk_of_sep`**: `rh F ρ (TW G τ Q) x ≠ rh F ρ G x` for `F` on `k` vertices gives a closed
  walk `p` of MG with `p.length ≤ k ∧ dp q p = -1`.
- `short_odd_of_stage1Cut (h : Stage1Cut)`: under H1, for EVERY `(r, D)` in the regime a non-cut `Q`
  has an odd closed walk with `p.length + r ≤ n ∧ p.length + D ≤ n`. (`Stage1Cut` quantifies over all
  Krylov bounds, so this is a strong G-only demand.)
- `Stage1CutSharp` (Prop; ties assumed for all Krylov and degree bounds, regime non-empty),
  `stage1CutSharp_of_stage1Cut`, `regime_reconstructible_of_stage1CutSharp`.
- `Stage1CutDiam` (Prop; `Stage1CutSharp` plus `G.Connected`, `Gᶜ.Connected`,
  `∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2`), `stage1CutDiam_of_sharp`,
  **`regime_diam_reconstructible_of_stage1CutDiam`**.
- `SepLemma (c C : ℕ)` (Prop): under H1, `dp q p = -1` for a closed walk `p` of MG gives
  `k ≤ c * p.length + C`, `F : SimpleGraph (Fin k)`, `ρ`, `x` with
  `rh F ρ (TW G τ Q) x ≠ rh F ρ G x`.
- **`odd_girth_of_pm`** `(c C) (hsep : SepLemma c C) (hn) (G τ h1 Q hQM hcards) (r D hK hD) (a)
  (p : (MG G τ).Walk a a) (hodd : dp q p = -1) : n < c * p.length + C + max r D`.
- **`unbalanced_tie_of_pm`**: under H1 and card alignment of `TW G τ Q`, for `k + r ≤ n`,
  `k + D ≤ n`: `Nat.card {φ : F →g TW G τ Q // φ ρ = x ∧ ¬ Loc …} = Nat.card {φ : F →g G // φ ρ = x ∧ ¬ Loc …}`.

## 3. Witnesses (script; all three share the signed K₄,₄ of the 4 × 4 Hadamard matrix on 8 pairs)

The five non-cut classes with the full diagonal tie are the other normalised Hadamard matrices, i.e.
row permutations of the signature (sketch). So `G^Q` is `G` with the decoration of the pairs
permuted, and a pattern separates iff it sees the decoration relative to a `Q`-odd 4-cycle.

| | W7 (round 61) | W8 | W9 |
|---|---|---|---|
| n, p, fixed | 20, 8, 4 | 21, 8, 5 | 332, 8, 316 |
| graph6 | r61 handoff | `T????AiTTJjUe^XnQvzR}K{~??u^wPw?K?NK` | second line of `w9_far.log` |
| H1 (Lean form, rank = orbits) | yes | yes (exact nullspace, dim 8) | yes (rank mod 2⁶¹−1 = 324 = orbits) |
| D, least r, regime, k₀ | 2, 12, 19 ≤ 20, 8 | 2, 13, 20 ≤ 21, 8 | 2, 324, 331 ≤ 332, 8 |
| diam G, diam Gᶜ | 2, 2 | 2, 2 | **11**, 2 (D-line clause fails) |
| MG | K₄,₄, cyclic | K₄,₄, cyclic | K₄,₄, cyclic |
| decoration | random blocks | uniform blocks (X empty, Y complete); 5 fixed vertices | all blocks empty; gadget of pair `a` = a fixed vertex joined to a subdivided edge of a random cubic graph, the 8 edges far apart |
| WD | fails (5 tied non-cut classes) | fails (same 5) | fails (tested class tied) |
| WF hypothesis for the tied `Q` | fails (16 of 20 cards) | fails (16 of 21) | fails (16 of 332) |
| odd girth ℓ of the tied `Q` | 4 | 4 | 4 |
| first separating pattern size | **4** (rooted K₄), all 5 classes | **5**, all 5 classes; none on ≤ 4 | **none on ≤ 8 = k₀** (one class tested) |

- W8 and W9 fail the WF hypothesis, so, like W7, they are in the checked WF class and not in the
  leaf. Other leaf clauses were not checked.
- Method. `sep_levels.py`: exact multisets of rooted induced subgraphs on `k` vertices at every
  vertex (canonical forms), over the unbalanced subsets, and over all subsets for `k ≤ 4` as a
  re-check of `twEquiv`. `w9_far.py`: exact multisets of rooted CONNECTED induced subgraphs on ≤ 8
  vertices at all 324 orbit representatives, 2 507 679 subgraphs of `G`; this independent enumeration
  reproduces the W8 result (`w9_selftest_w8.log`: differences at roots 0, 6, 8, 14, least size 5),
  and its subset count on W8 (43 796 for sizes ≤ 5) equals a brute-force count with networkx.
  Equality of these multisets for all sizes ≤ `k` at every vertex gives equality of `rh F ρ · x` for
  all patterns on ≤ `k` vertices (connected `F`: sum over the image; disconnected `F`: the count
  factors into a rooted count and global counts of smaller connected patterns). This reduction is a
  paper argument.
- W9 against the Lean Props. `Regime 332 G 324 2` holds. `KrylovBound G r'` forces `r' ≥ 324`, so
  the tie hypothesis of `Stage1CutSharp` only concerns `k ≤ 8`, where it holds. `Q` is not a cut.
  With `(r, D) = (324, 2)` the hypothesis of `Stage1Cut` holds too.

## 4. Sketches (NOT compiled)

- **Leading term.** Let ℓ be the odd girth of `Q`. An unbalanced homomorphism from a pattern on ℓ
  vertices is a bijection onto a section of a `Q`-odd ℓ-cycle `Z` of MG, which is chordless in MG. For
  a rooted pattern `(J, ρ)` on ℓ vertices and `x` in the pair with representative `a`:
  `rh J ρ G x − rh J ρ G^Q x = Σ_Z σ(Z) · #{β : V(J) → V(Z) bijective, β ρ = a, β(E(J)) ⊇ E(Z),
  every other edge of J goes to a complete block}`, the sum over the `Q`-odd ℓ-cycles through `a`,
  `σ(Z)` the product of the signs `B_ab`. Reason: a bijection that misses a cycle edge has
  `2^(ℓ−|R|−1)` lifts whatever the sign; one that needs all cycle edges has one lift iff the cycle is
  balanced in the target. So patterns on ≤ ℓ vertices tie at `x` iff for every chord type the signed
  count of `Q`-odd ℓ-cycles through `a` vanishes. Plain cycles give the WD tie; W7 has a non-zero
  count for the type "both chords complete" (`level_formula_w7.log`), W8 has one type per side and
  count 0 (`level_formula_w8.log`).
- **Why W9 ties.** A connected set on ≤ 8 vertices that covers a `Q`-odd 4-cycle has ≤ 4 further
  vertices, so it stays within depth 4 of the pairs, where the eight gadgets are disjoint isomorphic
  trees. `G^Q` restricted to that region is isomorphic to `G` restricted to it by a map permuting the
  pairs, and the automorphisms of the Hadamard lift bring every vertex back to itself. Deeper gadgets
  give the same for any fixed `(c, C)`: `SepLemma c C` should fail for all `c, C` (untested beyond
  `4c + C ≤ 8`).
- **Range.** `KrylovBound G (n − p)` should hold (walk vectors are τ-invariant), so `k₀ ≥ p`: the
  stage-1 range always covers one vertex per pair. On W7, W8, W9 `k₀ = p = 8`.
- **Diameter 2 (untested).** Adding three vertices `c_i` joined to `V ∖ P_i` for a τ-invariant
  partition `P₁, P₂, P₃` in which every vertex has a neighbour outside its class gives diameter 2 and
  co-diameter 2. Rooted counts then reduce to coloured counts in W9, which should still tie if the
  classes are constant on gadget depth. Obstacle: this makes `D = 3`, and the sharp dimension bound
  `n ≤ p + r + D − 2` (round-60 review, sketch) then empties the regime for `p = 8`; a base with
  `p ≥ 10` pairs and deeper gadgets (`k₀ = 10`) is needed. Not built.

## 5. Next obligation

Decide `Stage1CutDiam`. Two concrete routes:
- against: a W9-type graph with the three cone vertices on a signed base with `p ≥ 10` pairs
  (script: H1, regime, diameter 2 and co-diameter 2, ties up to `k₀` via the coloured-count
  reduction); if it exists, stage-1 transport cannot close the D line by a G-only separation
  statement, and the missing lemma must use the card data (the WF hypothesis fails on W7, W8, W9);
- for: a proof that diameter 2 and co-diameter 2 put a separating pattern inside the range `k₀ ≥ p`.
  The only compiled tool is `rh_diff`; the leading-term formula (section 4) is the first uncompiled
  step, and W8 shows it is not enough alone.

Do not build on `Stage1Cut` or `Stage1CutSharp`: W9 contradicts both.
