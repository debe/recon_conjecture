# r62 CHEAP handoff: the pairing method at the cost of a tied spanning family

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = one explicit graph, exact
arithmetic. "Sketch" = paper argument. No gate, desk write, git or borg message. `<R>` = this
step id; the leaf is `<R>__x__rest__r__r__r__r` (D line). 2026-12-26.

## Verdicts

1. **Cheap spanning: compiles.** `wedge_rh` (one-point-union bridge: the rooted count of
   `F ∨_ρ P` is the pointwise product) and `pm_cheap`: under H1, for card-aligned `K`, every rooted
   pattern on `k` vertices with `k + s ≤ n` is tied, where `s` is the size bound of ANY family of
   rooted patterns that (a) spans the τ-invariant vectors and (b) is itself tied (`pm_cheap_core`).
   Exact side condition = (b). It is discharged twice:
   - `pm_cheap_stage1`: by stage 1, when `s + r ≤ n` and `s + D ≤ n`;
   - `pm_cheap_two`: by the rooted trees, when `s + t ≤ n` (`t` = tree-spanning cost).
   New fact behind the second: **rooted trees are tied for free, at every size** (`tree_tie`), so
   `pm_cheap_tree` (cost `s_T`, NO side condition) already contains `pm_stage1`
   (`treeSpan_of_h1 : TreeSpan G τ (max r D)`).
2. **`s'` is not bounded G-only by anything small.** Compiled: `s' ≤ s_T ≤ max(r, D)`
   (`spanBound_of_h1`). Sketch: `n − p ≤ N(s')`, `N(s)` = number of rooted connected graphs on
   ≤ s vertices (1, 2, 5, 16, 74), so `s' ≥ 5` as soon as there are 17 orbits. Script witness T8
   (n = 20, leaf metric clauses, H1, cyclic MG with a 4-cycle): `s' = 5 > (n − 1)/4`. T8 satisfies
   WD, so it is not in the leaf. The colour-refinement route gives no bound: rounds bound the DEPTH
   of the separating trees, the cost is their SIZE (products). Linear `s'` on a leaf-clause graph:
   undecided (section 4).
3. **Coverage: compiles as `cheap_no_bad`.** The cheap regime ties all rooted patterns on
   `≤ n − s'` vertices and excludes every `Q`-odd closed sequence of length `L + 1` when
   `(L + 1)·s' + 1 ≤ n` (by `len_tie_iff_no_bad` this is the signed tie for ALL colour words of
   length `L`). Its range contains the length-3 words when `4·s' + 1 ≤ n`. `NoRegime` is unrelated
   to that condition (H1 forces no lower bound on `s'` of the kind of `pin_ceiling`): W2, W6
   (NoRegime) and W7 are reached and ALL their known tied non-cut `Q` are excluded (script); T8
   (NoRegime) is not reached; C4 (NoRegime) is closed completely (`cheap_cut`).

## 1. Files, commands

| What | Path |
|---|---|
| Lean (r61 file verbatim + round-62 part after the marker `ROUND 62 ADDITIONS`, namespace `Recon.Scratch.R62C`) | `lean/Recon/Scratch/<R>/r62_cheap.lean`, archive `r62_cheap.lean.txt` here |
| compiler output, sha256 | `compile.log` |
| s', s_T, coverage of W2, W6, W7 | `cheap_lib.py`, `cheap_profiles.py`, `.log` |
| witness T8 (large s') | `witness_tf.py`, `.log`; construction `tf_search.py 20 8` (seed 38) |
| member C4 of `CheapClass` | `cheap_member.py`, `.log` |
| threshold mechanism, failed leaf-clause attempts | `threshold_growth.py`, `.log`; `lin_search.py`, `lin_search2.py`, `lin_try.py`, `lin_try.log` |

`cd lean && borg schedule run --label r62c -- lake env lean Recon/Scratch/<R>/r62_cheap.lean`
(12 s, exit 0). Imports: `Mathlib`, checked `L_kelly_hom_count`, checked
`L_<R>__x__rest__r__walk_diag` (as the r61 file). Whole proofs compile; the only statement-only
items are the defs marked "Prop, NOT a theorem".

## 2. Compiled statements (round-62 part)

`hcards` is `∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)`; `p` is
`(Finset.univ.filter fun x : Fin n => x < τ x).card`.

- `wedge F ρ P : SimpleGraph (Fin (j + k))` for `F` on `Fin k`, `P` on `Fin (j + 1)` (root of `P` =
  `Fin.last j`, glued to `ρ`); **`wedge_rh`** `rh (wedge F ρ P) (Fin.natAdd j ρ) X x = rh F ρ X x *
  rh P (Fin.last j) X x`; **`wedge_bridge`** `(Nat.card (wedge F ρ P →g X) : ℤ) = ∑ x, rh F ρ X x *
  rh P (Fin.last j) X x`. `rh_iso`, `rh_to_last` (any root can be moved to the last vertex).
- **`pm_cheap_core`** `(hn) G τ (h1 : H1 G τ) K hcards s (T : ∀ j, SimpleGraph (Fin (j+1)) → Prop)
  (hspan : ∀ g, (∀ x, g (τ x) = g x) → (∀ j P, j + 1 ≤ s → T j P → ∑ x, g x * rh P (Fin.last j) G x
  = 0) → ∀ x, g x = 0) (htied : ∀ j P, j + 1 ≤ s → T j P → ∀ x, rh P (Fin.last j) K x = rh P
  (Fin.last j) G x) F ρ (hk : k + s ≤ n) : ∀ x, rh F ρ K x = rh F ρ G x`.
- `SpanBound G τ s` (def): `∀ f : Fin n → ℤ, (∀ k (P : SimpleGraph (Fin k)) σ, k ≤ s → ∑ x, f x *
  rh P σ G x = 0) → ∀ x, f (τ x) = -f x` (shape of H1's third clause; least such `s` is `s'`).
- **`pm_cheap`** `… (hspan : SpanBound G τ s) (htied : ∀ k P σ, k ≤ s → ∀ x, rh P σ K x = rh P σ G
  x) F ρ (hk : k + s ≤ n) : ∀ x, rh F ρ K x = rh F ρ G x`; **`pm_cheap_stage1`** (`htied` from
  `pm_stage1`: `KrylovBound G r`, `#degrees ≤ D`, `s + r ≤ n`, `s + D ≤ n`).
- `PatL`, `pendL`, `wedgeL`, `TreeLvl`, `IsTree` (defs, no `inductive`); `pend_tie`;
  **`tree_tie`** `… : ∀ d p, TreeLvl d p → ∀ x, rh p.2 (Fin.last p.1) K x = rh p.2 (Fin.last p.1)
  G x`; `TreeSpan G τ t` (def, `SpanBound` with `IsTree` patterns); **`pm_cheap_tree`**
  `(htree : TreeSpan G τ t) F ρ (hk : k + t ≤ n)`; **`pm_cheap_two`** `(hspan : SpanBound G τ s)
  (htree : TreeSpan G τ t) (hst : s + t ≤ n) F ρ (hk : k + s ≤ n)`.
- `pathL`, `starL`, `pathL_rh` (= `wv X j`), `starL_rh` (= `wv X 1 ^ m`);
  **`treeSpan_of_h1`** `(h1) r D (hK : KrylovBound G r) (hD) : TreeSpan G τ (max r D)`;
  **`spanBound_of_h1`** `… : SpanBound G τ (max r D)`.
- `gluP`, `glu_sum`, `buildW`, `patword_size`, **`patword_count`** `rh (pattern of P :: Ps) X x0 =
  cw (X.adjMatrix ℤ) ((P :: Ps).map fun P z => rh P.2 (Fin.last P.1) X z) x0 x0` (cycle with the
  patterns glued at its inner vertices, `1 + ∑ (|P_i|)` vertices); `tie_extend_set`
  (`tie_extend_len` for any colour set with τ-antisymmetric annihilator);
  `signed_of_vertex_tw_inv` (copy of `signed_of_vertex_tw` for τ-invariant colours).
- **`cheap_no_bad`** `(hn) G τ h1 Q hQM (hcards for TW G τ Q) s₀ (hspan : SpanBound G τ s₀)
  (htie : ∀ k F ρ, k + s₀ ≤ n → ∀ x, rh F ρ (TW G τ Q) x = rh F ρ G x) L (hL : (L + 1) * s₀ + 1 ≤
  n) : ¬ Bad q c (L + 1)` (`q`, `c` literally as in `no_bad_of_gen_tie_len`).
- **`cheap_cut`** same hypotheses, `(hp : p * s₀ + 1 ≤ n) : ∃ S, Q = CUTS G τ S` (a shortest
  `Q`-odd closed sequence has no repeated vertex, checked `nodup_of_min`).
- `CheapClass` (def: `∃ τ s₀ t, H1 G τ ∧ SpanBound G τ s₀ ∧ TreeSpan G τ t ∧ s₀ + t ≤ n ∧ p * s₀ +
  1 ≤ n`), **`cheap_reconstructible : Recon.ClassReconstructible CheapClass`**.
- `CheapCutTarget` (Prop, NOT a theorem), **`cheap_reconstructible_of_target`** (section 5).

## 3. Scripts (explicit graphs; `SpanBound`/`TreeSpan` values are script facts, not compiled)

`s'`, `s_T` = exact ranks of rooted counts of connected patterns / rooted trees (atlas).

| graph | n | p | r, D | s' | s_T | k ≤ n−s' (stage 1: n−M) | closed sequences pinned up to | status |
|---|---|---|---|---|---|---|---|---|
| W2 | 19 | 8 | 11, 6 | 4 | 5 | 15 (8) | 4 | NoRegime; both listed tied non-cut Q have odd girth 4: excluded |
| W7 | 20 | 8 | 12, 2 | 4 | 6 | 16 (8) | 4 | Regime; all 5 tied non-cut classes have odd girth 4: excluded |
| W6 | 30 | 13 | 17, 9 | 5 | 5 | 25 (13) | 5 | NoRegime; the listed tied non-cut Q has odd girth 4: excluded |
| T8 | 20 | 8 | 12, 3 | 5 | 6 | 15 (8) | 3 | NoRegime; 4·s'+1 = 21 > 20; WD holds (0 of 63 classes tied) |
| C4 | 17 | 4 | 13, 7 | 4 | 5 | 13 (4) | 4 = p | NoRegime; in `CheapClass`; WD holds |

All five: diam G = diam Gᶜ = 2, H1 (T8, C4: exact nullspace form of the Lean definition; W2, W6,
W7: rank form of `pmlib`, as in r61), cyclic MG, and both side conditions (`s' + max(r,D) ≤ n`,
`s' + s_T ≤ n`). W2, W6, W7 are in the checked WF class (per the r61 handoff, not re-run here),
T8 and C4 in the checked WD class: **none is a leaf member**; no leaf member is known.
- T8 = graph6 `SKhWGOqKSHhEOq_pHQCJ?K?or?E@_W?Xw`, τ = (0 1)…(14 15), triangle-free, |Aut| = 2. A
  triangle-free graph has at most 9 nonzero rooted-count vectors on ≤ 4 vertices; T8 has 12 orbits.
- C4 = graph6 `PRhPW~BNu@xbBL?H}YPwwN~o`, τ = (0 1)…(6 7).

## 4. Sketches (NOT compiled) and negative attempts

- `SpanBound G τ s` ⟺ the rooted counts on ≤ s vertices span the τ-invariant vectors over ℚ (if
  `f ⊥ Sym`, pair `f` with `f + f∘τ`). `TreeSpan` likewise; every rooted tree is an `IsTree`
  pattern up to isomorphism.
- The side condition `s' + s_T ≤ n` cannot be dropped by this method: without tied small patterns
  the Gram matrices agree, which gives an orthogonal map between the two spans, not the identity.
- Threshold graphs `T_m` (i ~ j iff i + j > m): the span of rooted counts on ≤ s vertices has
  rank 1, 2, 5, 7, 9 for m = 16, 24, 32 (`threshold_growth.log`); rooted counts are piecewise
  polynomial of degree < s in the position, so `s'` is linear in `m`. `T_m` has a dominating
  vertex and an acyclic MG. Two-sided variants with doubled positions and matching blocks miss
  the metric clauses (`lin_search.py`, `lin_search2.py`: no hit); with two hub vertices they meet
  them (`lin_try.log`, n = 26) but have the generic ranks 1, 2, 5, 16, 22: the collapse did not
  survive. **Undecided** whether a leaf-clause graph has `s' ≥ c·n`.

## 5. Exact blocker, next obligation

After cheap transport a card-aligned non-cut twist `Q` of an H1 graph satisfies (a) the full
diagonal tie (checked `signed_tie`), (b) the tie of every rooted pattern on `≤ n − s'` vertices,
(c) no `Q`-odd closed sequence of nonzero weight of length `≤ (n − 1)/s'`. The leaf's remainder
on this line is: every `Q`-odd cycle of MG is longer than `(n − 1)/s'` (so `s' > (n − 1)/p`).

Blocker, typed in the Lean file: `Recon.Scratch.R62C.CheapCutTarget` (G-only: (a) ∧ (b) ∧ (c) ⟹
`Q` is a cut, for H1 graphs with `s₀ + t ≤ n`). `cheap_reconstructible_of_target` compiles:
`CheapCutTarget → ClassReconstructible (fun n G => ∃ τ s₀ t, H1 G τ ∧ SpanBound G τ s₀ ∧
TreeSpan G τ t ∧ s₀ + t ≤ n)`. Truth unknown; no known graph tests it (it needs a tied non-cut
`Q` whose odd cycles are all longer than `(n − 1)/s'`). It is `Stage1Cut` with the range
`n − s'` in place of `n − max(r, D)` and two more hypotheses, so the separation line (r62/sep) can
use (b) with the larger range directly.

Not proposed: `CheapClass` is a G-only side class and its only known member (C4) is in WD. A
consumer would be a graph in `CheapClass` (or with tied `Q` of odd girth `≤ (n − 1)/s'`) outside
WD ∪ WF; none is known.

Builder note: the round-62 part uses no `inductive`, `structure`, `instance` or `attribute`; a
gate file would need the helper lemmas inside its namespace and `PatL`/`Pat` as `abbrev`s (as here).
