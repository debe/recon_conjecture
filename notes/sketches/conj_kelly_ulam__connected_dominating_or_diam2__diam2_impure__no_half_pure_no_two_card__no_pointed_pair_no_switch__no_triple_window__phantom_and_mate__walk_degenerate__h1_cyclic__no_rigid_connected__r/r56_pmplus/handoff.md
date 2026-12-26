# r56_pmplus: Theorem PM+ and Theorem WD as a reduction of the `__x__rest__r` leaves

Status: **sketch-level Lean artifact. Compiles locally; nothing is checked, nothing submitted.**
No `gate.py`, no desk write, no git, no borg messaging was run. 2026-12-26.

Abbreviations: `<R>` = this directory's step id; `<E>` = the E-line twin
`conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__…__h1_cyclic__no_rgd_conn__r`.
Leaves: `<R>__x__rest__r` and `<E>__x__rest__r` (both `frozen` in the working-tree step records).
Paper source: `notes/sketches/conj_kelly_ulam__…__walk_degenerate/t2.md` §5.1–5.5.

## Files

| File | What |
|---|---|
| `lean/Recon/Scratch/<R>/r56_pmplus.lean` (= `r56_pmplus.lean.txt`, 1066 lines) | development file, namespace `Recon.Scratch.R56` |
| `lean/Recon/Scratch/<R>/r56_pmplus_gate_test_{A,B}_{D,E}.lean` | gate-shaped L candidate + MOCK child statement def |
| `L_candidate_{A,B}_{D,E}.lean.txt` | gate-shaped L-files (option A = PM+ sharp, B = WD; D/E = leaf line) |
| `R_candidate_{A,B}_{D,E}.lean.txt`, `reduction_draft_{A,B}_{D,E}.json.txt` | R-file and bundle drafts, NOT submitted |
| `child_pm_plus.statement.txt`, `child_pm_plus_paper.statement.txt`, `child_walk_diag.statement.txt` | exact child Prop texts |
| `body.lean.txt`, `gen.py.txt` | single source of the namespace body and the generator (reads trusted files read-only) |
| `compile.log` | commands, outputs, sha256 |

Compile: `cd lean && borg schedule run --label r56 -- lake env lean Recon/Scratch/<R>/r56_pmplus.lean`
→ exit 0, 0 errors, 0 warnings, no `sorry`; 21 `#print axioms` lines, all
`[propext, Classical.choice, Quot.sound]`. The four gate-test files: exit 0, 0 errors (2 naming-linter
warnings each on `__` names). Imports: Mathlib, `S_/L_found_matching_twist_normal_form` (checked),
`L_…diam2…__walk_degree_corank_one` (checked), the two leaf statement modules.

## The side-class Props (G-only: no deck, no second graph)

Common prefix `H1 G τ` (verbatim the leaf's integral H1): `τ` involutive automorphism, and every integer
`f` orthogonal to all walk vectors and all degree-class indicators satisfies `f (τ x) = -f x`.
Matching graph `M = SimpleGraph.fromRel (fun i j => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))`.
Sign of a walk of `M` = product over darts `d` of `if G.Adj d.fst d.snd then (1:ℤ) else -1`.

1. **Paper form `PMplusCond`** (the English of t2 §5: no vertex on two cycles of equal length and
   different sign; cycles are `IsCycle` closed walks based at the vertex):
   `∀ (i) (p q : M.Walk i i), p.IsCycle → q.IsCycle → p.length = q.length → sign p = sign q`.
2. **Sharp form `PMpureCond`** (weaker hypothesis, larger family, same argument):
   `∀ (i) (p : M.Walk i i), p.IsCycle → ∃ v ∈ p.support, ∀ (a b : M.Walk v v), a.IsCycle → b.IsCycle →
    a.length = p.length → b.length = p.length → sign a = sign b`.
   `pure_of_pmplus : PMplusCond G τ → PMpureCond G τ` compiles. `pmplus_of_acyclic`: acyclic `M` is
   inside (the already checked forest case).
3. **Walk-diagonal form `WDCond`** (largest; the exact hypothesis the argument consumes). With
   `B a b = if a < τ a ∧ b < τ b then [a ~ b] − [a ~ τ b] else 0` and `B^Q` = `B` with entries on `Q`
   negated: `∀ Q ⊆ E(M), (∀ k i, ((B^Q)^k) i i = (B^k) i i) → ∃ S, Q = cut_M(S)`.
   `wd_of_pure : involution → automorphism → PMpureCond G τ → WDCond G τ` compiles.

All three are stated under `by classical exact (…)`; full texts in the `child_*.statement.txt` files.

## What compiles (all full proofs unless marked)

- Sequence calculus: `wt`, `lst`, `seqs`, `pow_eq_sum` (matrix power entry = sum over vertex sequences).
- `nodup_of_min`, `toWalk`, `toCycle`: a least bad sequence (closed, `q`-weight −1, nonzero weight) is a
  cycle of `M`.
- `least_bad_shape`: under the diagonal tie, at the least bad length `ℓ` there is a cycle `p` of length
  `ℓ` with `q`-product −1 such that EVERY vertex of `p` lies on two cycles of length `ℓ`, both with
  `q`-product −1, with different sign.
- `odd_balance`: under the diagonal tie, for every `k` and `i`,
  `∑ l ∈ seqs V k, (if lst i l = i ∧ wt q i l = -1 then wt c i l else 0) = 0`.
- `no_bad`, `labels_of_no_bad` (no bad sequence ⇒ `q` is a coboundary), `cut_of_labels`.
- Matrix algebra with fixed vertices allowed: `sym_part`, `Bm`, `sum_pairs`, `Bm_pow`
  (`(B^k) i j = (A^k) i j − (A^k) i (τ j)` on representatives), `Bm_pow_nonrep`.
- `closed_tie`: `(A_G^k) v v = (A_K^k) v v` for card-aligned `K`, `n ≥ 3` (from the checked Hagos
  induction).
- **`signed_tie`**: H1, `K` identically card-aligned with `G`, `K` = `G` twisted on `Q ⊆ E(M)` on
  representatives ⇒ `∀ k i, ((B^Q)^k) i i = (B^k) i i`.
- **`tie_dichotomy`** (no deck): `Q ⊆ E(M)` with the diagonal tie ⇒ `Q` is a cut, OR there is a cycle
  `p` with an odd number of `Q`-edges every vertex of which lies on two `Q`-odd cycles of length `|p|`
  of different sign.
- **`wd_cut`**, **`pmplus_cut`**: H1 ∧ (WD | sharp PM+) ∧ cards of `G` and `TW G τ Q` aligned ⇒
  `∃ S, Q = CUTS G τ S`. RBody-free: hypotheses are only `3 ≤ n`, `H1 G τ`, the side condition,
  `Q ⊆ E(M)`, card alignment.
- **`wd_reconstructible`, `pmpure_reconstructible`, `pmplus_reconstructible`**:
  `Recon.ClassReconstructible (fun n G => ∃ τ, H1 G τ ∧ <Cond> G τ)`, standalone (no leaf conjunct used).
- `S_pm_plus`, `S_pm_plus_paper`, `S_walk_diag` (inline child texts) with closing theorems
  `pm_plus_closed`, `pm_plus_paper_closed`, `walk_diag_closed`.
- Reduction shape: `reduction_D/E : S_pm_plus → ChildRest_D/E → S_<leaf>`,
  `reduction_B_D/E : S_walk_diag → ChildTwin_D/E → S_<leaf>`, `twin_of_rest_D : ChildRest_D → ChildTwin_D`.
- **Statement-only (open candidate Props, NOT theorems):** `ChildRest_D/E` =
  `(leaf body) ∧ ¬ sharp-PM+ family`, `ChildTwin_D/E` = `(leaf body) ∧ ¬ WD family`.

## Fixed vertices (τ x = x)

No fixed-point-freeness is assumed anywhere. `B` is supported on representatives `i < τ i`, so fixed
vertices are non-representatives. In `Bm_pow` the sum over the middle vertex `y` is folded onto
representatives by `sum_pairs`, whose side condition `hfix` (the summand vanishes at fixed `y`) holds
because `A y (τ j) = A (τ y) (τ j) = A y j`. In `sym_part` the difference `A_K − A_G` has τ-antisymmetric
rows (checked `pm_rows`), hence vanishes against τ-invariant vectors, fixed rows included.

## How far toward the gate

- The four `L_candidate_*` files pass a replica of the gate lint (the gate's own `FORBIDDEN_RE`,
  `set_option` whitelist, `shape_check`, size limit; about 50 kB) and compile against a MOCK statement
  def. The real `precheck` cannot run: the child steps do not exist until `check-reduction` creates them.
- Bundle drafts use slugs `pm_plus` + `opp_cycles` (option A) and `walk_diag` + `diag_twin` (option B).
  The R-file theorem name `R_<leaf>_r1` is an ASSUMPTION; take the real name from
  `gate.py next-reduction <leaf>`.
- Option B's side family contains option A's (`wd_of_pure`), so B leaves the smaller sibling; A is the
  paper statement. Only one of them can be the reduction of a given leaf.

## Exact blocker and next obligation

No mathematical gap inside PM+/WD. The blockers are (i) procedural: a reducer must submit the bundle,
then a builder submits the L candidate; (ii) the sibling child is open and carries the hard core:

```
ChildTwin_D : Recon.ClassReconstructible (fun n G => (<leaf D body verbatim>) ∧
   ¬ ∃ τ, H1 G τ ∧ WDCond G τ)
```

In that sibling the diagonal closed-walk tie is, by hypothesis, satisfied by some non-cut `Q`, so that
tie alone can no longer decide; an argument there must use deck information other than the closed-walk
diagonals, or the leaf conjuncts. Compiled tools available for it: `signed_tie`, `tie_dichotomy`,
`odd_balance`, `least_bad_shape`.

Smaller fully quantified missing lemma (candidate, untested): for `G` in the leaf class, `τ` with H1,
and `Q ⊆ E(M_τ)` whose twist is card-aligned with `G`, no cycle `p` of `M_τ` with an odd number of
`Q`-edges has every vertex on two `Q`-odd cycles of length `|p|` of different sign. With
`tie_dichotomy`, `signed_tie` and the checked normal form this implies the leaf.

## Caveats

- Whether the leaf class meets the PM+ or WD family at all is unknown (no member of the leaf class is
  known). The reduction is sound either way; it may or may not shrink the open part.
- Non-forest membership of PM+ (W1 = X1 × K2, n = 12) is a round-55 script-level witness, not Lean.
- Whether WD fails for some integral-H1 graph is UNVERIFIED. That signatures with equal closed-walk
  diagonals need not be switching equivalent for general signed graphs is UNVERIFIED (no source
  checked here).
- Tournament/hypergraph filter: `signed_tie` uses symmetry of both adjacency matrices and the checked
  Hagos closed-walk tie; `least_bad_shape` uses `q a b = q b a`. Neither survives for tournaments.
