# r57 red-team review of option B (`wd_frac` + sibling `r`) for both `…__rest__r__r` leaves

Status: review only; nothing checked or submitted; only read-only desk/gate commands run.

## Verdict: GO as a sound, gate-shaped reduction, with fixes F1-F4. No concrete flaw found. Low proof yield (section 5).

## 1. Fidelity of `wd_frac` (checked against the actual text, not the handoff prose)

- Script `cmp.py` (scratchpad) shows that `child_wd_frac.statement.txt` is exactly the leaf's last
  conjunct `WD`, copied verbatim, plus ONE inserted antecedent `(∀ v, ∃ X : Matrix (Fin n) (Fin n) ℚ, …)`
  before `∃ S, Q = cut`. `child_blind_{D,E}` is exactly `(leaf body) ∧ ¬ WF` (string equality).
  The wdfc file's `S_wd_frac`, both gate-test mocks and the child text are identical.
- FracRel: `X ≥ 0`, row and column sums 1 off `v`, row and column `v` zero, and `A_{G,v} X = X A_{TW,v}`
  with both adjacency matrices zeroed on row and column `v`. On `Fin n \ {v}` this is a doubly
  stochastic X with `A(G−v) X = X A(K−v)`. That is the Tinhofer form; the side of X does not
  matter, because transposing gives the other form. Rational X loses nothing: the LP has rational
  data. Same index: the card of `G` at `v` against the card of `TW G τ Q` at `v`. The `v` row and
  column equations hold trivially. The twist is `G Δ (fromEdgeSet Q).comap rep` with
  `rep = min x (τ x)`. That is the same `TW` that `wf_reconstructible` gets from the checked normal form.
- G-only: yes. τ, Q and X are bound inside the class. Only `n` and `G` are free. There are no
  missing binders. Every `G.Adj` test is under `by classical exact`, and the Prop does not
  depend on which decidability instance is used.
- Non-vacuous: WF ⊇ WD (`wf_of_wd`); by script W2, W6 lie in WF \ WD (section 3).
- Circularity: the L proof imports only Mathlib and the checked `found_matching_twist_normal_form`
  (statement and proof). It uses `signed_tie` and `frac_of_iso`, both proved inside the file.
  It does not use the leaf or any Scratch module. `NoFracTwinTarget` and `ColTie4Target` are
  statement-only, and the handoff labels them correctly. No probe is passed off as a proof.

## 2. Compilation reproduced (`borg schedule run --label r57rt -- lake env lean …`, all exit 0)

| file (sha256 prefix) | result |
|---|---|
| `r57_signedspec_wdfc.lean` (99ab549d) | 5 `#print axioms`: `[propext, Classical.choice, Quot.sound]` |
| `r57_signedspec_wdfc_gate_test_D.lean` (2970d617) | final `L_<leaf D>__wd_frac`: same 3 axioms |
| `r57_signedspec_wdfc_gate_test_E.lean` (63f00d9d) | final `L_<leaf E>__wd_frac`: same 3 axioms |
| NEW `r57rt_rmock_{D,E}.lean` (bb736d73, 3fe27e86) | R candidate verbatim. Imports the REAL frozen leaf statement module; only the 2 children are mocked (desk header). Same 3 axioms. |
The handoff compiled only inline copies of the R candidates; the new mocks close that gap.

Lint: I ran the gate's own `lexical_check` + `shape_check` read-only (`r57rt/lint.py`).
- Both L candidates and both R candidates pass: no forbidden word (including in comments), no `"`,
  no `#`, imports allowed, helpers inside `namespace Recon.Checked.L_<child>` at column 0, and the
  final theorem is on one line.
- Statements pass `desk.STATEMENT_FORBIDDEN`; 1835 and 22381/22409 of 32000 chars. The R type is `S_…__wd_frac → S_…__r → S_<leaf>` (bundle order matters).
- `next-reduction` prints `R_<leaf>_r1` for both leaves, which matches the candidates. Both leaves
  are frozen on main (HEAD = origin/main 2b19b83), with no reductions and no lease.

## 3. Does it shrink the known profiles? (`redteam_wf_profiles.py`, `.log`)

Independent re-implementation (not `profile_lib`), literal Lean encoding.
- Q classes modulo cuts (non-tree-edge subsets; cut-shift invariance re-checked), one graph at a
  time. Tie screened mod p, then exact for k ≤ 2N+2.
- FracRel is decided twice: by colour refinement on the disjoint union, and by the literal LP
  (scipy HiGHS). The two agreed on every card, so the result does not rest on the Tinhofer
  equivalence, which is UNVERIFIED here.

| graph | D2, conn. | H1 | Aut | tied non-cut classes | of those, all cards frac-iso | in WF |
|---|---|---|---|---|---|---|
| W2 (n=19) | 2/2, yes | 11/11 | {id, τ} | 5 of 511 | 0 (each: 16/19 cards separated) | yes |
| W6 (n=30) | 2/2, yes | 17/17 | {id, τ} | 1 of 16383 | 0 (26/30 cards separated) | yes |
| W3 (n=11) | 2/2, yes | 6/6 | – | 0 of 15 (already WD) | – | yes |
| W5 (n=30) | 2/2 | 9/17: not H1 | – | 1 | 0 | outside H1 |
| W0 (n=21) | diam 3 | – | – | – | – | outside metric |

|Aut| = 2 makes τ the unique H1 involution (id fails H1, since rank < n). So W2 and W6 genuinely sat
in `D2 ∧ H1 ∧ ¬WD` and genuinely leave the sibling.
**No known `D2 ∧ H1 ∧ ¬WD` profile remains in the sibling.** Caveat: none of these was tested
against the leaf's other ~17 negated clauses, so this calibrates the family, not leaf membership.

## 4. Ids: max 236. Filenames: `S_`/`L_` + id + `.setup.json`/`.olean.hash`, at most 251 bytes.

| slug | D id | E id |
|---|---|---|
| `wd_frac` | 224 | 227 |
| `wf` | 219 | 222 |
| `r` (sibling) | 218 | 221 |

Recommend `wf` + `r` (sibling keeps 15-18 chars for future slugs). All four ids are free.

## 5. Required fixes (F) and red-team remarks (not flaws)

- F1. With slug `wf`, regenerate both L files (namespace, final theorem name, the import
  `S_<leaf>__wf`) and both R files (imports and type). Then re-run lint and the mock compile. The
  R theorem name `R_<leaf>_r1` stays the same.
- F2. Bundle `children` order must be `[wf, r]` to match the R type. `--dry` first.
- F3. Lease both leaves before `check-reduction` (neither is leased). F4. Write `statement_en`
  for all four children; the archive has only Lean text.
- Optional: the leaf body is `P ∧ ¬WD` (one top-level ∧). Since `WD → WF`, the sibling
  `P ∧ ¬WF` is equivalent and about 1.2k chars shorter. In R, use `hX n hn G ⟨hG.1, hh⟩`. Matters
  for the 32k statement budget: the sibling is already at 22.4k.
- Yield (agrees with the handoff): the sibling hypothesis is `∃` non-cut tied Q with ALL cards
  fractionally isomorphic. An actual card-aligned twist has that property. On cards where colour
  refinement is discrete (all moved cards of W2, `signedspec/cr_discrete.log`), "fractionally isomorphic" is the same as
  "isomorphic". So the sibling is the leaf with the two calibration profiles removed. It is not
  easier at the core.
- On W2 the separation already occurs at colour-refinement round 2 (`signedspec/fc_membership.log`).
  A much weaker invariant would have sufficed for that profile, so WF over-shoots it and still
  misses the core.

Files: `redteam_wf_profiles.py/.log` here; scratchpad `cmp.py`, `r57rt/*`; Scratch `r57rt_rmock_{D,E}.lean`.
