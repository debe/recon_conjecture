# r76 / TAME: `ResidualTameTriple` has a concrete flaw (thinker handoff, 2026-12-27)

Status: **nothing here is checked or submitted.** Tags: **[checked]** = record on main;
**[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round; **derived** = my
paper argument, unreviewed; **evidence** = script on explicit graphs. No gate, desk write, commit
or borg message; no tracked file edited. `<R>` = this step. Class names and C-numbers are those of
`r73/leaf/handoff.md`; `W3`, `Tplus`, `TT`, `TameTriple`, `InWindow`, `SelfMate` are those of
`r75_rigid.lean`.

## 0. Verdict

- **The target is contradicted by an explicit graph.** `CE12` = the circulant
  `Cay(ℤ/12, {±2, ±5, 6})` plus the edge `{0, 1}` (n = 12, graph6 `KqIUVHqMSxHq`):
  - it satisfies the five positive D conjuncts: **[local]** `ce12_posD : PosD 12 CE12` (C0, C1,
    C2, C15 with a rational-span certificate for integral H1, C16);
  - it is **outside W3** (so it has no tame triple) and outside T+: **evidence**, two independent
    evaluators (reviewer's Lean transcription `r75/rev/rev_check.py` + `redteam_tame.py`, and the
    round-44 evaluator `c_TW`, `c_PP`). Not a Lean theorem.
- So `ResidualTameTriple`, the weaker `ResidualW3` (positive conjuncts ⇒ W3) and the round-74
  target "positive conjuncts ⇒ T+ ∨ W3" are all false **provided** `¬ W3 12 CE12` (and
  `¬ Tplus 12 CE12`): [local] `not_residualTame_of_ce12`, `not_residualW3_of_ce12`,
  `not_residualTplusOrW3_of_ce12`. Wording: "contradicted by evidence", as for TW4, but here
  the hypothesis side is compiled and only the non-membership is script-level.
- This is a flaw of the **route**, not only of the residual: no sufficient condition for W3 can
  follow from the positive conjuncts. `leafD_of_tame` stays a valid implication with a false
  hypothesis. No gate-shaped file was written.
- The witness is a family, not an accident: 10 members with N = 12, 14, 16, 18 (`scan.log`), with
  a derived mechanism (§3) that the per-triple breakdown reproduces exactly (§2).
- `CE12` is far from the leaf (it is inside P, D, T, PC+, WR, p and WD; §4). It says nothing about
  leaf emptiness, and nothing about reconstruction (n = 12 is inside McKay's verified range).

## 1. Lean artifact

File `lean/Recon/Scratch/<R>/r76_tame.lean` (1708 lines) = `r75_rigid.lean` verbatim (1355 lines)
+ the round-76 section (archive of the section: `r76_add.lean.txt`; of the file:
`r76_tame.lean.txt`). Imports unchanged: `Mathlib`, [checked] `…__walk_degree_corank_one`, and
the trusted statement modules of `pointed_pair_asymmetric` and `pointed_triple_window`.
**Whole proofs compile**; `PosD`, `ResidualW3`, `ResidualTplusOrW3`, `BadAut`, `T1set`, `T2set`
are definitions.

```
cd lean && borg schedule run --label r76 -- lake env lean Recon/Scratch/<R>/r76_tame.lean
exit 0, 0 errors, 0 sorry; 34 `#print axioms` lines, all ⊆ [propext, Classical.choice, Quot.sound]
```
(`compile.log`; about 7 s; warnings are the base's deprecations.)

| Declaration [local] | Statement |
|---|---|
| `PosD n G` | the five hypotheses of `ResidualTameTriple`, verbatim, as one Prop |
| `residualTame_iff` | `ResidualTameTriple ↔ ∀ n G, PosD n G → TameTriple n G` |
| `ResidualW3`, `ResidualTplusOrW3` | candidate Props: `PosD ⇒ W3`, `PosD ⇒ Tplus ∨ W3` |
| `not_residualTame_of_witness` | `PosD n G → ¬ W3 n G → ¬ ResidualTameTriple` (also `…W3…`, `…TplusOrW3…`) |
| `T1set`, `T2set`, `w3_iff` | the two sets of C10 verbatim; `W3` restated with them by `Iff.rfl` |
| `BadAut G x y z` | a z-fixing automorphism of `G − {x, y}` that moves the trace of `N(x)` and a degree |
| **`not_w3_of_spoiled`** | if every distinct `(u, v, w)` has (A) `InWindow G u v u ∧ ¬ SelfMate G u v w`, or (B) `|T2| ≤ |T1|`, or (C) a `TT`-sibling with `BadAut`, then `¬ W3 n G` (no H1) |
| `not_tame_of_spoiled` | the `TameTriple` version: `¬ T1Empty` or (C) at every triple |
| `CE12`, `ceTau` | `SimpleGraph.mk'` of the Boolean adjacency `ceB`; the reflection `t ↦ 1 − t` |
| `ce_local`, `ce_local_compl` | every pair is equal, adjacent or has a common neighbour, in `CE12` and in `CE12ᶜ` (`decide`) |
| `ceT`, `ceT_step`, `ce_wk` | table of `A^k 1`, `k ≤ 5`; every solution of the walk recursion equals it |
| `ce_cert` | `ceC x • (e_x + e_{τx}) = Σ_{k<6} ceA x k • A^k 1` for all x (`decide`) |
| **`ce_h1`** | `H1w CE12 ceTau` |
| `wk_aut` | an adjacency-preserving permutation preserves the walk vectors (general) |
| `ce_tau_unique`, `ce_c16` | every H1 involution of `CE12` is `ceTau`; its matching graph has the triangle {0, 2, 5} |
| **`ce12_posD`** | `PosD 12 CE12` |
| **`not_residualTame_of_ce12`** | `¬ W3 12 CE12 → ¬ ResidualTameTriple` |
| `not_residualW3_of_ce12`, `not_residualTplusOrW3_of_ce12` | the same for the two weaker residuals (the second also needs `¬ Tplus 12 CE12`) |
| `ce_deg`, `ce_window` | degrees 6 at 0, 1 and 5 elsewhere; `deg u` is outside the window of `(u, v)` only at the 20 pairs `(s, x)` adjacent / `(x, s)` non-adjacent, `s ∈ {0, 1}`, `x ∉ {0, 1}` |
| **`ce12_notW3_of`** | `(∀ u v w, ¬ SelfMate CE12 u v w)` and "(B) or (C) at each triple on those 20 pairs" ⇒ `¬ W3 12 CE12` |

Not in Lean: `¬ W3 12 CE12`, `¬ Tplus 12 CE12` (the two hypotheses of `ce12_notW3_of` are exactly
classes A and B/C of §2).

## 2. The witness and its verification (evidence)

`CE(N, C)` := `Cay(ℤ/N, C)` + edge `{0, 1}`, N even, `C = −C`, `1 ∉ C`, **`2 ∈ C`**;
τ(t) = 1 − t (no fixed point). Scripts in this directory; evaluators reused, not modified.

| Check | CE12 = CE(12, {2,5,6}) | CE14 = CE(14, {2,3,4}) |
|---|---|---|
| graph6 | `KqIUVHqMSxHq` | `MuxpowM@sFWMwM[F?` |
| positive conjuncts (reviewer transcription, exact rational kernel) | all hold; one H1 involution; \|Aut\| = 2 | same |
| TameTriple / W3 (reviewer transcription, all triples) | none / none | none / none |
| T+ (reviewer `tplus`) | no witness | no witness |
| round-44 evaluator: C7 (¬T+), C10 (¬W3) | hold, hold | hold, hold |
| degrees | 6 at 0, 1; 5 elsewhere | 7 at 0, 1; 6 elsewhere |
| \|Aut(G − x)\| | 2 at x = 0, 1; 1 elsewhere | same |
| \|Aut(G − {0, x})\|, x ≥ 2 | 2 (4 at x = 6) | 2 (4 at x = 7) |
| triples: A / B / C (below) | 1120 / 180 / 20 of 1320 | 1896 / 264 / 24 of 2184 |
| self-mate triples | 0 | 0 |

Per-triple breakdown (`breakdown.py`, logs `breakdown_*.log`), the three spoilers of
`not_w3_of_spoiled`:
- **A**: `deg u` in the window of `(u, v)` and not a self-mate, so `T2 ⊆ T1`
  ([local] `t1_ge_of_window`). All triples not on the 2(N − 2) degree-separated ordered pairs.
- **B**: the automorphism clause holds but `|T1| = 4 = |T2|`.
- **C**: `|T1| = 0` but the automorphism clause fails.

Family (`scan.log`): N = 12: {2,5,6}; N = 14: {2,3,4}, {2,3,5}, {2,3,7}; N = 16: {2,3,4}, {2,3,6},
{2,4,5}; N = 18: {2,4,5}, {2,7,8}, {2,3,4,5} (half connection sets): every member has the positive
conjuncts and no TameTriple and no W3 witness. Control: `Cay(ℤ/14, {±1, ±2, ±5})` minus the
edge `{0, 1}` has the tame triple (2, 0, 1), as §3 predicts.

## 3. Mechanism (derived; every numbered fact is reproduced by `breakdown.py` on CE12 and CE14)

Write r(t) = −t and ρ_x(t) = x − t (reflections of ℤ/N; ρ_x swaps 0 and x). Assume the
connection set is generic: `Aut(R) = D_N`, and the cards and 2-cards at 0 have no automorphism
beyond the ones `D_N` forces (script-verified per member, not proved in general).
1. **H1.** The walk space is `span{1} + Krylov(A_R, e_0 + e_1)`. The Fourier coefficient of
   `e_0 + e_1` at j is `1 + ω^{−j}`, zero only at j = N/2. With distinct eigenvalues
   `λ_0, …, λ_{N/2}` the dimension is N/2 = the number of τ-orbits. ([local] for CE12.)
2. **Only 2(N − 2) ordered pairs are degree-separated**, all of the form `(s, x)` (adjacent) or
   `(x, s)` (non-adjacent), `s ∈ {0, 1}`. ([local] `ce_window` for CE12.) A W3 witness is such a
   pair or a self-mate ([local] `w3_shape`).
3. **No self-mate.** `Aut(G − x) = 1` for `x ∉ {0, 1}`, `Aut(G − 0) = {1, r}`, and τ, `r τ r` have
   no fixed point; the self-mate equations then have no solution.
4. **Every separated pair is spoiled by the swap reflection.** `G − {0, x} = R − {0, x}` carries
   `ρ_x`. It moves the trace of `N(u)`. It moves the special vertex 1 unless x = 2.
   - If `ρ_x w = w` (x ≠ 2): `ρ_x` is a bad automorphism: spoiler C.
   - If `ρ_x w ≠ w`: `(v, u, ρ_x w)` and its three images under r, τ are window copies that are
     not mates (the pointed cards have trivial stabilisers), so `|T1| ≥ 4 = |T2|`: spoiler B.
5. **The pair with x = 2** (`ρ_2` fixes 1 and preserves all degrees) is the only escape, and
   `2 ∈ C` closes it: then `0 ~ 2`, the first vertex is u = 0, and the pointed type of
   `(0, 2, w)` contains `(0, −2, −w)` through `r ∈ Aut(G − 0)`. In `G − {0, −2}` the reflection
   `ρ_{−2}` fixes `−w` and sends 1 to −3: spoiler C. In the control variant the first vertex is
   2, its card is rigid, and `(2, 0, 1)` is tame.

Why earlier profiles missed it: every graph profiled in r73–r75 has many degree-separated pairs
with rigid 2-cards. Here the graph is regular up to one τ-orbit, so all separated pairs sit at
that orbit, where vertex-transitivity of R supplies a swap automorphism of every 2-card.

## 4. Clause profile (evidence; `profile_*.log`, `detail.log`; r73 `cand.run`)

Same for CE12 and CE14. Leaf conjunct holds = the graph is outside the class.
- hold: C0–C2, C4 (GLUE), C6, **C7 (T+)**, C9, **C10 (W3)**, C13, C15, C16, C17–C19;
- fail (graph inside the class): C3 (P), C5 (D), **C8 (T, at (0, 1): |S1| = 2 < |S2| = 4)**,
  **C11 (PC+, at (0, 1))**, C14 (WR, x = 2), C20 (p), C21–C23 (RigidHub, PinX, PinObsY), C24 (in WD);
- undecided: C12 (BS4).
First graph on record with the positive conjuncts on which the "not in class" branch of C10 fires,
and the first outside T+ and W3 together.

Side check for planning (one designed graph, **one evaluator only**; `dsplit.py`, `dsplit.log`):
`DS(8)`, n = 22, graph6 ``Urh^xfKNMB}NoU{v`}ny|o\BMa}?`pyBGANxoFJ?``, has the positive conjuncts
(reviewer transcription) and is **outside T** (C8 holds, r44 evaluator), inside T+, W3, PC+.
Design: three moved orbits `{u_i, u_i'}` and fixed pairs `a_i, b_i` with
`N(a_i) = N(b_i) ⊔ {u_i, u_i'}`; `(a_i b_i)` is a degree-changing automorphism of
`G − {u_i, u_i'}`, and under H1 the swap isomorphism of C8 exists only at `(u, τu)`
([local] `swap_only_tau`). So each of T, T+, W3 fails on some graph with the positive conjuncts.
PC+ is the only base class that contains every such graph on record.

## 5. Sanity against the earlier graphs

TW4, K10, A, W2, hz(4, 8) and the reviewer's 181 random τ-invariant graphs all have tame triples
(r75 logs; not rerun). No conflict: none of them is regular up to one orbit, and each has a
degree-separated pair with a tame 2-card. The reviewer's small search could not see CE12: at
n ≤ 7 there is no positive graph, and random τ-invariant graphs have many degree classes.

## 6. Next obligation

- **To turn the flaw into a [local] refutation (one goal, fully typed):** `¬ W3 12 CE12`, through
  `ce12_notW3_of`:
  1. `∀ u v w : Fin 12, ¬ SelfMate CE12 u v w`;
  2. for the 20 pairs of `ce_window` and every w: `(T2set CE12 u v w).ncard ≤ (T1set CE12 u v w).ncard`
     or a `TT`-sibling with `BadAut`.
  Both need the classification of card isomorphisms of CE12 (§3.3): `Aut(G − x) = 1` for
  x ≥ 2 and `Aut(G − 0) = {1, r}`. Available tools: `card_iso_orbit` with `ce_h1`,
  `twoCard_common_walkEq` (equal walk data in `del A a` for 2-card-isomorphic vertices),
  `tt_restrict`, `isoOn`. I did not start it: it is several hundred lines and does not change
  the planning consequence.
- **For the route:** do not pursue any residual of the form "positive conjuncts ⇒ (sufficient
  condition for) W3", "⇒ T+", "⇒ T+ ∨ W3" (CE12), or "⇒ T" (DS(8), single evaluator). A new
  positive-conjunct residual must first be evaluated on `CE12`, `hz(4, 8)`, `half`-type graphs,
  TW4, K10, A and DS(8). `CE12` with `ce12_posD` is available as a compiled test object.
- The informative PC+ form of review F1 (positive conjuncts ⇒ ∃ pair with the PC+ body) is still
  untyped; CE12 and DS(8) are inside PC+ at the swap pair (0, 1).

## 7. Trap list

- **Tournaments / digraphs.** The witness needs `C = −C`: the reflections `ρ_x` are
  automorphisms of `Cay(ℤ/N, C)` only then, and `ce_h1`, `wk_aut` are about `SimpleGraph`.
  Nothing asserts reconstruction; W3 is a sufficient class, and the flaw is non-membership.
- **k-uniform hypergraphs, k ≥ 3.** No adjacency matrix, walk vector or neighbourhood trace;
  nothing transfers and nothing is claimed.
- **Infinite graphs.** Everything is on `Fin 12` (`decide` over finite types) or `Fin n`
  (`Set.toFinite` inside the base lemma `t1_ge_of_window`).
- **n = 2.** `PosD` forces n ≥ 6 through C16; `not_w3_of_spoiled` is about distinct triples and
  W3 is unsatisfiable for n ≤ 2. No statement asserts reconstruction, so the K₂ / 2K₁ anchor is
  untouched.
- **Vacuity / circularity.** `ce12_posD` is unconditional. `not_residualTame_of_ce12` has the
  explicit hypothesis `¬ W3 12 CE12`, which is not proved; it is a named hypothesis, not an
  assumption of the conclusion. `not_w3_of_spoiled` uses no residual and no H1.
- **Polarity.** No new side class. `ResidualW3`, `ResidualTplusOrW3` are candidate Props that
  the evidence contradicts; do not build on them.
- **Reconstruction.** CE12 has 12 vertices, so it is reconstructible by McKay's verification
  (cited in `CLAUDE.md`; not re-verified here). The flaw concerns the emptiness route only.

## 8. Files, commands, process notes

- Lean: `lean/Recon/Scratch/<R>/r76_tame.lean`; here `r76_tame.lean.txt`, `r76_add.lean.txt`,
  `compile.log`.
- `circ.py` (family and W3 evaluator on the reviewer's primitives), `scan.py` + `scan.log`,
  `breakdown.py` + `breakdown_12_256.log`, `breakdown_14_234.log`, `tplus_check.log`,
  `profile_circ.py` + `profile_*.log`, `detail_circ.py` + `detail.log`, `cert.py` + `cert.log`
  (the H1 certificate numbers of `ceT`, `ceC`, `ceA`), `dsplit.py` + `dsplit.log`.
- Commands (repository root; `RV` = `notes/sketches/<R>/r75/rev`, `RD` = `notes/sketches/<R>`,
  `H` = this directory):
  `python3 H/circ.py RV 12 2,5,6`; `python3 H/scan.py RV 14 3 added`;
  `python3 H/breakdown.py RV 12 2,5,6`;
  `PYTHONPATH=tools/search python3 H/profile_circ.py RD 12 2,5,6`;
  `PYTHONPATH=tools/search python3 H/dsplit.py RD RV 8 10`.
- Evaluator fidelity: the W3 / TameTriple / T+ verdicts use the reviewer's transcription
  (`rev_check.py`, `redteam_tame.py`; my `w3_exists` is `tame_exists` with `|T1| < |T2|`) and,
  independently, the round-44 evaluator. Neither was re-audited by a literal brute force at
  n = 12. The DS(8) verdict on T rests on the round-44 evaluator alone.
- `scan.py` is a parameter scan inside one designed family, used to pick explicit members. No
  search over graphs was run.
- Process: one Bash here-document that wrote a scratchpad file was blocked by `protect.py`
  (its text contained a trusted directory name); I wrote that file with the Write tool instead,
  as the brief allows. One read-only `git status --short` after copying the archive. Trusted
  files were not read through the shell.
