# r77 / PCPOS: do the positive conjuncts force PC+? (thinker handoff, 2026-12-28)

Status: **nothing here is checked or submitted.** Tags: **[checked]** = record on main;
**[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round; **derived** = my
paper argument, unreviewed; **evidence** = script on explicit graphs. No gate, desk write, commit
or borg message; no tracked file edited. `<R>` = this step. Vocabulary of `r74/pc`, `r75/det`,
`r76/tame` (`PCat`, `PCprofile`, `PCpointed`, `ptdSet`, `twoSet`, `TwoCardOrbP`, `TwoCardDetP`,
`reext`, `PosD`, `CoreD`).

## 0. Verdict

- **Neither form is refuted and neither is proved.** `ResidualPC` (positive D conjuncts ⇒ a PC+
  pair) and the stronger `ResidualPCOrb` (⇒ a `TwoCardOrbP` pair) are typed, their consumers
  compile down to the frozen D leaf statement, and both **hold on every test object** with a wide
  margin (§2). No witness outside PC+ was found; the design attempt stops for structural reasons
  (§3–§4), not for lack of trials.
- **New fact about the margin (evidence, two independent evaluators):** PC+ can fail at a single
  pair of a graph with the positive conjuncts. `DT(9,3)` (n = 15) fails `PCat` at one pair of
  τ-fixed vertices, `DTS(148,3)` (n = 15) at one swap pair `(u, τu)`; each holds at the other 208
  of 210 ordered pairs. These are the first positive-conjunct graphs on record with a non-PC+
  pair. So no proof of `ResidualPC` can work "at any pair" or "at any swap pair": it has to choose
  the pair.
- **New exact lemma towards `ResidualPC` [local]:** `pcat_of_t0`. On a pair whose 2-card class is
  pointed (`ClassPtd`), PC+ follows from a condition on the automorphisms of the ONE 2-card `G − {u, v}`
  (`T0Orb`); no H1, no quantified graph. It rests on `two_mem_ptd` (hypotheses (2) + (3) of PC+
  are exact: every 2-card copy of `G − {u, v}` in `K` sits in a pointed card of the class).
  Candidate `ResidualT0` ⇒ `ResidualPC` ⇒ D leaf (`residualPC_of_t0`, `leafD_of_residualT0`);
  `ResidualT0` also holds on every test object (§2).
- No gate-shaped file: there is no closure.

## 1. Lean artifact

File `lean/Recon/Scratch/<R>/r77_pcpos.lean` (2455 lines) = `r75_det.lean` verbatim up to
`end R75` (1964 lines) + `r77_add.lean.txt` (section `R77`) + `r77_add2.lean.txt` (section `R77b`)
+ the `#print axioms` block. Generator `gen.py.txt`; archive `r77_pcpos.lean.txt`. Imports: those
of `r75_det.lean` (`Mathlib`, [checked] `…__walk_degree_corank_one`, [checked]
`…__slice_determined`, the two trusted leaf statement modules). Checked helpers used by the new
part: `extE`, `extE_a`, `extE_ne`, `extE_adj`, `isoOn`, `census_A` ([checked]
`pointed_pair_symmetric`), `census_F` ([checked] `slice_determined`).

```
python3 notes/sketches/<R>/r77/pcpos/gen.py.txt
cd lean && borg schedule run --label r77p -- lake env lean Recon/Scratch/<R>/r77_pcpos.lean
exit 0, 0 errors, 0 sorry; 22 new `#print axioms` lines, all ⊆ [propext, Classical.choice, Quot.sound]
```
(`compile.log`; about 10 s; warnings are deprecations and one unused-variable lint.) **Whole
proofs compile.** `PosD`, `PosE`, `Residual*`, `Trade`, `ClassPtd`, `T0Orb` are definitions.
Iteration used a private `.olean` of the base under a scratchpad module root (`lean -R`, 3 s).

| Declaration [local] | Statement |
|---|---|
| `PosD n G` | the five positive D conjuncts (verbatim copy of `PosD` in `r76_tame.lean`) |
| `posD_of_coreD` | `CoreD n G → PosD n G` (kernel projection: C0, C1, C2, C15, C16) |
| **`ResidualPC`** | `∀ n G, PosD n G → ∃ u v, u ≠ v ∧ PCat G u v` (candidate Prop) |
| **`ResidualPCOrb`** | `∀ n G, PosD n G → ∃ u v, u ≠ v ∧ TwoCardOrbP G u v` (candidate Prop) |
| `ResidualPCDetP`, `ResidualPin` | the `K`-version of the strong form; the `Pin` form of the weak one |
| `residualPC_of_orb` | `ResidualPCOrb → ResidualPC` |
| `residualPCOrb_iff_detP`, `residualPC_iff_pin` | the strong form equals its `TwoCardDetP` version; the weak form equals the `Pin` form (H1 is a positive conjunct) |
| `coreD_empty_of_residualPC` | `ResidualPC → ∀ n G, CoreD n G → False` (C11 is used here, on the consumer side only) |
| **`leafD_of_residualPC`**, `leafD_of_residualPCOrb` | `ResidualPC →` the frozen D leaf statement. **Conditional; not a closure.** |
| `not_residualPC_of_witness`, `not_residualPCOrb_of_witness` | one `PosD` graph with no PC+ pair (no OrbP pair) contradicts the form |
| `Trade G u`, **`orbP_of_no_trade`**, `trade_of_no_pc` | a vertex without a neighbour `y` and a non-neighbour `y'` with `deg y = deg y' + 1` is `TwoCardOrbP` against every `v` (no H1); so a graph outside PC+ has a trade at every vertex |
| `pcat_symm` | `PCat G u v → PCat G v u` |
| `PosE`, `posE_of_coreE`, `ResidualPCE`, `leafE_of_residualPCE` | E twin (review r75 F3): the same residual and consumer on the dominating-edge line |
| `ptd_ne`, `ptd_trans'`, `ptd_join'`, `ptd_refl'`, `two_of_ptd` | pointed isomorphism of cards is an equivalence; it restricts to the 2-cards |
| **`two_mem_ptd`** | `PCpointed G K u v → (twoSet K G u v).ncard = (twoSet G G u v).ncard → ∀ p ∈ twoSet K G u v, ∃ r s, r ≠ s ∧ Nonempty (G − {r,s} ≃g G − {u,v}) ∧ p ∈ ptdSet K G r s` |
| `ClassPtd G u v` | `∀ r s, r ≠ s → Nonempty (G − {r,s} ≃g G − {u,v}) → (r,s) ∈ ptdSet G G v u ∨ (r,s) ∈ ptdSet G G u v` |
| `T0Orb G u v` | `∀ ρ : G − {u,v} ≃g G − {u,v}, ∀ N, u ∉ N → PCprofile G (reext G u N) → ((∀ x, G.Adj u (ρ x) ↔ x ∈ N) ∨ (∀ x, G.Adj v (ρ x) ↔ x ∈ N)) → ∃ φ : G − u ≃g G − u, ∀ x, G.Adj u (φ x) ↔ x ∈ N` |
| **`pcat_of_t0`** | `u ≠ v → ClassPtd G u v → T0Orb G u v → PCat G u v` (every graph, no H1) |
| `ResidualT0`, `residualPC_of_t0`, `leafD_of_residualT0` | `∀ n G, PosD n G → ∃ u v, u ≠ v ∧ ClassPtd G u v ∧ T0Orb G u v`; it implies `ResidualPC` and the D leaf statement (conditional) |

Reading of the brief's "stronger form": `∃ u v, u ≠ v ∧ TwoCardOrbP G u v`; adding `PCat G u v`
to the conjunction changes nothing (`pcat_of_detP ∘ detP_of_orbP`). C11 is not a hypothesis of
any residual (review F1); adding it would make each of them equivalent to emptiness (F2).

## 2. Screen (evidence)

Evaluator 1, `pcpos_eval.py`: per ORDERED pair, enumeration of the triples `(p, q, ψ)` of
`phantom_two_card` / `card_of_triple`, then profile, card multiplicities on the 2-card class
(`ptd_iff_mult`) and the 2-card count. `PCat` column = pairs with no full phantom; `OrbP` column
= pairs with no profile phantom (`TwoCardDetP`, which is `TwoCardOrbP` under H1 by
`detP_iff_orbP`). Positive conjuncts by the reviewer's transcription `positive` (r75/rev).

| Graph (n) | ordered pairs | `TwoCardDet` | `OrbP` pairs | `PCat` pairs | `ClassPtd ∧ T0Orb` pairs | vertices without a trade |
|---|---|---|---|---|---|---|
| CE12 (12) | 132 | 56 | 128 | **132** | 96 | 4, 9 |
| CE14 (14) | 182 | 96 | 178 | **182** | 138 | 6, 7, 8, 9 |
| hz(4,8) (20) | 380 | 330 | 380 | **380** | 366 | 8 |
| TW4 (17) | 272 | 256 | 272 | **272** | 272 | 14, 15 |
| K10 (16) | 240 | 222 | 238 | **240** | 236 | 12 |
| A (18) | 306 | 224 | 306 | **306** | 36 | none |
| DS(8) (22) | 462 | 456 | 462 | **462** | 462 | none |
| half(6) (12), **E line only** | 132 | 56 | 132 | **132** | 76 | none |

- Both forms hold on every object; the weak form at every ordered pair. Logs `screen_ce.log`,
  `screen_rest.log`.
- The only profile phantoms: CE12 / CE14 at the two swap pairs `(0,1)` and the antipodal swap
  pair (`(6,7)` / `(4,11)`), K10 at `(13,14)`. Each is rejected by the multiplicity or the
  2-card-count hypothesis; at CE12 `(6,7)` and K10 `(13,14)` by the 2-card count alone (4 against
  2), which is exactly the exactness of `two_mem_ptd`.
- Second evaluations. (a) Conclusion of the weak form: `t0_eval.py` (literal transcription of
  `ClassPtd`, `T0Orb`; VF2 only, no canonical forms, no triples) finds pairs with both clauses on
  every graph, and `pcat_of_t0` [local] turns each into a PC+ pair (`t0_eval.log`). Its
  automorphism enumeration is capped at 20000 per card; the largest groups met are 32 (cards) and
  64 (2-cards), so the cap was never reached. (b) Strong
  form: at one pair per graph the reviewer's `detP_fail` (enumeration of every `N`) agrees with
  evaluator 1 (`orbp_lit.log`, `orbp_lit_ds8.log`). The full per-pair tables rest on evaluator 1.
- Designed-family scans (parameter scans inside one family each, no search over graphs):
  `fam_ce.py` / `fam_ce_rest.py`, all `CE(N, C, s)`: no member with the positive conjuncts at
  N = 8 (60 members) and N = 10 (155 members); at N = 12 the 16 members with the positive
  conjuncts all have `PCat` 132/132 and `OrbP` 118, 126 or 128 (`fam_ce_12.log` holds 16 lines,
  `fam_ce_12_rest.log` the tail of the scan). The six members with `C` = all of 1..6 are
  `K₁₂ − e`; the script does not finish on them (automorphism enumeration; my first run stalled
  there for 21 minutes and I stopped it), and they are not evaluated: their complement is one
  edge plus isolated vertices, so the co-connectedness conjunct fails (derived).
  `fam_sc.py`, self-complementary graphs with a complementing permutation of type (4,4), n = 8
  (10 isomorphism classes; chosen because PC+ is complement-invariant and distinct degrees on the
  two 4-cycles give H1 for free): no member has the positive conjuncts (`fam_sc_8.log`).

## 3. Why the design stops (derived unless tagged)

A graph outside PC+ needs a full phantom at EVERY pair. What each pair must carry:

1. **[local] Trade at every vertex** (`trade_of_no_pc`). Regular or "regular up to one orbit"
   graphs are out: in CE-type graphs only the neighbours of the special orbit have a trade.
2. **[local] Exactness** (`two_mem_ptd`, `pcat_of_t0`). At a pair with `ClassPtd`, a phantom is,
   after relabelling, `K = (G − {u,v}) + u∼ρ⁻¹(N(u))` or `u∼ρ⁻¹(N(v))` for an automorphism `ρ` of
   the single 2-card `M = G − {u,v}`: only type T0 of r75 survives hypotheses (2) + (3); T1–T3
   phantoms (K10 at (13,14), CE12 at (6,7)) always die on the 2-card count. Otherwise the pair
   has a non-pointed 2-card coincidence `G − {r,s} ≅ G − {u,v}`, and then `K` must also carry the
   cards at `r` and `s` with exact multiplicity (three or more orbits of common cards).
3. **Degree count for T0.** With `A`, `B` the traces of `N(u)`, `N(v)` on `M`:
   `K_ρ ≅ G` when `ρ ∈ Stab(B)·Stab(A)`, and the degree multiset forces
   `|ρA ∩ B ∩ D| = |A ∩ B ∩ D|` on every degree class `D` of `M`. If `ρ` is a product of
   transpositions of twins of `M`, this needs two twin pairs `{a,a'}`, `{b,b'}` of `M` with
   patterns (11, 00) and (10, 01) towards `(u,v)`, different neighbourhoods `C_a ≠ C_b` in `M`,
   `|C_a| = |C_b|`, and equal degree sums over `C_a`, `C_b` (this is all the profile asks). This is
   the gadget of §4.
4. **Counting obstruction for twin gadgets.** Each such twin pair `{a,a'}` has
   `N(a) Δ N(a') = {u,v}`, so an unordered pair of vertices serves at most one target pair, and a
   target needs two servers: at most half of the pairs of any graph can carry a twin-type T0
   phantom. A witness needs, on at least half of its pairs, an automorphism of `G − {u,v}` that
   is not generated by twins of `M`, or a non-pointed 2-card coincidence.
5. **Symmetric ambient + defect** (CE, A, cone `R + w`): the 2-card isomorphisms induced by the
   ambient group give re-extensions `N = N_R(x)` only for `x` among the deleted vertices (clone
   phantoms, or the defect copied to `u`). With an ambient that still allows H1 (eigenvalue
   multiplicities ≤ 2, so an automorphism group of order O(n)) this reaches O(n) of the n² pairs;
   the scans of §2 agree.
6. **Cluster pattern ⊕ sparse perturbation** (the shape forced if most pairs are near-twins):
   a T0 phantom at `(u,v)` needs a common fragment of the sparse part hanging at `u` and at `v`
   by disjoint attachment sets; in path or spider forests this is "equal fragment length", which
   cannot hold for all pairs.

So the design fails at the same place for every mechanism I could build: H1 separates all
τ-orbits by walk counts, while a phantom at every pair needs exotic symmetry of every 2-card.
I could not turn 2–6 into a proof: nothing controls `Aut(G − {u,v})` under H1 (the wall of
r74/r75), and 4 covers twin-generated automorphisms only.

## 4. The pair-level witnesses (evidence; two evaluators each)

Scripts `dt.py`, `dts.py`: the gadget of §3.3 inside a seeded random τ-invariant filler with three
moved orbits forming a matching-graph triangle (as r76 `DS`). Seeds were scanned inside the
design until the degree-sum condition and the positive conjuncts held.

| Graph | graph6 | pair | phantom |
|---|---|---|---|
| `DT(9,3)`, n = 15, m = 55 | `NrhP_FrNXbFzNo~C^`?` | `(9,10)`, both τ-fixed; `a, a', b, b'` = 11, 12, 13, 14 | `K = G − {9,11} − {9,13} + {9,12} + {9,14}`, graph6 `NrhP_FrNXbFxNs~?^b?` |
| `DTS(148,3)`, n = 15, m = 56 | `NqK{QHylVw^`rLrp`wo` | swap pair `(0,1)`; `a, a'` = 13, 14 fixed, `{b, b'}` = `{2,3}` a moved orbit | `K = G − {0,13} − {0,2} + {0,14} + {0,3}`, graph6 `NeK{QHylVw^`rLRppwo` |

- Positive conjuncts: reviewer transcription `positive` (exact rational kernel), one H1
  involution, `|Aut| = 2`. Not compiled in Lean (an H1 certificate at n = 15 is several hundred
  lines and the graphs refute nothing).
- `¬ PCat` at the pair: evaluator 1 (`full = 1`) and evaluator 2 `lit_check.py`, a literal
  transcription of `PCprofile`, `PCpointed`, `twoSet` and `¬ G ≅ K` from the Lean text (VF2 only):
  profile equal; class `{(u,v),(v,u)}` with pointed counts 1 = 1 (resp. 2 = 2); 2-card count
  2 = 2; not isomorphic. Logs `dt_9_3.log`, `dts_148_3.log`.
- `PCat` holds at the other 208 ordered pairs of each graph: evaluator 1, and independently
  `t0_eval.py` (`ClassPtd` at 210 pairs, `T0Orb` at 208, both at 208; with `pcat_of_t0` [local]
  this gives `PCat` at these 208 pairs; `t0_eval.log`). Both graphs are inside PC+ and say nothing
  about the leaf or about reconstruction.

## 5. What this leaves of the emptiness approach

- PC+ remains the only base class that contains every positive-conjunct graph on record, now
  including the two graphs built to attack it. `ResidualPC` is alive but has no proof route:
  it is a universal statement about 2-card symmetry of H1 graphs, and the pair must be chosen.
- The risk named in review r75 is unchanged: emptiness is stronger than the leaf statement.
- Smallest exact target: `ResidualT0` (below). It implies `ResidualPC` (converse unknown), G-only,
  and speaks about one 2-card per pair.

## 6. Next obligation (one, fully quantified; the statement compiles as a definition)

```
ResidualT0 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), PosD n G →
  ∃ u v : Fin n, u ≠ v ∧ ClassPtd G u v ∧ T0Orb G u v
```
Consumer `leafD_of_residualT0` [local]. Not known true. A proof needs, for one well-chosen pair,
(i) that every 2-card coincidence `G − {r,s} ≅ G − {u,v}` is a pointed one, and (ii) that no
automorphism of `G − {u,v}` trades a common neighbour of `u, v` for a non-neighbour of `u` inside
one degree class of `G − {u,v}` (§3.3). A refutation of `ResidualPC` needs one positive-conjunct
graph in which every pair fails (i) or (ii) with an actual full phantom; by §3.4 twin gadgets
cover at most half of the pairs. Do not pursue: PC+ at an arbitrary or swap pair (§4); CE / A /
cone families (§3.5); `TwoCardOrbP` as the route to a proof (its T1–T3 clauses are not needed,
`pcat_of_t0`).

## 7. Trap list

- **Tournaments / digraphs.** `two_mem_ptd` and `pcat_of_t0` are counting and relabelling facts
  (`census_A`, `census_F`, `relabel`, `iso_of_orbit`); they use no symmetric matrix and no H1, and
  assert no reconstruction: the conclusion is membership in the checked class `slice_determined`
  under G-only hypotheses that Stockmeyer's tournaments need not satisfy. The profile is a
  simple-graph degree; the `Trade` lemma uses one degree, not in/out degrees.
- **k-uniform hypergraphs, k ≥ 3.** `reext`, `T0Orb` and the triple enumeration use that a
  one-vertex extension is a vertex subset `N`; nothing transfers and nothing is claimed.
- **Infinite graphs.** Everything is on `Fin n`; `two_mem_ptd` is a finite fibrewise count
  (`Finset.card_eq_sum_card_fiberwise`) and fails for infinite classes.
- **n = 2.** `PosD` forces n ≥ 6 (derived: a cycle of the matching graph needs three moved
  orbits; not compiled). `PCat` holds for both K₂ and 2K₁ because the profile
  separates them; this is the dacard statement and does not touch the anchor. No statement here
  asserts reconstruction.
- **Vacuity / circularity.** All residuals are candidate Props with hypotheses `PosD` only; the
  consumers are conditional. `ClassPtd`, `T0Orb` are satisfiable (table of §2, script; not shown
  in Lean). `ResidualT0 → ResidualPC` is proved; the converse is not claimed.
- **Polarity.** No new side class: `ClassPtd ∧ T0Orb ⇒ PCat` is membership in a checked class.
- **Scope.** D leaf through `PosD`; the E twin is typed (`ResidualPCE`, `leafE_of_residualPCE`)
  and was screened only on half(6).

## 8. Files, commands, process notes

- Lean: `lean/Recon/Scratch/<R>/r77_pcpos.lean`; here `r77_pcpos.lean.txt`, `r77_add.lean.txt`,
  `r77_add2.lean.txt`, `gen.py.txt`, `compile.log`.
- Scripts and logs (repository root; `RV` = `notes/sketches/<R>/r75/rev`, `H` = this directory):
  `python3 H/pcpos_eval.py RV CE12 CE14 TW4 K10 A hz48 DS8 half6 --pos`;
  `python3 H/t0_eval.py CE12 CE14 K10 A DT93 half6 TW4 hz48 DS8`;
  `python3 H/orbp_lit.py RV CE12 … DS8`; `python3 H/fam_ce_rest.py RV N 40` for N = 8, 10, 12
  (`fam_ce.py` is the same scan without the per-member time limit);
  `python3 H/fam_sc.py RV 2 all`; `python3 H/dt.py RV 9 3 --screen`;
  `python3 H/dts.py RV 148 3 --screen`. `lit_check.py` is evaluator 2.
- Evaluator fidelity: evaluator 1 follows r74 `pin_probe.py` (ordered pairs, both forms) and
  uses `tools/search` canonical forms; its "PC+ holds" verdicts rely on the compiled reduction to
  triples. Evaluator 2 and `t0_eval.py` use networkx VF2 only.
- Process: to find the signatures of `census_A`, `census_F`, `extE`, `isoOn` I ran one read-only
  `grep` over two files in `lean/Recon/Checked/` through the shell instead of the Read tool; one
  read-only `git status --short` at the end. Nothing in a trusted path was written. No small-n
  search for the conjecture was run.
