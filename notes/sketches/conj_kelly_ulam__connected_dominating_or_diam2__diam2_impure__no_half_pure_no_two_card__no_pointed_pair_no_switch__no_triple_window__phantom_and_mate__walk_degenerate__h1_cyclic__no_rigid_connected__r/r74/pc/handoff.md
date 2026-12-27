# r74 / PCPLUS: does H1 force PC+ at some pair? (thinker handoff, 2026-12-27)

Status: **nothing here is checked or submitted.** Tags: **[checked]** = record on main;
**[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round; **derived** = my
paper argument, unreviewed; **evidence** = script on explicit archived graphs. No gate, desk write,
git or borg message; no tracked file edited. `<R>` = this step; leaf = `<R>__x__rest__r__r__r__r`.

## 0. Verdict

- **`pcplus_of_h1` is not proved. Blocked, with an exact residual.** The leaf is not shown empty.
- **What compiles [local]:** the PC+ clause at a pair is reduced *exactly* (an equivalence under
  H1) to one-vertex extensions of `G - u` with exact card multiplicities (`pcat_iff_pin`); those
  extensions *are* 2-card isomorphisms `ψ : G − {u,p} ≅ G − {v,q}` (`phantom_two_card`); and, with
  no H1 at all, **a pair of degree-associated cards that determines G gives PC+**
  (`pcat_of_det`). Hence **C11 forces degree-associated reconstruction number ≥ 3**
  (`no_det_of_c11`) and **an exotic 2-card isomorphism at every ordered pair** (`exotic_of_c11`).
  The surviving phantom is typed in `phantom_of_c11`: under H1, a leaf member has at *every* pair
  a one-vertex extension K ≇ G of `G − u` with G's degree / neighbour-degree-sum profile, realised
  by a 2-card isomorphism `ψ : G − {u,p} ≅ G − {v,q}` with `N_K(u) ∖ {p} = ψ⁻¹(N(q))`.
- **Exact blocker (fully quantified, G-only, statement compiles as the hypothesis of
  `leaf_empty_of_det`):**
  `∀ (n : ℕ) (G : SimpleGraph (Fin n)), CoreD n G → ∃ u v : Fin n, u ≠ v ∧ TwoCardDet G u v`
  ("every D2 ∧ H1-cyclic leaf member has drn ≤ 2"). Its 2-card core is `TwoCardTame` (§2). Neither
  is known true; the missing tool is the same as r73 M3: H1 controls 1-card isomorphisms (PS) and
  says nothing about 2-card isomorphisms.
- **Which pair pins K (evidence, §3):** in the walk-generic witnesses W2 and W6 *every non-swap
  pair* is `TwoCardTame` (K = G literally); swap pairs `(u, τu)` are never `TwoCardDet` (twin and
  orbit-flip phantoms) and are pinned only by the degree profile (Σ deg²). In A = C19⁵ − v no pair
  is tame, 112 of 153 are `TwoCardDet`, all 153 are PC+.

## 1. Lean artifact

File `lean/Recon/Scratch/<R>/r74_pcplus.lean` (1157 lines) = `r73_leaf.lean` verbatim + one more
[checked] import (`…__slice_determined`, for `census_F`) + `pc_body.lean.txt` (this directory).
Generator `gen.py.txt`; archive `r74_pcplus.lean.txt`. Imports: `Mathlib`, [checked]
`…__walk_degree_corank_one` (which imports [checked] `…__pointed_pair_symmetric`: `extE`, `isoOn`,
`ptd_iff`, `ne_iff`, `pairEquiv`, `census_A`, `deg_extE`, `ncard_sum`), [checked]
`…__slice_determined`, and the trusted statement modules of the D and E leaves.

```
python3 notes/sketches/<R>/r74/pc/gen.py.txt
cd lean && borg schedule run --label r74pc -- lake env lean Recon/Scratch/<R>/r74_pcplus.lean
exit 0, 0 errors, 0 sorry; 19 `#print axioms` lines, all ⊆ [propext, Classical.choice, Quot.sound]
```
(`compile.log`; deprecation warnings only, all in the r73 part.) **Whole proofs compile.**

Definitions (all on `Fin n`; `PCprofile`, `ptdSet`, `PCpointed`, `twoSet`, `PCat` are verbatim cuts
of the C11 text; `c11_of_coreD/E` typecheck `C11` against the tenth conjunct of `CoreD/E` by
projection, and `leaf_core_D/E` [local, r73] tie `Core` to the real statement):

- `PCat G u v` — the PC+ body at `(u, v)`. `C11 n G := ¬ ∃ u v, u ≠ v ∧ PCat G u v`.
- `Pin G τ u v := ∀ K, (∀ a b, a ≠ u → b ≠ u → (K.Adj a b ↔ G.Adj a b)) → PCprofile G K →
  (∀ r s, r ≠ s → Nonempty (G − {r,s} ≃g G − {u,v}) → {p | Nonempty (K − p ≃g G − r)}.ncard =
  ({r, τ r} : Set _).ncard) → (twoSet K G u v).ncard = (twoSet G G u v).ncard → Nonempty (G ≃g K)`.
- `TwoCardDet G u v := ∀ K, (K agrees with G off u) → (K.neighborSet u).ncard =
  (G.neighborSet u).ncard → (∃ p, p ≠ u ∧ Nonempty (K − p ≃g G − v)) → Nonempty (G ≃g K)`.
  Up to relabelling, K ranges over the graphs sharing the dacards `(G − u, deg u)`, `(G − v, deg v)`
  at distinct vertices; `∃ u ≠ v, TwoCardDet G u v` ⟺ drn(G) ≤ 2 (derived; for n ≥ 2).
- `TwoCardTame G u v := ∀ p q, p ≠ u → q ≠ v → ∀ ψ : G.induce {u,p}ᶜ ≃g G.induce {v,q}ᶜ,
  ∀ x, G.Adj q (ψ x).1 ↔ G.Adj u x.1`.

| Declaration [local] | Statement |
|---|---|
| `ptd_prod` | pointed count of `(G − r, s)` in `H` = `#{p \| H − p ≅ G − r}` · `#(Aut(G − r)-orbit of s)` |
| `ptd_iff_mult` | for `r ≠ s`: pointed counts of `H` and `G` agree ⟺ multiplicities of the card type `G − r` agree |
| `h1_card_class` | τ an involutive automorphism with `H1w G τ` ⇒ `{p \| G − p ≅ G − r} = {r, τ r}` |
| `relabel`, `profile_iso`, `iso_cards` | a graph with a card ≅ `G − u` is isomorphic to a one-vertex extension of `G − u`; hypothesis (1) is iso-invariant ((2), (3) by [checked] `census_A`, `census_F`) |
| **`pcat_iff_pin`** | H1 ⇒ (`PCat G u v ↔ Pin G τ u v`) for `u ≠ v` |
| **`phantom_two_card`** | K agrees with G off u, `p ≠ u`, `e : K − p ≃g G − v` ⇒ `∃ q ≠ v, ∃ ψ : G − {u,p} ≃g G − {v,q}, ∀ x, G.Adj q (ψ x) ↔ K.Adj u x` |
| `deg_u_of_profile` | K agrees with G off u and has G's degree multiset ⇒ `deg_K u = deg_G u` |
| `det_of_tame` | `TwoCardTame G u v → TwoCardDet G u v` (K = G; no H1) |
| **`pcat_of_det`** | `u ≠ v → TwoCardDet G u v → PCat G u v` (**no H1, every graph**) |
| **`no_det_of_c11`** | `C11 n G → ∀ u v, u ≠ v → ¬ TwoCardDet G u v` |
| **`exotic_of_c11`** | `C11 n G → ∀ u v, u ≠ v → ∃ p q, p ≠ u ∧ q ≠ v ∧ ∃ ψ : G − {u,p} ≃g G − {v,q}, ∃ x, ¬ (G.Adj q (ψ x) ↔ G.Adj u x)` |
| **`phantom_of_c11`** | H1 ∧ `C11 n G` ⇒ for every `u ≠ v`: `∃ K`, K agrees with G off u ∧ `PCprofile G K` ∧ `deg_K u = deg_G u` ∧ (card multiplicities `= \|{r, τ r}\|` on the 2-card class) ∧ (2-card count) ∧ `¬ Nonempty (G ≃g K)` ∧ `∃ p q, p ≠ u ∧ q ≠ v ∧ ∃ ψ : G − {u,p} ≃g G − {v,q}, ∀ x, G.Adj q (ψ x) ↔ K.Adj u x` |
| `leaf_empty_of_pin(_E)`, `leaf_empty_of_det(_E)`, `leaf_empty_of_tame` | consumers: (a pinned / drn / tame pair in every `Core` member) → `∀ n G, Core n G → False` |
| `S_leaf_D_of_pin` | the same hypothesis → the frozen D leaf statement. **Conditional; not a closure.** |

`pcat_iff_pin` is an equivalence, so `Pin` neither weakens nor strengthens PC+; it only removes
the quantifier over arbitrary K and the pointed-count bookkeeping. `leaf_empty_of_*` have open
hypotheses; they show the consumer and are not submissions.

## 2. What a phantom is (derived from the compiled lemmas; one line each)

Fix `u ≠ v`, `X = G − u`, `N₀ = N(u)`. A K meeting the PC+ hypotheses is WLOG `X + u∼N`, `|N| = deg u`
(`relabel`, `deg_u_of_profile`), has exactly `|{v, τv}|` cards ≅ `G − v`, one at some `p ≠ u`
(`ptd_iff_mult`, `h1_card_class`), so it is a triple `(p, q, ψ)`, `ψ : G − {u,p} ≅ G − {v,q}`,
`N ∖ {p} = ψ⁻¹(N(q))` (`phantom_two_card`). K ≅ G iff `N ∈ Aut(X)·N₀` (derived, via PS).
- Always present: the identity `(v, u, id)` and the mate `(τv, τu, τ)`; both give `N = N₀`.
- **Swap pair `v = τu` (derived).** The triples with `p = τu`, `q = u` are the ψ ∈ Aut(M),
  `M = G − {u,τu}` (ψ = id gives G; the mate has `p = u` and is excluded). Aut(M) contains τ|M
  and every flip τ_S of a union S of components of MG − orbit(u). ψ = τ|M gives the *twin
  phantom* (u made a twin of τu), so if no τ-orbit of G is a twin pair, **no swap pair is
  `TwoCardDet`** (a twin pair of K would be a τ-orbit of G by PS). A flip phantom moves one unit
  of degree from s to τs for every flipped orbit that is MG-adjacent to u, so Σ deg² rises by 2
  per such orbit and hypothesis (1) rejects it. Other ψ ∈ Aut(M), and triples with `p ≠ τu`
  (a pair p, q' card-similar inside `G − u`), are not controlled.
- **Non-swap pair.** A phantom needs an automorphism of `G − {u,v}` (or of `G − {u,τv}`) moving
  the trace of N(u), or a third copy `G − {u,p} ≅ G − {v,q}`. This is `¬TwoCardTame`.

## 3. Evidence (`pin_probe.py`; logs `pin_probe_{small,W2_A,W6}.log`; explicit graphs only)

The script enumerates the triples `(p, q, ψ)` (no subset enumeration) and reproduces the r59
`audit_pcplus.log` verdicts (G9 36/36, G10 45/45, W1 65/66 with the phantom at (8,9)).

| graph (n) | pairs | `TwoCardTame` | `TwoCardDet` (no raw phantom) | no phantom after profile | PC+ |
|---|---|---|---|---|---|
| G9 (9, diam 3) | 36 | 30 | 30 | 36 | 36 |
| G10 (10) | 45 | 12 | 36 | 45 | 45 |
| W1 (12, diam 7) | 66 | 8 | 32 | 65 | 65 |
| W2 (19, D2 ∧ H1-cyclic) | 171 | 163 | 163 | 171 | 171 |
| A = C19⁵ − v (18, D2 ∧ H1-cyclic) | 153 | 0 | 112 | 153 | 153 |
| W6 (30, D2 ∧ H1-cyclic) | 435 | 422 | 422 | 435 | 435 |

W2: the 8 failures of `TwoCardDet` are exactly the 8 swap pairs; W6: exactly the 13 swap pairs. On
every D2 ∧ H1 graph tried, the profile alone (hypothesis (1)) removes every two-card phantom; the
multiplicity and 2-card-count hypotheses are never reached (they do not rescue W1 at (8,9)). Calibration only, not a result.
**A shows `TwoCardTame` cannot follow from C0–C2, C15, C16 alone**; `TwoCardDet` and `Pin` survive A.

## 4. Why the direct proof stops (exact obstruction)

H1 is a statement about the walk vectors of G. A phantom K = X + u∼N shares two (or four) cards
with G, not the deck, so neither `φ(K) = φ(G)` nor `W_K = W_G` is available. For a phantom given by
ψ ∈ Aut(M), `M = G − {u,v}`, `A = N(u) ∩ M`, `B = N(v) ∩ M`: the two-vertex Schur complement of K
over M differs from G's only in the cross term `1_B (1 − tA_M)⁻¹ 1_{ψ⁻¹A}`, and hypothesis (1)
constrains only its low coefficients (through the walk totals of length ≤ 4). At a swap pair the
Schur complement of K is symmetric in u, τu, so PS applied to K (`K − u ≅ K − τu`) holds
automatically and gives nothing (derived). So PC+ at a pair is decided by which 2-card
isomorphisms exist, and no compiled or checked lemma restricts them under H1.

Next obligation (one, fully quantified; statement only, compiles as a hypothesis):
`∀ (n : ℕ) (G : SimpleGraph (Fin n)), CoreD n G → ∃ u v : Fin n, u ≠ v ∧ TwoCardDet G u v`.
Weaker and exact alternative: the hypothesis of `leaf_empty_of_pin`. A proof must be a 2-card
analogue of PS (r73 M3): from `ψ : G − {u,p} ≅ G − {v,q}` and H1 derive `{v,q} ∈ {{u,p}, {τu,τp}}`
and that ψ preserves the trace of N(u), at one well-chosen non-swap pair.
Literature handle: drn (Barrus–West, Discrete Math. 310 (2010) 2600–2612; definition and
"drn = 2 for almost all graphs" from the abstract as quoted in
`notes/literature/r35_repeated_card_sources.md` B4; complement invariance and caterpillars via
Asciak, arXiv:1608.01158 §1; the vertex-transitive lower bound is UNVERIFIED). By `no_det_of_c11`
a leaf member is an H1 graph (no pseudo-similar vertices [local, r73]; Aut(G) preserves every
τ-orbit, derived) with drn ≥ 3.

## 5. Trap list

- **Tournaments / digraphs.** `pcat_iff_pin` uses `card_iso_orbit` (PS), which needs a symmetric
  adjacency matrix. `deg_u_of_profile` counts each edge twice. `pcat_of_det`, `det_of_tame`,
  `ptd_prod`, `phantom_two_card` are relabelling and counting facts and assert no reconstruction:
  they are conditional on a determining pair, which Stockmeyer's tournaments do not have.
- **k-uniform hypergraphs, k ≥ 3.** `phantom_two_card` uses that a one-vertex extension of `G − u`
  is a vertex subset N; for k ≥ 3 it is a set of (k−1)-sets and the 2-card form fails. Not claimed.
- **Infinite graphs.** Everything is on `Fin n`; `ptd_iff_mult` cancels a finite positive orbit
  size and `pcat_of_det` uses `ncard` positivity.
- **n = 2.** Nothing asserts reconstruction. `TwoCardDet` carries the degree of the deleted vertex,
  so K₂ and 2K₁ are told apart (dacards); no conflict with the anchor. `Core` needs n ≥ 6 (C16).
- **Vacuity / circularity.** `pcat_iff_pin` is an equivalence. `TwoCardDet`, `TwoCardTame` are
  satisfiable (evidence §3; not shown in Lean). `leaf_empty_of_*` and `S_leaf_D_of_pin` take the
  open blocker as a hypothesis and must not be read as closures. `no_det_of_c11` and
  `exotic_of_c11` are unconditional consequences of C11.

## 6. Files

`handoff.md`, `pc_body.lean.txt`, `gen.py.txt`, `r74_pcplus.lean.txt`, `compile.log`,
`pin_probe.py`, `pin_probe_small.log`, `pin_probe_W2_A.log`, `pin_probe_W6.log`.
Probe: `python3 notes/sketches/<R>/r74/pc/pin_probe.py W2 A W6` (seconds).
