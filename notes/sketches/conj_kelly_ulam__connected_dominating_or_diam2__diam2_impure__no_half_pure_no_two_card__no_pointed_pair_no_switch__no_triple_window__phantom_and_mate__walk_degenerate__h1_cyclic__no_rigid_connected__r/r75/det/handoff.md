# r75 / DET: does the leaf core force a `drn`-pair? (thinker handoff, 2026-12-27)

Status: **nothing here is checked or submitted.** Tags: **[checked]** = record on main;
**[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round; **derived** = my
paper argument, unreviewed; **evidence** = script on explicit archived graphs. No gate, desk write,
git or borg message; no tracked file edited. `<R>` = this step; leaf = `<R>__x__rest__r__r__r__r`.
Vocabulary of `r74/pc/handoff.md` (`TwoCardDet`, `TwoCardTame`, `PCat`, `Pin`, `C11`, `CoreD`).

## 0. Verdict

- **Target not obtained. Blocked, with an exact residual; no gate-shaped file was written.**
  `∀ n G, CoreD n G → ∃ u v, u ≠ v ∧ TwoCardDet G u v` is neither proved nor refuted.
- **What compiles [local]:**
  1. The residual is now **G-only, with no quantified graph `K`**, and it is **exact under H1**:
     `det_iff_orb : TwoCardDet G u v ↔ TwoCardOrb G u v` (H1 used only for `→`).
  2. A **strictly weaker residual that still empties the leaf**: keep hypothesis (1) of PC+ (the
     degree / neighbour-degree-sum profile). `TwoCardOrbP → TwoCardDetP → PCat` needs no H1
     (`detP_of_orbP`, `pcat_of_detP`), consumer `leaf_empty_of_orbP(_E)`. Under H1
     `detP_iff_orbP` is again an equivalence.
  3. Idea (b) in full: `sumsq_balance`, `sumsq_reject`, `profile_reject_perm`,
     `aut_triple_reject`, `twin_phantom_reject`, and the sharper `phantom_deg_swap`.
  4. A stronger unconditional fact about leaf members: `leaf_phantom_Gonly` (§1).
- **Ideas (a) and (c) fail as stated; explicit witnesses (evidence, §2).** H1's walk separation
  of τ-orbits does not pass to cards (A − 0), and a phantom can come from a 2-card isomorphism
  between four distinct vertices with no common card (K10 at (13, 14)).
- **Why it stops (derived).** H1 gives ℤ-linear independence of walk vectors of G. Walk vectors of
  a card are `w_x − (R_xu / R_uu) w_u`, a ℤ⟦t⟧-combination, and any two power series are
  ℤ⟦t⟧-dependent. No compiled or checked lemma restricts 2-card isomorphisms under H1 beyond
  `twoCardSchur` (r74), which K10 shows does not control orbits. The residual asks for
  reconstruction of every core member from two cards plus the profile, which is more than
  reconstructibility of the class.

## 1. Lean artifact

File `lean/Recon/Scratch/<R>/r75_det.lean` (2013 lines) = `r74_pcplus.lean` verbatim up to
`end R74` + `det_body.lean.txt` (828 lines, this directory) + the `#print axioms` block.
Generator `gen.py.txt`; archive `r75_det.lean.txt`. Imports: those of `r74_pcplus.lean`
(`Mathlib`, [checked] `…__walk_degree_corank_one`, [checked] `…__slice_determined`, the two trusted
leaf statement modules). Checked helpers used by the new part: `extE`, `extE_a`, `extE_ne`,
`extE_adj`, `isoOn`, `deg_extE`, `ncard_sum`, `census_A` ([checked] `pointed_pair_symmetric`).

```
python3 notes/sketches/<R>/r75/det/gen.py.txt
cd lean && borg schedule run --label r75d -- lake env lean Recon/Scratch/<R>/r75_det.lean
exit 0, 0 errors, 0 sorry; 46 `#print axioms` lines, all ⊆ [propext, Classical.choice, Quot.sound]
```
(`compile.log`; deprecation warnings only.) **Whole proofs compile.** Iteration used a private
`.olean` of `r74_pcplus.lean` under a private module root on `LEAN_PATH` (3 s per compile); the
P6 symlinks into `Checked/`, `Statements/` were blocked by `protect.py` and dropped, they are not
needed because `lake env` already supplies those modules.

New definitions (all on `Fin n`):

- `reext G u N` := `(G − u) + (u ∼ N)` (`SimpleGraph.fromRel`); `reext_off`, `reext_u`,
  `reext_nbr`, `eq_reext` (a `K` agreeing with `G` off `u` is `reext G u (K.neighborSet u)`).
- `TwoCardOrb G u v := ∀ p q, p ≠ u → q ≠ v → ∀ ψ : G.induce {u,p}ᶜ ≃g G.induce {v,q}ᶜ,
  ∀ N : Set (Fin n), u ∉ N → N.ncard = (G.neighborSet u).ncard →
  (∀ x : {u,p}ᶜ, G.Adj q (ψ x).1 ↔ x.1 ∈ N) →
  ∃ φ : G.induce {u}ᶜ ≃g G.induce {u}ᶜ, ∀ x : {u}ᶜ, G.Adj u (φ x).1 ↔ x.1 ∈ N`.
- `TwoCardOrbP G u v` := the same with `N.ncard = …` replaced by `PCprofile G (reext G u N)`.
- `TwoCardDetP G u v` := `TwoCardDet` with `deg_K u = deg_G u` replaced by `PCprofile G K`.
- `adjI K u x : ℤ`, `degI K x : ℤ` (indicator of adjacency to `u`, degree).

| Declaration [local] | Statement |
|---|---|
| `ext_two` | a bijection `{u,p}ᶜ ≃ {v,q}ᶜ` (`u ≠ p`) extends to a permutation with `u ↦ q`, `p ↦ v` |
| **`card_of_triple`** | converse of `phantom_two_card`: K agrees with G off u, `p ≠ u`, `ψ : G − {u,p} ≃g G − {v,q}` with `G.Adj q (ψ x) ↔ K.Adj u x` ⇒ `Nonempty (K − p ≃g G − v)` |
| `iso_of_orbit` | `φ ∈ Aut(G − u)` with `G.Adj u (φ x) ↔ K.Adj u x` ⇒ `G ≅ K` (no H1) |
| `orbit_of_iso` | H1, τ an automorphism, K agrees with G off u, `G ≅ K` ⇒ such a `φ` exists (`card_iso_orbit` normalises the isomorphism to fix `u`) |
| `det_of_orb`, `orb_of_det`, **`det_iff_orb`** | `TwoCardOrb → TwoCardDet` (no H1); converse and equivalence under H1 |
| `deg_shift`, `profile_stat` | off `u`, `deg_K x = deg_G x + (adjI K u x − adjI G u x)`; a profile bijection transports every degree statistic `Σ F(deg)` |
| **`sumsq_balance`** | K agrees off u, `deg_K u = deg_G u`, `Σ deg_K² = Σ deg_G²` ⇒ `2 Σ_x (adjI K u x − adjI G u x) · deg_G x + Σ_x (adjI K u x − adjI G u x)² = 0` |
| **`sumsq_reject`** | the same hypotheses and `Σ_{N_G(u)} deg_G ≤ Σ_{N_K(u)} deg_G` ⇒ `K = G` |
| `profile_reject_perm` | profile, `N_K(u) = σ(N_G(u))` for a permutation σ preserving `G`-degrees on `N_G(u)` ⇒ `K = G` |
| **`aut_triple_reject`** | profile, `ψ` a bijection of `V ∖ {u,v}` preserving `G`-degrees with `G.Adj u (ψ x) ↔ K.Adj u x` ⇒ `K = G` (the status of `v` is forced by `deg u`) |
| `twin_phantom_reject` | swap pair `(u, τ u)`, `τ u ≠ u`: a K that makes `u` a twin of `τ u` off the pair and has the profile is `G` |
| **`phantom_deg_swap`** | K agrees off u, profile, `K ≠ G` ⇒ `∃ y y', G.Adj u y ∧ ¬K.Adj u y ∧ ¬G.Adj u y' ∧ K.Adj u y' ∧ deg_G y = deg_G y' + 1` |
| `detP_of_det`, **`pcat_of_detP`** | `TwoCardDet → TwoCardDetP`; `u ≠ v → TwoCardDetP G u v → PCat G u v` (no H1, every graph) |
| `detP_of_orbP`, `orbP_of_detP`, **`detP_iff_orbP`**, `orbP_of_orb` | as for `Det/Orb`; `TwoCardOrb → TwoCardOrbP` |
| `no_detP_of_c11`, `no_orbP_of_c11` | `C11 n G → ∀ u ≠ v, ¬TwoCardDetP G u v`, `¬TwoCardOrbP G u v` (no H1) |
| **`leaf_phantom_Gonly`** | `C11 n G`, `u ≠ v` ⇒ `∃ p q ψ N`, `p ≠ u`, `q ≠ v`, `ψ : G − {u,p} ≃g G − {v,q}`, `u ∉ N`, `PCprofile G (reext G u N)`, `N ∖ {p} = ψ⁻¹(N(q))` on `{u,p}ᶜ`, **no automorphism of `G − u` carries `N` onto `N(u)`**, and `N` trades a neighbour `y` of `u` for a non-neighbour `y'` with `deg y = deg y' + 1` |
| `leaf_empty_of_orbP`, `leaf_empty_of_orbP_E` | consumers: (a `TwoCardOrbP` pair in every `CoreD` / `CoreE` member) → the class is empty. **Conditional; not a closure.** |

`leaf_phantom_Gonly` supersedes `exotic_of_c11` and the two-card part of `phantom_of_c11`: it
needs no H1, names no graph `K`, and adds the orbit and degree-swap clauses.

## 2. The three ideas

**(b) `Σ deg²` — compiled.** Derived reading: `Σ deg²` counts cherries, so for a re-extension it
says `Σ_{x ∈ N'} deg_{G−u}(x) = Σ_{x ∈ N} deg_{G−u}(x)`; the degree multiset says more: `N'` and
`N(u)` have the same distribution of card degrees `deg_{G−u}` (equivalently, gainers of degree
`j` pair off with losers of degree `j + 1`; `phantom_deg_swap` compiles the first such pair). For
an automorphism-type triple `ψ ∈ Aut(G − {u,v})` the `Σ deg²` condition is
`|ψ⁻¹A ∩ B| = |A ∩ B|` (`A`, `B` the traces of `N(u)`, `N(v)`). `aut_triple_reject` covers the
twin phantom and every orbit flip at a swap pair, since those `ψ` are restrictions of
`G`-degree-preserving permutations. It does not cover a `ψ ∈ Aut(G − {u,v})` that changes
`[x ∼ u] + [x ∼ v]`.

**(a) walk separation inside cards — fails as stated (evidence, `ps_cards.log`).** In
A = C19⁵ − v (D2, H1, cyclic MG, `|Aut| = 2`, no τ-fixed vertex) the card `A − 0` has an
automorphism σ with `σ(1) = 17` while `τ(1) = 16`: 1 and 17 are walk-equal in the card and lie in
different τ-orbits (their walk vectors differ in A). So "v walk-separated from all others in
`G − u`" is not a consequence of H1. What does compile from the idea is only the reduction of
`TwoCardDet` to triples (`det_iff_orb`); forcing `(p, q) ∈ {(v, u), (τ v, τ u)}` is open.

**(c) exotic ψ ⇒ pseudo-similar pair — fails as stated (evidence).** Classify a triple
`(p, q, ψ)` as T0 `(p,q) = (v,u)`, T1 `q = u`, T2 `p = v`, T3 neither. T1 and T2 give two
isomorphic cards of the card `G − u` (resp. `G − v`), but cards are not H1, so
`card_iso_orbit` does not apply; and on K10, half(6), A, W2 every such pair is *similar* in the
card (0 pseudo-similar pairs), so no contradiction is available. T3 has no common card at all:
K10 at `(u, v) = (13, 14)` has the phantom from `(p, q) = (15, 12)`, four τ-fixed vertices of
the broken Klein symmetry, and it survives the profile (`TwoCardDetP` fails there; PC+ still
holds through the multiplicity / 2-card-count hypotheses: `k10_pair.log`, prof = 1, full = 0).

**Swap pairs (derived, explains "swap pairs fail").** At `v = τ u` the mate `(p, τ p, τ)` is a
triple for *every* `p ≠ u`: `K` = `G − u` plus a clone of `p`. So `TwoCardDet` fails at a swap
pair whenever some degree-compatible clone is not `≅ G`; the twin phantom is `p = τ u`.

## 3. Evidence (`det_probe.py`, `det_probe.log`; ordered pairs; explicit graphs only)

The script enumerates triples (no subset enumeration). `Det` = no K ≇ G; the last three columns
count pairs with no phantom left after the stated part of hypothesis (1). Under H1 the last
column is the number of `TwoCardOrbP` pairs.

| graph (n) | ordered pairs | same orbit | `TwoCardDet` | after Σdeg² | after degree multiset | after profile (`TwoCardDetP`) |
|---|---|---|---|---|---|---|
| half(6) (12, E line) | 132 | 12 | 56 | 126 | 128 | 132 |
| K10 (16) | 240 | 12 | 222 | 236 | 238 | 238 |
| A = C19⁵ − v (18) | 306 | 18 | 224 | 292 | 292 | 306 |
| W2 (19) | 342 | 16 | 326 | 340 | 342 | 342 |
| hz(4, 8) (20) | 380 | 18 | 330 | 376 | 378 | 380 |

No same-orbit pair is `TwoCardDet` on any of them. Raw phantoms by triple type (a phantom is
counted once per type realising it): W2 T0 16, T3 76 (all at swap pairs); K10 T0 24, T3 60, of
which 2 survive the profile; A T0 60, T1 56, T2 56, T3 340; half(6) 62 / 26 / 28 / 110;
hz(4,8) 42 / 12 / 12 / 234. Calibration only: none of these graphs is a leaf member.

## 4. Next obligation (one, fully quantified; statement compiles as a hypothesis)

```
∀ (n : ℕ) (G : SimpleGraph (Fin n)), CoreD n G → ∃ u v : Fin n, u ≠ v ∧ TwoCardOrbP G u v
```
(hypothesis of `leaf_empty_of_orbP`; implied by the r74 residual via `orb_of_det`, `orbP_of_orb`
under H1, and by `leaf_empty_of_tame`'s hypothesis). It is G-only: for one pair, every 2-card
isomorphism `G − {u,p} ≅ G − {v,q}` whose pulled-back trace completes to a profile-compatible
`N` must have `N ∈ Aut(G − u) · N(u)`.

Not known true. A proof needs one of: (i) a pair at which H1 controls T0 (automorphisms of
`G − {u,v}`) and excludes T1–T3, or (ii) use of the other conjuncts. For (ii) note that, on my
reading of their texts (not re-audited), the last `CoreD` conjunct (a negated class of the
`TwoCardTame` shape with degree windows) and C4 (negated `two_card`) say that exotic 2-card
isomorphisms exist at every pair, so they cannot supply rigidity. A refutation of the positive-conjunct form needs one explicit D2 ∧ H1 ∧ cyclic-MG
graph with a profile phantom outside the orbit at *every* ordered pair; K10 has it at 2 of 240.
Do not pursue: walk separation inside cards from H1 (§2 (a)); a "walk-generic pair" residual
(A has no tame pair).

## 5. Trap list

- **Tournaments / digraphs.** `orbit_of_iso` (hence `det_iff_orb`, `detP_iff_orbP` in the `→`
  direction) uses `card_iso_orbit`, i.e. PS, which needs a symmetric adjacency matrix.
  `deg_shift` and `sumsq_*` use that changing `N(u)` changes `deg x` by the adjacency to `u`
  (one degree, not in/out) and `ncard_sum`. Nothing asserts reconstruction: every consumer is
  conditional on an `OrbP` pair, which Stockmeyer's tournaments need not have.
- **k-uniform hypergraphs, k ≥ 3.** `reext`, `card_of_triple` and `TwoCardOrb` use that a
  one-vertex extension is a vertex subset `N`; for k ≥ 3 the link of `u` is a (k−1)-graph and
  the triple form is false. Not claimed.
- **Infinite graphs.** Everything is on `Fin n`: `ext_two` uses `Equiv.extendSubtype` (finite),
  `phantom_deg_swap` a minimum over a finite set and finite sums.
- **n = 2.** `TwoCardOrb` holds for both K₂ and 2K₁ (the deleted vertex carries its degree, so
  `N` is forced); this is the dacard statement and does not contradict the anchor, which is
  about decks without degrees. `CoreD` needs n ≥ 6. No statement asserts reconstruction.
- **Vacuity / circularity.** `TwoCardOrbP` is satisfiable (§3, script; not shown in Lean).
  `det_iff_orb`, `detP_iff_orbP` are equivalences, so the residual is restated, not weakened;
  `TwoCardOrbP` is weaker than `TwoCardOrb` only by keeping a hypothesis PC+ already has.
  `leaf_empty_of_orbP(_E)` take the open residual as a hypothesis and are not closures.
- **Polarity.** `TwoCardOrbP ⇒ PCat` is membership in the checked class `slice_determined`; no
  new side class is proposed.

## 6. Files

`handoff.md`, `det_body.lean.txt`, `gen.py.txt`, `r75_det.lean.txt`, `compile.log`,
`det_probe.py`, `det_probe.log`, `ps_cards.py`, `ps_cards.log`, `k10_pair.py`, `k10_pair.log`.
Probes (seconds): `python3 notes/sketches/<R>/r75/det/det_probe.py half6 K10 A W2 hz48`,
`python3 notes/sketches/<R>/r75/det/ps_cards.py K10 half6 A W2`.
