# Round 77 review (red team, 2026-12-28)

Nothing here is checked. **[local]** = compiled by me with `lake env lean`, no gate. **evidence** =
script on explicit graphs. **derived** = paper argument. Both drafts recompiled: exit 0, no errors,
no `sorryAx`, axioms within `propext, Classical.choice, Quot.sound`. `r77_deck.lean` starts with
`r72rev_probe.lean` and `r77_pcpos.lean` with the first 1964 lines of `r75_det.lean`, byte for byte;
both archives equal the drafts.

## Verdict
No Lean mismatch, circularity or hidden hypothesis found. Three defects in the prose/scope:

- **F1 (missing comparison, DECK).** The handoff compares `WalkMoveFree` (WMF) only with W3 and T+.
  The relevant checked class is `walk_rigid_apex` (WR), already a negated conjunct of the leaf.
  Every positive-conjunct WMF graph I evaluated (CE12, DT, DTS, TW4, DS8) is in WR too, so the
  CE12 evidence shows no gain over the checked library. WMF is nevertheless not contained in WR (Q2).
- **F2 (overclaim, PCPOS §0, "PC+ depends only on the automorphisms of the ONE 2-card (`T0Orb`)").**
  Only `ClassPtd ∧ T0Orb → PCat` is compiled. The converse fails (evidence): CE12 at `(6,0)` and
  `(7,1)` has `ClassPtd`, not `T0Orb`, yet `PCat`. At `(6,0)` the bad trace `N = {1,4,7,8,11}` passes
  the profile and is not isomorphic to G, but the pointed counts at (0,6) are 0 against 2 and the
  2-card count is 2 against 4. The handoff's own table implies it (ClassPtd 98, both 96, PCat 132).
  `T0Orb` drops hypotheses (2), (3); it is a sufficient condition.
- **F3 (label, PCPOS §5).** "`ResidualT0` is strictly stronger than `ResidualPC`" is not
  established for the two closed Props; only the pairwise condition is strictly stronger (F2). §7
  of the same handoff correctly says the converse is not claimed.

## Q1. walk_move
Faithful. `ser A x y` is `Σ_k (A^k) x y X^k` over ℤ⟦X⟧; `Ns A x` is its row sum. Hypotheses: `3 ≤ n`,
card isomorphisms at ALL vertices with the identity matching, a card map at `t`, `w ≠ t`. All are
visible; no H1. `walk_move_all` transports a general matching by `K.comap σ`.
- Zero series cannot empty it: `R_tt` and `N_t` have constant term 1, so they are units.
- Meaning (derived; the equivalence was asserted at every triple in `rev/v3.py`): put
  `S = R_wt + R_tt (N_y − N_w) / N_t`. `WalkMove G t w y` iff `R_tt (R_yy − R_ww) = S² − R_wt²`,
  i.e. iff ONE value `S` for the unknown `R^K_yt` solves both eliminated equations. The elimination
  loses nothing for a single triple; it forgets that all moves at `t` form one bijection.
- Trivially true: `y = w`, `y = τ w`, and `y, w` similar (or walk- and closed-walk-equivalent) in
  `G − t`. The degree clause removes the first two. The third with different adjacency to `t` is
  what puts a vertex outside WMF. Regular graphs are in WMF vacuously. The class is not
  empty or tiny: it holds 1220 of the 1249 graphs with 3 ≤ n ≤ 7.
- `X²` coefficient: `D(1 − D − 2[t~w]) = 0`, `D = deg y − deg w`. Agrees with the handoff.

`walkMoveFree_reconstructible` is a correct [local] theorem; it is not the leaf and has no consumer.

## Q2. WMF against the checked classes (evidence)
Per vertex, WMF(t) and WR(t) are incomparable:
- WMF, not WR: DT(9,3) at t = 9, 10; DTS(148,3) at t = 0, 1 (the two-trade phantoms violate WR).
- WR, not WMF: graph6 `Fk_G_` at t = 1.

Per graph:

| Inclusion | Status |
|---|---|
| WMF ⊂ WR | fails: `IRCaCAGP?`, ``ILCg`?H@_`` (n = 10), `KlOgkTbMSwWo` (n = 12); no WR vertex |
| WMF ⊂ WR ∪ DWC1 ∪ walk_diag | fails: `KlOgkTbMSwWo` (kernel dimension 10, no H1 involution; hence not in WF either) |
| WMF ⊂ walk_diag | fails: regular and other graphs without H1, e.g. `B?` |
| walk_diag ⊂ WMF | fails: P4 (`Ck`) |
| DWC1 ⊂ WMF | fails: `EYWO` |
| WR ⊂ WMF | open: no separating graph met |

Three separators were rechecked with a second implementation (resolvent at 3n+4 points modulo two
primes; brute force over every δ for WR). In the atlas (3 ≤ n ≤ 7) the two classes coincide:
29 of 1249 graphs are in neither, 1220 in both. In about 71000 structured random graphs (n ≤ 14):
3 in WMF only, 0 in WR only, 1540 in neither. These counts are sampling facts, not inclusions. A = C19⁵ − v is in neither.

So `walkMoveFree_reconstructible` does not follow from WR, DWC1, walk_diag or WF. The first two
separators have H1 and lie in walk_diag; `KlOgkTbMSwWo` has no H1. No graph with the
positive conjuncts that is in WMF and outside WR is known. `KlOgkTbMSwWo` was not screened against
the other negated conjuncts. I agree with "not proposed".

## Q3. Restatements
- `iso_iff_comp_one`: correct equivalence (K ≅ G iff SOME system has a trivial composite, z ≠ w).
- `comp_trace_iff`: equivalence with "`f z` is an isomorphism" for the GIVEN system, not with G ≅ K;
  a system on an isomorphic pair may have only exotic composites. The §4 table's "for some system"
  is the right reading; §0 item 1 is loose.
- `comp_exotic`: one direction (contrapositive), correctly stated at both deleted vertices.
- `odd_still_iff`: correct equivalence, under `Hypomorphic G (reattach …)`; only its right side is
  G-only. No oddness used, as the docstring says.
- `oddSplitTarget_iff_walk`, `mirrorSplitTarget_iff_walk`: correct equivalences. The backward
  direction derives the extra hypothesis from a failed split through `odd_iso_iff` / `mirror_iso_iff`.
  No progress on either target, and labelled so.

## Q4. PCPOS residuals
- `PosD` holds only C0, C1, C2, C15, C16. C11 is absent; it enters only in
  `coreD_empty_of_residualPC` through `c11_of_coreD`.
- Polarity right: residual ⇒ core empty ⇒ leaf statement. No residual uses the leaf or its parent.
  `leaf_core_D` ties `CoreD` to the frozen statement in the kernel. All consumers are conditional.
- The residuals are stronger than the leaf needs (they empty the class), as the handoff says.
- `pcat_of_t0` is faithful: `ptdSet G G v u` pairs `r` with `v` and `s` with `u`, and both
  clauses of `T0Orb` match the two cases of `ClassPtd`. One-directional: F2.
- `two_mem_ptd`: the fibre count is sound; no H1.

## Q5. Witnesses (own evaluator, exact fractions + VF2; `rev/ev.py`, `rev/pcat.py`)
| | DT(9,3) | DTS(148,3) |
|---|---|---|
| n, m | 15, 55 | 15, 56 |
| connected, co-connected, both diameters ≤ 2 | yes | yes |
| H1 involutions; walk/degree kernel dimension | 1; 3 | 1; 5 |
| matching graph has a cycle | yes | yes |
| pair | (9,10) | (0,1) |
| profile equal; K ≅ G | yes; no | yes; no |
| pointed counts K = G on the class | 1 = 1, 1 = 1 | 2 = 2, 2 = 2 |
| 2-card count K, G | 2, 2 | 2, 2 |

Both positive-conjunct claims and both pair-level failures of `PCat` are confirmed. I did not redo
the other 208 pairs. Both graphs lie in PC+ (per the handoff), WR and walk_diag: no bearing on the leaf.

## Suggested corrections
1. DECK: add the WR comparison and the separators; say CE12 is in WR.
2. PCPOS: replace "depends only on" by "follows from" (§0, and the T0 section comment in the draft).
3. PCPOS §5: "strictly stronger" → "implies `ResidualPC`; converse unknown".

Scripts: `r77/rev/` (`cls.py` and `pt.py` classes, `sep.py` sampling, `v3.py` second check, `t0.py` F2).
