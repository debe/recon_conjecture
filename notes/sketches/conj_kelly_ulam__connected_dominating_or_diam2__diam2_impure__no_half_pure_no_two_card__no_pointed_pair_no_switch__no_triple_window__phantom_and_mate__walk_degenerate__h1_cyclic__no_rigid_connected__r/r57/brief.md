# Round 57 brief: the walk-blind remainder `…__rest__r__r`

Shared brief for round-57 thinkers. Nothing here is a result. The round-55 brief
(`../r55/brief.md`) still applies (rules, filters, sorting rule: **transport, not separation**).

## Target

After round 56 the open H1-cyclic leaves are (D and E lines)

- `conj_kelly_ulam__…__h1_cyclic__no_rigid_connected__r__x__rest__r__r`
- `conj_kelly_ulam__…__dominating_edge_impure__…__h1_cyclic__no_rgd_conn__r__x__rest__r__r`

Statement: the old leaf body ∧ ¬(∃ τ, H1 G τ ∧ WDCond G τ). Concretely, for the (unique) H1
involution τ there is a **non-cut** Q ⊆ E(M_τ) whose Q-negated signed matrix B^Q has the same
diagonal of every power as B (B on representatives i < τ i: B_ij = A(i,j) − A(i,τj)).
Reconstructibility of the class still reduces to CutBlocker for twists **inside** this class.

Compiled locally in round 56 (`../r56_pmplus/`, `lean/Recon/Scratch/<R>/r56_pmplus.lean`):
`signed_tie`, `tie_dichotomy` (a non-cut tie forces a Q-odd cycle p every vertex of which lies
on two Q-odd |p|-cycles of opposite sign), `Bm_pow`, `wd_cut`, `odd_balance`, `least_bad_shape`.
Checked on main: `…__walk_diag` (WD class reconstructible), Hagos tie (`hagos_induction` in
`L_…__walk_degree_corank_one`), matching-twist normal form / iso-cut, pair-deletion descent,
orbit-deletion separation, intertwining card extension, pinned-* steps, PinX, PinObsY.

## New mandatory check (lesson of round 55)

Any witness you use (for a kill or as calibration) must be checked by script against the leaf's
metric clauses: **diam G ≤ 2 and diam Gᶜ ≤ 2**, G and Gᶜ connected. Report the check. A witness
outside the class kills only the weaker statement without those clauses; say so.

## Output

Lean drafts in `lean/Recon/Scratch/<R>/r57_<line>*.lean`, archive and `handoff.md` (≤ 150 lines)
in `notes/sketches/<R>/r57/<line>/`. Verdict live / dead / unclear. If you reach something
gate-shaped (a G-only side class closable from checked results, or a reduction of `__r__r`),
produce the child statement text, the L candidate and the R candidate in the round-56 style.
