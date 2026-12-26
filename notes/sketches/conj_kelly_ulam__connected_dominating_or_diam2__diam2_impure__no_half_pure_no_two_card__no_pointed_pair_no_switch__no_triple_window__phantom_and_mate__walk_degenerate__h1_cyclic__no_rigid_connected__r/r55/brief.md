# Round 55 brief: three untried lines against CutBlocker

Shared brief for the round-55 thinkers and reviewers. Nothing here is a result.

## Target

`R` below is the step directory
`notes/sketches/conj_kelly_ulam__…__h1_cyclic__no_rigid_connected__r/`; the frozen leaf being
attacked is `R__x__rest__r` (lease `debe/r55-core`). Its E-line twin is
`conj_kelly_ulam__…__dominating_edge_impure__…__h1_cyclic__no_rgd_conn__r__x__rest__r`.

- **CutBlocker** (R/r40/handoff.md, Step 3; Lean in `lean/Recon/Scratch/<R>/r40_blocker.lean`):
  under `RBody` and integral `H1 G τ`, if the matching twist `G^Q` (Q ⊆ E(M_τ)) has
  `card G v ≅ card (G^Q) v` for **every** v (same index), then Q is a cut of M_τ.
  Compiled both ways: `S_R ⟺ CutBlocker`. So proving CutBlocker (even only under the extra
  leaf conjuncts of `__x__rest__r`) closes the leaf.
- Lemma ML / Lemma T / SCL: `notes/rounds/16.md` §1–2 and `notes/literature/undeepened_lines.md`.
- Compiled structure under H1 (R/r41/handoff.md, `r41_free.lean`): τ is **unique**, `Aut G` is
  orbitwise, the decorated quotient is rigid, an aligned twist inherits H1 with the same τ.
- Map of the open core and what died: `notes/open_core.md`, `notes/rounds/53.md`, `54.md`.
  Rounds 53–54: spectral/charpoly/Hamiltonian/theta data is blind to the twist (necklace
  profile), `notes/sketches/r53_core/`.
- Kill list K1–K24: `notes/sketches/conj_kelly_ulam__…__walk_degenerate/deep/ideas/triage.md` §2.
- The source for all three lines: `notes/literature/fields_menu.md` §12 ranked shortlist,
  items 2–4 (§6.1, §7.1, §7.2). **No round has attacked any of them.**

## The sorting rule (from fields_menu.md §0)

Separation of G from G^Q is solved; **transport through the deck is the problem**. A line counts
only if it says something about card maps used as maps, or deck data reaching order ≥ n.
Another invariant that separates G from G^Q adds nothing.

## Mandatory filters

- Tournaments (Stockmeyer) and 3-uniform hypergraphs (Kocay) are counterexample settings: say
  precisely which ingredient of your argument fails there.
- Calibration profiles that fit R1's profile and must not be "proved impossible" by an argument
  that ignores the deck: i4 #13 (marker necklace) and t5 §2.6 (see undeepened_lines.md).
- The CFI necklace of round 54 (`notes/sketches/r53_core/depth/`) is a sanity profile: the pair
  there is **not** hypomorphic, so anything you derive from "aligned cards" must not hold for it.

## Rules

- Lean first (`docs/lean-first.md`). Drafts in `lean/Recon/Scratch/<R>/r55_<line>*.lean`
  (gitignored); compile with
  `cd lean && borg schedule run --label r55 -- lake env lean Recon/Scratch/<R>/<file>.lean`.
  Archive the final draft as `notes/sketches/<R>/r55/<line>/<file>.lean.txt` plus a
  `handoff.md` (≤ 150 lines): what compiles (declaration names), what is paper, the exact
  blocker, and a one-paragraph verdict **live / dead / unclear** with reasons.
- No `sorry` in anything you call compiled. Report `sorry`-bearing skeletons as skeletons.
- No small-n enumeration or counting tables. One explicit witness checked by a script is fine.
- Never say proved/established about unchecked work. Do not touch `ledger/`, `Statements/`,
  `Checked/`, `tools/`. Do not run `gate.py check`, `desk.py`, `git`, or borg messaging.
- Cite or flag: every literature fact with its source, or UNVERIFIED.
