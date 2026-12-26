# Round 62 brief: transport + separation on the H1-cyclic core

`<R>` = this directory's step id. The open leaves are `<R>__x__rest__r__r__r__r` (D line) and its
E twin. Read `notes/rounds/60.md`, `61.md`, `r60_colhagos/{handoff,review}.md` and
`r61_pm_leaf/handoff.md`. The Lean base is `lean/Recon/Scratch/<R>/r61_pm_leaf.lean`, which
compiles. Copy it verbatim and add after a `ROUND 62 ADDITIONS` marker, because Scratch modules
cannot be imported.

## Why this round

`notes/literature/fields_menu.md` §1.2 records Roberson oddomorphisms (CFI separation) as
**dead** for two reasons: there is no untwisted reference and no positivity, and naming costs
more than n − 1. Round 60 changes the second reason. Under H1, the compiled `pm_stage1` gives
**transport**: in a card-aligned hypomorph K = TW G τ Q, every rooted pattern count on
k ≤ n − max(r, D) vertices equals G's. So the hypomorph question splits into two halves:
- transport (partly compiled);
- G-only separation: does some pattern this small tell TW G τ Q from G whenever Q is not a cut?

The second half is `Stage1Cut` (typed in the r61 file). It needs no deck.

## Hard rules

- Lean first. Compile small helpers continuously:
  `cd lean && borg schedule run --label r62x -- lake env lean Recon/Scratch/<R>/r62_<x>.lean`.
- The vocabulary is checked, sketch or dead. Nothing is proved unless it is gate-checked.
- One explicit witness checked by script is fine, but no enumeration tables. Every witness must
  be checked against the leaf's metric clauses: diam G ≤ 2 and diam Gᶜ ≤ 2 on the D line, H1 by
  its Lean definition, and a cyclic MG. Report its WD and WF status.
- Do not produce another G-only side class whose negation nothing uses (`uniform_refuter` lesson).
- Do not edit tracked files outside your output paths. No gate, desk writes, git or borg
  messages. Stop within about 400k tokens, with a handoff that names the exact blocker.
