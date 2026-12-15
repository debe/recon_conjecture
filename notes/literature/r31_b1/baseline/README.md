# Baseline reproduction (local only)

At approximately 12:54 UTC on 2026-12-15 the parent reproduced the two existing
round-30 files unchanged with the pinned Lean environment. Both commands exited 0
with no compiler output. The `.log` files are therefore empty, not missing runs.

From `lean/`, with STEP equal to the full diameter-two `walk_degenerate__no_h1` id:

```sh
lake env lean Recon/Scratch/$STEP/r30_fullcard_build.lean
lake env lean Recon/Scratch/$STEP/r30_latin_descent.lean
```

Source/archive SHA-256 pairs matched:

- `r30_fullcard_build.lean` and archived `r30_fullcard_build/source.lean.txt`:
  `cde1bab8244add16c96456d5583b45093efb3df44d3a9fda2487a19205b644cb`.
- `r30_latin_descent.lean` and archived `r30_latin/latin_descent.lean.txt`:
  `9879b5d63aa57d41b4326212566e33354d07b7429bea01ea3cac07cabb0f4637`.

This confirms the local source reproduces; it does not make these declarations
checked. No gate operation occurred. The sources are archived in round 30 and
were not duplicated or modified for this reproduction.
