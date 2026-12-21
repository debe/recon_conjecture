# Parent baseline reproduction

The unchanged round-32 source was copied to
`lean/Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r33_parent_baseline.lean`.
Command: `cd lean && lake env lean Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r33_parent_baseline.lean`.
Result: exit 0, no diagnostics; see `baseline-compile.log`.
Source and copy SHA-256:
`2a9c645912af94ff5c5b2b538e536dcbb5649fd6b6c39ba19670a5b7d84d4a3e`.
This reproduces existing local artifacts only, not a B1 proof or checked result.


On December 21, parent reproduced the byte-identical r33 builder source (exit 0),
its unchanged failed anchor attempt (exit 1, same existential), and the original
axiom suffix (exit 0, standard axioms only). See `build-reproduce.log`. This is
parent reproduction, separate from the independent `r33_review_resume` review.
