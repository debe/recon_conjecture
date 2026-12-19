# Round 32 outcome: core attempt stopped at the forcing gap

**No substantive B1 case closed; no gate submission or checked increment.**
The selected attack retained the full frozen hypotheses and actual card maps.
It did not assume Latin balance, a degree range, favourable cycles or extra
symmetry. The attempts were interrupted three times by provider quota limits;
the final saved artifacts were subsequently recovered and independently reviewed.
No work is represented as continuing during the gaps between explicit resumptions.

## What the artifacts contain

- The exact whole-family collision count and M-1 correction compile locally.
  The correction rewrites reversibly to degree data, so it supplies no new
  independent forcing condition. The single pentagon control detects loss of
  same-map survivor information in an aggregate relaxation; it is not an actual
  card family or a reconstruction counterexample.
- `exteriorPunctureReach` is a complete local consequence of actual maps and
  all-alignment minimality. If a separating cut existed, the proof would construct
  a legal mixed card map, install it in a legal realigned family, and contradict
  minimality. The conclusion is reachability, not the desired fixed-hole extender.
- `exteriorPunctureObstruction` gives an equality-orbit alternative or a mixed
  adjacency mismatch. The extra pair-transport disconnection follows from bit
  preservation and does not provide missing simultaneous images.
- The failed `AnchorAtMin` attempt asks, in one branch, for an injective map to
  repeat an image on distinct inputs, and in the other for a surviving pair to
  change its adjacency bit. Separate marginal hits cannot supply those witnesses.
  These failures do not refute B1: excluding the branch configurations requires
  another argument. Even the necessary anchor condition remains open here.

No new graph class was covered, no smaller reconstruction obligation was obtained,
and the no_h1-specific residual hypotheses are not used in the new cut argument.
The necessary cut constraint is a local formal artifact, not a reconstruction
result or a claim of mathematical novelty. Stop/replan; do not retry the same
marginal-to-joint inference or count another equivalent interface as progress.

## Evidence

- [Builder handoff](../r32_build/handoff.md), [source](../r32_build/source.lean.txt),
  [compiler record](../r32_build/compile.log).
- [Recovered final source](../r32_astra_continue/source.lean.txt),
  [compiler record](../r32_astra_continue/compile.log),
  [axioms](../r32_astra_continue/axioms.log),
  [failed anchor goal](../r32_astra_continue/anchor.failed.log).
- [Independent recovered handoff and review](../r32_review/review.md),
  [reproduction log](../r32_review/reproduce.log).

Both final sources recompiled unchanged with Lean 4.36.0, exit 0. Both original
axiom audits list only propext, Classical.choice and Quot.sound. The failed anchor
draft independently reproduced exit 1 with the two expected open goals. The final
review is reviewer-authored; the interrupted thinker did not return a handoff.
Publication of these source archives does not turn them into checked declarations.
