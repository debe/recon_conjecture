# R34 builder handoff

**Stop:** both exact auxiliary targets compile locally; stopped after the one direct build. No gate operation, submission, checked increment, or change to the frozen `no_h1` step. No graph search or applicability test was run by this worker.

## Artifacts and verdicts

- Draft: `lean/Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r34_build.lean`.
- Complete, byte-identical archive: `source.lean.txt`. Its prefix is identical to `r34_statement.lean` up to the original closing namespace. Both target definitions are unchanged.
- `initial-failed.lean.txt` and `initial.log`: exact targets elaborated to the expected goals; deliberate stop at each goal, exit 1. This is separate from the complete source.
- `joined-constraints.log` and `joined-source.lean.txt`: standalone counting stage, exit 0. `rooted-walk.log` and `link.log` are earlier failed helper iterations; `rows-and-sums.log` captures the successful row transfer stage before warning cleanup.
- `final-build.log`: `cd lean && lake env lean Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r34_build.lean`, exit 0, no diagnostics.
- `axioms.log`: exit 0 on the archive with `axiom-suffix.lean.txt` concatenated to it and passed to `lake env lean` as a temporary file. The eight printed declarations, including both exact targets, depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Completed local development

- **Counting bridge and exact JoinedConstraints.** `rootedCycleWalk` is an explicit equivalence between rooted cycle homomorphisms and length-exact closed walks; vertices may repeat. `linkHomDecomp` splits homomorphisms from the linked disjoint sum into the root-image fibers. The bridge edge supplies an adjacency indicator; within that fiber the two rooted homomorphisms are independent. `joinedSum_eq_hom_count` gives the integer weighted sum for any two cycle lengths at least three. `joinedSum_eq_of_hypomorphic` transports the joined graph via `finSumFinEquiv` and uses checked Kelly for proper pattern size. Checked Hagos (`good`, `card_tr`, `hagos_induction`) ties the closed and open walk vectors in the alignment, so the exact `joinedConstraints : JoinedConstraints` follows for the specified four ordered pairs. No adjacency image of a closed-walk vector is assumed tied.
- **Complete certificate.** `aligned_rows` factors the H1-independent part of checked `pm_rows`, reusing `ww_succ`, `deg_T0`, and `nbr_bal`. Symmetry transfers row annihilation of the old features to the two defect-times-cycle vectors. The actual theorem `joinedConstraints` supplies their last two moments; `Separates G` first kills those vectors and then kills every row. The matching-twist alignment construction transports this equality back to an isomorphism. The exact `certificateSound : CertificateSound` has no extra `JoinedConstraints` assumption.
- **Applicability remains separate.** This is the intended G-only subclass with `9 ≤ n` and `Separates G`. Neither a derivation of separation throughout the frozen residual nor a witness of applicability inside it is supplied here. No new formal blocker remains between the two assigned targets; usefulness to the residual is for the parent's independent relevance test and review.
