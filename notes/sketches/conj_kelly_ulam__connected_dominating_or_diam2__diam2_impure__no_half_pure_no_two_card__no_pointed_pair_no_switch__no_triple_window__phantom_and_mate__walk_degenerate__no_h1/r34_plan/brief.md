# Round 34: joined-cycle constraints and an enriched corank-two certificate

Start: 2026-12-22T07:05:47+00:00. User selected the
preceding sketch by saying proceed. One bounded formal test: Sol/high direct
builder, 18 minutes work / 20 minutes process; independent Sol review, at most
10 minutes. No deep sitting or automatic second builder. Parent may evaluate one
fixed explicit graph, not enumerate/sample graphs or search for a reconstruction
counterexample. Stop at a precise blocker, a redundant certificate, or the cap.

Frozen consumer: `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1`. Base origin/main `fd1cd1f`, branch
`debe/round-34-cycle-certificate`, holder `debe/r34-cycle-certificate` (60-minute
lease). Desk and latest handoff read; readiness passed; borg inbox read and intent
announced. Existing manual changes and `.omp/` are preserved and excluded.

## Exact obligations

`statement.lean.txt`, copied to Scratch `r34_statement.lean`, specifies the exact
candidate predicates. These are new local development targets, not frozen root
statements and not a reduction of the leaf. Compiler only; no gate operations.

Let c_i(v)=(A_G^i)(v,v), and Delta=A_K-A_G for an actual aligned card family.
First: c_i^T Delta c_j=0 for i,j in {3,4}, n>=9. Intended source is Kelly hom
counts for two disjoint cycles with one joining edge: 6, 7, or 8 pattern vertices.
Homomorphisms need not be injective; using embeddings would change the identity.
Closed-walk vectors c_i themselves are tied via checked Hagos; A c_i is NOT tied.
The older triangle-neighbor tie was killed by a self-hypomorphism control in
`walk_degenerate/t1.md`; do not revive it.

Second: Separates G says that the only integer vector orthogonal to all walk
vectors, all degree-class indicators, c3 and c4 is zero. Derive reconstructibility
for n>=9 from this G-only condition and the actual joined-cycle constraints.
The integer form avoids assuming a rational rank theorem. Checked row constraints
supply symmetry and annihilation of the old space. Apply Separates first to Delta
c3 and Delta c4 using the bilinear constraints, then to every row of Delta.
A conditional algebra helper is scaffolding until the actual counting bridge is
compiled. Neither Separates nor the motif identities are asserted to hold as new
checked results. Separates is NOT assumed for the entire frozen residual.

## Inputs and applicability

Checked on main: `L_kelly_hom_count`, `L_found_matching_twist_normal_form`, and
`L_...walk_degree_corank_one` (hagos_induction, good, card_tr, cc, ww, row constraints).
The row-orthogonality part of pm_rows does not require the H1 assumption used only
at its final line; copy/recompile those internals instead of assuming H1.
Old notebooks are sketches, not imports or checked dependencies.

The parent will evaluate one fixed 14-vertex balanced-switch control, with all
edges specified before computation. This tests old/new matrix constraints and
whether the graph is already in a checked class. It cannot certify relevance to
the entire residual, and no-witness tables are not progress. In particular test
the walk-rigid-apex exclusion, not just original corank. A bare identity or a
certificate applying only outside the residual is not a core increment. No root
proposal or reduction without actual usefulness and completed formal dependencies.

Outputs: builder `r34_build/` and `r34_build*.lean`; parent `r34_parent/` and
`r34_parent*.lean`; independent review separate `r34_review/` and `r34_review*.lean`.
Parent alone owns state changes, lease heartbeats, git, and shipping.
