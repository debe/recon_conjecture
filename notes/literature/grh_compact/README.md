# grh-compact survey (2026-12-11): index and combined verdict

Source: `lsernau/grh-lean`, folder `grh-compact`, commit 72fead1 (Lean v4.35.0,
Mathlib 56a00585). It is a compact Lean proof of GRH for Dirichlet L-functions
following Alpöge (https://alpo.ge/remark.pdf). Its GRH claim and kernel audit are
UNVERIFIED here: the source was read only, never built or imported.

Scope: all of `grh-compact/src`, split into four read-only surveys by four
independent Opus librarians, each with a budget of about 20–25 minutes. These are
bounded surveys, not deep attempts on ML. Nothing was checked, refuted or reduced,
and nothing was proposed.

| Note | Slice | Verdict on ML |
|---|---|---|
| [general.md](general.md) | `Lib/General` | nothing touches ML |
| [integrality_reps.md](integrality_reps.md) | `New/{Core,Data,Heights,Endgame,Columns,Rows,Patching,Trace,TwistedHecke,Forms,Lift}`, `Lib/{GLn,LocalGL}` | nothing new; one restatement of an existing idea |
| [moments_exchange.md](moments_exchange.md) | `New/{Filling,Exchange,Seesaw,SiegelWeil,Weil,DiscreteSeries,RealPlace,Curve,GaloisRep}`, `Lib/{Weil,SiegelWeil}` | nothing touches ML |
| [arithmetic_cohomology.md](arithmetic_cohomology.md) | `New/Selmer`, `Lib/{Cohomology,ClassField,Cyclotomic,Analytic,GaloisRep,CM}`; triage of `Lib/{Adelic,Shimura,PadicHodge,PadicComparison,DiscreteSeries}` | nothing touches ML |
| [../grh_compact_determinant_review.md](../grh_compact_determinant_review.md) | `New/Heights/OneDeterminant` used on card maps | dead end, recorded in the ledger |

## Why nothing transfers

1. **The finite skeleton is trivial; the difficulty is elsewhere.** Alpöge's
   template, "divisibility gives an upper bound, a nonzero integral determinant a
   lower bound", reduces in finite form to `Int.eq_zero_of_abs_lt_dvd`. All the
   work in the source is building integral objects of controlled size from
   automorphic forms, and that has no graph counterpart.
2. **Every finite identity found holds for tournaments.** Gram positivity,
   double-coset masses, p-group fixed points, exchange/Burnside identities and the
   Nullstellensatz all hold verbatim for Stockmeyer's non-reconstructible
   tournaments, so none of them can be the step that proves ML.
3. **The sign gap of t4 §9 item 4 stays open.** Positive-type sums need Gram
   weights, and the Nash-Williams weights (−1)^|W| are not of that form. With
   positive weights one recovers Kelly's lemma, nothing more.
4. **Spread/translate arguments are vacuous for vertex permutation actions.**
   `Filling` and `OneDeterminant` fail for the same reason: stabilisers of
   coordinate data have orbits of size at most N(N−1).
5. **The H¹/Selmer analogy breaks exactly at ML.** In descent theory, a local
   condition means "isomorphic as a form", that is, respecting the twisted structure. A
   card map is only an isomorphism of bare graphs, so it need not respect τ-orbits.
   Hypomorphism carries no compatibility on overlaps, and that missing compatibility
   is the content of ML. Twists form a double-coset set, not a group, so no duality
   or Euler-characteristic count applies.

## The one sharpened statement

At a τ-fixed vertex x, a τ-equivariant card map exists iff τ and fτf⁻¹ are
conjugate in Aut(G − x) (`integrality_reps.md` C1; compiled locally as
`exists_equivariant_iff` in `lean/Recon/Scratch/grh_compact_survey/integrality_probe.lean`,
not a gate submission). This is Idea 2 of the walk_degenerate step's
`deep/ideas/i1.md`, not a new idea. Its parity shortcut is empty because τ is
an involution in Aut(G − x). The blocker is mathematical, forcing this conjugacy
from deck data, not a missing Lean API.

## Possibly useful later, only on demand

These are missing from Mathlib v4.36 and could be ported (restated and reproved, not copied) if a concrete
obligation needs them: Fischer/Hadamard determinant inequalities, an
evaluation-minor criterion for linear dependence, the Combinatorial Nullstellensatz
with multiplicity, a finite double-coset cardinality formula, and Gram identity
`inner_sum_sum_eq_card_mul` (already ported in `moments_probe.lean`). Porting has
a cost: the source relies on global `attribute`, `instance`, `seal`, `structure`
and `class` setup that our gate forbids.

## Scratch probes (gitignored, compile locally with exit 0)

`lean/Recon/Scratch/grh_compact_survey/{general_probe,integrality_probe,moments_probe,probe_cohomology_api}.lean`.
