# openai/math, release of 2026-12-31: one scan per paper (2027-01-02)

Release: commits 0364b3e06d..a2bbc6fd79, 57 new papers. Result: **nothing usable for the core**. All manuscript claims are the authors'
own and were not checked by us. Overview notes: `coloring_tools.md`, `tensor_curve.md`, `physics.md` (same folder).

**Coverage.** 55 papers in 63 jobs: 15,350 of 15,350 listed statements (theorems, lemmas, propositions, definitions) reported as read,
in a condensed list where statements over 400 characters are cut in the middle; about 709 proofs opened. The two colouring papers were
scanned separately: 62 of 62 and 197 of 197 statements. Most proofs were not opened, and the Lean files were only keyword searched or
listed.

**Candidates: 4, all refuted** (odds given by the scanners: 1 % each).

| Source (arithmetic tensor curve) | Idea | Why dead |
|---|---|---|
| V `away:rank` | low rank connectivity across blocks puts a row space near a block sum | no deck source for the bound; uses no symmetry, so also true for tournaments |
| XVI.C `cubic:assignments` | exchange sums over matchings of fixed blocks determine an array | needs sums over fixed labelled blocks; the deck gives only sums over all placements; conclusion fails for a relabelling of G |
| XXVI `inverse:multiplicity` | perfect b-th power of a cell-weighted polynomial forces a trivial cover | conclusion is a disconnected graph, a checked class; nontrivial covers are the open case |
| XXVIII `pr7:g-scalar` | an integral unitary intertwiner is monomial | existence of it is equivalent to G ≅ H; no card argument gives integrality |

**Common reason.** The methods give linear maps, averages or stable quantities. The open question needs a permutation that respects
the walk classes, and the deck gives only uncoloured counts.
