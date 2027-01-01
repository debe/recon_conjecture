# Rutz 2026: graphs with distinct walk sequences

L. Rutz, *The Kelly–Ulam reconstruction conjecture for graphs with distinct walk sequences*, 28 December 2026,
https://zenodo.org/records/25721868. Preprint, written with heavy AI help, no outside review. Formalized by us for n ≥ 14 (local compile, round 93; step `found_distinct_walks`, not checked yet).

**Claim (UNVERIFIED as a result).** n ≥ 3 and pairwise distinct rows of the walk matrix imply reconstructible. Uses McKay's
census for n ≤ 13 (cited there; not opened by us).

**Our reading (round 92).** Two AI referees, one per half, re-derived every step by hand and found no false step and no open
gap (`r92/refA.md`, `r92/refB.md`). That makes it a credible sketch, nothing more.

- Lemma 2.2 (weighted Kelly) holds for all graphs; compiled locally, step `kelly_weighted_counts`.
- The census is needed: the argument for Sections 6–10 uses q ≥ 5, which comes from n ≥ 14. A Lean version without the census
  would cover n ≥ 14 only.
- If right, every counterexample has two vertices with equal walk sequences.
- It does not apply to the H1 leaves (τ swaps vertices with equal walk sequences). With repeated rows the final contradiction
  fails. One repeated pair is open (Rutz §11; our `r92/repeated.md`, BR1).

Also seen in the same search, not read: arXiv 2611.13728 (two card types), arXiv 2605.22763 (disconnected graphs, via MathWorld),
arXiv 2612.33579 (Farrugia, walk matrices of corank two), arXiv 2609.36895 (Zhu–Yue, corank two).
