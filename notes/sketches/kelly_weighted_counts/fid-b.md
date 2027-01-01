# Fidelity review B (testing): kelly_weighted_counts

Verdict: **pass**. Meaning only; truth and usefulness are not judged here.
Statement sha256 `1b09fef8...d7d7`.

Probes: `lean/Recon/Scratch/kelly_weighted_counts/fidb.lean` (local compile, no errors;
the three named probes below use only the standard axioms).

- **x is well defined.** `exists_unique`: for every n, G and real t > n exactly one x satisfies
  the walk equation. So the universally quantified x, y mean "the solution"; the hypotheses
  can be met and leave no freedom.
- **Walk equation.** `sum_form`: the `Set.indicator` sum is the sum of x over the neighbours of v.
- **Embeddings.** `F ↪g G` is in bijection with injective maps f having
  Adj (f a) (f b) iff Adj a b: induced, labelled, each counted once. 2K1 does not embed in K3.
  The `finsum` is an ordinary finite sum, so the junk value 0 never applies.
- **3 <= n is needed.** `need_three`: with 2 <= n the statement is false, by K2 against 2K1,
  t = 3, F = one vertex, e = 1 (values 1 and 2/3).
- **Not trivially true.** `need_hypo`: K3 against 3K1 at t = 4 gives different sums, so the
  equality needs `Hypomorphic`.
- **Bound.** Lean has `sum e < n`, strict, as in the English. Since e >= 1 it gives k < n.
  k = 0 is allowed and reads 1 = 1, harmless and consistent with the English.
- **Order of quantifiers.** One t is shared by G and H; F and e come after x and y. As in the English.

Exact-arithmetic script (rationals; all 49 graphs with 3 <= n <= 5, t = n + 1, all admissible
F and e, 1670 cases): the Lean reading (linear solve, injective iff-maps) equals the English
reading (induced vertex subsets times isomorphisms) in every case. The 60-term walk series
agrees with the solved x within the geometric tail. Of 63 (n, F, e) keys, 60 take
different values on different graphs; the other 3 are the k = 0 keys.

Limits: for n >= 3 no non-isomorphic hypomorphic pair is known, and the statement is immediate
when G and H are isomorphic, so small graphs cannot test its truth or the sharpness of `sum < n`.
It follows from the reconstruction conjecture; that is a remark, not a fidelity defect.
