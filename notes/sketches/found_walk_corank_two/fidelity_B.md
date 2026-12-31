# Fidelity review B (testing): found_walk_corank_two

Verdict: PASS. This judges the statement only; whether it is true or proved was not reviewed.

Probe file: `lean/Recon/Scratch/found_walk_corank_two/fidb.lean` (gitignored). It compiles with
exit 0, and the printed axioms are only propext, Classical.choice, Quot.sound. Local compiler
artifacts, not checked results.

## Lean probes
- `S_iff`: the frozen-form statement is equivalent to the English one written directly: for all
  n >= 3 and G on Fin n, if the span of the vectors x -> Nat.card {walks of length k from x, any
  end vertex} (Mathlib `Walk`) has finrank = n - 2, then every H on Fin n hypomorphic to G is
  isomorphic to G.
- `existsUnique_w`: exactly one w meets the two conditions, so the inner `forall w` is neither
  vacuous nor stronger than naming w.
- `w_counts_walks`: w k x is the number of walks of length k starting at x.
- `C_iff`: the hypothesis says finrank span {A^k 1 : k >= 0} + 2 = n, A the adjacency matrix over Q.
- `path_C`: P4 satisfies the hypothesis (rank 2).
- `regular_not_C`, `K4_not_C`: no regular graph on n >= 4 vertices satisfies it (rank 1).
- `no_n2`: no graph on 2 vertices satisfies it, so `3 <= n` loses nothing here.
- `corank_one_no_bound_false`: with + 1 in place of + 2 and no bound on n, the claim is false
  (K2 against 2K1).
- Dropping the rank hypothesis gives exactly `ReconstructionConjecture`; hence falsity of that
  variant cannot be shown, and the statement is a genuine restriction of the conjecture.

## Python comparison
Recurrence reading (n + 2 vectors) against literal walk enumeration: no difference on all graphs
with 3 <= n <= 6. Number of graphs meeting the hypothesis: n=3: 2 of 4, n=4: 5 of 11, n=5: 13 of 34,
n=6: 40 of 156, n=7: 246 of 1044. Of these, 2, 20 and 153 (n = 5, 6, 7) are non-regular, not trees,
and connected with connected complement, so the class is not covered by those classical cases.

## Failure modes
- Exact `+ 2 = n`, no truncated subtraction; matches "exactly n - 2".
- `Set.range w` runs over all k, so no off-by-one in the number of vectors.
- `Set.indicator` over `neighborSet` sums over neighbours of x; no loops, no decidability choice
  that matters.
- Standard deck and isomorphism from Basic.lean; H is arbitrary on Fin n, with no hypothesis on H.
- No conclusion among the hypotheses, no imports beyond Recon.Basic, no paper-only definition.
- The twin is the plain negation.

Downstream use: none is stated in the record, so none was assessed.
