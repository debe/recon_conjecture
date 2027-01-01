# Fidelity review B (testing): found_one_twin_pair

Verdict: **pass**. Statement sha256 99f805c4...; meaning only, truth and usefulness not judged.

Probes: `lean/Recon/Scratch/found_one_twin_pair/fidb.lean` (local compile, no errors, axioms
propext / Classical.choice / Quot.sound only) and `fidb.py` (exact integers).

- `fidelity`: `S_found_one_twin_pair` is equivalent to the literal English: for n >= 20 and G on
  `Fin n` with distinct a, b such that N(a) \ {a,b} = N(b) \ {a,b}, a and b have the same numbers of
  Mathlib walks of every length, and every distinct pair with the same numbers is {a, b}; then every
  hypomorphic H on `Fin n` is isomorphic to G.
- The `w` quantifier is neither vacuous nor loose: the walk counts satisfy the recursion and are its
  only solution (`cnt_isW`, `uniq`). Direction (start at x) and w_0 = 1 agree with the English.
- `twin_same`: twins, adjacent or not, share the whole walk sequence. So the Lean may omit the clause
  "a and b have the same sequence"; it is implied, not missing.
- `inhabited20`, `adj01`: explicit 20-vertex members, one with non-adjacent and one with adjacent
  twins. The class is not vacuous in either case.
- `distinct_out`: a graph with pairwise distinct walk sequences is not in the class.
- Script: the Lean and English predicates (order bound dropped) agree on all 1252 non-empty graphs
  with n <= 7; walk counts were recomputed by direct recursion over walks for n <= 6.
- The bound 20 <= n is in the title and the English. The 3 <= n of `ClassReconstructible` is implied
  by it. Membership is asked of G only, H is arbitrary, as in the English.
- No smuggled conclusion: the hypotheses speak about G alone. Only `Recon.Basic` is imported.
