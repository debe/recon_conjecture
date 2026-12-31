# Fidelity review A (back-translation): found_walk_corank_two

Verdict: **pass**. This is about meaning only, not about truth or usefulness.

## Reading from the Lean alone

For every natural n with n >= 3 and every simple graph G on Fin n: suppose that every
sequence w_0, w_1, ... of rational vectors indexed by Fin n with w_0 = 1 and
w_{k+1}(x) = sum of w_k(y) over the neighbours y of x satisfies
dim_Q span{w_k : k >= 0} + 2 = n. Then every graph H on Fin n with the same deck as G
is isomorphic to G.

This is the English sentence, once w_k is identified with the walk-count vector.

## Points checked

1. Quantifier over w. It is inside the class predicate, so it is a hypothesis on G. The two
   conditions are a base case and a total recursion on k, so exactly one w satisfies them
   (existence by Nat.rec, uniqueness by induction on k). "For all w" is therefore the same as
   "for the w": never vacuously true for lack of a w, and no choice of w to exploit.
2. Walk count. `Set.indicator s f y` is f y if y is in s, else 0; `neighborSet x` is
   {y | G.Adj x y}. A walk of length k+1 from x is a first edge x-y and a walk of length k
   from y, and there is one walk of length 0. By induction w k x is the number of walks of
   length k starting at x, any end vertex (A^k 1). These are walks, not paths.
3. Dimension. The span is of the range of w, all k >= 0, over Q in Fin n -> Q, which is
   finite-dimensional, so finrank is the true dimension and has no junk value 0.
   finrank + 2 = n avoids truncated subtraction and says exactly n - 2, not at most.
4. `ClassReconstructible` supplies 3 <= n; `Reconstructible G` is: for all H on Fin n,
   Hypomorphic G H -> Nonempty (G iso H). H is not assumed to be in the class, as in the
   English. Card, deck and isomorphism are those of Basic.lean. Fin n loses nothing.
5. Satisfiable, not universal: on 3 vertices K_3 and the empty graph qualify (span of the
   all-ones vector, dimension 1). P_3 has dimension 2 and does not.
6. The conclusion is not in the hypothesis: the hypothesis concerns G only.
7. The twin is literally the negation of the statement.
8. No paper-only definition is used; the walk vectors are written out in the statement.

## Evidence run

- The statement file elaborates (`lake env lean`, exit 0, no output).
- Python: recursion against literal enumeration of walks, all graphs with 3 <= n <= 5,
  k <= n: no mismatch. Graphs satisfying the hypothesis: n=3: 2 of 4, n=4: 5 of 11,
  n=5: 13 of 34, n=6: 40 of 156, n=7: 246 of 1044.
- Not done: a Lean proof of the equivalence with Mathlib walk counts. The command was blocked
  by protect.py and dropped; points 1 and 2 are hand arguments.

## Downstream use (separate from fidelity)

No checked reduction consumes this step. notes/rounds/90.md and notes/open_core.md record that
the examples known with p, q >= 2 already fall under `walk_rigid_apex`, so it may remove
nothing from an open leaf. The title's "walk corank two" is defined only by the sentence.
