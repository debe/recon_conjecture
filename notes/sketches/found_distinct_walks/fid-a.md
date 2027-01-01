# Fidelity review A (back-translation): found_distinct_walks

Verdict: pass. Meaning only; truth and usefulness are not judged.

## Back-translation

For every n >= 3 and every simple graph G on Fin n: if n >= 14, and every integer-valued
family w with w_0 = 1 everywhere and w_{k+1}(x) = sum of w_k(y) over the neighbours y of x
separates vertices (w_k(a) = w_k(b) for all k implies a = b), then every graph H on Fin n
hypomorphic to G is isomorphic to G.

## Checks

- Quantifier over w: the two conditions determine w uniquely by induction on k, and the walk
  counts satisfy them. So "for all w" means "for the walk counts": neither vacuous nor too
  strong. A local Lean probe (not a gate result) compiled the equivalence of the class with
  `14 <= n` and "walk counts separate vertices", with w_k(x) defined as the sum over y of the
  number of Mathlib walks of length k from x to y.
- Scope: `forall k` is inside the hypothesis on a, b, so only agreement of the whole sequence
  forces a = b. This is "no two distinct vertices share a whole sequence".
- Indicator: `Set.indicator (G.neighborSet x) (w k) y` is w_k(y) if x ~ y, else 0. Integer
  values lose nothing.
- 14 <= n sits in the class and implies the 3 <= n of `ClassReconstructible`, which is
  redundant. The probe compiled the statement as equivalent to the version with only 14 <= n.
- The hypothesis is on G only; H is an arbitrary graph on Fin n, as in the English.
- `Fin n` against arbitrary types: the English says "on n vertices"; no loss up to isomorphism.
- Hypothesis satisfiable: 193 of 200 random graphs G(14, 1/2) meet it.
- No conclusion is smuggled into the hypothesis. The statement file elaborates.
