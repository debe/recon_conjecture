# Fidelity review A (back-translation): kelly_walk_class_iso

Verdict: **pass**. Statement sha256 `a2d473e7...2d02`. Meaning only; truth is not judged.

## Own reading of the Lean

For every n >= 3, graphs G, H on Fin n with a vertex bijection matching isomorphic cards,
every real t > n, and every real x, y with t x(v) = 1 + sum_{u ~_G v} x(u) and
t y(v) = 1 + sum_{u ~_H v} y(u) for all v: for every real xi such that some vertex of G has
x-value other than xi, there is a graph isomorphism G[x = xi] -> H[y = xi].

This is the English statement.

## Points checked

- **Walk equation.** `Set.indicator (G.neighborSet v) x u` is x u if u ~ v, else 0. A Lean
  probe confirms the sum equals the sum over `neighborFinset v`. Parsing is
  `1 + (sum ...)`; y uses H's neighbourhoods.
- **Existence and uniqueness.** A Lean probe confirms that for t > n the homogeneous system
  has only the zero solution. So the solution is unique, and by finite dimension exists.
  "The solution" in the English is justified, and quantifying over x, y with hypotheses is
  neither vacuous nor wider than intended.
- **Walk series.** The k-step walk counts satisfy W_0 = 1, W_{k+1}(v) = sum_{u ~ v} W_k(u),
  and W_k <= (n-1)^k, so sum W_k(v)/t^(k+1) converges and solves the equation (paper).
- **Same t, same xi** for G and H: one binder each, as in the English.
- **Exclusion.** `∃ v, x v ≠ ξ` is the negation of "xi is the value of all vertices of G".
  It is asked of G only, and the English says "of all vertices of G". No case for H is
  hidden: if y is constantly xi then H is regular, so G is regular of the same degree
  (n >= 3) and x is constantly xi too.
- **Empty class.** If no vertex of G has value xi, the statement claims that none of H has it
  either. The English "for every real number xi" includes this.
- **Isomorphism** is `≃g` of `induce`d subgraphs on the two value classes. It is not claimed
  to come from the card bijection or to extend to G, H; the English claims neither.
- **Not the conjecture in disguise.** The classes concerned are proper vertex subsets of G,
  and the excluded case is exactly G regular. No conclusion appears as a hypothesis.
- **Dependencies.** Only `Recon.Basic`; the notion of deck is `Recon.Hypomorphic`.

## Remarks (not mismatches)

- No downstream use is stated in the record, so none was assessed.
- The probes are development artifacts, not checked results.
