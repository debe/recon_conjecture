# Fidelity review A (back-translation): found_one_twin_pair

Reviewer debe/fid-a. Verdict: **pass**. Meaning only; truth and usefulness were not judged.

## English reading of the Lean, written before comparing

For every n >= 3 and every simple graph G on Fin n: suppose n >= 20 and there are distinct
vertices a, b such that every third vertex j is adjacent to a iff it is adjacent to b, and
such that for every integer family w with w_0 = 1 everywhere and
w_{k+1}(x) = sum of w_k(y) over the neighbours y of x, any i, j with w_k(i) = w_k(j) for
all k are equal or are a and b in some order. Then every H on Fin n hypomorphic to G is
isomorphic to G.

## Checks

- **w is exactly the walk counts.** The two conditions on w have exactly one solution, so
  the universal quantifier is neither vacuous nor stronger than intended. That solution is
  the number of walks of length k starting at x. Both facts compile as Lean probes
  (local compile, all n and k; the second via `adjMatrix_pow_apply_eq_card_walk`).
  Values in the integers lose nothing.
- **Twins.** j ranges over vertices other than a and b, and G.Adj a b is left free, so both
  adjacent and non-adjacent twins are covered.
- **"The only pair".** The Lean only says no other pair shares a sequence; it does not
  assert that a and b do. They do automatically: swapping a and b is an automorphism of G
  in both cases, so it preserves walk counts. The English is therefore equivalent.
  Triples are excluded too, since a third vertex would give a further pair.
- **Quantifier order.** a, b are chosen before w. As w is unique, the order is harmless.
  i, j come after w, and "for all k" is inside the hypothesis on i, j, as it must be.
- **20 <= n.** It is a conjunct of the class, so it is a hypothesis; the 3 <= n of
  ClassReconstructible is then redundant. Same bound as in the English, no off-by-one.
- **Hypothesis only on G.** H is any graph on Fin n with the same deck; nothing about its
  twins or walks is assumed. This matches the English.
- **Not vacuous.** 200 of 200 random twin graphs on 20 vertices (100 per twin type)
  satisfy the hypothesis, and the twins shared their sequence in each (walk lengths 0..20).
- **Definitions.** Hypomorphic, Reconstructible and ClassReconstructible are the trusted
  ones. The conclusion is not smuggled into a hypothesis and there is no paper-only
  dependency. The negated twin is the plain negation.
- The statement file elaborates without errors or warnings.
