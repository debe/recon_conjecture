# Fidelity: `found_pinned_parity_reconstruction` (back-translation)

**Verdict: pass.** Reviewed the proposed statement with SHA-256 `4088db46cab8f3a38cba1d027fb4a6dd26f220b54e40d943572bbdc1ec6e2044` against `pinned_pair_sep/notebook.md`, C1.14, using the definitions in `Recon.Basic`.

## Independent reading of the Lean

Take any simple graph `G` on `Fin n`, with `3 ≤ n`. Take a vertex permutation `t` with `t² = id` that preserves and reflects adjacency. Every real function constant on its orbits must be a real linear combination of vectors from two families: `A^k 1` for natural `k` (including zero), and indicators of degree `d` in `G` for natural `d`. Decidable adjacency supplies the finite counts and matrices; classically this excludes no graph on `Fin n`.

Choose a moved vertex `u`. Put `a = t u`, `i = {u,a}`, and let `X` be the induced graph on the complement of `i`. The following three conditions concern **this same choice**:

1. Permute the surviving orbits of `t`, including singleton orbits. If the permutation preserves orbit sizes and, for every ordered pair of surviving orbits `P,R`, the sum of the adjacency entries over `P × R`, then it fixes each orbit. On the diagonal this counts each internal edge twice, so it detects the internal edge bit. Off the diagonal it counts edges once; between two doubletons, counts 0, 2 and 4 distinguish empty, matching and complete blocks without distinguishing the two orientations of a matching. No decoration records attachment to the missing orbit. This is asymmetry of the unsigned decorated quotient, not of `X` itself.
2. In the single card `G−u`, any vertex `b` whose deletion yields a graph isomorphic to `(G−u)−a` must equal `a`. The partner itself qualifies by the identity. The target is the pair deletion `X` up to the canonical identification of nested subtypes; `Nonempty` asks only for existence of an isomorphism. No uniqueness among double deletions elsewhere in `G` is required.
3. For every odd-order graph automorphism `κ` of `X` inverted by the restriction of `t`, the degrees in **`G`** of `x` and `κ x` have equal residues modulo two for every survivor `x`. Indeed the survivors are `t`-stable since the missing pair is a whole orbit. Thus the `x,y` premise applies with `y = t(κ x)` and reads `κ t κ = t`, equivalently `t κ t = κ⁻¹`; conversely this identity gives the premise for every such `y`. It is not a commutation assumption, and the degree tested is not the degree in `X`.

Under these conditions, for **every** `H : SimpleGraph (Fin n)`, if a vertex bijection matches each `G`-card to an isomorphic `H`-card, a graph isomorphism `G ≃g H` exists. The bijection matching the cards need not itself be that isomorphism. A graph on a different finite carrier with the same deck can be relabelled along that bijection. Nothing requires `H` to carry `t`, have a distinguished pair, or satisfy any of the class hypotheses.

## Comparison and scope checks

- C1.14 uses H1, an equality of spaces. Lean asks for the inclusion of orbit-constant functions in the span. The reverse inclusion is automatic: a graph automorphism preserves degrees and commutes with the adjacency action, and it fixes `1`. Hence every generator is fixed, as is its span.
- The three tests are (QA), (card-pin), and (DP⁻) of C1.14. Although Lean binds `t` and `u` universally **before the implications**, the conclusion depends only on `G`. One qualifying `t` and one qualifying `u` in that one `G` suffice. There is no assumption that all moved vertices qualify, or that separate witnesses may be used for different tests.
- C1.14 first mentions an *aligned* hypomorph, then says `G` is reconstructible. These have the same scope here: transport any hypomorph back along its card-matching bijection and the cards match at each identical label; an isomorphism for this relabelled graph transports back. The notebook's Theorem PM and QD(b) are inputs to its proposed argument, not extra class conditions or assumptions on `H`.
- Nonvacuity check on paper: take one edge and two isolated vertices and let `t` exchange both the edge ends and the isolates. Degree-class indicators already span the orbit-constant functions. Choose an isolate for `u`: the quotient has just the edge orbit left; only the other isolate can be removed from `G−u` to leave an edge; the surviving vertices both have original degree one. Thus the antecedent can actually apply.

This verdict concerns the meaning of the proposed root, not the validity of the notebook argument or a Lean gate verdict.
