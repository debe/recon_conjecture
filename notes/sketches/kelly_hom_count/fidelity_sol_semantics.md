# Fidelity review: `kelly_hom_count` (`sol_semantics`)

**Verdict: pass.** No mismatch between the generated Lean proposition and the
step description. This is a fidelity review of a proposed root, not approval,
a gate verdict, or a checked result.

## Independent reading

For each pair of natural numbers `n`, `k`, choose two simple graphs `G`, `H` on
`Fin n` and one pattern `F` on `Fin k`. If `k < n` and there exists a bijection
of host vertices matching each induced vertex-deleted card of `G` with an
isomorphic card of `H`, then equally many vertex functions `Fin k → Fin n`
carry every adjacency of `F` to an adjacency of `G` as do so for `H`. The same
`F` is used on both sides; no pattern is chosen existentially or in dependence
on a particular card matching. `Fin` is the specified labeling convention;
relabeling finite vertex types by bijections transports the maps by composition.

- `Recon.Basic` supplies the exact deck notion: `Hypomorphic` quantifies over
  one vertex equivalence `σ`, then requires `Nonempty (card G x ≃g card H (σ x))`
  for every `x`. The cards are induced on singleton complements. The isomorphism
  condition refers to cards, with multiplicity via `σ`; it is not host isomorphism
  and does not ask for computationally supplied card witnesses in the conclusion.
- `Mathlib/Combinatorics/SimpleGraph/Maps.lean` defines `→g` as `SimpleGraph.Hom`,
  an abbreviation of `RelHom F.Adj G.Adj`. In
  `Mathlib/Order/RelIso/Basic.lean`, its fields are a function and the one-way
  implication `F.Adj a b → G.Adj (f a) (f b)`. Neither injectivity nor reflection
  of adjacency is a field. In a simple host, images of adjacent vertices must
  still differ by looplessness. Homomorphisms are counted individually, not up
  to symmetries of the pattern or host.
- The coercion to the underlying function is injective (two homomorphisms
  agreeing at each vertex are equal), not a requirement that the vertex
  function itself be injective. Mathlib supplies `Finite (F →g G)` from
  finiteness of both vertex types; the probe synthesizes it for arbitrary `n,k`.
  Thus this is ordinary natural-number cardinality, not the zero convention
  for infinite types in `Mathlib/SetTheory/Cardinal/Finite.lean`. There is
  no decidability or extra typeclass assumption on the graphs.
- The hypotheses are only `k < n` and `Hypomorphic G H`, neither a hidden
  assertion of the conclusion nor an impossible general assumption. Reflexive
  pairs qualify whenever `k < n`; there are also nonisomorphic hypomorphic
  hosts at `n = 2` by the anchors in `Recon.Basic`. No connectivity, nonempty
  pattern, or `3 ≤ n` restriction occurs.

## Lean controls

`lean/Recon/Scratch/kelly_hom_count/fidelity_sol_semantics.lean` imports the
statement, checks its full binder shape by definitional equality, and gives
an explicit equivalence between the hom type and the subtype of vertex
functions with just the forward edge condition. For `k = 2`, `n = 3`, the
edgeless two-vertex pattern into the triangle has nine homomorphisms. One
constant map identifies the two components, and a distinct-image map sends
its nonadjacent vertices to adjacent vertices. In contrast there would be six
injective edge-preserving maps and no induced embeddings in this control.

- `n = 0`: no natural `k` satisfies the size condition (intentionally vacuous
  at this boundary only).
- `n = 1`: only `k = 0` is allowed. The empty pattern has one homomorphism to
  every host, including either host in this boundary case.
- `n = 2`: only `k = 0,1` are allowed. The empty pattern gives one map and any
  singleton pattern gives two, even though the edge and edgeless hosts share
  a deck. If `k = n = 2` were admitted, the single-edge pattern would have a
  homomorphism to the edge host (identity) and none to the edgeless one. The
  probe checks the unequal cardinalities and equal deck for this pair.

## Reproduction and scope

From the repository root, `python3 tools/desk.py status kelly_hom_count`
(filtered to ID, status, title, the two statement fields, and author without
displaying other reviews) returned `proposed`, author `kelly-hom-builder`.
The inspected statement file had SHA-256
`7bda54ef5f19c1fa65dbfd06602c270bc9186199a7b2e1e1cbe8527e2ce9fe8c`.

- `cd lean && lake env lean Recon/Statements/S_kelly_hom_count.lean && lake env lean Recon/Scratch/kelly_hom_count/fidelity_sol_semantics.lean`:
  the first run elaborated the statement but the scratch boundary test failed
  when an unqualified `Nat.card_of_isEmpty` rewrite targeted the left-hand
  rather than right-hand hom type. After specifying the intended type, both
  commands exited 0 with no diagnostics. No missing probe lemma remains.
- `cd lean && lake env lean Recon/Scratch/kelly_hom_count/b1.lean`: exited 0
  with no diagnostics. This is the unchanged author draft (SHA-256
  `5af28df2c330bf47e811a3016e3ed604005272d76c4a2940bca4fc2464272699`), whose
  final theorem has the exact generated type. This is local compilation only;
  the probe independently tests semantics, not the general equality.

The author handoff names the proper-size hom-count premise of t4's Theorem K
and endpoint-theta counting identities as intended consumers. The count here
matches an ordinary proper-size hom-count premise on hypomorphic hosts; for
any use that needs rooted, spanning-pattern, or injective counts, a separate
formal bridge would be needed. No downstream reduction is part of this review;
those arguments remain sketches. Stopped after the semantic controls and
compilation; no gate or human-only action taken.
