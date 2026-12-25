# r53 line `kocay`: handoff

Status words: nothing here is **checked**. Everything below is a local compiler artifact
(Scratch) or a **sketch**. No root was proposed; no gate command was run.

## Outcome

The full obligation compiled, with 0 `sorry`, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), on top of three modules that are checked on
`main`: `L_kelly_hom_count`, `L_kelly_edge_count`,
`L_conj_kelly_ulam__disconnected__iso_of_component_counts` (for `match_fibres`).

- Draft: `lean/Recon/Scratch/r53_kocay/kocay.lean` (717 lines, namespace `Recon.Scratch.Kocay`)
- Archive (byte-identical, `cmp` clean): `notes/sketches/r53_core/kocay/kocay.lean.txt`
  sha256 `22ba83e3b01e605510b091873fb7b810281bad683671ed573d073098246a963d`
- Statement-only probe (imports `Recon.Basic` alone, `namespace Recon.Statements`,
  `open SimpleGraph`): `lean/Recon/Scratch/r53_kocay/statement_probe.lean`, archived as
  `statement_probe.lean.txt`
- Compile: `cd lean && borg schedule run --label r53k -- lake env lean Recon/Scratch/r53_kocay/kocay.lean`
  exit 0, no warnings. Log with `#print axioms` output: `compile.log`.

## Route actually used (no cover coefficients, no induction)

Labelled counting instead of Kocay's `c(F1..Fk; X)` coefficients:

1. A hom `F →g G` with `|V(F)| = n` is injective or has a proper image. Non-injective homs
   decompose over proper vertex subsets and are matched by the checked proper-subset matching
   `L_kelly_hom_count.matching`. Holds for EVERY `F` (`card_noninj_eq`).
2. For `F` not connected, `hom(F, G)` is a product of hom counts from two induced pieces on
   fewer than `n` vertices, equal by checked `L_kelly_hom_count` (`card_hom_eq_of_not_reachable`).
3. Injective homs `F →g G` on `Fin n` are `|Aut F|` times the spanning copies
   (`card_inj_eq_copies_mul`); cancel `|Aut F| > 0`.

Literature: Kocay, *On reconstructing spanning subgraphs*, Ars Combin. 11 (1981) 301–313;
Tutte 1979 for spanning trees. Both UNVERIFIED (primary not read); the Lean does not depend
on them.

## Compiled names (whole proofs, not statement-only)

| Name | Says |
|---|---|
| `card_noninj_eq` | hypomorphic `G K`, any `F` on `Fin n`: equal numbers of non-injective homs |
| `card_hom_eq_of_not_reachable` | `¬ F.Reachable u v` ⇒ `Nat.card (F →g G) = Nat.card (F →g K)` |
| `card_inj_eq_copies_mul` | `#inj homs = Nat.card (Copies F G) * Nat.card (F ≃g F)` |
| `kocay_copies` | all `n`, `¬ F.Connected` ⇒ `Nat.card (Copies F G) = Nat.card (Copies F K)` |
| `kocay : S_kocay` | the target, `Set.ncard` form, `3 ≤ n` (hypothesis unused by the proof) |
| `disconnected_matching` | `∃ e : Disc G ≃ Disc K, ∀ H, Nonempty (H.1 ≃g (e H).1)` |
| `connected_spanning_count` | `3 ≤ n`: equal numbers of connected spanning subgraphs with exactly `j` edges, every `j` |
| `spanning_tree_count` | `3 ≤ n`: `{H | H ≤ G ∧ H.IsTree}.ncard = {H | H ≤ K ∧ H.IsTree}.ncard` |
| `spanning_forest_count` | instance of `kocay` for a non-connected acyclic `F` |
| `top_layer_identity` | any `F`: `hom(F,G) + s(F,K)·|Aut F| = hom(F,K) + s(F,G)·|Aut F|` |
| `iso_of_copy` | `3 ≤ n`, hypomorphic, one spanning copy of `G` in `K` ⇒ `Nonempty (G ≃g K)` |
| `reconstructible_of_not_connected` | sanity consumer; re-derives the already checked disconnected class |
| `hom_deficit` | `3 ≤ n`, hypomorphic, not isomorphic ⇒ `hom(G,K) + |Aut G| = hom(G,G)` |
| `iso_iff_hom_le` | hypomorphic: `Nonempty (G ≃g K) ↔ Nat.card (G →g G) ≤ Nat.card (G →g K)` |
| `conj_iff_core_hom` | `Recon.ReconstructionConjecture ↔ S_core_hom` (an equivalence: no difficulty removed) |
| `kocay_cover`, `kocay_cover_count : S_kocay_cover_count` | tuples of homs from patterns on `< n` vertices with connected union graph: equal counts |

`Copies F G := {H : SimpleGraph (Fin n) // H ≤ G ∧ Nonempty (H ≃g F)}`,
`Disc G := {H // H ≤ G ∧ ¬ H.Connected}`.

Spanning trees did not need Kirchhoff or forest counts: subtract the matched disconnected
subgraphs with `j` edges from all `C(|E|, j)` subgraphs with `j` edges (edge count from the
checked `L_kelly_edge_count`), then `isTree_iff_connected_and_card` at `j = n - 1`.

## Candidate root texts (all elaborate in `statement_probe.lean`; none proposed)

```lean
-- S_kocay (the requested target)
∀ n : ℕ, 3 ≤ n → ∀ G K : SimpleGraph (Fin n), Recon.Hypomorphic G K → ∀ F : SimpleGraph (Fin n), ¬ F.Connected → {H : SimpleGraph (Fin n) | H ≤ G ∧ Nonempty (H ≃g F)}.ncard = {H : SimpleGraph (Fin n) | H ≤ K ∧ Nonempty (H ≃g F)}.ncard
```

Others in the probe file: `S_kocay_connected_spanning_count`, `S_kocay_spanning_tree_count`,
`S_kocay_top_layer_identity`, `S_kocay_core_hom`, `S_kocay_cover_count`.

Fidelity notes for reviewers:
- `H ≤ G` on `Fin n` is a spanning subgraph (same vertex set, edge subset); isolated vertices
  of `F` are allowed and make `F` not connected.
- Both sets are finite (`SimpleGraph (Fin n)` is finite), so `Set.ncard` is the true count.
- `¬ F.Connected` on `Fin 0` is true for emptiness reasons; excluded by `3 ≤ n`.
- At `n = 2` the statement without `3 ≤ n` still holds (`kocay_copies` has no bound), so the
  `n = 2` anchor pair is not a counterexample to the unbounded form.

## To make it gate-ready (builder work, after reviews and approval)

- Strip the markdown headings from doc comments (the gate rejects every hash character).
- Rename the namespace to `Recon.Checked.L_<id>` and end with the one-line theorem.
- Sections F and G are independent of the `S_kocay` proof and can be cut or split into
  separate proof files; A to D suffice for `S_kocay`.

## Transfer check

Every step (proper-substructure matching, injective/non-injective split, product over a
disconnected pattern, edge count) is pure counting and has a verbatim analogue for digraphs,
tournaments and k-uniform hypergraphs. Hence all compiled statements transfer, and none can
close the core:

- `hom_deficit` is a real phenomenon in those settings: transitive `T3` and cyclic `C3` are
  hypomorphic tournaments on 3 vertices, and `hom(C3, T3) = 0 = hom(C3, C3) − |Aut C3| = 3 − 3`.
  So `S_core_hom` (no deficit for connected `G`) needs graph-specific input.
- The same pair shows the directed Hamiltonian cycle count is not recognizable for tournaments
  (0 versus 1). So the first place line `kocay` must use that the objects are graphs is the
  Hamiltonian cycle count; see the next obligation.

Graph-specific input a consumer must add: a classification of which connected spanning
graphs `X` can arise as a cover and with which multiplicity. For graphs with at most `n`
edges this is "connected on `n` vertices with `n` edges has exactly one cycle, and cycles of
a given length are all isomorphic". Tournaments break the second half (several orientation
types of a cycle).

## Not compiled

- Hamiltonian cycle count, characteristic polynomial, any count `s(F, ·)` for a connected `F`.
- Block-multiset form of Tutte's theorem (separable spanning subgraphs). Mathlib has no
  block decomposition API that I found; not attempted.
- Spanning trees of a fixed isomorphism type (connected `F`): open in this draft, and by
  `top_layer_identity` equivalent to `hom(T, G) = hom(T, K)` for the tree `T` on `Fin n`.

## Next obligation (one, fully quantified)

Consumer: Tutte's Hamiltonian cycle count, then the characteristic polynomial via
`top_layer_identity` at `F = cycleGraph n` (closed `n`-walk counts).

```lean
-- S_kocay_hamiltonian_hom_count (candidate; statement not yet compiled)
∀ n : ℕ, 3 ≤ n → ∀ G K : SimpleGraph (Fin n), Recon.Hypomorphic G K →
  Nat.card (SimpleGraph.cycleGraph n →g G) = Nat.card (SimpleGraph.cycleGraph n →g K)
```

Sketch of the route (paper, unreviewed): for `3 ≤ r < n` apply the compiled `kocay_cover` to
`B = (cycleGraph r, K2, …, K2)` with `n − r` copies of `K2`. A connected union on `Fin n` has
at least `n − 1` edges, while the tuple supplies at most `n`. A hom from `cycleGraph r` into a
forest covers at most `r / 2` edges, so the union is never a tree; hence the cycle maps
injectively, the edges are distinct and avoid it, and each connected spanning subgraph with
`n` edges whose cycle has length `r` is hit exactly `2r · (n − r)! · 2^(n − r)` times. With
`connected_spanning_count` at `j = n` this isolates the `r = n` term.

Missing lemma, the graph-specific step, to formalize first:

```lean
-- every connected graph on Fin n with exactly n edges contains exactly one cycle subgraph
∀ n : ℕ, 3 ≤ n → ∀ H : SimpleGraph (Fin n), H.Connected → H.edgeSet.ncard = n →
  ∃! C : SimpleGraph (Fin n), C ≤ H ∧ ∃ r : ℕ, 3 ≤ r ∧ ∃ S : Set (Fin n),
    Nonempty (C.induce S ≃g SimpleGraph.cycleGraph r) ∧ ∀ a b, C.Adj a b → a ∈ S ∧ b ∈ S
```

(Encoding of "cycle subgraph" is a proposal; a builder should probe it against
`SimpleGraph.Walk.IsCycle` and `isAcyclic_iff_forall_adj_isBridge` before fixing it.)
