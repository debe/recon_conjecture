# Independent back-translation: `kelly_hom_count`

## Lean-only reading (written before consulting the desk or author material)

For every pair of natural numbers `n` and `k`, take any two simple graphs `G`
and `H` with vertex set `Fin n` and any simple graph `F` with vertex set `Fin k`.
If `k` is strictly less than `n` and there exists a bijection of host vertices
that pairs each induced vertex-deleted card of `G` with an isomorphic card of
`H`, then the number of graph homomorphisms from `F` to `G` equals the number
from `F` to `H`. These are all adjacency-preserving vertex functions, counted
individually; injectivity and preservation of nonedges are not required. There
is no additional assumption about the host order, the pattern being nonempty,
or any graph being connected.

## Comparison with `statement_en`

- `n` and `k` are universally quantified natural numbers; `G` and `H` both
  range over `SimpleGraph (Fin n)`, and `F` ranges over `SimpleGraph (Fin k)`.
  The English uses the same labelled vertex types, not arbitrary vertex types
  or sets of graphs modulo isomorphism. Putting `∀ F` before the two
  implications is equivalent to asking for equality for every `F` under
  those hypotheses: neither hypothesis depends on `F`.
- `Recon.Hypomorphic` is existence of a vertex bijection with a `Nonempty`
  graph-isomorphism type at each paired card. This is multiset deck equality,
  not just equality of sets of cards: the bijection matches occurrences, and
  the per-card isomorphisms need not come from one isomorphism of the hosts.
  No equality of counts, extra witness, or host isomorphism is assumed.
- In Mathlib's `Combinatorics/SimpleGraph/Maps.lean`, `F →g G` is
  `SimpleGraph.Hom`, the relation homomorphism `RelHom F.Adj G.Adj`. It is
  distinct from the notation for embeddings (`↪g`) and isomorphisms (`≃g`).
  A homomorphism is determined by its underlying `Fin k → Fin n` function,
  so its type is finite. Thus `Nat.card` gives the ordinary count, not the
  zero convention for infinite types. For a two-vertex edgeless pattern and
  a three-vertex edgeless host, all nine functions are homomorphisms, including
  maps collapsing the two vertices; only six are embeddings. A nonedge of
  this pattern may also map to an edge in a different host. No quotient by
  pattern or host automorphisms is present.
- The size bound is strict (`k < n`), not `k ≤ n`; there is no separate
  `3 ≤ n`. At `n = 0` no `k` qualifies. At `n = 1`, only `k = 0` qualifies and
  there is one map to either host. At `n = 2`, `k = 0` again gives one map
  and `k = 1` gives two to either host. These cases include the hypomorphic
  pair of an edge and two isolated vertices at `n = 2`. If `k = n = 2` were
  admitted, the edge pattern would give two homomorphisms to the edge and
  none to the edgeless host. There is no analogous failure within the stated
  size bound at those orders.
- The empty pattern is included whenever `n > 0`, and disconnected patterns
  are included whenever their order is less than `n`. There is no
  connectivity, decidable-adjacency, or nonemptiness hypothesis. The premise
  is not vacuous in general: hypomorphism is reflexive and `k < n` is
  satisfiable.

## Downstream use (separate from fidelity)

The author handoff names the proper-size hom-count premise of t4's Theorem K
and endpoint-theta counting identities as intended consumers. The conclusion
is an input of the advertised kind when a consumer's pattern has strictly
fewer vertices than the host and the required maps are unrestricted graph
homomorphisms. It does not supply counts for equal-order patterns or extra
endpoint constraints as stated. The downstream arguments remain sketches;
this review does not certify a reduction of those targets or the root.

## Commands and results

- `awk '/^def S_kelly_hom_count :/{inside=1} inside && /^$/{exit} inside {print}' lean/Recon/Statements/S_kelly_hom_count.lean` extracted the declaration without the English comment. Read `lean/Recon/Basic.lean` before writing the Lean-only reading above.
- `python3 tools/desk.py status kelly_hom_count` exited 0 after that reading was saved; the root was proposed and not human-approved. Compared the exact declaration with `statement_en`.
- `python3 tools/freehand/fleet.py doctor` exited 0 and reported the local setup ready.
- From `lean/`, `lake env lean Recon/Statements/S_kelly_hom_count.lean` exited 0. `lake env lean Recon/Scratch/kelly_hom_count/fidelity_sol_backtranslation.lean` initially exited 1 on the name `FunLike.coe_injective`; using the pinned name `DFunLike.coe_injective` fixed the private probe. The rerun exited 0, checking finiteness of the counted type and definitional unfolding of the proposition. This probe does not assert the proposition as a theorem.
- From `lean/`, `lake env lean Recon/Scratch/kelly_hom_count/b1.lean` exited 0 on the unmodified author draft. This is local compilation only, not a gate verdict or a checked result.

**Verdict: pass.** No concrete mismatch or missing lemma for fidelity. Stopped
at the completed back-translation and compiler reproduction; no gate or
human-only action was taken.
