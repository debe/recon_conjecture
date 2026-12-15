# Round 30, Astra sitting 1 — exterior deletion balance

**Formal handoff; `missing_lemma`.** `Recon.R30Astra1.exteriorBudget` has a complete local Lean proof. It gives a necessary full-family condition for the particular relative three-cycle, one that the builder’s two-card hand control violates. `ThreeCycleBothHoles` itself elaborates only as a proposition; its proof attempt leaves an unsolved goal. There is no forcing of a three-cycle, no reduction of the frozen `no_h1` leaf, no gate submission and no checked increment.

## What the actual exterior cards force

Put `u = σ x`, `v = σ y`, `r = pₓ ∘ pᵧ⁻¹`, `z = r v`, and `W = V \ {u,v,z}`. Write `A = G.comap pₓ.symm`, `K = H`. The following works both for these graphs and for their complements. For the chosen mode let `X = N_A(u) ∩ W`, `Y = N_A(v) ∩ W`, and put

```
a = [A.Adj u v]    b = [A.Adj u z]    c = [A.Adj v z]    d = [K.Adj u v].
```

The two cards give exterior rows `(X,Y,X)` in `A` and `(Y,Y,X)` in `K`, with `[K.Adj u z] = a` and `[K.Adj v z] = c`. For `B ⊆ W`, write `C(B) = Σ_{T⊆B, T clique in A} q^|T|`, including the empty clique. For `S ⊆ W`, abbreviate `Cₓ = C(S∩X)`, `Cᵧ = C(S∩Y)`, `Cᵢ = C(S∩X∩Y)`. The compiled finite sums `exposed(S)` and `doubled(S)` are, term by term,

```
Δ(S) = q(Cₓ−Cᵧ) + q²(bCₓ−dCᵧ) + q³ ac(b−d)Cᵢ,
E(S) = (2q+q²b)Cₓ − (2q+q²d)Cᵧ.
```

Let `β = σ ∘ pₓ⁻¹` on the normalized labels, and **`π = β ∘ swap(v,z)`**. This permutes *holes*, not vertices of a common exterior under every card map. `π` fixes `u,v`; it need not fix `z` or preserve `W`. With `P(t)` the unmarked clique sum of the **target card** `K−t`, the local theorem gives, for every integer `q`:

```
P(πw) − P(w) = Δ(W\{w})   for each w∈W,
P(πz) − P(z) = E(W).
```

Consequently on **any** `π`-invariant `J ⊆ W∪{z}`, the sum of the exterior defects over `J \ {z}`, plus `E(W)` if `z∈J`, is zero. This applies to each orbit, not just to the sum over all vertices. The same `π` works for both modes and every `q`.

Why this uses more than degrees: at exterior hole `w`, `actual_panel` takes the **actual** isomorphism `e (pₓ⁻¹ w)` and transports every clique in the unmarked `A−w` to one in `K−βw`. It does not send an `X`-clique to an `X`-clique by assumption. In each original labelling separately, `panel_differences` splits the sum by which of the three named labels participate. Subtracting these expansions gives `Δ`. At the exceptional label the comparison is `A−v` against `K−z`, each with just two duplicate traces; that gives `E`. Finiteness lets the potential differences telescope on invariant sets. No holonomy, coloured descent, automorphism, or rigidity premise is used.

**Provided control, hand calculation only.** In the builder’s path `a—u₀—v₀—b—c`, use the complement mode (independent sets of the original). The polynomials on `W\{u₀}` and `W\{v₀}` respectively are `(1+q)(1+3q+q²)` (isolated vertex plus a three-vertex path) and `(1+2q)²` (two independent edges as components). The difference is `q³`. Summing the analogous difference after one exterior deletion gives `2q³`: each order-`j` set survives `5−j` such deletions. Here the original three markers are independent, so in the complement `b=d=1`. For the entire residual set `J=W∪{z}`, which is invariant since `π` fixes the two omitted labels, the required zero is instead

```
q(1+q)·2q³ + (2q+q²)·q³ = 4q⁴ + 3q⁵.
```

At `q=1` this is **7**, independent of how the remaining labels are paired. Thus the obstruction rejects this control even though its edge and degree data match. This calculation is not a Lean theorem about a new example; no graph search or sampling was run.

## Formal boundary and next obligation

`types.lean.txt` gives both exact quantified Lean types, verbatim from the source. The one missing theorem remains:

```lean
∀ (n : ℕ), 3 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
  (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n), x ≠ y →
  (targetRel (e x) (e y)).IsThreeCycle →
  σ x ∈ (targetRel (e x) (e y)).support → σ y ∈ (targetRel (e x) (e y)).support →
  Nonempty (G ≃g H)
```

**Precise blocker: cancellation within the residual deletion orbits.** In the failed probe, `threecycle_noniso_exchange` supplies an exterior `w` with unequal incidences under `¬ Nonempty (G ≃g H)`. The term for `T={w}` in `Δ(W)` at `q=1` is nonzero (`hterm` in `blocker.log`); it is absent after deleting `w`. The probe attempts to separate the graphs by finding an invariant set with nonzero *total* defect. The compiler reaches exactly

```lean
⊢ ∃ anti q, ∃ J ⊆ insert z W,
    Finset.map π.toEmbedding J = J ∧ flux A H u v z anti q J ≠ 0
```

with the full family `e`, `hterm`, and the compiled universal zero identity `hzero` in scope. A nonzero summand does not preclude cancellation by other exterior vertices, clique sizes or the exceptional card. I have no noncircular reason that a nonisomorphic candidate admitting the card maps would produce this separator. In particular, I do **not** assert that these unmarked clique profiles determine the coloured exterior, or that satisfying them suffices for isomorphism. The missing obligation is to exclude a nonisomorphic *profile-balanced* exchange using the actual cards, not to make all maps agree or infer `X=Y` in this labelling.

## Sources and reproduction

- Mathematical base `2113de6`; working HEAD `dafeb73` adds no Lean changes. The imports are exactly `Mathlib`, `Recon.Statements.S_<STEP>`, and `Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric`. The last has a checked record at `2113de6`; the new theorem uses its `extE`, `extE_a` and `extE_adj`. The failed equal-trace branch also uses its degree/counting facts via locally copied builder lemmas. No other Scratch module or notebook is imported. The builder’s source hash and independent exit-0 compilation are in `builder_recompile.log`.
- `r30_astra1.lean`: `ThreeCycleBothHoles` at line 14, new exact necessary condition `ExteriorBudget` at 159, `panel_differences` at 293, `actual_panel` at 349, complete `exteriorBudget` at 399. `source.lean.txt` is byte-identical to this final Scratch source. `statement.lean.txt`/`statement.log` record the **earlier statement-only** compilation. Mathlib ingredients include `SimpleGraph.isClique_insert_of_notMem`, `Finset.sum_powerset_insert`, `Finset.sum_equiv`, `Equiv.finsetCongr`, `Finset.sum_map`, and `Finset.add_sum_erase`.
- `r30_astra1_axioms.lean` is `source.lean.txt` followed by `axioms_suffix.lean.txt`. All complete declarations in the main source were inspected: the final theorem’s dependencies are `[propext, Classical.choice, Quot.sound]`. `r30_astra1_api.lean` is the API probe (`api.lean.txt`). `compile.log` has their hashes, compiler output and exits. `r30_astra1_blocker.lean` is the intentionally incomplete direct attempt (`blocker.lean.txt` and `blocker.log`), with remaining builder helpers reproduced in-source.

```sh
STEP=conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1
cd lean
lake env lean "Recon/Scratch/$STEP/r30_fullcard_build.lean"    # exit 0
lake env lean "Recon/Scratch/$STEP/r30_astra1.lean"           # exit 0, no output
lake env lean "Recon/Scratch/$STEP/r30_astra1_axioms.lean"    # exit 0
lake env lean "Recon/Scratch/$STEP/r30_astra1_api.lean"       # exit 0
lake env lean "Recon/Scratch/$STEP/r30_astra1_blocker.lean"   # exit 1, missing separator
```

**Scope.** The marker expansion uses a single undirected bit per pair and a single adjacency trace per marker. Counting underlying cliques of a tournament forgets every orientation; counting oriented subtournaments would not have the same factors. Hyperedges through two markers and an exterior vertex are independent data, not products of the pair bits used here. On infinite trees neither the sums over all card subsets nor the finite-orbit cancellation is available in this form. Even for finite simple graphs this is only an obstruction. The initial coset criterion is Ille–Kocay, *Graph Reconstruction by Permutations* (2008), Lemma 1.8, p. 324, as documented in `notes/literature/r30_fullcard/source.md`; no novelty claim or inference from the inaccessible Kocay (1988) text.

**Stop:** first useful formal handoff and a mathematical gap in the attempted separator, within the allowance. Parent lease renewed at 07:52 UTC; sitting finished before the 30-minute heartbeat interval. No gate, desk state transition, borg message, or shipping operation.
