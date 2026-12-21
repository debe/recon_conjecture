# Round 33: direct B1 anchor attempt

Start: 2026-12-19T20:49:28+00:00.
User request: attack and proceed with B1. Scope is one bounded direct build, not a
new deep campaign: Sol/high, 12 minutes work / 15 minutes process cap, followed by
one independent Sol review if there is an artifact. No Astra sitting, literature
sweep, support-size ladder, graph enumeration, or second builder is authorized.

Base: origin/main `0281819`; branch `debe/round-33-b1-anchor`.
Holder: `debe/r33-b1-anchor`, 60-minute lease. Borg inbox was read, intent announced,
setup doctor passed. Main checkout was prevented by pre-existing manual edits;
branching directly from fetched origin/main preserved those edits. Existing
`CLAUDE.md`, `docs/lean-first.md` changes and `.omp/` are excluded from this round.

## Target and change of approach

Frozen step: `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1`. B1 is the exact `Recon.R32Collision.B1` formulation in
`../r32_astra_continue/source.lean.txt`. It is still open. The earlier round-30 archive describes a local equivalence
to the frozen class, a reformulation rather than a smaller reconstruction result.
That bridge is not a declaration in the r32/r33 source reviewed here:
`frozen_class` checks predicate equality, while `forcing_iff_B1` connects
`ForceCompletion` to B1; neither is a B1-to-frozen theorem in this source.

The first obligation is the existing `Recon.R32Astra.AnchorAtMin`:

```lean
forall (n : Nat), 3 <= n -> forall G H : SimpleGraph (Fin n),
  Residual n G -> Not (Nonempty (G ≃g H)) ->
  forall (σ : Equiv.Perm (Fin n)) (e : Family G H σ) (x y : Fin n),
    x ≠ y -> GlobalMinAll e x y ->
    forall z, z ∈ Dfin e x y -> z ≠ x -> z ≠ y ->
      (extE (e x)).symm (σ z) ∈ Dfin e x y
```

This is the necessary support-and-hole condition for `Completion`; the local
`supported_diagonal_iff` identifies that consumer. It does NOT supply adjacency
completion, so even an anchor proof would not close B1.

Round 32's failed marginal-to-joint inference is closed. This attempt instead
checks whether reversing the ACTUAL card family and transporting all-alignment
minimality, together with a genuinely legal card realignment, forces this anchor.
No symmetry of the residual predicate is assumed: it applies to G only. Every
constructed row must be a graph isomorphism on its full surviving domain. The
worker must stop if inverse minimality merely restates the same obstruction;
a dual reformulation is not a forcing result. If extra mathematical input is
needed, return the exact failed goal rather than another open-ended attack.

## Dependencies and outputs

The pointed-pair-symmetric module and extE/isoOn helpers are checked on main.
Round 30--32 archives remain local formal artifacts even though notes are merged;
copy and compile anything used, and distinguish it from checked imports. Frozen
predicate fidelity must be retained. No gate submission of an auxiliary Prop.

Builder outputs: `../r33_build/`, Scratch `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r33_build*.lean`.
Independent review outputs: `../r33_review/`, separate `r33_review*.lean` files.
The parent alone owns desk changes, heartbeats, git, and shipping. No claim is
checked unless gate-accepted, CI-green and merged on main.
