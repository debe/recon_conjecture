# Round 33 builder handoff: inverse family, no anchor

**Stop reason: `missing_lemma` (mathematical, not an API gap).** I stopped early
at the reformulation barrier. Reversing the actual family preserves the full
all-alignment comparison, and the proposed dual realignment requires the
inverse of precisely the same legal row one would need on the source side.
No anchor was forced. The attempt keeps every binder of
`Recon.R32Astra.AnchorAtMin`; `Residual n G` and nonisomorphism are in the goal
context, but the compiled argument does not use either, or any `no_h1`-specific
assumption. In particular it never assumes `Residual n H`.

## Consumer and complete local artifacts

The immediate consumer is the support-and-hole part of
`Recon.R32Collision.Completion` at an arbitrary nonpivot support hole, via the
copied `Recon.R32Astra.supported_diagonal_iff`. `ForceCompletion` additionally
requires the surviving-pair adjacency tests; it connects to `B1` through the
copied `forcing_iff_B1`. The anchor is necessary, not full completion. The
original `AnchorAtMin` Prop elaborates, and `anchorAtMin : AnchorAtMin` is an
unsuccessful theorem attempt, not a local proof of that Prop.

`source.lean.txt` has the entire r32 Astra source as its prefix, copied and
recompiled, not imported. The complete added declarations are:

- `castSource`, `extE_castSource`, `extE_symm`, `inverseFamily`,
  `filled_inverse`, `filled_inverse_pivot`: the inverse uses alignment `σ.symm`.
  The equality `σ.apply_symm_apply v` changes the **source** hole of the
  inverted row, from `σ (σ.symm v)` to `v`. The range hole is already `σ.symm v`.
  The filled inverse is exactly the inverse of the original filled permutation.
- `inverse_mem_Dfin`, `inverse_pair_card`: writing `P = extE (e x)` and
  `Q = extE (e y)`, the inverse disagreement set `D'` is the image of the
  original disagreement set `D` by `P`. The cardinal transport uses the
  actual bijection given by `P` and the existing `support_card` on both sides.
- `inverse_globalMin`, `inverse_globalMin_iff`: both directions test the
  inverse of an **arbitrary competing** family at its transported comparison
  holes; neither direction assumes the competing alignment equals the original.
- `inverse_exterior_iff`: for an already given full card isomorphism `f`, its
  filled map agrees with `P` on the exterior of `D` iff the filled map of
  `f.symm` agrees with `P.symm` on the exterior of `D'`. This supplies no row.

The only imports are `Mathlib`, the frozen `Recon.Statements.S_<step>` module,
and `Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric`.
`Recon.Basic` supplies `card` through those imports. The pointed-pair-symmetric
ledger entry is checked on `origin/main` at `0281819`; I inspected its
`extE`, `extE_a`, `extE_ne`, `extE_adj`, and `isoOn`. The new inverse code uses
`extE` and its hole/survivor evaluation API. `isoOn` is used in the recompiled
r32 source, not to manufacture a new row for this attempt.

## Exact remaining goal

Set `w = P z`. Under the assumed bad anchor, `w ∈ D'` but `σ z ∉ D'`.
At the exterior point `σ z` the available inverse row at `σ z` maps to `z`,
whereas the inverse pivot maps to `P.symm (σ z)`, outside `D`. Thus the actual
inverse row has the wrong source hole and already disagrees on the exterior.
The attempt calls the compiled `blocks_realignment` if given a **whole**
`card H w ≃g card G z` row agreeing with the inverse pivot on the exterior.
Such a row would collide with the inverse pivot at the interior point `w`
by hole evaluation. The source hole `w` differs from `σ x` and the target
hole `z` differs from `σ.symm (σ x)`, so the installation would be legal.
Lean accepts this conditional tactic branch, not the row's existence.
By `inverse_exterior_iff`, the needed row inverts to `card G z ≃g card H (P z)`
agreeing with `P` on the original exterior. This is the same unresolved
construction in the original direction; the supplied forward row at `z`
has target `σ z`, not `P z`. There is no reason from the transport to produce
this witness. Indeed minimality forbids it regardless of the bad-anchor
assumption, so this is a sufficient contradiction bridge **under** that
assumption, not a generic existence lemma to pursue. No marginal coupling
or cut row from a no-reachability branch was used.

The fully quantified missing bridge **for this attempted realignment** is
below, in the import and namespace context of the archived source (open
`SimpleGraph`, `Recon.R32Collision`, `Recon.R33Build` and the checked helper
namespace named above). This is a specification of the failure, not an
assertion that a witness was built:

```lean
∀ (n : ℕ), 3 ≤ n → ∀ G H : SimpleGraph (Fin n),
  Residual n G → ¬ Nonempty (G ≃g H) →
  ∀ (σ : Equiv.Perm (Fin n)) (e : Family G H σ) (x y : Fin n),
    x ≠ y → GlobalMinAll e x y → ∀ z, z ∈ Dfin e x y → z ≠ x → z ≠ y →
      (extE (e x)).symm (σ z) ∉ Dfin e x y →
      ∃ f : Recon.card H (extE (e x) z) ≃g Recon.card G z,
        ∀ b, b ∉ Dfin (inverseFamily e) (σ x) (σ y) →
          extE f b = extE (inverseFamily e (σ x)) b
```

Exact final Lean diagnostic at `r33_build_attempt.lean:802:52`:

```text
⊢ ∃ f, ∀ b ∉ Dfin (inverseFamily e) (σ x) (σ y), (extE f) b = (extE (inverseFamily e (σ x))) b
```

The full diagnostic with all locals is in `attempt.log`. The type of its
existential binder is `Recon.card H w ≃g Recon.card G z`.

## Reproduction

`STEP` is this directory's parent ID. Scratch files are
`lean/Recon/Scratch/$STEP/r33_build.lean` and `r33_build_attempt.lean`, identical
to the corresponding `source.lean.txt` and `attempt.lean.txt` archives.

- `initial.log`: `(cd lean && lake env lean Recon/Scratch/$STEP/r33_build_attempt.lean)`
  on the fixed statement before additions, exit **1**, single goal `False`
  after assuming a bad anchor.
- `source.log`: `(cd lean && lake env lean Recon/Scratch/$STEP/r33_build.lean)`
  on the auxiliary source, exit **0**, no diagnostics.
- `attempt.log`: `(cd lean && lake env lean Recon/Scratch/$STEP/r33_build_attempt.lean)`
  on the final attempt, exit **1**, single unsolved legal-row goal above.
- `axioms_suffix.lean.txt`, `axioms.log`: concatenate the auxiliary archive
  and suffix and pipe to `(cd lean && lake env lean --stdin)`, exit **0**.
  Reported axiom sets are subsets of `propext`, `Classical.choice`, `Quot.sound`.
  The failed target was not included in this query.
- `provenance.log`: archive digests and read-only lease ref observation;
  start and end refs match the parent holder's lease.

No gate operation, submission, checked claim, or shared state mutation.
