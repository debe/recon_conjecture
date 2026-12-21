# Round 33 — resumed independent B1 artifact review

**Verdict:** The inverse-family, all-alignment minimum, and exterior-agreement
lemmas compile locally and have the claimed scope. The unchanged
`AnchorAtMin` theorem attempt still fails at one existential. The exact
requested row is **forbidden already by minimality**, without assuming a bad
anchor; I reproduced that fact with a short independent Lean probe working
first in the original direction. There is no new substantive forcing condition
on anchors, no new B1 case closed, and no gate operation.

## Reproduction and statement fidelity

Review `HEAD` and `origin/main`: `0281819acc6d96e4950ca65bc671b58625e963e1`.
The resumed lease and byte comparisons are in [provenance.log](provenance.log).
The first 43,641 bytes of the r33 source are the entire r32 Astra source,
unchanged. The full 47,884-byte r33 auxiliary source is in turn the exact prefix
of the 49,472-byte attempt. The review axiom file is the exact concatenation of
the r33 auxiliary source and the 603-byte builder query suffix. Earlier review
provenance and Scratch copies were preserved. See [SHA-256 manifest](sha256sums.txt)
and [toolchain and import verification](imports.log).

These are the only direct imports of the source and all the review copies:

```lean
import Mathlib
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric
```

The statement is frozen and the pointed-pair-symmetric dependency is checked on
`origin/main`; both worktree files match that ref. `Recon.Basic` supplies the
vertex-deleted `card` transitively. The r32 material is copied and recompiled,
not an imported checked dependency. No successful file imports the failed
target or assumes its conclusion. The archived `Residual` body is exactly the
argument of `ClassReconstructible` in the frozen file; `frozen_class` compiles
by `rfl`. This is a match of the class predicate, **not** a B1-to-frozen theorem
in the reviewed source. The brief's reference to a local B1/frozen reformulation
should not be read as such a declaration here: the actual local equivalences
in this file are `frozen_class` and `forcing_iff_B1`, with different endpoints.

The untouched original local target (r32 source lines 377–381, attempted at
r33 line 802) is:

```lean
def AnchorAtMin : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ G H : SimpleGraph (Fin n), Residual n G → ¬ Nonempty (G ≃g H) →
    ∀ (σ : Equiv.Perm (Fin n)) (e : Family G H σ) (x y : Fin n),
      x ≠ y → GlobalMinAll e x y → ∀ z, z ∈ Dfin e x y → z ≠ x → z ≠ y →
        (extE (e x)).symm (σ z) ∈ Dfin e x y
```

`Family G H σ` is an actual row `card G t ≃g card H (σ t)` for each `t`.
`Residual n G` applies only to G, as in the frozen statement; no
`Residual n H` appears in the new code. The auxiliary duality uses neither
residual membership nor nonisomorphism nor `3 ≤ n`. The failed target retains
those binders and both nonpivot inequalities; the conditional realignment
branch does not use the stronger hypotheses. There is no hidden appeal to
the pointed-pair class theorem in that branch.

Commands run with Lean 4.36.0, using `STEP` for this file's enclosing step ID:
`(cd lean && lake env lean Recon/Scratch/$STEP/<file>.lean)`. Source and attempt
copies come directly from `../r33_build/{source,attempt}.lean.txt`; make the
axiom and negative review copies by appending the respective suffix to the
unchanged auxiliary source. Full command lines and exits are in the logs:

| Scratch basename | Result |
|---|---|
| `r33_review_resume_source.lean` | [exit 0](source.log), no diagnostics |
| `r33_review_resume_attempt.lean` | [exit 1](attempt.log), one unsolved goal at 802:52 |
| `r33_review_resume_axioms.lean` | [exit 0](axioms.log); 13 queries, only subsets of `propext`, `Classical.choice`, `Quot.sound` |
| `r33_review_resume_negative.lean` | [exit 0](negative.log); both new lemmas use only those three axioms |

The query suffix covers the auxiliary declarations, not the failed target.
The review probe's [initial log](negative_initial.log) records a dependent
rewrite failure in the reviewer-added code only; the final
[probe suffix](negative_suffix.lean.txt) uses injectivity on a composed
point equality instead and has no such diagnostic. The initial suffix is
archived separately as `negative_initial_suffix.lean.txt`.

## Check of the inverse transport

Let `P = extE (e x)`, `Q = extE (e y)`, `D = Dfin e x y`, and
`D' = Dfin (inverseFamily e) (σ x) (σ y)`. At inverse source hole `b`,
`(e (σ⁻¹ b)).symm` initially has source `card H (σ (σ⁻¹ b))` and target
`card G (σ⁻¹ b)`. `castSource` changes only that source index by equality;
it cannot retarget or alter any filled image. `extE_symm` checks the hole
separately from survivors. Therefore at the two transported holes the filled
maps are precisely `P⁻¹` and `Q⁻¹`.

- `inverse_mem_Dfin` tests `P⁻¹ b ≠ Q⁻¹ b`, equivalent to
  `P (P⁻¹ b) ≠ Q (P⁻¹ b)`. Thus `D' = P(D)`. `inverse_pair_card` uses
  `P` as a genuine finset bijection and `support_card` on both sides; no
  equality of the actual support sets is needed.
- `GlobalMinAll` compares relative-support cardinality against **every**
  alignment, actual family for that alignment, and distinct pair. In the
  forward direction, `inverse_globalMin` takes arbitrary `τ`, `f : Family H G τ`,
  and `a ≠ c`, and tests the source bound on `τ.symm`, `inverseFamily f`,
  `τ a ≠ τ c`. In the reverse direction, `inverse_globalMin_iff` takes
  arbitrary `τ`, `f : Family G H τ`, and `a ≠ c`, and tests the inverse
  bound on the same transported data in the opposite graph order. Each
  comparison rewrites the competing cardinality by `inverse_pair_card`,
  and the original pair's cardinality is likewise unchanged. Neither
  direction restricts `τ` relative to `σ`; neither needs equality of a
  double-inverted family with its starting family.
- `inverse_exterior_iff` is for an **already supplied** full card
  isomorphism `f : card G u ≃g card H v`. For `F = extE f`, forward
  agreement `F a = P a` at all `a ∉ D` is exactly inverse agreement
  `F⁻¹ b = P⁻¹ b` at all `b ∉ D'`: use `b = P a` in one direction
  and `a = P⁻¹ b` in the other. The condition includes every exterior
  point of the filled maps, not just survivor points selected one at a
  time. There is no extra hole/adjacency hypothesis beyond the full row
  type, and no existence conclusion.

## The failed row and why it is forbidden

The open existential is exactly the following (`w := P z`), with the original
hypotheses and `ht : P.symm (σ z) ∉ D` in context:

```lean
∃ f : Recon.card H w ≃g Recon.card G z,
  ∀ b, b ∉ Dfin (inverseFamily e) (σ x) (σ y) →
    extE f b = extE (inverseFamily e (σ x)) b
```

`z ∈ D` gives `w ∈ D'`; `ht` gives `σ z ∉ D'`, so `w ≠ σ z`.
The actual inverse row at `σ z` goes to target hole `z`, but has the
wrong source hole. Its filled image at `σ z` is `z`, distinct from the
inverse pivot image `P⁻¹(σ z)` by `ht` and `z ∈ D`; it disagrees on the
exterior. The actual inverse row at `w` has the right source hole but its
target hole is `σ⁻¹ w ≠ z`. Neither row can be used as the missing row by
reindexing. Under inversion the missing row would be `card G z ≃g card H w`
with exterior agreement with `P`, not the original `e z : card G z ≃g card H (σ z)`.

The attempted `suffices` continuation is valid conditional on that whole row.
In inverse coordinates, compare the candidate row at `w` with the pivot at
`σ x`: `w ≠ σ x` by injectivity of `P` and `z ≠ x`, and target hole
`z ≠ σ⁻¹(σ x) = x`. Both filled maps send the interior point `w` to `z`,
the candidate by hole evaluation. With exterior agreement, the realigned
pair's disagreement is contained in `D'` and misses `w`. The copied
`blocks_realignment` really installs the full row: `install_row` swaps the
matched holes and uses a composition of actual rows for the displaced hole,
while preserving the indicated pivot. The pair being compared has distinct
holes, so all-alignment minimality applies to that resulting family. There
is no requirement that `w` differ from `σ y`: the new comparison is against
`σ x`, not the old pair.

For an independent check, `no_forward_row_at_pivot_image` starts with
**only** `GlobalMinAll e x y`, `z ∈ D`, and `z ≠ x`. It applies
`blocks_realignment` on the original side: the proposed forward row's hole
image `P z` differs from `σ x` by injectivity, and its filled map agrees with
`P` at interior `z` automatically (`extE_a`). The second compiled probe lemma,
`no_requested_inverse_row`, uses `inverse_exterior_iff` on the inverse of
any alleged witness to obtain precisely that forbidden forward row. Neither
lemma uses `ht`, `z ≠ y`, or residual membership of either graph. In particular
this verifies nonexistence of the **specified exterior-agreeing** row, not
nonexistence of arbitrarily mapped card isomorphisms between those holes.

Consequently the builder's missing implication `bad anchor → requested row`
is sufficient as a contradiction bridge, but under the retained base
hypotheses (which already imply `¬ requested row`) it is logically equivalent
to ruling out the bad anchor. Merely asking for the row is not a smaller
existence problem; the compiled negative statement does not eliminate `ht`.
No side of the new duality supplies an independent residual-specific constraint.
The particular attempt is blocked by a mathematical obligation, not an API
issue. I found no missing hypothesis in the inverse lemmas or overstatement in
the builder's nonexistence warning; any reading that treats this conditional
branch or the duality as anchor forcing is unwarranted.

## Scope and stopping reason

The copied `supported_diagonal_iff` still handles exactly the support-and-hole
part of `Completion` given the anchor, not surviving-pair adjacency.
`forcing_iff_B1` already dispatches the pivot holes using `e x` and `e y`
when needed; they are not new r33 cases. At an arbitrary nonpivot support
hole even the anchor still lacks a local theorem body; `ForceCompletion`
still needs a single simultaneous legal row to the matched target `σ z`.
For boundary perspective, a bad anchor would require distinct `x,y,z,t`
where `t = P⁻¹(σ z)`: `t` is exterior, `z` interior, and if `t` were either
pivot, exterior agreement and hole evaluation would contradict injectivity
of `σ`. This is not a newly closed case. The inverse/negative lemmas do not
use connectivity, degrees or nonempty neighborhoods and require no extra
case for disconnected graphs or isolated vertices.

Assigned reproduction and artifact review complete; stop at the reformulation
barrier. No new proof attack, enumeration, literature search, or gate/desk
write. Nothing here changes the frozen step's status.
