# Round 50 red-team review: `StarConstant`, `RigidHubPlus`, `StarNormal` (R = `…__h1_cyclic__no_rigid_connected__r`)

Reviewer: Opus red team. Status: **nothing is checked and nothing was submitted.** This is a
development handoff, not acceptance. I made no desk, gate, git or borg write and did not edit
any author file. I ran no enumeration.

Files I added:
- `lean/Recon/Scratch/<R>/r50_review_probe.lean` (gitignored). It is a copy of
  `r50_star.lean` with the namespace renamed to `Recon.Scratch.R50Rev` and the `#print`
  lines dropped, plus three red-team probes. sha256 `e2150360…66c4`.
- An archive copy of that probe, `r50_review_probe.lean.txt`, in this directory.
- This review.

## Reproduction

- `r50_star.lean` has sha256 `fa51e8f4…7868`. It is byte-identical to `r50_star.lean.txt`
  (checked with `cmp`) and contains 0 `sorry`.
- The probe was compiled with `borg schedule run --label recon-review -- lake env lean
  …/r50_review_probe.lean`. It exits 0 in about 23 s with deprecation warnings only. Every
  printed declaration depends on `[propext, Classical.choice, Quot.sound]`.
- A root-level `example : StarConstant ↔ Recon.ClassReconstructible OneRigidR` typechecks, so
  the class predicate is the `ClassReconstructible` from `Basic.lean`.
- Dependencies, read on `origin/main` (= `63b0ff8`, an ancestor of HEAD), are all `checked`:
  `found_pair_deletion_descent`, `found_pinned_parity_reconstruction`,
  `found_pinned_normal_form`, `found_matching_twist_iso_cut`,
  `found_orbit_deletion_separation`, `found_matching_twist_normal_form` and `…__p`.
- `git diff origin/main` on `Checked/`, `Statements/`, `Basic.lean` and the Lake files is
  empty.
- The draft defines no local `card`, `Reconstructible` or instance.
- Nothing imports `S_R`, `__x` or any leaf, so the draft is not circular.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `starConstant_iff_recon`, fidelity of `OneRigidR` | **sound**. It is an instance of a generic lossless equivalence (probe `cutAll_iff`), so it carries no star-specific information. |
| 2 | `cut_of_iso` against the checked `found_matching_twist_iso_cut` | **sound** |
| 3 | `rigidHubPlus_reconstructible`, `rigidHubPlus_of_rigidHub`, `starBridge_reconstructible` | **sound** and not the round-46 pattern. Strictness and non-vacuity of the new part are **unclear**. |
| 4 | `starConstant_iff_starLocal`, `starConstant_iff_starNormal` | **sound**. `StarNormal` is an honest normal form but is equivalent to the class statement, not smaller. |
| 5 | Keep attacking? | See §5: "the H1-cyclic remainder is provably ML itself" is **not** supported by anything compiled. |

No concrete flaw was found in the Lean. One prose overstatement and one missed easy step are
noted in §1 and §5.

## 1. `starConstant_iff_recon`: sound, but generic

**The mp direction.** For `G ∈ OneRigidR`, take `reconstructibleOfAligned` and then
`alignedTwist`, which gives a `Q`. `StarConstant` then gives an `S` with an off-cut and a
constant star. `cut_of_flag` turns that into a global cut, and `isoOfGlobalCut` gives the
isomorphism.

**The mpr direction.**
- The given `K` has identically aligned cards. That is `Hypomorphic G K` with `σ = refl`, so
  reconstructibility gives `G ≃g K`.
- `cut_of_iso` then gives a global cut, which restricts to both `StarConstant` conclusions.
- The arbitrary `DecidableRel` instance is unified with the classical one by
  `Subsingleton.elim`, which is legitimate.
- Both directions use only hypotheses actually present. `hn` is used by `alignedTwist`.

**`OneRigidR` is faithful** to "real H1 + one moved vertex whose decorated quotient deletion
is asymmetric":
- `t` is an involutive automorphism;
- the span condition is literally the real-H1 text of the checked statements;
- `t u ≠ u` holds;
- `RigidAt` is the same text as part (b) of `found_pair_deletion_descent`: no nontrivial
  permutation of the other orbits preserving orbit sizes and every block count.

**`OneRigidR` is not empty.** By `rigidHubPlus_of_rigidHub` and `oneRigidR_of_oneRigid`, it
contains `RigidHub`. The round-48 review reproduced C19^5 − v in `RigidHub` (Python, not Lean).
So neither side of the equivalence is vacuously true.

**The claimed consequence holds.** `StarConstant` is not smaller than
`ClassReconstructible OneRigidR`; it is equivalent to it.

**The equivalence is not information about the star.** My probe `cutAll_iff` compiles. For
ANY side condition `P n G t`, it states:

> "every identically card-aligned matching twist of a real-H1 `(G, t)` with `P` is a global
> cut" ↔ `ClassReconstructible (∃ t, real H1 ∧ P)`.

The proof is the same five lines: `alignedTwist` + `isoOfGlobalCut` one way, `cut_of_iso` the
other.

`StarConstant`'s conclusion is equivalent to "global cut": `cut_of_flag` gives one direction
and restriction gives the other. So `StarConstant` was `Recon(OneRigidR)` by construction
already in round 48, and round 50 only made it explicit. The same is true of every cut-valued
statement in this twist framework, including the checked `__r__h`. The real content is the
following: under real H1 the twist encoding is lossless, so a localisation can only gain
through which hypotheses on `G` it may use. It cannot gain through the shape of the
conclusion.

**Minor (missed step, not a flaw).** Unclear item 4 of the handoff says real ⇒ integral H1
"was not compiled", as if it were a gap. That direction is the easy one. If `Sym ⊆ span(W ∪
D)`, then an integer `f ⊥ W ∪ D` is orthogonal to every `e_x + e_{t x}`, so
`f (t x) = −f x`. The only work is identifying the integral `w` recursion with the real walk
vectors. So `OneRigid = OneRigidR` should be cheap. I did not compile it.

## 2. `cut_of_iso`: sound

- The checked `S_found_matching_twist_iso_cut` uses a `Finset (Sym2)` encoding. In it,
  `twist Q = G Δ (comap rep Q)` and `Q ⊆ M`. For `e : twist Q ≃g G` it gives `Q = cut S` and
  `e = sw_S`.
- The draft re-does this in the `Tw`/`O t` encoding. It does not apply the checked theorem; it
  reuses the checked helpers `row_sum_eq` and `orbit_sep`.
  - `orbitwise_of_iso` gets `e x ∈ {x, t x}` from the walk vectors and degree, which are
    preserved by `e` and by the orbitwise swaps `p x`, and from real H1 via `orbit_sep`.
  - `cut_of_iso` sets `S := {orbits moved by e}`. `moved` shows this is orbit-consistent.
    `esw` gives `e = apexSw t S`, and `apexDiscrepancy` then forces `Q = δS ∩ M`.
- This is the same mathematical content as the checked statement, and no card hypothesis is
  used, as claimed.
- **Consequence for a failure: sound.** `not_rc_of_not_starConstant` compiles. A `StarConstant`
  failure yields some `G ∈ OneRigidR` and a hypomorphic non-isomorphic `H` with n ≥ 3.
- "The twist `K` of a B-witness is never `≅ G`" is the contrapositive of `cut_of_iso` and is
  correct.
- The McKay n ≤ 13 bound is cited and marked UNVERIFIED, which is correct practice.

## 3. `RigidHubPlus` and `StarBridge`: sound; strictness unclear

**The logic is sound.**
- `star_flip`:
  - `Bad p` is "`p` is `MOne`-reachable from a matching neighbour of `u` with wrong
    discrepancy".
  - `Bad` is `t`-invariant because `MOne` contains the `a = t b` edges.
  - `Bad` is constant across every off-orbit matching edge, which `mOne_adj_of_match`
    provides.
  - So `S' = S xor Bad` is still an off-cut, and `hloc` makes every neighbour good.
- `cut_of_flag` then repairs `orb(u)`.
- `step_rho` is the round-48 step, isolated, and is valid for any off-cut `S` because the
  auxiliary witness `S'` comes from descent (b) at `u'`.
- Descent (b) is always applied to its frozen statement (`.2`) with `hk` and `hi` derived in
  the file, not assumed.

**It is not the round-46 pattern.**
- `RigidHubPlus` has the same existentials as `RigidHub`: `∃ t` (integral H1), `∃ u` (moved,
  rigid) and `∃ u'` inside `Step` (moved, rigid, other orbits, `MOff`-reachability).
- The only change is an extra antecedent `(MOne t G u).Reachable x y`. That is a relation
  fixed by `(G, t, u)`, not a free choice, so it weakens the class hypothesis honestly.
- `StarBridge` uses only the same-orbit step, so its reconstruction rests on descent (b) at
  one bridge-hub orbit plus component flips. That is consistent, not cheap. In the degenerate
  case where `u` has no matching neighbour, `Q` never touches `orb(u)` and descent (b) alone
  gives the global cut. That is also honest.

**Exact strictness (my probe `rigidHub_iff`, compiled).** Every `Step` stays inside one
component of `M − orb(u)` (`step_reach`, `chain_reach`). So

> `RigidHub n G ↔ ∃ t u, [RigidHubPlus body] ∧ (all matching neighbours of u are pairwise
> MOne-reachable)`.

In one sentence: `RigidHubPlus ∖ RigidHub` consists of the graphs where, for every witness
`(t, u)`, the orbit of `u` separates its own matching neighbours into at least two components
of `M − orb(u)`, with the round-48 chain still holding inside each component. Such graphs look
plausible (a rigid cut-orbit of the orbit matching graph), but no member is known.
`StarBridge ∖ RigidHub` has the same status.

Neither class is known to meet `__x` or `RBody`. As the round-48 review noted, no member of
`RBody` is known at all, so enlarging these side classes has unknown value for the leaf.

## 4. `StarLocal` and `StarNormal`: sound; honest; equivalent, not smaller

- **`starConstant_iff_starLocal`.**
  - Forward: `offCut_diff` shows two off-cuts differ by a function constant on
    `MOne`-components, and `local_aux` transports the discrepancy equality.
  - Backward: descent (b) supplies an `S`, `StarLocal` applies to it, then `star_flip`.
  - Correct. `StarLocal`'s `∀ S` is not stronger than `∃ S`, because of `offCut_diff`.
  - The handoff's reading, "every cycle of `M` through `orb(u)` is `Q`-even", is right:
    `Rho x ↔ Rho y` is `Q(u,x) ⊕ Q(u,y) = S(x) ⊕ S(y) =` the `Q`-parity of the path.
- **`starNormal_of_starLocal`** takes `S = ∅`. Then `hsupp` is exactly the off-cut, and the
  conclusion reduces to `Q(u,x) ↔ Q(u,y)`. Correct.
- **`starLocal_of_starNormal`** swaps sheets by `S`. `K' = K.comap sw_S` is again an
  identically aligned twist (`cards'` composes with the `t`-automorphism of `G` on swapped
  orbits). The new twist is `Q' = (Q ⊕ δS) ∩ M`, and `hS` makes it supported on the star.
  Correct.
- **Honest.** The hypotheses are not vacuous: `Q = ∅` satisfies them trivially, and
  nontrivial star-supported `Q` are not excluded by any hypothesis. The conclusion is not
  implied by the hypotheses through any shortcut I could find.
- **Equivalent, not smaller.** By the compiled chain,
  `StarNormal ↔ StarConstant ↔ ClassReconstructible OneRigidR`.
- **What it does gain.** The adversary is narrowed: `K` differs from `G` only on edges at `u`
  and `t u`, on a set `J` of matching-neighbour orbits. In particular `K − u` and `G − u`
  are two one-vertex re-attachments of `t u` to the common `G − u − t u`. That is a genuine
  normal form for an attacker to work with. It is not a reduction in logical strength.

## 5. Keep attacking?

What compiles is `StarConstant ↔ StarNormal ↔ ClassReconstructible OneRigidR`. Probe
`cutAll_iff` shows this kind of equivalence holds for any side condition. So it says nothing
about the H1-cyclic remainder `__x`, and in particular it does not show that `__x` "is ML
itself".

`__x` is `ClassReconstructible` of a class carrying many extra conjuncts:
- the D2 metric conditions;
- "every integral-H1 involution has a cyclic matching graph";
- the negated `__p` (for every integral-H1 `τ` and rigid `u`, p2 or p3 fails);
- the negated `__q` and `__g`;
- ¬`RigidHub`.

`StarConstant` discards all of these. The relevant target for `__x` is therefore
`Recon(X ∩ OneRigid)`, which `StarConstant` implies but which is not known to be equivalent
to it. The remainder `X ∖ OneRigid` (no rigid orbit at all) is untouched either way.

So there is still a reason to continue, but only in one form: attack `StarNormal` relativised
to `X`, and in particular use ¬PIN. Inside `X`, a rigid `u` must fail p2 (unique partner at
`t u`) or p3 (degree parity), and the handoff's hand remark 3 is a concrete route to weakening
p3. Attacking `StarConstant` or `StarNormal` unrelativised has no localisation gain by
`cutAll_iff`: it is literally reconstructing `OneRigidR`.

If the `X` hypotheses cannot be brought to bear on the star at `u` (no Lean statement using
¬PIN at `u` is in sight), I would release the one-rigid-orbit line with reason
`missing_lemma` and target the exact statement "`StarNormal` + pinned card map at `t u`
(p2), without p3". It has no compiled consumer yet.
