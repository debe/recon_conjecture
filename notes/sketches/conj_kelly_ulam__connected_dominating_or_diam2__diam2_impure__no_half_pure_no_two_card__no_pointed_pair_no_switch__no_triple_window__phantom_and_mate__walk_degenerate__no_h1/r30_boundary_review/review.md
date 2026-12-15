# Round 30: independent boundary-card review

**Verdict:** no type or proof flaw found in the complete local draft. Lean 4.36.0
compiled `Recon.R30Astra2Review.boundaryCardExclusion` at the exact original
`BoundaryCardExclusion` type. The standalone Scratch source matches the author
source byte for byte (SHA-256
`5a24c17eb9ca707ec020952fbae83e1273d06fb8dae5bc4a8adfe234791c9f59`). The
1,146-byte proposition declaration and the copied normalization and row/link
definitions match `r30_astra2_review.lean`. From `lean/`,
`lake env lean Recon/Scratch/$STEP/r30_boundary_review.lean` exited 0 with no
Lean diagnostics. A separate `lake env lean --stdin` run queried its type and
axioms, also exit 0: only `propext`, `Classical.choice`, `Quot.sound`.
Commands and comparisons are in `reproduce.log`.

The target is frozen on `origin/main` (`a4a277a`; local `main` is `7f39f25`),
and the direct `…__pointed_pair_symmetric` module is checked and unchanged
since `2113de6`. It supplies `extE`, `extE_a`, and `extE_adj`. There are no
Scratch imports, circular assumptions, placeholders, or added hypotheses. The
frozen statement is imported but not used as a declaration or premise, and
`runObstruction` is not used. This is not a gate submission or checked increment.

## Source audit

- **Normalization and choice (lines 235–298).** Set `p = extE (e x)`,
  `A = G.comap p.symm`, `r = p ∘ extE(e y)⁻¹`, and `β = σ ∘ p⁻¹`.
  The pivot cards give off-hole agreement at `u` for `A` and at `v` for
  `A.comap r`. Distinct holes force `r v ≠ u`; the assumed three-cycle and
  support orient it `u → v → z → u`. Put `t = f w`, `B(a) = H.Adj t a`.
  The exclusions of `u,v,z` from the hole cycle give `B u ↔ B v`.
  Pulling back by `f⁻¹` and folding `u` to the outside label `z` preserve
  the complement of that cycle, hence both `j,k` are outside. If `j` is
  `u` or `v`, `k` cannot also be one of them by the input mismatch; choose
  `h = k, c = j` in that case, and `h = j, c = k` otherwise. This gives
  `¬ (B h ↔ B c)`, `c ≠ h`, and `t ≠ h`. The conclusion is existential in
  this orientation; it does not require `h ≠ z`.
- **Which card and which endpoints (lines 227–231, 284–320).** `fill_hole`
  is `extE_a` at the original hole `p⁻¹ a`, so `f w = β w` and
  `q s = β s = h`. In particular `s = β⁻¹ h = p(σ⁻¹ h)`, not the target
  label `h` in general. Since `p⁻¹ u = x` and `p⁻¹ z = y`, `β u = u` and
  `β z = v`; the chosen `h` gives `s ≠ w,u,z`, not necessarily `s ≠ v`.
  In either proposed placement, both images `t,c` differ from `q s`, so
  both source endpoints differ from `s`. This, not survival in the first
  card or agreement of the fills, licenses `fill_off` for `q`. In the
  reversed orientation `H.adj_comm` gives the same bit `B c`.
- **Fold and link (lines 97–108, 159–193, 245–256, 299–307).** For
  `a = pos f w i`, membership in the pivot-free cycle licenses the fold
  at `a`. Writing `ρ(b) = if b = u then z else b`, `b` outside the cycle
  and `z` outside imply `ρ(b)` outside. With `i ≤ lastPos f w`, the
  iteration transports the source bit `A.Adj a b` to `B(τ^[i](ρ(b)))`.
  Its successor step uses the `f`-card only at a predecessor index
  strictly before `lastPos` and an outside inverse column. Thus it
  does not apply the `f`-card at its deleted vertex, even at the last
  row; no minimum cycle length is assumed. The specified `ColumnLink`
  transports that bit to `B h`: its generators use the `u,v` row tie at
  indices up to `lastPos`, and the equivalence closure preserves the
  iff. No link existence or closure under an extra `τ` is assumed.

## Exact limit

This is a genuine two-map restriction on **one other actual card**: its
unordered preimage pair of `{t,c}` cannot be a cycle row and an outside
column satisfying the displayed link to `h`. The adjacency content is
exactly that the same surviving source pair cannot transport to two
*different* bits. The theorem excludes that placement, not the input
mismatch; it does not constrain a placement merely because it crosses the
cycle boundary. It neither puts the preimage pair across the cut nor forces
the link. Both endpoints in one block or an unlinked outside column are
not ruled out, without asserting those alternatives are realized.

The author handoff accurately limits the claim. Neither a pivot-free `w`,
a boundary mismatch, nor a conflicting placement is forced. The missing
step is to derive a conflict or an actual whole-graph repair despite these
possibilities. This theorem does not inhabit `Recon.R30Astra2.ThreeCycleBothHoles`
(and that proposition requests `Nonempty (G ≃g H)`); it does not force the
relative three-cycle or either support premise for the frozen target.
Stopped on completion of independent reproduction and scope review.
