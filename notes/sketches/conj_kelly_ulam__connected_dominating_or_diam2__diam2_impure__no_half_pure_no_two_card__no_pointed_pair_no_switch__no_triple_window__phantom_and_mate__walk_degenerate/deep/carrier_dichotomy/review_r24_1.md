# Red-team review r24_1: fixed-vertex carrier dichotomy (Line A)

Reviewer: red team (independent). Status words: the draft is a **local compiler artifact**.
Nothing is checked, submitted or proposed. This review is a development handoff, not acceptance.

## Reproduction

- Draft `lean/Recon/Scratch/<step>/deep_carrier_dichotomy_r24_1.lean`, sha256
  `dfe4e11f426e7c76f091e78907b408dbf76bf74a8c5369a9691a159488b96a44` (matches the handoff).
- `cd lean && lake env lean Recon/Scratch/<step>/deep_carrier_dichotomy_r24_1.lean`: no output, exit 0.
- Scratchpad copy with the `CarrierTargets` namespace pasted verbatim from `carrier_targets.lean`,
  then `example : CarrierTargets.CarrierDichotomy := CarrierDichotomyR24.carrier_dichotomy`
  and `example (hB : CarrierTargets.ExoticMovesNeighbourhood) :=
  CarrierDichotomyR24.carrier_or_moving_exotic_of_line_b hB`: both elaborate, exit 0.
- Print-axioms on `two_involutions`, `carrier_dichotomy`, `carrier_dichotomy_strong`,
  `carrier_of_no_exotic`, `carrier_or_moving_exotic_of_line_b`: `propext`, `Classical.choice`,
  `Quot.sound` only.
- Control file `..._r24_1_control.lean`: exit 0; `first_alternative_can_fail` uses the same three axioms.
- Token scan of both files (sorry/admit/axiom/native_decide/set_option/hash/double quote/
  opaque/instance/attribute): clean. Imports are `Mathlib` and `Recon.Basic` only, so no circular
  import and no use of any Scratch or unchecked declaration.

## Statement check against the assigned obligation

The theorem `carrier_dichotomy` is the assigned Prop binder for binder: same `n, G, K, τ`, the same
involution and τ-invariance hypotheses for both graphs, `τ x = x`, `Nonempty (card K x ≃g card G x)`,
and the same two disjuncts. Nothing is hidden: there are no extra hypotheses, no `variable`s, and
`restr` is an honest construction (τ restricted to `{x}ᶜ`), not a Prop definition used in place of
a proof. This is a complete proof, not a statement probe.

Paper correspondence (C1.6 (c) + C1.14 (a) at a τ-fixed vertex, Y′ = K − x, τ′ = τ|K−x):
- "w ≠ τ" is encoded as `∃ v, (w v).1 ≠ τ v.1`. The paper also says w ∉ E. That is not lost: an
  orbitwise w with |Fix w| = |Fix τ| equals τ, since Fix τ ⊆ Fix w and equal finite counts force equality.
- Commuting with τ is encoded as `u = τ v → w u = τ (w v)`, which is correct.
- The fixed-count hypothesis of C1.14 (a) (|Fix τ′| = |F_Y|) holds automatically, because the same τ
  acts on the same vertex set `{x}ᶜ`. The handoff says so correctly.
- The NI hypothesis of `carrier_of_no_exotic` is classically equivalent to the negation of the
  second disjunct, and it matches the paper's NI(Y).

## Attacks tried

1. **Vacuity.**
   - The first disjunct is not always true: the control (n = 5, τ = (01), x = 4, G = edge 01,
     K = edge 23) is a checked-by-compiler instance where it fails. I verified it by hand. An
     equivariant g must send τ-fixed 2 to a τ-fixed endpoint of the edge 01, and none exists.
   - The second disjunct is not always true: for τ = id, w would need n − 1 fixed points, so
     w = id = τ.
   - The hypotheses are satisfiable (the control satisfies them).
   - So neither branch is trivial.
2. **Edge cases.**
   - n = 0: there is no x, so the statement is vacuous.
   - n = 1: the card is empty, and the first disjunct holds trivially.
   - In `two_involutions`, the even branch needs s ≥ 1 (r = 2s > 0, guarded by `orderOf_pos`) and
     s < r for `pow_ne_one_of_lt_orderOf`. Both are discharged.
   - The finiteness of `Aut(card)` comes from `Finite.of_injective` on coe functions, which is correct.
3. **Dihedral algebra.** I re-derived the two conjugators by hand.
   - r = 2s+1: ρ^{s+1}θ = τρ^{s+1}.
   - r = 2s with s = 2t: ρ^{-t}τ = (τρ^s)ρ^{-t}.
   - r = 2s with s = 2t+1: ρ^{-t}θ = (τρ^s)ρ^{-t}.

   All are consistent with τρτ = ρ⁻¹. This route is simpler than the 2-part decomposition in
   C1.6 (c), and it is sound.
4. **Weakened target.** The final form drops the conjugacy information, but `carrier_dichotomy_strong`
   keeps it: w is the transport of τ along a card map K−x → G−x or an automorphism of G−x. The
   assigned target is met exactly, and the stronger form is available to consumers.
5. **Conditional glue (item 5).** `hB` is the Line B Prop verbatim, taken as a binder and labelled
   CONDITIONAL in both the docstring and the handoff. It is not misreported as a result.
6. **Line B (the named next obligation): an attack on truth.** I found no counterexample, and the
   sketch in the handoff is correct. Let ŵ be w extended by x ↦ x.
   - ŵ is an automorphism of G. Inside the card it uses the induced adjacency. At x it uses exactly
     the `hpres` hypothesis `G.Adj x v ↔ G.Adj x (w v)`.
   - ŵ commutes with τ because τx = x.
   - CO then gives ŵ v ∈ {v, τv}.
   - So Fix τ ⊆ Fix w on the card, and equal ncard of finite sets gives Fix τ = Fix w.
   - For v ∉ Fix τ, w v ≠ v, so w v = τ v.

   Line B is therefore a short formal target: build the `G ≃g G` extension on `Fin n` and use
   `Set.eq_of_subset_of_ncard_le`.

## Concrete flaw

None found. I found no wrong inference, Lean mismatch, hidden binder, circularity or vacuity.

## Non-flaw caveats (for the consumer)

- **Downstream use is paper-only.** The route from this lemma to the leased frozen step (C1.15 →
  C1.12 → ML → the walk_degenerate class) consists of refereed sketches. No kernel-checked
  reduction connects `carrier_dichotomy` to any frozen step, and the leased step's statement does
  not mention τ at all.
- **No gate path today.** There is no frozen `S_` target, so it cannot be gate-checked. To count,
  it needs a root proposal in `found`, two fidelity passes and human approval.
- **Relation to checked Lemma S.** `carrier_of_no_exotic` generalises part (3) of the checked
  `found_orbitwise_involution_rigidity` from CO to NI, at fixed-vertex cards. It does not depend
  on that lemma.

## Recommendation

**propose.** First compile Line B, which is short; this makes
`carrier_or_moving_exotic_of_line_b` unconditional. Then propose the dichotomy, possibly bundled
with Line B, as a `found` root. For example: under CO, at a τ-fixed vertex, an equivariant card map
exists, or there is an exotic involution moving N(x). Do not treat it as progress on the leased
step until a kernel-checked reduction consumes it.
