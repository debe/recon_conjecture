# Round 30 independent artifact review (Sol)

**Verdict: no formal flaw found that blocks Astra.** The complete local
helpers reproduce. `ThreeCycleBothHoles` is an **open proposition**, not a
completed theorem or a reduction of the frozen target. It is a smaller
forbidden **configuration**: it asks only about a full deck family with a
specified pair whose relative permutation is a three-cycle moving both
aligned holes. It drops the residual class restriction, so it is not merely
a logical weakening of that class's frozen statement. No argument here
forces the existence of such a near collision (under even one choice of
alignment and family), or even support exactly three, in a hypothetical
nonisomorphic pair in the residual. Pattern exclusion alone would leave that
separate forcing problem open.

## Reproduction and imports

- `r30_fullcard_build/source.lean.txt` and the author Scratch file match byte
  for byte (`cmp`: exit 0); SHA-256
  `cde1bab8244add16c96456d5583b45093efb3df44d3a9fda2487a19205b644cb`.
  The review Scratch, `r30_build_review.lean` in the same step, contains all
  29,814 bytes unchanged followed only by diagnostics. Its SHA-256 is
  `8e23ff4c633df5eda6368210e0999d204949c853a778cd109db12af3ba5d6f41`.
- `cd lean && lake env lean Recon/Scratch/$STEP/r30_build_review.lean`
  exited 0 (Lean 4.36.0, no warnings). `#print axioms` for all 33 declarations
  (27 lemmas and six definitions/abbreviations) returned only subsets of
  `{propext, Classical.choice, Quot.sound}`. No placeholders, circular
  imports, or paper assumptions. Diagnostics for the `def : Prop` concern its
  elaboration only, not its truth.
- `cat "$A/source.lean.txt" "$A/probes.txt" | (cd lean && lake env lean --stdin)`
  (`A` = author artifact directory) exited 1, at the two `exact?` calls. The
  second final context contains the arbitrary family `e`, separation
  `hsep`, trace identities, and `hdiff`, with goal `False`; it is not a
  missing API or a failure of a completed helper. There is no frozen-target
  theorem in the successful source.
- Imports are Mathlib, the frozen statement module, and the checked
  `…__pointed_pair_symmetric` module for the generic filled-equivalence and
  degree APIs (`extE`, `extE_a`, `extE_adj`, `deg_extE`, `deg_T0`, `ncard_sum`).
  The last uses checked edge-count / card-plus-degree imports, not the
  pointed-pair hypothesis. The dependency is checked on main `2113de6`;
  the relevant file diff to `a4a277a` exited 0. No Scratch imports. The source
  note credits the initial coset criterion to Ille–Kocay (2008), Lemma 1.8;
  the Lean helper relies on the degree identities, not the citation, and
  the criterion itself supplies no existence of a collision.

## Fidelity of the complete helpers

- Write `p_x = extE (e x)`, source to target; `A_x = G.comap p_x.symm`
  lives on target labels. The actual restriction is `A_x = H` off `σ x`.
  `targetRel (e x) (e y) = p_x ∘ p_y⁻¹` acts on the target, with
  `A_x.comap r = A_y` and `r(σ y) ≠ σ x` (otherwise `x = y`). In the
  source-coset lemma the equation is `p_x = p_y ∘ a` with `a ∈ Aut(G)`.
  This is the orbit of the right action by precomposition, **left coset**
  `p_y Aut(G)` under multiplication by composition. The two restrictions
  cover all pairs except `{x,a⁻¹(y)}`, which is fixed by degree transfer.
- For a transposition moving one hole, the off-hole restrictions and
  undirected symmetry fix all but the root pair in the missing row, and
  that pair follows from the transferred degree at the fixed hole. Moving
  both holes is already excluded by `r(σ y) ≠ σ x`. For a swap fixing both
  holes, its moved labels have equal degree contributions outside the two
  hole rows. If their first-row bit difference is `ε` and second-row
  difference `η`, the one-row edit has square-sum difference `2 ε η`
  (old minus new). The degree census forces `ε = 0` or `η = 0`; one lift is
  then `H`. Identity (`swap a a`) is also covered. A nonidentity permutation
  has support at least two, and support two means a swap, so the actual
  inverse maps disagree at three or more target labels. This is not a
  claimed metric on cosets.
- `simultaneous_separation` has an arbitrary `(e : ∀ t, card G t ≃g
  card H (σ t))`, just as the open proposition does. Its separate `hσ`
  is redundant with `e` and gives only pointwise existence. There is no
  selected coherent family, shared map on overlaps, residual-class premise,
  or degree preservation by each fill across the whole vertex set.
- With both holes moved, the cycle must be `u ↦ v ↦ z ↦ u`, fixing the
  exterior. The two restrictions give traces `(X,Y,X)` in `A_x` and
  `(Y,Y,X)` in `H`. The shared internal bit is `[H.uz] = [A_x.uv]`;
  cancel it in the degree at `u` to get `|X| − |Y| = [H.uv] − [A_x.uz]`.
  Pointwise trace equality, not just equal sizes, gives
  `A_x.comap (swap v z) = H`. Thus a nonisomorphic pair requires a trace
  difference at some exterior vertex. The boundary equation is a separate
  compiled lemma, not packaged in `threecycle_noniso_exchange`. At `n = 3`
  the exterior is empty so equality of traces is vacuous and the gluing
  applies; `n ≤ 2` is outside the deck helpers' size assumption. No
  positive-degree or connectedness hypothesis is implicit.

## Existing hand control and analogue limits

In the given path control the filled maps are `id` at source `x` and
`(x y z)⁻¹` at source `z` (target `y`). Directly, the pullback off `y`
retains `x–v₀` and `z–u₀` plus the original exterior path; the identity
works off `x`. Each graph has seven edges and sorted degrees
`(4,3,2,1,1,1,1,1)`. A census alignment swaps `y,z` and `u₀,v₀`, fixing the
other labels. The distinct traces `{u₀}` and `{v₀}` have equal sizes.
The unique degree-four vertices have three versus two leaf neighbours.
Deleting the unique degree-three vertex gives component sizes `(4,2,1)`
versus `(5,1,1)`. These are the unique four-edge cards, hence the full decks
differ. This is a local hand control, **not** a deck mate or conjecture
counterexample.

For tournaments a missing pair can reverse orientation without changing
arc count, so this undirected edge-count/degree transfer cannot determine
the missing orientation as written. For uniformity ≥ 3 the undetermined
hyperedges can all contain both holes but have different remaining vertices;
counting them need not identify their incidences, and the two-row degree
calculation does not carry over. For infinite graphs the transport and
support arguments still make sense, but edge-cardinal equality need not
separate one missing edge, and the finite integer deck identity and square
sums are not supplied even by local finiteness. These are limits of this
argument, not claims about all possible analogue criteria.

Stopped on completion of review. Read-only lease queries returned exit 0
and the live holder `debe/r30-fullcard` until `2026-12-14 09:52:23 UTC`.
No heartbeat, gate, ledger write, protected edit, or graph search. No new
checked result. Full diagnostics and input hashes are in `reproduce.log`.
