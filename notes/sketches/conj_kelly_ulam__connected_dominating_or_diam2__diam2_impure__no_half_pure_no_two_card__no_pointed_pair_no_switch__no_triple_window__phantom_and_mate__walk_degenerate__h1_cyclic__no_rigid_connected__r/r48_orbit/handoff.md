# Round 48 handoff: rigid pair deletions glued along the matching graph (R = `…__h1_cyclic__no_rigid_connected__r`)

Status: **nothing checked, nothing submitted, no gate command run, no desk write.** Everything
below is a local compiler artifact (Scratch) or is marked as computation / hand remark. `S_R` is
not closed.

## Verdict

- **A sub-class of D2H1 closes locally.** `rigidHub_reconstructible : Recon.ClassReconstructible RigidHub`
  compiles with a full proof (no `sorry`; axioms `propext, Classical.choice, Quot.sound`).
  Special case `TwoRigid ⊆ RigidHub` (`rigidHub_of_twoRigid`, `twoRigid_reconstructible`).
- **Mechanism (all n).** The checked `found_pair_deletion_descent` (part b) says: at a two-vertex
  orbit `i` whose decorated quotient deletion is asymmetric, a card-aligned matching twist `Q`
  is a cut off `i` (witness `S_i`), so `Q + δS_i ⊆ star(i)`. With a second such orbit `i'`,
  `δ(S_i Δ S_i') ⊆ star(i) ∪ star(i')`, hence `S_i Δ S_i'` is constant on each component of the
  matching graph minus `{i, i'}`. If all matching neighbours of `i` lie in one such component
  (and `i'` is not one of them), `Q + δS_i` is `∅` or all of `star(i) = δ{i}`: `Q` is a cut.
  The new part is pure cut-space bookkeeping (`cut_of_flag`, `cut_of_rigid_hub`); all
  reconstruction content is in checked theorems.
- **C19^5 − v lies in `TwoRigid`** (computation, not Lean): all 19 graphs C_n^k − v of round 44
  table 5 satisfy the literal hypotheses (84 witness pairs (u, u') for C19^5 − v; 8 of its 9
  orbits have an asymmetric quotient deletion). `sanity_cycle_powers.py.txt`, output in
  `compile.log`. Hand remark on why it misses `__p`: p2 fails by ambient symmetry
  (G−u−2u ≅ G−u−τu); `TwoRigid` needs neither p2 nor p3.
- **This does not move the rounds 16–27 wall.** It removes from `S_R` exactly the graphs where the
  checked descent fires at a hub orbit and at enough auxiliary orbits. New exact remainder:
  `statement_iff_rest : S_R ↔ Recon.ClassReconstructible (D2H1 ∧ ¬ RigidHub)` and
  `statement_iff_cardOrbitwise_rest : S_R ↔ CardOrbitwiseOn (D2H1 ∧ ¬ RigidHub)` (both compiled).

## Files

Command: `cd lean && lake env lean Recon/Scratch/<R>/<file>.lean`; both exit 0 (`compile.log`
here, with sha256). Copies here are byte-identical (`cmp`): `r48_core.lean.txt`,
`r48_orbit.lean.txt`. `gen.py.txt` assembles `r48_orbit.lean` from `r41_cardmap.lean`
(namespace renamed) + `r48_core.lean` + `r48_tail.lean.txt`.

| File | Lines | Content |
|---|---|---|
| `r48_core.lean` | 303 | self-contained core: `cut_of_flag`, `cut_of_rigid_hub`, `RigidHub`, `rigidHub_reconstructible`, `TwoRigid`, `rigidHub_of_twoRigid`, `twoRigid_reconstructible`. Free of gate-forbidden words, `#` commands and double quotes; not gate-shaped (Scratch namespace, no target). |
| `r48_orbit.lean` | 1401 | round 41 file + core + `cardOrbitwiseOn_rigidHub`, `cardOrbitwiseOn_twoRigid`, `statement_iff_rest`, `statement_iff_cardOrbitwise_rest`, `reduction_shape`, `statement_of_rest`, `StarConstant` (def only), `OneRigid`, `oneRigid_reconstructible_of_starConstant`; 14 `#print axioms` lines |

Imports of the core beyond Mathlib (status checked, verified with `desk.py`):
`L_found_pinned_parity_reconstruction` (helpers `alignedTwist`, `isoOfGlobalCut`,
`reconstructibleOfAligned`; it imports `L_found_pair_deletion_descent` and
`L_found_pinned_normal_form`, whose `O`, `atO`, `D`, `block`, `Tw`, `apexMatch`,
`apexMatchLeft` are used) and `L_<…no_rigid_connected>__p` (helper `real_of_integral`).
`r48_orbit.lean` adds the imports of round 41.

## Statements (all compiled with proofs unless marked)

```lean
-- Checked-library abbreviations: O t = orbits, atO t x = orbit of x,
-- apexMatch t G x y = (atO t x ≠ atO t y ∧ t x ≠ x ∧ t y ≠ y ∧ ¬ (G.Adj x y ↔ G.Adj x (t y)))
abbrev RigidAt t G (i : O t) : Prop :=
  ∀ d : D t i ≃ D t i, (∀ p, p.val.val.card = (d p).val.val.card) →
    (∀ p q, block t G p.val q.val = block t G (d p).val (d q).val) → ∀ p, d p = p
abbrev MOff t G u u' : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => a = t b ∨ (apexMatch t G a b ∧ atO t a ≠ atO t u ∧
    atO t a ≠ atO t u' ∧ atO t b ≠ atO t u ∧ atO t b ≠ atO t u'))
abbrev Step t G u a b : Prop :=
  apexMatch t G u a ∧ apexMatch t G u b ∧ (atO t a = atO t b ∨ ∃ u', t u' ≠ u' ∧
    atO t u ≠ atO t u' ∧ atO t a ≠ atO t u' ∧ atO t b ≠ atO t u' ∧ RigidAt t G (atO t u') ∧
    (MOff t G u u').Reachable a b)

theorem cut_of_flag (ht : Function.Involutive t) (hg : ∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y)
    (qs : ∀ p q, Q p q → Q q p) (qm : ∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y)
    (u : Fin n) (S : Set (O t))
    (hS : ∀ x y, atO t x ≠ atO t u → atO t y ≠ atO t u → apexMatch t G x y →
      (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S)))
    (hρ : ∀ x y, apexMatch t G u x → apexMatch t G u y →
      ((Q (atO t u) (atO t x) ↔ atO t x ∈ S) ↔ (Q (atO t u) (atO t y) ↔ atO t y ∈ S))) :
    ∃ S2 : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
      apexMatch t G x y ∧ ¬ (atO t x ∈ S2 ↔ atO t y ∈ S2)

theorem cut_of_rigid_hub [DecidableRel G.Adj] (ht) (hg) (hspan : <real H1>) (qs) (qm)
    (tw : Tw (G := G) (K := K) Q) (cards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v))
    (u : Fin n) (hu : t u ≠ u) (qa : RigidAt t G (atO t u))
    (hconn : ∀ x y, apexMatch t G u x → apexMatch t G u y → Relation.TransGen (Step t G u) x y) :
    ∃ S : Set (O t), ∀ x y, Q (atO t x) (atO t y) ↔
      apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S)

theorem rigidHub_reconstructible : Recon.ClassReconstructible RigidHub
theorem rigidHub_of_twoRigid (n) (G : SimpleGraph (Fin n)) : TwoRigid n G → RigidHub n G
theorem twoRigid_reconstructible : Recon.ClassReconstructible TwoRigid
theorem statement_iff_rest : S_R ↔ Recon.ClassReconstructible (fun n G => D2H1 n G ∧ ¬ RigidHub n G)
theorem statement_iff_cardOrbitwise_rest : S_R ↔ CardOrbitwiseOn (fun n G => D2H1 n G ∧ ¬ RigidHub n G)
theorem reduction_shape : Recon.ClassReconstructible RigidHub →
    Recon.ClassReconstructible (fun n G => RBody n G ∧ ¬ RigidHub n G) → S_R
```

`RigidHub` and `TwoRigid` are written in statement style (`by classical exact ∃ t, … let orb …`,
no checked-library abbreviations, same `let` chain as clause p); their text is in
`r48_core.lean`. In words:

- `TwoRigid n G`: an involutive automorphism `t` with integral H1; moved `u`, `u'` in different
  orbits whose block is not a perfect matching; decorated quotient (orbit sizes, all block
  counts) asymmetric after deleting the orbit of `u`, and after deleting the orbit of `u'`; any
  two matching neighbours of `u` are joined in the matching graph with both orbits removed.
- `RigidHub n G`: `t` with integral H1; moved `u` with asymmetric quotient deletion; any two
  matching neighbours of `u` are linked by a chain of matching neighbours of `u` whose
  consecutive members lie in one orbit, or are joined in the matching graph minus the orbits of
  `u` and of some further moved `u'` (not the orbit of either member) with asymmetric quotient
  deletion. Covers also: a hub with matching neighbours in at most one orbit (no second orbit
  needed), and hubs whose rigid auxiliaries are themselves matching neighbours (three or more).

## Relation to the step tree

- Not a reduction of `<R>` (id at the 200-character cap); `reduction_shape` is the by-cases
  implication a reduction would use, children `RigidHub` (provable, this file) and
  `RBody ∧ ¬ RigidHub`.
- To count, `Recon.ClassReconstructible RigidHub` (or the cut form of `cut_of_rigid_hub`, in the
  style of `found_pinned_degree_parity_cut`) has to be proposed as a root, pass two fidelity
  reviews and human approval, then be built from `r48_core.lean` (wrap in
  `namespace Recon.Checked.L_<id>`, end with the one-line theorem).
- Overlap: `RigidHub` and clause p share the rigid quotient deletion; p adds p2 (unique partner)
  and p3 (odd-order parity), `RigidHub` adds a gluing chain instead. No containment either way
  was compiled. Whether `RigidHub` meets `RBody` is unknown (no member of `RBody` is known at
  all); the 19 cycle powers are in `RigidHub ∩ D2H1` (computed) but in other checked classes
  too (round 44).

## Transfer check (infinite graphs, tournaments, 3-uniform hypergraphs)

The new step (`cut_of_flag`, the gluing in `cut_of_rigid_hub`) is F2 cut-space logic and would
go through verbatim in all three settings, so it cannot finish anything alone. It does not:
finiteness and undirected simple graphs enter only through the checked inputs
(`found_matching_twist_normal_form`: walk vectors and symmetric rows; `found_pair_deletion_descent`:
fixed-point Kelly parity, orbit-deletion separation under H1). Nothing here bears on graphs
without a rigid quotient deletion.

## Unclear / not done

1. Membership of C19^5 − v in `TwoRigid` and `D2H1` is computed (Python; H1 in rational-rank form
   modulo a prime, which implies integral H1 by a hand argument), not compiled in Lean.
2. Size of the remainder `D2H1 ∧ ¬ RigidHub` is unknown. Graphs with no rigid quotient deletion
   (a quotient symmetry surviving every orbit deletion) are untouched.
3. Round 17 (paper, C1.4 repair) claims the descent needs only signed asymmetry at `i`; with a
   checked version of that, `RigidAt` could be weakened in both classes. UNVERIFIED here; a
   direct derivation from the checked part (a) was not found.
4. The E-twin (dominating edge) was not looked at; `r48_core.lean` uses no metric conjunct, so
   `rigidHub_reconstructible` applies there unchanged.
5. Novelty against rounds 16–27 was checked only by grepping the round reports (round 17 has a
   different gluing lemma over a rigid core Ω₀, paper only); the deep notebooks were not read.

## Next obligation

Exact blocker, equivalent to `S_R` both ways (compiled):
`CardOrbitwiseOn (fun n G => D2H1 n G ∧ ¬ RigidHub n G)`.

Smallest named piece with a compiled consumer: `StarConstant` (def in `r48_orbit.lean`, candidate
Prop, truth unknown): for a card-aligned twist and ONE moved `u` with rigid quotient deletion,
some cut witness `S` off the orbit of `u` has constant discrepancy `Q(u, y) ↔ y ∈ S` on the
matching neighbours of `u`. `oneRigid_reconstructible_of_starConstant : StarConstant →
Recon.ClassReconstructible OneRigid` compiles. It is the cut statement on `OneRigid` in the form
`cut_of_flag` consumes, i.e. ML at one rigid orbit; clause p is the known instance (p2, p3).
