# Round 40 handoff: the remainder `…__h1_cyclic__no_rigid_connected__r` (R), Lean-first

Status: **nothing checked, nothing submitted, no gate command run, no desk write.** Everything
below is a local compiler artifact (Scratch) or is marked as a hand argument. `R` is the frozen
step `conj_kelly_ulam__…__walk_degenerate__h1_cyclic__no_rigid_connected__r`.

## Verdict

- **No contradiction found; no full proof of `S_R`.** No `gate.py precheck` was run (there is
  no candidate proof file).
- **Exact blocker (compiled both ways): `S_R ⟺ CutBlocker`.** In R's class, every matching twist
  `G^Q` (Q ⊆ matching graph) that is identically card-aligned with G must be a cut twist. This is
  the ML statement of rounds 16–27 restricted to the class; the negated clauses g, q, p of round 39
  do not shrink it to something easier.
- **New compiled structure under integral H1** (no leaf conjunct used): the H1 involution is
  **unique**; `Aut G` is orbitwise; the decorated quotient of G itself is rigid; a card-aligned
  twist K inherits H1 with the same τ, walk vectors and degrees. So every "∀ τ, H1 τ → …" clause
  of R speaks about one τ.
- **The three candidate lemmas of the task**: (i) and (iii) are false without the leaf conjuncts
  (compiled small witnesses); (ii) has no clause to contradict. Inside the class all three are
  **undetermined** (no member of the class is known, as in rounds 28 and 39).

Why no contradiction is expected (hand argument): H1 gives rigidity of G only (unique τ,
orbitwise automorphisms, rigid quotient). Every clause of R beyond H1 is a *negated* rigidity
statement about a substructure (a card, a pair deletion, the pair part), and the deleted vertex
or pair is exactly what can break the symmetry. The compiled refinements below say this
precisely: each witness of ¬q, of the exotic datum, and of a non-rigid pair part must move the
neighbourhood of a fixed vertex. `not_qr_moves_nbhd` even hands the leaf conjunct
¬walk_rigid_apex its witness at a fixed vertex (δ = 1_{e N(x)} − 1_{N(x)}; hand argument, not
compiled), so the clauses reinforce each other instead of colliding.

## Files (all exit 0; axioms `propext, Classical.choice, Quot.sound` only)

Command: `cd lean && lake env lean Recon/Scratch/<R>/<file>.lean`. Output and sha256 of each
file: `compile.log` here. Copies: `*.lean.txt` here. Generators: `parse.py.txt`,
`gen_unfold.py.txt`, `asm.py.txt` (the files share the unfold prefix; each is self-contained).
Namespace `Recon.Scratch.R40`. No `sorry`. Not gate-shaped (docstrings, `#print`, a local
`instance`, `def`s with data).

| File | Lines | Imports beyond Mathlib and `S_R` | Content |
|---|---|---|---|
| `r40_unfold.lean` | 127 | none | step 1: named pieces, `rbody_faithful`, `unfold_rbody` |
| `r40_lemmas.lean` | 539 | none | parts 2–4: H1 consequences, refined clauses, single-τ normal form, twist lemmas |
| `r40_blocker.lean` | 606 | `S_/L_found_matching_twist_normal_form`, `S_/L_found_matching_twist_iso_cut`, `L_<…no_rigid_connected>__p` (all checked on main) | part 5: `CutBlocker` and the equivalence |
| `r40_witness.lean` | 268 | none | parts 6–7: witnesses against the unrestricted candidates (iii) and (i) |
| `r40_all_axioms.lean` | 767 | as blocker | everything plus 19 `#print axioms` lines |

## Step 1: `S_R` unfolded (`r40_unfold.lean`)

`RBody` is the class predicate copied verbatim; `rbody_faithful : S_R = Recon.ClassReconstructible RBody := rfl`.
Abbrevs with bodies copied from the conjuncts: `H1 G τ`, `MG G τ`, `RIG G τ`, `CUT G τ`, `F2 τ`,
`EX G τ`, `QR G τ x`, `PIN G τ` (classical instances as in the statement), and the twelve negated
leaf conjuncts `HalfPure, TwoCard, PointedPair, Switch, Window1, Window2, Walk2Rigid,
TripleWindow, Phantom, Mate, DWC1, WalkRigidApex`.

`unfold_rbody (h : RBody n G)` gives the 21 named facts: `G.Connected`, `Gᶜ.Connected`, both
diameters ≤ 2, the twelve `¬ <leaf>`, `∃ τ, H1 G τ`, `∀ τ, H1 G τ → ¬ (MG G τ).IsAcyclic`,
`∀ τ, H1 → RIG → CUT → |F| ≤ |P| → F2 → False` (¬SIB), `∀ τ, H1 → RIG → F2 → EX` (¬g),
`∀ τ, H1 → ∀ x, τ x = x → ¬ QR G τ x` (¬q), `∀ τ, H1 → ¬ PIN G τ` (¬p).

## Step 2: compiled lemmas (`r40_lemmas.lean`), `G : SimpleGraph (Fin n)`, `τ : Fin n ≃ Fin n`

`wk G` is the canonical walk sequence (`wk G 0 = 1`, `wk G (k+1) x = ∑ y, indicator (N x) (wk G k) y`).

- `orbitwise_of_walk_inv : H1 G τ → (g : Fin n ≃ Fin n) → (∀ k x, wk G k (g x) = wk G k x) → ∀ v, g v = v ∨ g v = τ v`.
  Core lemma: test vector `e_v − e_{g v}`; degrees are `wk G 1`.
- `aut_orbitwise : H1 G τ → (g) → (∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) → ∀ v, g v = v ∨ g v = τ v`.
- **`h1_unique : H1 G τ → H1 G τ' → τ' = τ`.**
- `typePres_orbitwise : H1 G τ → (e : Equiv.Perm (Fin n)) → TypePres G τ e → ∀ v, e v = v ∨ e v = τ v`,
  where `TypePres` is the unsigned-type condition of `QR` at **all** pairs. The decorated quotient
  of G is rigid; commutation with τ is not needed.
- `not_qr_moves_nbhd : H1 G τ → τ x = x → ¬ QR G τ x → ∃ e, e x = x ∧ (e commutes with τ) ∧
  (types preserved off x) ∧ (∃ v, e v ≠ v ∧ e v ≠ τ v) ∧ ∃ a, ¬ (G.Adj x (e a) ↔ G.Adj x a)`.
- `exotic_moves_nbhd : H1 G τ → (π supported on fixed vertices, π x = x, moves some vertex,
  preserves adjacency off x) → ∃ f, τ f = f ∧ π f ≠ f ∧ ¬ (G.Adj x (π f) ↔ G.Adj x f)`.
- `not_rig_breaks_fixed : H1 G τ → ¬ RIG G τ → ∃ g (the RIG witness) ∧ ∃ f a, τ f = f ∧ τ a ≠ a ∧
  ¬ (G.Adj f (g a) ↔ G.Adj f a)`; corollary **`rig_of_fpf : H1 G τ → (∀ v, τ v ≠ v) → RIG G τ`**.
- `rbody_single : RBody n G → ∃ τ, H1 G τ ∧ (∀ τ', H1 G τ' → τ' = τ) ∧ ¬ (MG G τ).IsAcyclic ∧
  (RIG G τ → F2 τ → EX G τ) ∧ (∀ x, τ x = x → ¬ QR G τ x) ∧ ¬ PIN G τ ∧ ((∀ v, τ v ≠ v) → RIG G τ)`.
- `rbody_exotic_refined`, `rbody_q_refined`: the two refinements inside the class.
- `wk_twist`, **`h1_of_twist : H1 G τ → (τ automorphism of K) → LocalTwist G K τ → H1 K τ`**,
  `iso_twist_orbitwise : … → (φ : K ≃g G) → ∀ v, φ v = v ∨ φ v = τ v`. `LocalTwist` is the last
  conclusion of the checked `bridge_twist` (`L_<…>__q`), so a hypothetical non-isomorphic
  hypomorph is again an H1 graph with the same τ, walk vectors and degrees.

Consequences for the shape of the class (from the lemmas above, by reading `rbody_single`):
- |F| = 0: the pair part is rigid, clauses g and q are vacuous, only ¬p constrains τ.
- |F| = 1: clause g is vacuous; ¬q gives a non-orbitwise type symmetry of G − x that moves N(x).
- |F| ≥ 2, rigid: an exotic involution π of some card G − x exists and moves N(x); by round 39's
  `no_exotic_of_connected` the matching graph is cut-disconnected or |P| < |F| (so ¬SIB is
  redundant next to ¬g; not re-proved here).
- |F| ≥ 2, non-rigid: the witness changes some fixed–moved adjacency.

## Step 2b: the task's candidate lemmas

| Candidate | Unrestricted (H1 only) | In the class |
|---|---|---|
| (i) fixed-point-free τ ⇒ pinned pair | **false, compiled**: `candidate_i_unrestricted_false : H1 P4 τP ∧ (∀ v, τP v ≠ v) ∧ ¬ PIN P4 τP` (path 0–1–2–3 with its reversal; the unique-partner condition fails at every vertex) | undetermined; the pinned conditions are positive rigidity of G − u and G − {u, τu}, and no clause of R supplies rigidity |
| (ii) \|F\| ≥ 2 and non-rigid pair part ⇒ contradiction with a negated clause | no clause of R mentions a non-rigid pair part (g needs `RIG`); compiled content is `not_rig_breaks_fixed`. Hand example, NOT compiled: the tree x~a,a',y; y~b,b',z; z~z' with τ = (a a')(b b') has H1, four fixed vertices and a non-rigid pair part | undetermined |
| (iii) \|F\| = 1 ⇒ q | **false, compiled**: `candidate_iii_unrestricted_false : H1 W τW ∧ τW 0 = 0 ∧ (∀ v, τW v = v → v = 0) ∧ ¬ QR W τW 0` (W = P3 + 2K1) | undetermined; `rbody_q_refined` is what ¬q gives there |

Both witnesses are far outside the class (a tree; a disconnected graph). They show only that the
candidates cannot follow from H1 alone; the leaf conjuncts would have to do the work, and those
are negations.

## Step 3: the exact blocker (`r40_blocker.lean`)

```lean
def CutBlocker : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), RBody n G → ∀ τ : Fin n ≃ Fin n, H1 G τ →
    let rep := fun x : Fin n => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    let twist := fun Q : Finset (Sym2 (Fin n)) =>
      let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
      (G \ D) ⊔ (D \ G)
    let cut := fun S : Finset (Fin n) =>
      (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset
    ∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ M.edgeSet →
      (∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist Q) v)) →
      ∃ S : Finset (Fin n), Q = cut S
```

- `closes_of_cutBlocker : CutBlocker → S_R` (parts 1 and 2 of the checked
  `L_found_matching_twist_normal_form`).
- `cutBlocker_of_statement : S_R → CutBlocker` (checked `L_found_matching_twist_iso_cut` through
  the checked `real_of_integral` of `L_<…>__p`).

`CutBlocker` is a **candidate Prop, not a theorem**; its truth is unknown. It is not a reduction
and must not be submitted as one (it is equivalent to the step, and R's id is at the 200-character
cap anyway). Its value: it removes `Reconstructible`/`Hypomorphic` from the target and fixes τ;
a builder can add `rbody_single`, `h1_of_twist` and the refined clauses as free hypotheses.

## Unclear points (written down, not resolved)

1. **Is the class of R empty?** Undetermined. Emptiness would close R at once, but it needs a
   positive rigidity property derived from H1 plus negations; none was found here or in round 28.
2. **Is `CutBlocker` easier inside the class than ML in general?** Unknown. The class hypotheses
   enter only as "every local rigidity shortcut is absent", which makes the class the hard residue.
3. **Witnesses for (ii) and for the "why" paragraph** (¬q ⇒ ¬walk_rigid_apex at a fixed vertex)
   are hand arguments, not compiled.
4. The E-twin `…dominating_edge_impure…__h1_cyclic__no_rgd_conn` was not looked at. Parts 2–4 use
   no leaf conjunct and port verbatim; the blocker equivalence ports with the twin's own body.

## Next obligation

The one missing piece is `CutBlocker` above (fully quantified, elaborates, equivalent to `S_R`).
No smaller lemma is known to suffice. A direct attack should start from `r40_blocker.lean` with
`rbody_single` and `h1_of_twist` in scope, and split inside the proof on `∀ v, τ v ≠ v` (then
`RIG` holds and only ¬PIN is left) versus `∃ x, τ x = x` (then `rbody_q_refined` at every fixed x).
Without a new idea for card-aligned non-cut twists this is the same wall as rounds 16–27; the
round-40 lemmas narrow the statement, they do not move the wall.
