# Round 55 handoff, line `twoprimary` (fields_menu.md §7.1, shortlist item 4)

Status: **nothing checked, nothing submitted, no gate or desk command run.** Local compiler
artifacts (Scratch) and hand arguments only. `R` = `…__h1_cyclic__no_rigid_connected__r`.

## Verdict: DEAD (as a reduction of the leaf, and as a proof route)

The proposed first lemma ("a counterexample to CutBlocker needs a cyclic 2-subgroup of order ≥ 4
in some Aut(G − v), an element whose square is conjugate to the image of τ; otherwise Lemma S plus
the dihedral normal form close it") does not survive the kill test:

1. **The "otherwise … close it" half is false as a mechanism.** One explicit graph (script) has
   H1, an asymmetric quotient deletion (QA), a pinned aligned card, Aut(G − P_i) ≅ S₃ and
   Aut(G − u) = 1 (no element of order 4 anywhere), and Q is not a cut. Lemma S and the normal
   form apply in full there and return an odd-order κ ≠ 1; they do not close.
2. **The primes are backwards.** In the checked library the obstruction at a pinned QA pair is
   of *odd* order (`found_pinned_normal_form`), and a 2-group there already closes
   (`pinned_no_odd_cut` below, from checked `found_pinned_degree_parity_cut`). Inside the class of
   R every QA + card-pinned pair carries an automorphism of odd order ≥ 3 (`rbody_odd_kappa`).
3. **Where 2-structure does obstruct Lemma S, it is a Klein four-group, not ℤ/4**
   (`conj_or_klein`, `equivariant_or_klein`, `klein_witness`). An element g with g² = τ lies in
   C(τ) and is not an involution, so it is harmless for the correction step.
4. **Both calibration profiles contain no such element** at their blind card (hand, below). So
   every single-card form of the lemma is false, and the all-cards form is ML itself on a
   subclass (`TwoPrimaryCandidate`), with no tool pointing at it.
5. The Stockmeyer consistency remark is a category error (below).

No kernel-checkable split with a closed child comes out of this line.

## (a) The lemma made precise (Lean, statement only)

In `r55_twoprimary_leaf.lean` (prefix = `r41_free.lean`, so `RBody`, `H1`, `CutBlocker` in scope):

```lean
def QuarterTurnAt (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (D : Set (Fin n)) : Prop :=
  ∃ g h : G.induce Dᶜ ≃g G.induce Dᶜ, ∀ v : ↥Dᶜ, (h (g (g v))).val = τ (h v).val
def NoQuarterTurn (G τ) : Prop :=
  (∀ x, τ x = x → ¬ QuarterTurnAt G τ {x}) ∧ (∀ u, τ u ≠ u → ¬ QuarterTurnAt G τ {u, τ u})
def TwoPrimaryCandidate : Prop :=   -- CANDIDATE PROP, NOT A THEOREM
  ∀ n, 3 ≤ n → ∀ G, RBody n G → ∀ τ, H1 G τ → NoQuarterTurn G τ → <body of CutBlocker>
```

Where τ enters: τ restricts to an automorphism only of τ-invariant deletions, so the only
readings are the card G − x at a fixed x and the pair deletion G − P_i (inside the card G − u_i,
τ is not an automorphism). `h g² = τ h` says g² is Aut-conjugate to τ|; then g has order 4.
`twoPrimaryCandidate_of_cutBlocker : CutBlocker → TwoPrimaryCandidate` compiles (sanity: the
candidate only adds a hypothesis). The converse direction is what a reduction would need.

## (b) Is it true? Calibration

| Profile | Blind card | Automorphisms there | Element with g² ~ τ? | How the card is blind |
|---|---|---|---|---|
| pinned C1.8, n = 11 (**script**) | G − u, pinned | Aut(G − P_i) ≅ S₃, Aut(G − u) = 1 | none; no order 4 | κ of order 3, τκτ = κ⁻¹ |
| t5 §2.6 (hand) | G − u_i, pinned | Aut(G − P_i) = ℤ_m ≀ ℤ₂, Aut(G − u_i) = 1 | none (squares lie in ℤ_m², τ does not); m odd: no order 4 | rotations s₁, s₋₂ on the two sheets |
| i4 #13 marker necklace (hand) | G − f_v | ℤ₂ × ℤ₂ = {1, τ, g, gτ} | none; exponent 2 | τ-equivariant map covering (R_v R′_v) |

- Script: `witness_c18.py.txt` (one graph, no enumeration). Output in `compile.log`: |Aut(X)| = 6,
  orders [1,2,2,2,3,3]; H1 rank 6 = dim Fix τ; quotient deletion asymmetric; Q = {iC} not a cut;
  f = κ⁻¹ ∪ {a ↦ a} : K − u → G − u is an isomorphism, not orbitwise; K ≇ G; |Aut(G − u)| = 1.
  K is **not** a hypomorph (only the cards at a, u agree): a calibration, nothing about ML.
- Marker necklace, hand argument (not scripted): degrees and markers force an automorphism of
  G − f_v to fix the cyclic order of fibres or reflect it through gadget v. Orientation-preserving
  ones are orbitwise on the open chain, whose matching graph is connected, so they are 1 or τ.
  The reflection β fixing R_v, R′_v preserves all gadget signs and the winding sign, so it lifts
  to g ∈ C(τ); β fixes the pair R_v, so g² fixes it pointwise, so g² = 1.
- Consequence: the lemma cannot be proved card-locally. In its all-cards form its truth is
  **unknown**: it is CutBlocker on the subclass `NoQuarterTurn`, and every known obstruction
  profile (R1's twist-carrying ρ̄_v, the PAO kernel O1, the Klein case) lies in that subclass.

## (c) Does it reduce the leaf? No

`NoQuarterTurn` is G-only, so the split is expressible, but the child that should be closed is
`TwoPrimaryCandidate`, and the named tools do not reach it:
- Lemma S needs CO. Quarter-turn-freeness does not give CO or the correction step
  (`klein_witness`); the exact failure condition is an involution w ≠ τ in C(τ) with the right
  fixed-point count (`equivariant_or_klein`; paper: quotient_descent C1.6 (c), C1.14).
- When Lemma S applies, it gives only τ-equivariance. What remains is R1's profile at fixed
  holes (a twist-carrying automorphism of D̄ − x, any order; order 2 in the marker necklace) and
  the odd κ at pinned pairs. Both are the known open kernel, not a closed case.
- The 2-group case at a QA + card-pinned pair is already inside the checked class `__p`
  (same hypotheses as `found_pinned_parity_reconstruction`), which the leaf negates.

## (d) Tournaments

Every tournament automorphism has odd order (an involution would reverse an arc), so no card of
a Stockmeyer pair has a 2-element at all. The ℤ/2^k of his tower is the vertex index set (a
pseudo-similarity structure; details UNVERIFIED here), not a subgroup of any Aut(T − v). The
ingredient that fails for tournaments is τ itself: Lemma S and the dihedral trick need two
involutions. So tournaments do not test the lemma; read loosely ("non-reconstructibility needs
ℤ/4 in a card's automorphism group") it is false there.

## (e) "Abelian Ш vanishes"

Correct, and compiled as `sha_abelian`: if Q ∖ star(i) is a cut of M − i for every i, every
closed walk with an odd number of Q-edges visits every vertex. It is conditional (M = C_m with
one Q-edge is in the kernel) and strictly weaker than the compiled Lemma T
(`cut_of_orbitwise_card`, r41: one orbitwise card map suffices, as the partner stays in the
card). It has no consumer and is not worth proposing as a step.

## What compiles (exit 0, no `sorry`, axioms `propext, Classical.choice, Quot.sound`)

Command: `cd lean && borg schedule run --label r55 -- lake env lean Recon/Scratch/<R>/<file>.lean`.
Log and sha256: `compile.log`. Copies: `*.lean.txt`; the leaf file is `gen.py.txt` applied to
`r55_twoprimary_leaf_tail.lean.txt`. Not gate-shaped (docstrings, `#print`, `def`s).

| File | Declaration | Content |
|---|---|---|
| `r55_twoprimary_group.lean` (Mathlib only), ns `Recon.Scratch.R55TwoPrimary` | `conj_or_klein` | group Λ, involutions τ θ, τθ of finite order: θ ~ τ, or ∃ involution w ≠ τ commuting with τ, conjugate to θ or to τ |
| | `equivariant_or_klein` | graph form: any φ : (X, σ) → Y can be corrected to intertwine σ with τ, or Aut Y has an involution w ≠ τ commuting with τ with \|Fix w\| ∈ {\|Fix σ\|, \|Fix τ\|}. No CO. |
| | `klein_witness` | K₂ ⊔ 2K₁ on `Fin 4`: Aut has exponent 2, two involutions with equal fixed-point counts, no intertwiner |
| | `sha_abelian` | (e) |
| `r55_twoprimary_leaf.lean` (prefix `r41_free`; + `found_pinned_degree_parity_cut`, step record status `checked` read locally), ns `Recon.Scratch.R55TwoPrimaryLeaf` | `QuarterTurnAt`, `NoQuarterTurn`, `TwoPrimaryCandidate` | statements only |
| | `twoPrimaryCandidate_of_cutBlocker` | sanity direction |
| | `pinned_no_odd_cut` | checked statement with its parity hypothesis replaced by "every odd-order automorphism of G − P_i inverted by t is 1" ⟹ Q is a cut |
| | `rbody_odd_kappa` | RBody, H1, QA at the pair of u, card-pin ⟹ ∃ κ ∈ Aut(G − P_i), odd order ≥ 3, inverted by τ, changing a G-degree parity |

## The picture this leaves (by hole type; nothing new closed)

| Hole | Outcome of the available tools | Order of the obstruction |
|---|---|---|
| fixed x, some card map correctable | twist-carrying automorphism of D̄ − x (R1 profile) | any (2 in the marker necklace) |
| fixed x, none correctable | Klein four ⟨τ, w⟩ ≤ Aut(G − x) (`equivariant_or_klein`) | elementary abelian 2 |
| pair, pinned, QA | κ ∈ Aut(G − P_i), τκτ = κ⁻¹ (checked normal form) | odd; in the class of R some such κ of order ≥ 3 exists at every QA + card-pinned pair |
| pair, unpinned | exotic kernel O2 (pinned notebook) | not a group element of any card |

## Exact blocker (unchanged)

`CardOrbitwiseOn D2H1` / `CutBlocker` (r41, r40). This line removes no dependency.
`TwoPrimaryCandidate` is recorded only so that it is not re-proposed: it restricts the open
statement to a subclass containing every known obstruction profile.

## Recommendations

- Strike item 4 from the fields_menu §12 shortlist; in §7.1 (c) replace "Lemma S disposes of odd
  parts" by "under CO everything outside E is odd; the pinned obstruction is odd".
- Optional, not a core attack: `equivariant_or_klein` is a hypothesis-free form of Lemma S (3)
  and the exact entry condition for the untried QD sub-route 3 (even symmetric deletions,
  undeepened_lines.md thread 4). Next obligation there, if anyone takes it: for x ∈ F and an
  involution w ∈ Aut(G − x) commuting with τ, w ≠ τ, with (G − x, w) ≅ (K − x, τ) as graphs with
  involution, show under H1 and alignment that Q is a cut or that w preserves N(x) (then w
  extends to Aut G, which H1 forbids for w ∉ E).

## Unclear points

- Whether the witness graph, t5 §2.6 or the marker necklace meet the diameter clauses or the
  class of R was not examined; none is claimed to.
- The marker-necklace and t5 §2.6 group computations are hand arguments (the one scripted
  witness went to C1.8, the only one with H1 and QA).
- `rbody_odd_kappa` is stated for `RBody` (parent of the frozen leaf `…__x__rest__r`), not
  re-derived from the leaf's own longer body.
