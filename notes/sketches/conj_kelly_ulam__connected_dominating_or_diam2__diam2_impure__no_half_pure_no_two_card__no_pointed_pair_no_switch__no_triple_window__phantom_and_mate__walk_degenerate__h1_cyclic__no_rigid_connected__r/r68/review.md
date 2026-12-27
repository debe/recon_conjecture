# r68 red-team review (FIXED line + KRYLOV additions)

Status: review only. Nothing here is checked. These are local compiles, scripts and paper remarks.
I ran no gate, made no desk write, used no git and sent no borg message. `<R>` = this step. 2026-12-27.

## Reproduction

- `lake env lean` on `r68_fixed.lean` (sha256 `eb7a0833…8a0f11`): exit 0.
- `lake env lean` on `r68_fixed_axioms.lean.txt` (my copy in the scratchpad): exit 0.
  - All 25 axiom reports are standard.
  - The `rfl` probe `S_…__q = ClassReconstructible QClass` elaborates.
  - A planted false `rfl` in a copy fails, so the compiler really runs.
- `r68_krylov.lean` (sha256 `013af75c…07d8`): exit 0, lint warnings only. `orbitKrylov` and
  `admissible_free` use standard axioms.
- There are no holes in either file. The imported modules (`walk_diag`, `__q`,
  `walk_degree_corank_one`, `pointed_pair_symmetric`, the normal form) are all `checked`
  (`desk.py status`).
- New probe `redteam_leaf_not_q.lean.txt`, compiled against the frozen leaf statement module:
  `∃ C, S_leaf = ClassReconstructible C ∧ ∀ n G, C n G → ¬ QClass n G`.
  - It closes by `rfl` and then `simp only [QClass]; casesm* _ ∧ _; contradiction`.
  - Negative control: the same script with `FixedWalkClass` in place of `QClass` fails, as it
    should.
  - So the handoff's "the leaf contains `¬ QClass` verbatim" is now a local kernel check, not just
    something read off the text.

## 1. FIXED obligations: faithful, no flaw found

- **The chain of lemmas.** `fixed_walk_tie`, `fixed_refine_eq`, `psi_preserves`, `fixed_extend`
  and `fixedCRRecog_iso` hold. I checked every step:
  - `fixed_core`: the case `z = τz` uses `sym_part` with a factor 2. The case `z < τz` uses
    `Bm_pow`, `Bm_del` and the Bm diagonal tie. The case `z > τz` reduces to `τz` by `pow_inv`.
  - `crs_psi`: `sum_kill` (a τ-invariant colour, with τ-antisymmetric rows of Δ) and then
    `sum_perm` (the isomorphism together with the induction hypothesis).
  - Extension: `K.Adj x (ψz) ↔ G.Adj x (ψz) ↔ G.Adj x z`.
  - Hypotheses used: H1 enters only through `pm_rows`/`closed_tie`; nothing else from H1 is used,
    and the conclusion is never assumed.
- **`FixedWalkRecog` is not degenerate.**
  - It is the step-back's definition: `Iff.rfl` probe, all k.
  - The deleted vertex x stays in the index set as a zero row and column. It contributes 0 to
    every refinement sum, and recognition quantifies only over z, z′ ≠ x, so the dummy class
    {x} ∪ {isolated vertices} is harmless.
  - The class is not vacuous: F9 is a member (rechecked below).
  - It is also not trivially everything: the residual is a genuine possibility.
  - The degenerate member τ = id is harmless: `pm_rows` then forces K = G.
- **The hypothesis depends on G only.** `FixedCRClass n G := ∃ τ, H1 G τ ∧ ∃ x, FixedCRRecog G τ x`.
- **The quantification over hypomorphs is correct.**
  - `fixedCRRecog_reconstructible` takes an arbitrary H with `Hypomorphic G H` via σ.
  - It aligns `H.comap σ` identically (`cardTransport`), gets `G ≃g H.comap σ` and composes with
    `comapIso`.
  - The normal form is not needed; the theorem is stronger than the one typed in the step-back.
  - Its type is the trusted `ClassReconstructible`.

## 2. Polarity results: correct; one is content-free

- `q_of_plainRecog` and `plainClass_sub_q` are sound.
  - `not_q_moves_nbr` uses the test vector 1_v + 1_τv − 1_ev − 1_τev in the H1 clause, and I
    checked that its degree-class sums vanish.
  - `crs_quot` uses the trivial seed.
  - The `rfl` probe is genuine: it is definitional equality of the two `fun n G` bodies, elaborated
    in a file that imports the frozen module independently.
- The relation to the leaf is right and is now kernel-probed (see above). On every leaf member,
  plain-CR recognition fails at every τ-fixed x for every H1 τ.
- **`residual_or_walk_visible` is a tautological case split.**
  - Its second disjunct is literally `¬ hseed`. It adds nothing beyond `fixedResidual_of_not_q`,
    and it says nothing about leaf members.
  - It should not be counted as a dichotomy result.
- **Free strengthening (derived, paper).**
  - `residual_of_noniso` is stated for the given `g x`. Any ψ : G−x ≃g K−x can replace `g x`
    (`Function.update g x ψ` is still an alignment). So in a counterexample, **every** card
    isomorphism at x moves N(x).
  - If Aut(G−x) = ⟨τ⟩, then every ψ commutes with τ:
    - τψτ = ψα with α ∈ {1, τ};
    - α = τ would give τψ = ψ, so τ = id on V−x.
  - Since the rows of Δ are antisymmetric, such a ψ is a non-orbitwise quotient automorphism of
    G − x that preserves the closed-walk counts of the card.
  - So the counterexample's own card map realises the `hseed` branch of `fixedResidual_of_not_q`.
  - In that case the residual is exactly the `__q`/ML wall inside the card, and nothing beyond it.

## 3. Calibration witnesses: rechecked; F9 and F12 are NOT leaf members (concrete)

Script: `redteam_fixed.py`. It is independent of `pmlib`/`build_*`. It uses exact rational rank,
canonical forms from `small_graphs.canon`, and a cross-check with WL hashes.

| check | F9 (n=17) | F12 (n=25) |
|---|---|---|
| τ automorphism, H1 (rank W = #orbits) | 9 = 9 ✓ | 13 = 13 ✓ |
| conn G, conn Gᶜ, diam G = diam Gᶜ = 2 | ✓ | ✓ |
| MG cyclic, components | ✓, 1 | ✓, 2 |
| FixedWalkRecog / seeded CR at x | ✓ / ✓ (walk classes = τ-orbits) | ✓ / ✓ (same) |
| plain-CR recognition at x | fails, merges {12..15} | fails, merges {16..19} |
| non-orbitwise quotient automorphism at x (⇒ `__q` fails) | (12 15)(13 14) | (16 19)(17 18) |
| \|Aut G\|, \|Aut(G−x)\| | 2, 2 | 4, 4 |
| **leaf conjunct 4 (`¬` pure degree class)** | **false** | **false** |

- **Uniqueness of the H1 involution in F12.** σ and τσ have 21 and 17 orbits, not 13, so neither
  satisfies H1. This confirms the handoff's derived remark that τ is the only H1 involution.
- **Conjunct 4 fails in both graphs.**
  - In both graphs the pair cards G−{a,b} fall into exactly the Aut-orbits of pairs: 72 classes
    for F9 and 124 for F12.
  - No edge-pair card is isomorphic to a non-edge-pair card. The WL hashes are disjoint as well.
  - So `∃ u, ∀ x y x′ y′, … → (x~y ↔ x′~y′)` holds, and the leaf's 4th conjunct is false.
- **Where F9 and F12 sit in the tree.**
  - That conjunct is already in `…diam2_impure__no_half_pure_no_two_card` (read with the Read
    tool).
  - A pure degree class implies level-wise half purity (take x = u). So F9 and F12 lie in the
    **checked** class `…diam2_impure__level_half_pure`.
  - They are outside every ancestor from `no_half_pure_no_two_card` down, including `<R>` and the
    leaf.
- **Verdict on Q3.** F12 is not a leaf-compatible member. The non-emptiness of
  FixedWalkClass ∖ QClass on any step below `diam2_impure` is **unwitnessed**.
  - The handoff did not claim otherwise ("not tested against the other clauses").
  - Lesson for later calibration: any seeded construction whose pair cards are rigid up to Aut is
    pure, and so already checked. A useful leaf calibration needs, for every degree class, a
    non-automorphic coincidence G−{x,y} ≅ G−{x′,y′} that flips adjacency.

## 4. `orbitKrylov`: faithful, not over-quantified

- `OrbitKrylov` claims `KrylovBound G m` with m = |{x | x ≤ τx}|, the number of orbits, fixed
  points included. It holds for all n, G and every involutive automorphism τ, and needs no H1.
- That is the true statement: the walk vectors lie in the τ-invariant space of dimension m.
- The proof steps check out:
  - m+1 vectors in S → ℤ are dependent (`fintype_card_le_finrank`, finrank = |S|);
  - τ-invariance lifts the relation from S to all of Fin n;
  - the relation shifts along A;
  - the top coefficient (`findGreatest`) is nonzero, and ℤ is a domain.
- **Caveat.** The handoff calls F1 "unconditional". That is true only relative to the r67 Scratch
  lemma `admissible_of_free` and its `SpanBound`/`TreeSpan` chain, none of which is checked. The
  handoff's porting note says this correctly.

## 5. Strategic: is the residual consumable? (derived, paper)

- **Several fixed vertices: no gain.**
  - The refinement already individualises every singleton class, including another fixed vertex
    x₂ whenever it is CR-singleton in G−x.
  - Individualising a class that is not a singleton is not ψ-natural, and `crs_psi` needs the seed
    to be preserved by ψ.
  - Each fixed vertex therefore gives a separate test that must fail on its own. They do not
    combine.
- **Seeds from rooted counts restricted to the card: this is the paid tier, not a free one.**
  - Counts through z in G are tied pointwise for |F| ≤ n−1 (vertex Kelly).
  - The card needs counts that avoid x, that is counts through both z and x (2-rooted at (z, x)).
    That is exactly `fixed_pin_tie`, available only in the `pm_cheap` range, so the ceiling comes
    back for the recognisers.
  - The pair-card seed G−{x,z} is ψ-natural, but it is not tied at the identity: that would need
    `g z` to fix x.
- **What would actually consume the residual.**
  - By §2, under Aut(G−x) = ⟨τ⟩ the residual is a τ-equivariant, walk-preserving, non-orbitwise
    quotient automorphism of G−x that carries B to a non-cut twist B^Q.
  - That is the ML wall restated inside the card.
  - It needs a leaf clause that controls signed quotient automorphisms. None of the leaf's
    conjuncts does: the rigid-pair-part clauses are about automorphisms of G[P], not about
    isomorphisms G[P] → G[P]^Q.
- **Recommendation.**
  - Fund `fixed_pin_tie` only as a side class, as the handoff says.
  - Do not fund further free-seed variants.
  - Before any split, calibrate on graphs that satisfy conjunct 4.

**No concrete flaw** in the compiled meaning. The findings are:

- the calibration witnesses lie in a checked class, outside every ancestor from
  `no_half_pure_no_two_card` down, including the leaf;
- `residual_or_walk_visible` is content-free;
- a free ∀ψ strengthening, with a reduction of the residual to the ML wall when Aut(G−x) = ⟨τ⟩.

This review is a development handoff, not acceptance.
