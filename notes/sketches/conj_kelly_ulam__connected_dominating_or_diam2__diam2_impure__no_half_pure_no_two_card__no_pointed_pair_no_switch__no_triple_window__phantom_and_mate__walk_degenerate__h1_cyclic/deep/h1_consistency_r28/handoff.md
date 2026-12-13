# r28 thinker handoff: is integral H1 compatible with the other conjuncts of C?

C = `<S>__h1_cyclic` (frozen). Consumer: a direct gate build of C by `CBody n G → False`.
Status of everything below: **compiled locally** (Scratch) or **paper**; nothing is checked,
no gate command was run, no small-n search of any kind was used.

## Verdict

- **No conjunct of S was found incompatible with integral H1.** `CBody n G → False` was not
  obtained. Whether the class of C is nonempty stays **undetermined**.
- What the compiler confirms: two conjuncts are *automatic* under H1 + cyclic matching graph
  (¬DWC1 always; ¬two_card off a small exceptional set), and one conjunct (window 2) is
  *one clause from forced*: its swap clause holds for free at every τ-pair.
- Consequence (compiled, `c_no_rigid_pair`): the class of C contains **no** graph that has,
  for some H1 involution τ, a moved pair {i, τi} whose 2-card G−{i, τi} is unique and
  degree-rigid. Every member needs an "accidental" coincidence at **every** moved pair.
- Why no cheap contradiction is expected (paper): every non-metric conjunct of S is the
  *negation* of a rigidity property. A contradiction must derive one rigidity property from
  H1 alone, for every H1-cyclic graph of the branch. H1 is linear algebra of walk vectors and
  degree classes of G; the rigidity properties quantify over isomorphisms of 1-cards and
  2-cards, which H1 does not see (only hypomorph row differences land in U^⊥).

## Files

- Draft: `lean/Recon/Scratch/<C>/h1_consistency_r28.lean` (474 lines);
  byte-identical copy: `source.lean` here; log: `compile.log` here.
- Command: `cd lean && lake env lean Recon/Scratch/<C>/h1_consistency_r28.lean`; exit code 0,
  no warnings; every theorem reports only `propext`, `Classical.choice`, `Quot.sound`.
- Imports: `Mathlib`, `Recon.Statements.S_<C>` only. No checked proof is imported.
- Fidelity guard: `CBody` is the class predicate copied verbatim, and
  `cbody_faithful : S_<C> = Recon.ClassReconstructible CBody := rfl` compiles. The conjunct
  abbrevs (`H1`, `MG`, `DWC1`, `Window2`, `TwoCard`, `PointedPair`) are used against the
  destructured `CBody` in `c_necessary`, `c_dwc1_redundant`, `c_two_card_pointed`,
  `closes_of_blocker`, so a copying error would not elaborate.

## Per-conjunct table (τ an H1 involution; pairs {i, τi}; F = fixed points; M = matching graph)

| # | conjunct of S | under H1 (+ cyclic M) | basis |
|---|---|---|---|
| 1–3 | G, Gᶜ connected; diam ≤ 2 both | consistent, no interaction: H1 constrains only the span of walk vectors and degree indicators (= Fix τ over ℚ), not common neighbourhoods | paper |
| 4 | ¬half_pure | not automatic, not contradicted. Needs in every degree class an adjacency-changing 2-card coincidence G−{x,y} ≅ G−{x',y'}. τ-forced coincidences ({x',y'} = τ{x,y}) preserve adjacency, so a witness is "accidental" | paper |
| 5 | ¬two_card | **automatic** at every pair not τ-invariant and at every non-twin τ-pair; open only at fixed–fixed pairs and twin τ-pairs. Automatic outright if \|F\| ≤ 1 and no τ-pair is a twin pair | compiled: `not_two_card_at_of_moved`, `not_two_card_at_pair`, `not_two_card_of_structure` |
| 6 | ¬pointed_pair | not automatic, not contradicted. Forces at every vertex a neighbour of degree j+1 and a non-neighbour of degree j (H1-free). Edge count gives deg y' = deg y − 1 in a witness, so y' ∉ {y, τy}: τ cannot supply it (agrees with the judge's `pointed_of_tb`) | compiled: `pointed_pair_degree_gap`; rest paper |
| 7 | ¬switch | automatic unless all degrees lie in {d, d+1} and all same-degree cards are isomorphic; H1 does not force that shape | paper |
| 8 | ¬window 1 | nothing free: the clause needs deg u ≠ deg v, so τ-pairs are excluded as (u,v) | paper |
| 9 | ¬window 2 | **closest to forced.** Swap clause (κ : G−u ≅ G−v, v ↦ u) holds for free at (i, τi), any involutive automorphism. So in the class, at every moved pair: count clause fails or some automorphism of G−{i, τi} changes a G-degree | compiled: `w2_kappa`, `window2_residual`, `w2count_of_unique`, `c_no_rigid_pair` |
| 10 | ¬walk-2 rigid | automatic unless A·d ∈ span(1, d); then all walk vectors lie in the span of degree indicators and H1 forces every degree class to be one τ-orbit (≤ 2 vertices per degree) | paper |
| 11 | ¬triple_window | nothing free (degree filters and a fixed third point); unexamined beyond that | paper |
| 12 | ¬phantom | not automatic. A non-isomorphic hypomorph would serve as K for every (u,v); without one, K must come from elsewhere. Twists G^Q do not share a pointed card with G in general | paper |
| 13 | ¬mate | holds if M has a non-cut Q with no Q-odd cycle of length ≤ 4 **and** G ≇ G^Q (ranking §2(b)2; rests on paper iso_cut with real H1). Not re-derived here | paper, UNVERIFIED |
| 14 | ¬DWC1 | **automatic (redundant in C).** Direction confirmed both ways: H1 with ≤ 1 moved pair forces DWC1 (contradiction with S); any involutive automorphism with two moved pairs refutes DWC1; a cyclic M gives two moved pairs | compiled: `dwc1_of_le_one_pair`, `not_dwc1_of_two_pairs`, `two_pairs_of_cyclic`, `not_dwc1_of_h1_cyclic`, `c_dwc1_redundant` |
| 15 | ¬walk_rigid_apex | not automatic, not contradicted. At a τ-fixed apex x a witness δ is never τ-antisymmetric, so the walk/degree span of G−x must be strictly smaller than Fix(τ) on V−x (G−x must fail the H1-type equality). At a moved apex the twist rows fail the degree balance of G−x | compiled: `wra_delta_not_anti`; rest paper |

The three candidates named in the task:
- (i) pointed_pair at a τ-orbit or fixed vertex: no contradiction. H1 gives no rigidity of
  G−{u, τu}; the witness of ¬pointed_pair lives outside the τ-structure (row 6).
- (ii) walk_rigid_apex at a fixed point: antisymmetry excludes only the τ-antisymmetric
  witnesses (row 15); it does not give δ = 0.
- (iii) DWC1: S negates DWC1; H1 makes DWC1 false as soon as two pairs are moved, and true
  when at most one pair is moved. Under C (cyclic M) it is always false. No regime of C
  forces DWC1 (row 14).

## Compiled statements (exact names; signatures in `source.lean`)

- `dwc1_of_le_one_pair`: antisymmetry clause of H1 for τ ∧ (∀ x, τ x ≠ x → x = p ∨ x = τ p) → `DWC1 G`.
- `not_dwc1_of_two_pairs`: τ involutive automorphism, p, q moved, q ∉ {p, τp} → `¬ DWC1 G`.
- `not_dwc1_of_h1_cyclic`: (∃ τ, H1 G τ) → (∀ τ, H1 G τ → ¬ (MG G τ).IsAcyclic) → `¬ DWC1 G`.
- `w2_kappa`: τ involutive automorphism → `W2Kappa G i (τ i)`.
- `window2_residual`: `¬ Window2 G` → τ involutive automorphism → τ i ≠ i →
  `¬ (W2Count G i (τ i) ∧ W2Deg G i (τ i))`.
- `w2count_of_unique`: if every ordered pair p with G−{p.1,p.2} ≅ G−{i,τi} is (i,τi) or
  (τi,i), then `W2Count G i (τ i)`.
- `not_two_card_of_structure`: τ involutive automorphism, at most one fixed point, no twin
  τ-pair → `¬ TwoCard G`.
- `c_necessary : CBody n G →` (∃ τ, H1 G τ) ∧ (∀ τ, H1 G τ → two moved pairs ∧ ∀ i moved,
  ¬ (W2Count ∧ W2Deg) at (i, τi)) ∧ (∀ u, degree gap at u).
- `c_no_rigid_pair : CBody n G → H1 G τ → τ i ≠ i → ¬ (2-card uniqueness at {i,τi} ∧ W2Deg G i (τ i))`.
- `closes_of_blocker : Window2PairBlocker → S_<C>` (conditional consumer; see below).

## The one next blocker (statement only, elaborates; NOT a theorem, truth unknown)

```lean
def Window2PairBlocker : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), CBody n G →
    ∃ (τ : Fin n ≃ Fin n) (i : Fin n), (∀ x : Fin n, τ (τ x) = x) ∧
      (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ τ i ≠ i ∧
      W2Count G i (τ i) ∧ W2Deg G i (τ i)
```

with, for u = i and v = τ i,
- `W2Count G u v`: #{p | p.1 ≠ p.2 ∧ G−{p.1,p.2} ≅ G−{u,v} ∧ ¬ ∃ e : G−p.1 ≅ G−u, e p.2 = v}
  < #{p | p.1 ≠ p.2 ∧ ∃ e : G−p.1 ≅ G−u, e p.2 = v};
- `W2Deg G u v`: every automorphism of G−{u,v} preserves G-degrees.

`closes_of_blocker` compiles: the blocker makes the class empty, hence gives `S_<C>`.
This is the weakest window-2 statement that closes C; it is **not** a reduction (it restates
"class empty via window 2") and must not be submitted as children of one.

Honest assessment of the blocker:
- It does **not** follow from H1 alone by any argument I have. G−{i, τi} may carry
  automorphisms that mix vertices with different numbers of neighbours in {i, τi}; H1 for G
  gives no control of Aut(G−{i, τi}).
- The other conjuncts of `CBody` are negations and supply coincidences, not rigidity, so I see
  no way to use them towards `W2Count`/`W2Deg`. I rate the blocker unlikely to be derivable
  without a new idea; it may be false.
- Its negation side is equally open: a member of the class would need, at every moved pair,
  a degree-changing automorphism of G−{i, τi} or at least as many non-pointed as pointed
  2-card coincidences. No structural family supplying that at every pair is known to me, and
  search is out of scope.

## What this changes for the round

- P0 question ("is H1 ∩ S empty?") is not settled by a single-conjunct argument. The paper
  pass proposed in `notes/rounds/28.md` Next(1) should be considered done with outcome
  "no contradiction found; pointed_pair is not the lever; window 2 is the nearest conjunct".
- Usable by a builder inside C: `c_necessary` and `c_no_rigid_pair` as helpers. The Scratch
  file is not gate-shaped: rename the namespace, drop the `#print axioms` lines and the
  comments (they contain gate-forbidden substrings such as `elab` in "elaborate").
- ML work under C may assume, at every moved pair, the disjunction "non-pointed 2-card
  coincidences are at least as many as pointed ones, or Aut(G−{i, τi}) moves a G-degree".
  That is a new hypothesis for the ring/B2 line, not yet used anywhere.

## Not done

- Rows 4, 6, 8, 11, 12, 13, 15 have no compiled statement beyond the helpers listed.
- No literature was consulted; nothing here is cited.
