# Round 86, line GLUE: how far gluing reaches at order n

Nothing here is checked. Labels: [local] = compiles locally, axioms `propext, Classical.choice, Quot.sound`, no gate;
[script] = own code, identity check only; [derived] = paper argument; [paper input] = taken from an earlier note.
Literature statements are from memory and UNVERIFIED unless said otherwise.

## Result in one paragraph

Gluing has no ceiling of its own, and that is exactly why it does not help. The gluing (Kocay) relations are complete:
they give every deck-determined combination of spanning counts, so "what gluing reaches" is the conjecture itself
[derived]. In usable form the gain over Kelly counts below n is exactly one unit of budget, and only for the two-point
function of the shortest Q-odd layer tested against root-symmetrised blocks. That gain is now compiled for arbitrary
twists (any family of shortest Q-odd cycles, any cycle rank; fixed vertices allowed in walk form) [local]. It excludes no
cycle rank above 3, and it does not control the second layer: the ring case max(e,f) = 2 is reduced to one explicit
sector equation per ring, compiled as a conditional closure [local], and that equation is not a smaller step (see the
restatement check). On the two leaves without an involution it gives nothing beyond rounds 29 to 38 and 73.

`glue_count_eq` (round 85) is Kocay's lemma for two factors and is not new; round 53 `kocay_cover` already has the
k-factor cover form.

## Files

| Path | Content |
|---|---|
| `lean/Recon/Scratch/r86_glue/general.lean` | r85 `glue.lean` verbatim + item 1 (namespace `Recon.Scratch.R86Glue`) |
| `lean/Recon/Scratch/r86_glue/twist.lean` | r86 `ringclose.lean` verbatim + items 2, 3 (namespace `B2Ring`) |
| `lean/Recon/Scratch/r86_glue/support.lean` | support bound, Mathlib only (namespace `Recon.Scratch.R86Support`) |
| `notes/sketches/conj_kelly_ulam/r86/glue/*.lean.txt` | archive: `general`, `support` whole; `twist_delta` = the appended block |
| `notes/sketches/conj_kelly_ulam/r86/glue/compile.log` | axiom lines of the three compiles |
| `notes/sketches/conj_kelly_ulam/r86/glue/star_identity.py`, `.log` | tau-side identity check |

Compile: `cd lean && lake env lean Recon/Scratch/r86_glue/{general,support,twist}.lean`. All three: exit 0, no error,
no `sorryAx`; every listed theorem on the three standard axioms. Imports: `general` = Mathlib + `Recon.Basic`;
`twist` = Mathlib + `Recon.Checked.L_kelly_hom_count` + `Recon.Checked.L_found_matching_twist_normal_form`.
All statements below are proof compilations except `WeightSliceFixed` and `SideSectorsUpTo`, which are Props (statement
only).

## 1. General theorem and ceiling

Setting: `G K : SimpleGraph (Fin n)`, `hc : ∀ z, Nonempty (Recon.card G z ≃g Recon.card K z)`; a pattern is a relation
`R : U → U → Prop` on a finite type; `IsHomR R Y f` as in round 85.

**Compiled [local]** (`general.lean`):

- `class_sum_eq`: for ONE pattern of any size, class functions `w, J` on maps `U → Fin n` (invariant under
  `Equiv.Perm (Fin n)`) that agree on surjective maps: if the `J`-weighted hom sum is equal for G and K, so is the
  `w`-weighted one. `class_pair_eq` is the two-pattern form (agreement on pairs with spanning joint image).
- `union_class_eq` + `hom_sumRel` + `hom_sumRel_eq`: for a disjoint union `sumRel R₁ R₂` whose parts have
  deck-determined hom counts, every class function `w` with `w = 1` on surjective maps has a deck-determined hom sum.
  No bound on the total size; iterating `hom_sumRel_eq` gives any number of factors. This is the strongest usable form.
- `glue_match_count_eq (c)`: `|U₁| + |U₂| ≤ n + c`, both `< n`: `Σ_{hom pairs} matchCount c f₁ f₂` is determined, where
  `matchCount c` = number of sets of c pairwise disjoint collisions. `glued_sum_eq`: the same as
  `Σ_{S a c-matching in U₁ × U₂} hom(pattern glued along S)`. c = 2 is the total-n+2 case. The round 85 argument does
  not carry over (a card map at y may move the second common point); the proof here is the repair: on spanning pairs
  `matchCount c` equals [both injective], whose sum is a product of Kelly counts, and non-spanning pairs are Kelly.
- `glue_count_eq'` (c = 1, the round 85 lemma again), `glueCount_eq_rooted`, `rooted_inner_eq`:
  `Σ_y r₁(y) r₂(y)` determined for total ≤ n + 1, `r(y) = rootSum R Y y = Σ_u #{f hom : f u = y}`.

**Derived [derived], not compiled:**

- *What a pattern with more than n vertices gives.* A hom image has at most n vertices, so for a family 𝐅 with every
  part below n: `hom(⊔𝐅, ·) = Σ_π inj(𝐅/π, ·)`; partitions with fewer than n blocks are Kelly. So 𝐅 gives exactly one
  number: `κ(𝐅) = Σ_{π with exactly n blocks} inj(𝐅/π, ·)`, the count of spanning quotients. Quotients that are
  disconnected are again Kelly; the connected ones are the tree-like assemblies (each merge joins two parts).
- *Two factors, total n + 2:* only the total over two-point gluings is determined, not individual gluings.
- *Three factors, total n + 2:* unknowns are the three chains (middle part F₁, F₂ or F₃) and the triple point t. The
  three "pre-glue two parts, then `glue_count_eq`" identities give t + (two chains) each, the 3-factor identity gives
  the sum of all four; the 4 x 4 system is invertible, so all four are determined separately. Round 53 `kocay_cover`
  covers the 3-factor identity in cover form; the pre-glue step is `glue_count_eq` on a glued pattern below n.
- *Ceiling.* Functions of the deck on n-vertex graphs are exactly the polynomials in Kelly counts, that is
  `span{hom(X, ·) : every component of X has fewer than n vertices}` (the deck is the vector of induced counts of
  (n-1)-vertex graphs). Hence every deck-determined combination of spanning counts is a combination of the κ(𝐅): the
  gluing relations are complete, and total size at most n(n-1) suffices. There is no ceiling below the conjecture:
  the conjecture at order n says every connected n-vertex pattern count lies in the span of the κ(𝐅) modulo Kelly.
  Related: Kocay 1981 (the lemma), Thatte 2005 (Kocay's lemma and polynomial invariants) UNVERIFIED.
- The same completeness holds verbatim for digraphs, tournaments and hypergraphs, where reconstruction fails. So
  completeness discriminates nothing, and no general statement about gluing can decide the conjecture.

## 2. General twist

Vocabulary of `ringclose.lean`: `oddE`, `imbalance G K τ i j x y` (two signed arms of lengths i, j from x to y),
`walkRow G p x`, `pathRoot G q y = Σ_a w_a(y) w_{q-a}(y)`, `cyclePool M Q L` (edge sets of Q-odd L-cycles of the
matching graph), `signSet`, `mass τ ω S i j` (ω summed over rooted oriented placements of two cut points on S).
New: `layerTwo G K τ ℓ x y := Σ_{k ∈ Ico 1 ℓ} imbalance G K τ k (ℓ - k) x y`.

**Compiled [local]** (`twist.lean`), all for `τ` an involutive automorphism, `Q ⊆ (matching G τ).edgeSet`, aligned cards
of `G` and `twist G τ Q`; no H1, no ring, no hypothesis on the shape or number of cycles:

- `general_twist_glue`: fixed vertices ALLOWED, any `ℓ ≥ 3` (every layer, not only the Q-girth), `0 < q`,
  `ℓ + p + q ≤ n`: `Σ_x Σ_y walkRow G p x * pathRoot G q y * layerTwo G (twist G τ Q) τ ℓ x y = 0`.
  Proof: `glueSum_twist` (needs only `Function.Involutive τ`) + `R85Bridge.glue_walk_raw`.
- `general_twist_glue_span`: the same for `g ∈ span{w_a : a ≤ P}`, `hh ∈ span{pathRoot_b : 1 ≤ b ≤ R}`,
  `ℓ + P + R ≤ n`.
- `layerTwo_cycle_form` (no deck hypothesis; `hf : ∀ x, τ x ≠ x`): if every Q-odd cycle has length ≥ ℓ and ω is
  τ-invariant in both arguments, `Σ ω * layerTwo_ℓ = -2 * Σ_{S ∈ cyclePool M Q ℓ} signSet G S * Σ_k mass τ ω S (k-1) (ℓ-k-1)`.
- `general_cycle_glue_span`, `general_cycle_glue` (`hf`): for the family of ALL shortest Q-odd cycles,
  `Σ_{S ∈ pool} signSet G S * Σ_k mass τ (g ⊗ hh) S (k-1) (ℓ-k-1) = 0` whenever `ℓ + P + R ≤ n`.
  In words: the signed two-point function C of the shortest layer satisfies `gᵀ C hh = 0`. Kelly counts below n give
  the same with budget n - 1 (Theorem K, [paper input] t4.md §6). The gain is exactly +1.

Coordinator's two cases: Q-odd closed walks of length ≤ ℓ off the ring are simply members of the pool; routes with
more than one interior vertex are covered because no route structure is assumed.

**Derived [derived]:**

- (★) For trees T₁..T_j with `Σ e(T_i) ≤ n - ℓ` and `ρ_T(y) = Σ_{v ∈ T} hom((T,v),(G,y))`:
  `Σ_{Z shortest Q-odd} σ(Z) Π_i ρ_{T_i}(Z) = 0`, `ρ(Z) = Σ_{orbits on Z} ρ`. Deck side: k-factor Kocay plus the
  inversion of item 1 (each assembly type is determined separately). Tau side: closed ℓ-walk sum of
  `Π_i Σ_m ρ_i(y_m)` in K minus in G equals `-4ℓ Σ_Z σ(Z) Π_i ρ_i(Z)`; [script] `star_identity.py`: 240 random twists,
  169 with fixed vertices, 237 with non-zero right side, 0 failures. The script tests the identity for every twist; it
  is not evidence about the conjecture.
- *Using H1 and the walk dimension.* If the walk rows of length ≤ P span the τ-invariant functions (P ≤ N - 1,
  N = number of orbits), `general_cycle_glue_span` gives `C · pathRoot_q = 0` for `1 ≤ q ≤ n - ℓ - P`; with F = ∅ that
  is `q ≤ N - ℓ + 1`, one more than Theorem K. H1 itself also uses degree-class indicators, which are not walk rows;
  whether they may enter the first slot is the marking question of r84/marking.md and is not settled here.
- *Cycle ranks beyond 3 (notebook O4.3): none excluded.* `two_pow_le_card` [local, `support.lean`]: a signed family of
  sets whose point functions of all orders below D vanish has at least 2^D members; `four_le_card`: total and
  one-point balance give at least 4. A graph of cycle rank β has fewer than 2^β cycles, so the first non-vanishing
  point function has order at most β - 1. For β ≤ 3 that is the two-point function, the one gluing constrains. For
  β ≥ 4 the two-point function may vanish identically (then at least 8 shortest cycles), and a t-point function needs
  a t-fold budget which gluing does not supply. Gluing adds +1 to the two-point budget and nothing else.
- *Fixed vertices.* `general_twist_glue(_span)` hold with F ≠ ∅ [local]. The cycle form needs `weight_slice` without
  `hf`; see the next missing lemma. Cards at fixed vertices give stronger ties than gluing ([paper input] arf C4.5).

## 3. Second layer: the ring frontier max(e,f) = 2

**Compiled [local]** (`twist.lean`):

- `SideSectorsUpTo D : Prop` (statement only): in `RingSettingFEmpty (p = 2 ∧ q = 2)`, if `max e f ≤ D` then for all
  `m ≤ e + f + 1`: `f + 2 < m → sector G K τ (e+2) m (f+2) = 0` and `e + 2 < m → sector G K τ (f+2) m (e+2) = 0`.
  These are the sectors of the theta test θ(e+2, f+2, m) whose two signed arms are longer than ℓ = e + f + 4 in total.
- `ring_theta_sector_upto D`, `ring_joint_moments_upto D`
  (`RingJointMoments (fun e f => if max e f ≤ D then e + f + 1 else min e f + 2)`), and
  `ring_empty_upto D : SideSectorsUpTo D → RingSettingFEmpty (..) (fun .. e f => max e f ≤ D → False)`.
- `sideSectors_one : SideSectorsUpTo 1` (void range), so `ring_empty_upto 1` reproduces RINGCLOSE.

At D = 2 the hypothesis is one equation per ring: (0,2): `sector 4 3 2 = 0`; (1,2): `sector 4 4 3 = 0`;
(2,2): `sector 4 5 4 = 0`; mirror images likewise. Each has signed arms of total length ℓ + 1.

**Decision [derived]: the second layer is not controlled by the same gluing.**
The theta identities are diagonal: Θ(p,q,c) relates the three sectors with signed pairs (p,q), (p,c), (q,c), and each
unknown side sector occurs in exactly one identity, paired with the main sector it would have to cancel. The side
sector is the two-site function of the layer of Q-odd closed (ℓ+1)-walks bridged by an even arm. That layer has its own
Theorem K and its own +1 from `general_twist_glue` (which holds for every ℓ), but those give it tested against walk
rows and path roots within budget n - (ℓ+1), while the needed quantity sits at the top of the filtration, about six
levels above that budget. This is a statement about the unicyclic and theta families; by item 1 an absolute "cannot"
would need a counterexample, so none is claimed.

## 4. The two leaves without an involution

Plain answer: nothing new. Gluing two walk patterns is 0 = 0 (walk ties hold pointwise). Walk x general pattern F at
`|F| + j = n` gives `Σ_y H_j(y) (ρ_F^K - ρ_F^G)(y) = 0`, the round 73 pairing one level higher and only for
root-symmetrised ρ_F. Without an involution there is no τ-side evaluation, so nothing beyond `faithfulClass_iff` and
`walk_kocay`.

## 5. Filters and restatement check

- The gluing lemma, `class_sum_eq` and the completeness statement hold for tournaments and k-uniform hypergraphs. The
  graph-specific steps in each consequence are: the normal form K = G^Q with a common involution (checked
  `found_matching_twist_normal_form`; in a tournament an involutive automorphism would reverse the arc x – τx), the
  2 x 2 matching blocks behind `oddE` and the signed matching graph (`layerTwo_cycle_form`), and symmetry of the
  quotient matrix in the moment bound.
- **Restatement.** `SideSectorsUpTo D` is equivalent to the emptiness it implies: it is conditional on the ring
  setting, so it holds vacuously once the rings with max(e,f) ≤ D are empty. It names the missing quantity; it is not a
  smaller step. `general_twist_glue` and its cycle forms are identities with satisfiable hypotheses, not emptiness
  statements. The ring setting contains the deck clause and `Q ≠ cut`, so an instance would be a counterexample.
- No small-n search for the conjecture was run; the only script checks a tau-side identity.

## Next fully quantified missing lemma

`B2Ring.WeightSliceFixed` (statement compiled in `twist.lean`; a Prop, not a theorem): `weight_slice` without `hf`,

```lean
∀ n (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), Function.Involutive τ →
  (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) → ∀ Q : Finset (Sym2 (Fin n)), (Q : Set _) ⊆ (matching G τ).edgeSet →
  ∀ i j, (∀ a (p : (matching G τ).Walk a a), p.IsCycle → Odd (p.edges.toFinset ∩ Q).card → i + j + 2 ≤ p.length) →
  ∀ ω : Fin n → Fin n → ℝ, (∀ x y, ω (τ x) y = ω x y) → (∀ x y, ω x (τ y) = ω x y) →
  ∑ x, ∑ y, ω x y * imbalance G (twist G τ Q) τ (i+1) (j+1) x y =
    -2 * ∑ S ∈ cyclePool (matching G τ) Q (i+j+2), signSet G S * mass τ (fun x y : Low τ => ω x y) S i j
```

It is a τ-side identity with no deck hypothesis. Reason it should hold [derived]: `oddE` vanishes when either endpoint
is fixed, and walks through a fixed vertex cancel in `oddE` (reflect the tail after the last fixed vertex), so both
sides are those of G minus its fixed vertices. In the compiled chain `hf` enters through `sum_on_sheets`,
`endpoint_sheets` and `leading_entries`. Consumers: `layerTwo_cycle_form` and `general_cycle_glue_span`, whose proofs
use `hf` only through `weight_slice`, so they would hold with fixed vertices at once; and, with further work on the
other uses of `hf`, the ring budget chain for F ≠ ∅. `weightSliceFixed_of_free` records that the compiled lemma is the
fixed-point-free case.

For item 3 no smaller lemma is known: the blocker is `SideSectorsUpTo 2`, which is a restatement.


## Correction after review (r88/review.md)
- §1 "the connected ones are the tree-like assemblies" holds only when the total is n + parts - 1.
- "+1 and nothing else" describes the identities written down; it is not a derived upper bound.
- `general_twist_glue` at p = 0 is not new (round 56 tie); it is new only at equality with p >= 1.
- "Second layer not controlled" is argued only for theta and unicyclic patterns with two factors. Completeness is modulo Kelly.
