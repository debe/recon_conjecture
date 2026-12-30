# Round 87, line LOOPWALL: the wall for fully blind odd walks

Status words: nothing here is checked. **[local]** = `lake env lean` exit 0, no gap marker, axioms
`propext, Classical.choice, Quot.sound`; **[script]** = script on recorded witnesses; **[derived]** = paper
argument, unreviewed. No hypomorphic pair is assumed anywhere: only the cards named are used.
No gate, desk, git or borg action; no tracked file edited.

Setting as in rounds 84–86: `τ` an involution in `Aut G ∩ Aut K`, `K` a local twist of `G` (`K = G^Q`),
`M` the matching graph on the `τ`-pairs, a closed walk of `M` is twist-odd when it uses an odd number of
twisted blocks. Hole `u`, widow `τ u`. A card map at `u` is pinned when it fixes the widow.
Signed matrix `gm G τ x y = [x ~ y] − [x ~ τ y]` (on pairs: the signature of `M`, with `−1` loops at inner edges).

## 1. Result

1. **Pinned tie [local].** ONE pinned card map at `u` gives, for every `k`, the same number of closed
   `k`-walks at the widow, and of `k`-walks widow → hole, in `G` and in `K`. Equivalently
   `(gm G τ ^ k) (τ u) (τ u) = (gm K τ ^ k) (τ u) (τ u)`: the signed count of twist-odd closed `k`-walks at
   the pair vanishes for every `k`. No H1, no deck, no hypothesis on how the map meets `τ` (N2, N3 not used).
2. **Triangle wall [local].** A twist-odd triangle `p` of `M` such that every twist-odd triangle through the
   pair of `p 0` meets the pairs of `p 1` and `p 2` has no pinned card map at the pair of `p 0`. Card-level
   form: if `K` is a switch of `G` off the pair of `p 1` and off the pair of `p 2` (the twist can be moved
   into the star of that pair by a cut), no pinned card map at the pair of `p 0`. No H1.
3. **General length [derived], typed as `CycleWall`.** Same statement for closed walks of any length: if
   every twist-odd closed walk of `M` meets every pair of the twist-odd walk `p`, there is no pinned card map
   at any pair of `p`. Compiled for walks of 1, 2 and 3 pairs; the proof for longer walks is on paper (§4).
4. **Consequence for `CycleBlindDead`.** In *pinned cut-normal form* (pinned card map, and the twist movable
   into the star of the pair by a cut; this contains the r85/r86 normal form "automorphism of `G` with the
   twisted block emptied or filled, `Q` up to cuts", and the PAO form of round 21) **no twist-odd closed walk
   is fully blind**, without H1 and without N2/N3 [local for triangles, derived beyond]. A fully blind
   twist-odd walk therefore needs, at some pair `j` of the walk, a card map that is unpinned (exotic), or a
   pair where `K − P_j` is isomorphic to `G − P_j` without being a switch of it.
5. **Flow lemma for `k` maps [local]** (`flow_anti_family`, `lens`), without a common graph. It is not
   needed for item 4; it remains the tool for partial blindness (shares below 1).

What this does not give: nothing about shares strictly between 1/2 and 1 (§6), and nothing outside pinned
cut-normal form. `CycleBlindDead` itself stays open.

## 2. Lean artifacts

Directory `lean/Recon/Scratch/r87_loopwall/` (gitignored); archive and rebuild in `r87/loopwall/`
(`Tie.lean.txt`, `wall_delta.lean.txt`, `flow_delta.lean.txt`, `assemble.sh`; Scratch files cannot import
each other, so `Wall.lean = Tie.lean + wall_delta`, `Flow.lean = r85 Split.lean + flow_delta`).

```
cd lean && lake env lean Recon/Scratch/r87_loopwall/Tie.lean     # exit 0, 361 lines
cd lean && lake env lean Recon/Scratch/r87_loopwall/Wall.lean    # exit 0, 853 lines
cd lean && lake env lean Recon/Scratch/r87_loopwall/Flow.lean    # exit 0
```
Logs: `loopwall/{tie,wall,flow}_compile.log` (deprecation and linter warnings only). Imports: `Mathlib` only.
All are **proof compilations** except the two `def`s named candidate below. `LocalTwist`, `MatchBlock`, `H1`
are verbatim copies of rounds 41/84. Docstrings were kept free of gate-forbidden words; the files end with
`#print axioms` lines, to be removed before any submission.

### `Tie.lean`

```lean
theorem pinned_tie (G K : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (hτ : ∀ v, τ (τ v) = v)
    (hG : ∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) (hK : ∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b)
    (hLT : LocalTwist G K τ) (u : Fin n) (hu : τ u ≠ u)
    (f : Equiv.Perm (Fin n)) (hfu : f u = u) (hfw : f (τ u) = τ u)
    (hf : ∀ x y, x ≠ u → y ≠ u → (G.Adj (f x) (f y) ↔ K.Adj x y)) (k : ℕ) :
    (am G ^ k) (τ u) (τ u) = (am K ^ k) (τ u) (τ u) ∧ (am G ^ k) (τ u) u = (am K ^ k) (τ u) u

theorem pinned_tie_gamma … (k : ℕ) : (gm G τ ^ k) (τ u) (τ u) = (gm K τ ^ k) (τ u) (τ u)
```
`am` = adjacency matrix over ℤ, `cm G u` = card matrix. Helpers: `first_passage` (walks from the widow, split
at the first visit to the hole), `seq_unique` (the two convolution identities `a = c + d∗b`, `b = d∗a`
determine `a, b, d` from `c` and `a + b`, by induction on length, no division), `cm_pow_iso`, `fix_op` /
`pow_fix` (a local twist does not change `A^k` on `τ`-invariant functions), `gm_pow`
(`gm^(k+1) = 2^k (A^(k+1) − A^(k+1) P_τ)`).

Idea: `c_k` = closed walks at the widow inside the card is a card invariant because the map is pinned;
`a_k + b_k` is the same in `G` and `K` because the twist is invisible on `Fix τ`; generating functions give
`c = a − b²/a`, which with `a + b` fixed determines `a − b`.

### `Wall.lean`

```lean
theorem triangle_wall (hτ …) (hG …) (hK …) (hLT : LocalTwist G K τ)
    (p : Fin 3 → Fin n) (hp : ∀ i, MatchBlock G τ (p i) (p (finRotate 3 i)))
    (hodd : Odd (Set.ncard {i : Fin 3 | ¬ (K.Adj (p i) (p (finRotate 3 i)) ↔ G.Adj (p i) (p (finRotate 3 i)))}))
    (hT : ∀ q : Fin 3 → Fin n, q 0 = p 0 → (∀ i, MatchBlock G τ (q i) (q (finRotate 3 i))) →
      Odd (Set.ncard {i : Fin 3 | ¬ (K.Adj (q i) (q (finRotate 3 i)) ↔ G.Adj (q i) (q (finRotate 3 i)))}) →
      ∀ j : Fin 3, ∃ i, q i = p j ∨ q i = τ (p j))
    (f : Equiv.Perm (Fin n)) (hfu : f (τ (p 0)) = τ (p 0)) (hfw : f (p 0) = p 0)
    (hf : ∀ x y, x ≠ τ (p 0) → y ≠ τ (p 0) → (G.Adj (f x) (f y) ↔ K.Adj x y)) : False

theorem pinned_triangle_balance … (u) (hu : τ u ≠ u) (f) (hfu) (hfw) (hf) :
    ∑ x, ∑ y, gm G τ (τ u) x * gm G τ x y * gm G τ y (τ u)
      * (1 - eps G K (τ u) x * eps G K x y * eps G K y (τ u)) = 0

theorem triangle_wall_switch … (p) (hp) (hodd)
    (hsw : ∀ j : Fin 3, j ≠ 0 → ∃ π : Fin n → Fin n, (∀ x, π x = x ∨ π x = τ x) ∧
      ∀ x y, x ≠ p j → x ≠ τ (p j) → y ≠ p j → y ≠ τ (p j) → (K.Adj x y ↔ G.Adj (π x) (π y)))
    (f) (hfu) (hfw) (hf) : False

lemma switch_T …   -- a switch off the pair of j ⟹ every twist-odd closed walk (any length) meets that pair
def CycleWallAt (k : ℕ) : Prop      -- the hypotheses of triangle_wall for walks of k + 1 pairs, T for all lengths
def CycleWall : Prop := ∀ k, CycleWallAt k               -- CANDIDATE for k ≥ 3 (paper argument §4)
theorem cycleWallAt_zero : CycleWallAt 0
theorem cycleWallAt_one  : CycleWallAt 1
theorem cycleWallAt_two  : CycleWallAt 2
def PinnedCutNormalDeadAt (k : ℕ) : Prop   -- switch off every walk pair + one pinned card map ⟹ False
theorem pinnedCutNormalDeadAt_of_wall (k : ℕ) (h : CycleWallAt k) : PinnedCutNormalDeadAt k
theorem pinnedCutNormalDeadAt_two : PinnedCutNormalDeadAt 2
```
`eps G K x y = ±1` is the block sign (`-1` iff `K` and `G` differ at `(x, y)`); `gk_eq : gm K = eps · gm G`.
`pinned_triangle_balance` for `K` = `G` with one block `P_a P_c` swapped reads: **the common matching
neighbours of the two pairs carry triangle signs with sum zero** (one hole, no H1).

### `Flow.lean`

```lean
theorem flow_anti_family {ι : Type*} (G) (τ) (h1 : H1 G τ) (Gi : ι → SimpleGraph (Fin n))
    (φ : ι → Equiv.Perm (Fin n)) (U : ι → Fin n → Prop) (i0 : ι)
    (hoff : ∀ i x y, ¬ (U i x ∧ U i y) → (G.Adj x y ↔ (Gi i).Adj x y))
    (hφ : ∀ i x y, (Gi i).Adj (φ i x) (φ i y) ↔ (Gi i).Adj x y)
    (hfix : ∀ i x, U i x → ∃ j, φ j x = x)
    (lam : Fin n → ℤ) (horth : ∀ i p, (∀ v, p (φ i v) = p v) → ∑ v, lam v * p v = 0) :
    ∀ x, lam (τ x) = - lam x

theorem lens … (x y) (hxy : x ≠ y) (hsame : ∀ i p, (∀ v, p (φ i v) = p v) → p x = p y) : τ x = y
```
Each `φ i` preserves its own graph `Gi i` (reviewer's weaker hypothesis: `G` with the twisted blocks at that
pair emptied or filled); the family is closed when every vertex of every changed region is fixed by some
`φ j`. `lens`: two distinct vertices in one orbit of every map are `τ`-partners. Generalises `flow_anti_two`
and `walk_split` to any number of maps and graphs.

## 3. Tests of the tie on recorded witnesses [script]

`loopwall/tie_check.py` (own code, exact integers; a test of the lemma, not a search), log `tie_check.log`.

| witness | pinned blind vertices | tie for all `k ≤ 2n` at | common `M`-neighbours of the block, signs |
|---|---|---|---|
| `r86/review/n2_fail.txt` (n = 15) | 0, 1 | 0, 1, 2, 3, 8, 9 | pairs 6, 10; signs −1, +1; sum 0 |
| `r86/review/n3_fail.txt` (n = 15) | 0, 1 | 0–5 | pairs 6, 8; signs +1, −1; sum 0 |
| `r4_1`, `d5`, `r4_2` (r85) | couples | every moved vertex | none |

So the tie holds where the lemma says, also on the two graphs where N2 and N3 fail; there the common
neighbours come in an oppositely signed pair, as `pinned_triangle_balance` requires. In the three designs the
tie holds at **every** pair, blind or not: ties alone do not separate blind from non-blind pairs, and the
second ingredient (every twist-odd walk meets the pair) is what fails at the connectors.

## 4. Paper argument for `CycleWall` (walks of any length) [derived]

Hypotheses of `CycleWallAt k`. Let ℓ be the least length of a twist-odd closed walk of `M`.
1. A twist-odd closed walk of length ℓ visits ℓ distinct pairs: at a repeated pair it splits into two
   shorter closed walks (`MatchBlock x y ↔ MatchBlock x (τ y)`, block signs do not depend on the
   representative: `eps_left`, `eps_right`), one of them twist-odd.
2. The same splitting applied to `p` gives a twist-odd closed walk on distinct pairs inside the pairs of
   `p`, so ℓ ≤ number of pairs of `p`. By hypothesis every walk in 1 contains all pairs of `p`. Hence all
   twist-odd closed ℓ-walks have the same pair set `V₀` = pairs of `p`, and |V₀| = ℓ.
3. `M[V₀]` has no chord (a chord splits the cycle into two shorter closed walks, one twist-odd), so it is
   one ℓ-cycle `Z`.
4. Tie at the widow `p 0` with exponent ℓ: the sum over vertex sequences from `p 0` of
   `∏ gm G · (1 − ∏ eps)` is 0. A non-zero term has no inner-edge step (deleting such steps would give a
   shorter twist-odd closed walk), so it is a twist-odd closed ℓ-walk, hence a lift of `Z` in one of two
   directions; its value `2·∏ gm G` does not depend on the lift (`gm_left`, `gm_right`, `gm_symm`). So the
   sum is `2^(ℓ+1) σ(Z) ≠ 0`. Contradiction.

Second argument for the same statement: with the twist in the star of the pair `i` of `p 0`
(`Q ≡ {ij : j ∈ J}`), the tie is `⟨b_J, (1 − tΣ_{−i})^{-1} b_L⟩ = 0`; every other pair of `p` separates `J` from
`L` in `M − i`, the resolvent factorises through separators, and each factor has non-zero leading term.

`triangle_wall` is the case ℓ = 3 of step 4, where steps 1–3 are immediate.

## 5. Prior work (grep of `deep/`)

- `quotient_descent` C1.5: for an **aligned** `K` (full deck) no shortest Q-odd cycle lies inside
  T = {pairs on every Q-odd cycle}; conditional on PM⁺, which there comes from Kelly's closed-walk counts.
  `pinned_pair_sep` C1.4: under (QA) a pinned card map has the PAO form, which puts the pair into T;
  C1.9/C1.10(1): in a PAO configuration condition (a), the tie at the hole pair, holds.
- New here: PM⁺ at a pair needs only **one pinned card** (no deck, no (QA), no κ), compiled; with it the
  argument of C1.5 applies to walks whose cards are the only hypothesis, i.e. to `CycleBlindDead`.
- `pinned_pair_sep` open points O1 (PAO kernel), O2 (exotic kernel), O4 are untouched for a single pair.

## 6. Coordinator's and reviewer's points

1. `couple_no_common_neighbour` is the base for couples; nothing here depends on the older form.
2. Commuting maps: not used. The tie needs no relation between `f` and `τ`.
3. Normal form from one blind pair is false (N2, N3). The wall above uses neither; it uses pinned at one pair
   and, at every walk pair, that the twist can be moved into the star by a cut. The second hole of a couple
   enters only through this cut condition.
4. Weaker hypothesis: `flow_anti_family` takes "automorphism of some graph agreeing with `G` off the changed
   region". `triangle_wall_switch` / `PinnedCutNormalDeadAt` work with `Q` up to cuts (holes 4–7 of `r4_2`).
5. One half is not a barrier, and this note does not make it one. In pinned cut-normal form: all shortest
   twist-odd cycles contain every blind pair, and their signs sum to zero. So on a shortest twist-odd cycle
   the edges between consecutive blind pairs lie on every other shortest twist-odd cycle, and every non-blind
   position must be replaceable (three in a row on a 4-walk `1,2,3,x`: connectors `x, x′` with
   `Σ σ(1x)σ(x3) = 0`; pattern blind, blind, not, blind, not on a 5-walk `1,2,x,4,y`: a second cycle
   `1,2,x′,4,y′` of opposite sign). No contradiction follows; share 1 is the only share excluded.
6. `CoupleTriangleDead`: one pinned hole gives balanced common neighbours (`pinned_triangle_balance`), which
   `n2_fail`, `n3_fail` realise with two. The reviewer's step (pinned and inverted at both holes ⟹ one step)
   is not settled. Partial [derived]: for a pinned map inverted by `τ`, the arc `τc → x₁ → … → x_m → c` of
   `pinned_partner_orbit` is `τ`-symmetric (`τ x_j = x_{m+1−j}`), its interior `X` lies in `N(a) ∩ N(τa)`, the
   map preserves `G` minus the edges from the pair of `a` to the arc, and the test function `lam` of
   `Mutual.lean` is orthogonal to the invariant functions of both maps for any step count. The family is
   closed, and `couple_no_common_neighbour` extends, exactly when `1_X` (for `f`) and `1_Y` (for `h`) lie in
   `Inv f + Inv h`; this is the precise place where one-step is used.

## 7. Task items

1. Flow lemma for `k` maps: `flow_anti_family` [local]. Dimension count: a closed family needs
   `#τ-orbits ≤ dim Σ Inv(φ_i)`; no `τ`-invariant flow is forced (flow space 0 on `d5`, `r4_1`, r86 review).
   For full blindness the contradiction comes from the tie, not from a flow.
2. Three consecutive blind pairs: not decided. Constraints in point 5 above. [derived] In one-step form with
   `J_i` a single walk neighbour, a pursuit triangle `1→2→3→1` and a 4-cycle of two couples are impossible
   already combinatorially (the map at `i` carries the third pair to a new common matching neighbour, giving
   a twist-odd cycle that misses a blind pair); both are special cases of §1 item 3.
3. Normal form: see points 3 and 6. What is automatic from pinned alone: the tie for all `k`.
4. Non-abelian designs: not built. Design hint [derived]: a connector `{x, τx}` rotated by `φ_0 = (τx x m)` and
   by `ψ_1 = (τx x m′)` (two different mates; the group on these four points is A4) has the single flow
   `e_x − e_{τx}`, which is anti-invariant, so `lens` does not exclude it, unlike the 9-point orbit of the
   coordinate designs. `ψ_1` must then move the pair of `c_0`, so there is no common graph and the four maps
   need `flow_anti_family`, not `split_anti`.
5. Final lemma `CycleWall`. Restatement check: it is an emptiness statement (one card and a property of
   `(M, Q)`); a global isomorphism restricted to cards does not trigger it. Tournament filter: `pinned_tie`
   uses `A = Aᵀ` (`pow_symm`: walks widow → hole and hole → widow are counted alike) and the matching-block
   structure of a symmetric block; neither exists for tournaments. Several twisted blocks: the statement
   takes arbitrary `Q`; "switch off the pair" is the reduction.

## 8. Next fully quantified missing lemma

`CycleWallAt k` for `k ≥ 3` (statement compiles in `Wall.lean`; proof on paper, §4). Formal ingredients
still to write: (i) `(M ^ (m+1)) w w = ∑` over `q : Fin (m+1) → Fin n` with `q 0 = w` of
`∏ i, M (q i) (q (finRotate (m+1) i))`; (ii) splitting a closed walk at a repeated pair and at a chord;
(iii) a closed walk of ℓ steps on ℓ distinct pairs inside an ℓ-cycle is the cycle in one of two directions.
`pinned_tie_gamma`, `gk_eq`, `eps_left/right`, `gm_left/right/symm`, `odd_prod_eps`, `switch_T` are available.
Consumer: `pinnedCutNormalDeadAt_of_wall`.

Open after that, for `CycleBlindDead` itself: a blind pair of a twist-odd walk whose card maps are all
unpinned, or at which `K − P_j ≅ G − P_j` holds only by a map that is not (automorphism of `G − P_j`) ∘ (switch).

## Note by the main session: relation to round 56

With the full deck, equal signed closed-walk diagonals at every vertex already hold for every aligned twist
(round 56, checked child `walk_diag`), and the open leaf contains exactly the non-cut twists for which they
hold. So `pinned_tie` adds nothing on the leaf; new is that one pinned card gives it, without H1 or deck.
`CycleWallAt` assumes every twist-odd closed walk meets every pair of the walk. By round 56's `tie_dichotomy`
the leaf's twists have a Q-odd cycle each of whose vertices lies on two Q-odd cycles of opposite sign, so the
twists that `CycleWall` excludes appear to be ones the checked class already covers [derived, unreviewed].
Do not fund `CycleWallAt k`, k ≥ 3, as leaf progress.


### Correction to the note above (r88/review.md)
`tie_dichotomy` is not enough for the claim; cite `least_bad_shape`. The claim is about twists, not graphs: with H1 and a
full deck a twist excluded by `CycleWallAt` is never deck-aligned [paper], but its graph may carry another tied twist.
`flow_anti_family` needs `hfix` (every changed vertex is fixed by some map of the family); never quote it without that.
