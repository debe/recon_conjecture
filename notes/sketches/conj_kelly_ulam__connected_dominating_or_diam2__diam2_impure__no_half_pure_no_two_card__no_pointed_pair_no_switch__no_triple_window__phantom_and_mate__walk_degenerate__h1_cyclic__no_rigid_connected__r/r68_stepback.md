# r68 step-back: can the "< n" ceiling be removed?

Status: analysis only. Nothing compiled, checked or submitted in this pass. Tags: **[checked]** =
record on main; **[local]** = r60–r67 Scratch compile; **derived** = my paper argument, not
reviewed. No gate, desk write, git, borg or agent. `<R>` = this step; leaf =
`<R>__x__rest__r__r__r__r` (D line; E line by token diff). 2026-12-27.

## 0. Verdict

1. **The diagnosis holds for every count-level transport inside G.** The deck's count content
   is hom(F, ·) for connected F on < n vertices (Proposition R, `hom_counts_and_logic.md`;
   [checked] `kelly_hom_count`); disconnected F are products; per-card counts hom(F, G − v) miss
   exactly the homs onto V. Only spectral identities reach all sizes: closed walks per vertex
   (Hagos; [checked] `closed_tie`, `signed_tie`, already used) and global spanning scalars
   (item 4). A pairing Σ_z d(z)·g(z) is the diagonal z = z′ of a glued pattern, so it pays |g|.
2. **One move changes the shape: work inside the card at a τ-fixed vertex x.**
   - No Q-edge touches x, so K − x = (G − x)^Q is again a matching twist and N_K(x) = N_G(x).
   - Alignment gives an **isomorphism** φ : K − x → G − x, so hom counts agree at every size.
     Products are free there, and the span cost s₀ becomes a separation cost.
   - By Kocay's extension (1984, Lemma 1.5; `card_maps_beyond_counts.md` §1.1), only N(x) must be
     recognised, not the τ-orbits.
   - Free functions tied at the identity exist (§3): closed-walk counts of G − x, closed under
     products and under adjacency images of τ-invariant functions.
   - Derived conclusion: **if N(x) is a union of classes of colour refinement of G − x seeded by
     closed-walk profiles, every card-aligned twist is isomorphic to G.** No s₀, room,
     SpanBound or cycle generation is involved.
3. **What it does not do.** It needs Fix τ ≠ ∅ (automatic for odd n). In the leaf every fixed
   card fails H1 (item 4a), so recognition must come from the signed walk diagonals or from paid
   pins (line 2). Polarity is unchanged: the hypothesis is a positive determination statement
   that no negated leaf clause supplies, so it is a size-free side class until its negation is
   consumed. For Fix τ = ∅ there is no arena (item 3); F1 (`fodder_r67.md` §0) is the best
   available.

## 1. The ceiling, precisely

- **Global.** Pairing ties cost |P| + |R| − 1 < n; s₀ = least s whose tied patterns span the
  τ-invariant vectors.
- **Card-indexed (derived; unused in r60–r67).** G − v ≅ K − v ties hom(F, · − v) for every F;
  with Kelly, the induced copies of F through v are tied for |F| ≤ n − 1 ("vertex Kelly"). They
  are root-symmetrised and still exclude surjective homs. (The r67 Lean uses `hcards` only via
  `pm_rows`, `deg_tie`, `signed_of_vertex`, `Hypomorphic`.)
- **So the ceiling is structural for G.** Removing it needs an arena where the hypomorph is
  *isomorphic*, not merely count-equivalent, and the twist structure survives.

## 2. The five items: (i) mechanism, (ii) new tie, (iii) obligation, (iv) failure, (v) verdict

**Item 1. Kocay / disconnected spanning patterns.** (i) Kocay 1981 (primary UNVERIFIED; Stark,
arXiv:2509.02604 [abs]); r53 compiled `kocay` locally via hom counts. (ii) Nothing:
hom(F₁ ⊔ F₂) = hom(F₁)·hom(F₂) and Σ_{z≠z′} d(z)g(z′) = (Σd)(Σg) − Σ d·g, so a pin as a separate
component is product minus wedge. rh-pairings are inherently connected: the root identification
*is* the gluing. (iii) None. (v) **Dead** (Kocay = Kelly on quotients + multiplicativity).

**Item 2. Symmetric use of K.** (i) τ ∈ Aut K ([checked] `bridge_twist` in `__q`). H1(K, τ) ⟺
H1(G, τ) (derived: walk vectors are rooted trees, tied for every matching twist, [local]
`tree_tie`; degrees are tied pointwise). MG(K) = MG(G) with B_K = B^Q; s₀(K) = s₀(G) whenever
patterns on ≤ s₀ vertices are tied (derived from `pm_cheap_two`). If Q, Q′ are both aligned,
G^{Q′} = (G^Q)^{QΔQ′} is aligned with G^Q: a union of cut cosets, no group law for G. (ii) Nothing:
every tie is symmetric in (G, K). (v) **Dead.**

**Item 3. Card maps as maps.**
- (i) Composites φ_v⁻¹φ_u are corank-2 partial automorphisms. Around an MG cycle their defects
  wander with no control, and the leaf asserts that such partial symmetries exist (r45–47;
  polarity).
- The one zero-cost use of a single map is Kocay's extension: fill the hole when the map carries
  N_K(hole) onto N_G(hole).
  - At a moved u, N_K(u) differs from N_G(u) by the Q-star of u and is not τ-invariant.
    Recognising it needs τ-equivariance (Lemma E), which is the ML wall (r41).
  - At a τ-fixed x, N_K(x) = N_G(x) is τ-invariant, so recognition by tied functions suffices.
- (v) **Live only at fixed holes: line 1.**

**Item 4. Induction via cards; Tutte-type partners.**
- (a) Fixed cards in the leaf are not H1 (derived). ¬`__q` gives e fixing x, commuting with τ,
  preserving unsigned block types off x and moving an orbit. CR on G − x reads only the weighted
  unsigned quotient (weights 0/1/2), so CR(z) = CR(e z) merges two orbits, whereas H1 forces
  CR = orbits (Fact W2, `fields_menu.md` §0). Moved cards carry no involution. **Dead.**
- (b) A partner must be a rooted vector tied pointwise; spanning counts are global scalars, and
  per-vertex spanning counts need rooted overlaps tied only in `pm_cheap` range. Derived:
  det(tI + L) is reconstructible (rooted-forest expansion; c ≥ 2: Kocay; c = 1: [local r53]
  `spanning_tree_count`; UNVERIFIED in the literature), and L = L₊ ⊕ (D₋ − B) gives
  det(tI + D₋ − B^Q) = det(tI + D₋ − B): one global degree-coloured cospectrality, which reduces
  to cospectrality of B on constant-degree blocks (W7, T_{2k}). **Dead as transport.**

**Item 5. `fields_menu.md` §12.** #1 W2 / tw-2 spanning counts: not live (in the arena
K − x ≅ G − x, so nothing is separated; only N(x) is recognised). `card_maps` §5 L1 (recognise,
then extend): live at fixed holes, as line 1. #3 / §7.2 deletion-critical asymmetry becomes line
1's residual: a non-orbitwise α ∈ Aut(G − x) moves N(x) (else α extends to Aut G, whose orbits are
the τ-orbits under H1) and so kills line 1 at x; r55 left §7.2 open in D2H1. The compiled r62–r67
transport feeds line 2.

## 3. Line 1: the fixed-card arena (rank 1; derived, not compiled)

- **(a)** MG joins representatives i < τi, so no Q-edge meets a τ-fixed x, and K.Adj x z ↔
  G.Adj x z ([checked] `hagree` of `bridge_twist`). Δ := A_K − A_G has τ-antisymmetric rows
  ([local] `pm_rows`), so Δ kills τ-invariant vectors.
- **(b)** Walk tie at the identity, with A⁰ := `del A x` ([checked] walk_degree_corank_one).
  - For z ≠ x: 2·(A⁰^k)_zz = [(A⁰^k)_zz + (A⁰^k)_{z,τz}] + (Bm(A⁰)^k)_{z̄z̄}.
  - The bracket agrees for K and G by `sym_part` [checked]; `del` keeps τ-invariance and the
    antisymmetry of Δ, because τy = x ⟺ y = x.
  - Bm(del A x) = Bm A, since x is no representative; so the second term agrees by `signed_tie`
    and `Bm_pow` [checked].
- **(c)** Closure. If c is τ-invariant and tied, A⁰_K c = A⁰_G c, because Δ kills c. Products of
  tied functions are tied. All such functions are natural: c_K(z) = c_G(φ̂ z) for φ̂ = `extE` φ
  ([checked], pointed_pair_symmetric), which fixes x.
- **(d)** Extension. If agreement of every such c at z and z′ forces (x ~ z ↔ x ~ z′), then
  x ~_G φ̂z ↔ x ~_G z ↔ x ~_K z, so φ̂ is an isomorphism K ≅ G. The normal form ([checked]
  `found_matching_twist_normal_form`, `bridge_twist`) turns this into a reconstructible class.

**Typed first obligations.** File `lean/Recon/Scratch/<R>/r68_fixed.lean`, namespace
`Recon.Scratch.R68F`. Imports: Mathlib and the checked walk_diag, walk_degree_corank_one,
pointed_pair_symmetric, found_matching_twist_normal_form and `__q`. Decidability via `classical`.
```lean
theorem fixed_card_transport (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (x : Fin n) (e : Recon.card K x ≃g Recon.card G x) (k : ℕ) (z : Fin n) :
    ((del (K.adjMatrix ℤ) x) ^ k) z z = ((del (G.adjMatrix ℤ) x) ^ k) (extE e z) (extE e z)
theorem fixed_card_walk_tie (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (h1 : H1 G τ) (Q : Finset (Sym2 (Fin n))) (hQM : (Q : Set (Sym2 (Fin n))) ⊆ (MG G τ).edgeSet)
    (hcards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (TW G τ Q) v))
    (x : Fin n) (hx : τ x = x) (k : ℕ) (z : Fin n) :
    ((del ((TW G τ Q).adjMatrix ℤ) x) ^ k) z z = ((del (G.adjMatrix ℤ) x) ^ k) z z
theorem fixed_extend (G K : SimpleGraph (Fin n)) (x : Fin n) (e : Recon.card K x ≃g Recon.card G x)
    (hN : ∀ z : ({x}ᶜ : Set (Fin n)), K.Adj x z.1 ↔ G.Adj x (e z).1) : Nonempty (K ≃g G)
def FixedWalkRecog (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (x : Fin n) : Prop :=
  τ x = x ∧ ∀ z z' : Fin n, z ≠ x → z' ≠ x →
    (∀ k : ℕ, ((del (G.adjMatrix ℤ) x) ^ k) z z = ((del (G.adjMatrix ℤ) x) ^ k) z' z') →
    (G.Adj x z ↔ G.Adj x z')
theorem fixedWalkRecog_reconstructible :
    Recon.ClassReconstructible (fun n G => ∃ τ, H1 G τ ∧ ∃ x, FixedWalkRecog G τ x)
```
**Stretch.** `TiedLvl (H) (x) : ℕ → Set (Fin n → ℤ)` by recursion on ℕ (no `inductive`): level 0
holds the walk diagonals of `del` and the constant 1; level m + 1 adds products and
`del`-adjacency images. Then `tiedLvl_tie`, `tiedLvl_natural` and `fixedCRRecog_reconstructible`.

**Failure modes.** (1) Fix τ = ∅ (even n): void. (2) Any non-orbitwise α ∈ Aut(G − x) kills it
at x. (3) Walk-seeded CR may be blind to the e that ¬`__q` supplies, as walk ties are blind to the
WD witnesses. (4) Novelty not established: rounds 16–19 forced orbit preservation at fixed holes
by rigidity (QD(a), `__q`); none of the notes read uses recognition at the identity. A referee
should grep `…__walk_degenerate/deep/quotient_descent/` first.

**Verdict.** Build. It does not close the leaf: it removes s₀ and the room requirement from the
fixed-point case and leaves a size-free structural residual.

## 4. Line 2: the paid tier in the arena (rank 2, after line 1)

(i) rh(R, G − x) (rooted homs avoiding x) is natural on the card, and tied when R is tied in G and
the x-pinned 2-rooted counts are tied. Derived: F₋₋(z, τx) = −F₋₋(z, x) with τx = x, so F(z, x)
is the orbit-sum part, a rooted count with t coloured 1_{x}, tied by the compiled pairing when
1_{x} is spanned in range (`pm_cheap`, cost about |R| + 2s₀ ≤ n) or isolated by tests (r67
`Isolates`). (ii) N(x) may be recognised by any pattern in that range; the target is unbounded,
so the ceiling bites only the recognisers. (iii) `fixed_pin_tie … (hx : τ x = x)
(hspan : SpanBound G τ s₀) (htree : TreeSpan G τ t) (hst : s₀ + t ≤ n) (R : PatL)
(hk : R.1 + 1 + 2 * s₀ ≤ n) (z) : rhAvoid R (TW G τ Q) x z = rhAvoid R G x z` (constant for the
compiler to fix). (iv) s₀ returns for the recognisers; if s₀ > n/2 only the free tier is left.

## 5. Line 3: the Fix τ = ∅ half (rank 3, builder task only)

F1: Fix τ = ∅ gives s₀, t ≤ n/2, so [local] `admissible_of_free` yields `hypo_rooted_copy` with
room n/2, given `OrbitKrylov` (r67 span §3, a Prop: `KrylovBound G (#{x | x ≤ τ x})`, via
`LinearMap.aeval_self_charpoly` on the τ-invariant subspace). Nothing rises above the ceiling; W9
shows that half range needs D2 to be consumed, and no arena exists here.

**Not ranked.** Vertex-Kelly unique-copy arenas: a unique G[U] gives K[U] ≅ G[U]; for
U = V ∖ F′, F′ ⊆ Fix τ, §3(b) holds and line 1 generalises; elsewhere only CR is free and the
extension meets the Q-star. Laplacian cospectrality (item 4b).

## 6. Next two Fable rounds (~400k tokens each)

**Round 68: build line 1.** One Fable thinker (Lean-first) and one Opus review.
- **Lease and target.** Lease the D leaf `<R>__x__rest__r__r__r__r`, holder
  `<handle>/r68-fixed`. Work §3 in order: `fixed_card_transport`, `fixed_card_walk_tie`,
  `fixed_extend`, `fixedWalkRecog_reconstructible`; `TiedLvl` is a stretch goal.
- **Outputs.** The Scratch file above; handoff and archive in `notes/sketches/<R>/r68/fixed/`.
- **Checked dependencies.** `signed_tie`, `sym_part`, `Bm_pow`, `H1/MG/TW` (walk_diag); `del` and
  the `card_tr` pattern (walk_degree_corank_one); `extE` (pointed_pair_symmetric);
  `bridge_twist` (`__q`); the normal form.
- **Stop** when the four whole proofs compile with standard axioms (hand off), or when the same
  goal fails 3 compile cycles (record it). No proposal and no reduction (side-class rule).
- **Review.** Recompile. Check that FixedWalkRecog neither implies nor follows from `__q`'s
  hypothesis. Read the leaf statement for any clause whose negation forces N(x) to be
  unrecognisable at every fixed x (by reading, not by enumeration).

**Round 69: depends on round 68.**
- If round 68 is green:
  - (a) build `fixed_pin_tie` (line 2);
  - (b) one bounded thinking pass on the residual, typed first:
    `FixedResidual G τ x := ∃ z z', z ≠ x ∧ z' ≠ x ∧ (∀ m, ∀ c ∈ TiedLvl G x m, c z = c z') ∧
    G.Adj x z ∧ ¬ G.Adj x z'`. Its obligation: on leaf graphs, FixedResidual at every fixed x
    yields a non-orbitwise automorphism of G − x (the §7.2 profile) or contradicts a negated
    leaf clause. Consumer, compiled against the frozen statement module:
    `leaf ∧ Fix ≠ ∅ → FixedCRRecog ∨ FixedPinRecog ∨ ∀ x fixed, FixedResidual`.
- If round 68 is red: one bounded thinking pass on the recorded goal only.

**Do not fund** further in-G stages (pins, traces, toral, mixed certificates), Kocay, Tutte or
Laplacian partners, symmetric-K variants, or field sweeps.

## 7. Sources

Kocay, J. Austral. Math. Soc. A 37 (1984) 317–336, Lemma 1.5 [repo: `card_maps_beyond_counts.md`
§1.1]. Kocay 1981, Laplacian forest expansion: UNVERIFIED. Fact W2, §7.2: `fields_menu.md`. F1:
`fodder_r67.md` §0.
