# r28 outside view: arithmetic tensor geometry, parity lifts, and what is left

Round 28 outside view, 2026-12-13 (Opus). Target: Lemma ML and the r27 wall.
**Status.** Paper only: nothing checked, no Lean probe compiled, no graph enumerated. `openai/math`
sources are unrefereed. *(derived)* = worked out here by hand, not refuter-checked.
Notation: M = M_τ on pairs, σ ∈ C¹(M; 𝔽₂) is the matching signature (straight = 0,
crossed = 1), K = G^Q has signature σ + Q, E = {π_S} ∩ Aut G, and the ring R(p,q;e,f) and windings
W_st are as in `RingSettingFEmpty`.

## 1. Verdict on (a): arithmetic tensor geometry and the Stepanov/Bombieri template

**Source shape** (ERH preprint lines 143–330 and 560–620; ATG intro lines 107–460):
(i) one nonzero auxiliary integer (Vandermonde); (ii) multiplicity p^{⌊j/p⌋} at every prime at
once, since columns t and t^p agree mod p (Frobenius); (iii) a size bound; (iv) amplification by
tensor powers, with spectral functionals bounding a trace whose errors are small at one place and
2^q-divisible at another.

**Dictionary (derived).** The template maps onto reconstruction exactly; the output is a known theorem.
- *Auxiliary object.* For a pattern F, put P_G(F;x) = Σ_{φ∈Hom(F,G)} Π_{u∈F} x_{φ(u)} and let S_G be its
  symmetrisation over S_n. Then D_F := S_G − S_K is a homogeneous polynomial of degree |V(F)|.
- *Places.* These are the n coordinate hyperplanes x_v = 0. Setting x_v = 0 gives
  Σ_w S_{G−w}(x′), which depends only on the deck. So D_F vanishes on every hyperplane, and
  x₁⋯x_n divides D_F.
- *Stepanov count.* Multiplicity 1 at n places, against degree |V(F)|, gives D_F = 0 when
  |V(F)| < n. Evaluating at x = 1 gives **Kelly's lemma (hom form)**. The Kelly vertex budget is
  therefore exactly the r = 1 Stepanov bound.
- *What r = 2 would need.* Multiplicity 2 on the hyperplane x_v = 0 means equal symmetrised
  weights for the homs that hit v at most once, which is the card G − v together with N(v).
  That is G itself, so no deck-forced source of r = 2 exists. Spanning patterns
  n ≤ |V(F)| < 2n would need r = 2 everywhere.

**Ingredient by ingredient.**
- **(i) is available.** For spanning F, Δ_F = hom(F,G) − hom(F,K) = inj(F,G) − inj(F,K), because
  every non-injective hom factors through a quotient below the budget. By Fact W2
  (`fields_menu.md` §0), some Δ_F with tw(F) ≤ 2 is nonzero.
- **(ii) is available only as a fixed amount, never growing.**
  - Aut F acts freely on inj(F,·) (precomposition).
  - Under H1, Aut G = E (iso_fiber: automorphisms preserve orbits, so they are partial swaps).
    π_S ∈ Aut G ⇔ δ_M(S) = ∅. Hence **|Aut G| = |Aut K| = 2^{c(M)}**, where c(M) is the number
    of components of M, and E acts freely on bijective homs.
  - So v₂(Δ_F) ≥ c(M), plus the FPK parity bit. The ring lives in one component, and nothing in
    the setting makes c(M), or any exponent, grow.
- **(iii) is available but trivial:** |Δ_F| ≤ n^n; F = G gives Δ = 2^{c(M)}(1 − [K ≅ G]).
- **(iv) is missing.**
  - The only known deck-functorial construction is the complement (`fields_menu.md` §10). Disjoint
    unions, products and blow-ups give cards containing a near-full copy of G, so they are not.
  - Pattern-side powers F^{+k} leave the budget.
  - Kocay products are the only numeric "tensor power", and generic Kocay pushes are dead.
- **The spectral apparatus is blind to [Q] (derived from the source).**
  - The Gaussian cut formula (ATG Thm `thm:code-cut`, lines ~7010–7035) gives
    r_{T_C}(S) = |π_S C||π_{J∖S} C|/|C| and states that "both formulas hold on translating C to an
    affine coset".
  - The natural code here is B¹(M), or the per-projection lift code (§2). The twist moves σ + B¹
    to σ + Q + B¹, which is a translate. So every spectral functional has the same value on both.
  - This is the tensor form of walk-blindness, and it is the same blindness that §2 finds for hom
    counts: a coset is visible only through whether it is empty.

**The B2 programme is already a Stepanov argument in the walk-length variable (derived).**
- *Object.* The twin series g(t) = Σ_k (w_k(xt) − w_k(xf)) tᵏ is p(t)/det(I − tÃ), with
  deg p ≤ n/2 − 1 (Krylov/`walk_krylov`).
- *The one place.* Kelly (`opened_weight_zero`, `ring_structure` 5) gives vanishing at t = 0 to
  order ≥ n/2 − L + 1.
- *The shortfall.* The count falls short by L − 1, and that is precisely the r27 window.
- *The one candidate for a second place.* The complement is deck-functorial, and the ring setting
  is complement-closed: same M and Q, σ̄ = σ + 1, H1 is preserved because 1 lies in the Krylov
  space, and cards complement (`L_found_hypomorphic_compl`).
  - By Sherman–Morrison, g_Ḡ(t) = (unit)·g_G(−t/(1+t)).
  - This involution of the t-line fixes 0 and swaps ∞ ↔ −1. So "degree drop of p_Ḡ" is
    equivalent to p_G(−1) = 0.
- *Why it adds nothing.* Ḡ's Kelly identities are those of G, because induced counts below n are
  complement-symmetric. The only information at ∞ is the degree bound, which is identical for G
  and Ḡ. So the complement gives no second place.
- *Conclusion.* The t-line has three distinguished points (0, ∞, −1) and the deck supplies
  vanishing only at 0. A missing place cannot be walk/spectral data, consistent with r27.

**Verdict (a).** Not portable, and the reason can be stated exactly.
- Ingredients (i) and (iii) exist.
- Kelly's lemma *is* the r = 1 case of (ii).
- What is missing is a **deck Frobenius**: an identity that makes a pattern with a doubled vertex
  agree with the deck modulo something, so that the multiplicity grows. Also missing is (iv), any
  amplification compatible with hypomorphism.
- The method needs a deck operation that does not exist. This is a precise obstruction, not a
  dismissal.
- **Revival condition:** deck-forced congruences Δ_F ≡ 0 (mod p^r) with r unbounded, or a
  deck-functorial Φ with Φ(G), Φ(K) hypomorphic and |Φ(G)| > n.

## 2. Verdict on (b): `ParityLifts/LiftCounts.lean` (CFI hom dichotomy)

**The translation is exact (derived).**
- Each vertex of a pair gets a sheet bit s ∈ 𝔽₂.
- A hom F → G is a typed projection ψ: F → base together with a solution of an affine system:
  - s_x + s_y = σ_ij on matching-block edges;
  - s_x + s_y = 1 on within-pair edges;
  - no equation across K₂,₂ blocks, empty blocks or fixed points.
- Q shifts only the right-hand side. So hom(F, G^ρ) = Σ_ψ 2^{c(ψ)}·χ_ρ(ψ), where c(ψ) is the
  number of components of the constraint graph and χ_ρ(ψ) = [ψ*ρ is a coboundary on the matching
  part of the image].
- Their parity b sits on base vertices and ours on base edges, but the proof pattern
  (`homSolutionsEquiv`, `homogeneousTranslate`) transfers unchanged.
- `homCount_lift_le`, `_eq_iff` and `_strict_iff` then give **hom(F, G^ρ) ≤ hom(F, G^{σ+σ}) for
  every F**: the untwisted reference G^{σ+σ} (= `twist G τ σ`, all straight) dominates, and the
  inequality is strict iff some projection of F carries an odd cycle of ρ.

**Is there a one-directional G-vs-K comparison? No (derived).**
- Per projection, Δ = 2^{c}(χ_σ − χ_{σ+Q}), which takes the value +, −, or 0.
- A sign-definite total needs [σ]|_img = 0 on every image where [Q] ≠ 0. That says "G is untwisted
  wherever K is twisted", which is PM⁺ (closed) or Roberson positivity (`fields_menu.md` §1.2,
  K9/K12, dead).
- On the ring the sign is provably indefinite:
  - The length-L closed walks with Q-odd holonomy are exactly the four W_st, traversed once, by
    minimality.
  - So tr A_G^L − tr A_K^L = 4L·Σ_{s,t}(−1)^{σ(W_st)}. The left side is 0 (L < n, Kelly), so
    exactly two windings are σ-even.
  - Since σ(W_st) = a_s + c_t + const, at least one digon is σ-odd, and then every image that
    contains the whole ring has χ_σ = χ_{σ+Q} = 0.
  - This is the `side G pool true/false` split of `ring_packet` (r26d2). The parity-lift view
    adds nothing there.
- The reference G^{σ+σ} is not deck-visible.

**Verdict (b).**
- The dichotomy applies verbatim, and it explains *why* everything is blind: a nonempty solution
  coset has a size independent of ρ, so [Q] enters only through emptiness. This is the same
  translation-invariance as in (a).
- It gives no sign-definite comparison the deck can contradict.
- Worth porting only as a ~150-line bookkeeping lemma (`homCount_twist`, below) if a spanning-count
  line is reopened.

## 3. Angles

Only two angles survive the kill lists (triage K1–K24, dead ends, `fields_menu`,
`undeepened_lines`); both are tests, not attacks. Not padded to four; §4 lists the rejected ones.

### Angle 1: a deck Frobenius probe (the only Stepanov-shaped test left)
- **Idea.**
  - Stepanov needs multiplicity ≥ 2 at a place. The single place in this setting where a second
    order could be deck-forced without knowing G is a *pair* hyperplane: restrict to τ-invariant
    weights x_v = x_{τv} = y_O and ask for the vanishing order in y_O.
  - Homs hitting O at most once are card data: G − v and G − τv are cards, and G − O is a 2-card,
    which Kelly determines only as a multiset. If FPK at |W| = n − 2 (R1/SYL) pins G − O ≅ K − O
    for one orbit O, D vanishes to order 2 along y_O. Combined with the E-free action (v₂ ≥ c(M)),
    this gives one extra unit of multiplicity.
  - I expect the count to stay short by about n − 1. The test is whether *any* orbit gets order 2
    for free.
- **First formal obligation.** A G-only, Lean-statable statement:
  `(P_G F (fun v => y (orbit v)))` restricted to `y O = 0` equals the weighted count on
  `G.induce (O)ᶜ`, for `O = {a, τ a}`. Then the conditional: `Nonempty (G.induce Oᶜ ≃g (twist G τ Q).induce Oᶜ)`
  implies equality of the order-≤1 parts. Use `Recon.card`, `twist`, and the integer `walkZ` from
  `b2_ring_r27d1/source.lean`.
- **What defeats the analogues.** τ must be an automorphism of *both* graphs. A tournament has no
  involutive automorphism (t5: FPK is unavailable). For 3-uniform hypergraphs the pair link is a
  set (Kocay), so G − O carries no matching to compare.
- **Wall.** The Kelly budget, by one vertex. It might pass because pair deletions are exactly where
  FPK is strongest (i5 #2 SYL needs only U_i, which is automatic under H1; triage §0.4).
- **Odds.** About 2% for ML; about 30% that it yields a clean conditional lemma.
- **Kill (one sitting).** Show that order 2 along y_O is *equivalent* to G − O ≅ K − O. That
  makes it R1's hypothesis restated (dominated by R1(b)). If so, stop.

### Angle 2: the lift ledger as a sorting filter for the r27 "spanning structures" step
- **Idea.**
  - By §2, every hom-count-type deck identity sees [Q] only through consistency indicators of
    images that contain a Q-odd cycle. On the ring, the full-ring images cancel because a digon is
    σ-odd.
  - So any spanning (Kocay-type) identity that r27 proposes is useful only if its Q-sensitive images
    contain **exactly one σ-even winding and not its partner**. That is an image that separates
    A_true from A_false, which is precisely the twin separation r27 cannot reach.
  - The filter therefore predicts that Kocay covering identities must *name* a twin. Naming is what
    costs vertices (K12).
- **First formal obligation.**
  `homCount_twist : homCount F (twist G τ Q) = ∑ ψ, 2 ^ c ψ * [consistent (σ + Q) ψ]` for `F`
  arbitrary. Port `homSolutionsEquiv` and `homogeneousTranslate` from `LiftCounts.lean`. Mathlib
  plus 𝔽₂ linear algebra suffice. Then add the corollary
  `homCount F (twist G τ Q) ≤ homCount F (twist G τ σ)`.
- **What defeats the analogues.** The affine system needs an involution with symmetric 2-element
  fibres. Stockmeyer's twist sits inside an oriented antipodal pair, and Kocay's 3-graph twist sits
  in a vertex link (round 16 §6), so neither gives a pair system (UNVERIFIED that none exists).
- **Wall / odds.** It passes no wall: 0% as a proof route, but a cheap, high-value filter.
- **Kill.** If the r28 thinker's Kocay candidate has no image separating the twins, drop it before
  any compile.

## 4. Considered and rejected (one line each)
- **Fibre product G ×_B K / its diagonal quotient (the pure Q-cover).** Connected over a Q-odd
  cycle iff [Q] ≠ 0, which makes it a perfect auxiliary object. But it needs a fibre-respecting
  identification of the cards, which is ML (circular, as K4).
- **Two-error rigidity.** In the s/d lattice the twist is a 2-divisible perturbation, and mod 2
  A_K = A_G + S·Q·Sᵀ, so Fix and Anti collapse. On cards this is the pinned-degree parity, already
  checked (`L_found_pinned_*`), plus R4.
- **Han/Shearer entropy on spanning lifts:** the (n−1)-marginals are not deck-determined.
- **Product amplification (G[H], G×K₂, 2G):** not deck-functorial; see §1(iv).
- **Kocay products in the aligned setting, at card level.** Σ_v Π_i hom(F_i, G−v) is the vertex
  moment Σ_x Π N_{F_i}(x) of hitting functions. Alignment already makes these equal pointwise
  (N^G − N^K ≡ Δ_F, which is constant in x). Only the global Kocay expansion carries spanning
  information, and that is the generic push (dead).
- **Mod-2^k marks of E-sets (Burnside ring):** FPK for every subgroup; the Smith/mod-p kill applies.

## 5. Sources
- `../math/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex` 107–460, 6991–7070;
  `../math/preprints/The-extended-Riemann-hypothesis-…-December-11-2026/build/main.tex` 143–330,
  560–620; `../math/lean/OAI/Combinatorics/ParityLifts/{LiftCounts.lean 14–175, Model.lean 88–115}`.
  All unrefereed; the RH/abc claims are UNVERIFIED and play no role here. Repo: r27d1 handoff and
  source, `ideas/triage.md`, `fields_menu.md` §§0, 1.2, 7.1, 8–10, `rounds/16.md`, `rounds/27.md`.
