# Notebook: marking_survives — colour-definable lifts preserved by card maps (N2 generalised)

Paper only. **Nothing here is checked; no claim is a result.** Step
`conj_kelly_ulam__…__phantom_and_mate__walk_degenerate` (frozen). No graph was enumerated, sampled
or counted by machine. One explicit hand-built graph (C1.4) is used as a counterexample to a lemma.

## Goal

Lemma ML, the signed-cover problem (`notes/rounds/16.md`; `t4.md` §9; `t5.md` §6).
- Setting H1: τ is an involutive automorphism of G, and 𝒰(G) = Fix(τ), where 𝒰 is the span of the
  walk vectors and the degree-class indicators. M = M_τ is the matching graph on the τ-pairs and σ
  its signature. K = G^Q is an aligned hypomorph (K − v ≅ G − v for every v), obtained by flipping
  the matchings on Q ⊆ E(M).
- To do: argue that Q is a cut of M (equivalently G^Q ≅ G), or give an explicit, hand-verified
  counterexample (n ≥ 14).

Seed of the line (thread 12 of `notes/literature/undeepened_lines.md` §2.12; t5 §5.3 Prop N2;
i3 #9 `lift_pi0_canonical_subbases`; Fact EQ, t4 §3.1):
- This is the only positive mechanism on record that uses the card maps themselves. The round-20
  `f2_chain_gluing` notebook §5 names a "card-certified constraint" as the missing ingredient.
- First lemma (i3 #9 form): at x ∈ F the stable colouring is the same function on G − x and K − x,
  a card map preserves colour classes, so it maps every colour-definable subgraph Y(K − x) onto
  Y(G − x); both lift the same base Ȳ with σ and σ^Q. Conclude what this forces on Q, including
  what "pinned" must mean.
- Main step: under H1, some x ∈ F has a colour-definable Ȳ containing a Q-odd cycle; or, if
  F = ∅, the same within the Q-blind radius (t4 §7, Theorem QB).
- Warning cases: i3 §A (the card at f merges R with R′); spanning_counts C2.4 (normalised Hadamard
  core plus markers).
- Dead ends respected: coset freedom, Prop AV, walk-blindness, round-20 F2 gluing limits.

## Verified lemmas

(Owned by the referee.) Paper only, for all n; nothing here is checked.

- **C1.1** (refereed, sitting 1). Let x ∈ F, C := G − x, C′ := K − x, N := N_G(x). (a) c_r^{C′} =
  c_r^{C} on V ∖ x for every r, constant on τ-orbits. (b) Every card map g at x maps each stable
  colour class of C onto itself. (c) Under H1 the stable partition of C is coarser than or equal
  to ν|_{V∖x}, and the coarsest equitable partition of C refining {N, V ∖ x ∖ N} is exactly
  ν|_{V∖x}. (d) Under H1, if Q is not a cut then some stable class α of C is mixed
  (∅ ≠ N ∩ α ≠ α), and for every card map g, δ_x = 1_{g(N)} − 1_N is non-zero, supported in the
  mixed classes, and sums to zero on every class.
- **C1.2** (refereed, sitting 1). Setting of C1.1; Y^G, Y^K the colour-definable spanning
  subgraphs of C, C′ for a set 𝔅 of class pairs; Ȳ* the orbit graph; pure components and
  pair-profiles as in the sitting. (a) g(Y^K) = Y^G, and Y^K = (Y^G)^{Q ∩ E(M_Y)}. (b) Y^G[W̃] is
  connected unless W̄ is pure and σ|_{M_Y[W̄]} is balanced, in which case it has exactly two
  components, exchanged by τ, each meeting every pair of W̄ once. (c) For every π: #(pure
  σ-balanced components of pair-profile π) = #(pure σ^Q-balanced components of pair-profile π).
  (d) For a profile-pinned pure W̄, σ|_{W̄} is balanced iff σ^Q|_{W̄} is; so if σ|_{W̄} is balanced,
  every cycle of M_Y[W̄] is Q-even, and if M_Y[W̄] is unicyclic its cycle is Q-even. (e) If every
  orbit of S ⊆ Ω ∖ x is a stable class of C by itself, Q ∩ E(M[S]) is a cut of M[S].
- **C1.3** (refereed, sitting 1). x ∈ F, c the stable colouring of G − x. For every k and every
  class sequence (α_1, …, α_k): Σ_{w ∈ CW_k, Q(w) odd, c(w_m) = α_m} σ°(w) = 0. In particular every
  Q-odd shortest cycle has a Q-odd cycle of the same length, opposite sign and the same cyclic
  class sequence in the card at x (a c_x-twin). (The remark extending this to holes x = u_i whose
  M-component carries a cut of Q was also checked on paper: the stated partition is equitable for
  both cards with the same quotient, and lift counts factor over segments.)
- **C1.4** (refereed, sitting 1). Lemma refuted: "under H1, if Q is not a cut, some x ∈ F has a
  card K − x ≇ G − x". Witness G₉ (n = 9): vertices f; a, a′; b, b′; r, r′; s, s′; edges ab, a′b′,
  ar, a′r′, rb, r′b′, sb, s′b′, as′, a′s, rs, rs′, r′s, r′s′, rr′, ss′, bb′, fr, fr′; τ =
  (a a′)(b b′)(r r′)(s s′); Q = {AB}. Referee re-check: 19 edges; orbit degrees 2, 3, 4, 5, 6 (H1);
  Q odd on triangle ARB; the map g (a, a′ fixed; b ↔ b′; r ↦ s′, r′ ↦ s, s ↦ r′, s′ ↦ r) sends all
  17 edges of K − f to the 17 edges of G₉ − f; K ≇ G₉ (triangle degree types at a); K − a ≇ G₉ − a
  (card degrees of the common neighbours of the two degree-3 vertices: {4, 5} versus {4, 6}). Not
  a counterexample to ML (n = 9 and a pair card differs).
- **C1.5** (refereed, sitting 1). For K = G^Q (τ a common automorphism), every vertex x, every
  card map g at x and every u ≠ x: the card orbits of u and g(u) lie in the same class of the
  hole-robust colouring 𝔗^x; so g maps ∪B onto itself for every class B of 𝔗^x. No radius
  condition.
- **C1.6** (refereed, sitting 1). x any vertex with a card map, B_x the class of the widow.
  (a) If every card orbit over a pair on a cycle of M is a class of 𝔗^x by itself, Q is a cut.
  (b) For every k and every sequence of classes of 𝔗^x, all ≠ B_x:
  Σ_{w ∈ CW_k, Q(w) odd, w_m ∈ α_m} σ°(w) = 0. (c) If O₁, O₂ are pairs, each a class of 𝔗^x by
  itself, then for every d the signs of the Q-odd ℓ-cycles through O₁, O₂ at cyclic distance d
  that avoid ∪B_x sum to zero.
- **C1.7** (refereed, sitting 1). x any vertex with a card map; Y the τ-invariant subgraph of G
  on the edges between ∪α and ∪β, {α, β} ∈ 𝔅 (classes of 𝔗^x, ∪B_x completed by x), assumed
  cyclic-pure. Its orbits of positive degree form disjoint cycles 𝒵 of M. (i) If the pair of x
  lies on such a cycle Z_x, then Z_x is Q-even. (ii) For every L, Σ_{Z ∈ 𝒵_L, Q-odd} σ(Z) = 0.
- **C1.8** (refereed, sitting 1). Calibration: (1) on the necklace N1^f of i3 §A, the card at f is
  blind to C1.2–C1.3, while at an A-vertex 𝔗^x separates R from R′ in round 2 and C1.7(i) shows
  the card differs; (2) on spanning_counts C2.4, at a vertex y of marker pair 7 the card degrees
  are all distinct (widow 2, core 7: 17, core i < 7: 4 + 2i, marker j ≤ 6: 17 − 2j), 𝔗^y is
  discrete and C1.6(a) gives K − y ≇ G − y; (3) on G₉ at a, the widow a′ and b have equal count
  vectors for every partition, so 𝔗^a never names B and C1.6–C1.7 are silent although the card
  differs: 𝔗^x is not everything a pair card knows.
- **C1.9** (refereed, sitting 1). K normalised at x, J the pairs incident with Q. Starting from
  {V ∖ x}, alternately refining by neighbour counts into the current classes and passing to the
  finest J-saturated coarsening gives a partition 𝔓^{x,Q} that every card map at x preserves,
  whose classes lie inside classes of 𝔗^x. Referee caveat on the first remark only (not on the
  claim): "for r < h the stages are the exact colours c_r" needs the t4 §1 normalisation
  (Q ∩ E(T_i) = ∅ on a BFS tree), not just "no Q-edge at i"; with the weaker normalisation J may
  contain pairs at distance 1 from i, which c_1 already splits.

- **C2.1** (refereed, sitting 2). H1, x = u_i, a = u′_i, C = G − x, N = N_G(x); 𝔖_i := the
  singletons of F, {u_j}, {u′_j} (j ∈ I_i ∖ i), {a}, and the pairs P_k, k ∉ I_i. (a) The coarsest
  equitable partition of C refining {N, V ∖ x ∖ N} is 𝔖_i. (b) The automorphisms of C mapping N
  onto N are exactly the restrictions of π_S, S a union of M-components other than I_i; they fix
  F ∪ ⋃_{j∈I_i} P_j ∖ x pointwise. (c) K aligned and normalised at x, Q not a cut: if every class
  of a partition 𝔓 of V ∖ x is mapped onto itself by every card map at x, N is not a union of
  classes; some class of 𝔗^x (and of 𝔓^{x,Q}) is mixed, and δ_x = 1_{g(N)} − 1_N is non-zero,
  supported in the mixed classes and sums to zero on each class. Referee note: (c) uses that a
  card map exists (alignment; π_S fixes x, so the normalised K is still aligned at x).
- **C2.2** (refereed, sitting 2). H1, deg_M(i) ≥ 1, x = u_i, g : K − x → G − x any card map (no
  normalisation, no pin). If g maps every pair P_j, j ≠ i, onto a pair, then g fixes every
  τ-orbit, g(a) = a and Q is a cut. Hence for a non-cut Q every card map at such a u_i tears a
  pair: g(τu_j) ≠ τg(u_j) for some j ≠ i. (Referee re-check of Step 4: Q = δ(S) on the edges
  away from i by the block flip, and on the edges ik through the unique neighbour of a in P_k.)
- **C2.3** (refereed, sitting 2). x = u_i, K normalised at x, 𝔅 a set of pairs of classes of 𝔗^x,
  Y_C, Y_{C′}, Y₀, W̄, 𝔸 (branches at the hole) and 𝔟_σ′ as in the sitting. (a) g(Y_{C′}) = Y_C,
  preserving vertex-profiles of components. (b) The components of Y_C (σ) and Y_{C′} (σ^Q) are:
  two of profile p(W̄) per pure balanced W̄ ∉ 𝔸; one of profile 2p(W̄) per pure unbalanced
  W̄ ∉ 𝔸; W̃ per non-pure W̄ ∉ 𝔸; one of profile p(W̄) per W̄ ∈ 𝔟_σ′; and the widow's component
  of profile e_{B_x} + Σ_{𝔸} vp(W̃) − Σ_{𝔟_σ′} p(W̄). (c) #{pure σ-balanced W̄ ∉ 𝔸} + |𝔟_σ| =
  #{pure σ^Q-balanced W̄ ∉ 𝔸} + |𝔟_{σ^Q}|. (d) For a pure branch W̄ ∈ 𝔸 with only matching
  Y-blocks to P_i and isolated pair-profile π₀ (no other pure component of pair-profile π₀, no pure
  W̄′ ∉ 𝔸 of pair-profile π₀/2, no non-pure W̄′ ∉ 𝔸 of vertex-profile π₀): σ is balanced on
  M_Y[W̄ ∪ i] iff σ^Q is; so if σ is balanced there Q ∩ E(M_Y[W̄ ∪ i]) is a cut of it, and if
  M_Y[W̄ ∪ i] is unicyclic its cycle is Q-even.
- **C2.4** (refereed, sitting 2). DD (τ-orbits have pairwise different degrees; implies H1), K
  aligned, x any vertex, g any card map at x, δ = 1_{N′} − 1_N, N′ = g(N_K(x)), S± and S = supp δ.
  (a) v is moved iff gv ∈ S; a moved v goes to the orbit of degree deg v − δ(gv). (b)
  (A_C^k δ)(w) = 0 for all k ≥ 0 and all w ∉ S ∪ {x}; so A_C^k δ = A_{C[S]}^k δ, every w ∉ S ∪ {x}
  has equally many neighbours in S⁺ and S⁻, and the cyclic subspace of δ is orthogonal to every
  1_{N(w)∩S}, w ∉ S ∪ {x}. (c) For orbits O, O⁺ of degrees d, d + 1: #{v ∈ O ∖ x : gv ∈ O⁺} =
  #{v ∈ O⁺ ∖ x : gv ∈ O}; if positive, O⁺ ∩ N ≠ ∅ and O ∖ x ⊄ N. (d) |S| = 2 ⇒ Q is a cut. (e) Q
  has no Q-odd triangle. (f) If Q is not a cut, then for every x and every Q-odd cycle Z,
  g(Z̃ ∖ x) meets S and some pair of Z lies in a couple open at x. Referee notes: Lemma N (t4 §4.1)
  re-derived by first passage, with W_K = W_G vertexwise because walk counts from a vertex depend
  only on the orbit quotient matrix; DS (t4 §7.2) re-derived (only Q-edges inside N_M(i) contribute
  after normalisation, and e_d ↦ e_{d−1} − e_d is injective on finitely supported vectors).
- **C2.5** (refereed, sitting 2). Lemma refuted: "under H1, a card map at a pair hole that maps
  pairs onto pairs forces Q to be a cut" (C2.2 without deg_M(i) ≥ 1). Witness G₁₁ (n = 11):
  vertices a, a′, b, b′, r, r′, s, s′, c, c′, e; edges ab, a′b′, ar, a′r′, rb, r′b′, sb, s′b′, as′,
  a′s, rs, rs′, r′s, r′s′, cr, cr′, c′r, c′r′, rr′, ss′, bb′, cc′, es, es′; τ = (a a′)(b b′)(r r′)
  (s s′)(c c′); Q = {AB}. Referee re-check: 24 edges; degrees a 3, b 4, r 7, s 6, c 3, e 2; walk
  numbers w_2 (17, 20, 32, 29, 17, 12), w_3 (81, 98, 161, 142, 81, 58), w_4(a) = 401 ≠ 403 = w_4(c),
  so all six orbit indicators lie in 𝒰 (H1); Q odd on triangle ARB; K ≇ G₁₁ (K has a triangle
  with degrees {3, 4, 6}, G₁₁ none); g (a, a′ fixed; b ↔ b′; r ↦ s′, r′ ↦ s, s ↦ r′, s′ ↦ r;
  c′ ↔ e) sends the 21 edges of K − c onto the 21 edges of G₁₁ − c and maps the pairs A, B, R, S
  onto pairs, with the widow c′ going to the fixed point e. The card at e differs (degree-3
  vertices whose neighbourhood is a path with centre of card degree 5 occur in K − e only), so
  this is no counterexample to ML.
- **C2.6** (refereed, sitting 2). x = u_i, a = u′_i, K = G^Q with τ a common automorphism. (a) If
  {a} is a class of 𝔗^x by itself, every card map at x fixes a; this holds when no v ∉ {x, a} has
  deg(v) − [v ~ x] = deg(a) − ι_i. (b) Under DD: if ι_i = 0 and no orbit of degree deg(u_i) + 1
  meets N(u_i), or ι_i = 1 and the orbit of degree deg(u_i) − 1 (if any) lies inside N(u_i),
  every card map at u_i fixes a. (c) Under H1, (a), deg_M(i) ≥ 1 and Q not a cut:
  τ′ := gτg⁻¹ ∈ Aut(G − P_i) differs from τ|_{G−P_i} and τ′ ∉ Λ_A τ Λ_A (t5 Prop DC).

## Open

See "Where Sitting 1 stops" (O1–O4) and "Where Sitting 2 stops" (O5–O7).

## Tried and failed

(Owned by the referee.)

- Sitting 1: no claim failed refereeing. Recorded dead branch (from C1.4, verified): the
  fixed-point form of the main step ("under H1, some x ∈ F has a card that sees a non-cut Q") is
  false; G₉ has all fixed-point cards blind. Any route to ML must use pair cards.
- Sitting 2: no claim failed refereeing. Recorded dead branch (from C2.5, verified): "an
  orbit-respecting card map at any pair hole forces a cut" is false; at a pair with no M-neighbour
  the widow can be mapped to a fixed point (G₁₁ at c). The lift mechanism of C1.4 is excluded
  only at pairs with an M-neighbour (C2.2), where every card map must tear a pair.

## Sittings

### Sitting 1

Thinker, 2026-12-08. Read first: rounds 16–17, t4, t5, i3, `undeepened_lines.md`, the
`spanning_counts` and `f2_chain_gluing` notebooks, the triage, `desk.py status` (dead ends 1–11
respected: no vertexwise tree tie beyond Fact EQ, no Δ = 0 conclusion, no averaging, no walk-only
argument, no unrestricted filling).

**Outcome in one paragraph.** The first lemma holds in a corrected form (C1.1–C1.3): at a
fixed point the card map preserves the stable colour classes, and this gives (i) equality of
balanced-component profiles of every colour-definable lift and (ii) a budget-free "coloured NK".
The conclusion "Q is even on every cycle of a pinned Ȳ" of i3 #9 is too strong as worded; it holds
for balanced or unicyclic pinned components. The main step **fails at fixed points**: C1.4 is a
9-vertex graph with H1, F = {f}, Q not a cut and K − f ≅ G − f, so no argument that looks only at
fixed-point cards can reach ML. What survives is a radius-free version for **every** hole
(C1.5–C1.7, C1.9): a τ-saturated colour refinement of the card (the *hole-robust colouring*) is
preserved by every card map at every vertex, pair holes included, with no Q-blind radius. It
contains N2 as an instance and gives a budget-free NK off the hole. It does not reach ML: C1.8
records exactly where it is blind. ML stays open.

#### Notation

As in t4 §1 and spanning_counts: V = F ⊔ ⋃_{i∈I} P_i, P_i = {u_i, u′_i}, Ω := F ⊔ I the set of
τ-orbits, ν(v) the orbit ("name") of v. Blocks between orbits are empty, complete or (pair–pair
only) one of two perfect matchings; M is the graph of matching blocks; ι_i = [u_i ~ u′_i]. For
B ⊆ Ω, ∪B ⊆ V is the union of its orbits. K = G^Q. A *card map at x* is an isomorphism
g : K − x → G − x. Inputs used as given: Theorem PM, Prop ISO, Lemma OP (t5 §1.2), Lemma T
(t4 §4.2), Fact EQ (t4 §3.1), Theorem QB (t4 §7.1), spanning_counts C1.2 (lift count; refereed
there).

**Twist invariance (TI).** For every vertex u and every B ⊆ Ω: |N_K(u) ∩ ∪B| = |N_G(u) ∩ ∪B|.
(The number of neighbours of u in one orbit is 0, 1 or 2 by block type; twisting keeps it.)

Colour refinement: c_0 constant, c_{r+1}(v) := (c_r(v), multiset of c_r(w), w ~ v). These colours
are isomorphism-invariant. The stable colouring is c := c_n.

#### C1.1 (fixed-point card: the colour classes are common and every card map preserves them)

**Claim.** Let x ∈ F, C := G − x, C′ := K − x, N := N_G(x).
(a) c_r^{C′} = c_r^{C} as functions on V ∖ x, for every r, and they are constant on τ-orbits.
(b) Every card map g at x satisfies c(gv) = c(v): it maps each stable colour class of C onto
itself (the classes are the same vertex sets for C′).
(c) (card versus G) Under H1 the stable partition of C is coarser than or equal to the orbit
partition ν|_{V∖x}, and the coarsest equitable partition of C refining {N, V ∖ x ∖ N} is exactly
ν|_{V∖x}.
(d) Under H1, if Q is not a cut then N is not a union of stable classes of C: some class α is
*mixed* (∅ ≠ N ∩ α ≠ α). For every card map g, δ_x = 1_{g(N)} − 1_N is non-zero, is supported in
the mixed classes and sums to zero on every class.

**Proof.** (a) x is fixed, so τ acts on C and on C′ = C^Q. The orbit partition of V ∖ x is
equitable for both with the same quotient (TI on single orbits). Fact EQ. (b) Colours are
isomorphism-invariant: c^{C}(gv) = c^{C′}(v) = c^{C}(v) by (a). (c) Under H1 the stable
partition of G is the orbit partition (t2 §5.1: 𝒰 ⊆ functions constant on stable classes
⊆ Fix(τ) = 𝒰). Its restriction to V ∖ x is equitable for C (x is a singleton cell), so the
coarsest equitable partition of C is coarser. Let ρ be the coarsest equitable partition of C
refining {N, N^c}. Then ρ ∪ {{x}} is equitable for G (the count into {x} is 1_N, constant on
ρ-cells), so it refines the orbit partition; conversely ν|_{V∖x} is equitable for C and refines
{N, N^c} (N is τ-invariant), so it refines ρ. (d) N_K(x) = N (PM.1). If N were a union of
classes, (b) gives g(N) = N, so g ∪ {x ↦ x} is an isomorphism K → G and Q is a cut (Prop ISO).
g(N ∩ α) ⊆ α and |g(N) ∩ α| = |N ∩ α| give the rest. ∎

Reading. The card at a fixed point has forgotten exactly one thing, the set N; individualising N
returns all names (c). A blind fixed-point card needs a class in which a neighbour orbit and a
non-neighbour orbit of x look alike. The colouring of the card is canonical, so the card map
does respect it; but it is the colouring **of the card**, which is coarser than the names.

#### C1.2 (colour-definable lifts: what is preserved, what "pinned" must mean)

Setting of C1.1. Let 𝒞 be the set of stable classes of C and 𝔅 a set of unordered pairs {α, β}
(α = β allowed). Y^G := the spanning subgraph of C with the edges vw, {c(v), c(w)} ∈ 𝔅; Y^K the
same in C′. Ȳ* := the simple graph on Ω ∖ x with O ~ O′ iff Y^G has an edge between them (the
same for Y^K). For a component W̄ of Ȳ*, W̃ := ∪W̄. Call W̄ *pure* if it contains no fixed point
and Y^G has no inner edge and no complete block inside W̃; then Y^G[W̃] = Cov(M_Y[W̄], σ), with
M_Y the matching blocks of Y. The *pair-profile* of W̄ is p(W̄) ∈ ℕ^𝒞, p(α) := the number of
orbits of W̄ in α.

**Claim.**
(a) g(Y^K) = Y^G for every card map g; g is a c-preserving isomorphism Y^K → Y^G, and
Y^K = (Y^G)^{Q ∩ E(M_Y)}.
(b) Y^G[W̃] is connected, unless W̄ is pure and σ|_{M_Y[W̄]} is balanced; then it has exactly two
components, exchanged by τ, each meeting every pair of W̄ once.
(c) For every π ∈ ℕ^𝒞: the number of pure σ-balanced components with pair-profile π equals the
number of pure σ^Q-balanced components with pair-profile π.
(d) Call a pure component *profile-pinned* if no other pure component has its pair-profile. For
a profile-pinned W̄: σ|_{W̄} is balanced iff σ^Q|_{W̄} is. Hence: if σ|_{W̄} is balanced, every
cycle of M_Y[W̄] is Q-even; if M_Y[W̄] is unicyclic, its cycle is Q-even.
(e) If every orbit of a set S ⊆ Ω ∖ x is a stable class of C by itself (*name-pinned*), then
Q ∩ E(M[S]) is a cut of M[S].

**Proof.** (a) g preserves edges and, by C1.1(b), classes; Y is τ-invariant and twisting only
exchanges the two matchings of the Q-blocks. (b) Fix v₀ ∈ W̃. A path of Ȳ* from ν(v₀) lifts
step by step, so the component of v₀ meets every orbit of W̄; there are at most two components.
If W̄ has a fixed point, an inner edge or a complete block of Y, some component contains both
vertices of a pair or a fixed point, is therefore τ-invariant, and is everything. If W̄ is pure
this is the cover of a connected signed graph: connected iff unbalanced. (c) By (a), for every
vector π′ the numbers of components with vertex-profile π′ (|U ∩ α|)_α agree for Y^K and Y^G. A
balanced pure W̄ gives two components of vertex-profile p, an unbalanced pure one gives one of
vertex-profile 2p, a non-pure one gives one component, the same for both signatures. With
β(π) := bal^σ(π) − bal^{σ^Q}(π) (so the unbalanced counts differ by −β(π)): 2β(π) − β(π/2) = 0
for all π, where β(π/2) := 0 if π/2 is not integral. Induction on the largest e with 2^e | π
gives β ≡ 0. (d) First sentence: (c) with π = p(W̄). If both are balanced on the connected graph
M_Y[W̄], the product (−1)^{1_Q} is a switching function there, so Q ∩ E(M_Y[W̄]) is a cut. A
unicyclic signed graph is balanced iff its cycle is positive, and σ^Q(Z) = (−1)^{|Z∩Q|}σ(Z).
(e) g maps each orbit of S onto itself, so g|_{∪S} : K[∪S] → G[∪S] is an orbit-preserving
isomorphism and K[∪S] = G[∪S]^{Q∩E(M[S])}; Lemma OP. ∎

**Correction to i3 #9.** "Q is even on every cycle of a colour-definable Ȳ whose components are
pinned" does not follow from component counts. If a pinned pure W̄ carries two independent
cycles Z₁, Z₂, both σ-negative, and Q is odd on Z₁ and even on Z₂, then σ and σ^Q are both
unbalanced on W̄, both lifts are connected and (c) is silent. Counting components detects only a
change of balance. The sound forms are (d) (balanced or unicyclic) and (e) (names).

#### C1.3 (coloured NK at a fixed point: no size budget)

M° is M with a loop at every i with ι_i = 1; CW_k the closed k-walks of M°; σ°(w) the product of
σ over the edge steps times −1 per loop step; Q(w) the number of steps in Q (spanning_counts,
Notation).

**Claim.** Let x ∈ F and c the stable colouring of G − x. For every k and every sequence
(α_1, …, α_k) of colour classes:

    Σ_{w ∈ CW_k, Q(w) odd, c(w_m) = α_m for all m} σ°(w) = 0.

In particular, with ℓ the Q-girth: Σ_Z σ(Z) · #{traversals of Z with class sequence α} = 0, the
sum over the Q-odd ℓ-cycles Z. So **every Q-odd shortest cycle has a Q-odd cycle of the same
length, opposite sign and the same cyclic class sequence in the card at x** (a *c_x-twin*).

**Proof.** By C1.1(b), g maps the closed k-walks (y_1, …, y_k) of K − x with c(y_m) = α_m
bijectively onto those of G − x. Group them by the projection ō = (ν y_m); the class condition
depends only on ō. As in spanning_counts C1.2(b): if some step of ō is unconstrained (touches F
or is a complete block) the number of walks over ō does not depend on the signature; if all
steps are constrained, ō ∈ CW_k and the number is 1 + σ′°(ō). Subtract the two counts and use
σ^Q°(w) = (−1)^{Q(w)}σ°(w). For k = ℓ, the Q-odd members of CW_ℓ are the traversals of the Q-odd
ℓ-cycles (spanning_counts C1.2(c)). ∎

Remarks.
- This is t4's Theorem K with class indicators as weights and **without** the bound n − 1: the
  weights are tree counts of the card, and the two cards are isomorphic graphs, so no Kelly
  budget is paid. It is NK (t4 §9) with the names coarsened to card colours. PM⁺ is the case of
  one pinned position.
- The same proof works at a hole x = u_i whose M-component M_i has Q ∩ E(M_i) a cut of M_i
  (for instance M_i a tree, t4 Theorem QB with h = ∞, or all Q-odd cycles in other components):
  after replacing K by π_S K with (Q △ δS) ∩ E(M_i) = ∅, the partition into {u_j}, {u′_j}
  (j ∈ M_i ∖ i), {u′_i}, the pairs outside M_i and the points of F is equitable for both cards
  with the same quotient, so the stable colouring is common, and closed walks with all steps
  constrained stay in one component of M. Such holes and the fixed points are the *Q-blind
  holes*.

#### C1.4 (the one explicit graph: under H1 every fixed-point card can be blind)

*Lemma refuted:* "under H1, if Q is not a cut, some x ∈ F has a card that sees the twist" (the
fixed-point form of the main step; with it, any statement "some x ∈ F has a colour-definable Ȳ
whose preservation contradicts [Q] ≠ 0").

**Construction G₉.** Vertices f; a, a′; b, b′; r, r′; s, s′. τ = (a a′)(b b′)(r r′)(s s′).
Pairs A, B, R, S; F = {f}. Edges (19):
- matching blocks: AB: ab, a′b′. AR: ar, a′r′. RB: rb, r′b′. SB: sb, s′b′. AS: as′, a′s.
- complete block RS: rs, rs′, r′s, r′s′.
- inner edges: rr′, ss′, bb′.
- f: fr, fr′.

So M is K₄ minus the edge RS on {A, B, R, S}, with σ = + on AB, AR, RB, SB and σ(AS) = −. The
triangle ARB is positive, ASB is negative. Q := {AB}; K := G₉^Q has ab′, a′b in place of ab, a′b′.

**Verification by hand.**
1. *τ ∈ Aut(G₉)*: every listed block is τ-invariant (ab ↦ a′b′, as′ ↦ a′s, and so on).
2. *Degrees.* a: b, r, s′ (3). b: a, r, s, b′ (4). s: a′, b, r, r′, s′ (5). r: a, b, s, s′, r′, f
   (6). f: r, r′ (2). The primed vertices have the same degrees by τ. Sum 2 + 2(3+4+5+6) = 38 =
   2·19.
3. *H1.* The five τ-orbits have the five degrees 2, 3, 4, 5, 6, so the degree-class indicators
   are the orbit indicators and span Fix(τ); 𝒰 ⊆ Fix(τ) always.
4. *Q is not a cut*: it meets the triangle ARB once.
5. *K − f ≅ G₉ − f.* Let g fix a, a′, and put g(b) = b′, g(b′) = b, g(r) = s′, g(r′) = s,
   g(s) = r′, g(s′) = r. Images of the 17 edges of K − f: ab′ ↦ ab; a′b ↦ a′b′; ar ↦ as′;
   a′r′ ↦ a′s; rb ↦ s′b′; r′b′ ↦ sb; as′ ↦ ar; a′s ↦ a′r′; sb ↦ r′b′; s′b′ ↦ rb; rs ↦ s′r′;
   rs′ ↦ s′r; r′s ↦ sr′; r′s′ ↦ sr; rr′ ↦ s′s; ss′ ↦ r′r; bb′ ↦ b′b. All 17 images are distinct
   edges of G₉ − f, which has 17 edges. So g is an isomorphism.
6. *K ≇ G₉* (also by Prop ISO): the triangles through the degree-3 vertex a are {a, b, r},
   {a, r, s′} in G₉ (degree multisets {3,4,6}, {3,5,6}) and {a, r, s′}, {a, b′, s′} in K
   ({3,5,6}, {3,4,5}); a′ gives the same by τ. G₉ has no triangle with degrees {3,4,5}.
7. *A pair card differs* (as it must, n = 9 ≤ 13): in G₉ − a the two vertices of degree 3 are
   a′, b, with common neighbours b′, s of card degrees 4, 5; in K − a they are a′, b′, with
   common neighbours b, r′ of card degrees 4, 6.

**What it shows.**
- G₉ satisfies H1, F ≠ ∅, Q is not a cut, and the card at every fixed point is blind. So the
  fixed-point branch of the main step is false, and no lemma that inspects only the cards at F
  (FP, QD(a), C1.2, C1.3) can prove ML. This is not a counterexample to ML (item 7).
- Mechanism: the base transposition ρ = (R S) is an automorphism of the unsigned decorated
  quotient D̄ − f (R and S differ in D̄ only by f), and ρ*σ has the same cycle signs as σ^Q
  (ρ exchanges the two triangles, which have opposite signs). In the terms of C1.1: the stable
  classes of G₉ − f are A, B and R ∪ S; N(f) = R is half of the mixed class R ∪ S. In the terms
  of C1.3: the triangles ARB, ASB are c_f-twins. The marking of the two routes is f itself.
- Recipe (not verified beyond G₉): any fixed point whose only role in D̄ is to mark one side of a
  twist-carrying transposition of D̄ − x has a blind card. H1 does not forbid this, because H1
  is a property of the unsigned quotient and the marker is what makes the quotient rigid.

#### C1.5 (the hole-robust colouring: a marking that survives every deletion)

This replaces "x ∈ F" and "within the Q-blind radius" by one statement valid at every vertex.

**Definition.** Fix a vertex x. The *card orbits* Ω_x are the τ-orbits other than ν(x), and,
if x ∉ F, the *widow* {τx}. For a partition 𝔗 of Ω_x and u ∈ V ∖ x put
m_𝔗(u) := (|N_G(u) ∩ ∪B|)_{B∈𝔗} (counts in the card G − x). Two card orbits in the same class
of 𝔗 are *linked* if m_𝔗(u) = m_𝔗(u′) for some u in the first and u′ in the second. R_x(𝔗) is the
partition into the connected components of the link relation inside the classes of 𝔗.
𝔗^x_0 := {Ω_x}, 𝔗^x_{r+1} := R_x(𝔗^x_r); the sequence refines and stabilises at 𝔗^x, the
*hole-robust colouring at x*. It is computed from G and x alone.

**Claim.** Assume only K = G^Q (τ a common automorphism). For every vertex x, every card map g
at x and every u ≠ x: the card orbits of u and of g(u) lie in the same class of 𝔗^x. So g maps
∪B onto itself for every class B of 𝔗^x. There is no radius condition.

**Proof.** *Normalisation.* If x ∈ F then N_K(x) = N_G(x) (PM.1). If x = u_i let
S := {j : ij ∈ Q}, K₁ := π_S K = G^{Q△δ(S)}; then Q △ δ(S) has no edge at i, N_{K₁}(x) = N_G(x),
π_S fixes x and preserves card orbits, and g∘π_S is a card map K₁ − x → G − x. So we may assume
N_K(x) = N_G(x). Then for every u ≠ x and every B ⊆ Ω_x: |N_K(u) ∩ ∪B| = |N_G(u) ∩ ∪B|. (If B
does not contain the widow this is TI. If it does, ∪B ∪ {x} is a union of τ-orbits, and both
sides equal the TI count minus [u ~ x], the same in K and G.) *Induction on r.* Suppose g maps
∪B onto itself for every B ∈ 𝔗^x_r. As g is an isomorphism of the cards,
|N_G(gu) ∩ ∪B| = |N_K(u) ∩ ∪B| = |N_G(u) ∩ ∪B|, that is m(gu) = m(u). So the card orbits of u
and gu are in one class of 𝔗^x_r and linked, hence in one class of 𝔗^x_{r+1}. ∎

Remarks.
- At x ∈ F, m is constant on orbits and 𝔗^x is the stable partition of G − x (C1.1).
- At x = u_i the exact colour refinement of the card splits pairs and then reads Q-blocks
  between split pairs differently in the two cards; that is why Theorem QB stops at radius h.
  𝔗^x never counts into a split class, so it stays common to both cards at every depth. The
  price: orbits whose count vectors can coincide through the hole (one has a neighbour of x, the
  other a non-neighbour, and they differ only in the class of the widow) are merged.
- The two are complementary: the τ-hull of the c_h-classes (h the Q-blind radius, K normalised
  at i) is also preserved by card maps, and R_x may be iterated from the common refinement.
- This is the precise form of t5 §5.3's "a marking by local structure survives one deletion".

#### C1.6 (consequences: robust FP, budget-free NK off the hole, two-point form)

**Claim.** Let x be any vertex, 𝔗^x as in C1.5, B_x the class of the widow (B_x := ∅ if x ∈ F).
(a) If every card orbit lying over a pair on a cycle of M is a class of 𝔗^x by itself, then Q
is a cut.
(b) For every k and every sequence (α_1, …, α_k) of classes of 𝔗^x, all different from B_x:

    Σ_{w ∈ CW_k, Q(w) odd, w_m ∈ α_m for all m} σ°(w) = 0.

(c) Let ℓ be the Q-girth and O₁, O₂ two pairs, each a class of 𝔗^x by itself. Then for every d
the Q-odd ℓ-cycles through O₁ and O₂ at cyclic distance d that avoid ∪B_x have signs summing to
zero.

**Proof.** (a) By C1.5 every card map at x preserves names on Z̃ ∖ x for every cycle Z of M
(including u′_i ↦ u′_i if ν(x) ∈ Z); Lemma T. (b) g maps the closed k-walks of K − x with class
sequence α bijectively onto those of G − x (C1.5 for K; the walks avoid ∪B_x, hence the pair of
x, so their lifts in K − x are their lifts in K). Now argue as in C1.3. (c) Sum (b) for k = ℓ
over all class sequences with α_1 = {O₁}, α_{1+d} = {O₂} and the other α_m ≠ B_x. ∎

Use of (c). t4 §8, Prop FO, item 3 ("two orbit indicators within budget") needed ℓ + 2κ ≤ n − 1.
By (c) it holds with **no budget** whenever the two orbits are robustly named at a common hole:
in the minimal twin configuration (exactly two Q-odd ℓ-cycles Z, Z′ through i, of opposite sign,
j on Z and not on Z′), there is no vertex x such that P_i and P_j are both classes of 𝔗^x and Z
avoids ∪B_x. (Otherwise (c) reads σ(Z) · (number of traversals) = 0.)

#### C1.7 (holonomy through the hole: Prop N2 in general)

**Claim.** Let x be any vertex and 𝔅 a set of unordered pairs of classes of 𝔗^x. Let Y be the
τ-invariant spanning subgraph of G whose edges are the edges of G between ∪α and ∪β,
{α, β} ∈ 𝔅, where ∪B_x is completed by x. Assume Y is *cyclic-pure*: every vertex of positive
Y-degree lies in a pair and has Y-degree 2, and Y contains no inner edge and no complete block.
Then the orbits of positive Y-degree form disjoint cycles of M; let 𝒵_L be those of length L.
(i) If the pair of x lies on such a cycle Z_x, then Z_x is Q-even.
(ii) For every L: Σ_{Z ∈ 𝒵_L, Q-odd} σ(Z) = 0.

**Proof.** A vertex u_j of Y has two Y-neighbours, in two different pairs other than P_j (no
inner edge, no complete block), through matching blocks; so the orbit graph is 2-regular. Over
Z ∈ 𝒵_L the graph Y^{σ′} (σ′ ∈ {σ, σ^Q}) is two L-cycles if σ′(Z) = + and one 2L-cycle if
σ′(Z) = −. With p^{σ′}_L, q^{σ′}_L the numbers of positive and negative members of 𝒵_L, Y^{σ′}
has 2p^{σ′}_L + q^{σ′}_{L/2} cycles of length L. By C1.5 a card map carries Y^{σ^Q} − x onto
Y^σ − x (normalising K by π_S replaces Y^{σ^Q} by an isomorphic copy), so for every L the two
have equally many components that are L-cycles. Deleting x destroys the cycle through x and no
other. Put β_L := p^σ_L − p^{σ^Q}_L; then q^σ_L − q^{σ^Q}_L = −β_L. If x is on no cycle, or Z_x is
Q-even (the destroyed cycles have equal length), we get 2β_L − β_{L/2} = 0 for all L (β_{L/2} := 0
for odd L), hence β ≡ 0 by induction on the 2-adic valuation of L; β_L = 0 is (ii). If Z_x is
Q-odd of length L_x = 2^e L₀ (L₀ odd), one side loses an L_x-cycle and the other a 2L_x-cycle:
2β_L − β_{L/2} = ±([L = L_x] − [L = 2L_x]). Then β_{L₀} = … = β_{L_x/2} = 0 and 2β_{L_x} = ±1,
which is impossible. ∎

Instance. For t5's necklace, Y = Red (fibre class – R class) is cyclic-pure with one cycle, the
winding cycle W_R, and Q is the winding twist: (i) at a fibre or R-vertex and (ii) elsewhere
give Prop N2, for every card map that preserves the two types; C1.5 says that every card map
does once the types are classes of 𝔗^x.

#### C1.8 (calibration on the warning cases: where the mechanism sees, where it is blind)

1. *i3 §A at f.* D̄ − f has the rotation and the transpositions R_v ↔ R′_v, so the stable classes
   of G − f are {all A-vertices} and {all R- and R′-vertices}; N(f) is half of a mixed class
   (C1.1(d)), every colour-definable lift is connected under σ and σ^Q, and C1.2–C1.3 are
   silent. Correctly so: K − f ≅ G − f by the lift of one transposition R₀ ↔ R′₀, which carries
   [σ] to [σ^Q] because the gadget 4-cycle is negative. At a fibre vertex x: round 1 of 𝔗^x
   merges all middle orbits (card degrees 2 and 3 overlap), round 2 separates R from R′ by the
   count into {f}; Red is definable and C1.7(i) refutes the card. H1 plays no role here.
2. *spanning_counts C2.4* (Hadamard core, markers; H1 by distinct degrees). Take the hole
   y = one vertex of marker pair 7 (inner edge; complete block to core pair 7 only). Markers
   have no matching blocks, so y is a Q-blind hole. Card degrees: the widow 2; core 7: 17; core
   i < 7: 4 + 2i ∈ {4, …, 16}; marker j ≤ 6: 17 − 2j ∈ {5, …, 15}. All card orbits are separated
   in round 1, so 𝔗^y is discrete and C1.6(a) gives: K − y ≇ G − y. The mechanism kills C2.4
   with one card and one round; no multi-site count is needed.
3. *G₉ at f*: blind (C1.4). *G₉ at a*: in G₉ − a the widow a′ and b have the neighbour sets
   {b′, r′, s} and {r, s, b′}, one vertex in each of B, R, S. So m_𝔗(a′) = m_𝔗(b) for every 𝔗,
   the widow and B are linked in every round, and 𝔗^a does not name B: C1.6 and C1.7 are
   silent on both triangles. The card is nevertheless different (C1.4, item 7), and what sees
   it is an exact count into a split class (r versus r′) at depth 2, beyond the Q-blind radius
   h = 1. So **the hole-robust colouring is not everything a pair card knows.**

#### C1.9 (Q-aware refinement: C1.5 continued past the radius with the pairs of Q kept whole)

**Claim.** Let x be a vertex and K normalised at x (N_K(x) = N_G(x); C1.5, proof). Let J be the
set of pairs incident with an edge of Q. Call P ⊆ V ∖ x *J-saturated* if P ∩ P_j ∈ {∅, P_j} for
every j ∈ J. Let 𝔓 be a partition of V ∖ x into J-saturated classes, each mapped onto itself by
every card map at x. Refine 𝔓 by the vectors (|N_G(u) ∩ P|)_{P∈𝔓}, then pass to the finest
coarsening with J-saturated classes. The result R^J(𝔓) is again preserved by every card map at
x. Iterating from {V ∖ x} gives a partition 𝔓^{x,Q} whose classes lie inside the classes of 𝔗^x
and which, unlike 𝔗^x, may split the pairs outside J, at every depth.

**Proof.** K and G differ only inside the blocks P_j × P_k, jk ∈ Q, where the neighbour of
u ∈ P_j in P_k is replaced by its τ-partner. A J-saturated P contains both or neither, so
|N_K(u) ∩ P| = |N_G(u) ∩ P| for all u. For a card map g this gives
|N_G(gu) ∩ P| = |N_K(u) ∩ P| = |N_G(u) ∩ P|, so u and gu lie in one refined class; unions of
preserved classes are preserved. Comparison with 𝔗^x, by induction on the stage r: if every
stage-r class lies in ∪B for some B ∈ 𝔗^x_r, then two vertices in one refined class have equal
counts into every ∪B′, B′ ∈ 𝔗^x_r, so their card orbits are linked; and the merging step only
joins classes that meet a common pair. ∎

Remarks.
- For r < h (the Q-blind radius) no pair of J is split by c_r (t4, proof of QB), so the stages
  are the exact colours c_r: C1.9 continues Theorem QB past the radius, keeping the pairs of J
  whole.
- J depends on the representative of [Q]. One may replace Q by Q △ δ(S) and K by π_S K for any S
  avoiding ν(x) and its M-neighbours, for instance to the Q-odd non-tree edges of a spanning
  forest of M that contains the star of ν(x). Fewer Q-edges give a finer 𝔓^{x,Q}.
- It is still a *preservation* statement. In G₉ − a (C1.8, item 3) J = {B, R, S}, the widow stays
  merged with B, and the card is decided by the absence of a colour matching, not by what a
  matching would have to preserve.

#### Where Sitting 1 stops

- **O1 (main step, corrected).** "For H1 and an aligned non-cut Q there are a vertex x and a
  Q-odd cycle Z whose card orbits are all named by a partition that every card map at x
  preserves." False if x is restricted to F (C1.4). Open for pair holes. Partitions known to be
  preserved: stable classes at Q-blind holes (C1.1, C1.3 remark), c_h at pair holes (QB), 𝔗^x at
  every hole (C1.5), and hulls of common refinements.
- **O2 (the profile, now explicit).** If Q is not a cut then at every vertex x: N(x) is not
  definable (C1.1(d) at F); every class sequence off B_x has zero signed Q-odd count (C1.6(b));
  every cyclic-pure definable Ȳ has Q-even cycle through the hole and twin-cancelling cycles
  elsewhere (C1.7); no two pairs separated by a single Q-odd shortest cycle are named at a
  common hole off it (C1.6(c)). Does H1 allow all of this at once? Not answered.
- **O3 (past the mechanism).** At a pair hole the exact stable colourings c^G, c^K of the two
  cards are different functions beyond radius h, and a card map satisfies c^G(gv) = c^K(v). The
  partition generated by v ~ w ⟺ c^K(v) = c^G(w) is preserved by every card map. If G − u_i is
  discrete under colour refinement, then K − u_i ≅ G − u_i iff the two cards are equivalent
  under colour refinement, and g is forced. G₉ − a is decided this way. In that regime ML reads:
  H1 and colour-refinement-equivalent pair cards force a cut. Not attacked here.
- **O4.** The C1.4 recipe with |F| ≥ 2. If x, y ∈ F both have blind cards through
  twist-carrying automorphisms ρ_x ∈ Aut(D̄ − x), ρ_y ∈ Aut(D̄ − y) for the same Q, then
  ρ_xρ_y⁻¹ restricted to the pairs preserves [σ] (ρ_y⁻¹ carries [σ] to [σ^Q], ρ_x carries it
  back); so either ρ_x and ρ_y agree on I or the signed pair-quotient has a non-trivial
  automorphism (compare quotient_descent C1.8(d) and C1.15). G₉ has |F| = 1 and a signed
  pair-quotient without non-trivial automorphism (ρ = (R S) changes [σ]; ι_A ≠ ι_B). An H1 graph with
  |F| ≥ 2, all fixed-point cards blind and M connected was not built here.

Three sub-routes from here, most promising first.
1. *O3 by signed unfolding trees.* The colour of v ∈ P_j in G − u_i is the orbit-labelled
   unfolding tree of D̄ at j, pruned at the i-nodes on the sheet of u_i; the sheet of an i-node
   reached through matching steps is the σ-sign of its walk. Compute the first round at which
   c^K ≠ c^G in the minimal twin configuration and what the link relation then forces.
2. *Simultaneous twins.* Run C1.6(b),(c) at all holes off a shortest Q-odd cycle Z together with
   PM⁺; C1.6(c) is the first step (done above for Prop FO, item 3).
3. *Counterexample side.* A design in which 𝔗^x fails to name any Q-odd cycle at every x and
   the exact colours of O3 still match. C1.4 shows the fixed-point half is cheap.

**Tournaments, hypergraphs, infinite trees.** C1.5 uses TI, which rests on the block trichotomy
(t4 §10): for arcs a τ-invariant block has four states and the count of out-neighbours in an
orbit is not twist-invariant in the needed sense; besides, a tournament has no involutive
automorphism. 3-uniform hypergraphs have no pairwise blocks. Infinite graphs: colour refinement
need not stabilise and cycle counts are infinite. Nothing here is used where reconstruction
fails.

**Lean.** Colour refinement is absent from Mathlib (t4 §11), but C1.5 needs none of it: 𝔗^x can
be a hypothesis ("a partition of the orbits closed under the link relation"), and the proof is
an induction with `SimpleGraph.Iso.map_adj_iff` (Combinatorics/SimpleGraph/Maps.lean),
`SimpleGraph.neighborFinset` (Finite.lean) and `Finset.card_bij`. C1.2 and C1.7 would use
`SimpleGraph.Iso.connectedComponentEquiv` (Connectivity/Connected.lean). C1.4 is a decidable
statement on `Fin 9`. Class bodies built on C1.6(a) are G-only but long; none is known to be
non-empty inside the step, and I do not recommend a build.

**Sources.** In this repo: t2 §5 (PM, PM⁺), t4 (Fact EQ, Prop ISO, Lemma T, Theorem QB, Theorem
K, §8), t5 (Lemma OP, Prop N2), i3 #9 and §A, i4 #13, spanning_counts C1.2 and C2.4,
quotient_descent (C1.2, C1.15), `undeepened_lines.md` §2.12. No paper was opened in this
sitting; "colour refinement equivalence = equal tree homomorphism counts" (Dvořák 2010;
Dell–Grohe–Rattan 2018) is recalled from memory, **UNVERIFIED**, and used only in the wording of
O3. Everything else is my own paper argument, not refereed.

### Sitting 2

Thinker, 2026-12-08. Read first: the whole notebook (Sitting 1 and the referee's sections),
rounds 16, t4, t5, i3, i4 #13–#14, `undeepened_lines.md`, the `spanning_counts` and
`f2_chain_gluing` notebooks, the Verified section of `quotient_descent`, `desk.py status` (dead
ends 1–11 respected: no vertexwise tree tie beyond Fact EQ, no Δ = 0 conclusion, no averaging, no
walk-only argument, no unrestricted filling). No graph was enumerated, sampled or counted by
machine. One explicit hand-built graph (C2.5, eleven vertices) is used as a sharpness witness for
a lemma of this sitting. **Nothing here is checked; no claim is a result. ML stays open.**

**Outcome in one paragraph.** After C1.4 the question is what a card at a *pair* hole can do.
Three things are settled on paper. (1) The pair-hole analogue of C1.1(c): the card G − u_i has
forgotten exactly the set N = N(u_i); individualising N names every vertex of the M-component of
i *with its sheet* (C2.1). (2) The mechanism of C1.4 (a card map that is the lift of an
automorphism of the deleted quotient) does not exist at a pair with an M-neighbour: there, under
H1 and for a non-cut Q, **every card map tears a pair**, that is, fails to commute with τ
somewhere, with or without a pinned widow (C2.2). C2.5 shows that the hypothesis "has an
M-neighbour" cannot be dropped. (3) The component-profile lemma C1.2 and the holonomy lemma C1.7
extend to every pair hole and every 𝔗^x-definable subgraph, with an explicit term for the
branches at the hole (C2.3). None of this reaches ML: the twin obstruction survives (C2.3,
remark), and tearing is exactly the regime of the pinned lines. A new, small sub-case is isolated
where names are degrees (C2.4): there the walk hull of the swap equals its support, card maps are
unit exchanges between orbits of consecutive degrees, and a swap of support 2 forces a cut. The
sub-case is not closed. C2.6 records a G-only condition under which every card map at a pair
hole fixes the widow, which is the standing assumption of the pinned notebooks.

Notation as in Sitting 1. In addition: for i ∈ I, I_i is the vertex set of the component of i in
M; x = u_i is the hole, a = u′_i the widow, C = G − x, C′ = K − x, N = N_G(x) ⊆ V ∖ x. "K
normalised at x" means Q has no edge at i (replace K by π_S K, S = {j : ij ∈ Q}; C1.5, proof);
then N_K(x) = N. A card map *respects orbits* if it maps every pair P_j, j ≠ i, onto a pair.

#### C2.1 (pair hole: the card has forgotten exactly N)

**Claim.** Assume H1, x = u_i. Let 𝔖_i be the partition of V ∖ x into the singletons of F, the
singletons {u_j}, {u′_j} for j ∈ I_i ∖ i, the singleton {a}, and the pairs P_k, k ∉ I_i.
(a) The coarsest equitable partition of C refining {N, V ∖ x ∖ N} is 𝔖_i.
(b) The automorphisms of C that map N onto N are exactly the restrictions of the π_S, S a union
of components of M other than I_i. They fix F ∪ ⋃_{j∈I_i} P_j ∖ x pointwise.
(c) Let K be normalised at x and Q not a cut. If 𝔓 is a partition of V ∖ x each of whose classes
is mapped onto itself by every card map at x, then N is not a union of classes of 𝔓. In
particular some class B of 𝔗^x is mixed (∅ ≠ N ∩ ∪B ≠ ∪B), and for every card map g the vector
δ_x = 1_{g(N)} − 1_N is non-zero, supported in the mixed classes, and sums to zero on every
class. The same holds for 𝔓^{x,Q} (C1.9).

**Proof.** (a) Let ρ* be the coarsest equitable partition of G refining {{x}, V ∖ x}. It is
equitable, so it refines the stable partition of G, which under H1 is the orbit partition
(C1.1(c), proof). {x} is a cell, hence so is {a}. If P_j is split into singletons and
jk ∈ E(M), then u_k and u′_k have different numbers of neighbours in the cell {u_j}, so P_k is
split. Starting from j = i this splits every pair of I_i. So ρ* refines 𝔖_i ∪ {{x}}. Conversely
𝔖_i ∪ {{x}} is equitable for G: the only non-singleton cells are the P_k, k ∉ I_i; the two
vertices of such a pair have the same number of neighbours in every singleton of F, in every
singleton {u_j^±}, j ∈ I_i (the block jk is empty or complete, because k ∉ I_i), and in every
P_m, m ∉ I_i (0, 1 or 2 by block type; ι_k for m = k). It refines {{x}, V ∖ x}, so it refines
ρ*. Hence ρ* = 𝔖_i ∪ {{x}}.
Now let ρ be the coarsest equitable partition of C refining {N, N^c}. Then ρ ∪ {{x}} is
equitable for G (the number of neighbours in {x} is 1_N, constant on the cells of ρ), so it
refines ρ*, and ρ refines 𝔖_i. Conversely 𝔖_i is equitable for C (deleting the singleton cell
{x} changes no count into the other cells) and N is a union of its cells (for k ∉ I_i the block
ik is empty or complete), so 𝔖_i refines ρ.
(b) If θ ∈ Aut(C) and θ(N) = N, then θ ∪ {x ↦ x} ∈ Aut(G) = {π_S : S a union of components of
M} (Prop ISO), and π_S fixes x iff i ∉ S. The converse is clear.
(c) If N is a union of classes, a card map g has g(N) = N = g(N_K(x)), so g ∪ {x ↦ x} is an
isomorphism K → G and Q is a cut (Prop ISO). The classes ∪B, B ∈ 𝔗^x, are preserved by C1.5, the
classes of 𝔓^{x,Q} by C1.9; g(N ∩ ∪B) ⊆ ∪B and |g(N) ∩ ∪B| = |N ∩ ∪B| give the rest. ∎

Reading. (C, N) is G with u_i individualised, and it is discrete on the component of i. A card
map carries (C′, N) to (C, N′), N′ = g(N): the card carries two individualising sets N ≠ N′, each
of which resolves it into the same decorated quotient, once with σ and once with σ^Q. By (b) the
card maps at x with a given N′ form a coset of the elementary group of (b); so the sets N′ that
occur are one orbit of Aut(C) on subsets, different from the orbit of N.

#### C2.2 (at a pair with an M-neighbour every card map tears a pair)

**Claim.** Assume H1, i ∈ I with deg_M(i) ≥ 1, x = u_i, and let g : K − x → G − x be a card map
(K = G^Q, no normalisation needed). If g respects orbits, then g maps every τ-orbit onto itself,
g(a) = a, and Q is a cut.
Hence, if Q is not a cut: for every pair i with an M-neighbour (in particular for every pair on
a cycle of M) and every card map g at u_i there is j ≠ i with g(τu_j) ≠ τg(u_j). No pin on the
widow is assumed.

**Proof.** Suppose g maps pairs onto pairs. The pairs P_j, j ≠ i, are mapped injectively to
pairs, so their union is mapped onto itself, and g permutes the singletons F ∪ {a}.
*Step 1: g(a) = a.* Otherwise g(a) = f ∈ F. Take j with ij ∈ E(M). In K the block P_i × P_j is a
matching (twisting keeps block types), so a has exactly one K-neighbour in P_j, and f = g(a) has
exactly one G-neighbour in the pair g(P_j). But τ fixes f and exchanges the two vertices of that
pair, so f is adjacent to both or to neither.
*Step 2: the induced map of orbits is an automorphism of the decorated quotient.* Let ᾱ be the
permutation of Ω ∖ i induced by g; it preserves orbit sizes. For orbits O, O′ ≠ i the number of
edges between them (inside, if O = O′) is the same in K and in G (block types are
twist-invariant), and g carries the K-edges between O, O′ onto the G-edges between ᾱO, ᾱO′.
The size of the orbits and that number determine the block type (0/1 for F–F; 0/2 for F–pair;
0/2/4 for pair–pair; ι inside a pair). So ᾱ preserves all block types off i. At i:
|N_G(a) ∩ ᾱO| = |N_K(a) ∩ O| = |N_G(a) ∩ O| by Step 1 and TI. So α := ᾱ ∪ {i ↦ i} preserves
the quotient matrix q(O, O′).
*Step 3: α = id.* The walk numbers satisfy w_{k+1}(O) = Σ_{O′} q(O, O′) w_k(O′), so
w_k(αO) = w_k(O) for all k by induction, and deg(αO) = deg(O). Under H1 every orbit indicator is
a combination of walk vectors and degree-class indicators, all of which are α-invariant. So α
fixes every orbit.
*Step 4.* g preserves names on V ∖ x; then g = π_S on V ∖ x and Q = δ(S) (t4 §3.2, last
consequence; equivalently Lemma T on every cycle). ∎

Remarks.
- This is t5's Lemma FB without the hypothesis f(a) = a: where i has an M-neighbour the pin is
  a consequence of orbit-respect. It is the exact reason why the fixed-point mechanism of C1.4
  (the lift of ρ ∈ Aut(D̄ − f), which respects orbits) has no analogue at the pairs that
  matter.
- With g(a) =: b the conjugate τ′ := gτg⁻¹ is an involutive automorphism of G − {x, b}
  (τ is an automorphism of K − P_i). C2.2 says: τ′ is not the restriction of τ. For b = a this
  is the starting point of the pinned lines (t5 Prop DC; quotient_descent C1.13, C1.18); C2.2
  adds that the unpinned case cannot be an orbit-respecting map either.
- By C1.5 a torn pair lies in a class of 𝔗^x with at least two card orbits: if g(τu_j) ≠ τg(u_j)
  then the card orbits of g(u_j) and g(u′_j) are two different members of the class of P_j (if
  they were one orbit, it would be the pair {g(u_j), g(u′_j)} and g would commute with τ at
  u_j). 𝔗^x depends on G and x only, so this is a G-only necessary condition for an aligned
  non-cut twist to exist: at every pair hole with an M-neighbour some class of 𝔗^x contains a
  pair and a second card orbit.

#### C2.3 (component profiles at a pair hole: C1.2 and C1.7(i) for every hole and every definable Y)

Setting. x = u_i, K normalised at x, 𝔗 := 𝔗^x, B_x the class of the widow, cl(v) the class of
the card orbit of v. Let 𝔅 be a set of unordered pairs of classes (α = β allowed) and
Y_C the spanning subgraph of C with the edges vw of C, {cl v, cl w} ∈ 𝔅; Y_{C′} the same in C′.
Off the widow Y_C is the τ-invariant graph Y₀ := Y_C − a on V ∖ P_i (a union of whole blocks and
inner edges). Let Ȳ₀ be its orbit graph on Ω ∖ i and W̄ run over the components of Ȳ₀, W̃ := ∪W̄.
*Pure*, M_Y, p(W̄) (pair-profile) as in C1.2; vp(U) := (|U ∩ ∪B|)_{B∈𝔗} is the vertex-profile of
U ⊆ V ∖ x. Let 𝔸 be the set of components W̄ in whose lift the widow has a Y_C-neighbour (the
*branches at the hole*). For a signature σ′ ∈ {σ, σ^Q} let

    𝔟_σ′ := { W̄ ∈ 𝔸 : W̄ pure, every Y-block between P_i and W̃ is a matching block,
              and σ′ is balanced on M_Y[W̄ ∪ i] }

(M_Y[W̄ ∪ i]: the matching blocks of Y inside W̄ together with those between i and W̄).

**Claim.**
(a) g(Y_{C′}) = Y_C for every card map g, and g preserves the vertex-profile of every component.
(b) For σ′ = σ the components of Y_C (for σ′ = σ^Q those of Y_{C′}) are exactly:
  1. for W̄ ∉ 𝔸 pure and σ′-balanced: two components, each of vertex-profile p(W̄);
  2. for W̄ ∉ 𝔸 pure and σ′-unbalanced: one component, of vertex-profile 2p(W̄);
  3. for W̄ ∉ 𝔸 not pure: one component, W̃ (the same for both signatures);
  4. for W̄ ∈ 𝔟_σ′: one component of vertex-profile p(W̄) (the sheet of W̃ not seen by a);
  5. the component of the widow, of vertex-profile
     e_{B_x} + Σ_{W̄∈𝔸} vp(W̃) − Σ_{W̄∈𝔟_σ′} p(W̄).
(c) (count) #{pure σ-balanced W̄ ∉ 𝔸} + |𝔟_σ| = #{pure σ^Q-balanced W̄ ∉ 𝔸} + |𝔟_{σ^Q}|.
(d) (isolated branch) Let W̄ ∈ 𝔸 be pure with only matching Y-blocks to P_i, and suppose
π₀ := p(W̄) is *isolated*: no other pure component has pair-profile π₀, no pure component
outside 𝔸 has pair-profile π₀/2, and no non-pure component outside 𝔸 has vertex-profile π₀.
Then σ is balanced on M_Y[W̄ ∪ i] iff σ^Q is. Hence: if σ is balanced there, Q ∩ E(M_Y[W̄ ∪ i])
is a cut of M_Y[W̄ ∪ i]; and if M_Y[W̄ ∪ i] is unicyclic, its cycle is Q-even (whether or not
it passes through i).

**Proof.** (a) C1.5: g maps ∪B onto ∪B for every class B, and it maps edges of C′ onto edges of
C. (b) Y₀ is τ-invariant, so C1.2(b) applies to each W̄ (its proof uses only that Y₀[W̃] is a
union of blocks with connected orbit graph): Y₀[W̃] is connected unless W̄ is pure and
σ′-balanced, and then it consists of two sheets L, τL, each meeting every pair of W̄ once. No
edge of Y₀ leaves W̃, and the only further edges of Y_C are those at a. This gives 1–3. Let
W̄ ∈ 𝔸. If Y₀[W̃] is connected it lies in the component of a. If it is two sheets, a is adjacent
to both of them unless all Y-neighbours of a in W̃ lie in one sheet. A complete block between
P_i and a pair O of W̄ puts both vertices of O, one in each sheet, into N(a); so all those blocks
must be matchings, and then the Y-neighbours of a, one in each attached pair, lie in one sheet
iff the switching function that makes σ′ positive on M_Y[W̄] can be extended to i, that is, iff
σ′ is balanced on M_Y[W̄ ∪ i]. In that case the other sheet has no Y_C-edge to a, none to x
(deleted) and none leaving W̃: it is a component, of vertex-profile p(W̄) (W̄ is pure: one vertex
from each of its pairs). Everything else in ⋃_{W̄∈𝔸} W̃ is joined to a. This gives 4 and 5.
(c) By (a) the two graphs have equally many components. By (b) that number is
2β + υ + ν + |𝔟| + 1, with β, υ, ν the numbers of items 1, 2, 3; β + υ and ν do not depend on
the signature.
(d) Let n_σ′(π₀) be the number of components of vertex-profile π₀. By isolation, items 1–3
contribute nothing and item 4 contributes [W̄ ∈ 𝔟_σ′]. The component of the widow has at least
1 + Σ_{W̄′∈𝔸} |W̄′| ≥ 1 + |W̄| vertices (from each branch it contains at least one vertex per
orbit), more than the total |W̄| of π₀. So n_σ′(π₀) = [W̄ ∈ 𝔟_σ′], and (a) gives
[W̄ ∈ 𝔟_σ] = [W̄ ∈ 𝔟_{σ^Q}]. Purity and the matching blocks do not depend on the signature, so
this is the equivalence of the two balance conditions. M_Y[W̄ ∪ i] is connected; if σ and σ^Q
are both balanced on it, their product (−1)^{1_Q} is a switching function there. A unicyclic
signed graph is balanced iff its cycle Z is positive, and σ^Q(Z) = (−1)^{|Z∩Q|}σ(Z); so equal
balance status means |Z ∩ Q| even. ∎

Remarks.
- *Normalisation.* Replacing K by π_S K changes σ^Q by the coboundary δ(S); balance on a
  subgraph of M is switching-invariant, so (c) and (d) hold for the original Q as well.
- *C1.7(i) is the case of a cyclic branch.* If the branch W̄ is a path whose two ends are
  matched to P_i, then M_Y[W̄ ∪ i] is the cycle Z_x through i, and (d) says Z_x is Q-even when
  the pair-profile of Z_x − i is isolated. C1.7 needs no isolation but needs Y cyclic-pure
  everywhere; (d) needs purity only on the branch. In C the two cases look as in t4 §8: for
  σ(Z_x) = + the far sheet is a path on |Z_x| − 1 vertices next to a cycle through a; for
  σ(Z_x) = − there is one path on 2|Z_x| − 1 vertices centred at a.
- *At a fixed point* the same statement is C1.2 (there 𝔸 = ∅ and item 5 is absent).
- *What it does not do.* If two branches W̄, W̄′ at the hole have the same pair-profile, with σ
  balanced on M_Y[W̄ ∪ i] and unbalanced on M_Y[W̄′ ∪ i], and Q is odd on a cycle of each, then
  𝔟_σ = {W̄} and 𝔟_{σ^Q} = {W̄′} give the same multiset of profiles: (c) and (d) are silent.
  This is the twin of t4 §8 in the present language: two Q-odd cycles through the hole of
  opposite sign whose remainders have the same class sequence in 𝔗^x. So C2.3 does not get past
  O2; it says that at a pair hole the only way for a definable pure branch to hide a balance
  change is a second branch (or component) with the same profile.

#### C2.4 (when names are degrees: the walk hull is the support, card maps are unit exchanges)

Hypothesis **DD**: the τ-orbits have pairwise different degrees. DD implies H1 (the degree-class
indicators are the orbit indicators; C1.4 item 3 and C2.5 use this). It is a G-only condition:
every degree occurs at most twice, and the two vertices of each repeated degree are exchanged by
one involutive automorphism. G₉ satisfies DD.

Input used as given: Lemma N (t4 §4.1, paper): for every card map g at x, with
N′ := g(N_K(x)), δ := 1_{N′} − 1_N and R_C := (I − tA_C)⁻¹,
W_G(v) − W_G(gv) = t·W_G(x)·(R_C δ)(gv) for all v ≠ x; its first coefficient is
deg(v) − deg(gv) = δ(gv).

**Claim.** Assume DD, K = G^Q aligned, x any vertex, g any card map at x, δ = δ_x as above,
S⁺ := N′ ∖ N, S⁻ := N ∖ N′, S := S⁺ ∪ S⁻ = supp δ.
(a) v is moved (ν(gv) ≠ ν(v)) iff gv ∈ S. A moved v goes to the orbit of degree deg(v) − δ(gv):
one step down if gv ∈ S⁺, one step up if gv ∈ S⁻.
(b) (walk hull = support) (A_C^k δ)(w) = 0 for every k ≥ 0 and every w ∉ S. In particular every
w ∉ S ∪ {x} has as many neighbours in S⁺ as in S⁻, and the A_C-cyclic subspace of δ is the
A_{C[S]}-cyclic subspace of δ inside ℝ^S; it is orthogonal to every trace 1_{N(w)∩S},
w ∉ S ∪ {x}.
(c) (exchange balance) For orbits O, O⁺ with deg O⁺ = deg O + 1:
#{v ∈ O ∖ x : gv ∈ O⁺} = #{v ∈ O⁺ ∖ x : gv ∈ O}. If this number is positive, the couple is
*open at x*: O⁺ ∩ N ≠ ∅ and (O ∖ x) ⊄ N.
(d) If |S| = 2, then Q is a cut. (S = ∅ also gives a cut, as always.)
(e) Q has no odd triangle: the Q-girth is at least 4.
(f) If Q is not a cut: for every vertex x and every Q-odd cycle Z, g(Z̃ ∖ x) meets S, so some
pair of Z belongs to a couple open at x; and at a pair hole with an M-neighbour some pair is
torn by an exchange (C2.2).

**Proof.** (a) deg(v) − deg(gv) = δ(gv) ∈ {0, ±1}, and under DD equal degree means equal orbit.
(b) If w = gv ∉ S, then ν(v) = ν(w) by (a), so W_G(v) = W_G(w) (walk numbers are constant on
τ-orbits), and Lemma N gives (R_C δ)(w) = 0 because W_G(x) is invertible; the coefficient of t^k
is (A_C^k δ)(w). For k = 1 and w ∉ S: (A_C δ)(w) = |N(w) ∩ S⁺| − |N(w) ∩ S⁻|. Since all A_C^k δ
are supported in S, A_C^{k+1}δ = A_{C[S]}(A_C^k δ) on S, and ⟨A_C^k δ, 1_{N(w)∩S}⟩ =
(A_C^{k+1}δ)(w) = 0 for w ∉ S.
(c) Write m↑(O), m↓(O) for the numbers of vertices of O ∖ x moved one step up, down. g is a
bijection of V ∖ x and every vertex stays in its orbit or moves one step, so counting the
vertices of O ∖ x once as arguments and once as values:
m↑(O) + m↓(O) = m↑(O⁻) + m↓(O⁺), where a term is 0 if the orbit does not exist. Go up a
maximal run of consecutive degrees: at its lowest orbit m↓ = 0 and m↑(O⁻) = 0, and if
m↑(O⁻) = m↓(O) then the identity gives m↓(O⁺) = m↑(O). An up-mover v ∈ O has gv ∈ S⁻ ⊆ N, so
O⁺ ∩ N ≠ ∅; a down-mover v* ∈ O⁺ has gv* ∈ S⁺, so gv* ∈ O ∖ x is not in N.
(d) Let S⁺ = {p}, S⁻ = {q}. By (b) with k = 1 every w ∉ {p, q, x} is adjacent to both or to
neither of p, q. So the transposition t = (p q) is an automorphism of C, and t(N′) = N. Then
(t∘g) ∪ {x ↦ x} is an isomorphism K → G, and Q is a cut by Prop ISO.
(e) t4 §7.2, DS (paper): for every i and every pair of degrees {d, d′} the signed number of
Q-odd triangles {i, j, k} with {deg u_j, deg u_k} = {d, d′} is zero. Under DD there is at most
one triangle {i, j, k} for a given i and {d, d′}, and its sign is not zero.
(f) Lemma T: some v ∈ Z̃ ∖ x is moved; (a), (c). ∎

Reading.
- Under DD the open kernel is a finite linear statement about one card: a ±1 vector δ with
  equal numbers of each sign, orthogonal to the walk vectors and degree classes of C (R_c),
  whose whole A_C-orbit lives on its own support. Such vectors are sums of eigenvectors of C
  supported in S. Support 2 is the twin swap (d). The first open size is |S| = 4.
- (c) is the form the link relation of C1.5 takes: 𝔗^x_1 merges exactly the couples open at x,
  and a class of 𝔗^x_1 is a run of consecutive degrees whose inner members are pairs matched
  to the hole.
- For G₉ at f: S⁺ = S (the pair), S⁻ = R, the couple (S, R) with degrees 5, 6 is open at f, and
  every w ∉ R ∪ S ∪ {f} has equally many neighbours in R and in S (a, a′, b, b′: one each).
- DD is where a counterexample to ML would be easiest to verify by hand and where a proof would
  be closest to a finite counting argument. It is not closed here.

#### C2.5 (the one explicit graph: the hypothesis of C2.2 cannot be dropped)

*Lemma refuted:* "under H1, a card map at a pair hole that respects orbits forces Q to be a cut"
(C2.2 without the hypothesis deg_M(i) ≥ 1; equivalently "the lift mechanism of C1.4 is confined
to fixed-point holes").

**Construction G₁₁.** Vertices a, a′; b, b′; r, r′; s, s′; c, c′; e.
τ = (a a′)(b b′)(r r′)(s s′)(c c′), pairs A, B, R, S, C, F = {e}. Edges (24):
- matching blocks: AB: ab, a′b′. AR: ar, a′r′. RB: rb, r′b′. SB: sb, s′b′. AS: as′, a′s.
- complete blocks: RS: rs, rs′, r′s, r′s′. CR: cr, cr′, c′r, c′r′.
- inner edges: rr′, ss′, bb′, cc′.
- e: es, es′.

This is G₉ with f replaced by the pair C (inner edge, complete to R) and a new fixed point e
on S. M is K₄ minus RS on {A, B, R, S}, as in G₉, and C is isolated in M: deg_M(C) = 0.
Q := {AB}; K := G₁₁^Q has ab′, a′b in place of ab, a′b′.

**Verification by hand.**
1. *τ ∈ Aut(G₁₁)*: every listed block is τ-invariant.
2. *Degrees.* a: b, r, s′ (3). b: a, r, s, b′ (4). r: a, b, s, s′, r′, c, c′ (7).
   s: a′, b, r, r′, s′, e (6). c: r, r′, c′ (3). e: s, s′ (2). Sum 2(3+4+7+6+3) + 2 = 48 = 2·24.
3. *H1.* Degree classes: {e}, A ∪ C, B, S, R (degrees 2, 3, 4, 6, 7). Walk numbers
   (w_{k+1}(v) = Σ_{u~v} w_k(u), w_1 = deg):
   w_2: a 4+7+6 = 17; b 3+7+6+4 = 20; r 3+4+6+6+7+3+3 = 32; s 3+4+7+7+6+2 = 29; c 7+7+3 = 17;
   e 12.
   w_3: a 20+32+29 = 81; b 17+32+29+20 = 98; r 17+20+29+29+32+17+17 = 161;
   s 17+20+32+32+29+12 = 142; c 32+32+17 = 81; e 58.
   w_4: a 98+161+142 = 401; c 161+161+81 = 403.
   So w_4 minus a combination of the indicators of {e}, B, S, R equals 401·1_A + 403·1_C, which
   with 1_{A∪C} gives 1_A and 1_C. All six orbit indicators lie in 𝒰, and 𝒰 ⊆ Fix(τ) always.
   (DD fails: A and C have degree 3; they even agree in w_2 and w_3.)
4. *Q is not a cut*: it meets the triangle ARB once. *K ≇ G₁₁* by Prop ISO; directly: the
   triangles at a are {a, b, r}, {a, r, s′} in G₁₁ (degrees {3,4,7}, {3,7,6}) and {a, b′, s′},
   {a, r, s′} in K ({3,4,6}, {3,7,6}), and G₁₁ has no triangle with degrees {3,4,6} (a vertex
   of C has no neighbour of degree 4 or 6; a ~ b, s′ and a′ ~ b′, s, but bs′, b′s are not
   edges).
5. *K − c ≅ G₁₁ − c.* Let g fix a, a′ and put g(b) = b′, g(b′) = b, g(r) = s′, g(r′) = s,
   g(s) = r′, g(s′) = r, g(c′) = e, g(e) = c′. Images of the 21 edges of K − c: ab′ ↦ ab;
   a′b ↦ a′b′; ar ↦ as′; a′r′ ↦ a′s; rb ↦ s′b′; r′b′ ↦ sb; sb ↦ r′b′; s′b′ ↦ rb; as′ ↦ ar;
   a′s ↦ a′r′; rs ↦ s′r′; rs′ ↦ s′r; r′s ↦ sr′; r′s′ ↦ sr; rr′ ↦ s′s; ss′ ↦ r′r; bb′ ↦ b′b;
   c′r ↦ es′; c′r′ ↦ es; es ↦ c′r′; es′ ↦ c′r. These are 21 distinct edges of G₁₁ − c, which
   has 24 − 3 = 21 edges. So g is an isomorphism; by τ also K − c′ ≅ G₁₁ − c′.
6. *The card at e differs* (so this is no counterexample to ML; n = 11 anyway). In both cards
   the vertices of degree 3 are a, a′, c, c′. The neighbours of c induce a triangle. The
   neighbours of a induce a path: b – r – s′ in G₁₁ − e (centre r, card degree 7) and
   r – s′ – b′ in K − e (centre s′, card degree 5); a′ likewise by τ.

**What it shows.**
- g respects orbits (A ↦ A, B ↦ B, R ↔ S) and maps the widow c′ to the fixed point e. Step 1
  of C2.2 is the only step that fails, and it fails because C has no matching block. So the
  hypothesis deg_M(i) ≥ 1 is necessary in C2.2, and a pair-hole card can be blind under H1 by
  the lift mechanism of C1.4: the quotient map is ρ = (R S)(c′ e) on the card orbits, where c′
  is the *widow*, not an orbit of D̄.
- Mechanism: in D̄ the pole R is marked by the pair C (two vertices, joined) and the pole S by
  one fixed point e. Deleting one vertex of C leaves one marker on each pole. The marker of a
  pair hole that is not on an edge of M can be confused with a fixed point; a pair on an edge
  of M cannot (Step 1).
- In the terms of C1.5: at x = c round 1 of 𝔗^x links the widow with e (card degree 2) and R
  with S (card degree 6), and these classes are stable; N(c) = R ∪ {c′} is half of each.

#### C2.6 (a G-only pin: when every card map fixes the widow)

The pinned notebooks assume a card map with g(a) = a. The hole-robust colouring gives a
sufficient condition that mentions neither Q nor a card map.

**Claim.** Let x = u_i, a = u′_i, K = G^Q with τ a common automorphism.
(a) If the widow is a class of 𝔗^x by itself, every card map at x fixes a. This holds as soon as
no vertex v ∉ {x, a} has the card degree of a, that is, deg(v) − [v ~ x] ≠ deg(a) − ι_i.
(b) Under DD: if ι_i = 0 and no orbit of degree deg(u_i) + 1 meets N(u_i), or ι_i = 1 and the
orbit of degree deg(u_i) − 1 (if there is one) lies inside N(u_i), then every card map at u_i
fixes the widow.
(c) Under H1, if (a) holds, deg_M(i) ≥ 1 and Q is not a cut, then for every card map g at x the
involution τ′ := gτg⁻¹ of X_i = G − P_i is an automorphism of X_i different from τ|_{X_i}, with
τ′ ∉ Λ_Aτ Λ_A in the notation of t5 §2.4.

**Proof.** (a) C1.5: the card orbit of g(a) lies in the class of the widow. Round 1 of 𝔗^x links
the widow to a card orbit only through a vertex of equal card degree, and classes only refine.
(b) The card degree of a is deg(u_i) − ι_i. Under DD a vertex v ∉ {x, a} with that card degree
is a non-neighbour of x of degree deg(u_i) − ι_i or a neighbour of degree deg(u_i) − ι_i + 1.
For ι_i = 0 the first kind does not exist (the only orbit of degree deg u_i is P_i); for ι_i = 1
the second kind does not exist. What remains is excluded by the hypothesis.
(c) g(a) = a, so g restricts to an isomorphism K − P_i → X_i and τ′ ∈ Aut(X_i). If τ′ = τ on
X_i, g commutes with τ on V ∖ P_i, so it respects orbits and C2.2 makes Q a cut. The double
coset statement is t5 Prop DC with Prop ISO (under H1 every isomorphism K → G maps P_i onto
P_i). ∎

So (a) is a checkable entrance to the pinned kernel (pinned_pair_sep O1, quotient_descent
C1.13 and C1.18) that needs no assumption on the card maps. In that kernel the classes of
𝔗^x are invariant under the whole group ⟨τ, τ′⟩ ≤ Aut(X_i): τ preserves card orbits, g and g⁻¹
preserve every ∪B (C1.5), hence so does τ′ = gτg⁻¹; on a pair that is a class by itself
τ′ = τ.

#### Where Sitting 2 stops

**The main step, as it now stands.** O1 of Sitting 1 ("some hole x and some Q-odd cycle Z are
named by a partition that every card map at x preserves") is equivalent to ML itself: by
Lemma T its conclusion is contradictory for a non-cut Q. So there is no shortcut through a
preserved partition; what the line can give is the list of what a counterexample must do at
each kind of hole. After this sitting the list is:

| Hole x | What a blind card may be | What is excluded |
|---|---|---|
| x ∈ F | the lift of a twist-carrying ρ ∈ Aut(D̄ − x) (C1.4) | N(x) definable in G − x (C1.1(d)); profile-pinned balance changes (C1.2); untwinned class sequences (C1.3) |
| pair, deg_M = 0 | the same lift mechanism, the widow playing a fixed point (C2.5) | the same, with 𝔗^x (C1.5–C1.7) |
| pair, deg_M ≥ 1 (all pairs on cycles) | only a map that tears a pair inside a non-singleton class of 𝔗^x (C2.2); under DD a unit exchange between consecutive degrees with walk hull = support (C2.4) | orbit-respecting maps, pinned or not (C2.2); N a union of preserved classes (C2.1(c)); a balance change on a definable pure branch with isolated profile (C2.3(d)); swaps of support 2 under DD (C2.4(d)) |

The candidate counterexample structure is therefore: an H1 graph in which **every** pair on an
edge of M has a card map that fails to commute with τ, while the classes of 𝔗^x at every hole
hide every Q-odd cycle behind a twin (C1.6, C2.3). No hand-verified instance of even one such
pair card under H1 is on record: t5 §2.6 has a pinned, tearing card map over an asymmetric base
(independent sheets over a balanced M − i), but H1 is not verified there, and its K is not
aligned at other holes. It is not a DD graph either: its card map moves vertices between
different orbits of equal degree (c_0, c_1, c_2), which C2.4(a) excludes under DD.

**Open.**
- **O5 (torn pairs under H1).** Is there an H1 graph, a non-cut Q and a pair i with
  deg_M(i) ≥ 1 such that K − u_i ≅ G − u_i? (One card only.) If not, ML follows at once, and a
  proof would be a one-card argument; if so, the witness is the first object on which two-card
  arguments must be tested. C2.1–C2.4 say what the witness looks like; under DD it is a ±1
  vector δ on a set S with |S| ≥ 4 whose A_C-orbit stays in ℝ^S.
- **O6 (DD).** ML under DD. Finite form: C2.4. First open size |S| = 4. If S is one couple
  (two vertices of O move up, two of O⁺ move down), g respects orbits and C2.2 gives a cut at
  every pair with an M-neighbour; at the other holes this is the lift mechanism. The case of
  two couples with one exchange each was not done: there the two orbits O, O⁺ of each couple
  have equal neighbour numbers q(O, m) = q(O⁺, m) into every orbit m outside the four and
  other than the orbit of the hole (g maps the K-neighbours in P_m of a mover onto the
  G-neighbours in P_m of its image, and P_m is unmoved), so the exchanges can differ from twin
  swaps only in the blocks among the four orbits and at the hole.
- **O7 (fixed-point half with |F| ≥ 2; O4 continued).** Within the lift mechanism: if
  ρ ∈ Aut(D̄ − m) exchanges two poles R, S, it maps the fixed points other than m that are
  attached to R and not to S bijectively onto those attached to S and not to R. So with one
  pair of poles the one-pole markers whose cards are blind through a pole-exchanging lift all
  sit on the same pole, and that pole carries exactly one such marker more than the other. A
  base with three commuting twist-carrying
  transpositions that all realise the same class [Q] (the signed octahedron K_{2,2,2} with
  triangle signs (−1)^{a+b+c} and Q the four edges between two of the three axes; each axis
  transposition reverses all eight triangle signs) and one marker per axis would make all
  three fixed-point cards blind. **Not verified**: H1 for a decoration that separates the three
  axes was not checked, and by C2.2 its pair cards need tearing maps. Recipe only.
- O1–O3 of Sitting 1 stand (O1 as rephrased above; O3 untouched).

**Three sub-routes from here, most promising first.**
1. *O6, two couples.* A finite case analysis on five orbits (the four and the hole) with DD:
   list the block types among O₁, O₁⁺, O₂, O₂⁺ and P_i, impose C2.4(b) for k = 1, 2 and the
   edge-preservation of g on the four moved vertices, and decide whether g∘(two transpositions)
   is an automorphism of C. Either answer is usable: "always" extends C2.4(d) to |S| = 4 and
   suggests an induction on |S|; a consistent configuration is the seed of an O5 witness.
2. *O5 through C2.6.* Where the widow is robustly named, O5 is the pinned kernel with a G-only
   pin; combine C2.3(d) at x with the odd-order structure of quotient_descent C1.13 (τ′ = κτκ⁻¹):
   κ is a power of ττ′, so by the remark after C2.6 every κ-orbit lies in one set ∪B. The plan
   (not a claim) is to show that κ must then fix the pairs of a definable pure branch with
   isolated profile, which would name them.
3. *Counterexample side.* Verify or kill the octahedral recipe of O7 at its pair holes; C2.2
   says exactly what must be found there (a tearing map), and C2.4(e) says it cannot be a DD
   graph (the octahedron has Q-odd triangles).

**Calibration against the warning cases.** (i) i3 §A at f and (ii) spanning_counts C2.4 were
treated in C1.8. In (ii) the marker pairs are M-isolated, the situation of C2.5; there the card
degrees are all distinct, the widow is a class by itself (C2.6(a)) and no confusion with a fixed
point is possible (F = ∅). (iii) In G₉ and G₁₁ the blind cards on record are at holes off the
edges of M (f; c, c′) and come from orbit-respecting maps. By C2.2 no card map at a vertex of
A, B, R or S respects orbits. Whether those pair cards differ was checked by hand only for G₉
at a (C1.4, item 7); it is not needed here (n ≤ 13).

**Tournaments, hypergraphs, infinite trees.** C2.1 and C2.2 use the block trichotomy twice: an
edge count between two orbits determines the block type, and a matching block gives the widow
exactly one neighbour in the partner pair. For arcs a τ-invariant block between two pairs has
four states and neither holds; besides, a tournament has no involutive automorphism (t4 §10).
C2.3 counts components of an undirected lift. C2.4 uses deg_K = deg_G as vertex functions and
deg(v) = deg_C(v) + [v ~ x]; a tournament card does not determine the score change in this
form, and Stockmeyer's pairs differ exactly by a one-element change that the degree would
forbid (t5 §5.1). 3-uniform hypergraphs have no pairwise blocks. Infinite graphs: walk series,
stable partitions and component counts are not available. Nothing here is used where
reconstruction fails.

**Lean.** No colour refinement is needed for C2.2: its hypothesis and conclusion are about one
isomorphism of two induced subgraphs and the involution; the proof is edge counting between
orbits (`SimpleGraph.Iso.map_adj_iff` in Combinatorics/SimpleGraph/Maps.lean, `Finset.card_bij`)
and an induction on k for the quotient walk numbers, with H1 as in the frozen statement. It
would sit next to the checked `found_intertwining_card_extension` and
`found_matching_twist_iso_cut`. C2.4(a), (c), (d) need only `SimpleGraph.degree`,
`SimpleGraph.card_neighborFinset_eq_degree` (Finite.lean) and `Equiv.swap`
(`Equiv.swap_apply_left`, Logic/Equiv/Basic.lean) for the twin transposition; (b) needs Lemma N
coefficientwise, which is still paper. C2.3 would use
`SimpleGraph.Iso.connectedComponentEquiv` (Connectivity/Connected.lean) and 𝔗^x as a
hypothesis, as in Sitting 1. C2.5 is a decidable statement on `Fin 11`. DD as a class body is
short ("every degree occurs at most twice and one involutive automorphism exchanges the two
vertices of each repeated degree"), but O6 is open, so no build is recommended.

**Sources.** In this repo: t4 (Lemma N, Lemma T, Prop ISO, DS, §8), t5 (Lemma FB, Prop DC,
§2.6, §5.1), Sitting 1 of this notebook (C1.1, C1.2, C1.4, C1.5, C1.7, C1.9), quotient_descent
(C1.13, C1.18, as stated in its Verified section; not re-read in full), i4 #13–#14,
`undeepened_lines.md` §2.12. No paper was opened in this sitting and no literature result is
used. The classical remark that a vertex whose neighbours' degrees cannot be confused with
those of its non-neighbours makes a graph reconstructible is recalled from memory,
**UNVERIFIED**, and is not used (C2.4(c) proves what is needed). Everything in C2.1–C2.6 is my
own paper argument, not refereed.
