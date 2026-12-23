# Round 37, line "profile_marking": locating a repeated pair in the cards without a degree gap

Status: **sketch**. Paper arguments, written in this sitting and not reviewed. Nothing here is
checked and no part of the frozen leaf is closed. One Lean draft (the normal form without a
degree hypothesis under the pointed count, and Theorem S(b)) compiles locally in `Scratch/`;
that is a local compile, without fidelity review, and not a gate verdict. Three control
scripts on hand-built graphs (`check_example.py`, `check_wrong_coset.py`,
`check_classes.py`, this directory); no enumeration of graphs and no sampling. The four
graphs E9-E10e are already in the class of the checked Theorem T through another pair; two
further hand-built graphs (TW8, CH11) are outside it and inside the new classes (section 3,
Theorem S).

Outcome type: **arguments under stated hypotheses, plus a precise stopping point.**

- The normal form of round 35 does not need the degree gap. It holds under a condition (W1)
  that has four independent sources: the degree rule (round 35), a walk-triangle rule in exact
  pair data (adjacency, degrees, codegree; Theorem Q), a colour-degree rule built on r35
  Theorem 10 (Theorem P), and a 2-card rule (Theorem N, Cor N1). The 2-card rule is
  the pointed-pair count already used in the checked step `…__pointed_pair_symmetric`
  ("Theorem T"): steps 1 and 2 of that checked proof are the normal form.
- The marking of the remaining cards holds under a condition (W2) (Claims 6, 7), and then an
  R1 pair is in the same state as an R2 pair (Theorem R).
- Two closing statements that do not use a degree gap: Theorem S (it contains the checked
  Theorem T as a special case; its hole-swapping form compiles locally as a Lean draft) and
  Theorem K.
- What is not covered is listed in Claim 9, with the missing statements in section 6.

## 1. What I read

Repository files, read in this sitting:
- `CLAUDE.md` sections 1-3, `docs/lean-first.md`, `r37_nogap/brief.md`, `notes/rounds/36.md`
  (findings and outcome), `notes/rounds/37.md`.
- `r35_research/open_pair_orbits/notebook.md`, `referee.md`, `referee_2.md`: in full.
- `r35_research/double_coset/notebook.md`: sections 2.0, Claims 1-4, Example E, Claims 7-10,
  section 2.9, Part II section 5, Theorem 14, sections 6.4-6.5. `referee.md`: the header, the
  verdicts on Claims 1-8′, the escape analysis and the bottom line. `referee_2.md`: the part
  on Theorem 14 and the leaf (lines 85-110). Not read: Claims 5-6 proofs, Claims 11-13 and
  section 7 of the notebook.
- The leaf's Lean statement, through `python3 tools/desk.py status <leaf>`, read by hand.
- The frozen statement and the checked proof of
  `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric`
  (`lean/Recon/Checked/L_…pointed_pair_symmetric.lean`, lines 113-324; status **checked** per
  `desk.py status`, 2026-11-26). Its source sketch `t3.md` was not opened.
- The English statements (through `desk.py status`) of the checked siblings
  `…__pointed_pair_asymmetric` (T+), `…__pointed_triple_window` (W3), `…__aligned_switch_kelly4`
  (BS4), `…__slice_determined` (PC+); their proofs were not opened.
- The headings only of the parallel line `r37_nogap/leaf_clauses/notebook.md` (not its text).

No external source was opened. Everything below that is not a checked step is a sketch:
r35 Theorem 10, r35 Claims 1, 2, 4, 7, 8 (refereed sketches) are used as stated there.
Novelty of the statements below is **UNVERIFIED**; the counting in Theorem N is Kelly-type and
is the mechanism of the checked Theorem T.

## 2. Definitions and notation

G is a graph on V, |V| = n ≥ 5. x ≠ y, G − x ≅ G − y, not twins. F := G − x, d = deg x = deg y,
ε = [x ~ y], W = V − {x, y}, J = G − x − y, A = N(x) ∩ W, C = N(y) ∩ W, Γ = Aut(J), S = Γ_C,
Ω = Γ·C. G(A′, C′, ε′) is J with two new vertices x, y joined to A′, C′ and to each other iff
ε′ = 1 (r35 double_coset 2.0). θ : G − x → G − y is a card map and a = θ⁻¹(x).

- **Hole-swapping**: some card map has θ(y) = x. Equivalent to A ∈ Ω, and to "a = y or a is
  similar to y in F" (r35 Claim 1).
- **Normal form (NF)** for a graph H: H ≅ G(B, C, ε) with B ∈ Ω.
- m(F) is the multiplicity of F in the deck. **Standing assumption from Theorem N on, unless
  stated: m(F) = 2.** H is a graph with the deck of G, x*, y* are its two vertices with card
  F, J* = H − x* − y*, W* = V(H) − {x*, y*}.
- **2-card** T(s, t): the isomorphism type of G − s − t. **Pointed card** (G − s; t): the card
  G − s with the vertex t marked.
- Y_J = {u ∈ V(F) : F − u ≅ J}, μ = |Y_J|, k = |Aut(F)·y|. e_0 = e_0(G) = the number of pairs
  {u, w} ⊆ W with G − u − w ≅ J.
- **(U1)** e_0 = 0. **(U2)** Y_J = Aut(F)·y.
- **R1** (brief): some w ∈ W has deg w ∈ {d − 1, d, d + 1}; such w is an *R1 witness*.
- **Pair types and colours** (n ≥ 8 and the leaf's two diameter clauses; needs r35 Theorem
  10). The type of an ordered pair (t, t′) is τ(t, t′) = (β, deg t, deg t′, codeg). Let
  Δ = {(0,0,0,0), (0,1,0,0), (0,0,1,0), (0,1,1,1)}; deleting a vertex outside the pair
  subtracts one element of Δ from its type. 𝒯 is the set of types occurring in G. Two types
  of 𝒯 are *near* if their difference lies in Δ − Δ. A *colour* is a connected component of
  (𝒯, near), taken up to reversal of the pair; col{t, t′} is the colour of an unordered
  pair. The **colour degree** cd(v) is the vector (number of t with col{v, t} = i)_i, and
  D₀ := cd(x). e_i is the unit vector of colour i.
- **Walk-triangle value** ι(v) = (deg v, s(v), t(v)), with s(v) the sum of the degrees of
  the neighbours of v and t(v) the number of triangles at v; ι₀ := ι(x).
- **Card-rigid at z** (r35): every isomorphism J − z → J − v, v ∈ W, is the restriction of an
  automorphism of J.

## 3. Claims

### Claim 1 (the pointed 2-deck is a deck invariant)

Let σ : V(G) → V(H) be a bijection and e_s : G − s → H − σs isomorphisms. Then
Φ(s, t) = (σs, e_s t) is a bijection between the ordered pairs of distinct vertices of G and
of H, with (G − s; t) ≅ (H − σs; e_s t) and G − s − t ≅ H − σs − e_s t.

Consequences, for H with the deck of G:
(a) for every pointed type 𝔭 and every (n−2)-vertex graph K, the number of ordered pairs
(s, t) with (G − s; t) ≅ 𝔭 and G − s − t ≅ K is the same in H;
(b) the multiset of 2-cards is the same, and s(K, G) = s(K, H) for the number of induced
copies of an (n−2)-vertex graph K;
(c) what the deck does **not** give is the pairing: which pointed card (G − t; s) belongs to
the same pair as (G − s; t).

*Paper proof.* Φ is a bijection because σ and every e_s are. The two isomorphisms are e_s
and its restriction. (a) and (b) follow by counting through Φ. ∎

This is `census_A` and `census_B` of the checked proof of Theorem T.

### Claim 2 (pair colours are preserved by every card map)

Let n ≥ 8 and let G satisfy the leaf's diameter clauses. Let H′, H″ have the deck of G.
(a) 𝒯, the colours, and the number N_i of pairs of each colour i are the same for H′, H″.
(b) For a card K = H′ − w and a pair {t, t′} of K, col_{H′}{t, t′} is the colour of any type
σ ∈ 𝒯 with τ_K(t, t′) ∈ σ − Δ. So the colouring of a card is determined by the card and 𝒯.
(c) Every isomorphism between a card of H′ and a card of H″ preserves colours.
(d) cd is card-determined: cd_{H′}(v)[i] = N_i − (number of pairs of colour i in H′ − v).
So the multiset of colour degrees is a deck invariant, cd(x) = cd(y) = D₀, and
cd_{H′−w}(v) = cd_{H′}(v) − e_{col{v,w}}.
(e) cd refines the degree: adjacency is constant on a colour, so deg v is the sum of cd(v)
over the adjacent colours.

*Paper proof.* (a) is r35 Theorem 10. (b) τ_K(t, t′) = τ_{H′}(t, t′) − δ with δ ∈ Δ, so
σ = τ_{H′}(t, t′) qualifies, and two qualifying types differ by an element of Δ − Δ, so they
are near and have one colour. (c) follows from (b), because an isomorphism of cards
preserves card types. (d) and (e) are counting. ∎

Symmetric adjacency enters in (e): for a digraph the colours of (t, t′) and (t′, t) differ,
(d) gives only the sum over a colour and its reverse, and the out-degree of the deleted
vertex is lost. This is the tournament failure of the degree rule (r35 Claim 7).

### Claim 3 (marking lemma: sound candidate rules)

A *vertex rule* assigns to every graph K on n − 1 vertices a set VC(K) ⊆ V(K), and a *hole
rule* a set 𝒞(K) ⊆ V(K); both commute with isomorphisms and may depend on the deck of G.
They are *sound* if for every H′ with the deck of G and F-vertices x′ ≠ y′:
x′ ∈ VC(H′ − w′) for all w′ ∉ {x′, y′}, and y′ ∈ 𝒞(H′ − x′).

(a) If VC is sound and VC(G − w) = {x, y}, then every isomorphism G − w → H − w′ with
w′ ∈ W* maps {x, y} onto {x*, y*}.
(b) If 𝒞 is sound and 𝒞(F) ⊆ Aut(F)·y, then for every isomorphism ρ : H − x* → F there is
α ∈ Aut(F) with αρ(y*) = y.
(c) The intersection of sound rules is sound.

Sound rules available here:
- **degree**: deg_K(u) ∈ {d − 1, d} (the card at a vertex has |E| − deg edges);
- **walk-triangle** (Theorem Q): ι_K(u) = ι₀ − (β′, β′·e_K + c′, β′·c′) for some β′ ∈ {0, 1} and
  c′ ≥ 0, where e_K = |E(G)| − |E(K)| is the degree of the deleted vertex;
- **colour degree** (n ≥ 8, diameter clauses): cd_K(u) = D₀ − e_i for some colour i (Claim 2);
- **2-card**, for VC: K − u is isomorphic to a card of F (because (H′ − w′) − x′ is a card of
  H′ − x′ ≅ F);
- **2-card**, for 𝒞, valid when e_0(G) = 0: K − u ≅ J (Theorem N, step 1).

*Paper proof.* (a) φ(VC(G − w)) = VC(H − w′) ⊇ {x*, y*}, and both sides have two elements.
(b) ρ(y*) ∈ ρ(𝒞(H − x*)) = 𝒞(F). (c) is clear. ∎

The **weakest condition these tools give** is therefore: the intersection of all sound rules
leaves only the holes. In the form used below (m(F) = 2):

- **(W1)** 𝒞_F ⊆ Aut(F)·y, where 𝒞_F is the set of u ∈ V(F) with deg_F(u) ∈ {d − 1, d}; and
  ι_F(u) = ι₀ − (β′, β′d + c′, β′c′) for some β′, c′; and cd_F(u) = D₀ − e_i for some i, when
  n ≥ 8 and the diameter clauses hold; and F − u ≅ J, when e_0 = 0.
- **(W2)** for every w ∈ W, PC(G − w) = Aut(G − w)·{x, y} (Claim 7).

The degree gap of r35 Claim 7 is the case where the degree rule alone gives 𝒞_F = {y} and
VC = {x, y}. R1 says exactly that the degree rule alone leaves a third candidate somewhere.

### Claim 4 (every intrinsic rule is compatible with θ)

(a) y ∈ 𝒞_F and a ∈ 𝒞_F. More generally every sound hole rule contains a. So (W1), and any
condition under which "every card map between the repeated cards preserves the marking",
forces the pair to be hole-swapping. A non-hole-swapping pair satisfies no such condition.
(b) (n ≥ 8, diameter clauses.) Colours are constant along the open pair-orbits of p (r35
open_pair_orbits Claim 1). An unordered pair whose colour contains no other pair ("isolated
pair"), other than {x, y}, avoids x and y and is fixed by θ. So pair colours alone never
single out y inside F: the colour of {y, t} is also the colour of a pair at x.

*Paper proof.* (a) θ⁻¹ : G − y → F is a card map of G to itself and x is the hole of G − y, so
a = θ⁻¹(x) satisfies whatever is sound: deg_F(a) = d − ε, ι_F(a) = ι_F(y),
cd_F(a) = D₀ − e_{col{x,y}} (Claim 2c), F − a ≅ G − y − x = J. If 𝒞_F ⊆ Aut(F)·y then a is y or similar to y, which is
hole-swapping (r35 Claim 1b). (b) θ is a card map, so by Claim 2(c) it preserves colours of
pairs avoiding x; the pair map P of r35 is θ on pairs. If π is isolated and x ∉ π, then θ(π)
has the colour of π, so θ(π) = π, and y ∉ θ(π). If x ∈ π and y ∉ π, the same argument with θ⁻¹
gives θ⁻¹(π) = π, which avoids x: a contradiction. ∎

### Theorem N (normal form without a degree gap)

Let m(F) = 2 and assume (W1). Then:
(i) (x, y) is hole-swapping, so A ∈ Ω;
(ii) every H with the deck of G is isomorphic to G(B, C, ε) for some B ∈ Ω, by a map sending
x*, y* to x, y;
(iii) every isomorphism G(A, C, ε) → G(B, C, ε) preserves {x, y}; so G ≅ H iff
b ∈ SaS ∪ Sa⁻¹S, where A = aC, B = bC (r35 Claim 2).

*Paper proof.* Step 1 (J transfers when e_0 = 0). Each of x, y lies in exactly μ pairs with
2-card J, and {x, y} is one of them, so s(J, G) = 2μ − 1 + e_0(G). In H the same count gives
s(J, H) = 2μ − [J* ≅ J] + e_0(H). By Claim 1(b), s(J, G) = s(J, H). If e_0(G) = 0 this forces
J* ≅ J (and e_0(H) = 0).

Step 2 (the hole is located). Let ρ : H − x* → F be an isomorphism and u = ρ(y*). Then
deg_F(u) = deg_{H−x*}(y*) ∈ {d − 1, d}, because deg_H(y*) = d (its card has |E| − d edges).
ι_F(u) = ι_{H−x*}(y*) = ι₀ − (ε*, ε*d + c*, ε*c*) with c* the codegree of x*, y* (Theorem Q(a)).
cd_F(u) = cd_{H−x*}(y*) = D₀ − e_{col{x*,y*}} by Claim 2(c), (d). If e_0 = 0, then
F − u = ρ(J*) ≅ J by step 1. So u ∈ 𝒞_F, and by (W1) u = α(y) with α ∈ Aut(F). Replace ρ by
α⁻¹ρ: now ρ(y*) = y. Then ε* := [x* ~ y*] = d − deg_F(y) = ε. In the same way there is an
isomorphism ρ′ : H − y* → F with ρ′(x*) = y.

Step 3. Transport H by ρ ∪ (x* ↦ x) to a graph H′ on V with H′ − x = F and y* ↦ y. Then
H′ − x − y = F − y = J, N_{H′}(y) ∩ W = C, and ψ := ρ′ ∘ (transport)⁻¹ : H′ − y → F is an
isomorphism with ψ(x) = y. So ψ maps J onto F − y = J, ψ|_W ∈ Γ, and ψ(B) = N_F(y) = C for
B := N_{H′}(x) ∩ W. Hence H′ = G(B, C, ε) with B ∈ Ω. This is (ii).
(i) is Claim 4(a). (iii): x, y are the only vertices with card F in both graphs. ∎

**Cor N1 (the pointed count; any multiplicity).** Let (x, y) be hole-swapping,
good = {(s, t) : (G − s; t) ≅ (G − x; y)} and bad = {(s, t) : G − s − t ≅ J and (s, t) ∉ good}.
If |bad| < |good|, then every H with the deck of G has a ≠ b with
(H − a; b) ≅ (G − x; y) ≅ (H − b; a), and H ≅ G(B, C, ε) with B ∈ Ω.
*Paper proof.* Both counts are the same in H (Claim 1a). If no such pair existed in H, then
(s, t) ↦ (t, s) would map good_H injectively into bad_H. Given (a, b), steps 2-3 apply with
ρ(b) = y and ρ′(a) = y from the start. ∎
**This is steps 1-2 of the checked proof of Theorem T** (`census_A`, `census_B`, `hex`, and
the automorphism ψ of G − u − v built there); it compiles locally as the stand-alone lemma
`normalForm` (see Theorem S). The checked theorem then closes with the
hypothesis "Aut(J) preserves G-degrees"; the normal form itself is in the checked file and
uses no degree gap.

**Cor N2 (m(F) = 2).** |bad| < |good| ⟺ (U1) and (U2). Hence (U1) + (U2) ⟹ (W1) and NF.
*Paper proof.* good = {(x, t) : t ∈ Aut(F)·y} ∪ {(y, t) : t ∈ Aut(G − y)·x}, of size 2k. There
are 2(2μ − 1 + e_0) ordered pairs with 2-card J, and good is among them. So
|bad| = 4μ − 2 + 2e_0 − 2k, and |bad| < 2k iff 2(μ − k) + e_0 < 1. ∎
(U1) and (U2) are properties of the deck together with the choice of F and J: (U1) is
s(J, G) = 2μ − 1, and (U2) is a property of F.

**Cor N3 (round 35).** Under the degree gap, 𝒞_F = {y} by the degree rule alone. This is r35
Claim 7(a). It needs neither (U1) nor (U2).

### Theorem Q (walk-triangle gap: the degree gap in exact pair data)

No hypothesis on n beyond n ≥ 4, none on the diameter, and r35 Theorem 10 is not needed.
(a) ι is card-determined: deg v = |E(G)| − |E(G − v)|; 2s(v) − deg v is the difference of the
sums of squared degrees of G (without v) and of G − v; t(v) = t(G) − t(G − v) by Kelly. For
w ≠ v with β = [v ~ w] and c = codeg(v, w):

    ι_{G−w}(v) = ι(v) − (β, β·deg w + c, β·c).

So the shadow of a vertex in a card is a function of the pair type (β, deg v, deg w, c) of
r35 Theorem 10, and the walk-triangle rule of Claim 3 is sound.
(b) Say that u ∈ W *imitates a hole at* w ≠ u if ι(u) − (β, β·deg w + c, β·c), with (β, c) the
data of (u, w), equals ι₀ − (β′, β′·deg w + c′, β′·c′) for some β′ ∈ {0, 1}, c′ ≥ 0. Explicitly:
deg u − β = d − β′, then c′ = s₀ − s(u) + (β − β′)·deg w + c must be ≥ 0, and
t(u) − βc = t₀ − β′c′. If no u ∈ W imitates a hole at any w ∈ V − u, then m(F) = 2, 𝒞_F = {y},
VC(G − w) = {x, y} for all w ∈ W; hence NF for every hypomorph, every card map preserves the
marking, and (x, y) is hole-swapping.
(c) The degree gap implies the hypothesis of (b). With n ≥ 8 and the diameter clauses one may
require in addition that (β′, d, deg w, c′) is an occurring type (r35 Theorem 10); this
weakens the hypothesis.
(d) *Limit of every exact gap.* If a card G − w has an automorphism moving x or y to a vertex
of W, then no vertex rule can give VC(G − w) = {x, y}. The form that survives is (W2).

*Paper proof.* (a) For t ≠ v, deg_{G−v}(t) = deg t − [t ~ v], so
Σ_{t≠v} deg(t)² − Σ_{t≠v} deg_{G−v}(t)² = 2s(v) − deg v, and the first sum is the deck invariant
Σ deg² minus (deg v)². In G − w the vertex v loses the neighbour w (if β = 1), each common
neighbour of v and w loses one unit of degree, and the triangles at v through w number βc.
Soundness: for a hole x′ of H′ and w′ ≠ x′ take (β′, c′) the data of (x′, w′); deg w′ = e_K.
(b) A vertex z ∈ W with card F has ι(z) = ι₀ and imitates a hole at every w (take β′ = β,
c′ = c); so m(F) = 2. The hypothesis at w = x gives 𝒞_F = {y}, and at w ∈ W it gives
VC(G − w) = {x, y}. Apply Theorem N and Claim 3(a). (c) The first coordinate. (d) A rule
commutes with automorphisms of the card. ∎

In E10 and E10e the walk-triangle rule alone gives 𝒞_F = {y}, so NF follows from pair data
with seven or eight R1 witnesses present. In the W-cards it leaves the candidates (3 at 2)
and (6 at 7), which are images of holes under automorphisms of those cards, and in E10e
also (4 at 9), (5 at 9), which the 2-card rule removes (both facts computed). In E10d the
rule gives 𝒞_F = {y}, but the hypothesis of (b) fails at eight pairs (u at w) with w ∈ W, none
an automorphic image of a hole; the 2-card rule removes all eight, and Theorem P applies.
So Q and P are incomparable, and neither replaces the 2-card rule.

### Theorem P (colour-degree gap; needs r35 Theorem 10)

Let n ≥ 8 and let G satisfy the leaf's diameter clauses. Assume the **colour-degree gap**:
no w ∈ W has cd(w) − D₀ = e_i − e_j for colours i, j (i = j allowed). Then m(F) = 2,
𝒞_F = {y}, and the colour-degree rule gives VC(G − w) = {x, y} for every w ∈ W. Hence:
(a) NF for every H with the deck of G; (b) every isomorphism G − z → H − v with z, v ∈ W
maps {x, y} to {x, y}; (c) every isomorphism between G and H does; (d) (x, y) is
hole-swapping.
The degree gap implies the colour-degree gap (Claim 2e), and not conversely.

*Paper proof.* A vertex with card F has colour degree D₀ (Claim 2d), so m(F) = 2. If
u ∈ 𝒞_F, u ≠ y, then cd(u) − e_{col{u,x}} = cd_F(u) = D₀ − e_i, against the gap. If u ∈ W − w
and cd_{G−w}(u) = D₀ − e_i, then cd(u) − D₀ = e_{col{u,w}} − e_i, against the gap. Apply
Theorem N and Claim 3(a). ∎

This is r35 Claim 7 with "degree" replaced by "colour degree"; the proof is the same line.
**Scope, stated plainly.** Colours merge along near types. When G has consecutive degrees and
spread codegrees, the colours collapse to a few classes (2 or 3 in the examples E9, E10,
E10e of section 4) and the colour-degree gap is hardly weaker than the degree gap. It is a
real weakening when the occurring types are sparse (E10d: 11 types, 11 colours; five R1
witnesses of degree exactly d, and the gap holds). In the leaf every vertex u has, for some
j, a neighbour of degree j + 1 and a non-neighbour of degree j (read from the leaf's third
negated clause), so consecutive degrees always occur; I did not find a way to bound the
merging there. An *isolated pair* {x, y} (no other pair of a near type) marks the pair in
the W-cards but not y in F (Claim 4b); it does not imply the colour-degree gap.

### Claim 5 (what holds under (U1) alone)

Let m(F) = 2 and e_0 = 0. Put 𝒪_F := {X ⊆ W : J + X ≅ F}, a union of Γ-orbits Ω_1, …, Ω_r, one
for each Aut(F)-orbit on Y_J; A, C ∈ 𝒪_F. Then every H with the deck of G is isomorphic to
G(B, C′, ε) with B, C′ ∈ 𝒪_F, and |B ∩ C′| = |A ∩ C|.

*Paper proof.* J* ≅ J by step 1 of Theorem N. Fix ι : J* → J and let B, C′ be the images of
the traces of x*, y*. J + B ≅ H − y* ≅ F and J + C′ ≅ F. The bit is ε because
e(J*) = e(H) − 2d + ε* and e(J) = e(G) − 2d + ε. For the intersection: every X ∈ 𝒪_F has
|X| = e(F) − e(J), and Σ_{z∈W} (deg_J z + 1_X(z))² = Σ_{v∈F} deg_F(v)² − |X|², so Σ_{z∈X} deg_J z
is the same for all X ∈ 𝒪_F. The degree sequences of G and H agree, so
Σ_W (deg_J + 1_A + 1_C)² = Σ_W (deg_J + 1_B + 1_C′)², which leaves |A ∩ C| = |B ∩ C′|. ∎

(U2) is the case r = 1. The pair is hole-swapping iff A and C lie in one Ω_i.

### Claim 6 (2-card identity; clean cards)

Let m(F) = 2, 𝔻 the set of isomorphism types of cards of F, and E_G the set of pairs
{u, w} ⊆ W with T(u, w) ∈ 𝔻.
(a) [J] + T(E_H) = [J*] + T(E_G) as multisets of types. If e_0 = 0, then T(E_H) = T(E_G).
(b) Assume NF (H on V with holes x, y) and e_0 = 0. Call z ∈ W *clean* if neither G − x − z
nor G − y − z is isomorphic to G − u − w for any {u, w} ∈ E_G. For clean z, every isomorphism
G − z → H − v, v ∈ W, maps {x, y} to {x, y}.
(c) **(G1)** E_G = ∅ is the deck property "exactly 2n − 3 pairs have a 2-card in 𝔻". It
implies m(F) = 2, (U1), and that every z ∈ W is clean.
(d) A vertex u ∈ W can be a wrong candidate in G − w only if deg u − [u ~ w] ∈ {d − 1, d} and
T(u, w) ∈ 𝔻. So **the marking can fail only at R1 witnesses, and only through a pair
{u, w} ⊆ W whose 2-card is a card of F**.

*Paper proof.* (a) The pairs meeting {x, y} have 2-cards deck(G − x) + deck(G − y) − [J]
= 2·deck(F) − [J]; the same in H with J*; the multiset of all 2-cards with type in 𝔻 is a
deck invariant (Claim 1b). (b) If φ(x) = u ∈ W, then H − v − u ≅ G − z − x ∈ 𝔻, so
[G − z − x] ∈ T(E_H) = T(E_G), against cleanness; the same for y. (c) and (d) are the degree
rule and the 2-card rule of Claim 3. ∎

### Claim 7 (candidate pairs; marking up to automorphisms of the card)

For a graph K on n − 1 vertices let VC(K) be the candidates of all rules of Claim 3, and
PC(K) the set of pairs {u, u′} ⊆ VC(K) with [u ~ u′] = ε and, when e_0 = 0, K − u − u′
isomorphic to a card of J. Condition **(W2)**: PC(G − w) = Aut(G − w)·{x, y} for all w ∈ W.

Assume m(F) = 2 and (W1). Then {x*, y*} ∈ PC(H − w′) for all w′ ∈ W*. If moreover
PC(G − w) = Aut(G − w)·{x, y}, then for every isomorphism φ : G − w → H − w′ there is
β ∈ Aut(H − w′) with βφ{x, y} = {x*, y*}.

*Paper proof.* Soundness: (H − w′) − x* − y* = J* − w′ is a card of J* ≅ J, and ε* = ε
(Theorem N). Then φ(PC(G − w)) = PC(H − w′) contains {x*, y*}, so {x*, y*} = φα{x, y} for
some α ∈ Aut(G − w); take β = φαφ⁻¹. ∎

(W2) is weaker than (G1): in E9, E10, E10e the 2-card rule leaves extra candidate vertices
in several W-cards, and every extra candidate pair is an image of {x, y} under an
automorphism of the card.

### Theorem R (R1 pairs under (W1), (W2) are in the R2 state)

Let m(F) = 2, (W1) and (W2). Then G is reconstructible iff for every B ∈ Ω: if there are a
bijection π of W and isomorphisms J − z → J − πz carrying {A − z, C − z} to {B − πz, C − πz},
then some γ ∈ Γ maps {A, C} to {B, C}.

*Paper proof.* By Theorem N a graph with the deck of G is G(B, C, ε), B ∈ Ω, and the cards at
x, y agree. The W-cards are matched with W-cards (m(F) = 2), and by Claim 7 each matched pair
has an isomorphism preserving {x, y}; its restriction to J − z is a marked isomorphism.
Conversely marked isomorphisms extend to card isomorphisms. The last step is Theorem N(iii)
and r35 Claim 2. ∎

This is the "exact reduction" of r35 Claim 7, with the degree gap replaced by (W1) + (W2).
So an R1 pair with (W1) and (W2) poses the round-35 marked-deck question and nothing else.

### Theorem S (closing by separation; contains the checked Theorem T)

(a) *General form.* Let m(F) = 2 and e_0 = 0. If Γ is transitive on the set of unordered
pairs {B, C′} ⊆ 𝒪_F with |B ∩ C′| = |A ∩ C|, then G is reconstructible. No hole-swapping
assumption.
(b) *Hole-swapping form, any multiplicity.* Let (x, y) be hole-swapping with |bad| < |good|,
and assume **(Sep)**: for every g ∈ Γ with |gC ∩ C| = |A ∩ C| there is h ∈ Γ with hC = C and
h(gC) = A. Then G is reconstructible.
(c) The hypothesis of the checked Theorem T ("every automorphism of J preserves G-degrees")
implies (Sep). At the pair (1, 8) of E10 and of E10e, (Sep) holds and that hypothesis fails.
This is a statement about the pair, not about the graph: see the correction in section 4.
(b′) *Exchange form.* (Sep) may be weakened to **(Sep±)**: for every g ∈ Γ with
|gC ∩ C| = |A ∩ C| there is h ∈ Γ with (hC = C and h(gC) = A) or (h(gC) = C and hC = A). This
is the class SaS ∪ Sa⁻¹S of r35 Claim 2 in full; the second alternative glues with the
exchange of x and y. It matters when x and y are not similar: for Γ cyclic of order 3 and C
not Γ-invariant, (Sep) fails and (Sep±) holds (example CH11 below).

*Paper proof.* (a) Claim 5 gives H ≅ G(B, C′, ε) with |B ∩ C′| = |A ∩ C|. Take γ ∈ Γ with
γ{B, C′} = {A, C}; then γ ∪ id or γ ∪ (x y) is an isomorphism H → G. The second case uses
that the pair xy is unordered. (b) Cor N1 gives H ≅ G(bC, C, ε); the degree-square identity
of Claim 5 gives |bC ∩ C| = |A ∩ C|; (Sep) gives h, and h ∪ id is an isomorphism. (c) For
B = gC with |B ∩ C| = |A ∩ C| the same identity reads 2Σ_W deg_G·(1_B − 1_A) + |A Δ B| = 0.
If deg_G is Γ-invariant then Σ_B deg_G = Σ_C deg_G = Σ_A deg_G (A, B ∈ Ω), so B = A. ∎

(Sep) is the hypothesis of r35 Corollary 4b ("g ↦ |C ∩ gC| separates the classes"). What is
added here: the normal form comes from the pointed count and not from a degree gap, so the
statement stands on the checked mechanism of Theorem T; and (c).

(d) *Anchored-profile form.* Under NF the unmarked counts
#{U ⊆ W, |U| = j : G(gC, C, ε)[U ∪ {x, y}] ≅ Q} agree for g = a and g = b, for all j ≤ n − 3 and all
Q (r35 Claim 3; it needs NF and no marking). So (Sep) may be weakened to: every g ∈ Γ with
the same counts as a up to size j lies in SaS ∪ Sa⁻¹S. j = 1 is |gC ∩ C|. j = 2 adds the numbers
of J-edges inside and between the four cells of (gC, C); it separates the one wrong class of
E9, where (Sep) fails (`check_wrong_coset.py`).

**Lean drafts: compile locally (Scratch; not gate-checked; no fidelity review).**
File `lean/Recon/Scratch/<leaf>/r37_profile_sep.lean` (gitignored), archived here as
`r37_profile_sep.lean.txt`. Labelling of the checked Theorem T: u = x, v = y, and the
hypomorph is G(g⁻¹A, C, ε) for an automorphism g of G − u − v.

- `lemma normalForm` (Cor N1 + the count of Claim 5; **the normal form without any degree
  hypothesis**). Hypotheses: n ≥ 3, `Recon.Hypomorphic G H`, u ≠ v, and the second and third
  conjuncts of the frozen statement of Theorem T (κ : G − u ≅ G − v with κ v = u; the pointed
  count), verbatim. Conclusion:

      ∃ (g : G.induce ({u, v}ᶜ) ≃g G.induce ({u, v}ᶜ)) (Φ : Fin n ≃ Fin n),
        (∀ x y, x ≠ u → y ≠ u → (H.Adj (Φ x) (Φ y) ↔ G.Adj x y)) ∧
        (∀ z : ({u, v}ᶜ : Set (Fin n)), H.Adj (Φ u) (Φ z.1) ↔ G.Adj u (g z).1) ∧
        (H.Adj (Φ u) (Φ v) ↔ G.Adj u v) ∧
        {z : ({u, v}ᶜ : Set (Fin n)) | G.Adj v z.1 ∧ G.Adj u (g z).1}.ncard
          = {z : ({u, v}ᶜ : Set (Fin n)) | G.Adj v z.1 ∧ G.Adj u z.1}.ncard

- `def IntClass : Prop` and `theorem intClass : IntClass` (Theorem S(b)): Theorem T's class
  with the last conjunct replaced by

      ∀ g : G.induce ({u, v}ᶜ) ≃g G.induce ({u, v}ᶜ),
        {z : ({u, v}ᶜ : Set (Fin n)) | G.Adj v z.1 ∧ G.Adj u (g z).1}.ncard
          = {z : ({u, v}ᶜ : Set (Fin n)) | G.Adj v z.1 ∧ G.Adj u z.1}.ncard →
        ∃ h : G.induce ({u, v}ᶜ) ≃g G.induce ({u, v}ᶜ),
          (∀ z, G.Adj v (h z).1 ↔ G.Adj v z.1) ∧ (∀ z, G.Adj u (h z).1 ↔ G.Adj u (g z).1)

  In words: every automorphism g of G − u − v with |N(v) ∩ g⁻¹N(u)| = |N(v) ∩ N(u)| has a
  companion automorphism h with h⁻¹N(v) = N(v) and h⁻¹N(u) = g⁻¹N(u).
- `lemma count_of_star`: for an automorphism g of G − u − v the degree-square identity gives
  the intersection count. In Lean this is the identity
  Σ_z 2·deg(z)(c(ψz) − c(z)) + (c(ψz) − c(z))² = 2(Σ_z e(z)c(ψz) − Σ_z e(z)c(z)),
  c = 1_{N(u)}, e = 1_{N(v)}, ψ the extension of g by the identity.

- `def IntClass2 : Prop` and `theorem intClass2 : IntClass2` (Theorem S(b′)): as `IntClass`,
  with the conclusion on h replaced by the disjunction

      ((∀ z, G.Adj v (h z).1 ↔ G.Adj v z.1) ∧ (∀ z, G.Adj u (h z).1 ↔ G.Adj u (g z).1)) ∨
      ((∀ z, G.Adj v (h z).1 ↔ G.Adj u (g z).1) ∧ (∀ z, G.Adj u (h z).1 ↔ G.Adj v z.1))

  `theorem intClass_of_intClass2 : IntClass2 → IntClass`. The gluing steps are the lemmas
  `glue_keep` and `glue_swap` (the latter composes with the transposition of u and v).
- `lemma adj_of_count` and `theorem pointedPairSymmetric_of_intClass : IntClass →
  S_…pointed_pair_symmetric` ((c) in Lean): if g preserves G-degrees and has the intersection
  count, then g preserves adjacency to u, so h = id is a companion. Hence the candidate
  class contains the class of the checked Theorem T, and the candidate statement implies
  the frozen one. For a hole-swapping pair the last conjunct of `IntClass` is (Sep): both
  say that every B ∈ Ω with |B ∩ C| = |A ∩ C| lies in Γ_C·A.
- **The three classes differ as classes of graphs** (`check_classes.py` evaluates the three
  predicates literally at every ordered pair of one explicit graph):
  - TW8 (n = 8): the path 0-1-2-3-4-5 with twins 6, 7 joined to {0, 1, 3}. No pair satisfies
    Theorem T's predicate; (6, 7) satisfies that of `IntClass`. For twins the last conjunct
    of `IntClass` always holds (h = id), so `IntClass` contains every graph with a twin pair
    that has the pointed count.
  - CH11 (n = 11, |Aut G| = 1): J on a_i, b_i, c_i (i mod 3) with edges a_i a_{i+1}, a_i b_i,
    b_i c_i, c_i a_{i+1}, b_i a_{i+1} (Aut(J) cyclic of order 3, rotation r), y joined to
    C = {a_0, b_0}, x joined to rC. x and y are not similar, G − x ≅ G − y, d = 2, and the
    three vertices c_i of degree 2 are R1 witnesses. |good| = 2, |bad| = 0. No pair satisfies
    the predicate of Theorem T or of `IntClass`; (x, y) satisfies that of `IntClass2`. Two
    other choices of C (CH11b, CH11c in the script) behave the same.
  - E10 and E10e are **not** separating: at (1, 8) the predicate of `IntClass` holds and
    that of Theorem T fails, but both graphs satisfy Theorem T's predicate at (3, 6), (4, 5).
  All these graphs have n ≤ 13, so they are inside McKay's range; they separate the
  hypotheses, and are not new reconstructible graphs.

Compile: `cd lean && lake env lean Recon/Scratch/<leaf>/r37_profile_sep.lean`. Output: exit
0, no error, deprecation warnings only, and for `normalForm`, `intClass`, `intClass2` and
`pointedPairSymmetric_of_intClass` "depends on axioms: [propext, Classical.choice,
Quot.sound]". A copy of an earlier version with three proof lines altered failed with five
errors (negative control). The file (630 lines) imports the checked module of Theorem T and
reuses its helpers; in `normalForm` the part up to ψ, `hdeg`, `hsq` is copied from the
checked proof; the rest is new. `adj_of_count` repeats about 80 lines of `count_of_star`
(not factored). It is in Scratch form (`def`, module comment, `#print axioms`), not in the
gate's template.

What is **not** done in Lean: Theorem N under (W1) in general (only the pointed-count case,
Cor N1); Theorems Q, P, R, K; and any statement about the leaf. `IntClass` is a candidate Prop: no fidelity review, no
approval. The brief lists bookkeeping splits of the leaf as a closed route, so whether to
propose `IntClass` is the coordinator's decision. `normalForm` is a lemma, not a step: it is
the reusable part, and any later closing argument for hole-swapping pairs under the pointed
count can start from its conclusion.

### Theorem K (closing by one marked card at which J is card-rigid)

Let m(F) = 2 and (W1). Suppose some z ∈ W has PC(G − z) = Aut(G − z)·{x, y} (for instance z
clean, Claim 6b, when e_0 = 0) and J is card-rigid at z. Then G is reconstructible.

*Paper proof.* H = G(B, C, ε) by Theorem N. G − z ≇ F, so it is matched with H − v, v ∈ W.
By Claim 7 some isomorphism G − z → H − v preserves {x, y}; its restriction J − z → J − v
extends to γ ∈ Γ with γz = v by card-rigidity. r35 Claim 8 gives b ∈ SaS ∪ Sa⁻¹S. ∎

This is r35 Theorem 8′ with the degree gap replaced by (W1) and one marked card. As there,
the repeated card enters only through NF.

### Claim 8 (non-hole-swapping pairs and types)

Let m(F) = 2, e_0 = 0, and let G have type {i, j} (A ∈ Ω_i, C ∈ Ω_j) and H ≅ G(B, C′, ε) type
{k, l} (Claim 5). Let Λ_i be the 2-coloured graph (J, X), X ∈ Ω_i; equivalently the rooted
graph (F, u_i) for the i-th orbit of Y_J.
(a) If every W-card is marked (Claim 6b or 7), then
deck(Λ_i) + deck(Λ_j) = deck(Λ_k) + deck(Λ_l) as multisets of coloured graphs.
(b) If r = 2 and Λ_1, Λ_2 do not have the same coloured deck, then the type is a deck
invariant. In particular a non-hole-swapping G (type {1, 2}) then has only hypomorphs
G(γA, C, ε), γ ∈ Γ, and G(γA, C, ε) ≅ G iff γ ∈ Γ_C Γ_A.
(c) The counts of Claim 1 cannot decide the type: the numbers of pointed pairs of each
pointed type and of 2-cards J are the same for types {1, 2}, {1, 1}, {2, 2}.

*Paper proof.* (a) A marked isomorphism of W-cards carries the unordered pair of coloured
graphs {(J − z, A − z), (J − z, C − z)} to the corresponding pair of H; take the union over z.
(b) With decks D_1 ≠ D_2 the equation D_i + D_j = D_k + D_l forces {i, j} = {k, l}. For type
{1, 2}: C′ ∈ ΓC, so C′ = C after applying Γ, and B ∈ ΓA. A {x, y}-preserving isomorphism to G
is g ∈ Γ with gC = C, gγA = A (the exchange would need A ∈ ΓC). (c) Each count is determined
by the deck (Claim 1a). ∎

So the non-hole-swapping case has a normal form with the double cosets Γ_C \ Γ / Γ_A, behind
one statement about F alone: two non-similar vertices u, y of F with F − u ≅ F − y do not
have the same rooted deck {(F − z; u)}_z, {(F − z; y)}_z.

### Claim 9 (what a pair in R1 that is not covered must look like)

Let (x, y) be a repeated non-twin pair with m(F) = 2. At least one of the following holds, or
else Theorem R applies.
- **(F1) a second copy of J off the pair** (e_0 ≥ 1): u, w ∈ W with G − u − w ≅ J. Then J has
  two vertices u, w and an isomorphism J ≅ (J − u − w) + x + y.
- **(F2) a mate of y in F**: u ∈ 𝒞_F, u not similar to y in F. When e_0 = 0 this is a vertex
  with F − u ≅ F − y, the same F-degree and the same colour degree in F: a pseudo-similar
  partner of y in F. Every non-hole-swapping pair is of this kind (u = a).
- **(F3) a pseudo-hole pair in a card**: w ∈ W and a pair {u, u′} ≠ α{x, y} (α ∈ Aut(G − w))
  in G − w that passes every rule. Then u or u′ is an R1 witness in W with
  deg − [· ~ w] ∈ {d − 1, d}, colour degree D₀ − e_i in the card, and a 2-card with w that is a
  card of F (Claim 6d).

Refinement of (F1): if e_0 ≥ 1 and J* ≇ J for some hypomorph H, then J* = F − u for a vertex
u ∈ V(F) with deg_F(u) ∈ {d − 1, d} and the colour degree of a hole, u not similar to y, and H
has one copy of J fewer and one copy of J* more off its pair than G (Claim 6a and the count
of Theorem N for J and for J*). So in every failure mode an R1 witness appears together
with an isomorphism between two 2-vertex-deleted subgraphs of G at different pairs. Under
the degree gap none of (F1) with J* ≇ J, (F2), (F3) can occur.

A sufficient condition in one line: call G *2-card-rigid at F* if every pair {s, t} whose
2-card is a card of F is the image, under an automorphism of G, of a pair meeting {x, y}.
With m(F) = 2 this gives (U1), (U2) and (G1), hence NF and the marking of every card.
(If G − u − w ≅ G − x − z with {u, w} = α{x, z}, then αx has card F, so αx ∈ {x, y}; this
excludes {u, w} ⊆ W, and for a pair {x, u} with 2-card J it makes u similar to y in F.)
Leaf graphs are never 2-card-rigid as a whole: the first negated clause gives, for every
degree, two pairs with isomorphic 2-cards and different adjacency. Whether such
coincidences reach the cards of F is what (W1), (W2) ask.

In profile terms only (Theorem P): a failing pair has w ∈ W with cd(w) = D₀ + e_i − e_j, that
is, a vertex of degree d − 1, d or d + 1 with the same number of pairs as x in every colour
except at most two.

**Reading in the leaf.** The leaf negates the hypothesis of the checked Theorem T. For a
hole-swapping pair with m(F) = 2 this says (Cor N2): (U1) fails, or (U2) fails, or some
automorphism of J changes a G-degree. So a hole-swapping pair of the leaf with (U1), (U2)
has NF by a checked mechanism, and 1_A + 1_C is not Γ-invariant. Nothing in this notebook
decides whether the leaf contains such pairs, or pairs with a degree gap.

### Side Lemma L (three-letter norm bound; answers part of an open item of round 35)

Let P ∈ ℤ[a, b, c] be non-zero, homogeneous of degree N, with P(a+s, b+s, c+s) = P(a, b, c).
Let p be an odd prime with N ≤ (p − 1)(p − 2) + 2. Then ‖P‖₁ ≥ p^{N/(p−1)}.

*Paper proof.* Q(u, v) := P(0, u, v) is a non-zero binary form of degree N and
P(a, b, c) = Q(b − a, c − a). Let ζ = e^{2πi/p}. The (p − 1)(p − 2) projective points
[ζ^j − 1 : ζ^k − 1], j ≠ k in {1, …, p − 1}, are distinct: equality of two of them gives
ζ^{j+k′} + ζ^{j′} + ζ^k = ζ^{j′+k} + ζ^j + ζ^{k′}; the only linear relation among the p-th roots of
unity is the full sum, so the exponent multisets agree, and j′ = j, k′ = k follows. With
[1 : 0], [0 : 1], [1 : 1] there are (p − 1)(p − 2) + 3 > N points, so Q is non-zero at one of
them: v := P(1, ζ^j, ζ^k) ≠ 0 for some (j, k) ≠ (0, 0). Each of ζ^j − 1, ζ^k − 1 is a multiple
of ζ − 1 in ℤ[ζ], so v = (ζ − 1)^N w with 0 ≠ w ∈ ℤ[ζ], and |Norm(v)| ≥ p^N. The conjugates of v
are values of P on the torus, each at most ‖P‖₁ in modulus. So ‖P‖₁^{p−1} ≥ p^N. ∎

Check: (a − c)(b − c)(a − b), N = 3, p = 3 gives 3^{1.5} ≈ 5.2 ≤ 6.
Use: for the three-letter pair profile (|D|, codegree, common non-neighbours) of r35
Proposition 8, ‖P‖₁ ≤ n(n − 1) with N = n − 2. With p = 5 (N = 14), p = 7 (19 ≤ N ≤ 32),
p = 11 (33 ≤ N ≤ 92), p = 13 (93 ≤ N ≤ 134) and a prime between √N + 2 and 2√N + 6 (Bertrand)
for larger N, the bound exceeds n(n − 1). So the joint (|D|, codegree) profile is a deck invariant for
n = 16 and all n ≥ 21, with no diameter hypothesis. The bound is exp(c·√N·log N), not γ^N; the
exponential question stays open, and for four letters I have no bound (the same evaluation
needs a ternary form not to vanish on a grid, which I could only argue for N ≤ p + 2). The
lemma is not used elsewhere in this notebook.

## 4. Control (three scripts; hand-built graphs, no enumeration)

All four graphs have the reflection i ↦ −i as their only non-trivial automorphism, x = 1,
y = 8, d = 4, ε = 0, m(F) = 2, μ = k = 1, e_0 = 0, |good| = 2, |bad| = 0.

| | E9 | E10 | E10d | E10e |
|---|---|---|---|---|
| n; diam G / complement | 9; 2 / 3 | 10; 2 / 3 | 10; 2 / 2 | 10; 2 / 2 |
| R1 witnesses | 7 | 8 | 5 | 7 |
| walk-triangle rule gives 𝒞_F = {y} (Thm Q) | no | **yes** | yes | **yes** |
| colours; colour-degree gap (Thm P) | 2; fails | 3; fails | 11; **holds** | 3; fails |
| W-pairs with 2-card in deck(F) (G1) | 5 | 2 | 0 | 2 |
| (W2), 2-card + degree + 3-card rules | holds | holds | holds | holds |
| Aut(J) preserves G-degrees (Thm T), pair (1, 8) | no | no | yes | **no** |
| \|Ω\|; (Sep) (Thm S) | 4; fails | 6; holds | 4; holds | 6; **holds** |
| clean z with J card-rigid (Thm K) | 3, 6 | 3, 6, 9 | 7 vertices | 6 vertices |

- E10e (edges in the script) satisfies the brief's diameter clauses, has seven R1 witnesses
  for the pair (1, 8), and at that pair fails the degree gap, the colour-degree gap, (G1) and
  the last conjunct of the checked Theorem T; Theorems N, R, S and K apply at that pair.
- **Correction of an earlier reading (found by `check_classes.py`).** The class of Theorem T
  is existential in the pair. All four control graphs E9-E10e satisfy Theorem T's predicate
  at some other pair ((3, 6) and (4, 5); in E9 also (2, 7); in E10d every reflected pair),
  because the reflection gives four pairs with a card isomorphism. So none of these four
  graphs is outside the checked class; they control the hypotheses at the pair (1, 8) only.
  Graphs outside the checked class and inside the new ones are TW8 and CH11 (Theorem S,
  Lean part): they have no automorphism beyond the one behind the repeated pair, or none.
- Literal predicates at every ordered pair (u, v) with κ (`check_classes.py`): the last
  conjunct of `IntClass` holds at (1, 8) in E10, E10d, E10e and fails in E9; it fails at
  (2, 7) in E10 and E10e (|Aut(G − 2 − 7)| = 8), where Theorem T's last conjunct fails too.
- E9 is covered by Theorem K and not by Theorem S.
- Extension control of Theorem N: for each graph, among all d-subsets N′ of V(F), those for
  which F + N′ has a second card F and s(J, F + N′) = 1 are all of the form G(B, C, ε), B ∈ Ω
  (2, 6, 4, 6 subsets; none outside the normal form).
- `check_wrong_coset.py` (E9, E10e): for every B ∈ Ω outside the class of A, the graph
  G(B, C, ε) has exactly the two cards F in common with G. In E9 the class of
  B = {0, 2, 5, 7} has |B ∩ C| = |A ∩ C| = 3 and is separated by the anchored counts with
  |U| = 2 (Theorem S(d)).
- None of the four graphs was tested for membership in the leaf. E10d is not in it (degrees
  4 and 6 only). n ≤ 10 is inside McKay's range, so these are controls of hypotheses and of
  the normal form, not new reconstructible graphs.

## 5. Sanity tests

**Where symmetric 0/1 adjacency is used.**
1. Theorem N, step 2: deg_H(y*) = d, read from the edge count of the card, and ε* = ε from
   deg_F(ρ(y*)) or from e(J*) = e(J). The two repeated cards hide exactly one pair, {x, y},
   and one number fixes it.
2. Theorem S: the exchange γ ∪ (x y) keeps ε (r35 Claim 2), and the degree-square identity.
3. Claim 2(e): the colour degree splits by adjacency, so it contains the degree.

**Tournaments.** Claim 1 and the swap argument of Cor N1 use no symmetry, so under the
pointed count every hypomorph of a tournament has an anchored pair and is T(B, C, ·) with
B ∈ Γ·C. Step 2 fails at "ε* = ε": every card loses n − 1 arcs, the score of the deleted
vertex is not read from its card, and the arc between x and y is free. This is the freedom
the brief records for Stockmeyer's pairs (the deleted vertex's out-degree changes by one).
Whether his pairs satisfy the pointed count is **UNVERIFIED**. The colour-degree rule fails
earlier (Claim 2e).

**3-uniform hypergraphs.** Claim 1 and the anchored pair survive. In the normal form the bit
ε becomes the set D = {w : xyw is an edge}, invisible in both repeated cards, and the degree
fixes only |D|: n − 2 hidden bits against one equation. The degree rule and the type shadows
Δ also change (a deletion lowers a degree by a codegree). Whether Kocay's pairs have a
repeated card is still **UNVERIFIED** (as in round 35), so this locates the failure of the
method, not of that family.

## 6. Outcome

**Argued on paper, under the stated hypotheses (all sketches):**
1. Theorem N, Cor N1-N3: NF under (W1) with m(F) = 2, in particular under (U1) + (U2), which
   for m(F) = 2 is the pointed count of the checked Theorem T; no degree gap.
2. Theorems Q and P: NF and full marking under the walk-triangle gap (all n ≥ 4, exact pair
   data) or the colour-degree gap (n ≥ 8, diameter clauses); the degree gap implies both.
   Exact gaps cannot hold when a card has an automorphism moving a hole (Theorem Q(d)).
3. Claims 6, 7, Theorem R: under (W1) + (W2) an R1 pair is reduced to the round-35
   marked-deck question, exactly as an R2 pair.
4. Theorems S and K: two reconstructibility statements with no degree gap; S(b) has the
   checked Theorem T as the special case "Aut(J) preserves G-degrees", and S(b)
   itself, and the normal form under the pointed count (`normalForm`), compile locally as a
   Lean draft (`r37_profile_sep.lean`; not checked).
5. Claim 8: a normal form Γ_C \ Γ / Γ_A for non-hole-swapping pairs, behind a rooted-deck
   statement about F.
6. Side Lemma L.

**Answer to the three questions of the task.**
(1) Weakest condition from these tools: (W1) for the repeated cards and (W2) for the others
(Claim 3); (W1) alone gives the normal form. (W1) forces hole-swapping (Claim 4a).
(2) Coverage of R1: R1 only says that the degree rule is not enough. (W1), (W2) hold in
explicit graphs with up to eight R1 witnesses. I cannot say how large the covered part of
R1 is without enumeration. A pair that is not covered has (F1), (F2) or (F3) of Claim 9;
each is an isomorphism between two-vertex-deleted or three-vertex-deleted subgraphs at
different positions.
(3) Remainder: Theorems S, K and Claim 8 close or normalise parts of it.

**Stopping point. Missing statements, none of which I could argue:**
- **MS1 (marked deck; the same as R2).** For B ∈ Ω: equal marked decks of (J; {A, C}) and
  (J; {B, C}) give γ ∈ Γ with γ{A, C} = {B, C}. Open exactly where (Sep) fails and J is
  card-rigid at no marked card.
- **MS2 (mate of y).** If u, y ∈ V(F), F − u ≅ F − y, u not similar to y: the rooted decks of
  (F, u) and (F, y) differ (Claim 8), and the deck of G decides the double coset in
  Γ_C \ Γ / Γ_A. Without marking, nothing here separates the types.
- **MS3 (second copy of J).** If e_0 ≥ 1, show that some F-pair of H still has 2-card J, or
  describe H when J* ≇ J. Claim 6(a) gives only [J] + T(E_H) = [J*] + T(E_G).
- **MS4 (pseudo-hole pair).** Exclude (F3), or use a card map that moves the marking.

MS1 and MS2 are instances of coloured or rooted reconstruction on n − 2 or n − 1 vertices;
round 36 found that such statements follow from the reconstruction conjecture and are not
shortcuts. For MS2 the link is direct: if (F, u) and (F, y) have the same rooted deck and
F − u ≅ F − y, then F with a new end vertex at u and F with a new end vertex at y have the same
deck (the three kinds of cards match), and when F has minimum degree ≥ 2 they are isomorphic
iff u is similar to y. So MS2 is the reconstruction conjecture for these n-vertex graphs with one
end vertex. (Harary and Palmer, *On similar points of a graph*, J. Math. Mech. 15 (1966)
623-630, is the source of pseudo-similarity cited in the r35 digest, A5; that it arose from
this end-vertex situation is my recollection: **UNVERIFIED**, not opened.)

So this line does not give "every H with the deck of G is isomorphic to G" for R1. It removes the degree gap from the normal form and from two closing statements, and
states what is left.

## 7. Continuation

1. **Lean, if the coordinator wants an increment:** `normalForm`, `IntClass` and `IntClass2`
   compile locally (Theorem S). `IntClass2` is the one to propose: it implies the other two
   statements and covers non-similar repeated pairs (CH11).
   To submit it, it needs a proposal with fidelity reviews and approval (root) or a place in
   a reduction (child), and the file in the gate's template. It is a bookkeeping split of
   the leaf, which the brief lists as closed; it is recorded because it is the cheapest
   formal handoff and because Cor N1 shows that the normal form itself is already in the
   checked library. A sharper version would replace the count by the anchored counts with
   |U| = 2 (Theorem S(d)); next missing Lean lemma: for B = g⁻¹N(u), the number of induced
   copies of each 4-vertex graph through u and v is the same in G and in a hypomorph of
   normal form (Kelly's lemma for k = 4 is in the checked library per the BS4 statement;
   not looked up).
2. **(F3):** in the four controls every wrong candidate pair was an automorphic image of
   {x, y} in its card. A statement to try: under (W1), a pair of PC(G − w) outside
   Aut(G − w)·{x, y} gives a second pair {x′, y′} of G with G − x′ ≅ G − y′ (so m > 2 for some
   card type), or a mate as in (F2) one level down.
3. **MS2 for trees and for the Kirkpatrick-Klawe-Corneil shift pattern** (r35 digest A4),
   where pseudo-similar pairs are classified; the descent line of this round is the natural
   place.
4. **Four-letter norm bound:** a degree bound for ternary forms vanishing on the cone over
   {ζ^j − 1}³ would extend Side Lemma L to the ordered profile and remove the diameter
   hypothesis from r35 Theorem 10 for large n.
