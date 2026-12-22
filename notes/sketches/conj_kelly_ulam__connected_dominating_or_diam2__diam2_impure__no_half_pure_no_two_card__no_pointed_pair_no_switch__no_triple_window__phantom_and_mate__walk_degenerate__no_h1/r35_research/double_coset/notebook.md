# r35b line C: double-coset detection in the hole-swapping case

Status: **sketch**. Nothing here is checked, nothing was formalised, and no part of the frozen
leaf is closed. "Paper argument" below means an argument written out in full in this file and
not reviewed by anyone else. Two explicit hand-built graphs were computed as controls
(`check_schur_c6.py`, `check_shrikhande.py` in this directory); no enumeration or sampling.

## 1. What I read

Read in full for this line (repository files):
- `r35_plan/research_brief.md`, `deep/ideas/r35/{triage.md,i3.md,i4.md}`, and the compiled
  drafts `ideas_r35_3.lean.txt`, `ideas_r35_4.lean.txt` (normal form, `iso_fix`, `iso_flip`,
  `SmallOrbitGluing`, the C4 two-pendant screen).
- `notes/literature/r35_repeated_card_sources.md` (the digest): A1 Kocay 1984b Thm 3.1 and
  Example 4.1; A4 Kirkpatrick–Klawe–Corneil Prop 3.1; A7 Lauri 1993 (secondary); B1 Kocay
  1984a Lemma 1.5, Thms 2.3, 3.1; C1 ACKR; the Stockmeyer section.
- `notes/literature/card_maps_beyond_counts.md` §1.1, §2.1, §2.2 (Kocay 1984a; Stockmeyer;
  Kocay's 3-graphs as read through Cooper–Okur).
- `notes/literature/algebraic_methods.md` A3 and the table at lines 433–440 (Tutte 1979).

Literature statements used, with the reading level they have in this repository:
- **T1 (Tutte 1979, "All the king's horses").** The characteristic polynomial of a graph on
  n ≥ 3 vertices is determined by its deck. Repository level: statement read in Thatte 2005
  Cor 5.2 [V-text]; Tutte's own text not read. Used in Claim 5.
- **T2 (Tutte 1979).** The number of perfect matchings is determined by the deck. Repository
  level: secondary [V-sec]. Used in Claim 6 for the top coefficient only.
- **K (Kelly's lemma)** for subgraphs on fewer than n vertices, and the degree sequence.
  Standard; the degree sequence and edge count are checked steps on `main`.
- Kocay 1984a Lemma 1.5 is used only as the model for Claim 8; nothing is imported from it.
- **UNVERIFIED, not used in any argument:** Weinstein, *Reconstructing colored graphs*,
  Pacific J. Math. 57 (1975) (metadata and a truncated excerpt only, via a web search on
  2026-12-22; the claimed equivalence of coloured and uncoloured reconstruction was not read);
  Lauri 1993's dichotomy (secondary, via the digest); whether Stockmeyer's pairs are
  hole-swapping.

I did not open Kocay 1982, Kocay 1988, Godsil–Kocay 1982 or Lauri–Scapellato ch. 5.

## 2. The argument

### 2.0 Setting and notation

J is a finite graph on W, |W| = n − 2, Γ = Aut(J), acting on subsets of W. Fix C ⊆ W, put
d = |C|, Ω = Γ·C, S = Γ_C. For A′, C′ ⊆ W and ε ∈ {0,1}, G(A′, C′, ε) is the graph on
W ⊔ {x, y} that induces J on W, has N(x) ∩ W = A′, N(y) ∩ W = C′, and has the edge xy iff
ε = 1. ε is fixed throughout and usually dropped.

**Normal form (NF).** G = G(A, C), H = G(B, C) with A = aC, B = bC, a, b ∈ Γ. So
G − x = H − x = F := J + y(C), and G − y ≅ F ≅ H − y by a and b extended with x ↦ y.

1_X ∈ ℝ^W is the indicator of X, A_J the adjacency matrix of J, P_g the permutation matrix
of g ∈ Γ (P_g 1_X = 1_{gX}, P_g A_J = A_J P_g).

### Claim 1 (what hole-swapping is; the dichotomy on the G side)

Let G be any graph, x ≠ y, J = G − x − y, A = N(x) − y, C = N(y) − x.
(a) There is an isomorphism θ : G − x → G − y with θ(y) = x iff A ∈ Aut(J)·C.
(b) Let θ : G − x → G − y be any isomorphism and a_θ = θ⁻¹(x). If a_θ ≠ y, then a_θ and y are
removal-similar in the card G − x. A hole-swapping map exists iff a_θ = y or a_θ and y are
similar in G − x. Otherwise a_θ, y is a pseudo-similar pair of the card G − x.

*Paper proof.* (a) If θ(y) = x, then θ|_W ∈ Aut(J) and θ(C) = θ(N_{G−x}(y)) = N_{G−y}(x) = A.
Conversely extend α ∈ Aut(J), αC = A, by y ↦ x. (b) θ restricts to an isomorphism
(G − x) − a_θ → (G − y) − x = (G − x) − y. Every isomorphism G − x → G − y is θ∘s with
s ∈ Aut(G − x), and (θ s)(y) = x iff s(y) = a_θ. ∎

*Use.* (b) is the exact answer to "how much is covered" on the G side (§2.9). It matches the
secondary description of Lauri 1993 in the digest (A7); I have not read that paper.

### Claim 2 (classification; the symmetric-adjacency step)

For A′, C′, A″, C″ ⊆ W there is an isomorphism G(A′, C′) → G(A″, C″) that maps {x, y} to
{x, y} iff some γ ∈ Γ has (γA′, γC′) = (A″, C″) or (γA′, γC′) = (C″, A″). Hence, for
a, b ∈ Γ, G(aC, C) and G(bC, C) are isomorphic by a map preserving {x, y} iff
b ∈ SaS ∪ Sa⁻¹S.

*Paper proof.* Such an isomorphism ψ restricts to γ ∈ Γ on W. If ψ fixes x and y, then
γA′ = A″ and γC′ = C″. If ψ exchanges them, then γA′ = N(ψx) ∩ W = C″ and γC′ = A″. Conversely
γ ∪ id or γ ∪ (x y) is an isomorphism; **the second case uses that the pair xy is unordered**,
so that ε is unchanged by the exchange (this is `iso_flip` of i4). Finally
(γaC, γC) = (bC, C) iff γ ∈ S and γa ∈ bS, i.e. b ∈ SaS; and (γaC, γC) = (C, bC) iff γa ∈ S
and γ ∈ bS, i.e. b ∈ Sa⁻¹S. ∎

*Tournaments.* With out-neighbourhoods and an arc x → y, the exchange sends T(aC, C, x→y) to
T(C, aC, y→x). So the classes SaS and Sa⁻¹S give two tournaments that agree off the arc xy
and are **not** identified. This is the shape of Stockmeyer's pair in the digest ("an
isomorphism except on the single pair {1, 1+p/2}"). Whether his antipodal pairs satisfy
A ∈ Γ·C is UNVERIFIED. For graphs the Stockmeyer twist has no room at the pair xy: Claim 2
identifies the two classes and the edge count fixes ε.

*3-uniform hypergraphs.* The bit ε is replaced by the set D = {w ∈ W : xyw is an edge}, and
A, C by link graphs on W. D is invisible in both repeated cards, and the edge count fixes
only |D|. Claim 2's classification then has an extra parameter with 2^{|W|} values.

*Caveat on "the double coset of G".* An isomorphism G(aC, C) → G(bC, C) may move {x, y}. If
b ∉ SaS ∪ Sa⁻¹S it must do so, and then G(aC, C) has a second pair {x′, y′}, outside the
Aut-orbit of {x, y}, with normal-form data (J, C, b). So the symmetrised double coset is an isomorphism invariant of G only when
{x, y} is recognisable (for example under the degree gap of Claim 7). In general the right
question is whether the deck determines the class of b under the relation
"G(aC, C) ≅ G(bC, C)". I did not construct a graph with two such descriptions.

### Claim 3 (what the remaining cards say: pair-anchored Kelly counts)

Assume NF. Then deck(G) = deck(H) iff the multisets {G − z : z ∈ W} and {H − z : z ∈ W} of
isomorphism classes are equal. In that case, for every graph Q on at most n − 1 vertices,

  #{U ⊆ W : G[U ∪ {x, y}] ≅ Q} = #{U ⊆ W : H[U ∪ {x, y}] ≅ Q}.

*Paper proof.* Both decks contain F twice (at x and y) plus the W-cards; cancel. For the
counts, let s(Q, ·) count induced copies. Kelly gives s(Q, G) = s(Q, H). Copies avoiding x
lie in G − x = H − x. Copies containing x and avoiding y number s(Q, G − y) − s(Q, J), and
G − y ≅ H − y. The rest contain both x and y. ∎

The deck enters here and only here. The cards are **unmarked**: G[U ∪ {x, y}] does not show
which two vertices are x and y.

### Claim 4 (first invariant; non-twinness transfers; small orbits)

Assume NF, n ≥ 4, deck(G) = deck(H). Then |A ∩ C| = |B ∩ C|. In particular B = C iff A = C:
inside NF a hypomorph of a non-twin pair is a non-twin pair.

*Paper proof.* Take |U| = 1 in Claim 3. G[{x, y, u}] has ε + [u ∈ A] + [u ∈ C] edges, and a
graph on 3 vertices is determined by its edge count. So #{u : u ∈ A ∩ C} agrees. If B = C
then |A ∩ C| = d = |A|, so A = C. ∎

**Corollary 4a.** If Γ has only one symmetrised orbital on Ω off the diagonal (for example
|Ω| ≤ 3, or Γ 2-homogeneous on Ω), then NF and deck(G) = deck(H) give G ≅ H. This is i4's
`SmallOrbitGluing` for hypomorphs, with its hypothesis "x, y non-twin in K" removed.
**Corollary 4b.** The same holds whenever g ↦ |C ∩ gC| separates the classes SgS ∪ Sg⁻¹S.

Symmetric adjacency: none needed beyond Claim 2. Tournament analogue: 3-vertex types are
"transitive or cyclic", a weaker count. This claim alone is not graph-specific; it is short
because the orbit is small, not because of a mechanism.

### Claim 5 (spectral shadow of the double coset)

Assume NF and φ(G) = φ(H) (characteristic polynomials; true for hypomorphs by T1). Then for
every ℓ ≥ 0

  ⟨1_A, A_J^ℓ 1_C⟩ = ⟨1_B, A_J^ℓ 1_C⟩,

i.e. the number of walks of length ℓ in J from A to C equals that from B to C. Equivalently
1_A − 1_B ⟂ ℝ[A_J]·1_C; equivalently ⟨P_μ1_C, P_a P_μ1_C⟩ = ⟨P_μ1_C, P_b P_μ1_C⟩ for every
eigenvalue μ of A_J with spectral projection P_μ.

*Paper proof.* Order the vertices x, y, W. With R = (λ − A_J)⁻¹ = Σ_ℓ A_J^ℓ λ^{−ℓ−1}, the
Schur complement of the W-block of λ − A_G is

  M = [[λ − r_A, −ε − q], [−ε − q, λ − r_C]],  r_X = 1_Xᵀ R 1_X,  q = q_{A,C} = 1_Aᵀ R 1_C.

Since 1_A = P_a 1_C and P_a commutes with R, r_A = r_C =: r. So
φ(G) = φ(J)·((λ − r)² − (ε + q_{A,C})²), and likewise for H with q_{B,C}. Hence
(ε + q_{A,C})² = (ε + q_{B,C})² in the field ℝ((λ⁻¹)), so ε + q_{A,C} = ±(ε + q_{B,C}). Both
series have non-negative coefficients; with the sign −, their sum is zero, so both vanish and
are equal anyway. Compare coefficients of λ^{−ℓ−1}. ∎

**Where symmetric adjacency enters.** (i) The two off-diagonal entries of M are equal, so the
determinant contains a perfect square, and non-negativity selects the root. For a digraph M
has entries q_{xy} ≠ q_{yx} and φ gives only the product. (ii) T1 itself: the characteristic
polynomial is not deck-determined for tournaments or for 3-uniform hypergraphs
(`algebraic_methods.md` A3 and its table, citing Cooper–Okur for Kocay's 3-graphs). So
Claim 5 fails in both control settings, at a named step.

**Hecke-algebra reading.** s_ℓ(g) := ⟨1_C, A_J^ℓ P_g 1_C⟩ is an S-bi-invariant function on Γ
with s_ℓ(g⁻¹) = s_ℓ(g). The functions ψ_μ(g) = ⟨v_μ, P_g v_μ⟩, v_μ = P_μ1_C, span the same
space; each is a positive-definite diagonal matrix coefficient of an S-fixed vector. If
(Γ, S) is a Gelfand pair with zonal spherical functions ω_i, then ψ_μ = Σ_i w_{μ,i} ω_i with
w_{μ,i} = |P_μ P_i 1_C|² (P_i the isotypic projection). The deck therefore fixes
Σ_i w_{μ,i} (ω_i(a) − ω_i(b)) = 0 for all μ.

**Corollary 5a (simple walk spectrum).** If every eigenvalue μ of A_J with P_μ1_C ≠ 0 is
simple, then NF and φ(G) = φ(H) give B = A, so H = G. *Proof.* On a simple real eigenspace
each g ∈ Γ acts as χ_μ(g) = ±1. Claim 5 gives χ_μ(a) = χ_μ(b) on the support, and
1_A = Σ_μ χ_μ(a) P_μ1_C = 1_B. ∎ (Here a²C = C, so x and y are similar anyway.)

**Corollary 5b (shadow criterion).** If the functions s_ℓ, ℓ ≥ 0, separate the classes
SgS ∪ Sg⁻¹S, then NF and deck equality give G ≅ H. For a Gelfand pair this holds when the
weight matrix (w_{μ,i}), with i running over spherical representations up to duality, has
full column rank.

**Remark 5c.** The complement, and Tutte's two-variable polynomial of A_J + t·(complement), add
nothing to Claim 5: every word in A_J and the all-ones matrix containing an all-ones factor
splits as a product of terms 1_Xᵀ A_J^k 𝟏, which are constant on Ω.

Control: `check_schur_c6.py` confirms the factorisation on J = C6, C = {0,1}, A = {2,3}, ε = 1.

### Claim 6 (matching shadow)

Assume NF and deck(G) = deck(H). Let m_k count k-matchings. Then for every k ≥ 0

  Σ_{u∈A, v∈C, u≠v} m_k(J − u − v) = Σ_{u∈B, v∈C, u≠v} m_k(J − u − v).

*Paper proof.* Split the j-matchings of G(A, C) by the edges at x and y:
m_j(G) = m_j(J) + Σ_{u∈A} m_{j−1}(J − u) + Σ_{v∈C} m_{j−1}(J − v) + ε·m_{j−1}(J) +
Σ_{u∈A, v∈C, u≠v} m_{j−2}(J − u − v). The second sum is constant on Ω, because
m(J − γu) = m(J − u). m_j(G) = m_j(H) by Kelly when 2j < n and by T2 when 2j = n. ∎

The matrix P_k[u, v] = m_k(J − u − v) (zero diagonal) commutes with Γ but is in general not a
polynomial in A_J. Control (`check_schur_c6.py`) confirms the splitting on the C6 example.

### Example E (the spectral shadow is strictly coarser than the double coset)

J = Shrikhande graph = Cay(ℤ4², {±(1,0), ±(0,1), ±(1,1)}), C = {(0,0)}, ε = 0,
A = {(2,0)}, B = {(1,2)}. Both are non-neighbours of (0,0), so A, B ∈ Ω = all singletons.
- The common neighbours of (0,0) and (2,0) are (1,0), (3,0), non-adjacent; those of (0,0) and
  (1,2) are (0,1), (1,1), adjacent. So no automorphism of J maps {(0,0),(2,0)} to
  {(0,0),(1,2)}: two different symmetrised double cosets (both self-paired, by u ↦ v − u).
- J is strongly regular (16,6,2,2), so A_J^ℓ ∈ span{I, A_J, 𝟙} and
  (A_J^ℓ)[(0,0),(2,0)] = (A_J^ℓ)[(0,0),(1,2)] for all ℓ. Claim 5's invariants agree and
  G = G(A, C), H = G(B, C) are cospectral.
- `check_shrikhande.py`: walk counts agree, spectra agree, perfect matchings 272 against 280.
  272 = m_7(J − (0,0) − (2,0)) and 280 = m_7(J − (0,0) − (1,2)), since the pendant edges are
  forced. So Claim 6 separates this pair, and G, H are not hypomorphic (given T2; also by
  Theorem 8′, whose hypotheses hold: δ = 1, the other degrees are 6 and 7, J is regular).

Meaning: the Tutte spectral data see only the image of ℝ[A_J] in the Hecke algebra of (Γ, S).
The orbital algebra End_Γ(ℂW) has dimension 4 here and ℝ[A_J] has dimension 3.

### Claim 7 (degree gap forces the normal form and marks the cards)

Let G have x ≠ y and a hole-swapping map (Claim 1a), δ = deg x = deg y, and assume the
**degree gap**: no vertex w ∉ {x, y} has deg_G(w) ∈ {δ − 1, δ, δ + 1}. Let H be any graph with
deck(H) = deck(G). Then:
(a) H ≅ G(B, C, ε) for some B ∈ Ω (H is in NF, with the same J, C, ε);
(b) for z, v ∈ W, every isomorphism G − z → G(B, C) − v maps {x, y} to {x, y};
(c) every isomorphism G(A, C) → G(B, C) maps {x, y} to {x, y}.

*Paper proof.* H has the degree sequence of G, so exactly two vertices x′, y′ of degree δ and
none of degree δ ± 1 elsewhere. A card has |E| − δ edges exactly at these vertices, in G and in
H, so H − x′ ≅ F ≅ H − y′. Let ρ : H − x′ → F. In H − x′ the only vertex with degree in
{δ − 1, δ} is y′ (the others have deg_H(w) − [w ~ x′]); in F it is y. So ρ(y′) = y and the bit
x′y′ equals ε. Transport H by ρ ∪ (x′ ↦ x): now H − x = F, H − x − y = J, and
H − y = J + x(B) with B := N_H(x) − y. Let ψ : H − y → F. By the same degree argument
ψ(x) = y, so ψ|_W ∈ Γ and ψ(B) = C. This is (a). (b) and (c): in G − z, in H − v and in G, H
the vertices of degree in {δ − 1, δ} are exactly x and y. ∎

**Remark 7d.** Under the degree gap, G − x ≅ G − y alone gives hole-swapping: in G − x the only
vertex of degree in {δ − 1, δ} is y, in G − y it is x, so every card map sends y to x. The
proof of (a) did not use A ∈ Ω.

**The symmetric-adjacency and deck step.** "The card at v has |E| − deg v edges." For
tournaments every card loses n − 1 arcs, so the score of the deleted vertex is not read from
the card; the digest's Stockmeyer reading (out-degree of the hole differs by one) is exactly
a failure of this step. For 3-graphs the step holds; they escape at Claim 8.

**Consequence (exact reduction in the gap class).** Under the degree gap, G is
reconstructible iff for every B ∈ Ω: if the multisets of isomorphism classes of the marked
cards (J − z; {A − z, C − z}), z ∈ W, and (J − z; {B − z, C − z}), z ∈ W, are equal, then some
γ ∈ Γ maps {A, C} to {B, C}. (An isomorphism of marked cards is a graph isomorphism
J − z → J − v carrying the unordered pair of subsets to the unordered pair.)

### Claim 8 (Kocay-type detection: a card map that extends)

Assume NF. Suppose that for some z, v ∈ W there is an isomorphism θ : G − z → H − v with
θ{x, y} = {x, y} whose restriction to W − z is the restriction of some γ ∈ Γ with γz = v. Then
b ∈ SaS ∪ Sa⁻¹S and G ≅ H.

*Paper proof.* If θ fixes x and y, then γ(A − z) = B − v and γ(C − z) = C − v. Since
|A| = |B| = d, z ∈ A iff |A − z| = d − 1 iff v ∈ B, so γA = B; likewise γC = C. If θ exchanges
x and y, then γ(A − z) = C − v and γ(C − z) = B − v, and the same count gives γA = C, γC = B.
Apply Claim 2. ∎

**Theorem 8′ (paper argument; exact hypotheses).** Let G be a graph on n ≥ 4 vertices with
x ≠ y such that (i) G − x ≅ G − y (hole-swapping then follows, Remark 7d); (ii) no other vertex has degree
in {deg x − 1, deg x, deg x + 1}; (iii) J = G − x − y has a vertex z at which J is *card-rigid*:
every isomorphism J − z → J − v, v ∈ V(J), is the restriction of an automorphism of J. Then
every graph with the deck of G is isomorphic to G. (iii) holds at every z when J is regular,
since N_J(z) is then the set of vertices of J − z of degree r − 1.

*Paper proof.* By Claim 7(a) a hypomorph is G(B, C). The card G − z has |E| − deg z edges and
deg z ≠ δ, so it is matched with a card H − v, v ∈ W. By Claim 7(b) the card map preserves
{x, y}; by (iii) its W-part extends. Apply Claim 8. ∎

This is the analogue of Kocay 1984a Lemma 1.5: the hole's neighbourhood is recognisable in
the card, so the card map extends. The class is small. It contains Example E.

**Where 3-uniform hypergraphs escape.** The step "z ∈ A iff |A − z| = d − 1". For a graph the
card at z loses one bit of N(x), and the degree restores it. For a 3-graph the card at z
loses the whole neighbourhood of z in the link of x, and the degree restores only its size.
The extension problem reappears one level down, in the link, which is where Kocay's pairs
differ (a matching of four classes flipped in the link of the apex, `card_maps…` §2.2).

### Claim 9 (restriction to point stabilisers loses nothing; where the loss is)

Three decks of the pair (A, C), in decreasing strength:
- **D1, Γ-labelled:** for z ∈ W, the Γ-orbit of (z, {A − z, C − z}).
- **D2, marked:** for z ∈ W, the class of (J − z; {A − z, C − z}) under Iso(J − z, J − v).
- **D3, true:** for z ∈ W, the isomorphism class of the graph G − z.

(a) One element of D1 determines the symmetrised double coset (this is Claim 8 with γ ∈ Γ).
In Mackey terms the Γ_z-orbits on the orbital of (C, aC) are the double cosets
Γ_z \ Γ / (S ∩ aSa⁻¹); each lies inside one orbital, so restriction to Γ_z forgets nothing.
(b) D2 = D1 at z iff J is card-rigid at z. (c) D3 = D2 under the degree gap (Claim 7).

So no property of the pair (Γ, S) alone can decide detection: the Mackey formula, the
restriction of ℂΩ to Γ_z and the Hecke algebra describe D1, where detection is trivial. The
information is lost in two places outside the group: isomorphisms J − z → J − v that are not
restrictions of automorphisms of J, and card maps of G that move the pair {x, y}. Both are
partial automorphisms in Kocay's sense, of J and of G.

**Kocay's edge-orbit criterion, transposed.** Let Y be J with one new vertex x_{A′} joined to
A′ for each A′ ∈ Ω. Then Γ ≤ Aut(Y), G = Y[W ∪ {x_A, x_C}], H = Y[W ∪ {x_B, x_C}] (up to ε), and
G ≅ H when the pairs {x_A, x_C}, {x_B, x_C} lie in one Γ-orbit: this is Claim 2. Kocay's
Thms 2.3/3.1 use only the group generated by the repeated-card map. Here that is ⟨a⟩, and
{C, a^j C} lies in the ⟨a⟩-orbit of {C, aC} only for j ≡ ±1 modulo the orbit length. His
theorem draws its strength from Lemma 1.5, which is what Claim 8 reproduces.

### Claim 10 (the structure a non-detected pair needs)

Suppose NF, b ∉ SaS ∪ Sa⁻¹S, and deck(G(aC, C)) = deck(G(bC, C)). Then all of:
- N1. 0 ≤ |C ∩ aC| = |C ∩ bC| < d (Claim 4), and Γ has at least two symmetrised orbitals on Ω
  off the diagonal with this intersection number.
- N2. 1_{aC} − 1_{bC} ⟂ ℝ[A_J]·1_C (Claim 5). Some eigenvalue in the walk support of C is
  multiple (Cor 5a), and the shadow does not separate (Cor 5b).
- N3. The matching sums of Claim 6 agree for all k.
- N4. For every z ∈ W and every card map θ : G − z → H − v: either θ moves {x, y}, or its
  W-part is an isomorphism J − z → J − v mapping {A − z, C − z} to {B − v, C − v} that is **not**
  the restriction of an automorphism of J (Claim 8).
- N5. Under the degree gap the first alternative of N4 is excluded. So J is card-rigid at no
  vertex: for every z there is v and φ_z : J − z → J − v with φ_z N_J(z) ≠ N_J(v). The
  coloured graphs (J; {A, C}) and (J; {B, C}) are then hypomorphic and non-isomorphic.

If moreover G(aC, C) ≇ G(bC, C), the pair is a counterexample to the reconstruction
conjecture. So no such structure can be built by hand on n ≤ 13 vertices (McKay), and I did
not build one. What can be said is why the deck would not see the difference: by Claim 9 every
card sees the pair (A, C) only modulo Iso(J − z, J − v), and N5 says these sets are strictly
larger than the restrictions of Γ at every z.

### 2.9 How much of the repeated-card problem the hole-swapping case covers

**On the G side (Claim 1b).** A repeated non-twin pair (x, y) with card map θ is hole-swapping
iff θ⁻¹(x) and y are equal or similar in G − x. Otherwise the card G − x contains the
pseudo-similar pair (θ⁻¹(x), y), with card map θ restricted. Iterating along Kocay's open
orbit y → θy → … → x of length l (digest A1), after at most l − 1 deletions one reaches an
induced subgraph in which the pair is hole-swapping. So the hole-swapping case is the base of
a descent, l = 1. For trees, Kirkpatrick–Klawe–Corneil Prop 3.1 (digest A4) gives the shift
pattern ⟨X_1..X_{s−1}⟩ ≅ ⟨X_2..X_s⟩ along a path, which is the non-swapping pattern; whether
a pseudo-similar pair of a tree can be hole-swapping I did not settle. Hole-swapping pairs
that are not similar by an exchanging automorphism need a non-self-paired orbital
(SaS ≠ Sa⁻¹S). The descent is about G alone; it carries no information about H.

**On the H side.** NF needs two more facts about H: its second F-card sits at y after the
identification H − x = F, and its card map exchanges the holes (i4's missing hypotheses).
Claim 7 derives both under the degree gap. Without the gap I have no argument, and the descent
above does not help, because it speaks about G only. Non-twinness in H is derived (Claim 4).

**In the general (non-swapping) case** the group Γ is replaced by the set Iso(F − a, F − y) of
partial isomorphisms of F with Aut(F) acting on both sides (i3's form). There is no Hecke
algebra there, and Claims 5 and 6 have no direct analogue because r_A = r_C used A ∈ Γ·C.

**Frozen leaf.** No hypothesis of the leaf was used, and nothing here says whether the leaf
admits hole-swapping pairs, or pairs with a degree gap.

## 3. Outcome

**Form 3: a precise stopping point, with partial theorems on the way.**

The question "do the cards G − z detect the double coset up to inversion" has no
group-theoretic answer in general. Under the degree gap it is *equivalent* to reconstructing
the pair-coloured graph (J; {A, C}) from its marked deck within colourings from Ω (Claim 7),
which is the reconstruction conjecture for that class of graphs. Detection in the Γ-labelled
model is trivial (Claim 9a).

Strongest claims argued on paper, with exact hypotheses:
1. **Claim 5.** NF and equal characteristic polynomials (hence NF and equal decks, by Tutte)
   give ⟨1_A, A_J^ℓ 1_C⟩ = ⟨1_B, A_J^ℓ 1_C⟩ for all ℓ. Detection follows when these functions
   separate symmetrised double cosets (Cor 5b), and H = G when the walk support of C has simple
   spectrum (Cor 5a). Graph-specific at two named steps.
2. **Theorem 8′.** Hole-swapping pair, degree gap, J card-rigid at one vertex (for example J
   regular): G is reconstructible. No assumption on H.
3. **Claim 4 / Cor 4a.** In NF, |A ∩ C| is a deck invariant, non-twinness transfers to H, and
   one off-diagonal symmetrised orbital suffices (i4's orbit-3 lemma without its K-side
   non-twin hypothesis).
4. **Claim 7.** The degree gap forces NF on every hypomorph and marks every card.

Coverage: these reach the full problem only in the classes named. In Example E the
invariants of Claim 5 agree on two different symmetrised double cosets (one computed control).

**Missing statement (fully quantified).** For every finite graph J on at least 3 vertices,
every C ⊆ V(J), ε ∈ {0,1} and all A, B ∈ Aut(J)·C with A ≠ C such that G(A, C, ε) has the
degree gap of Claim 7: if there is a bijection π of V(J) and, for each z, a graph isomorphism
φ_z : J − z → J − πz with φ_z{A − z, C − z} = {B − πz, C − πz}, then some γ ∈ Aut(J) has
γ{A, C} = {B, C}. By Claim 7 this is exactly reconstructibility of the graphs with a repeated
card and a degree gap, so it holds for |V(J)| ≤ 11 by McKay's verification and is open
beyond. By Claim 8 it suffices that one φ_z extend to J; by N5 a failure needs J card-rigid
nowhere. The same statement without the gap hypothesis is a restricted coloured-graph
reconstruction statement; I do not know whether it is true. Without the gap the true cards
are unmarked, the hypothesis available is weaker, and I have no route.

## 4. Most promising continuation

1. Enlarge the shadow. Claim 5 and Claim 6 are two instances of one scheme: a Tutte/Kocay
   reconstructible spanning count, split at x and y, yields ⟨1_A, X 1_C⟩ for a Γ-invariant
   matrix X built from J (resolvent, matching matrices; next: Hamiltonian-path, spanning-forest
   and Laplacian-resolvent matrices, each to be checked for reconstructibility first). The
   exact question is whether the span of these X, mapped to the Hecke algebra of (Γ, S),
   contains the symmetrised orbital indicators; Example E is the first test, and Claim 6
   already passes it there.
2. Attack N5 directly: a non-detected pair in the gap class needs a non-extending card map of J
   at every vertex that also respects the two colour classes. Each φ_z is itself an extension
   ambiguity for J, so Kocay's open-orbit analysis (1984b Thm 3.1) applies to J with the
   colours as extra invariants; the aim would be a contradiction with N1–N3 for J regular-like
   or with few non-rigid vertices. Reading Lauri 1993 and Kocay 1988 first is worthwhile, since
   Claim 1b appears to be Lauri's dichotomy.

---

# Part II (after the referee report): the case N5, the shadow image, a primary source

Status unchanged: **sketch**, nothing checked. Controls added in this part: one named graph
(`check_shadow_image_shrikhande.py`) and one hand-built pair (`check_halfswap.py`). No
enumeration.

## 5. Corrections accepted from `referee.md`

1. **Theorem 8′ is not a statement about repeated cards.** Its hypothesis (i) is idle: the
   referee's six-line argument gives the same conclusion from the degree gap and card-rigidity
   alone. It is the recognisable-neighbourhood mechanism. I withdraw it from the list of
   coverage of the repeated-card problem. The same remark applies to Claims 13–14 below; §6.5
   says exactly where the repeated card is used.
2. **Claim 9(b)** is only argued in the direction "card-rigid at z ⇒ D2 = D1 at z". The sentence
   "no property of the pair (Γ, S) alone can decide detection" is a heuristic, not a claim.
   Claim 13 below replaces it by a positive statement.
3. **3-graphs** already escape Claim 7's marking step (a deletion can lower a degree by more
   than 1), not only Claim 8.
4. **Reading levels.** T1 is W. T. Tutte, *All the king's horses. A guide to reconstruction*,
   in J. A. Bondy and U. S. R. Murty (eds.), *Graph Theory and Related Topics*, Academic Press
   1979, 15–33; read only through Thatte 2005 Cor 5.2. "The characteristic polynomial is not
   deck-determined for tournaments" rests on the repository's own n = 5 computation; for
   3-graphs on Cooper–Okur, secondary. The Gelfand weight formula in Claim 5 was stated without
   proof; the referee's two-line argument is the proof.
5. Example E has x, y similar. The referee's Holt-graph instance is the pseudo-similar member.

## 6. Task 1: what "card-rigid at no vertex" (N5) forces, and where the cards do decide

### 6.1 Primary source read in this part

W. L. Kocay, *Graphs, groups and pseudo-similar vertices*, J. Austral. Math. Soc. (Ser. A) 37
(1984) 181–189, doi:10.1017/S1446788700022023. **Read in full** (publisher PDF, text layer,
pp. 181–189). Used:
- Def 2.2 (partial permutation) and §3: the coloured digraph of P and its orbits.
- Thm 3.1 with its proof: iterating p_i from u_0 must reach u_i, "since p_i is one-to-one, and
  only u_i has no image"; exactly one open orbit Ū.
- The paragraph after Thm 3.1: with V′ = V(X) − Ū, p_i|V′ is an automorphism of X[V′].
- Example 4.1: for k = 2 the open orbit is a directed path of length l ≥ 1 from u_0 to u_1; the
  free group is ⟨p⟩ and K = 1; "we must have |V′| ≥ 6 (see [4] or [11])" (those two sources not
  read).
- The remark before §4: P has several open pair-orbits in general, and Problems 3.4, 3.5 would
  need their study.
- Thm 3.3 (the completion Y is infinite as constructed; finite only after adding relators).
Not reached: Thatte 2005 (the arXiv identifier I tried was a different paper), so T1 stays
secondary.

### Claim 11 (card-rigid = unique completion; the star-switch form)

For z ∈ W let 𝒩_z = {N ⊆ W − z : (J − z) + z(N) ≅ J}. Then J is card-rigid at z iff
𝒩_z = {N_J(z)}. So N5 says: **every card of J has at least two completions to a copy of J.**

*Paper proof.* (⇐) For an isomorphism φ : J − z → J − v put N = φ⁻¹(N_J(v)). Then φ ∪ (z ↦ v) is
an isomorphism (J − z) + z(N) → J, so N ∈ 𝒩_z, N = N_J(z), and φ extends. (⇒) For N ∈ 𝒩_z let
ψ : (J − z) + z(N) → J and v = ψ(z). ψ|_{W−z} is an isomorphism J − z → J − v; by rigidity it
maps N_J(z) to N_J(v) = ψ(N). So N = N_J(z). ∎

Examples of graphs that are card-rigid nowhere: the path P_m, m ≥ 4, and any disjoint union of
copies of it (deleting a vertex frees a reflection of a sub-path that moves the attachment
set). Regular graphs are card-rigid everywhere.

### Claim 12 (shape of one non-extending card map; Kocay's open orbit inside J)

Let φ : J − z → J − v be an isomorphism and φ̂ = φ ∪ (z ↦ v) ∈ Sym(W).
(a) φ̂ preserves adjacency on every pair avoiding z, and φ extends to Aut(J) iff
φ̂(N_J(z)) = N_J(v). So φ̂ carries J to "J with the star of v re-attached".
(b) If v ≠ z, let v = w_0 → w_1 → … → w_l = z be the φ-path (Kocay's open orbit; it exists by the
argument of his Thm 3.1, which does not use non-similarity). Put V′ = W − {w_0, …, w_l},
p = φ|V′ and D = N_J(v) ∩ V′. Then p ∈ Aut(J[V′]), N_J(w_i) ∩ V′ = p^i D, and w_i ~ w_j depends
only on |i − j|, through a set t ⊆ {1, …, l}. φ extends iff p^{l+1}D = D and t = l + 1 − t.
(c) In a non-detected pair in the degree-gap class (N5), for every z ∈ W the map φ̂_z of the
card map at z satisfies φ̂_z{A, C} = {B, C} and φ̂_z ∉ Γ. If φ̂_z C = C, then C is a union of
φ̂_z-cycles: it contains the whole open orbit of φ_z or avoids it, and C ∩ V′ is p-invariant.

*Paper proof.* (a) is the definition. (b) φ maps the pair (w_i, w_j) to (w_{i+1}, w_{j+1}) for
i, j < l, and (w_i, u) to (w_{i+1}, pu) for u ∈ V′; φ(V′) = V′ because the path contains the
only vertex with no image and the only one that is no image. Extension by z ↦ v needs
adjacency of (w_l, u) and (w_0, pu) to agree, i.e. p^{l+1}D = D, and of (w_l, w_i) and
(w_0, w_{i+1}), i.e. l − i ∈ t iff i + 1 ∈ t. (c) is the size count in the proof of Claim 8,
applied without the extension hypothesis: z ∈ A iff πz ∈ φ̂_z A. ∎

So N5 says that J, seen from **every** vertex, is either a truncated cyclic structure of the
Godsil–Kocay kind with a mismatch at the gap (p^{l+1}D ≠ D or t not symmetric), or has a card
with a new automorphism (the case v = z). In a non-detected pair these |W| near-automorphisms
all lie in the set {τ ∈ Sym(W) : τ{A, C} = {B, C}} and none is in Γ. I could not turn this into
a contradiction: for z ≠ w the composite φ̂_w⁻¹φ̂_z stabilises {A, C} and preserves J off two
stars, which is the general "many partial automorphisms" picture of any counterexample.

### Claim 13 (the cards give the Γ-labelled data on homogeneously embedded sets)

Call U ⊊ W *homogeneously embedded* (h.e.) if every graph isomorphism J[U] → J[U′], U′ ⊆ W, is
the restriction of an element of Γ. Let (J; {A, C}) and (J; {B, C′}) have equal marked decks
(as in Claim 7's consequence; A, B, C, C′ arbitrary subsets). Then for every h.e. U and all
P, R ⊆ U,

  #{γ ∈ Γ : {γA ∩ U, γC ∩ U} = {P, R}} = #{γ ∈ Γ : {γB ∩ U, γC′ ∩ U} = {P, R}}.

In words: the cards determine the U-marginal of the Γ-orbit of {A, C}. On h.e. sets the marked
deck D2 carries the Γ-labelled information D1 of Claim 9.

*Paper proof.* Kelly's double count holds for pair-coloured graphs: for a pair-coloured Q on
fewer than |W| vertices, the number s(Q) of U′ ⊆ W with (J[U′]; {A ∩ U′, C ∩ U′}) ≅ Q satisfies
(|W| − |Q|)·s(Q) = Σ_z s(Q; card at z), and the right side depends only on the marked deck.
Take Q = (J[U]; {P, R}). A set U′ counts iff some isomorphism f : J[U] → J[U′] maps {P, R} to
{A ∩ U′, C ∩ U′}; by h.e., f = γ|_U with γ ∈ Γ. The γ ∈ Γ with {γ⁻¹A ∩ U, γ⁻¹C ∩ U} = {P, R} are,
for each counted U′, one coset of the stabiliser of U and {P, R} in Γ. So the displayed number
equals |Γ_{U,{P,R}}|·s(Q). ∎

**Corollary 13a.** If moreover A, B, C = C′ ∈ Ω and some h.e. proper U has A′ ↦ A′ ∩ U injective
on Ω, then some γ ∈ Γ maps {A, C} to {B, C}. (Take P = B ∩ U, R = C ∩ U; the right side is ≥ 1.)
Card-rigidity at z is the case U = W − z.

### Theorem 14 (an exactly stated part of N5 where the cards decide)

Let K be a connected graph, k ≥ 3, J = kK (k disjoint copies), and let (J; {A, C}),
(J; {B, C′}) have equal marked decks. Then some γ ∈ Aut(J) maps {A, C} to {B, C′}.
Consequently, if G has two vertices x, y of degree δ, no other vertex of degree δ − 1, δ or
δ + 1, and G − x − y ≅ kK with K connected and k ≥ 3, then G is reconstructible.

*Paper proof.* Γ = Aut(K) ≀ S_k. Identify each component K_i with K and let t_i be the
Aut(K)-orbit of the ordered pair (A ∩ K_i, C ∩ K_i); write t̄ for the orbit with the two sets
exchanged. Ordered pairs (A, C), (B, C′) are Γ-equivalent iff their multisets of types agree.
A component, and a union of two components, is h.e.: an induced copy of K or of 2K in kK
consists of whole components, and every isomorphism between components extends. Both have
fewer than |W| vertices because k ≥ 3. By Claim 13 the deck gives, with n_t = #{i : t_i = t}:
n_t + n_t̄; the number of pairs {i, j} with {t_i, t_j} equal to {t, u} or {t̄, ū}, for all t, u.
From t = u: n_t n_t̄ and hence the unordered pair {n_t, n_t̄}. From t ≠ u, ū:
(n_t − n_t̄)(n_u − n_ū). So the second multiset is obtained from the first by flipping the sign
of n_t − n_t̄ on a set of classes, and the products force the flip to be on none or on all
classes with n_t ≠ n_t̄. That is: equal multisets, or all types barred. For G: the degree
argument of Claim 7 (in the referee's form, which needs no repeated card) writes a hypomorph
as J + x + y with traces B, C′, the same ε, and equal marked decks; then apply the first part
and the construction of Claim 2. ∎

Scope, stated plainly:
- The class meets N5: J = k·P_m (m ≥ 4, k ≥ 3) is card-rigid nowhere, and the gap holds as soon
  as δ ≥ 6. Such G can have n ≥ 14, outside McKay's range.
- **The repeated card is idle here too.** The argument never uses G − x ≅ G − y; it is Kelly's
  disconnected-graph argument for a coloured graph with a global colour swap.
- **k ≥ 3 is needed by the argument.** For k = 2 the alignment of the swap between the two
  components is not visible on h.e. sets; see 6.4.

### 6.4 The k = 2 half-swap: an explicit pair that the counting data cannot see

Let J = K_1 ⊔ K_2, with A_i, C_i ⊆ K_i and g_i ∈ Aut(K_i), g_i C_i = A_i. Put
G = G(A_1 ⊔ A_2, C_1 ⊔ C_2) and H = G(A_1 ⊔ C_2, C_1 ⊔ A_2) ("x and y exchange their
attachments on K_2 only"). Both are hole-swapping; H ≅ G(A_1 ⊔ g_2⁻¹C_2, C_1 ⊔ C_2), so in
normal form a = (g_1, g_2) and b = (g_1, g_2⁻¹).

**Claim 15.** For every symmetric matrix X on W commuting with Γ, ⟨1_A, X 1_C⟩ takes the same
value on G and on H (K_1 ≅ K_2 is allowed). So Claims 4, 5 and 6, and every invariant of the form
"symmetric Γ-invariant 2-point sum", agree on G and H; in particular G and H are cospectral
and have the same matching polynomial.
*Paper proof.* Write X in blocks. The diagonal blocks give
⟨1_{A_1}, X_11 1_{C_1}⟩ + ⟨1_{A_2}, X_22 1_{C_2}⟩ for G and the same with the second term
transposed for H; X_22 is symmetric. The off-diagonal block X_12 is invariant under
Aut(K_1) × Aut(K_2) acting separately on rows and columns, so ⟨1_{A_1}, X_12 1_{C_2}⟩ does not
change when A_1 is replaced by C_1 = g_1⁻¹A_1 or C_2 by A_2. (Aut(K_1) × Aut(K_2) ≤ Γ also when
K_1 ≅ K_2.) ∎

**Control (`check_halfswap.py`, one hand-built pair).** K = the 12-vertex graph on t_i, u_i,
v_i, ℓ_i (i mod 3) with edges t_i t_{i+1}, t_i u_i, u_i v_i, v_i t_{i+1}, u_i ℓ_i; the script finds
|Aut K| = 3. J = K ⊔ K, C_i = {t_0}, A_i = {t_1}, ε = 0, n = 26. Output: G ≇ H; equal
characteristic polynomials; equal matching polynomials; 103680 spanning trees each; **2 of 26
cards in common** (the two copies of F). Here b = (g, g⁻¹) lies outside SaS ∪ Sa⁻¹S.

Reading. The spectral, matching and tree counts are blind to the half-swap, while the cards
are not: the cards at z ∈ K_1 still contain all of K_2 with both hole traces, and K_2's
orientation is visible in a small coloured subgraph. In general the cards separate G from H
iff both (K_i; A_i, C_i) are distinguished from (K_i; C_i, A_i) by counts of ordered-coloured
subgraphs whose sizes add up to less than |W| (the sign computation of Theorem 14 with two
classes). A half-swap pair with equal decks would need a component that is **Kelly-achiral but
not achiral**: (K_1; A_1, C_1) and (K_1; C_1, A_1) with the same coloured deck and no
isomorphism. That is again a coloured counterexample, one size down. This is the "why": the
double-coset difference b = (g_1, g_2^{±1}) is a relative orientation of two pieces, and the deck
sees a relative orientation only through one card that contains an oriented witness of each.

### 6.5 Where the repeated card is actually used (in the degree-gap class)

- Used: B ∈ Ω (Claim 7), r_A = r_C in Claim 5, Ω-constancy of the single sums in Claim 6,
  |A| = |B| in Claims 4 and 8, and injectivity on Ω in Cor 13a.
- Not used: Theorem 8′, Claim 13, Theorem 14.
So in the gap class the repeated card contributes one constraint (A, B, C in one Γ-orbit) and
the shadow identities; everything else is coloured reconstruction of (J; {A, C}).

## 7. Task 2: do the deck counts generate the orbital indicators?

**Named graph: J = Shrikhande** (`check_shadow_image_shrikhande.py`; |Aut J| = 192 computed by
backtracking). For several C, the script lists the symmetrised off-diagonal orbitals of Aut(J)
on Ω and how many classes the 2-point shadows separate.

| C | size of Ω | orbitals | classes by intersection size | + spectral (Claim 5) | + matching (Claim 6) |
|---|---|---|---|---|---|
| vertex | 16 | 3 | 1 | 2 | 3 |
| closed neighbourhood | 16 | 3 | 2 | 2 | 3 |
| edge | 48 | 12 | 2 | 6 | 10 |
| non-edge, common neighbours non-adjacent | 24 | 7 | 2 | 4 | 5 |
| non-edge, common neighbours adjacent | 48 | 12 | 2 | 6 | 10 |
| triangle | 32 | 8 | 3 | 6 | 7 |

Answer.
- For C a vertex the answer is yes: I, A_J, the all-ones matrix and the matching matrix
  P_7[u, v] = m_7(J − u − v) (values 320, 280, 272 on adjacent, and the two non-adjacent
  orbitals) span the 4-dimensional orbital algebra. The same separation follows without T2
  from one marked Kelly count: the 6-vertex pattern "pendants at c, c′ and two common
  neighbours, adjacent or not".
- Already for |C| = 2 the answer is **no** for the 2-point counts: 12 orbitals, 10 classes. The
  reason is structural: a 2-point shadow is M^T X M with X in the symmetric part of the
  orbital algebra of Γ on W, which has dimension 4 here, while Γ has 12 symmetrised orbitals
  on Ω. Larger C need k-point data.
- Claim 15 and its control give a pair on which characteristic polynomial, matching
  polynomial and tree number all agree and the double cosets differ. So the "Hecke image of
  the spanning counts" continuation of §4 item 1 is too weak as stated.
- What does generate, where it applies, is Claim 13: marked Kelly counts on h.e. sets are
  exactly the marginals of the orbital. For Shrikhande every W − z is h.e. (regular), so all
  12 orbitals are separated by single cards.

## 8. Outcome of Part II

**Form 3 again (a precise stopping point), with one new exactly stated class and one explicit
obstruction to the counting route.**

- New paper arguments: Claim 11 (N5 = every card of J has two completions), Claim 12 (shape
  of the non-extending maps, with the colour constraint), Claim 13 (cards give orbital
  marginals on h.e. sets), Theorem 14 (J = kK, k ≥ 3, degree gap: reconstructible; meets N5).
- None of the new positive statements uses the repeated card (6.5). I found no argument in N5
  that does, beyond the shadow identities, and by Claim 15 those are blind to a
  relative-orientation change of two components.
- Explicit structure: the half-swap pair. It illustrates why Tutte-type counts do not see the double
  coset, and what a deck-invisible difference would have to be: a Kelly-achiral, non-achiral
  coloured component.

**Missing statement (fully quantified), sharpened.** For every connected graph K and
A_1, C_1 ⊆ V(K) with A_1 ∈ Aut(K)·C_1: if (K; A_1, C_1) and (K; C_1, A_1) have the same deck as
ordered-coloured graphs, then some automorphism of K exchanges A_1 and C_1. This is the
smallest statement whose failure would produce half-swap pairs with equal decks: take
K_2 a copy of K_1 with the same data; the cards at z ∈ K_i then match by the assumed coloured
card maps, and G ≇ H whenever x, y are recognisable (for example under the degree gap).
It follows from reconstruction of coloured graphs. I have no route to it; it is a coloured
reconstruction statement restricted to "a structure against its own colour-reversal".

## 9. Most promising continuation

1. The chirality statement above is the one place where the hypothesis A_1 ∈ Aut(K)·C_1 (the
   repeated card) and the conclusion (an exchanging automorphism, i.e. self-paired orbital)
   speak about the same group. Try it first for Aut(K) of odd order, where no exchanging
   automorphism exists and the statement becomes: (K; A_1, C_1) and (K; C_1, A_1) never have the
   same coloured deck. Kocay's open pair-orbits (1984b, remark before §4) are the natural
   tool: the pair (A_1, C_1) is exactly a pair-orbit datum.
2. Extend Theorem 14 from kK to every J with at least three components (Kelly's
   component-counting induction for swap-coloured graphs), and decide the two-component case
   modulo the chirality statement. This would settle the degree-gap class for disconnected J
   and isolate connected, card-rigid-nowhere J as the remainder.
