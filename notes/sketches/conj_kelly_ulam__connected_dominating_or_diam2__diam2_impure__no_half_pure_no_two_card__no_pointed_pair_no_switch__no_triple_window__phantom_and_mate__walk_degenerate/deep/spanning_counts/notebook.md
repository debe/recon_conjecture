# Notebook: spanning_counts (line W2) — a deck-recognisable n-vertex count of treewidth ≤ 2 that sees [Q]

Paper only. **Nothing here is checked; no claim is a result.** Step
`conj_kelly_ulam__…__phantom_and_mate__walk_degenerate` (frozen). No graph was enumerated, sampled
or counted by machine. C2.4 uses one hand-built pair to distinguish the hypotheses.

## Goal

Lemma ML, the signed-cover problem (`notes/rounds/16.md`; `t4.md` §9; `t5.md` §6).
- Setting H1: τ is an involutive automorphism of G, and 𝒰(G) = Fix(τ), where 𝒰 is the span of the
  walk vectors and the degree-class indicators. M_τ is the matching graph on the τ-pairs and σ its
  signature. K = G^Q is an aligned hypomorph (K − v ≅ G − v for every v), obtained by flipping the
  matchings on Q ⊆ E(M_τ).
- To do: argue that Q is a cut of M_τ (equivalently G^Q ≅ G), or give an explicit, hand-verified
  counterexample (n ≥ 14).

Seed of the line (from `notes/literature/fields_menu.md` §0, §1.1; unrefereed):
- New field: homomorphism indistinguishability (Lovász; Dvořák; Dell–Grohe–Rattan).
- Fact W2a (main-session check): under H1 the colour-refinement classes of G are exactly the
  τ-orbits, so G has colour classes of size ≤ 2.
- Fact W2 (unrefereed): graphs with colour classes of size ≤ 2 are identified by 2-WL (literature
  attribution UNVERIFIED), and G ≇ K when Q is not a cut (Prop ISO, checked on main). Hence some
  pattern F of treewidth ≤ 2 has hom(F,G) ≠ hom(F,K), and every such F has ≥ n vertices, because
  hypomorphic graphs agree on all patterns with ≤ n − 1 vertices (Kelly).
- Goal of the line (W2b): find a count over n-vertex patterns of treewidth ≤ 2 (or a linear
  combination) that (i) the deck determines for all n (candidates: Tutte's and Kocay's
  reconstructible spanning counts: Hamiltonian cycles, spanning unicyclic subgraphs by cycle type,
  spanning theta graphs, spanning subgraphs with prescribed component types), and (ii) differs
  between G and G^Q whenever Q is not a cut under H1.
- First lemma: write N_F(G^Q) − N_F(G) for spanning cycle-type subgraphs F as a signed sum in terms
  of σ and Q on M_τ; then decide whether a suitable reconstructible F gives a nonzero function of
  [Q] under H1, or whether the difference vanishes for every reconstructible F.
- Kill test: walk/spectral data (characteristic-polynomial family) are blind to [Q] (round 16 dead
  end). A count that is a function of the characteristic polynomial plus disconnected-subgraph
  counts is dead. The line lives only if some reconstructible spanning count escapes that family;
  identify which one and why.

## Verified lemmas

Independent referee, both sittings. These are paper verdicts, not Lean gate verdicts.

- **C1.1 survives.** Orthogonality on the sign cube and invariance under the single-pair switches kill exactly the *potential support outside* the even subgraphs. There is no converse nonvanishing assertion. For a forest only the constant character remains, even if the forest is disconnected.
- **C1.2(a–c) survive.** Each isolated pair-position really does supply a free factor 2, whereas fixed positions supply none. A broken constraint cycle is a forest even if its projection repeats names: the variables live at distinct pattern positions. For a shortest odd walk, the odd-use edges decompose into simple cycles; the chain of length inequalities forces just one. In the coefficient remark the exact contribution per cycle-space element is the signed rational weight `2^(c−β)` times the product of its inner-edge signs, not in general a count with multiplicity one.
- **C1.3 survives under the stated colour hypothesis, without a WL identification theorem.** To fill the algebra step: start with the one-vertex tree (constant 1). Given old class indicators in the algebra, their neighbour sums give the new neighbour counts. On their finite integer ranges, Lagrange interpolation gives indicators of each count value; multiplying these and the old indicator gives each refined class indicator. Conversely the stable partition is equitable, so every rooted-tree evaluation is constant on its cells by induction. Under H1 the equitable cell-constant space contains the walk vectors (iterate adjacency on 1) and the degree indicators, hence contains Fix(τ); invariance under τ gives the reverse inclusion. Thus the needed pair names exist. Pinning the ordered positions leaves one traversal, not `2ℓ`. No bound on attachment size comes out of interpolation.
- **C2.1 survives.** The nontrivial kernels count injections from smaller quotients even for disconnected patterns or isolates, and any loop kills its term. For the trace argument `k=2` uses `K₂` rather than a simple 2-cycle; if needed then `2≤m≤n/2`, so this pattern is proper. At `m=0` the antisymmetric contribution is empty. The cycle claims start at `n=3`; for `n≤3` a simple matching base cannot have a non-cut twist. Equation (1) is an equality of differences, not of counts on one host.
- **C2.2 survives for aligned cards.** In the normalised pair basis `2(A^k)_{i+,i+}=(S^k)_{ii}+(B^k)_{ii}`. The cofactor ratio ties the left side at the same vertex; the symmetric term is common. For two roots the two independent arcs give the two matrix entries in (3), not a product of diagonal moments.
- **C2.3 survives as a necessary row.** Source inspected: [Thatte, arXiv:math/0507375v2](https://arxiv.org/pdf/math/0507375), §3 opening and Thm 3.12(3); the opening specifies *spanning* unicyclic subgraphs of given cycle length. Even if one uses the all-orders wording of item (3), proper-order counts subtract by Kelly. The ordinary deck supplies the N-matrix: enumerate the proper induced types from cards, fill their mutual counts, and obtain the host row by Kelly with diagonal 1. The edgeless case has zero aggregate. Orbit–stabiliser gives the reciprocal `2k` before the lift difference, hence `−1/k`, including when all attachments are trivial. At Q-girth, chordlessness makes the support monomials distinct; the one-site diagonal tie cancels the signed sum through each vertex (two orientations). Neither observation controls the indicated single coefficient after substitution.
- **C2.4 survives as a limitation on tests, not on aligned pairs.** Even core degrees and odd marker degrees identify all fifteen pairs. Normalised first row and column force every switching sign to coincide, so the changed Hadamard matrix is not a switch. Its core off-diagonal powers are either zero or scalar multiples of the original entries; with at most three sites a returning walk of indices crosses the bipartition at most twice, then on the same pair. At four leaf-marked sites the two changing unordered row-pair contributions combine to `4(6−8)(4−10)(16−64)=−2304`. This detects unequal decks by a proper pattern of order 8 on hosts of order 30. It precludes using this pair as evidence about residual hypomorphs.
- **C2.5 survives as a formula.** With fixed endpoints internal path maps are independent (collisions allowed). Summing the three pair-entry factors over the four sheet choices kills the terms odd in `st` and leaves `4/8=1/2` for each surviving term. The pure symmetric term cancels on subtraction. Thus the example ties every bare theta test, including repeated path lengths; no division by path permutations belongs in a labelled hom count.

## Open

See the explicit remaining test (C2.3) and the scope of the obstruction (C2.4–C2.5).

## Tried and failed

**Failed inferences / scope.** The unbounded separation theorem C1.3 is not W2b: neither a witness of order exactly n nor its recognisability follows. Interpreted literally, the seed's W2 separation assertion is not equivalent to ML; it is *agreement on all unicyclic tests for hypomorphic H1 twists*, together with separation, that would force a cut. The Hamiltonian row and arbitrary one-site decorations cancel, and the normalised Hadamard example defeats two-/three-site or bare-theta separation under H1 alone. Thatte transports an aggregate, not arbitrary marked attachments or individual thetas. A nonzero multivariate polynomial need not survive the single-parameter coefficient in (5).

**Qualification to “extra equation”.** If “prior proper-order ties” means *all* proper-order hom counts, these already imply equal ordinary decks: invert the kernel partition for injective counts, then include/exclude missing edges for induced counts at order n−1. Thus (4) cannot exclude a pair already satisfying that full premise. It can filter after a *specified subset* of cheaper ties, or give a convenient consequence of the full premise to use in a symbolic argument. No independence from full proper-order data, or universal nonvanishing on a weaker residual, follows. The line supplies a necessary equation and an explicit failure of limited tests, not ML or its negation.

## Sittings

### Sitting 1

Thinker, 2026-12-05. Read first: `fields_menu.md`, `alpoge_methods.md`, `undeepened_lines.md`
(all three via `git show origin/main:…`; the local `main` was one merge behind), rounds 16–17,
`t4.md`, `t5.md`, `deep/ideas/triage.md`, `desk.py status` (dead ends 1–10 respected: nothing below
ties vertex functions along σ beyond Fact EQ, concludes Δ = 0, averages over Aut, or extends PM⁺ by
walk data).

**Outcome of the surviving text.** C1.1 gives the Fourier expansion; C1.2 counts lifts and
specialises to unicyclic patterns; C1.3 separates non-cut signatures with unbounded tree
attachments. None gives transport at or above the order of the host. The interrupted sitting
ends at C1.3. The continuation below derives the spanning identities separately.

#### Notation

- V = F ⊔ ⋃_{i∈I} P_i, P_i = {u_i⁺, u_i⁻}, τ swaps the sheets. ν(v) is the τ-orbit ("name") of v.
- Decorated base D̄ on F ⊔ I (t5 §1.1): F–F adjacency; f–i ∈ {0,1} (f sees both of P_i or neither);
  i–j ∈ {0, m, 2} (empty, matching, complete); ι_i ∈ {0,1} (inner edge u_i⁺u_i⁻). M = M_τ is the
  graph of type-m blocks. For a signature σ′ : E(M) → {±1}, G_σ′ is the graph with the matching
  u_i^a ~ u_j^{a·σ′(ij)} in each block ij ∈ E(M) and everything else as in D̄. G = G_σ,
  K = G^Q = G_{σ^Q}, σ^Q := σ·(−1)^{1_Q}.
- π_S (S ⊆ I) swaps the sheets of the pairs in S. π_S is an isomorphism G_σ′ → G_{σ′·δS}, where
  (σ′·δS)(ij) = −σ′(ij) iff |S ∩ {i,j}| = 1 (swapping one end of a matching block exchanges its two
  matchings; complete and empty blocks, F-attachments and inner edges are invariant).
- M° is M with a loop at every i with ι_i = 1. CW_k is the set of closed k-walks
  w = (w_1,…,w_k) in M° (each step w_m w_{m+1}, indices mod k, an edge or a loop). σ′°(w) is the
  product of σ′ over the edge steps times −1 for every loop step. Q(w) is the number of steps in Q.
  B_σ′ is the signed matrix of M° (B_jk = σ′(jk), B_jj = −ι_j), so tr B_σ′^k = Σ_{w∈CW_k} σ′°(w).
- For a rooted tree (T, r) and a vertex v: t_T(v) := hom((T,r),(G_σ′,v)).
- For a pair (G, G′) and a graph parameter f: [f] := f(G′) − f(G). For G′ = G^Q also [f]^Q.

**Fact EQ (t4 §3.1, re-argued).** t_T(v) depends only on ν(v) and D̄, not on σ′ and not on the
sheet. Argument: induction on T. t_T(v) = Π_{children c of r} Σ_{y ~ v} t_{T_c}(y), and the number
of neighbours of v in an orbit O is the block number q(ν v, O) ∈ {0,1,2}, which no signature
changes. ∎ So t_T is a function on F ⊔ I, common to all G_σ′; in particular hom(T, G_σ′) is the
same for every σ′ and every tree T of any size.

#### C1.1 (first lemma, general form: every invariant is a function on the cycle space)

**Claim.** Let f be any isomorphism-invariant rational graph parameter. Then there are rationals
f̂(R), R ∈ Z₁(M; 𝔽₂) (the even subgraphs of M), depending only on D̄ and f, with

    f(G_σ′) = Σ_{R ∈ Z₁(M)} f̂(R) · σ′(R)     for every signature σ′,   σ′(R) := Π_{e∈R} σ′(e).

Consequently

    f(G^Q) − f(G) = −2 · Σ_{R ∈ Z₁(M), |R∩Q| odd} f̂(R) · σ(R).

The right side depends on Q only through the functional R ↦ |R ∩ Q| mod 2 on Z₁(M), i.e. through
[Q] ∈ H¹(M; 𝔽₂), and it vanishes when Q is a cut.

**Argument.** Every function on {±1}^{E(M)} has a unique expansion Σ_{R ⊆ E(M)} f̂(R)σ′(R), with
f̂(R) = 2^{−|E(M)|} Σ_σ′ f(G_σ′)σ′(R). Since π_S : G_σ′ ≅ G_{σ′·δS}, the function σ′ ↦ f(G_σ′) is
invariant under σ′ ↦ σ′·δS, and (σ′·δS)(R) = σ′(R)·(−1)^{|R ∩ δ(S)|}. Comparing coefficients,
f̂(R) = (−1)^{|R∩δ(S)|} f̂(R) for all S. With S = {i}: f̂(R) = 0 unless i has even degree in R. So
f̂ is supported on Z₁(M). For the difference use σ^Q(R) = (−1)^{|R∩Q|}σ(R). A cut meets every even
subgraph evenly. ∎

Reading. "Signed sum over subgraphs crossing the twisted matchings an odd number of times" is
exactly the Q-odd part of this expansion. Everything specific to a count sits in the σ-free
coefficients f̂(R); C1.2 computes them for hom counts.

#### C1.2 (lift count; the unicyclic formula for every cycle length)

Call ρ : V(H) → F ⊔ I *admissible* if every edge vw of H is mapped to an adjacent pair of D̄:
adjacent fixed points; f–i of type 1; i ≠ j of type m or 2; or ρv = ρw = i with ι_i = 1. For
admissible ρ let H_ρ be the graph on ρ⁻¹(I) whose edges are the edges vw of H with ρvρw ∈ E(M)
(sign σ′(ρvρw)) or ρv = ρw (sign −1). c(H_ρ) is its number of components (isolated vertices count).

**Claim (a), lift count.** For every graph H and signature σ′:

    hom(H, G_σ′) = Σ_{ρ admissible} 2^{c(H_ρ)} · [ (H_ρ, ρ*σ′) is balanced ].

**Claim (b), unicyclic formula (K′).** Let H be unicyclic with cycle v_1 … v_k (k ≥ 3) and rooted
trees (T_m, v_m) attached. Then for every Q ⊆ E(M):

    hom(H, G^Q) − hom(H, G) = −2 · Σ_{w ∈ CW_k, Q(w) odd} σ°(w) · Π_{m=1}^{k} t_{T_m}(w_m).

In particular (trivial trees) hom(C_k, G^Q) − hom(C_k, G) = tr B_{σ^Q}^k − tr B_σ^k.

**Claim (c), Q-girth.** Let ℓ be the least length of a Q-odd cycle of M (Q not a cut). Every
w ∈ CW_k with Q(w) odd has k ≥ ℓ, and for k = ℓ these w are exactly the 2ℓ traversals of the Q-odd
ℓ-cycles Z, with σ°(w) = σ(Z). So for k = ℓ formula (K′) is t4's (K), and for k < ℓ the difference
is 0.

**Argument.** (a) A homomorphism ψ : H → G_σ′ projects to an admissible ρ = ν∘ψ. Conversely a lift
of ρ is a choice of sheets s : ρ⁻¹(I) → {±1}. Edges of H mapped to F–F, F–I or complete blocks
impose nothing. An edge mapped to a matching block ij imposes s(w) = s(v)σ′(ij); an edge with
ρv = ρw = i imposes s(w) = −s(v). These are the edges of H_ρ with their signs. A system
s(w) = s(v)·sign(vw) on a signed graph has 2^{#components} solutions if every cycle has sign
product +1 and none otherwise.
(b) hom(H, G_σ′) = Σ_y Π_m t_{T_m}(ν y_m), the sum over closed k-walks y in G_σ′ (map the cycle, then
each rooted tree independently; Fact EQ). Group the y by their projection ō = (ν y_1,…,ν y_k) and
let N_σ′(ō) be the number of y over ō. By the argument of (a) applied to C_k: if some step of ō is
unconstrained (touches F or is a complete block), the constraint graph on the positions in I is a
union of paths and N_σ′(ō) does not depend on σ′. If all steps are constrained then ō ∈ CW_k and
N_σ′(ō) = 2·[σ′°(ō) = +1] = 1 + σ′°(ō). Hence
hom(H,G^Q) − hom(H,G) = Σ_{w∈CW_k} (σ^Q°(w) − σ°(w)) Π_m t_{T_m}(w_m), and
σ^Q°(w) = (−1)^{Q(w)}σ°(w).
(c) Delete the loop steps of w (they are not in Q). The edges traversed an odd number of times form
an even subgraph R of M with |R ∩ Q| ≡ Q(w) odd, so R contains a Q-odd cycle and
k ≥ |R| ≥ ℓ. Equality forces no loops, every edge of R used once, and R a single Q-odd ℓ-cycle. ∎

Hand check of the constant: C₆ with the antipodal τ has M a negative triangle; Q one edge gives
G^Q = 2C₃; hom(C₃,2C₃) − hom(C₃,C₆) = 12, and (K′) gives −2·6·(−1) = 12.

Remark (the coefficients of C1.1 for hom counts). Expanding [balanced] =
2^{−β(H_ρ)} Σ_{E′ ∈ Z₁(H_ρ)} (ρ*σ′)(E′) in (a) gives f̂(R) as a non-negative count of pairs (ρ, E′)
with ρ_*(E′) ≡ R, up to loop signs. If there are no inner-edge constraints the balance condition for a projection is the annihilator
of its projected cycle space. **With inner edges it is affine, not necessarily a subgroup:** a
cycle using an odd number of inner steps needs a *negative* product on its projected matching
edges. Inconsistent constraints give the empty set. Thus the expansion and (K′) stand, but in
general there is no positivity comparison to the all-positive signature.

#### C1.3 (Fact W2's separation half, directly; this is NK)

**Claim.** Assume every pair P_i with i on a cycle of M is a stable colour class of G (true under
H1 by Fact W2a). If Q is not a cut, there is a unicyclic graph H (treewidth 2) with
hom(H, G^Q) ≠ hom(H, G). If moreover G^Q is hypomorphic to G, every such H has at least n vertices.

**Argument.** The span 𝒯 of the functions t_T on F ⊔ I is an algebra (glue trees at the root) and
is closed under g ↦ (v ↦ Σ_{y~v} g(ν y)) (add a new root), so it is the space of all functions
constant on stable colour classes. By assumption it contains, for each i on a cycle, a function
e_i that is 1 at i and 0 at every other vertex of M lying on a cycle. Take a Q-odd ℓ-cycle
Z₀ = (j⁰_1,…,j⁰_ℓ), ℓ the Q-girth, and write e_{j⁰_m} = Σ_α c_{m,α} t_{T_{m,α}}. By (K′),
multilinearity and C1.2(c),

    Σ_{α_1,…,α_ℓ} Π_m c_{m,α_m} · [hom(H_α)]^Q = −2 Σ_{w} σ°(w) Π_m e_{j⁰_m}(w_m) = −2σ(Z₀) ≠ 0,

because w = (j⁰_1,…,j⁰_ℓ) is the only Q-odd closed ℓ-walk with w_m = j⁰_m for all m. So some H_α has
[hom(H_α)]^Q ≠ 0. The last sentence is Kelly's lemma in hom form (see C2.1 below). ∎

So the conclusions 2–4 of Fact W2 need neither Immerman–Lander/FKV nor Dvořák/DGR: unicyclic
patterns separate, and the whole problem is their size. This is t4's form NK, and it shows that
W2 is a reformulation of ML ("hypomorphic H1-graphs agree on unicyclic patterns of all sizes"),
not a reduction of it.


### Sitting 2 — passing from walks to spanning copies

Paper only. Three hypotheses play different roles: the common decoration gives common tree
weights; H1 supplies orbit names; the (uncoloured) deck transports certain **sums**. None can
stand in for another. Write `inj(H,X)` for labelled injective adjacency-preserving maps (not
induced) and `N_H(X) = inj(H,X)/|Aut H|` for unlabelled copies. Brackets still mean K minus G.

#### C2.1. Exact top-layer identity, and the Hamiltonian cancellation

For an n-vertex pattern H and n-vertex hosts with equal decks,

    |Aut H| [N_H] = [inj(H,·)] = [hom(H,·)].                         (1)

Indeed, partition V(H) by a map's equal-image fibres. The contribution with kernel π is
`inj(H/π,X)`; a loop gives zero and parallel edges impose just one condition. Every non-discrete
π has fewer than n blocks, hence its injective count agrees by Kelly: sum over induced subgraphs
on that many vertices. The same reasoning gives equality of *all* hom counts of smaller order.
There is also a target-side check, valid before comparing hosts:

    inj(H,X) = Σ_{W ⊆ V(X)} (−1)^{n−|W|} hom(H,X[W]).

A map missing s vertices contributes `(1−1)^s`; at equal orders, surjective means bijective.
For each proper size the sum (not each labelled summand) is deck-known. This also explains why
(1) is **not** a formula counting Hamilton cycles solely by a trace on an arbitrary graph.

Take H = C_n, n ≥ 3. Root and orient the cycle in 2n ways. Then

    2n [N_{C_n}] = [tr A^n] = [tr B^n]
                 = −2 Σ_{w∈CW_n, Q(w) odd} σ°(w) = 0.             (2)

Here the last zero does not need a reconstruction theorem for Hamilton cycles or even H1. On
the common decorated base, the symmetric restriction of A is identical and the antisymmetric
restriction in the pair-difference basis is B. Put m = |I| ≤ n/2. For k ≤ m **proper-order**
counts give equal tr A^k (k = 1 is zero, k = 2 twice the edge count, k ≥ 3 use C_k). Thus
tr B^k agrees for k = 1,…,m; Newton's identities over ℚ determine the degree-m characteristic
polynomial of B, hence its traces at every positive order. The empty B case has zero traces.
This even gives equal characteristic polynomials for the two full adjacencies, by the splitting.
It is a difference argument *on this family*: no claim that the deck generally supplies a
labelled base or a matrix B. Tutte (1979), and Thatte (2005), give the general deck-recognition
context; the zero in (2) uses only the elementary argument here.

**Fourier interpretation.** Let h(R) and b(R) be the C1.1 coefficients of `2n N_{C_n}` and
`tr B^n`. They are not asserted equal. Their difference away from the constant character is
minus the sum of coefficients of the non-discrete kernel terms in (1). For an aligned pair
only their **σ-weighted sum over Q-odd R** is equal, and both sums vanish. No Q-odd Fourier
coefficient has thereby been made zero. For example, in the undecorated lift of a triangle,
positive holonomy gives two triangles and negative holonomy gives one six-cycle: the Hamiltonian
parameter on that signature cube is `(1−σ(triangle))/2`. This pair is not hypomorphic.

Likewise every n-vertex tree H has `[inj H]=0` by (1) and Fact EQ. For an n-vertex disconnected
H the hom difference is zero by factoring over its proper components. This handles individual
spanning tree types **on the aligned family**, not recognition of each individual tree type on
arbitrary graphs. For any spanning pattern, recognition of its count would force its top-layer
hom difference to vanish by (1); (1) alone supplies neither that recognition nor nonvanishing.

#### C2.2. What alignment cancels site by site

For an aligned pair the two diagonal resolvents at each v agree: the cofactor formula gives
`((tI−A)⁻¹)_{vv} = det(tI−A_{−v})/det(tI−A)`. Numerators agree by the card at v, denominators
by C2.1. Expansion at infinity ties `(A^k)_{vv}` for all k, and hence `(B^k)_{ii}` for each
pair i, by subtracting the common symmetric contribution. This is the closed-walk tie of
t2 §5.4, recovered here without orbit pinning on a card.

For H a k-cycle with one rooted tree attached at one site, `hom(H,X)` equals
`Σ_v t_T(v)(A_X^k)_{vv}`. So its difference vanishes **for all tree sizes**, not just through
n. Several rooted trees at the same site are still one rooted tree. With two marked sites at
cyclic distance d, the sign-dependent part instead is

    Σ_{i,j∈I} t_U(i)t_V(j) (B^d)_{ij}(B^{k−d})_{ji}.              (3)

This follows from C1.2(b) by cutting the signed closed walks at the two sites; the term with B
is the all-constrained part after the signature-independent term is removed. Diagonal ties do
not isolate the off-diagonal products. Formula (3) is a possible *test*, not a transported
spanning count with those two trees specified. C2.4 gives a real obstruction even at this level.

#### C2.3. The exact extra equation for a recognised spanning unicyclic count

There is a distinction between the **specified shape** H of (3) and all connected spanning
unicyclic subgraphs with prescribed cycle length k. For the latter the source is B. D. Thatte,
*Kocay's lemma, Whitney's theorem, and some polynomial invariant reconstruction problems*,
Electron. J. Combin. 12 (2005), R63, Thm 3.12 ([paper](https://arxiv.org/abs/math/0507375);
statement recorded from the text in `notes/literature/algebraic_methods.md` A4). This is an
ordinary uncoloured recognition theorem, not a theorem about trees prescribed at cycle sites.

Here is the row that this theorem actually transports. Define the formal series, over rooted
unlabelled trees up to root-preserving isomorphism,

    L_i(x) = Σ_T t_T(i) x^{|T|−1}/|Aut(T,root)|,       L_i(0) = 1.

Only coefficients up to n−k are needed. For `W_k(x) := Σ_{w∈CW_k, Q(w) odd} σ°(w) Π_j L_{w_j}(x)`,
write `U_{n,k}` for the unlabelled spanning aggregate. Then under hypomorphism,

    [U_{n,k}] = −(1/k) [x^{n−k}] W_k(x) = 0,       3 ≤ k ≤ n.     (4)

To see the factor: sum (1) for the shapes with weights `1/|Aut H|` on their hom counts. Ordering
and orienting the unique k-cycle describes a shape by k rooted trees. Summing over ordered
k-tuples with factor `1/(2k Π |Aut(T_j,root)|)` gives exactly `1/|Aut H|` per shape: the
stabiliser in the dihedral group is precisely the extra cycle symmetry. C1.2(b) contributes
−2; taking the coefficient fixes the total order. For `0 ≤ r < n−k`, `[x^r] W_k(x) = 0`
already follows term by term by Kelly. At r = n−k recognition gives the **one symmetrised
row** (4); it does not turn every summand of that row into a deck invariant. For k = n the
row is just (2). Terms in the expansion using nonconstant parts of L at only one site vanish
as a group at each such site, by C2.2. Only correlations involving multiple sites can add
information; n−k < 2 gives no such term.

At Q-girth ℓ the test has an especially simple form. Define the multilinear polynomial

    P(z) = Σ_{Q-odd ℓ-cycles Z} σ(Z) Π_{i∈Z} z_i.

Every shortest Q-odd cycle is chordless in M (a chord gives two shorter cycles whose Q-parities
sum to one), so no two terms have the same support. In particular P is a **nonzero formal
polynomial** whenever Q is not a cut. But (4) only gives

    [x^{n−ℓ}] P((L_i(x))_i) = 0,                                  (5)

and the smaller coefficients vanish by Kelly. Here `W_ℓ=2ℓ P(L)`. In variables `z_i=1+y_i`,
P's constant and linear terms vanish by the one-site tie (the signed incidence sum through
each i is zero). The coefficient of `Π_{i∈S} y_i` is exactly `Σ_{Z ⊇ S} σ(Z)`. Equations
(4)–(5) weight these higher incidences by products of `L_i−1`, all evaluated on the *same*
formal parameter x. H1 makes the full **space** of tree evaluations span orbit indicators;
it does not give independent substitutions for the individual L_i here.

**Remaining test, in finite form.** On a candidate decorated base and signature pair satisfying
the prior proper-order and closed-walk ties, compute the rows
`D_k = [x^{n−k}] W_k(x)`, `3 ≤ k ≤ n−2`. A nonzero row excludes that pair by (4). For example,
at the shortest length test whether the signed sum of the numbers
`[x^{n−ℓ}] Π_{i∈Z}L_i(x)` over the two sign classes differs. To force a cut by this family it
would suffice to exclude a common zero of these rows among all such H1 non-cut pairs. No
such exclusion or example satisfying *all* the prior ties is given here. P nonzero, different
orbit names on two cycles, or nonzero coefficients after independent formal substitutions do
not answer (5). If these rows are all zero, the next candidate needs **both** an explicit
nonvanishing functional on the residual and its own uncoloured deck-transport argument.

#### C2.4. Calibration: even under H1, two marked sites can be blind at every order

Modify the Hadamard example in t4 §6.4 so that the names genuinely satisfy H1. Take eight
core pairs indexed 0,…,7, the first four rows and the last four columns of a signed K₄,₄.
Use the matrix with successive rows `++++, ++−−, +−+−, +−−+`; in K exchange rows 2 and 3
(counting rows from 1). The matrices are not switching-equivalent: the first row and column
are all plus in both and fix every row and column switch up to a common scalar. Add seven
marker pairs indexed j=1,…,7, each with its inner edge, joined by complete blocks to exactly
those core pairs i with i ≥ j. All other unspecified blocks are empty, and there are no core
inner edges. Core degrees are `4+2i`; marker degrees are `1+2(8−j)`. They are all distinct
as orbit degrees. Thus the degree indicators alone span Fix(τ), and H1 holds on 30 vertices.

On the antisymmetric core `B²=4I` for either matrix; on the markers B is `−I`, in a separate
block. For each fixed entry ij, the whole sequence `(B^a)_{ij}` changes by a single factor
`ε_{ij}∈{±1}` independent of a, with `ε_{ji}=ε_{ij}`: on the core the even powers are scalar,
and the odd powers are scalar multiples of B. Therefore (3) agrees for **any two tree
weights at any two sites**. In fact three marked sites are also blind here: in the signed
expansion the factors are three entries of powers of B around a closed triangle of indices.
A nonzero entry either stays at its index or crosses the core bipartition. There are zero
or two crossings, the latter necessarily across the same row-column pair in opposite
directions. Their ε-factors cancel. This argument allows arbitrary lengths between marks.

There is no claim of equal decks. A hand calculation identifies exactly where they already
differ: put one leaf at each site of C₄. A leaf has weight the degree. On the core let
`r=(4,6,8,10)` and `c=(12,14,16,18)` be the row and column degree weights. By C1.2, only the
all-constrained signed part changes. For signature matrix H it is

    2 Σ_{a,b} r_a r_b (Σ_j c_j H_{aj}H_{bj})²

on the core (two choices of starting side); the marker part is common. Write a,b,c′,d for
the four rows, and `p=12+14−16−18=−8`, `q=12−14+16−18=−4`. Swapping b,c′ exchanges the
squared correlations `p²,q²` on row pairs ab,ac′ and on c′d,bd; all others stay put. Thus the
hom difference is `4(r_b−r_c′)(r_a−r_d)(q²−p²) = −2304`. This eight-vertex pattern is already
inside the proper Kelly budget. It is not a spanning witness, and these graphs are **not** a
counterexample to ML or to (4). It demonstrates why one cannot replace multi-site correlations
by enough one- or two-site weights, even with degree names and matching all closed-walk ties.

#### C2.5. If the proposed next pattern is a spanning theta

For three internally disjoint labelled paths of positive lengths a,b,c between two terminals
(at most one length 1, so the pattern is simple), `a+b+c−1=n`. Its hom count is
`Σ_{u,v}(A^a)_{uv}(A^b)_{uv}(A^c)_{uv}`. One can tell exactly what a proposed theta test would
have to detect. Let S be A restricted to Fix(τ) in the orthonormal orbit basis. At pair vertices
`(i,s),(j,t)` the entry of `A^a` is `(S^a_{ij}+st B^a_{ij})/2`; entries incident with a fixed
vertex are signature-independent. Summing over s,t gives the difference

    [hom Θ] = ½ Σ_{i,j∈I} Σ_cyclic (S^a)_{ij} [(B^b)_{ij}(B^c)_{ij}].

By (1) this would be the labelled injective difference for a hypomorphic pair. Even before
transport there is a limitation: all these theta hom differences vanish on C2.4 by the same
entry signs ε, regardless of a,b,c. The example fails a proper-order test, so this is not a
kill for every residual pair. Conversely, no spanning **individual theta** recognition theorem
is supplied by the unicyclic aggregate theorem. A Kocay row (a sum of counts weighted by
numbers of covers) can be used if the other terms are accounted for; simply naming the theta
as one of its possible unions does not isolate it.

**Formalisation boundary.** The finite-count leaves are (1) by kernel/image partition and (2)
by walks, not a general treewidth or reconstruction library. Actual Mathlib entries:
`SimpleGraph.labelledCopyCount`, `SimpleGraph.copyCount` (`Combinatorics/SimpleGraph/Copy.lean`),
`SimpleGraph.adjMatrix_pow_apply_eq_card_walk` (`AdjMatrix.lean`),
`SimpleGraph.Walk.IsHamiltonianCycle` (`Hamiltonian.lean`), and `Finset.card_bij` for the
reindexings. In (4) one can use finite tuples of rooted trees of total size n rather than build
formal series. The spanning aggregate recognition input is Thatte's cited paper theorem, not
a Lean result in this notebook. No equation here closes ML.
