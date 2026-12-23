# Round 38, line "inversion": Möbius inversion and the Nash-Williams / Müller method on marked vertex decks

Status: **sketch**. Nothing here is checked, nothing was formalised, no Lean was written (the
Lean-first rule is suspended for this round). "Paper proof" means an argument written out in
this file and reviewed by nobody. Named graphs were used as controls: Shrikhande for the
group-level identities (`check_traces_shrikhande.py`, 11 s); P₄[P₄], C₅[P₄] and P₁₂ for
split-rigidity (`check_split_rigid.py`, `check_split_rigid_blocks.py`, 7 s) and for the
bookkeeping of Theorem S (`check_theorem_S.py`, `check_S5_c5p4.py`, with explicit mark sets;
`check_S7_blocks.py`, `check_S9_endpairs.py` for six more named products; `check_twist_lemma.py`
for an abstract lemma on functions, no graphs; `check_mds_small_products.py` compares full
marked decks on small products; `check_S11_general_K.py` lists split-rigid sets of six small
named graphs; `check_S12_chiral_blocks.py` compares decks for one block exchange);
Stockmeyer's 5-point tournaments for Lemma NW-V (`check_nwv.py`). No enumeration or sampling
of graphs: every graph is hand-built and named. On these fixed graphs, mark sets C were
enumerated (N ≤ 16) or drawn with a fixed seed, and subgroups of S₃, S₄, S₅ were enumerated
for the abstract twist lemma.

Outcome in three paragraphs. The Nash-Williams lemma transplants exactly, but only to the
**Γ-part** of the marked Kelly counts: an automorphism γ has a well-defined agreement set
(a *trace*) T(γ) ⊆ V(J), the family of sets on which γ is compatible is a Boolean interval, and
Möbius inversion works as in edge reconstruction. The deck, however, counts all marked
embeddings, and the difference between the two counts is the number of **non-extendable**
marked embeddings (Claim 2). So the signed Γ-count is not forced to be ±|Aut|. Two conditional
theorems come out (Theorem F, Theorem M), and in the residual case neither has a hypothesis
that can be verified from J: a proper h.e. set of a card-rigid-nowhere graph misses at least
4 vertices (Claim 6, sharp), and the Müller pigeonhole pushes the deciding set **down** the
subset lattice. That is an explicit obstruction to the Müller method (Part I).

Part III finds the Boolean lattice on which inversion does work for every bijection: the
subsets S of a cell of (A, C) read as one side of a cut. Lemma NW-V is the resulting vertex form of
the Nash-Williams lemma (signed count of bijections with S-sided bipartite defect graph =
(−1)^{|S|}·|Aut|); its first level is N5 and its second level is a new two-vertex balance
equation. It holds for tournaments too, and yields no Müller inequality.

Part II uses the other classical counting tool, the product
(Kocay-type) count. Because the unknown of MDS is a pair of **vertex sets** and J is common to
both structures, a bipartition of V(J) loses no information about the unknown. This gives
Theorem S: equal marked decks and one *split-rigid* set U (every isomorphism J[U] → J[V] whose
complement W − V induces a copy of J[W − U] extends to Aut J) confine {B, C} to the Γ-classes
of at most |Aut J[W − U]|·2 explicit pairs, and to the class of {A, C} when W − U lies in one
cell. Split-rigid sets of co-size 2 exist in graphs that are card-rigid nowhere (P₄[P₄],
C₅[P₄], paths; one script), where h.e. sets of co-size < 4 cannot exist. When the complement
is a module the only alternative is the exchange of A and C on it, a half-swap inside a
connected graph (Corollary S4). This gives the MDS conclusion for all C, A, B when J = J₀[K]
with K prime, Aut(K) of exponent ≤ 2 and J₀ card-rigid at one vertex (Theorem S7); C₅[P₄] is
the scripted instance (Corollary S5). Theorem S is a sketch under a stated hypothesis; it does not settle the
residual case. The strongest consequences are Theorem S11 (the
MDS conclusion for every lexicographic product J₀[P_m], N₀ ≥ 2, m ≥ 4, a family that contains
connected, co-connected, card-rigid-nowhere graphs of unbounded order) and Theorem S12 (the
same for J₀[K], K any prime graph on ≥ 4 vertices, J₀ card-rigid everywhere, N₀ ≥ 3). Both are
paper sketches read by nobody else. A guess that every relevant J has a split-rigid pair
(Q1, section 5) fails on a 6-vertex asymmetric graph; for prime J nothing is gained yet.

Stopping point (2026-12-23, about 70 minutes of work): Theorems S, S7, S11, S12 and the twist
lemma are written with full paper arguments and script controls; none has been read by a
second agent. The open end is stated in section 5: a prime J with Γ ≠ 1 that is card-rigid
nowhere, where no module is available and (Q1) is only a guess.

## 1. What I read

Repository files, read in full unless said otherwise:
- `r38_marked/brief.md`; `r35_research/double_coset/notebook.md` (all, Parts I and II);
  `r36_chirality/odd_order/referee.md` (first 120 lines: Cor 11b, R1/R2);
  `r37_nogap/profile_marking/notebook.md` (Theorem R and Theorem S only);
  `r36_chirality/relevance/notebook.md` (outline only; Lemma 1 and Cor 8a by title).
- `notes/literature/groups_and_harmonic.md` S1–S7 and `r35_repeated_card_sources.md` C1.
- The header of `r38_marked/residual/check_c5p4.py` (the sibling line's example C₅[P₄]); I
  did not read that line's notebook.

Literature, with the reading level it has **in this repository** (I opened no paper this round):
- **[ACKR]** N. Alon, Y. Caro, I. Krasikov, Y. Roditty, *Combinatorial reconstruction problems*,
  J. Combin. Theory Ser. B 47 (1989) 153–161. Thm 2.1, Cor 2.4, Cor 2.5 as transcribed in
  `groups_and_harmonic.md` S1 (the digest says: verified from the scanned paper on 2026-11-25).
  Used as the model for Claim 2 and Theorem M. Not re-read.
- **[NW]** C. St. J. A. Nash-Williams, *The reconstruction problem*, in Beineke–Wilson (eds.),
  *Selected Topics in Graph Theory*, Academic Press 1978, 205–236. Text **not read**; the lemma
  is known here only in the group form of Maynard–Siemons 2005, Lemma 2.1 (digest S2).
- **[L]** L. Lovász, J. Combin. Theory Ser. B 13 (1972) 309–310; **[M]** V. Müller, J. Combin.
  Theory Ser. B 22 (1977) 281–283. Statements m > ½·C(n,2) and 2^{m−1} > n! as restated in ACKR
  p. 154 (digest S3). Originals not read.
- **[T]** B. D. Thatte, *G-reconstruction of graphs*, Ars Combin. 54 (2000), arXiv:math/0608071,
  Lemma 1 (digest S6: verified there). Its sign convention (−1)^{m−|E(F)|}·|G ∩ Aut X| is the one
  Claim 2 reproduces.
- **UNVERIFIED, not used in any proof:** C. D. Godsil, I. Krasikov, Y. Roditty, *Reconstructing
  graphs from their k-edge deleted subgraphs*, J. Combin. Theory Ser. B 43 (1987),
  doi:10.1016/0095-8956(87)90013-X (bibliographic record only, web search 2026-12-23; a search
  summary says ACKR cite it for the k-edge version of Lovász's result); I. Krasikov, Y. Roditty,
  *Balance equations for reconstruction problems*, Arch. Math. 48 (1987) 458–464 (known only
  through the abstract of Thatte, arXiv:math/0608080: "modified decks", an independent proof of
  Müller); Bondy's *Graph reconstructor's manual* (1991) and Bollobás 1990 (titles from
  CLAUDE.md §3; not read); Tutte 1979 and Kocay's lemma on products of subgraph counts (the
  model for Claim 8; not read, Claim 8 has a self-contained paper argument here). I know of **no** vertex-deck analogue of the Lovász or Müller bound
  in the literature; that absence is UNVERIFIED (I did not search for it systematically).
  `groups_and_harmonic.md` item 2 ([derived] there) says the vertex deck is not a subset deck
  of one fixed action; Claim 5 below is the same fact at the level of the lemma.

## 2. Definitions

W = V(J), N = |W|, Γ = Aut(J), C ⊆ W, d = |C|, Ω = Γ·C, A, B ∈ Ω, A ≠ C. For Y ∈ {A, B} let
X_Y = (J; {Y, C}). g := #{γ ∈ Γ : γ{A, C} = {A, C}} = |Aut X_A| ≥ 1. "Equivalent" means: some
γ ∈ Γ has γ{A, C} = {B, C}. Γ_(U) is the pointwise stabiliser of U.

**Marked embeddings.** For U ⊆ W, M_U(Y) is the set of injective f : U → W that are graph
isomorphisms J[U] → J[fU] with {f(A ∩ U), f(C ∩ U)} = {Y ∩ fU, C ∩ fU}. m_U(Y) = |M_U(Y)|.
f is *extendable* if f = γ|_U for some γ ∈ Γ. ne_U(Y) = number of non-extendable f ∈ M_U(Y).
(The source is always X_A; the target is X_A or X_B.)

**Traces and defect sets.** For γ ∈ Γ:
- T_1^Y(γ) = {u : (u ∈ A ⇔ γu ∈ Y) and (u ∈ C ⇔ γu ∈ C)} = W − ((A Δ γ⁻¹Y) ∪ (C Δ γ⁻¹C));
- T_2^Y(γ) = {u : (u ∈ A ⇔ γu ∈ C) and (u ∈ C ⇔ γu ∈ Y)} = W − ((A Δ γ⁻¹C) ∪ (C Δ γ⁻¹Y));
- T_12^Y(γ) = T_1^Y(γ) ∩ T_2^Y(γ); the *defect sets* are Q_i^Y(γ) = W − T_i^Y(γ), i = 1, 2.

So γ|_U ∈ M_U(Y) iff U ⊆ T_1^Y(γ) or U ⊆ T_2^Y(γ). T_2 is the exchange of x and y (r35 Claim 2).

**Group-level counts.**
- f_Y(U) = #{γ ∈ Γ : γ|_U ∈ M_U(Y)}; d(U) = f_A(U) − f_B(U).
- τ_Y(S) = #{γ : T_1^Y(γ) = S} + #{γ : T_2^Y(γ) = S} − #{γ : T_12^Y(γ) = S}.
- n_S = #{(γ, i, Y) : i ∈ {1, 2, 12}, Y ∈ {A, B}, S ⊆ T_i^Y(γ)} ≤ 6|Γ|.

**Balanced, h.e.** U ⊊ W is *balanced* (for A, B, C) if ne_U(A) = ne_U(B). U is h.e. (r35 Claim
13) if every isomorphism J[U] → J[U′] is extendable; then ne_U(A) = ne_U(B) = 0. "Card-rigid
at z" is "W − z is h.e.". δ(Ω) = min{|A′ Δ C′| : A′ ≠ C′ in Ω}. The *cells* of (A, C) are
A ∩ C, A − C, C − A, W − (A ∪ C).

What replaces "edge subsets": **subsets U of V(J) that are kept**, with the Boolean structure
coming from the trace of an automorphism; a defect set is a union of two symmetric differences
of members of Ω. Subsets of Ω play no role.

## 3. Claims

### Claim 1 (marked Kelly count; r35 Claim 13's first step)

If X_A and X_B have equal marked decks, then m_U(A) = m_U(B) for every U ⊊ W.

*Paper proof.* Let Q = X_A[U] and let s(Q, X_Y) be the number of U′ ⊆ W with X_Y[U′] ≅ Q as
pair-coloured graphs. The f ∈ M_U(Y) with image U′ are the marked isomorphisms Q → X_Y[U′], so
m_U(Y) = |Aut Q|·s(Q, X_Y). Each U′ lies in N − |U| cards, so
(N − |U|)·s(Q, X_Y) = Σ_z s(Q, X_Y − z), and the right side depends only on the marked deck. ∎

### Claim 2 (the Nash-Williams identity for marked decks)

(a) *Boolean part, no deck.* For all U: f_Y(U) = Σ_{S ⊇ U} τ_Y(S), and for all S ⊆ T ⊆ W
  Σ_{S ⊆ U ⊆ T} (−1)^{|U−S|} f_Y(U) = #{γ : T ∩ T_1^Y = S} + #{γ : T ∩ T_2^Y = S} − #{γ : T ∩ T_12^Y = S}.
(b) *Deck.* If the marked decks are equal, then for every U ⊊ W
  d(U) = |Γ_(U)|·(ne_U(B) − ne_U(A)).
(c) *Identity.* f_A(W) = g, and f_B(W) = g if the pairs are equivalent, 0 otherwise. Hence, with
equal marked decks, for every S ⊆ W

  τ_A(S) − τ_B(S) = (−1)^{N−|S|}·d(W) + Σ_{S ⊆ U ⊊ W} (−1)^{|U−S|}·|Γ_(U)|·(ne_U(B) − ne_U(A)).

*Paper proof.* (a) [U ⊆ X or U ⊆ X′] = [U ⊆ X] + [U ⊆ X′] − [U ⊆ X ∩ X′], and
Σ_{S ⊆ U ⊆ T} (−1)^{|U−S|}[U ⊆ X] = [S ⊆ X]·Σ_{S ⊆ U ⊆ T∩X} (−1)^{|U−S|} = [T ∩ X = S]. Sum over γ.
(b) The extendable members of M_U(Y) are the restrictions γ|_U with U ⊆ T_1^Y(γ) or
U ⊆ T_2^Y(γ); two automorphisms have the same restriction iff they differ by Γ_(U). So
m_U(Y) = f_Y(U)/|Γ_(U)| + ne_U(Y); apply Claim 1. (c) T_1^Y(γ) = W iff γA = Y and γC = C;
T_2^Y(γ) = W iff γA = C and γC = Y; both cannot hold because A ≠ C. So f_Y(W) counts the γ with
γ{A, C} = {Y, C}, a coset of Aut X_A or empty. Insert (b) in (a) with T = W. ∎

Reading. In edge reconstruction the second term is absent and the left side is forced to be
±|Aut|. Here the "signed count over Γ" equals the top term plus a signed count of
**non-extendable marked embeddings**. This is the exact form of r35 Claim 9 (D1 against D2).

### Claim 3 (the size count: the top level decides; defect sets meet two cells)

(a) Every non-empty defect set Q_i^Y(γ) has at least 2 elements and meets at least two cells of
(A, C). (b) Hence f_Y(W − R) = f_Y(W) whenever R lies inside one cell; in particular
τ_Y(W − z) = 0 and d(W − z) = d(W) for every z. (c) In general f_B(U) = 0 iff W − U contains no
set Q_i^B(γ).

*Paper proof.* (a) Take i = 1. If Q ≠ ∅, then A′ := γ⁻¹Y ≠ A or C′ := γ⁻¹C ≠ C. In the first
case **|A′| = |A|** gives points in A − A′ ⊆ A and in A′ − A ⊆ W − A, and a cell lies inside A
or inside W − A. The second case and i = 2 are the same with (C, C′), (A, γ⁻¹C), (C, γ⁻¹Y).
(b), (c): γ|_U ∈ M_U(Y) iff some Q_i^Y(γ) ⊆ W − U. ∎

**Symmetric adjacency, first place.** |A′| = |A| is used because the mark of x is the vertex set
N(x) ∩ W and all three sets lie in one Γ-orbit: deleting a vertex removes at most one element
of a mark. This is r35 Claim 8's count "z ∈ A iff |A − z| = d − 1".

### Theorem F (free co-set criterion; contains r35 Claim 8 and Cor 13a)

Let the marked decks be equal. If some balanced U ⊊ W has a complement W − U that contains no
B-defect set Q_i^B(γ) (γ ∈ Γ, i = 1, 2), then the pairs are equivalent. The complement
contains no non-empty B-defect set, whatever B ∈ Ω is, in each of these cases:
- **(L, cell form)** W − U lies inside one cell of (A, C): for example U = A ∪ C,
  U = W − (A ∩ C), U = W − (A − C), or any larger proper set;
- **(D, distance form)** |W − U| < δ(Ω);
- **(I)** A′ ↦ A′ ∩ U is injective on Ω (r35 Cor 13a).

*Paper proof.* If the pairs are not equivalent, then f_B(W) = 0, so every B-defect set is
non-empty; by Claim 3(c) f_B(U) = 0 < g ≤ f_A(U), so d(U) ≠ 0. By Claim 2(b) U is not balanced.
(L) is Claim 3(a). (D): a non-empty Q_1^B(γ) contains A Δ γ⁻¹B ≠ ∅ or C Δ γ⁻¹C ≠ ∅, a symmetric
difference of two members of Ω; the same for Q_2^B. (I): if Q_i^B(γ) ⊆ W − U, the two pairs of
members of Ω agree on U, so they are equal and Q = ∅. ∎

What is new against r35: (L) and (D) need no injectivity on Ω. In graph terms (L) says: it is
enough that N(x) ∪ N(y) (inside J), or the set of vertices not adjacent to both, or the set of
vertices not private to x, is balanced. A cell has up to N − 2d + |A ∩ C| or |A Δ C|/2
vertices, so this is where "|A Δ C| large" helps: it enlarges the co-size that is allowed,
from 1 (a card) to the size of a cell. It does not produce a balanced set.

Control (`check_traces_shrikhande.py`): on Shrikhande with C a vertex and C an edge, for all
84 ordered non-equivalent pairs (A, B) of orbital representatives with |A ∩ C| = |B ∩ C|:
f_B(W − R) = 0 and f_A(W − R) = g for every R inside a cell; "f_B(U) = 0 iff W − U is B-free" on
4000 random U per pair; no trace of co-size 1. All assertions pass.

### Theorem M (the Müller-type statement)

(a) *No deck.* Let the pairs be non-equivalent and S ⊊ W. Let T be inclusion-minimal in [S, W]
with d(T) ≠ 0. Then T ≠ W, every K with S ⊆ K ⊆ T equals T ∩ T_i^Y(γ) for some γ ∈ Γ,
i ∈ {1, 2, 12}, Y ∈ {A, B}, and therefore

  2^{|T − S|} ≤ n_S ≤ 6|Γ|.

(b) *Deck.* Let the marked decks be equal. If for some S ⊊ W every U with S ⊆ U ⊊ W and
|U − S| ≤ log₂ n_S is balanced, then the pairs are equivalent.

*Paper proof.* (a) T exists because d(W) = g ≠ 0, and T ≠ W because d(W − z) = g for z ∉ S
(Claim 3b). For S ⊆ K ⊆ T, Claim 2(a) on [K, T] and d(U) = 0 for every U ≠ T in [S, T] give
τ^T_A(K) − τ^T_B(K) = (−1)^{|T−K|} d(T) ≠ 0, where τ^T_Y(K) is the right side of Claim 2(a). So
some triple (γ, i, Y) has T ∩ T_i^Y(γ) = K; then S ⊆ T_i^Y(γ), and different K need different
triples. (b) Otherwise the T of (a) lies in the band, is balanced, and d(T) = 0 by Claim 2(b). ∎

Control: same script, 300 random S per pair; every inclusion-minimal T found satisfies the
bound; the largest |T − S| seen is 2 (C a vertex) and 4 (C an edge), with |Γ| = 192.

**This is the exact transplant of ACKR Thm 2.1 / Cor 2.5 and it points the wrong way.** In edge
reconstruction all proper sub-objects are "balanced" for free, so one takes T at the top and
reads 2^{m−1} ≤ n! as a contradiction. Here T = W is never minimal (the level N − 1 already
has d ≠ 0), and the pigeonhole bounds |T − S| from **above**: small Γ gives a *short* band
*just above S*. Balanced sets are needed low in the lattice, where J[U] has many embeddings.
With S = ∅ the hypothesis of (b) is "all sets of size ≤ log₂(6|Γ|) are balanced"; if balanced
is certified by h.e., already size 1 forces Γ transitive, J regular and card-rigid everywhere.

**There is no Lovász-type (m > N/2) statement.** Lovász's argument counts embeddings into the
complement; here complementing J, or A and C inside W, maps MDS to itself, so no density
threshold can appear. The role of his size argument is taken by Claim 3(a): one cell may be
missing.

### Claim 4 (the level N − 1 balance equation; "modified deck" form)

For z ∈ W and N′ ⊆ W − z let J_{N′} be J with the star of z replaced by N′, and
c*_z(Y) = #{N′ ≠ N_J(z) : (J_{N′}; {A, C}) ≅ X_Y}. Then ne_{W−z}(Y) = |Aut X_Y|·c*_z(Y), and equal
marked decks give, for every z,

  |Aut X_B|·c*_z(B) − |Aut X_A|·c*_z(A) = d(W) = g·[pairs not equivalent].

*Paper proof.* For f ∈ M_{W−z}(Y), an isomorphism J − z → J − v, put f̂ = f ∪ (z ↦ v) and
N′ = f⁻¹(N_J(v)). By the
size count f̂{A, C} = {Y, C}, and f̂ is an isomorphism (J_{N′}; {A, C}) → X_Y. This is a bijection
between M_{W−z}(Y) and the pairs (N′, isomorphism); f is extendable iff N′ = N_J(z). Now use
Claim 2(b) with Γ_(W−z) = 1 and Claim 3(b). ∎

So MDS in the residual case is **equivalent** to: for some z, the proper re-attachments of z
that turn X_A into a copy of X_B and those that reproduce X_A are equinumerous after weighting
by the automorphism group orders (r35 Claims 11, 12 in counting form). This is the vertex
analogue of a Krasikov–Roditty "modified deck" balance equation (their paper UNVERIFIED).

### Claim 5 (why the lemma cannot be closed: agreement complexes are not simplices)

For any two structures X, X′ of the same kind on W with equal decks, and σ ∈ Sym(W), let
K_{X′}(σ) = {U : σ|_U is an isomorphism X[U] → X′[σU]} and χ_S(K) = Σ_{U ∈ K, U ⊇ S} (−1)^{|U−S|}. Then
for every S ⊆ W

  Σ_σ χ_S(K_X(σ)) − Σ_σ χ_S(K_{X′}(σ)) = (−1)^{N−|S|}·(|Aut X| − |Iso(X, X′)|).

For pair-coloured graphs K_Y(σ) = Ind(J Δ σ⁻¹J) ∩ (2^{T_1^Y(σ)} ∪ 2^{T_2^Y(σ)}), where Ind is the
independence complex of the disagreement graph. It is a union of two simplices exactly when
σ ∈ Γ.

*Paper proof.* #{σ : U ∈ K_{X′}(σ)} = (N − |U|)!·(number of embeddings of X[U] in X′), equal for
X′ and X when U ≠ W by Kelly; invert over [S, W]. ∎

Hand checks: K₂ against 2K₁ (N = 2, S = ∅): 0 − 2·(−1) = 2 = |Aut K₂|. The 3-cycle against the
transitive tournament (N = 3, S = ∅): (3·0 + 3·(−2)) − (3·0 + 3·(−1)) = −3 = (−1)³·|Aut C₃|.

Meaning. This identity is the full vertex-deck Nash-Williams lemma. It holds verbatim for
tournaments and 3-uniform hypergraphs, where reconstruction fails, so **no counting argument
on it alone can prove anything**. Müller's pigeonhole needs each σ to serve one set S. A σ
whose disagreement graph is a perfect matching serves 3^{N/2} sets. In edge reconstruction
K(σ) = 2^{E(G) ∩ σ⁻¹E(H)} is always one simplex.

### Claim 6 (h.e. sets in a card-rigid-nowhere graph)

Let U ⊊ W be h.e., R = W − U, and t(r) = N_J(r) ∩ U for r ∈ R.
(a) If J is not card-rigid at z ∈ R, there is a non-extendable isomorphism ψ : J − z → J − v with
ψ|_U = id and v ∈ R: the graph J[R] with vertex types t is not card-rigid at z.
(b) If J is card-rigid nowhere, then |R| ≥ 4.

*Paper proof.* (a) Let φ : J − z → J − v₀ be non-extendable. φ|_U = γ|_U for some γ ∈ Γ by h.e.;
ψ = γ⁻¹φ. (b) By (a) the typed graph on R must be non-rigid at each of its vertices (a typed
card map R − z → R − v preserves types and adjacency; it extends iff t(z) = t(v) and z ↦ v
preserves adjacency inside R). |R| = 1: the empty map extends. |R| = 2, R = {z, w}: the only
non-identity map is w ↦ z, v = w; it is typed iff t(w) = t(z), and then the transposition (z w)
is an automorphism of J. |R| = 3: if the types are distinct every typed card map is an
identity. If t(a) = t(b) ≠ t(c): non-rigid at c forces c adjacent to exactly one of a, b, say
a; then the only candidate at z = a is b ↦ a, c ↦ c, which is not an isomorphism. If all types
are equal, J[R] is a graph on 3 vertices: empty and complete are regular; "edge plus point"
is rigid at the point, the path at its centre. ∎

**(b) is sharp.** In C₅[P₄] (P₄ substituted for every vertex of C₅; 20 vertices, connected,
co-connected, card-rigid nowhere, |Aut| = 320) the complement of one P₄-block is h.e.
(`check_split_rigid_blocks.py`: 160 embeddings, all extendable). In P₄[P₄] the same set is not
h.e. (16 of 32 embeddings do not extend).

### Claim 7 (answer to question 2: is the inequality ever satisfied in the residual case?)

Residual case: J and Jᶜ connected, J card-rigid nowhere, N ≥ 12. Hypothetical non-equivalent
pair with equal marked decks.
1. Every W − z is unbalanced: ne_{W−z}(B) − ne_{W−z}(A) = g (Claims 2b, 3b). This is N5.
2. The inequality 2^{|T−S|} ≤ n_S of Theorem M(a) holds for every non-equivalent pair by pure
   group theory. It is never violated; it only locates an unbalanced set within log₂ n_S
   levels above any S.
3. A certificate of balance that can be read off J is an h.e. set. By Claim 6 it misses ≥ 4
   vertices, so Theorem F needs a cell with ≥ 4 vertices containing the missing set, or
   δ(Ω) ≥ 5, or injectivity. If "residual" is read as "no proper h.e. set" (the brief), no
   hypothesis of Theorem F or Theorem M(b) can be verified from J alone: balance of a
   non-h.e. set is a statement about the unknown B.
4. "Γ small" shortens the band of Theorem M but puts it at the bottom; "|A Δ C| large"
   enlarges the cells of Theorem F. Neither produces a balanced set.

So the answer is **no, not by the Müller method**: the transplanted inequality is satisfied
(trivially) by every pair, and the step that would turn it into a contradiction needs balanced
sets that the residual case does not supply. Part II weakens "balanced" to a property that
the residual case can have.

## 3b. Part II: the product count and split-rigid sets

### Claim 8 (bipartition count; Kocay's product argument for marked structures)

Let X, X′ be pair-coloured graphs on W, N ≥ 3, with equal marked decks, and let Q₁, Q₂ be
pair-coloured graphs with |Q₁| + |Q₂| = N, both non-empty. Then the number of V ⊆ W with
X[V] ≅ Q₁ and X[W − V] ≅ Q₂ is the same for X and X′. More generally, for any Q₁, …, Q_k on
fewer than N vertices, the number of tuples (V₁, …, V_k) with X[V_i] ≅ Q_i and ⋃V_i = W is the
same.

*Paper proof.* Π_i s(Q_i, X) counts all tuples (V_i) with X[V_i] ≅ Q_i. Sort them by
Z = ⋃V_i. For Z ≠ W the number of tuples with union Z depends only on the isomorphism type Θ
of X[Z], so the tuples with proper union number Σ_Θ s(Θ, X)·π(Θ) over types Θ on fewer than N
vertices. All s(·, X) here are Kelly counts (Claim 1's argument). If Σ|Q_i| = N, union W means
disjoint. ∎

This is Tutte's "disconnected spanning subgraphs are reconstructible" in induced, marked
form (Tutte 1979 and Kocay's lemma: not read; the proof above is self-contained).

### Theorem S (split criterion)

Let the marked decks of X_A and X_B be equal. Let ∅ ≠ U ⊊ W, R = W − U, and assume

> **(SR)** for every V ⊆ W and all graph isomorphisms f₁ : J[U] → J[V], f₂ : J[R] → J[W − V],
> f₁ is the restriction of an automorphism of J.

Then there are γ ∈ Γ, h ∈ Aut(J[R]) and an ordering (A′, C′) of {γ⁻¹B, γ⁻¹C} with

  A′ ∩ U = A ∩ U, C′ ∩ U = C ∩ U, {A′ ∩ R, C′ ∩ R} = {h(A ∩ R), h(C ∩ R)}.

Consequences:
- **(S1)** If R lies inside one cell of (A, C), the pairs are equivalent.
- **(S2)** If R = {z, w} and t is the transposition (z w), then {B, C} is equivalent to {A, C}
  or to {tA, tC}. So the pairs are equivalent unless z, w lie in different cells, tA and tC
  both lie in Ω, and {tA, tC} is equivalent to {B, C}.
- **(S3)** If (SR) holds for several sets U_j, the class of {B, C} lies in the intersection
  of the candidate lists.

*Paper proof.* By Claim 8 with Q₁ = X_A[U], Q₂ = X_A[R], and V = U for X_A, there is V with
marked isomorphisms f₁ : X_A[U] → X_B[V] and f₂ : X_A[R] → X_B[W − V]. By (SR) f₁ = γ|_U. Its
compatibility reads {A ∩ U, C ∩ U} = {γ⁻¹B ∩ U, γ⁻¹C ∩ U}; order (A′, C′) accordingly. γ⁻¹f₂ is a
marked isomorphism from (J[R]; {A ∩ R, C ∩ R}) to (J[R]; {A′ ∩ R, C′ ∩ R}), so it is some
h ∈ Aut(J[R]) with the displayed property. (S1): the marks on R are constant, so
{A′ ∩ R, C′ ∩ R} = {A ∩ R, C ∩ R}, and |A′| = |A| with A′ ∩ U = A ∩ U gives A′ ∩ R = A ∩ R when
the two sets on R differ (one is R, the other ∅). So (A′, C′) = (A, C). (S2): Aut(J[R]) = {1, t}.
If the pairing on R is the straight one, (A′, C′) is (A, C) or (tA, tC). The crossed pairing
needs |A ∩ R| = |C ∩ R|; going through the sizes (0, 1, 2) it gives the same two pairs. ∎

**Where the graph enters.** The marks are vertex sets, so the bipartition (V, W − V) records
them completely; what the bipartition forgets is the J-edges between V and W − V, and J is the
same graph on both sides. For h.e. U (then (SR) holds trivially) Theorem S contains Theorem F
with "balanced" read as h.e.: A′, C′ lie in Ω and agree with A, C on U, so (D) or (I) force
(A′, C′) = (A, C). (SR) can be weakened by the known mark: only pairs (f₁, f₂) in which f₁ maps
C ∩ U or A ∩ U onto C ∩ V need to be considered. I state the J-level form because it can be
checked without A and C.

### Corollary S4 (modules: the only alternative is the R-exchange)

Let the marked decks be equal, let U = W − R satisfy (SR), and let R be a module of J (every
vertex of U is adjacent to all or to none of R); more generally let id_U ⊔ h ∈ Γ for every
h ∈ Aut(J[R]). Then {B, C} is equivalent to {A, C} or to the **R-exchange**

  ε_R{A, C} := {(A ∩ U) ∪ (C ∩ R), (C ∩ U) ∪ (A ∩ R)},

and the second case needs |A ∩ R| = |C ∩ R| and both sets of ε_R{A, C} in Ω.

*Paper proof.* In Theorem S the straight pairing gives (A′, C′) = (id_U ⊔ h)(A, C) and the
crossed pairing gives (id_U ⊔ h) applied to the R-exchange; id_U ⊔ h ∈ Γ. A′, C′ are γ⁻¹B, γ⁻¹C
in some order, so they lie in Ω. ∎

The R-exchange is the half-swap of r35 §6.4 with "component" replaced by "R". For J
disconnected and R a component, Corollary S4 is the dichotomy "G or G^hs" of r36 (relevance,
Theorem 5), now from one bipartition count; this is a consistency check of Theorem S.

### Corollary S5 (MDS for C₅[P₄], every C, A, B; sketch)

Let J = C₅[P₄]. If (J; {A, C}) and (J; {B, C}) have equal marked decks (A, B ∈ Ω), then some
γ ∈ Γ maps {A, C} to {B, C}.

*Paper proof.* Inputs from `check_split_rigid.py`, `check_split_rigid_blocks.py`: |Γ| = 320, so
Γ = Z₂ ≀ D₅ (the 320 block-preserving maps are automorphisms); for a block M, U = W − M is
h.e. (160 embeddings of J[U], all restrictions of Γ). M is a module with Aut(J[M]) = {1, ρ}. By
Corollary S4, {B, C} is equivalent to {A, C} or ε_M{A, C} = {A″, C″} with
C″ = (C − M) ∪ (A ∩ M) ∈ Ω. Every element of Γ permutes the blocks and maps block traces by
1 or ρ, so the multiset of classes [Z ∩ M_j] (subsets of P₄ modulo ρ) is constant on Ω. C″ and C
agree off M, hence [A ∩ M] = [C ∩ M]. If A ∩ M = C ∩ M the exchange is trivial. If
A ∩ M = ρ(C ∩ M), then ε_M{A, C} = ρ_M{A, C}, where ρ_M ∈ Γ reflects the block M. ∎

So the sibling line's example of a graph that is connected, co-connected and card-rigid
nowhere is covered. r35 Cor 13a does not apply to U = W − M (Z and ρ_M Z have the same trace
on U, so the trace is not injective on Ω), and Theorem F applies only when M lies in one
cell. What decides is the type of the complement, which the bipartition count supplies.
P₄[P₄] is not covered by this argument (W − M is not split-rigid there; only the smaller sets
of Claim 9 are).

Control (`check_S5_c5p4.py`, 6 s; R = block 0; four explicit C, among them the C of
`../residual/check_c5p4.py` with A = rot(C); 13 sets A per C; every B ∈ Ω): whenever V and
marked isomorphisms X_A[U] → X_B[V], X_A[R] → X_B[W − V] exist, {B, C} is equivalent to {A, C}
(142 witnesses, 0 exceptions). Dropping the condition on the complement leaves 124 pairs
(A, B) that are **not** equivalent although X_A[U] embeds in X_B as a marked structure: these
are the pairs r35 Claim 13 cannot separate on U and the bipartition count does. The same
bookkeeping test on P₄[P₄] for the four sets R of Claim 9 (`check_theorem_S.py`): 468
witnesses, all equivalent.

### Theorem S7 (MDS for lexicographic products J₀[K]; sketch)

Let K be a prime graph on at least 4 vertices (no module other than ∅, singletons, V(K);
then K and Kᶜ are connected) whose automorphism group has exponent at most 2, let J₀ be a graph on N₀ ≥ 2
vertices that is card-rigid at some vertex i (for example J₀ regular), and J = J₀[K] (vertex set V(J₀) × V(K);
(j, p) ~ (k, q) iff j ~ k, or j = k and p ~ q). Then MDS holds for J: for every C and
A, B ∈ Ω with equal marked decks, {A, C} and {B, C} are equivalent.

*Paper proof.* Blocks M_j = {j} × V(K) are modules, and every map (j, p) ↦ (π̂j, κ_j p) with
π̂ ∈ Aut(J₀), κ_j ∈ Aut(K) is an automorphism of J.
(1) *An induced copy T of K in J that is a module of J[V], T ⊆ V ⊆ W, is a block, or meets
every block M_k in at most one vertex and then V ∩ M_k = T ∩ M_k for every block meeting T.*
T ∩ M_k is a module of J[T] ≅ K, so it has 0, 1 or |K| elements. If T ∩ M_k = {t} and
v ∈ V ∩ M_k, v ≠ t, then v ∉ T and v has the same neighbours in T − t as t. Since K and Kᶜ are
connected, t has a neighbour and a non-neighbour in T − t, so v is joined to part of T:
T is not a module of J[V].
(2) *U = W − M_i is h.e.* Let f : J[U] → J[V] be an isomorphism. The sets T_j = f(M_j), j ≠ i,
are disjoint copies of K and modules of J[V]. If b of them are not blocks, they occupy
(N₀ − 1 − b) + b|K| ≤ N₀ blocks by (1), so b = 0. Hence f maps blocks onto blocks,
V = W − M_{i′}, the induced map π : J₀ − i → J₀ − i′ is an isomorphism, and f|_{M_j} = κ_j ∈ Aut(K).
By card-rigidity π extends to π̂ ∈ Aut(J₀), and (π̂; κ_j, κ_i = 1) extends f.
(3) *Γ permutes the blocks.* (1) with V = W: γM_j is a module of J inducing K; a block
meeting it in one vertex has other vertices.
(4) By (2) and Corollary S4 with R = M := M_i, {B, C} is equivalent to {A, C} or to the
M-exchange {A″, C″}, with C″ = (C − M) ∪ (A ∩ M) ∈ Ω. For Z ⊆ W let μ(Z) be the multiset, over
blocks N, of the class of (N, Z ∩ N) under Γ. By (3) μ is constant on Ω. C″ and C agree off
M, so (M, A ∩ M) and (M, C ∩ M) are in one class: some γ′ ∈ Γ fixes M and maps C ∩ M to A ∩ M.
h′ = γ′|_M ∈ Aut(K) is an involution or trivial, so it also maps A ∩ M to C ∩ M, and
{A″, C″} = (id_U ⊔ h′){A, C} with id_U ⊔ h′ ∈ Γ. ∎

Scope. K = P_m (m ≥ 4) qualifies, and J₀[P_m] is card-rigid at no vertex (a non-extending
card map of P_m at p, extended by the identity, is one of J at (j, p)). With J₀ regular,
connected and co-connected (C_k for k ≥ 5, Petersen, …) these J are connected, co-connected
and card-rigid nowhere, of order km with k ≥ 5, m ≥ 4. Corollary S5 is the case C₅[P₄], where (2) and
(3) were also confirmed by the script. If Aut(K) has an element of order > 2, step (4) stops
at the M-exchange: that is the connected form of the chirality question of r36 (Theorem S12
below removes it when J₀ is card-rigid everywhere and N₀ ≥ 3).
Sabidussi's theorem on Aut(J₀[K]) is not used (and was not read). Step (2) on three more
named products (`check_S7_blocks.py`): W − M is h.e. in C₅[P₅] (160 embeddings, |Γ| = 320) and
C₆[P₄] (384, |Γ| = 768); it is not in P₅[P₄], where J₀ is a path (32, 32, 96 non-extendable
embeddings at the three block types), as the theorem's hypothesis predicts.

General form of step (4): if M is a module of J, W − M satisfies (SR), γM ∩ M ∈ {∅, M} for all
γ ∈ Γ, and Aut(J[M]) has exponent ≤ 2, then equal marked decks give equivalence.

### Corollary S8 (MDS for P₄[P₄], where J₀ is card-rigid nowhere; sketch)

Let J = P₄[P₄] with blocks M₀, …, M₃ along the outer path. If (J; {A, C}), (J; {B, C}) have
equal marked decks, they are equivalent.

*Paper proof.* Script inputs: |Γ| = 32, so Γ is generated by the four block reflections and
the reversal of the outer path; W − {p₁, p₄} satisfies (SR) for the end pair of block 0 and of
block 1, hence of every block. Write the pair as a function W → {cells}, m = (τ₀, τ₁, τ₂, τ₃),
τ_k the class of the cell vector of block k modulo reflection; pairs are equivalent iff the
functions agree up to Γ and the exchange s of the cells A − C, C − A. Let τ′ be τ with the
cells of p₁, p₄ transposed; τ′ = τ iff m₁ = m₄ or m₂ = m₃. Suppose the pairs are not equivalent.
By (S2) at block k, {B, C} is equivalent to m with τ_k replaced by τ′_k, and τ′_k ≠ τ_k, for
k = 0, 1, 2. Compare k = 0 with k = 1: of the four candidates (identity or reversal, with or
without s) three force τ′₀ = τ₀; the fourth (identity with s) gives sτ′₀ = τ₀, sτ₁ = τ′₁,
sτ₂ = τ₂, sτ₃ = τ₃. Compare k = 0 with k = 2: again only identity with s survives, and it
gives sτ₁ = τ₁. So τ′₁ = sτ₁ = τ₁, a contradiction. ∎

Here no block complement is h.e. or split-rigid (Claim 9), so Corollary S4 is not available;
the two-vertex sets do the work. The argument used that blocks 0, 1, 2 are not all in one
orbit of Aut(J₀); for C₅[P₄] the same comparison is consistent (rotations), and Theorem S7 is
needed there.


### Lemma S9 (end pairs of path blocks are split-rigid, for every J₀) and Corollary S10

**Lemma S9.** Let J = J₀[P_m], m ≥ 4, J₀ any graph, and let z, w be the two end vertices of one
block M_i. Then U = W − {z, w} satisfies (SR). Moreover Γ = Aut(P_m) ≀ Aut(J₀).

*Paper proof.* Let f : J[U] → J[V] be an isomorphism with W − V = {v₁, v₂} non-adjacent. For
j ≠ i, f(M_j) is an induced P_m and a module of J[V]. By step (1) of Theorem S7 (P_m is prime)
it is a block, or it meets m blocks in one vertex each and V contains nothing else of those
blocks; the second case would put at least m − 1 ≥ 3 vertices of each such block outside V.
So f maps the blocks M_j, j ≠ i, onto blocks, and the remaining block M_{i′} contains v₁, v₂ and
f(M_i − {z, w}). Removing two non-adjacent vertices from P_m leaves a path on m − 2 vertices
only if they are the two ends. So V = W − (ends of M_{i′}); the induced map on blocks is an
automorphism π of J₀ (adjacency of blocks is read from any pair of their vertices, and
M_i − {z, w} ≠ ∅); f is an automorphism of P_m on each M_j and the identity or the reflection
on the inner path of M_i, which extends to M_i. So f is the restriction of (π; κ) ∈ Γ. The
last sentence is step (3) of Theorem S7. ∎

So (Q1) below holds for every J₀[P_m], and by (S2): in a non-equivalent pair with equal marked
decks, for **every** block k the pair {B, C} is equivalent to m^{@k}, the pair {A, C} with the
marks of the two ends of block k transposed, and m^{@k} is not equivalent to {A, C}.

**Corollary S10.** If Aut(J₀) = 1 and N₀ ≥ 3, MDS holds for J = J₀[P_m], m ≥ 4.

*Paper proof.* Γ is generated by the block reflections, so pairs are equivalent iff their
block classes agree blockwise, up to the exchange s. In the notation of Corollary S8, a
non-equivalent pair has τ′_k ≠ τ_k for all k and m^{@i} ~ m^{@j} for all i ≠ j. Without s this
gives τ′_i = τ_i. With s it gives sτ′_i = τ_i, sτ_j = τ′_j and sτ_k = τ_k for k ≠ i, j. Take three
blocks i, j, k: from the pair (i, j), sτ_k = τ_k; from the pair (i, k), sτ_k = τ′_k. So
τ′_k = τ_k, a contradiction. ∎

Corollary S8 is the same argument with the reversal of the outer path taken into account,
and with Lemma S9 in place of the script facts.

### Theorem S11 (MDS for every J₀[P_m]; sketch)

Let J₀ be any graph on N₀ ≥ 2 vertices, m ≥ 4, J = J₀[P_m]. If (J; {A, C}) and (J; {B, C})
have equal marked decks, they are equivalent.

**Twist lemma.** Let 𝒯 be a set with two commuting involutions τ ↦ τ′ and s, V₀ a set of
n ≥ 3 points, H ≤ Sym(V₀), T : V₀ → 𝒯, and T^{@i} the function T with T(i) replaced by T(i)′.
Suppose T(i)′ ≠ T(i) for all i and all T^{@i} lie in one orbit of H × ⟨s⟩. Then H is
transitive on V₀. Moreover T is constant, or T takes exactly two values τ and sτ ≠ τ, each on
half of V₀.

*Paper proof of the lemma.* Write i ≈ j if T^{@i} ∈ H·T^{@j} and i ≈_s j if T^{@i} ∈ H·sT^{@j}.
Every pair satisfies one of them, ≈ is an equivalence relation, and i ≈_s j ≈_s k gives i ≈ k,
so there are at most two ≈-classes I₁, I₂, and i ≈_s j across them. Compare value multisets.
If i ≈ j, i ≠ j: δ_{T(i)′} − δ_{T(i)} = δ_{T(j)′} − δ_{T(j)}, so T(i) = T(j). Hence T = τ on I₁ and
T = σ on I₂; a = |I₁|, b = |I₂|.
*One class.* T is constant, T^{@i} = πT^{@j} forces π(j) = i: H is transitive.
*Two classes.* For i ∈ I₁, j ∈ I₂:
(a − 1)δ_τ + bδ_σ + δ_{τ′} = aδ_{sτ} + (b − 1)δ_{sσ} + δ_{sσ′}.
If τ = σ: the point of mass n − 1 ≥ 2 gives sτ = τ, then sτ′ = τ′, so sT^{@j} = T^{@j} and i ≈ j,
contrary to two classes. If τ ≠ σ and τ′ ≠ σ: the mass a at sτ on the right must sit at τ
(a = a − 1, no), at τ′ (then a = 1 and bδ_σ = (b − 1)δ_{sσ} + δ_{sσ′} forces b = 1, n = 2, no) or
at σ; so σ = sτ and a = b. If τ′ = σ: (a − 1)δ_τ + (b + 1)δ_σ = (a + 1)δ_{sτ} + (b − 1)δ_{sσ}, and
sτ = τ is impossible, so again σ = sτ, a = b. So T = τ on I₁, sτ on I₂, a = b ≥ 2.
Let 𝒪 be an H-orbit on V₀. In each case the maps π with T^{@i} = πT^{@i₂} (i, i₂ ∈ I₁) and
T^{@i} = πsT^{@j} (i ∈ I₁, j ∈ I₂) carry I₁ − i₂ onto I₁ − i and I₂ − j onto I₁ − i (read off the
positions of the values; if τ′ ≠ sτ the twisted position is the unique one with its value, and
if τ′ = sτ the twist moves one point to the other value class). Counting 𝒪 in these sets:
[i ∈ 𝒪] is the same for all i ∈ I₁, and |𝒪 ∩ (I₂ − j)| = |𝒪 ∩ (I₁ − i)|. So 𝒪 ⊇ I₁ or 𝒪 ∩ I₁ = ∅,
the same for I₂, and 𝒪 ⊇ I₁ forces 𝒪 ∩ I₂ ≠ ∅ (a − 1 ≥ 1). So 𝒪 = V₀. ∎
(`check_twist_lemma.py`: all subgroups of S₃, S₄, S₅ and all T over a 𝒯 containing every
orbit type of ⟨′, s⟩ without ′-fixed points; no violation of either assertion; for n = 2
transitivity fails, as it should.)

*Paper proof of Theorem S11.* Suppose the pairs are not equivalent. Γ = Aut(P_m) ≀ Aut(J₀)
(Lemma S9). Let m_Y : W → {four cells} be the cell function of (Y, C) and T_Y(k) the class of
m_Y on block k modulo the reflection of P_m; s exchanges the cells A − C and C − A, and ′
transposes the values at the two ends of a block (it commutes with the reflection and with
s). Two pairs are equivalent iff their T agree up to Aut(J₀) × ⟨s⟩. By Lemma S9 and (S2), for
every block k the pair {B, C} is equivalent to the pair with class vector T_A^{@k}, and not to
T_A; so T_A(k)′ ≠ T_A(k) and all T_A^{@k} lie in the orbit of T_B. If N₀ ≥ 3 the twist lemma
makes Aut(J₀) transitive; if N₀ = 2, J₀ is K₂ or 2K₁. In both cases J₀ is regular, hence
card-rigid at every vertex, and Theorem S7 (K = P_m: prime, Aut of order 2) gives
equivalence. Contradiction. ∎

**Direct control of the conclusion** (`check_mds_small_products.py`; fixed hand-built graphs,
mark sets exhaustive up to Γ or a fixed-seed sample; marked cards compared by brute force over
all induced embeddings J − z → J). Non-equivalent pairs {A, C}, {B, C} with equal marked decks:
0 of 360 in K₂[P₄], 0 of 360 in 2K₁[P₄], 0 of 1536 in K₂[P₅], 0 of 14238 in P₃[P₄], 0 of 45472 in
K₃[P₄] (all exhaustive in C); 0 of 490302 in P₄[P₄] (exhaustive: 5034 sets C up to Γ, 110 s,
argument `full`); samples: 0 of 20842 in P₅[P₄] (40 sets C), 0 of 5504 in P₄[P₅] (40), 0 of
158874 in C₅[P₄] (12). This tests the conclusion, not the proof: in the sampled cases a
random C is far from the structured configurations the proof has to exclude; the exhaustive cases (N ≤ 16) are a
script-level confirmation of the statement for those six graphs, independent of Theorem S.

### Theorem S12 (regular outer graph, arbitrary prime block; sketch)

Let K be a prime graph on at least 4 vertices (no condition on Aut(K)), and J₀ a graph on
N₀ ≥ 3 vertices that is card-rigid at every vertex (for example regular). Then MDS holds for
J = J₀[K].

*Paper proof.* Γ = Aut(K) ≀ Aut(J₀) and every W − M_k is h.e. (Theorem S7, steps (2), (3)). Let
T(k) be the class of the cell function of (A, C) on block k modulo Aut(K), and s the exchange
of the cells A − C, C − A; the M_k-exchange of Corollary S4 replaces T(k) by sT(k). Suppose the
pairs are not equivalent. By Corollary S4 at every block, {B, C} is equivalent to the pair
with vector T^{@k} (twist ′ := s), which is not equivalent to T. By the twist lemma, sτ ≠ τ
and either (i) T is constant τ, or (ii) T = τ on I₁ and sτ on I₂ with |I₁| = |I₂| = a ≥ 2.
Fix i ∈ I₁ (in case (i) I₁ = V₀) and let X″ = (J; ε_{M_i}{A, C}); it is isomorphic to X_B, so it
has the deck of X_A, and its vector is T^{@i}. Choose a block j ≠ i, j ∈ I₁, and
Q = X″[W − M_j]; |Q| < N, so by Claim 1 X_A has an induced copy of Q. Every embedding of J[W − M_j] in J is the
restriction of an element of Γ, so that copy is some X_A[W − M_{j′}], and the block classes
of Q and of X_A[W − M_{j′}] agree as multisets up to s. In case (i): Q has one block of class
sτ and N₀ − 2 ≥ 1 of class τ, X_A[W − M_{j′}] has N₀ − 1 ≥ 2 blocks of class τ. In case (ii): Q
has multiplicities (a − 2, a + 1) on (τ, sτ), X_A[W − M_{j′}] has (a − 1, a) or (a, a − 1).
Neither matches, up to s. Contradiction. ∎

So for a regular outer graph the M-exchange of Corollary S4 (the connected form of r36's
chirality question) is excluded by one more Kelly count, with no hypothesis on Aut(K);
N₀ ≥ 3 is needed (for N₀ = 2 a single block carries no orientation relative to the rest, and
only the exponent condition of Theorem S7 is available). Control (`check_S12_chiral_blocks.py`,
5 min): K = C₆ (prime, Aut = D₆), block marks a = {0, 1, 3}, c = {1, 2, 4} (c is a rotation of a
and no automorphism of C₆ swaps them), X_A with (a, c) on every block against the exchange at
one block. In K₃[C₆], P₃[C₆], C₄[C₆] the pairs are not equivalent and the marked decks differ,
as the theorem requires; they have no card in common, so this is a weak control (the two
decks are far apart, the count in the proof is not stressed). For N₀ = 2 (K₂[C₆], 2K₁[C₆],
outside both theorems) the decks differ as well.

**General block graph K in Theorem S11.** The proof uses only this of P_m: K is prime on ≥ 4
vertices, and there is a pair {z, w} ⊆ V(K), invariant under Aut(K), such that every
isomorphism K − z − w → K − v₁ − v₂ with [v₁ ~ v₂] = [z ~ w] extends to Aut(K). With these
properties Lemma S9 and the twist lemma go through verbatim for J₀[K], and the transitive
case is Theorem S12 (N₀ ≥ 3) or Theorem S7 (N₀ = 2, needs exponent ≤ 2). Among the small
graphs I looked at (`check_S11_general_K.py`) only paths have such a pair: the bull and the
asymmetric 6-vertex graph of section 5 have none, and in C₅ every pair is split-rigid but
none is invariant under Aut(C₅) = D₅.

Inputs of this sketch: Claim 8 (product count), Theorem S and its corollaries (S2), (S4),
Theorem S7, Lemma S9, the twist lemma. No script fact is used; the scripts are controls
(`check_S9_endpairs.py`: Lemma S9 and |Γ| = 2^{N₀}|Aut J₀| on P₅[P₄], P₄[P₅], P₃[P₆] and A[P₄]
for an asymmetric A on 6 vertices). The family contains graphs J with J, Jᶜ connected that
are card-rigid at no vertex, of every order N₀·m with N₀ ≥ 4, m ≥ 4 (J₀ connected and
co-connected), with Aut(J₀) arbitrary. It is the first infinite family of this kind for
which a sketch of MDS exists in this round's files that I read; every member has modules
(the blocks), which the argument uses in an essential way.

### Claim 9 (split-rigid sets exist where h.e. sets cannot)

Scripts `check_split_rigid.py`, `check_split_rigid_blocks.py` (three named graphs; all
embeddings of J[U] in J by backtracking, compared with the restrictions of Aut J):
- **P₄[P₄]** (16 vertices, |Aut| = 32, card-rigid at no vertex) and **C₅[P₄]** (20 vertices,
  |Aut| = 320, card-rigid at no vertex). In a block p₁p₂p₃p₄: R = {p₁, p₄}, R = {p₂, p₃},
  R = {p₁, p₂, p₃}, R = {p₁, p₂, p₄} and their mirror images satisfy (SR); none of these U is
  h.e. (64, 64, 32, 32 non-extendable embeddings in P₄[P₄]). R = {p₁, p₂} and R = {p₁, p₃} fail
  (SR). No 2-set meeting two blocks satisfies (SR). The union of the end pairs of two blocks
  satisfies (SR).
- **P₁₂**: R = {1, 12} and R = {1, 2, 11, 12} satisfy (SR); R = {1, 2}, {6, 7}, {1, 6} do not.

So for J = P₄[P₄] or C₅[P₄], Theorem S gives the MDS conclusion for every C and A, B ∈ Ω such
that some block has p₁, p₄ in one cell of (A, C), or p₂, p₃ in one cell, or any three of its
vertices in one cell. By (S2), (S3) the remaining mark patterns are confined to the common
candidates of the six sets of a block (and of the unions over blocks). I did not work out
whether that intersection always reduces to the class of {A, C}: the equivalence of two
twisted pairs may use an automorphism of J₀ or the exchange of A and C, so it is not a
block-local question. Theorem F applies in C₅[P₄] only when a whole block lies in one cell.

### Claim 10 (a new necessary condition for a counterexample, N6)

Let the pair be non-equivalent with equal marked decks. Then for every R inside a cell of
(A, C) (and every 2-set R = {z, w} for which {tA, tC} is not equivalent to {B, C}) there are
V and marked isomorphisms f₁ : X_A[U] → X_B[V], f₂ : X_A[R] → X_B[W − V] with f₁ **not**
extendable. For |R| = 1 this is N5. For R = {z, w} it is implied by N5 unless the pair is
*mutually flipped*: every non-extendable marked card map φ at z has
w ∈ N_J(z) Δ φ⁻¹N_J(φ̂z), and the same with z and w exchanged. For a mutually flipped pair N6
asks for a non-extendable isomorphism of two-vertex-deleted structures that is not the
restriction of a card map with matching complement.

**Characterisation of (SR) for |R| = 2 (J-level, no marks).** U = W − {z, w} satisfies (SR) iff
(i) every non-extendable card map at z flips w and every one at w flips z, and (ii) every
bijection σ whose defect graph is a double star at {z, w} lies in Γ·(z w). (A bijection that
respects the cut has defect graph ∅, a star at z or w missing the other vertex, or a double
star; its restriction to U extends iff σ ∈ Γ ∪ Γ·(z w).)

*Paper proof.* Theorem S, contrapositive. For the last part: if φ : J − z → J − v does not flip
w, then φ|_U has complement {v, φw} with the adjacency of {z, w}, and it is non-extendable,
since an extension γ would make γ⁻¹φ a card map fixing U pointwise, which is the identity or
the twin transposition (Claim 6, case |R| = 2). ∎

## 3c. Part III: the Boolean lattice that does exist (sides of bipartitions)

Möbius inversion fails on "sets on which σ is a partial isomorphism" (Claim 5). It works on
"sets that σ puts on one side of a cut", and there every bijection has Boolean structure, not
only the automorphisms.

**Definitions.** X is one of the four cells of (A, C). 𝔖_Y = {σ ∈ Sym(W) : σ{A, C} = {Y, C}}
(mark-preserving bijections; no condition on J). D_σ = J Δ σ⁻¹J is the defect graph of σ, V(D_σ) its set of non-isolated
vertices; σ is an isomorphism X_A → X_Y iff D_σ = ∅. For S ⊆ X a *side selection* of σ in S is
a set R₀ ⊆ S such that every edge of D_σ has exactly one end in R₀. Put

  κ_S(σ) = [S ⊆ V(D_σ)]·Σ_{R₀ side selection in S} (−1)^{|S − R₀|}.

κ_S(σ) ≠ 0 requires D_σ bipartite, every vertex of S defective, and one side of every
component of D_σ inside S.

### Lemma NW-V (vertex form of the Nash-Williams lemma, cell version)

Let the marked decks be equal and N ≥ 3. For every non-empty S ⊆ X

  Σ_{σ ∈ 𝔖_A} κ_S(σ) − Σ_{σ ∈ 𝔖_B} κ_S(σ) = (−1)^{|S|}·(g − |Iso(X_A, X_B)|),

and isomorphisms contribute 0 to both sums. So if the pairs are not equivalent, every
non-empty S ⊆ X has a mark-preserving bijection that is not an isomorphism, with bipartite
defect graph covering S and one side of each component inside S; the signed number of them
(A → A against A → B) is (−1)^{|S|} g.

*Paper proof.* For ∅ ≠ R ⊆ X and U = W − R let c_Y(R) = #{σ : σ|_U ∈ M_U(Y), σ|_R ∈ M_R(Y)}.
Pairs (f₁, f₂) of marked embeddings with complementary images are exactly such σ, so
c_A(R) = c_B(R) by Claim 8. Each of σ|_U, σ|_R respects the unordered pair in the straight or
in the crossed order. If the two orders agree, the size count gives σ ∈ 𝔖_Y (as in (S1)). They
cannot disagree: for R ⊆ A − C, "straight on U, crossed on R" gives σ(A ∩ U) = Y ∩ σU with
σR ∩ Y = ∅, so d − |R| = d; the other cases are the same count. So the condition is σ ∈ 𝔖_Y. The
J-condition is: every edge of D_σ joins U and R. So c_Y(R) = #{σ ∈ 𝔖_Y : R ∈ ℛ(σ)},
ℛ(σ) = {R ⊆ X : every edge of D_σ has exactly one end in R}, and this formula also gives
c_Y(∅) = |Iso(X_A, X_Y)|. ℛ(σ) is the disjoint union of the intervals [R₀, R₀ ∪ (X − V(D_σ))]
over side selections R₀ ⊆ X. For an interval [L, H],
Σ_{R ⊆ S} (−1)^{|S−R|}[L ⊆ R ⊆ H] = [L ⊆ S]·[S ∩ H = L]·(−1)^{|S−L|}, and S ∩ H = L means
S ∩ (X − V(D_σ)) = ∅. Hence Σ_{R ⊆ S} (−1)^{|S−R|} c_Y(R) = Σ_{σ ∈ 𝔖_Y} κ_S(σ). The left side, taken
for A minus B, is (−1)^{|S|}(c_A(∅) − c_B(∅)). An isomorphism has V(D_σ) = ∅ ⊉ S. ∎

Controls without marks (X = W, S non-empty and proper). By hand: K₂ against 2K₁, S = {z}:
0 − 2 = −|Aut K₂|; 3-cycle against transitive triple, S = {z}: 0 − 3 = −3. By brute force over
Sym(W) (`check_nwv.py`): Stockmeyer's tournaments M₂, N₂ on 5 points (equal decks, not
isomorphic, |Aut| = 1): the identity holds at all 30 sets S; P₅ against itself: holds;
P₅ against K_{1,4} (not hypomorphic): fails at 28 of 30 sets, as it should. So the lemma holds
in a setting where reconstruction fails; it is an identity, not a contradiction.

**Levels 1 and 2.** For S = {z}: κ = [D_σ is a non-empty star centred at z], and the lemma is
Claim 4. For S = {z, w} ⊆ X write, for Y ∈ {A, B}: s_Y(z→w) for the number of σ ∈ 𝔖_Y whose
defect graph is a star at z having w as a leaf; s_Y(z↛w) for stars at z without w; and q_Y(zw)
for *double stars* (every defect edge has exactly one end in {z, w}, and both z and w are
defective). Then κ_{zw} = [double star] − [star at z through w] − [star at w through z], and
for a non-equivalent pair, with level 1 (s_B(z) − s_A(z) = g):

  q_B(zw) − q_A(zw) = g − (s_B(z↛w) − s_A(z↛w)) − (s_B(w↛z) − s_A(w↛z)).

This is the two-vertex balance equation. Theorem S (S1) for R = {z, w} is the case where no
star misses the other vertex and the only double stars are γ·(z w), γ ∈ Γ.

### Theorem NW (criterion from the lemma)

Let the marked decks be equal. If for some non-empty S ⊆ X no σ ∈ Sym(W) with σC = C or
σA = C has: D_σ ≠ ∅, S ⊆ V(D_σ), and a side selection inside S, then the pairs are equivalent.

*Paper proof.* Both sums in Lemma NW-V are empty, so g = |Iso(X_A, X_B)|. ∎

For S = {z, w} the hypothesis reads: no non-extendable card map at z flips w, none at w
flips z, and there is no double star at {z, w}. It is complementary to (SR) for R = {z, w},
which asks that every such card map flips the other vertex. The lemma interpolates.

**Why there is still no Müller inequality.** In edge reconstruction a permutation serves one
set F. Here σ serves every S with R₀ ⊆ S ⊆ X ∩ V(D_σ), up to 2^{|X ∩ V(D_σ)|} sets, and the
bijections that serve large S have large defect graphs; their number is not bounded by |Γ|.
The pigeonhole gives only: Σ_σ #{S served by σ} ≥ 2^{|X|} − 1, the sum over non-isomorphisms in
𝔖_A ∪ 𝔖_B with bipartite defect graph.

**Answer to question 1 of the task, in final form.** "Edge subsets" are replaced by subsets
S of a cell of (A, C), read as the side of a cut; "σ maps F into the other graph" is replaced by "the
defect graph of σ is bipartite with a side in S and covers S"; the signed count is over all
mark-preserving bijections, and Γ does not appear in it at all (automorphisms contribute 0
for S ≠ ∅). The Γ-count of Part I is constrained only modulo non-extendable embeddings.

## 3d. Comparison with the literature (question 3)

Reading levels are those of section 1; nothing below was re-read this round.

| Edge setting (literature) | Marked vertex setting (this file) |
|---|---|
| Kelly's lemma for edge subgraphs: every F with fewer edges has equally many embeddings | Claim 1: every marked structure on fewer vertices has equally many **induced** embeddings |
| A permutation σ has one agreement set E(G) ∩ σ⁻¹E(H); "σ embeds F" is "F ⊆ that set" | Claim 5: the sets on which σ is a partial isomorphism form an independence complex, a simplex pair only for σ ∈ Γ |
| Nash-Williams lemma ([NW] via Maynard–Siemons; [T] Lemma 1; [ACKR] Thm 2.1): the signed number of σ with exact agreement set F is ±\|Aut\| | Claim 2: the same for γ ∈ Γ **plus** a signed count of non-extendable embeddings. Lemma NW-V: an exact analogue on sides of cuts, valid for all bijections |
| Müller [M], [ACKR] Cor 2.4, 2.5: 2^{m−1} > n! (or > \|G\|/\|G_Y\|) forces reconstructibility | Theorem M: 2^{\|T−S\|} ≤ n_S ≤ 6\|Γ\| always holds and bounds a distinguishing set from above; no contradiction. In Lemma NW-V one bijection serves up to 2^{\|X ∩ V(D_σ)\|} sets |
| Lovász [L]: m > ½·C(n,2), by counting embeddings into the complement | None: complementation maps MDS to itself. The size argument survives only as Claim 3(a) (one cell may be missing) |
| Krasikov–Roditty balance equations on modified decks (UNVERIFIED) | Claim 4 (delete z and re-attach it) and the two-vertex equation of Part III |
| Tutte 1979 / Kocay's lemma: products of counts give spanning disconnected subgraphs (not read) | Claim 8 and Theorem S: products give bipartition types; with a common J and vertex marks nothing about the unknown is lost |
| Godsil–Krasikov–Roditty 1987, k-edge-deleted decks (UNVERIFIED) | Not transplanted: a k-vertex-deleted marked deck is weaker than the marked deck |

Bollobás 1990 (almost every graph is reconstructible, from three cards) and Müller's
probabilistic vertex result are statements about asymmetric graphs; in MDS Γ ≠ 1 is forced
(A ≠ C), and they do not apply. Both are UNVERIFIED here. `groups_and_harmonic.md` records
that Thatte (2000) found subgroups G ≤ S_n for which G-edge reconstruction of a path fails;
that is the edge-side analogue of the present situation, where the group is Γ and the deck is
taken modulo partial isomorphisms.

## 4. Sanity tests

- **Symmetric 0/1 adjacency** is used in three places: Claim 3(a) (the mark of a vertex is a
  vertex subset, and a deletion removes at most one element of it); the term T_2 (the pair xy
  is unordered, r35 Claim 2); and Theorem S and Lemma NW-V (marks are vertex sets, so a
  bipartition of W keeps all of the unknown, and for a side inside a cell the size count
  removes the mixed orders). Claims 1, 2, 5, 8 and Theorem M(a) use nothing about graphs. Lemma NW-V
  without marks holds for tournaments (hand check), so it cannot prove anything alone.
- **Tournaments.** Marks are out-neighbourhoods, the pair is ordered, T_2 disappears, and
  Claims 1–3, 8 and Theorems F, M, S hold verbatim with conclusion b ∈ SaS. All three theorems
  are conditional on a rigidity hypothesis ((SR), balance), so Stockmeyer's pairs are not
  contradicted: there the hypotheses must fail. I did not test (SR) on a tournament. Claim 5's
  identity holds for the 3-cycle against the transitive triple with non-Boolean terms (hand
  check). No step of Part I fails for tournaments, which is why Part I cannot close the
  residual case; Theorem S escapes this objection only through its hypothesis.
- **Kocay's 3-uniform hypergraphs.** The mark of x is its link graph on W. Compatibility of γ
  on U is a condition on pairs inside U, so the sets on which γ is compatible form a flag
  complex and not an interval: Claim 2(a) has no trace, and Claim 3 fails (deleting z removes
  deg_link(z) elements of the mark). In Theorem S the bipartition forgets the link edges
  between V and W − V, so "A′ ∩ U = A ∩ U and the type on R agrees" no longer determines A′.
- **Theorem S11 against the three warnings.** Symmetric adjacency enters twice: "J₀ regular
  ⇒ card-rigid" (the neighbours of the deleted vertex are the vertices of degree d − 1; in a
  regular tournament the in- and out-neighbours of the deleted vertex both change score and
  the step fails), and Lemma S9 (the end pair of a path is recognised by what its removal
  leaves; a transitive tournament has no such pair with only one non-trivial automorphism of
  the two-point remainder). The twist lemma and Claim 8 use no graph property. For a
  3-uniform hypergraph the blocks of a product are not modules for the link marks. An infinite
  J₀ breaks the count in Theorem S7 step (2) (b(|K| − 1) ≤ 1) and Kelly counts altogether.
- **Vertex-transitive J.** J is regular, every W − z is h.e., Theorem F applies with one card
  (r35 Theorem 8′). Large Ω and large orbitals only make n_S large, which is harmless: the
  pigeonhole is not used.

## 5. Outcome

**An explicit obstruction to the Müller method (Part I), the correct vertex form of the
Nash-Williams identity (Part III), and a paper proof under a stated hypothesis (Part II,
Theorem S), with the MDS conclusion for two infinite classes of lexicographic products
(Theorems S11, S12). Everything is a sketch; the residual case for prime J is untouched.**

1. Claim 2: the exact Nash-Williams identity for marked decks. Signed trace count over Γ =
   top term + signed count of non-extendable marked embeddings, weighted by |Γ_(U)|.
2. Theorem F: equal marked decks and one balanced set U whose complement contains no defect
   set give equivalence. New forms: U ⊇ three cells of (A, C); |W − U| < δ(Ω).
3. Theorem M: the Müller-type bound 2^{|T−S|} ≤ n_S ≤ 6|Γ| for minimal Γ-distinguishing sets,
   and the band criterion. True, and of no use in the residual case, for the stated reason.
   There is no Lovász-type density statement (complement symmetry).
4. Claim 6: in a card-rigid-nowhere graph every proper h.e. set misses at least 4 vertices;
   sharp (C₅[P₄]).
5. Claim 5: the complete vertex-deck identity holds for tournaments and 3-graphs too.
6. **Lemma NW-V and Theorem NW** (Part III): the Nash-Williams identity in the form that is
   valid for the vertex deck: a signed count of mark-preserving bijections with S-sided
   bipartite defect graph equals (−1)^{|S|} g, for every non-empty S in a cell. Level 1 is
   N5 / Claim 4; level 2 is a new two-vertex balance equation. No Müller inequality follows.
7. **Theorem S**: equal marked decks and one split-rigid set U give {B, C} ∈ Γ·𝒜, a list of at
   most 2|Aut J[W − U]| explicit pairs; equivalence when W − U lies in one cell; for
   |W − U| = 2 the only alternative is the pair with the two marks transposed. Split-rigid
   sets of co-size 2 and 3 exist in P₄[P₄], C₅[P₄] and paths (one script), all card-rigid
   nowhere.
8. **Theorem S7 / Corollary S5**: MDS holds for every J = J₀[K] with K prime, Aut(K) of
   exponent ≤ 2 and J₀ card-rigid at one vertex, for all C, A, B (sketch, proof on paper;
   C₅[P₄] also by script facts). With K = P_m and J₀ regular, connected and co-connected,
   these graphs are connected, co-connected and card-rigid nowhere. Corollary S4 identifies
   the general alternative when the complement is a module: the R-exchange, a half-swap in a
   connected J.
9. **Lemma S9, Theorem S11** (with Corollaries S8, S10 as special cases): in J₀[P_m] (any J₀,
   m ≥ 4) the end pair of every block is split-rigid (paper proof). The one-block twists
   that Theorem S leaves open are compared across blocks (twist lemma): either they are
   excluded or Aut(J₀) is transitive, and then Theorem S7 applies. Result: **MDS for every
   J₀[P_m], N₀ ≥ 2, m ≥ 4** (sketch, paper proof only).
10. **Theorem S12**: MDS for J₀[K] with K any prime graph on ≥ 4 vertices and J₀ card-rigid
   everywhere (e.g. regular), N₀ ≥ 3. The block exchange left open by Corollary S4 is
   excluded by the twist lemma and one Kelly count on a block complement.

**What is not claimed.** Nothing is checked, and Theorems S, S7, S11 and Lemma S9 were written
and read by one agent in one sitting; they need a referee before anyone builds on them. I
have no argument that a graph of the residual case without modules has a split-rigid set. The graphs of Theorem S7 have a proper h.e. set (the complement
of a block), so they are outside the residual case if that is read as "no proper h.e. set";
they were not covered before because the trace on that set is not injective on Ω (r35
Cor 13a). For a prime J (no module) only Theorem S with its list of twisted candidates is
available.

**Missing statement (fully quantified), in the form Theorem S needs.** *(Q1)* For every
finite graph J on at least 12 vertices with J and Jᶜ connected, Aut(J) ≠ 1, that is
card-rigid at no vertex, there are two vertices z ≠ w such that every isomorphism
J − z − w → J − v₁ − v₂ with [v₁ ~ v₂] = [z ~ w] is the restriction of an automorphism of J.
By Claim 10 this says: some pair is mutually flipped and has only the trivial double stars.
It holds in every J₀[P_m] (Lemma S9) and in P₁₂ (script). If it holds for J, then by (S2) MDS
for (J, C, A, B) is reduced to excluding the single pair {tA, tC} with the marks of z and w
transposed, and it holds outright when z, w lie in one cell of (A, C).

**(Q1) fails without the hypotheses "N ≥ 12, Aut(J) ≠ 1"** (`check_S11_general_K.py`): the
asymmetric graph on 6 vertices with edges 01, 12, 23, 34, 15, 25 is connected, co-connected,
card-rigid at no vertex, and W − R satisfies (SR) for **no** R with 1 ≤ |R| ≤ 4. For MDS this
graph is irrelevant (Γ = 1, so A ≠ C is impossible), but it shows that split-rigid sets are
not a general feature of card-rigid-nowhere graphs: (Q1) is a guess, with no evidence for
prime J with Γ ≠ 1 beyond paths. The bull (card-rigid at one vertex) has no split-rigid pair
either. What a counterexample to MDS must violate is only the marked form (Claim 10: for
every R in a cell, some non-extendable pair (f₁, f₂) respects the marks), and that is the
statement to attack for prime J. For J with a module, Corollary S4, Theorem S7 and the twist
lemma are the tools.

The equivalent counting form of MDS itself is Claim 4: for some z,
|Aut(J; {B, C})|·c*_z(B) = |Aut(J; {A, C})|·c*_z(A). It is a reformulation, not a reduction.

## 6. Continuation

0. **Use the two-vertex balance equation.** It is exact and has three kinds of terms (stars
   through the other vertex, stars missing it, double stars). A double star at {z, w} is a
   bijection that is an isomorphism off the edges between {z, w} and the rest; Kocay's
   open-orbit analysis (r35 Claim 12) should describe it as a pair of interleaved orbits.
   The aim: a class of J where double stars are forced to be γ·(z w), which makes the
   equation contradict g > 0 at any pair in a cell that no card map separates.
1. **Mutually flipped pairs.** By Claim 10, N6 is new information only at pairs z, w that
   every non-extendable card map at either vertex flips. Describe these pairs with Kocay's
   open orbit (r35 Claim 12: the flip set of φ is N_J(z) Δ φ⁻¹N_J(v)); in P₄-blocks they are
   the end pair and the middle pair, exactly the split-rigid ones. The exact question: in a
   card-rigid-nowhere graph, is a mutually flipped pair split-rigid? (True in the three named
   graphs; no argument. Small graphs can have no split-rigid set at all, see section 5.)
2. **Beyond J₀[P_m].** Theorem S11 closes J₀[P_m] on paper. Its three ingredients are
   separate: (i) a split-rigid pair inside each block (Lemma S9; needs K with a pair whose
   removal is recognisable, to be redone for other prime K); (ii) the twist lemma (abstract,
   reusable); (iii) Theorem S7 for the transitive case (needs exponent ≤ 2 in Aut(K)). A
   referee should re-derive Theorem S, (S2) and Lemma S9 first: everything rests on them.
   More generally: J with a module M
   and W − M split-rigid reduces MDS to excluding the M-exchange (Corollary S4); that is a
   chirality statement for (J[M]; A ∩ M, C ∩ M) relative to J, the connected analogue of r36's
   CS, and r36's arguments (Kelly-achiral against achiral) should be re-read in that form.
3. **More products.** Claim 8 covers every tuple of small types with union W. The bipartition
   is the strongest two-piece form; whether a three-piece cover with prescribed overlaps
   yields a rigidity notion weaker than (SR) is open.
4. Formal candidates, if Lean-first resumes: Claim 8 (finite double count over subsets, the
   same shape as the checked Kelly steps); Theorem S given Claim 8 (pure bookkeeping on
   finsets); Claim 2(a) with Theorem M(a) (a finite group acting on a finite set); Claim 6(b)
   (finite case analysis). None of these closes a step.
