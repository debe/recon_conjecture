# r38 line "orbitals": MDS through permutation groups, orbitals and coherent configurations

Status: **sketch**. Nothing here is checked, nothing was formalised, and MDS is not closed.
"Paper proof" means an argument written out in this file and reviewed by nobody. Four
scripts on hand-built graphs are controls (`check_example_m.py`, `check_reach.py`,
`check_two_gadget.py`, `check_example_x.py` in this directory); no enumeration, no sampling. Lean was not used
(suspended for this round by the brief).

## 1. What I read

Repository files:
- `r38_marked/brief.md` (in full); `CLAUDE.md` §1–3; `docs/lean-first.md` (first 80 lines).
- `r35_research/double_coset/notebook.md` (in full: Claims 1–15, Theorem 8′, Theorem 14, N1–N5,
  Part II) and `referee_2.md` (lines 1–150).
- `r36_chirality/relevance/notebook.md`: §2 definitions, Lemma 1, Lemma 2, Lemma 3 (statement
  and first half of the proof), Proposition 8, Corollary 8a. `r36_chirality/odd_order/referee.md`:
  only the lines defining (R1), (R2).
- `r37_nogap/profile_marking/notebook.md`: section headings only; its `referee.md` lines 1–120
  (verdicts on Theorem N, Theorem R, Claims 5–7, 9).
- `notes/literature/r35_repeated_card_sources.md` and `notes/literature/hom_counts_and_logic.md`:
  searched by keyword only (pseudo-similarity entries A1–A7; S4 Dell–Grohe–Rattan; the open
  item "hypomorphic ⇒ colour-refinement equivalent?" at line 451).

Literature, with reading level:
- S. Evdokimov, I. Ponomarenko, *Separability number and schurity number of coherent
  configurations*, Electron. J. Combin. 7 (2000) R31. Bibliographic data confirmed by a web
  search on 2026-12-23; text **not read**. Used only for vocabulary (schurian, separable).
- H. Dell, M. Grohe, G. Rattan, *Lovász meets Weisfeiler and Leman*, ICALP 2018, LIPIcs 107,
  40:1–40:14. Abstract level only (web search 2026-12-23). Not used in any proof; Claim O10
  argues the one fact I need directly.
- **UNVERIFIED, from memory, not used in any proof:** P. J. Cameron, *Permutation Groups*
  (LMS Student Texts 45, 1999) for orbitals, paired orbitals and rank; D. G. Higman's coherent
  configurations and Wielandt's 2-closure; Lauri's pseudo-similarity survey (digest A7,
  secondary); Nýdl and Spinoza–West on reconstruction from k-vertex decks (cited in §5 only
  as the reason I do not claim more). I did not use any result of Babai.
- Tutte 1979 (characteristic polynomial) is **no longer needed** for r35 Claim 5: see O7(b).
- Kocay 1984b and r35 Claims 2, 4, 8, 12, 13 are used as stated in the r35 notebook.

## 2. Definitions and notation

J is a finite graph on W, Γ = Aut(J), C ⊆ W, d = |C|, S = Γ_C, Ω = Γ·C, N = |Ω|. A = aC, B = bC
with a, b ∈ Γ, A ≠ C. Put A* = a⁻¹C and B* = b⁻¹C. [g] = SgS ∪ Sg⁻¹S is the symmetrised double
coset; MDS says b ∈ [a]. The class [a] is *self-paired* if a⁻¹ ∈ SaS. k₀ = ⌊(|W| − 1)/2⌋.

- **Card groupoid.** For z, v ∈ W, 𝒦(z, v) = {τ ∈ Sym(W) : τz = v and τ|_{W−z} is an isomorphism
  J − z → J − v}. 𝒦(v, w)·𝒦(z, v) ⊆ 𝒦(z, w), and 𝒦(z, v)⁻¹ = 𝒦(v, z). Γ ∩ 𝒦(z, v) = {γ ∈ Γ : γz = v}.
  𝒦_C(z, v) = {τ ∈ 𝒦(z, v) : τC = C}; Γ ∩ 𝒦_C(z, v) = {s ∈ S : sz = v}. For τ ∈ 𝒦(z, v):
  τ ∈ Γ iff τN_J(z) = N_J(v).
- **(J; C) is card-rigid at z** if 𝒦_C(z, v) ⊆ Γ for every v: every isomorphism of coloured
  cards (J − z; C − z) → (J − v; C − v) extends to an automorphism of J. (An isomorphism of
  coloured cards has z ∈ C iff v ∈ C by size, so its extension by z ↦ v lies in 𝒦_C(z, v).)
  J card-rigid at z (r35) is the case C = ∅ and implies it.
- **Ordered-bicoloured graph** (L; P, R) as in r36. For an ordered-bicoloured Q,
  t_Q(P, R) = #{U ⊆ W : (J[U]; P ∩ U, R ∩ U) ≅ Q}; Q̄ is Q with the colours exchanged, so
  t_Q̄(P, R) = t_Q(R, P). τ_Q = t_Q + t_Q̄, δ_Q = t_Q − t_Q̄.
- **Rooted marked pattern** 𝔭 = (F, r, M): a graph F, a root r, M ⊆ V(F); its size is |V(F)|.
  For D ⊆ W, Φ^𝔭_D ∈ ℝ^W, Φ^𝔭_D[w] = #{induced embeddings ι : F → J with ι(r) = w and
  ι⁻¹(D) = M}. Φ^𝔭_{gD} = P_g Φ^𝔭_D for g ∈ Γ, so Φ^𝔭_C is S-fixed. 𝒦₁^{(k)}(C) ⊆ (ℝ^W)^S is the
  span of the Φ^𝔭_C with size ≤ k. (ℝ^W)^S is the space of functions constant on S-orbits.
- **Tree polynomials.** 𝟙 and 1_C have size 1; if Φ, Φ′ are tree polynomials then so are A_JΦ
  (size + 1) and the entrywise product Φ∘Φ′ (sizes add, minus 1). 𝔉_k(C) is the span of those
  of size ≤ k and 𝔉(C) = ⋃_k 𝔉_k(C). Each is a count of homomorphisms of a rooted tree with
  some vertices sent into C, hence a combination of vectors Φ^𝔭_C of no larger size:
  𝔉_k(C) ⊆ 𝒦₁^{(k)}(C).
- T : ℝ^Ω → ℝ^W, e_{A′} ↦ 1_{A′}. P_μ is the spectral projection of A_J at the eigenvalue μ.

## 3. Claims

### O1 (marked cards and the card groupoid)

The marked card of (J; {A, C}) at z is isomorphic to the marked card of (J; {B, C}) at v iff
some τ ∈ 𝒦(z, v) has τ{A, C} = {B, C}. Call τ of *fix type* if τA = B, τC = C and of *swap
type* if τA = C, τC = B.

*Paper proof.* A marked isomorphism θ maps A − z to B − v (or to C − v); |A| = |B| = |C| = d
gives z ∈ A iff v ∈ B (resp. v ∈ C), so θ ∪ (z ↦ v) maps A to B (resp. C). Likewise for C.
(This is the count in r35 Claims 8 and 12c.) The converse is restriction. ∎

### O2 Theorem (thickened double cosets; answer to question 1)

(a) A fix-type τ ∈ 𝒦(z, v) exists iff b ∈ 𝒦_C(z, v)·a·𝒦_C(b⁻¹v, a⁻¹z). Precisely: τ is of fix type
iff τ ∈ 𝒦_C(z, v) and σ := b⁻¹τa satisfies σC = C; then σ ∈ 𝒦_C(a⁻¹z, b⁻¹v) and b = τaσ⁻¹.
(b) A swap-type τ ∈ 𝒦(z, v) exists iff b ∈ 𝒦_C(a⁻¹z, v)·a⁻¹·𝒦_C(b⁻¹v, z). Precisely: τ is of swap
type iff ρ := τa ∈ 𝒦_C(a⁻¹z, v) and σ := b⁻¹τ ∈ 𝒦_C(z, b⁻¹v); then b = ρa⁻¹σ⁻¹.
(c) In (a): τ ∈ Γ iff σ ∈ Γ iff τ, σ ∈ S, and then b ∈ SaS. In (b): τ ∈ Γ iff ρ ∈ Γ iff σ ∈ Γ,
and then b ∈ Sa⁻¹S.
(d) Hence equality of the marked decks says: there is a bijection π of W such that for every
z, b lies in 𝒦_C(z, πz)·a·𝒦_C(b⁻¹πz, a⁻¹z) ∪ 𝒦_C(a⁻¹z, πz)·a⁻¹·𝒦_C(b⁻¹πz, z). This is SaS ∪ Sa⁻¹S
with S replaced, at each card, by pointed pieces of the card groupoid 𝒦_C of the
**one-coloured** graph (J; C). In a failure of MDS no factor that occurs lies in Γ.

*Paper proof.* a and b are automorphisms of J, so for τ ∈ 𝒦(z, v) the map b⁻¹τa sends a⁻¹z to
b⁻¹v and preserves adjacency on pairs avoiding a⁻¹z: b⁻¹τa ∈ 𝒦(a⁻¹z, b⁻¹v). Similarly
τa ∈ 𝒦(a⁻¹z, v) and b⁻¹τ ∈ 𝒦(z, b⁻¹v). (a) τA = B iff b⁻¹τaC = C; τC = C iff τ ∈ 𝒦_C. Conversely
b = τaσ⁻¹ with τC = C = σC gives τA = bσC = B. (b) τA = C iff τaC = C; τC = B iff b⁻¹τC = C.
Conversely b = ρa⁻¹σ⁻¹ gives τ := ρa⁻¹ = bσ with τA = ρC = C and τC = bσC = B. (c) Γ is a
group containing a, b. ∎

Where symmetric adjacency is used: only in (b), which exists because the pair {A, C} is
unordered (r35 Claim 2: exchanging x and y keeps the bit ε). O1–O2 themselves hold for any
relational structure J.

### O3 Corollary (one colour suffices; replaces N5 by N5′)

(a) If (J; C) is card-rigid at **one** vertex z, then MDS holds for (J, C, A) and every B ∈ Ω.
(b) More generally, call U ⊊ W *C-h.e.* if every isomorphism
(J[U]; C ∩ U) → (J[U′]; C ∩ U′), U′ ⊆ W, is the restriction of an element of S. If some C-h.e.
set U has A′ ↦ A′ ∩ U injective on Ω, then MDS holds.
(c) Degree criterion. If the set of J-degrees of the vertices in C contains no two
consecutive integers, and the same holds for W − C, then (J; C) is card-rigid at every
vertex, so MDS holds.
(d) **N5′.** In a failure of MDS the coloured graph (J; C) is card-rigid at no vertex, and
has no C-h.e. set that separates Ω. This is strictly stronger than r35 N5 (J card-rigid
nowhere, no h.e. set).

*Paper proof.* (a) Take the card map τ ∈ 𝒦(z, πz) of O1. Fix type: τ ∈ 𝒦_C(z, πz) ⊆ Γ. Swap type:
σ = b⁻¹τ ∈ 𝒦_C(z, b⁻¹πz) ⊆ Γ, so τ = bσ ∈ Γ. In both cases τ ∈ Γ maps {A, C} to {B, C}.
(b) Kelly's count for swap-coloured graphs (r35 Claim 13, r36 Lemma 2) with
Q = (J[U]; {B ∩ U, C ∩ U}): the count is ≥ 1 on the B-side (U itself), hence on the A-side:
there are U′ and an isomorphism f : J[U] → J[U′] with f{B ∩ U, C ∩ U} = {A ∩ U′, C ∩ U′}. If
f(C ∩ U) = C ∩ U′, then f = s|_U with s ∈ S and B ∩ U = s⁻¹A ∩ U, so B = s⁻¹A and b ∈ SaS. If
f(C ∩ U) = A ∩ U′, then a⁻¹f maps (J[U]; C ∩ U) to (J[a⁻¹U′]; C ∩ a⁻¹U′), so a⁻¹f = s|_U with
s ∈ S, B ∩ U = s⁻¹a⁻¹C ∩ U, B = s⁻¹a⁻¹C and b ∈ Sa⁻¹S. (a) is the case U = W − z.
(c) Let θ : (J − z; C − z) → (J − v; C − v). For u ∈ C − z, deg_{J−z}(u) = deg_J(u) − [u ~ z] lies in
the degree set of C iff u ≁ z (no two consecutive values). The same holds at v, and θ
preserves degrees and the colour, so θ(N(z) ∩ C) = N(v) ∩ C. Likewise outside C. ∎

Control (`check_example_m.py`): in Example M below, J is card-rigid at {1, 2} only, while
(J; C) is card-rigid at {1, 2, 4}. So (a) is not vacuous beyond r35 Claim 8. An instance
inside the remaining case of the brief (J and Jᶜ connected, J card-rigid nowhere, 29
symmetrised classes) is Example X, treated after O8.

### O4 Example M (question 4: one card map mixes orbitals although every listed group hypothesis holds)

J = K₄ on {1, 2, 3, 4} plus a vertex z joined to 1 and 2. Γ = ⟨(1 2), (3 4)⟩ ≅ ℤ₂². C = {1, 3}:
S = 1, Ω = {13, 14, 23, 24}, Γ is abelian and regular on Ω, S is normal, all orbitals are
self-paired, rank 4. Take a = (3 4), b = (1 2): A = {1, 4}, B = {2, 3}, [a] ≠ [b].
τ = (1 3)(2 4) ∈ Aut(J − z) = S₄ has τA = B, τC = C and τ ∉ Γ: the marked cards at z are
isomorphic. In O2(a): σ = b⁻¹τa = (1 3)(2 4) ∈ 𝒦_C(z, z). The script confirms this and that no
other pair of marked cards matches (1 of 5).

Reading. A non-extending card map mixes [a] and [b] exactly when it realises one of the
products in O2(d) with a factor outside Γ. Here z is fixed by Γ, 𝒦_C(z, z) = Aut(J − z)_C, and
mixing at z means (Aut(J − z)_C · a · Aut(J − z)_C) ∩ Γ ⊋ SaS. Abelian Γ, regular action on Ω,
normal S and self-paired orbitals constrain only the Γ-labelled deck D1 of r35 Claim 9; they
do not prevent mixing at a card. Any proof in these classes must use several cards. The
remaining claims do that through Kelly counts.

Fusion form of the deck (no pseudo-similar vertices assumed, only to state it briefly). Let
Γ̂_z = Aut(J − z) ≥ Γ_z, X = Γ·{A, C}, X′ = Γ·{B, C}. If every J − z ≅ J − v has v ∈ Γz, then the
marked decks agree iff for one z per Γ-orbit and every Γ̂_z-orbit 𝒯 on pairs of d-sets,
|X ∩ 𝒯|/|X| = |X′ ∩ 𝒯|/|X′|. (Transport the card at δz, δ ∈ Γ, to z by δ⁻¹; its class is the
Γ̂_z-orbit of δ⁻¹{A, C}, and δ⁻¹{A, C} runs over X with constant multiplicity.) D1 corresponds
to Γ_z-orbits, where X and X′ are separated; the fusion Γ_z ⊂ Γ̂_z is the only place where
information is lost. With pseudo-similar vertices one adds transport maps κ ∈ 𝒦(z, v).

### O6 Theorem H (the exchange ambiguity is resolved at half size)

Let P, R, P′, R′ ⊆ W be arbitrary and suppose (J; {P, R}) and (J; {P′, R′}) have equal marked
decks. Then:
(a) τ_Q(P′, R′) = τ_Q(P, R) for every ordered-bicoloured Q on at most |W| − 1 vertices;
(b) δ_Q δ_Q′ takes the same value on (P, R) and (P′, R′) whenever |Q| + |Q′| ≤ |W| − 1;
(c) there is ε ∈ {+1, −1} such that for **all** Q on at most k₀ vertices
t_Q(P′, R′) = t_Q(P, R) if ε = +1, and t_Q(P′, R′) = t_Q(R, P) if ε = −1;
(d) if δ_{Q₀}(P, R) ≠ 0 for some Q₀ on q₀ ≤ k₀ vertices, then (c) holds for all Q on at most
|W| − 1 − q₀ vertices, with the same ε.
For P = A, R = C, P′ = B, R′ = C: the ordered-bicoloured graphs (J; B, C) and (J; a^ε C, C)
have the same induced ordered-bicoloured subgraph counts up to k₀ vertices (note
(J; C, A) ≅ (J; A*, C) by a⁻¹). Ordered isomorphism classes (J; gC, C) correspond to the
unsymmetrised double cosets SgS.

*Paper proof.* (a) τ_Q is the number of U whose swap-coloured induced graph is the swap class
of Q (doubled if Q ≅ Q̄); Kelly's count for swap-coloured graphs gives it from the deck for
|Q| < |W|. (b) For ordered-bicoloured graphs, t_Q t_Q′ = Σ_R c^R_{Q,Q′} t_R, where R runs over
classes on at most |Q| + |Q′| vertices and c^R_{Q,Q′} is the number of pairs (U, U′) of subsets
of V(R) with U ∪ U′ = V(R), R[U] ≅ Q, R[U′] ≅ Q′. Since c^{R̄}_{Q̄,Q̄′} = c^R_{Q,Q′},
t_Q t_Q′ + t_Q̄ t_Q̄′ = Σ_R c^R_{Q,Q′} τ_R, which is deck-determined by (a). And
δ_Q δ_Q′ = 2(t_Q t_Q′ + t_Q̄ t_Q̄′) − τ_Q τ_Q′. (c) By (b) the vectors (δ_Q)_{|Q| ≤ k₀} of the two
sides have the same outer product, so they agree up to one sign ε; t_Q = (τ_Q + δ_Q)/2.
(d) δ_Q(P′, R′)·εδ_{Q₀}(P, R) = δ_Q(P, R)·δ_{Q₀}(P, R) for |Q| ≤ |W| − 1 − q₀. ∎

This is the sign computation of r35 Theorem 14 and r36 Lemma 2, freed from components. It
uses no group and no symmetric adjacency. Consequences for question 3: if [a] is self-paired
then all δ_Q(A, C) vanish and t_Q(A, C) = τ_Q/2 for |Q| ≤ |W| − 1, so nothing is lost by
symmetrising; in general only the **unsymmetrised** question remains, for subgraphs of at
most k₀ vertices (or |W| − 1 − q₀ when a small chirality witness Q₀ exists).

### O7 Proposition W (Kelly for S-fixed vector fields)

Assume equal marked decks for (A, C) and (B, C). For g ∈ Γ and u, u′ ∈ (ℝ^W)^S put
s_{u,u′}(g) = ⟨P_g u, u′⟩ (an S-bi-invariant function with s_{u,u′}(g⁻¹) = s_{u′,u}(g)).
(a) If u ∈ 𝒦₁^{(i)}(C), u′ ∈ 𝒦₁^{(j)}(C) and i + j ≤ |W|, then
s_{u,u′}(a) + s_{u,u′}(a⁻¹) = s_{u,u′}(b) + s_{u,u′}(b⁻¹). With u = 1_C:
⟨1_A + 1_{A*} − 1_B − 1_{B*}, u′⟩ = 0 for every u′ ∈ 𝒦₁^{(|W|−1)}(C).
(b) **r35 Claim 5 without Tutte.** ⟨1_A, A_J^ℓ 1_C⟩ = ⟨1_B, A_J^ℓ 1_C⟩ for every ℓ ≥ 0, from Kelly's
lemma alone. Equivalently (TᵀP_μT)[C, A] = (TᵀP_μT)[C, B] for every eigenvalue μ.
(c) There is one ε ∈ {±1} with s_{u,u′}(b) = s_{u,u′}(a^ε) for all u ∈ 𝒦₁^{(i)}(C), u′ ∈ 𝒦₁^{(j)}(C)
with i + j − 1 ≤ k₀.

*Paper proof.* (a), (c). For patterns 𝔭, 𝔭′ of sizes i, j, ⟨Φ^𝔭_A, Φ^{𝔭′}_C⟩ counts pairs of induced
embeddings with a common root image, the first marked relative to A and the second relative
to C. The pairs whose images have union U are counted by a function of (J[U]; A ∩ U, C ∩ U),
and |U| ≤ i + j − 1. So ⟨Φ^𝔭_A, Φ^{𝔭′}_C⟩ = Σ_Q c_Q t_Q(A, C) over Q on at most i + j − 1 vertices,
and ⟨Φ^𝔭_C, Φ^{𝔭′}_A⟩ = Σ_Q c_Q t_Q(C, A). Now ⟨Φ^𝔭_A, Φ^{𝔭′}_C⟩ = s(a) and
⟨Φ^𝔭_C, Φ^{𝔭′}_A⟩ = ⟨P_{a⁻¹}Φ^𝔭_C, Φ^{𝔭′}_C⟩ = s(a⁻¹). Apply O6(a) for (a) and O6(c) for (c); extend
bilinearly (ε does not depend on the patterns).
(b) u = 1_C and u′ = A_J^ℓ 1_C ∈ 𝔉_{ℓ+1}(C) in (a), with s(g⁻¹) = s(g) because A_J is symmetric:
the identity holds for ℓ ≤ |W| − 2. Write c_μ = ⟨(P_a − P_b)P_μ1_C, P_μ1_C⟩, so that
Σ_μ μ^ℓ c_μ = 0 for ℓ ≤ |W| − 2. If J has at most |W| − 1 distinct eigenvalues, Vandermonde gives
c_μ = 0 for all μ. Otherwise all |W| eigenvalues are simple, each g ∈ Γ acts on each
eigenline by ±1, and by +1 on an eigenline not orthogonal to 𝟙 (Γ fixes 𝟙; such a line
exists). For that μ₀, c_{μ₀} = 0, and Vandermonde on the other |W| − 1 eigenvalues finishes. ∎

Symmetric adjacency is used in (b) twice: walk reversal and the real spectral decomposition.
For a digraph only ⟨1_A, A^ℓ1_C⟩ + ⟨1_C, A^ℓ1_A⟩ survives. (a), (c) do not use it.

### O8 Theorem G (half-size separation implies MDS)

Let k ≤ k₀ and 𝒦 ⊆ 𝒦₁^{(k)}(C) a subspace (for instance 𝔉_k(C)). Assume equal marked decks.
(a) There is ε ∈ {±1} with ⟨1_B, u⟩ = ⟨1_{a^ε C}, u⟩ for all u ∈ 𝒦.
(b) Say that 𝒦 *separates the suborbits* if for A′, A″ ∈ Ω: ⟨1_{A′} − 1_{A″}, u⟩ = 0 for all u ∈ 𝒦
implies A″ ∈ S·A′. If some such 𝒦 separates the suborbits, then MDS holds for (J, C), every A
and every B.
(c) Sufficient conditions for (b), each with 𝒦 = (ℝ^W)^S, i.e. assuming that the indicator of
every S-orbit on W is a combination of rooted C-marked pattern vectors of size ≤ k₀:
 - S normal in Γ (equivalently Γ/S regular on Ω; includes S = 1). Then each 1_{A′} is S-fixed,
   so (a) reads B = a^ε C.
 - |C| = 1. Then ⟨1_{A′}, 1_Θ⟩ names the S-orbit Θ containing the point of A′.
 - In general: the profile (|A′ ∩ Θ|)_Θ over S-orbits Θ on W determines the S-orbit of A′ in Ω.
(d) Quarter size, any S. If every S-orbit indicator lies in 𝒦₁^{(i)}(C) with 2i − 1 ≤ k₀, then
|bΘ ∩ Θ′| = |a^ε Θ ∩ Θ′| for all S-orbits Θ, Θ′ on W: b and a^ε have the same orbit-intersection
matrix (the "collapsed adjacency matrix" of the suborbit).
(e) Computable special case. If the coarsest equitable partition of J refining {C, W − C} is
discrete and 𝔉_k(C) = ℝ^W for some k ≤ k₀, then S = 1 and MDS holds for (J, C).
(f) Larger patterns. (a)–(c) hold with k₀ replaced by K, where K = |W| − 1 if [a] and [b] are
both self-paired (then A* ∈ S·A, B* ∈ S·B and O7(a) with u = 1_C gives ⟨1_B, u′⟩ = ⟨1_A, u′⟩ for
S-fixed u′ of size ≤ |W| − 1), and K = |W| − 1 − q₀ if δ_{Q₀}(A, C) ≠ 0 for some Q₀ on q₀ ≤ k₀
vertices (O6(d)). By O6(b) with Q = Q′ the least such q₀ is the same for (A, C) and (B, C).

*Paper proof.* (a) is O7(c) with i = 1, u = 1_C, j = k: s_{1_C,u′}(g) = ⟨1_{gC}, u′⟩. (b) By (a),
B ∈ S·a^ε C, so b ∈ Sa^ε S ⊆ [a]. (c) In the first case 1_B − 1_{a^ε C} is S-fixed and orthogonal
to (ℝ^W)^S. If S is normal and Γ/S is regular on Ω this is B = a^ε C, b ∈ a^ε S. The other two
cases are the definition. (d) O7(c) with u = 1_Θ, u′ = 1_Θ′. (e) S preserves every cell. ∎

Controls (`check_reach.py`, tree polynomials only, exact arithmetic). Smallest k with
𝔉_k(C) = 𝔉(C): P₈ with C = {0} or {2}: 4; P₉, C = {1, 5}: 4; co-P₇, C = {0, 3}: 3; Example M: 3
(k₀ = 2, so (e) does not apply there); two P₄-cones joined at their apexes (10 vertices),
C = {0} or {0, 5}: 4; two chiral ℤ₃-gadgets of r35 joined through a hub (25 vertices, J and Jᶜ
connected, |Γ| = 9, C = one t-vertex in each gadget, cells discrete): 6 ≤ k₀ = 12. So for the
last graph (e) gives MDS for all pairs, including the connected analogue
a = (g, g), b = (g, g⁻¹) of r35's half-swap (`check_two_gadget.py`: 0 of 25 marked cards match
for that pair). That graph is card-rigid at 18 vertices, so r35 Claim 8 covers it as well;
it is a test of the mechanism, not a new case. In all seven instances the reach is far
below k₀.

**Inside the remaining case: Example X of the sibling line `r38_marked/residual`**
(`check_example_x.py`). J = C₅[P₄] (20 vertices; J and Jᶜ connected; J card-rigid at no vertex,
confirmed again by my script; Γ = ℤ₂ ≀ D₅ of order 320; with the C of that notebook, G has a
gap pair and both diameters ≤ 2, and Γ has 29 symmetrised classes on Ω; the sibling's claims
do not close it). Script output for that C = {(0,0), (0,1), (1,1), (1,2), (2,0), (3,1)}:
|S| = 4, S not normal, |Ω| = 80, k₀ = 9; the 16 S-orbits on W are exactly the cells of the
coarsest equitable partition; dim 𝔉_k(C) = 2, 4, 9, 16 for k = 1, 2, 3, 4, so every S-orbit
indicator is a tree polynomial combination of size ≤ 4 ≤ k₀; the 40 S-orbits on Ω have 40
distinct cell profiles. So O8(b) with 𝒦 = 𝔉₄(C) applies: **MDS holds for (J, C) and all A, B**
(paper argument plus this hypothesis check). Independently, (J; C) is card-rigid at 10 of
the 20 vertices, so O3(a) gives the same conclusion. Two more choices of C in the same
graph: C = {(0,1), (0,2), (1,0), (1,3)} (|S| = 32, S normal, Γ/S = D₅ regular on Ω, 10 cells,
reach 4, profiles separate, (J; C) card-rigid at 8 vertices) and C = {(0,0), (1,1), (2,2)}
(|S| = 4, 16 cells, reach 4, 40 distinct profiles, card-rigid at 6 vertices): both criteria
apply again. With r35 Claim 7 this makes G(A, C, 0) of Example X (n = 22) reconstructible at
sketch level. I have no example where half-size separation fails.

What (a) says about a failure of MDS: (J; B, C) and (J; a^ε C, C) are non-isomorphic but
agree on every rooted statistic of at most k₀ vertices. The symmetrised statement O7(a)
alone would give, for S = 1 and full separation, only P_b + P_{b⁻¹} = P_a + P_{a⁻¹} on ℝ^W, i.e.
bw ∈ {aw, a⁻¹w} for every w; its solutions with b ∉ {a, a⁻¹} are exactly the half-swaps
(W = Fix(a⁻¹b) ∪ Fix(ab), two non-trivial automorphisms with disjoint supports, as in the
two-gadget graph). O6(c) is what removes them.

### O9 Theorem D (two symmetrised classes; covers rank ≤ 3 on Ω)

Suppose Γ has exactly two symmetrised orbitals on Ω off the diagonal (this covers rank 3
with both orbitals self-paired, and for instance ℤ₄ or D₄ on four sets, ℤ₅ on five; rank 2 and rank 3
with paired orbitals have one class and are r35 Cor 4a). Suppose MDS fails for A, B. Then:
(a) |A′ ∩ A″| = λ for all distinct A′, A″ ∈ Ω, the vectors 1_{A′} are linearly independent, and
|Ω| ≤ |W|;
(b) TᵀP_μT ∈ span(I, 𝟙) for every eigenvalue μ of A_J. Writing TᵀP_μT = c_μ I + e_μ 𝟙, c_μ ≥ 0
and Σ_μ c_μ = d − λ > 0;
(c) for every μ with c_μ > 0, P_μT restricted to U₀ = {u ∈ ℝ^Ω : Σu = 0} is c_μ^{1/2} times an
isometry and Γ-equivariant. So J has an eigenvalue of multiplicity ≥ |Ω| − 1 ≥ 3 whose
eigenspace contains a copy of the Γ-module U₀;
(d) the S-orbit profile (|A′ ∩ Θ|)_Θ is the same for all A′ ≠ C, for every S-orbit Θ whose
indicator lies in 𝒦₁^{(|W|−1)}(C), provided both classes are self-paired.
Consequently MDS holds for two-class Ω whenever every eigenvalue of J has multiplicity
≤ |Ω| − 2, or no eigenspace contains both non-trivial constituents of ℝ^Ω.

*Paper proof.* (a) r35 Claim 4 gives |C ∩ A| = |C ∩ B|; both classes occur, so TᵀT = (d − λ)I + λ𝟙
with d > λ, which is positive definite. (b) TᵀP_μT is symmetric and Γ-invariant, hence
constant on each symmetrised orbital; O7(b) says the two off-diagonal constants agree.
Σ_μ P_μ = I. (c) For u, u′ ∈ U₀, ⟨P_μTu, P_μTu′⟩ = ⟨u, TᵀP_μTu′⟩ = c_μ⟨u, u′⟩. (d) For self-paired
classes A* ∈ S·A and B* ∈ S·B, so for S-fixed u′, ⟨1_{A*}, u′⟩ = ⟨1_A, u′⟩ and
⟨1_{B*}, u′⟩ = ⟨1_B, u′⟩; O7(a) then gives ⟨1_A, u′⟩ = ⟨1_B, u′⟩. With two self-paired classes
Ω − {C} = S·A ⊔ S·B, and ⟨1_{A′}, u′⟩ is constant on S-orbits of A′. The last sentence: the
space of symmetric Γ-invariant matrices on Ω has dimension 3 (one per symmetrised orbital).
A real irreducible of multiplicity m contributes m(m+1)/2, m² or m(2m − 1) to this dimension
(real, complex, quaternionic type) and the trivial module contributes 1, so U₀ is the sum of
exactly two non-isomorphic real irreducibles of multiplicity 1; (c) embeds both in one
eigenspace. ∎

Remark (Gelfand pairs, in particular abelian Γ). If End_Γ(ℝ^Ω) is commutative with
idempotents E_i, then TᵀP_μT = Σ_i c_{μ,i}E_i and O7(b) reads
Σ_i c_{μ,i}(E_i[C, A] − E_i[C, B]) = 0 for all μ. If T is injective and for every μ at most one
i ≥ 1 has c_{μ,i} > 0 (each eigenspace of J meets span Γ·1_C in an irreducible plus trivial
part), then E_i[C, A] = E_i[C, B] for all i and b ∈ [a]. This is r35 Cor 5b with a checkable
hypothesis; it contains Theorem D's last sentence.

### O10 (question 2: what the marked deck gives of the Weisfeiler–Leman data)

(a) 𝔉(C) is the algebra of functions constant on the cells of the coarsest equitable
partition 𝒬_C of J refining {C, W − C} (the stable colour-refinement colouring of (J; C)).
*Paper proof.* 𝔉(C) contains 𝟙 and is closed under ∘, so it is the function algebra of a
partition; it is A_J-invariant, so the partition is equitable; it contains 1_C. Conversely
the function algebra of any equitable partition refining {C, W − C} contains 𝟙, 1_C and is
closed under A_J and ∘. ∎
(b) So at the level of colour refinement the deck gives, by O7 and O8: the symmetrised cell
profile |A ∩ Θ| + |A* ∩ Θ| for every cell Θ whose indicator lies in 𝔉_{|W|−1}(C); the profile
of a^ε C for cells reached at size k₀; the cell-intersection matrix of a^ε at size (k₀ + 1)/2.
(c) Two-point data ⟨1_A, X1_C⟩ with X a symmetric Γ-invariant matrix (walks, r35 Claim 6, any
2-rooted Kelly count on at most |W| − 1 vertices) are the case u = 1_C, u′ = X1_C of O7(a).
They can never do better than (b) with u = 1_C, and by r35 §7 they do not separate orbitals
once |C| ≥ 2.
(d) What is missing, exactly. The 2-dimensional WL colouring of (J; A, C) is determined by
counts of homomorphisms from patterns of tree-width ≤ 2 of **unbounded** size
(Dell–Grohe–Rattan, abstract level). Kelly gives the counts for patterns on at most
|W| − 1 vertices, symmetrised; O6 gives them unsymmetrised up to k₀. I have no argument that
these determine the larger ones. For colour refinement the same question for plain graphs
is recorded as open in `hom_counts_and_logic.md` (item 2 of its open list). When the
relevant configuration is schurian the WL colours are the orbitals, but the obstacle is the
pattern size, not schurity: in every control above, patterns of 3 to 6 vertices already
span 𝔉(C).
(e) For |C| = 1, C = {c}, A = {c′}: MDS is the statement that the symmetrised 2-rooted Kelly
counts on at most |W| − 1 vertices, together with the two cards at c and c′, separate the
symmetrised orbitals of Γ on Γc. By O8(c) it holds when the orbits of Γ_c are separated by
rooted patterns (root w, mark c) on at most k₀ vertices.

### O11 Summary for question 3

| Class | What is argued here | Still missing |
|---|---|---|
| one symmetrised class (rank 2; rank 3 with paired orbitals; N ≤ 3) | r35 Cor 4a | nothing |
| two symmetrised classes (rank 3; ℤ₄, D₄ on 4 sets) | O9: MDS unless an eigenspace of J contains U₀ (multiplicity ≥ N − 1), N ≤ \|W\|, equal profiles | the case of such an eigenvalue |
| S normal (Γ/S regular on Ω), Γ abelian or not | O8(c): MDS if S-orbits on W are separated by rooted patterns on ≤ k₀ vertices | (J; C) not half-size separated |
| all orbitals self-paired | O6: symmetrisation loses nothing; O7(a) gives full-size profiles | the unsymmetrised question |
| Γ abelian | O9 Remark (spectral, conditional); O8(c) | as above; Example M shows no card-wise argument |
| (J; C) card-rigid somewhere, or degree sets of C and W − C without consecutive values | O3 | — |
| vertex-transitive J | regular, so card-rigid (r35 Theorem 8′); not new | — |

## 4. Sanity tests

- **Symmetric 0/1 adjacency.** (i) The swap type in O1–O3 exists because {A, C} is unordered
  (r35 Claim 2). (ii) O7(b), O9: walk reversal and the spectral theorem for A_J. (iii) The
  reduction of reconstruction to MDS (r35 Claim 7, r36 Lemma 1), which this notebook only
  consumes: "the card at v has |E| − deg v edges" and "a deletion lowers a degree by at most
  1". O6 and O8 use no symmetry of adjacency.
- **Stockmeyer's tournaments.** The tournament analogue has an ordered pair (A, C) and the
  conclusion b ∈ SaS, with no swap type. O2(a), O3, O6–O8 would then be statements about
  ordered structures and I see no step of them that fails; so they cannot be where
  tournaments escape. Tournaments escape before MDS is reached: scores are not read off
  cards, so the cards are not marked (r35 Claim 7), and SaS ≠ Sa⁻¹S are not identified
  (r35 Claim 2). Whether Stockmeyer's pairs have b ∈ Sa⁻¹S − SaS is UNVERIFIED (as in r35).
  O7(b) and O9 fail for tournaments at step (ii).
- **Kocay's 3-uniform hypergraphs.** O1 fails: its size count "z ∈ A iff |A − z| = d − 1" has
  no analogue when the marks are link graphs that lose a whole star (r35 Claim 8, last
  paragraph). The Kelly counts of O6 need the marked deck, which the true deck does not give.
- **Vertex-transitive J with large Ω.** Covered by regularity (r35 Theorem 8′), not by this
  notebook. O9 does not apply (many classes). O8 does not need small Ω, but it needs
  patterns below the size bound K of O8(f): for J = C_m, C = {c}, a path from c to w has up to
  ⌊m/2⌋ + 1 > k₀ vertices, so half size is not enough; all classes are self-paired there, so
  K = m − 1 by O8(f) and the paths do separate. O8 says nothing for a non-self-paired class
  with no chirality witness on ≤ k₀ vertices whose suborbits need patterns on more than k₀
  vertices; I have no example of that.

## 5. Outcome

**Paper arguments under stated hypotheses, and a precise stopping point.** Nothing is checked.

Argued on paper, with exact hypotheses:
1. O2: marked-deck equality is membership of b in a thickened double coset built from the
   card groupoid of the one-coloured graph (J; C), at every card.
2. O3: MDS holds if (J; C) is card-rigid at one vertex, if a C-h.e. set separates Ω, or under
   the degree criterion. The remaining case shrinks to N5′.
3. O6 (Theorem H): equal marked decks determine the **ordered** subgraph counts up to
   k₀ = ⌊(|W| − 1)/2⌋ vertices up to one global exchange. For A, B ∈ Ω: (J; B, C) and (J; a^ε C, C)
   agree on all ordered-bicoloured induced subgraphs of at most k₀ vertices.
4. O8 (Theorem G): MDS holds for (J, C) whenever rooted C-marked patterns on at most k₀
   vertices separate the suborbits of S on Ω; in particular for S normal (Γ regular on Ω) or
   |C| = 1 when they separate the S-orbits on W.
5. O7(b): r35 Claim 5 follows from Kelly's lemma alone (no Tutte).
6. O9: with two symmetrised classes a failure forces an eigenvalue of J of multiplicity
   ≥ |Ω| − 1 carrying the augmentation module of ℝ^Ω.

7. Example X of the sibling line `r38_marked/residual` (J = C₅[P₄], 20 vertices, J and Jᶜ
   connected, J card-rigid nowhere, gap pair, 29 symmetrised classes; left open there) is
   covered twice at sketch level, by O3(a) and by O8(b), with the hypotheses verified by `check_example_x.py`.
   So both criteria reach inside the remaining case of the brief (h.e. sets not examined).

Obstruction to card-wise group arguments: Example M (O4).

**Stopping point; the missing statement, fully quantified.** For every finite graph J with
J and Jᶜ connected, every C ⊆ V(J) and a, b ∈ Aut(J) with aC ≠ C, writing S = Aut(J)_C: if the
ordered-bicoloured graphs (J; bC, C) and (J; aC, C) have the same number of induced copies of
every ordered-bicoloured graph on at most ⌊(|V(J)| − 1)/2⌋ vertices, and the swap-coloured
graphs (J; {bC, C}), (J; {aC, C}) have equal decks, then b ∈ SaS ∪ Sa⁻¹S. This is equivalent
to MDS: it has one more hypothesis, and O6 supplies that hypothesis for a or for a⁻¹, which
have the same symmetrised class. So the half-size ordered agreement is free; what is missing
is an argument that uses it beyond the separation hypothesis of O8. By the brief's honest
limit the statement is no easier than reconstruction. Graphs are not determined by half-size decks in general (Nýdl;
Spinoza–West; UNVERIFIED, not read), so the full deck must enter again above k₀, and there
only symmetrised counts are available unless a chirality witness of small size exists
(O6(d)).

## 6. Continuation

1. **Formal candidate.** O6 is a finite double-count with a sign argument and uses no group:
   "equal swap-coloured decks ⟹ equal ordered counts up to ⌊(n − 1)/2⌋ vertices, up to one
   global exchange". It is the natural Lean statement of this line; r36's Lemma 2 is its
   component form.
2. **Close the size gap in O8.** With a chirality witness of size q₀, O6(d) gives ordered
   counts up to |W| − 1 − q₀. Decide whether a non-self-paired class always has a witness of
   bounded size (δ_Q(A, C) ≠ 0 for some small Q); if so the separation hypothesis weakens to
   patterns on |W| − 1 − q₀ vertices, which is close to the hypothesis of O3(b).
3. **Remaining case.** Combine N5′ with O8: a failure of MDS needs (J; C) card-rigid nowhere
   **and** two suborbits that no rooted pattern on ≤ K vertices (K as in O8(f)) tells apart. Test this
   conjunction on the leaf's diameter-2 hypotheses (G and Gᶜ of diameter ≤ 2 make every
   vertex of J visible from x or y within two steps), where short rooted patterns should
   separate; this is a statement about (J; C) alone and can be attacked with small Kelly
   counts, not with groups.
4. Two classes: decide whether an eigenspace of a non-regular J can contain U₀ as in O9(c)
   together with N5′; the matching matrices of r35 Claim 6 give a second family TᵀXT ∈ span(I, 𝟙).
