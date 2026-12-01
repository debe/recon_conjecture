# Notebook: `quotient_descent` (deep line R1 of the round-17 triage)

Step `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate`
(frozen). Paper only. **Nothing in this notebook is checked; a claim with a "complete proof" below
is still a paper argument until the Lean gate accepts it.** No graph is enumerated, sampled or
counted anywhere in this notebook.

## Goal

Lemma ML, the signed-cover problem (`notes/rounds/16.md`; t4.md §9; t5.md §6).

- **Setting H1.** τ is an involutive automorphism of G, and 𝒰(G) = Fix(τ), where 𝒰 is the span of
  the walk vectors w_k = A^k 1 and of the degree-class indicators.
- F is the fixed-point set of τ, P_j = {u_j, u′_j} (j ∈ I) are the τ-pairs, M = M_τ is the matching
  graph on I, σ its signature, D̄ the decorated quotient on Ω := F ⊔ I (block types, inner edges ι).
- K = G^Q is an aligned hypomorph (K − v ≅ G − v for every v), obtained by flipping the matchings
  on Q ⊆ E(M).
- **PROVE** that Q is a cut of M (equivalently G^Q ≅ G, Prop ISO / Lemma R), **or** give an
  explicit, hand-verified counterexample (n ≥ 14).

Line of this notebook (triage.md, section R1): Lemma S + FPK move the whole obstruction to
symmetries of quotient deletions.

Seed (from triage.md §3, R1; to be re-verified in Sitting 1 before anything is built on it):

- **Lemma S.** If CO(Y), then [Aut Y : E(Y)] is odd. Any isomorphism Y′ → Y from a τ′-symmetric
  graph with |Fix τ′| = |Fix τ| can be corrected by some λ ∈ Aut Y to a τ′–τ-equivariant one. A
  smaller |Fix τ′| admits no isomorphism.
- **Theorem QD(a).** x ∈ F and Aut(D̄ − x) = 1 (unsigned) imply that Q is a cut.
- **Theorem QD(b).** i ∈ I and Aut(D̄ − i) = 1 imply that Q ∖ star(i) is a cut of M − i.
- **Counterexample profile.** With T := ∩{Q-odd cycles}: a counterexample to ML needs
  Aut(D̄ − v) ≠ 1 for every v ∈ F ∪ (I ∖ T); moreover either CO fails at v, or some
  ρ̄_v ∈ Aut(D̄ − v) has ρ̄_v*[σ] = [σ] + [Q|] and moves the decorated neighbourhood of v.
- **First lemma to attack (gluing).** Glue two deletion automorphisms ρ̄_v, ρ̄_w into a non-trivial
  automorphism of the asymmetric quotient D̄, using H1.

## Verified lemmas

(Owned by the referee.)

Standing setting for every entry: H1, K = G^Q aligned (as in the Goal), unless the entry says
otherwise. Inputs taken as given by the sitting and not re-refereed here: PM⁺ (used only in C1.5),
FPK (used in C1.4, C1.7), Lemma OP and Lemma R (both re-read and sound as stated in t5 §1.2).

- **C1.1 (Lemma S)** (refereed, sitting 1). Assume CO(Y). (S1) [Aut Y : E(Y)] is odd. (S2) Every
  involution of Aut(Y) is Aut(Y)-conjugate to some π_S ∈ E(Y). (S3) If φ : Y′ → Y is an isomorphism
  from a graph with involution (Y′, τ′), then |Fix τ′| ≥ |F_Y|, and if equality holds some
  λ ∈ Aut(Y) makes λφ τ′–τ-equivariant.
- **C1.2 (QD(a))** (refereed, sitting 1). x ∈ F and Aut(D̄ − x) = 1 (unsigned) imply Q is a cut of M.
- **C1.3** (refereed, sitting 1). With Ã, m, R = (I − tÃ)⁻¹, N, W_v as in Sitting 1: (i)
  W_v² = R_vv(N − N_{−v}); (ii) under H1, W_v = W_w ⟹ v = w; (iii) under H1, an unsigned
  decorated-quotient isomorphism D̄ − v ≅ D̄ − w (kinds, block types, ι preserved) forces v = w.
- **C1.4 (QD(b), sharp form)** (refereed, sitting 1). i ∈ I. (a) If CO(G − P_i), then
  K − P_i ≅ G − P_i τ-equivariantly, i.e. some ρ̄_i ∈ Aut(D̄ − i) has ρ̄_i*[σ|] = [σ|] + [Q_i].
  (b) If Aut(D̄ − i) = 1, then Q ∖ star(i) is a cut of M − i: every Q-odd cycle passes through i.
- **C1.5** (refereed, sitting 1; conditional on PM⁺). If Q is not a cut and T is the set of vertices
  on every Q-odd cycle, then no shortest Q-odd cycle Z has V(Z) ⊆ T; so I ∖ T ≠ ∅ and some pair j on
  Z has Aut(D̄ − j) ≠ 1.
- **C1.6 (Lemma S⁺)** (refereed, sitting 1). For (Y, τ), Ā := Aut(Ȳ, [σ_Y]): (a) N(E) = C(τ);
  (b) [Aut Y : E] ≡ |Ā| (mod 2), so (S1)–(S3) hold whenever |Ā| is odd; (c) an involution θ of Y
  with |Fix θ| = |F_Y| is conjugate to τ, or C(τ) contains an involution w ≠ τ, w ∉ E, with
  |Fix w| = |F_Y| (covering an involution of the signed quotient).
- **C1.7 (QD⁺)** (refereed, sitting 1). If |Aut(𝔾 − v)| is odd (OC at v): (a) a twist-carrying
  automorphism ρ_v at v exists; (b) the twist-carrying automorphisms at v form the coset
  Aut(𝔾 − v)·ρ_v; (c) if [Q_v] ≠ 0, no twist-carrying automorphism at v preserves the type vector
  of v.
- **C1.8 (common core)** (refereed, sitting 1). For admissible Ω₀ (I_cyc ⊆ Ω₀, every Aut(D̄ − v),
  v ∉ Ω₀, preserves Ω₀): (a) I_cyc and I are admissible; (b) [Q] = 0 ⟺ q₀ = 0; (c) restriction
  of a twist-carrying ρ at v ∈ Φ is γ ∈ Aut(D̄[Ω₀]) with γ*s₀ = s₀ + q₀ (and Aut(𝔾 − v)
  restricts into Aut(𝔾₀)); (d) two such γ differ by Aut(𝔾₀); (e) OC at some v ∈ Φ gives
  (D̄[Ω₀], s₀ + q₀) ≅ (D̄[Ω₀], s₀).
- **C1.9 (FG) and C1.9′** (refereed, sitting 1). Ω₀ admissible, Aut(𝔾₀) = 1, c injective on Φ,
  |Φ| ≥ 2 ⟹ Q is a cut. Odd version: |Aut(𝔾₀)| odd, c injective on Φ, |Φ| > |Aut(𝔾₀)| ⟹ Q is a cut.
- **C1.10** (refereed, sitting 1). (a) For twist-carrying ρ_v, ρ_w (v ≠ w), w′ := ρ_v w,
  v′ := ρ_w v: ρ_wρ_v⁻¹ is a signed isomorphism 𝔾 − {v, w′} → 𝔾 − {w, v′}. (b) (uses Aut(D̄) = 1,
  i.e. H1) if w′ = w, v′ = v and that map is the identity, then ρ_v = ρ_w = id and
  [Q_v] = [Q_w] = 0. (c) OC at v and w, (U) and Aut(𝔾 − {v, w}) = 1 ⟹ [Q_v] = [Q_w] = 0.
  Corollary: second-level profile (α)/(β).
- **C1.11** (refereed, sitting 1). Ω₀ admissible, Aut(𝔾₀) = 1, γ the core restriction of a
  twist-carrying automorphism, c′ := γ⁻¹·c on 𝔉 = D̄[Φ]: (a) Q cut ⟺ γ = id ⟺
  (𝔉, c) ≅ (𝔉, c′); (b) Aut_c(𝔉) = 1 and Aut(𝔾 − v) ≅ Aut(𝔉 − v, c) for v ∈ Φ (this part does
  not use the twist-carrying v₀); (c) |Aut(𝔉 − v, c)| odd ⟹ (𝔉 − v, c) ≅ (𝔉 − v, c′).
- **C1.12 (FG⁺)** (refereed, sitting 1). Ω₀ admissible, Aut(𝔾₀) = 1, |Φ| ≥ 2, and a
  twist-carrying automorphism at every v ∈ Φ ⟹ Q is a cut of M.
- **C1.13 (pinned pair card under OC)** (refereed, sitting 1). i ∈ I with |Aut(𝔾 − i)| odd and a
  card map f : K − u_i → G − u_i fixing u′_i; X = G − P_i, A = N_G(u′_i) ∖ u_i, τ′ = f°τf°⁻¹,
  g = ττ′: (a) K ≅ K″ with K″ − u_i = G − u_i and N_{K″}(u_i) ∖ u′_i = g⁻¹(τA); (b) g has odd
  order r, τgτ = g⁻¹, τ′ = κτκ⁻¹ with κ = g^{(r−1)/2}; (c) Q not a cut ⟹ g ≠ 1; (d) the
  H_{a,b} depend only on a + b mod r, G = H_{0,0}, K ≅ H_{0,1}, all share the cards of G at u_i,
  u′_i.
- **C1.14 (Lemma S under NI)** (refereed, sitting 1). (a) NI(Y) and |Fix τ′| = |F_Y| ⟹ every
  isomorphism Y′ → Y can be corrected to an equivariant one; (b) OC ⟹ NI; (c) NI fails iff an
  involution β of the signed quotient has an involutive lift w with
  2·#{j : βj = j, w|_{P_j} = id} = #{f ∈ F_Y : βf ≠ f}.
- **C1.15 (FG-F)** (refereed, sitting 1). Aut(𝔾_I) = 1, |F| ≥ 2 and (n) [for every x ∈ F no
  colour-preserving involution of (G[F ∖ x], N_I) moves exactly 2|I ∖ S| points, S ⊊ I a union of
  components of M] ⟹ Q is a cut. In particular H1, M connected, Aut(𝔾_I) = 1 and
  2 ≤ |F| ≤ 2|I| ⟹ Q is a cut.
- **C1.16** (refereed, sitting 1). Ω₀ with every Aut(D̄ − v), v ∈ Φ, preserving Ω₀,
  Aut(𝔾[Ω₀]) = 1, |Φ| ≥ 2, and twist-carrying automorphisms at every v ∈ Φ ⟹
  Q ∩ E(M[Ω₀ ∩ I]) is a cut of M[Ω₀ ∩ I]: every Q-odd cycle meets Φ.
- **C1.17 (TOP2)** (refereed, sitting 1). (a) Non-adjacent orbits v, w with d(w) > d(v) > d(u) for
  all other u: every automorphism of D̄ − v fixes w, and every automorphism of D̄ − w fixes v.
  (b) With twist-carrying automorphisms at v and w and Aut(𝔾 − {v, w}) = 1: every Q-odd cycle
  passes through v and w. (c) Same for the two unique smallest-degree, completely joined orbits
  (complementation preserves H1, M, the twist and alignment).
- **C1.18 (apex with pinned card under CO)** (refereed, sitting 1). t ∈ I, [Q_t] = 0, CO at t, card
  map at u_t fixing u′_t ⟹ ∃ J′ ⊆ N_M(t), κ ∈ Aut(G − P_t) of odd order with τκτ = κ⁻¹,
  {tj : j ∈ J′} ∈ [Q] and κ(A △ P_{J′}) = A; Q not a cut ⟹ κ ≠ 1.

## Open

1. The gluing lemma (seed): do the deletion automorphisms ρ̄_v forced by the profile contradict
   H1 / Aut(D̄) = 1?
2. What replaces Lemma S when CO fails at v (the signed quotient (D̄ − v, [σ]) has a symmetry)?
3. Is the profile empty? (Kill test of the triage: one hand-built decorated quotient with H1 and a
   non-cut [Q] meeting the profile at every v ∉ T.)
4. Pair holes on T (the apex): not reached by QD at all; handed to line R2.

## Tried and failed

(Owned by the referee.)

- Sitting 1: no claim failed refereeing. ML itself is not reached; no counterexample was built.

## Sittings

### Sitting 1

Thinker, round 17, 2026-12-01. Paper arguments only; nothing here is checked. No graph was
enumerated, sampled or counted, and no search tool was run. Inputs taken as given (not re-derived):
Theorem PM and PM⁺ (t2 §5), Lemma OP and Lemma R (t5 §1.2), FPK (t5 §4.1), Lemma E (t4 §2).

**Conventions.** Y is a finite graph with an involution τ ∈ Aut(Y); F_Y its fixed points, I_Y its
pairs. π_S swaps the pairs in S. E(Y) := {π_S ∈ Aut(Y)}, an elementary abelian 2-group containing
τ = π_{I_Y}. Ȳ is the decorated quotient (orbit types, block types 0 / m / 2, inner edges);
M(Y) the matching graph; [σ_Y] ∈ H¹(M(Y); ℤ₂) the switching class. Aut(Ȳ) is the group of
type-preserving bijections of the orbit set (unsigned); Aut(Ȳ, [σ_Y]) the stabiliser of the class.
C(τ) := C_{Aut Y}(τ).

**Fact Q (lifting; used throughout).** An automorphism g ∈ C(τ) permutes τ-orbits, and the induced
ḡ lies in Aut(Ȳ, [σ_Y]). The map C(τ) → Aut(Ȳ, [σ_Y]) is onto with kernel E(Y).
*Proof.* g{v, τv} = {gv, τgv}, so g permutes orbits; it preserves the size of an orbit and the
number of edges between two orbits and inside one, so ḡ ∈ Aut(Ȳ). g is an isomorphism
Cov(Ȳ, σ) → Cov(Ȳ, σ) covering ḡ: choosing in each pair P_j the vertex g(u_{ḡ⁻¹j}) as "first"
gives a relabelling inside pairs (a switching) under which the signature read at ḡ(j)ḡ(k) equals
σ(jk); so ḡ*σ is a switching of σ. Conversely, if ḡ*σ = σ·δ(S) then v ↦ π_S(lift of ḡ) is an
automorphism commuting with τ. The kernel is the set of orbitwise automorphisms, i.e. E(Y)
(Lemma OP). ∎

**CO(Y)** := "C(τ) = E(Y)" ⟺ Aut(Ȳ, [σ_Y]) = 1 (by Fact Q). In particular Aut(Ȳ) = 1 ⟹ CO(Y).

#### C1.1 (Lemma S, re-verified)

Assume CO(Y). Then:
- (S1) [Aut Y : E(Y)] is odd.
- (S2) every involution θ ∈ Aut(Y) is conjugate in Aut(Y) to some π_S ∈ E(Y);
- (S3) if (Y′, τ′) is a graph with an involution and φ : Y′ → Y is an isomorphism, then
  |Fix τ′| ≥ |F_Y|, and if |Fix τ′| = |F_Y| there is λ ∈ Aut(Y) with (λφ)τ′ = τ(λφ).

*Proof.* Write E = E(Y), Λ = Aut(Y). π_S fixes exactly F_Y ∪ ⋃_{j∉S} P_j, that is
|F_Y| + 2|I_Y ∖ S| points; so **τ is the only element of E with exactly |F_Y| fixed points, and
every other element of E has more** (✱).
(S1) E acts on Λ/E by left multiplication. gE is fixed by E iff g⁻¹Eg ⊆ E iff g ∈ N_Λ(E). For such
g, g⁻¹τg ∈ E has |F_Y| fixed points, so g⁻¹τg = τ by (✱), so g ∈ C(τ) = E by CO. Hence exactly one
coset is fixed, and since E is a 2-group, |Λ/E| ≡ 1 (mod 2).
(S2) ⟨θ⟩ has order 2 and acts on the odd set Λ/E, so it fixes some λE; then λ⁻¹θλ ∈ E.
(S3) θ := φτ′φ⁻¹ is an involution of Y with |Fix τ′| fixed points. By (S2) μ⁻¹θμ = π_S for some
μ ∈ Λ, so |Fix τ′| = |F_Y| + 2|I_Y ∖ S| ≥ |F_Y|, with equality iff π_S = τ by (✱). In that case
λ := μ⁻¹ gives λφτ′φ⁻¹λ⁻¹ = τ. ∎

Remark (not needed later). (S1) says E is a Sylow 2-subgroup of Aut(Y).

#### C1.2 (Theorem QD(a), re-verified)

Assume H1, K = G^Q aligned, x ∈ F, and Aut(D̄ − x) = 1. Then Q is a cut of M.

*Proof.* Y := G − x is τ-symmetric with F_Y = F ∖ {x}, Ȳ = D̄ − x and M(Y) = M (x is not a pair).
CO(Y) holds since Aut(Ȳ) = 1. Y′ := K − x = (G − x)^Q is τ-symmetric with the same fixed points,
and a card map f : Y′ → Y exists. By C1.1 (S3) some ψ = λf commutes with τ. ψ induces a
type-preserving bijection ρ̄ of the orbits of V ∖ x (twisting changes no block type), so
ρ̄ ∈ Aut(D̄ − x) = 1 and ψ maps every τ-orbit onto itself. Lemma OP (U = V ∖ x, R = Q) gives
ψ = π_S|_U and Q = δ_M(S). ∎

#### C1.3 (deleted quotients are pairwise non-isomorphic under H1)

Notation. Ã := the matrix of A on Fix(τ) in the orthonormal basis {e_f (f ∈ F), s_j/√2 (j ∈ I)},
s_j = e_{u_j} + e_{u′_j}. Its entries are functions of D̄: Ã_{ff′} = [f ~ f′], Ã_{fj} = √2·[f ~ P_j],
Ã_{jk} = 0, 1, 2 for block type 0, m, 2, Ã_{jj} = ι_j. m := the coordinates of 1: m_f = 1, m_j = √2.
R := (I − tÃ)⁻¹ over ℝ[[t]], N := mᵀRm, W_v := (Rm)_v for v ∈ Ω, and for S ⊆ Ω let N_{−S} be the
same quantity for Ã with the rows and columns of S deleted (and m restricted).

(i) (Block inversion.) For every v ∈ Ω: **W_v² = R_vv · (N − N_{−v})**.
(ii) Under H1, W_v = W_w implies v = w.
(iii) Under H1: if v, w ∈ Ω and there is a type-preserving bijection Ω ∖ v → Ω ∖ w preserving all
block types and ι (an isomorphism D̄ − v ≅ D̄ − w of unsigned decorated quotients), then v = w.

*Proof.* (i) Write I − tÃ = [[a, bᵀ], [b, M′]] with the v-coordinate first. With
s := a − bᵀM′⁻¹b (a unit of ℝ[[t]], constant term 1): R_vv = 1/s, R_{−v,v} = −M′⁻¹b/s,
R_{−v,−v} = M′⁻¹ + M′⁻¹bbᵀM′⁻¹/s. Put c := m′ᵀM′⁻¹b. Then
N = m_v²/s − 2m_v c/s + m′ᵀM′⁻¹m′ + c²/s = N_{−v} + (m_v − c)²/s and W_v = (m_v − c)/s. Hence
W_v² = (N − N_{−v})/s = R_vv(N − N_{−v}).
(ii) Since 1 ∈ Fix(τ) and A preserves Fix(τ), (Rm)_v = ⟨basis vector of v, (I − tA)⁻¹1⟩, so
W_f = W_G(f) and W_j = √2·W_G(u_j), where W_G(y) = Σ_k t^k w_k(y). If v, w are both in F or both in
I, W_v = W_w gives w_k equal at (representatives of) v and w for all k, in particular equal degrees;
so every walk vector and every degree-class indicator agrees there, hence (H1) every vector of
Fix(τ), in particular the indicator of the orbit of v: v = w. If v ∈ F, w ∈ I the constant terms
1 ≠ √2 differ.
(iii) The bijection α permutes coordinates so that Ã_{−v} ↦ Ã_{−w} and m|_{−v} ↦ m|_{−w} (types are
preserved). So N_{−v} = N_{−w} and det(I − tÃ_{−v}) = det(I − tÃ_{−w}); as R_vv = det(I − tÃ_{−v}) /
det(I − tÃ), also R_vv = R_ww. By (i), W_v² = W_w². ℝ[[t]] is a domain and W_v + W_w has positive
constant term, so W_v = W_w; by (ii) v = w. ∎

Remark. (iii) is a G-only statement; it ties nothing between G and K (dead end 5 does not apply).
N_{−v} is the total walk series of G − (orbit v), which is how (i) reads in the cover.

#### C1.4 (Theorem QD(b), re-verified, in the sharper form "CO suffices for the count")

Assume H1, K = G^Q aligned, i ∈ I, Y_i := G − P_i, Q_i := Q ∖ star(i).
(a) If CO(Y_i) (i.e. Aut(D̄ − i, [σ|_{M−i}]) = 1), then K − P_i ≅ G − P_i by a τ-equivariant
isomorphism; equivalently there is ρ̄_i ∈ Aut(D̄ − i) with ρ̄_i*[σ|] = [σ|] + [Q_i] in H¹(M − i; ℤ₂).
(b) If Aut(D̄ − i) = 1, then Q_i is a cut of M − i; that is, every Q-odd cycle of M passes through i.

*Proof.* (a) The τ-invariant (n − 2)-subsets of V are the V ∖ P_j (j ∈ I) and the V ∖ {x, y}
(x ≠ y in F). For W = V ∖ {x, y}: G[W] and K[W] are τ-symmetric with |F| − 2 < |F| = |F_{Y_i}| fixed
points, so by C1.1 (S3) neither is isomorphic to Y_i. For W = V ∖ P_j: G[W] and K[W] = G[W]^{Q_j}
are τ-symmetric with |F| fixed points and decorated quotient D̄ − j. If either is isomorphic to Y_i,
(S3) gives a τ-equivariant isomorphism, which induces D̄ − j ≅ D̄ − i (unsigned), so j = i by
C1.3 (iii). Hence #{W τ-invariant : G[W] ≅ Y_i} = 1 and #{W τ-invariant : K[W] ≅ Y_i} =
[K − P_i ≅ Y_i]. By FPK the two numbers have the same parity, so K − P_i ≅ G − P_i, equivariantly
by (S3). An equivariant isomorphism (G − P_i)^{Q_i} → G − P_i covers some ρ̄_i ∈ Aut(D̄ − i) and
identifies the switching classes: ρ̄_i*[σ|] = [σ|] + [Q_i] (same computation as in Fact Q).
(b) Then ρ̄_i = id, the isomorphism is orbitwise, and Lemma OP gives Q_i = δ_{M−i}(S). ∎

**Notation from here on.** 𝔾 := (D̄, [σ]) and 𝕂 := (D̄, [σ^Q]) are the signed decorated quotients of
G and K. For S ⊆ Ω: 𝔾 − S := (D̄ − S, [σ|_{M−S}]), with cover G − S̃ (S̃ := the union of the orbits in
S). An isomorphism of signed decorated graphs is a type-preserving bijection α with
α*[σ′] = [σ], pull-back (α*σ′)(jk) := σ′(αj αk); (αβ)* = β*α*. For v ∈ Ω write
[Q_v] := [Q ∩ E(M − v)] ∈ H¹(M − v; ℤ₂) (M − v := M if v ∈ F). A **twist-carrying automorphism at
v** is a ρ ∈ Aut(D̄ − v) with ρ*[σ|_{M−v}] = [σ|_{M−v}] + [Q_v]; equivalently an isomorphism
𝕂 − v → 𝔾 − v.

**Fact A (t5 §1.2, re-derived).** Under H1, Aut(D̄) = 1.
*Proof.* A type-preserving bijection ρ of Ω preserves the quotient matrix (number of neighbours in
orbit O′ of a vertex of orbit O is a function of the kinds of O, O′, the block type and ι). By
induction on k, w_k is constant along ρ; so is the degree. By C1.3 (ii) (same kind, same walk
series ⟹ same orbit) ρ fixes every orbit. ∎

**Fact L (covering computation, used in C1.4 (a) and below).** Let B be a decorated quotient with
matching graph M_B and σ₁, σ₂ signatures on M_B. A τ-equivariant isomorphism
ψ : Cov(B, σ₂) → Cov(B′, σ₁) induces a type-preserving bijection ρ : B → B′ with ρ*[σ₁] = [σ₂];
conversely every such ρ lifts. *Proof.* Write the two vertices of P_j as u_j^{±}. Equivariance gives
ψ(u_j^a) = u_{ρj}^{a·ε_j} with ε_j = ±1. For jk ∈ E(M_B): u_j^a ~ u_k^b in the source iff
σ₂(jk) = ab, and the images are adjacent iff σ₁(ρjρk) = aε_j·bε_k. So σ₂(jk) = σ₁(ρjρk)ε_jε_k, a
switching of ρ*σ₁. The converse reads the same computation backwards; empty and complete blocks,
inner edges and fixed points only need types. ∎

#### C1.5 (the profile is never vacuous)

Assume H1, K = G^Q aligned, Q not a cut. Let T := the set of vertices of M that lie on every Q-odd
cycle. Then for every shortest Q-odd cycle Z, V(Z) ⊄ T. In particular I ∖ T ≠ ∅, and by C1.4 (b)
there is a pair i on Z with Aut(D̄ − i) ≠ 1.

*Proof.* (1) A shortest Q-odd cycle Z is an induced cycle of M: a chord e splits Z into two
shorter cycles Z₁, Z₂ with E(Z) = E(Z₁) △ E(Z₂), and |Q ∩ Z| ≡ |Q ∩ Z₁| + |Q ∩ Z₂| (mod 2), so one of
them is Q-odd and shorter. (2) PM⁺ (t2 §5.4): every vertex i of Z lies on a second Q-odd cycle
Z′ ≠ Z of the same length (and opposite sign). (3) Z′ is induced too. If V(Z′) = V(Z) then
Z′ = M[V(Z′)] = M[V(Z)] = Z. So V(Z′) ≠ V(Z); the sizes are equal, so some j ∈ V(Z) ∖ V(Z′), and
j ∉ T. ∎

#### C1.6 (Lemma S⁺: what remains of Lemma S without CO)

Let (Y, τ) be as in the conventions, Λ := Aut(Y), E := E(Y), Ā := Aut(Ȳ, [σ_Y]) ≅ C(τ)/E.
- (a) N_Λ(E) = C(τ).
- (b) [Λ : E] ≡ |Ā| (mod 2). Hence **if |Ā| is odd, (S1), (S2), (S3) of C1.1 hold verbatim.**
- (c) (dichotomy) Let θ ∈ Λ be an involution with |Fix θ| = |F_Y|. Then θ is Λ-conjugate to τ, **or**
  there is an involution w ∈ C(τ), w ≠ τ, with |Fix w| = |F_Y|. Such a w is not in E, and its image
  w̄ is an involution of the signed quotient (Ȳ, [σ_Y]).

*Proof.* (a) If g ∈ N(E), then g⁻¹τg ∈ E has |F_Y| fixed points, so g⁻¹τg = τ by (✱) of C1.1.
Conversely g ∈ C(τ) permutes the pairs, so gπ_Sg⁻¹ = π_{ḡS} is an orbitwise automorphism: g ∈ N(E).
(b) E acts on Λ/E by left multiplication with fixed-point set N(E)/E = C(τ)/E, and E is a 2-group.
If |Ā| is odd then |Λ/E| is odd and the proofs of (S2), (S3) in C1.1 apply unchanged ((S1) is the
statement that |Λ/E| is odd).
(c) Put ρ := τθ, r := its order, D := ⟨τ, θ⟩ (dihedral, τρτ = ρ⁻¹, θ = τρ). For every b,
ρ^b(τρ^a)ρ^{−b} = τρ^{a−2b}. Write r = 2^k·m with m odd. As 1 − m is even, there is b with
1 − 2b ≡ m (mod r); so θ = τρ is conjugate to θ₁ := τρ^m, and ρ₁ := τθ₁ = ρ^m has order r₁ = 2^k.
If r₁ = 1, θ₁ = τ. If r₁ = 2, w := θ₁ commutes with τ, w ≠ τ and |Fix w| = |Fix θ| = |F_Y|. If
r₁ ≥ 4, z := ρ₁^{r₁/2} is an involution commuting with τ, and ρ₁^{r₁/4}τρ₁^{−r₁/4} = τρ₁^{−r₁/2} = τz;
so w := τz is an involution conjugate to τ, commuting with τ, w ≠ τ, |Fix w| = |F_Y|. In both cases
w ∉ E by (✱), so w̄ ≠ 1, and w̄² = 1. ∎

Remark. (c) uses no Sylow theory. It says: Lemma S can fail only when the signed quotient has an
*involutive* symmetry that lifts to an involution of Y with exactly |F_Y| fixed points.

#### C1.7 (QD⁺: twist-carrying automorphisms under odd signed symmetry)

Assume H1 and K = G^Q aligned. Let v ∈ Ω and suppose |Aut(𝔾 − v)| is odd ("OC at v"; CO is the
case of order 1).
- (a) There is a twist-carrying automorphism at v: ρ_v ∈ Aut(D̄ − v) with
  ρ_v*[σ|_{M−v}] = [σ|_{M−v}] + [Q_v].
- (b) The set of twist-carrying automorphisms at v is the coset Aut(𝔾 − v)·ρ_v; under CO it is
  the single element ρ_v.
- (c) If [Q_v] ≠ 0 (always when v ∈ F and Q is not a cut; for v ∈ I: when some Q-odd cycle avoids
  v, i.e. v ∉ T), then no twist-carrying automorphism at v preserves the type vector of v:
  there is u ≠ v with type(ρ_v u, v) ≠ type(u, v).

*Proof.* (a) For v = x ∈ F: Y := G − x, Y′ := K − x = Y^Q, a card map f : Y′ → Y, and C1.6 (b) ⟹
(S3): some λf is τ-equivariant; apply Fact L. For v = i ∈ I: the proof of C1.4 (a) with (S3) taken
from C1.6 (b) (the exclusion of V ∖ {x, y}, the reduction of V ∖ P_j to D̄ − j ≅ D̄ − i, and
C1.3 (iii) are unchanged).
(b) If ρ, ρ′ are twist-carrying, (ρ′ρ⁻¹)*[σ|] = (ρ⁻¹)*ρ′*[σ|] = (ρ⁻¹)*([σ|] + [Q_v]) =
(ρ⁻¹)*ρ*[σ|] = [σ|]. Conversely Aut(𝔾 − v)·ρ consists of twist-carrying elements.
(c) If ρ_v preserves the type vector of v, then ρ_v ∪ {v ↦ v} ∈ Aut(D̄) = 1 (Fact A), so
ρ_v = id and [Q_v] = ρ_v*[σ|] − [σ|] = 0. ∎

So the profile of the seed is exact in this form: **in a counterexample, at every
v ∈ F ∪ (I ∖ T), either Aut(𝔾 − v) has even order — and then by C1.6 (c) only an involution
lifting as described can obstruct — or a twist-carrying ρ_v exists and moves the type vector of v.**

#### C1.8 (common ground: twist-carrying automorphisms restricted to an admissible core)

This is the first half of the gluing lemma. The observation: **deleting an orbit that lies on no
cycle of M does not touch the place where [Q] lives**, so the deletion automorphisms at two such
orbits can be compared on a common invariant set.

Definitions. I_cyc := the vertices of M lying on at least one cycle of M. A subset Ω₀ ⊆ Ω is
**admissible** if I_cyc ⊆ Ω₀ and, for every v ∈ Φ := Ω ∖ Ω₀, every ρ ∈ Aut(D̄ − v) maps Ω₀ onto
itself. Put 𝔾₀ := 𝔾[Ω₀] = (D̄[Ω₀], s₀) with s₀ := [σ|_{M[Ω₀∩I]}], and q₀ := [Q ∩ E(M[Ω₀∩I])].

- (a) Ω₀ = I_cyc is admissible (then Φ = F ∪ {pairs on no cycle of M}). Ω₀ = I is admissible (then
  Φ = F).
- (b) [Q] = 0 in H¹(M; ℤ₂) iff q₀ = 0.
- (c) If v ∈ Φ and ρ is a twist-carrying automorphism at v, then γ := ρ|_{Ω₀} ∈ Aut(D̄[Ω₀]) and
  γ*s₀ = s₀ + q₀. If ρ ∈ Aut(𝔾 − v), then ρ|_{Ω₀} ∈ Aut(𝔾₀).
- (d) If γ, γ′ ∈ Aut(D̄[Ω₀]) both satisfy γ*s₀ = s₀ + q₀, then γ′γ⁻¹ ∈ Aut(𝔾₀).
- (e) (Automorphic twist.) If some v ∈ Φ has OC, then (D̄[Ω₀], s₀ + q₀) ≅ (D̄[Ω₀], s₀): the twist
  restricted to the core is realised by an automorphism of the unsigned decorated core.

*Proof.* (a) Let v ∈ Ω ∖ I_cyc and ρ ∈ Aut(D̄ − v). ρ preserves kinds and block types, so it induces
a graph automorphism of M − v. As v lies on no cycle of M (or is a fixed point), the cycles of
M − v are exactly the cycles of M, and ρ permutes them; so ρ preserves the union I_cyc of their
vertex sets. For Ω₀ = I and v ∈ F: ρ preserves kinds, so ρ(I) = I; and I_cyc ⊆ I.
(b) A class in H¹(M; ℤ₂) = ℤ₂^{E(M)}/cuts is 0 iff it is even on every cycle of M (t2 §5.3). Every
cycle of M lies in M[I_cyc] ⊆ M[Ω₀ ∩ I], and conversely.
(c) ρ(Ω₀) = Ω₀, so γ is a type-preserving bijection of Ω₀, and restriction of signatures from
M − v to M[Ω₀ ∩ I] commutes with pull-back along ρ. Restrict ρ*[σ|_{M−v}] = [σ|_{M−v}] + [Q_v];
note E(M[Ω₀∩I]) ⊆ E(M − v) because v ∉ Ω₀. The second statement is the same with [Q_v] replaced
by 0.
(d) As in C1.7 (b). (e) C1.7 (a) and (c). ∎

Remark (other admissible cores). If J is any isomorphism-invariant of the pair (D̄[I], F–I
adjacency) attached to fixed points (for instance the number of pair-neighbours), then
Ω₀ = I ∪ {f ∈ F : J(f) ∈ 𝒥} is admissible, since deleting a fixed point v ∉ Ω₀ does not change J on
the others. The larger Ω₀, the weaker hypothesis (b) of C1.9 and the stronger (d).

#### C1.9 (Theorem FG: gluing over a rigid signed core)

Assume H1 and K = G^Q aligned. Let Ω₀ be admissible, Φ = Ω ∖ Ω₀, and for u ∈ Φ let
c(u) := (kind(u), ι_u, (type(u, j))_{j∈Ω₀}) be its type vector towards the core. Suppose
- (b) Aut(𝔾₀) = 1 (the *signed* decorated core has no non-trivial automorphism);
- (c) c is injective on Φ;
- (d) |Φ| ≥ 2.

Then Q is a cut of M.

*Proof.* Step 1 (CO on Φ). Let v ∈ Φ and ρ ∈ Aut(𝔾 − v). By C1.8 (c), ρ|_{Ω₀} ∈ Aut(𝔾₀) = 1. So ρ
fixes Ω₀ pointwise and permutes Φ ∖ v, and for u ∈ Φ ∖ v, j ∈ Ω₀: type(ρu, j) = type(ρu, ρj) =
type(u, j); kinds and ι are preserved; so c(ρu) = c(u) and ρu = u by (c). Hence Aut(𝔾 − v) = 1.
Step 2. By C1.7 every v ∈ Φ has a (unique) twist-carrying ρ_v. By C1.8 (c), (d) and (b), the
restrictions ρ_v|_{Ω₀} are one and the same γ ∈ Aut(D̄[Ω₀]), with γ*s₀ = s₀ + q₀.
Step 3. For a type vector c put (γ·c)(j) := c(γ⁻¹j) (kind and ι unchanged); γ· is a bijection on
type vectors. For v ∈ Φ, u ∈ Φ ∖ v, j ∈ Ω₀: type(ρ_vu, j) = type(u, ρ_v⁻¹j) = type(u, γ⁻¹j), so
**c(ρ_vu) = γ·c(u)**. Hence γ· maps C_v := c(Φ ∖ v) bijectively onto itself, for every v ∈ Φ.
Step 4. Fix v ≠ w in Φ. c(w) ∈ C_v, so γ·c(w) ∈ C_v ⊆ c(Φ). If γ·c(w) ≠ c(w), then
γ·c(w) ∈ c(Φ) ∖ {c(w)} = C_w = γ·C_w, i.e. γ·c(w) = γ·c(u) for some u ≠ w, against (c). So
γ·c(w) = c(w), and c(ρ_vw) = c(w) gives ρ_v(w) = w. Symmetrically ρ_w(v) = v. For
u ∈ Φ ∖ {v, w}: c(ρ_vu) = γ·c(u) = c(ρ_wu), so ρ_vu = ρ_wu.
Step 5. Let ρ := ρ_v ∪ {v ↦ v}. By Step 4, ρ = ρ_w ∪ {w ↦ w}. For a 2-subset {a, b} of Ω: if
v ∉ {a, b} its type is preserved because ρ_v ∈ Aut(D̄ − v); if w ∉ {a, b}, because
ρ_w ∈ Aut(D̄ − w); the remaining 2-subset {v, w} is fixed pointwise. Kinds and ι are preserved.
So ρ ∈ Aut(D̄) = 1 (Fact A). Then γ = id, q₀ = γ*s₀ − s₀ = 0, and [Q] = 0 by C1.8 (b). ∎

**C1.9′ (odd version).** Replace (b) by "|Aut(𝔾₀)| is odd" and (d) by "|Φ| > |Aut(𝔾₀)|". Then Q is
a cut.
*Proof.* By (c), restriction to Ω₀ is injective on Aut(𝔾 − v) (Step 1), so |Aut(𝔾 − v)| is odd:
OC at every v ∈ Φ, and C1.7 gives twist-carrying ρ_v. Their restrictions γ_v lie in
R := {γ : γ*s₀ = s₀ + q₀}, a coset of Aut(𝔾₀) by C1.8 (d). With |Φ| > |R|, two distinct v, w have
γ_v = γ_w =: γ. Steps 3–5 use only this v, w and γ (Step 3 for these two vertices). ∎

What C1.9 says in words: **if the signed core is rigid, a counterexample has at most one orbit
off the core** (or two off-core orbits with the same type vector, see C1.11). The marker necklace
of i4 #13 with *one* marker and an otherwise asymmetric decoration is the shape that survives;
under (b) and (c), two markers are impossible.

#### C1.10 (coincidence lemma; gluing lemma G; class QTB)

Let v ≠ w in Ω and let ρ_v, ρ_w be twist-carrying automorphisms at v and at w. Put w′ := ρ_v(w)
and v′ := ρ_w(v).
- (a) (Coincidence.) κ := ρ_w ∘ ρ_v⁻¹, restricted to Ω ∖ {v, w′}, is an isomorphism of signed
  decorated graphs **𝔾 − {v, w′} → 𝔾 − {w, v′}**. It is a statement about G alone.
- (b) (Gluing lemma G.) If w′ = w, v′ = v and κ is the identity of Ω ∖ {v, w}, then
  ρ_v = id and ρ_w = id; so [Q_v] = 0 and [Q_w] = 0.
- (c) (Class QTB.) Assume H1, K aligned, OC at v and at w, and
  (U) 𝔾 − S ≇ 𝔾 − S′ for all 2-subsets S ∋ v, S′ ∋ w with S ≠ S′;
  (R2) Aut(𝔾 − {v, w}) = 1.
  Then [Q_v] = 0 and [Q_w] = 0: every Q-odd cycle passes through v and w (and Q is a cut if v or w
  is a fixed point or lies on no cycle of M).

*Proof.* (a) ρ_v⁻¹ maps Ω ∖ {v, w′} onto Ω ∖ {v, w} and ρ_w maps Ω ∖ {w, v} onto Ω ∖ {w, v′}; both
preserve types. Let a := [σ|_{M−v−w}], b := [Q ∩ E(M − v − w)]. Restricting the twist-carrying
identity at v along M − v − w ⊆ M − v (which ρ_v maps onto M − v − w′) gives
ρ_v*[σ|_{M−v−w′}] = a + b; likewise ρ_w*[σ|_{M−w−v′}] = a + b. Hence
κ*[σ|_{M−w−v′}] = (ρ_v⁻¹)*ρ_w*[σ|_{M−w−v′}] = (ρ_v⁻¹)*(a + b) = [σ|_{M−v−w′}].
(b) ρ := ρ_v ∪ {v ↦ v} coincides with ρ_w ∪ {w ↦ w}; as in Step 5 of C1.9, ρ ∈ Aut(D̄) = 1.
(c) ρ_v, ρ_w exist by C1.7. By (a) and (U), {v, w′} = {w, v′}; since w′ ≠ v this forces w′ = w
and v′ = v. Then κ ∈ Aut(𝔾 − {v, w}) = 1 by (R2), and (b) applies. ∎

**Second-level profile (corollary).** In a counterexample, for every two distinct v, w ∈ Ω ∖ T at
which twist-carrying automorphisms exist (e.g. OC), one of the following G-only facts holds:
(α) 𝔾 − {v, ρ_vw} ≅ 𝔾 − {w, ρ_wv} with {v, ρ_vw} ≠ {w, ρ_wv}: two different signed 2-deleted
quotients of 𝔾 are isomorphic; or (β) ρ_vw = w, ρ_wv = v and ρ_wρ_v⁻¹ is a non-trivial
automorphism of the signed quotient 𝔾 − {v, w}.

#### C1.11 (what is left over a rigid core when type vectors collide)

Assume H1, K aligned, Ω₀ admissible with Aut(𝔾₀) = 1, and that some v₀ ∈ Φ admits a twist-carrying
automorphism; let γ be its restriction to Ω₀ (by C1.8 (d) the only element of Aut(D̄[Ω₀]) with
γ*s₀ = s₀ + q₀). Let 𝔉 be the decorated graph D̄[Φ] (kinds, ι, block types inside Φ), with the two
vertex colourings c and c′ := γ⁻¹·c, i.e. c′(u)(j) = c(u)(γj).
- (a) Q is a cut ⟺ γ = id ⟺ (𝔉, c) ≅ (𝔉, c′) as coloured decorated graphs.
- (b) The colour-preserving automorphism group of (𝔉, c) is trivial, and
  Aut(𝔾 − v) ≅ Aut(𝔉 − v, c) for every v ∈ Φ.
- (c) For every v ∈ Φ with |Aut(𝔉 − v, c)| odd: (𝔉 − v, c) ≅ (𝔉 − v, c′), by the restriction of
  ρ_v to Φ ∖ v.

So over a rigid signed core, ML for G is **exactly** the statement that the coloured graph (𝔉, c)
on the off-core orbits is determined, among its γ-recolourings, by the "cards" (c). C1.9 is the
case in which all colours are distinct.

*Proof.* (a) If Q is a cut, id is twist-carrying on the core, so γ = id by uniqueness, and c′ = c.
If γ = id then q₀ = 0 and Q is a cut (C1.8 (b)). If λ : (𝔉, c) → (𝔉, c′) is an isomorphism, i.e.
c′(λu) = c(u), then type(λu, γj) = c(λu)(γj) = c′(λu)(j) = c(u)(j) = type(u, j) for u ∈ Φ, j ∈ Ω₀;
so γ ∪ λ ∈ Aut(D̄) = 1 and γ = id.
(b) ρ ∈ Aut(𝔾 − v) restricts to the identity of Ω₀ (C1.8 (c)), hence to a colour-preserving
automorphism of 𝔉 − v; conversely such an automorphism, extended by the identity of Ω₀, is
type-preserving and fixes s₀, hence the class [σ|_{M−v}] (C1.8 (b) applied to M − v, whose cycles lie
in I_cyc). The same with v absent gives Aut_c(𝔉) ≅ Aut(𝔾) ⊆ Aut(D̄) = 1.
(c) OC holds at v by (b); ρ_v|_{Ω₀} = γ; and type(ρ_vu, j) = type(u, γ⁻¹j) says
c(ρ_vu) = γ·c(u), i.e. c′(ρ_vu) = c(u). ∎

#### C1.12 (Theorem FG⁺: over a rigid signed core no injectivity is needed; this supersedes C1.9)

Assume H1 and K = G^Q aligned. Let Ω₀ be admissible, Φ = Ω ∖ Ω₀, and suppose
- (b) Aut(𝔾₀) = 1;
- (d) |Φ| ≥ 2;
- (e) at every v ∈ Φ there is a twist-carrying automorphism. (By C1.7 and C1.11 (b) this holds when
  the colour-preserving automorphism group of (𝔉 − v, c) has odd order for every v ∈ Φ; under (c)
  of C1.9 those groups are trivial.)

Then Q is a cut of M.

*Proof.* Let ρ_v be twist-carrying at v ∈ Φ. By C1.8 (c), (d) and (b), ρ_v|_{Ω₀} = γ for one and
the same γ, with γ*s₀ = s₀ + q₀. As in Step 3 of C1.9, ρ_v permutes Φ ∖ v and c(ρ_vu) = γ·c(u).
Let m(b) := #{u ∈ Φ : c(u) = b} for a type vector b. Counting Φ ∖ v by type vector before and
after ρ_v:

    m(b) − [b = c(v)] = m(γ⁻¹·b) − [b = γ·c(v)]      for every b and every v ∈ Φ.        (★_v)

Claim: γ·c(u) = c(u) for every u ∈ Φ.
- If c is not constant on Φ: given u, take w ∈ Φ with c(w) ≠ c(u) and subtract (★_u) from (★_w):
  [b = c(u)] − [b = c(w)] = [b = γ·c(u)] − [b = γ·c(w)] for all b. At b = c(u) the left side is 1,
  and the right side is at most 1, with equality only if γ·c(u) = c(u).
- If c ≡ a on Φ: (★_v) at b = a reads |Φ| − 1 = m(γ⁻¹·a) − [a = γ·a]. If γ·a ≠ a then
  m(γ⁻¹·a) = 0 and |Φ| = 1, against (d). So γ·a = a.

By the claim, type(u, γ⁻¹j) = type(u, j) for all u ∈ Φ, j ∈ Ω₀. So γ ∪ id_Φ preserves every block
type (inside Ω₀ because γ ∈ Aut(D̄[Ω₀]); inside Φ trivially; across by the claim), all kinds and ι.
Hence γ ∪ id_Φ ∈ Aut(D̄) = 1 (Fact A), γ = id, q₀ = 0, and Q is a cut (C1.8 (b)). ∎

Remarks.
- The gluing does not glue the maps ρ_v on Φ at all: a count of type vectors forces γ to respect
  every off-core orbit, and then γ extends by the identity.
- With Ω₀ = I: **if |F| ≥ 2, the signed pair-quotient (D̄[I], [σ]) is rigid, and no fixed-point
  deletion creates an even colour-preserving symmetry of F, then Q is a cut.** With Ω₀ = I_cyc the
  same for F ∪ {pairs on no cycle of M}.
- What is used about a single v: only (★_v). If (e) holds only on Φ* ⊊ Φ, the proof still gives
  γ·c(u) = c(u) for every u ∈ Φ* that has a partner of another colour in Φ*.
- Under (b), in a counterexample: |Φ| ≤ 1, or some v ∈ Φ has a colour-preserving *involution* of
  𝔉 − v (two off-core orbits that only v distinguishes, or a larger even symmetry), and at that v
  the card map is of the non-conjugate kind of C1.6 (c).

#### C1.13 (pinned pair card under OC: the odd dihedral normal form)

Assume H1, K = G^Q aligned, i ∈ I with |Aut(𝔾 − i)| odd, and a card map
f : K − u_i → G − u_i with f(u′_i) = u′_i. Put X := G − P_i, A := N_G(u′_i) ∖ {u_i} (so
N_G(u_i) ∖ {u′_i} = τA), f° := f|_{V∖P_i} : K − P_i → X, τ′ := f°τf°⁻¹ ∈ Aut(X), g := ττ′.
- (a) K ≅ K″, where K″ − u_i = G − u_i, the pair {u_i, u′_i} is as in G, and
  N_{K″}(u_i) ∖ {u′_i} = τ′A = g⁻¹(τA). So **G and (a copy of) K differ only in the neighbourhood of
  the one vertex u_i, by the automorphism g⁻¹ of G − P_i.**
- (b) g has odd order r, τgτ = g⁻¹, and τ′ = κτκ⁻¹ for κ := g^{(r−1)/2}.
- (c) If Q is not a cut then g ≠ 1; so Aut(G − P_i) contains an element of odd prime order that is
  inverted by τ.
- (d) For a, b ∈ ℤ_r let H_{a,b} be X plus u′_i joined to g^aA, u_i joined to τg^bA, and the pair
  as in G. Then H_{a,b} ≅ H_{a′,b′} whenever a + b ≡ a′ + b′ (mod r); G = H_{0,0}; K ≅ H_{0,1}; and
  every H_{a,b} has the cards of G at u_i and at u′_i.

*Proof.* (a) f̂ := f ∪ {u_i ↦ u_i} is a bijection of V; let K″ := f̂(K). Then K″ − u_i = G − u_i.
A^K := N_K(u′_i) ∖ {u_i} ⊆ V ∖ P_i satisfies N_K(u_i) ∖ {u′_i} = τA^K (τ ∈ Aut K) and f(A^K) = A
(f is an isomorphism of the cards fixing u′_i). So f(τA^K) = (f°τf°⁻¹)(f°A^K) = τ′A, and
τ′A = τgA = g⁻¹τA. The pair is unchanged by PM.1 and f(u′_i) = u′_i.
(b) τ′ is an involution of X with |Fix τ′| = |F| = |F_X|. By C1.6 (b) (S2), τ′ is conjugate in
Aut(X) to some π_S ∈ E(X), and by (✱) π_S = τ. Also E(X) is a normal subgroup of C(τ) of odd index
(C1.6 (a), (b)), so every involution of C(τ) lies in E(X). Suppose r is even and put z := g^{r/2},
an involution; τzτ = g^{−r/2} = z, so z ∈ C(τ), z = π_S ∈ E(X), and τz ∈ E(X). In the dihedral group
⟨τ, τ′⟩ (τ′ = τg, g^bτg^{−b} = g^{2b}τ), the element τz = τg^{r/2} is conjugate to τ if r/2 is
even and to τg = τ′ if r/2 is odd; in both cases it is conjugate to τ in Aut(X). So τz ∈ E(X) has
|F_X| fixed points, τz = τ by (✱), z = 1: contradiction. So r is odd, and
κτκ⁻¹ = g^{r−1}τ = g⁻¹τ = τ′τ·τ = τ′.
(c) If g = 1 then τ′ = τ, K″ = G and K ≅ G; under H1 this means Q is a cut (Lemma R). Take a
suitable power of g.
(d) g^c ∪ id maps H_{a,b} onto H_{a+c,b−c} (g^cτg^bA = τg^{b−c}A), and τ ∪ (u_i u′_i) maps H_{a,b}
onto H_{b,a}. Given a + b ≡ a′ + b′, c := a′ − a works. G = H_{0,0} by definition and K″ = H_{0,1}
by (a). H_{a,b} − u_i = X + u′_i(g^aA) ≅ X + u′_i(A) = G − u_i by g^{−a}; likewise at u′_i. ∎

Remark. This is the form in which a pinned pair hole should be handed to line R2: r classes
H^{(s)}, s ∈ ℤ_r (r odd), all sharing two cards with G; G is class 0 and K is class 1; Prop DC says
that K ≅ G iff τ′ ∈ Λ_AτΛ_A. I do not know whether class 1 can be hypomorphic to class 0.

#### C1.14 (Lemma S under NI: equal fixed-point counts need no parity hypothesis)

For (Y, τ) say **NI(Y)** if C(τ) contains no involution w ≠ τ with exactly |F_Y| fixed points.
- (a) If NI(Y), (Y′, τ′) is a graph with involution, |Fix τ′| = |F_Y| and φ : Y′ → Y is an
  isomorphism, then some λ ∈ Aut(Y) makes λφ τ′–τ-equivariant.
- (b) OC(Y) ⟹ NI(Y).
- (c) (Reading NI on the quotient.) Every involution of C(τ) ∖ E covers an involution β of the
  signed quotient 𝔜 = (Ȳ, [σ_Y]), and a lift w of β has
  |Fix w| = #{f ∈ F_Y : βf = f} + 2·#{j ∈ I_Y : βj = j, w is the identity on P_j}.
  So NI(Y) fails iff some involution β ∈ Aut(𝔜) has an involutive lift w with
  2·#{j : βj = j, w|_{P_j} = id} = #{f ∈ F_Y : βf ≠ f}.

*Proof.* (a) θ := φτ′φ⁻¹ is an involution of Y with |F_Y| fixed points; by C1.6 (c) and NI it is
conjugate to τ: μθμ⁻¹ = τ, and λ := μ works. (b) Under OC, E is a normal subgroup of odd index in
C(τ) (C1.6 (a), (b)), so every involution of C(τ) lies in E, and (✱) of C1.1 applies. (c) An
involution w ∈ C(τ) ∖ E has w̄ ≠ 1 and w̄² = 1 (Fact Q). A vertex fixed by w lies in a w̄-fixed
orbit; on a β-fixed pair w is the identity or the swap. Elements of E ∖ {τ} have more than |F_Y|
fixed points by (✱). ∎

#### C1.15 (Theorem FG-F: rigid signed pair-quotient and at least two fixed points)

Assume H1 and K = G^Q aligned. Let 𝔾_I := (D̄[I], [σ]) be the signed decorated quotient of
G − F, and let (𝔉, c) be the graph G[F] with each f ∈ F coloured by its set N_I(f) of
pair-neighbours. Suppose
- (b) Aut(𝔾_I) = 1;
- (d) |F| ≥ 2;
- (n) for every x ∈ F: no colour-preserving involution β of (𝔉 − x, c) moves exactly 2|I ∖ S|
  points for a union S ⊊ I of connected components of M (isolated pairs count as components).

Then Q is a cut of M. **In particular: H1, M connected, Aut(𝔾_I) = 1 and 2 ≤ |F| ≤ 2|I| imply
that Q is a cut**, with no hypothesis on any deleted graph.

*Proof.* Ω₀ := I is admissible (C1.8 (a)), Φ = F, 𝔾₀ = 𝔾_I, and the type vector of f ∈ F is
N_I(f). Fix x ∈ F and Y := G − x. By C1.11 (b), C(τ)/E(Y) ≅ Aut(𝔾 − x) ≅ Aut(𝔉 − x, c) =: A_x, and
a colour-preserving automorphism β of 𝔉 − x lifts to the permutation β̃ of V ∖ x that moves only
fixed points (it preserves G[F ∖ x] and the F–pair adjacency, and commutes with τ). So
C(τ) = E(Y) × Ã_x, and the involutions of C(τ) are the β̃π_S with β² = 1, π_S ∈ E(Y); here
E(Y) = E(G) = {π_S : S a union of components of M} because x is not a pair. Now
|Fix(β̃π_S)| = 2|I ∖ S| + #{f ∈ F ∖ x : βf = f}, which equals |F_Y| = |F| − 1 iff β moves exactly
2|I ∖ S| points. For S = I this means β = id and the involution is τ. So (n) is NI(G − x).
By C1.14 (a) the card map K − x → G − x can be corrected to an equivariant one, and Fact L gives
a twist-carrying automorphism at x. This is hypothesis (e) of C1.12 for every x ∈ F; (b) and (d)
are assumed. C1.12 gives the conclusion.
For the special case: if M is connected, S ⊊ I forces S = ∅, and an involution of F ∖ x moves at
most |F| − 1 < 2|I| points. ∎

Calibration. The marker necklace of i4 #13 (one marker per gadget, blind marker cards) violates
(b): the product of the swaps (R_v R′_v), (R_w R′_w) at two gadgets is an automorphism of the
unsigned pair-quotient that preserves [σ]. So it is consistent with C1.15, and it shows that (b)
cannot simply be dropped: with a symmetric signed core, *all* fixed-point cards can be blind at
once, and the pair cards must do the work. t5 §2.6 has F = ∅.

#### C1.16 (FG⁺ for an invariant set that need not contain the cycles of M)

Assume H1 and K = G^Q aligned. Let Ω₀ ⊆ Ω, Φ := Ω ∖ Ω₀, and suppose
- (a′) for every v ∈ Φ, every ρ ∈ Aut(D̄ − v) maps Ω₀ onto itself;
- (b) Aut(𝔾[Ω₀]) = 1;
- (d) |Φ| ≥ 2;
- (e) at every v ∈ Φ there is a twist-carrying automorphism.

Then Q ∩ E(M[Ω₀ ∩ I]) is a cut of M[Ω₀ ∩ I]; that is, **every Q-odd cycle of M meets Φ.**

Examples of (a′): any union of the three classes F, I⁰ := {j ∈ I : ι_j = 0}, I¹ := {j ∈ I : ι_j = 1}
(kinds and ι are preserved by every automorphism of every D̄ − v); F ∪ {j ∈ I : |N_F(j)| ∈ 𝒦} for a
set 𝒦 of integers (then Φ consists of pairs, and deleting a pair changes no |N_F(·)|); every
admissible Ω₀ of C1.8.

*Proof.* The proof of C1.12 uses I_cyc ⊆ Ω₀ only in its last line. In detail: for v ∈ Φ,
M[Ω₀ ∩ I] ⊆ M − v and ρ_v(Ω₀) = Ω₀, so restricting the twist-carrying identity gives
(ρ_v|_{Ω₀})*s₀ = s₀ + q₀ with s₀ := [σ|_{M[Ω₀∩I]}], q₀ := [Q ∩ E(M[Ω₀∩I])]; by (b) all these
restrictions are one γ; ρ_v permutes Φ ∖ v with c(ρ_vu) = γ·c(u); (★_v) and the claim
γ·c(u) = c(u) follow as in C1.12; γ ∪ id_Φ ∈ Aut(D̄) = 1; so γ = id and q₀ = γ*s₀ − s₀ = 0. ∎

Remark. If v ∈ Φ ∩ T, the identity is twist-carrying at v, and the conclusion is trivial (all
Q-odd cycles pass through v). So C1.16 has content when Φ ⊆ F ∪ (I ∖ T).

#### Where Sitting 1 stops

**State.** Lemma S, QD(a), QD(b) are re-verified (C1.1–C1.4), with two repairs of the seed: the
count in QD(b) needs only CO (C1.4 (a)), and Lemma S needs only "odd" (C1.6 (b)) or "NI"
(C1.14). The gluing lemma of the seed is obtained in the following form (C1.8, C1.12, C1.15,
C1.16): *deletions at orbits off an invariant set Ω₀ can be compared on Ω₀; if the signed
quotient on Ω₀ is rigid and at least two orbits lie off Ω₀, a count of type vectors forces the
common core automorphism γ to extend by the identity, which contradicts Aut(D̄) = 1.* The
instance with no hypothesis on any deleted graph is C1.15: H1, M connected, 2 ≤ |F| ≤ 2|I|, and
(D̄[I], [σ]) rigid ⟹ Q is a cut. **ML itself is not reached.**

**The profile after this sitting.** A counterexample to ML must have, for every invariant Ω₀
(C1.16 (a′)) that contains a Q-odd cycle and has |Ω ∖ Ω₀| ≥ 2: a non-trivial automorphism of the
signed quotient 𝔾[Ω₀], or an orbit v ∉ Ω₀ without twist-carrying automorphism (then Aut(𝔾 − v)
contains an involution, of the kind in C1.6 (c) if v ∈ F). With Ω₀ = I: the signed pair-quotient
is symmetric, or |F| ≤ 1, or (M connected) |F| > 2|I| with the exotic involution of C1.15 (n).
In addition the second-level profile of C1.10 holds for every two orbits off T.

**Blocked at.** Orbits on the cycles of M when no invariant rigid Ω₀ separates them from two
other orbits: the "pure core" (F = ∅ or |F| ≤ 1, every pair on a cycle, 𝔾 − i symmetric or
ρ_i moving the core), and symmetric signed cores (necklace type). There the deletions P_i change
M itself and I found no common ground for two deletions.

Three sub-routes from here (most promising first):
1. **Symmetric core, relative rigidity.** Replace (b) by rigidity *relative to the deck*: for
   v ∈ Φ the admissible restrictions form a coset G_vγ_v ⊆ Aut(𝔾₀)γ₀ (C1.8 (d)), and (★_v) holds
   for each of its elements. Show that the system {(★_v) with γ ∈ G_vγ_v : v ∈ Φ} together with
   C1.10 (a) for pairs v, w ∈ Φ forces a common γ when Φ meets every orbit of Aut(𝔾₀) on type
   vectors. First test: the decorated marker necklace (one marker per gadget), where the system
   is consistent — so core deletions must enter; use C1.16 with Ω₀ = F ∪ I⁰ or F ∪ I¹.
2. **Pinned pair hole (line R2) through C1.13.** G and K differ at the single vertex u_i by an
   odd-order automorphism g of G − P_i inverted by τ. Complete X = G − P_i by r copies of the
   pair (the Godsil–Kocay completion is finite here: the dihedral group ⟨g, τ⟩ acts), and compare
   the cards of class 0 and class 1 at the vertices of X; H1 enters through Aut(G) = E.
3. **Even symmetric deletions.** When Aut(𝔾 − v) has an involution β (C1.6 (c), C1.14 (c)), the
   lift is a common automorphism of G − ṽ and K − ṽ whenever β fixes the cycles of M pointwise
   (as in C1.15). Run FPK inside the card with the common 2-group ⟨τ, β̃⟩ (t5 §4.1 remark) to get
   a mod-2 statement about β-invariant deletions, and repeat the descent on the quotient by β.

**Lean notes** (Mathlib names found by the authors of i4, i5 with grep; not re-grepped here).
- C1.1, C1.6, C1.14: `IsPGroup.card_modEq_card_fixedPoints` (GroupTheory/PGroup.lean) for the
  coset action; `orderOf`, `pow_orderOf_eq_one` for the dihedral computation of C1.6 (c); no Sylow
  theory. Automorphism groups as `G ≃g G`. Medium.
- C1.3: block inversion over ℝ[[t]] has no ready API; state it coefficientwise as in the checked
  walk files, or replace it by the statement "walk-equivalent ⟹ same orbit" plus a determinant
  identity. High; this is the expensive part of QD(b).
- C1.12 / C1.15 / C1.16: once twist-carrying automorphisms are available, the proof is a
  `Finset.card` identity on fibres of a map into type vectors and an `Equiv` extension; low–medium.
  The cost is in the statement: "Aut(𝔾_I) = 1" must be phrased without new structures, e.g. as
  "every automorphism of G − F commuting with τ maps every τ-orbit onto itself" (CO(G − F), Fact Q),
  which is short. A class statement "H1 ∧ M connected ∧ 2 ≤ |F| ≤ 2|I| ∧ CO(G − F)" is G-only.
- FPK: the checked `…__disconnected__kelly_induced_count` plus
  `Equiv.Perm.card_fixedPoints_modEq` (i5 §4).

**Where this could break.**
- Fact L / Fact Q: sign conventions of the pull-back. Only the existence of ρ with
  ρ*[σ] = [σ] + [Q] or of its inverse is used, and the set of twist-carrying automorphisms is
  closed under the argument of C1.7 (b) either way.
- C1.3 (iii) needs the bijection to preserve kinds (so that m is preserved); isomorphisms induced by
  τ-equivariant maps do.
- C1.4 (a) / C1.7 (a) for v ∈ I use the first half of (S3) (fewer fixed points ⟹ no isomorphism);
  that half is proved under CO or OC only, not under NI. C1.15 uses fixed-point cards only, where
  it is not needed.
- C1.8 (a): "the cycles of M − v are the cycles of M" needs v on no cycle of M; for Ω₀ = I it is
  not needed.
- C1.12: the count (★_v) needs ρ_v to permute Φ ∖ v, which is admissibility.
- C1.15: the description C(τ) = E × Ã_x needs Aut(𝔾_I) = 1; the special case needs M connected on
  all of I (no isolated pair).
- None of the classes is known to be non-empty inside the residual of the step. H1 graphs with
  F = ∅ are untouched by C1.15.
- PM, PM⁺, Lemma OP, Lemma R, FPK are inputs from t2 / t5 (paper arguments there; the round-16
  main session re-checked FPK).

**Sources.** No new literature was used. Kelly's lemma (induced count) is the checked step cited in
t5 §4.1. The fixed-point congruence for a 2-group is Mathlib's
`IsPGroup.card_modEq_card_fixedPoints`. Everything else in this sitting is my own paper argument,
not refuter-checked.

#### C1.17 (addendum to Sitting 1: a G-only source of mutual fixing; class TOP2)

For an orbit u ∈ Ω let d(u) be the G-degree of a vertex of u, and for orbits u ≠ O let a(u, O) be
the number of neighbours that a vertex of u has in the orbit O (0 or 1 if O ∈ F; 0, 1, 2 for block
type 0, m, 2 if u, O ∈ I; 0 or 2 if u ∈ F, O ∈ I).

- (a) Let v ≠ w be orbits with no edge between them, and d(w) > d(v) > d(u) for every other orbit
  u. Then every automorphism of D̄ − v fixes w, and every automorphism of D̄ − w fixes v.
- (b) (Class TOP2.) Assume H1, K = G^Q aligned, v, w as in (a), twist-carrying automorphisms at v
  and at w (e.g. OC at both), and Aut(𝔾 − {v, w}) = 1. Then ρ_v = id and ρ_w = id: every Q-odd
  cycle of M passes through v and through w; if v or w is a fixed point or lies on no cycle of M,
  Q is a cut.
- (c) The same holds for the two orbits of *smallest* degree when they are unique and completely
  joined (no non-edge between them), by passing to the complements of G and K.

*Proof.* (a) The degree of a vertex of u in G − ṽ is d_{−v}(u) = d(u) − a(u, v), a function of the
kinds, block types and ι of D̄ − v, hence invariant under Aut(D̄ − v). As a(w, v) = 0,
d_{−v}(w) = d(w) > d(u) ≥ d_{−v}(u) for all u ∉ {v, w}: w is the unique orbit of largest degree in
D̄ − v. In D̄ − w: d_{−w}(v) = d(v) > d(u) ≥ d_{−w}(u).
(b) By (a), ρ_v(w) = w and ρ_w(v) = v. By C1.10 (a), ρ_wρ_v⁻¹ ∈ Aut(𝔾 − {v, w}) = 1, and
C1.10 (b) applies.
(c) The complement Ḡ has the automorphism τ, the same orbits and 𝒰(Ḡ) = 𝒰(G) (the walk vectors of
Ḡ lie in the span of those of G together with 1, by induction on k with Ā = J − I − A and
Jw_k ∈ span{1}; degree classes coincide), so H1 holds for Ḡ. Complementing a block turns a matching
into the other matching, so M is the same graph, K̄ = Ḡ^Q, and K̄ is an aligned hypomorph of Ḡ.
Degrees are reversed and "no edge" becomes "completely joined". Apply (b) to Ḡ. ∎

Remark. (b) is the pair-level gluing lemma in a form that applies on the cycles of M: it puts the
two top-degree orbits into T. It does not produce a contradiction by itself; what remains there is
the apex structure (line R2).

#### C1.18 (addendum: the apex with a pinned card map, under CO — what R2 inherits from this line)

Assume H1, K = G^Q aligned, t ∈ I with [Q_t] = 0 (every Q-odd cycle passes through t; this is what
C1.4 (b), C1.10 (b), C1.17 (b) deliver), CO at t, and a card map at u_t that fixes u′_t. Put
X := G − P_t and A := N_G(u′_t) ∖ {u_t}; for J ⊆ N_M(t) let A △ P_J be A with the vertex over each
j ∈ J replaced by its τ-partner ("the section flipped over J"). Then there are J′ ⊆ N_M(t) and
κ ∈ Aut(X) such that
- {tj : j ∈ J′} lies in the class [Q] (so Q is a cut iff J′ is the trace on N_M(t) of a union of
  components of M − t);
- κ has odd order and τκτ = κ⁻¹;
- **κ(A △ P_{J′}) = A.**

In particular, if Q is not a cut then κ ≠ 1: an odd-order automorphism of G − P_t, inverted by τ,
realises a non-cut sheet flip of the partner's section.

*Proof.* Since [Q_t] = 0, Q ∖ star(t) = δ_{M−t}(S) for some S ⊆ I ∖ t, and K₁ := π_SK = G^{Q△δ_M(S)}
has its twist inside star(t). π_S fixes u_t and u′_t, K₁ is aligned (π_SK − v ≅ K − π_Sv ≅ G − v),
and f∘π_S⁻¹ is a card map of K₁ at u_t fixing u′_t. So assume Q = {tj : j ∈ J}. Then K − P_t = X
literally and N_K(u′_t) ∖ {u_t} = A △ P_J. Let f° := f|_{V∖P_t} ∈ Aut(X); f°(A △ P_J) = A. With
τ′ := f°τf°⁻¹, g := ττ′, C1.13 (b) (CO implies OC) gives r := ord(g) odd and τ′ = κτκ⁻¹ for
κ := g^{(r−1)/2}; κ is a power of g, so τκτ = κ⁻¹. Now κ⁻¹f° conjugates τ to κ⁻¹τ′κ = τ, so
κ⁻¹f° ∈ C(τ) = E(X) by CO: κ⁻¹f° = π_{S′} with S′ a union of components of M − t. π_{S′} maps
A △ P_J to A △ P_{J′} with J′ := J △ (S′ ∩ N_M(t)), and {tj : j ∈ J′} = Q △ δ_M(S′). Hence
A = f°(A △ P_J) = κ(A △ P_{J′}). If Q is a cut of M then so is {tj : j ∈ J′} = δ_M(S″), and
S″ ∌ t may be assumed; an edge set inside star(t) equals δ_M(S″) iff S″ is a union of components
of M − t, and then J′ = S″ ∩ N_M(t). Conversely such a J′ gives a cut. If κ = 1 then
A △ P_{J′} = A, J′ = ∅. ∎

