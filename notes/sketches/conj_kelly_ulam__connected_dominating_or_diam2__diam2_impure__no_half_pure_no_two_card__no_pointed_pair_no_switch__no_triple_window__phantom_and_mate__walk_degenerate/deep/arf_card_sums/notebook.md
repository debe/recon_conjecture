# Notebook: arf_card_sums (line R4) — Gauss/Arf sums on the full-size cards against the Q-blind twin

Paper only. **Nothing here is checked; no claim is a result.** Step
`conj_kelly_ulam__…__phantom_and_mate__walk_degenerate` (frozen). No graph was enumerated, sampled
or counted by machine. One hand-built family is used as a counterexample to a lemma (C1.10).

## Goal

Lemma ML, the signed-cover problem (`notes/rounds/16.md`; `t4.md` §9; `t5.md` §6).
- Setting H1: τ is an involutive automorphism of G, and 𝒰(G) = Fix(τ), where 𝒰 is the span of the
  walk vectors and the degree-class indicators. M_τ is the matching graph on the τ-pairs and σ its
  signature. K = G^Q is an aligned hypomorph (K − v ≅ G − v for every v), obtained by flipping the
  matchings on Q ⊆ E(M_τ).
- To do: argue that Q is a cut of M_τ (equivalently G^Q ≅ G), or give an explicit, hand-verified
  counterexample (n ≥ 14).

Seed of the line (thread 1 of `notes/literature/undeepened_lines.md` §2.1; ideas i3 #4
`arf_gauss_sum`, i3 #5 `card_gauss_localized`, i3 §A; all unrefereed when seeded):
- Γ(G) := Σ_{W⊆V} (−1)^{e(G[W])}, the Gauss/Brown sum of the edge-parity quadratic form over 𝔽₂.
  Claimed expansion: Γ(G) = 2^{|I|} Σ_{S∈𝓔} w(S) σ(M[S]) with σ-free weights w, so
  Γ(K) = Γ(G) iff the Q-odd terms cancel.
- Unlike walk/spectral data (round 16: blind) and Kelly counts with naming gadgets (bounded by the
  n − 1 budget, t4 §6, §9), the per-card Γ uses full-size cards.
- First lemma: the per-card formula Γ(G − u_i) = ½Γ(G) + 2^{|I|−1} Σ_{S∈𝓔_i∖𝓔} w(S)σ(M[S]) (i3 #5),
  the version at a fixed vertex f ∈ F, and the graded Γ_t. Re-derive the global formula first.
- Decisive test (paper, on a configuration): evaluate on the t4 §8 minimal two-cycle configuration
  (Z, Z′ through i with opposite signs, items 1–2 of §8 imposed, Prop FO). Either every Q-odd term
  of Z is matched by one of Z′ at every hole and every grade (then R4 is dead and the twin is the
  ceiling for all deck counts), or not (then Γ beats the twin).
- Calibration: spanning_counts C2.4 (normalised Hadamard core with markers; H1 holds; two-/three-site
  tests blind) must be tested against Γ. Second test: a decoration that breaks the automorphic
  twist only through complete blocks.
- Kill test: if Γ(G − v) is a function of the characteristic polynomial and proper-subgraph counts
  of G − v, the line is dead (round 16).
- Lean cost note: only Kelly's induced count and the edge count are needed.

## Verified lemmas

(Referee-owned.) Paper verdicts of an independent referee, not Lean gate verdicts. Every proof
below was re-checked line by line, including the hand checks (P₄ and P₃, C₆ against 2C₃, the
16t³ transfer check, the 8-vertex check of (11), the recurrences of C1.9(d)). Notation as in
Sitting 1.

- **C1.1 (refereed, sitting 1).** For every graph G with an involutive automorphism τ:
  Γ_t(G) = Σ_{S⊆I, M[S] even} (2t)^{|S|} (−1)^{e_C(S)+e⁺(S)} Φ^t_F(S) Π_{j∉S} β_j(S)  (1). At t = 1,
  Γ(G) = 2^{|I|} Σ_{S∈𝓔} (−1)^{e_C(S)+e⁺(S)} Φ_F(S) with 𝓔 = {s ∈ 𝔽₂^I : Zs = ι}, Z = A_M + diag(ι),
  a coset of ker Z that is never empty (ι ⊥ ker Z)  (2). Section form: Γ(G) = 2^{|I|} Σ_{x⊆F, S∈𝓔}
  (−1)^{q_G(x ∪ u_S)}.
- **C1.2 (refereed, sitting 1).** For Q ⊆ E(M) and K = G^Q: q_K(W) = q_G(W) + e_Q(S(W)) for every W;
  so in (1), (2) the term of S is multiplied by (−1)^{e_Q(S)}, giving (3); for M[S] even, e_Q(S)
  depends only on [Q] ∈ H¹(M; 𝔽₂).
- **C1.3 (refereed, sitting 1).** Γ_t(G) = X_i + W_i + t²Y_i and Γ_t(G − u_i) = X_i + ½W_i, hence (4);
  at t = 1, Γ(G − u_i) = ½Γ(G) + 2^{|I|−1} Σ_{S} (−1)^{e_C(S)+e⁺(S)} Φ_F(S), the sum over
  {s : s_i = 0, Zs = ι + e_i}  (5). Referee note: the condition s_i = 0 is part of the set; the gloss
  "𝓔 with the parity condition at i dropped" alone would also admit s with s_i = 1, which are not
  even at i and must be excluded. Remark (Z invertible) also checked.
- **C1.4 (refereed, sitting 1).** For f ∈ F, Γ_t(G − f) is (1) with F ∖ {f}, and (6) holds. For an
  aligned hypomorph K = G^Q: (I0) [Γ_t(G)]_Q = 0; (Ii) [X_i]_Q = t²[Y_i]_Q and [W_i]_Q = −2[X_i]_Q for
  every i; (If) [Γ_t(G − f)]_Q = 0 for every f ∈ F; and their t = 1 forms.
- **C1.5 (refereed, sitting 1).** For an aligned hypomorph G^Q with Q not a cut and Q-girth ℓ, over
  the Q-odd ℓ-cycles Z of M: (a) Σ_{Z∋i} (−1)^{e_C(Z)} σ(Z) = 0 for every i ∈ I; (b) Σ_Z
  (−1)^{e_C(Z)+a(f,Z)} σ(Z) = 0 for every f ∈ F.
- **C1.6 (refereed, sitting 1).** (a) For every graph X on m vertices, Γ(X) ∈ {0, ±2^{m−r/2}},
  r = rank_{𝔽₂} A_X (even), and Γ(X) ≠ 0 iff q_X vanishes on ker(A_X mod 2). (b) Γ(G − v) is a
  function of the induced counts of G − v (definition). (c) The pair of C1.7 satisfies H1 (15
  distinct orbit degrees), has equal characteristic polynomials of the graphs and of all cards (B² =
  4·Id on the core for both signatures, B = −Id on markers, common symmetric part), ties all
  two-/three-site and theta tests (spanning_counts C2.4–C2.5, refereed there), and Γ(K) = −Γ(G) ≠ 0;
  so Γ is not a function of φ(G) and the φ(G − v). (d) If Z is invertible, the t = 1 package is at
  most |I| + 1 linear conditions ⟨[Q], [M[S]]⟩ = 0.
- **C1.7 (refereed, sitting 1).** For the normalised-Hadamard calibration pair of spanning_counts
  C2.4 (n = 30, F = ∅, |I| = 15): Γ(G) = 2¹⁹ and Γ(K) = −2¹⁹.
- **C1.8 (refereed, sitting 1).** For a gadget (a, b; R, R′) with (g1), (g2) and every U ⊆ V ∖ Int:
  Γ_t(G^{Q_a} − U) − Γ_t(G − U) = −Ω(t) Σ_{W₀} t^{|W₀|} (−1)^{e(G[W₀])} c_a c_b  (7). (i) For
  decorations with N(u_X) = N(u′_X) in D_X, Ω = 4t[(1 + ε_{R′}t²) in_R out_{R′} − (1 + ε_R t²) out_R in_{R′}]
  (8). (ii) On a decorated necklace with G the graph whose winding cycle is σ-positive,
  Γ_t(G) − Γ_t(G^Q) = 2 Π_v (t · in_{A_v} · Ω_v)  (9); a plain matching link contributes −2σ. (iii) If
  two gadgets have Ω(t₀) = 0, then Γ_{t₀}(G^Q) = Γ_{t₀}(G) and Γ_{t₀}(G^Q − x) = Γ_{t₀}(G − x) for every
  vertex x.
- **C1.9 (refereed, sitting 1).** The decoration calculus (10) for rooted trees of F-nodes and pair
  nodes; (a) one marker pair complete to P_R, R′ bare, ι_R = ι_{R′} = 0: Ω = −16t²(1 + t²); (b) the
  chain R — m′ — m″: Ω = −16t²(1 + t²)(1 − t)², so Ω(1) = 0 and Ω ≢ 0; (c) at t = 1 with all ι = 0,
  ρ(1) ∈ {0, 1} with the stated rule, and Ω(1) = 0 iff Π_{roots on R} ρ(1) = Π_{roots on R′} ρ(1);
  (d) pendant paths: out = a_k, in = (a_{k+1} − a_k)/t, Ω = 4(1 + t²) d_k against a bare route, every
  d_k (k ≥ 1) non-zero, d_k(1) = 0 iff k even, with the explicit d_2, d_4, d_6.
- **C1.10 (refereed, sitting 1).** For the 30-vertex graph G₃₀ and Q = {A_0R_0, A_0R′_0}: (i) Q is not
  a cut and G₃₀^Q ≇ G₃₀; (ii) Γ(G₃₀^Q) = Γ(G₃₀) and Γ(G₃₀^Q − x) = Γ(G₃₀ − x) for all 30 vertices x;
  (iii) Γ_t(G₃₀) − Γ_t(G₃₀^Q) = 2t³ · 64(1 + t²)³ d_2 d_4 d_6 ≠ 0 (zero of order exactly 3 at t = 1;
  lowest term −1024 t⁹), so G₃₀^Q is not hypomorphic to G₃₀; (iv) the stable partition is the
  partition into τ-orbits. The walk half of H1 for G₃₀ is not verified (as the claim itself says):
  G₃₀ limits only arguments that do not use it, and it is no counterexample to the GOAL.
- **C1.12 (refereed, sitting 1).** On a generalised necklace with Q in the winding class:
  (a) O_v = 2 Π_w (t · in_{A_w}) Π_{w≠v} Ω_w at λ = −1 (plain links Ω_w = −2σ); (b) Γ_t(G^Q) = Γ_t(G) and
  Γ_t(G^Q − x) = Γ_t(G − x) for all x, as polynomials, iff at least two gadgets have Ω_v = 0 in ℤ[t];
  (c) in the theta model, and whenever at most one gadget has equal route ratios N_X/s_X, no Q in the
  winding class gives an aligned hypomorph; (d) pendant paths with k and k + 1 vertices (ι = 0):
  Ω = 8t²(1 + t²)(−2t)^k, Ω(1) = ±2^{k+4}.
- **C1.13 (refereed, sitting 1).** For τ ∈ Aut(G) ∩ Aut(K), K an aligned hypomorph, and a pair P_i:
  (a) (PD) Σ_{W⊆V∖P_i, |W|=m} [φ(K[W]) − φ(G[W])] = Σ_{W⊇P_i, |W|=m} [φ(K[W]) − φ(G[W])] for every
  isomorphism-invariant φ and m ≤ n − 1; (b) for K = G^Q, Z(X^{Q′}) − Z(X) = t²λ^{ι_i}[Z^{ν_i}(X^{Q′}) −
  Z^{ν_i}(X)]  (12); (c) the lowest-order formula for Z^ν(X^{Q′}) − Z^ν(X) over the Q-odd ℓ_i-cycles of
  M − i (zero if Q′ is a cut of M − i); (d) if M − i has a Q-odd cycle, Z(K − P_i) − Z(G − P_i) =
  O(t^{ℓ_i+2}), Σ σ(Z) over the Q-odd ℓ_i-cycles of M − i with κ(Z) = k is 0 for every k, and there
  are at least two such cycles.
- **C1.14 (refereed, sitting 1).** With D(w) := Z(K; w) − Z(G; w) for τ-symmetric G, K on one vertex
  set: (a) the two-variable package (Z_{t,λ} of the graphs and of every card agree) holds iff D and
  all first partials of D vanish at w = t·1; (b) then D restricted to the w_i-line is c_i (w_i − t)²
  and to each w_f-line is 0, and (12) is the value at w_i = 0; (c) the expansion of D for K = G^Q,
  with lowest component −2(λ − 1)^ℓ Σ_Z σ(Z) λ^{κ(Z)} Π_{j∈Z} w_j over the Q-odd ℓ-cycles.

Sitting 2 referee note: every proof below was re-checked line by line, including the Schur
complement of C2.8(a), the expansion (b) of C2.2, the C₆/2C₃ and C₈/2C₄ section tables of C2.4,
and the G₃₀ and G₉ data of C2.6. C2.4(c)(3) was re-derived without Lemma X: count the lifts of
each quotient homomorphism; a lift exists iff every cycle of the constraining edges (matching
blocks and inner edges) has sign product +1, and the mod-2 image of such a cycle is an even
subgraph of M with fewer than ℓ edges, hence Q-even. The words "fractionally isomorphic" in
C2.4(c)(3), C2.5(b), C2.6(c) and the forest sentence of C2.6(c) rest on the cited (UNVERIFIED)
theorems of Dvořák / Dell–Grohe–Rattan and Immerman–Lander. Everything else is self-contained.

- **C2.1 (refereed, sitting 2).** For r ≥ 2 and graphs A_1, …, A_r with |V(A_a)| ≥ 1 and Σ|V(A_a)| = n,
  the number N_{A_1,…,A_r}(Y) of ordered partitions (W_1, …, W_r) of V(Y) with Y[W_a] ≅ A_a is
  deck-determined. In particular the multiset {(Y[W], Y − W) : ∅ ≠ W ≠ V} is reconstructible.
- **C2.2 (refereed, sitting 2).** (a) Z₂(Y; t, λ, μ) := Σ_W t^{|W|}λ^{e(Y[W])}μ^{e(Y−W)} is reconstructible;
  (b) Z₂ = μ^{e(Y)} Z^deg(Y; t, μ^{−1}, λμ), so the joint distribution of (|W|, e(Y[W]), d(W)) is
  deck-determined; (c) if G^Q is hypomorphic to G, D(w) of C1.14 vanishes on w_v = t·s^{deg v};
  (d) then, Q not a cut and ℓ the Q-girth, for every k, δ: Σ{σ(Z) : Z a Q-odd ℓ-cycle, κ(Z) = k,
  d(Z) = δ} = 0, with d(Z) = Σ_{j∈Z} deg(u_j).
- **C2.3 (refereed, sitting 2).** For hypomorphic G, K with a common involutive automorphism τ:
  (a) the numbers of partitions as in C2.1 with every part τ-invariant have the same parity in
  G and K; (b) if ∅ ≠ U ≠ V is τ-invariant and, for J = G and J = K, U is the only τ-invariant W with
  (J[W], J − W) ≅ (G[U], G − U), then K[U] ≅ G[U] and K − U ≅ G − U.
- **C2.4 (refereed, sitting 2).** (a) ½|𝒳_Y| ≡ i_Y + ii_Y (mod 2) and |𝒳_G| = |𝒳_K|; (b) (SwP) for
  twist-blind 𝔞, 𝔟: Σ_S (|{c/± : K_c[S] ∈ 𝔞}| − |{c/± : G_c[S] ∈ 𝔞}|) ≡ 0 (mod 2) over the S with |S| = L and
  G[F ∪ P_{I∖S}] ∈ 𝔟; S contributes 0 if Q ∩ E(M[S]) is a cut of M[S], an even number if M[S] is
  disconnected; (c) the listed classes (1)–(5) are twist-blind.
- **C2.5 (refereed, sitting 2).** For K = G^Q hypomorphic to G, Q not a cut, ℓ the Q-girth (no H1,
  no alignment): (a) for every twist-blind class 𝔟 of order n − 2ℓ and every k the number of Q-odd
  ℓ-cycles Z with κ(Z) = k and G − P_Z ∈ 𝔟 is even; (b) every Q-odd ℓ-cycle has a complement twin
  (same κ, remainders with equal degree sequence and equal hom(H, ·) for every H whose even subgraphs
  have < ℓ edges); (c) for every chordless Q-odd cycle Z, U_Z = V ∖ P_Z is not twist-unique (for U_Z = ∅:
  G^Q is not a hypomorph); (d) the same inside any τ-invariant U′ with K[U′] ≅ G[U′].
- **C2.6 (refereed, sitting 2).** (a) For G₃₀ the Q-odd cycles are the eight winding 6-cycles,
  Σ σ(Z)s^{d(Z)} = s^{18}(s − 1)³, and the degree-sequence class of G₃₀ − P_{Z_000} contains exactly one
  Q-odd 6-cycle; (b) for G₉, d(ARB) = 13 ≠ 12 = d(ASB) and the remainders are K_2 ⊔ K_1 and K_3, while in
  V − f both degree sums are 12, both remainders are K_2, and the section counts agree; (c) on a
  decorated necklace with Q the winding twist, if G^Q is a hypomorph then some gadget has
  hom(T, Θ_v^0) = hom(T, Θ_v^1) for every tree T.
- **C2.7 (refereed, sitting 2).** (a) A non-empty U twist-unique in a blind U′ (or in V) is blind;
  (b) there is no chain V = U_0 ⊋ ⋯ ⊋ U_r of successively twist-unique τ-invariant sets with a
  chordless Q-odd cycle Z of M[U_r] whose remainder U_r ∖ P_Z is twist-unique in U_r or empty;
  (c) with φ: K − u_i ≅ G − u_i and w = φ(u′_i): K − P_i ≅ G − u_i − w, and ii_K − ii_G ≡
  ½(|𝒳(G − u_i − w)| − |𝒳(G − P_i)|) (mod 2) for classes twist-blind inside V ∖ P_i.
- **C2.8 (refereed, sitting 2).** (a) H_P = ω_Pᵀ(N_PP)^{−1}ω_P; (b) H_{P_S} = 2w_Sᵀ(N⁺_SS)^{−1}w_S, the same
  for G and every G^Q; (c) for K = G^Q hypomorphic, Q not a cut, the number of Q-odd ℓ-cycles with
  given κ and given hitting series H_{P_Z} is even; (d) under H1 the walk series w_j are pairwise
  distinct.

Sitting 3 referee note: every proof below was re-checked line by line on paper, including the
degrees, edge count (38) and the walk-vector rank argument for H1 in G₁₆, the identity
B_K = P_0B_GP_0ᵀ and the symmetry EP_1 (PM⁺), the trace formula hom(H_8, Y) = tr(ΛA²ΔA²) and its
value 16, the twin remainders K_{1,3} ⊔ 4K_1 and K_{1,3} ⊔ C_4, the P_5 check of C3.2, and the full
degree and neighbour-degree table of C3.5. C3.1(d) was checked for the conditions listed there
only (for C1.13(d), the cycle-sum and two-cycle conditions; the ν_i-weighted sums also cancel).
G₁₆ is no counterexample to the GOAL: G₁₆^Q is not a hypomorph (C3.1(e), C3.5).

- **C3.1 (refereed, sitting 3).** The 16-vertex graph G₁₆ (7 pairs A_0, A_1, R_0, R′_0, R_1, R′_1, m; fixed f, f′;
  M = K_{2,4} ⊔ {m}; σ(A_0X) = +, σ(A_1X) = s(X), s = (+, −, +, −) on (R_0, R′_0, R_1, R′_1); complete blocks
  m–A_0, m–A_1, m–R_1; ι_{A_1} = 1; f ~ P_{R_0} ∪ P_{A_0} ∪ {f′}, f′ ~ P_{R′_0} ∪ P_{A_1} ∪ {f}) and Q = {A_1R_0, A_1R′_0}
  satisfy: (a) H1; (b) Q is not a cut, ℓ = 4, the Q-odd cycles are the four chordless Z_{XY}
  (X ∈ {R_0, R′_0}, Y ∈ {R_1, R′_1}) with κ = 0 and σ = s(X)s(Y); (c) Z_{R_0Y}, Z_{R′_0Y} are twins of opposite sign
  with equal d and isomorphic remainders (K_{1,3} ⊔ 4K_1, resp. K_{1,3} ⊔ C_4); (d) C1.5(a), (b), C1.13(d),
  C2.2(d), C2.5(a)–(c), C2.8(c), PM⁺ and (SwP) at L = 4 (with equality) all hold; (e) for the 8-vertex
  H_8 (4-cycle, pendant 3-path at p_1, pendant vertex at p_3), hom(H_8, G₁₆^Q) − hom(H_8, G₁₆) = 16, so
  G₁₆^Q is not hypomorphic to G₁₆. Hence H1 plus the conclusions of C2.5 do not imply ML (O2.1 → (B)).
- **C3.2 (refereed, sitting 3).** For Y with an involutive automorphism τ, I ≠ ∅, 1 ≤ L ≤ |I|, and a class 𝔠 of
  graphs of order n − L: (a) |𝒳_Y| (ordered covers (U_1, U_2) of V with Y[U_a] ∈ 𝔠) is deck-determined;
  (b) ½|𝒳_Y| ≡ i_Y + h_Y (mod 2), h_Y the number of (S, {c, −c}), |S| = L, with Y − sec_c(S) ∈ 𝔠; (c) for
  hypomorphic G, K with common τ and 𝔠 twist-blind on τ-invariant sets of order n − L, h_G ≡ h_K;
  (d) if no graph of 𝔠 has an automorphism of order 2, i_Y = 0 and the parity of h_Y is a deck
  invariant (each graph with its own involution having ≥ L pairs); (e) if I splits into non-empty
  I_1, I_2 with no matching block between them, h_Y is even for every 𝔠 as in (d).
- **C3.3 (refereed, sitting 3).** (a) π_U: G^Q − sec_c(S) → G^{Q+δ_M(U)} − sec_{c^U}(S) is an isomorphism, so
  the type of G^Q − sec_c(S) depends only on S and the switching class of the cone signature on M̂_S;
  (b) an orbit-preserving isomorphism G^Q − sec_{c′}(S′) → G − sec_c(S) forces S′ = S and Q = δ_M(U), a cut
  (no H1, no alignment); (c) if every isomorphism from a half-deleted graph of G onto X = G − sec_c(S)
  (S ≠ ∅) is orbit-preserving, the number of (S′, {c′, −c′}) with G − sec_{c′}(S′) ≅ X is 2^{r−1}, r the
  number of components of M meeting S, and X is asymmetric if M is connected.
- **C3.4 (refereed, sitting 3).** (HSU) M connected, ∅ ≠ S ⊆ I, X = G − sec_c(S), Q ⊆ E(M): if every isomorphism
  from a half-deleted graph J − sec_{c′}(S′), J ∈ {G, G^Q}, |S′| = |S|, onto X is orbit-preserving and G^Q is
  hypomorphic to G, then Q is a cut. (RST) M connected, and for some spanning tree T of M the identity
  is the only bijection of Ω = F ⊔ I mapping every edge of X_C ∪ T into |D̄| = X_C ∪ E(M): then every
  hypomorphic G^Q has Q a cut. Neither uses H1, alignment or a size budget.
- **C3.5 (refereed, sitting 3).** For (G₁₆, Q) of C3.1 and L = 2, the class 𝔠* of 14-vertex graphs with degree
  sequence (2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 7, 8) and exactly one degree-4 vertex with neighbour
  degrees {3, 5, 5, 7} is twist-blind, h_{G₁₆}(𝔠*) = 1 (S = {R_0, R_1}, c_{R_0}c_{R_1} = +) and h_K(𝔠*) = 0; so C3.2(c)
  separates G₁₆^Q from G₁₆ at order n.

Sitting 4 referee note: every proof below was re-checked line by line on paper, including the
orbit-size count of C4.1(a), the normal form of C4.2, the lift count of C4.4(a), the multigraph
list and all case splits of C4.4(b), (c) (θ_4, K_4 cases A and B, rings with and without
connectors), Lemma X and Theorem K of t4 §6.1–6.2 (re-derived here, since C4.5 and C4.10 rest on
them), the placement analysis and constants of C4.10(a), (b), the annihilator description and
degree exactness in C4.10(d), the case r = N − 1 of C4.10(e) (it does not need θ_v to differ from
the eigenvalues on 𝒲), and the 14-vertex codegree table of the K_{2,3} hand check (−48 = −12·4).
The words "stable colour" in C4.8(c) rest on the cited (UNVERIFIED) rooted-tree form of
Dvořák / Dell–Grohe–Rattan; the tree-count forms are self-contained.

- **C4.1 (refereed, sitting 4).** Y a graph, Γ ≤ Aut(Y), L ≥ 1, 𝔠 an isomorphism-closed class of graphs of order
  n − L; 𝒳 = ordered pairs of disjoint L-sets (D_1, D_2) with Y − D_a ∈ 𝔠; Sec = {(D, g) : g ∈ Γ, g² = 1 ≠ g, |D| = L,
  D ∩ gD = ∅, Y − D ∈ 𝔠}. If (i) Γ is a 2-group and no graph of 𝔠 has an automorphism of order 2, or (ii) every
  graph of 𝔠 is asymmetric: (a) |Γ| divides |Sec| and |Sec| ≡ |𝒳| (mod 2|Γ|); (b) for hypomorphic Y, Y′ with
  such subgroups of equal order, |Sec_𝔠(Y, Γ)| ≡ |Sec_𝔠(Y′, Γ′)| (mod 2|Γ|); (c) for Γ_M (r components of M, I ≠ ∅,
  L ≤ |I|, 𝔠 without involutions): Sec = {(sec_c(S), τ)}, every counted S meets every component, 2^{r−1} | h_Y(𝔠),
  h_Y(𝔠) ≡ ½|𝒳_Y(𝔠)| (mod 2^r), and h_K(𝔠) ≡ h_G(𝔠) (mod 2^r) for K = G^Q hypomorphic to G.
- **C4.2 (refereed, sitting 4).** (HSU′) G with involutive τ, M with r components, ∅ ≠ S ⊆ I meeting every
  component, c ∈ {±1}^S, X := G − sec_c(S), Q ⊆ E(M). If every isomorphism from a half-deleted graph
  J − sec_{c′}(S′), J ∈ {G, G^Q}, |S′| = |S|, onto X is orbit-preserving and G^Q is hypomorphic to G, then Q is a cut.
  (No H1, no alignment, no size budget, no connectivity of M.)
- **C4.4 (refereed, sitting 4).** K = G^Q an aligned hypomorph, Q not a cut, ℓ the Q-girth, 𝒵 the Q-odd ℓ-cycles,
  H their union, H_0 a component, 𝒵_0 the members in H_0: (a) (V) Σ_{Z∈𝒵, Z∋j} σ(Z) = 0 for every j ∈ I; (b) β(H_0) ≥ 3;
  (c) if β(H_0) = 3 then H_0 = R(p, q; e, f) with p, q ≥ 2, 𝒵_0 = the four winding cycles W_st, ℓ = p + q + e + f,
  D_1, D_2 Q-even, σ(W_st) = ε x_s y_t (x = y = (1, −1)), σ(D_1) = σ(D_2) = −1, and (−1)^{e_C(W_st)} constant;
  (d) if moreover 𝒵 = 𝒵_0, then d(A_1) = d(A_2) or d(C_1) = d(C_2).
- **C4.5 (refereed, sitting 4).** K = G^Q hypomorphic to G with common τ, Q not a cut, the Q-odd ℓ-cycles of M exactly
  the four winding cycles of R(p, q; e, f) with σ(W_st) = ε x_s y_t: (a) z^{p+e} S(z) + z^{q+f} S(z^{−1}) = 0 for
  g ∈ 𝒫_k, g′ ∈ 𝒫_{k′}, ℓ + k + k′ ≤ n − 1; (b) if p = q = 2: δ_A(g)δ_C(g′) + δ_A(g′)δ_C(g) = 0 for such g, g′, and
  k_A + k_C ≥ n − ℓ; (c) under H1 moreover k_A, k_C ≤ max(r, D) − 1 ≤ N − 1, min(k_A, k_C) ≥ |I| − ℓ + 1 ≥ 3, the twins
  agree on every rooted tree with ≤ |I| − ℓ edges, D ≤ N − 2 and r ≥ (n − ℓ)/2 + 1; (d) the G₁₆ values
  k_C = 1, k_A = 3.
- **C4.6 (refereed, sitting 4).** G, K hypomorphic with common involutive τ, 𝔠 twist-blind on τ-invariant sets of
  order n − L: (a) the number of pairs {D, τD}, |D| = L, D ≠ τD, Y − D ∈ 𝔠, is the same for G and K; (b) for L = 2,
  if F = ∅ or K − f ≅ G − f for every f ∈ F, then h_K(𝔠) = h_G(𝔠).
- **C4.7 (refereed, sitting 4).** Setting of C4.4, M̃ the Q-double cover: (a) ℓ = min_j dist(j^+, j^−); for j ∈ H the
  geodesics j^+ → j^− are the lifts of the two traversals from j of the members of 𝒵 through j, with signed
  sum 0; every member of 𝒵 is isometric in M; (b) (lens) if two opposite geodesics j^+ → j^− share an interior
  vertex, there are Z_1 = P_0 ∪ R_1, Z_2 = P_0 ∪ R_2 in 𝒵 through j of opposite signs, P_0 a path with ≥ 1 edge
  containing j, R_1, R_2 internally disjoint of equal length λ ≥ 2, D = R_1 ∪ R_2 Q-even with σ(D) = −1;
  (c) the dichotomy at each j ∈ H (the torus remark is a pattern, not a graph).
- **C4.8 (refereed, sitting 4).** (a) For internally disjoint a–b routes A_1, A_2 of M, length p ≥ 2,
  σ(A_1 ∪ A_2) = −1, after the stated relabelling: θ(G^{Q_0}) = 𝓡_A ∪ θ(G ∖ 𝓡_A) = Ex_A(G). (b) On a ring as in
  C4.4(c): Q + Q_0 ∈ Cut(M) gives G^Q ≅ Ex_A(G), Q + Q_0^C ∈ Cut(M) gives G^Q ≅ Ex_C(G), both when every cycle of M lies
  in the ring; for R(2, 2; 0, 0) twisting bA_1, bA_2 exchanges s_{A_1}, s_{A_2}. (c) For Q inside a component I_1, not
  a cut, K aligned, v ∉ P_{I_1}: π_{I_1} restricts to an involution of G − v with matching graph M[I_1] and the
  same signature, (G − v)^Q = K − v ≅ G − v, identity (K) holds in G − v with left side 0 for all rooted trees
  (no budget); in colour form (cited theorem) the stable colouring of G − v is not discrete on the
  π_{I_1}-orbits; on a ring with single-pair routes, in G − v the A-twins are tree-equivalent or the
  C-twins are.
- **C4.9 (refereed, sitting 4).** Setting of C4.5(b), (c) (H1, single-pair ring): (a) 𝒫_{k*−j} ⊥ 𝒦_j for 0 ≤ j ≤ k*;
  (b) dim 𝒦_j ≥ j + 2 for 0 ≤ j ≤ k* + 1; (c) k + 1 ≤ dim 𝒫_k ≤ k + 1 + c_0 ≤ k + |F| + ℓ − 2 for 0 ≤ k ≤ k*, hence
  min(k_A, k_C) ≤ N − 2; for F = ∅, ℓ = 4, dim 𝒫_k ∈ {k + 1, k + 2} for k ≤ |I| − 4 (the five-dimension example
  for the eight trees with ≤ 3 edges needs 3 ≤ |I| − 4, i.e. |I| ≥ 7); (d) g ∈ 𝒫_j with j + c_0 ≤ min(k*, D − 1) is
  constant on all but at most c_0 degree classes (for F = ∅, ℓ = 4: c_0 ≤ 1, as k* ∈ {|I| − 4, |I| − 3});
  (e) under H1, if dim 𝒫_k ≥ k + |F| + ℓ − 1 for some k ≤ |I| − ℓ, no twist whose Q-odd ℓ-cycles are the four
  winding cycles of a single-pair ring is an aligned hypomorph.
- **C4.10 (refereed, sitting 4).** Setting of C4.5(b) (ring R(2, 2; e, f)): (a) Δ(Ā^m) = 0 for 1 ≤ m ≤ min(e, f) + 2;
  (b) Σ_y (a_{A_1y} − a_{A_2y}) g(y) (a_{yC_1} − a_{yC_2}) = 0 for g ∈ 𝒫_k, k ≤ n − ℓ − 2, and under H1 for every orbit y
  a_{A_1y} = a_{A_2y} or a_{C_1y} = a_{C_2y}; (c) κ_A + κ_C ≥ n − ℓ, and under H1 equal twin degrees and κ_A, κ_C ≤ r − 1;
  (d) under H1 with r = N, the moment representation and d_A + d_C ≥ min(e, f) + 5; (e) **under H1 and F = ∅ no
  aligned hypomorph G^Q with Q not a cut has Q-girth 4 and Q-odd 4-cycles forming exactly the four cycles of
  a K_{2,4} ring; hence (C4.4) for F = ∅, ℓ = 4 the union of the Q-odd 4-cycles is disconnected or has cycle
  rank ≥ 4.** This is a class statement, not ML.

## Open

Seeded at creation; the sittings add their own lists.
- S-O1. Does the Γ family (global, per-card, graded) force [Q] = 0 under H1 on any structural class
  (class SPAN)?
- S-O2. Is the Q-blind twin of t4 §8 a ceiling for the Γ family?

Status after Sitting 1 (not refereed):
- S-O1: on generalised necklaces, exactly when fewer than two gadgets are balanced in ℤ[t]
  (C1.12(b)); in general only necessary conditions (C1.11, C1.13). Open in general.
- S-O2: no. Agreement to bounded depth is not a ceiling (C1.12(d)). The ceiling at t = 1 is the
  coarse ratio ρ(1) (C1.9(c), C1.10); at all grades it is open (O1.1).
- O1.1–O1.4: see "Open after Sitting 1" in Sitting 1.

## Tried and failed

(Referee-owned.)

- **C1.11 (sitting 1; referee).** Part (e) is false as stated. "In particular there are at least
  two shortest paths" fails when d = ∞. Then the hypothesis of (c) holds with Q = Q_a, which is the
  cut δ(T) by (d), so G^Q ≅ G is aligned, and M₀ has no a–b path. Example: M is the gadget 4-cycle
  aRbR′ alone. Repair: assume d < ∞ (equivalently Q_a, hence Q, is not a cut). Parts (a)–(d), the
  8-vertex hand check of (11), and (e) under d < ∞ all check line by line.
- **C4.3 (sitting 4; referee).** Part (d)(iii) is false as stated: J is left arbitrary, but the step
  "|E(M) ∩ Q| = 2" holds only for |J| = 2. For |J| odd, E(M) is Q-odd and adds σ_G(E(M))(1 − z)⁸ = (Π_X s(X))(1 − z)⁸
  to the left side of (13) (example: J = {R_0}). Repair: assume |J| even (then E(M) is Q-even and the formula
  holds; the product pattern has |J| = 2). Parts (a), (b), (c) with (13), (d)(i), (d)(ii) check line by line.

## Sittings

### Sitting 1

Thinker, 2026-12-08. Read first: `notes/rounds/16.md`, `t2.md` §5, `t4.md`, `t5.md`,
`deep/ideas/i3.md`, `deep/ideas/triage.md` (R4), `notes/literature/undeepened_lines.md`,
`deep/spanning_counts/notebook.md`, `deep/f2_chain_gluing/notebook.md`, `desk.py status` (dead ends
1–11 respected: nothing below ties a vertex function along σ, concludes Δ = 0, averages over
Aut, extends PM⁺ by walk data, uses the L2 supergraph, or fills chains).

**Outcome in one paragraph.** The formulas of i3 #4 and #5 are correct (C1.1–C1.4, with hand
checks of signs). The kill test does not fire in its meaningful reading (C1.6), and Γ at t = 1
separates the calibration pair C2.4 (C1.7: Γ(G) = 2¹⁹ = −Γ(K)). On twins the answer is split.
The Q-odd terms of Z and Z′ are **not** matched by items 1–2 of t4 §8 (C1.5, C1.12(d)): they are
governed by one polynomial per two-route gadget, the imbalance Ω (C1.8), which sees the routes
to every depth. But the ungraded family (Γ and every per-card Γ at t = 1) has a ceiling strictly
below the cards: it is a rank-and-Arf invariant (C1.6), Ω(1) = 0 for explicit decorations that
no automorphism exchanges, including complete-block-only ones (C1.9), and G₃₀ (C1.10) is a
hand-verified 30-vertex graph with G₃₀^Q ≇ G₃₀ on which Γ and all 30 per-card Γ agree. The graded
Γ_t separates G₃₀. Deleting a vertex **inside** the structure that carries the twist gives more:
for a private gadget the outer two-point function must vanish identically, whatever the routes
are (C1.11); on necklaces Γ_t is blind at every card iff two gadgets are balanced in ℤ[t]
(C1.12); and for every pair i of every τ-symmetric graph the twist difference of G − P_i vanishes
two orders beyond its a-priori order, so the shortest Q-odd cycles of M − i cancel (C1.13, an
unconditional companion of the checked `found_pair_deletion_descent`). Whether Γ_t has a ceiling
of the t = 1 kind under H1 is open (O1.1). **ML is not reached. Verdict for R4: not dead, not
sufficient; its durable output is the pair-deletion identity (12) and C1.13(d).**

#### Notation

- V = F ⊔ ⋃_{i∈I} P_i, P_i = {u_i, u′_i}, τ swaps u_i ↔ u′_i and fixes F. Decorated base D̄ as in
  t5 §1.1: F–F adjacency; f–i ∈ {0,1} (f ~ both of P_i or neither; write f ~ P_i); i–j ∈ {empty,
  matching, complete}; ι_i := [u_i ~ u′_i]. M = M_τ is the graph of matching blocks, C the graph of
  complete blocks. Sheets are labelled so that σ(jk) = +1 iff u_j ~ u_k (then u′_j ~ u′_k), and
  σ(jk) = −1 iff u_j ~ u′_k.
- For S ⊆ I: M[S] the induced subgraph of M, d_S(j) := |N_M(j) ∩ S|, e(M[S]) its edge number,
  e_C(S) the number of complete blocks inside S, e⁺(S) the number of σ-positive edges of M[S],
  σ(M[S]) := Π_{jk∈E(M[S])} σ(jk) = (−1)^{e(M[S])−e⁺(S)}. "M[S] is even" means every degree of M[S]
  is even. For x ⊆ F: a(x, S) := #{(f, j) : f ∈ x, j ∈ S, f ~ P_j}.
- For W ⊆ V: x := W ∩ F; S(W) := {j : |W ∩ P_j| = 1}; T(W) := {j : P_j ⊆ W}; for j ∈ S(W) the
  sheet c_j := +1 if u_j ∈ W, −1 if u′_j ∈ W. q_G(W) := e(G[W]) mod 2.
- Γ_t(G) := Σ_{W⊆V} t^{|W|} (−1)^{e(G[W])} ∈ ℤ[t], Γ := Γ₁. Φ^t_F(S) := Σ_{x⊆F} t^{|x|}
  (−1)^{e(G[x]) + a(x,S)}, Φ_F := Φ¹_F. β_j(S) := 1 + t²(−1)^{ι_j + d_S(j)} for j ∉ S.
- Z := A_M + diag(ι) over 𝔽₂ (an I × I symmetric matrix); s ∈ 𝔽₂^I is identified with its support S.

#### C1.1 (global formula, graded; the first half of the first lemma)

**Claim.** For every graph G with an involutive automorphism τ (H1 not needed):

    Γ_t(G) = Σ_{S ⊆ I, M[S] even} (2t)^{|S|} · (−1)^{e_C(S) + e⁺(S)} · Φ^t_F(S) · Π_{j∉S} β_j(S).      (1)

At t = 1:

    Γ(G) = 2^{|I|} Σ_{S∈𝓔} (−1)^{e_C(S)+e⁺(S)} Φ_F(S),     𝓔 := {s ∈ 𝔽₂^I : Z s = ι}.              (2)

𝓔 is a coset of ker Z and is never empty. Since (−1)^{e_C(S)+e⁺(S)} = (−1)^{e(M[S])+e_C(S)} σ(M[S]),
(2) is i3 #4's formula with w(S) = (−1)^{e(M[S])+e_C(S)} Φ_F(S), and 𝓔 is i3's set.

**Proof.** Fix W with data (x, T, S, c). Count e(G[W]) mod 2 block by block.
- F–F: e(G[x]). F–pairs: f ∈ x with f ~ P_j contributes |W ∩ P_j|, which is odd iff j ∈ S: a(x, S).
- Inner edges: ι_j for j ∈ T.
- Empty blocks: 0. Complete block jk: |W∩P_j|·|W∩P_k|, odd iff j, k ∈ S: e_C(S) in total.
- Matching block jk: if j, k ∈ T, two edges; if j ∈ T, k ∈ S, exactly one edge (the vertex of P_k in
  W has one neighbour in P_j); if j ∈ T, k ∉ S ∪ T, none; if j, k ∈ S, one edge iff c_j c_k = σ(jk),
  so the sign contribution is −σ(jk) c_j c_k.

Hence (−1)^{e(G[W])} = (−1)^{e(G[x]) + a(x,S) + e_C(S)} · Π_{j∈T} (−1)^{ι_j + d_S(j)} ·
Π_{jk∈E(M[S])} (−σ(jk) c_j c_k), and t^{|W|} = t^{|x|} t^{|S|} t^{2|T|}. Sum over T ⊆ I ∖ S: Π_{j∉S}
β_j(S). Sum over c ∈ {±1}^S: Π_{jk} (−σ(jk)) · Σ_c Π_{j∈S} c_j^{d_{M[S]}(j)} = (−1)^{e(M[S])}
σ(M[S]) · 2^{|S|} · [M[S] even]. Sum over x: Φ^t_F(S). This is (1).
At t = 1, β_j(S) = 2·[d_S(j) ≡ ι_j], so the product is 2^{|I|−|S|} if d_S(j) ≡ ι_j for all j ∉ S and
0 otherwise. For j ∈ S evenness reads (A_M s)_j = 0, i.e. (Zs)_j = ι_j; for j ∉ S the condition
reads (Zs)_j = (A_M s)_j = ι_j. So the surviving S are exactly the solutions of Zs = ι: (2).
Non-emptiness: for y ∈ ker Z, 0 = yᵀZy = Σ_j ι_j y_j (the off-diagonal terms cancel in pairs over
𝔽₂), so ι ⊥ ker Z = (col Z)^⊥. ∎

**Section form.** With u_S := {u_j : j ∈ S}: e(G[x]) + a(x,S) + e_C(S) + e⁺(S) = e(G[x ∪ u_S]). So

    Γ(G) = 2^{|I|} · Σ_{x⊆F, S∈𝓔} (−1)^{q_G(x ∪ u_S)}:

Γ is 2^{|I|} times the Gauss sum of q_G on the affine subspace {W ⊆ F ∪ u_I : Z·S(W) = ι} of
subsets of one sheet.

**Two hand checks of (1) and of the sign.**
- P₄ = a–b–c–d, τ = (a d)(b c): P₁ = {a,d}, ι₁ = 0; P₂ = {b,c}, ι₂ = 1; M = one edge. Direct:
  Γ_t(P₄) = 1 + 4t − t⁴ (sizes 2 and 3 cancel). From (1): S = ∅ gives (1+t²)(1−t²); S = {1} gives
  2t(1+t²); S = {2} gives 2t(1−t²); S = {1,2} is not even. Sum: 1 + 4t − t⁴.
- C₆ with the antipodal τ: M a triangle with σ(M) = −1, ι = 0, Z = A_{K₃}, 𝓔 = {∅, I}.
  (2): 2³(1 + (−1)³·(−1)) = 16; direct: the transfer matrix [[1,1],[1,−1]] has square 2·Id, trace of
  its 6th power is 16. For the twist 2C₃ (σ(M) = +1): 2³(1 − 1) = 0 = Γ(C₃)², and
  Γ(C₃) = 1 + 3 − 3 − 1 = 0.

#### C1.2 (the twist is a quadratic perturbation through the orbit-parity map)

**Claim.** For Q ⊆ E(M) and K = G^Q: q_K(W) = q_G(W) + e_Q(S(W)) for every W ⊆ V, where e_Q(S) is
the number of Q-edges inside S mod 2. Hence, in (1) and (2) for K, the term of S is multiplied by
(−1)^{e_Q(S)}, and

    Γ_t(K) − Γ_t(G) = −2 Σ_{S: M[S] even, e_Q(S) odd} (2t)^{|S|} (−1)^{e_C(S)+e⁺(S)} Φ^t_F(S) Π_{j∉S} β_j(S).   (3)

For M[S] even, e_Q(S) = |Q ∩ E(M[S])| mod 2 depends only on [Q] ∈ H¹(M; 𝔽₂).

**Proof.** Flipping the matching in a block jk changes the number of edges between W ∩ P_j and
W ∩ P_k only when both intersections are singletons (in the other cases it is 0, 1 or 2 for both
matchings, as listed in C1.1), and then by one. D̄, C, ι, F-attachments are unchanged and e⁺_K(S) =
e⁺_G(S) + e_Q(S) mod 2. A cut δ(U) meets the even subgraph M[S] in Σ_{j∈U∩S} d_{M[S]}(j) ≡ 0
edges. ∎

So Γ, like every invariant (spanning_counts C1.1), is a function on the cycle space; what is
special is that only **induced** even subgraphs M[S] occur, and at t = 1 only those with S in the
one coset 𝓔.

#### C1.3 (per-card formula at a pair vertex, graded; the first lemma)

Write τ_t(S) := (2t)^{|S|} (−1)^{e_C(S)+e⁺(S)} Φ^t_F(S) for S with M[S] even, and for i ∈ I

    X_i := Σ_{S∌i} τ_t(S) Π_{j∉S∪{i}} β_j(S),
    Y_i := Σ_{S∌i} τ_t(S) (−1)^{ι_i+d_S(i)} Π_{j∉S∪{i}} β_j(S),
    W_i := Σ_{S∋i} τ_t(S) Π_{j∉S} β_j(S)

(all sums over S with M[S] even).

**Claim.** Γ_t(G) = X_i + W_i + t²Y_i and Γ_t(G − u_i) = X_i + ½W_i. Hence

    Γ_t(G − u_i) = ½Γ_t(G) + ½ Σ_{S∌i, M[S] even} τ_t(S) · (1 − t²(−1)^{ι_i+d_S(i)}) · Π_{j∉S∪{i}} β_j(S),   (4)

and at t = 1

    Γ(G − u_i) = ½Γ(G) + 2^{|I|−1} Σ_{S∈𝓔_i∖𝓔} (−1)^{e_C(S)+e⁺(S)} Φ_F(S),
    𝓔_i ∖ 𝓔 = {s ∈ 𝔽₂^I : s_i = 0, Z s = ι + e_i}.                                               (5)

(5) is i3 #5's formula; 𝓔_i is 𝓔 with the parity condition at i dropped.

**Proof.** Split the W ⊆ V by W ∩ P_i ∈ {∅, {u_i}, {u′_i}, P_i}, with partial sums N_∅, N_u, N_{u′},
N_both. Then Γ_t(G) = N_∅ + N_u + N_{u′} + N_both, Γ_t(G − u_i) = N_∅ + N_{u′}, and N_u = N_{u′}
because τ ∈ Aut(G). In the proof of C1.1, W ∩ P_i = ∅ means i ∉ S, i ∉ T: N_∅ = X_i (the factor
β_i is replaced by its T-free part 1). P_i ⊆ W means i ∈ T: N_both = t²Y_i. And N_u + N_{u′} is
the part of (1) with i ∈ S, which is W_i. This gives both displayed identities; (4) is
X_i + ½W_i − ½(X_i + W_i + t²Y_i) = ½(X_i − t²Y_i). At t = 1 the summand of (4) vanishes unless
d_S(j) ≡ ι_j for all j ∉ S ∪ {i} and d_S(i) ≢ ι_i; with evenness of M[S] this is Zs = ι + e_i and
s_i = 0, and then the summand is 2^{|S|}(…)·2·2^{|I|−1−|S|}. ∎

Hand check: P₄ − a = P₃, Γ_t(P₃) = 1 + 3t − t² + t³. X₁ = (1 − t²) + 2t (S = ∅, {2}); W₁ =
2t(1 + t²) (S = {1}); X₁ + ½W₁ = 1 + 3t − t² + t³. At t = 1: 𝓔₁∖𝓔 = {{2}}, Γ = ½·4 + 2·1 = 4.

Remark (Z nonsingular). If Z is invertible over 𝔽₂, then 𝓔 = {s₀}, s₀ := Z⁻¹ι, and
𝓔_i ∖ 𝓔 is {s₀ + Z⁻¹e_i} if (Z⁻¹)_{ii} = (s₀)_i and empty otherwise.

#### C1.4 (per-card formula at a fixed vertex; the identity package)

**Claim.** For f ∈ F, Γ_t(G − f) is (1) with F replaced by F ∖ {f}, and

    Γ_t(G) − Γ_t(G − f) = t · Σ_{S: M[S] even} (2t)^{|S|} (−1)^{e_C(S)+e⁺(S)+a(f,S)} Φ^{t,f}(S) Π_{j∉S} β_j(S),   (6)

where Φ^{t,f}(S) := Σ_{x⊆F∖f} t^{|x|} (−1)^{e(G[x]) + |x∩N(f)| + a(x,S)}.

**Proof.** G − f is τ-symmetric with the same pairs and blocks; C1.1 applies. (6) collects the W ∋ f:
x = x′ ∪ {f}, e(G[x]) = e(G[x′]) + |x′ ∩ N(f)|, a(x, S) = a(x′, S) + a(f, S). ∎

**Identity package.** Let K = G^Q be an aligned hypomorph of G (under H1 every aligned hypomorph
has this form: PM, checked as `found_matching_twist_normal_form`). Write [·]_Q for the restriction
of an S-sum to the S with e_Q(S) odd. By C1.2 the difference "K minus G" of any of the sums above is
−2[·]_Q. Γ_t(K) = Γ_t(G) coefficientwise (orders < n by Kelly's induced count, checked; order n by
the edge count, checked), and Γ_t(K − v) = Γ_t(G − v) because the cards are isomorphic. So:

- (I0) [Γ_t(G)]_Q = 0;
- (Ii) for every i ∈ I: [X_i]_Q = t²[Y_i]_Q, and then by (I0) [W_i]_Q = −2[X_i]_Q;
- (If) for every f ∈ F: [Γ_t(G − f)]_Q = 0, equivalently the [·]_Q-part of (6) vanishes.

At t = 1: (I0) Σ_{S∈𝓔, e_Q(S) odd} ψ(S) = 0 and (Ii) Σ_{S∈𝓔_i∖𝓔, e_Q(S) odd} ψ(S) = 0, with
ψ(S) := (−1)^{e_C(S)+e⁺(S)} Φ_F(S); (If) is (I0) with Φ_{F∖f}.

#### C1.5 (the lowest grades; what the grades are)

Let Q be not a cut and ℓ the Q-girth. If M[S] is even and e_Q(S) is odd, then M[S] contains a Q-odd
cycle, so |S| ≥ ℓ, with equality iff S = V(Z) for a Q-odd ℓ-cycle Z (shortest Q-odd cycles are
chordless in M, so M[V(Z)] = Z). For such Z let e_C(Z) be the number of complete blocks between
pairs of Z, and a(f, Z) the number of pairs of Z adjacent to f.

**Claim.** For an aligned hypomorph K = G^Q with Q not a cut:
- (a) for every i ∈ I: Σ_{Z∋i} (−1)^{e_C(Z)} σ(Z) = 0 (Q-odd ℓ-cycles through i);
- (b) for every f ∈ F: Σ_Z (−1)^{e_C(Z)+a(f,Z)} σ(Z) = 0 (all Q-odd ℓ-cycles).

**Proof.** Φ^t_F = 1 + O(t), β_j = 1 + O(t²), τ_t(V(Z)) = (2t)^ℓ(−1)^{e_C(Z)}(−1)^ℓσ(Z)(1 + O(t)).
Coefficient of t^ℓ in (I0): Σ_Z (−1)^{e_C(Z)}σ(Z) = 0. Coefficient of t^ℓ in
[Γ_t(G − u_i)]_Q = [X_i + ½W_i]_Q: Σ_{Z∌i} + ½Σ_{Z∋i} = 0. Subtract: (a). Coefficient of t^{ℓ+1}
in the [·]_Q-part of (6): (b). ∎

With PM⁺ (Σ_{Z∋i} σ(Z) = 0, t2 §5.4), (a) says: **the signed number of Q-odd ℓ-cycles through i
with an even number of complete chords is zero, and so is the number with an odd number.** In
the minimal configuration of t4 §8 (exactly two such cycles Z, Z′ through i, of opposite sign):
e_C(Z) ≡ e_C(Z′) (mod 2). This is not among items 1–2 of t4 §8 (they constrain card degrees at
positions 2, …, ℓ−2 and the h-round colours of the far edge).

What the grades are. The coefficient of t^k in Γ_t(X) is γ_k(X) = Σ_{|W|=k} (−1)^{e(X[W])}, a fixed
linear combination of the induced-subgraph counts of order k. So grade k of (I0), (Ii), (If) is
Kelly's lemma at order k for the single statistic "parity of the number of edges". (a) and (b) are
the orders ℓ and ℓ+1; they are within the Kelly budget and weaker than the full induced counts of
those orders. The family names nothing: no term of (3) can be isolated. Its one advantage over
Theorem K is the closed form at all orders at once, in particular at t = 1.

#### C1.6 (kill test: what Γ is, and why the test does not fire)

**Claim.**
- (a) For every graph X on m vertices, Γ(X) ∈ {0, ±2^{m − r/2}} with r := rank_{𝔽₂}(A_X) (even), and
  Γ(X) ≠ 0 iff q_X vanishes on ker(A_X mod 2). So the t = 1 family is: one rank, one vanishing flag
  and one sign (the Arf invariant) per graph.
- (b) Literally, Γ(G − v) is a function of e(G − v) and of the proper induced-subgraph counts of
  G − v. This holds by definition for every sum over vertex subsets and is the reason Γ is
  reconstructible; it is not a defect.
- (c) In the reading that matters (round 16): the identities (I0), (Ii), (If) are **not**
  consequences of the walk ties. There is a pair (G, G^Q) satisfying H1 with φ(G) = φ(G^Q),
  φ(G − v) = φ(G^Q − v) for every v, all two- and three-site unicyclic tests and all theta tests
  equal, and Γ(G^Q) = −Γ(G) ≠ 0 (C1.7). So Γ is not a function of the characteristic polynomials of
  the graph and of its cards. The kill test does not fire.
- (d) If Z is invertible over 𝔽₂, the whole t = 1 package is: e_Q(S₀) even unless Φ_F(S₀) = 0;
  e_Q(S₀ + Z⁻¹e_i) even for the i with (Z⁻¹)_{ii} = (s₀)_i, unless Φ_F vanishes there; and
  e_Q(S₀) even unless Φ_{F∖f}(S₀) = 0. These are at most |I| + 1 linear conditions
  ⟨[Q], [M[S]]⟩ = 0 on [Q] ∈ H¹(M; 𝔽₂), a space of dimension |E(M)| − |I| + c(M).

**Proof.** (a) q := q_X has polar form b(W, W′) = WᵀA_XW′ over 𝔽₂. Γ² = Σ_{W,D} (−1)^{q(W)+q(W+D)}
= Σ_D (−1)^{q(D)} Σ_W (−1)^{b(W,D)} = 2^m Σ_{D∈ker A} (−1)^{q(D)}. On ker A, q is additive, so the
last sum is |ker A| = 2^{m−r} or 0. A_X mod 2 is alternating, so r is even. (b) Definition.
(c) C1.7 for Γ. The statement on unicyclic and theta tests is spanning_counts C2.4–C2.5 and is
quoted, not re-derived here. For the walk data of C2.4 see spanning_counts C2.4 (B² = 4·Id on the core for both
signatures, B = −Id on the markers): the diagonals of all powers of B agree, so the closed-walk
series at every vertex agree (t2 §5.4), φ(G) = φ(K) (the Fix-part is common and the two B have
spectrum ±2 with zero trace on the core), and φ(G − v)/φ(G) is the closed-walk series at v.
(d) C1.3's remark and the identity package: a one-term sum ψ(S)(−1)^{e_Q(S)} = ψ(S). ∎

Consequence of (a) and (d) for class SPAN at t = 1: the ungraded package carries about n + 1 signs.
It cannot force [Q] = 0 for all bases with cycle rank above |I| + 1 when Z is invertible, whatever
else is assumed; by the paper arguments C1.9–C1.10 it can fail for structural reasons on sparse bases as well.

#### C1.7 (calibration: Γ at t = 1 separates the pair of spanning_counts C2.4)

The pair (spanning_counts C2.4, refereed there as a limitation on two-/three-site and theta
tests; H1 holds because all 15 orbit degrees are distinct). Core pairs r₁,…,r₄ (indices 0,…,3) and
c₁,…,c₄ (indices 4,…,7); M = K₄,₄ between rows and columns; σ(r_a c_b) = H_{ab} with rows
`++++, ++−−, +−+−, +−−+`; in K rows 2 and 3 are exchanged. Seven marker pairs m₁,…,m₇ with inner
edge (ι = 1), m_j joined by complete blocks to the core pairs of index ≥ j; no other blocks;
F = ∅; |I| = 15; n = 30.

**Claim.** Γ(G) = 2¹⁹ and Γ(K) = −2¹⁹.

**Proof.** *The coset 𝓔.* A marker j is isolated in M with ι_j = 1, so (Zs)_j = s_j = 1: every
marker lies in S. A core pair has ι = 0; row r gives |b| ≡ 0 and column c gives |a| ≡ 0, where
a := S ∩ rows, b := S ∩ columns. So 𝓔 = {a ∪ b ∪ {m₁,…,m₇} : |a|, |b| even}, 64 sets.
*The weights.* Φ_F = 1. e(M[S]) = |a||b| is even, so (−1)^{e_C(S)+e⁺(S)} = (−1)^{e_C(S)} σ(M[S]).
Complete blocks inside S join each core pair of index i to the i markers j ≤ i:
e_C(S) = Σ_{i∈a∪b} i. And σ(M[S]) = Π_{r∈a, c∈b} H_{rc}.
*Labels.* Give r₁,…,r₄ the labels (0,0), (1,0), (0,1), (1,1) ∈ 𝔽₂² and c₁,…,c₄ the labels (0,0),
(0,1), (1,0), (1,1). Then H_{rc} = (−1)^{⟨λ(r), λ(c)⟩} (row 2 is (−1)^{first coordinate} = ++−−, row 3
is (−1)^{second coordinate} = +−+−, row 4 their product). A row has odd index iff its label has
first coordinate 1 (rows 2, 4); a column has odd index iff its label has second coordinate 1
(columns 2, 4). With α := Σ_{r∈a} λ(r), β := Σ_{c∈b} λ(c):

    (−1)^{e_C(S)} σ(M[S]) = (−1)^{α₁ + β₂ + ⟨α, β⟩}.

Each α ∈ 𝔽₂² comes from exactly two even subsets a (∅ and the full set give 0; the six 2-subsets
give each non-zero value twice); likewise β. So by (2)

    Γ(G) = 2¹⁵ · 4 · Σ_{α,β} (−1)^{α₁+β₂+α₁β₁+α₂β₂} = 2¹⁷ · Σ_β (−1)^{β₂} · 2[β₁ = 1] · 2[β₂ = 0] = 2¹⁹.

In K the row labels (1,0) and (0,1) are exchanged in H and the indices stay: ⟨α, β⟩ becomes
α₂β₁ + α₁β₂, and the sum is Σ_β (−1)^{β₂} · 2[β₂ = 1] · 2[β₁ = 0] = −4. So Γ(K) = −2¹⁹. ∎

Consistency: e_Q(S) = |a ∩ {r₂,r₃}|·|b ∩ {c₂,c₃}| = (α₁+α₂)(β₁+β₂), the difference of the two
exponents, as C1.2 requires. By C1.6(a) both graphs have rank_{𝔽₂} A = 22 and opposite Arf sign.
What this gives (on paper): the single number Γ detects a pair on which every two-/three-site unicyclic test
and every theta test is blind and all walk ties hold. (The decks of this pair already differ at an
8-vertex count, spanning_counts C2.4, so nothing is claimed about residual pairs.)

#### C1.8 (gadget transfer; the product formula on decorated necklaces)

**Gadget.** Pairs a ≠ b (terminals) and R ≠ R′ (routes) with:
- (g1) aR, Rb, aR′, R′b ∈ E(M) and the 4-cycle aRbR′ is σ-negative;
- (g2) for X ∈ {R, R′} a τ-invariant set D_X (the decoration of X, disjoint from P_X) with B_X := P_X ∪ D_X, such
  that B_R, B_{R′}, P_a ∪ P_b are pairwise disjoint and the only edges of G leaving B_X are the
  four edges of the matching blocks Xa and Xb.

Int := B_R ∪ B_{R′}; Q_a := {aR, aR′}. Relabel sheets so that u_R ~ u_a, u_b; u′_R ~ u′_a, u′_b;
u_{R′} ~ u_a, u′_b; u′_{R′} ~ u′_a, u_b. Route functions, for y₁, y₂ ∈ {0,1}:

    G_X(y₁, y₂) := Σ_{W⊆B_X} t^{|W|} (−1)^{e(G[W]) + y₁[u_X∈W] + y₂[u′_X∈W]},     G_X(y₁,y₂) = G_X(y₂,y₁)

(symmetry: τ preserves B_X and G[B_X] and swaps u_X, u′_X). The **imbalance** of the gadget is

    Ω(t) := G_R(0,0)·G_{R′}(1,1) − G_R(1,1)·G_{R′}(0,0) ∈ ℤ[t].

**Claim (transfer).** For every U ⊆ V ∖ Int:

    Γ_t(G^{Q_a} − U) − Γ_t(G − U) = −Ω(t) · Σ_{W₀} t^{|W₀|} (−1)^{e(G[W₀])} c_a(W₀) c_b(W₀),             (7)

the sum over W₀ ⊆ V ∖ (Int ∪ U) with |W₀ ∩ P_a| = |W₀ ∩ P_b| = 1, c the sheet signs. In particular
Ω(t₀) = 0 implies Γ_{t₀}(G^{Q_a} − U) = Γ_{t₀}(G − U) for all U disjoint from Int.

**Proof.** Write W = W₀ ⊔ W_R ⊔ W_{R′}. By (g2) there are no edges between B_R and B_{R′}, and the
edges between W₀ and W_R are counted by y₁[u_R ∈ W] + y₂[u′_R ∈ W] with y₁ := [u_a∈W₀] + [u_b∈W₀],
y₂ := [u′_a∈W₀] + [u′_b∈W₀]; for R′ by y₃ := [u_a] + [u′_b], y₄ := [u′_a] + [u_b]. So
Γ_t(G − U) = Σ_{W₀} t^{|W₀|}(−1)^{e(G[W₀])} G_R(y₁,y₂) G_{R′}(y₃,y₄). In G^{Q_a} the blocks aR, aR′ are
flipped: u_R ~ u′_a, u_b and so on, which replaces (y₁,y₂,y₃,y₄) by (y₄,y₃,y₂,y₁). With the symmetry
of G_X the difference of the two products is G_R(y₃,y₄)G_{R′}(y₁,y₂) − G_R(y₁,y₂)G_{R′}(y₃,y₄). Put
p := |W₀∩P_a|, q := |W₀∩P_b| mod 2; then y₁+y₂ = y₃+y₄ = p+q, y₁+y₃ = q, y₁+y₄ = p. If p = q = 0 all
y are equal; if (p,q) = (1,0) then (y₃,y₄) = (y₁,y₂); if (p,q) = (0,1) then (y₃,y₄) = (y₂,y₁). In
these cases the difference is 0. If p = q = 1 then y₁ = y₂ =: y, y₃ = y₄ = 1−y, and the difference
is −Ω for y = 0 (c_a = c_b) and +Ω for y = 1. ∎

**Corollary (i): decorations attached by complete blocks and F-attachments.** If u_X and u′_X have
the same neighbourhood N_X in D_X, put out_X := Γ_t(G[D_X]), in_X := Σ_{W⊆D_X} t^{|W|}
(−1)^{e(G[W]) + |W∩N_X|}, ε_X := (−1)^{ι_X}. Then G_X(y₁,y₂) = (1 + ε_X t²(−1)^{y₁+y₂})·out_X +
t((−1)^{y₁} + (−1)^{y₂})·in_X and

    Ω(t) = 4t · [ (1 + ε_{R′}t²) · in_R · out_{R′} − (1 + ε_R t²) · out_R · in_{R′} ].                 (8)

(States of P_X: none: out; one vertex: t(−1)^{y}·in; both: t²ε_X(−1)^{y₁+y₂}·out, each vertex of N_X
seeing two.) Examples: both routes bare, ι equal: Ω = 0 (the automorphic twist). Both bare,
ι_R ≠ ι_{R′}: Ω = ±8t³ (t5 §5.2's remark that inner edges on the middle pairs are readable).

**Corollary (ii): product formula.** A *decorated necklace* has pairs A_v (v ∈ ℤ_g, g ≥ 2) and
gadgets (A_v, A_{v+1}; R_v, R′_v) satisfying (g1), (g2); each A_v may carry a private decoration
attached by complete blocks and F-attachments only (in_{A_v}, out_{A_v} as above); nothing else.
Label the sheets along R_0, …, R_{g−1} as in the gadget convention; this is possible iff the
winding cycle A_0R_0A_1R_1⋯A_{g−1}R_{g−1} is σ-positive, and exactly one of G, G^Q has that property.
Call that one G. For the winding twist Q = Q_{A_0}:

    Γ_t(G) − Γ_t(G^Q) = 2 · Π_{v∈ℤ_g} ( t · in_{A_v}(t) · Ω_v(t) ).                                    (9)

*Proof.* Let Σ := {00, 10, 01, 11} be the states (x_u, x_{u′}) of a pair, D_v := diag(out_{A_v},
t·in_{A_v}, t·in_{A_v}, ε_{A_v} t² out_{A_v}), and T_v(s, s′) := G_{R_v}(y₁,y₂) G_{R′_v}(y₃,y₄) for the states
s of A_v and s′ of A_{v+1}. Then Γ_t(G) = tr Π_v D_v T_v. Let P exchange 10 ↔ 01. Every D_v and T_v
commutes with P (τ-symmetry), and the twist replaces T_0 by P·T_0 (proof of (7)). On the
P-antisymmetric line spanned by e₁₀ − e₀₁, D_v acts by t·in_{A_v} and T_v by
T_v(10,10) − T_v(10,01) = G_R(0,0)G_{R′}(1,1) − G_R(1,1)G_{R′}(0,0) = Ω_v. The P-symmetric parts of
the two traces agree; the antisymmetric parts are ±Π_v(t·in_{A_v}·Ω_v). ∎

The same computation for a plain matching edge jk between consecutive pairs gives the factor
−2σ(jk) on the antisymmetric line. Hand check on C₆ against 2C₃ (three pairs, no gadget):
2·t³·(−2)³·σ(M) = 16t³ for σ(M) = −1, and directly Γ_t(C₆) − Γ_t(C₃)² =
(1+6t+3t²−4t³+3t⁴+6t⁵+t⁶) − (1+6t+3t²−20t³+3t⁴+6t⁵+t⁶) = 16t³.

**Corollary (iii): two balanced gadgets blind every card.** In a decorated necklace let
Ω_{v₀}(t₀) = Ω_{v₁}(t₀) = 0 for two gadgets v₀ ≠ v₁. Then Γ_{t₀}(G^Q) = Γ_{t₀}(G) and
Γ_{t₀}(G^Q − x) = Γ_{t₀}(G − x) for **every** vertex x.
*Proof.* Q_{A_v} + Q_{A_{v+1}} = δ({R_v, R′_v, A_{v+1}}), so for each v there is a set T of pairs with
G^{Q_{A_v}} = π_T(G^Q) (PM.2; if route decorations contain pairs, add them to the set: by (g2) no
M-edge leaves B_X except Xa, Xb), and π_T x ∈ {x, τx}. Given x choose v ∈ {v₀, v₁} with x ∉ Int_v
(the interiors are disjoint and τ-invariant). Then G^Q − x ≅ G^{Q_{A_v}} − π_T x, and by (7)
Γ_{t₀}(G^{Q_{A_v}} − π_T x) = Γ_{t₀}(G − π_T x) = Γ_{t₀}(G − x), the last step by τ ∈ Aut(G). ∎

#### C1.9 (second test: decorations attached through complete blocks only)

Decoration calculus. A *rooted decoration* (D, N) has a pair (out, in) as in C1.8(i). If D is built
as a rooted tree of *nodes*, each node an F-vertex or a pair, each child attached to its parent by
all possible edges (F-attachment or complete block), and P₀ := Π_children out_c, P₁ := Π_children in_c
(empty products are 1), then

    F-node:            (out, in) = (P₀ + tP₁,              P₀ − tP₁)
    pair node, ε = ±1: (out, in) = ((1 + εt²)P₀ + 2tP₁,    (1 + εt²)P₀ − 2tP₁)                      (10)

(node absent: P₀; one vertex of the node present: each child sees one new neighbour, P₁, and the
root sign is −1 for `in`; both vertices of a pair present: εt², each child sees two.) A route X
with several rooted decorations has (out_X, in_X) = (Π out, Π in). Write ρ := in/out.

**Claim.**
- (a) One marker pair m joined to P_R by a complete block, R′ bare, ι_R = ι_{R′} = 0: Ω(t) =
  −16t²(1 + t²) for either value of ι_m. So Γ sees this decoration, already at t = 1 (Ω(1) = −32).
- (b) A chain R — m′ — m″ of two marker pairs (complete blocks Rm′ and m′m″, all ι = 0) against a
  bare R′: Ω(t) = −16t²(1 + t²)(1 − t)². **Ω(1) = 0**, and Ω ≢ 0.
- (c) At t = 1 the ratio ρ(1) of a rooted decoration tree with all ι = 0 is 0 or 1, and it follows
  the rule: ρ(1) = 1 iff some child of the root has ρ(1) = 0; ρ(1) = 0 iff every child of the root
  has ρ(1) = 1 (a leaf has ρ(1) = 0). For such decorations on both routes (ι_R = ι_{R′} = 0),
  Ω(1) = 0 iff Π_{roots on R} ρ(1) = Π_{roots on R′} ρ(1). (For F-trees: ρ(1) = 1 iff the root lies in
  every maximum matching of the tree.)
- (d) Pendant paths. For the path with k vertices rooted at an end, out = a_k and
  in = (a_{k+1} − a_k)/t, where a_0 = 1, a_1 = 1 + t, a_{k+2} = (1 − t)a_{k+1} + 2t·a_k. Against a bare
  route (ι = 0 on both), Ω = 4(1 + t²)·d_k with d_k := a_{k+1} − (1 + t)a_k, and d_0 = 0, d_1 = −2t²,
  d_{k+2} = (1 − t)d_{k+1} + 2t·d_k. Every d_k with k ≥ 1 is a non-zero polynomial; d_k(1) = 0 iff k
  is even. Explicitly d_2 = −2t²(1 − t), d_4 = −2t²(1 − t)(1 + t)², d_6 = −2t²(1 − t)(1 + 4t + 2t² + 4t³ + t⁴).

**Proof.** (a) By (10) the marker has (out, in) = ((1+t)², (1−t)²) for ι_m = 0 and
(1 + 2t − t², 1 − 2t − t²) for ι_m = 1; in both cases in − out = −4t. By (8) with ε = ε′ = 1,
Ω = 4t(1 + t²)(in_R − out_R). (b) m″ is a leaf pair: ((1+t)², (1−t)²). Then m′ has
out = (1+t²)(1+t)² + 2t(1−t)², in = (1+t²)(1+t)² − 2t(1−t)², in − out = −4t(1−t)². (c) At t = 1 both
lines of (10) read (out, in) = c·(P₀ + P₁, P₀ − P₁) with c ∈ {1, 2}, and out > 0 by induction
(P₀ > 0, P₁ ≥ 0). So ρ = (1 − π)/(1 + π) with π := Π_children ρ_c ∈ {0, 1} by induction: π = 1 iff all
children have ρ = 1 (or there are none), giving ρ = 0; π = 0 iff some child has ρ = 0, giving ρ = 1.
The statement on Ω(1) is (8). The matching reading is the greedy rule for trees (a vertex is
missed by some maximum matching of its subtree iff every child is covered by all maximum matchings
of the child's subtree); it is not used below. (d) (10) for F-nodes with one child gives
out_{k+1} = out_k + t·in_k and in_{k+1} = out_k − t·in_k; eliminate in. The recurrence for d_k follows
by linearity. Write d_k = −2t²U_{k−1} with U_0 = 1, U_{−1} = 0 and the same recurrence: U_k(0) = 1 for
all k ≥ 0, so d_k ≢ 0. At t = 1 the recurrence is d_{k+2} = 2d_k with d_0 = 0, d_1 = −2. The explicit
values: d_2 = (1−t)d_1; d_3 = (1−t)d_2 + 2t·d_1 = −2t²(1 + t²); d_4 = (1−t)d_3 + 2t·d_2 =
−2t²(1−t)(1 + t² + 2t); d_5 = (1−t)d_4 + 2t·d_3 = −2t²(1 + 2t − 2t² + 2t³ + t⁴);
d_6 = (1−t)d_5 + 2t·d_4 = −2t²(1−t)(1 + 2t − 2t² + 2t³ + t⁴ + 2t(1+t)²). ∎

Hand checks of (d): a_2 = 1 + 2t − t² = Γ_t(P₂), a_3 = 1 + 3t − t² + t³ = Γ_t(P₃),
a_4 = 1 + 4t − t⁴ = Γ_t(P₄) (C1.1's check).

Answer to the second test: Γ **does** read a decoration attached through complete blocks only,
which no M-based count reads (a). But at t = 1 it reads only the coarse class ρ(1) of (c), so a
second complete block already hides the decoration (b). The graded Γ_t reads (b).

#### C1.10 (the ceiling of the t = 1 family: one explicit family, verified by hand)

**The graph G₃₀.** Pairs A_v, R_v, R′_v for v ∈ ℤ₃ (18 vertices), all with ι = 0. Matching blocks
A_vR_v, R_vA_{v+1}, A_vR′_v, R′_vA_{v+1}, with sheets u_{R_v} ~ u_{A_v}, u_{A_{v+1}} and u_{R′_v} ~ u_{A_v},
u′_{A_{v+1}} (and the τ-images). No complete blocks. F consists of three paths
f^v_1 — f^v_2 — ⋯ — f^v_{L_v} with L_0 = 2, L_1 = 4, L_2 = 6 (12 vertices), and f^v_1 is adjacent to both
vertices of P_{R_v}. No other edges. n = 30. τ fixes F and swaps the sheets. Q := {A_0R_0, A_0R′_0}.
This is a decorated necklace with g = 3 (C1.8(ii)): the gadget 4-cycles are negative and the
winding cycle through R_0, R_1, R_2 is positive.

**Claim.**
- (i) G₃₀^Q ≇ G₃₀, and Q is not a cut of M.
- (ii) Γ(G₃₀^Q) = Γ(G₃₀), and Γ(G₃₀^Q − x) = Γ(G₃₀ − x) for every one of the 30 vertices x. So the
  identity package (I0), (Ii), (If) of C1.4 holds at t = 1 for this Q.
- (iii) Γ_t(G₃₀) − Γ_t(G₃₀^Q) = 2t³·64(1 + t²)³·d_2·d_4·d_6 ≠ 0, with a zero of order exactly 3 at t = 1.
  So G₃₀^Q is **not** hypomorphic to G₃₀, and the family is no counterexample to ML or to anything
  else than the sufficiency of the t = 1 package.
- (iv) The stable partition of G₃₀ is the partition into τ-orbits (the first half of H1). The
  second half, 𝒲 + 𝒟 = ℝ^{π_st} (dimension 21), is **not verified**.

**Proof.** Degrees, in G₃₀ and in G₃₀^Q alike: 4 at the vertices of the A_v, 3 at the vertices of the
R_v and at the f^v_1, 2 at the vertices of the R′_v and at the inner path vertices, 1 at the three
ends f^v_{L_v}.
(i) Q meets the cycle A_0R_0A_1R_1A_2R_2 in the single edge A_0R_0, so it is not a cut. Let φ be an
isomorphism G₃₀^Q → G₃₀. The twist does not touch F or the edges at F. From a vertex of degree 1
walk through vertices of degree 2 to the first vertex of degree 3: this takes L_v − 1 steps, three
different numbers, and it is the same in both graphs. So φ fixes every f^v_j. Then φ preserves
P_{R_v} = N(f^v_1) ∖ {f^v_2}; it preserves P_{A_v}, the set of vertices with a neighbour in P_{R_v} and a
neighbour in P_{R_{v−1}} (the neighbourhoods of these two pairs are P_{A_v} ∪ P_{A_{v+1}} ∪ {f^v_1} and
P_{A_{v−1}} ∪ P_{A_v} ∪ {f^{v−1}_1}, and A_{v+1} ≠ A_{v−1} because g = 3); and it preserves P_{R′_v}, the set
of vertices of degree 2 with neighbours in P_{A_v} and P_{A_{v+1}}. So φ preserves every τ-orbit, hence
φ = π_S for the set S of pairs it swaps, and G₃₀ = π_S(G₃₀^Q) = G₃₀^{Q + δ(S)} (PM.2). Two labelled graphs
G^{Q₁}, G^{Q₂} are equal only if Q₁ = Q₂. So Q = δ(S), a contradiction.
(ii) By C1.9(d) every gadget has Ω_v(1) = 4·2·d_{L_v}(1) = 0, because L_v is even. C1.8(iii) with
t₀ = 1 and any two of the three gadgets gives both statements.
(iii) (9) with in_{A_v} = 1 and Ω_v = 4(1 + t²)d_{L_v}. The factors of C1.9(d) have simple zeros at
t = 1: (1 + t)² and 1 + 4t + 2t² + 4t³ + t⁴ are positive there. Γ_t is a function of the deck (C1.6(b),
Kelly's lemma, and the edge count for the top coefficient).
(iv) Colour refinement separates the three ends by the degree sequence along their paths, then
every f^v_j, then the pairs in the order used in (i); it cannot split a τ-orbit. ∎

**What the family limits.** Every argument for ML that uses only: τ ∈ Aut(G), the structure
theory of t2 §5, and the equalities Γ(K) = Γ(G), Γ(K − x) = Γ(G − x) for all x (the t = 1 package),
also applies to (G₃₀, Q) unless it uses the second half of H1. Γ is blind to walk data (C1.6(c)),
so I see no way in which the second half of H1 could enter such an argument. The mechanism is
general (C1.8(iii) with C1.9(c)): two gadgets whose routes have equal ρ(1).

**What it does not limit.** The graded identities. (iii) is the first of them that fails here,
at grade t⁹: the numbers of 9-subsets with an even number of edges differ by 512 between the two
graphs (the lowest term of 2t³·64·(−2t²)³ is −1024·t⁹, and that coefficient is the difference of
even-minus-odd counts).

#### C1.11 (interior cards of a gadget: the outer two-point function vanishes)

This is the step pursued after C1.10 (sub-route (b) of the list at the end). It is stated for the
two-variable sum Z_{t,λ}(X) := Σ_{W⊆V(X)} t^{|W|} λ^{e(X[W])}; Γ_t is λ = −1. The coefficient of t^kλ^m is
the number of k-subsets inducing m edges, so Z_{t,λ} is a function of the deck (Kelly's induced
count for k < n, the edge count for k = n), and of the card for the cards.

Setting: a gadget (a, b; R, R′) as in C1.8, in any τ-symmetric G. State sums of a route X, in
ℤ[t, λ]: n_X, s_X, b_X := Σ t^{|W|} λ^{e(G[W])} over the W ⊆ B_X with W ∩ P_X = ∅, = {u_X}, = P_X. (The sum
with W ∩ P_X = {u′_X} is s_X again, by τ.) N_X := n_X + λ²b_X. Note n_X = 1 + O(t), s_X = t + O(t²),
b_X = O(t²). The **outer two-point function** is

    O(t, λ) := Σ_{W₀} t^{|W₀|} λ^{e(G[W₀])} c_a(W₀) c_b(W₀),

over the W₀ ⊆ V ∖ Int with |W₀ ∩ P_a| = |W₀ ∩ P_b| = 1. It depends on G − Int only. Let M₀ be M minus the
pairs inside Int, and d := dist_{M₀}(a, b).

**Claim.**
- (a) Z(G^{Q_a}) − Z(G) = −(1 − λ)² (s_R N_{R′} − N_R s_{R′}) · O.
- (b) For r ∈ P_R: Z(G^{Q_a} − r) − Z(G − r) = −½ (1 − λ)² (s_R N_{R′} − 2 n_R s_{R′}) · O.              (11)
- (c) If G^Q is an aligned hypomorph of G for some Q with Q + Q_a a cut, then **O = 0 in ℤ[t, λ]**,
  whatever the two routes are.
- (d) If d = ∞ then O = 0 and Q_a is a cut. If d < ∞, then O has no term of t-degree ≤ d and
  [t^{d+1}] O = 2(λ − 1)^d · Σ_P σ(P) λ^{e_C(V(P))}, the sum over the shortest a–b paths P of M₀.
- (e) Consequently, under the hypothesis of (c): for every k ≥ 0 the signed number Σ σ(P) of
  shortest a–b paths of M₀ with exactly k complete blocks among their pairs is 0. In particular
  there are at least two shortest paths, and d ≥ 2.

**Proof.** For integers y₁, y₂ the route function is G_X(y₁, y₂) = n_X + (λ^{y₁} + λ^{y₂}) s_X + λ^{y₁+y₂} b_X,
symmetric. With x_a, x_{a′}, x_b, x_{b′} ∈ {0,1} the indicators of u_a, u′_a, u_b, u′_b in W₀ and y₁ = x_a + x_b,
y₂ = x_{a′} + x_{b′}, y₃ = x_a + x_{b′}, y₄ = x_{a′} + x_b: Z(G) = Σ_{W₀} wt(W₀) G_R(y₁,y₂) G_{R′}(y₃,y₄), and the twist
replaces (y₁,y₂,y₃,y₄) by (y₄,y₃,y₂,y₁) (proof of (7)).
(a) If x_a = x_{a′} then y₄ = y₁, y₃ = y₂: no change. If x_b = x_{b′} then y₃ = y₁, y₄ = y₂ and both
products are G_R(y₁,y₂)G_{R′}(y₁,y₂). Otherwise (y₁,…,y₄) is (2,0,1,1) or (0,2,1,1) when c_ac_b = 1 and
(1,1,2,0) or (1,1,0,2) when c_ac_b = −1, and "twisted minus original" is −c_ac_b·Ω_λ with
Ω_λ := G_R(2,0)G_{R′}(1,1) − G_R(1,1)G_{R′}(2,0) = (N_R + (1+λ²)s_R)(N_{R′} + 2λs_{R′}) −
(N_R + 2λs_R)(N_{R′} + (1+λ²)s_{R′}) = (1 − λ)²(s_R N_{R′} − N_R s_{R′}).
(b) After deleting r = u_R the route R contributes g(y₂) := n_R + λ^{y₂}s_R; the original summand is
g(y₂)G_{R′}(y₃,y₄), the twisted one g(y₃)G_{R′}(y₂,y₁). If x_a = x_{a′}: no change. If x_b = x_{b′} and
x_a ≠ x_{a′}: the difference is (g(y₁) − g(y₂))·G_{R′}(y₁,y₂), which changes sign under W₀ ↦ τW₀ (this
exchanges y₁ and y₂ and preserves the weight); these terms cancel in pairs. Otherwise pair W₀
with τW₀: for c_ac_b = 1 the two originals are g(0)G_{R′}(1,1), g(2)G_{R′}(1,1) and the two twisted
are both g(1)G_{R′}(2,0); for c_ac_b = −1 the roles are exchanged. So the sum is −Ω⁻·O with
Ω⁻ := ½[(g(0) + g(2))G_{R′}(1,1) − 2g(1)G_{R′}(2,0)] = ½[(2n_R + (1+λ²)s_R)(N_{R′} + 2λs_{R′}) −
2(n_R + λs_R)(N_{R′} + (1+λ²)s_{R′})] = ½(1 − λ)²(s_R N_{R′} − 2n_R s_{R′}).
(c) Let Q = Q_a + δ(S). Then G^Q = π_S(G^{Q_a}) (PM.2), π_S r ∈ P_R, and G − π_S r ≅ G − r by τ. So
Z(G^{Q_a}) = Z(G^Q) = Z(G) and Z(G^{Q_a} − r) = Z(G^Q − π_S r) = Z(G − π_S r) = Z(G − r). By (a) and (b),
(1−λ)²(s_R N_{R′} − N_R s_{R′})·O = 0 = (1−λ)²(s_R N_{R′} − 2n_R s_{R′})·O. Subtract:
(1−λ)²(2n_R − N_R)·s_{R′}·O = 0. Here 2n_R − N_R = n_R − λ²b_R = 1 + O(t) and s_{R′} = t + O(t²) are not
zero, and ℤ[t, λ] is a domain.
(d) If d = ∞ let T be the M₀-component of a. Then π_T is an automorphism of G − Int that changes the
sign of c_a and not of c_b, so O = −O; and δ_M(T) = Q_a by (g2). Let d < ∞. Split W₀ into x ⊆ F,
doubles T and singles S ∋ a, b with sheet signs c ∈ {±1}^S. The exponent of λ depends on c only
through the matching blocks inside S: Π_{jk∈M[S]} λ^{[c_jc_k = σ_{jk}]} = Π_{jk∈M[S]} (α + βσ_{jk}c_jc_k) with
α := (1+λ)/2, β := (λ−1)/2. After expanding, Σ_c c_ac_b Π_{jk∈H} c_jc_k is 2^{|S|} if H ⊆ M[S] has odd
degree exactly at a and b, and 0 otherwise. Such an H joins a to b inside S, so |S| ≥ d + 1, with
equality iff S = V(P) for a shortest path P; then M[S] = P, H = P, and the term of lowest t-degree
(x = T = ∅) is t^{d+1}·2^{d+1}β^dσ(P)·λ^{e_C(V(P))}.
(e) (c) and (d); the polynomial Σ_P σ(P)λ^{e_C(V(P))} vanishes coefficientwise. If d = 1 the path ab is
the only shortest one. ∎

Hand check of (11), λ = −1, on the smallest case: a, b joined by a matching block (σ = +), both
routes bare with ι = 0, so n = 1, s = t, b = t², N = 1 + t², O = −4t² (four sets W₀, each −t²). (11):
Γ_t(G^{Q_a} − r) − Γ_t(G − r) = −2·(t(1 + t²) − 2t)·(−4t²) = 8t³(t² − 1). Directly: G − r has 7 vertices,
8 edges, Σ_v C(deg v, 2) = 11 and one triangle (r̄u′_au′_b); G^{Q_a} − r ≅ G − r′ has the same numbers
and two triangles (ru_au_b too). γ₃ = C(7,3) − 2·5·m + 4·Σ_v C(deg v, 2) − 8·(triangles) = −9 and −17.
Difference −8 = [t³] 8t³(t² − 1). (Here G^{Q_a} ≅ G: the two routes are exchanged by an isomorphism,
and r, r′ are not similar; this G does not satisfy H1 and (c) does not apply to it.)

Relation to what was known. (e) at λ = 1 (the total signed count of shortest paths) is Lemma E
of t4 at the vertex R; the split by k is new, and so are all higher coefficients of O = 0. The
identity (b) is (Ii) of C1.4 at i = R, evaluated: for S ∌ R the Q_a-odd even sets contain a, R′, b,
so [Y_R]_Q and [X_R]_Q are both multiples of n_R s_{R′} O.

#### C1.12 (necklaces: the exact reach of Γ_t; verdict on the decisive test)

A *generalised necklace*: pairs A_0, …, A_{g−1} in cyclic order (g ≥ 2), consecutive ones joined
either by a gadget (A_v, A_{v+1}; R_v, R′_v) or by a single matching block (a *plain link*), with at
least one gadget; decorations as in C1.8(ii). The winding class is the class of Q_{A_v} for a
gadget v (all of them agree modulo cuts, C1.8(iii)); with a plain link A_wA_{w+1} it is also the
class of {A_wA_{w+1}}. One gadget and plain links otherwise is the *theta model* of the minimal
configuration of t4 §8: two Q-odd cycles Z ∋ R, Z′ ∋ R′ of equal length and opposite sign, sharing
the path from b to a.

**Claim.** Let G be a generalised necklace and Q in the winding class.
- (a) For a gadget v the outer two-point function at λ = −1 is
  O_v = 2 · Π_w (t·in_{A_w}) · Π_{w≠v} Ω_w, where a plain link w counts with Ω_w := −2σ(A_wA_{w+1}).
- (b) The following are equivalent: (1) Γ_t(G^Q) = Γ_t(G) and Γ_t(G^Q − x) = Γ_t(G − x) for every
  vertex x, as polynomials in t; (2) at least two gadgets have Ω_v = 0 in ℤ[t].
- (c) In the theta model, and in every generalised necklace with at most one gadget whose two
  routes have the same ratio N_X / s_X (for the decorations of C1.8(i) this ratio is
  (1 + ε_Xt²)·out_X / (t·in_X)), no Q in the winding class gives an aligned hypomorph.
- (d) Routes that agree to any prescribed depth can still be unbalanced at t = 1: if R carries a
  pendant path with k vertices and R′ one with k + 1 (ι = 0 on both), then Ω = 8t²(1 + t²)(−2t)^k,
  and Ω(1) = ±2^{k+4}.

**Proof.** (a) With the notation of the proof of (9), O_v = cᵀ·Π′·c, where c := e₁₀ − e₀₁ and Π′ is
the product of the matrices D_w (all w) and T_w (w ≠ v) in cyclic order from A_{v+1} to A_v. Π′ acts
on the antisymmetric line by the product of the eigenvalues t·in_{A_w} and Ω_w (or −2σ for a plain
link: T(10,10) − T(10,01) = (−1)^{[σ=+]} − (−1)^{[σ=−]}), and cᵀc = 2.
(b) (2) ⟹ (1) is C1.8(iii) at every t₀ (its proof does not use that the other links are gadgets).
(1) ⟹ (2): the proof of C1.11(c) uses only the two equalities in (1), at λ = −1; so O_v = 0 for
every gadget v. in_{A_w} = 1 + O(t) is not zero and plain links contribute ±2, so by (a) for every
gadget v some gadget w ≠ v has Ω_w = 0. Start from any gadget v₀, get w₁ ≠ v₀ with Ω_{w₁} = 0, then
w₂ ≠ w₁ with Ω_{w₂} = 0.
(c) By C1.11(a) at λ = −1, Ω_v = 4(s_R N_{R′} − N_R s_{R′}), which is 0 iff the two ratios agree
(s_X is not the zero polynomial). With at most one such gadget (b)(2) fails, so (1) fails, and (1) is necessary for an aligned hypomorph.
(d) By (8) and C1.9(d), Ω = 4(1 + t²)(a_{k+1}² − a_ka_{k+2}). The Casorati determinant
C_k := a_{k+1}² − a_ka_{k+2} satisfies C_{k+1} = a_{k+2}(a_{k+2} − (1−t)a_{k+1}) − 2t·a_{k+1}² = −2t·C_k and
C_0 = (1+t)² − (1 + 2t − t²) = 2t². ∎

**Verdict on the decisive test** (does the per-card Gauss sum cancel the Q-odd terms of Z
against those of Z′ under items 1–2 of t4 §8?).
1. No, not from items 1–2. The Q-odd terms are governed by the route ratios, which see the routes
   to every depth, and they cancel only under the polynomial identity Ω = 0. (d) gives routes
   that agree to any fixed depth with Ω(1) ≠ 0 (an evaluation of (8); I did not re-derive items
   1–2 for them line by line, only that no colour of depth < k at a vertex outside the two
   paths separates the routes), and C1.5(a), C1.11(e) give the chord conditions. This is a
   different kind of information from the bounded-depth colours of t4 §7–§8.
2. In the theta model the answer is unconditional (c): if the global sum is blind (Ω = 0), the
   card at a route vertex is not, because deleting r breaks Z and not Z′, and the factor
   (n_R − λ²b_R)s_{R′} cannot vanish. (There Lemma E at R already suffices; the Γ-argument is
   independent of it and uses no budget.)
3. The same model with two or more balanced gadgets is the limit (b): then Γ_t is blind at every
   card. At t = 1 balance is the coarse condition of C1.9(c) and such graphs exist with G^Q ≇ G
   (C1.10). Whether Ω = 0 in ℤ[t] is possible for two routes that are not exchanged by an
   isomorphism, in a graph satisfying H1, is open (O1.1).

#### C1.13 (pair deletion in general: an exact identity, and the lowest order in M − i)

C1.11 needed a private gadget. Its mechanism does not. Setting: any graph G, an involution
τ ∈ Aut(G), an aligned hypomorph K of G with τ ∈ Aut(K) (every G^Q qualifies), a pair
P_i = {u_i, τu_i}. For a cycle Z of M let κ(Z) be the number of complete blocks between pairs of Z.

**Claim.**
- (a) (PD) For every isomorphism-invariant function φ on graphs and every m ≤ n − 1:

      Σ_{W ⊆ V∖P_i, |W| = m} [φ(K[W]) − φ(G[W])]  =  Σ_{W ⊇ P_i, |W| = m} [φ(K[W]) − φ(G[W])].

- (b) For K = G^Q put X := G − P_i, Q′ := Q ∖ δ(i), and for a τ-invariant ν : V(X) → ℕ let
  Z^ν(Y) := Σ_{W⊆V(X)} t^{|W|} λ^{e(Y[W]) + Σ_{w∈W} ν(w)}. With ν_i(w) := |N_G(w) ∩ P_i|:

      Z(X^{Q′}) − Z(X)  =  t² λ^{ι_i} · [ Z^{ν_i}(X^{Q′}) − Z^{ν_i}(X) ].                                   (12)

- (c) For every τ-invariant ν: if Q′ is a cut of M − i then Z^ν(X^{Q′}) = Z^ν(X). Otherwise, with ℓ_i
  the Q-girth of M − i,

      Z^ν(X^{Q′}) − Z^ν(X) = −2(λ − 1)^{ℓ_i} t^{ℓ_i} · Σ_Z σ(Z) λ^{κ(Z) + ν(Z)} + O(t^{ℓ_i+1}),   ν(Z) := Σ_{j∈Z} ν(u_j),

  the sum over the Q-odd ℓ_i-cycles Z of M − i.
- (d) Hence for an aligned hypomorph G^Q and every pair i such that M − i has a Q-odd cycle:
  Z(K − P_i) − Z(G − P_i) = O(t^{ℓ_i+2}). In particular **for every k the signed number Σ σ(Z) of
  Q-odd ℓ_i-cycles of M − i with κ(Z) = k is 0**, and M − i has at least two Q-odd ℓ_i-cycles.

**Proof.** (a) Let N, S, S′, B be the sums of φ(G[W]) over the m-sets W with W ∩ P_i = ∅, {u_i},
{τu_i}, P_i, and N_K, … the same for K. S = S′ and S_K = S′_K (apply τ). N + 2S + B = N_K + 2S_K + B_K: both
are Σ_Θ φ(Θ)·ind(Θ, ·) over the graphs Θ of order m < n (Kelly's induced count). N + S′ = N_K + S′_K: both
are the same sum for the card at u_i, and the cards are isomorphic (for m = n − 1 the card itself).
Subtract twice the second equation from the first.
(b) (a) with φ(Y) := t^{|Y|}λ^{e(Y)}, summed over m ≤ n − 1; the order n of the right side is
t^n(λ^{e(K)} − λ^{e(G)}) = 0. For W = P_i ∪ W′: e(K[W]) = ι_i + e(K[W′]) + Σ_{w∈W′} |N_K(w) ∩ P_i|, and
|N_K(w) ∩ P_i| = |N_G(w) ∩ P_i| (a matching block gives 1 on either sheet). K − P_i = X^{Q′}.
(c) Expand over x ⊆ F, doubles T, singles S with signs c, as in C1.11(d). The exponent of λ
depends on c only through the matching blocks inside S (a single sees one vertex of a matched
double on either sheet; ν is τ-invariant). So Z^ν(X) = Σ_{x,T,S} t^{|x|+2|T|+|S|} λ^{A(x,T,S)} 2^{|S|}
Σ_H β^{|H|} α^{e(M[S])−|H|} σ(H), over the H ⊆ M[S] with all degrees even, and in X^{Q′} each σ(H) is
multiplied by (−1)^{|H∩Q|}. If Q′ is a cut no H is Q-odd. Otherwise a Q-odd H contains a Q-odd cycle
of M − i, so |S| ≥ ℓ_i, with equality iff x = T = ∅, S = V(Z), H = Z = M[S] (a shortest Q-odd cycle of
M − i has no chord in M − i); that term is −2·t^{ℓ_i}·2^{ℓ_i}β^{ℓ_i}·σ(Z)·λ^{κ(Z)+ν(Z)}.
(d) (12) and (c) for ν = ν_i: the right side of (12) is O(t^{ℓ_i+2}). Then (c) for ν = 0 gives
Σ_Z σ(Z)λ^{κ(Z)} = 0 in ℤ[λ]. ∎

Remarks.
- (d) for i = R in a gadget is C1.11(e) (the Q-odd cycles of M − R are aR′b + P), and (12) there
  is the equation (n_R − λ²b_R)s_{R′}O = 0 of C1.11(c).
- If ℓ_i equals the Q-girth ℓ of M, (d) follows from the through-vertex sums (Lemma E, C1.5(a);
  the split by κ from the induced counts of order ℓ).
  It is new when ℓ_i > ℓ, that is, when **i lies on every Q-odd ℓ-cycle**: then the cancellation
  required by Lemma E is required again one level up, among the Q-odd ℓ_i-cycles avoiding i.
  Closed-walk counts do not give this (at length ℓ_i > ℓ they mix in walks around shorter Q-odd
  cycles); here the walks through i are removed exactly, by (12).
- (a) holds for every φ, but for φ finer than the edge count the right side is not of higher
  order: an induced subgraph containing P_i sees the Q-odd cycles through i (a path of singles
  closes on one vertex of P_i or on two). The edge statistic is blind to doubles; that is what
  makes (12) a gain of two orders.
- Next coefficient: [t^{ℓ_i+2}](Z(K − P_i) − Z(G − P_i)) = −2λ^{ι_i}(λ − 1)^{ℓ_i} Σ_Z σ(Z) λ^{κ(Z)+ν_i(Z)},
  where ν_i(Z) counts the pairs of Z matched to i once and those complete to i twice.
- Relation to the checked `found_pair_deletion_descent`: under H1, if the unsigned decorated
  quotient deletion at i has no non-trivial symmetry, then Q′ is a cut of M − i (and both sides of
  (12) vanish). (d) needs neither H1 nor asymmetry and applies to the remaining pairs: where the
  quotient deletion is symmetric and Q′ is not a cut, the shortest Q-odd cycles of M − i cancel,
  κ-class by κ-class. Together: for an aligned hypomorph with Q not a cut, every pair i is of one
  of three kinds: (1) every Q-odd cycle of M passes through i; (2) Q′ is not a cut, the quotient
  deletion at i is symmetric, and (d) holds at i; (3) H1 fails.

#### C1.14 (the whole package in one line: second-order vanishing on the diagonal)

Let G and K be τ-symmetric on the same vertex set. For indeterminates w = (w_i)_{i∈I}, (w_f)_{f∈F}, with
w_v := w_i for v ∈ P_i, put Z(Y; w) := Σ_{W⊆V} Π_{v∈W} w_v · λ^{e(Y[W])} and D(w) := Z(K; w) − Z(G; w), a
polynomial of degree ≤ 2 in each w_i and ≤ 1 in each w_f, with coefficients in ℤ[λ].

**Claim.**
- (a) The following are equivalent: (1) Z_{t,λ}(K) = Z_{t,λ}(G) and Z_{t,λ}(K − v) = Z_{t,λ}(G − v) for every
  vertex v; (2) D and all its first partial derivatives vanish at w = t·1, identically in t.
- (b) If (1) holds, then for every pair i the restriction of D to the line {w_i free, all other
  variables = t} is c_i(t, λ)·(w_i − t)², where c_i is the coefficient of w_i² in D on that line, and
  for every f ∈ F the restriction to {w_f free} is 0. (12) is the value at w_i = 0.
- (c) For K = G^Q: D(w) = −2 Σ_{x,T,S} Π_{f∈x} w_f · Π_{j∈T} w_j² · Π_{j∈S} 2w_j · λ^{A(x,T,S)} ·
  Σ_H β^{|H|} α^{e(M[S])−|H|} σ(H), the inner sum over the Q-odd even H ⊆ M[S] (notation of C1.13(c)).
  Its component of lowest degree is −2(λ − 1)^ℓ Σ_Z σ(Z) λ^{κ(Z)} Π_{j∈Z} w_j over the Q-odd ℓ-cycles.

**Proof.** (a), (b): as a polynomial in w_f, Z(Y; w) = N_f + w_f S_f, and Z(Y − f; w) = N_f =
Z(Y; w) − w_f ∂_f Z(Y; w). As a polynomial in w_i, Z(Y; w) = N_i + 2w_i S_i + w_i² B_i (the two sheets
contribute equally, τ ∈ Aut(Y)), and Z(Y − u_i; w) = N_i + w_i S_i = Z(Y; w) − ½ w_i ∂_i Z(Y; w). Put
w = t·1 and take differences; t is not a zero divisor. For (b): on the line, D = ΔN_i + 2w_i ΔS_i +
w_i² ΔB_i with D(t) = 0 and ∂_i D(t) = 0, so D = ΔB_i (w_i − t)²; on the line of w_f, D is affine with
D(t) = 0 = ∂_f D. (c) is the expansion in the proof of C1.13(c) with weights kept apart. ∎

Reading. The two-variable package (and Γ_t, its line λ = −1; and Γ, the point t = 1, λ = −1) is
exactly: **D has a zero of order two along the diagonal**. D has one coefficient for every
configuration (x, T, S, H); the package gives |I| + |F| + 1 polynomial conditions in (t, λ). The
second-order data c_i = Δ(coefficient of w_i²) = t^{−2}·(Z(K − P_i) − Z(G − P_i)) are what the cards
do not give, and what `found_pair_deletion_descent` supplies (c_i = 0) at the pairs with
asymmetric quotient deletion. An observation on that checked step, outside this line and
possibly recorded elsewhere: under H1 with Q not a cut, every pair with asymmetric quotient
deletion lies on every Q-odd cycle of M; if all pairs are of that kind, a Q-odd cycle is
Hamiltonian in M and chordless (a chord would split off a shorter Q-odd cycle missing a pair), so
M is that single cycle, which the closed-walk count excludes (PM⁺).

#### Where the sitting was blocked, and the three sub-routes

After C1.10 the t = 1 package was exhausted: C1.6(a) bounds it by rank and Arf sign, and G₃₀
passes it. Three ways on:

- **(a) Rigidity of routes at all grades.** Show that Ω = 0 in ℤ[t] (or its two-variable form
  s_R N_{R′} = N_R s_{R′} in ℤ[t, λ]) forces the two routes to be exchanged by an isomorphism, on some
  class of decorations; under H1 that contradicts Prop ISO. Cost: a unique-factorisation
  statement for the ratios ρ of rooted decorations; (10) makes ρ a Möbius image of a product over
  children, so the question is multiplicative independence of the ρ of non-isomorphic rooted
  trees. I have no proof and no counterexample. Decorations cut out of a graph Y at two
  pseudosimilar vertices p, p′ (D = Y − p attached along N(p), against Y − p′ along N(p′)) have equal
  (n, s, b) at all (t, λ) and are not isomorphic as rooted decorations; but then u_R and u_{R′} have
  equal walk series and equal degree (first-passage decomposition: the walk series from p in Y
  is determined by Y and Y − p), so H1 fails. So pseudosimilarity does not answer (a) under H1.
- **(b) Interior cards.** Delete a vertex inside the gadget instead of outside. **Pursued:**
  C1.11 (the outer two-point function vanishes whatever the routes are), C1.12 (exact reach on
  necklaces), C1.13 (the same mechanism for every pair of every τ-symmetric graph).
- **(c) The 𝔽₂ kernel of a card as a canonical object.** Γ(C) ≠ 0 iff q_C vanishes on ker(A_C mod 2).
  That kernel, the radical of the form and the set of vertices on which all kernel vectors
  vanish are canonical in the card, so every card map f : K − x → G − x carries them over. This is
  a constraint on card maps that is not a walk tie and not a colour of bounded depth, which is
  the kind of input ML asks for (ν(fv) = ν(v) on one lifted Q-odd cycle). Not pursued: C1.3's
  description of 𝓔_i gives the kernel of the card at u_i only through Z, and I did not get a
  statement about names out of it.

(b) was chosen because it stays inside identities that are already reconstructible and
because the failure in C1.10 came from never deleting a vertex of the structure that carries the
twist.

#### Open after Sitting 1

- **O1.1** Is there a graph G satisfying H1 with a gadget (or a necklace with two gadgets) whose
  two routes satisfy s_R N_{R′} = N_R s_{R′} in ℤ[t] (λ = −1), or in ℤ[t, λ], and are not exchanged by
  an isomorphism? If no: on decorated necklaces the paper argument C1.12(b) leaves no winding twin. If yes: Z_{t,λ} has a
  ceiling of the same kind as Γ at t = 1.
- **O1.2** The second half of H1 for G₃₀ (C1.10(iv)), or a replacement of G₃₀ for which all of H1
  is verified by hand. Without it C1.10 limits arguments that do not use the walk half of H1.
- **O1.3** In C1.13(d), does a hub exist in the residual? That is: can an aligned hypomorph G^Q,
  Q not a cut, have a pair i on every Q-odd ℓ-cycle? If hubs are forced (for instance from
  `found_pair_deletion_descent` at the pairs with asymmetric quotient deletion), then (d) gives a
  second generation of cancellations at length ℓ_i > ℓ and the argument can be iterated on M − i
  only if a substitute for the card identities of G − P_i is found. (12) is the only relation I
  have for G − P_i; it is one equation for the two unknowns Z^0 and Z^{ν_i}.
- **O1.4** Two-variable form of the t = 1 evaluation: is there a closed form of Z_{t,λ} at other
  roots of unity (λ = i gives a ℤ₄-valued quadratic form on 𝔽₂^V; the Gauss sum is again a
  rank-and-invariant quantity, Brown's invariant in place of Arf)? UNVERIFIED, no source checked.

#### Lean cost

- Definitions: `∑ W ∈ (Finset.univ : Finset V).powerset, t ^ W.card * (-1) ^ (G.induce W).edgeFinset.card`
  over a commutative ring; for the two-variable form `λ ^ …`. No missing theory.
- Reconstructibility (C1.6(b), C1.13(a)): the checked `conj_kelly_ulam__disconnected__kelly_induced_count`
  and `kelly_edge_count`, plus a regrouping of the subset sum by isomorphism type of `G.induce W`.
  **C1.13(a) is the cheapest claim of this sitting**: one `Finset.sum` split by `W ∩ P_i`
  (four cases, `Finset.sum_bij` with τ for S = S′) and two uses of Kelly. Statement needs only
  τ ∈ Aut(G) ∩ Aut(K), aligned cards, and `Recon.card`.
- C1.13(b)–(d) and C1.1–C1.5 need the reparametrisation W ↔ (x, T, S, c) and the sign sum over
  c: `Finset.sum_product`, `Finset.prod_add` for Π(α + βσc_jc_k), and a parity lemma
  (Σ_c Π_{j} c_j^{d_j} = 2^{|S|} or 0). Medium–high; the cycle bookkeeping (shortest Q-odd cycle is
  chordless, M[S] = Z) is the expensive part. I would state (d) with "even subgraphs of M[S]" and
  avoid cycles until the end.
- C1.8, C1.11, C1.12: the gadget case analysis is a finite `decide`-style check over
  (x_a, x_{a′}, x_b, x_{b′}) once the route functions are defined; the transfer-matrix trace for
  necklaces is the costly item (4×4 matrices over ℤ[t], `Matrix.trace_mul_cycle`); not
  recommended for formalisation before O1.1 is decided.
- C1.6(a) (Γ² = 2^m Σ_{ker}) needs quadratic forms over 𝔽₂; Mathlib has `QuadraticForm` but no Arf
  invariant. Not needed for any class statement above.

#### Where this could break

- C1.1–C1.5 rest on the sign bookkeeping of the (x, T, S, c) expansion; two hand checks (P₄ and
  its card; C₆ against 2C₃) and one more for the transfer form (C₆, 16t³) and for (11) (the
  8-vertex case, coefficient −8 at t³). The calibration C1.7 is a second, independent use of (2).
- C1.8(ii) fixes which of G, G^Q carries the positive winding cycle; (9) is the difference in that
  order. Only the vanishing of (9) is used later.
- C1.10(ii) depends on C1.9(d) at t = 1 only (a_{k+2} = 2a_k) and on C1.8(iii).
- C1.11(c) and C1.13 use Kelly's induced count for a hypomorph and the isomorphism of the cards
  at u_i; nothing about card maps. They do not use H1.
- What breaks in the warning settings. Tournaments: τ-symmetric pairs with a "matching block"
  have no analogue of the edge-parity quadratic form with a symmetric polar form (the proof of
  C1.6(a) uses A = Aᵀ); the expansion over sheet signs still works but (−1)^{e} is not a
  quadratic character. Hypergraphs: the statistic is cubic and the sum over c does not reduce to
  even subgraphs. Infinite graphs: no subset sums. None of the claims is asserted there.
- The claims C1.11–C1.13 are necessary conditions. None of them, alone or together, is a proof
  of ML; C1.12(b) marks the exact point where the Γ_t family stops on necklaces.

#### Sources

- Kelly's lemma: P. J. Kelly, *A congruence theorem for trees*, Pacific J. Math. 7 (1957) 961–968;
  in this repository the checked `conj_kelly_ulam__disconnected__kelly_induced_count`, `kelly_edge_count`.
- H1, PM, PM.2, PM⁺: this step, `t2.md` §5 (PM checked as `found_matching_twist_normal_form`,
  `found_matching_twist_iso_cut`). Lemma E, Prop ISO, §8, ML: `t4.md`. Lemma OP: `t5.md`.
- Seed formulas: `deep/ideas/i3.md` #4, #5; triage `deep/ideas/triage.md` (R4).
- Calibration pair and the unicyclic/theta limits: `deep/spanning_counts/notebook.md` C2.4, C2.5.
- `found_pair_deletion_descent`, `found_orbit_deletion_separation`: checked, statements read
  through `desk.py status`.
- Gauss sums of 𝔽₂ quadratic forms (Γ² = 2^m·|ker| or 0; Arf invariant): standard; a paper
  argument is written out in C1.6(a), no source is used. Partition functions of the matrix [[1,1],[1,−1]] as the tractable
  Hadamard case: Goldberg, Grohe, Jerrum, Thurley, *A complexity dichotomy for partition
  functions with mixed signs*, STACS 2009 / SIAM J. Comput. 39 (2010), arXiv:0804.1932
  (abstract read via search; the paper itself not read: UNVERIFIED beyond the abstract, and not
  used in any proof).
- Pseudosimilar vertices and equal walk series: the first-passage identity used in sub-route (a)
  is derived there in one line; I did not look up a source (Godsil–McKay 1981 is the usual
  reference for walk generating functions of vertex-deleted subgraphs: UNVERIFIED).

### Sitting 2

Outcome of this sitting: **progress, ML not reached.** Paper arguments only; nothing here is
checked. No graph was enumerated or sampled.

Read before starting: this notebook (all of Sitting 1 and the referee sections), t4 §6 (Lemma X,
Theorem K, PM⁺⁺), §8, §9; t5 §4 (FPK, FPK-U, FPD); the checked statements
`found_pair_deletion_descent`, `kelly_fixed_point_parity`, `kelly_fixed_point_localization`; the
Verified lemmas of `deep/marking_survives` and `deep/two_hole_ejection`;
`notes/literature/groups_and_harmonic.md` (Kocay's lemma).

What Sitting 1 left: every identity of the Γ / Z_{t,λ} family is a sum over **one** vertex set W, so a
test never has more than n − 1 vertices on a card and never sees a set together with its
complement. This sitting adds the order-n layer that Kelly's lemma does not reach (C2.1: types of
**complementary** induced subgraphs are deck-determined), reads off the lattice-gas consequences
(C2.2), and then uses the new layer in a way Sitting 1 could not: a second involution on
partitions whose fixed points are **sections over a set of pairs** instead of τ-invariant sets
(C2.4). The result is a parity statement with no size budget (C2.5, C2.6): in a hypomorph G^Q with
Q not a cut, no chordless Q-odd cycle of M has a twist-unique complement.

Notation as in Sitting 1. In addition: for S ⊆ I and c ∈ {±1}^S the *section* is
sec_c(S) := {u_j^{c_j} : j ∈ S} (u_j^+ := u_j, u_j^− := u′_j), and Y_c[S] := Y[sec_c(S)] for Y ∈ {G, K}. With
σ_Y the signature of Y (σ_K = σ·(−1)^{1_Q}) the graph Y_c[S] has vertex set S (via j ↦ u_j^{c_j}) and edge
set C[S] ∪ {jk ∈ E(M[S]) : σ_Y(jk)c_jc_k = +1}; it does not see ι. Y_{−c}[S] ≅ Y_c[S] by τ. P_S := ⋃_{j∈S} P_j.
ind(A, Y) := |{W ⊆ V(Y) : Y[W] ≅ A}|. K = G^Q throughout, so τ ∈ Aut(G) ∩ Aut(K) and deg_K = deg_G.

#### C2.1 (complementary induced subgraphs: the order-n layer of Kelly's lemma)

**Claim.** Let r ≥ 2 and let A_1, …, A_r be graphs with |V(A_a)| ≥ 1 and Σ_a |V(A_a)| = n. For a graph Y of
order n ≥ 3 put

    N_{A_1,…,A_r}(Y) := |{(W_1, …, W_r) : the W_a partition V(Y), Y[W_a] ≅ A_a for every a}|.

Then N_{A_1,…,A_r} is determined by the deck: hypomorphic graphs have the same value. In particular
(r = 2) the multiset of pairs of isomorphism types {(Y[W], Y − W) : ∅ ≠ W ≠ V} is reconstructible.

**Proof.** Every part has fewer than n vertices. Consider all r-tuples (W_1, …, W_r) of subsets of
V(Y) with Y[W_a] ≅ A_a, without any disjointness condition; there are Π_a ind(A_a, Y) of them. Sort
them by U := ⋃_a W_a. If |U| = n then, because Σ|W_a| = n, the sets are pairwise disjoint: the tuple
is a partition. If |U| < n the tuple lies inside the induced subgraph Y[U]. Hence

    Π_a ind(A_a, Y) = N_{A_1,…,A_r}(Y) + Σ_Θ c(A_1, …, A_r; Θ) · ind(Θ, Y),

the sum over the isomorphism types Θ of order < n, where c(A_1, …, A_r; Θ) is the number of tuples of
subsets of V(Θ) with union V(Θ) and Θ[W_a] ≅ A_a, a constant not depending on Y. Every ind(·, Y) that
occurs has an argument of order < n and is reconstructible by Kelly's lemma (induced form: the
checked `conj_kelly_ulam__disconnected__kelly_induced_count`). Solve for N. ∎

Remarks.
- This is Kocay's covering argument (Kocay 1981; `notes/literature/groups_and_harmonic.md`, "Kocay's
  lemma") run with induced copies; the only point is that a cover of n vertices by parts of total
  order n is a partition. I do not claim novelty and did not find this exact form in the notes.
- r = 2, |W| = 1 is the deck. |W| = 2: the number of adjacent pairs {y, z} with Y − y − z ≅ B is
  reconstructible (the 2-deck with the adjacency of the deleted pair marked).
- What is lost is exactly the adjacency **between** the parts. For K = G^Q this is why the new
  layer is not a triviality: a part that is a section and a part that is its τ-image are both
  seen in full, with all their own edges, at total order up to n.
- Tournaments and hypergraphs: the argument is formal, so the claim holds there too. It is a
  counting consequence of the deck and cannot by itself separate Stockmeyer's pairs.

#### C2.2 (the two-sided lattice gas; D vanishes on the degree surface)

For a graph Y put d(W) := Σ_{v∈W} deg_Y(v) and

    Z₂(Y; t, λ, μ) := Σ_{W⊆V} t^{|W|} λ^{e(Y[W])} μ^{e(Y−W)},        Z^deg(Y; t, s, λ) := Σ_{W⊆V} t^{|W|} s^{d(W)} λ^{e(Y[W])}.

**Claim.**
- (a) Z₂(Y; t, λ, μ) is reconstructible (n ≥ 3), identically in t, λ, μ.
- (b) Z₂(Y; t, λ, μ) = μ^{e(Y)} · Z^deg(Y; t, μ^{−1}, λμ). Hence Z^deg is reconstructible: the joint distribution of
  (|W|, e(Y[W]), d(W)) over all W ⊆ V is deck-determined. (Z_{t,λ} of Sitting 1 is the slice s = 1.)
- (c) If K = G^Q is hypomorphic to G, the polynomial D(w) of C1.14 vanishes on the **degree
  surface** w_v = t·s^{deg(v)} (v ∈ V), identically in t, s, λ. The diagonal of C1.14 is the line s = 1.
- (d) Lowest order. Let ℓ be the Q-girth and d(Z) := Σ_{j∈Z} deg(u_j). Then for every k and every δ

      Σ { σ(Z) : Z a Q-odd ℓ-cycle of M, κ(Z) = k, d(Z) = δ } = 0.

  No size budget is involved: δ is a statistic of all n vertices.

**Proof.** (a) The terms W = ∅ and W = V are μ^{e(Y)} and t^nλ^{e(Y)}; e(Y) is reconstructible. The other
terms are Σ_{A,B} N_{A,B}(Y) t^{|A|}λ^{e(A)}μ^{e(B)}, reconstructible by C2.1. (b) Every edge has 0, 1 or 2 ends in
W: e(Y) = e(Y[W]) + e(Y − W) + e(W, V∖W) and d(W) = 2e(Y[W]) + e(W, V∖W), so e(Y − W) = e(Y) − d(W) + e(Y[W]).
The degree sequence is reconstructible, so nothing is lost in the substitution; conversely
(|W|, e(Y[W]), e(Y − W)) and (|W|, e(Y[W]), d(W)) determine each other given e(Y). (c) deg_K = deg_G (a
matching block is replaced by a matching block), and deg is τ-invariant, so the surface lies in
the domain of D (weights constant on pairs); D on the surface is Z^deg(K) − Z^deg(G) = 0 by (b).
(d) By C1.14(c) the component of D of lowest degree in w is −2(λ − 1)^ℓ Σ_Z σ(Z)λ^{κ(Z)} Π_{j∈Z} w_j over
the Q-odd ℓ-cycles. On the surface every variable carries one factor t, so the coefficient of t^ℓ
of D is −2(λ − 1)^ℓ Σ_Z σ(Z) λ^{κ(Z)} s^{d(Z)}. It vanishes in ℤ[s, λ] by (c). ∎

Remarks.
- (d) against Theorem K (t4 §6): star trees K_{1,r} at the cycle vertices give Λ(deg^{r_1}, …, deg^{r_ℓ}) = 0
  as long as ℓ + Σ r_m ≤ n − 1. (d) is the symmetric combination Σ_Z σ(Z)·d(Z)^r = 0 for **all** r. It is
  a small part of NK (t4 §9) beyond the budget, not all of it: it sees the multiset of
  degree sums, not the degrees position by position.
- A support lemma, used again below. *(S): let φ be isomorphism-invariant and fix (x, S, T). If
  Q ∩ E(M[S ∪ T]) = δ_{M[S∪T]}(U) for some U ⊆ S ∪ T, then Σ_c φ(K[x ∪ P_T ∪ sec_c(S)]) = Σ_c φ(G[x ∪ P_T ∪ sec_c(S)]),
  the sums over c ∈ {±1}^S.* Proof: on such W only the blocks inside S ∪ T matter, so
  K[W] = (π_U G)[W] ≅ G[π_U W] (PM.2), and π_U W has the same x and T and the section c·(−1)^{1_{U∩S}}; this
  is a bijection of {±1}^S. π_U preserves degrees and pairs, so (S) also holds for statistics of
  (K[W], d(W)), and for the first slot of a partition count when the other slots are untouched.
- Cards. For every v with K − v ≅ G − v the same identity holds on the card with **card** degrees:
  Σ_{W∌v} t^{|W|} s^{Σ_{u∈W}(deg u − [u ~_Y v])} λ^{e(Y[W])} agrees for Y = K, G. With M(η, ξ) := Σ_{W⊆V∖P_i} t^{|W|} s^{d(W)}
  λ^{e(Y[W])} η^{e(W,u_i)} ξ^{e(W,u′_i)} (symmetric in η, ξ) the global identity is ΔM(1,1) + 2ts^{d_i}ΔM(λ,1) +
  t²s^{2d_i}λ^{ι_i}ΔM(λ,λ) = 0 and the card identity at u′_i is ΔM(1, s^{−1}) + t s^{d_i−ι_i} ΔM(λ, s^{−1}) = 0. At s = 1 these
  two give (12). For s ≠ 1 they involve five values of ΔM and do not close: the degree
  twist does **not** supply the missing second relation for G − P_i asked for in O1.3.
- Gadgets (C1.8, C1.11). With any τ-symmetric vertex weights and general λ the transfer of C1.8
  goes through with G_X(y_1, y_2) = n_X + (λ^{y_1} + λ^{y_2})s_X + λ^{y_1+y_2}b_X, y ∈ {0,1,2}, and the imbalance is
  G_R(2,0)G_{R′}(1,1) − G_R(1,1)G_{R′}(2,0) = (λ − 1)²·(s_R N_{R′} − N_R s_{R′}), N_X := n_X + λ²b_X. On the degree surface
  n, s, b become polynomials in (t, s, λ), so **O1.1 should be asked in ℤ[t, s, λ]**: balance there is
  necessary for Z^deg-blindness of a necklace, and it is a stronger condition than in ℤ[t, λ].
- Correction to the last sentences of Sitting 1, sub-route (a). For cut-outs D = Y − p attached
  along N(p), pseudosimilarity of p, p′ gives equal n and s at all (t, λ), and equal b at λ = −1
  (λ² = 1). For general λ, b_X = t²λ^{ι}Σ_{W⊆Y−p} t^{|W|}λ^{e(W)+2|W∩N(p)|} is the lattice gas of Y with p doubled,
  and I see no reason for it to agree at p and p′. So the sentence "equal (n, s, b) at all (t, λ)"
  is justified by the argument given there only in ℤ[t]. I did not decide the two-variable case.

#### C2.3 (fixed-point parity for partitions; localisation with both sides)

Setting: G, K hypomorphic on one vertex set, τ an involution in Aut(G) ∩ Aut(K) (no H1).

**Claim.** (a) For all A_1, …, A_r as in C2.1 the number of partitions (W_1, …, W_r) of V with τW_a = W_a and
Y[W_a] ≅ A_a for every a has the same parity for Y = G and Y = K.
(b) Let ∅ ≠ U ≠ V be τ-invariant and assume that for J = G and for J = K the only τ-invariant W with
(J[W], J − W) ≅ (G[U], G − U) is W = U. Then K[U] ≅ G[U] **and** K − U ≅ G − U.

**Proof.** (a) τ permutes the set counted by N_{A_1,…,A_r}(Y), because τ ∈ Aut(Y); its fixed points are the
partitions into τ-invariant parts; so N ≡ (number of fixed points) mod 2, and N(G) = N(K) by C2.1.
(b) r = 2, (A_1, A_2) = (G[U], G − U): the count for G is 1 by the hypothesis for J = G, so the count for K
is odd; a τ-invariant W with (K[W], K − W) ≅ (G[U], G − U) exists and equals U by the hypothesis for J = K. ∎

Relation to the checked steps: (a) with the count of C2.1 in place of Kelly's is
`kelly_fixed_point_parity` one order up; (b) is `kelly_fixed_point_localization` with a weaker
uniqueness hypothesis (the pair of types has to be unique, not G[U] alone) and a conclusion on
both sides. Lean: the same `Equiv.Perm.card_fixedPoints_modEq` step as FPK (t5 §9).

#### C2.4 (swap parity: sections are the fixed points of a second involution)

Setting as in C2.3, with K = G^Q for the evaluation. Let 𝔞, 𝔟 be classes of graphs closed under
isomorphism, all graphs of 𝔞 of one order L ≥ 1 and all graphs of 𝔟 of order n − 2L ≥ 0. Call a class 𝔵
**twist-blind** (for G, Q) if for every τ-invariant W ⊆ V: G[W] ∈ 𝔵 ⟺ K[W] ∈ 𝔵. For Y ∈ {G, K} put

    𝒳_Y := {(W_1, W_2, W_3) : a partition of V, Y[W_1] ∈ 𝔞, Y[W_2] ∈ 𝔞, Y[W_3] ∈ 𝔟}        (W_3 = ∅ allowed iff n = 2L),
    i_Y  := |{({W_1, W_2}, W_3) : (W_1, W_2, W_3) ∈ 𝒳_Y, τW_a = W_a for a = 1, 2, 3}|,
    ii_Y := Σ_S |{c ∈ {±1}^S/± : Y_c[S] ∈ 𝔞}|,   the sum over the S ⊆ I with |S| = L and Y[F ∪ P_{I∖S}] ∈ 𝔟.

**Claim.**
- (a) ½|𝒳_Y| ≡ i_Y + ii_Y (mod 2), and |𝒳_G| = |𝒳_K|. Hence i_G + ii_G ≡ i_K + ii_K (mod 2).
- (b) (SwP) If 𝔞 and 𝔟 are twist-blind, then i_G = i_K and the sum over S in ii_G and ii_K runs over the
  same sets, so

      Σ_S ( |{c/± : K_c[S] ∈ 𝔞}| − |{c/± : G_c[S] ∈ 𝔞}| ) ≡ 0 (mod 2),     S as above.

  A set S contributes 0 if Q ∩ E(M[S]) is a cut of M[S], and an even number if M[S] is disconnected.
- (c) Twist-blind classes: (1) classes cut out by the numbers of vertices and edges; (2) by the
  degree sequence; (3) by the values hom(H, ·) for any set of graphs H all of whose even
  subgraphs have fewer than ℓ edges (ℓ the Q-girth), in particular by all tree homomorphism
  counts, that is, fractional isomorphism classes; (4) the isomorphism class of G[U] when U is a
  proper τ-invariant set that is twist-unique in the sense of `kelly_fixed_point_localization`
  (for J ∈ {G, K} every τ-invariant W with J[W] ≅ G[U] equals U); (5) Boolean combinations of
  twist-blind classes.

**Proof.** (a) |𝒳_Y| = Σ N_{A_1,A_2,B}(Y) over A_1, A_2 ∈ 𝔞, B ∈ 𝔟 (r = 3; r = 2 if n = 2L), so |𝒳_G| = |𝒳_K| by C2.1.
The maps swap: (W_1, W_2, W_3) ↦ (W_2, W_1, W_3) and τ: (W_a) ↦ (τW_a) are commuting involutions of 𝒳_Y (τ ∈ Aut(Y);
the conditions on W_1 and W_2 are the same). swap has no fixed point (W_1 ≠ W_2: disjoint and
non-empty), so ½|𝒳_Y| is the number of swap-orbits, and τ acts on these. A swap-orbit is τ-fixed iff
(τW_1, τW_2) = (W_1, W_2), which is counted by i_Y, or (τW_1, τW_2) = (W_2, W_1). In the second case W_1 ∩ τW_1 = ∅, so
W_1 contains no fixed vertex and at most one vertex of each pair: W_1 = sec_c(S) with |S| = L, W_2 = sec_{−c}(S),
W_3 = F ∪ P_{I∖S}; the swap-orbit is {c, −c}; and Y[W_2] ≅ Y[W_1] = Y_c[S]. These are counted by ii_Y. The number
of τ-fixed swap-orbits is congruent to the number of all swap-orbits mod 2.
(b) For τ-invariant W_1, W_2, W_3 twist-blindness makes the three membership conditions the same for G
and K: i_G = i_K, and the condition on S in ii is the same. If Q ∩ E(M[S]) = δ_{M[S]}(U), then K_c[S] = G_{c′}[S]
with c′ = c·(−1)^{1_U} (the edge set of Y_c[S] is C[S] ∪ {jk : σ_Y(jk)c_jc_k = +1}), a bijection of {±1}^S/±. If
M[S] has components S′, S″, …, then Y_c[S] depends on c only through the products c_jc_k on E(M[S]), so
changing the sign of c on S′ alone gives the same graph and a different class of {±1}^S/±: every
graph occurs an even number of times.
(c) (1), (2): for a τ-invariant W, replacing matching blocks between full pairs inside W by the
other matching changes no degree in the induced graph. (3): K[W] = G[W]^{Q∩E(M[T])} for W = x ∪ P_T, both
τ-symmetric; by Lemma X (t4 §6.1, paper) hom(H, K[W]) − hom(H, G[W]) is a sum over the non-empty
even E′ ⊆ E(H) whose image is Q-odd in the cycle space of M, and such an image has at least ℓ
edges. Trees have no non-empty even subgraph; equality of all tree homomorphism counts is
fractional isomorphism (Dvořák 2010; Dell, Grohe and Rattan 2018; cited from memory,
**UNVERIFIED**, used only to name the class). (4): by the checked localisation K[U] ≅ G[U]; then for
τ-invariant W and J ∈ {G, K}: J[W] ≅ G[U] ⟺ W = U. (5) is clear. ∎

Remarks.
- Why this is not FPK again. FPK and C2.3 count τ-invariant sets, on which a twist acts by an
  isomorphism of the pair structure and where G[U] and K[U] can only be compared as wholes. Here
  the fixed points are **sections**: K_c[S] and G_c[S] are the positive graphs of the two signatures
  after switching by c, so the count sees the sign of every cycle of M[S] at once. The second
  involution exists only on partitions: on single sets W ↦ τ(V∖W) changes the size and the type.
- Nothing in (a) uses the size of L: the three parts together have n vertices. The complement
  class 𝔟 is a tag on S with no size budget; the price is that the statement is mod 2.
- Top order. For L = |I| the only S is I (W_3 ⊇ F has |F| vertices), so for 𝔟 := {graphs with |F| vertices
  and e(G[F]) edges} and every twist-blind 𝔞: |{c/± : K_c[I] ∈ 𝔞}| ≡ |{c/± : G_c[I] ∈ 𝔞}| (mod 2). For M connected,
  c/± ↦ δ_M({j : c_j = −1}) is a bijection onto the cut space 𝒞*(M), and with N := {σ = −1}: **the cosets
  N + 𝒞*(M) and N + Q + 𝒞*(M) have the same weight enumerator mod 2**, and the same enumerator mod 2
  by degree sequence or fractional isomorphism class of the positive graph (I, C ∪ (M ∖ N′)), N′ in
  the coset. (Hand check on C₆ and 2C₃, three pairs, M a triangle: bisections by cut size are
  {2:3, 4:6, 6:1} and {0:1, 4:9}; the sections are {2:3, 6:1} and {0:1, 4:3}; both agree mod 2 with
  the totals, and the two graphs are not hypomorphic, as the totals differ.)
- Hand check of (a) with fixed points of both kinds: C₈ and 2C₄, four pairs, M a 4-cycle (negative
  for C₈). Unordered bisections with m edges in each half: C₈ {3: 4, 2: 18, 1: 12, 0: 1}; 2C₄ {4: 1, 2: 24,
  1: 8, 0: 2}. τ-invariant bisections (two pairs against two pairs), the same in both graphs:
  {2: 2, 0: 1}. Sections: C₈ {3: 4, 1: 4} (|D| odd), 2C₄ {4: 1, 2: 6, 0: 1} (|D| even). In each graph and for
  each m the total is congruent mod 2 to the sum of the two fixed-point counts; the totals of
  the two graphs differ in parity at m = 0 and m = 4 (C2.5(c) with U_Z = ∅).

#### C2.5 (complement-tagged parity of Q-odd cycles; no chordless Q-odd cycle has a twist-unique complement)

Setting: K = G^Q hypomorphic to G, τ ∈ Aut(G) an involution, Q not a cut of M, ℓ the Q-girth. No H1 and
no alignment. For a cycle Z of M write U_Z := V ∖ P_{V(Z)} = F ∪ P_{I∖V(Z)}, so G[U_Z] = G − P_Z, and X(Z) :=
(V(Z), C[V(Z)] ∪ E(Z)), a graph with ℓ + κ(Z) edges when |Z| = ℓ. Z is *chordless* if M[V(Z)] = Z (complete
blocks between pairs of Z are allowed). A Q-odd ℓ-cycle is chordless (a chord in M splits it into
two shorter cycles, one of them Q-odd).

**Claim.**
- (a) (CT) For every twist-blind class 𝔟 of graphs of order n − 2ℓ and every k, the number of Q-odd
  ℓ-cycles Z of M with κ(Z) = k and G − P_Z ∈ 𝔟 is **even**.
- (b) In particular every Q-odd ℓ-cycle Z_0 has a *complement twin*: a Q-odd ℓ-cycle Z_1 ≠ Z_0 with
  κ(Z_1) = κ(Z_0) such that G − P_{Z_1} and G − P_{Z_0} have the same degree sequence and the same value of
  hom(H, ·) for every H all of whose even subgraphs have fewer than ℓ edges; in particular they
  are fractionally isomorphic.
- (c) (CT-U) Let Z be a chordless Q-odd cycle of M of any length. Then U_Z is **not twist-unique**:
  there are J ∈ {G, K} and a τ-invariant W ≠ U_Z with J[W] ≅ G[U_Z]. (For U_Z = ∅, that is M[I] = Z and F = ∅,
  the conclusion is that G^Q is not a hypomorph of G at all.)
- (d) The same inside a blind set. If U′ ⊆ V is τ-invariant and K[U′] ≅ G[U′] (for instance U′ = V − f, f ∈ F,
  under alignment; or U′ proper and twist-unique), then (a)–(c) hold for the pair (G[U′], K[U′]) with
  the Q-girth of M[U′] and with twist-uniqueness among the τ-invariant subsets of U′.

**Proof.** (a) Apply C2.4(b) with L = ℓ, the given 𝔟, and 𝔞 := 𝔞_m, the graphs with ℓ vertices and m edges
(twist-blind by C2.4(c)(1)). A set S with |S| = ℓ for which Q ∩ E(M[S]) is not a cut of M[S] contains
a Q-odd cycle of M[S], of length ≥ ℓ = |S|; so that cycle Z is Hamiltonian in M[S], it is a Q-odd
ℓ-cycle, hence chordless, and M[S] = Z. For such S and Y ∈ {G, K} the graph Y_c[S] is X(Z) minus the set
D_c := {jk ∈ E(Z) : σ_Y(jk)c_jc_k = −1}; Π_{jk∈E(Z)} σ_Y(jk)c_jc_k = σ_Y(Z) gives (−1)^{|D_c|} = σ_Y(Z), and c/± ↦ D_c is a
bijection onto the subsets of E(Z) of that parity (Z is connected). So |{c/± : e(Y_c[S]) = m}| equals
the binomial coefficient C(ℓ, ℓ + κ(Z) − m) if (−1)^{ℓ+κ(Z)−m} = σ_Y(Z) and 0 otherwise. σ_K(Z) = −σ_G(Z), so the two
counts differ by C(ℓ, ℓ + κ(Z) − m) up to sign. (SwP) reads: Σ_Z C(ℓ, ℓ + κ(Z) − m) ≡ 0 (mod 2) for every m, the sum
over the Q-odd ℓ-cycles with G − P_Z ∈ 𝔟. Multiply by y^m and sum over m: (1 + y)^ℓ · Σ_Z y^{κ(Z)} ≡ 0 in 𝔽₂[y].
𝔽₂[y] has no zero divisors, so Σ_Z y^{κ(Z)} ≡ 0.
(b) Let ≈ be the equivalence "same order, same degree sequence, same hom(H, ·) for all H as
stated". Its classes are twist-blind (C2.4(c)(2), (3), (5)). Apply (a) to the class of G − P_{Z_0}
and k = κ(Z_0): the count is even and contains Z_0.
(c) Suppose U := U_Z is twist-unique, L := |Z|. If U ≠ ∅ let 𝔟 be the isomorphism class of G[U]; it is
twist-blind by C2.4(c)(4) (U is proper), and for a τ-invariant W_3: Y[W_3] ∈ 𝔟 iff W_3 = U. If U = ∅ let 𝔟
consist of the empty graph. In both cases the only S in (SwP) is S = V(Z). With 𝔞_m (L vertices, m edges)
and M[S] = Z the computation of (a) gives C(L, L + κ(Z) − m) ≡ 0 (mod 2) for every m, that is (1 + y)^L ≡ 0 in
𝔽₂[y], which is false. For U = ∅ no hypothesis was used.
(d) G[U′] and K[U′] are isomorphic, hence hypomorphic, τ restricts to both, and K[U′] is the twist
of G[U′] by Q ∩ E(M[U′]). Apply (a)–(c) to this pair. ∎

Remarks.
- (c) is the mirror image of FPK-U (t5 §4): there a twist-unique U **containing** the fibres of a
  Q-odd cycle gives K[U] ≅ G[U] and needs orbit-rigidity of G[U] to reach a contradiction. Here a
  twist-unique U **complementary** to the fibres of a chordless Q-odd cycle is contradictory by
  itself: no rigidity, no H1, no bound on |Z| or on n. Class statement: *if for every non-cut Q
  some chordless Q-odd cycle of M has a twist-unique complement in (G, G^Q), then no G^Q with Q
  not a cut is hypomorphic to G; under H1 every aligned hypomorph of G is then isomorphic to G*
  (normal form and Prop ISO, checked `found_matching_twist_normal_form`, `found_matching_twist_iso_cut`).
- (a) against the exact statements. PM⁺ and Theorem K give Σ σ(Z) = 0 over classes of cycles cut
  out by tags of bounded size at the cycle vertices; C2.2(d) adds the degree sum. (a) is only a
  parity (the number of positive plus negative cycles in a class), but the tag is the class of
  the whole remainder G − P_Z, of order n − 2ℓ, under every twist-blind invariant: tree counts of
  every size are allowed. This is the first statement in this notebook in which the tag has no
  size budget and is not a walk tie.
- Minimal configuration (t4 §8) made global. If M has exactly two Q-odd ℓ-cycles Z, Z′, then
  κ(Z) = κ(Z′) and G − P_Z, G − P_{Z′} agree in every twist-blind class: Z′ is a twin of Z "to all depths"
  in the sense that the two remainders are fractionally isomorphic and more. t4 §8 asked whether
  a twin to all depths contradicts H1. The question is now sharper: **can two distinct sets of
  pairs of an H1 graph have fractionally isomorphic remainders that also agree on hom(H, ·) for
  all H with short even subgraphs?** H1 separates orbits by walk and degree data of G; it says
  nothing directly about remainders. Vertex-deleted subgraphs of a tree can be isomorphic at
  non-similar vertices although colour refinement is discrete on the tree (pseudosimilar
  vertices in trees: Kirkpatrick, Klawe and Corneil 1983, from memory, **UNVERIFIED**), so the
  answer cannot come from colour refinement alone.
- For L = ℓ every isomorphism class of ℓ-vertex graphs may be used as 𝔞 (a τ-invariant set of ℓ
  vertices has fewer than ℓ pairs, so its twist is by a cut and K[W] ≅ G[W]). With k* the largest
  κ in a tag class and A any graph with ℓ + k* edges this gives: the number of Z in the tag class
  with X(Z) ≅ A is even. I did not find a clean statement below k*: X(Z) does not remember which
  of its edges are cycle edges.

#### C2.6 (calibration by hand: G₃₀, G₉, and decorated necklaces in general)

**Claim.**
- (a) G₃₀ (C1.10). The Q-odd cycles of M are the eight winding 6-cycles Z_ε (ε ∈ {0,1}³, ε_v = 1 iff the
  cycle uses R′_v), ℓ = 6, κ = 0, σ(Z_ε) = (−1)^{|ε|}, d(Z_ε) = 21 − |ε|. C2.2(d) fails at every δ:
  Σ_Z σ(Z)s^{d(Z)} = s^{18}(s − 1)³ ≠ 0. C2.5(a) fails for the degree-sequence class of G₃₀ − P_{Z_000} (six
  isolated vertices and the paths P_2, P_4, P_6), which contains exactly one Q-odd 6-cycle. Each of
  the two is a one-line reason why G₃₀^Q is not a hypomorph of G₃₀, at grade 6; the Γ_t family
  needed grade 9 (C1.10(iii)) and the t = 1 package is blind (C1.10(ii)).
- (b) G₉ (`deep/marking_survives`, n = 9, F = {f}, M = K₄ − RS on A, B, R, S, Q = {AB}). The Q-odd cycles are
  the triangles ARB (σ = +) and ASB (σ = −), κ = 0. In G₉: d(ARB) = 13 ≠ 12 = d(ASB), and G₉ − P_{ARB} = K_2 ⊔ K_1
  (one edge) against G₉ − P_{ASB} = K_3 (three edges); C2.2(d) and C2.5(a) both exclude a hypomorph,
  although the card at f is blind. In the blind set V − f (K − f ≅ G₉ − f, verified there): d(ARB) = 12 =
  d(ASB), the two remainders are G[{s, s′}] ≅ K_2 ≅ G[{r, r′}], and the section counts of C2.4 are, for
  S = {A,R,B} and {A,S,B} together, {e=3: 1, e=1: 3, e=2: 3, e=0: 1} in G₉ − f and the same in K − f. So
  C2.5(d) holds there with a complement twin, as it must: **G₉ − f is a two-cycle configuration
  with twin remainders, and the fixed vertex f is what breaks the twin in G₉.**
- (c) Decorated necklaces (C1.8(ii)), Q the winding twist. The Q-odd cycles of M are exactly the 2^g
  winding cycles Z_ε, chordless, of length 2g, with κ = 0, and

      G − P_{Z_ε} ≅ Θ_A ⊔ ⨆_{v∈ℤ_g} Θ_v^{ε_v},     Θ_v^0 := G[D_{R_v}] ⊔ G[B_{R′_v}],   Θ_v^1 := G[D_{R′_v}] ⊔ G[B_{R_v}],   Θ_A := ⨆_v G[D_{A_v}].

  If G^Q is a hypomorph of G, then **some gadget v is complement-symmetric**: hom(T, Θ_v^0) =
  hom(T, Θ_v^1) for every tree T, that is, Θ_v^0 and Θ_v^1 are fractionally isomorphic. If the two
  graphs are forests they are isomorphic.

**Proof.** (a) Degrees from C1.10: 4 on A_v, 3 on R_v, 2 on R′_v, so d(Z_ε) = 12 + Σ_v (3 − ε_v). A Q-odd cycle
uses exactly one of A_0R_0, A_0R′_0, so it is not inside a gadget and passes through every A_v (the pairs
A_v separate consecutive gadgets in M), choosing one route in each gadget; changing one route
multiplies the sign by that of the gadget 4-cycle, −1. Σ_ε (−1)^{|ε|}s^{21−|ε|} = s^{18}(s − 1)³. Remainders: for ε_v = 0
the bare pair R′_v (two isolated vertices, its neighbours lie in deleted pairs) and the path P_{L_v}; for
ε_v = 1 the tree "P_{L_v} with two extra leaves at f_1^v", which has a vertex of degree 3. So the remainder
has no vertex of degree 3 only for ε = 000. Which S with |S| = 6 have a remainder with that degree
sequence (six 0, six 1, six 2)? The six isolated vertices must be three pairs without edges
to F and without blocks among them: {R′_0, R′_1, R′_2}, giving S = V(Z_000), or {A_0, A_1, A_2}, giving S = all
routes, where M[S] has no edge and contributes 0. So the class count is 1.
(b) Degrees from the construction: a 3, b 4, s 5, r 6, f 2; in G₉ − f the vertices r, r′ have degree 5.
M has the triangles ARB, ASB (both contain AB) and the 4-cycle ARBS (Q-even). Remainders:
V ∖ P_{ARB} = {f, s, s′} with the single edge ss′; V ∖ P_{ASB} = {f, r, r′} with fr, fr′, rr′. Sections: ARB is
positive in G₉ and negative in K, ASB the reverse; a positive triangle has section graphs with
3, 1, 1, 1 edges and a negative one with 2, 2, 2, 0.
(c) The first sentence as in (a): decorations send no matching block to another part of the
necklace ((g2) and C1.8(ii)), so a cycle of M through A_0 runs through the skeleton. Deleting
P_{Z_ε} removes every A_v and one route pair per gadget; the remaining route pair keeps its
decoration, the decoration of the deleted route pair and those of the A_v fall off; there are
no edges between these pieces. For a connected T, hom(T, ·) is additive over disjoint unions,
so hom(T, G − P_{Z_ε}) = c_T + Σ_v ε_v Δ_v(T) with Δ_v(T) := hom(T, Θ_v^1) − hom(T, Θ_v^0). Suppose Δ_v ≠ 0 (as a function of
T) for every v. Choose finitely many trees T_1, …, T_r such that every vector Δ_v|_{T_1..T_r} ∈ ℤ^r is non-zero
and a linear form φ on ℝ^r with φ(Δ_v) ≠ 0 for all v. Then ε* := 1_{{v : φ(Δ_v) < 0}} is the unique minimiser of
ε ↦ φ(Σ_v ε_vΔ_v) on {0,1}^g. The class 𝔟 of graphs Y of order n − 4g with hom(T_i, Y) = hom(T_i, G − P_{Z_{ε*}}) for
i ≤ r is twist-blind (C2.4(c)(3)) and contains G − P_{Z_ε} only for ε = ε*. This contradicts C2.5(a). Hence
some Δ_v = 0. Forests are determined by their tree homomorphism counts (colour refinement
identifies forests; standard, cited from memory, **UNVERIFIED**). ∎

Reading. On decorated necklaces a winding hypomorph now needs, simultaneously: two gadgets
balanced for the lattice gas (C1.12(b); in ℤ[t, s, λ] by C2.2) **and** one complement-symmetric
gadget. The two conditions are of different kinds: balance compares the rooted functions
(n, s, b) of the two routes; complement symmetry compares the unrooted graphs
D_R ⊔ B_{R′} and D_{R′} ⊔ B_R. If all four pieces are trees of which D_R, D_{R′} have different orders, the
second never holds (the component orders {|D_R|, |D_{R′}| + 2} and {|D_{R′}|, |D_R| + 2} differ); for forests with
D_R ≅ D_{R′} =: D it says that D with a pair attached along N_R is isomorphic to D with a pair attached
along N_{R′}. Outside forests only fractional isomorphism is required, which does not see
components. Under H1 the two attachments are not exchanged by an automorphism of D. I do not know whether both conditions can hold together
with H1; this replaces O1.1 by a narrower question (O2.2 below).

#### C2.7 (chains of blind sets; what a pair card adds and what it does not)

Call a τ-invariant set U **blind** (for G, K = G^Q) if K[U] ≅ G[U]. For τ-invariant U ⊆ U′ say that U is
*twist-unique in U′* if for J ∈ {G, K} every τ-invariant W ⊆ U′ with J[W] ≅ G[U] equals U.

**Claim.** Let K = G^Q be hypomorphic to G.
- (a) V is "blind for counting": every statement of C2.3–C2.5 holds for (G, K). If U′ is blind (or
  U′ = V) and U ⊊ U′ is non-empty and twist-unique in U′, then U is blind.
- (b) (Chain theorem.) There is **no** chain V = U_0 ⊋ U_1 ⊋ ⋯ ⊋ U_r (r ≥ 0) of τ-invariant sets, each U_{a+1}
  twist-unique in U_a, together with a chordless Q-odd cycle Z of M[U_r] whose remainder U_r ∖ P_Z is
  twist-unique in U_r (or empty).
- (c) Pair cards. Let K − u_i ≅ G − u_i by φ and w := φ(u′_i). Then K − P_i ≅ G − u_i − w. If w = u′_i (the widow
  is pinned) then V ∖ P_i is blind and (b) may start from U_0 = V ∖ P_i. In general, for classes 𝔞, 𝔟
  that are twist-blind among the τ-invariant subsets of V ∖ P_i, with the sums of C2.4 taken in
  Y − P_i:

      ii_K − ii_G ≡ ½·( |𝒳(G − u_i − w)| − |𝒳(G − P_i)| )  (mod 2),

  where 𝒳(Y) is the set of partitions of C2.4 for the graph Y.

**Proof.** (a) The first sentence is C2.1. For blind U′ the graphs G[U′], K[U′] are isomorphic, so all
counts of C2.1 agree for them, both carry τ, and K[U′] is the twist of G[U′] by Q ∩ E(M[U′]);
`kelly_fixed_point_localization` (checked) for this pair, or C2.3(b), gives K[U] ≅ G[U].
(b) By (a) and induction every U_a is blind. C2.5(c), (d) in U_r contradict the twist-uniqueness of
U_r ∖ P_Z (for an empty remainder: C2.5(c) with U = ∅ applied to the isomorphic pair G[U_r], K[U_r]).
(c) φ maps K − u_i − u′_i onto G − u_i − w. For w = u′_i this is blindness of V ∖ P_i. In general apply C2.4(a)
to the τ-symmetric graphs G − P_i and K − P_i separately: ½|𝒳(Y − P_i)| ≡ i_Y + ii_Y, with i_G = i_K by
twist-blindness, and |𝒳(K − P_i)| = |𝒳(G − u_i − w)|. ∎

Remarks.
- (b) with r = 0 is C2.5(c). (b) against FPD (t5 §4): FPD needs, for a generating set of cycles,
  twist-unique sets containing them **and** orbit-rigidity; (b) needs one chordless Q-odd cycle
  and uniqueness on both sides of it, no rigidity. Neither contains the other.
- (c) locates where the pair cards enter and why parity alone does not reach them. τ exchanges
  the cards at u_i and u′_i, so a τ-parity count on the deck sees only the cards at F (in G₉ these
  are blind). A pair card enters through the single unknown w = φ(u′_i), and the right side of
  (c) is the difference of one canonical function of the card G − u_i at the two vertices w
  and u′_i. This is the two-hole quantity of `deep/two_hole_ejection`; I get nothing new on it.
- Hubs (O1.3). If every Q-odd cycle passes through i, normalise Q ⊆ δ_M(i); then K − P_i = G − P_i and
  K[U_Z] = G[U_Z] for every Q-odd Z. C2.5(c) then says: for every chordless Q-odd Z there is a
  τ-invariant W ≠ U_Z with G[W] ≅ G[U_Z], or one containing P_i with K[W] ≅ G[U_Z]. A hub does not remove
  the twin; it only makes one side of it literal.

#### C2.8 (the twin condition in walk names: the hitting series of a lifted cycle)

For a graph Y with adjacency matrix A put N := (I − xA)^{−1} over ℚ[[x]], ω := N·1 (ω_v is the generating
function of the walks from v), W(Y; x) := 1ᵀN1. For P ⊆ V(Y) let H_P(x) := W(Y; x) − W(Y − P; x), the generating
function of the walks of Y that meet P.

**Claim.**
- (a) H_P = ω_Pᵀ (N_PP)^{−1} ω_P, where ω_P and N_PP are the restrictions to P. (For P = {v}: ω_v²/N_vv.)
- (b) If τ ∈ Aut(Y) is an involution and P = P_S for a set S of pairs: H_{P_S} = 2·w_Sᵀ (N⁺_SS)^{−1} w_S, where w_j := ω_{u_j}
  is the walk series of the pair j and N⁺ := (I − xA⁺)^{−1} for the symmetric quotient A⁺ := A|_{Fix(τ)} in the
  orthonormal basis e_f, (e_{u_j} + e_{u′_j})/√2 (entries between pairs: 0, 1, 2 for empty, matching,
  complete blocks; ι_j on the diagonal). In particular H_{P_S} is the same for G and for every G^Q.
- (c) (CT-W) Let K = G^Q be hypomorphic to G, Q not a cut, ℓ the Q-girth. For every k and every
  h ∈ ℚ[[x]] the number of Q-odd ℓ-cycles Z of M with κ(Z) = k and H_{P_Z} = h is even.
- (d) Under H1 the series w_j, j ∈ I, are pairwise distinct.

**Proof.** (a) Write R := V ∖ P and M := I − xA in blocks. The inverse of the block M_RR = I − xA_RR is the
Schur complement of N = M^{−1}: (M_RR)^{−1} = N_RR − N_RP (N_PP)^{−1} N_PR (N_PP = I + O(x) is invertible). So W(Y − P) =
1_RᵀN_RR1_R − aᵀ(N_PP)^{−1}a with a := N_PR1_R = ω_P − N_PP1_P. Now 1_RᵀN_RR1_R = W(Y) − 2·1_Pᵀa − 1_PᵀN_PP1_P and
aᵀ(N_PP)^{−1}a = ω_Pᵀ(N_PP)^{−1}ω_P − 2·1_Pᵀω_P + 1_PᵀN_PP1_P; adding up, all terms except W(Y) − ω_Pᵀ(N_PP)^{−1}ω_P cancel.
(b) N commutes with τ, so N_PP commutes with the restriction of τ to P and is block diagonal for
the decomposition into τ-symmetric and τ-antisymmetric vectors on P; ω is τ-invariant, so ω_P =
√2·Σ_{j∈S} w_j·(e_{u_j} + e_{u′_j})/√2 lies in the symmetric part, where N_PP acts as N⁺_SS. A⁺ does not see the
signature, and the walk series are twist-blind (path counts; t4 §3.1).
(c) The class 𝔟 of graphs B of order n − 2ℓ with W(B; x) = W(G; x) − h is cut out by the path counts
hom(P_m, ·), m ≥ 1, so it is twist-blind (C2.4(c)(3)), and G − P_Z ∈ 𝔟 iff H_{P_Z} = h. Apply C2.5(a).
(d) If w_j = w_{j′} then every walk vector A^m1 agrees on the two pairs, and so do the degrees (the
coefficient of x), hence every degree-class indicator: no element of 𝒲 + 𝒟 separates j from j′,
against H1 unless j = j′. ∎

Remarks.
- (c) is the form of C2.5 closest to the hypotheses of ML: the tag of a cycle is a function of
  the walk names w_j of its pairs (pairwise distinct under H1, (d)) and of the unsigned two-point
  functions N⁺ among them, and it has no size budget. Class statement (WS): *if for every
  non-cut Q some Q-odd ℓ-cycle has a hitting series that no other Q-odd ℓ-cycle with the same κ
  has, no non-cut G^Q is a hypomorph.* The same with hom(T, G − P_Z) for all trees T in place of the
  path counts, and inside G − f for f ∈ F under alignment (C2.5(d)).
- For one vertex, (a) is the first-passage formula behind the checked
  `found_orbit_deletion_separation` (isomorphic deletions are cospectral, so N_vv agrees, so
  ω_v agrees). For a set of ℓ pairs the two scalar equations "H equal" and "det N⁺_SS equal" do not
  determine the ℓ names; and the determinant is not available here at all, because closed
  walks of length ≥ ℓ are not twist-blind. This is the exact place where a proof of ML from
  C2.5 would need a new input: **a twin Z_1 of Z_0 satisfies w_{Z_1}ᵀ(N⁺_{Z_1Z_1})^{−1}w_{Z_1} = w_{Z_0}ᵀ(N⁺_{Z_0Z_0})^{−1}w_{Z_0} and the
  analogous identities for all trees, with pairwise distinct names; nothing I have forbids it.**
- Hadamard pattern (t4 §6.4): PM⁺ and all two-point walk ties are blind there, and Theorem K sees
  it only if four naming gadgets fit into n − 5 vertices. C2.2(d) excludes a hypomorph as soon
  as one Q-odd 4-cycle is the only one with its degree sum, and (c) as soon as one is the only
  one with its hitting series; neither has a budget. The walk tie that is blind on the signature
  is used here only as a tag for the position of the cycle; the sign is read by the sections.
- First coefficients: H_{P_Z} = 2ℓ + x·(4d(Z) − 2e(G[P_Z])) + O(x²) with e(G[P_Z]) = 2ℓ + 4κ(Z) + ι(Z), ι(Z) the number of
  inner edges on Z. So already the tag of (c) refines (κ, d(Z)) by ι(Z).

#### Where the sitting was blocked, and the three sub-routes

After C2.6 the position is: a hypomorph G^Q with Q not a cut needs, for every chordless Q-odd
cycle, a second τ-invariant set whose induced graph is isomorphic to the remainder of the
cycle (C2.5(c)), and for the shortest ones a complement twin in every twist-blind class
(C2.5(a)). ML would follow from a statement that H1 forbids this for one cycle. Three ways on:

- **(α) Twist-uniqueness from H1.** Show that under H1 (and alignment) some chordless Q-odd cycle
  has a twist-unique remainder. H1 names the orbits by walk and degree data **in G**; the
  remainder G − P_Z is an uncoloured graph in which these names are not visible. A coloured
  version of C2.1 (types with the names of G) would finish at once, and is not available: the
  weight of a part would be a product of rooted tree counts in G, which crosses the parts.
  This is the same wall as "no card inherits H1" (t4 §5). Not pursued further than C2.5(b).
- **(β) Reach the pair cards.** **Pursued: C2.7.** Result: chains of blind sets (b), and the exact
  place of the widow (c). No new information on w = φ(u′_i).
- **(γ) Exactness.** Replace the parity by a signed identity for sections with a remainder
  tag. The count is |𝒳| = 4·(free orbits) + 2·i + 2·ii under ⟨swap, τ⟩; every count I can form has
  this shape, so only ii mod 2 is visible. Larger 2-groups (several couples of equal parts)
  give parities of configurations of several disjoint section sets, again mod 2. An exact
  evaluation of Σ λ^{e(W_1)}μ^{e(W_2)}·hom(T, Y[W_3]) over partitions fails because for W_3 with single
  vertices of pairs the tree count is not twist-blind (a path between two singles reads a
  sign). Not pursued.

Verdict for the line. The Gauss-sum family of Sitting 1 was one layer (single sets, budget
n − 1). The order-n layer (C2.1) gives two things the first layer could not: degree-weighted
identities with no budget (C2.2) and a parity theorem about sections with the whole remainder
as tag (C2.4, C2.5). Both separate G₃₀ and G₉ at the lowest grade. Neither is a proof of ML:
what survives is exactly a configuration of **complement twins**, and on necklaces a gadget
that is complement-symmetric while two gadgets are balanced.

#### Open after Sitting 2

- **O2.1 (the residual of this line).** Let G satisfy H1 and let G^Q be an aligned hypomorph, Q not
  a cut. By C2.5 every chordless Q-odd cycle Z has a τ-invariant W ≠ U_Z with J[W] ≅ G[U_Z], and every
  shortest one has a complement twin in every twist-blind class. Either derive a contradiction
  with H1 for one cycle, or exhibit an H1 graph and a non-cut Q in which every shortest Q-odd
  cycle has a complement twin with fractionally isomorphic remainder. The second would not be a
  counterexample to ML; it would say that C2.5 cannot close ML alone. G₉ − f is such a
  configuration without H1. Concrete first test (C2.8): can two Q-odd ℓ-cycles of an H1 graph
  have the same hitting series H_{P_Z}, and the same hom(T, G − P_Z) for all trees T?
- **O2.2 (replaces O1.1).** On a decorated necklace: can one gadget be complement-symmetric
  (C2.6(c)) with routes not exchanged by an isomorphism, while two gadgets are balanced in
  ℤ[t, s, λ] (C1.12(b), C2.2), under H1? For forest decorations hanging at one vertex p this asks for
  a tree D and non-similar p, p′ with (D plus two leaves at p) ≅ (D plus two leaves at p′) and
  equal degree-weighted lattice gas of the two rooted decorations.
- **O2.3 (signs).** Is there a signed form of C2.5(a): Σ σ(Z) = 0 over the Q-odd ℓ-cycles with given κ
  and given twist-blind class of G − P_Z? Kelly's lemma gives this for tags of bounded size
  (Theorem K), C2.2(d) for the degree sum, C2.5(a) only the parity. In G₉ − f it holds (+1 − 1).
  A positive answer for remainder tags would be NK (t4 §9) with tags read off the remainder.
- **O2.4 (degree-labelled counts).** Is the joint distribution of (type of G[W], multiset of the
  G-degrees of the vertices of W) deck-determined for |W| ≤ n − 2? C2.2 gives the degree **sum**. For
  |W| = 2 it holds: with a_d, b_d the numbers of vertices of degree d in G − v counted in G and in the
  card, the numbers x_d of neighbours of v of degree d satisfy x_d − x_{d+1} = a_d − b_d. For larger W I
  have no argument and no source. With it, C2.2(d) would hold for the degree multiset of Z.
- **Class statements that could become children of a reduction** (each a sufficient condition for
  "no non-cut G^Q is a hypomorph"): (DS) for every non-cut Q some Q-odd ℓ-cycle is the only one
  with its pair (κ, d(Z)) (C2.2(d)); (CTU) for every non-cut Q some chordless Q-odd cycle has a
  twist-unique remainder (C2.5(c)); the chain form C2.7(b). I did not test whether they are
  non-empty inside the residual; G₉ lies in (DS) and (CTU) for its Q = {AB}.
- O1.2, O1.3, O1.4 are unchanged (for O1.3 see the last remark of C2.7).

#### Lean cost

- **C2.1 for r = 2 and r = 3** is the reusable piece and the cheapest: the checked
  `conj_kelly_ulam__disconnected__kelly_induced_count`, a sum over pairs or triples of
  `Finset (Fin n)`, split by `W₁ ∪ W₂ ∪ W₃ = Finset.univ`. The constants c(·; Θ) need not be named if
  the checked count is first put in the form "Σ over the m-subsets U of f(G.induce U) is
  deck-determined for isomorphism-invariant f and m < n". Medium. A statement in the style of
  `Recon.Statements`: for hypomorphic G, H on `Fin n`, n ≥ 3, and graphs A, B, the numbers of W with
  `Nonempty (G.induce W ≃g A)` and `Nonempty (G.induce Wᶜ ≃g B)` agree. Suggested for program `kelly`.
- C2.2(a), (b): low after C2.1 (`SimpleGraph.sum_degrees_eq_twice_card_edges` on the three induced
  graphs). (c), (d) need the expansion C1.14(c): high.
- C2.3, C2.4(a): `Equiv.Perm.card_fixedPoints_modEq` (Mathlib/GroupTheory/Perm/Cycle/Type.lean) with
  p = 2, as for the checked `kelly_fixed_point_parity`; two commuting involutions on a `Finset` of
  triples, one of them free. Medium. C2.4(b), (c) need the pair structure and the twist as in the
  checked `found_matching_twist_*` statements; (c)(3) needs Lemma X: high.
- C2.5(c) needs only m = L + κ(Z): "exactly one class c/± has all cycle edges present iff σ_Y(Z) = +1".
  C2.5(a) can avoid polynomials: downward induction on κ from the congruences Σ_Z C(ℓ, ℓ + κ(Z) − m) ≡ 0
  (`Nat.choose_zero_right`). Medium–high because of the bookkeeping of sections.
- C2.6 is paper calibration only. C2.8(a) is a Schur-complement identity over power series
  (`Matrix.fromBlocks`, `Matrix.inv_fromBlocks`-style lemmas, or coefficientwise as a first-passage
  count of walks): medium; (c) inherits the cost of C2.5(a).

#### Where this could break

- C2.1: none that I see; it is Kocay's argument. The point to check in Lean is that the number
  of tuples with union U depends only on the isomorphism type of G[U].
- C2.2(d) rests on the refereed C1.14(c).
- C2.4: twist-blindness is required for **all** τ-invariant sets of the two orders involved,
  including sets with fixed vertices; (c)(3) rests on Lemma X of t4 (paper). The claim is a
  parity; no statement about signs follows from it (O2.3).
- C2.5(a) uses that ℓ is the Q-girth of M, so that an ℓ-set S with a Q-odd cycle has M[S] equal to
  that cycle. For longer cycles only (c) is claimed, and chordlessness in M is needed there:
  with a chord the difference of the two enumerators need not be odd.
- C2.5(c) uses the checked localisation to make the class of G[U] twist-blind; if "twist-unique"
  is read for G only (not for J = K), the argument fails.
- C2.6(c) uses that decorations are private (C1.8(ii)); a decoration shared by two routes does
  not fall off as a separate piece.
- What breaks elsewhere. Tournaments: the automorphism group of a tournament has odd order, so
  there is no τ and C2.3–C2.7 are empty; C2.1 is formal and holds for Stockmeyer's pairs without
  separating them. 3-uniform hypergraphs: C2.1 is formal; the section calculus of C2.4(b) uses
  that K and G differ by exchanging the two perfect matchings between two pairs, so that a
  section sees a signature on a graph M and a cycle of M has one sign; a triple edge carries no
  such sign (t4 §10). Infinite graphs: no counts.

#### Sources

- Kelly 1957 (Pacific J. Math. 7), induced-count form: the checked
  `conj_kelly_ulam__disconnected__kelly_induced_count`.
- Kocay's lemma on covers: W. L. Kocay, *On reconstructing spanning subgraphs*, Ars Combin. 11
  (1981); Bondy, *A graph reconstructor's manual* (1991). As summarised in
  `notes/literature/groups_and_harmonic.md`; primary sources not re-read: **UNVERIFIED**. C2.1 is
  derived here in full and does not depend on them.
- Fixed points of an involution mod 2: Mathlib `Equiv.Perm.card_fixedPoints_modEq`; the checked
  `kelly_fixed_point_parity`, `kelly_fixed_point_localization`.
- Lemma X, Theorem K, PM⁺⁺, NK: t4 §6, §9 (paper). FPK, FPK-U, FPD: t5 §4 (paper; two parts checked).
- Tree homomorphism counts and fractional isomorphism: Dvořák, J. Graph Theory 64 (2010); Dell,
  Grohe and Rattan, ICALP 2018. From memory, **UNVERIFIED**; used to name a class, not in a proof.
- Colour refinement identifies forests: Immerman and Lander 1990. From memory, **UNVERIFIED**; used
  only in the last sentence of C2.6(c).
- Pseudosimilar vertices in trees: Kirkpatrick, Klawe and Corneil, J. Combin. Theory Ser. B 34
  (1983). From memory, **UNVERIFIED**; used only as a warning in C2.5.
- G₉: `deep/marking_survives/notebook.md` (Construction G₉ and its hand verification).
- Walks of a vertex-deleted graph, ω_v²/N_vv: usually attributed to Godsil and McKay (1981); from
  memory, **UNVERIFIED**. C2.8(a) is derived here for arbitrary P and does not depend on it.

### Sitting 3

Paper only; nothing here is checked and no claim is a result. No graph was enumerated, sampled or
counted by machine. One explicit graph (G₁₆, C3.1) is built and verified by hand; it is a
counterexample to the lemma "H1 forbids complement twins" (route (A) of O2.1), **not** to ML.

**Outcome: progress; O2.1 is decided in direction (B).**
- C3.1: an H1 graph G₁₆ (n = 16) and a non-cut Q for which every Q-odd cycle is a shortest one and
  has a complement twin of opposite sign with **isomorphic** remainder (hence equal hitting
  series, equal tree counts, equal value of every invariant of the remainder). All refereed
  necessary conditions of this notebook that I could evaluate hold for (G₁₆, Q): C1.5(a), (b),
  C1.13(d), C2.2(d), C2.5(a)–(c), C2.8(c), and the closed-walk tie PM⁺. G₁₆^Q is nevertheless not a
  hypomorph: an 8-vertex Kelly count with a tag on two opposite cycle vertices differs by 16.
  So no argument from H1 and the conclusions of C2.5 alone can reach ML, and the answer to the
  first test of O2.1 is yes.
- Why (A) fails: the walk names of the two twin routes are created only by adjacency to pairs
  **of the cycle itself**; deleting P_Z deletes the names. The remainder is the wrong carrier.
- C3.2–C3.4: a deck invariant that keeps the adjacency between a section and the rest: the
  **half-deleted graphs** Y − sec_c(S). Their numbers per isomorphism class are deck-determined
  mod 2 for every class without an automorphism of order 2 (and for twist-blind classes), with
  no size budget; an orbit-preserving isomorphism between half-deleted graphs of G^Q and of G
  forces Q to be a cut; two class statements (HSU, RST) follow. C3.5: with two holes on a Q-odd
  cycle and a twist-blind class the parity separates G₁₆ from its twist at order n. Limits:
  parity only, vacuous for involution-free classes when M is disconnected, not evaluated on
  the residual.
- ML is not reached. No counterexample candidate is claimed.

Read before starting: this notebook in full; `notes/rounds/16.md`; `t4.md`, `t5.md`; `t2.md` §1, §5;
the verified lemmas of `deep/marking_survives` and `deep/spanning_counts`; the step record
(12 dead ends). Notation as in Sittings 1–2: V = F ⊔ ⋃_{i∈I} P_i, P_i = {u_i, u′_i}; M the matching graph with
signature σ, C the complete blocks, ι the inner edges; for S ⊆ I and c ∈ {±1}^S, sec_c(S) := {u_j^{c_j} : j ∈ S}
with u_j^+ = u_j, u_j^− = u′_j; π_U the partial swap on U ⊆ I, π_U G = G^{δ(U)} (checked
`found_matching_twist_normal_form`). deg(j), w_k(j) := (A^k1)_{u_j} are the degree and the number of
walks of length k of either vertex of P_j; they are the same in G and in every G^Q (t4 §3.1).
B denotes the antisymmetric quotient: B_{jk} = σ(jk) on matching blocks, 0 on complete and empty
blocks, B_{jj} = −ι_j; A acts as B on the vectors (e_{u_j} − e_{u′_j})/√2.

#### C3.1 (the graph G₁₆: twins with isomorphic remainders under H1; O2.1 goes to (B))

**Construction.** G₁₆ has 7 pairs A_0, A_1 (hubs), R_0, R′_0, R_1, R′_1 (routes), m (marker) and two fixed
vertices f, f′; n = 16.
- Matching blocks: A_h — X for h ∈ {0, 1} and every route X (M is K_{2,4} plus the isolated vertex m).
  Signs: σ(A_0X) = + for all X; σ(A_1X) = s(X) with s(R_0) = s(R_1) = +, s(R′_0) = s(R′_1) = −.
- Complete blocks: m — A_0, m — A_1, m — R_1. Inner edges: ι_{A_1} = 1, all other ι = 0.
- Fixed vertices: f ~ P_{R_0} ∪ P_{A_0} ∪ {f′}, f′ ~ P_{R′_0} ∪ P_{A_1} ∪ {f}.
- τ swaps u_j ↔ u′_j in all 7 pairs and fixes f, f′. Q := {A_1R_0, A_1R′_0}, K := G₁₆^Q.

**Claim.**
- (a) Degrees: R′_1: 2; R_0, R′_0: 3; R_1: 4; f, f′: 5; m: 6; A_0: 7; A_1: 8. H1 holds: τ is an involutive
  automorphism and 𝒰(G₁₆) = Fix(τ).
- (b) The cycles of M are the six 4-cycles Z_{XY} = (A_0, X, A_1, Y), X ≠ Y routes, with σ(Z_{XY}) = s(X)s(Y). Q is
  not a cut; the Q-girth is ℓ = 4; the Q-odd cycles are exactly the four Z_{XY} with X ∈ {R_0, R′_0},
  Y ∈ {R_1, R′_1}; all are chordless and have κ = 0. K ≇ G₁₆, and K ≅ the graph obtained from G₁₆ by
  re-pairing the bridges (f to P_{R′_0} ∪ P_{A_0}, f′ to P_{R_0} ∪ P_{A_1}).
- (c) (Twins.) For Y ∈ {R_1, R′_1}: σ(Z_{R_0Y}) = −σ(Z_{R′_0Y}), d(Z_{R_0Y}) = d(Z_{R′_0Y}), and
  G₁₆ − P_{Z_{R_0Y}} ≅ G₁₆ − P_{Z_{R′_0Y}}: both are K_{1,3} ⊔ 4K_1 for Y = R_1 and K_{1,3} ⊔ C_4 for Y = R′_1. Hence the
  twins agree in every invariant of the remainder: H_{P_Z}, hom(T, G − P_Z) for all trees T (and all
  graphs T), fractional isomorphism class, every twist-blind class.
- (d) (Everything refereed so far is blind.) For (G₁₆, Q): C1.5(a) and (b), C1.13(d), C2.2(d),
  C2.5(a), (b), (c) and C2.8(c) hold; (B_K^k)_{jj} = (B_G^k)_{jj} for all j ∈ I and k ≥ 0 (PM⁺); and for L = ℓ = 4
  the two sides of (SwP) of C2.4(b) are **equal**, not only congruent, for all classes 𝔞 and all
  twist-blind 𝔟.
- (e) (The datum that is violated.) Let H_8 be the 4-cycle p_0p_1p_2p_3 with a pendant path of 3 edges
  at p_1 and a pendant vertex at p_3 (8 vertices). Then hom(H_8, K) − hom(H_8, G₁₆) = 16. So K is not
  hypomorphic to G₁₆ (Kelly's lemma, 8 < 16).

**Proof.** (a) A vertex of a pair gets 1 from each matching block, 2 from each complete block, 1
from an inner edge and 1 from each adjacent fixed vertex. A_0: 4 + 2 + 1 = 7. A_1: 4 + 2 + 1 + 1 = 8.
R_0: 2 + 1 = 3 and R′_0: 2 + 1 = 3. R_1: 2 + 2 = 4. R′_1: 2. m: 2 + 2 + 2 = 6. f: 2 + 2 + 1 = 5 and f′: 5. τ preserves
both matchings of a matching block, complete blocks, inner edges and the neighbourhoods of f, f′
(unions of pairs and fixed vertices), so τ ∈ Aut(G₁₆). Walk vectors and degree-class indicators
are τ-invariant: 𝒰 ⊆ Fix(τ), and dim Fix(τ) = 9 (seven pair indicators, e_f, e_{f′}). The degree classes
give a 7-dimensional space 𝒟 containing five single orbit indicators, 1_{R_0} + 1_{R′_0} and e_f + e_{f′}. Second
walk numbers: w_2(f) = 2·3 + 2·7 + 5 = 25, w_2(f′) = 2·3 + 2·8 + 5 = 27, w_2(R_0) = w_2(R′_0) = 7 + 8 + 5 = 20 (one vertex of
each hub pair and one bridge). So A²1 ≡ −(e_f − e_{f′}) (mod 𝒟), and e_f − e_{f′} ∈ 𝒰. Third walk numbers:
w_3(R_0) − w_3(R′_0) = w_2(f) − w_2(f′) = −2 (the hub neighbours contribute equally, w_2 being τ-invariant). So
A³1 ≡ −(1_{R_0} − 1_{R′_0}) + c·(e_f − e_{f′}) (mod 𝒟), and 1_{R_0} − 1_{R′_0} ∈ 𝒰. Hence dim 𝒰 = 9 and 𝒰 = Fix(τ).
(b) In K_{2,4} every cycle alternates between the two hubs and two routes, so it is some Z_{XY}; its
sign is σ(A_0X)σ(A_0Y)s(X)s(Y) = s(X)s(Y). Z_{XY} contains exactly one edge of Q iff exactly one of X, Y lies
in {R_0, R′_0}. So Q meets a cycle oddly and is not a cut, ℓ = 4, and the Q-odd cycles are the four
listed. M has no edge between the hubs or between two routes: M[V(Z_{XY})] = Z_{XY}. All complete blocks
contain m, which is on no cycle: κ = 0. K ≇ G₁₆ by Prop ISO (H1 and Q not a cut; checked
`found_matching_twist_iso_cut`), and also by (e). Exchanging the names of the pairs R_0 and R′_0 in K
turns the A_1-signs (−, +, +, −) of σ^Q back into s and re-pairs the bridges as stated.
(c) s(R_0) = −s(R′_0) gives the signs; d(Z_{XY}) = 7 + 8 + deg X + deg Y with deg R_0 = deg R′_0. Deleting the two hubs
and the routes X, Y leaves the other routes X′, Y′, the pair m and f, f′. The route X′ keeps only its
bridge; the bridges are adjacent; so f, f′ and P_{X′} span a star K_{1,3} whose centre is the bridge of
X′. If Y = R_1, then m and R′_1 have lost all neighbours: 4K_1. If Y = R′_1, then P_m ∪ P_{R_1} spans K_{2,2} = C_4
(complete block, no inner edges). The isomorphism between the two remainders exchanges f with
f′ and P_{R_0} with P_{R′_0} and is the identity elsewhere. The rest of (c) follows, since
H_{P_Z} = W(G) − W(G − P_Z).
(d) Write Σ′ for sums over the four Q-odd cycles; σ(Z_{XY}) = s(X)s(Y), Σ_{X∈{R_0,R′_0}} s(X) = 0 = Σ_{Y∈{R_1,R′_1}} s(Y), and
e_C(Z) = κ(Z) = 0. C1.5(a): for a hub the sum is (Σ_X s(X))(Σ_Y s(Y)) = 0; for a route X it is s(X)Σ_Y s(Y) = 0,
likewise for Y; m is on no cycle. C1.5(b): a(f, Z_{XY}) = 1 + [X = R_0] does not depend on Y, so the sum has
the factor Σ_Y s(Y) = 0; the same for f′. C1.13(d): M − X contains the two Q-odd cycles through the
other X′, of opposite signs; the same for M − Y and for M − m (all four); M minus a hub has no
cycle. C2.2(d): d = 22 for Y = R_1 and d = 20 for Y = R′_1, each class is one twin pair, sum 0. C2.5(a), (b),
C2.8(c): by (c) the cycles fall into the twin pairs {Z_{R_0Y}, Z_{R′_0Y}}, on which κ and every invariant of
the remainder agree. C2.5(c): the chordless Q-odd cycles are the four cycles, and U_{Z′} for the
twin Z′ is a τ-invariant set ≠ U_Z with G[U_{Z′}] ≅ G[U_Z]. PM⁺: B_K = P_0B_GP_0ᵀ for the transposition P_0 = (R_0 R′_0) of I
(it exchanges the two entries of row A_1 that Q negates). Let P_1 = (R_0 R′_0)(R_1 R′_1) and E = diag(−1 at A_1,
+1 elsewhere). P_1B_GP_1ᵀ has the entries −s(X) in row and column A_1 and is otherwise B_G; conjugation by E
negates exactly these entries (the diagonal entry −ι_{A_1} is kept). So EP_1 commutes with B_G and
maps e_{R_0} to e_{R′_0}: (B_G^k)_{R_0R_0} = (B_G^k)_{R′_0R′_0}, and (B_K^k)_{jj} = (B_G^k)_{P_0j,P_0j} = (B_G^k)_{jj} for every j. (SwP) at L = 4: a 4-set
S for which Q ∩ E(M[S]) is not a cut of M[S] is V(Z) for a Q-odd Z (C2.5, proof of (a)); for it
K[U_S] = G[U_S] (both edges of Q contain A_1 ∈ S), and the sections Y_c[S] are the graphs C_4 − D with D ⊆ E(Z),
(−1)^{|D|} = σ_Y(Z). A twin pair contributes to ii_Y, for Y = G and for Y = K alike, the number of **all**
D ⊆ E(C_4) with C_4 − D ∈ 𝔞 if the common remainder type lies in 𝔟, and 0 otherwise. The other S contribute
equally by C2.4(b).
(e) hom(H_8, Y) = Σ_{x,y∈V} w_3(x)·deg(y)·((A_Y²)_{xy})² (x, y the images of p_1, p_3; the pendant path contributes
w_3(x), the pendant vertex deg(y), and p_0, p_2 are two common neighbours) = tr(ΛA_Y²ΔA_Y²) with Λ = diag(w_3),
Δ = diag(deg). All four matrices commute with τ, so the trace is the sum of the traces on Fix(τ)
and on the antisymmetric vectors. On Fix(τ), A_G and A_K agree. On the antisymmetric vectors the
trace is Σ_{j,k∈I} w_3(j)·deg(k)·((B_Y²)_{jk})². With B_K = P_0B_GP_0ᵀ and deg∘P_0 = deg:

    hom(H_8, K) − hom(H_8, G₁₆) = Σ_{j,k} (w_3(P_0j) − w_3(j))·deg(k)·((B_G²)_{jk})²
                              = (w_3(R′_0) − w_3(R_0)) · Σ_k deg(k)·[((B_G²)_{R_0k})² − ((B_G²)_{R′_0k})²].

For a route X: (B_G²)_{Xk} = B_{A_0k} + s(X)B_{A_1k}, which is 1 + s(X)s(Y′) for a route k = Y′, −s(X) for k = A_1, and 0 for
k ∈ {A_0, m}. The bracket is (1 + s(Y′))² − (1 − s(Y′))² = 4s(Y′) for k = Y′ and 1 − 1 = 0 for k = A_1. So the sum over k
is 4(deg R_0 − deg R′_0 + deg R_1 − deg R′_1) = 4·(3 − 3 + 4 − 2) = 8, and with w_3(R′_0) − w_3(R_0) = 2 the difference is 16.
hom(H, ·) is deck-determined for |V(H)| < n (Kelly's lemma applied to the quotients of H). ∎

Remarks.
- **Why route (A) of O2.1 fails.** w_1 and w_2 do not separate R_0 from R′_0; the first walk that does
  runs route → bridge → hub. The name of a twin route exists only through pairs of the cycle
  Z, and G − P_Z does not contain them. H1 is a statement about G; the conclusions of C2.5 are
  statements about remainders; G₁₆ satisfies both. So "transport the names into G − P_Z" is not
  possible in general, for hitting series, tree counts, or any other invariant of the
  remainder, and the signed form O2.3 with remainder tags holds here as well (+1 − 1 in each
  class) without excluding anything.
- **Anatomy of a visible tag.** For a function t on the Q-odd cycles, Σ′σ(Z)t(Z) = t(R_0, R_1) − t(R_0, R′_1) −
  t(R′_0, R_1) + t(R′_0, R′_1), a mixed second difference. It vanishes for every t of the form t_1(X) + t_2(Y). All
  tags used in (d) are of this form (remainder types depend on Y only, a(f, ·) on X only, d is
  a sum). The count in (e) uses t = w_3(X)·deg(Y), a product of a name of X and a name of Y **in G**: this
  is Theorem K (t4 §6.2) with two tags, at budget 8 ≤ n − 1, i.e. an NK-type tag (t4 §9), not a
  remainder tag.
- **What the example does not show.** Its names are cheap (a pendant path of 3 edges and one
  pendant vertex), so Theorem K sees it. A configuration of this shape in which the names of
  the X-routes and of the Y-routes together cost more than n − 1 − ℓ vertices would be invisible
  to Theorem K and to everything in (d); I did not find one by hand and I did not find an
  argument against one (O3.1). u_m and u′_m are twins; where twin pairs are excluded the marker
  has to be replaced, which I did not do.

#### C3.2 (half-deleted sections: a cover parity that keeps the adjacency to the remainder)

C2.4 counts partitions (sec_c(S), sec_{−c}(S), U_S); it remembers Y[sec_c(S)] and Y[U_S] but not the edges between
them, and in G₁₆ exactly those edges carry the names. Replace the partition by a **cover**.
Setting: Y a graph on V, n ≥ 3, with an involutive automorphism τ and I ≠ ∅ (between two pairs the
edges form the empty graph, one of the two perfect matchings, or K_{2,2}, as τ-invariance forces).
Let 1 ≤ L ≤ |I| and let 𝔠 be a class of graphs of order n − L closed under isomorphism. Put

    𝒳_Y := {(U_1, U_2) : U_1 ∪ U_2 = V, Y[U_1] ∈ 𝔠, Y[U_2] ∈ 𝔠},
    i_Y  := |{ {U_1, U_2} : (U_1, U_2) ∈ 𝒳_Y, τU_1 = U_1, τU_2 = U_2 }|,
    h_Y  := |{ (S, {c, −c}) : S ⊆ I, |S| = L, c ∈ {±1}^S, Y − sec_c(S) ∈ 𝔠 }|.

Y − sec_c(S) is a **half-deleted graph**: one vertex of each pair of S is deleted, everything else
is kept. (Y − sec_{−c}(S) = τ(Y − sec_c(S)), so the condition depends only on {c, −c}.)

**Claim.**
- (a) |𝒳_Y| is deck-determined.
- (b) ½|𝒳_Y| ≡ i_Y + h_Y (mod 2).
- (c) If G, K are hypomorphic, τ ∈ Aut(G) ∩ Aut(K), and G[U] ∈ 𝔠 ⟺ K[U] ∈ 𝔠 for every τ-invariant U of order n − L
  (𝔠 twist-blind; for K = G^Q the classes (1)–(3), (5) of C2.4(c)), then h_G ≡ h_K (mod 2).
- (d) If no graph in 𝔠 has an automorphism of order 2, then i_Y = 0 and h_Y ≡ ½|𝒳_Y| (mod 2). So for every
  graph X of order n − L without an automorphism of order 2, the parity of the number of
  (S, {c, −c}) with Y − sec_c(S) ≅ X is a deck invariant: it is the same for any two hypomorphic graphs
  that each have an involutive automorphism with at least L pairs (not necessarily the same
  one). No twist-blindness is needed.
- (e) (Limit.) If I = I_1 ⊔ I_2 with I_1, I_2 ≠ ∅ and no matching block between I_1 and I_2, then h_Y is even for
  every 𝔠 as in (d).

**Proof.** (a) For a graph Z let c(Z) be the number of pairs (U_1, U_2) of (n − L)-subsets of V(Z) with
U_1 ∪ U_2 = V(Z) and Z[U_a] ∈ 𝔠; it depends only on the isomorphism type of Z, and |𝒳_Y| = c(Y). Let s be the
number of (n − L)-subsets U of V with Y[U] ∈ 𝔠. Sorting all pairs by their union: s² = Σ_{U⊆V} c(Y[U]). By
Kelly's induced count (n − L < n) s is deck-determined, and so is Σ_{|U|=m} c(Y[U]) for every m < n. Hence
c(Y) = s² − Σ_{U≠V} c(Y[U]) is deck-determined. (Kocay's argument, as in C2.1.)
(b) swap: (U_1, U_2) ↦ (U_2, U_1) and τ: (U_1, U_2) ↦ (τU_1, τU_2) are commuting involutions of 𝒳_Y. swap has no fixed
point: U_1 = U_2 would give |U_1| = n, but L ≥ 1. So ½|𝒳_Y| is the number of swap-orbits, τ acts on them,
and their number is congruent mod 2 to the number of τ-fixed swap-orbits. A swap-orbit is
τ-fixed iff (τU_1, τU_2) = (U_1, U_2), counted by i_Y, or τU_1 = U_2 (not both, as U_1 ≠ U_2). In the second case put
D := V ∖ U_1. Then D ∩ τD = V ∖ (U_1 ∪ τU_1) = ∅, so D has no fixed vertex and at most one vertex of each pair:
D = sec_c(S) with |S| = |D| = L, V ∖ U_2 = sec_{−c}(S), and the swap-orbit is given by (S, {c, −c}). Conversely every
(S, {c, −c}) with Y − sec_c(S) ∈ 𝔠 gives such an orbit. These are counted by h_Y.
(c) By (a), (b): i_G + h_G ≡ i_K + h_K, and i_G = i_K because the conditions in i_Y are the same for G and K.
(d) A τ-invariant U with |U| = n − L ≥ |F| + |I| > |F| contains a pair, so τ restricts to an automorphism
of order 2 of Y[U], and Y[U] ∉ 𝔠. Hence i_Y = 0. The rest is (a), (b), applied to each graph with its
own involution.
(e) π := π_{I_1} is an automorphism of Y (it preserves every block inside I_1, inside I_2, complete or
empty blocks between them, and the neighbourhoods of fixed vertices). If S ⊆ I_2, then Y − sec_c(S)
contains P_{I_1} and is π-invariant, so it has an automorphism of order 2 and is not in 𝔠; likewise
for S ⊆ I_1 with π_{I_2}. If S meets both, let c* be c with the signs on S ∩ I_1 reversed; then
π(Y − sec_c(S)) = Y − sec_{c*}(S), {c*, −c*} ≠ {c, −c}, and (c*)* = c: the classes counted by h_Y come in pairs. ∎

Remarks.
- Checks by hand. L = 1: h_Y is the number of pairs j with Y − u_j ∈ 𝔠; for 𝔠 as in (d) the number of
  cards in 𝔠 is k = 2h_Y (no card Y − f qualifies), |𝒳_Y| = k(k − 1), and h_Y(2h_Y − 1) ≡ h_Y. The path 1—2—3—4—5 with
  its reflection (F = {3}, two pairs), L = 2, 𝔠 = {P_3}: 𝒳 = {({1,2,3}, {3,4,5}), ({3,4,5}, {1,2,3})}, so ½|𝒳| = 1; i = 0
  (the only τ-invariant 3-set inducing P_3 is {2,3,4}); h = 1 (delete {1, 2} or {4, 5}; deleting {1, 4}
  leaves an edge and a vertex). 1 ≡ 0 + 1.
- What (d) adds to C2.4. In C2.4 the remainder class 𝔟 must be twist-blind, and a remainder
  always has the involution τ. Here the tag of (S, c) is the isomorphism class of a graph on
  n − L vertices that contains the remainder, the opposite section **and all edges between
  them**, and any class without involutions may be used. A half-deleted graph can be
  asymmetric although no remainder is.
- What a twist-blind class reads, (c). For K = G^Q and 𝔠 given by a degree sequence: in
  X = Y − sec_c(S) the survivor of j ∈ S has degree deg(j) − ι_j − κ_S(j) − |{k ∈ S : jk ∈ E(M), σ_Y(jk)c_jc_k = −1}|, and the two
  vertices of a pair k ∉ S lose p and m_S(k) − p neighbours besides the complete blocks, with
  p = |{j ∈ S ∩ N_M(k) : σ_Y(jk)c_j = +1}|. So the G-degrees of the pairs of S and of their neighbours enter
  as a **multiset** together with the signs, where C2.2 had only the sum d(Z). The difference
  h_K − h_G does not localise to the Q-odd ℓ-cycles (a pair k ∉ S with two M-neighbours in S already
  reads a sign), and I did not evaluate it in general.
- (e) is a real restriction for (d): a marker pair attached by complete blocks only is an
  isolated vertex of M (G₁₆, the calibration pair of C1.7), and then (d) is empty. (c) is not
  affected by (e).

#### C3.3 (the cone signature of a half-deleted graph; orbit-preserving isomorphisms force a cut)

Setting: G with involutive automorphism τ, matching graph M, signature σ; Q ⊆ E(M); S ⊆ I, c ∈ {±1}^S. For U ⊆ I
let c^U be c with the signs on S ∩ U reversed. Let M̂_S be M with a new vertex ∞ joined to every j ∈ S, and
call (σ^Q, c) (the sign c_j on the edge ∞j) the **cone signature** of G^Q − sec_c(S). A map φ between subsets
of V is *orbit-preserving* if φ(v) ∈ {v, τv} for every v.

**Claim.**
- (a) π_U restricts to an isomorphism G^Q − sec_c(S) → G^{Q+δ_M(U)} − sec_{c^U}(S). So the isomorphism type of
  G^Q − sec_c(S) depends only on S and on the switching class of its cone signature on M̂_S (switching
  at ∞ is c ↦ −c).
- (b) If φ: G^Q − sec_{c′}(S′) → G − sec_c(S) is an orbit-preserving isomorphism, then S′ = S and Q = δ_M(U) for
  U := {j ∈ I ∖ S : φ(u_j) = u′_j} ∪ {j ∈ S : c′_j ≠ c_j}. In particular Q is a cut and G^Q ≅ G. (No H1, no alignment, any
  |S|; for |S| = 1 compare Lemma FB of t5.)
- (c) If every isomorphism from a half-deleted graph G − sec_{c′}(S′) onto X := G − sec_c(S) is
  orbit-preserving, then the number of (S′, {c′, −c′}) with G − sec_{c′}(S′) ≅ X is 2^{r−1}, where r ≥ 1 is the number
  of components of M that meet S ≠ ∅; and if moreover M is connected, X has no automorphism
  other than the identity.

**Proof.** (a) π_U is an isomorphism from G^Q onto π_U(G^Q) = (G^Q)^{δ_M(U)} = G^{Q+δ_M(U)} (normal form; a block between j ∈ U
and k ∉ U has its two matchings exchanged, all other blocks are preserved), and π_U(sec_c(S)) = sec_{c^U}(S).
Switching the cone signature at U ⊆ I multiplies σ^Q by −1 on δ_M(U) and c by −1 on S ∩ U; switching at ∞
replaces c by −c, and G^Q − sec_{−c}(S) = τ(G^Q − sec_c(S)).
(b) The pairs with exactly one vertex in the domain are those of S′, in the range those of S;
φ preserves orbits, so S′ = S. φ fixes F pointwise, maps P_j onto P_j for j ∉ S and u_j^{−c′_j} to u_j^{−c_j} for j ∈ S. So φ
is the restriction of π_U with U as stated, and π_U(sec_{c′}(S)) = sec_c(S). By (a), φ is an isomorphism from
G^{Q′} − sec_c(S) onto G − sec_c(S) with Q′ := Q + δ_M(U) **which is the identity map**: the two graphs are equal on
W := V ∖ sec_c(S). Suppose jk ∈ Q′. G and G^{Q′} carry the two different perfect matchings between P_j and P_k,
which are edge-disjoint. Every vertex of P_j ∪ P_k has exactly one neighbour in the other pair in
each of the two graphs, and the two neighbours differ. W contains a vertex x of P_j. If P_k ⊆ W,
then x has different neighbours in P_k in the two graphs. If P_k ∩ W = {y}, then y is the neighbour of
x in exactly one of them. In both cases G[W] ≠ G^{Q′}[W]. So Q′ = ∅.
(c) By (b) with Q = ∅: S′ = S, and c′ = c^U with δ_M(U) = ∅, that is, U a union of components of M.
Conversely such U give π_U ∈ Aut(G) and G − sec_{c^U}(S) ≅ X by (a). The vectors c^U are the 2^r vectors
obtained from c by reversing signs on S ∩ (a union of components), which form 2^{r−1} classes {c′, −c′}.
An automorphism of X is orbit-preserving, so by (b) it is π_U restricted, with U ⊆ I ∖ S a union of
components of M; if M is connected and S ≠ ∅, then U = ∅. ∎

#### C3.4 (two class statements from C3.2 and C3.3)

**Claim.**
- (HSU) Let M be connected, ∅ ≠ S ⊆ I, c ∈ {±1}^S, X := G − sec_c(S), and let Q ⊆ E(M). Suppose every isomorphism
  from a half-deleted graph J − sec_{c′}(S′), J ∈ {G, G^Q}, |S′| = |S|, onto X is orbit-preserving. If G^Q is
  hypomorphic to G, then Q is a cut of M.
- (RST) Top layer S = I. Let Ω := F ⊔ I, let X_C be the graph on Ω with the F–F edges of G, an edge fj
  whenever f ~ P_j, and an edge jk for every complete block; let |D̄| := X_C ∪ E(M). Let M be connected and
  suppose that for some spanning tree T of M the identity is the only bijection Ω → Ω that maps
  every edge of X_C ∪ T to an edge of |D̄|. Then every G^Q hypomorphic to G has Q a cut.
Neither statement uses H1, alignment, or a size budget.

**Proof.** (HSU) By C3.3(c) (J = G), X has no automorphism of order 2 and the number h_G of
(S′, {c′, −c′}) with G − sec_{c′}(S′) ≅ X is 1. By C3.2(d) with 𝔠 the isomorphism class of X and L = |S|, h_K ≡ h_G (mod 2)
for K = G^Q. So some K − sec_{c′}(S′) is isomorphic to X, by an orbit-preserving map; C3.3(b) gives a cut.
(RST) For S = I the half-deleted graph Y − sec_c(I), Y = G^{Q′}, lives on F ∪ sec_{−c}(I); identify it with Ω by
u_j^{−c_j} ↦ j. It is the **sheet** X_C ∪ (E(M) ∖ N), N := {jk ∈ E(M) : σ^{Q′}(jk)c_jc_k = −1} (inner edges do not appear), and N runs
over the coset N_σ + Q′ + 𝒞*(M), N_σ := {σ = −1}. An orbit-preserving isomorphism of sheets is the identity
of Ω. Let N_0 be the member of N_σ + 𝒞*(M) with N_0 ∩ E(T) = ∅ (switch along T), and X := X_C ∪ (E(M) ∖ N_0) ⊇ X_C ∪ T. Every
isomorphism from a sheet onto X has an inverse that maps X_C ∪ T bijectively into a sheet, which
is a subgraph of |D̄|; by hypothesis it is the identity. So the hypothesis of (HSU) holds for
every Q, with c the vector giving N_0. ∎

Remarks.
- The hypothesis of (HSU) is "marking survives" for half-deleted graphs: names must be
  readable in the half-deleted graphs of K as well. For |S| = 1 this is the moved-hole problem
  (the moved-hole dead end of the step record; `deep/marking_survives`). What is new is the freedom in S and the
  parity mechanism: one needs **one** S and c, the hole may be large, and no card of K is
  compared with a card of G directly. I have no argument that H1 and alignment give such an S.
- (RST) is a condition on the base alone. It fails for G₁₆ (M is disconnected, and
  (A_0 A_1)(f f′)(R_0 R′_0) is an automorphism of |D̄|: the sheet forgets ι_{A_1}). A sheet forgets inner
  edges and shows a complete block as one edge, so the top layer is the coarsest; for
  |S| < |I| the pairs outside S are kept whole.
- Relation to C2.4 (top-order remark). There: the cosets N_σ + 𝒞* and N_σ + Q + 𝒞* have the same
  enumerator mod 2 by twist-blind classes of (I, C ∪ (M ∖ N)). Here: the same for every
  involution-free isomorphism class of the sheet on F ⊔ I. Since every sheet contains X_C, the
  fixed vertices and complete blocks act as a rigid frame; (RST) is the case in which the
  frame and one tree pin every sheet.

#### C3.5 (first evaluation: two holes on a Q-odd cycle read its sign and two names at order n)

**Claim.** Let 𝔠* be the class of graphs X on 14 vertices such that (i) the degree sequence of X is
(2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 7, 8) and (ii) X has exactly one vertex of degree 4 whose neighbours have the
degrees 3, 5, 5, 7. Then 𝔠* is twist-blind for (G₁₆, Q) in the sense of C3.2(c), and for L = 2:
h_{G₁₆}(𝔠*) = 1 and h_K(𝔠*) = 0. So C3.2(c) alone gives that K = G₁₆^Q is not hypomorphic to G₁₆, by a statistic
of order n and without Kelly's budget.

**Proof.** Twist-blind: for a τ-invariant U, K[U] arises from G[U] by exchanging the two matchings in
some blocks between pairs inside U; a vertex of P_j then has the other vertex of P_k as its
neighbour, and the two vertices of P_k have equal degrees in G[U] and in K[U] (τ restricts to both).
So every vertex has the same degree and the same multiset of neighbour degrees in G[U] and in
K[U], and (i), (ii) hold for both or for neither.
Counting, for Y ∈ {G₁₆, K} with route signs s_Y (s_K(R_0) = −, s_K(R′_0) = +, s_K = s on R_1, R′_1). e(G₁₆) = 16 + 12 + 1 + 9 = 38, and a
graph with degree sequence (i) has 31 edges. Deleting one vertex from each of two pairs j_1, j_2
leaves 38 − deg(j_1) − deg(j_2) + [the deleted vertices are adjacent] edges. With the pair degrees 7, 8, 3, 3, 4, 2, 6 the
value 31 occurs only for S = {X, R_1}, X ∈ {R_0, R′_0} (3 + 4, no block between routes; every other 2-set gives a
loss ≠ 7: the sums are 5, 5, 6, 6, 8, 9, 9, 10 − 1 for the sets without a hub, and at least 9 − 1 with a hub).
Let S = {X, R_1}, c = (c_X, c_1), ε := c_Xc_1, and let d_X, d_1 be the deleted vertices. In Y − sec_c(S):
- hub A_0: d_X ~ u_{A_0}^{c_X} and d_1 ~ u_{A_0}^{c_1}; the two vertices of A_0 have degrees {5, 7} if ε = + and {6, 6} if ε = −;
- hub A_1: d_X ~ u_{A_1}^{s_Y(X)c_X} and d_1 ~ u_{A_1}^{c_1}; degrees {6, 8} if s_Y(X) = ε and {7, 7} otherwise;
- the bridge b_X of X has degree 4, the other bridge 5; m: {5, 5}; the survivor of X: 3; the survivor
  of R_1: 4; the other route of {R_0, R′_0}: {3, 3}; R′_1: {2, 2}.
So (i) holds iff ε = + and s_Y(X) = +. The vertices of degree 4 are the survivor of R_1, whose neighbours
(a vertex of each hub and the two vertices of m) have degrees ≥ 5, and b_X, whose neighbours are
the survivor of X (3), the other bridge (5) and the two vertices of its hub: {5, 7} for X = R_0 (hub A_0,
ε = +), {6, 8} for X = R′_0 (hub A_1). So (ii) holds iff X = R_0. Membership in 𝔠* ⟺ X = R_0, ε = +, s_Y(R_0) = +: one class
(S, {c, −c}) for Y = G₁₆, none for Y = K. ∎

Remarks.
- What is read. The holes sit at two opposite vertices X, R_1 of the 4-cycle Z_{XR_1}. Each hub shows the
  loss pattern (2, 0) or (1, 1), and both show (2, 0) for one ε iff σ_Y(Z_{XR_1}) = +: **two holes read the sign
  of the cycle**. The hole at R_1 is named by the degree sequence, the route X by its bridge. This
  is the mixed tag of C3.1(e) (a name of X times a name of Y times the sign), now at order n. In
  general, holes at every second vertex of an even cycle read its sign in the same way, and
  for classes cut out by tree counts (C2.4(c)(3)) the names may have any size.
- Relation to the aligned cards. Under alignment K − v ≅ G − v, so tree counts of every size agree
  on each card; this is the budget-free NK "off the hole" of `deep/marking_survives` (C1.5–C1.7),
  the layer L = 1 with the matching of cards given. C3.2(c) with L ≥ 2 needs neither alignment nor
  a matching between half-deleted graphs of K and of G, and has several holes; the price is
  that it is a parity.
- Consequence for O3.1. A product pattern survives both tools only if the names separating
  the X-routes are no longer separated by tree counts **inside** the graphs with holes on the
  cycle (G − u_Y for the aligned card; G − sec_c({X, Y}) here), although they are separated in G. In
  G₁₆ the names survive every such hole.

#### Where the sitting was blocked, and the three sub-routes

After C3.1 the position is: under H1 a twin system can agree on every invariant of the
remainders, so ML cannot come from C2.5 with remainder tags. What separates G₁₆ from its twist
is a **product of G-names at two positions of the cycle** (C3.1(e)), and for that the only tool
so far is Theorem K, which has the budget ℓ + (sizes of the two tags) ≤ n − 1. Three ways on:

- **(α) A mixed tag without budget.** Find a deck-determined statistic of order n in which
  G-names of two section vertices enter as a product. C2.2 gives only sums (the degree
  surface); C3.2(c) with degree-sequence classes gives degree multisets together with the
  signs, mod 2. On G₁₆ it works with two holes (C3.5). A general lowest-order formula on the
  product pattern σ(Z_{XY}) = s(X)s(Y) is the natural next computation; the count does not localise
  to the Q-odd cycles, and I did not carry it out.
- **(β) Expensive names (counterexample direction).** Keep the pattern of G₁₆ (four Q-odd
  ℓ-cycles with σ = s(X)s(Y), twins with isomorphic remainders) and make every pair of tags
  separating the X-routes and the Y-routes cost more than n − 1 − ℓ. In G₁₆ the names pass through
  a bridge to a hub at walk length 3, because the hubs have different degrees. Expensive names
  need hubs (or whatever the bridges attach to) that are walk-equivalent to great depth and
  still distinct, which is the profile of t4 §8 again, now for the **attachment points** rather
  than for the cycle. Not constructed; no obstruction found.
- **(γ) Keep the cross adjacency.** **Pursued: C3.2–C3.4.** Result: the half-deleted graphs, their
  parity invariant with no budget, the cone lemma, and the class statements (HSU), (RST).
  Blocked at the hypothesis of (HSU): orbit-preservation for the half-deleted graphs of K is
  the marking problem with a hole of |S| vertices.

Side lemma O2.4 (not settled). For |W| = n − 1 the degree-labelled count is equivalent to
reconstruction: in a card G − v whose vertices carry their G-degrees, the neighbours of v are
exactly the vertices whose label exceeds their degree in the card, so the labelled card
determines G. So O2.4 for |W| ≤ n − 2 sits directly below the conjecture, and I found no argument
beyond the degree sum (C2.2) and the parity form in the third remark of C3.2.

Verdict for the line after three sittings. R4 produced: the Gauss-sum layer (budget n − 1), the
order-n layer for partitions (C2.1–C2.5), and now the order-n layer for covers (C3.2). C3.1
shows that the partition layer is blind to names that live between a cycle and its remainder.
The cover layer sees that adjacency but only mod 2 and only through an orbit-rigidity
hypothesis. ML is open; the residual is a product pattern of Q-odd cycles with expensive
names at two positions.

#### Open after Sitting 3

- **O2.1: closed, direction (B)** (C3.1). The answer to its first test is yes.
- **O3.1 (replaces O2.1).** Is there an H1 graph with a non-cut Q whose Q-odd ℓ-cycles form a
  product pattern (σ(Z_{XY}) = s(X)s(Y) on a grid of routes, twins with isomorphic remainders) in which
  every tag pair separating the factors exceeds the Kelly budget n − 1 − ℓ? Or: does a product
  pattern force a cheap separating tag at two positions?
- **O3.2.** C3.2(c) sees the mixed second difference of C3.1 on G₁₆ at order n (C3.5). In general:
  for holes at every second vertex of a shortest Q-odd cycle and classes cut out by tree
  counts, when is h_K − h_G odd? Needed: a formula for the tree counts of G^Q − sec_c(S) in terms of
  the signed walks between the holes, and a way to control the parity.
- **O3.3.** Under H1 and alignment, is there an S ≠ ∅ and a c such that all isomorphisms from
  half-deleted graphs of G and of K onto G − sec_c(S) preserve orbits? (HSU then gives ML when M is
  connected.) For |S| = 1 the answer is no in general (`deep/marking_survives` C2.2).
- **O3.4.** The disconnected case of C3.2(d): when M has several components the involution-free
  parity is empty (C3.2(e)). Is there a refinement mod 2^r using the group generated by the
  π_{I_a}, or classes with a prescribed automorphism group?
- O2.2 unchanged. O2.3 holds in G₁₆ and excludes nothing there. O2.4 open (note above).
- **Class statements that could become children of a reduction:** (HSU) and (RST) of C3.4;
  C3.2(d) and C3.3(b) are the lemmas behind them. Not tested on the residual.

#### Lean cost

- C3.1 is paper calibration; it is not a step.
- C3.2(a): the checked `conj_kelly_ulam__disconnected__kelly_induced_count`, a sum over pairs of
  `Finset (Fin n)` split by `U₁ ∪ U₂`; the same shape as C2.1 with r = 2 without disjointness. Medium.
  C3.2(b): `Equiv.Perm.card_fixedPoints_modEq` (Mathlib/GroupTheory/Perm/Cycle/Type.lean) with p = 2 on
  the swap-orbits, as for the checked `kelly_fixed_point_parity`. Medium. C3.2(d) needs only that
  an induced subgraph on a τ-invariant set containing a pair has an automorphism of order 2
  (`Equiv.Perm.subtypePerm`). Low after (b).
- C3.3(b): a finite case analysis on one matching block, in the style of the checked
  `found_matching_twist_normal_form` and `found_matching_twist_iso_cut`. Medium.
- C3.4: (HSU) is three lines after C3.2(d) and C3.3; (RST) is a statement about the base only.

#### Where this could break

- C3.1: the arithmetic of (a); the identity B_K = P_0B_GP_0ᵀ; the formula hom(H_8, Y) = tr(ΛA²ΔA²). "(d)" covers
  only the conditions listed there. The full package of C1.4 / C1.14 must fail for (G₁₆, Q)
  above the lowest grade, since K is not a hypomorph; I did not locate where.
- C3.2: the point to check is that the number of pairs with union U depends only on the type of
  Y[U], and that swap is free (L ≥ 1). (d) needs I ≠ ∅ and L ≤ |I|. Everything is a parity.
- C3.3(b) needs φ(v) ∈ {v, τv} for **every** vertex; a map that moves one orbit is not covered.
- C3.4: the hypotheses may be empty on the residual of ML. Nothing here bounds that.
- What breaks elsewhere. Tournaments: no involutive automorphism, so C3.2(b)–C3.4 are empty.
  3-uniform hypergraphs: C3.2(a), (b), (d) are formal and remain true, so they cannot separate
  Kocay's pairs by themselves; the graph-specific step is C3.3(b), which uses that two pairs
  are joined by one of two edge-disjoint perfect matchings. Infinite graphs: no counts.

#### Sources

- Kelly 1957, induced-count form: the checked `conj_kelly_ulam__disconnected__kelly_induced_count`;
  hom(H, ·) for |V(H)| < n follows by summing over the quotients of H.
- Kocay's cover argument: W. L. Kocay, *On reconstructing spanning subgraphs*, Ars Combin. 11
  (1981), as summarised in `notes/literature/groups_and_harmonic.md`; primary source not re-read:
  **UNVERIFIED**. C3.2(a) is derived here in full.
- Fixed points of an involution mod 2: Mathlib `Equiv.Perm.card_fixedPoints_modEq`; the checked
  `kelly_fixed_point_parity`.
- Normal form and Prop ISO: the checked `found_matching_twist_normal_form`, `found_matching_twist_iso_cut`.
- Theorem K, NK, Lemma X: t4 §6, §9 (paper). PM⁺: t2 §5 (paper). Lemma FB: t5 (paper).
- Switching classes of signed graphs: T. Zaslavsky, *Signed graphs*, Discrete Appl. Math. 4
  (1982). From memory, **UNVERIFIED**; used only for the vocabulary of C3.3, whose proof is
  self-contained.

### Sitting 4

Paper only; nothing here is checked and no claim is a result. No graph was enumerated, sampled or
counted by machine. No counterexample graph is built; G₁₆ (C3.1) is used as a consistency check, and
one 14-vertex toy (the bare K_{2,4} ring with one extra pair) is used in C4.10 to check a constant by hand.
The task text for this sitting still names O2.1 as the focus; O2.1 was closed in direction (B) by
the refereed C3.1, so this sitting continues from O3.1–O3.4.

**Outcome: progress; ML is not reached and no counterexample candidate is claimed.** One case of ML
is closed on paper (C4.10(e): F = ∅, Q-girth 4, minimal cycle rank); it awaits the referee.
- C4.1 answers O3.4: the cover parity of C3.2 is the rank-1 case of a congruence modulo 2|Γ| for
  every 2-group Γ of automorphisms. With Γ_M = ⟨π_U : U a component of M⟩ (rank r) the number h of
  half-deleted graphs in an involution-free class is divisible by 2^{r−1}, and h/2^{r−1} mod 2 is a
  deck invariant. C3.2(e) ("h is even when M is disconnected") is the first bit of this.
- C4.2: (HSU) of C3.4 without the hypothesis "M connected", when S meets every component of M.
- C4.3: at L = |I| the cover parity is a statement about the cut code of M: the weight
  enumerators of the cosets σ_G + Cut(M) and σ_K + Cut(M) agree mod 2 (M connected), in
  MacWilliams form a congruence mod 2^β over the Q-odd elements of the cycle space. A balanced
  σ_G with M connected admits no non-cut hypomorphic twist. The product pattern passes this test.
- C4.4 (structure for O3.1): the union H of the shortest Q-odd cycles has cycle rank ≥ 3 in every
  component, and a component of cycle rank exactly 3 is a **ring of two digons** with the four
  winding cycles W_st as its Q-odd ℓ-cycles and the product pattern σ(W_st) = ε x_s y_t. So the product
  pattern of G₁₆ is not one example among many: it is the only pattern at the minimal cycle rank.
- C4.5 (the budget on the ring, made exact): if the four ring cycles are all the Q-odd ℓ-cycles
  and the routes are single pairs, then k_A + k_C ≥ n − ℓ for the least numbers of tag edges
  separating the two twin pairs. Under H1 both twin pairs have equal degrees and agree on every
  rooted tree with at most |I| − ℓ edges. This is the precise form of "expensive names" in O3.1.
- C4.6: at L = 2 the half-deleted counts of C3.2 are tied exactly under alignment (Kelly at order
  n − 2 plus the cards at F); the cover layer is new only for L ≥ 3.
- C4.7 (lens lemma): in any cycle rank, two shortest Q-odd cycles of opposite sign that share an
  edge at j contain a pair of twin routes spanning a Q-even negative cycle; (V) alone leaves a
  lens-free alternative (torus pattern).
- C4.8: on a negative digon the twist is an **exchange of the two routes** in all their outside
  adjacencies, so in cycle rank 3 ML reads "Ex_A(G) is not a hypomorph of G"; and every vertex
  outside the M-component of Q is a symmetric hole: in G − v one twin pair has merged names.
- C4.9 (the strongest necessary condition of the sitting): on a ring with single-pair routes,
  H1 and hypomorphy force a **thin tree filtration**: k + 1 ≤ dim 𝒫_k ≤ k + |F| + ℓ − 2 for all k ≤ |I| − ℓ, where
  𝒫_k is the span of the rooted tree counts with at most k edges. For F = ∅, ℓ = 4 every further
  tree edge adds at most one dimension beyond the walk vectors, in total one. A graph in
  which a few small trees already span more is not a ring counterexample (class statement (e)).
- **C4.10 (the main result of the sitting, on paper): for F = ∅ the minimal pattern at ℓ = 4 is
  excluded.** Bridges between the two twin positions (a chord, a 2-path, a tagged 2-path) are
  joint names that cost nothing: Δ(Ā) = Δ(Ā²) = 0 and no orbit separates both twin pairs. Against
  the walk budget κ_A + κ_C ≥ n − ℓ this is a moment problem for a positive measure with no solution
  when F = ∅ and ℓ = 4. So under H1 with F = ∅, an aligned hypomorph G^Q with Q not a cut and
  Q-girth 4 has its Q-odd 4-cycles disconnected or of cycle rank ≥ 4. For F ≠ ∅ or rings with
  connectors a window min(e, f) + 5 ≤ d_A + d_C ≤ |F| + ℓ remains.

Read before starting: this notebook in full; `notes/rounds/16.md`; `t4.md`, `t5.md`; the verified
lemmas of `deep/marking_survives`, `deep/spanning_counts`, and the verified-lemma sections of
`deep/pinned_pair_sep`, `deep/two_hole_ejection`, `deep/quotient_descent` (to avoid overlap: the
hub normal form and the pinned card map at a hub are `pinned_pair_sep` C1.4, C1.8–C1.10 and are
not repeated here); the step record (12 dead ends). Notation as in Sitting 3. In addition:
r := the number of connected components of M as a graph on I (isolated vertices count);
Γ_M := {π_U : U a union of components of M}, a subgroup of Aut(G^Q) for every Q ⊆ E(M), elementary
abelian of order 2^r (π_U G^Q = G^{Q+δ(U)} and δ(U) = ∅); Cut(M) ⊆ 𝔽₂^{E(M)} the cut space, 𝒞(M) the cycle
space, β = dim 𝒞(M), m_M = |E(M)|; for a sign vector c, c^U is c with the signs on U flipped;
N := |Ω| = |F| + |I|. A map φ between subsets of V is **orbit-preserving** if φ(v) ∈ {v, τv} for all v.

#### C4.1 (the cover parity for a group of automorphisms; O3.4)

Setting: Y a graph on V, |V| = n, Γ ≤ Aut(Y) any subgroup, 1 ≤ L, and 𝔠 a class of graphs of order
n − L closed under isomorphism. In the complement form of C3.2 put

    𝒳 = 𝒳_Y(𝔠) := {(D_1, D_2) : |D_1| = |D_2| = L, D_1 ∩ D_2 = ∅, Y − D_1 ∈ 𝔠, Y − D_2 ∈ 𝔠}   (U_a = V ∖ D_a),
    Sec = Sec_𝔠(Y, Γ) := {(D, g) : g ∈ Γ, g² = 1 ≠ g, |D| = L, D ∩ gD = ∅, Y − D ∈ 𝔠}.

**Claim.** Assume (i) Γ is a 2-group and no graph of 𝔠 has an automorphism of order 2, or
(ii) every graph of 𝔠 is asymmetric (Γ arbitrary).
- (a) |Γ| divides |Sec| and |Sec| ≡ |𝒳| (mod 2|Γ|).
- (b) Hence |Sec_𝔠(Y, Γ)| mod 2|Γ| is determined by the deck of Y and the order of Γ: for hypomorphic
  Y, Y′ with subgroups Γ ≤ Aut(Y), Γ′ ≤ Aut(Y′) of equal order (both as in (i), or 𝔠 as in (ii)),
  |Sec_𝔠(Y, Γ)| ≡ |Sec_𝔠(Y′, Γ′)| (mod 2|Γ|).
- (c) (Covers.) Let Y have the involutive automorphism τ with matching graph M (r components),
  I ≠ ∅, L ≤ |I|, and let no graph of 𝔠 have an automorphism of order 2. Then Sec_𝔠(Y, Γ_M) =
  {(sec_c(S), τ) : |S| = L, c ∈ {±1}^S, Y − sec_c(S) ∈ 𝔠}, every such S meets every component of M,
  |Sec| = 2h_Y(𝔠), and

      h_Y(𝔠) ≡ ½|𝒳_Y(𝔠)| (mod 2^r),        2^{r−1} divides h_Y(𝔠).

  For K = G^Q hypomorphic to G: h_K(𝔠) ≡ h_G(𝔠) (mod 2^r). For r = 1 this is C3.2(d); for r ≥ 2,
  C3.2(e) is the statement "h is even" and the new information is the bit h/2^{r−1} mod 2.

**Argument.** (a) Γ̂ := Γ × ⟨s⟩ acts on 𝒳 by g(D_1, D_2) = (gD_1, gD_2) and s(D_1, D_2) = (D_2, D_1); the action
preserves 𝒳 because Y − gD ≅ Y − D, and the two actions commute.
*Stabilisers meet Γ trivially.* Let g ∈ Γ fix p = (D_1, D_2), that is gD_1 = D_1 and gD_2 = D_2. Then g restricts
to automorphisms of Y − D_1 and of Y − D_2. Under (ii) both restrictions are trivial, so g fixes
(V ∖ D_1) ∪ (V ∖ D_2) = V ∖ (D_1 ∩ D_2) = V pointwise and g = 1. Under (i), if g ≠ 1 some power g′ of g has order 2
and fixes p; its restrictions to V ∖ D_a square to the identity, so they are trivial (𝔠 has no
automorphism of order 2), and g′ = 1 as before: a contradiction.
*Stabilisers have order ≤ 2.* Stab(p) ∩ Γ = 1 and Γ has index 2 in Γ̂, so Stab(p) embeds in Γ̂/Γ.
*The points with a stabiliser of order 2 are Sec.* If sg ∈ Stab(p) with g ∈ Γ, then (gD_2, gD_1) = (D_1, D_2), so
D_2 = gD_1 and g²D_1 = D_1, g²D_2 = D_2; hence g² ∈ Stab(p) ∩ Γ = 1. Also g ≠ 1, because D_1 ≠ D_2 (disjoint and
non-empty, L ≥ 1). So (D_1, g) ∈ Sec and p = (D_1, gD_1). Conversely (D, g) ∈ Sec gives the point (D, gD) ∈ 𝒳
(Y − gD ≅ Y − D) fixed by sg. The map (D, g) ↦ (D, gD) is injective: if gD = g′D then sg and sg′ both fix
the point, so g^{−1}g′ ∈ Stab ∩ Γ = 1.
*Count.* Every orbit has size |Γ̂|/|Stab| ∈ {2|Γ|, |Γ|}, and the orbits of size |Γ| are exactly the
orbits inside the image of Sec. So |𝒳| = 2|Γ|·(number of free orbits) + |Sec| and |Γ| divides |Sec|.
(b) |𝒳_Y(𝔠)| is deck-determined by C3.2(a) (its argument does not use τ).
(c) Γ_M is a 2-group in Aut(Y), so (i) holds. Its non-trivial elements are the π_U, U ≠ ∅ a union of
components, all of order 2. D ∩ π_U D = ∅ says that D has no vertex fixed by π_U and contains no pair of
P_U: D = sec_c(S) with S ⊆ U. If S misses a component I_a, then π_{I_a} fixes D and moves every vertex of
P_{I_a} ⊆ V ∖ D, so it restricts to an automorphism of order 2 of Y − D, which is excluded. So S meets every
component, and S ⊆ U forces U = I, π_U = τ. Hence Sec = {(sec_c(S), τ)}, with two elements (c and −c) for
each (S, {c, −c}) counted by h_Y. Now (a) reads 2h_Y ≡ |𝒳_Y| (mod 2^{r+1}) and 2^r | 2h_Y. For K = G^Q the
group Γ_M is the same and |𝒳_K| = |𝒳_G|. ∎

Remarks.
- The divisibility 2^{r−1} | h is visible directly (the 2^r sections c^U, U a union of components,
  give isomorphic half-deleted graphs and are distinct when S meets every component); the
  content of (c) is that the quotient h/2^{r−1} has a deck-determined parity.
- Nothing of this kind holds for classes with involutions and r ≥ 2: for a twist-blind class the
  orbits of non-section points have sizes 2^{r+1−|T|}, T the set of components on which both D_a are
  unions of pairs, and the points with ∅ ≠ T ≠ all compare K with the partial twists G^{Q∖Q_T}, which
  are not hypomorphs of anything. C3.2(c) (mod 2, any r) is what survives for twist-blind classes.
- More sets. For m-tuples (D_1, …, D_m) with empty total intersection (deck-determined by the same
  argument) and the cyclic group generated by ρτ, ρ the rotation, m a power of 2: the fixed points
  of ρτ are again the pure sections (D, τD, D, …), those of (ρτ)² are 𝒳, and modulo 4 the section term
  cancels: nothing new. With the group ⟨ρ, τ⟩ and m = 4 the element ρ²τ fixes the tuples
  (D_1, D_2, τD_1, τD_2), and one gets for involution-free 𝔠 one further congruence, modulo 8, for the number
  of ordered pairs of 𝔠-sets whose τ-invariant cores D_a ∩ τD_a are disjoint. Not evaluated, not used.

#### C4.2 ((HSU) without connectivity)

**Claim (HSU′).** Let G have the involutive automorphism τ, let M have r components, let ∅ ≠ S ⊆ I
meet every component of M, c ∈ {±1}^S, X := G − sec_c(S), and Q ⊆ E(M). Assume that every isomorphism from a
half-deleted graph J − sec_{c′}(S′), J ∈ {G, G^Q}, |S′| = |S|, onto X is orbit-preserving. If G^Q is hypomorphic
to G, then Q is a cut. (No H1, no alignment, no size budget, no connectivity of M.)

**Argument.** *Normal form of an orbit-preserving isomorphism.* Let J = G^{Q′} and let
φ: J − sec_{c′}(S′) → G − sec_c(S) be an orbit-preserving isomorphism. For j ∉ S′ the two vertices of P_j go
injectively into P_j, so P_j ⊆ V ∖ sec_c(S) and j ∉ S; thus S ⊆ S′ and S = S′ by cardinality. For j ∈ S the vertex
u_j^{−c′_j} goes to u_j^{−c_j}. Let U := {j ∉ S : φ swaps P_j} ∪ {j ∈ S : c′_j ≠ c_j}; then φ is the restriction of π_U and
c′ = c^U on S. π_U is an isomorphism J → G^{Q′+δ(U)} of labelled graphs mapping sec_{c′}(S) onto sec_c(S), so
G^{Q′+δ(U)} − sec_c(S) and G − sec_c(S) are the same labelled graph. For a block jk ∈ Q′ + δ(U) pick surviving
vertices a ∈ P_j, b ∈ P_k (a pure section leaves at least one in each pair): a ~ b in exactly one of the
two graphs. So Q′ + δ(U) = ∅, that is **Q′ = δ_M(U)**.
*X is asymmetric.* An automorphism of X is an isomorphism from G − sec_c(S) onto X, so it is π_U with
Q′ = ∅, c′ = c: δ(U) = ∅ and U ∩ S = ∅. U is a union of components none of which meets S, so U = ∅.
*h_G = 2^{r−1} for 𝔠 := the isomorphism class of X.* By the normal form, G − sec_{c′}(S′) ≅ X forces S′ = S and
c′ = c^U with δ(U) = ∅. Conversely for each of the 2^r unions U of components, π_U ∈ Aut(G) maps
sec_{c^U}(S) onto sec_c(S). The 2^r vectors c^U are distinct (S meets every component) and closed under
negation (−c^U = c^{I∖U} on S). So h_G(𝔠) = 2^{r−1}.
*Conclusion.* 𝔠 consists of asymmetric graphs, so C4.1(c) gives h_{G^Q}(𝔠) ≡ 2^{r−1} (mod 2^r), in particular
h_{G^Q}(𝔠) ≠ 0: some G^Q − sec_{c′}(S′) is isomorphic to X, by an orbit-preserving map, and the normal form
with Q′ = Q gives Q = δ_M(U). ∎

Remarks.
- If S misses a component I_b, then π_{I_b} is an orbit-preserving automorphism of X, the class of X
  has an involution, and C4.1 does not apply. With the stronger hypothesis "every isomorphism
  from J − D onto X, D any L-set, is orbit-preserving" no parity is needed at all (Kelly's induced
  count gives one D with G^Q − D ≅ X); the point of (HSU), (HSU′) is that only pure sections are
  quantified.
- G₁₆ has r = 2 (the marker pair m is an isolated vertex of M), so (HSU) of C3.4 did not apply
  to it while (HSU′) does, for sets S ∋ m.

#### C4.3 (L = |I|: the cover parity is a statement about the cut code of M)

Setting: K = G^Q hypomorphic to G, I ≠ ∅ (no H1, no alignment). X_C := the graph on Ω with the F–F edges,
an edge fj whenever f ~ P_j, and an edge jk for every complete block. For x ⊆ E(M) let X⟨x⟩ := X_C ∪ (E(M) ∖ x),
a graph on the N vertices of Ω. For a twist Y = G^{Q′} let N_Y ⊆ E(M) be the set of negative matching
blocks (σ_Y(jk) = −1; convention σ(jk) = + iff u_j ~ u_k), so N_K = N_G + Q in 𝔽₂^{E(M)}.

**Claim.**
- (a) For c ∈ {±1}^I and U_c := {j : c_j = −1}: Y − sec_{−c}(I) = Y[F ∪ sec_c(I)] ≅ X⟨N_Y + δ(U_c)⟩, and c ↦ δ(U_c) maps
  {±1}^I onto Cut(M) with fibres of size 2^r. Hence for L = |I| and every class 𝔠 of graphs of order N:
  h_Y(𝔠) = 2^{r−1} ν_Y(𝔠), where ν_Y(𝔠) := |{x ∈ N_Y + Cut(M) : X⟨x⟩ ∈ 𝔠}|.
- (b) ν_K(𝔠) ≡ ν_G(𝔠) (mod 2) for every 𝔠 without automorphisms of order 2 (any r), and, if M is
  connected, for every 𝔠 that is twist-blind on τ-invariant sets of order N.
- (c) (Weight enumerators.) Let w_Y(m) := |{x ∈ N_Y + Cut(M) : |x| = m}|. If M is connected, w_K(m) ≡ w_G(m)
  (mod 2) for every m. Equivalently, in ℤ[z],

      Σ_{Z ∈ 𝒞(M), |Z ∩ Q| odd} σ_G(Z) (1 + z)^{m_M − |Z|} (1 − z)^{|Z|} ≡ 0   (mod 2^β).            (13)

- (d) For M connected: (i) if σ_G is balanced (N_G ∈ Cut(M)) and G^Q is hypomorphic to G, then Q is
  a cut; (ii) if the coset N_G + Cut(M) has an odd number of words of minimum weight, the
  frustration index of σ_K is at most that of σ_G; (iii) for M = K_{2,4}, σ(A_0X) = +, σ(A_1X) = s(X) and
  Q = {A_1X : X ∈ J}, the left side of (13) is (1 − z²)⁴ (Σ_{X∈J} s(X)) (Σ_{Y∉J} s(Y)): it vanishes identically on
  the product pattern, which therefore passes (c).

**Argument.** (a) In Y[F ∪ sec_c(I)] the F–F edges, the edges from F and one edge per complete block are
present; over a matching block u_j^{c_j} ~ u_k^{c_k} iff c_j c_k σ_Y(jk) = +, and the set of blocks with c_j c_k σ_Y(jk) = − is
N_Y + δ(U_c). δ(U) = δ(U′) iff U + U′ is a union of components. δ(U_{−c}) = δ(U_c), and h counts {c, −c}.
(b) C4.1(c) gives h_K ≡ h_G (mod 2^r); divide by 2^{r−1}. For r = 1 and twist-blind 𝔠 use C3.2(c).
(c) The class 𝔠_m of graphs of order N with e(X_C) + m_M − m edges is twist-blind (for τ-invariant W,
G[W] and G^Q[W] have the same number of edges), and ν_Y(𝔠_m) = w_Y(m). For (13): 𝒞(M)^⊥ = Cut(M) in 𝔽₂^{E(M)}, so
Σ_{Z∈𝒞} (−1)^{⟨Z,x⟩} = 2^β [x ∈ Cut(M)], and with (−1)^{⟨Z,N_Y⟩} = σ_Y(Z):

    Σ_m w_Y(m) z^m = Σ_y z^{|y|} [y + N_Y ∈ Cut(M)] = 2^{−β} Σ_{Z∈𝒞} σ_Y(Z) Π_e (1 + (−1)^{Z_e} z) = 2^{−β} Σ_{Z∈𝒞} σ_Y(Z) (1+z)^{m_M−|Z|} (1−z)^{|Z|}

(MacWilliams for a coset). σ_K(Z) = (−1)^{|Z∩Q|} σ_G(Z), so the difference of the two enumerators is −2^{1−β}
times the left side of (13).
(d) (i) w_G(0) = 1, so w_K(0) is odd: ∅ ∈ N_G + Q + Cut(M) and N_G ∈ Cut(M) give Q ∈ Cut(M). (ii) w_K at the
minimum weight of the G-coset is odd, hence non-zero. (iii) 𝒞(K_{2,4}) has the eight elements ∅, the six
4-cycles Z_XY and E(M); |E(M) ∩ Q| = 2, |Z_XY ∩ Q| = [X ∈ J] + [Y ∈ J], σ(Z_XY) = s(X)s(Y). ∎

Remarks.
- At z = −1 only Z = E(M) survives in the enumerator (if M is Eulerian): this is the section form
  of the Gauss sum (C1.1 (2)) restricted to full sections. (13) is what the cover parity knows
  about the same sum at all z; it is a 2-adic condition on **all** Q-odd elements of the cycle
  space, not only on the shortest cycles.
- (13) fails for β = 1 (one term (1 − z)^ℓ(1 + z)^{m_M−ℓ}, odd constant term): M a cycle is excluded once more.
- For r ≥ 2 and classes with involutions (edge counts) the method gives nothing (remark to C4.1).

#### C4.4 (the union of the shortest Q-odd cycles: cycle rank ≥ 3, and rank 3 is a ring of two digons)

Setting: K = G^Q an aligned hypomorph (no H1), Q not a cut, ℓ the Q-girth, 𝒵 the set of Q-odd ℓ-cycles
of M, H := ⋃_{Z∈𝒵} Z ⊆ M, H_0 a connected component of H, 𝒵_0 := {Z ∈ 𝒵 : Z ⊆ H_0}; β(·) the cycle rank.

**Ring of two digons R(p, q; e, f).** Vertices a, b, c, d; two internally disjoint a–b paths A_1, A_2 of
length p ≥ 2 (the A-routes); two internally disjoint c–d paths C_1, C_2 of length q ≥ 2 (the C-routes);
a b–c path E of length e ≥ 0 and a d–a path F of length f ≥ 0 (the connectors; length 0 means that the
two ends coincide); nothing else, all paths internally disjoint. Winding cycles W_st := A_s ∪ E ∪ C_t ∪ F,
of length p + q + e + f; digons D_1 := A_1 ∪ A_2, D_2 := C_1 ∪ C_2. R(2, 2; 0, 0) is K_{2,4} with hubs a = d, b = c.

**Claim.**
- (a) (V) Σ_{Z∈𝒵, Z∋j} σ(Z) = 0 for every j ∈ I. So every vertex of H lies on an even number ≥ 2 of members
  of 𝒵, half of each sign.
- (b) β(H_0) ≥ 3.
- (c) If β(H_0) = 3, then H_0 = R(p, q; e, f) for some p, q ≥ 2, e, f ≥ 0; 𝒵_0 = {W_11, W_12, W_21, W_22};
  ℓ = p + q + e + f; D_1 and D_2 are Q-even; and

      σ(W_st) = ε x_s y_t,   ε ∈ {±1},  x_1 = y_1 = 1,  x_2 = y_2 = −1,   hence σ(D_1) = σ(D_2) = −1.

  Moreover (−1)^{e_C(W_st)} is the same for the four cycles.
- (d) If in addition 𝒵 = 𝒵_0 (for instance H connected), then d(A_1) = d(A_2) or d(C_1) = d(C_2), where d(P) is
  the sum of deg(u_j) over the interior vertices j of the route P.

**Argument.** (a) Let P_Y(v) := tr(A_Y^ℓ) − tr(A_{Y−v}^ℓ), the number of closed ℓ-walks of Y through v. Kelly's lemma
for hom(C_ℓ, ·) (ℓ ≤ |I| < n) and alignment give P_K(v) = P_G(v). Project a closed ℓ-walk of Y to the
decorated base; call a step free if it meets F or uses a complete block. If the projection β has
a free step, cut it there into runs; inside a run the sheets are tied by the signs. Two positions
of one run over the same orbit are joined by a closed sub-walk of fewer than ℓ matching or inner
steps, whose matching edges form mod 2 an even subgraph of M with fewer than ℓ edges, hence Q-even:
their relative sheet is the same in G and K. So the lifts of β, with the positions lying at a
given vertex u_j, correspond bijectively in G and K. If β has no free step, the same holds unless
the Q-parity of β is odd; then its matching edges contain mod 2 a Q-odd cycle, which needs ℓ
distinct edges, so β is a traversal of some Z ∈ 𝒵, with two lifts if σ_Y(Z) = + and none otherwise,
exactly one lift through u_j when j ∈ Z. A cycle has 2ℓ traversals and σ_K = −σ_G on 𝒵, so
0 = P_K(u_j) − P_G(u_j) = −2ℓ Σ_{Z∋j} σ_G(Z). (This is the vertex form of PM⁺ at the lowest order, derived
here from Kelly's lemma and alignment only; C1.5(a) is its Gauss-sum analogue with the weights (−1)^{e_C(Z)}.)

(b), (c). Three facts. (F1) Every edge of H_0 lies on a member of 𝒵_0; so H_0 has no bridge and no
vertex of degree ≤ 1. (F2) = (a): every vertex of H_0 lies on at least two members of 𝒵_0. (F3) No
Q-odd cycle of M is shorter than ℓ, and the Q-odd cycles of length ℓ in H_0 are the members of 𝒵_0.
A *thread* is a maximal path of H_0 whose interior vertices have degree 2 in H_0; a cycle of H_0
contains a thread or avoids its interior, so an interior vertex of a thread lies exactly on the
cycles through the thread. (P) Of two threads with the same two ends at most one is a single edge
(M is simple). Let R be the multigraph on the vertices of degree ≥ 3 with the threads as edges.
- *β = 1, and loops.* If H_0 is a cycle, its vertices lie on one member of 𝒵_0, against (F2). If R has a
  loop, the loop thread closes a cycle with at least two interior vertices, the only cycle through
  them; by (F1) it is in 𝒵_0, against (F2). So R is loopless and bridgeless, with Σ_v (deg_R v − 2) = 2β − 2.
- *β = 2.* Degree sequence (4) needs loops; (3, 3) loopless is a theta with threads P_1, P_2, P_3 and
  cycles Z_ij = P_i ∪ P_j. Z_12 + Z_13 + Z_23 = 0 in 𝒞, so 0 or 2 of them are Q-odd, not 0 by (F1); say Z_12, Z_13.
  P_2 lies on the Q-odd cycle Z_12 only, so Z_12 ∈ 𝒵_0 by (F1) and P_2 has no interior vertex by (F2); the
  same for P_3: two parallel edges, against (P). This is (b).
- *β = 3: the types.* Σ (deg − 2) = 4. (6) needs loops. (5, 3): the vertex of degree 3 sends 1 or 3
  edges to the other one, leaving a loop at one of them. (4, 4): 4 parallel threads (θ_4), or 2 and
  loops, or 0 (disconnected). (4, 3, 3): without loops the multiplicities satisfy x + y = 4, x + z = y + z = 3,
  so x = y = 2, z = 1 (a triangle with two doubled sides). (3, 3, 3, 3): without multiple edges K_4; a
  triple edge disconnects; with a double edge ab the third edges of a and b go to two different
  vertices c, d (if both went to c, d would keep degree ≤ 1 without loops), and c, d are joined by a
  double edge. So R is K_4 or one of θ_4, the triangle with two doubled sides, the 4-cycle with two
  opposite doubled edges; the last three are the rings with 0, 1, 2 connectors of positive length.
- *K_4.* Branch vertices 1, …, 4, threads P_ij, triangles T_i (avoiding i). The seven non-zero elements
  of 𝒞(H_0) are T_1, …, T_4 and three quadrilaterals; the Q-even ones with 0 form a subgroup of order 4.
  Case A, the quadrilaterals are even: vertex i lies on the odd cycles T_j, j ≠ i. Let ξ_j := [T_j ∈ 𝒵_0], say
  ξ_1 = 1. By (F2) at the vertices 2, 3, 4 of T_1: ξ_3 + ξ_4 = ξ_2 + ξ_4 = ξ_2 + ξ_3 = 1, so 2(ξ_2 + ξ_3 + ξ_4) = 3: impossible.
  Case B, the even cycles are T_1, T_2, T_1 + T_2: the odd ones are T_3, T_4, Q′ := T_1 + T_3 = (1 2 3 4) and
  Q″ := T_1 + T_4 = (1 2 4 3). All four contain P_12; vertex 3 lies on T_4, Q′, Q″ and vertex 4 on T_3, Q′, Q″. By (F1)
  for P_12 and (F2) at vertex 1, two or four of them are in 𝒵_0; (F2) at 3 and at 4 allows only
  𝒵_0 = {Q′, Q″}. Then P_23, P_14 lie on the member Q′ only and P_13, P_24 on Q″ only, so all four are single
  edges by (F2), and |T_3| = |P_12| + 2 < |P_12| + 2 + |P_34| = |Q′| = ℓ with T_3 Q-odd: against (F3).
- *θ_4.* Threads T_1, …, T_4 between the same two vertices; the Q-parity of T_i ∪ T_j is q_i + q_j for a
  function q (put q_i := parity of T_1 ∪ T_i). If q is constant there is no Q-odd cycle, against (F1).
  If one thread, say T_1, has the odd value: T_i (i ≥ 2) lies on the single Q-odd cycle T_1 ∪ T_i, which
  is in 𝒵_0 by (F1), so T_i is a single edge by (F2): three parallel edges, against (P). So q splits
  2 + 2; call the classes {A_1, A_2}, {C_1, C_2}: this is the case (0, 0) below with e = f = 0.
- *Rings with (e, f) ≠ (0, 0).* The cycles are D_1, D_2, W_st; let a_s, c_t ≥ 1 be the lengths of A_s, C_t.
  Case (D_1 odd, D_2 even): the parity of W_st depends on s only, say W_11, W_12 odd. C_t lies on the single
  Q-odd cycle W_1t, so by (F1), (F2) both C_1 and C_2 are single edges, against (P). Symmetric for
  (even, odd). Case (odd, odd): W_st and W_s′t′ with s ≠ s′, t ≠ t′ are the odd winding cycles, say W_11, W_22.
  If D_1 ∈ 𝒵_0, so ℓ = a_1 + a_2: for each s such that A_s has an interior vertex, (F2) there needs W_ss ∈ 𝒵_0,
  that is a_s′ = c_s + e + f ≥ 2 for the other index s′, so A_s′ has an interior vertex too; by (P) this happens for
  both s, and ℓ = a_1 + a_2 = c_1 + c_2 + 2(e + f) > |D_2|, against (F3). So D_1 ∉ 𝒵_0, likewise D_2 ∉ 𝒵_0; then
  by (F1) W_11, W_22 ∈ 𝒵_0, and A_1 (on the member W_11 only) and A_2 are single edges by (F2), against (P).
- *Case (0, 0): D_1, D_2 even* (any e, f ≥ 0). The W_st have a common parity, odd by (F1). A_s lies on the
  Q-odd cycles W_s1, W_s2 and C_t on W_1t, W_2t. Let W_st ∈ 𝒵_0. If A_s has an interior vertex, (F2) gives
  W_s1, W_s2 ∈ 𝒵_0, so c_1 = c_2, both ≥ 2 by (P); then C_t has an interior vertex and likewise a_1 = a_2 ≥ 2. If A_s
  is a single edge, the other A-route A_s′ is not; C_t cannot have an interior vertex (it would give
  a_1 = a_2), so c_t = 1 < c_t′; then every Q-odd cycle through A_s′ is longer than a_s + c_t + e + f = ℓ, against
  (F1). Hence a_1 = a_2 = p ≥ 2, c_1 = c_2 = q ≥ 2, all four W_st are in 𝒵_0, and (F2) with signs at an interior
  vertex of A_s and of C_t gives σ(W_s1) + σ(W_s2) = 0 = σ(W_1t) + σ(W_2t): σ(W_st) = σ(W_11) x_s y_t. D_1 = W_11 + W_21 in 𝒞 and σ
  is multiplicative on 𝒞, so σ(D_1) = −1; the same for D_2. The statement on e_C: C1.5(a) at the same
  interior vertices gives the same two relations for (−1)^{e_C(W_st)} σ(W_st).
(d) C2.2(d): the signed sum of 𝒵 over each class of (κ, d) is 0. The class of W_11 (sign ε) contains
W_12 or W_21 (sign −ε); d(W_st) = d_0 + d(A_s) + d(C_t), so d(C_1) = d(C_2) or d(A_1) = d(A_2). ∎

Remarks.
- A ring of two digons with negative digons is the necklace with two gadgets of t5 (N1) and of
  C1.8/C1.12; (c) says that this is not a choice of example: at the minimal cycle rank the
  shortest Q-odd cycles **must** form it, and the product pattern of O3.1 is forced.
- (b) uses (V) only. For β(H_0) ≥ 4 the same method is a longer finite analysis; I did not do it
  (O4.3). The K_{3,3}-type pattern (four 4-cycles through one edge) has β = 4.

#### C4.5 (the budget on a ring; the exact form of "expensive names")

Setting: K = G^Q hypomorphic to G with common τ, Q not a cut, ℓ the Q-girth, and the Q-odd ℓ-cycles of M
are exactly the four winding cycles of a ring R(p, q; e, f) ⊆ M with σ(W_st) = ε x_s y_t (by C4.4 this holds
whenever H is connected of cycle rank 3). A_s[i], 1 ≤ i ≤ p − 1, is the vertex of A_s at distance i from a;
C_t[i′], 1 ≤ i′ ≤ q − 1, the vertex of C_t at distance i′ from c. For a function g on Ω put
δ_A(g)[i] := g(A_1[i]) − g(A_2[i]) and δ_C(g)[i′] := g(C_1[i′]) − g(C_2[i′]). 𝒫_k := span{t_T : T a rooted tree with ≤ k edges},
t_T(j) := hom((T, root), (G, u_j)) (t4 §6.3); these functions are the same for G and K.

**Claim.**
- (a) For g ∈ 𝒫_k, g′ ∈ 𝒫_k′ with ℓ + k + k′ ≤ n − 1 let B(i, i′) := δ_A(g)[i] δ_C(g′)[i′] + δ_A(g′)[i] δ_C(g)[i′] and
  S(z) := Σ_{i,i′} B(i, i′) z^{i′−i}. Then z^{p+e} S(z) + z^{q+f} S(z^{−1}) = 0.
- (b) If p = q = 2 (the routes are single pairs A_1, A_2, C_1, C_2): δ_A(g) δ_C(g′) + δ_A(g′) δ_C(g) = 0 for all such g, g′,
  and therefore

      k_A + k_C ≥ n − ℓ,     k_A := min{k : δ_A ≢ 0 on 𝒫_k},  k_C := min{k : δ_C ≢ 0 on 𝒫_k}   (∞ if there is none).

- (c) If moreover H1 holds: k_A, k_C ≤ max(r, D) − 1 ≤ N − 1 (r = dim 𝒲, D the number of distinct
  degrees), hence min(k_A, k_C) ≥ |I| − ℓ + 1 ≥ 3. So every rooted tree with at most |I| − ℓ edges has the
  same number of homomorphisms at A_1 and at A_2, and at C_1 and at C_2; in particular the twins have
  equal degrees and equal numbers of walks of every length ≤ |I| − ℓ, D ≤ N − 2, and r ≥ (n − ℓ)/2 + 1.
- (d) (Check.) G₁₆: ring K_{2,4} = R(2, 2; 0, 0), A = {R_0, R′_0}, C = {R_1, R′_1}, n = 16, ℓ = 4. deg R_1 = 4 ≠ 2 = deg R′_1, so
  k_C = 1; R_0, R′_0 agree on the trees with ≤ 2 edges (deg = 3, w_2 = 20) and w_3 differs (w_2(f) = 25,
  w_2(f′) = 27), so k_A = 3. k_A + k_C = 4 < 12: G₁₆^Q is not a hypomorph, by the two tags of H_8 in C3.1(e).

**Argument.** (a) Theorem K (t4 §6.2) for the unicyclic test graph with trees T, T′ at two cycle
positions at cyclic distance d, 1 ≤ d ≤ ℓ − 1, extended bilinearly: the 2ℓ traversals of a cycle Z put the
two marked positions on v and v^{±d} (d steps forward or backward), so

    Λ_d(g, g′) := Σ_{Z∈𝒵} σ(Z) Σ_{v∈Z} g(v) [g′(v^{+d}) + g′(v^{−d})] = 0      (ℓ + k + k′ ≤ n − 1).

((K) itself is the lift count used in C4.4(a): a quotient homomorphism of the test graph has a
Q-dependent number of lifts only if it maps the cycle onto a traversal of some Z ∈ 𝒵, and then the
number is 2[σ_Y(Z) = +] times the product of the rooted tree counts.) Insert σ(W_st) = ε x_s y_t. A pair
(v, v′) that does not consist of an interior vertex of an A-route and one of a C-route contributes a
term depending on at most one of s, t, and Σ_s x_s = Σ_t y_t = 0 removes it. From A_s[i] to C_t[i′] the forward
distance is p − i + e + i′ and the backward distance is q + f + i − i′, for all s, t. Summing over s, t gives
Λ_d = ε Σ_{i,i′} ([p + e + i′ − i = d] + [q + f + i − i′ = d]) B(i, i′); multiply by z^d and sum over d (all exponents lie
in [1, ℓ − 1]).
(b) S = B(1, 1) and B(1, 1)(z^{2+e} + z^{2+f}) = 0, so B(1, 1) = 0. Suppose k_A + k_C ≤ n − 1 − ℓ. If k_A < k_C, take g ∈ 𝒫_{k_A} with
δ_A(g) ≠ 0 and g′ ∈ 𝒫_{k_C} with δ_C(g′) ≠ 0; δ_C(g) = 0 because g ∈ 𝒫_{k_C−1}; so B = δ_A(g) δ_C(g′) ≠ 0. If k_A = k_C = k, take g = g′:
δ_A(g) δ_C(g) = 0 for every g ∈ 𝒫_k, so 𝒫_k = ker δ_A ∪ ker δ_C; a vector space is not the union of two proper
subspaces, so δ_A ≡ 0 or δ_C ≡ 0 on 𝒫_k. Both cases contradict the choice of k_A, k_C.
(c) Under H1 the indicator of the orbit A_1 lies in 𝒰 = span{w_0, …, w_{r−1}} + span{deg^e : e < D}; w_k = t_T for the
path with k edges rooted at an end, deg^e = t_T for the star with e leaves rooted at the centre. So
an element of 𝒫_{max(r,D)−1} separates A_1 from A_2 (t4 §6.3), and r, D ≤ N. Then by (b)
min(k_A, k_C) ≥ n − ℓ − (N − 1) = |I| − ℓ + 1, and |I| ≥ ℓ + 2 because the ring has ℓ + 2 vertices (four route
vertices and e + 1, f + 1 connector vertices). deg ∈ 𝒫_1 gives the equal degrees; then the twins are
separated by a walk count, k_A, k_C ≤ r − 1, and 2(r − 1) ≥ n − ℓ. (d) from the table of C3.1. ∎

Remarks.
- Reading. On the minimal pattern the Kelly budget is exactly the inequality k_A + k_C ≥ n − ℓ: a
  counterexample needs two twin pairs of orbits that no rooted tree with about |I| edges tells
  apart, while H1 demands that walks of length < r ≤ N do. With F = ∅ this leaves the window
  |I| − 3 ≤ k_A, k_C ≤ |I| − 1 when ℓ = 4: both twin pairs must separate in the last three steps of the
  walk filtration. Names made by private decorations cannot do this (a decoration of depth t
  hanging on one twin and a different one on the other cost about 2t vertices and give k ≤ t + 1).
- Theorem K allows rooted gadgets all of whose cycles are shorter than ℓ (t4 §6.2, second
  remark; unrefereed). With them 𝒫_k grows and (b), (c) sharpen: for ℓ ≥ 5 the twins must also carry
  equal numbers of closed walks of each length < ℓ within the same budget.
- For p > 2 or q > 2 the identity (a) can hold with non-zero differences (e = f, δ_A palindromic and δ_C
  antipalindromic along the routes): two tags do not fix the orientation of the cycle, and a
  third, orientation-breaking tag costs budget (O4.2).
- Fixed points. For f ∈ F alignment gives (G − f)^Q = K − f ≅ G − f, so (K) holds in G − f for all tree sizes,
  and the argument of (b) without budget gives, for p = q = 2: **in G − f the two A-twins are
  tree-equivalent (hom((T, root), ·) agrees for every rooted tree), or the two C-twins are.** This is
  the class FP of t4 §7 read on the ring: under H1 the twins are inequivalent in G, so every
  fixed-vertex card must merge the names of one twin pair.

#### C4.6 (what the cover layer adds: nothing at L = 2)

**Claim.** Let G, K be hypomorphic with a common involutive automorphism τ, L ≥ 1, and 𝔠 a class of graphs
of order n − L that is twist-blind on τ-invariant sets (G[U] ∈ 𝔠 ⟺ K[U] ∈ 𝔠 for τ-invariant U).
- (a) The number of pairs {D, τD} of L-sets with D ≠ τD and Y − D ∈ 𝔠 is the same for Y = G and Y = K, exactly.
- (b) For L = 2, if F = ∅ or K − f ≅ G − f for every f ∈ F (in particular if K is aligned): h_K(𝔠) = h_G(𝔠), exactly.
So for an aligned twist (the setting of ML) the parity C3.2(c) at L = 2 follows from Kelly's count
at order n − 2 and alignment at F, with equality instead of a parity; C3.5 then shows that G₁₆^Q is
not an aligned hypomorph without any cover argument (that it is not a hypomorph at all needs
C3.2(c) or C3.1(e), since F ≠ ∅ in G₁₆). C3.2 and C4.1 carry information of their own only for L ≥ 3, where (a) also contains the non-invariant sets that are not pure
sections (a full pair or a fixed vertex next to a half pair), and the cover count removes
exactly those, modulo 2 (modulo 2^r for involution-free classes).

**Argument.** (a) Kelly's induced count: Σ_{|D|=L} [Y − D ∈ 𝔠] agrees for G and K. The τ-invariant D contribute
equally (twist-blind), the others come in pairs {D, τD} with Y − τD ≅ Y − D. (b) The non-invariant 2-sets
are {f, u_j^±} (one pair {D, τD} for each (f, j); let m_Y be the number of (f, j) with Y − f − u_j ∈ 𝔠) and the pure
sections over S = {j, k} (the pairs {D, τD} are the (S, {c, −c}) counted by h_Y). So m_K + h_K = m_G + h_G by (a). If
K − f ≅ G − f, the decks of these two cards agree; in Σ_{w≠f} [Y − f − w ∈ 𝔠] the terms w ∈ F agree by
twist-blindness and the others are 2 Σ_j [Y − f − u_j ∈ 𝔠]; summing over f gives m_K = m_G. ∎

#### C4.7 (lens lemma: opposite cycles that share an edge contain a pair of twin routes)

Setting as in C4.4 (K = G^Q an aligned hypomorph, Q not a cut; only (V) is used). Let p: M̃ → M be the
double cover of M defined by Q: vertices (j, ±), an edge jk lifts to (j, ε)(k, ε) if jk ∉ Q and to (j, ε)(k, −ε) if
jk ∈ Q; ι is the sheet flip. A closed walk of M lifts to a closed walk iff it is Q-even. Write j^± := (j, ±).

**Claim.**
- (a) ℓ = min_j dist_M̃(j^+, j^−); for j ∈ H the geodesics from j^+ to j^− are the lifts of the 2 traversals from j of
  the members of 𝒵 through j; (V) says Σ_γ σ(γ) = 0 over these geodesics (σ(γ) the product of σ over p(γ)).
  Every member of 𝒵 is an isometric cycle of M.
- (b) (Lens.) Let j ∈ H and suppose two geodesics from j^+ to j^− of opposite signs share an interior
  vertex (for instance: two members of 𝒵 of opposite signs share an edge at j). Then there are
  Z_1, Z_2 ∈ 𝒵 through j with σ(Z_1) = −σ(Z_2), Z_1 = P_0 ∪ R_1, Z_2 = P_0 ∪ R_2, where P_0 is a path with at least one edge
  containing j, and R_1, R_2 are paths of equal length λ ≥ 2 joining the ends of P_0, internally disjoint
  from P_0 and from each other. D := R_1 ∪ R_2 is a Q-even cycle with σ(D) = −1.
- (c) (Dichotomy.) For every j ∈ H: either (b) applies, or no two members of 𝒵 of opposite signs
  through j share an edge at j (their lifted traversals from j^+ are internally disjoint).
  (V) alone does not exclude the second case in general: on the torus grid C_m □ C_m with the
  rows and the columns as the Q-odd m-cycles, rows positive and columns negative, (V) holds and
  no two opposite members share an edge (a pattern, not a claim about a graph G).

**Argument.** (a) A walk from j^+ to j^− projects to a Q-odd closed walk at j, of length ≥ ℓ, and a Q-odd
closed walk of length ℓ is a traversal of a member of 𝒵 (C4.4(a)). If two vertices of Z ∈ 𝒵 were joined
by a path of M shorter than both arcs of Z, the two cycles so formed would be shorter than ℓ and one
of them Q-odd. (b) Call a vertex y on a geodesic from j^+ to j^− *mixed* if two geodesics from j^+ to y
have opposite signs. j^− is mixed by (V). Γ ↦ ι(Γ reversed) is a sign-preserving involution of the set
of geodesics from j^+ to j^−, taking a vertex of layer t to one of layer ℓ − t. Let Γ_1, Γ_2 be opposite
geodesics through a common interior vertex w (layer t): their parts up to w have opposite signs
(w is mixed), or their parts after w have, and then ι(w) is mixed for the images of Γ_1, Γ_2. So, after
applying the involution if necessary, the least layer i of a mixed vertex y is < ℓ. Take geodesics γ_1, γ_2 from j^+ to y of opposite signs, sharing as long an
initial part as possible, and let z, in layer i_0 < i, be their last common vertex before y; then
(i_0, i) ≠ (0, ℓ). All geodesics from j^+ to z have one sign (i_0 < i), so the two segments seg_1, seg_2 of γ_1, γ_2 from
z to y satisfy σ(seg_1) σ(seg_2) = −1, and they are internally disjoint in M̃. With π the common part up to
z and δ a geodesic from y to j^−, Γ_m := π · seg_m · δ are geodesics from j^+ to j^− of opposite signs. Put
Z_m := p(Γ_m) ∈ 𝒵, P_0 := p(δ) ∪ p(π) (a path through j with ℓ − (i − i_0) ≥ 1 edges), R_m := p(seg_m), λ = i − i_0. R_m is internally
disjoint from P_0 because Z_m is a cycle. If R_1 and R_2 had a common interior vertex k, the lifts would
pass through (k, ε) in layer t_1 and (k, −ε) in layer t_2; the parts of R_1 and R_2 from p(z) to k then form a
Q-odd closed walk of length t_1 + t_2 − 2i_0, and the parts from k to p(y) one of length 2i − t_1 − t_2; both
lengths are ≥ ℓ, so 2i − 2i_0 ≥ 2ℓ, that is (i_0, i) = (0, ℓ): excluded. D lifts to the closed walk seg_1 · seg_2^{−1}, so
it is Q-even, and λ ≥ 2 since M is simple. (c) If two opposite members share the edge jj_1, their
traversals from j through j_1 lift to geodesics sharing the vertex above j_1. For the torus: each
vertex lies on one row and one column. ∎

Reading. In a lens the two routes R_1, R_2 are twin routes in the sense of C4.5: Theorem K with two
tags sees only products (difference of a tag along R_1 and R_2) × (difference along another lens),
so every lens is subject to an "expensive names" inequality of the type of C4.5(b) against
every other lens on the same cycles. In cycle rank 3 the two lenses are the two digons (C4.4).

#### C4.8 (the twist on a negative digon is an exchange of the two routes; symmetric holes)

**Claim.**
- (a) (Exchange form; no hypomorphy, no H1.) Let G have the involutive automorphism τ, let a, b ∈ I and let
  A_1, A_2 be internally disjoint a–b paths of M of equal length p ≥ 2 with σ(A_1 ∪ A_2) = −1. Let Q_0 := {e_1, e_2},
  e_s the edge of A_s at b, and let 𝓡_A ⊆ E(G) be the 4p edges of G in the 2p matching blocks along A_1 and A_2.
  After relabelling sheets by a suitable π_U (so that σ = + on A_1 ∪ A_2 except σ(e_2) = −), let θ be the
  involution of V with u_{A_1[i]} ↔ u_{A_2[i]}, u′_{A_1[i]} ↔ u′_{A_2[i]} (1 ≤ i ≤ p − 1) and the identity elsewhere. Then

      θ(G^{Q_0}) = 𝓡_A ∪ θ(G ∖ 𝓡_A) =: Ex_A(G),

  the graph in which the two routes keep their own route blocks and exchange every other
  adjacency (to F, to pairs off the routes, complete blocks, inner edges).
- (b) Let M ⊇ R(p, q; e, f) with D_1, D_2 Q-even, W_st Q-odd and σ(D_1) = σ(D_2) = −1 (C4.4(c)), and let Q_0^C be the set of
  the two edges of C_1, C_2 at c. If Q + Q_0 ∈ Cut(M) then G^Q ≅ Ex_A(G); if Q + Q_0^C ∈ Cut(M) then G^Q ≅ Ex_C(G); both
  hold when every cycle of M lies in the ring. So when M has cycle rank 3, ML is the statement:
  under H1, **the graph obtained by exchanging the outside attachments of the two A-routes is
  not a hypomorph of G** (it is never isomorphic to G, Q being no cut). For R(2, 2; 0, 0), hubs a, b,
  sheets labelled so that σ(aX) = + for the four route pairs X, and s_X := σ(bX): G^{Q_0} is G with s_{A_1}, s_{A_2}
  exchanged, so G^Q and G differ only in which A-twin has the same sign at b as which C-twin
  (the co-wiring {A_1C_1 | A_2C_2} against {A_1C_2 | A_2C_1}).
- (c) (Symmetric holes.) Let I_1 be a component of M, Q ⊆ E(M[I_1]) not a cut, K = G^Q aligned. For every
  v ∈ V ∖ P_{I_1} (a fixed vertex, or a vertex of a pair in another component): π_{I_1} restricts to an
  involutive automorphism of G − v with matching graph M[I_1] and the same signature, and
  (G − v)^Q = K − v ≅ G − v. Hence identity (K) of t4 §6.2 holds in G − v with left side 0 for all rooted trees,
  without budget: for every sequence (κ_1, …, κ_ℓ) of stable colours of G − v the signed number of
  traversals (j_1, …, j_ℓ) of Q-odd ℓ-cycles with u_{j_m} of colour κ_m is 0; and the stable colouring of
  G − v is not discrete on the π_{I_1}-orbits. If the Q-odd ℓ-cycles are the four winding cycles
  of a ring with single-pair routes, then **in G − v the two A-twins have the same stable colour, or
  the two C-twins have**: every vertex outside P_{I_1} is critical for the name of one twin pair.

**Argument.** (a) π_U(Y^Q) = Y^{Q+δ(U)} = (π_U Y)^Q, so relabelling commutes with twisting. Switch successively at
A_1[1], …, A_1[p−1], b, A_2[1], …, A_2[p−1] to make the edges of A_1 and all edges of A_2 but e_2 positive; then
σ(e_2) = σ(A_1 ∪ A_2) = −1. In G^{Q_0} the signs on the routes are: e_1 negative, all others positive. θ carries the
block at position i of A_2 to that of A_1 and conversely (the blocks at a and b included, a and b being
fixed), so the route blocks of θ(G^{Q_0}) have e_1 positive and e_2 negative, as in G: θ maps the route
edges of G^{Q_0} onto 𝓡_A. Off the route blocks G^{Q_0} and G have the same edges, G ∖ 𝓡_A, which θ moves to θ(G ∖ 𝓡_A).
(b) If Q + Q_0 = δ(U), then π_U(G^Q) = G^{Q+δ(U)} = G^{Q_0} as labelled graphs (the checked
`found_matching_twist_normal_form`), and (a) applies; the same for the digon D_2 with hub c and Q_0^C. Q + Q_0
meets D_1 (even + 2), D_2 (even + 0) and W_st (odd + 1) evenly, and Q + Q_0^C likewise; these cycles span the cycle
space of the ring, and an edge set meeting every cycle of M evenly is a cut. For R(2, 2; 0, 0): C4.4(c)
gives s_{A_1} = −s_{A_2}, s_{C_1} = −s_{C_2}, and twisting the two blocks bA_1, bA_2 exchanges s_{A_1} and s_{A_2}.
(c) π_{I_1} ∈ Aut(G) ∩ Aut(K) fixes v. Its pairs in G − v are the P_j, j ∈ I_1; a fixed vertex is adjacent to both
or none of P_j (for a vertex of P_k, k ∉ I_1, the block jk is not a matching block). K − v = G^Q − v = (G − v)^Q since
the twisted blocks lie inside P_{I_1}, and K − v ≅ G − v is alignment. (K) is an identity for any graph with
involution; its left side vanishes for isomorphic graphs. The functions t_T of G − v span the
functions constant on stable colour classes (they separate the classes and are closed under
products), which gives the colour form. If the stable colouring were discrete on orbits, the
indicator sequence of one traversal would give σ(Z) = 0. On the ring, C4.5(b) without the budget
gives δ_A ≡ 0 or δ_C ≡ 0 on all tree counts of G − v. ∎

Remarks.
- (c) for v ∈ F is the class FP of t4/t5, and for an M-isolated pair it is the "widow as a fixed point"
  of `deep/marking_survives` C2.5; the statement for a whole foreign component is the same argument.
  If Q is a cut on every component but I_1, replace Q by Q ∩ E(M[I_1]) (a partial swap off P_{I_1} preserves
  alignment). (c) is empty when M is connected and F = ∅.
- (b) names the object of O4.1: two routes whose outside attachments can be exchanged without
  the deck noticing. By C4.5 the attachments must agree on all rooted trees with ≤ |I| − ℓ edges;
  by (c) every outside vertex must be critical for one of the two names.

#### C4.9 (a ring with single-pair routes forces a thin tree filtration)

Setting of C4.5(b), (c): K = G^Q hypomorphic to G with common τ, H1, Q not a cut, the Q-odd ℓ-cycles of M are the
four winding cycles of a ring with single-pair routes, σ(W_st) = ε x_s y_t. Functions on Ω carry the inner
product ⟨g, g′⟩ := Σ_x |x| g(x) g′(x) (|x| ∈ {1, 2} the orbit size); Ā is self-adjoint for it, because |x| a_xy is the
number of edges between the orbits x and y. δ_A := e_{A_1} − e_{A_2}, δ_C := e_{C_1} − e_{C_2}, so ⟨δ_A, g⟩ = 2 δ_A(g). Put

    k* := min(k_A, k_C) − 1   (≥ |I| − ℓ by C4.5(c)),    𝒦_j := span{Ā^i δ_A, Ā^i δ_C : 0 ≤ i ≤ j},    c_0 := N − 3 − k*   (≤ |F| + ℓ − 3).

**Claim.**
- (a) 𝒫_{k*−j} ⊥ 𝒦_j for 0 ≤ j ≤ k*.
- (b) dim 𝒦_j ≥ j + 2 for 0 ≤ j ≤ k* + 1.
- (c) (Thin filtration.) k + 1 ≤ dim 𝒫_k ≤ k + 1 + c_0 ≤ k + |F| + ℓ − 2 for every 0 ≤ k ≤ k*; in particular for every
  k ≤ |I| − ℓ. Hence c_0 ≥ 0, that is min(k_A, k_C) ≤ N − 2. For F = ∅ and ℓ = 4: **dim 𝒫_k ∈ {k + 1, k + 2} for all
  k ≤ |I| − 4**; for example the eight tree counts with at most three edges, 1, deg, deg², deg³, w_2, w_3, deg·w_2,
  Ā(deg²), span at most five dimensions.
- (d) (Degrees nearly decide everything cheap.) Let g ∈ 𝒫_j with j + c_0 ≤ min(k*, D − 1). Then there is a
  polynomial P_0 ≠ 0 of degree ≤ c_0 with P_0(deg)·g a polynomial in deg: **g is constant on every degree
  class except at most c_0 of them.** For F = ∅, ℓ = 4, k* = |I| − 4: the neighbour-degree sum w_2 (if D ≥ 4 and |I| ≥ 7), and
  every tree count with j ≤ min(|I| − 5, D − 2) edges, is a function of the degree outside one
  degree class.
- (e) (Class statement.) Under H1, if dim 𝒫_k ≥ k + |F| + ℓ − 1 for some k ≤ |I| − ℓ, then no twist G^Q whose Q-odd
  ℓ-cycles are the four winding cycles of a ring with single-pair routes is an aligned hypomorph of G.

**Argument.** (a) Ā𝒫_m ⊆ 𝒫_{m+1} (Ā t_T = t_{T′}, T′ = T with a new root joined to the old one). For g ∈ 𝒫_{k*−j} and i ≤ j:
⟨Ā^i δ_A, g⟩ = ⟨δ_A, Ā^i g⟩ = 0, since Ā^i g ∈ 𝒫_{k*} and k* < k_A; the same for δ_C.
(b) dim 𝒦_0 = 2. If 𝒦_{j+1} = 𝒦_j for some j ≤ k*, then 𝒦_j is Ā-invariant, hence so is 𝒦_j^⊥, which contains 1 by (a)
(1 ∈ 𝒫_0 ⊆ 𝒫_{k*−j}); so 𝒦_j^⊥ contains every walk vector and ⟨δ_A, w_k⟩ = 0 for all k. The A-twins have equal
degrees (C4.5(c)), so no element of 𝒰 = 𝒲 + span{degree-class indicators} separates them, against H1.
So the chain 𝒦_0 ⊊ 𝒦_1 ⊊ … ⊊ 𝒦_{k*+1} is strict.
(c) By (a), (b): dim 𝒫_k ≤ N − dim 𝒦_{k*−k} ≤ N − 2 − k* + k. The lower bound: w_0, …, w_k are linearly independent for
k ≤ r − 1, and k* ≤ k_A − 1 ≤ r − 2 (C4.5(c)). At k = k* the two bounds give k* ≤ N − 3. The list of eight is the
list of rooted trees with at most three edges.
(d) 𝒟_m := span{1, deg, …, deg^m} ⊆ 𝒫_m has dimension m + 1 for m ≤ D − 1. With m := j + c_0: 𝒟_m and the c_0 + 1 functions
deg^i·g (i ≤ c_0) lie in 𝒫_m, of dimension ≤ m + 1 + c_0; so the deg^i·g are linearly dependent modulo 𝒟_m:
P_0(deg)·g ∈ 𝒟_m. On a degree class with P_0(d) ≠ 0, g equals a function of d divided by P_0(d).
(e) is (c) read backwards, with C4.5 and C4.4(a) for the product signs (aligned twists). ∎

Remarks.
- Reading. Colour refinement of the quotient must be as slow as it can be: each further tree
  edge adds one dimension (at most |F| + ℓ − 2 more in total), for about |I| steps. Generic graphs
  have dim 𝒫_k = N after a few edges. The graphs that survive resemble the long-refinement graphs,
  in which every refinement round splits exactly one class (Kiefer–McKay, cited below,
  UNVERIFIED); whether a ring with negative digons can sit in such a graph under H1 is O4.1.
- (a), (b) with Schur multiples: 𝒫_{k*−j} is also orthogonal to h·Ā^i δ for h ∈ 𝒫_{j−i} (pointwise product),
  so the module generated by δ_A, δ_C under Ā and cheap multiplications also has dimension ≤ j + 2 + c_0 at
  level j. For c_0 = 0 this forces Ā δ_A, Ā δ_C, δ_A, δ_C to be linearly dependent: off the four twins the row
  differences of the two twin pairs are proportional, possibly with factor 0 (the outside world
  names A_1 against A_2 exactly as it names C_1 against C_2, up to a factor, or it does not name one
  of the pairs at all and that pair is told apart only through the four twins themselves).
  Proof of the orthogonality: ⟨h·Ā^i δ, g⟩ = ⟨δ, Ā^i(h·g)⟩ and Ā^i(h·g) ∈ 𝒫_{k*} for g ∈ 𝒫_{k*−j}.

#### C4.10 (bridge tests: joint names are free; the K_{2,4} ring is excluded when F = ∅)

Setting of C4.5(b): K = G^Q hypomorphic to G with common τ, Q not a cut, the Q-odd ℓ-cycles of M are the four
winding cycles of a ring R(2, 2; e, f), σ(W_st) = ε x_s y_t. For a matrix B on Ω put Δ(B) := Σ_{s,t} x_s y_t B_{A_s C_t}; with the
inner product of C4.9, ⟨δ_A, Ā^m δ_C⟩ = 2 Δ(Ā^m). **Walk depths:** κ_A := the least k with w_k(A_1) ≠ w_k(A_2), κ_C likewise
(κ_A ≥ k_A, κ_C ≥ k_C; ∞ if there is none).

**Claim.**
- (a) (Chord and theta tests.) Δ(Ā^m) = 0 for 1 ≤ m ≤ min(e, f) + 2. For m = 1: the four blocks A_sC_t (empty or
  complete) have zero mixed difference; for m = 2: so have the numbers of 2-walks from A_s to C_t.
- (b) (Tagged 2-bridge.) Σ_y (a_{A_1 y} − a_{A_2 y}) g(y) (a_{y C_1} − a_{y C_2}) = 0 for every g ∈ 𝒫_k with k ≤ n − ℓ − 2. Under H1:
  **for every orbit y, a_{A_1 y} = a_{A_2 y} or a_{C_1 y} = a_{C_2 y}**: no orbit tells both twin pairs apart by adjacency.
- (c) (Walk form of C4.5(b).) κ_A + κ_C ≥ n − ℓ. Under H1 both twin pairs have equal degrees and
  κ_A, κ_C ≤ r − 1.
- (d) (Moments.) Under H1 let d_A := N − κ_A, d_C := N − κ_C, so d_A + d_C ≤ |F| + ℓ by (c). If r = N, there are a
  positive measure ν on the N eigenvalues of Ā and real polynomials u_A, u_C of exact degrees d_A − 1, d_C − 1
  with ⟨δ_A, Ā^m δ_C⟩ = ∫ t^m u_A u_C dν for all m ≥ 0. With (a): d_A + d_C ≥ min(e, f) + 5.
- (e) **(Class statement.) Under H1 and F = ∅ no aligned hypomorph G^Q with Q not a cut has Q-girth 4
  and Q-odd 4-cycles forming exactly the four cycles of a K_{2,4} ring. By C4.4(c): for F = ∅ and
  ℓ = 4 the union of the Q-odd 4-cycles is disconnected or has cycle rank ≥ 4.**

**Argument.** Lemma X (t4 §6.1) with A^s(u, v) = a_{[u][v]} / |[v]| ([v] the orbit of v), so that a path of length m with
free interior contributes (A^s)^m(u, v) = (Ā^m)_{[u][v]} / |[v]|, a pendant path w_i([u]), a pendant tree t_T([u]); and
the difference hom(H, K) − hom(H, G) is −2 times the sum, over the cycles C of H of length ℓ and the
bijections ψ of C onto a Q-odd ℓ-cycle Z, of σ(Z) times these weights of the rest of H, provided H has
no cycle longer than ℓ (longer even subgraphs do not occur below).
(a) H := the theta graph with branch vertices p, p′ and paths P_1, P_2, P_3 of lengths e + 2, f + 2, m; its
cycles P_i ∪ P_j have lengths ℓ, e + 2 + m, f + 2 + m ≤ ℓ. For C = P_1 ∪ P_2 mapped onto W_st, p and p′ go to two
vertices at ring distances e + 2 and f + 2; the weight (Ā^m)_{[ψp][ψp′]} / |·| involves both s and t only for
{ψp, ψp′} = {A_s, C_t}, and every other placement is killed by Σ_s x_s = Σ_t y_t = 0. So this cycle contributes
c ε Δ(Ā^m) with c > 0 (Ā^m_{xy}/|y| is symmetric). If m = e + 2, the cycle P_2 ∪ P_3 also has length ℓ, and
the same computation with the free path P_1 of length e + 2 = m gives c′ ε Δ(Ā^m), c′ > 0; likewise
P_1 ∪ P_3 if m = f + 2. Kelly's lemma (ℓ + m − 1 < n) gives (c + c′ + c″) Δ(Ā^m) = 0.
(b) H := the theta graph with m = 2 and a rooted tree T (≤ k edges) at the middle vertex z of P_3;
ℓ + 1 + k ≤ n − 1. The cycle P_1 ∪ P_2 contributes c ε Σ_y Σ_{s,t} x_s y_t a_{A_s y} g(y) a_{y C_t} / 2, g = t_T. If f = 0 the cycle P_1 ∪ P_3
has length ℓ; ψz is then the ring vertex between ψp and ψp′, and since A_s and C_t are not adjacent
on the ring, both s and t occur only for {ψp, ψp′} = {A_s, C_t}, ψz = a: the contribution is c′ ε g(a) Δ(Ā²) = 0
by (a). The same for P_2 ∪ P_3 if e = 0. Under H1 the indicator of an orbit y lies in 𝒫_{N−1}, and
N − 1 ≤ n − ℓ − 2 because |I| ≥ ℓ + 2.
(c) H := C_ℓ with pendant paths of lengths i, j at the two positions of A and C: Lemma X gives, for
i + j ≤ n − 1 − ℓ, δ_A(w_i) δ_C(w_j) + δ_A(w_j) δ_C(w_i) = 0 (C4.5(a) for paths). If κ_A + κ_C ≤ n − 1 − ℓ, take i = κ_A, j = κ_C: for κ_A < κ_C
the second product vanishes and the first does not; for κ_A = κ_C the sum is 2 δ_A(w_κ) δ_C(w_κ) ≠ 0. Under H1: if
deg A_1 ≠ deg A_2 then κ_A = 1, κ_C ≥ n − ℓ − 1 > N − 1 ≥ r − 1, so no walk vector separates the C-twins, H1 forces
deg C_1 ≠ deg C_2, κ_C = 1: contradiction. So degrees agree and H1 separates each twin pair by a walk
vector, w_k with k ≤ r − 1.
(d) Ā is self-adjoint; r = N means N simple eigenvalues θ_i with unit eigenvectors v_i and c_i := ⟨1, v_i⟩ ≠ 0.
Put a_i := ⟨δ_A, v_i⟩. ⟨δ_A, w_k⟩ = Σ_i θ_i^k c_i a_i vanishes for k < N − d_A, so c_i a_i = u_A(θ_i) / ω′(θ_i) with ω(t) = Π(t − θ_i) and
deg u_A ≤ d_A − 1 (the functionals f ↦ Σ_i θ_i^j f(θ_i)/ω′(θ_i), j < d, span the annihilator of the polynomials of
degree < N − d, since Σ_i θ_i^k / ω′(θ_i) = 0 for k ≤ N − 2 and = 1 for k = N − 1); ⟨δ_A, w_{κ_A}⟩ ≠ 0 makes the degree
exact. The same for C. Then ⟨δ_A, Ā^m δ_C⟩ = Σ_i θ_i^m a_i ⟨δ_C, v_i⟩ = Σ_i θ_i^m u_A(θ_i) u_C(θ_i) ν_i, ν_i := (c_i ω′(θ_i))^{−2} > 0. If d_A + d_C − 2 ≤ m_0 :=
min(e, f) + 2, then u_A u_C is ν-orthogonal to itself by (a) (and ⟨δ_A, δ_C⟩ = 0), so it vanishes at all N > 2
eigenvalues: impossible for a non-zero polynomial of degree ≤ m_0 < N.
(e) F = ∅: n = 2N, Ā is a symmetric matrix, ℓ = 4 forces e = f = 0, (V) gives the product signs. By (c)
κ_A + κ_C ≥ 2N − 4 and κ_A, κ_C ≤ r − 1, so r ≥ N − 1. If r = N: d_A + d_C ≤ 4 < 5, against (d). If r = N − 1: κ_A = κ_C = N − 2 = r − 1,
ℝ^Ω = 𝒲 ⊕ ℝv with Āv = θ_v v, and on the r simple eigenvalues of Ā|_𝒲 the argument of (d) gives constants
u_A, u_C ≠ 0; so for m = 0, 1, 2:  u_A u_C ∫ t^m dν + θ_v^m ⟨δ_A, v⟩⟨δ_C, v⟩ = 0. With w := −⟨δ_A, v⟩⟨δ_C, v⟩ / (u_A u_C) this reads
∫ dν = w, ∫ t dν = w θ_v, ∫ t² dν = w θ_v², hence ∫ (t − θ_v)² dν = 0 for a positive measure on r ≥ 2 points:
impossible. ∎

Remarks.
- What is used in (e): alignment (for (V)), Kelly's lemma for three kinds of test graph (C_4 with
  two pendant paths at antipodal vertices, at most n − 1 vertices; the diamond; K_{2,3}), and H1
  only through "each twin pair is separated by degree or by a walk vector". The two budgets
  meet exactly: two walk names cost 2N − 4 ≥ n − 4, and three joint moments cost nothing.
- Why joint names are free: a bridge between the A-position and the C-position is a relation
  between an A-twin and a C-twin, and the product pattern is blind only to functions of the
  form α_s + β_t. C4.5 used two one-point names; (a), (b) use two-point names.
- F ≠ ∅ or a connector (max(e, f) ≥ 1): (d) leaves the window min(e, f) + 5 ≤ d_A + d_C ≤ |F| + ℓ, which is
  non-empty exactly when |F| + max(e, f) ≥ 1. Each further clean moment Δ(Ā^m) = 0 would shrink it by
  one. For m > min(e, f) + 2 the theta graph has cycles longer than ℓ and inner edges and longer
  Q-odd cycles enter; (b) (all of Ā·diag(g)·Ā, not only m = 2) is not yet used in (d). O4.1 now
  reads: close this window.
- Check on G₁₆ (F ≠ ∅, not a hypomorph): the rows of R_0, R′_0 differ at f, f′ only and those of R_1, R′_1 at m
  only, so (b) holds there; (c) fails (κ_A = 3, κ_C = 1), which is C3.1(e).
- Hand check of the constant in (a), m = 2, e = f = 0 (as t4 checks (K) on C₆; a check of an identity,
  not evidence for anything). Lemma X gives hom(K_{2,3}, G^Q) − hom(K_{2,3}, G) = −12 ε Δ(Ā²) (three cycles, four
  placements each, weight ½). Take the 14-vertex lift of the K_{2,4} ring (σ(aX) = +, s = (+, −, +, −), no
  other blocks) plus one pair y with complete blocks to A_1 and C_1; Q = {bA_1, bA_2}; ε = 1, Δ(Ā²) = 4.
  hom(K_{2,3}, ·) = Σ_{(p,p′)} codeg(p, p′)³, and only pairs over (A_s, C_t) change: the four codegrees are
  (4, 4, 2, 2) → (3, 3, 3, 3) over (A_1, C_1), (1, 1, 1, 1) → (2, 2, 0, 0) over (A_1, C_2) and (A_2, C_1), (2, 2, 0, 0) → (1, 1, 1, 1) over
  (A_2, C_2); with both orders: 2(108 − 144) + 2·2(16 − 4) + 2(4 − 16) = −72 + 48 − 24 = −48 = −12·4.

#### Where the sitting was blocked, and the three sub-routes

After C4.4–C4.5 the residual of this line has a sharp minimal form: a ring of two digons whose
twin routes are tree-equivalent to depth about |I|, in a graph where H1 separates them by
walks of length < N. Every statement of Sittings 1–3 and C4.1–C4.3 is consistent with such a
ring (C4.3(d)(iii) for the cut-code form; C3.1 for the partition layer). I could neither
exclude it under H1 nor build it. Three ways on:

- **(α) Kill deep twins algebraically.** C4.5(c) says 𝒫_{|I|−ℓ} ⊆ {δ_A, δ_C}^⊥, a subspace of codimension 2 of
  the functions on Ω, while the walk vectors of length < r ≤ N leave it. 𝒫_k is closed under
  products (sizes add) and under g ↦ Āg (size + 1), so a space of dimension ≥ |I| − ℓ + 1 that is
  nearly closed under multiplication sits inside a hyperplane pair. A statement of the kind
  "if 𝒫_k ⊥ δ and dim 𝒫_k ≥ N − c then 𝒫_∞ ⊥ δ" would finish the single-route ring; I have no argument,
  and for F ≠ ∅ the window is wider (N − 1 against |I| − ℓ + 1). **Pursued through C4.5 and C4.9; the
  result is a strong necessary condition (thin filtration), not a contradiction.** The next
  step, not written out as a claim: classify thin filtrations. In the extreme case 𝒫_k = 𝒲_k
  (c_0 = 0) one gets 𝒲_k = span{1, deg, …, deg^k} for k < D, and for a vertex x the number of neighbours in
  the degree class of d_t has the form φ_t(deg x) + λ_t ψ(x) with one function ψ on Ω and
  λ_t = λ / Π_{s≠t}(d_t − d_s) (Ā must map polynomials of degree ≤ D − 2 in deg into polynomials in deg, and
  not all of them, by H1 and D ≤ N − 2). Whether such a one-parameter neighbourhood law can carry
  two negative digons with twins is a finite-dimensional question I did not reach.
  **Afterwards the route did close one case** (C4.10): one-point names are expensive, but
  two-point names (bridges) are free, and for F = ∅, ℓ = 4 the two budgets leave no room.
- **(β) One hole pays for one name.** At a hole x adjacent to exactly one twin of a pair (or at
  f ∈ F, last remark of C4.5) the card names that pair by a card degree. What is then needed
  is a Q-blind name of the other pair inside the card; t4 Theorem QB gives depth ⌈ℓ/2⌉ − 1 only, and
  beyond it the card tags are different functions on K − x and G − x. For f ∈ F the answer is
  complete (one twin pair merges in G − f); for pair holes it is the marking problem of
  `deep/marking_survives`.
- **(γ) The cover layer with L ≥ 3 on the ring.** By C4.6 two holes give nothing beyond the
  cards. With holes on both twin routes and a third hole, C4.1 counts half-deleted graphs
  modulo 2^r with no rigidity hypothesis on K, but the class has to recognise which twins carry
  the holes, and with deep twins no cheap class does. Not evaluated.

Verdict for the line after four sittings. R4 now has: the Gauss-sum layer; the partition and
cover layers of order n with their group refinement (C4.1) and cut-code form (C4.3); and a
normal form of the minimal obstruction (C4.4, C4.5, C4.7–C4.9). None of the layers sees a ring of
two digons with deep twins, and nothing here shows that such a ring is compatible with H1 and
alignment. The decision between proof and counterexample for ML is where it was; what changed
is that the first open case is now one explicit configuration (exchange of two twin routes,
C4.8) with one explicit inequality (C4.5) and one explicit rigidity (thin filtration, C4.9).
For F = ∅ and ℓ = 4 that configuration is excluded on paper (C4.10(e)); what remains of cycle
rank 3 is F ≠ ∅, rings with connectors, and routes longer than one pair. My estimate, no more
than that: the same two-budget argument should extend, each new clean bridge moment removing
one unit of |F| + max(e, f); the obstacle is the bookkeeping of longer even subgraphs.

#### Open after Sitting 4

- **O3.4: answered** by C4.1(c) and C4.2 (subject to the referee): yes, modulo 2^r for
  involution-free classes; no for twist-blind classes with involutions.
- **O4.1 (replaces O3.1; the first open case).** Exchange form (C4.8(b)): can G and Ex_A(G) be aligned
  hypomorphs under H1? By C4.9 such a G has a thin tree filtration (dim 𝒫_k ≤ k + |F| + ℓ − 2 up to
  k = |I| − ℓ) and still 𝒰 = Fix(τ); is a ring with two negative digons compatible with that? **For
  F = ∅, ℓ = 4: no (C4.10(e)).** Open: the window min(e, f) + 5 ≤ d_A + d_C ≤ |F| + ℓ of C4.10(d), that is
  |F| + max(e, f) ≥ 1. Needed: Δ(Ā^m) = 0 for m > min(e, f) + 2 with the corrections from inner edges and
  longer Q-odd cycles, or a use of the pointwise form C4.10(b) inside the moment argument; and
  the non-main part when r < N. In detail: H1, M ⊇ R(2, 2; e, f) carrying all Q-odd ℓ-cycles. Can the
  two twin pairs satisfy k_A + k_C ≥ n − ℓ (C4.5(b)), or is this incompatible with H1? Sub-question for
  F ≠ ∅: every G − f merges one twin pair (last remark of C4.5); is that compatible with H1 in G?
- **O4.2.** C4.5(b) for routes with more than one interior vertex: remove the palindromic
  exception of C4.5(a) (an orientation-breaking third tag, or the gadgets with short cycles).
- **O4.3.** Cycle rank 4 and beyond: which (V)-patterns exist besides rings with more gadgets,
  the K_{3,3}-type pattern and the torus pattern of C4.7(c)? Does C2.2(d) or C2.5 exclude the lens-free
  case of C4.7(c)?
- **O4.4.** A class 𝔠 without involutions and an L ≥ 3 for which h_G(𝔠)/2^{r−1} is odd and computable
  from the base alone (without the rigidity hypothesis of (HSU′)).
- O3.2: at L = 2 there is nothing beyond the 2-deck (C4.6); a formula for L ≥ 3 is open. O3.3,
  O2.2, O2.4 unchanged.
- **Class statements that could become children of a reduction:** (HSU′) of C4.2 (replaces (HSU));
  C4.3(d)(i) (σ balanced, M connected); C4.4(b) in the form "if G^Q is an aligned hypomorph and the
  union of the shortest Q-odd cycles has a component of cycle rank ≤ 2, then Q is a cut";
  **C4.10(e)** ("H1, F = ∅, Q-girth 4, Q-odd 4-cycles connected of cycle rank 3: no aligned hypomorph").
  C4.10(e) should be refereed first: it is the only statement here that removes a whole case.

#### Lean cost

- C4.1(a): a finite group action on a `Finset` of pairs of `Finset V`. Orbit–stabiliser and the class
  equation are in Mathlib: `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`
  (GroupTheory/GroupAction/Quotient.lean), `MulAction.card_eq_sum_card_group_div_card_stabilizer`
  (GroupTheory/GroupAction/CardCommute.lean), `IsPGroup.card_modEq_card_fixedPoints`
  (GroupTheory/PGroup.lean). The statement modulo 2|Γ| needs the two-size orbit count by hand:
  medium. For Γ of order 2 it is the checked `kelly_fixed_point_parity` pattern
  (`Equiv.Perm.card_fixedPoints_modEq`). The deck-determination of |𝒳| is C3.2(a): medium, on the
  checked `conj_kelly_ulam__disconnected__kelly_induced_count`.
- C4.2: the normal form is a finite case analysis on one matching block, as in the checked
  `found_matching_twist_normal_form` and `found_matching_twist_iso_cut`; then three lines on C4.1. Medium.
- C4.3: (a), (b) are bookkeeping on C4.1. The MacWilliams form (13) needs the cut and cycle
  spaces over 𝔽₂; Mathlib has no cycle space for `SimpleGraph` (grep for `cycleSpace` finds nothing):
  state (c) as the congruence of the two weight enumerators and leave (13) on paper. (d)(i) is a
  cheap class statement once (b) is there.
- C4.4: (a) is a lift count for closed walks, the same shape as Theorem K; needs hom counts of C_ℓ
  via `SimpleGraph.Walk` or `adjMatrix` powers (`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`) and
  Kelly for them: high. (b), (c) need cycle rank and a classification of small multigraphs; Mathlib
  has `SimpleGraph.IsAcyclic`, `IsBridge` and walks, but no cycle rank: high. Only the corollary
  "rank ≤ 2 implies cut" is a plausible Lean target, and even that wants the thread calculus.
- C4.5: on top of Theorem K (high, t4 §11); the linear algebra of (b) is `Submodule` union of two
  proper subspaces (`Submodule.eq_top_of_...` is not there in this form; a direct two-vector argument
  is short). C4.6: Kelly's induced count and a pairing: low. C4.7: a double cover and geodesics
  (`SimpleGraph.dist`): medium-high; not a priority. C4.8(a): an explicit `Equiv.Perm V` and a case
  split on the route blocks, in the style of the checked `found_matching_twist_normal_form`: low to
  medium, and a natural first Lean statement for the ring. C4.8(c): the restriction of π_{I_1} to a
  card (`SimpleGraph.induce`, `SimpleGraph.Iso`) is low; the colour form needs colour refinement,
  which Mathlib lacks (t4 §11): state it with tree counts only. C4.9: pure linear algebra on top
  of C4.5 (`LinearMap.BilinForm.finrank_add_finrank_orthogonal`, `Submodule.finrank_mono`, a strictly
  increasing chain of submodules); low once C4.5 exists, which it does not. C4.10: (a)–(c) are
  Lemma X on four small test graphs (hom counts as sums of products of `SimpleGraph.adjMatrix`
  entries, `Finset.prod_add`, `Finset.sum_involution`, Kelly for hom counts): high, as Theorem K.
  (d), (e) are finite-dimensional spectral theory: `Matrix.IsHermitian.spectral_theorem` or
  `LinearMap.IsSymmetric.eigenvectorBasis`, Lagrange interpolation (`Lagrange.interpolate`), and a
  positive quadratic form; medium, and independent of graphs: the linear-algebra lemma "LA"
  (symmetric Ā, vectors δ_A, δ_C with three vanishing moments and κ_A + κ_C ≥ 2N − 4 cannot both be
  non-orthogonal to the Krylov space of 1) can be stated and built on its own.

#### Where this could break

- C4.1: the point to check is "stabilisers meet Γ trivially": it uses that g fixes D_1 and D_2
  setwise, that D_1 ∩ D_2 = ∅, and in case (i) that some power of g is an involution (Γ a 2-group).
  For classes with involutions the statement is false in general. (c) uses that every non-trivial
  element of Γ_M is some π_U and that a pure section invariant under π_{I_a} misses I_a.
- C4.2: "orbit-preserving" is required for every vertex, as in C3.3(b). The hypothesis may be
  empty on the residual of ML; nothing here bounds that.
- C4.3: the convention σ(jk) = + iff u_j ~ u_k; the identification Y − sec_{−c}(I) ≅ X⟨N_Y + δ(U_c)⟩ forgets inner
  edges (they join the two sheets) and counts a complete block once. (13) rests on 𝒞^⊥ = Cut(M).
- C4.4: (a) uses that a closed sub-walk of fewer than ℓ matching or inner steps is Q-even, and that
  P_Y(v) counts walks through v at least once (not rooted walks). (c) is a case analysis; the
  list of loopless bridgeless multigraphs with Σ(deg − 2) = 4 and the two K_4 cases are the places to
  re-check. 𝒵_0 is a set of cycles of H_0, but H_0 need not be an induced subgraph or a block of M:
  chords of M between vertices of H_0 are allowed and are invisible to (b), (c).
- C4.5: rests on Theorem K of t4 §6.2 (paper, not refereed in this notebook) and on the bound
  κ ≤ max(r, D) − 1 of t4 §6.3. The hypothesis "the four winding cycles are all the Q-odd ℓ-cycles of M"
  is needed for Λ; with further components of H the tags can no longer be restricted to one ring.
  The reading "private decorations cannot be expensive" is a heuristic, not a claim.
- C4.7: the exchange of the two ends by ι and reversal; the case (i_0, i) = (0, ℓ) is genuinely
  excluded from (b).
- C4.8: (a) is exact but only for the representative Q_0; for M with cycles outside the ring the
  hypothesis Q + Q_0 ∈ Cut(M) is a real restriction (Q may also be odd on longer cycles elsewhere).
  (c) needs Q inside one component and v outside it; "same stable colour ⟺ equal rooted tree
  counts" is the cited fact (UNVERIFIED source), the algebra step is elementary.
- C4.9 inherits every hypothesis of C4.5 (single-pair routes, the ring carries all Q-odd ℓ-cycles,
  Theorem K). Points to re-check: self-adjointness of Ā for the weighted product; that 1 ∈ 𝒦_j^⊥;
  that H1 with equal twin degrees gives separation by a walk vector. The bound is an upper bound
  on dim 𝒫_k only for k ≤ k*; nothing is claimed above k*. It is a necessary condition, not a
  contradiction: I have no argument that thin filtrations and H1 exclude a ring.
- C4.10 is the claim to attack first. Places to check: (i) the weights A^s(u, v) = a_{[u][v]}/|[v]| and
  the symmetry of (Ā^m)_{xy}/|y|; (ii) in (a), that every cycle of the theta graph has length ≤ ℓ and
  that all three contributions have the same sign ε and positive coefficients; (iii) in (b) for
  e = 0 or f = 0, that the extra cycle only produces g(hub)·Δ(Ā²); (iv) in (c), that H1 really yields a
  separating walk vector for both pairs; (v) in (d), the description of the annihilator of the
  polynomials of degree < N − d on N points and the exactness of the degrees; (vi) in (e), the
  case r = N − 1, where the non-main eigenvector v enters with an arbitrary eigenvalue; (vii) the
  hypothesis that the four ring cycles are all the Q-odd 4-cycles of M (H connected of rank 3).
  (e) does not say that Q is a cut in general for F = ∅, only that this pattern cannot occur.
  Tournaments: no τ. Hypergraphs: Lemma X uses the two matchings of a block and adjacency as a
  symmetric matrix; the moment argument needs a self-adjoint Ā.
- What breaks elsewhere. Tournaments: no involutive automorphism, C4.1–C4.7 are empty.
  3-uniform hypergraphs: C4.1 is formal and stays true for any structure with a Kelly lemma
  and a group of automorphisms, so by itself it cannot separate Kocay's pairs; the
  graph-specific steps are the normal form in C4.2 (two pairs are joined by one of two
  matchings) and the lift count in C4.4(a). Infinite graphs: no counts.

#### Sources

- Kelly's lemma (induced form): the checked `conj_kelly_ulam__disconnected__kelly_induced_count`.
  Kocay's cover argument: as in Sitting 3 (primary source not re-read: **UNVERIFIED**); C3.2(a) is
  self-contained.
- Orbit counting for finite group actions: Mathlib, files named under "Lean cost".
- Theorem K, Lemma X, class PM⁺⁺ and the bound on κ, Theorem QB, class FP: t4 §6, §7 (paper).
  PM⁺: t2 §5 (paper); its lowest-order vertex form is re-derived in C4.4(a).
- Cut space and cycle space are orthogonal complements over 𝔽₂: C. Godsil, G. Royle, *Algebraic
  Graph Theory* (Springer 2001), ch. 14; MacWilliams identity for cosets of a binary linear code:
  F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes* (North-Holland 1977),
  ch. 5. Both from memory, **UNVERIFIED**; the three-line character-sum derivation is in C4.3.
- Frustration index and switching classes of signed graphs: T. Zaslavsky, *Signed graphs*,
  Discrete Appl. Math. 4 (1982); F. Harary, *On the notion of balance of a signed graph*, Michigan
  Math. J. 2 (1953). From memory, **UNVERIFIED**; vocabulary only.
- Tree homomorphism counts and the stable colouring: Z. Dvořák, *On recognizing graphs by numbers
  of homomorphisms*, J. Graph Theory 64 (2010); H. Dell, M. Grohe, G. Rattan, *Lovász meets
  Weisfeiler and Leman*, ICALP 2018. **UNVERIFIED**, as in Sitting 2; used only for the words
  "tree-equivalent" and "stable colour" in the last remark of C4.5.
- Necklaces with gadgets: t5 (N1, N2) and C1.8, C1.12 of this notebook.
- Long-refinement graphs (every colour refinement round splits one class; n − 1 rounds): S. Kiefer,
  B. D. McKay, *The iteration number of colour refinement*, ICALP 2020. From memory, **UNVERIFIED**;
  used only as a comparison in the remark to C4.9.
- Symmetric cards at M-isolated pairs: `deep/marking_survives` C2.5; unions of components as
  involutions: `deep/quotient_descent` (both paper, refereed there).
