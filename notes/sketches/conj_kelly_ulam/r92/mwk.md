# r92 mwk: for which vertex weights does a weighted Kelly lemma hold?

Thinker handoff, 2027-01-01. Nothing here is checked. Marks: [local] compiles in Scratch, [paper] argument of this
session, [cited] literature (UNVERIFIED), [check] exact-arithmetic identity check (an identity or encoding test, not
evidence for a theorem). Everything is conditional on WK (Rutz, Lemma 2.2; local compile `r92_wkelly/WKelly.lean`).

Notation. G on V, n = |V|, x(t) = (tI − A)⁻¹1, z = 1/x, Γ(t) = 1ᵀx(t). For a pattern F on k vertices and vertex
functions h_a: W(F; h) = Σ over induced injections φ of Π_a h_a(φ(a)). Sym_F(h) = W(F; h, …, h).
WK: h_a = x(t)^{e_a}, one t, Σe < n. MWK: h_a = x(t_a). MWK^e: up to e factors x(t_{a,1})⋯x(t_{a,e}) at each position.
K is an aligned hypomorph (K − v ≅ G − v for all v), so x^K = x^G as labelled vectors (Lemma 2.1). 𝒦 = span{Aᵏ1}.

## Verdict

- **MWK is not derivable by descent, and it is not a lemma below the conjecture: it restates it.** At order n − 1 it
  says that the cards are known with their vertices coloured by the walk values of G, and that colouring gives G
  back (`card_colour_extends` [local]). On integral-H1 graphs the cycle case alone, at orders ≤ p, is equivalent to
  "Q is a cut", that is to K ≅ G. The symmetrised form with indicator weights is equivalent to the same thing.
- **MWK1** (one position carries x(s), the others x(t), summed over the position): true at order n − 1 (polarisation),
  true at every order to first order in s − t (it is k·W and dW/dt there), and open from the coefficient of (s − t)²
  on. At order n − 2 it equals a labelled two-subdeck datum (`Λ_F` below [check]) which on graphs of full walk rank
  with one card whose subcards are pairwise non-isomorphic gives G in three lines. So it is a naming datum as well.
- **Largest family for which descent closes:** one parameter at every position (WK), its orbit under affine maps of
  z (Rutz's U_F), plus what is trivial (section 3). The reason is one sentence: the identity at parameter s puts x(s)
  on the new vertex (`rec_multi` [local]), and the only counts known at order n − 1 are those whose weight is the
  same function at every position.
- **What is new and usable (item 3):** every WK identity holds for all t with t-independent integer unknowns. On the
  instances tried, two values of t give full rank on ordered triples of pairs, where one value leaves the 1/6 kernel
  of h1.md §3, and eight values give full rank on ordered 4-tuples, where one value gives 310 of 1296 [check,
  section 6]. The all-t system is strictly stronger than the fixed-t system; that it has full rank for every H1
  graph is an arithmetic statement about the walk curve (CR below), not a counting statement. This is where I would
  put the next effort, not into MWK.

## 1. The implication, exactly [paper; naming step local]

Setting of h1.md §0: τ integral-H1 involution, pairs P_j (j ∈ I, p = |I|), K = G^Q aligned, B the signed matrix on I,
D the number of distinct degrees. Fix(τ) = 𝒦 + span{1_{d=c}} is the frozen clause.

**Degree indicators.** d = A1 ∈ 𝒦 and 1_{d=c} = Π_{c'≠c}(d − c')/(c − c') is a polynomial of degree D − 1 in d, with
1 ∈ 𝒦. So Fix(τ) = span of entrywise products of at most e₀ := max(1, D − 1) vectors of 𝒦. The exact requirement
is the least e with (entrywise e-fold products of 𝒦)|_I = ℚ^I; e = 1 iff the walk matrix restricted to one
vertex per pair has rank p.

**MWKcyc(e)** for the pair (G, K): for all 3 ≤ L ≤ p and all parameters t_{m,r} (m ≤ L, r ≤ e),
tr(Π_m [Π_r X(t_{m,r})]·A_G) = tr(Π_m [Π_r X(t_{m,r})]·A_K), X(t) = diag x(t). (Hom form; it follows from the
induced form of MWK^e on patterns of order ≤ L, since merged positions multiply their weights. The injective
non-induced cycle count serves as well.)

**Proposition 1.** Under integral H1, for an aligned twist K = G^Q the following are equivalent:
(i) Q is a cut of M_τ; (ii) K ≅ G; (iii) MWKcyc(e₀); (iv) for every set U of pairs with |U| ≤ p the number of
transversals S of U with G[S] ≅ F equals the number with K[S] ≅ F, for every F (symmetrised counts with indicator
weights: the content of S, as a multiset of walk classes, is U).

Proof. (i)⇒(ii): interchange u_j, u'_j on one side. (ii)⇒(iii),(iv): both sides are isomorphism invariants of one
graph, and x^K = x^G. (iii)⇒(i): the trace is multilinear in the letters, the letters x(t) span 𝒦, products of
≤ e₀ of them span Fix(τ), so the equality holds with every letter an indicator 1_{P_j}. By `trace_twist_anti`
(r92_h1) only the antisymmetric part differs, and there the word with letters j_1, …, j_L has trace
Π_m B_{j_m j_{m+1}} (`named_trace`, `closed_walks_of_words` [local]). So every closed walk of M_τ has an even number
of Q-edges. [check C5: the count of closed lifts is 1 + σ(Z) in G and 1 + σ(Z)(−1)^{|Q∩Z|} in K.] (iv)⇒(i): take a
shortest Q-odd cycle Z, chordless in M_τ, U = V(Z). Σ_S (−1)^{e(G[S])} over transversals of U equals
± 2^{|U|} Π_{jk ∈ E(M_τ[U])} σ(jk) when M_τ[U] has all degrees even and 0 otherwise [check C5]; M_τ[U] = Z, so the sum
changes sign from G to K. ∎

Consequences. (a) "MWK for cycles closes H1" is correct, with e₀ parameters per position when degree indicators are
needed. (b) It is an equivalence, so on H1 graphs MWKcyc is the conclusion, not a tool. (c) The loop
(ii)⇒(iii)⇒(i) re-proves "an isomorphic twist is a cut" without the earlier argument. (d) Naming the vertex SET is
enough (the task's guess), because a shortest Q-odd cycle is induced in M_τ; so symmetrisation does not weaken the
statement at the cycle, it only changes which test functions are available.
Under H1 every tree pattern with τ-invariant weights agrees on G and K for the trivial reason M·Fix(τ) = 0; cycles
are the first patterns that see Q.

## 2. Order n − 1: naming is reconstruction

- **`card_colour_extends` [local].** x, y solve the walk equation of G, K at one t; θ : V ≃ V restricts to an
  isomorphism G − v → K − θv; y∘θ = x; x_v ≠ 0. Then θ is an isomorphism G → K. Proof: the row of the walk equation
  at i ≠ v gives [i ~ v]·x_v = t·x_i − 1 − Σ_{j ~ i, j ≠ v} x_j. No resolvent, no symmetry of A beyond the row.
- **Corollary [paper].** MWK^e at order n − 1 with e ≥ r − 1 (r = number of walk classes; indicators of classes are
  then available) holds for (G, K) iff K ≅ G. With e = 1 the same when the walk matrix has full rank and the card is
  asymmetric. So the top level of MWK is the class-coloured deck, which is G.
- **Position-fixed first order [paper; check C3].** Σ_{φ ∈ Iso(F, G−v)} g(φ(b)) is |Aut F|/|O_b| times the sum of g over
  the Aut(G − v)-orbit O_b. For g = x(s) (the limit t → ∞ of position-fixed MWK1):
  Σ_{i∈O} x_i = Σ_{i∈O} x^C_i + x_v Σ_{O'} (R_C 1_O)|_{O'}·|N(v) ∩ O'|, and the matrix is invertible. So position-fixed
  MWK1 at order n − 1 ⇒ **ODD: the number of neighbours of v in each orbit of Aut(G − v)**, for every v; and
  ODD ⇔ orbit sums of x^G on the cards. An asymmetric card then gives G. Conversely the orbit multisets of x^G on
  the cards give every count with one odd position carrying an arbitrary class function.

## 3. What descent can and cannot close

**`rec_multi` [local]** (multi-parameter form of recurrence (1); [check C1]): for any weight f of the embedding,
(Γ_G(s) − Γ_F(s))·Σ_φ f(φ) = Σ_J (1 + Σ_{a∈J} x^F_a(s))·Σ_{ψ : F_J → G} x_{ψ(new)}(s)·f(ψ|_F).
The parameter s is free; the new vertex carries x(s) and nothing else. The exponent recurrence has the same shape
(a unit x(s) at a moves to an F-neighbour, to a new vertex, or disappears). After n − 1 − k steps the weight is
(h_1, …, h_k, x(s_1), …, x(s_{n−1−k})), and at order n − 1 a count is known exactly when the weight is one class
function at every position (then it is a function of the multiset of walk values and the omitted one). Hence:

Closed (all graphs) [paper unless marked]:
1. h_a = x(t)^{e_a}, one t, Σe < n (WK).
2. Sym_F(1/(αz(t) + β)), |F| < n (Rutz). General form [check C6]: for any h,
   Sym_F(h/(1+ch))·Π_V(1+ch) = Σ_j cʲ/j!·Σ_{j-extensions F⁺} Sym_{F⁺}(h). So the set of h whose Sym is known at all
   orders is closed under affine maps of 1/h, and the orbit of x(t) is Rutz's family. Equivalent form: Σ_φ h_m(z_{φ(1)},
   …, z_{φ(k)}) is known for every m (complete homogeneous symmetric polynomial), with no budget.
3. Hom counts of disconnected patterns with one parameter per component (products). This is the weighted form of
   Kocay's lemma; it gives one linear relation among the two-parameter counts of all gluings and never isolates a
   connected one.
4. K₁ with any class function; K₂ with one parameter per end; stars in hom form with any class function at the
   centre and one parameter per leaf, at every order: a leaf with weight x(s) is the factor s·x(s) − 1 at its
   neighbour [check C2]. Also one end of an edge may carry a degree indicator or a vector of 𝒦 and the other end
   anything (M𝒦 = 0, M1_{d=c} = 0).
5. Order n − 1, same function everywhere.

First open instances: the double star (x(s)∘x(t))ᵀ A (x(u)∘x(v)) and the triangle tr(X(s)AX(t)AX(u)A). Under H1
the first is 0 = 0 and the second is the ℓ = 3 case of Proposition 1.

Why each suggested device fails [paper]:
- *Equations at s and t together.* The s-equation creates x(s) on the new vertex, the t-equation x(t); two steps give
  (s, t) and (t, s) on the two new vertices with different coefficients (the second coefficient belongs to F_J, not
  F). Symmetric only for s = t. That s is free in `rec_multi` is a consistency relation among the unknowns.
- *Resolvent identity.* x(s) = x(t) + (t − s)R(s)x(t): the mismatch becomes a walk of unbounded length with
  unweighted inner vertices ending at an x(t)-vertex. Unweighted positions are exactly what the top level cannot
  symmetrise (their weight there is z, position-fixed). Same wall as exponent 0.
- *Complement.* x̄(t) = −(1 + Γ̄(t))·x(−1 − t): the complement's WK is WK at the parameter −1 − t. No mixing.
- *1/(z + c).* Item 2: it is the affine orbit, symmetric, and contained in budgeted power identities (h1.md §1).
- *Several new vertices at once.* Π_{i∉im φ} g(x_i) = Π_V g / Π_{im φ} g turns weights g − 1 on all new vertices into
  the weight h/g on F; it needs h on F and g − 1 on the new vertices to be the same function at all intermediate
  orders, which is item 2.
- *Level n.* A spanning count with position-fixed weights is Σ_{α∈Aut G} Π_i h_i(α i) in G's own labelling; products
  of known counts reach it only through item 3.

## 4. MWK1

T_F(s,t) := Σ_φ Σ_b x_{φ(b)}(s) Π_{a≠b} x_{φ(a)}(t), |F| = k.

- k = n − 1: known (derivative of Sym_F(x(t) + εx(s)) at ε = 0).
- All k: T_F(t,t) = k·W(F)(t) and ∂_s T_F at s = t is dW/dt. The coefficient of (s − t)² is ½Σ_φ Σ_b x''_b Π_{a≠b} x_a,
  equivalently Σ_φ Σ_{b≠b'} x'_b x'_{b'} Π x: the first unknown.
- Descent with `rec_multi` at parameter t: T_F is a known combination of top-level sums
  Σ_{φ ∈ Iso(F⁺, G−v)} Σ_{b∈B} (x(s)/x(t))(φ(b)) with B ⊂ V(F⁺) a marked copy of V(F): orbit sums of x(s)/x(t) on cards
  with weights |B ∩ O|/|O|. The marked set never becomes all of V(F⁺); that is the whole obstruction.
- **k = n − 2, exact [check C4]:** with r = x(s)/x(t), z = 1/x(t) and 𝒫_F the set of pairs {u,v} with G − u − v ≅ F,
  T_F = |Aut F|·Π_V x(t)·Σ_{{u,v}∈𝒫_F} z_u z_v (Σ_V r − r_u − r_v). The first part is known (U_F), so T_F is equivalent to
  **Λ_F(s,t) = Σ_u x_u(s) z_u(t)² Σ_{v : G−u−v ≅ F} z_v(t)**.
  If the walk matrix has full rank the functions x_u(·) are independent, so Λ_F gives, for each u and F, the sum of
  1/x^G over the vertices v of the card G − u with (G − u) − v ≅ F. If the subcards of one card are pairwise
  non-isomorphic this is x^G on that card, and `card_colour_extends` gives G.
- Restatement check: MWK1 is not true for a trivial reason and is not K ≅ G in general, but at order n − 2 it
  already reconstructs a generic class by naming. A soft derivation would replace Rutz §4–10 on that class.
  On H1 twists MWK1 would give only ν ⊥ (derivative of Π_{j∈Z} g_j in a direction of 𝒦), summed over positions.

## 5. Symmetrised counts: the exact dichotomy [paper]

Two kinds of class-labelled counts, with N(F, c) the number of induced copies with φ(a) in walk class c(a):
- **coloured** (c a function on V(F)): closed downward by Kelly's argument for coloured graphs, but the top level
  n − 1 is the class-coloured deck, which is G (section 2);
- **content** (only the multiset of classes of the image): known at order n − 1, but not closed downward: removing a
  vertex of class c from a copy needs to know which position has class c.
WK lives in the gap: a one-parameter weight is symmetric at the top and regenerates itself on the new vertex.

How far down content counts survive: one step is already a naming datum. At order n − 2 the content counts are
N₂(F; c, c') = #{{u,v} : x_u = c, x_v = c', G − u − v ≅ F}, a symmetric matrix with known row sums. WK gives the
quadratic forms Σ N₂(F; c,c') ζ_c(t)ζ_{c'}(t) for all t and nothing else I can derive. N₂ itself names the vertices of
a card with distinct subcards (as in section 4). For a Q-odd cycle one needs order ℓ ≤ p ≤ n/2.

**The smallest symmetrised statement that is derivable, and what it forces.** ν := Σ_Z σ(Z)·δ_{V(Z)} over Q-odd
ℓ-cycles (a signed measure on ℓ-subsets of I; ν = 0 iff there is none). Derivable:
Σ_Z σ(Z) Π_{j∈Z} 1/(ζ_j(t) + c) = 0 for all t, c, and ν ⊥ every symmetric polynomial of degree ≤ n − 1 (each variable
to degree ≥ 1) in (g_j(t))_{j∈Z}, for every t. Not derivable: ν ⊥ indicators (that is ν = 0, Proposition 1 (iv)).
Spectral reading: with π_λ = E_λ1 the projection of 1 on the eigenspace of a main eigenvalue λ, g(t) = Σ_λ π_λ/(t − λ);
the leading pole at λ shows that **WK and (S) hold with x replaced by π_λ, for each main λ** (all graphs). MWKcyc is
μ_ℓ ⊥ π_{λ_1} ⊗ ⋯ ⊗ π_{λ_ℓ} for independent choices of λ_m; WK couples all positions to one spectral parameter.

## 6. Item 3: the signs are constants, the weights move [paper + check]

(S) at L holds for every t with the same rational μ_L. Let 𝒮_L ⊆ (ℚ^I)^{⊗L} be the ℚ-span of the vectors
g(t₀)^{e_1} ⊗ ⋯ ⊗ g(t₀)^{e_L} over all rational t₀ > n and all e with e_m ≥ 1, Σe ≤ n − 1.

- One t₀: rank = #{e : 1 ≤ e_m ≤ p, Σe ≤ n − 1} (Vandermonde; this is the fixed-t system of h1.md §3).
- All t₀: for a fixed e the numerator of Π g^{e_m} has degree ≤ |e|(r − 1) in t (r = number of main eigenvalues), so
  dim 𝒮_L ≤ Σ_e (|e|(r − 1) + 1), about n·r times the one-parameter count. Room for full rank p^L while
  L!/2^L ≲ n·r, that is L up to about 2 log n / log log n.
- **[check, `curve_rank.py`, rank mod a prime, one random τ-symmetric instance each; a vacuity test of "t-variation
  adds rank", not evidence]:** L = 3, ordered triples of pairs.
  (p, f, n) = (7, 0, 14): one parameter 226 (= the count above), two parameters 343 = p³.
  (6, 2, 14): 181, then 216 = p³. (9, 0, 18): 512, then 729 = p³.
  L = 4, ordered 4-tuples: (6, 0, 12): 310 (= the count above), 620, 930, 1220 after 1..4 parameters, 1291 after 5,
  1293 after 6, 1296 = p⁴ after 8 (7 not computed). (5, 2, 12): 270, 540, 625 = p⁴.
  So ranks of different parameters add until near saturation, and the last directions arrive slowly, as the degree
  bound in t predicts (a functional orthogonal at m parameters is orthogonal for all t only once m exceeds the
  degree |e|(r − 1) of the numerators).
- Consequence [paper]: **CR(L) for G: 𝒮_L contains the indicator of every closed L-walk of M_τ** (G-only). WK + CR(ℓ)
  ⇒ no aligned twist of Q-girth ℓ. CR(L) for all L ≤ p is WDX with the budget n − 1, so WDX holds in the range
  where CR does. CR is strictly weaker than the fixed-t naming bound Σ c_m ≤ n − 1 and is not a counting
  statement: a survivor is a rational measure that stays in the moving kernel 𝒮(t)^⊥ for all t.
- What I can prove about it: nothing beyond the fixed-t bounds. Differentiating in t gives only position-summed
  derivatives (each unknown ⟨μ, ġ at position m ⊗ monomial⟩ occurs in exactly one equation), the same wall as MWK1.
  At an extremal fixed-t survivor (N = d + 2 points) the weights are forced to be μ_i ∝ 1/Π_{k≠i}(y_i(t) − y_k(t)); CR
  then says these ratios are not constant in t. Controlling them needs the order structure of the walk values at
  large t (Rutz §4–10 do this for his problem); I did not attempt it.
- Improved density bound, conditional: the number of Q-odd ℓ-cycles through a pinned pair is at least the rank of
  𝒮 restricted to their traversals; with one parameter this is T3.

## 7. Tournaments

WK fails there (Lemma 2.1 and the symmetry step of Lemma 2.2 need A = Aᵀ), so nothing above produces a count.
`card_colour_extends`, `rec_multi`'s per-vertex identity and Proposition 1's naming step are statements that hold
for a trivial reason or are equivalences; they do not distinguish graphs from tournaments and none claims a
reconstruction. `rec_multi` uses ad_symm of F (the "by symmetry" step): for digraphs the left factor would be the
walk vector of the reverse pattern.

## 8. Lean

`lean/Recon/Scratch/r92_mwk/mwk.lean`, imports `Mathlib`, `Recon.Basic`.
`cd lean && lake env lean Recon/Scratch/r92_mwk/mwk.lean`: exit 0, no warning, whole proofs;
`#print axioms` gives [propext, Classical.choice, Quot.sound] for `card_colour_extends`, `rec_multi`, `named_trace`,
`closed_walks_of_words`. The block `IsInd … sum_split` is copied from `r92_wkelly/WKelly.lean`.

```lean
def WalkSol (t : ℝ) (G : SimpleGraph V) (x : V → ℝ) : Prop := ∀ i, t * x i = 1 + ∑ j, ad G i j * x j
theorem card_colour_extends (G K : SimpleGraph V) (t : ℝ) (x y : V → ℝ)
    (hx : WalkSol t G x) (hy : WalkSol t K y) (θ : V ≃ V) (v : V)
    (hcard : ∀ i j, i ≠ v → j ≠ v → (K.Adj (θ i) (θ j) ↔ G.Adj i j))
    (hcol : ∀ i, y (θ i) = x i) (hv : x v ≠ 0) : ∀ i j, K.Adj (θ i) (θ j) ↔ G.Adj i j
theorem rec_multi (F : SimpleGraph W) (G : SimpleGraph V) {s : ℝ} {x : V → ℝ} {xF : W → ℝ}
    (hx : WalkSol s G x) (hF : WalkSol s F xF) (f : (W → V) → ℝ) :
    (∑ i, x i - ∑ a, xF a) * indSum F G f
      = ∑ J : Finset W, (1 + ∑ a ∈ J, xF a)
          * indSum (ext F J) G (fun ψ => x (ψ none) * f (fun a => ψ (some a)))
theorem named_trace (B : Matrix I I ℚ) (a : I) (js : List I) :
    Matrix.trace (ind a * B * (js.map fun j => ind j * B).prod) = chain B a js a
theorem closed_walks_of_words (B B' : Matrix I I ℚ)
    (h : ∀ hs : List (I → ℚ), Matrix.trace ((hs.map fun f => Matrix.diagonal f * B').prod)
      = Matrix.trace ((hs.map fun f => Matrix.diagonal f * B).prod)) :
    ∀ a js, chain B' a js a = chain B a js a
```

Not in Lean: Proposition 1 as a graph statement (needs the r66 bridge to B and "equal closed-walk products ⇒ cut"),
the corollaries of section 2 about orbits, the formulas of sections 4–6.
Checks: `python3 lean/Recon/Scratch/r92_mwk/mwk_check.py` (C1–C6, all pass, exact fractions),
`python3 lean/Recon/Scratch/r92_mwk/curve_rank.py [more]` (L = 3 in seconds; `more` adds L = 4, several minutes).

## 9. Next obligation

**Do not pursue MWK or MWK1 as lemmas.** The one open statement worth a formal target is G-only:

> **CR(L).** G integral-H1 with pairs I, n = |V|, g_t(j) the walk value of pair j at t. For every μ : (Fin L → I) → ℚ:
> if Σ_j μ(j)·Π_m g_t(j_m)^{e_m} = 0 for all rational t > n and all e : Fin L → ℕ with 1 ≤ e_m and Σe ≤ n − 1, then
> μ(j) = 0 for every closed L-walk j of M_τ.

Consumers: `WKCycTarget`, `trace_twist_anti`, `named_trace` give "CR(L) for 3 ≤ L ≤ p ⇒ every aligned twist is a
cut". Smaller first case with the same difficulty: L = 3 and two parameters, i.e. 𝒮(t₀) + 𝒮(t₁) = everything on
triangles of M_τ when g(t₁) is not a low-degree entrywise polynomial of g(t₀). The missing input is a
non-degeneracy property of the curve t ↦ g(t) that follows from g being the walk series of a graph; none is known
to me. Without it CR defines a side class (its complement keeps every counterexample).

## 10. Odds

MWK or MWK1 derivable without proving the conjecture on the class concerned: 2%. A new closed weight family beyond
section 3: 5%. CR(3) holds for all integral-H1 graphs: 50% true, 10% provable with present tools. CR(L) for all
L ≤ p (that is the H1 wall by this route): 5%; for L large the dimension bound itself fails.
