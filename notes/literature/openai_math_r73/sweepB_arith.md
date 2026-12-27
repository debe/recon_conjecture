# Sweep B (round 73): new arithmetic manuscripts in openai/math against the twist wall

Librarian sweep, 2026-12-27. **Nothing here is checked, and nothing is claimed for the
conjecture.** Read only; nothing was written in `/home/db/repositories/math`.

**Source.** Every manuscript below is an openai/math manuscript (model-written, not refereed):
*openai/math manuscript, UNVERIFIED*. Paths are under `/home/db/repositories/math/preprints/`.
Commits: `b114a055ef` (Dec 14), `da599f2cec` (Dec 19), `5fb5af031f` (Dec 25). The theorem
statements are quoted as their authors claim them; whether they are true is not assessed.

**Reading levels.** [abs] README and abstract; [part] also the introduction or proof sketch of
`build/main.tex` and the named method sections; **derived** my own argument, not refuter-checked.

**Scope rule.** `fields_menu.md` §7.1 already covers the general Ш formalism. Its verdict:
abelian Ш vanishes unless every Q-odd cycle is Hamiltonian in M, so the wall is the
*non-abelian* Ш, twisted by Aut(D̄ − v). Grunwald–Wang and the 2-primary pattern are covered
there too. Neither is repeated here. The sorting rule of `fields_menu.md` §0 applies throughout:
a new *separating* invariant is worthless, and only *transport* through the deck counts. The
filter of CLAUDE.md §3 is also applied (tournaments, k-uniform hypergraphs, infinite graphs,
locally finite trees), read with the Egrot–Hirsch correction in `fields_menu.md` §2.

## 0. The dictionary these papers would need, and what our side supplies

| Arithmetic object | Candidate on (MG, Q, deck) | Exists in a usable form? |
|---|---|---|
| H¹(k, A), torsor class | [Q] ∈ H¹(MG; ℤ₂) | yes |
| local restriction at v | Q restricted to the card M − v, or to patterns below size n − s₀ | yes |
| Ш = ker(H¹ → ∏_v) | locally tied but not a cut | abelian part: empty except in the Hamiltonian case (fields_menu §7.1); the real wall is non-abelian |
| Kummer / descent sequence 0 → A(k)/n → Sel_n → Ш[n] → 0 | cuts → tied cochains → Ш | yes, trivially: all three are finite 𝔽₂-spaces, with no tower in n |
| tower of levels p^m, classes of **unbounded order** | none: Q has order 2, and an odd ρ has order ≤ \|Aut X\| | **no**. This kills §§1, 2, 4 |
| Cassels–Tate pairing Ш × Ш^∨ → ℚ/ℤ (needs Poitou–Tate and H² duality) | a pairing on tied classes | **no**: H² = 0 for a graph. See §8 |
| product formula ∏_v \|x\|_v = 1, reciprocity Σ inv_v = 0 | Kelly's lemma Σ_v s(F, G − v) = (n − \|F\|)·s(F, G) | yes, but it is already the engine of every transport we have, and it pays against n |
| heights, positivity, explicit formula | walk and spectral data | yes, but blind (fields_menu §4 and §9; the K-list) |
| Euler system bounding Selmer | a compatible family of classes over a tower of covers | **no** tower and no norm relations: G has no "abelian extensions" that the deck controls |

The obstruction-killers here (pigeonhole on multiples, tensor-power rank amplification, level
certificates) all need the order of the class to grow (§§1, 2, 4): unavailable *in principle*
for order 2, not for lack of an API. Positivity, heights and product formulas land on the
recorded walk-blind or Kelly-cost walls.

## 1. Finiteness of Ш for abelian varieties over number fields (Dec 19) [part]

`Finiteness-of-Tate-Shafarevich-groups-…-December-19-2026`, main.tex §§1.1–1.3 (lines 163–560),
§"Counting common sections to bound the pairing" (title only).
- **Claim.** Ш(A/k) is finite for every abelian variety over a number field (Thm 1.1).
- **Method.** This is a *metric pigeonhole* on multiples of a single class, not Cassels–Tate.
  Finite descent (Kummer sequence) gives finiteness for bounded order, so an infinite Ш has a
  class ξ of arbitrarily large order M. Take n = 2^{m₀} ≪ M multiples iξ (all differences have
  order ≥ M/n); each gets a row of torsion labels at the places above p, i.e. a filtration in a
  metric cone. Packing makes two filtrations close; on the torsor of their difference the large
  period yields a small-height point whose conjugates meet two prescribed reductions, which
  forces them apart. Cassels–Tate is only recalled, not used.
- **Analogue test.**
  - Our abelian class has order 2, so there are no multiples to pigeonhole.
  - The odd-order element ρ of `OddSplitTarget` does have multiples ρ^i. But the pigeonhole
    needs "multiples of a locally trivial class are locally trivial", which holds because Ш is a
    *group*. On our side nothing says that `reattach G u (G.Adj u ∘ ρ^i)` is hypomorphic to G
    for i ≠ 1: the non-abelian set of locally tied twists is not closed under powers.
  - The "force apart" step needs heights → ∞; a finite graph has no such growth.
- **Verdict: dead.** Needs unbounded order and archimedean height growth; neither exists here.

## 2. Tate conjecture for divisors in characteristic p (Dec 19) [part]

`The-Tate-conjecture-for-divisors-…-December-19-2026`, §1.3 sketch (lines 291–470) and §2
"Detecting a sum by matrix rank" (lines 724–870).
- **Claim.** The Tate conjecture for divisors over finitely generated fields of characteristic
  p. As corollaries: finiteness of Ш and full BSD over global function fields.
- **Method.** A non-algebraic Tate class gives Brauer classes β_t of order → ∞.
  - A non-zero twist θ = a(x − j)β_t obstructs a θ-*twisted line bundle*
    (g_uv g_vw g_wu = α_uvw), and this lowers the rank of a differential.
  - Tensor powers amplify the rank drop; the result is a linear protocol exchanging two
    messages too cheaply for a communication lower bound (Thm "Rank tests and simultaneous
    approximation", asymptotic in t, s ≍ t²).
- **Analogue test.** A ℤ₂-twisted line bundle on MG is a signed graph; a global flat section
  exists iff Q is a cut. Its rank tests are the signed Laplacian kernel (walk-blind) and the
  𝔽₂-rank (line R4 `gauss_sum_char2`). Amplification needs G ↦ G^{⊗k}, whose deck is not a
  function of the deck of G; the asymptotics need t → ∞.
- **Filter.** The bundle obstruction applies equally to Stockmeyer's ℤ/2^k digraph twists.
- **Verdict: dead.** Unbounded order plus tensor amplification; the deck does not commute with
  products. The bundle step is R4 / signed spectra.

## 3. BSD rank over ℚ (Dec 19) and RH for Sym^m of elliptic curves over ℚ (Dec 19) [part]

- **Rank paper** (`On-the-Birch-…-over-Q-December-19-2026`, §§2–3, lines 300–420).
  - Claim: rank E(ℚ) = ord_{s=1} L(E, s).
  - Method: independent Mordell–Weil directions from point counts via arithmetic intersection
    theory; a non-singular Gram matrix certifies independence. Dokchitser parity and Kato's
    Euler system appear only as background.
- **RH paper** (`The-Riemann-hypothesis-…-symmetric-powers-December-19-2026`, §2.1, lines
  1594–1760).
  - Claim: all zeros of Λ(Sym^m E, s) lie on Re s = (m+1)/2.
  - Method: a Weil/Castelnuovo-type positivity. A global height inequality gives a lower bound
    for an arithmetic degree, and local intersection estimates give an upper bound.
  - The formal core is lattice-theoretic: lengths on modular lattices, directed gaps D(X, Y),
    and "sorting contracts gaps":
    D(A∨B, C∨E) + D(A∧B, C∧E) ≤ D(A,C) + D(B,E).
- **Analogue test.**
  - *Gram certificate.* A graph has no intersection form on H¹, only H¹ × H₁ evaluation. A
    non-singular evaluation matrix of Q against chosen cycles is just Zaslavsky's criterion
    (`cut_iff_cycles_even`, already ours). Transporting it needs the cycles to be named:
    Theorem K's naming cost.
  - *Directed gaps.* Applied to the subspace lattice of 𝔽₂^{E(M)}, with X = ⟨Q⟩ + B¹, Y = B¹,
    and local subspaces B¹ + K_v, the gaps measure exactly the abelian Ш, which is already
    settled (fields_menu §7.1).
  - *Positivity* is the explicit-formula direction: walk/spectral data, blind.
- **Verdict: dead.** Separation invariant with naming-cost transport; the gaps re-measure the
  empty abelian Ш; positivity is walk-blind. (Gap inequality: easy in Lean, no consumer.)

## 4. Synthetic arithmetic cohomology I–IV (Dec 25) [part for II; abs for I, III, IV]

- **I (Riemann–Roch).** χ = (product of adjusted pole widths) − Σ_{Artin zeros} squares.
  Analogue χ(MG) = |V| − |E|, dim H¹ = |E| − |V| + c: deck-recognizable numbers, blind to [Q].
  Dead.
- **II (comparison with Galois cohomology)**, lines 144–500 and Thm `c:spanning` (line 30445).
  - Claim: a finite certificate of spanning. With b_m the normalized length of
    Sel_{p^m}/⟨Kummer classes of the given points⟩, the points span A(k) ⊗ ℚ iff
    b_{m+1} = b_m for some m.
  - Method: b_{m+1} − b_m = rk C + dim_{𝔽_p}(p^m C_p / p^{m+1} C_p). This is monotone because
    of the ℤ_p-module structure; the Selmer condition is encoded as "Laurent expansion becomes a
    coboundary after enlarging coefficients".
  - Analogue: a pattern-size filtration L_k = {Q : Q tied on every pattern of order ≤ k}, with
    the hope that "L_k = L_{k+1} certifies L_k = L_{n−1}". The ℤ_p-module structure is exactly
    what makes the gaps monotone, and nested 𝔽₂-subspaces indexed by pattern size have no
    multiplication-by-p linking the levels. Gaps can stall and resume, and K9/PM⁺ (theta-term
    cancellation below order n, fields_menu §1.1) is precisely a stall followed by a drop at the
    spanning level. **Dead.**
- **III (periods, heights, regulators).** E × E₀ and E₁² are geometrically isomorphic with
  Hom_ℚ = 0; a determinant formula gives their BSD-volume ratio. A twisted-forms pair like
  (G, G^Q), but the formula is a *separating* comparison. **Dead** (sorting rule).
- **IV (L-functions).** Volume comparison leaves one constant per isogeny orbit; the product
  formula for a single global isomorphism realizing all local coordinates forces it to 0. That
  global isomorphism is exactly what we lack: a globally coherent card map. Where one exists,
  `moved_intertwine_iso` (`Intertwined`, compiled) already closes the case. **Dead**: it
  presupposes the transport.

## 5. Artin twists and equivariant BSD (Dec 25) [part]

`Artin-twists-…-December-25-2026`, intro lines 560–660, §"Local contact and the trace equation"
(line 5478), §§"Recovering a factor and its stabilizer", "Inverting restriction of scalars by a
transposition", "Recovery from one twist" (lines 12082–12990).
- **Claims.** ord_{s=1} L(A/K, τ, s) is the multiplicity of τ in A(F) ⊗ ℂ; every finite abelian
  p-group is some Ш(Z/ℚ)[p^∞]; an L-function determines K, M and A up to isogeny (from a cubic
  base change, or from one twist).
- **Methods that touch a local-global obstruction.**
  - *(a) Trace kernel.* Take A = ker(Tr: Res_{K/ℚ} E → E) for cyclic K/ℚ, and the trace class
    τ_P as the boundary of P ∈ E(ℚ). Then j = s − 1 : A^∨ ≅ A ("successive differences of
    conjugates"). A class of order 5 in Ш comes from the relation 1 + s + … + s⁴ = 0, and the
    Cassels–Tate value B(τ_P, τ_P) = −χ(contact ratio) is computed at **one** prime.
  - *(b) Recovery.* "Conjugation on the three transpositions recovers the action on the
    letters." The Gassmann-type ambiguity (CDLiMS: two quadratic fields from the axes and the
    diagonals of a square) is broken by an auxiliary twist of odd prime order.
- **Analogue test for (a).**
  - The natural finite analogue is an 𝔽₂[C_m]-module with m odd: ⟨ρ⟩ acting on cochains. For
    m odd, 𝔽₂[C_m] is semisimple (Maschke) and H^{≥1}(C_m; V) = 0 for every 𝔽₂-module V. So the
    abelian odd-order Ш vanishes outright.
  - The odd part is already disposed of by Lemma S (fields_menu §7.1, round 17). The obstruction
    in `OddSplitTarget` is non-abelian (ρ ∈ Γ = Aut X), and there is no pairing to compute at
    "one card".
- **Analogue test for (b)** (derived).
  - In the dihedral group D_m = ⟨ρ, τ|_X⟩ with m odd, all reflections τρ^i are conjugate under
    ⟨σ⟩, where σ = ρ^{(m+1)/2}, because σ⁻¹τσ = τρ.
  - ι := τρ is an involution of X with ι(A) = ρ⁻¹B = N_K(u) ∖ P and ι(ρ⁻¹B) = A, so ι ∪ (u u′)
    is an involution of K (the edge uu′ not checked).
  - This is the content already used by `odd_iso_of_half` / `split_of_half` (round 71). The
    "auxiliary odd twist" has no graph analogue: modifying the unknown graph (a gadget, a join
    with K₁) does not commute with taking the deck, since the deck of G + K₁ contains G itself.
  - The CDLiMS Gassmann shape is the Godsil–Kocay pseudo-similarity shape already recorded
    (`r46_pseudosimilar_pairs.md`, round 71 §5).
- **Verdict: dead.** (a) needs Poitou–Tate duality and abelian coefficients, and the odd abelian
  case is empty over 𝔽₂; (b) is already compiled, and its rigidifying step needs data the deck
  does not carry.

## 6. Artin holomorphy and positive interpolation (Dec 25) [abs]

- **Claim.** A non-negative smooth P on a half-line whose Fourier matrices agree with those of h
  through order m − 1 at every zero of multiplicity m; hence Artin holomorphy and RH for
  finite-image representations. **Method.** Beurling–Selberg / explicit-formula positivity.
- **Analogue.** Positivity against the trace formula is walk/spectral data, blind (fields_menu
  §4; Hadamard K₄,₄ and McKee–Smyth blocks, round 67). **Verdict: dead.**

## 7. BSD for abelian varieties over number fields (Dec 25), strong BSD over ℚ (Dec 25) [abs]

- **Claims.** BSD order and leading coefficient, with a holomorphic Euler logarithm from
  O(X^{1/2+ε}) cancellation in Frobenius traces. Strong BSD over ℚ: L(E)L(T₀)^{r−1}/L(T₁)^r is
  fixed by exact samples at higher integers and equals a volume ratio.
- **Analogue.** Interpolation from samples is "walk series from finitely many traces" (blind); a
  volume ratio is a separating invariant. **Verdict: dead.**

## 8. Cassels–Tate parity, tested directly (derived; requested in the brief)

- **Mechanism.** An alternating non-degenerate pairing on a finite Ш forces |Ш| to be a square.
  The Dokchitser parity theorem has the same shape: global parity = Σ local root numbers.
- **On a graph.** H² = 0, so there is no cup pairing on H¹(MG; ℤ₂).
  - Repair: attach 2-cells along the short (deck-tied) cycles to get X_s; a locally tied Q is a
    class in H¹(X_s; ℤ₂). But Q ∪ Q = Sq¹Q (Bockstein), so the form is not alternating, and
    H¹(X_s; ℤ₂) = Hom(π₁X_s, ℤ₂) is the abelian Ш again.
  - The parity shape is FPK / Smith theory (fields_menu §6.2): nothing new.
- **Non-abelian analogue at the `OddSplitTarget` level** (derived; a remark with no consumer).
  - Setting: Γ = Aut(X), S_A = Stab_Γ(A), S_B = τS_Aτ, and D = S_B\Γ/S_A.
  - Then Φ(g) := τg⁻¹τ induces an involution of D, since Φ(S_B g S_A) = S_B Φ(g) S_A.
  - A τ-inverted ρ is Φ-fixed. `Split` says [ρ] = [1], and [1] is also Φ-fixed.
  - A Cassels–Tate-style parity gives only |D| ≡ |Fix Φ| (mod 2). It cannot single out [ρ], and
    it does not involve the deck. This is the double-coset reading of round 71's residual.
  - Arithmetic analogue: "genus vs class" for homogeneous spaces, closed by strong
    approximation (no finite-group counterpart; not in these manuscripts; UNVERIFIED as a
    lead). **Not proposed.**
- **Filter.** Pure double-coset group theory with no graph input would apply equally to Kocay's
  3-graph twists. Any closing argument must therefore use the walk-twin and H1 hypotheses, which
  this remark does not.

## 9. The Diophantine family (Dec 14) [abs]

These manuscripts all belong to family 385: Beal's conjecture and primes of order three;
Erdős–Mollin–Walsh (no three consecutive powerful numbers); absolute spectral height
inequalities on P¹; simultaneous adelic comparison and arithmetic tensor geometry.
- **Methods.** A product formula for "measurements on frequency intervals" (EMW Thm 6.6),
  approximation bounds from absolute heights, and adelic tensor comparison.
- **Analogue.** No cohomological obstruction class appears, and height bounds need archimedean
  growth. The adelic paper is the companion of "Arithmetic tensor geometry", assessed on
  2026-12-13 (memory note `openai-math-repo`): asymptotic and GL-invariant, it collapses to cut
  ranks on ZMod 2 code tensors and applies equally to hypergraph adjacency tensors.
- **Verdict: dead** on both counts (no obstruction class, and the hypergraph filter).

## 10. Result

**No live items.** No manuscript in this batch yields a typed first Lean obligation on
(MG, Q, deck) that is new and has a consumer.

The reason is structural (derived). The local-global killers used here (pigeonhole on
multiples, tensor-power rank amplification, p-adic level certificates, Euler systems) need a
class of *unbounded order* or a *tower*, and Cassels–Tate needs H² duality. Our obstruction has
order 2 (or bounded odd order), lives on a 1-dimensional complex, and is non-abelian.

The pieces that do translate are already in the repo: the twisted line bundle (R4, signed
spectrum), the dihedral reflection conjugacy (`odd_iso_of_half`), the Gassmann shape
(Godsil–Kocay), the product formula (Kelly's lemma) and the abelian Ш (fields_menu §7.1).

Recommendation: no further arithmetic sweep for the OddSplit, Mirror and Room targets. The one
unexhausted arithmetic lead is genus vs class for homogeneous spaces (strong approximation,
spinor obstruction): absent from this batch, UNVERIFIED as relevant, and it needs a
finite-group surrogate for approximation that I do not see.

## Files opened

- READMEs and abstracts of all 15 directories from `git log --since=2026-12-12 -- preprints`.
- `build/main.tex` in part: Finiteness-of-Ш 150–560; Tate-divisors 291–470, 724–870;
  Synthetic II 144–500, 30445–30490; Artin twists 560–660, 5478–5560, 12082–12990; BSD rank
  300–420; RH Sym^m 1594–1760.
- Lean: grep found no Cassels–Tate or square-order lemma in `lean/OAI`; the only new
  combinatorics file since Dec 12 is `Combinatorics/WeakComposition.lean` (not inspected).
