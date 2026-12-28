# r79 analysis: operator algebras, functional analysis, real/complex analysis, PDE

Thinker note, 2026-12-28. **Nothing here is a result.** Outcome: **no idea from these four
fields survives the five filters.** Every mechanism either lands on a recorded dead end or has
no step that pays for transport. By-products: one compiled gluing lemma (`pairCover_iso`), three
typed statement-only Props, and one script kill of an O1 candidate.

Labels: [ms] = the manuscript says it (openai/math manuscript, UNVERIFIED); [derived] = my paper
argument, not refereed; [script] = a script showed it; [compiled] = local `lake env lean`, exit 0.

Notation. Relabel K so that σ = id where convenient. φ_z = f_z extended by z ↦ σz. For a card map
at z: N = N_G(z), N' = f_z⁻¹(N_K(σz)), defect A = N∖N', B = N'∖N (|A| = |B|). So K ≅ G with z
rewired from N to N' ("one-vertex rebuild"), for every z.

## 1. Manuscripts read (all under `/home/db/repositories/math/preprints/`)

| # | Folder (`…/build/`) | Depth |
|---|---|---|
| M1 | `A-positive-solution-to-Tingleys-problem-September-23-2026/build/main.tex` | proofs, §1–§5 |
| M2 | `Smooth-Anisotropic-Uniqueness-in-the-Calderon-Problem-from-One-Boundary-Patch-September-24-2026/build/sections/{01,07}` | strategy + proof of "no interior frontier" |
| M3 | `Universal-strong-Kadison-Kastler-stability-September-23-2026/build/sections/01-introduction.tex` | strategy only |
| M4 | `Removable-Boundaries-and-Rigidity-of-Circle-Domains-September-23-2026/build/sections/introduction.tex` | strategy only |
| M5 | `The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/build/sections/01-introduction.tex` | strategy only |
| M6 | `Backward-intertwiners-and-a-transitive-commutant-September-27-2026/build/sections/introduction.tex` | statement + mechanism paragraph |

Catalogue entries of all four fields were read in `overview.tex` (sections at lines 227, 679, 759,
843). Entries considered by title and abstract only, no TeX opened: Kadison similarity (288),
Kadison–Ringrose (295), lattice-factor rigidity (286), bicentralizer (290), Crouzeix (325),
Markov cotype / Lipschitz extension (332), Brenier stability (374), elasticity (372).

## 2. Mechanisms, field-neutral, and where each fails here

### M1 Tingley: maximal defect, equality propagation, return-map fixed point
- [ms] The extension is forced (radial map). Measure its largest failure M; make M attained
  (ultrapower); at an extremal pair, equality in two triangle inequalities gives a common
  supporting functional; common supports propagate extremality to a closed convex invariant set;
  a return map (go across by f, take the opposite contact, come back) contracts noncompactness;
  Darbo gives a fixed direction = two aligned chords; a first-order perturbation then contradicts
  maximality. What pays: convexity of the ball and exact distance preservation on one sphere.
- [derived] Run on the problem. Defect of a card map: δ(z, f_z) = |A|. Take (z, f_z) minimal with
  δ > 0. "Return map": z ↦ φ_w⁻¹(z). A fixed pair (f_z(w) = σw and f_w(z) = σz) is an aligned
  pair, and then K ≅ G twisted at z by θ = f_w⁻¹f_z ∈ Aut(G − z − w).
- **Failing step.** (i) No candidate is forced: σ is free on removal-similar vertices (r15 coset
  freedom). (ii) The edit metric on isomorphism classes has no equality-case rigidity: minimal
  δ at z gives only δ(w, ·) ≥ δ for the second rebuild, never an equality that propagates.
  (iii) A finite return map has periodic points, not fixed points; nothing forces an aligned
  pair. The aligned case itself is the aligned-switch / [Q] setting already in the tree.

### M2 Calderón from one patch: source-evaluation names make local matches single-valued
- [ms] Both manifolds contain one literally common cap E. A point p is named by I(p), its
  response to sources in E; I separates points. An admissible match is a local isometry Φ with
  Φ|_E = id and I₂ = I₁∘Φ. Two matches agree on overlaps because names are injective; the union
  is a maximal match; a local continuation theorem removes every frontier point. What pays: the
  common cap (boundary determination) and unique continuation for the Green kernel.
- [derived] This is exactly the step "many f_z become one map": if a vertex naming I is injective,
  shared by G and K, and respected by every f_z, then all f_z are restrictions of one bijection
  and that bijection is an isomorphism (n ≥ 3).
- **Failing step.** "Φ|_E = id": no vertex set is fixed by all card maps, and a name respected by
  f_z must be computable inside the rooted card (G − z, v), while a name shared by G and K
  must be a deck-level function of (G, v). The two meet only for names with a deletion law
  ι(G, v) = F(ι(G − z, v), [v ~ z]); degree is the only one found. Walk names are the H1 line and
  stop at `CardOrbitwiseOn` (r41, r78). Names = card class [G − v] fail too: nothing forces
  f_z(v) = σ(v), even when all cards are distinct. Attaching a common cap to both graphs does not preserve
  hypomorphism.
- [derived] Unique continuation alone ("agree on a determining set ⇒ agree") needs a seed set
  where two card maps agree; that seed is the same missing name.

### M3 Kadison–Kastler: approximate multiplicative data to an exact isomorphism
- [ms] Pick, for a dense group of unitaries of M, nearby unitaries of N; multiplication errors
  are small. The group is not amenable, so correct to an exact cocycle over an auxiliary amenable
  action (Kazhdan / Burger–Ozawa–Thom averaging and polar correction); double ergodicity on D²
  forces an equivariant field to be constant, giving a genuine isomorphism close to the
  inclusion. Elsewhere: an averaged UCP map close to multiplicative is rounded to an isomorphism
  (Ricard–Roydor). Both algebras are first put in common position around a hyperfinite
  subfactor with trivial relative commutant. What pays: smallness of the error plus a rigidity
  gap, and amenability of the auxiliary action.
- [derived] Finite analogue of polar rounding is a vote: card maps propose f_z(v); round to the
  plurality. Exactness holds as soon as votes cover all pairs: `pairCover_iso` [compiled], and
  more than half the cards at every vertex suffice (`MajorityCovers`, statement only).
- **Failing step.** Supply of agreement. Two cards agree at a pinned point only if the rooted
  cards match, (G − z, w) ≅ (K − σz, σw), which forces σ to preserve the adjacency of {z, w}
  [derived: via e(G − z − w)]. So a covering system exists iff G ≅ K, for the same reason as
  `iso_iff_comp_one` (r77): restatement. Real averaging is Prop AV (dead); the "cocycle over an
  auxiliary action" is the deck cocycle (r14, r30, r77, dead). There is no smallness: each card
  map is off by a rank-2 star, and no gap theorem turns "one-star-close at every vertex" into
  exact, which is the conjecture itself.

### M4 Circle domains: extremal problem with an equality case
- [ms] Component correspondence gives a collapse map, not a bijection; a point may correspond to
  a non-point. Nearly maximise a Laurent coefficient among models retaining test functions;
  energy of saved barriers forces every omitted component to be a point; removability makes the
  limit the identity; a flux inequality with equality forces Möbius.
- **Failing step.** Needs a monotone energy on correspondences. The G/K system is symmetric in G
  and K, so no quantity can be strictly smaller on one side; see M6.

### M5 Trace-cone classification: existence + uniqueness + two-sided intertwining
- [ms] Build maps both ways realising the invariant; prove any two maps with the same invariant
  are conjugate after stabilisation; intertwine.
- [derived] Finite form is a back-and-forth on pointed graphs: hypomorphic ⇒ ∃ v, w with (G, v),
  (K, w) rooted-hypomorphic, iterated. The step is reconstruction of vertex-coloured graphs
  (r36: follows from the conjecture, does not bear on the leaf). The uniqueness half is "every
  card automorphism extends" (r46–r47: no closing argument even when granted).
- **Failing step.** The existence theorem: no map G → K at full order is ever produced.

### M6 Backward intertwiners: strict descent along a measure-preserving map is impossible
- [ms] Invariance under the commutant would force an integer height to drop strictly along a
  measure-preserving transformation of a probability space; impossible.
- [derived] Finite form: an integer vertex function cannot strictly decrease along a bijection.
  The only pointwise comparison the deck gives is the degree-shift law for π_z = σ⁻¹f_z: degree is
  preserved off A ∪ B, drops by 1 on A, rises by 1 on B (`DegreeShift`, statement only).
- **Failing step.** The shifts cancel around every cycle of π_z; the consequence is the known
  fact that N and N' have the same card-degree multiset. No one-sided quantity exists.

### Catalogue-level mechanisms (no TeX read), run briefly
- **Dilation / commutant lifting.** [derived] A_G is a one-dimensional self-adjoint dilation of
  A_{G−z}, but not a power dilation: P A_G² P = A_{G−z}² + 1_N1_Nᵀ. So the lifting theorem's
  hypothesis fails; the scalar "characteristic function" 1_Nᵀ(x − A_{G−z})⁻¹1_N is the walk
  generating function, equal for N and N'. Operator theory then yields an orthogonal Q in
  {A_{G−z}, J}' with Q1_N = 1_{N'}; a permutation is needed. That is the generalized-spectrum
  wall (fields_menu §9). Graph dilation of partial automorphisms is Hrushovski / Godsil–Kocay:
  vacuous without a bound (r14 t4).
- **Rank-one perturbation, Krein / Aronszajn–Donoghue.** Same data as walks at z. Dead.
- **Fourier uncertainty on ℤ₂^E** (Stanley / Müller form). [derived] h = |Aut G|·1_[G] −
  |Aut K|·1_[K] has Fourier transform supported on connected spanning F (Kelly + Kocay). The
  Reed–Muller-type support bound (standard, not re-derived here) gives only |supp h| ≥ 2^{n−1};
  n! is larger. Counting, dead.
- **Positive-definite kernels.** [derived] k_u(G, K) = Σ_F (u−1)^{e(F)}|Aut F|·cop(F, G)·cop(F, K)
  is PSD for u ≥ 1 and gives 2·Iso(G, K) ≤ |Aut G| + |Aut K|: the trivial direction.
- **Bounded cohomology vanishing by averaging** (Kadison–Ringrose). Finite form is Maschke;
  the twist class is 2-torsion. Already used as Lemma S.
- **Optimal transport / canonical minimiser.** Choose σ minimising |G Δ σ⁻¹K|. The optimality
  condition is a list of inequalities under transpositions inside card classes; nothing
  converts them into a contradiction with the n star-shaped rebuilds.

## 3. O1 candidate found and killed: grounded Laplacian diagonal = rooted paw count

- [derived] The lowest-order vertex quantity that is neither walk data nor an orbit-sum Kelly
  count is P(z) = Σ_{u ∈ N(z)} t_{G−z}(u) (paws with z as the pendant vertex). With
  Q(z) = Σ_{triangles zuv} (d_u + d_v − 4): Kelly ties P + Q, and (A⁵)_{zz} = 2c₅(z) + 2P + 2Q +
  known terms, the same combination. P alone enters the order-4 coefficient of the grounded Laplacian
  polynomial det(xI − L_G[V∖z]), i.e. the Laplacian resolvent diagonal at z (the Schur-complement
  / Dirichlet-to-Neumann view of the deleted vertex).
- [script] `kill_o1.py` (session scratchpad, not kept) on the r15 graph (edges u0a0, u0b0, a0b0,
  a0u1, u1a1, u1b1, a1b1, a2b2, a2u0): G − u0 ≅ G − u1, u0 and u1 not similar; P = 0 vs 1,
  Q = 1 vs 0, P + Q = 1 = 1, (A⁵)_{zz} = 16 = 16, grounded Laplacian polynomials differ.
- **Verdict.** P is not a function of the card, so no pointwise tie P_G(z) = P_K(σz) can hold for
  arbitrary σ. This is r15's dead end "RK(paw)" reached from the Laplacian side; it also closes
  "Laplacian spectra at the vertex" as a card-computable O1 input (r54 had left Laplacian
  spectra unexcluded). The ∃σ form ("the P-decorated deck is recognizable") is an order-n
  invariant statement with no counting mechanism: not proposed.

## 4. Lean artifacts (local compile only)

`lean/Recon/Scratch/r79_analysis/vote_probe.lean`, namespace `R79A`; `CardMap`, `DeckMaps` copied
from the r77 deck scratch so statements line up with `iso_iff_comp_one`.

Command: `cd lean && borg schedule run --label r79analysis -- lake env lean
Recon/Scratch/r79_analysis/vote_probe.lean` → status 0;
`'R79A.pairCover_iso' depends on axioms: [propext, Classical.choice, Quot.sound]`.

| Name | Kind | Content |
|---|---|---|
| `pairCover_iso` | **proof compiles** | `DeckMaps G K σ f → PairCover f φ → Nonempty (G ≃g K)` |
| `MajorityCovers` | statement only | strict majority at every vertex ⇒ `PairCover` (pigeonhole, [derived]) |
| `TwoDeckMatchIsIso` | statement only | for 4 ≤ n, a σ matching all 2-vertex-deleted cards preserves adjacency ([derived]: e(G − z − w) = m − d_z − d_w + [z ~ w]) |
| `DegreeShift` | statement only | π_z preserves G-degree off the defect set ([derived] from `deck_dg`) |

Use: `pairCover_iso` is the weakest gluing hypothesis found (each pair read correctly once,
instead of two whole card maps agreeing as in `comp f z w = 1`). `TwoDeckMatchIsIso` and the
pinned-pair remark are restatement detectors: an idea whose output is a σ compatible with all
pair deletions, or a system of rooted-card ties, has already assumed G ≅ K.

## 5. Why nothing survives

| Candidate | Filter failed | Reason |
|---|---|---|
| Vote rounding / pair cover (M3) | 3, and 1 | covering system ⇔ isomorphism; lemma holds verbatim for tournaments |
| Source names (M2) | 2 | no common cap; equals the H1 `CardOrbitwiseOn` wall |
| Extremal defect + return map (M1) | 2 | no convexity, no forced candidate |
| Strict descent (M6), energy equality (M4) | 2 | system symmetric in G and K |
| Back-and-forth (M5) | 3 | coloured reconstruction, r36 |
| Grounded Laplacian / rooted paw (O1) | 5 | killed by the r15 graph, script above |
| Dilation, lifting, rank-one theory | dead list | orthogonal intertwiner only; Hrushovski vacuity |
| Fourier uncertainty, PSD kernel | dead list | counting; trivial sign |

What the analytic toolbox supplies is (a) orthogonal or stochastic intertwiners, (b) canonical
objects on a single card, (c) exactness from smallness plus a gap. The problem offers no
smallness, no gap, and no canonical object shared by two cards. The fields add no route to
transport; they do sharpen where it is missing: at rooted-card ties (pins), which by the remark
in §2 M3 are equivalent to σ preserving single adjacencies.

## 6. Next formal obligation, if anyone wants one from this note

None is recommended. The only open typed statement with a paper argument is `MajorityCovers`
(pigeonhole on `Finset.filter` cardinalities); it has no consumer, since no route supplies votes.
