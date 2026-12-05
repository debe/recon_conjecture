# Fields menu for Lemma ML: detecting a Z/2 twist from deleted data

Librarian sweep, 2026-12-05. Literature only. **Nothing here is checked, and nothing is claimed
for ML.**
- Target: Lemma ML of the signed-cover problem (`notes/rounds/16.md` §2, `17.md`).
- Setting: H1, with K = G^Q an aligned hypomorph. Is [Q] = 0 in H¹(M_τ; ℤ₂)?

**Tags.**
- [text]: full text read this session.
- [abs]: abstract only.
- [repo]: verified in an earlier repo note.
- UNVERIFIED: memory or a search snippet.
- **Derived**: my own paper argument, not refuter-checked.

**Not repeated here.** These are already in other notes:
- Lovász, Dvořák, DGR, Seppelt, Neuen, Mančinska–Roberson, game comonads: `hom_counts_and_logic.md`.
- Stanley switching, Radcliffe–Scott, Pebody, Mnukhin, Maynard–Siemons: `groups_and_harmonic.md`.
- Kocay partial automorphisms, Stockmeyer and Kocay twists, Zaslavsky Lemma 4.1, TF covers: `card_maps_beyond_counts.md`.
- Controllability, DGS and Hong's theorem: `options_algebraic.md` O1–O4.
- The triage kill list K1–K24 and the lines R1–R5, U1, U2 are in `deep/ideas/triage.md` (step
  `…__walk_degenerate`).

Each entry is cross-checked against those, so that no entry merely revives a kill.

**Format of each entry.**
- (a) mechanism;
- (b) the analogous solved problem;
- (c) translation to ML and the first lemma;
- (d) kill test against the dead ends: walk/spectral/WL ties are blind; averaging over Aut fails; small n is pointless;
- (e) Lean feasibility.

## 0. One framing fact that sorts the whole menu (derived)

**Fact W2.**
- *Claim.* Under H1, the stable colour-refinement (CR) partition of G is exactly the τ-orbit partition.
- *Proof.*
  - Every walk-count vector A^k·1 and every degree-class indicator is constant on CR classes.
  - H1 puts every orbit indicator 1_O inside their span. So each CR class lies inside one τ-orbit.
  - Conversely, τ ∈ Aut G preserves CR colours. ∎
- So G is a graph of **CR colour multiplicity ≤ 2**. The blocks between two pair-classes are
  CR-regular, so each is empty, a perfect matching or K₂,₂. This is exactly the M_τ decoration.

**Consequences** (derived from cited theorems).
1. *2-WL identifies G.* FKV state as "well known" that 2-WL solves isomorphism for vertex-coloured
   graphs of colour multiplicity ≤ 3 (Fuhlbrück–Köbler–Verbitsky, STACS 2020, arXiv:1907.02892
   [abs]). The usual attribution to Immerman–Lander (1990) is UNVERIFIED. 2-WL refines CR, so
   uncoloured G is also identified by 2-WL.
2. *2-WL separates G and K.* If Q is not a cut, then G ≇ K (Prop ISO, round 16, paper). By 1,
   2-WL distinguishes G from K.
3. *A small-treewidth pattern separates them.* By Dvořák (JGT 2010) and Dell–Grohe–Rattan
   (ICALP 2018) [repo], some F with tw(F) ≤ 2 has hom(F, G) ≠ hom(F, K).
4. *That pattern is large.* Hypomorphic graphs agree on hom(F, ·) whenever |V(F)| ≤ n − 1
   (`hom_counts_and_logic.md` S1). So every separating F with tw ≤ 2 has **at least n vertices**.

**Reading.**
- *Separation is solved; transport is the problem.* For CFI-type twists, the separating
  invariant here is cheap: 2-WL, F₂-rank, or tw-2 hom counts. The open part is moving any one of
  them through the deck.
- *The dead end is consistent with this.* The recorded walk-blind families are automorphic twists
  (i6 #5), so G^Q ≅ G there.
- *Sorting rule.* A field is worth importing for what it says about **transport**: deck data
  reaching order ≥ n, or card maps used as maps. Another separating invariant adds nothing.

## 1. Homomorphism indistinguishability and Weisfeiler–Leman

### 1.1 Colour multiplicity 2 and the conditional "hypomorphic ⇒ C³-equivalent"
- (a) Within colour classes of size ≤ 2, isomorphism is a ℤ₂-linear system:
  - one unknown s_i per class;
  - one equation s_i + s_j = q_ij per matching block.

  2-WL sees whether this system is consistent along cycles.
- (b) FKV (above): multiplicity ≤ 3 is identified by 2-WL, and multiplicity 4 is exactly where
  CFI lives. Dvořák and DGR: 2-WL equivalence ⇔ hom-indistinguishability over tw ≤ 2.
- (c) **ML under H1 follows from "hypomorphic H1-graphs are C³-equivalent"** (Fact W2). The
  first lemmas:
  - **(W2a)** Fact W2 itself. Easy, and G-only.
  - **(W2b)** Find a *spanning* tw-2 count that the deck recognizes and that sees [Q]. The
    candidate is the number of spanning theta subgraphs Θ_{a,b,c} with a + b + c − 1 = n, via
    Kocay's lemma plus Tutte's Hamiltonian-cycle theorem.
    - Its recognizability is open-type and UNVERIFIED.
    - Below order n, theta terms cancel (K9, PM⁺), so the spanning layer is the only new room.
- (d) Kill tests.
  - Not walk-blind, because 2-WL ⊋ walk data and it does separate.
  - The wall is the order budget (K12, Theorem K). (W2b) is the one way past it.
  - Tournament filter: are Stockmeyer pairs 2-WL-equivalent? Unknown (UNVERIFIED). If they are
    separated, then "hypomorphic ⇒ C³-equivalent" is false for digraphs and must use symmetry.
  - A 2026 search found no theorem that hypomorphic implies CR-equivalent. See also
    `options_logic_topology.md` A1 and arXiv:2406.09351 [abs], which runs CR on the deck.
- (e) Lean feasibility.
  - (W2a): low cost, about 100–200 lines (`Matrix.mulVec`, span membership).
  - Any WL statement: high. Mathlib has no WL and no treewidth.

### 1.2 Roberson oddomorphisms (CFI positivity)
- (a) Roberson, Thm 3.13 [text, ar5iv of arXiv:2206.10321; JCTB 2026]:
  - for connected G, hom(F, G₀) ≥ hom(F, G₁);
  - the inequality is strict iff F has a weak oddomorphism to G.
  - An oddomorphism (Def. 3.9) is a homomorphism in which every vertex is odd or even and every
    fibre contains an odd number of odd vertices. So it is surjective, and |V(F)| ≥ |V(G)|.
- (b) It detects the CFI twist exactly, by positivity against the untwisted side.
- (c) Translation: compare G and K with the balanced cover. Neither side is balanced, and the
  balanced cover is not deck-visible. First lemma: none that survives.
- (d) **Dead.** These are K9 and K12: there is no untwisted reference and no positivity, and
  naming costs more than n − 1.
- (e) High.

### 1.3 Homomorphism tensors and linear equations
- (a) Grohe–Rattan–Seppelt, *Homomorphism tensors and linear equations*, ICALP 2022 and Adv.
  Comb. 2025:4, arXiv:2111.11313 [abs]. Hom-indistinguishability over bounded treedepth (and a
  version for pathwidth) is equivalent to feasibility of explicit linear systems.
- (b) This turns "same counts" into "a fractional or linear isomorphism exists".
- (c) Write the deck relation as a linear system in X (rows V(G), columns V(K)), assembled from
  the card isomorphisms. Then ask whether the system forces X to respect fibres.
- (d) This is Prop AV territory: real-valued fake hypomorphs satisfy every linear tie. **Likely
  dead over ℝ or ℚ.** Over 𝔽₂ it is entry 6.1.
- (e) High.

### 1.4 Quantum isomorphism, binary constraint systems, planarity
- (a) Mančinska–Roberson: hom-indistinguishable over planar F ⇔ quantum isomorphic.
  Atserias–Mančinska–Roberson–Šámal–Severini–Varvitsiotis (JCTB 2019, arXiv:1611.09837 [abs])
  reduce linear binary constraint system (BCS) games over ℤ₂ to isomorphism games. They note
  that Arkhipov's theorem gives quantum-satisfiable but unsatisfiable BCSs from any non-planar
  graph (Arkhipov arXiv:1209.3819, UNVERIFIED content).
- (b) A ℤ₂ twist is invisible to planar patterns when the base is non-planar.
- (c) If M_τ is planar, planar patterns might see [Q]. First lemma: the 2-lift analogue of
  Arkhipov for a decorated base. Even then, the order budget remains.
- (d) Generic: it does not use the deck, only a pattern class. Leverage on transport: none.
- (e) Very high.

## 2. CFI theory: what separates twisted pairs, and can a deck emulate it?

- (a) Mechanisms, with sources:
  - The CFI isomorphism problem is the solvability of a ℤ₂-linear system. Rank operators over
    GF(2) decide it: Dawar–Grohe–Holm–Laubner, *Logics with rank operators*, LICS 2009, 113–122
    [abs/secondary].
  - Atserias–Bulatov–Dawar (TCS 2009): counting logic cannot express solvability of affine
    systems (UNVERIFIED wording).
  - Lichter, arXiv:2104.12999 (LICS 2021) [abs]: CFI over ℤ_{2^i} escapes rank logic even with
    an ordered base. The 2-power phenomenon recurs; see §7.
- (b) Over an *ordered* base, Gaussian elimination over 𝔽₂ decides the twist.
- (c) Under H1 the base is ordered:
  - the CR classes are the orbits (Fact W2);
  - D̄ is asymmetric (t5 §1.2).

  So G ≅ K ⇔ Q ∈ B¹, which is rank_𝔽₂[δ | Q] = rank_𝔽₂ δ. The card-level analogue (𝔽₂-ranks of
  A + cI + dJ, Gauss/Arf sums) is already line **R4 `gauss_sum_char2`**. The new item from this
  field is "rank at arity 2": the 𝔽₂-rank of matrices in the coherent algebra of each card.
  First lemma: is rank_𝔽₂ of a 2-WL-definable V×V matrix of G − v recognizable? Kelly does not
  give it, so this is probably not.
- (d) It survives the walk-blind kill (𝔽₂ is not spectral; K11 kills only odd p). It hits the
  transport wall unless it is phrased through Kelly-countable terms, as R4 does.
- (e) Medium for R4-type statements (`Matrix.rank` over `ZMod 2`). High for rank logic.

**Filter correction (new, [text]).** Egrot–Hirsch, *Seurat games on Stockmeyer graphs*, JGT 99
(2022) 278–311, doi:10.1002/jgt.22741, arXiv:2008.01327v4 [text, §§1, 4, 8]:
- Stockmeyer pairs "share the same deck" but have **different degree-associated decks** (§8, p. 29).
- The 2-colour Seurat game separates them.
- RC implies that ∀ wins the 3-colour game.

For graphs, the deck already carries the degree of the deleted vertex. So the correct digraph
control for graph arguments is Ramachandran's **open** degree-associated conjecture (JCTB 31
(1981) 143–149; Discrete Math. 46 (1983) 279–294, citations via Egrot–Hirsch). Stockmeyer itself
is the wrong control. The consequence: an argument that only uses the deck together with the
deleted vertex's degree is *not* refuted by Stockmeyer. The CLAUDE.md warning should be read with
this in mind.

## 3. Covering spaces and voltage graphs

- (a) The facts:
  - ℤ₂-voltage covers of a base B are classified by H¹(B; ℤ₂).
  - Fibre-preserving isomorphisms correspond to pairs (α ∈ Aut B, switching) with α*[σ] = [σ′].
  - An automorphism α lifts iff α*[σ] = [σ].
- (b) Sources:
  - Hofmeister, *Counting double covers of graphs*, JGT 12 (1988) 437–444 [secondary: counts via
    ℤ₂-cohomology].
  - Kwak–Lee, *Isomorphism classes of graph bundles*, Canad. J. Math. 42 (1990) 747–761,
    doi:10.4153/CJM-1990-039-3 [abs: algebraic characterization and counting formula].
  - Malnič–Nedela–Škoviera, Europ. J. Combin. 21 (2000), doi:10.1006/eujc.2000.0390
    [secondary: lifting criterion].
  - Gross–Tucker, *Topological Graph Theory* (1987), UNVERIFIED pages.
- (c) This is the language ML is already written in: Prop ISO, Lemma E and R1's crossed
  homomorphism c(ρ̄). The literature adds no transport mechanism. Its value is **foundational**:
  - a checked library lemma "fibre-preserving iso of decorated signed covers ⇔ decorated
    switching isomorphism of the base";
  - and the counting form "#iso classes = Σ over Aut-orbits on H¹", which feeds §5.
- (d) It survives trivially, because it contains no counts. It cannot close ML alone: ML is
  exactly about isomorphisms that are *not* fibre-preserving. For those, see Lauri–Mizzi–Scapellato
  and Mizzi 2026 (pointer in `card_maps_beyond_counts.md` §3.3). Hammack's direct-product
  cancellation work is the same area (UNVERIFIED, not opened).
- (e) **Medium**, and the best Lean value in this menu. It needs a signed-cover definition in a
  `Scratch` or child statement, `Equiv` on `V × ZMod 2`, and `SimpleGraph.Iso`. Mathlib has no
  graph coverings.

## 4. Zeta functions, L-functions and Chebotarev for graph covers

- (a) The Ihara zeta of a double cover factorizes as ζ_G = ζ_B · L(u, σ). The Euler product runs
  over prime cycles P, with the factor (1 − σ(P)u^{ℓ(P)})⁻¹. The Frobenius of P is its sign:
  P splits or stays inert.
- (b) Sources:
  - Stark–Terras, *Zeta functions of finite graphs and coverings I, II*, Adv. Math. (1996;
    2000/01, doi:10.1006/aima.2000.1917) [abs]: Artin L-functions for graph Galois covers.
  - Mizuno–Sato: Bartholdi zeta of coverings (UNVERIFIED citation).
  - Kenyon, *Spanning forests and the vector bundle Laplacian*, Ann. Probab. 39 (2011)
    1983–2017, doi:10.1214/10-AOP596 [abs]: the connection-Laplacian determinant equals a sum over
    cycle-rooted spanning forests weighted by Π(2 − tr hol). This is Forman 1993 in the line-bundle
    case.
- (c) **Diagnostic value only (derived).** In number fields, L(χ) determines a quadratic character χ,
  because primes are told apart by their norms. In graphs, primes are labelled only by length, so
  L(u, σ) sees only Σ_{ℓ(P)=ℓ} σ(P). PM⁺ (equal-length cycles of opposite sign) is exactly a
  collision of primes of the same norm.
  - A "named" edge zeta, with base-edge variables, determines σ up to switching (Zaslavsky 4.1).
  - Making names deck-visible is Theorem K's naming cost.
  - Side remark (derived): Sunada/Gassmann pairs cannot produce non-isomorphic *double* covers.
    Index-2 subgroups are normal, and Gassmann-equivalent normal subgroups are equal. So
    walk-blindness among double covers cannot come from Sunada's method.
- (d) **Dead as a route.** Ihara, Bartholdi, Kenyon and Kirchhoff-type data are spectral or
  weighted-walk data (i3 B.3; the Hadamard K₄,₄ pair is blind).
- (e) High.

## 5. Switching classes, two-graphs and switching reconstruction

- (a) Seidel switching classes on Kₙ correspond to two-graphs, which are 2-coboundaries; on a
  general graph, to [σ] ∈ H¹. Duality between orbits on H¹ and orbits on cycles: for a finite group acting on a finite
  abelian group A, the number of orbits on A equals the number on Â (Brauer's permutation lemma
  plus Burnside; standard).
- (b) Sources:
  - Mallows–Sloane, SIAM J. Appl. Math. 28 (1975) 876–880, doi:10.1137/0128070 [abs]: switching
    classes, two-graphs and Euler graphs are equinumerous. This is the duality above, with
    switching classes as cosets of the cut space and Euler graphs as its orthogonal complement.
  - Cameron, *Cohomological aspects of two-graphs*, Math. Z. 157 (1977) 101–119,
    doi:10.1007/BF01215145, with the companion JCTB 22 (1977) 297–298 [abs]. It gives a
    cohomological condition for a switching class to contain a graph carrying the full
    automorphism group of its two-graph: the obstruction to lifting automorphisms.
  - Cameron–Wells, *Signatures and signed switching classes*, JCTB 40 (1986), UNVERIFIED.
  - Duncan–Hoffman–Solazzo, arXiv:0810.3189 [repo]: the switching-class deck conjecture is
    **open**.
  - Stanley (JCTB 1985) [repo]; Ellingham–Royle (JCTB 1992) and Krasikov–Roditty (JCTB 1992) on
    switching reconstruction, UNVERIFIED content.
- (c) Two translations:
  - *Mallows–Sloane duality:* move the question from H¹(M_τ) to the cycle space, where cards
    count cycles. First lemma: the per-card versions of "orbits of Aut(D̄ − v) on H¹(M − v) ↔
    orbits on Z₁(M − v)", tied by Kelly cycle counts.
  - *Cameron:* his lifting obstruction is the global form of R1's crossed homomorphism c.
- (d) The duality is i2 #13 (`torsor_level_set_class`, merged into R4). The two-graph deck is
  killed in i3 B.5: a K₂,₂ flip is not a Seidel switch, and DHS is open. **Low novelty.**
- (e) Duality: medium (`AddChar` and Burnside exist in Mathlib). Cameron: high.

## 6. Topological combinatorics: Borsuk–Ulam, Stiefel–Whitney, Smith theory

### 6.1 Chain-level Borsuk–Ulam, and gluing card maps over 𝔽₂ (new, derived)
- (a) Wu–Yang, *A chain-level Borsuk–Ulam obstruction proof of Norine's antipodal-coloring
  conjecture*, arXiv:2607.19276 (Jul 2026) [abs]:
  - assume a counterexample;
  - build an antipodally equivariant, augmentation-preserving chain map between cellular chain
    complexes;
  - exclude it by a purely algebraic chain-level obstruction.

  Babson–Kozlov (Ann. Math. 165 (2007), arXiv:math/0402395 [abs]) is the space-level ancestor:
  powers of Stiefel–Whitney classes of Hom(C_{2r+1}, G), under the reflection of the odd cycle.
- (b) An existence statement from ℤ₂-equivariance, proved at the level of *chains*. Chains can be
  added; maps cannot.
- (c) **Translation (derived sketch; not refuter-checked).**
  - Take F = ∅ (free τ) and treat the inner pair edges separately (they need subdivision).
  - Pick a card map f_x for one hole x in each τ-pair, and set f_{τx} := τ f_x τ.
  - Define Φ := Σ_x (f_x)_#, extended by zero on the cells at x.
  - Its failure to be a chain map is the 0-chain f_v(u) + f_u(v) at each edge uv. This has
    augmentation 0, so a path correction repairs it. τ-equivariant choices are possible.
  - So Φ : C_*(K; 𝔽₂) → C_*(G; 𝔽₂) is an **equivariant chain map** with ε-degree n − 1, which is
    odd because n = 2|I|. This uses only the existence of cards. No averaging is involved: the sum
    is over 𝔽₂, where w₁ lives.
  - Naturality of the extension class gives Φ̄*[σ] = [σ] + [Q] in H¹(D̄; 𝔽₂).
  - This is no contradiction by itself: *some* linear Φ̄_* always solves it.
  - **First lemma:** compute Φ̄_* on H₁ as id + N, where N is supported on the fibre defects of
    the f_x. The result is an 𝔽₂-linear identity Q(Z) = Σ_x σ(defect cycle of f_x on Z̃). That is
    a linear strengthening of Lemma T. ML follows if some Z has every defect term zero, i.e.
    defects avoid Z̃.
- (d) Kill tests.
  - Not walk data.
  - Prop AV concerns real averaging and does not obviously transfer to 𝔽₂. Whether an 𝔽₂ "fake
    hypomorph" exists is the kill test: if one does, the identity is vacuous.
  - Tournaments have no involution, and hypergraphs have no 1-dimensional chain complex.
  - The risk is that N carries no constraint beyond Lemma T.
- (e) Medium. The chains are `Finsupp`/`Finset` sums over `ZMod 2`, and graphs are
  1-dimensional, so no homology library is needed.

### 6.2 Smith theory and FPK
Smith theory's |X^τ| ≡ |X| (mod 2) is exactly FPK. Equivariant marks collapse to it (i3 B.1);
mod 4 is i5 #12. The Z₂-index (the box complex) of a 1-dimensional free ℤ₂-graph only records
whether σ is balanced, because w₁² = 0 on a graph. **Nothing new beyond FPK.**

## 7. Local–global principles, 2-primary obstructions, asymmetry criticality

### 7.1 Ш (Tate–Shafarevich) formalism and Grunwald–Wang
- (a) A twisted form that is trivial at every "place" can still be globally non-trivial. The
  obstruction is Ш¹ = ker(H¹(global) → Π_v H¹(local)).
  - Grunwald–Wang: failures of the Hasse principle for cyclic characters occur only at 2-power
    orders (standard; Artin–Tate; Neukirch–Schmidt–Wingberg Ch. IX; UNVERIFIED page refs).
  - Burnside (1913) and Wall: *class-preserving outer automorphisms* of 2-groups are "locally
    inner, globally not" (UNVERIFIED details).
- (b) The precise algebraic shape of "every card isomorphic, globally not".
- (c) **Abelian Ш vanishes (derived).**
  - The kernel of H¹(M; ℤ₂) → Π_i H¹(M − i; ℤ₂) is zero unless every Q-odd cycle is Hamiltonian
    in M.
  - At a fixed-point hole the restriction is the identity. That is QD(a)'s content.
  - So all of ML is the *non-abelian* Ш, twisted by Aut(D̄ − v). This is R1's profile.
  - The 2-primary pattern repeats across fields:
    - Stockmeyer on ℤ/2^k;
    - Kocay mod 4;
    - Lichter over ℤ_{2^i};
    - Grunwald–Wang;
    - Lemma S, which disposes of odd parts.

  First lemma: show that a counterexample needs a *cyclic* 2-subgroup of order ≥ 4 in some
  Aut(G − v) that interacts with τ (an element whose square is conjugate to the image of τ).
  Otherwise Lemma S plus the dihedral normal form (R2 C1.2–C1.5) close it.
- (d) Group-theoretic, so it is not walk-blind and not averaging. Tournament check: Stockmeyer's
  tower is ℤ/2^k, which is consistent with the conjecture that order ≥ 4 is needed.
- (e) Medium. `IsPGroup.card_modEq_card_fixedPoints` (`GroupTheory/PGroup.lean`), `Sylow`, and
  `RepresentationTheory/Homological/GroupCohomology/` exist.

### 7.2 Asymmetric graphs whose deletions are symmetric
- (a) R1's profile asks for:
  - D̄ asymmetric;
  - Aut(D̄ − v) ∋ ρ̄_v carrying the twist, for every v ∉ T.
- (b) Sources:
  - Schweitzer–Schweitzer, *Minimal asymmetric graphs*, arXiv:1605.01320 [abs]. There are
    exactly **18** minimal asymmetric graphs (Nešetřil's conjecture). They coincide with the
    minimal involution-free graphs. The definition of minimal is UNVERIFIED (presumably: every
    proper induced subgraph on ≥ 2 vertices is symmetric).
  - Hartman–Pokorná–Trlifaj–Vena, arXiv:2508.19189 [abs]: graphs with a unique
    *almost-asymmetric* card (at most one non-trivial orbit) are reconstructible from the
    (≤ n−1)-graphlet degree distribution. That input is stronger than the deck, per the
    abstract.
  - They note that no RC result uses asymmetry. Searched: no theorem on "every vertex-deletion
    symmetric".
- (c) First lemma: port the Schweitzer local analysis (how deleting a vertex creates a symmetry)
  to *vertex-deletion-critical* asymmetric decorated graphs. Show that this property cannot hold
  at every v ∉ T when T is small, for example T = one cycle. A positive answer empties R1's profile.
- (d) G-only, and a structural theorem. It is calibrated by i4 #13 (marker necklace) and t5 §2.6,
  both of which fit the profile, so the lemma must break those.
- (e) Medium (`SimpleGraph.Iso`, `Equiv.Perm`; finite case analysis is not allowed by the rules).

## 8. Reconstruction in other categories that uses or defeats a twist

- **Stockmeyer** (JGT 1 (1977); JCTB 31 (1981)):
  - The twist sits in an antipodal pair (`card_maps_beyond_counts.md` §2.1).
  - New here: it is visible to the degree-associated deck (§2).
- **Kocay 3-graphs** (JCTB 42 (1987)): the missing invariant is the link at a vertex. For a graph
  the link is a set, so it carries no matching to flip.
- **Pouzet:** ternary relations have no threshold (`options_logic_topology.md` E1).
- **Maynard–Siemons** (Aequationes Math. 70 (2005)) [repo text]:
  - imprimitive wreath products have non-reconstructible sets of size about |Ω|/2;
  - ℤ₂ ≀ Sym(I) on 2|I| points, with blocks = τ-pairs, is exactly this case.
  - **Calibration (derived):** any argument that uses only the pair-block structure and a group
    action is false. It must use edges between blocks.
- **Radcliffe–Scott** (Graphs Combin. 22 (2006)) [repo]: reconstruction number via a normal
  subgroup N and G/N. Here N = ℤ₂^I is the swap group and G/N acts on the base. The translation
  is a bound in terms of the fibre group and the base group. Low, because their decks are small
  subsets and not near-full cards.
- **k-deck and the Möbius / Nash-Williams lemma:** collapses at the vertex level (dead end 3).

## 9. Algebraic and representation methods
- **Hecke/Radon:** the deck as the image of the down-operator followed by the S_n quotient. The
  kernel is large (`groups_and_harmonic.md` E2). Dead for twists.
- **S_n characters:** the same.
- **Signed Tutte and frame-matroid polynomials of (M_τ, σ)** (Zaslavsky's biased graphs;
  Kauffman 1989, UNVERIFIED):
  - They depend on the set of balanced cycles.
  - The deck reaches them only through τ-invariant edge sets, mod 2, by pairing non-invariant
    sets under τ in T_G. That is U1 `spanning_tau_parity`.
  - U1 is blind on complete-block-only decorations (i2 #2).
- **Spin-glass gauge invariance** (Ising on the cover restricted to τ-antisymmetric spins is the
  spin glass on (M, σ) at 2β; derived): its integer form is again U1, and its high-temperature
  expansion is R4's Eulerian sign sum.
- **Ihara/Bartholdi:** §4, dead.
- **Generalized spectrum** (W. Wang's 2-adic level of rational orthogonal matrices, JCTB 122
  (2017) [repo]): the level-2 (Hadamard) matrices are exactly the blind family. It needs a cyclic
  vector in Anti, and that is K19. Dead unless a card is (almost) controllable. In that case
  Hong 1982 and Wang–Wen–Guo, EJC 32(4) (2025) #P4.33, Thm 5 [text] already close the case.

## 10. Knot mutation (wildcard, analogy only)
- Conway mutation flips a 4-ended tangle, which is a ℤ₂ twist. Mutants share the Jones, HOMFLY
  and Alexander polynomials and the hyperbolic volume. Satellite (cabled) invariants, genus and
  similar invariants separate them (standard; UNVERIFIED specifics).
- The graph analogue of cabling would be a deck-functorial construction G ↦ Φ(G). Only the
  complement qualifies.
- No leverage. It is recorded so that nobody re-derives it.

## 11. Coverage of the requested list

| Requested | Entry | Verdict |
|---|---|---|
| Lovász, Dvořák, DGR, Seppelt, Neuen | 1.1, 1.3 | transport wall; 1.1 gives the conditional reduction |
| Mančinska–Roberson, oddomorphisms | 1.2, 1.4 | dead / generic |
| CFI separation, rank logic, 𝔽₂ | 2 | = R4; new filter fact on Stockmeyer |
| Kwak–Lee, Feng, Hammack | 3 | foundational; Feng not opened (UNVERIFIED) |
| Mizuno–Sato, Ihara/Bartholdi | 4, 9 | dead, diagnostic |
| Zaslavsky, Seidel, Mallows–Sloane, Cameron | 5 | low novelty; Cameron = global c |
| Borsuk–Ulam, Stiefel–Whitney, arXiv:2607.19276 | 6.1 | new: 𝔽₂ chain gluing |
| Stockmeyer, Kocay, orbit reconstruction, switching, k-deck | 8, 2 | calibrations |
| Hecke/Radon, characters, signed Tutte, Ihara of the cover | 9 | dead or U1/R4 |
| Added: Ш / Grunwald–Wang, asymmetry criticality, WL multiplicity, knot mutation | 7, 1.1, 10 | — |

## 12. Ranked shortlist

Score = (chance of real leverage on [Q]) × (novelty against R1–R5, U1–U2 and K1–K24).

1. **W2 (§0, §1.1): CR classes are the τ-orbits under H1, so 2-WL separates G from K, so ML
   reduces to "hypomorphic H1-graphs are C³-equivalent".**
   - The first lemma (W2a) is cheap in Lean.
   - The live question is (W2b): find a spanning tw-2 count the deck recognizes (spanning thetas)
     that sees [Q].
2. **𝔽₂ chain-level gluing of card maps (§6.1).**
   - Sums of card maps over 𝔽₂ give an equivariant chain map, with no averaging.
   - w₁-naturality gives a linear identity between Q and fibre defects.
   - First lemma: compute Φ̄_* = id + N.
3. **Vertex-deletion-critical asymmetry (§7.2).** Port Schweitzer–Schweitzer's finiteness
   technique to the R1 profile, aiming to show it is empty when T is small.
4. **2-primary focus via Ш / Grunwald–Wang / class-preserving automorphisms (§7.1).**
   - Abelian Ш = 0 (derived).
   - Conjecture: a counterexample needs a cyclic 2-subgroup of order ≥ 4 interacting with τ.
5. **Degree-associated filter (§2, Egrot–Hirsch; Ramachandran).**
   - Stockmeyer pairs differ on degree-associated decks.
   - Re-screen killed routes whose only kill was "also works for tournaments".
6. **Decorated voltage-cover library (§3).** No leverage on [Q] by itself, but the cleanest
   Lean foundation: "fibre-preserving iso ⇔ switching iso", and Prop ISO in Lean.
7. **Arity-2 𝔽₂-rank (rank logic, §2).** Extends R4 from rank(A + cI + dJ) to coherent-algebra
   matrices of cards. Likely blocked by Kelly visibility.
8. **Mallows–Sloane duality H¹ ↔ cycle space, per card (§5).** Overlaps i2 #13; keep it as a tool
   for R4 and U1.

Not recommended: §1.2, §1.4, §4, §9 and §10, which are dead or generic.

## Sources opened or checked this session
- Egrot–Hirsch, arXiv:2008.01327v4 [text]: https://arxiv.org/abs/2008.01327
- Roberson, arXiv:2206.10321, Def. 3.9 and Thm 3.13 [text]: https://ar5iv.labs.arxiv.org/html/2206.10321
- Wang–Wen–Guo, EJC 32(4) #P4.33 [text]: https://doi.org/10.37236/13610
- Wu–Yang [abs]: https://arxiv.org/abs/2607.19276
- Fuhlbrück–Köbler–Verbitsky [abs]: https://arxiv.org/abs/1907.02892
- Schweitzer–Schweitzer [abs]: https://arxiv.org/abs/1605.01320
- Hartman et al. [abs]: https://arxiv.org/abs/2508.19189
- Grohe–Rattan–Seppelt [abs]: https://arxiv.org/abs/2111.11313
- Atserias et al. [abs]: https://arxiv.org/abs/1611.09837
- Kwak–Lee [abs]: https://doi.org/10.4153/CJM-1990-039-3
- Mallows–Sloane [abs]: https://doi.org/10.1137/0128070
- Cameron 1977 [citation]: https://doi.org/10.1007/BF01215145
- Kenyon [abs]: https://doi.org/10.1214/10-AOP596
- Babson–Kozlov [abs]: https://arxiv.org/abs/math/0402395
- Stark–Terras II [citation]: https://doi.org/10.1006/aima.2000.1917
- Hofmeister 1988, Malnič–Nedela–Škoviera 2000, Dawar et al. 2009, Lichter 2021: search records only.
