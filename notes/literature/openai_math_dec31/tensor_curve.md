# The arithmetic tensor curve (openai/math, Dec 30–31 2026): verdict for the card-map question
2027-01-02. Nothing here is checked. The manuscripts are data; their claims are UNVERIFIED. Graph
translations are my own paper arguments [derived], not reviewed.
`T/` = `/home/db/repositories/math/preprints/The-arithmetic-tensor-curve-December-30-2026/`, file
`T/<paper>/paper.tex:<line>`. `L/` = `/home/db/repositories/math/lean/OAI/`.

**Verdict: nothing usable. No candidate is proposed.** The closest mechanisms (section 2) are restatements or
need data that a deck does not give.

**Question (N3, r94 `classes.md` §3).** G, H aligned hypomorphs with a common equitable partition π and equal
quotients. Why must some card map f_v : G − v → H − v preserve π?

## 1. Why the series does not transfer
- **Place.** A place v gives a conjugacy class φ_v inside *one* fixed group Z_F; the object is a homomorphism
  Z_F → GL_n. The nearest role for a place is a hole v, with G − v as local datum.
- **What pays for the gluing.** (a) Infinitely many places, whose conjugates span the full matrix algebra
  (`recognition:separate`, VII:1097) and obey orthogonality (`indices:linear`, XXII:619). (b) One domain group that all
  local data share. A deck has n places, and the cards share no group. The only group at hand, ⟨f_w⁻¹f_z⟩, depends on
  the choice of maps (r82 `holonomy.md`).
- **The output is linear.** Strong multiplicity one yields an intertwiner in GL_n or U(n). For graphs the counterpart is
  an orthogonal Q with Q A_G = A_H Q, known already from cospectrality. We need Q in S_n. That step is exactly where the
  series meets its own packets (section 2, M2).

## 2. Mechanisms, exact card analogue, verdict
**M1. Marker with a small centraliser** (Yu's trick). XXIV §1 "Keeping the smaller group visible" (:295),
`local:match` (:2405), `markers:inertia` (:1824). If two local maps send one element to the same s, every conjugator
lies in Z(s) = H, the smaller group. This is the shape closest to N3: it forces *every* conjugator into the block group.
- *Analogue.* Let D_G, D_H be matrices built from G − v, H − v by one isomorphism-invariant rule, with level sets
  π|_{V−v}. Then f_v D_G = D_H f_v for every card map, so f_v preserves π.
- *Input.* π|_{V−v} must be an invariant of the unlabelled card. In XXIV the marker comes from twisting the unknown by a
  known character. Here the twist would be a gadget joined to the cells, and the deck of the twisted graph is the
  π-coloured deck, which is not given. This is the known failure "the twist does not commute with taking the deck" (r73
  `sweepB_arith.md` §5b).
- *Restatement check.* The lemma is trivial. Its hypothesis is a side class (walk cells visible in a card), and nothing
  consumes the negation. Where the coloured deck is given, naming at order n − 1 is already G (r92 `mwk.md` §2). **Dead.**
**M2. Packets: locally conjugate, globally not.** XXII `indices:nine` (:872), `indices:finite` (:708); X
`local:residual` (:2411), `local:spin` (:2648).
- *Content.* The obstruction is a class in ker(H¹(Q, C) → ∏_a H¹(⟨a⟩, C)). In both examples each local image has an extra
  centralising reflection of determinant −1, which absorbs the global defect. The two global maps are conjugate in O(8)
  and not in SO(8).
- *Analogue.* The defect at v is absorbed by a card symmetry: f_v breaks π and can be repaired iff the coset
  f_v·Aut(G − v) contains a π-preserving map. This describes a counterexample; it does not exclude one.
- *Already here.* `fields_menu.md` §7.1 (non-abelian Ш, class-preserving automorphisms) and §7.2 (asymmetric graph,
  symmetric cards). The series adds no vanishing theorem that fits: `local:acceptable` (X) covers SU(n), Sp(n), G₂ and
  takes square roots inside the commutant, which leaves the permutation matrices. **Known, no new tool.**
**M3. Extra invariant that splits a packet: joint moments.** X `strict:polynomial` (:2798), `strict:moments` (:2848); the
Pfaffian in `local:spin` reads two lifts at once, where every single element agrees.
- *Analogue.* N = ∏_c Sym(C_c). Equality of the N-averaged moments of A_G and A_H in all degrees ⇔ a π-preserving
  isomorphism G → H. These moments are the π-coloured subgraph counts.
- *Input.* The deck gives the uncoloured counts. Coloured counts need positions of colours on a copy, i.e. the gap
  between content counts and coloured counts (r92 `mwk.md` §5). First open instance there: tr(X(s)A X(t)A X(u)A).
- *Restatement check.* As a hypothesis it is equivalent to the conclusion. **Dead.**
**M4. Multiplicity formula.** XXII `intro:count` (:320), Theorem 1.2; F₄ form n = N − R + Rh in the guide
(`T/guide/guide.tex`, "The exceptional weights"). A spectral count, known independently, is compared with a sum over the global classes.
- *Analogue.* For one deck, N = number of isomorphism classes, R = Σ 1/|Aut G_i|. A second evaluation of N or R from the
  deck would be needed.
- *Input.* Absent. Kelly and Kocay identities hold for each G_i separately, so they bound neither N nor R. Saying
  "N = 1" is the conjecture. **Dead.**
**M5. Recognition from a determinant line.** VII `thm:recognition` (:937), `recognition:copies` (:1208). A function m on
Z^n with Σ_i R_i(z) m = tr A(z)·m recovers a representation, since rows can be translated independently and one type can be
replaced by a matrix unit.
- *Analogue.* The mixed determinant with row i taken from its own matrix. A deck gives only the n principal cofactors of
  one matrix xI − A. Independent row moves do not exist.
- *Output.* A representation up to equivalence, so again spectral data. **Dead.**
**M6. Cyclic intersection numbers.** IV `thm:short` (:356), `thm:profile` (:13032), `profile:places` (:13162).
- Answer to the brief's question "is there more than the spectrum?": **no**. I_n(P) = μⁿ + νⁿ − Tr A(P)ⁿ. The profile P is
  chosen so that each eigenvalue encodes its type and frequency; the numbers return the multiplicities only. The local
  factors in `profile:places` need the markings and all character twists as extra input.
- `thm:graphs` (:284) says the kernel g(P) determines P. Analogue: Σ_v t_v P_{f_v} determines t. This fails, because
  permutation matrices are linearly dependent, and it would say nothing about π. **Dead.**
**M7. Local characters that do not glue.** VI `inverse:sign-example` (:61194), `realization:positive` (:73297). A class
function can be a character on every cyclic subgroup with coefficients ½. Positivity is restored only because the
traces come from one given τ on the same curve, that is, from a global object assumed in advance. For cards that
object is the isomorphism. **Dead.**
**M8. Gluing witnesses across a graph of ranks.** XXVI `inverse:tail` (:261775), `inverse:joining` (:261916).
Pairwise tests suffice iff every tail of the test graph is connected; compactness turns finite tests into one element.
- *Analogue.* Card maps that agree on pairs of holes, glued along a connected graph of pairs.
- The trigger (agreement) is `comp f z w = 1`, equivalent to G ≅ H (r77; r79 `triage.md` §1, §5). The source of agreement
  is that infinitely many ranks tail off, which has no finite counterpart. **Dead, restatement.**
**M9. Tensor price** (I §2, `thm:price`, `price:admissible`). Functionals extending log-rank, invariant under separate
linear maps on each leg.
- On two sites it *is* matrix rank. For a graph, A has two legs, so there is no new number and symmetry of A is not used.
  Tensors with more legs built from A reduce to cut ranks or apply equally to hypergraphs (r73 `sweepB_arith.md` §9). **Dead.**
**M10. Gelfand–Kazhdan criterion** (Lean: `L/RepresentationTheory/Langlands/GK/Criterion.lean`, structure `Criterion`;
`GK/Symmetric.lean`). The only place found where a transpose-type symmetry gives uniqueness: if an anti-involution fixes
the double cosets, the multiplicity is one.
- *Analogue.* All basis relations of the coherent closure of A are symmetric, so the algebra is commutative.
- *Killed by the r94 test family.* Two nonisomorphic srg(25,12,5,6) have symmetric commutative rank-3 algebras, isomorphic
  as coherent algebras, and the graphs still differ. Multiplicity-freeness also fails to separate pairs from triples
  (`groups_and_harmonic.md`, E2 and item 5). **Dead.**

**Also seen.** VI `inverse:central` (:69075): a transitive group preserving a table that is also right-invariant is
regular; the needed right invariance has no source in a deck. XXIV `finite:test`, `finite:bound` (:1169, :1200): a uniform bound
on the packet size, by openness of orbits, trivial for finite groups. XI–XIV: extension classes that no trace sees,
found from differences of Frobenius fixed points; abelian coefficients, and abelian Ш is zero here (`fields_menu.md` §7.1(c)).

**Symmetry filter.** Apart from M10, no mechanism uses A = Aᵀ. Each would apply to tournaments as stated, where N3-type
conclusions fail. That alone rules them out as the missing step.

## 3. Lean folders outside number theory
`L/{Combinatorics,GroupTheory,LinearAlgebra,RepresentationTheory,CategoryTheory,Optimization,Probability,Logic}/Langlands`:
853 files, about 6,600 theorems and lemmas. File names and a sample of module titles listed; statements filtered by keyword for
six folders (not CategoryTheory, Probability). These are support files: ranked lattices, section gluing, Galois cohomology, smooth
representations, laws of random scores. No graph-theoretic file was seen.
- `Combinatorics/Langlands/WalkDefs.lean` ("cyclic-weight walks") concerns chains of submodules, not graph walks.
- `LinearAlgebra/Langlands/PermCycles/Trace.lean:87` `trace`: trace of slotwise maps followed by a permutation is a product
  over cycles. This is the standard link between permutations and power traces, so spectral.
- `Logic/Langlands/Stage/StageRealize.lean:132` `glue`: gluing along a dense refinement; needs extension at every stage.

## 4. Coverage (honest)
- **Read in full:** VII §3 through `recognition:copies`; VI `inverse:sign-example`; X `local:residual`, `local:spin`,
  `strict:polynomial`; XXIV `finite:test` with proof; XXII §3 up to `indices:nine` (its proof only in part); IV §1.2–1.3 and the recovery
  subsections of §18.
- **Read in part:** the guide (most sections; not the elliptic, height, Abel–Jacobi and period parts), I §2, VI
  `inverse:central`, XXIV `local:match`, XXVI `inverse:joining`, `GK/Criterion.lean`.
- **Skimmed:** the abstract of every paper (`CONTENTS.md`, family 389) and the opening pages of every introduction, not all
  introductions to the end.
- **Not opened:** all other proofs, in particular the trace-formula parts of XXII, XXI, XXIII, XXV–XXIX beyond the
  introductions, and the constructions in VII.A and VII.B. A usable lemma buried there is possible; the abstracts and
  opening pages give no sign of one.
