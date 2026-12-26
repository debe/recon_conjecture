# r60 colhagos: red-team review (round 60)

Scope: the Lean text of `r60_colhagos_graded.lean` (round-60 part), `r60_colhagos_kill.lean`, and
`handoff.md`. Compilation was not redone (the main session reports exit 0, no `sorry`, standard
axioms). Nothing here is checked. Scripts: `review_witness.py`, `review_wd.py`,
`review_search_wd.py` in this directory. `<R>` = this step id; the leaf is `<R>__x__rest__r__r__r__r`.

## Verdicts

| # | Question | Verdict |
|---|---|---|
| 1a | Is the regime of `deg_inner_instance_ind` / `pm_stage1` non-empty for H1 graphs? | **Non-vacuous, with a witness** (n = 14, below) |
| 1b | Is it non-empty on the open leaf? | **Undecided.** The witness satisfies the D-line clauses (connected, co-connected, diam G = diam Gᶜ = 2), H1, `h1_cyclic` and `walk_degenerate`, but the leaf's WD clause excludes it. No leaf member is known at all |
| 2 | `KrylovBound`, `GlobalTieTarget`, `ColHagosTarget` | Faithful, and neither side is degenerate. But `colHagos_iff_globalTie` is a linear-algebra repackaging, not a reduction (details below) |
| 3 | "Exact blocker" | Correct as an upper bound on what is still open. "Precisely" overstates it. In substance it is the classical spanning-subgraph wall |
| 4 | `pm_stage2` | Plausibly sound, and simpler than the sketched induction. Its candidate class contains the witness, which is a WD graph, so that member is not in the leaf. Whether the class meets the leaf is **undecided** |

No concrete flaw was found in any compiled statement. Below is one sharpening and two
over-statements in the prose.

## 1. Vacuity

**Paper bound (sharper than the handoff's).** Over ℚ, H1 says W := span{wv G k} + span{degree-class
indicators} contains every τ-invariant vector. W is τ-invariant by construction, so H1 ⟺ W = Sym,
and dim Sym = n − p, where p is the number of τ-pairs. Both spans contain `1` and `deg = wv G 1`.
These are independent once D ≥ 2. D = 1 (a regular graph) is impossible under H1 for n ≥ 3,
because then W is the constants. Hence

  n − p ≤ r + D − 2  (the handoff uses r + D − 1).

Together with the regime `1 + 3D + r ≤ n`, this gives **p ≥ 2D + 3**. The handoff has ≥ 2D + 2,
so its "W2 is outside" remark still holds. Also r ≥ D is forced: if D > r, then 4D + 1 ≤ n and
n − p < 2D − 2 < n/2, which is a contradiction. The smallest possible case is D = 2, p = 7, r = n − p.

Side fact used below: Sym ⊆ W ⊆ (vectors constant on the colour-refinement cells). So under H1 the
1-WL partition is exactly the τ-orbit partition.

**Witness** (`review_witness.py`; a random τ-invariant construction, stopped at the first hit):

- G = graph6 `M`h@]aFNDWfY\gRd_`, n = 14, 43 edges.
- τ = x ↦ x ± 7, fixed-point-free, p = 7. It is the only nontrivial automorphism (|Aut| = 2).
- Edges: (0,1) (0,4) (0,7) (0,8) (0,10) (1,5) (1,7) (1,12) (1,13) (2,3) (2,4) (2,6) (2,9) (2,10)
  (2,11) (2,12) (3,7) (3,9) (3,11) (3,12) (4,6) (4,9) (4,10) (4,11) (4,13) (5,6) (5,8) (5,9)
  (5,10) (5,12) (5,13) (6,8) (6,11) (6,12) (6,13) (7,8) (7,11) (8,12) (9,10) (9,11) (9,13)
  (11,13) (12,13).
- H1 is checked against its Lean definition:
  - τ is involutive and an automorphism;
  - the ℚ-nullspace of {wv G k : k ≤ n+1} ∪ {degree-class indicators} has dimension 7, and every
    basis vector is τ-antisymmetric. Integral and rational H1 agree after scaling.
- Degrees {5, 7}, so D = 2. The Krylov dimension is 7, so `KrylovBound G 7` holds and
  `KrylovBound G 6` fails, which makes r = 7 sharp.
- The regime holds: 1 + 3·2 + 7 = 14 ≤ 14, and 1 + 4·2 = 9 ≤ 14. It is tight, as the bound predicts.
  `pm_stage1` covers rooted patterns on k ≤ 7 = p vertices.
- G and Gᶜ are both connected, with diam G = 2 and diam Gᶜ = 2.
- MG(G, τ) has 7 vertices and 7 edges. It is connected, its only cycle is a triangle, and its
  diameter is 5. So it is not acyclic, which satisfies the leaf's `h1_cyclic` clause.
- The `walk_degenerate` clause holds, since dim W^⊥ = 7 ≥ 2.
- **WDCond holds** for τ: no non-cut Q ⊆ MG has diag((B^Q)^k) = diag(B^k) for all k ≤ 2n+1 (the
  rational generating-function bound). The leaf contains
  ¬(∃ τ, H1 ∧ ∀ Q ⊆ MG, diag-tie → fractional-card-hypothesis → Q is a cut), and that inner
  formula is a weakening of WDCond. So **G is not in the leaf**.

**On the leaf.** A bounded random sweep (`review_search_wd.py`) tried 268 436 τ-invariant graphs
with p ∈ {7, 8, 9} and f ∈ {0, 1, 2} fixed points. It found 74 graphs in the regime with diameters
2/2 and H1, and **none failed WD**. This is not evidence of vacuity: random τ-invariant graphs are
WD-rigid, and the leaf has no known member at all. Undecided.

Remark. For D = 2 the degree-class indicators are affine in wv G 1. So on the witness,
`deg_inner_instance_ind` is the {1, deg}-coloured 4-walk tie, with patterns of 4 + 3 ≤ 7 vertices.
The "pure G-colour at an inner position" in the handoff is then only the degree. This matches the
handoff's own remark that the degree instance is strictly weaker than the generator words.

## 2. Definitions

- **`KrylovBound G r`** (integer annihilator form) ⟺ span_ℚ(wv G 0..r−1) = span_ℚ(all wv G j).
  The least such r is the number of main eigenvalues. It is false at r = 0 for n ≥ 1, true at
  r = n by Cayley–Hamilton, and sharp on the witness. Not degenerate.
- **`pm_principle`** is a direct use of H1. The D-moments are turned into class sums by Lagrange
  interpolation (`class_sum_zero`); correct.
- **`ColHagosTarget`** quantifies over all IsGen words (any k, any degree class), H1 G τ, Q ⊆ MG,
  and identically card-aligned TW. This is the intended statement, and it is not vacuous: Q = ∅
  satisfies all hypotheses.
- **`GlobalTieTarget`** asks for the pairings with **all** j and **all** m.
  `colHagos_iff_globalTie` is:
  - ⇒ : summation (trivial);
  - ⇐ : `word_tie_of_global_all`, i.e. `pm_principle` with the trivial Krylov bound. The
    coloured diagonal difference g is τ-invariant and orthogonal to W = Sym, hence 0.

  So the equivalence is a correct reformulation of the same target, and neither side is weaker.
  It is **not a reduction**. Read it only as "the target, written as global hom counts". The
  truncated form `colHagos_word_iff_global` (j < r, m < D) is the informative one, because it
  makes the set of needed global counts finite.

## 3. The "exact blocker"

- Expanding each needed global count hom(F, X) as Σ_θ inj(F/θ, X), the quotients on fewer than n
  vertices are tied by the checked `kelly_hom_count`. The remainder is a combination of counts of
  **spanning** subgraphs of specific connected isomorphism types: homomorphic images of a cycle
  with pendant paths and stars.
- That is the classical wall. If s(F, ·) were known for every connected spanning F, s(G, H) = 1
  for |E(H)| = |E(G)| would give reconstruction outright.
- So "the open cases are precisely the patterns on ≥ n vertices" is right as an upper bound on
  what is open. It is not "precisely": some ≥ n-vertex combinations are already known, and others
  follow from H1 linear relations, the way `KrylovBound` removes j ≥ r.

Known results that already reach ≥ n-vertex patterns (citations from memory, **UNVERIFIED** in
this repo):

- Kocay's lemma: Kocay, "On reconstructing spanning subgraphs", Ars Combin. 11 (1981); also
  Bondy's manual (1991) §5. It gives s(F, G) for every **disconnected** spanning F.
- Tutte (1979), "All the king's horses". It gives the characteristic polynomial, the number of
  Hamiltonian cycles, the number of spanning trees, and the Tutte (rank) polynomial, hence the
  number of connected spanning subgraphs with each edge count.
- Uncoloured words gain nothing from either. The checked Hagos tie already gives index-wise closed
  walks of every length, so every uncoloured `GlobalTieTarget` pair is already settled.
- Degree-coloured words: the Laplacian characteristic polynomial is reconstructible. Kelmans'
  forest expansion of det(xI − L) gives forests with ≥ 2 components through Kocay, and spanning
  trees through Tutte (UNVERIFIED). That yields tr((D − A)^k) for every k: one global trace per
  length. Not index-wise, and not the tailed words.
- I know of no result giving degree-weighted generalised characteristic polynomials
  det(xI − A − tD) for all t (UNVERIFIED either way).
- None of these gives the generator words of length 3 that `no_bad_of_gen_tie_len` needs.

## 4. `pm_stage2` (statement shape; not compiled)

- **Soundness argument** (shorter than the C(t) ⟹ P(t) induction in handoff §3):
  - `hspan` says that, over ℚ, the τ-invariant vectors lie in the span of the G-rooted counts of
    patterns on ≤ s' vertices.
  - By `htied` the same coefficients express each u_i through the K-rooted counts.
  - Multilinearity turns Σ_φ Π u_i(φ ρ_i) into a fixed ℚ-combination of hom counts of F with
    rooted patterns glued at the ρ_i. These have ≤ k + t(s' − 1) ≤ n − 1 vertices.
  - `kelly_hom_count` (k < n, any pattern) ties them. Clear denominators; ℤ is torsion-free.
- I found no gap. The one new bridge needed is the one-point union, as the handoff says. Make sure
  that the glued pattern's vertex count uses |P| − 1 per root, and that repeated roots are
  allowed.
- **Candidate class versus the witness:**
  - s' = 4, computed from the rank of rooted hom vectors on ≤ s vertices: 1, 2, 4, 7.
  - M = 7, so s' + M = 11 ≤ 14.
  - The MG cycle space is generated by one triangle, and 3·s' = 12 ≤ 13.
  - So the witness **is** in the candidate class. It is a WD graph, however, which the leaf
    excludes (§1).
  - Whether the class meets the leaf (an H1 graph with WD failing, but short cycles generating
    the MG cycle space with ℓ·s' ≤ n − 1) is **undecided**. So is whether it lies inside WF.
- Cheap next test before any build: run `review_wd.py` on any candidate member. On triangle-only
  MG, the diagonal of (B^Q)^3 already detects odd Q unless signed triangles cancel at every vertex.
