# Triage of deep ideas i1–i6 plus the tracer seeds (red team, paper only)

Red team, round 17, 2026-11-27. Step `…__phantom_and_mate__walk_degenerate` (frozen, lease
`debe/round17`). Target: Lemma ML (t4 §9). Under H1, with K = G^Q an aligned hypomorph, show
that Q is a cut of M_τ (equivalently G^Q ≅ G, by Prop ISO).

**Status.**
- This is a triage, not a result. Nothing here is checked.
- No graph was enumerated, sampled or counted, and no search tool was run.
- No hand-built example is introduced here. The ones cited (t4 §6.4, t5 §2.6, i3 §A, i4 #13)
  belong to their authors.
- Wherever I write "verified on paper", I re-did the argument line by line in this session.
  That is still a paper check and not a refuter pass.

What each idea was checked against:
- the 7 dead_ends in `desk.py status` (vertexwise tree tie; Δ = 0 / coset freedom; Tinhofer,
  Burnside, averaging and vertex Nash-Williams; walk and closed-walk data; L2; the ML
  missing-lemma record);
- coset freedom (round 15, Lemma SH);
- Prop AV (round-15 t2 §4.2);
- walk-data blindness (round 16: t4 §6.4, t5 N1, Lemma N);
- the tracer kills K1–K5;
- the Q-blind twin configuration (t4 §8). This is not a recorded dead end, but every local
  card invariant within the Q-blind radius is a common function on K − u_i and G − u_i
  (Theorem QB). I use it as a ceiling for local ideas, as the tracer's K1 already did.

Inputs: 90 numbered ideas (15 in each of i1–i6) plus the tracer's R1 and R2.

Outcome:
- **24 killed.**
- 5 ranked lines, which absorb 52 ideas and both tracer seeds by merging. R5 also reuses the
  diagnosis of i6 #5, which is killed as a route (K20).
- 14 unranked survivors, in 2 merged clusters and 5 singletons, listed at the end.
- 24 + 52 + 14 = 90.

## 0. What I verified on paper, because the ranking rests on it

1. **Lemma S (i5 §0) is correct.**
   - *Hypothesis.* CO(Y): every automorphism of Y that commutes with τ maps each τ-orbit onto
     itself.
   - *Fixed cosets.* E := {π_S ∈ Aut Y} acts on Aut(Y)/E. A coset gE is fixed iff g ∈ N(E).
   - *Why fixed cosets are trivial.* Then gτg⁻¹ ∈ E has |F_Y| fixed points. The element π_S
     fixes |F_Y| + 2|I ∖ S| points, so gτg⁻¹ = τ. Then g ∈ C(τ) = E.
   - *Parity.* Since E is a 2-group, [Aut Y : E] ≡ 1 (mod 2).
   - *(S2), (S3).* These follow: an involution θ fixes some coset λE, so λ⁻¹θλ ∈ E. Equality
     of fixed-point counts forces λ⁻¹θλ = τ.
   - (Equivalently, E is a self-normalising 2-subgroup, hence Sylow.)
2. **i4 #1 (FQR), the dihedral argument, is correct.**
   - For x ∈ F, put ρ = τ′τ.
   - *Odd order.* κ = ρ^{(r+1)/2} conjugates τ to τ′.
   - *Even order, r = 2m.* z = ρ^m centralises τ. If z̄ = id, then z = π_S with δ(S) = ∅. If M
     is connected, z ∈ {1, τ}, and both are impossible.
   - Lemma S gives the same conclusion without "M connected".
3. **i5 #2 (SYL), the counting step, is correct.** It uses FPK at |W| = n − 2:
   - V ∖ {x, y} with x, y ∈ F is excluded by the fixed-point count in (S3);
   - V ∖ P_j is reduced to D̄ − j ≅ D̄ − i.
4. **New here: the uniqueness hypothesis U_i of SYL is automatic under H1.**
   - *Notation.* Let Ã be the symmetrised quotient matrix (the Fix block of A, in the basis
     s_j/√2, e_f). Let m be the main vector (√2 on pairs, 1 on F), R := (I − tÃ)⁻¹,
     N := mᵀRm, W_i := (Rm)_i, and N_{−i} := the same for Ã with row and column i deleted.
   - *Identity.* Block inversion gives **W_i² = R_ii · (N − N_{−i})**. Hand-checked on K₁ and
     K₂.
   - *Consequence of D̄ − i ≅ D̄ − j.* A decorated isomorphism maps pairs to pairs, so it
     preserves m. It therefore gives R_ii = R_jj (ratio of determinants) and N_{−i} = N_{−j}.
     So W_i² = W_j². Both have constant term √2 > 0, so W_i = W_j.
   - *Then H1.* W_i = √2 Σ_k w_k(u_i) t^k, so u_i and u_j have the same walk series. By H1 they
     have the same name, so i = j.
   - This is a G-only walk certificate, not a G–K tie, so dead end 5 does not apply. It is the
     same computation as i4 #5's Schur formula, used to remove a hypothesis rather than to add
     one.
5. **Lemma SEP (i6) is correct.**
   - *Hypothesis.* P_Fix = w(A_X, D_X).
   - *Step 1.* e := w(A_{X^R}, D) is the identity on Fix, since A_{X^R} = A_X on Fix and both
     preserve Fix.
   - *Step 2.* Pe Pᵀ = P_Fix, so e is an orthogonal projection of rank dim Fix.
   - *Step 3.* Hence e = P_Fix, and P commutes with τ.
   - **Combined with Lemma E (t4 §2):** a card map pinned at u′_i whose restriction to
     X_i = G − P_i commutes with τ extends to K → G.
6. **i2 #7 (TB_x) is correct.**
   - *The coincidence.* f_x and f_y restrict to K − {x, y}, which gives
     G − {x, f_x y} ≅ G − {y, f_y x}.
   - *Applying TB_x* with a = f_x y and S′ = {y, f_y x}: either f_x y = y, or (since y ≠ τx)
     f_x y = τy.
   - *Conclusion.* So f_x preserves names on V ∖ {x, τx}, and bijectivity gives f_x(τx) = τx.
     Then Lemma T applies.

## 1. Merges

| Merged line | Absorbs | Note |
|---|---|---|
| **R1 `quotient_descent`** | i4 #1, #5, #14; i5 #1, #2, #3, #4, #5, #6, #8, #11; i1 #2, #13; i2 #4, #5, #6; i3 #9, #12; i6 #2, #14, #15; tracer R1 | One mechanism at two levels: Lemma S (or SEP) makes a card map, or an FPK-produced isomorphism, τ-equivariant; quotient asymmetry then makes it orbitwise. i1 #13 is strictly dominated: its hypothesis contains Aut(D̄ − x) = 1, which alone suffices. i5 #5 is the Lean-cheap special case. i2 #6's degree version is empty in the step (its own proof via ¬WR, re-checked); the walk-class version is a side class. |
| **R2 `pinned_pair_sep`** | i6 #1, #4; i1 #4, #5, #14; i4 #4, #6, #10, #12; i5 #15; i1 #7 | Pair holes: pin + SEP + Lemma E closes ML outright; the apex left by R1(b) is the minimal topology; ϕ = 1 (i4 #6) is an apex; Kocay chains (i1 #7, i4 #10) are the tool for the unpinned case. i1 #5 and i4 #12 are dominated by R1(b), which needs no pin. |
| **R3 `two_card_uniqueness`** | i2 #7; i1 #1, #3, #9; i3 #10; i4 #2; i5 #14; tracer R2 | All of these use the same object, the 2-deleted isomorphism G − {x, f_x y} ≅ G − {y, f_y x}. The Parent lemma (i1 #1) is this object with y := the image of x under f_v. TB_x is the G-only hypothesis that trivialises it. i5 #14 (y = τx) collapses into Prop DC, so the general y is needed. |
| **R4 `gauss_sum_char2`** | i3 #4, #5, #1, #2; i6 #6, #7; i2 #13 | Γ = Σ_W (−1)^{e(G[W])} is the Gauss sum of the edge-parity quadratic form, whose polar form is A mod 2. So \|Γ\| encodes rank_𝔽₂ and the sign encodes the Arf invariant; i3 #1 and #2 are the rank part. The graded Γ_t at t = −1 covers the A + I shift. i6 #6 is i3 #5. i2 #13 is the packaging of such invariants as a G-only class. |
| **R5 `quotient_profile_construction`** | i1 #15; i2 #14; i3 #14; i4 #13 (also calibration for R1); i5 #12, #13; i6 #5 (diagnosis only) | Neutral-prior twin of R1. i6 #5's diagnosis is kept: both known walk-blind families are automorphic twists, so in the pure case G^Q ≅ G and they test nothing. Its proposed walk-data route is killed (K20). |
| U1 `spanning_tau_parity` (unranked) | i2 #2, #15; i3 #6, #7, #8; i5 #9, #10 | FPK applied to reconstructible spanning counts. Each gives mod-2 linear functionals ⟨[Q], c⟩ = 0. They are blind on necklaces and on complete-block-only decorations (i2 #2, re-checked on the stated families). Class only. |
| U2 `extremal_card_map` (unranked) | i1 #12; i4 #11 | No forcing lemma for the extremal choice. When Aut(G − x) = 1 there is no freedom at all. |

## 2. Kill list (24)

Each entry gives the idea and its ceiling in one line.

- **K1. i1 #6 `residual_mate_degree_moving`.** *Walk-data blindness.* Its first lemma is the
  two-vertex Lemma N. Names move exactly on the walk hull of the swap, so the lemma only restates
  where g may move names and adds no constraint.
- **K2. i1 #8 `one_vertex_rejoin_kocay`.** *L2 dead end.* Kocay's Lemma 1.5 does not transfer,
  because supp δ_x is orthogonal to every card degree class and walk vector (R_c). Recognition
  "by names off U_x" cannot see inside U_x, and supp δ_x ⊆ U_x.
- **K3. i1 #10 `godsil_kocay_completion`.** *Coset freedom.* Removal-similar, non-similar pairs
  are exactly where counts and walk data are blind. The Godsil–Kocay completion is infinite in
  general and supplies no finiteness lever, and the idea presupposes that Q ∖ star(i) is a cut.
  The unpinned apex case is kept inside R2.
- **K4. i1 #11 `fibre_product_cover`.** *Circular.* The lifting criterion for f_x is fibre
  preservation on the lift, which is ML itself.
- **K5. i2 #1 `deck_hom_filter`.** *No attack content.* It restates the Kelly budget (multiset
  deck ⟺ hom counts on ≤ n − 1 vertices). It is kept only as a filter.
- **K6. i2 #3 `kirchhoff_anti`.** *Walk/spectral dead end plus the Theorem K budget.* The Anti
  Laplacian block is fixed by traces up to |I| ≤ n/2, which are budgeted hom combinations. It is
  blind on decorated necklaces with μ(R_v) = μ(R′_v).
- **K7. i2 #9 `fibre_group_nash_williams`.** *Dead end 3 (vertex Nash-Williams).* It is also a
  reformulation that names the target count.
- **K8. i2 #10 `kocay_unicyclic_by_length`.** *Budget and spectral ceiling.* Integer spanning
  counts are linear in budgeted homs. The difference does not localise, and its clean
  localisation is the Laplacian (K6). The literature is UNVERIFIED.
- **K9. i2 #11 `bispectrum_and_oddomorphisms`.** *PM⁺ and (R_cl).* The theta terms of the minimal
  configuration cancel because PM⁺ forces equal free weights. The figure-eight term is the
  closed-walk tie (dead end 5). Roberson's monotonicity needs an untwisted side, which PM⁺
  already closes.
- **K10. i2 #12 `twisted_chromatic_parity`.** *Free involution.* The global colour swap makes
  every σ-dependent fixed colouring cancel mod 2 (i2's own proof, re-checked).
- **K11. i3 #3 `odd_p_ranks_signed_part`.** *Walk-data blindness on the recorded family.* On the
  Hadamard K₄,₄ family B² = 4I, so for every odd p the minimal polynomial x² − 4 is separable.
  (B ± 2)/4 are complementary idempotents of rank 4 over 𝔽_p, and every rank_p(B + c) is the
  same for both signatures. Any decoration with ι ≡ 0 leaves B unchanged, so the same holds.
- **K12. i3 #11 `oddomorphism_budget`.** *Kelly n − 1 barrier (t4 §6.3) and the PM⁺ theta
  cancellation (K9).* Cheaper naming gadgets improve constants, not the barrier.
- **K13. i3 #13 `prym_critical_group`.** *Open-type barrier.* Its first lemma needs a new
  reconstructibility theorem for the 2-rank of coker L. Principal minors of L are not intrinsic
  to G[W]; the author recommends not starting it.
- **K14. i4 #7 `minimal_neighbourhood_swap`.** *Walk hull (Lemma N/T).* The Krylov space of
  e_b − e_c is the walk-hull object. There is also no reason a minimiser has |supp δ| = 2.
- **K15. i4 #8 `pure_2_lifts`.** *Q-blind radius / tracer K1.* The card-degree profile of u′_i is
  a depth-1 local invariant, which is common to both cards (Theorem QB) and defeated by the t4 §8
  twin.
- **K16. i4 #9 `far_hole`.** *Tracer K1.* The far-hole (CR) identity is still a Q-blind-radius
  identity. Its own kill test notes that complete blocks and F short-circuit sheet propagation.
- **K17. i4 #15 `degree_word_closure`.** *Q-blind twin ceiling (t4 §8).* Depth-1 words are common
  functions on both cards, and twins carry equal words.
- **K18. i5 #7 `glauberman_zstar`.** *Lean ceiling.* The Z*-theorem needs modular character
  theory, which Mathlib lacks. In every case relevant here it is subsumed by Lemma S.
- **K19. i6 #3 `signed_krylov_hole`.** *Signed walk hull.* The region where it forces
  equivariance is the complement of Z(ε_i) = span{B^k ε_i}. That region is empty whenever ε_i is
  B-cyclic, and in general it is the signed analogue of Lemma N's hull.
- **K20. i6 #5 `automorphic_twist_diagnosis`, as a route.** *Dead end 5.* "Equal Theorem-H data
  ⇒ switching isomorphism" is the walk-data extension of PM⁺. The diagnosis is kept in R5.
- **K21. i6 #10 `fibre_product_cover`.** *Circular.* Duplicate of K4.
- **K22. i6 #11 `wl2_blind_radius`.** *Q-blind twin ceiling.* Its own kill test: the PM⁺ twin
  gives u′_i equal ℓ-cycle counts in both cards, so 2-WL gains no radius there.
- **K23. i6 #12 `pebble_card_switching`.** *Circular.* Duplicator needs card maps that are
  consistent on pebbled pairs, which is the pointed-pair property the ancestors negate.
- **K24. i6 #13 `card_nerve_cech`.** *Killed on paper by its author.* Coboundary by construction,
  and H¹(S^{n−2}) = 0.

No survivor concludes Δ = 0 (coset freedom). None averages a real test over Aut(G) (Prop AV):
Lemma S uses p-group fixed points on cosets to produce an actual conjugating element. None ties
walk data between G and K. The walk computation in §0.4 is a G-only certificate.

## 3. Ranking

Score: (chance of real progress) × (how directly the idea hits ML).

### R1. `quotient_descent`: Lemma S + FPK move the whole obstruction to symmetries of quotient deletions

**Why.** It is the strongest mechanism found. Every step is verified on paper here, including a
new simplification (U_i is automatic). It turns ML into a statement about the small decorated
weighted graph D̄ and needs no rigidity of any cover. It covers F = ∅ through the pair level.

**Seed.** H1, K = G^Q aligned, D̄ the decorated quotient (asymmetric under H1, t5 §1.2), and
CO(Y) as in i5 §0.

- **Lemma S.** If CO(Y), then [Aut Y : E(Y)] is odd. Any isomorphism Y′ → Y from a τ′-symmetric
  graph with |Fix τ′| = |Fix τ| can be corrected by some λ ∈ Aut Y to a τ′–τ-equivariant one.
  A smaller |Fix τ′| admits no isomorphism.
- **Theorem QD(a).** x ∈ F and Aut(D̄ − x) = 1 (unsigned) imply that Q is a cut. (Correct a card
  map to an equivariant one; it induces ρ̄ = id; then Lemma OP.)
- **Theorem QD(b).** i ∈ I and Aut(D̄ − i) = 1 imply that Q ∖ star(i) is a cut of M − i.
  - FPK at size n − 2: the G-count of Y_i = G − P_i is 1, so the K-count is odd.
  - Lemma S excludes V ∖ {x, y}.
  - D̄ − j ≅ D̄ − i forces j = i, by W_i² = R_ii(N − N_{−i}) and H1 (§0.4).
- **Profile.** Let T := ∩{Q-odd cycles}. A counterexample to ML needs Aut(D̄ − v) ≠ 1 for every
  v ∈ F ∪ (I ∖ T). Moreover, either CO fails at v (a [σ]-preserving signed symmetry), or some
  ρ̄_v ∈ Aut(D̄ − v) has ρ̄_v*[σ] = [σ] + [Q|] and moves the decorated neighbourhood of v (else it
  extends to Aut D̄ = 1).

**First real lemma.** Glue the ρ̄_v. Use the crossed-homomorphism identity
c(ρ̄ρ̄′) = c(ρ̄′) + ρ̄′*c(ρ̄) (i6 #14) and Kocay orbit chains on D̄ to show that two deletion
automorphisms ρ̄_v and ρ̄_w with the same class [Q] combine into a non-trivial automorphism of D̄.
H1 must enter, as the warning in i6 #14 says.

**Calibration.**
- i4 #13 (marker necklace): D̄ − f_v has R_v ↔ R′_v.
- t5 §2.6: D̄ − i = Y_m has ℤ_m.

Both match the profile.

**Kill test.** By hand, write one decorated quotient with spanning quotient walk vectors and
degree classes, together with a non-cut [Q] meeting the profile at every v ∉ T. That kills the
hope that the profile is empty; it does not refute ML.

### R2. `pinned_pair_sep`: a pinned card map plus Fix/Anti separation in G − P_i closes ML; the apex is what remains

**Why.** It is the only line here whose hypothesis yields "Q is a cut" outright at a pair hole,
with no quotient condition (§0.5). It is also exactly the tool for the apex configuration that
R1(b) leaves. Its first lemma is verified.

**Seed.**
- **Theorem SP.** Assume:
  - H1;
  - a card map f at u_i with f(u′_i) = u′_i;
  - P_Fix ∈ 𝒜(G − P_i), the algebra generated by A and D. The single-generator sufficient form
    is spec(Ã_{−i}) ∩ spec(B_{−i}) = ∅.

  Then f|_{V∖P_i} commutes with τ (Lemma SEP). By Lemma E (t4 §2, E-set form; pair state from
  PM.1), f ∪ {u_i ↦ u_i} is an isomorphism K → G. By Prop ISO, Q is a cut.
- **Pin sources.**
  - (i) X_i = G − P_i is unique among all (n−2)-subsets (i1 #4). Kelly gives a unique copy in K;
    it is τ-invariant, so f⁻¹(u′_i) = u′_i.
  - (ii) The apex. After R1(b) at a good i, switch so that Q ⊆ star(i). Then K − P_i = X_i
    literally, and the card at u_i reads (X; A △ P_J) ≅ (X; A).
    - *Pinned:* f ∈ Aut X with f(A △ P_J) = A. If Aut X = E(X), which holds when Aut X is a
      2-group by Lemma S, then f = π_S and J is the trace of a cut: contradiction.
    - *Unpinned:* f(u′_i) = b ∉ P_i. Then θ := (τfτ)f⁻¹ satisfies τθτ = θ⁻¹, and the Kocay
      chains of θ are τ-palindromic (i4 #10). With F = ∅, the chain from u′_i ends at b.
- **Calibration.** In t5 §2.6, X has an automorphism that does not commute with τ, so SEP fails
  there, as it must.

**First lemma.** Write SEP + E-set as one statement. Then settle the apex pinned case when Aut X
has an odd part: does f ∈ Aut X ∖ E with f(A △ P_J) = A contradict CO(X) together with the
cards at P_J?

**Kill test.** The residual's ¬mate conjunct, at a unique X_i, forces an automorphism of X_i
that moves G-degrees (re-checked: the unpointed count is 0 and the pointed count is ≥ 2). Check
whether that automorphism must fail to commute with τ. If so, "unique X_i + SEP" is empty in the
step.

### R3. `two_card_uniqueness`: 2-cards unique up to τ force every card map to preserve names

**Why.** It hits ML in its stated form: the cycle form of TB_x gives ML directly. It has a
five-line proof (§0.6) and is cheap in Lean (`Iso.induce` restrictions). It turns the counterexample
profile into a concrete 2-deck property of G alone. It is ranked below R1 and R2 because the
residual already forces some non-obvious 2-card coincidences (¬half_pure), so the class may be
thin.

**Seed.**
- **TB_x.** For every a ≠ x and every 2-set S′, G − {x, a} ≅ G − S′ implies
  S′ ∈ {{x, a}, {τx, τa}}.
- **Theorem TB.** H1 + TB_x ⇒ Q is a cut. Restricting f_x and f_y to K − {x, y} gives
  G − {x, f_x y} ≅ G − {y, f_y x}. TB_x then forces f_x y ∈ {y, τy}, so Lemma T applies.
- **Cycle form.** TB_x restricted to S′ meeting Z̃, with x ∉ Z̃, gives ML for Z.
- **Contrapositive profile.** At every hole x, for every Q-odd Z, there is a non-obvious
  coincidence G − {x, a} ≅ G − {y, b} with y ∈ Z̃. Under H1, Aut G = E, so the obvious
  coincidences are π_S-images, and those preserve the name multiset and the adjacency of the
  pair.

**First real lemma.** A 2-card analogue of §0.4: a G-only walk certificate.
- Block-invert the 2 × 2 resolvent minor. G − {x, a} ≅ G − {y, b} gives equal
  det R[{x, a}] = φ(G − {x, a})/φ(G), equal N_{−{x,a}}, and the same for the complement.
- Derive the forced relation among W_x, W_a, W_y and W_b.
- Show that under H1 it forces {ν y, ν b} = {ν x, ν a}, at least when x ∈ F.

**Kill test.** ¬half_pure forces, in each degree class, a coincidence that changes adjacency.
Such a coincidence is non-obvious under H1, and it kills TB at its four vertices (and their
τ-images). Check whether ¬half_pure, ¬pointed_pair and H1 together force TB_x to fail at every x
on every lifted Q-odd cycle. If they do, the class is empty in the step.

### R4. `gauss_sum_char2`: the Gauss/Arf invariant of the edge-parity form, globally and per card

**Why.** It is the only survivor that is a deck invariant beyond Theorem H: it separated a
walk-blind decorated necklace in i3 §A, whose computation I re-read. It is budget-free in the
sense that it uses W = V and full cards. It is cheap to state in Lean (checked Kelly induced count
and edge count). It ranks fourth because a family of scalar identities proves ML only if it
spans, and so far it has only been tested where t5 N2 already wins.

**Seed.**
- *Definition and reconstructibility.* Γ(G) := Σ_{W⊆V} (−1)^{e(G[W])} is reconstructible: Kelly
  covers the terms with |W| < n, and e(G) covers W = V. So are the graded Γ_t(G) := Σ_W t^{|W|}
  (−1)^{e(G[W])} and every per-card Γ(G − v), which are aligned.
- *Formula (i3 #4; the derivation is re-checked here):* Γ(G) = 2^{|I|} Σ_{S∈𝓔} w(S) σ(M[S]),
  where:
  - 𝓔 is the set of S with M[S] Eulerian and d_S(j) ≡ ι_j for j ∉ S;
  - w(S) = (−1)^{e(M[S]) + e_C(S)} Φ_F(S) is independent of σ.
- *Consequence.* Γ(K) = Γ(G) iff the Q-odd S ∈ 𝓔 have Σ w(S)σ(M[S]) = 0.
- *Algebra.* Since the polar form of q(W) = e(G[W]) mod 2 is A mod 2, \|Γ\| fixes rank_𝔽₂(A)
  and the sign is the Arf invariant. So 𝔽₂-ranks (i3 #1, #2) are its modulus part.

**First lemma.** Write the per-card formula at u_i and at f ∈ F, and the graded version, where
the j ∉ S bit gives 1 + t²(±1) instead of a parity condition. Evaluate both on t4 §8's minimal
twin configuration (Z, Z′ through i, of opposite sign).

**Kill test.** The pure Hadamard K₄,₄ pair and the pure necklace are switching-isomorphic, so
G^Q ≅ G there (i6 #5) and they test nothing. Test instead on a decoration that breaks the
automorphic twist *only through complete blocks*. That is the case where i2 #2 shows spanning
parities are blind. If Γ, Γ_t and all per-card Γ cancel there for every twin configuration,
record the line dead.

### R5. `quotient_profile_construction`: build the R1 profile by hand (neutral prior)

**Why.** A counterexample is worth as much as a proof, and R1 has made its shape exact and
quotient-level. Failing to build it is also informative: the obstruction found would be R1's
first lemma. Chance is low and the verification at n ≥ 14 (McKay) is heavy, so it ranks last.

**Seed.** The target profile is a decorated signed base (D̄, σ) with a non-cut [Q] such that all
of the following hold.
1. Quotient walk vectors and degree classes span ℝ^{F⊔I} (H1); so D̄ is asymmetric.
2. Every v ∈ F ∪ (I ∖ T) has Aut(D̄ − v) ∋ ρ̄_v with ρ̄_v*[σ] = [σ] + [Q] that moves the decorated
   neighbourhood of v (R1). Otherwise CO fails at v.
3. PM⁺: each vertex of a shortest Q-odd cycle lies on one of the same length and opposite sign.
4. At every pair hole, no card map is pinned with Fix/Anti separation (R2).
5. TB fails at every hole on every lifted Q-odd cycle (R3).
6. Γ and all card Γ agree (R4).

**Diagnosis (i6 #5).** Both known walk-blind families are automorphic twists: a base
automorphism α with α*[σ] = [σ] + [Q]. H1's decoration must kill α globally, while every
deletion must revive a twist-carrying ρ̄_v. Item 2 says exactly this. Candidate skeletons:
- asymmetric graphs all of whose vertex-deletions are symmetric (Schweitzer–Schweitzer, JCTB 127
  (2017), arXiv:1605.01320, abstract only, UNVERIFIED);
- i4 #13's marker necklace, whose rotation must be broken while keeping one marker per gadget.

**First lemma.** Is item 1 compatible with item 2 for all v off one cycle Z? A walk-rigid
quotient whose deletions off Z are all symmetric is the first thing to try to build or to exclude.

**Kill test.** If quotient walk-rigidity forces some v ∉ T with Aut(D̄ − v) = 1, the profile is
empty and ML follows from R1. If not, only then go to the cover and check all n cards by hand.
The result must be argued on paper for n ≥ 14.

## 4. Unranked survivors

None of these hits a ceiling. They are listed so that nobody re-derives them.

- **U1 `spanning_tau_parity`** (i2 #2, #15; i3 #6, #7, #8; i5 #9, #10).
- **U2 `extremal_card_map`** (i1 #12; i4 #11).
- i2 #8 `disconnected_M_common_involution`: vacuous if M is connected; this is not decided in the
  step.
- i3 #15 `filtered_cycle_space_cards`: its kill test (Z + Z′ ∈ span of shorter cycles) is likely
  to fire on PM⁺ twins.
- i4 #3 `minimal_corank`: correct as a base case (|I| ≤ 4 ⇒ cut, given PM⁺), but there is no
  descent.
- i6 #8 `tutte_cover_matroid`: unbounded size; possibly blind to Whitney twists and rotor flips.
  Tutte's theorem is UNVERIFIED.
- i6 #9 `laplacian_card_minors`: may collapse to mixed (A, D) walk data. Its first-passage test is
  not run.

## 5. Sources

- In this repo:
  - t2 §§4.2, 5 (Prop AV, PM, PM⁺);
  - t4 (Lemma E, Prop ISO, Lemmas N and T, Theorem QB, §8, §9);
  - t5 (Lemmas OP and FB, Prop DC, FPK and FPK-U, N1, N2, §2.6, §6);
  - the tracer triage;
  - i1–i6;
  - the step record (dead_ends; conjuncts ¬two_card, ¬mate and ¬half_pure, read from
    `desk.py status`).
- The block-inversion identity W_i² = R_ii(N − N_{−i}) (§0.4) is mine, re-derived from the
  standard Schur complement. It is the quotient form of the Godsil–McKay walk argument
  (Godsil–McKay 1981, as cited in i1; not re-read).
- Lemma S, SEP, FQR, SYL and TB are the authors' arguments, re-checked on paper here. They are
  not refuter-checked by an independent agent.
