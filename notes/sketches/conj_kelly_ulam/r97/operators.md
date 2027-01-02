# r97 tool, operators line: intertwiners with defects

Nothing here is checked. [local] = compiles in Scratch, standard axioms, no placeholder. [script] = small explicit
systems, refutes or calibrates only. [paper] = argument not formalised. Verdict first: **no tool passes T1-T8.**
The best survivor (F_2 Witt lift with Dickson sign) fails T1 and T7; section 4 says why the whole line fails.

Notation. P_v permutation matrix of p_v (P_v e_x = e_{p_v x}), P_v° the same with row and column v cleared.
b_v = p_v(N_G(v)) (push-forward star, K labels), b'_v = p_v^-1(N_K(v)) (pull-back star, G labels).
B = matrix with columns b_v, B' = matrix with rows b'_v. d_v = 1_{N_K(v)} - b_v.

## 1. Candidates and kills (free invention)

| # | Definition | One-line theorem | Kill |
|---|---|---|---|
| 1 | S_c = sum_v c_v P_v | (A_K S_c - S_c A_G)(x,y) = c_x (B' - A_G)(x,y) - c_y (A_K - B)(x,y); cancels iff c is constant on components of the defect graph and B' - A_G = B - A_K | T8 for uniform c; a doubly stochastic intertwiner is a common equitable partition, free on blind graphs (T7); verbatim for digraphs (T2) |
| 2 | T = sum_v P_v° | A_K T - T A_G = B' - B [script `ident.py`, 190 graphs] | T2: no step uses A = A^T. Trace consequences are 0 = 0 |
| 3 | Pi(X) = sum_lambda E^K_lambda X E^G_lambda (time average of e^{itA_K} X e^{-itA_G}) | Pi(P) is an exact intertwiner for every permutation P; n - \|Pi(P_v)\|^2 <= 2\|d_v\|^2 / gap^2; equality n iff P is an isomorphism [paper] | T1 (one map, any permutation), T7 (spectral), T8 (walk data). The fixed point of the iteration exists but is not a permutation |
| 4 | Phi(X) = sum_v P_v° X P_v°^T (completely positive) | Phi(A_G) = (n-2) A_K, Phi(I) = (n-1) I [script `ident.py`]; with full P_v: lambda(A_K - DC - CD^T) is majorised by lambda(A_K) for every probability vector c | It is Kelly's lemma in operator form: T2 and T3 (verbatim for tournaments, and with tensor cubes for 3-uniform hypergraphs). Majorisation is trivial at the vertices (cospectrality) |
| 5 | signs sgn(p_v), sgn(p_u^-1 p_v); congruence lifts of tI - A over R(t) or F_p, p odd | lifts exist when det(tI - A) agree | sgn changes under card automorphisms: no statement (T6). Over R(t), F_p the isometry class is det(tI - A): spectral (T7, T8) |
| 6 | walk module of v | E^K_lambda e_v (E^G_lambda b'_v)^T = E^K_lambda b_v (E^G_lambda e_v)^T, so b_v = h_v(A_K) e_v and b'_v = h_v(A_G) e_v on the walk module, same h_v [paper] | T1, T8 (one card, walk identity) |
| 7 | **F_2 Witt lift, Dickson sign** (section 2) | lifts exist and are unique up to one reflection; their rank parities form a coboundary | T1, T7 (section 3) |
| 8 | F_4 Hermitian lift for tournaments (control for 7) | H = wA + w^2 A^T is Hermitian over F_4; index det F_v in {1, w, w^2} | control only |

## 2. The survivor

**Definition.** q_G(x) = number of edges inside supp x, mod 2, on F_2^V; its polar form is A_G mod 2 (this is where
A = A^T and no loops enter: an alternating form with a quadratic refinement). A **lift** of a card map is a linear
F_v = P_v + k_v e_v^T with q_K(F_v x) = q_G(x): it sends e_x to e_{p_v x} for x != v and e_v to a vector w_v.
Equivalently (A_K w_v)_y = b_v(y) for y != v and q_K(w_v) = 0. In G labels: the hypomorph is G with v replaced
by a **virtual vertex** S_v (a vertex set with an even number of edges; x is adjacent to it iff |N_G(x) ∩ S_v| is odd).
**Dickson sign.** For A_G invertible mod 2 (n even), D(g) = rank(g + 1) mod 2 on the isometries of q_G extends the
sign of an automorphism. For a system, eps(u,v) = rank(F_u + F_v) mod 2 = delta_u + delta_v: a 2-colouring of the
cards up to a global swap. For a card map phi : G - v -> G - v' the anomaly theta(phi) = D(lift) + sgn is 0 when phi extends.

**Theorems.**
- `subst_isometry` [local]: G, G' agree off v, q_G(s) = 0, (A_G s)_a = A_G'(a,v) for a != v. Then
  q_G'(x) = q_G(off v x + x_v s) for all x. (Virtual vertex substitution is an isometry.)
- `qG_add_radical` [local]: if A_G r = e_v then q_G(s + r) = q_G(s) + q_G(r) + s_v. (Two candidates; unique iff q_G(r) = 0.)
- `lift_exists_rigid` [local]: G, G' agree off v, A_G invertible mod 2, A_G' injective mod 2, A_G r = e_v, q_G(r) = 0.
  Then a virtual vertex s with s_v = 1 exists. **No hypomorphy and no counting hypothesis is used.**
- `WittLift` [statement compiles; paper proof]: aligned hypomorphs, n >= 3, A_G invertible mod 2: every card map lifts.
  Paper proof: the number of zeros of q is a sum over vertex sets of edge parities (Kelly for proper subsets, the edge
  count for V), so q_G and q_K have equally many zeros; a nondegenerate form has unequally many zeros and ones; in the
  non-rigid case q_G(r) = 1 the wrong candidate would exchange zeros and ones.
- `DicksonHom` [statement compiles]: additivity of rank(g + 1) mod 2 on isometries (Dickson; Dieudonne. UNVERIFIED citation).
- Supporting: `Q_add` (polarisation), `upper_add_transpose`, `alt_zero`, `qG_off_congr` [local].

Compile: `cd lean && lake env lean Recon/Scratch/r97_tool/operators/witt.lean` : exit 0, warnings only (unused
section variables); `#print axioms` of `subst_isometry`, `qG_add_radical`, `upper_add_transpose`: propext,
Classical.choice, Quot.sound.

**Scripts** (`witt.py`, `tour.py`, `hyper.py`, `t7.py`, `t7b.py`).
- `witt.py w 6` (all labelled pairs agreeing off one vertex with equal rank, zero count and degree): nondegenerate,
  q(r) = 0: exactly 1 lift in 45976 of 45976; q(r) = 1: exactly 2 lifts in 12392 of 12392. Degenerate: 22580 pairs
  have no lift, 53060 have one. Same pattern at n = 4.
- `witt.py sign 6` (all card isomorphisms inside each of the 156 graphs): nondegenerate graphs (47): 6942 maps, all
  lift; anomaly 0 on all 6042 extending maps and 1 on 278 of the non-extending ones with a unique lift; additivity
  of D on 300 random products per graph: no failure. Degenerate graphs: 1474 non-extending maps have no lift.

## 3. Tests for the survivor

| Test | Result |
|---|---|
| T1 | **Fail.** The lift is one card plus one global invariant (the zero count of q). `lift_exists_rigid` shows existence is free: any two nondegenerate completions of a card are related by a lift. The system enters only through delta, a coboundary by construction, with no consequence known |
| T2 | Pass for the statement, with a warning. Tournaments need the Hermitian form over F_4 (three non-zero scalars, so the zero count is not a Kelly count). [script `tour.py 5`] the hypomorphic pair on 5 vertices has det H = 1 and 0: the forms are not isometric, no card map lifts. **But** [`tour.py 6`] in three of the four pairs on 6 vertices both forms are nondegenerate, every card has a lift, and in one pair all lifts can be chosen with index 1: existence of lifts with trivial index does not give an isomorphism |
| T3 | Pass. [script `hyper.py`] the cubic forms of the two controls have 26 zeros each, are not linearly equivalent (0 of GL_5(2)), and none of the 24 card maps lifts. The step that fails: rank and Arf classify quadratic forms only |
| T4 | Pass [paper]: rank, Witt extension and rank(g + 1) need finite dimension |
| T5 | Pass [paper]: K2 and 2K1 give x1 x2 and 0; the edge parity of the full vertex set needs n >= 3 |
| T6 | Not a restatement, for the wrong reason: the conclusion is too weak. With K = G and card automorphisms every map lifts in the nondegenerate case; theta is an obstruction to extension, nothing more |
| T7 | **Fail.** [script `t7.py`, `t7b.py`] srg(25,12,5,6): A(A + I) = 0 mod 2, F_2-rank 12. G24 has rank 12 of 24; all its cards have the same Witt type; for all 600 ordered pairs (w, v) of srg #0 the identity of S - w - v lifts between the two completions S - w and S - v (2048 lifts each). Trivial there. Non-trivial only on Paley(13) - v and C19^5 - v (nondegenerate; anomaly 1 on 36 of 72 and 20 of 44 non-extending card maps). The r92/r94 graph was not run |
| T8 | New as transport. The invariant side is line R4 `gauss_sum_char2` (never run). Side fact [script]: the Arf invariant splits the 15 cospectral srg(25,12,5,6) into 5 and 10, so it is not spectral; it is a Kelly count, so it is a deck invariant |

## 4. Why the line fails (the impossibility argument)

1. **Cancelling defects by a linear correction is always possible and never informative.** Over C the correction is
   the projection Pi onto the intertwiner space; it applies to every permutation. Over F_2 it is the Witt extension;
   by `lift_exists_rigid` it applies to any two nondegenerate completions of a card. In both cases the corrected
   maps lie in a torsor under a large group (commutant of A; O(q)) that acts transitively on frames, so existence
   depends only on a global invariant (spectrum; rank and Arf). That is test T1's refuted pattern, and on the blind
   graphs the global invariant is shared by the phantoms (T7).
2. **What is left is the restatement.** G is isomorphic to K iff the torsor contains a permutation matrix. The deck
   gives n elements at distance one column from a permutation. Nothing linear moves a column back: over C the
   distance is not quantised (fractional isomorphism), over F_2 it is one transvection, which is the smallest
   non-trivial step and carries no size.
3. **Integer indices exist but are direction-blind.** Dickson (graphs, Z/2) and det (tournaments, Z/3) are defined,
   additive, and zero on restrictions of isomorphisms. The tournament control has non-isomorphic pairs with all
   indices trivial. Direction enters through the base field, that is, through the invariant (Kelly count of q), not
   through the transport. A theorem "trivial index implies isomorphic" would be false for tournaments and would need
   a second use of A = A^T that this line does not supply.
4. Upgrade from fractional to exact: the only upgrades found are compactness (Tinhofer; dead, t2.md section 6) and
   "the torsor element is monomial", which is the conjecture.

## 5. Handoff

- Reusable [local]: `subst_isometry`, `lift_exists_rigid`, `qG_add_radical` (file above). They make "hypomorph =
  virtual vertex substitution at every v" a formal statement for graphs with an odd number of perfect matchings.
- Next missing lemma for `WittLift`, fully quantified: for `G : SimpleGraph (Fin n)` with
  `IsUnit (G.adjMatrix (ZMod 2)).det`, `(Finset.univ.filter fun x : Fin n → ZMod 2 => qG G x = 0).card ≠
  (Finset.univ.filter fun x : Fin n → ZMod 2 => qG G x = 1).card`; and, for hypomorphic G, K with 3 ≤ n, equality of
  the zero counts of `qG G` and `qG K` (consumer of the checked Kelly induced count and edge count).
- Consumer: none on a leaf. Do not propose as a root for the core. As a side result it is the formal entry to R4.
- Odds (estimates): `WittLift` compiles: 70 %. The Dickson anomaly yields a lemma that removes part of a leaf: under
  3 %. This line attacks the core: under 1 %.
