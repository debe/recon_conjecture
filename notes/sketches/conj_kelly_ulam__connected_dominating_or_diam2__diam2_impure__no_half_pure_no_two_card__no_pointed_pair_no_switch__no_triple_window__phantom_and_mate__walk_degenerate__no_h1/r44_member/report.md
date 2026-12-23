# Round 44: is any named graph in D-noH1 or in the D-cyc remainder?

Status: evidence only. Nothing here is checked, nothing was submitted, no desk write, no
gate. The evaluator is a Python transcription of the two frozen Lean statements; a
computed "not in the leaf" is not a ledger fact, and a computed member would only be a
target for later rounds.

Leaves (ids abbreviated as in `notes/open_core.md`):
- **D-noH1** = `<P>diam2_impure__<C>__no_h1`
- **D-cyc** = `<P>diam2_impure__<C>__h1_cyclic__no_rigid_connected__r`

## 1. Outcome

**No graph evaluated lies in either leaf.** 353 named graphs were built; 178 were evaluated
on every conjunct (the other 175 fail the plain-class conjunct C0 and were recorded with C0
only); 153 of the 178 satisfy C0 (connected, co-connected, both diameters ≤ 2). A further
306 members of the family C_n^k − v (n ≤ 40) were screened on C0 and H1 only (§1, last item).

- Every one of the 153 lies in the checked class `pointed_triple_window` (W3), each time with
  an empty exceptional set (|T1| = 0). 145 lie in `slice_determined` (PC+); the other 8 are
  undecided there (candidate set too large), none is known to be outside it. 141 lie in
  `pointed_pair_symmetric` (T).
- **Shrikhande − v** (the round-43 open case) is outside P, GLUE, D, N, DWC1, WR and has no
  integral-H1 involution, but lies in T+, T, U, W3, PC+ and BS4. Not a member.
- **Chang graphs − v** (all six vertex orbits), Clebsch, co-Clebsch, Schläfli, co-Schläfli,
  4×4 rook, T(8), Paley(13), Paley(17), Higman–Sims, Hoffman–Singleton, GQ(3,3) minus a
  vertex: not members (table 1). Line graphs of K4 and Petersen fail C0; L(K3,3) = Paley(9)
  is in P, D, T, W3, PC+, BS4, WR.
- **Closest to D-noH1**: vertex-deleted graphical regular representations of the odd-order
  Frobenius groups Z7⋊Z3 and Z13⋊Z3 (table 4). They satisfy C0 and evade P, GLUE, D, N, T,
  U, DWC1, WR and the H1 condition; they lie in T+, W3 and PC+ (BS4 undecided).
  Smallest: `Cay(Z7⋊Z3; t=3) − v`, n = 20 (graph6 below). The two 54-vertex graphs from
  Z11⋊Z5 lie in T+ and W3; PC+, BS4 and WR are undecided for them.
  Also `C5[C5] − v` (n = 24): in T, W3, PC+ only (BS4 undecided).
- **Closest to D-cyc, and new**: 19 powers of cycles minus a vertex (C19^5 − v, C22^6 − v,
  C23^6 − v, …, n = 18 … 38; table 5) satisfy C0 **and** have an integral-H1 involution (the
  reflection; |Aut| = 2), so they lie in the plain class D2H1 of round 41. Each passes the
  whole H1 layer: matching graph cyclic, not rigid-connected, not in `__g`, `__q`, `__p`.
  They are excluded from the leaf only by T+, T, W3 and PC+ (BS4 undecided).
  Smallest: `C19^5 − v`, n = 18 (graph6 below). The family was found by
  `scan_cycle_powers.py` (C0 and H1 only, 306 graphs C_n^k − v with n ≤ 40).
  These are concrete test objects for the `CardOrbitwiseOn` blocker; they are not leaf members.

graph6 strings (near misses, not members):

```
C19^5 − v             n=18  Q~~zx{^BwN_^?^?NoB}?^w@~oBw
Cay(Z7⋊Z3; t=3) − v   n=20  SbKd[KCDZ`wCGjZ`j?eGjB[MJ?_pD[B[K
C5[C5] − v            n=24  Wh~~nfxBw^`|BxB{_Bw?~?Fs?^G?~N_@~o?~{?Nn_@{}?Fx
```

## 2. Conjuncts and their Lean source

T in the tables means the leaf's conjunct holds; F means it fails, i.e. the graph violates C0
or lies in that checked sibling class; ? means undecided.

| Column | Leaf conjunct | Checked sibling step (suffix) | Evaluator |
|---|---|---|---|
| C0 | `G.Connected ∧ Gᶜ.Connected ∧ ∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2` | (plain class) | `c_C0` |
| P | `¬ ∃ u, ∀ x y x' y', …` | `pure_degree_class` | `c_P` |
| GLUE | `¬ ∃ u v, u ≠ v ∧ (∀ T : Finset …) ∧ ∀ g, ∃ h, …` | `unique_copy_gluing` | `c_GLUE` |
| D | `¬ ∃ u, ∀ j, (…) ∨ (…)` | `level_half_pure` | `c_D` |
| N | `¬ ((∃ d, …) ∧ (∀ x y, …) ∧ ∃ u u' α x, …)` | `two_card_narrow` | `c_N` |
| PP | `¬ ∃ u v, … S1.ncard < S2.ncard ∧ ∀ x y, …` | `pointed_pair_asymmetric` (T+) | `c_PP` |
| SW | `¬ ∃ u v, u ≠ v ∧ (∃ κ, …) ∧ … < … ∧ ∀ g, …` | `pointed_pair_symmetric` (T) | `c_SW` |
| AB | `¬ ∃ a b : ℤ, … ∧ ∃ u', … ∧ ∃ u α x, …` | `unique_switch` (U) | `c_AB` |
| TW | `¬ ∃ u v w, … T1.ncard < T2.ncard ∧ ∀ x y z, …` | `pointed_triple_window` (W3) | `c_TW` |
| PH | `¬ ∃ u v, u ≠ v ∧ ∀ K, … → Nonempty (G ≃g K)` | `slice_determined` (PC+) | `c_PH` |
| BS4 | `¬ ∀ D, … → Nonempty (G ≃g symmDiff G D)` | `aligned_switch_kelly4` | `c_BS4` |
| CR1 | `¬ ∀ w f g, … → ∃ a b, …` | `walk_degree_corank_one` (DWC1) | `c_CR1` |
| WR | `¬ ∃ x, ∀ w δ, … → δ = 0` | `walk_rigid_apex` | `c_WR` |
| H1 | D-noH1: `¬ ∃ τ, …`; D-cyc: `∃ τ, …` | (the split) | `h1_involutions` |
| CYC | `∀ τ, H1 τ → ¬ (fromRel …).IsAcyclic` | `h1_forest` | `tau_acyclic` |
| RC | `¬ ∃ τ, H1 ∧ rigid ∧ cut ∧ |F| ≤ |P| ∧ two fixed` | `h1_rigid_connected` | `tau_pair_rigid`, `tau_cut_connected` |
| g, q, p | `¬ ∃ τ, …` (three clauses of `__r`) | `__g`, `__q`, `__p` | `tau_exotic`, `tau_quotient_rigid_at`, `tau_pinned` |

For the H1 column, T means an integral-H1 involution exists. D-noH1 needs C0 … WR all T and
H1 = F. D-cyc needs C0 … WR all T, H1 = T, and CYC, RC, g, q, p all T.

## 3. Fidelity notes (per conjunct)

`eval_leaf.py` documents each function against the Lean text. The points where it does
**not** follow the text symbol by symbol, with the reason each is equivalent:

1. **Isomorphism tests.** `Nonempty (… ≃g …)` is decided by individualise-and-refine on top
   of `tools/search/small_graphs._refine` (`find_iso`); pointed cards are vertex-coloured.
   Checked against known group orders: Shrikhande 192, 4×4 rook 1152, T(8) 40320, Clebsch
   1920, Schläfli 51840, Hoffman–Singleton 252000, Higman–Sims 88704000, W(3) 51840.
2. **Orbit representatives.** Types of pairs, pointed pairs and triples are computed on
   Aut(G)-orbit representatives and copied along orbits.
3. **`∀ g : Aut(…)` conditions** (GLUE, PP, SW, TW, N) are checked on generators of a strong
   generating set. For TW the condition is "g preserves N(x), or g preserves degrees"; a
   group is not the union of two proper subgroups, so it holds for all g iff all generators
   lie in one of the two subgroups.
4. **GLUE** second part is `A = A_u · A_v` (set stabilisers of N(u), N(v) in
   A = Aut(G−{u,v})), tested by `|A_u||A_v| = |A||A_u ∩ A_v|`.
5. **N, AB** ("some card isomorphism α : G−u → G−u' does not map N(u) into N(u')"): the
   isomorphisms form a coset of Aut(G−u') and deg u = deg u', so this holds iff Aut(G−u')
   moves N(u') or one isomorphism α0 has α0(N(u)) ≠ N(u').
6. **AB**: for a regular graph a is free; an integer a with a − d not an eigenvalue always
   exists. Otherwise (a, b) is forced by two degree values; non-singularity is an exact
   rank computation.
7. **PH** (`∀ K`): hypothesis H2 at (r,s) = (u,v) forces a card of K isomorphic to G−u, and
   all hypotheses and the conclusion are isomorphism-invariant in K. So K ranges over G−u
   plus one vertex with neighbour set N; H1 fixes how many vertices of each card-degree lie
   in N. The enumeration over N is exhaustive (cap 400000, else "?"). The body depends on
   (u,v) only through the isomorphism type of G−{u,v}.
8. **BS4** (`∀ D`) cannot be evaluated literally beyond tiny graphs. It is decided
   (a) exhaustively when at most 18 pairs are allowed; (b) for G = S or G = S − v with S
   strongly regular, by the paper lemma of §6 plus a complete list of the SRGs with the
   parameters of S (literature, UNVERIFIED here); (c) otherwise "?". A "T" would need an
   explicit D, verified literally by `bs4_certificate_ok`; no graph produced one.
9. **CR1, WR, H1**: walk vectors are cut at the first dependent Krylov vector; ranks are
   exact (fractions). WR searches a nonzero δ first as 1_{gN(x)} − 1_{N(x)} for a generator
   g of Aut(G−x) (verified exactly), then by an exact meet-in-the-middle over all
   sign-admissible vectors (cards up to 34 vertices; 40 in `run_wr.py`).
10. **H1 involution**: `f∘τ = −f` on integral H1 is, over ℚ, Sym(τ) ⊆ U (U = span of walk
    vectors and degree indicators), tested exactly on every involution of Aut(G), identity
    included. Since dim Sym(τ) ≥ n/2, no τ exists when rank U < n/2; then Aut(G) is not
    enumerated. Consequence used for candidate choice: an H1 involution forces
    U = Sym(τ), hence every Aut(G)-orbit has size ≤ 2 (Antisym(τ) ⊆ H1 always; a paper
    reading, not checked).
11. **D-cyc clauses**: commuting with τ is encoded by one hub vertex per 2-cycle; the
    unsigned types of `__q` and the block counts of `__p` by three bit layers.

## 4. Validation

- **Literal transcription.** `literal.py` re-implements every conjunct by brute force (all
  bijections for `≃g`, all 2^C(n,2) graphs for `∀ K` and `∀ D`, all permutations for the
  τ-clauses), with no refinement, orbit or coset argument. `validate.py` compares it with
  `eval_leaf.py` on 44 small named graphs (n = 4, 5, 6): **all 13 conjuncts, the set of H1
  involutions and all eight per-τ predicates agree on every graph** (`MISMATCHES 0`).
  `validate7.py` adds Andrásfai(3) − v (n = 7, cyclic matching graph) for every conjunct
  except PH, and the BS4 lemma path against the exhaustive answer on C5, K3,3, the
  octahedron and their vertex-deleted graphs: all agree. `validate7_ph.py` runs the literal
  PH (all 2^21 graphs K) on Andrásfai(3) − v, C7, co-C7, P7 and the Moser spindle: all agree with `c_PH`
  (`validate7_ph.out`); Andrásfai(3) − v is a case where `c_PH` meets a non-empty candidate
  list (3780 labelled non-isomorphic K pass H1 in the literal run).
- **Witnesses of each sibling class** (literal and fast both say "in class", so the negated
  clause is false): P, D: C5, paw; GLUE: banner, dart; N, U: P4, domino; T+: banner,
  cricket; T: P5, house; W3, PC+, BS4: all 44; DWC1: paw, kite; WR: bull, gem;
  h1_rigid_connected, `__g`, `__q`, `__p`: each true for some τ among 21 (graph, τ) pairs.
- **Round-43 referee** (`referee_srg_check.py`, independent networkx code, rerun here):
  Paley(9), Paley(13), Paley(17), Paley(29) − v in N and outside P, D; Chang-1 − v (4-orbit)
  in P and D, outside N; Shrikhande − v outside P, D, N. Same values as `eval_leaf.py`.
- **Independent check of the smallest D2H1 graph.** For C19^5 − v, networkx gives both
  diameters 2 and sympy gives rank 9, nullity 9 for the walk-and-degree system with
  f∘τ = −f on a nullspace basis for the reflection τ (scratch computation, not archived).
- **Negative branch of W3.** Among the C0-true graphs `c_TW` never answered "not in class".
  `check_frucht.py` exercises that branch on the Frucht graph (cubic, asymmetric, fails C0):
  all 1320 doubly pointed cards are pairwise non-isomorphic, so by hand every triple lies in
  its own T1 and the graph is outside W3; `c_TW` returns "not in class" (also outside T+ and
  T, inside P, as predicted). This is a comparison with a hand prediction, not with
  `literal.py` (n = 12 is out of its range).
- **Not validated.** (i) PC+ was "in class" for every graph ever evaluated, so the
  "not in class" branch of `c_PH` was never exercised; that of `c_TW` only on Frucht. (ii) BS4 was never
  "not in class". (iii) `literal.py` and `eval_leaf.py` have the same author; a shared
  misreading of the Lean text is not excluded by their agreement. (iv) "Acyclic = false"
  was compared literally on one graph only.

## 5. Readings (not results)

- W3 and T+ both start from an adjacent pair u, v with deg u > deg v, which every connected
  non-regular graph has; regular graphs are in P. A leaf member must therefore, at every such
  pair, have either enough further pairs with the same 2-card and a non-mate pointed type,
  or a card automorphism that breaks degrees. Every graph here has |T1| = 0.
- PC+ was witnessed 123 times (of 145) by "G − u has no second one-vertex extension with the same
  multiset of (degree, neighbour-degree sum)". A leaf member needs such an extension for
  every 2-card type, sharing the pointed cards.
- Vertex-deleted GRRs of odd-order groups have no swap pair, which is why they evade T; the
  mate clause of T+ and W3 catches the pseudosimilar pairs they produce.
- Sketch (not checked, not compiled): let S be vertex-transitive, G = S − v0, and suppose
  every isomorphism G−{p1,p2} → G−{u,v} extends to an automorphism of S mapping {v0,p1,p2}
  onto {v0,u,v}. Then each such p has the pointed type of (u,v) (marked vertex sent to v) or
  a mate type (marked vertex sent to u: the mate of (u,v) itself; sent to v0: the mate of
  (ρ⁻¹v0, ρ⁻¹v) for an automorphism ρ with ρ v0 = u), so S1 = ∅ in T+ at every pair. So a
  leaf member of the form S − v0 needs 2-card isomorphisms that do not come from S. More generally the data
  point at graphs with pairs of isomorphic 2-vertex deletions not explained by an ambient
  symmetry; none of the constructions tried here has them.

## 6. Paper lemma used for BS4 on strongly regular graphs (sketch)

Let S be a connected SRG(ν,k,λ,μ) with restricted eigenvalues r, s and G = S − v. If D is
balanced and G Δ D has the induced counts of G on 3 and 4 vertices, then G' = G Δ D keeps
the equitable partition {N(v), rest} with the same quotient, so S' = G' + v is k-regular
with the triangle and 4-cycle counts of S. Hence tr p(A_{S'})² = tr p(A_S)² = p(k)² for
p(x) = (x − r)(x − s), which forces spec S' ⊆ {k, r, s} with k simple: S' is an
SRG(ν,k,λ,μ). So G is in BS4 as soon as no pair (S', v') from the complete list has the
4-vertex counts of G without S' − v' ≅ G. The same argument applies to G = S. This is a
sketch; the allowed-pair hypothesis is not used.

## 7. Unclear or undecided

- BS4 is "?" for 120 of the 153 C0-true graphs (no decision procedure). Every one of them
  already fails another conjunct, so no verdict depends on it.
- PH is "?" for Higman–Sims − v, the five 63-vertex Latin square graphs and the two
  54-vertex GRR graphs (more than 400000 candidate neighbourhoods). WR is "?" for the two
  54-vertex GRR graphs (card too large for the exact search).
- GQ(3,3) − v: BS4 "?" (the SRG(40,12,2,4) are not a single graph).
- SRG completeness lists: Shrikhande 1959; Chang 1959/60, Hoffman 1960; Seidel 1968;
  Hoffman–Singleton 1960; Gewirtz 1969. All UNVERIFIED in this repository.
- Chang graphs: computed |Aut| = 384, 96, 360 for the switching sets 4K2, C8, C3 ∪ C5.
- The GRR connection sets ({(1,0)} ∪ {(2^i − 1, 1)}, t values) are a fixed documented
  choice, not a search; t = 7 is the only Z11⋊Z5 case whose vertex-deleted graph has C0.
- Table 2 and table 5 are both cycle powers; table 2 was run first (12 hand-picked pairs),
  table 5 holds the D2H1 members found by the family screen.

## 8. Files and commands

All in this directory. `eval_leaf.py` (evaluator), `literal.py` (brute force), `zoo.py`
(constructions), `validate.py`, `validate7.py`, `run_all.py`, `run_extra.py`,
`scan_cycle_powers.py`, `run_d2h1.py`, `run_wr.py`, `make_tables.py`; outputs
`results*.jsonl` (graph6 for n ≤ 62, per-conjunct detail strings), `validate.jsonl`,
`validate7.out`, `validate7_ph.py`, `validate7_ph.out`, `check_frucht.py`, `check_frucht.out`, `scan_cycle_powers.out`, `run.log`.
The tables at the end of this file are the output of `make_tables.py` (`tables.md`).

```
python3 validate.py && python3 validate7.py          # about 30 s
python3 validate7_ph.py > validate7_ph.out           # about 22 min on 14 cores
python3 check_frucht.py
python3 run_all.py; python3 run_all.py HigmanSims "W(3)" HoffmanSingleton
python3 run_extra.py; python3 run_all.py --batch2; python3 run_all.py --batch3
python3 scan_cycle_powers.py > scan_cycle_powers.out; python3 run_d2h1.py; python3 run_wr.py
python3 make_tables.py
```

## Table 1: requested graphs and controls

| graph | n | Aut | C0 | P | GLUE | D | N | PP | SW | AB | TW | PH | BS4 | CR1 | WR | H1 | CYC | RC | g | q | p | D-noH1 | D-cyc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| C5 | 5 | 10 | T | F | T | F | T | T | F | T | F | F | F | T | F | F | · | · | · | · | · | no | no |
| L(K4) − v | 5 | 8 | F | F | T | F | F | F | F | F | F | F | F | T | F | F | · | · | · | · | · | no | no |
| L(K4) | 6 | 48 | F | F | T | F | T | T | F | T | F | F | F | T | F | F | · | · | · | · | · | no | no |
| Andrasfai(3) − v | 7 | 2 | F | T | T | T | T | T | F | T | F | F | F | T | T | T | T | T | T | T | T | no | no |
| Andrasfai(3) | 8 | 16 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| L(K3,3) − v | 8 | 8 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| L(K3,3) | 9 | 72 | T | F | T | F | T | T | F | T | F | F | F | T | F | F | · | · | · | · | · | no | no |
| Petersen − v | 9 | 12 | F | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Andrasfai(4) − v | 10 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| Petersen − e (e=(0, 7)) | 10 | 8 | F | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Andrasfai(4) | 11 | 22 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Paley(13) − v | 12 | 6 | T | T | T | T | F | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Andrasfai(5) − v | 13 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| Paley(13) − e (e=(0, 1)) | 13 | 2 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Andrasfai(5) | 14 | 28 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Kneser(6,2) − v | 14 | 48 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| L(Petersen) − v | 14 | 8 | F | T | T | T | T | F | F | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| T(6) − v | 14 | 48 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Clebsch − v | 15 | 120 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| L(Petersen) | 15 | 120 | F | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Rook(4x4) − v | 15 | 72 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Shrikhande − v | 15 | 12 | T | T | T | T | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coClebsch − v | 15 | 120 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Andrasfai(6) − v | 16 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| Clebsch − e (e=(0, 1)) | 16 | 48 | F | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Paley(17) − v | 16 | 8 | T | T | T | T | F | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Rook(4x4) − e (e=(0, 1)) | 16 | 24 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Shrikhande | 16 | 192 | T | F | T | F | T | T | F | T | F | F | F | T | F | F | · | · | · | · | · | no | no |
| Shrikhande − e (e=(0, 1)) | 16 | 4 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Andrasfai(6) | 17 | 34 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Kneser(7,2) − v | 20 | 240 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| T(7) − v | 20 | 240 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Schlafli − v | 26 | 1920 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coSchlafli=GQ(2,4) − v | 26 | 1920 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Chang1 − v (orbit of size 24, v=1) | 27 | 16 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Chang1 − v (orbit of size 4, v=0) | 27 | 96 | T | F | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Chang2 − v (orbit of size 24, v=0) | 27 | 4 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Chang2 − v (orbit of size 4, v=3) | 27 | 24 | T | F | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Chang3 − v (orbit of size 10, v=18) | 27 | 36 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Chang3 − v (orbit of size 18, v=0) | 27 | 20 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| T(8) − v | 27 | 1440 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| GQ(3,3)=W(3) − v | 39 | 1296 | T | T | T | T | F | T | F | F | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| HoffmanSingleton − v | 49 | 5040 | F | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| HigmanSims − v | 99 | 887040 | T | T | T | T | F | T | F | F | F | ? | F | T | T | F | · | · | · | · | · | no | no |

## Table 2: powers of cycles

| graph | n | Aut | C0 | P | GLUE | D | N | PP | SW | AB | TW | PH | BS4 | CR1 | WR | H1 | CYC | RC | g | q | p | D-noH1 | D-cyc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| C9^2 − v | 8 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C10^2 − v | 9 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| C9^2 | 9 | 18 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C10^2 | 10 | 20 | F | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C11^3 − v | 10 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C11^3 | 11 | 22 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C12^3 − v | 11 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| C12^3 | 12 | 24 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C13^3 − v | 12 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C13^4 − v | 12 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C13^3 | 13 | 26 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C13^4 | 13 | 26 | F | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C14^4 − v | 13 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C14^4 | 14 | 28 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C15^4 − v | 14 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| C15^4 | 15 | 30 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C16^5 − v | 15 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C16^5 | 16 | 32 | F | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C17^5 − v | 16 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C17^5 | 17 | 34 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C18^5 − v | 17 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| C18^5 | 18 | 36 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C19^6 − v | 18 | 2 | F | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C19^6 | 19 | 38 | F | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |

## Table 3: second batch, graphs satisfying C0

| graph | n | Aut | C0 | P | GLUE | D | N | PP | SW | AB | TW | PH | BS4 | CR1 | WR | H1 | CYC | RC | g | q | p | D-noH1 | D-cyc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| C5[2K1] − v | 9 | 32 | T | T | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5[K2] − v | 9 | 32 | T | T | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5[2K1] | 10 | 320 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5[K2] | 10 | 320 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Groetzsch=M(C5) − v (orbit size 5, v=5) | 10 | 4 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Groetzsch=M(C5) | 11 | 10 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Paley(13) − {0,1} (adjacent) | 11 | 2 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Paley(13) − {0,2} (non-adjacent) | 11 | 2 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| coAndrasfai(4) | 11 | 22 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| chvatal | 12 | 8 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| co-chvatal | 12 | 8 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5[P3] − v (orbit size 10, v=0) | 14 | 64 | T | F | F | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5[P3] − v (orbit size 5, v=1) | 14 | 64 | T | T | F | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Clebsch − {0,1} (adjacent) | 14 | 48 | T | F | T | F | F | T | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Rook(4x4) − {0,1} (adjacent) | 14 | 24 | T | F | T | F | T | T | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Shrikhande − {0,6} (non-adjacent) | 14 | 4 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| coAndrasfai(5) | 14 | 28 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5[P3] | 15 | 320 | T | F | T | F | F | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Paley(17) − {0,1} (adjacent) | 15 | 2 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Paley(17) − {0,3} (non-adjacent) | 15 | 2 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| coRook(4x4) − v | 15 | 72 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coShrikhande − v | 15 | 12 | T | T | T | T | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coAndrasfai(6) | 17 | 34 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Petersen[K2] − v | 19 | 6144 | T | T | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| M(Petersen) − v (orbit size 10, v=10) | 20 | 12 | T | F | F | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Petersen[K2] | 20 | 122880 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| M(Petersen) | 21 | 120 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| M(Groetzsch) − v (orbit size 1, v=21) | 22 | 20 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| M(Groetzsch) − v (orbit size 5, v=11) | 22 | 2 | T | F | F | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| M(Groetzsch) − v (orbit size 5, v=16) | 22 | 2 | T | F | F | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| M(Groetzsch) − v (orbit size 5, v=5) | 22 | 2 | T | F | F | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| M(Groetzsch) | 23 | 10 | T | F | F | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5[C5] − v | 24 | 40000 | T | T | T | T | T | T | F | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| L3(Z5) − v | 24 | 24 | T | T | T | T | F | F | F | F | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| C5[C5] | 25 | 1000000 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| C5⊠C5 | 25 | 200 | T | F | T | F | T | T | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Schlafli − {0,1} (adjacent) | 25 | 240 | T | F | T | F | T | T | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Schlafli − {0,7} (non-adjacent) | 25 | 384 | T | F | T | F | T | T | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {0,13} (non-adjacent) | 26 | 64 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {0,14} (adjacent) | 26 | 8 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {0,1} (non-adjacent) | 26 | 8 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {1,23} (non-adjacent) | 26 | 8 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {1,2} (adjacent) | 26 | 16 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {1,3} (adjacent) | 26 | 4 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {1,8} (non-adjacent) | 26 | 32 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang1 − {1,9} (non-adjacent) | 26 | 4 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,15} (adjacent) | 26 | 2 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,16} (adjacent) | 26 | 2 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,17} (adjacent) | 26 | 4 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,1} (non-adjacent) | 26 | 2 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,22} (non-adjacent) | 26 | 8 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,3} (non-adjacent) | 26 | 2 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,4} (non-adjacent) | 26 | 2 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,5} (non-adjacent) | 26 | 2 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {0,6} (adjacent) | 26 | 2 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang2 − {3,10} (non-adjacent) | 26 | 16 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang3 − {0,13} (adjacent) | 26 | 8 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang3 − {0,18} (non-adjacent) | 26 | 4 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang3 − {0,19} (adjacent) | 26 | 4 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang3 − {0,1} (adjacent) | 26 | 20 | T | F | T | F | T | F | F | T | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang3 − {0,2} (non-adjacent) | 26 | 4 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang3 − {18,19} (non-adjacent) | 26 | 12 | T | F | F | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| Chang3 − {18,21} (adjacent) | 26 | 24 | T | F | T | F | T | F | F | F | F | F | ? | T | F | F | · | · | · | · | · | no | no |
| coChang1 − v (orbit size 24, v=1) | 27 | 16 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coChang1 − v (orbit size 4, v=0) | 27 | 96 | T | F | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coChang2 − v (orbit size 24, v=0) | 27 | 4 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coChang2 − v (orbit size 4, v=3) | 27 | 24 | T | F | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coChang3 − v (orbit size 10, v=18) | 27 | 36 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coChang3 − v (orbit size 18, v=0) | 27 | 20 | T | T | T | F | T | F | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| coT(8) − v | 27 | 1440 | T | T | T | T | F | T | F | F | F | F | F | T | T | F | · | · | · | · | · | no | no |
| Paley(29) − v | 28 | 14 | T | T | T | T | F | F | F | F | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| L3(S3) − v | 35 | 36 | T | T | T | T | T | F | F | F | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| L3(Z6) − v | 35 | 12 | T | T | T | T | T | F | F | F | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| L3(Z7) − v | 48 | 36 | T | T | T | T | T | F | F | F | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| L3(D4) − v | 63 | 48 | T | T | T | T | T | F | F | F | F | ? | ? | T | T | F | · | · | · | · | · | no | no |
| L3(Q8) − v | 63 | 144 | T | T | T | T | T | F | F | F | F | ? | ? | T | T | F | · | · | · | · | · | no | no |
| L3(Z2^3) − v | 63 | 1008 | T | T | T | T | F | T | F | F | F | ? | ? | T | T | F | · | · | · | · | · | no | no |
| L3(Z4xZ2) − v | 63 | 48 | T | T | T | T | T | F | F | F | F | ? | ? | T | T | F | · | · | · | · | · | no | no |
| L3(Z8) − v | 63 | 24 | T | T | T | T | T | F | F | F | F | ? | ? | T | T | F | · | · | · | · | · | no | no |

Second batch, C0 false (diameter of G or of the complement above 2, or disconnected; no other conjunct evaluated): C5⊠C5 − v; Clebsch − {0,3} (non-adjacent); Groetzsch=M(C5) − v (orbit size 1, v=10); Groetzsch=M(C5) − v (orbit size 5, v=0); Kneser(8,3) − v; M(Groetzsch) − v (orbit size 1, v=10); M(Groetzsch) − v (orbit size 1, v=22); M(Groetzsch) − v (orbit size 5, v=0); M(Petersen) − v (orbit size 1, v=20); M(Petersen) − v (orbit size 10, v=0); Petersen − {0,1} (non-adjacent); Petersen − {0,7} (adjacent); Rook(3x3) − {0,1} (adjacent); Rook(3x3) − {0,4} (non-adjacent); Rook(4x4) − {0,5} (non-adjacent); Shrikhande − {0,1} (adjacent); Shrikhande − {0,2} (non-adjacent); chvatal − v (orbit size 4, v=0); chvatal − v (orbit size 8, v=2); co-chvatal − v (orbit size 4, v=0); co-chvatal − v (orbit size 8, v=2); co-cubical; co-cubical − v; co-desargues; co-desargues − v; co-dodecahedral; co-dodecahedral − v; co-frucht; co-frucht − v (orbit size 1, v=0); co-frucht − v (orbit size 1, v=1); co-frucht − v (orbit size 1, v=10); co-frucht − v (orbit size 1, v=11); co-frucht − v (orbit size 1, v=2); co-frucht − v (orbit size 1, v=3); co-frucht − v (orbit size 1, v=4); co-frucht − v (orbit size 1, v=5); co-frucht − v (orbit size 1, v=6); co-frucht − v (orbit size 1, v=7); co-frucht − v (orbit size 1, v=8); co-frucht − v (orbit size 1, v=9); co-heawood; co-heawood − v; co-house_x; co-house_x − v (orbit size 1, v=4); co-house_x − v (orbit size 2, v=0); co-house_x − v (orbit size 2, v=2); co-icosahedral; co-icosahedral − v; co-krackhardt_kite; co-krackhardt_kite − v (orbit size 1, v=3); co-krackhardt_kite − v (orbit size 1, v=7); co-krackhardt_kite − v (orbit size 1, v=8); co-krackhardt_kite − v (orbit size 1, v=9); co-krackhardt_kite − v (orbit size 2, v=0); co-krackhardt_kite − v (orbit size 2, v=2); co-krackhardt_kite − v (orbit size 2, v=5); co-moebius_kantor; co-moebius_kantor − v; co-pappus; co-pappus − v; co-sedgewick_maze; co-sedgewick_maze − v (orbit size 1, v=0); co-sedgewick_maze − v (orbit size 1, v=1); co-sedgewick_maze − v (orbit size 1, v=2); co-sedgewick_maze − v (orbit size 1, v=3); co-sedgewick_maze − v (orbit size 1, v=4); co-sedgewick_maze − v (orbit size 1, v=5); co-sedgewick_maze − v (orbit size 1, v=6); co-sedgewick_maze − v (orbit size 1, v=7); co-truncated_cube; co-truncated_cube − v; co-truncated_tetrahedron; co-truncated_tetrahedron − v; co-tutte; co-tutte − v (orbit size 1, v=0); co-tutte − v (orbit size 3, v=1); co-tutte − v (orbit size 3, v=10); co-tutte − v (orbit size 3, v=14); co-tutte − v (orbit size 3, v=28); co-tutte − v (orbit size 3, v=29); co-tutte − v (orbit size 3, v=30); co-tutte − v (orbit size 3, v=31); co-tutte − v (orbit size 3, v=4); co-tutte − v (orbit size 3, v=40); co-tutte − v (orbit size 3, v=41); co-tutte − v (orbit size 3, v=5); co-tutte − v (orbit size 3, v=6); co-tutte − v (orbit size 3, v=7); co-tutte − v (orbit size 3, v=8); co-tutte − v (orbit size 3, v=9); coAndrasfai(4) − v; coAndrasfai(5) − v; coAndrasfai(6) − v; coT(5) − v; cubical; cubical − v; desargues; desargues − v; dodecahedral; dodecahedral − v; frucht; frucht − v (orbit size 1, v=0); frucht − v (orbit size 1, v=1); frucht − v (orbit size 1, v=10); frucht − v (orbit size 1, v=11); frucht − v (orbit size 1, v=2); frucht − v (orbit size 1, v=3); frucht − v (orbit size 1, v=4); frucht − v (orbit size 1, v=5); frucht − v (orbit size 1, v=6); frucht − v (orbit size 1, v=7); frucht − v (orbit size 1, v=8); frucht − v (orbit size 1, v=9); heawood; heawood − v; house_x; house_x − v (orbit size 1, v=4); house_x − v (orbit size 2, v=0); house_x − v (orbit size 2, v=2); icosahedral; icosahedral − v; krackhardt_kite; krackhardt_kite − v (orbit size 1, v=3); krackhardt_kite − v (orbit size 1, v=7); krackhardt_kite − v (orbit size 1, v=8); krackhardt_kite − v (orbit size 1, v=9); krackhardt_kite − v (orbit size 2, v=0); krackhardt_kite − v (orbit size 2, v=2); krackhardt_kite − v (orbit size 2, v=5); moebius_kantor; moebius_kantor − v; pappus; pappus − v; sedgewick_maze; sedgewick_maze − v (orbit size 1, v=0); sedgewick_maze − v (orbit size 1, v=1); sedgewick_maze − v (orbit size 1, v=2); sedgewick_maze − v (orbit size 1, v=3); sedgewick_maze − v (orbit size 1, v=4); sedgewick_maze − v (orbit size 1, v=5); sedgewick_maze − v (orbit size 1, v=6); sedgewick_maze − v (orbit size 1, v=7); truncated_cube; truncated_cube − v; truncated_tetrahedron; truncated_tetrahedron − v; tutte; tutte − v (orbit size 1, v=0); tutte − v (orbit size 3, v=1); tutte − v (orbit size 3, v=10); tutte − v (orbit size 3, v=14); tutte − v (orbit size 3, v=28); tutte − v (orbit size 3, v=29); tutte − v (orbit size 3, v=30); tutte − v (orbit size 3, v=31); tutte − v (orbit size 3, v=4); tutte − v (orbit size 3, v=40); tutte − v (orbit size 3, v=41); tutte − v (orbit size 3, v=5); tutte − v (orbit size 3, v=6); tutte − v (orbit size 3, v=7); tutte − v (orbit size 3, v=8); tutte − v (orbit size 3, v=9)

## Table 4: GRR of odd-order Frobenius groups minus a vertex, graphs satisfying C0

| graph | n | Aut | C0 | P | GLUE | D | N | PP | SW | AB | TW | PH | BS4 | CR1 | WR | H1 | CYC | RC | g | q | p | D-noH1 | D-cyc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Cay(Z7⋊Z3; t=3) [GRR, deg 8] − v | 20 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| coCay(Z7⋊Z3; t=3) [GRR, deg 12] − v | 20 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| Cay(Z13⋊Z3; t=5) [GRR, deg 12] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| Cay(Z13⋊Z3; t=6) [GRR, deg 14] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| Cay(Z13⋊Z3; t=7) [GRR, deg 16] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| Cay(Z13⋊Z3; t=8) [GRR, deg 18] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| coCay(Z13⋊Z3; t=5) [GRR, deg 26] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| coCay(Z13⋊Z3; t=6) [GRR, deg 24] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| coCay(Z13⋊Z3; t=7) [GRR, deg 22] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| coCay(Z13⋊Z3; t=8) [GRR, deg 20] − v | 38 | 1 | T | T | T | T | T | F | T | T | F | F | ? | T | T | F | · | · | · | · | · | no | no |
| Cay(Z11⋊Z5; t=7) [GRR, deg 16] − v | 54 | 1 | T | T | T | T | T | F | T | T | F | ? | ? | T | ? | F | · | · | · | · | · | no | no |
| coCay(Z11⋊Z5; t=7) [GRR, deg 38] − v | 54 | 1 | T | T | T | T | T | F | T | T | F | ? | ? | T | ? | F | · | · | · | · | · | no | no |

Table 4 family, C0 false: Cay(Z11⋊Z5; t=3) [GRR, deg 8] − v; Cay(Z11⋊Z5; t=4) [GRR, deg 10] − v; Cay(Z11⋊Z5; t=5) [GRR, deg 12] − v; Cay(Z11⋊Z5; t=6) [GRR, deg 14] − v; Cay(Z13⋊Z3; t=3) [GRR, deg 8] − v; Cay(Z13⋊Z3; t=4) [GRR, deg 10] − v; coCay(Z11⋊Z5; t=3) [GRR, deg 46] − v; coCay(Z11⋊Z5; t=4) [GRR, deg 44] − v; coCay(Z11⋊Z5; t=5) [GRR, deg 42] − v; coCay(Z11⋊Z5; t=6) [GRR, deg 40] − v; coCay(Z13⋊Z3; t=3) [GRR, deg 30] − v; coCay(Z13⋊Z3; t=4) [GRR, deg 28] − v

## Table 5: cycle powers minus a vertex in the plain class D2H1 (C0 and an integral-H1 involution)

| graph | n | Aut | C0 | P | GLUE | D | N | PP | SW | AB | TW | PH | BS4 | CR1 | WR | H1 | CYC | RC | g | q | p | D-noH1 | D-cyc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| C19^5 − v | 18 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C22^6 − v | 21 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C23^6 − v | 22 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C26^7 − v | 25 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C27^7 − v | 26 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C29^8 − v | 28 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C31^8 − v | 30 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C31^9 − v | 30 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C32^9 − v | 31 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C33^9 − v | 32 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C34^10 − v | 33 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C34^9 − v | 33 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C36^10 − v | 35 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C37^10 − v | 36 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C37^11 − v | 36 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C38^10 − v | 37 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C38^11 − v | 37 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C39^10 − v | 38 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
| C39^11 − v | 38 | 2 | T | T | T | T | T | F | F | T | F | F | ? | T | T | T | T | T | T | T | T | no | no |
