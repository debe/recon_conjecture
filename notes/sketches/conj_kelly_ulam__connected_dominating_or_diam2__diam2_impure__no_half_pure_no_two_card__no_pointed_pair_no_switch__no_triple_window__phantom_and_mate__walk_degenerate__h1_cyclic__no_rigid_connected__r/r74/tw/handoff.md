# r74 / TW: does H1 force T+ or W3? (thinker handoff, 2026-12-27)

Status: **nothing here is checked or submitted.** Tags: **[checked]** = record on main;
**[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round; **derived** = my
paper argument, unreviewed; **evidence** = script on explicit graphs (round-44 evaluator; its
fidelity is documented in the r44 report §3–4, which I did not re-audit). No gate, desk write,
git or borg message. `<R>` = this step; the leaf, C-numbers and class names are those of
`r73/leaf/handoff.md`.

## 0. Verdict

- **`tplus_or_w3_of_h1` was not obtained, and the T+ half of it is wrong.** Two explicit graphs
  satisfy the positive conjuncts and lie outside T+ (evidence, §3):
  - `hz(4, 8)`, n = 20: connected, co-connected, both diameters 2, integral H1, cyclic matching
    graph, |Aut| = 2. Outside T+ (leaf conjunct C7 holds). D line.
  - `half(6)`, n = 12 (half graph): dominating edge, connected, co-connected, integral H1, cyclic
    matching graph. Outside T+. E line. It also satisfies C3–C6, C9, C13, C14, C17–C20.
  This corrects r73 §0: "every graph ever profiled fails C7" no longer holds.
- **W3 is the only base route left, and it is undecided.** Every graph profiled, including the
  two above, is in W3 with |T1| = 0. The exact typed residual is `ResidualRigidTriple` (§5).
  I have neither a proof nor a witness against it; §5 describes the adversary a witness needs.
- **M3 is compiled** (`twoCardSchur`): isomorphic 2-cards force two power-series invariants of
  the pair. **Its intended consumer is false:** the invariants do not control orbits. The explicit
  graph K10 (n = 16, all positive conjuncts) has pairs (12, 14) and (13, 15) with isomorphic
  2-cards in four different orbits of the H1 involution (§2).
- No `leaf_empty_D` and no gate-shaped closure were written: step 2 did not go through.

## 1. Lean artifact

File `lean/Recon/Scratch/<R>/r74_tw.lean` (736 lines; archive `r74_tw.lean.txt`). Imports:
`Mathlib`, the [checked] `…__walk_degree_corank_one` (for `ser`, `del`, `alpha`, `trace_id`,
`good`, `submatrix_pow_equiv`; it imports the [checked] `pointed_pair_symmetric` with `extE`,
`isoOn`), and the two trusted statement modules of `pointed_pair_asymmetric` and
`pointed_triple_window`. Lines 124–311 of `r73_leaf.lean` are copied verbatim (`wk`, `H1w`,
`cardIsoWalkEq`, `card_iso_orbit`). **Whole proofs compile**; the two `Residual…` items are
definitions of candidate Props, not theorems.

```
cd lean && borg schedule run --label r74tw -- lake env lean Recon/Scratch/<R>/r74_tw.lean
exit 0, 0 errors, 0 sorry; every #print axioms line: [propext, Classical.choice, Quot.sound]
```
(`compile.log`; warnings are deprecations and one unused section variable.)

| Declaration | Statement |
|---|---|
| `trace_ps` | `ser A v v * (TRs A - TRs (del A v)) = X * derivative (ser A v v)` (any integer matrix) |
| `ps_unique` | `F * T = X * F'`, `F̃ * T = X * F̃'`, `coeff 0 T = 0`, equal constant terms ⇒ `F = F̃` over ℤ |
| `minor_of_tr` | equal traces of `del (del A x) y` and `del (del A p) q` ⇒ `ser A x x * ser (del A x) y y = ser A p p * ser (del A p) q q` |
| `Dm_eq`, `Nm_eq` | symmetric `A`, x ≠ y: `Dm A x y = ser A x x * ser (del A x) y y` and `Dm A x y * (WWs A - WWs (del (del A x) y) + 2) = Nm A x y` |
| `schur2` | **M3, matrix form.** symmetric `A`, x ≠ y, p ≠ q, equal `tr` and `WW` of the doubly deleted matrices ⇒ `Dm A x y = Dm A p q ∧ Nm A x y = Nm A p q` |
| `twoCard_tr_WW` | `e : G.induce {x,y}ᶜ ≃g G.induce {p,q}ᶜ` ⇒ equal `tr` and `WW` of the doubly deleted adjacency matrices |
| `twoCardSchur : TwoCardSchur` | **M3.** `∀ n G x y p q, x ≠ y → p ≠ q → Nonempty (G.induce {x,y}ᶜ ≃g G.induce {p,q}ᶜ) → Dm (G.adjMatrix ℤ) x y = Dm … p q ∧ Nm … x y = Nm … p q` |
| `twoCard_common_walkEq` | `Nonempty (G.induce {v,p}ᶜ ≃g G.induce {v,u}ᶜ)` ⇒ `∀ k, cc (del A v) k p = cc (del A v) k u ∧ ww (del A v) k p = ww (del A v) k u` |
| `pp_fst_orbit`, `tt_fst_orbit` | `H1w G τ`, τ an involution: a pointed pair / triple of the type of `(u, v)` / `(u, v, w)` has first vertex `u` or `τ u` |
| `swap_only_tau` | `H1w G τ`: the swap isomorphism of C8 exists only at `v = τ u` |
| `Tplus`, `W3` | the class bodies of C7, C10 without the negation; `example … = Recon.ClassReconstructible Tplus := rfl` (and for `W3`) against the trusted modules |
| `tplus_of_rigidPair` | `RigidPair n G → Tplus n G` (no H1) |
| `w3_of_rigidTriple` | `RigidTriple n G → W3 n G` (no H1) |
| `no_rigidPair_of_C7`, `no_rigidTriple_of_C10` | the contrapositives: a leaf member has no rigid pair and no rigid triple |
| `ResidualRigidPair`, `ResidualRigidTriple` | **candidate Props only**: positive D conjuncts ⇒ `RigidPair` / `RigidTriple` |

Notation: `ser A` is the resolvent series `Σ_k A^k X^k` of the [checked] file; `rs A x = Σ_b ser A x b`
(`coeff_rs_wk : coeff k (rs (G.adjMatrix ℤ) z) = wk G k z`);
`Dm A x y = R_xx R_yy − R_xy²`; `Nm A x y = R_yy a_x² − 2 R_xy a_x a_y + R_xx a_y²`.

How M3 is obtained: the [checked] one-vertex identity `alpha` is applied twice (to `A` at x, to
`del A x` at y). Its trace gives a logarithmic-derivative equation for `R_xx` and for
`R'_yy`; the product `R_xx R'_yy` then satisfies the same equation with the traces of the doubly
deleted matrix, and `ps_unique` identifies it. The total-sum form gives `Nm` after cancelling
`R_xx` (ℤ⟦X⟧ is a domain). The 2-card isomorphism is extended to a permutation by
`Equiv.extendSubtype`.

`RigidPair n G` := ∃ u ≠ v with the degree separation of C7, every automorphism of
`G − {u, v}` is the identity, and every pair with a 2-card isomorphic to `G − {u, v}` has the
pointed type of `(u, v)` or is a mate (S1 = ∅). `RigidTriple n G` := ∃ distinct u, v, w such that
an automorphism of `G − {u, v}` fixing w is the identity, and every pointed 2-card copy in the
degree window is a mate (T1 = ∅). Exact texts: the Lean file.

## 2. What M3 gives under H1, and what it does not (evidence: `klein.py`, `m3check.py`)

- 1-card level (r73): `G − x ≅ G − y` forces `y ∈ {x, τx}`. Hence `pp_fst_orbit`, `tt_fst_orbit`.
- 2-card level: only the two series `Dm`, `Nm` of the pair. They are symmetric functions of five
  series (R_xx, R_yy, R_xy, a_x, a_y) and do not determine the orbits of x and y.
- **Witness K10** (`klein.py`, seed 10; graph6 ``OQ`@Wys]FByUBK?rWFp`~``, n = 16): D2, |Aut| = 2,
  integral H1, cyclic matching graph. Construction: a random graph invariant under a Klein group
  {1, τ, π, τπ}, with the single τ-fixed pair {x, q} toggled; π then restricts to an isomorphism
  `G − {x, y} → G − {p, q}`, and x, y, p, q are four τ-fixed points. At (u, v) = (12, 14):
  S2 = {(12, 14)}, S1 = {(13, 15), (15, 13)}, so T+ fails at that pair. `m3check.py` confirms
  `Dm`, `Nm` agree for the two pairs (coefficients 0..14) while all four walk series differ.
- So "isomorphic 2-cards lie in one pointed orbit or are mates" is false on the positive
  conjuncts. T+ and W3 need one good pair or triple, not all; K10 is in both through other pairs.
- A second consequence (derived): a card automorphism σ ∈ Aut(G − u) that preserves N(u) extends
  to an automorphism of G, so it maps every vertex into its orbit. Every card automorphism that
  matters for C7 or C10 moves N(u). H1 says nothing about those.

## 3. The T+ route fails on the positive conjuncts (evidence: `chain.py`, logs)

Mechanism (derived). Call x the **exact splitter** of a pair {a, b} if N(a) Δ N(b) ⊆ {x, a, b} and
x ∈ N(a) Δ N(b). Then the transposition (a b) is an automorphism of `G − {x, y}` for every
y ∉ {a, b}, and it breaks degrees. So T+ fails at every degree-separated pair containing such
an x with y outside the pair. In a graph where all but a few vertices are exact splitters, and
the non-splitters all have one degree, T+ can only survive at a few special pairs.

| Graph | n | D2 | dominating edge | H1, cyclic MG | T+ | W3 |
|---|---|---|---|---|---|---|
| `half(6)`: a_i ~ b_j iff i ≤ j | 12 | no (3, 3) | yes (a_1 b_6) | yes | **outside** | in, (0,2,1), \|T1\| = 0 |
| `halfz(5)`: half(5) + 6 side-constant vertices | 16 | yes | – | yes | in, (0,10) | in |
| `hz(4, 8)`: half(4) + 12 side-constant vertices of one degree | 20 | **yes** | – | **yes** | **outside** | in, (0,2,1), \|T1\| = 0 |
| `hz(4, 11)`, `hz(5, 0)` | 20, 24 | yes | – | yes | outside | in |

- `half(m)`: b_i is the exact splitter of (a_i, a_{i+1}) and a_{i+1} of (b_i, b_{i+1}); only a_1 and
  b_m split nothing, and they form one orbit. Degree classes are the orbits, so H1 holds by
  degrees alone. Full r44 profile of `half(6)` (leaf conjunct holds = T): P T, D T, N T, GLUE T,
  **T+ T**, T F, U T, DWC1 T, WR T, W3 F, PC+ F, RC/g/q/p T, BS4 undecided. It is excluded from
  the E leaf by T, W3, PC+ among the evaluated clauses; C21–C25 were not evaluated.
- `hz(m, seed)` (design in `chain.py`): add p (adjacent to both sides and to w_1, w'_1), o
  (adjacent to all of W ∪ W'), W (adjacent to side A), W' = τW (side B), |W| = m + 1, and a seeded
  τ-invariant graph on W ∪ W' with degrees making every added vertex and a_1, b_m have degree
  2m + 2. Side-constant vertices do not disturb the splitters. The script re-checks D2, H1 and the
  matching graph; seeds 8 and 11 (m = 4) and 0 (m = 5) have full H1 rank.
- Full profile of `hz(4, 8)` (`profile_hz.log`): outside T+, N, U, DWC1; inside P, D, GLUE, T, W3,
  PC+, WR, RC, g, q, p, RigidHub, PinX, PinObsY and WD (hence WF); BS4 undecided. It is far from the leaf. Its only role is to show that D2 ∧ H1 ∧ cyclic MG
  does not imply T+.
- `ResidualRigidPair` (typed in the Lean file) therefore has explicit evidence against it. Do not
  build on it.
- Evaluator cross-check (`literal_check.py`): on `half(3)` and `half(4)` the brute-force
  transcription `literal.py` (all bijections) agrees with the fast evaluator: outside T+; `half(3)`
  in W3. The n = 12 and n = 20 verdicts rest on the fast evaluator alone.

## 4. Sanity check of the residuals (evidence: `residual.py`, `sanity.py`, logs)

Counts are Aut(G)-orbit representatives. "rigid" = the Lean residual holds at that representative.

| Graph | n | degree-separated pairs | rigid pairs | triples | rigid triples | T+ | W3 |
|---|---|---|---|---|---|---|---|
| A = C19^5 − v | 18 | 40 | 20 | 2448 | 388 | in | in |
| W2 | 19 | 118 | 113 | 2910 | 1961 | in | in |
| W6 | 30 | 353 | 342 | 12192 | 9719 | in | in |
| K10 | 16 | 80 | 70 | 1692 | 1016 | in | in |
| halfz(5) | 16 | 85 | 14 | 1680 | 304 | in | in |
| half(6) | 12 | 50 | **0** | 660 | 40 | outside | in |

In A, W2, W6 every pair representative has S1 = ∅ (`sanity.log`); K10 is the first graph on
record where S1 ≠ ∅ at some pair. `RigidTriple` holds on all six.

## 5. The W3 route: residual and adversary

Residual (typed, statement elaborates, not proved):

```
def ResidualRigidTriple : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → Gᶜ.Connected →
    (∀ u v : Fin n, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2) →
    (∃ τ : Fin n ≃ Fin n, (∀ x, τ (τ x) = x) ∧ (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ H1w G τ) →
    (∀ τ : Fin n ≃ Fin n, ((∀ x, τ (τ x) = x) ∧ (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ H1w G τ) →
      ¬ (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧
        ¬ (G.Adj i j ↔ G.Adj i (τ j)))).IsAcyclic) →
    RigidTriple n G
```
With the compiled `w3_of_rigidTriple` it gives W3 on the positive conjuncts, which contradicts
C10 and empties the D leaf. I could not prove it. H1 enters W3 only through `tt_fst_orbit`; the
clause turns on automorphisms of 2-cards, which no compiled lemma reaches.

Why W3 survives where T+ dies (derived). The automorphism clause of C10 at (x, y, z) fails only if
one automorphism of `G − {x, y}` fixes z, moves N(x) and breaks a degree. A transposition (a b)
coming from y preserves N(x); one coming from x needs y, z ∉ {a, b}. In a chain graph the
triple (a_1, a_3, a_2) works because a_1 splits nothing.

What a witness against `ResidualRigidTriple` needs (derived): for every x and all y, z, either
|T1| ≥ |T2| or such an automorphism. With transpositions alone, every vertex would have to be the
exact splitter of three pairwise disjoint pairs, so that one pair avoids y and z. The pairs of one
splitter are parallel edges in one direction of the n-cube on the n rows of the adjacency matrix
(non-adjacent model) or of A + I (adjacent model); the directions used are disjoint cuts of the
near-twin graph, so each model has at most n − 1 of them (r73 §4.3). **I have no proof that
covering every vertex three times, or twice, is impossible.** The densest patterns I know cover
n/2 directions twice per model (K_{1,k} × K_2, even cycles with each direction used twice) and
fewer three times (P_3 × P_3: 4 directions on 9 rows). "Every vertex is the exact splitter of two
disjoint pairs" leaves eight exceptional (y, z) per vertex; I did not construct such a graph and
did not rule it out.

## 6. Next obligation

- **For a proof:** `ResidualRigidTriple` as typed above. No smaller lemma is known to imply it.
  A proof must produce, from H1, one 2-card whose automorphism group has a vertex with trivial
  stabiliser and no copy outside the pointed orbit and its mates.
- **For a refutation of the route (one construction, not a search):** a graph with the positive
  conjuncts in which every vertex is the exact splitter of two disjoint near-twin pairs; evaluate
  `c_TW`. If it is outside W3 the base route is closed for good; if no such graph exists, the
  reason is likely a proof of the residual for the transposition case.
- **Do not pursue:** T+ from positive conjuncts (§3); orbit control of 2-cards from M3 (§2).

## 7. Trap list

- **Tournaments / digraphs.** `schur2`, `Nm_eq`, `twoCard_common_walkEq` use `A.IsSymm`
  (`ser_symm`, the row/column sums in `alpha_total`, `cc_ww_of_card`). `minor_of_tr` is a
  matrix identity without symmetry; it is not a reconstruction statement. Nothing is claimed
  for digraphs.
- **k-uniform hypergraphs, k ≥ 3.** No adjacency matrix, `del` or resolvent; nothing transfers.
- **Infinite graphs.** Everything is on `Fin n`; traces, total walk counts and `ncard` are finite.
- **n = 2.** `twoCardSchur` at n = 2 forces {p, q} = {x, y} and is trivial. `RigidPair` is
  unsatisfiable at n = 2 (K₂ and 2K₁ have no degree-separated pair) and `RigidTriple` needs
  three vertices. No statement asserts reconstruction.
- **Vacuity.** `RigidPair`, `RigidTriple` are satisfiable (§4). The hypothesis of `twoCardSchur`
  is met non-trivially (K10). `Tplus`, `W3` equal the trusted class bodies by `rfl`.
- **Polarity.** `tplus_of_rigidPair`, `w3_of_rigidTriple` are memberships in checked classes; no
  new side class is proposed. The two `Residual…` Props are not results and one is contradicted
  by evidence.

## 8. Files

- `lean/Recon/Scratch/<R>/r74_tw.lean`; here: `r74_tw.lean.txt`, `compile.log`.
- `klein.py`, `klein.log` (K10); `m3check.py`, `m3check.log`.
- `chain.py` (`half`, `halfz`, `hz`), `chain_hz.log`; `profile_hz.py`, `profile_hz.log`.
- `sanity.py`, `sanity.log`; `residual.py`, `residual.log`, `residual_w6.log`.
- `literal_check.py`, `literal_check.log`.
- Commands (repository root): `PYTHONPATH=tools/search python3 notes/sketches/<R>/r74/tw/chain.py hz 4 8`,
  `… chain.py half 6 full`, `… klein.py 3 400`, `… residual.py`, `… m3check.py`.
- Process note: one shell `ls` of `lean/Recon/Checked/` (file names only) at the start; file
  contents of trusted files were read with the Read tool or `desk.py status`.
