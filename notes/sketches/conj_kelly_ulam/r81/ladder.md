# Round 81, line LADDER: a graph on rung 1, and why the family stops there

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message; no tracked
file edited.** Tags: **[local]** = `lake env lean` exit 0, no `sorry`, no `native_decide`, axioms
`propext, Classical.choice, Quot.sound`, this round, not independently reviewed; **evidence** =
script on explicit graphs; **derived** = my paper argument, unreviewed. 2026-12-29.

## 0. Verdict

- **Rung 1 is occupied [local].** `G24` = (graph 0 of McKay's list of srg(25,12,5,6)) minus its
  vertex 23, on 24 vertices, graph6 ``W}rM\QTeLEuUlQY[I\IgtWfTxCrhEOZo{FfwEew`LXMdayf``, has no
  tame vertex: `g24_not_wholeMoveTame : ¬ R78M.WholeMoveTame G24`, hence
  `not_forall_wholeMoveTame : ¬ ∀ n, 3 ≤ n → ∀ G : SimpleGraph (Fin n), R78M.WholeMoveTame G`.
  The graph, its strong regularity and the fixed vertex are proved by kernel `decide`.
- **General theorem [local].** For every `S : SimpleGraph (Fin (n+1))` with Mathlib's
  `S.IsSRGWith N k l m` and a vertex `v` fixed by every automorphism of `S`, the graph `S − v` has
  no tame vertex (`srg_del_not_tame'`, `srg_del_not_wholeMoveTame`). At every `t` the non-isomorphic
  re-attachment is `S − t` with `v` renamed `t` (the **role swap**).
- **The family stops at rung 1 (derived + evidence).** In `S − v` each vertex has exactly one
  re-attachment with the walk profile, the role swap. Two of them are isomorphic iff the two
  vertices lie in one orbit of `Aut S`, and `Aut S` fixes `v` and keeps `N(v)`, so there are at
  least two classes. Best coverage of one class: 12 of 24 vertices (graphs 0 and 2).
- **No rung-2 graph found.** Rung 2 cannot be reached with one common one-vertex extension (§4,
  derived). No candidate with two extensions was found.
- **What it kills.** "Every graph has a tame vertex" (`∀ G, WholeMoveTame G` = `ApexHagosDet` on
  all graphs) is false. Tameness is a one-card statement; so no one-card walk statement can hold
  on all graphs. The leaf-restricted residual of round 78 (`C n G → WholeMoveTame G`) is **not**
  touched: `G24` is outside both diameter-2 leaves (round-44 evaluator, evidence: it lies in the
  sibling classes P, D, PP, SW, TW, PH). `G24` says nothing about reconstruction.

## 1. Rung 1 at one vertex (derived)

`K` is a **mate** of `G` at `t` if `K = G` off `t` and `K` has the closed-walk and walk numbers of
`G` along a permutation fixing `t` (round 78: `∃ π, π t = t ∧ ApexTies G t π K`). Rung 1 = every
`t` has a mate `K_t ≇ G` = `¬ WholeMoveTame G`.

- **Every re-attachment is a role swap.** Put `S = G + v`, `v` joined to the new trace. Then the
  re-attachment at `t` is `S − t` with `v` renamed `t`, and `G = S − v`. So "one-row switching" =
  "`G` and `K` are the cards at `v` and `t` of one graph `S`".
- **Profile condition in `S`.** With `R_xy` the walk series of `S` and `N_x = Σ_y R_xy`:
  `R^{S−v}_ww = R_ww − R_wv²/R_vv`, `N^{S−v}_w = N_w − R_wv N_v/R_vv` (checked identity `alpha`).
  `S − t` is a mate of `S − v` iff `R_vv = R_tt`, `N_v = N_t` and the multisets
  `{(R_ww, N_w, R_wv)}_w`, `{(R_ww, N_w, R_wt)}_w` agree. Sufficient: a permutation `ρ` with
  `ρ v = t`, `R_{ρw,ρw} = R_ww`, `N_{ρw} = N_w`, `R_{ρw,t} = R_wv` (`swap_ties` [local]).
- **Known switchings.** The role swap is Wang–Qiu–Hu switching in `S` with `C₁ = {v}`, `C₂ = {t}`
  (trivial there: it returns `S`), seen after deleting `v`. Godsil–McKay switching with switching
  set outside `{t}` changes only the row of `t`, keeps the profile at `t`, but the ties off `t`
  are not automatic; I found no case not of the role-swap form (every re-attachment is one).
  Schwenk coalescence (pendant vertex moved between cospectral vertices `u`, `w` of `T`) is the
  role swap in `T` + two pendants; it needs the row condition above, not only `R_uu = R_ww`.
  Literature names from memory, **UNVERIFIED**.
- **At every `t` with one `S`.** If one `S` serves all `t`, then `S` is regular and walk-regular
  and all rows of the series matrix have the same multiset. True when `A_S` lies in a symmetric
  association scheme (strongly regular, distance-regular). Then `S − t ≅ S − v` iff `t ∈ Aut(S)·v`
  (the deleted vertex is the one joined to the low-degree vertices), so rung 1 holds iff `v` is a
  fixed point of `Aut S` — given uniqueness of mates (§3).

## 2. Lean artifact

- Draft: `lean/Recon/Scratch/r81_ladder/ladder.lean` (719 lines, sha256 `0551ffe6924860ed…`).
  Imports `Mathlib` and the checked `…phantom_and_mate__walk_degree_corank_one` (for `ser`, `del`,
  `del_apply`, `Es`, `alpha`, `coeff_ser`, `mul_Es_mul`). Copies of six round-77 scratch lemmas
  (`Ns`, `coeff_Ns`, `ser_symm`, `Es_off`, `schur_entry`, `schur_diag`, `schur_row`).
  `cd lean && lake env lean Recon/Scratch/r81_ladder/ladder.lean` → exit 0, 0 errors, 12 s.
- Linked draft: `lean/Recon/Scratch/r81_ladder/tame_link.lean` (8641 lines, sha256
  `2905fd141bf093bf…`) = round 78's `r78_move.lean` verbatim + the content of `ladder.lean` + the
  link theorems. Same command → exit 0, 0 errors, 37 warnings (inherited and deprecations), 18 s.
- Archives: `ladder/ladder.lean.txt`, `ladder/tame_link_additions.lean.txt`,
  `ladder/logs/{ladder,tame_link}.compile.log`. A false `example` appended to a scratchpad copy is
  reported as an error. Whole proofs compile. Not gate-shaped. Statement-only: the `def`s
  `ApexHagosDet'` (verbatim copy of round 78's, used by `rfl`-level conversion in the link),
  `Srg25Witness`, `swapEmb`, `Jm`, `G24`, `R81W.{M, adjB, J, S}`.

Compiled statements (namespace `R81L`; `A = S.adjMatrix ℤ`, classical decidability):

```lean
theorem swap_ties (A : Matrix ι ι ℤ) (hA : A.IsSymm) (v t : ι) (ρ : Equiv.Perm ι) (hρv : ρ v = t)
    (hd : ∀ w, ser A (ρ w) (ρ w) = ser A w w) (hN : ∀ w, Ns A (ρ w) = Ns A w)
    (hrow : ∀ w, ser A (ρ w) t = ser A w v) (w : ι) (hw : w ≠ v) :
    ser (del A t) (ρ w) (ρ w) = ser (del A v) w w ∧ Ns (del A t) (ρ w) = Ns (del A v) w
lemma srg_pow (A) (k l m : ℤ) (h2 : A * A = k • 1 + l • A + m • (Jm - 1 - A))
    (hJ : Jm * A = k • Jm) (j : ℕ) : ∃ a b c : ℤ, A ^ j = a • 1 + b • A + c • Jm
theorem srg_swap_ties …   -- swap_ties for a strongly regular A and ρ matching adjacency
lemma exists_rho (S) (k : ℤ) (hr : ∀ x, ∑ y, A x y = k) (v t') (hne : t' ≠ v) :
    ∃ ρ : Equiv.Perm (Fin (n+1)), ρ v = t' ∧ ρ t' = v ∧ ∀ w, A (ρ w) t' = A w v
def swapEmb (v : Fin (n+1)) (t a : Fin n) : Fin (n+1) := Equiv.swap v (v.succAbove t) (v.succAbove a)
theorem srg_mate (S) (k l m : ℤ) (h2) (hJ) (hr) (v) (t) (ρ) (hρv) (hρt) (hρ) :
    (∀ a b, a ≠ t → b ≠ t → ((S.comap (swapEmb v t)).Adj a b ↔ (S.comap v.succAbove).Adj a b)) ∧
    ∃ π : Equiv.Perm (Fin n), π t = t ∧ ∀ j w,
      ((S.comap (swapEmb v t)).adjMatrix ℤ ^ j) (π w) (π w) = ((S.comap v.succAbove).adjMatrix ℤ ^ j) w w ∧
      ∑ b, ((S.comap (swapEmb v t)).adjMatrix ℤ ^ j) (π w) b = ∑ b, ((S.comap v.succAbove).adjMatrix ℤ ^ j) w b
theorem srg_no_iso (S) (k : ℤ) (hr) (v) (t) (hfix : ∀ φ : S ≃g S, φ v = v) :
    ¬ Nonempty (S.comap v.succAbove ≃g S.comap (swapEmb v t))
theorem srg_del_not_tame' (S : SimpleGraph (Fin (n+1))) (N k l m : ℕ) (h : S.IsSRGWith N k l m)
    (v : Fin (n+1)) (hfix : ∀ φ : S ≃g S, φ v = v) : ¬ ApexHagosDet' n (S.comap v.succAbove)
-- explicit witness (namespace R81W): adjacency = bit 25 i + j of a literal M; all by `decide`
theorem R81W.S_srg : R81W.S.IsSRGWith 25 12 5 6
theorem R81W.S_fixed (φ : R81W.S ≃g R81W.S) : φ 23 = 23     -- 23 is the only vertex with J = 96
def G24 : SimpleGraph (Fin 24) := R81W.S.comap (Fin.succAbove 23)
theorem g24_not_tame : ¬ ApexHagosDet' 24 G24
-- tame_link.lean only (uses round 78 scratch `tame_iff_apexHagosDet`, `not_wrc_of_not_free`):
theorem srg_del_not_wholeMoveTame (S) (N k l m : ℕ) (h : S.IsSRGWith N k l m) (v) (hfix) :
    ¬ R78M.WholeMoveTame (S.comap v.succAbove)
theorem g24_not_wholeMoveTame : ¬ R78M.WholeMoveTame G24
theorem g24_not_wrc : ¬ R78M.WRC 24 G24 ∧ ¬ R77D.WalkMoveFree G24
theorem not_forall_wholeMoveTame : ¬ ∀ n, 3 ≤ n → ∀ G : SimpleGraph (Fin n), R78M.WholeMoveTame G
```
Helpers: `sum_reindex`, `del_pow_col`, `comap_pow`, `comap_row` (walk numbers of an induced
subgraph on all but one vertex are those of `del A u`), `del_row_sum`, `comap_deg`, `iso_deg`,
`exists_perm_of_fiber`, `exists_perm_of_card`, `card_nbrs_off`, `srg_ser`, `srg_Ns`, `R81W.cn`,
`R81W.J_iso`, `R81W.J_unique`. `srg_no_iso` and `exists_rho` use regularity only.

Vacuity: `srg_del_not_tame'` is non-vacuous only where a strongly regular graph has a fixed
vertex; `R81W` supplies one. On `Fin 1` it is trivially true (no vertex `x : Fin 0`).

## 3. Evidence (scripts in `ladder/`, logs in `ladder/logs/`; explicit graphs, no search)

Data: `ladder/data/sr251256.g6`, `sr261034.g6` from B. McKay's page of strongly regular graphs
(users.cecs.anu.edu.au/~bdm/data/). Two evaluators written separately:
`lad.py` + `srg_run.py` (exact walk profiles to length n, all degree-feasible traces, VF2 and
canonical forms) and `verify2.py` (own graph6 reader, characteristic polynomials of `G − w` and
complements by Faddeev–LeVerrier, own automorphism backtracking; no numpy, networkx or repo tools).

| `S` | `v` | vertex orbits of `Aut S` | mates per `t` | non-isomorphic at | mate classes, coverage |
|---|---|---|---|---|---|
| srg(25,12,5,6) #6 | 0 | 25 fixed points | 1 (role swap) | 24 of 24 | 24 classes, 1 each |
| #12 | 5 | 25 fixed points | 1 | 24 of 24 | 24, 1 each |
| #0 | 23 | 1, 12, 12 | 1 | 24 of 24 | 2 classes, 12 + 12 |
| #5 | 2 | 1,1,2,3,3,3,6,6 | 1 | 24 of 24 | 7: 6,6,3,3,3,2,1 |
| #5 | 0 (not fixed) | same | 1 | 22 of 24 | tame at 2 vertices |
| #1 (Paley) | 0 | 25 | 1 | 0 of 24 | tame everywhere, free nowhere |
| srg(26,10,3,4) #2 | 0 | 26 fixed points | 1 | 25 of 25 | 25, 1 each |
| srg(26,10,3,4) #4 | 18 | 1,1,1,2,3,3,3,6,6 | 1 | 25 of 25 | 8: 6,6,3,3,3,2,1,1 |

- `verify2.py` agrees on #6/v=0, #0/v=23 and srg(26) #2/v=0 (ties at every `t`, no automorphism
  `v → t`).
- 14 of the 15 srg(25,12,5,6) and 8 of the 10 srg(26,10,3,4) have a vertex fixed by `Aut S`
  (canonical forms of the cards; `logs/srg26_orbits.log`).
- Other constructions on #6 (`gen_run.py`): `S − {a,b}`: 6 of 23 vertices have no mate (free), so
  not rung 1. `S` + pendant vertex: only the pendant has mates (24, none isomorphic); the 25 other
  vertices are free. `S` + false or true twin: all 24 old vertices free. One-vertex extensions and
  second deletions lose rung 1.
- `leaf_screen.py` (round-44 leaf evaluator): `G24` is in neither diameter-2 leaf; it fails the
  conjuncts P, D, PP, SW, TW, PH (it lies in those sibling classes), H1 fails (walk rank 2).
- `invariants.py`: in #0 the vertex 23 lies on 16 four-cliques, all others on 12 or 13 (the Lean
  certificate `J_unique` counts ordered triangles in the neighbourhood: 96 at 23 only).

## 4. Rungs 2 and 3 (derived, unreviewed)

- **Mates of `S − v` are unique (strongly regular `S`).** Let `K` be a mate at `t`. `K` has the
  degrees of `G`, so `S' = K + v'` (`v'` joined to the vertices of degree `k − 1`) is `k`-regular.
  From `W_{S'−v'} = W_{S'} − N_{v'}²/R'_{v'v'}` and `W_{S'} = N/(1 − kX)`, `N_{v'} = 1/(1 − kX)`:
  `R'_{v'v'} = R^S_vv`, so `S'` is cospectral with `S`, hence strongly regular with the same
  parameters (regular, connected, three eigenvalues; standard, **UNVERIFIED** citation
  Godsil–Royle Lemma 10.2.1). `S` and `S'` agree off the pairs meeting `{v, t}`. For `w, x` off
  `{v,t}` the number of common neighbours forces `w_t x_t + w_v x_v` to be unchanged; with
  `w_t + w_v` unchanged, the set `Z` of vertices whose two bits are exchanged satisfies: `Z ≠ ∅`
  implies every vertex outside `Z` has equal bits. So `Z = ∅` (`K = G`) or `Z = N(v) Δ N(t)`
  (`K` = role swap). Scripts: one mate at every `t` in all eight runs above.
- **Rung 2 fails for the family.** Mates at `t`, `t'` are `S − t`, `S − t'`; they are isomorphic
  iff `t`, `t'` are in one orbit of `Aut S`. Rung 2 would need `Aut S` to fix `v` and be
  transitive on the other vertices; it keeps `N(v)`, which is neither empty nor everything.
- **One extension never reaches rung 2.** If all `K_t` are role swaps inside one `S = G + v` and
  are isomorphic to one `K ≇ G`: the profile tie at `t` gives `deg_S t = deg_S v`, so `S` is
  regular, so `S − x` determines `(S, x)`, so `Aut S` is transitive on `V ∖ {v}` and fixes `v`:
  contradiction as above. A rung-2 graph needs at least two different one-vertex extensions.
- **Corollary (derived): `S − v` is reconstructible for strongly regular `S`.** A non-isomorphic
  hypomorph is a mate at every `t` (round 78 `whole_move_all` [local]); mates are unique and fall
  in at least two isomorphism classes.
- **What rung 2 is.** `G ≇ K` with pointwise equal profiles such that every card of `G` is a card
  of `K` at a vertex of equal profile: one-sided set reconstruction plus walk ties. Rung 3 adds
  multiplicities. In a family where a card determines (ambient graph, deleted set) up to
  automorphism, rung 2 becomes an orbit statement that contradicts `G ≇ K`. A rung-2 graph needs
  card isomorphisms not induced by automorphisms of a common extension (pseudo-similar pairs of
  2-sets), which is the phenomenon of `notes/open_core.md` round 46.

## 5. Families and where they stop

| Family | Rung | Stops because |
|---|---|---|
| strongly regular `S` minus a fixed vertex | 1 | mates unique; at least two orbits off `v` |
| `S` minus a non-fixed vertex; vertex-transitive `S` minus a vertex (Paley 25, `C19⁵ − v`) | 0 | the role swap is isomorphic to `G` at `t ∈ Aut(S)·v`; never free |
| `S − {a, b}` | 0 | vertices whose relation to `a` and to `b` differs from that of `a, b` have no mate |
| `S` + pendant, + twin | 0 | every old vertex is free (degree forcing) |
| disjoint unions and joins of rung-1 graphs | 1 | same reasons componentwise (derived, not run) |

Smallest rung-1 order known here: 24. No strongly regular graph on fewer than 25 vertices has a
fixed vertex (all are vertex-transitive; from memory, **UNVERIFIED**). Whether a rung-1 graph
exists on at most 13 vertices is open; it would need different extensions `S_t` for different `t`.

## 6. Trap list

- **Tournaments.** `swap_ties` uses `A.IsSymm` (`schur_diag`, `ser_symm`); `srg_no_iso` recovers
  the deleted vertex from degrees, which needs in- and out-degrees. Nothing claimed.
- **Hypergraphs, infinite graphs.** No adjacency matrix / everything on `Fin n`. Nothing claimed.
- **n = 2.** No hypothesis is satisfiable there; `not_forall_wholeMoveTame` uses `n = 24`.
- **Polarity.** Non-tameness is necessary for a counterexample, not sufficient. `G24` is
  reconstructible (§4, and evidence: it is in checked sibling classes by the round-44 evaluator).
- **Fidelity.** `WholeMoveTame` in `tame_link.lean` is round 78's own definition (file included
  verbatim). `G24` is the Lean `comap` of the literal `M`; `check_literal.py` confirms that `M`
  is McKay's graph 0 and that `G24` has the graph6 quoted in §0 (the theorem does not depend on it).

## 7. Next obligations

1. Independent review of `ladder.lean` / `tame_link.lean` (statement fidelity of `ApexHagosDet'`
   against round 73/78, the `comap` encoding of `S − v`, the `decide` witness).
2. Uniqueness of mates, fully quantified, **open in Lean** (derived in §4):
   `∀ n (S : SimpleGraph (Fin (n+1))) (N k l m : ℕ), S.IsSRGWith N k l m → ∀ v t (K : SimpleGraph (Fin n)), (∀ a b, a ≠ t → b ≠ t → (K.Adj a b ↔ (S.comap v.succAbove).Adj a b)) → (∃ π : Equiv.Perm (Fin n), π t = t ∧ ∀ j w, (K.adjMatrix ℤ ^ j) (π w) (π w) = ((S.comap v.succAbove).adjMatrix ℤ ^ j) w w ∧ ∑ b, (K.adjMatrix ℤ ^ j) (π w) b = ∑ b, ((S.comap v.succAbove).adjMatrix ℤ ^ j) w b) → K = S.comap v.succAbove ∨ K = S.comap (swapEmb v t)`.
   Route: traces of `K + v'` from the checked `trace_id` and `sum_id`; strongly regular from
   `tr A²`, `tr A³`, `tr A⁴` by the equality case of Cauchy–Schwarz; then the two-row argument.
   Consumer: `ClassReconstructible` of "strongly regular minus a vertex" (a proposal, needing
   fidelity reviews and human approval), and "tameness is not necessary" in Lean.
3. A leaf member on rung 1, or a reason there is none. `G24` and its family sit in sibling
   classes, so they do not test `C n G → WholeMoveTame G` on a leaf.
4. Rung 2: a profile-tied pair with every card of `G` a card of `K`. Needs two extensions (§4).

## 8. Files

- `lean/Recon/Scratch/r81_ladder/{ladder,tame_link}.lean`
- `notes/sketches/conj_kelly_ulam/r81/ladder/`: `lad.py`, `srg_run.py`, `gen_run.py`,
  `verify2.py`, `invariants.py`, `leaf_screen.py`, `check_literal.py`, `data/`, `logs/`, `ladder.lean.txt`,
  `tame_link_additions.lean.txt`

## Corrections after review (main session, `review_ladder.md`)

- §1: the "iff" holds for regular S only. In general only "if" holds; witness S = `GuEwu?`, v = 6,
  t = 7 (script evidence).
- Item 4 needs n ≥ 3 (K₃ minus a vertex is K₂). It largely repeats round 43, Proposition F; new here
  are the missing parameter conditions and the uniqueness of all mates.
- §0: only statements using one card plus pointwise closed-walk and total-walk numbers, or less, are
  ruled out, not every one-card walk statement.
- Every strongly regular S tested gives S − v inside the checked `level_half_pure` class. Do not open
  a step for it.
