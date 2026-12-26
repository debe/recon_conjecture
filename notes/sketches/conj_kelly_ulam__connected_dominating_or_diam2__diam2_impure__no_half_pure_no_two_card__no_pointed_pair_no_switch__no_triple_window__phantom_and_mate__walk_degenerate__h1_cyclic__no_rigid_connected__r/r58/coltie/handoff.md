# r58 coltie handoff: the degree-coloured tie, its ceiling, and why it is not a new side class

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]`. "Script" = explicit graphs only. "Paper" = sketch. No gate, desk
write, git or borg command was run (one read-only `desk.py status`). `<R>` = this step id. 2026-12-26.

## Verdict: dead as a side class (compiled); two by-products, one of them a typed form of the core

- **Kill (compiled).** Every degree-coloured walk count of a card is an invariant of fractional
  isomorphism of that card (`colwalk_intertwine`, `colWalkRel_of_frac`). So the G-only class built
  from the coloured card tie is INSIDE round 57's family WF: `wf_of_cw : CWCond G τ → WFCond G τ`.
  A child `cw` would be a corollary of the pending `…__r__wf`, and its sibling `P ∧ ¬CW` would be
  logically the parent leaf `P ∧ ¬WF`. **No reduction candidate is offered; none should be made.**
- **Ceiling (compiled, G-only).** Under integral H1 the signed tie for all words of *generator*
  colours (walk-count vectors `w k`, degree-class indicators) at all positions forces a cut:
  `cut_of_gen_tie`; conversely a cut has the tie for every colour word: `gen_tie_of_cut`. So for
  H1 graphs "aligned twist ⟹ cut" is the coloured Hagos tie `ColHagosTarget` (a Prop, not a
  theorem), and `h1_reconstructible_of_colHagos` compiles conditionally.
- **What the cards really transport (paper + script).** Colours that are canonical in the *card*:
  G-degree colours at the two neighbours of the hole on the closed walk, hole-relative colours
  `deg − [· ~ v]` inside. The pure G-degree colour at an inner position is not transported (first
  failure: closed 4-walks, the book term). The ceiling needs exactly the inner positions.

## 1. Files and commands

| What | Path |
|---|---|
| Lean, all parts (898 lines) | `lean/Recon/Scratch/<R>/r58_coltie.lean` = `r58_coltie.lean.txt` |
| Lean, parts 1–3 only, checked imports only | `lean/Recon/Scratch/<R>/r58_coltie_main.lean` = `r58_coltie_main.lean.txt` |
| compiler output, sha256 | `compile.log` |
| script and output | `endcol_w2.py`, `endcol_w2.log` (uses `../../r57/signedspec/profile_lib.py`) |

`cd lean && lake env lean Recon/Scratch/<R>/r58_coltie.lean` → exit 0, 9 `#print axioms` lines.
`r58_coltie.lean` imports the round-57 proof file `L_<leaf D>__wf` (**a local gate submission, not
checked on main**; for `FracRel`, `frac_of_iso`, `WFCond`). `r58_coltie_main.lean` (parts 1–3: ceiling,
vertex form, targets) imports only `L_<R>__x__rest__r__walk_diag` (record: checked); exit 0 as well.

## 2. Compiled statements (namespace `Recon.Scratch.R58CT`; proofs, not statement probes)

`cw M xs` := `M * diag x₁ * M * ⋯ * diag x_m * M` for a colour word `xs = [x₁, …, x_m]`
(`cw M [] = M`; a word of length m gives closed walks of length m + 1 on the diagonal).
`B`, `B^Q`, `MG`, `TW`, `CUTS`, `H1` are verbatim those of the `walk_diag` / `wf` statements.

| name | content |
|---|---|
| `cw_append`, `cw_single` | split at a letter; orbit-indicator letters pick out one sequence: `cw (of c) (l.map single) i j = wt c i (l ++ [j])` |
| `no_bad_of_full_tie` | tie for ALL integer colour words ⟹ no closed sequence of nonzero weight has `q`-weight −1 |
| `tie_extend` | H1; `M`, `N` zero on non-representative columns; tie for generator words ⟹ tie for all words `ys ++ xs`, `ys` arbitrary. H1 is used in its annihilator form on `f u = (cw M ys) i u * (cw M xs) u i − (same for N)`: `f ⊥` generators ⟹ `f` antisymmetric ⟹ `f = 0`, since `f` vanishes off the representatives. No span/duality lemma needed. |
| **`cut_of_gen_tie`** | `H1 G τ`, `w` the walk vectors, `Q ⊆ E(M)`, `∀ xs` with all letters `IsGen G w`, `∀ i`, `cw B^Q xs i i = cw B xs i i` ⊢ `∃ S, Q = CUTS G τ S` |
| `gen_tie_of_cut` | for `Q = CUTS G τ S` the tie holds for every word and every `i` (no H1) |
| `cw_inv`, `sym_cw`, `Bm_cw` | coloured versions of the checked `pow_inv`, `sym_part`, `Bm_pow` for τ-invariant colours |
| `col_signed_of_vertex` | τ-invariant colours: `∀ v, cw A_K xs v v = cw A_G xs v v` ⟹ `∀ i, cw (Bm A_K) xs i i = cw (Bm A_G) xs i i` |
| `gen_inv` | generator colours are τ-invariant |
| **`signed_of_vertex_tw`** | `3 ≤ n`, H1, `Q ⊆ E(M)`, cards of `G` and `TW G τ Q` aligned; for a generator word: vertex tie ⟹ signed tie `cw B^Q xs i i = cw B xs i i` |
| `colHagos_cut` | same hypotheses; vertex tie for all generator words ⟹ `Q` is a cut |
| `h1_reconstructible_of_colHagos` | `ColHagosTarget → ClassReconstructible (fun n G => ∃ τ, H1 G τ)` (conditional) |
| `endCol_of_colHagos` | `ColHagosTarget → EndColTieTarget` |
| **`colwalk_intertwine`** | `A`, `A'` symmetric with zero column `v`; `X ≥ 0`, zero on row/column `v`, other row and column sums 1, `A X = X A'` ⊢ `cardColWalk A v c0 cs cm = cardColWalk A' v c0 cs cm` for every word. Proof: `d = X d'`, `d' = Xᵀ d`, `Σ X_ab (d_a − d'_b)² = 0`, so `X` respects card degrees; then intertwine. |
| `colWalkRel_of_frac`, `colWalkRel_of_iso` | `FracRel n G K v → ColWalkRel n G K v`; hence from isomorphic cards. **This is the all-n coloured tie of the cards, every word, every length.** |
| **`wf_of_cw`** | `CWCond G τ → WFCond G τ` (`CWCond` = `WFCond` with `ColWalkRel` in place of the fractional matrix) |

Statement-only Props (NOT theorems): `ColHagosTarget`, `EndColTieTarget`, `CWCond`, `ColWalkRel`.

Answer to "which input": the coloured tie of a card needs only fractional isomorphism of that one
card (colour refinement). Hagos is not used for it. Passing from card words to closed walks at the
hole additionally uses the checked Hagos tie and `pm_rows` (section 3, paper).

## 3. Paper: what the coloured card tie says about closed walks at the hole (NOT compiled)

Hole `v`, `t = A e_v`, `g` = degree in `G`, `I_a = [g = a]`, `J_a = I_{a+1} − I_a`. For `u ≠ v`
the card-degree filter is `[g_u − t_u = a] = I_a(u) + t_u J_a(u)`: a filter either stays a G-degree
filter or attaches the hole to that vertex. Walks avoiding `v` are expanded by inclusion–exclusion
over visits to `v`; every term in which `v` is attached at most once is a rooted tree count and is
the same for `G` and the twist (rows of `A_K − A_G` are τ-antisymmetric, colours τ-invariant).
- **End colours close up.** With filters only at the two ends of a card walk of length `m`, the
  hole attaches at both ends: a closed walk at `v` of length `m + 2`. With
  `U_L(a) = (A I_a A^{L−1})_vv`, `V_L(a,b) = (A I_a A^{L−2} I_b A)_vv`, `d` = twist minus `G`:
  A: `dN(a,b;1) = dV_3(J_a,J_b)`. B: `Σ_b dN(a,b;2) = −dU_3(J_a)`.
  C: `dN(a,b;2) = dV_4(J_a,J_b) − [g_v=b] dU_3(J_a) − [g_v=a] dU_3(J_b)`.
  D: `Σ_b dN(a,b;3) = −dU_4(J_a) − deg(v) dU_3(J_a) + [g_v=a] dc_3(v)`.
  In general the one-sided count of length `m` contains `−dU_{m+1}` plus products of lower `dU`
  with tied quantities (closed-walk counts by Hagos, walk counts), and the two-sided count contains
  `+dV_{m+2}` plus lower terms: triangular. Telescoping `J → I`. Hence **`EndColTieTarget`**:
  for aligned twists, closed walks `v, x, …, y, v` of every length with `deg x = a`, `deg y = b`
  are tied at every vertex; by `signed_of_vertex_tw` the signed form
  `(B^Q I_a (B^Q)^m I_b B^Q)_ii = (B I_a B^m I_b B)_ii` follows. Round 56's tie is the sum over
  `a, b`. Consequence for `tie_dichotomy`: twin `Q`-odd cycles through `i` can be taken with equal
  degrees at the two neighbours of `i`.
- **Inner colours do not.** A filter at an inner walk vertex `k` contributes `I_c(k) + t_k J_c(k)`;
  the second term is a chord from `k` to the hole (closed 4-walks: two triangles sharing the edge
  `v k`, the "book"). Only the sum is tied, i.e. the colour `g_k − [k ~ v]` of round 57 section 3
  (`δ_i`). Card walks whose inner vertices carry walk-count colours give the same shape (theta
  terms). I found no combination of tree counts of the card that isolates the pure G-colour at an
  inner position; each tree gives one relation for three families of unknowns (4-cycle, book,
  triangle with a depth-2 colour).

`endcol_w2.log` (script): A–D hold at all 19 holes of W2 and at all 14 holes of a second pair T6
(6 pairs, matching graph with triangles, `Q` one edge; on T6 the differences are non-zero, so the
check is not vacuous; **T6 has diam Gᶜ = 3 and H1, it is outside the metric clauses and is used
only to exercise the algebra**). On W2 all four identities read 0 = 0.

## 4. Kill test and the mandatory metric check

- W2 (n = 19, round 57): **diam G = 2, diam Gᶜ = 2** (re-run here), H1 rank 11 = 11 orbits. The
  other negated leaf clauses were not checked. W2 is in WF.
- End-coloured card walk counts (two-sided, lengths 1–9) agree at all 19 holes of W2: the
  G-canonical coloured tie that IS transported is **blind on W2**. Fully coloured 3-letter card
  words (inner letter included) separate 14 of 19 holes, but those are implied by `FracRel`.
- So the transported coloured ties are either blind where the walk diagonal is blind (end colours
  on W2) or already inside WF. CW separates nothing that WF does not; by `wf_of_cw` this holds for
  every graph. No profile in ¬WF is known; I did not construct one and did not search (it needs
  non-discrete colour refinement on every card together with H1; I have no mechanism for that).
- A class with pure G-degree colours at ALL positions would not be inside WF, but its transport
  (card isomorphism ⟹ that tie) is exactly what is missing, so `inv_reconstructible` cannot close
  it; with walk-vector colours added it is the whole H1 core by `cut_of_gen_tie`.

## 5. Gate-shaped candidates

None (see verdict). `ColHagosTarget` as a child would relocate the core: it is equivalent to the cut
statement for H1 graphs (`colHagos_cut` compiled; converse on paper via `gen_tie_of_cut`, `Bm_cw`, `sym_cw`).

## 6. Filters

- Transport, not separation: `cut_of_gen_tie` is pure separation (G-only); `colWalkRel_of_iso` is
  pure transport. They fail to meet at one typed place: inner positions of the colour word.
- Tournaments (Stockmeyer): `labels_of_no_bad` needs `q a b = q b a`, `colwalk_intertwine` uses
  `A = Aᵀ` (steps `h3`, `hdv`), and a tournament has no involutive automorphism, so H1 has no
  instance. 3-uniform hypergraphs (Kocay): no pair blocks, `MG`/`TW` have no analogue.
- Calibration: no non-hypomorphic pair is claimed impossible; W2, T6 serve identities about a twist pair only.

## 7. Exact blocker and next obligation

Blocker (typed): `ColHagosTarget` restricted to words with a generator colour at an inner
position; smallest instance `xs = [deg = a, deg = c, deg = b]` (closed 4-walks at `v`). The cards
give this with `c` read as `deg − [· ~ v]` only.

Next fully quantified missing lemma, if anyone continues (a builder task with a paper proof):

```
EndColTieTarget : ∀ n, 3 ≤ n → ∀ G τ, H1 G τ → ∀ Q, ↑Q ⊆ (MG G τ).edgeSet →
  (∀ v, Nonempty (Recon.card G v ≃g Recon.card (TW G τ Q) v)) → ∀ (m a b : ℕ) (v : Fin n),
  cw ((TW G τ Q).adjMatrix ℤ) ([deg = a] :: (List.replicate m 1 ++ [[deg = b]])) v v
    = cw (G.adjMatrix ℤ) (the same word) v v
```
(exact text in the Lean file). Inputs: `colWalkRel_of_iso` summed over inner letters, the checked
`closed_tie`, `pm_rows`; method: the first-passage expansion of section 3 (the checked
`walk_degree_corank_one` file has the `del`/`tr` machinery). Consumer: `signed_of_vertex_tw`, then
a degree-refined `tie_dichotomy`. **I do not recommend it as an attack on the core**: it is blind
on W2 and holds automatically for the `Q` of the open sibling `P ∧ ¬WF`. The length-3 case
(`m = 0`, coloured triangles) needs no first-passage expansion and is the cheapest instance.
