# r59_prplus: PR-plus = "two cards and the degree sequence determine G"

Status: **sketch-level Lean artifact. Compiles locally; nothing is checked, nothing submitted.**
No `gate.py`, no desk write, no git, no borg. 2026-12-26. `<N>` = this directory's step id (D-noH1).
Leaves: D1 = `<N>__no_pair_rigid`, E1 = its dominating-edge twin, D2 = `…diam2_impure…__h1_cyclic__no_rigid_connected__r__x__rest__r__r__r__r`,
E2 = `…dominating_edge_impure…__h1_cyclic__no_rgd_conn__r__x__rest__r__r__r__r` (all four `frozen`, `reductions` empty).

## Verdict

1. A class PR-plus ⊇ PR compiles as reconstructible, and the inclusion compiles. It is strictly larger
   on a script-checked diam-2/2, no-integral-H1 graph. Gate-shaped candidates exist for all four leaves.
2. All four brief candidates are instances of one scheme, and the scheme has a **tautological top**
   (`PRk_top`, compiled): with every card added the class is `Reconstructible` itself. Closability is
   free at every level; the only content is how much of the deck the class is allowed to use.
3. **Limit (compiled, `uniform_refuter`)**: a hypomorph `H₀ ≇ G` refutes PR-plus (and every `PRk k`)
   uniformly in the pair. So `¬ PR-plus` is derivable inside any proof by contradiction that starts from
   a non-isomorphic hypomorph; the split records a normal form, it does not add information there. This
   holds for `¬ PR` of round 58 as well, and for every G-only reconstructible side class.
4. Calibration: no graph outside PR-plus is known to me. Script: every graph on ≤ 7 vertices is in it.

## The Prop (G-only; `deg v` = `(G.neighborSet v).ncard`)

`H` ranges over graphs on `Fin n` that agree with `G` off `z` (= `G` with `N(z)` replaced: a
*re-wiring* of `z`); `τ` over bijections with `τ z = z` and `deg_H (τ u) = deg_G u` for all `u`.

- target form: `∃ s z, s ≠ z ∧ ∀ H, (∀ a b, a ≠ z → b ≠ z → (H.Adj a b ↔ G.Adj a b)) → ∀ τ : Fin n ≃ Fin n,`
  `τ z = z → (∀ u, (H.neighborSet (τ u)).ncard = (G.neighborSet u).ncard) →`
  `Nonempty (G.induce {s}ᶜ ≃g H.induce {τ s}ᶜ) → Nonempty (G ≃g H)`
- source form: `∃ r z, r ≠ z ∧ ∀ H, … → ∀ τ, … → Nonempty (G.induce {τ.symm r}ᶜ ≃g H.induce {r}ᶜ) → Nonempty (G ≃g H)`
- `PRplus n G` := target ∨ source. Exact one-line text: `aux_prplus.pred.txt` (666 chars as a child).

Reading (compiled, `prplusS_iff_two_cards`): the target form at `(s, z)` is equivalent to "for every
graph `H₀` and every degree-preserving relabelling `σ`, if `G − z ≅ H₀ − σz` and `G − s ≅ H₀ − σs`
then `G ≅ H₀`". So PR-plus says: two cards together with the degree sequence determine `G`.

## The four brief candidates (paper decision, then what compiles)

| # | Candidate | Goes through? | Where |
|---|---|---|---|
| 1 | virtual degree sequence | yes; it is the premise `deg_H (τ u) = deg_G u` (from `deg_T0`) | in PR-plus |
| 2 | several card maps; target and source at once | yes; each further card is one more premise | `PRk k` (k further cards, target set `T`, source set `T'`) |
| 3 | conclusion up to an automorphism | yes, and more: any `G ≅ H` suffices | the conclusion `Nonempty (G ≃g H)` of PR-plus |
| 4 | Kelly counts | yes on paper (any deck-recognizable invariant of `H` may be a premise); needs `kelly_induced_count` | NOT compiled |

Round 58's PR is the special case: conclusion `H = G` on the nose, degrees used only through the
window and the isolated values. Candidate 3 is what makes the new witnesses work (see Calibration).

## Compiled names (`lean/Recon/Scratch/<N>/r59_prplus.lean`, namespace `Recon.Scratch.R59`, 592 lines)

Compile: `cd lean && lake env lean Recon/Scratch/<N>/r59_prplus.lean` → exit 0, 0 errors, 0 warnings, no
`sorry`; 34 `#print axioms` lines, all within `[propext, Classical.choice, Quot.sound]` (`compile.log`).
Imports: Mathlib; checked `L_kelly_edge_count`, `L_kelly_card_edges_add_degree`,
`L_…__pointed_pair_symmetric` (helpers `extE`, `extE_a`, `extE_adj`, `isoOn`, `deg_extE`, `deg_T0`,
`ncard_sum`); the four leaf statement modules (dev file only). All full proofs unless marked.

- `pullCore` (no deck): one filled card map `p` at `z` and any `σ` give `H = p⁻¹(H₀) ≅ H₀` that agrees
  with `G` off `z`, with `τ = p⁻¹∘σ`, `τ z = z`, degrees and cards of `H₀` carried over.
- `pull`: for a hypomorph, `(H, τ)` matching every degree and every card.
- **`prplusS_reconstructible`, `prplusR_reconstructible`, `PRplus_reconstructible :`**
  **`Recon.ClassReconstructible (fun n G => PRplus n G)`**.
- `mainP` (no deck): r58 rigidity at `(z, s, r)` forces a degree-matched re-wiring `H` with
  `H − r ≅ G − s` to equal `G`. **`pr_sub_prplus : PR → PRplus`** (r58 child text verbatim, no
  hypothesis on `n`; also as `pr_sub_prplus' : PRside n G → PRplus n G`).
- `drop_pr : ((X ∧ ¬ PR) ∧ ¬ PRplus) ↔ (X ∧ ¬ PRplus)`; `rest_iff_repl_{D1,E1,D2,E2}`.
- Ladder: `PRk`, **`PRk_reconstructible (k)`**, `PRk_mono`, `PRplus_sub_PRk_one`,
  **`PRk_top : 3 ≤ n → (PRk n n G ↔ Recon.Reconstructible G)`**.
- Anchors: `prplusS_iff_two_cards`; `regular_sub_prplus` (every regular graph is in PR-plus at every
  pair: non-vacuity); `uniform_refuter`; `not_prplus_of_not_reconstructible`.
- `S_pair_plus`, `pair_plus_closed`; `reduction_{D1,E1,D2,E2} : S_pair_plus → ChildRest_t → S_<leaf>`;
  `leaf_t_of_rest`.
- **Statement-only (open candidate Props, NOT theorems):** `ChildRest_{D1,E1,D2,E2}` =
  `Recon.ClassReconstructible (fun n G => (<leaf body, verbatim>) ∧ ¬ <PR-plus>)`; `ChildRepl_t`.

## Gate-shaped candidates (not submitted)

| Leaf | side child | sibling child | id lengths (cap 236) | sibling chars (cap 32000) |
|---|---|---|---|---|
| D1 | `<leaf>__pair_plus` | `<leaf>__no_pair_plus` | 199, 202 | 11781 |
| E1 | `<leaf>__pair_plus` | `<leaf>__no_pair_plus` | 209, 212 | 11809 |
| D2 | `<leaf>__pp` | `<leaf>__r` | 225, 224 | 23427 |
| E2 | `<leaf>__pp` | `<leaf>__r` | 228, 227 | 23455 |

Files per leaf `t`: `L_candidate_t.lean.txt` (7.0–7.3 kB; only `ncard_nbr_iso`, `pullCore`, `pull`, the two
class theorems), `R_candidate_t.lean.txt` (`R_<leaf>_r1`, the `Classical.em` split),
`reduction_draft_t.json.txt` (`"by"` is a placeholder), `child_pair_plus.statement.txt`,
`child_rest_t.statement.txt`. `gen59.py` ran the gate's `FORBIDDEN_RE` and `shape_check` (imported
read-only) on the four L texts: pass. Gate tests `r59_prplus_gate_test_t.lean` (L candidate under a MOCK
statement def with the exact child text): exit 0, standard axioms, 2 naming-linter warnings each.
The R files are compiled only as their inline analogue `reduction_t` (child modules do not exist yet).
The side child has the same Prop on all four leaves; four separate L checks are needed.

Alternative shape (not generated as bundles): since `¬ PR` is redundant next to `¬ PR-plus`
(`rest_iff_repl_t`, compiled), a second reduction of the four *grandparents* into
`{pair_plus, <grandparent body> ∧ ¬ PR-plus}` gives an equivalent sibling that is 1606 chars shorter
(`aux_child_repl_t.statement.txt`). For the H1 grandparents the slug `r` is taken; use another.

## Calibration (scripts are evidence only; `witness.log`)

- **Witness in PR-plus \ PR**: `Gd[ci[` = K₃ □ K₃ minus a vertex (n = 8, m = 14, degrees 3⁴4⁴).
  diam G = 2, diam Gᶜ = 2, no integral-H1 involution, not PR (every one of the 56 ordered pairs has an
  explicit violating `(r, v, f, w)` in target and in source form), PR-plus at all 56 pairs.
  `verify_witness.py` re-checks this with the Lean binders literally (all `H`, all `τ`) and does not
  import the other scripts. Same outcome for Paley(13) minus a vertex (n = 12) and Clebsch minus a
  vertex (n = 15): strongly regular minus a vertex has card automorphisms that move `N(z)`, which
  kills PR, while the twisted re-wirings are isomorphic to `G`.
- **Petersen minus an edge** (`IoCQPOePO`; diam 4, so not C0): not PR, **in PR-plus** (46 target pairs).
- Not a leaf member: the r44 evaluator puts `Gd[ci[` in sibling families N, SW, AB, TW, PH.
- `crosscheck.py`: `calib.prplus` agrees with the literal binders on all 205 graphs with 3 ≤ n ≤ 6.
- `anchor.py 7` (stops at the first graph outside PR-plus): **none on n ≤ 7**. `geng` is not installed,
  so n = 8 was not run. I have no explicit graph outside PR-plus, C0 or not.

## What the sibling gains, and what it does not

`¬ PR-plus`, G-only: for every ordered pair `s ≠ z` there is a re-wiring `H` of `z` with the degree
sequence of `G` (through a `τ` fixing `z`), with `H − τs ≅ G − s`, and **`H ≇ G`** (round 58 only gave
`H ≠ G`, which a card automorphism already produces). Same in source form.

It does not shrink the proposition: by `uniform_refuter` a non-isomorphic hypomorph hands over, for
each `z`, one `(H, τ)` that does this for all `s` and all `r` at once. A proof of a sibling that
argues from a hypothetical hypomorph gets `¬ PR-plus` for free. The clause is useful only to
arguments that work on `G` alone (further G-only classes, membership screens).

## Where the argument is indifferent (sanity)

The class theorem is conditional ("if two cards and the degrees determine G, then G is
reconstructible"), so its analogue without the degree premise holds verbatim for tournaments and hypergraphs; Stockmeyer's and Kocay's
examples are simply outside the analogous class. The graph-specific input is `deg_T0` (degrees from the
deck, needs `3 ≤ n`; K₂ satisfies PR-plus and is not reconstructible). This is one more sign that the
family does not touch the hard core.

## Literature (cite or flag)

Barrus and West, "Degree-associated reconstruction number of graphs", Discrete Math. 310 (2010): `drn`
= least number of degree-associated cards determining G; abstract states `drn = 2` for almost all
graphs (confirmed at abstract level through a secondary listing only; details UNVERIFIED). Ramachandran
introduced `drn` (UNVERIFIED). PR-plus is not `drn ≤ 2`: it uses the whole degree sequence and pins one
card. Harary–Plantholt (1985) and Bollobás (1990) on reconstruction numbers: UNVERIFIED.

## Next obligation (one)

Decide whether the sibling family can be non-empty at all, before spending a reduction on it:
`∃ n, 3 ≤ n ∧ ∃ G : SimpleGraph (Fin n), ¬ PRplus n G` (PRplus as in `aux_prplus.pred.txt`).
Its negation, `∀ n, 3 ≤ n → ∀ G, PRplus n G`, implies `Recon.ReconstructionConjecture` by
`PRplus_reconstructible`, so a witness is expected but none is known here (none on n ≤ 7). A red-team
pass with `calib.prplus` on n = 8, 9 (needs `geng`) or on Bowler–Brown–Fenner type pairs with many common
cards (UNVERIFIED) would settle it. If a reduction is wanted regardless: `check-reduction --dry` on the
four bundles, then the four L checks.
