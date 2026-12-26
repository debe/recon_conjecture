# r57 signedspec handoff: the walk-blind signed pair and deck data beyond closed walks

Status words: nothing here is checked.  "Compiles" = local `lake env lean`, exit 0, axioms
`[propext, Classical.choice, Quot.sound]`.  "Script" = one explicit witness.  "Paper" = sketch.

## Verdict: unclear (transport compiled; separation not obtained, exact obstruction typed)

- Quantity A (walk and closed-walk labels of every card, the 2-point walk data): DEAD.  It is not
  a function of the diagonals of powers of `B`, but it is blind whenever the powers are sign-tied
  entrywise; compiled for the Hadamard signature (`hadamard_blind`), script on W2 and W0.
- Quantity B (each card up to fractional isomorphism = colour refinement = tree homomorphism
  counts): tie compiles for all n (`frac_of_iso`), is not a function of walk diagonals (W2), and
  sees `[Q]` on both known walk-blind profiles.  No all-n separation: on W2 every non-fixed card
  has a discrete stable colouring, so there B is the card itself (paper: discrete equitable
  partition makes a fractional isomorphism an isomorphism).  The separation statement
  `NoFracTwinTarget` implies reconstructibility of every integral-H1 graph (compiled conditional),
  so it is no easier than the H1 core.  The reduction it gives is sound and gate-shaped but
  relocates the core; I do not recommend it as progress on its own.
- New necessary condition (paper + script, NOT compiled): the degree-coloured tie, section 3.

## 1. Compiled (file `lean/Recon/Scratch/<R>/r57_signedspec.lean`, namespace `Recon.Scratch.R57SS`)

| name | content |
|---|---|
| `inv_reconstructible Rel hrel` | for ANY relation `Rel n G K v` implied by `card G v ≃g card K v`: the family `∃ τ, H1 G τ ∧ ∀ Q ⊆ E(M), (∀ v, Rel n G (TW G τ Q) v) → Q cut` is `ClassReconstructible`.  Uses checked `found_matching_twist_normal_form` only. |
| `FracRel n G K v` | def: nonnegative rational `X`, zero on row/column `v`, other row and column sums 1, intertwining the adjacency matrices with row/column `v` zeroed; for all decidability data |
| `frac_of_iso` | `Nonempty (card G v ≃g card K v) → FracRel n G K v` (the all-n tie of quantity B) |
| `fc_reconstructible` | `ClassReconstructible FCClass` (`FCClass` = H1 and `FCCond`) |
| `fcCond_iff_no_fracTwin` | `FCCond G τ ↔ ¬ FracTwin G τ` |
| `h1_reconstructible_of_noFracTwin` | `NoFracTwinTarget → ClassReconstructible (fun n G => ∃ τ, H1 G τ)` (conditional) |
| `hadamard_sign_tie` | `(Hq ^ k) i j = eps i j * (Hh ^ k) i j` for all `k`, 8x8 Hadamard signature of `K_{4,4}` and its re-signing on a 4-cycle-odd set |
| `hadamard_diag_tie`, `hadamard_not_switching`, `hadamard_blind` | diagonal tie for all `k`; no `s` with `Hq i j = s i * s j * Hh i j` |
| `frac_card_closed`, `reduction_FC_D`, `reduction_FC_E` | inline child text closed; `S_frac_card → ChildRest_X → S_<leaf X>` for both `__r__r` leaves |

File `r57_signedspec_wdfc.lean` (namespace `Recon.Scratch.R57WF`; round-56 body verbatim plus the
fractional relation): `wf_reconstructible` (family WF: same `Q` has the signed diagonal tie AND
fractionally isomorphic cards ⇒ cut), `wf_of_wd` (`WDCond → WFCond`), `wd_frac_closed`,
`reduction_WF_D`, `reduction_WF_E`.  Statement-only Props (candidates, NOT theorems): `FracTwin`,
`NoFracTwinTarget`, `ColTie4Target`, `ChildRest_*`, `ChildBlind_*`.

Command: `cd lean && lake env lean Recon/Scratch/<R>/<file>.lean`; six files, all exit 0, see
`compile.log`.  Gate tests (mock child statement + gate-shaped L body) compile for D and E, both
options.  `lint.log`, `lint_b.log`: the gate's `lexical_check` (imported read-only, nothing
recorded) accepts all four L candidates; ids 218-229 of 236; statements 1460-22409 of 32000 chars.

## 2. Witnesses and the mandatory metric check

- W2 = decorated Hadamard `K_{4,4}` profile, n = 19 (`hadamard_profile.py 3 0.5 0.5`), graph6
  `R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO`, twist `R?Ku]YiTSqKoh[UkQuBR_ooB?~@eEO`.  **diam G = 2,
  diam Gᶜ = 2** (also for the twist): the metric clauses PASS.  H1 rank 11 = 11 orbits; `Q` not a
  cut; diagonal tie holds (k ≤ 32, and in the literal statement encoding k ≤ 2n); G ≇ twist; 0 of
  19 cards isomorphic.  The other negated leaf clauses were NOT checked: W2 calibrates the family
  `D2 ∧ H1 ∧ ¬WD`, not leaf membership.  W2 is not a counterexample to anything.
- W0 = round-53/54 necklace, n = 21: **diam G = 3**, diam Gᶜ = 2: OUTSIDE the leaf's metric
  clauses; it calibrates only the statement without them.
- Kill test (quantity not a function of closed-walk diagonals): on W2 the diagonal tie holds while
  quantity B differs at 16 of 19 cards (colour refinement round 2; LP infeasible at exactly the
  non-fixed cards, `verify_w2.log`); quantity A agrees on 19 of 19 cards.  Sanity: for a cut `Q`
  all 19 comparisons are equal (cards isomorphic).
- Family level (`fc_membership.log`): W2 has 511 non-zero classes of `Q` modulo cuts, 5 with the
  diagonal tie (so ¬WD), 0 fractional twins (so FC).  W0: 15 classes, 1 tied, 0 twins.  Hence FC
  is not contained in WD (script level).  WD ⊆ FC is NOT claimed: fractional isomorphism of cards
  does not give the closed-walk tie.  The family WF of option B contains both (`wf_of_wd`
  compiled; FC ⊆ WF immediate, not compiled).  `cr_discrete.log`: all 16 non-fixed cards of W2
  are colour-refinement discrete, so on W2 fractional isomorphism of a card IS isomorphism.
  Fractional twins were detected by colour-refinement histograms (literature equivalence,
  UNVERIFIED primary); the LP form of the statement itself was run for the one `Q` only.

## 3. Degree-coloured tie at the twist girth (paper sketch + script; the new structural item)

For a card `C` let `N_C(d_0 … d_m)` = number of walks `u_0 … u_m` in `C` with `deg_C(u_t) = d_t`
(caterpillar homomorphism counts; card invariants, so tied trivially).  Write vertices as
`(j, ±)`, `A((k,t),(j,s)) = ½(Σ_kj + t s B_kj)`, hole `v = (i,+)`, `Q` with no edge at `i`.
The degree filter `[deg_C = d]` is τ-symmetric except at M-neighbours `j` of `i`, where its
antisymmetric part is `½ B_ij θ_d(j)`, `θ_d(j) = [d = d_j − 1] − [d = d_j]`.  Expanding, a term
depends on `Q` only through a `B`-segment between two antisymmetric filters, closed up through
`i`; such a closed walk is `Q`-odd only at length ≥ `l` (twist girth).  At `l = 4`:

  `N_{K−v}(d_0 d_1 d_2) − N_{G−v}(d_0 d_1 d_2) = − Σ_{k ≁_M i, k ≠ i, δ_i(k) = d_1}
     Σ_{(j,j'), ε_kj ε_kj' = −1} B_ij B_jk B_kj' B_j'i θ_{d_0}(j) θ_{d_2}(j')`,
  `δ_i(k) = d_k − [u_i ~ u_k]`.

`coltie_formula.log`: the identity holds at all 8 holes of W2 without a `Q`-edge (56, 0, 40, 40
non-zero degree words at pairs 0, 3, 4, 7).  It is an identity about the twist pair; alignment
turns the left side into 0.  Inverting the `θ` transform gives the tie: **for all `a, b, c`, the
signed count of `Q`-odd 4-cycles `(i, j, k, j')` with `d_j = a`, `d_j' = b`, `δ_i(k) = c` is
zero.**  Round 56's `odd_balance` is the sum over `a, b, c`.  So the twin of a bad cycle through
`i` must have the same degree profile.  General `l` (paper only): words of length `l − 2`, `θ`
filters at the two ends, `[δ_i = c_t]` filters inside (a shortest `Q`-odd cycle is chordless).
The older one-marked-point variant (`degtie_formula.log`) is blind on W2; the three-filter form
is not.  Exact Lean type: `ColTie4Target` (statement compiles; no proof attempted).

## 4. Typed obstruction (answer to question 3)

`FracTwin G τ := ∃ Q ⊆ E(M), (∀ v, FracRel n G (TW G τ Q) v) ∧ ¬ ∃ S, Q = CUTS G τ S`.
`NoFracTwinTarget := ∀ n ≥ 3, ∀ G τ, H1 G τ → ¬ FracTwin G τ` (truth unknown; implies every H1
leaf through `h1_reconstructible_of_noFracTwin`).  Why I could not separate: every finite level
of the hierarchy walks < degree-coloured walks (caterpillars) < trees gives the same shape of
condition, "the bad cycles through `i` cancel inside each colour profile of that level" (worked
out on paper at the first level only, section 3); nothing found forces a profile to be a
singleton.  Closed walks sit outside this hierarchy and are tied separately (round 56).  At the top level (discrete colourings) the condition is card
isomorphism, i.e. the leaf.  First-order obstruction to exclude next: a walk-blind profile whose
twin cycles have equal degree profiles while H1 still holds (H1 must then come from walk counts
of depth ≥ 2, since equal degrees are forced on twins).  None is known; none was searched for.

## 5. Gate-shaped candidates (round-56 style; submission is the coordinator's decision)

- Option A, slug `frac_card` + sibling `r`: `child_frac_card.statement.txt`,
  `child_rest_{D,E}.statement.txt`, `L_candidate_{D,E}.lean.txt`, `R_candidate_{D,E}.lean.txt`.
- Option B, slug `wd_frac` + sibling `r`: `child_wd_frac.statement.txt`,
  `child_blind_{D,E}.statement.txt`, `L_candidate_B_{D,E}.lean.txt`, `R_candidate_B_{D,E}.lean.txt`.
  B's family contains A's and round 56's WD family; its sibling carries one `Q` that is non-cut,
  walk-diagonal tied and fractionally tied on every card.
- The R theorem name `R_<leaf>_r1` is an assumption; confirm with `gate.py next-reduction`.
  Both `__r__r` leaf records exist in the working tree; I ran no gate, desk, git or borg command.
- Assessment: sound, and both known ¬WD profiles leave the residual at family level.  But the
  sibling's hypothesis is a property of `G` (existence of a fractional twin `Q`), while its proof
  must still treat the aligned `Q'` of an arbitrary reconstruction.  Low proof yield.

## 6. Filters

- Sorting rule (transport, not separation): this line has transport for free (card invariants)
  and no separation; round 56 and Engel-Schneider have separation and no transport.  The two do
  not meet: the transported quantities are sums over cycles through the hole, the separating one
  is a single named cycle.
- Tournaments / hypergraphs: every compiled statement is a transport statement plus the checked
  graph-specific normal form; nothing here claims separation, so nothing would carry over wrongly.
  The paper derivation of section 3 uses symmetry of `B`.

## 7. Next fully quantified missing lemma (pick one)

1. `ColTie4Target` (`r57_signedspec.lean`): the degree-coloured tie at twist girth 4, for aligned
   twists.  Possible consumer: a refinement of round 56's `tie_dichotomy` in which twin cycles
   are degree-profile equal.  Whether any leaf clause contradicts that is not examined.
2. `NoFracTwinTarget`: only if a structural reason is found why H1 forbids fractional twins; as
   it stands it restates the leaf at colour-refinement-discrete cards.

Archive: this directory (`*.lean.txt`, `body.lean.txt`, `gen*.py.txt`, scripts, logs,
`literature.md`).  Scripts were run with `python3 -I <script>` from the directory holding
`profile_lib.py`.
