# r57 / cardsign: card-side transport of the sign at a hole on a shortest Q-odd cycle

Status: **sketch + local compiler artifacts.** Nothing is checked, nothing was submitted, no gate,
desk, git or borg messaging was run. `<R>` = the long leaf id of this directory's grandparent.

Verdict: **unclear, leaning dead as an independent route.** Candidate (a) (a lemma forcing a card
map orbitwise on a Q-odd cycle) is *exactly* the cut statement (compiled both ways, §2), so it has
no slack over ML. Candidate (b) (obstruction profile) is delivered as compiled Lean plus three
script-checked calibrations. No gate-shaped candidate.

## 1. Files

| What | Path |
|---|---|
| Lean part 1 (imports `Mathlib`, `Recon.Basic`) | `lean/Recon/Scratch/<R>/r57_cardsign.lean` (archive `r57_cardsign.lean.txt`) |
| Lean part 2 (r56 file + part 1 + tail) | `lean/Recon/Scratch/<R>/r57_cardsign_tie.lean` (archive: `gen.py.txt` + `r57_cardsign_tie_tail.lean.txt` + round-56 `r56_pmplus.lean.txt`) |
| compiler output, sha256 | `compile.log` |
| calibrations | `witness_w3.py/.log`, `witness_w5.py/.log`, `witness_w6.py/.log`, `check_cw.py/.log` |

Compile: `cd lean && borg schedule run --label r57 -- lake env lean Recon/Scratch/<R>/<file>`.
Both files: exit 0, no error, no warning, no `sorry`; every listed theorem prints axioms
`[propext, Classical.choice, Quot.sound]` (`widow_fixed`: `[propext, Quot.sound]`). Wall 7 s / 13 s.

## 2. Compiled statements (proof compilation, not statement-only)

Namespace `Recon.Scratch.R57CardSign` (part 1). Setting: `τ` involutive automorphism of `G`
(no H1 needed), `Q ⊆ E(MG G τ)`, **any** vertex `x`, **any** `f : Recon.card (TW G τ Q) x ≃g Recon.card G x`.

- `OrbAt τ f k` : `f` maps each surviving vertex of the pair `{k, τ k}` into its own τ-orbit.
  `Sw τ f k` : some surviving vertex of the pair is not fixed by `f`.
- `edge_rule` : `(MG G τ).Adj i j → OrbAt τ f i → OrbAt τ f j → (s(i,j) ∈ Q ↔ ¬ (Sw τ f i ↔ Sw τ f j))`.
- `rel_lemma_T` : `∃ S : Finset (Fin n), ∀ i j, M.Adj i j → OrbAt i → OrbAt j → (s(i,j) ∈ Q ↔ ¬ (i ∈ S ↔ j ∈ S))`
  (Lemma T relative to the set of moved names; the hole pair is allowed).
- `local_T` : for a walk `p : M.Walk i j` all of whose vertices satisfy `OrbAt`, the product over
  darts of `if s(d) ∈ Q then -1 else 1` equals `(if Sw i then -1 else 1) * (if Sw j then -1 else 1)`.
- `local_T_closed` : such a closed walk has Q-product `1` (cycle-local Lemma T; t4 §4.2 and
  t2 §5.5 were paper only; r41 `cut_of_orbitwise_card` needed full support).
- `transversal` : a closed walk of Q-product `-1` has a vertex `v` with `¬ OrbAt τ f v`.
- `cut_of_orbAt_all` : `(∀ k, OrbAt τ f k) → ∃ S, Q = CUTS G τ S`. `widow_fixed` : if the hole's
  pair is orbitwise then `f (τ x) = τ x`.

Namespace `Recon.Scratch.R57CardSignTie` (part 2; uses round 56 `signed_tie`, `tie_dichotomy`, `dp`).

- `tw_rep` : the twist is the Q-flip on representatives.
- `walkblind_profile` : `3 ≤ n`, `H1 G τ`, `Q ⊆ E(M)`, `∀ v, Nonempty (card G v ≃g card (TW G τ Q) v)`,
  `Q` not a cut ⊢ there is a **cycle** `p` of `M` with `dp Q p = -1` such that (i) every card map
  at every vertex has a non-orbitwise vertex on `p`; (ii) every `v ∈ p` lies on two Q-odd cycles
  `a`, `b` of length `|p|` with different G-sign, and every card map at every vertex has a
  non-orbitwise vertex on `a` and one on `b`.
- CANDIDATE Props (definitions, not theorems): `CutBlockerOn C` (r40's cut conclusion over a class
  `C`), `CycleOrbitwiseOn C` (candidate (a): for a card-aligned non-cut twist some card map at some
  vertex is orbitwise on a Q-odd closed walk), `SingleCardTieOn C` (H1, full diagonal tie of `Q`,
  ONE agreeing card at a moved vertex ⟹ `Q` is a cut).
- `cutBlockerOn_of_cycleOrbitwise : CycleOrbitwiseOn C → CutBlockerOn C` and
  `cycleOrbitwise_of_cutBlockerOn : CutBlockerOn C → CycleOrbitwiseOn C` (vacuous direction).
  **So (a) ≡ cut statement ≡ leaf (r40): it is ML with no slack.**
- `cutBlockerOn_of_singleCardTie : SingleCardTieOn C → CutBlockerOn C` (tie from `signed_tie`).

Intended consumer: any future forcing lemma only has to produce *one* Q-odd closed walk with
`OrbAt` at its vertices for *one* card map at *one* vertex; `local_T_closed` finishes.

## 3. Kill test (done first)

Every single-card forcing candidate reduces to recorded material:
- "some card map is orbitwise on a Q-odd cycle" = ML (marking_survives, "Where Sitting 2 stops":
  O1 ≡ ML; t4 §8 Q-blind twin ceiling; undeepened_lines threads 13–14; K15–K17, K22). Now compiled
  as an equivalence (§2).
- The twin-cycle structure is not a new ingredient: the tie is automatic for every aligned pair
  (Hagos, compiled `signed_tie`), so it is the same PM+ conclusion t4 §8 already had.
- Walk data of the cards cannot do it (K1, K14, K19); see W3/W5 (`check_cw.log`): at the blind
  hole card the card walk series do not separate τ-orbits.
New in this round, all script-level (one explicit graph each, literal Lean encoding):

| | n | H1 | diam G / Gᶜ | Q non-cut | full diagonal tie | blind non-orbitwise card at the hole | K ≅ G | agreeing same-index cards |
|---|---|---|---|---|---|---|---|---|
| W3 | 11 | yes (rank 6 = 6) | 2 / 2 | yes | **no** (fails at reps 5, 7, 9; holds at the hole pair and rep 3) | yes, the ONLY card map there | no | a, u only |
| W5 | 30 | **no** (rank 9 < 17) | 2 / 2 | yes | yes | yes | no | a, u only |
| W6 | 30 | yes (rank 17 = 17) | 2 / 2 | yes | yes | none | no | none (decks differ) |

Metric clauses (G, Gᶜ connected, both diameters ≤ 2) were checked by script for all three; all
three satisfy them. Membership in the full leaf class (its 17 negated classes) was NOT checked for
any of them; none is a hypomorph pair (n = 11 is covered by McKay's verification, UNVERIFIED here).

What they decide:
- **W3** kills, on H1 graphs inside the metric clauses, every single-card statement that uses only
  data at the hole: hole on a shortest Q-odd cycle (Q-girth 3), twin triangles (0,3,7) sign +1 and
  (0,3,9) sign −1 through the hole pair, all-order tie at the hole pair, pinned map `f(a) = a`.
  This closes the gap flagged in `r55/review.md` ("inside D2H1 no single-card form has been
  refuted"; C1.8 has diam 3). It does NOT kill `SingleCardTieOn`: the tie fails off the hole.
- **W5** kills `SingleCardTieOn` with H1 dropped (same metric clauses). It is outside the class.
- **W6** shows the remainder's G-only hypothesis is satisfiable under H1 + metric clauses: a
  non-cut `Q` with the full tie. So "H1 ∧ metric ⟹ every tie Q is a cut" is false; `signed_tie`
  alone cannot close the remainder and the card maps must enter beyond it. (Round-56 review had
  this as UNVERIFIED.) W6 = W5's signed matching structure with the non-matching blocks re-chosen
  (third of three seeded completions; the tie and the cut test depend only on the kept part).
- Not decided: H1 ∧ metric ∧ full tie ∧ one blind hole card. Three hand designs (Z_9 κ-mechanism)
  gave tie + blind card only with H1 lost; I stopped there to avoid drifting into search.

## 4. Paper remarks (unrefereed, NOT compiled; do not cite as results)

- Apex twist (`Q ⊆ star_M(i)`, hole `u = τ a` in pair `i`): numerically on W3 and W5
  (`check_cw.py`), for `v` off the hole pair the multiset `{W_{K-u}(v), W_{K-u}(τ v)}` equals
  `{W_{G-u}(v), W_{G-u}(τ v)}` exactly when the diagonal tie holds at `rep v`, and
  `W_{K-u}(a) = W_{G-u}(a)` at the widow. Two graphs only; no proof claimed.
- In the κ-mechanism (`f = g ∪ id_a`, `g ∈ Aut(G − P_i)` not commuting with τ) the tie off the
  hole needed negative 4-cycle cancellation; in my designs that cancellation produced an equitable
  partition coarser than the τ-orbits, which is exactly ¬H1 (W5: rank 9 of 17). Whether this is a
  theorem is the open content of `SingleCardTieOn`.

## 5. Filters

- Tournaments (Stockmeyer): `edge_rule` rests on the trichotomy of an unordered τ-invariant block
  between two pairs (empty / complete / one of two matchings, `matching_orbit`) and on τ being an
  involutive automorphism. A tournament has no involutive automorphism at all (a swapped pair
  would reverse its own arc), and an arc block between two pairs has four states, not three.
- 3-uniform hypergraphs (Kocay): there are no pairwise blocks; `MG` and `TW` have no analogue.
- Transport, not separation: `rel_lemma_T` transports `Q` through a given card map; it does not
  produce the orbitwise map. That production step is the unchanged blocker.

## 6. Exact blocker and next obligation

Blocker (unchanged, now with a compiled consumer): ML = `CycleOrbitwiseOn C` for the leaf class
`C`, equivalently `CutBlockerOn C` (r40 `CutBlocker`). `walkblind_profile` is its contrapositive
profile: in a counterexample every card map at every vertex tears a pair on each twin cycle.

Next fully quantified question (the `def` compiles; truth unknown; it implies the leaf; paraphrase below):

```
SingleCardTieOn C :  ∀ n ≥ 3, ∀ G, C n G → ∀ τ, H1 G τ → ∀ Q ⊆ E(MG G τ),
  (∀ k i, ((B^Q)^k) i i = (B^k) i i) → ∀ x, τ x ≠ x →
  Nonempty (card G x ≃g card (TW G τ Q) x) → ∃ S, Q = CUTS G τ S
```
with `C` = metric clauses (or the leaf class). Both extra hypotheses are necessary (W3: tie; W5: H1).
A refutation needs ONE graph with H1 ∧ diam 2/2 ∧ non-cut full-tie `Q` ∧ one agreeing card at a
moved vertex (W6 has the first three, W5 the last three). A proof must use H1 on the symmetric
part against the tie on the antisymmetric part; blockwise the two parts are linked only by
`A⁺ = |B| + 2·(complete blocks)`, and W6 shows that link alone is not enough without the card.
I recommend NOT spending a further round here unless someone has a mechanism for that step: the
line has produced its consumer and calibrations, and no forcing idea.
