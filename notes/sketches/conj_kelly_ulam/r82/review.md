# Round 82 review (rounds 81 marked/dichotomy, 82 holonomy/rung2), independent red team

2026-12-29. **Nothing here or in the reviewed notes is checked.** Own scripts and logs: `review/`.
Compiled here: `core.lean` + `review/normal_form.lean.txt` (exit 0), `OneExt.lean` (exit 0). The other
files were read, not recompiled.

## Verdict
No reviewed Lean theorem is vacuous, circular or misread in substance. No counterexample found to
a stated theorem or to A2. Text defects F1-F4 below; F1 is a wrong inference, the rest are small.

## Flaws
- **F1 (holonomy.md section 6, first bullet; wrong witness).** It says `tournament_three_alive` violates
  `small_group_dead`. That theorem needs 5 <= |V|; the anchor has 3 points, so its hypothesis fails and
  nothing is refuted. The conclusion is right with another witness: Stockmeyer's pair on 5 points (T_2
  plus one vertex): non-isomorphic, all maps in a group of order 4 <= 5, sigma bijective, a defect
  at every hole [review/stock.log].
- **F2 (rung2.md section 3, case 4, unjoined sub-case; step not justified as written).** "Aut X is transitive
  on X - {a}" does not follow: the element carrying {a',x} to {a',y} may exchange the two components.
  Repair: H is vertex-transitive, so Aut X (extended by the identity) moves a to any x in X; then
  {a,a'} ~ {x,a'} lies in O', so S ~ S', contradiction. The proposition stands.
- **F3 (rung2.md section 3, case 2; wrong example).** In the third sub-case all pairs of V - a are one
  orbit, so V - a is a clique or coclique. "Perfect matching plus a point" cannot occur. The
  conclusion K = G up to isomorphism holds.
- **F4 (dichotomy.md section 0/3; evidence missing).** "No case gives G = K" was supported by examples whose
  re-attachments are all isomorphic to G, which cannot show it. Supplied: G = `EC?G`, t = 0, s = 5, tied
  degree at the hole, Kt = Ks not isomorphic to G, one pair for each of (A), (B), (C) [review/cases.log].
  This is for a single pair with the degree tie only: no walk ties, no H1, not all t at once.

## Item by item
1. **core.lean.** `Adm`, `IsIso` say what the note says; `Adm` + sigma bijective is a hypomorphism.
   Hypotheses are satisfiable (constant system; rotations of C5 for `small_group_tame`). `hE` follows from
   `adm_edge_card`. Consequences 1-4 are correct. Both paper steps are now compiled:
   `rev_hol_card` (|Hol| > n) and `rev_hol_orbit` (an orbit of size >= 3 for the relative maps). Lemma
   2.4 of round 14 is not needed: apply `orbits_le_two_dead` to the normal form. (Lemma 2.4 also reads correct.)
2. **TwoGroupDead.** Tournament form false: T_n plus a vertex, n = 1..4 (3, 5, 9, 17 points): non-isomorphic,
   system admitted, sigma bijective, defect everywhere, group order 2, 4, 16, 256. The scan is sound:
   own code, other symmetry reduction, Sylow 2-group on 3..8 points: 0 alive; 8 points: 484 815 744
   triples, 58 all-capable (same 58), 0 alive. Positive control S4, S5: alive. If true it excludes every
   system whose relative maps generate a 2-group. The literal Stockmeyer/Kocay maps are already excluded on
   graphs by `shared_map`; "exact negation of the mechanism" overstates (other groups remain).
   Hill climb for a counterexample with K = G (8, 10, 12, 16 points): best 4, 6, 7, 4 capable holes; at 16
   points only about 28 000 steps per run, so that says little. Truth stays open.
3. **stockmeyer_tame, two_hole.** Faithful. `stF` equals card maps found by search from
   "i -> j iff odd(j-i) = 1 mod 4", n = 1..4; for n = 3, 4 the only non-identity ones. The definition was
   taken from the note and memory, not from Stockmeyer's paper. `stockmeyer_tame` is for one graph X
   (K = X); for pairs with equal edge counts use `two_hole`.
4. **one_extension_no_rung2.** `htie` follows: ties at length 1 (total) or 2 (closed) with pi t = t give
   deg_Kt t = deg_G t (`wm_deg` in the r81 file), and v in S - t plays t in Kt. The Lean link to
   `LinkedNonTame` is unwritten, as the note says. A2 correct after F2; also exhaustively true for
   all graphs on <= 7 vertices; no failure of `SchurianNoRung2` for r = 3, 4 there.
   Section 9 item 4, partly settled: no rung-2 pair at degree level on 3..7 vertices (best 6 of 7).
5. **Coverage.** 36 of 39 (srg(40) no. 12, minus 8 / minus 0) and 12 of 26 ((2,3,4,5)/(3,2,4,5)) both confirmed:
   not isomorphic, equal profile multisets, same covered sets. Own code; the srg list is the author's file.
6. **pairResidual_of_no_det.** Correct as stated; the degree of the second hole comes from two edge counts.
   It shows `PairResidual` adds nothing on a leaf with C11. See F4 for "no case".
