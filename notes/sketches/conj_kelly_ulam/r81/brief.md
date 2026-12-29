# Round 81 brief: the core from both sides

Read `../r79/brief.md` first (problem, dead list, filters, working rules); all of it applies.
Nothing here is a result. A counterexample is worth exactly as much as a proof.

## The ladder
A hypomorphic pair G, K with K ≇ G on n vertices must climb every rung. Each rung is necessary.
(Throughout: n ≥ 3 and K ≇ G.)
1. **Non-tame everywhere** (r73, r78): for every vertex t some graph K_t agrees with G off t, has G's
   closed-walk and total-walk numbers under a permutation fixing t, and K_t ≇ G. The Lean form is
   ¬`WholeMoveTame` = ¬`ApexHagosDet`. **No graph on this rung is known to us.** C19^5 − v fails
   here: its re-attachments are all isomorphic to it.
2. **One target** (equivalently: every card of G is a card of K at a profile-equal vertex, not necessarily injectively): the K_t can be chosen all isomorphic to one graph K.
3. **Full deck:** the matching t ↦ K_t comes from one bijection (hypomorphism).
In split form (r71, r72): X = G − {u, τu} with neighbourhoods A, B; K = (X; A, ρ⁻¹B), ρ in Aut X;
K ≅ G iff ρ ∈ Stab(A)·Stab(B). Then every vertex-deleted marked graph (X − z; A, B) must match some
(X − z'; A, ρ⁻¹B). This is one graph with two colourings and equal coloured decks (round 36, 38;
Stockmeyer's tournaments do exactly this).

## Extra rules
- Constructions from algebraic families, switching, covers, designs and gadgets; no enumeration of
  small graphs. n ≤ 13 cannot give a counterexample to the conjecture (McKay), but can give a
  graph on rung 1.
- Any script must finish in about a minute; split independent runs and run them in parallel through
  `borg schedule run`. Verify any claimed rung-1 graph with a second, separately written check.
- Report how far up the ladder each family gets and the exact condition that stops it.
- Restatement check: restrict a global isomorphism to the cards. If the trigger then holds
  automatically, it is a restatement.
- Before calling an idea new, grep notes/rounds/14.md, 28.md, 30.md, 36.md, 38.md and
  notes/literature/undeepened_lines.md.
