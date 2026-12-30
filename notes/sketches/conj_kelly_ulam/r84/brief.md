# Round 84 brief: attack the twist class [Q] itself

**Target.** The two H1 leaves (D-cyc, E-cyc). Round 41 (local compile): the D leaf is equivalent to
reconstructing D2H1 = {G, Gᶜ connected, both diameters ≤ 2, some integral-H1 involution τ}; the negated
clauses are free. Under H1 the colour-refinement classes are the τ-orbits (paper, Fact W2 of
`notes/literature/fields_menu.md`), G is a signed double cover, and an aligned hypomorph is K = G^Q
(twist the matching blocks by Q). G ≅ K iff Q is a cut. Goal (Lemma ML): Q is a cut.
Exact Lean forms: `CutBlocker`, `CardOrbitwiseOn` (rounds 40–41), consumer `cut_of_orbitwise_card`.

**Lines.** Correction after launch: the inventory (2026-12-05) predates rounds 20–22, which ran GAUSS
(`deep/arf_card_sums/`, four sittings) and MARKING (`deep/marking_survives/`, two sittings). Those rounds
have no round report. GAUSS is stopped. MARKING and TWIN start from the open points of those notebooks.
New lever: neither notebook uses diameter ≤ 2, which the D leaf supplies.

**Rules**
1. Separation is solved, transport is not. An invariant that separates G from G^Q helps only if the deck
   determines it. Say for each quantity why the deck determines it, or how card maps carry it.
2. Budget: Kelly gives counts of patterns on < n vertices. Name where order ≥ n information enters.
3. Restatement check: restrict a global isomorphism to the cards. If your trigger then holds for some
   choice of its existential data, it is equivalent to G ≅ K. Say so and stop that branch.
4. A witness used to kill a line must satisfy H1 and both diameters ≤ 2, or be labelled weaker
   (round 55 lesson). Known graphs for tests: C19^5 − v, CE12 (`KqIUVHqMSxHq`), CE14, W2, W6, hz(4,8), K10.
5. Tournament filter: Stockmeyer pairs already differ on the degree-associated deck (Egrot–Hirsch), so an
   argument that uses the deleted vertex's degree is not refuted by them. Say which step uses it.
6. Lean first: type the first lemma, compile helpers early. Keep [local], [script], [derived] apart.
   No enumeration of small graphs. Scripts about a minute; independent runs in parallel through
   `borg schedule run --label <x> -- <cmd>`.
7. Kills count: a compiled reason why a line cannot work is a good outcome. Do not continue on paper
   past a blocker; type the blocker and stop.
8. No gate, desk, git or borg messages; no edits to tracked files. Read trusted files with the Read tool.
