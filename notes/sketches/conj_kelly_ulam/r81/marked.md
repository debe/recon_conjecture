# Round 81, line MARKED: Stockmeyer's mechanism against symmetric adjacency

Thinker handoff, 2026-12-29. **Nothing here is checked.** Three kinds of evidence, kept apart:
**[lean]** local `lake env lean` compile (exit 0, no gap marker, standard axioms); **[script]**
output of a script in `marked/` on named objects or named algebraic families; **[paper]** my
derivation, unreviewed. Literature facts carry their source or UNVERIFIED.

## 0. Outcome

No graph X with two colourings that have equal coloured decks and are inequivalent under Aut X
was found (rung 3 not reached). What was found is the exact reason the Stockmeyer mechanism,
and Kocay's, cannot run on a symmetric binary relation, in a form that compiles:

1. **One card system for both families.** [script, n ≤ 6 and n ≤ 5] Stockmeyer's tournaments
   T_n and Kocay's 3-graphs Γ^n live on {0,1}^n and have *the same* card maps: the hole z is
   served by f_z(x) = x XOR (2^(k+1) − 1), k = number of low bits on which x and z agree.
2. **Each card map serves two holes.** [script; lean for T_n] f_z = f_z̄ as permutations, z̄ the
   antipode (top bit flipped). The whole twist is one relation instance containing both holes:
   the arc z z̄ (reversed), or one triple {z, m, z̄} (sent to a non-triple).
3. **The consumed property.** A relation instance that contains two given points and is not
   pinned by a count. Tournaments: the arc on {z, z̄} has an orientation and the number of arcs
   never changes. 3-graphs: the triples through {z, z̄} form a *set* of third points of fixed
   size, which can be re-attached. Graphs: {z, z̄} carries one bit and the edge count fixes it.
4. **Compiled.** `stockmeyer_tame`: a simple graph on {0,1}^n that admits the system has every
   f_z as an automorphism (no finiteness, no counting). `stockmeyer_no_graph_seed`: two
   colourings of such a graph matched by the f_z are equivalent under Aut X. `two_hole`: for
   finite graphs with equally many edges, any bijection that is a card map at two holes is an
   isomorphism. Anchors: the same system has a defect at every hole for the tournament
   (`tR_two_hole_defect`); `two_hole` fails on an infinite graph (`ray_two_hole`).
5. **Restatement test.** `two_hole` fails it: its trigger holds for every restricted global
   isomorphism, so it characterises G ≅ K. `stockmeyer_tame` passes it, but it is a no-go for
   one card system, with no consumer on the leaves. The value is diagnostic (section 6).

## 1. Stockmeyer: which recursion, which maps

Source: T_n on {1..2^n}, i → j iff odd(j − i) ≡ 1 (mod 4), from Egrot–Hirsch arXiv:2008.01327
as digested in `notes/literature/card_maps_beyond_counts.md` §2.1; recursion T_n = D(T_{n−1}) from
round 36 (`r36_chirality/construction/notebook.md` Claim 5). New here:

- **Tree form** [paper; script S1 for n ≤ 6]. Labels 0..2^n − 1, bit 0 lowest. If i and j
  first differ at bit v, then i → j iff (i_{v+1} xor j_{v+1}) = i_v (bits ≥ n read as 0).
- **Card maps in closed form** [paper; script S1]. f_z(x) = x XOR (2^(k+1) − 1), k = k(x, z) the
  length of the common low-bit prefix (k = n iff x = z, then all n bits flip). It is an
  isomorphism T_n − z → T_n − z′ with z′ = z XOR (2^n − 1), it exchanges odd and even labels,
  and as a permutation it is one 2^n-cycle (a conjugate of the 2-adic odometer; f_0 is
  x ↦ x − 1). For n = 3, 4 the cards are rigid and each card is isomorphic to exactly one other
  card, so these are the only card maps [script S1].
- **Recursion.** f_(b,z)(a, x) = (¬a, f_z(x) if a = b, x if a ≠ b): exchange the two copies,
  recurse once, in the copy of the hole; the other copy moves rigidly. This is `dbl` in the Lean.
- **Defect** [script S1; lean `tR_defect`]. The extended map is wrong on exactly one pair,
  {z, z̄}: that arc is reversed. f_z = f_z̄ [lean `stF_shared`].
- **Where antisymmetry is consumed** [paper; lean]. Two places, one property.
  (a) Base: a two-point tournament has no automorphism exchanging its points; a two-point graph
  has one. (b) Step: the cross relation B between the copies must satisfy B(x, y) = B*(y, f_z x)
  (hole in copy 1) where B* is B read backwards. The move (a, b) → (b, ¬a) on the two leading
  bits is a 4-cycle. For a tournament "backwards" is a negation, two negations around the cycle
  cancel, and B = [a xor next bits] survives. For a graph "backwards" is the identity, so B is
  constant on the cycle. Round 36 Claim 6(c) has this for colour patterns M; `dbl_tame` and
  `dbl_crossRigid` are the general, compiled form.

## 2. Kocay: the same card system

Source read this round: Cooper–Okur arXiv:2312.16152v2, Defs 6–13 (pdftotext of the PDF), which
restate Kocay JCTB 42 (1987) 46–63; Kocay's own proof was **not** read. Γ^n = Σ_{k=2..n} G^n_k
with G^n_k = p_0(G^{n−1}_k) + p_1(G^{n−1}_k) for k < n (p_0(i) = 2i, p_1(i) = 2i − 1) and G^n_n
the lifts mod 8 of the two tight 8-cycles. So [paper, from the definitions]
Γ^n = (Γ^{n−1} on the even labels) + (Γ^{n−1} on the odd labels) + a Z/2^n-invariant cross
part: the same doubling.

- [script S2, n = 3, all 8! bijections tried] Each hole has exactly two card maps
  (Γ − z; L_0) → (Γ − w; L_1): one 8-cycle to w = 9 − z and its composite with the reflection
  i ↦ 9 − i (the only non-trivial automorphism of Γ^3). Neither automorphism maps L_0 to L_1.
- [script S2b, n = 3, 4, 5] With x = label − 1 the prefix flips f_z of section 1 are card maps
  Γ^n − z → Γ^n − z′ and carry L_0 − z to L_1 − z′. The extended map sends all link pairs
  correctly, including those at the hole, and is wrong on **exactly one triple**, which
  contains z and z̄.
- **Consumed property.** Arity 3: with two holes z, z̄ of one map there are 2^n − 2 triples
  containing both; the map may re-attach that set of third points (here: one triple leaves Γ).
  For arity 2 the corresponding object is the single pair {z, z̄}.

## 3. The property, as lemmas about symmetric adjacency

Files: `lean/Recon/Scratch/r81_marked/tower.lean` (463 lines) and `two_hole.lean` (99 lines); archived as
`marked/tower.lean.txt`, `marked/two_hole.lean.txt`. Imports: `Mathlib` only. Command, from
`lean/`: `lake env lean Recon/Scratch/r81_marked/tower.lean` (and `two_hole.lean`); both exit 0,
warnings only (linter, deprecated `if_pos`); output in `marked/lean_compile.log`. `#print axioms`:
`propext`, `Quot.sound` (plus `Classical.choice` for `stockmeyer_no_graph_seed`, `two_hole`,
`ray_two_hole`). These are **proof compilations**, not statement probes. Definitions are the
draft's own and have had no fidelity review. The identifier `Admits` contains a token the gate
forbids; rename before any submission.

Definitions: `Admits X F` := ∀ z u v, u ≠ z → v ≠ z → (X.Adj u v ↔ X.Adj (F z u) (F z v));
`Tame F` := every simple graph admitting F has every F z adjacency-preserving on all pairs;
`dbl F (b, z) (a, x) = (¬a, if a = b then F z x else x)`; `Tow n` = Bool × … × Unit;
`stF n` = n-fold `dbl` of the trivial system; `anti` = flip the deepest bit.

| Theorem | Statement | Uses symmetry? |
|---|---|---|
| `dbl_tame` | `Tame F → CrossRigid F → Tame (dbl F)` | yes: `X.adj_comm` on the cross relation |
| `dbl_crossRigid` | `PointMix F → CrossRigid (dbl F)` | the 4-cycle (a, b) → (b, ¬a) |
| `stockmeyer_tame` | X on `Tow n` admits `stF n` ⟹ ∀ z u v, X.Adj u v ↔ X.Adj (stF n z u) (stF n z v) | via the two above |
| `stockmeyer_no_graph_seed` | X on `Tow (n+1)`, colourings c, c′ with c′(stF z x) = c x off the hole, X admits `stF` ⟹ ∀ z ∃ e : X ≃g X, e = stF z ∧ c′ ∘ e = c | colour at the hole comes from `stF_shared` |
| `tR_tournament`, `tR_admits`, `tR_defect`, `stF_shared`, `tR_two_hole_defect` | the tree-form T_n is a tournament, admits `stF`, every card map is shared with the sibling hole and reverses an arc | anchor: tameness is false without symmetry |
| `two_hole` | finite V, `G.edgeFinset.card = K.edgeFinset.card`, g : V ≃ V a card map at z and at y ≠ z ⟹ g is an isomorphism G → K | edge count pins the pair {z, y} |
| `ray_two_hole` | the shift of ℤ on the ray: card map at −1 and at 0, not an automorphism | anchor: finiteness is needed |

**Filters (r79).** Tournaments: `two_hole` breaks because an arc is not counted (anchor
compiled). 3-graphs: the hyperedges through two points are a set, not a bit (Kocay; script
S2b). Infinite graphs: no edge count (anchor compiled). n = 2: for the edge against the
non-edge the hypothesis `hE` fails; this is the only step that uses n ≥ 3 (through
`kelly_edge_count`, checked on main, not imported here).

**Restatement test.** `two_hole`: restrict a global isomorphism φ to two cards; the trigger
holds with g = φ. So "some bijection serves two holes" ⟺ G ≅ K: a restatement, the same wall
as `iso_iff_comp_one` (r77). It is recorded because it is the one place where symmetric
adjacency enters, and both known counterexample families satisfy its trigger at *every* card.
`stockmeyer_tame`: its hypothesis names concrete maps, and it has no equivalence with G ≅ K;
not a restatement, and not a route either.

**Not vacuous** [paper]: the union of any set of "levels" (pairs first differing at bit v)
admits `stF n`; with c = lowest bit, c′ = its negation the hypotheses of
`stockmeyer_no_graph_seed` hold. These graphs are cographs with the full tree group.

## 4. Supplying the property inside graphs: designs

Language: a *card system* is a family of bijections f_z, one per hole. A graph admits it iff
it is a union of orbits of the pair moves {u, v} → {f_z u, f_z v}, z ∉ {u, v}. Hole z is
*defect-capable* iff some star pair {z, u} is not move-equivalent to its image. Colourings c, c′
matched by the system are constant on the classes of (x, 0) ~ (f_z x, 1). A seed needs: every
hole carries a defect in X, more than one colour class, and no automorphism taking c to c′. A
single hole without defect already gives an isomorphism.

| Design | Cards that match | Failing set / failure | Repair would need |
|---|---|---|---|
| D0 Stockmeyer system on a graph (levels) | all 2^n | none; but every f_z is an automorphism [lean] | a pair with an orientation |
| D1 ports: out_z, in_z, out_i ~ in_j iff i → j in T_n, colours (port, parity) | **0 of 2^(n+1)** [script S3, n = 2, 3, 4] | all. Deleting a port removes half of z; the arc z z̄ is one edge out_z in_z̄, and the T_n card map needs both ports of z gone | a near-automorphism of T_n whose defect lies in the out-star (or in-star) of z alone; cards of T_n are rigid, none exists |
| D2 half graphs / transitive modules | = D1 | the half graph on {z, z̄} is the P_4 in_z, out_z, in_z̄, out_z̄ | as D1 |
| D3 carry circulant (round 36 Claim 7) | 1 [r36 script] | all but the card at the carry | maps rotating residues mod 4 at every vertex |
| D4 affine systems on Z/N: f_z(x) = βz + c + α(x − z) | all | tame: 0 capable holes in all (α, β, c), N = 8, 9, 13, 16, 17, 32 [script S6] | each pair sees N − 2 translates, so X is a circulant with αS = S |
| D5a prefix masks, homogeneous: f_z(x) = x XOR m_k(x,z) | all | tame: 2^3, 2^6, 2^10 systems for n = 2, 3, 4, all with 0 capable holes [script S4]. Reason [paper]: m_n = m_{n−1}, so f_z = f_z̄: `two_hole` | hole-dependent maps |
| D5b prefix masks depending on the top bit of the hole (no shared maps) | all | n = 3: 2048 systems, n = 4: 524 288 systems; **no system with every hole capable**; 98.4 % of the n = 4 systems have no capable hole. Where the capable set was listed (all of n = 3; the 65 536 systems of mode B at n = 4) it is exactly half of the holes, with the defect always at level n − 2 [scripts S5, S5b]; for the rest of n = 4 only "not all" was recorded | the other holes capable too |
| D6 m-ary odometer towers, m = 3, 4, 5 | all | tame for graphs and for tournaments; m = 4 admits no tournament at all [script S7; paper] | — (only m = 2 has the self-paired difference) |
| D7 selector blow-ups (round 36 Claim 8, after Ivanov arXiv:2608.11930) | fraction (r − 3)/r → 1 [r36 paper + script, r = 4] | the selector's own vertices and the three equal classes: the vertices that define the chirality | every vertex healing a sign obstruction |
| D8 Z/2^k voltage covers, matching twists | — [paper] | a twist is stored in every sheet; deleting one vertex of a fibre leaves 2^k − 1 sheets that still read it | deleting a whole fibre |

**Why the gadget route regresses** [paper]. If the orientation of {z, z̄} is carried by a gadget
on extra vertices, the cards at the gadget's own vertices must match too. Either they are
matched inside the gadget, and then the gadget with its attachments is itself a pair with equal
decks and no equivalence, a smaller seed; or they are matched by a global map with its defect
at that gadget vertex, and then the gadget vertices are ordinary holes of a card system and
nothing was gained. A finite minimal seed therefore has no gadgets: level k + 1 cannot repair
level k, it only moves the requirement.

**Whether the doubling recursion can close at a finite level** [lean for the binary tower;
paper + script S7 for m-ary]. In a doubling tower a defect must be born at a level where the
lower system is tame and the cross relation B is not forced constant. `dbl_crossRigid` forces
B constant from the second level on, with only point mixing as hypothesis; at the first level
B is the single pair of a two-point graph. So for graphs the defect is never born. For
tournaments it is born at level 1 (the arc) and survives every step because the 4-cycle
carries two sign changes. For m ≥ 3 the hole lies in neither of two given copies for at least
one shift, the cross relations are invariant under one-sided moves, and the tower is tame for
every relation type.

## 5. Best design, and the structure of the failing set

- By fraction of matching coloured cards: D7, fraction → 1 (round 36; not new).
- By structure: there are two kinds of designs and they fail in opposite ways.
  - *Chiral by construction* (D1, D3, D7): inequivalence is guaranteed, cards fail. The failing
    cards are always those at the vertices that store the chirality.
  - *All cards matched by construction* (D0, D4, D5, D6): cards never fail, chirality does. The
    failing object is a hole whose card map has no defect; one such hole suffices.
- The furthest point reached on the second kind is D5b: half of the holes defect-capable (in
  the one example printed, the holes with top bit 1), the defect a rotation at level n − 2 (z adjacent to exactly one
  vertex of a cousin pair {u, ū}, and the card map exchanges which one). Inside a block of four
  leaves this is a perfect matching against its crossing: the matching twist of the H1 leaves.

## 6. What this says about a hypothetical counterexample

[paper, elementary] Let (G, K, σ, f) be hypomorphic, K ≇ G, n ≥ 3, f̂_z = f_z ∪ {z ↦ σz}.
1. **No shared card map**: f̂_z ≠ f̂_y for z ≠ y, for every choice of the f's (`two_hole`). Both
   known families violate exactly this at every card. More generally f̂_y⁻¹ f̂_z ∉ Aut G (r77).
2. **Minimal defect is a rotation**: f̂_z(N_G(z)) and N_K(σz) have the same size, so they differ
   in at least two vertices. A twist freed by deleting z is stored in at least two pairs through
   z, hence involves two further vertices u, ū, and deleting either of them removes only one of
   the two pairs. In T_n and Γ^n deleting either end of the single carrier removes all of it.
3. **Three-point agreement is not enough either**: if f̂_z and f̂_y differ only by a transposition
   (z w), then z, w are twins in G − y and f̂_z has no defect.
4. For one graph X with two colourings and a tree-structured system (all f̂_z in the automorphism
   group of the binary tree) the number of edges from z to each sibling subtree is preserved, so the deepest pair {z, z̄} never
   carries a defect and the first possible carrier is the four-leaf block at level n − 2.

None of 1–4 is a route: each is a property of the exotic system, and by the restatement test the
triggers are equivalent to G ≅ K. They locate where a construction must differ from Stockmeyer.

## 7. Scripts (all in `marked/`, each under 90 s; S5 mode F ran as 8 parts via `borg schedule run`)

| Script | What | Log |
|---|---|---|
| `s1_stockmeyer_closed_form.py` | tree form, closed-form card maps, defect, cycle type, n ≤ 6 | `s1.log` |
| `s2_kocay_maps.py` | all card maps of Kocay's Γ^3 with links, defects | `s2.log` |
| `s2b_kocay_general.py` | Γ^n for n = 3, 4, 5: prefix flips are the card maps; one wrong triple through z, z̄ | `s2b.log` |
| `s3_port_design.py` | D1 | `s3.log` |
| `s4_prefix_mask_scan.py` | D5a | `s4.log` |
| `s5_zdep_scan.py`, `s5b_capable_structure.py` | D5b; seed test is coded but never triggered (no candidate system) | `s5_*.log`, `s5b_*.log` |
| `s6_affine_scan.py` | D4 | `s6.log` |
| `s7_mary_odometer.py` | D6, ordered and unordered pairs | `s7.log` |
| `s8_tree_families_n2.py` | kill test of the section 8 statement at n = 2: all 384 families of tree automorphisms with z ↦ f_z(z) bijective, all graphs admitting them: none has a defect at every hole | `s8.log` |
| `s9_tree_families_n3_sample.py` | the same at n = 3 on 20 000 random families: every one has 0 capable holes. Generic families are tame because the pair moves merge everything; the sample says nothing about structured families such as D5b | `s9.log` |

`cstruct.py` is the round-36 coloured-isomorphism module, copied unchanged. The scans range
over card systems of a named family and over unions of their own pair orbits; no enumeration of
small graphs. Dowd 2016 (no coloured counterexample on 3–9 vertices; computation not rerun, see
`notes/literature/coloured_reconstruction_r80.md`) predicts no seed at n = 3; the n = 4 scans
are not covered by any published verification, and found none.

## 8. Handoff

- **Target and consumer.** Goal of the brief, second alternative: the exact reason, typed. No
  leaf consumes it. It closes the construction line "transport Stockmeyer / Kocay to graphs"
  for the literal card system, and for any system with a shared card map.
- **Novelty check.** grep of rounds 14, 28, 30, 36, 38, `undeepened_lines.md`, `open_core.md`,
  `fields_menu.md`: "the twist sits in an antipodal pair" is known (`card_maps_beyond_counts.md`
  §2.1, `fields_menu.md` l. 345). The closed form of the maps, the identity of the Stockmeyer
  and Kocay card systems, the shared-hole observation and the compiled tameness theorems are
  not there. Literature novelty: UNVERIFIED (not searched).
- **Next fully quantified missing statement** (not attempted; it is the D5b boundary):
  for every n and every family f̂_z of automorphisms of the rooted binary tree on {0,1}^n with
  z ↦ f̂_z(z) bijective, and every simple graph X on {0,1}^n with
  ∀ z u v, u ≠ z → v ≠ z → (X.Adj u v ↔ X.Adj (f̂_z u) (f̂_z v)): some f̂_z preserves X.Adj on all
  pairs. Typed over `Tow n` it needs a definition of tree automorphism (a portrait); the scan
  D5b is evidence for a 19-bit subfamily at n = 4, S8 is exhaustive at n = 2, S9 is a random
  sample at n = 3; no proof idea beyond the level count
  of section 6 item 4 is at hand. If false, the witness is a tree-structured graph in which
  every vertex has a non-extending card map, which would still need the colour step.
- **Open sub-question from the scan**: why the capable set in D5b is never all of the holes
  (half of them wherever it was listed). A proof would be the first statement of the form "a card system cannot
  have a defect at both ends of a pair" that is not `two_hole`.
