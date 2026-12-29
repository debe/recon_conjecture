# Round 83, line TWOGROUP: card systems inside a 2-group

Thinker handoff, 2026-12-29. **Nothing here is checked.** Evidence is kept apart:
**[lean]** local `lake env lean` compile, exit 0, no gap marker, axioms `propext`,
`Classical.choice`, `Quot.sound`; **[script]** output of a script in `twogroup/`; **[paper]** my
derivation, unreviewed. Literature novelty of every item: UNVERIFIED (no search this round).
Notation as in `../r82/holonomy.md`: `f z` is the card map of the hole `z`, `σ z = f z z`,
`Adm G K f`, `IsIso G K g`. A hole is *defective* if `f z` is not an isomorphism.

## 0. Outcome

- `TwoGroupDead` is **not settled**. No counterexample was found; no general argument was found.
- Compiled [lean]: eleven statements. Reduction of odd n to n − 1; a counting lemma for a set of
  holes with a common side (`common_side`, `cross_degree`); the structure of an involutive
  relative map (`rel_involution`, `rel_involution_dead`); two holes exchanged by a central
  involution (`central_pair_dead`); the exponent-two case inside one orbit (`exp_two_same_orbit`).
- [paper, from the compiled pieces] An elementary abelian 2-group with at most two orbits of
  size ≥ 2 (and any number of fixed points) has a hole without defect. The general elementary
  abelian case is reduced to a statement about affinely independent translation vectors; open.
- [script] A SAT encoding of "alive system in the automorphism group of a forest of complete
  binary trees" (this group contains every 2-group on n points up to conjugacy when the tree
  sizes are the binary digits of n: the Sylow 2-subgroup of S_n, standard, not formalised): **no alive system for any 2-group on n ≤ 15 points**.
  Elementary abelian groups: none on the tested orbit structures up to 32 points. Tournament
  control: alive (Stockmeyer plus a vertex) at 3, 5, 9, 17 points in the same encoder.
- [script] 16 points: not decided. The transitive case (one tree of 16 leaves) and the case 8 + 8
  time out at 60 s; a 128-cube split of 8 + 8 closed only the 93 cubes that fail bijectivity.
- Item 1 of the brief (what to show per orbit): three natural per-orbit statements are false
  (explicit systems, checked by a second program); the form that does combine is the statement
  for a family of graphs (`TGDFam`), which holds in every SAT test made.

## 1. Lean artefacts

Files (imports `Mathlib` only; definitions are the drafts' own, no fidelity review):
`lean/Recon/Scratch/r83_twogroup/reductions.lean` (299 lines), `relative.lean` (527 lines); copies
`twogroup/*.lean.txt`; output `twogroup/lean_compile.log`. Command, from `lean/`:
`lake env lean Recon/Scratch/r83_twogroup/reductions.lean` and `.../relative.lean`; both exit 0,
linter warnings only. These are **proof compilations**. `relative.lean` copies `two_hole`, the
Kelly section, `adm_inf` and `partner_pair` unchanged from `r82_holonomy/core.lean` (Scratch files
cannot import each other). A copied docstring contains a token the gate forbids; reword before
any submission.

| Theorem | Hypotheses beyond `Adm G K f` | Conclusion | Graph-specific step |
|---|---|---|---|
| `common_side` | W a set of ≥ 2 holes; every `f w`, w ∈ W, maps W onto one W′ and u ∉ W to one u′; σ injective on W | `G.Adj u w ↔ K.Adj u′ (σ w)` for all w ∈ W | none (generic) |
| `cross_degree` | `f w` maps W ∋ w onto W′; u ∉ W | `|N_G(u) ∩ (W − w)| = |N_K(f w u) ∩ (W′ − σ w)|` | none |
| `fixed_point_step` | every card map fixes p; σ injective; 3 ≤ n; `f z` (z ≠ p) has no defect on pairs avoiding p | `IsIso G K (f z)` | none |
| `TGD_congr` | bijection V ≃ W | `TGD V → TGD W` | — |
| `TGD_fixed_point` | `TGD {v // v ≠ p}`; system in a 2-group on V, 3 ≤ |V|, all maps fix p | ∃ z, `IsIso G K (f z)` | — |
| `two_group_odd_step` | 3 ≤ n, n + 1 odd | `TGD (Fin n) → TGD (Fin (n + 1))` | — (Mathlib: a 2-group on an odd set fixes a point) |
| `TGDFam_imp` | — | `TGDFam V → TGD V` | — |
| `rel_involution` | holes w ≠ z; g = (f z)⁻¹ ∘ f w with g² = 1, g w ≠ w, g z ≠ z, g w ≠ z | `G.Adj x u ↔ G.Adj (g x) (g u)` for every pair other than {w, z}, {g w, g z} | symmetry of adjacency on {w, g w}, {z, g z} |
| `rel_involution_dead` | the same, equal edge counts, and `G.Adj w z ↔ G.Adj (g w) (g z)` | `IsIso G K (f w) ∧ IsIso G K (f z)` | `two_hole` |
| `central_pair_dead` | σ bijective, 3 ≤ n; an involution c commuting with every card map, c w ≠ w; the relative map of the holes w, c w is an involution moving w | `IsIso G K (f w) ∧ IsIso G K (f (c w))` | `partner_pair`, `two_hole` |
| `exp_two_same_orbit` | σ bijective, 3 ≤ n; all maps in a subgroup P with a² = 1 for all a ∈ P; c ∈ P, c w ≠ w, `f (c w) w ≠ f w w` | `IsIso G K (f w) ∧ IsIso G K (f (c w))` | via `central_pair_dead` |

Props typed, no proof: `TGD V`, `TwoGroupDead'` (= the r82 Prop; `twoGroupDead_iff` is `Iff.rfl`),
`TGDFam V` (one system for a family of graphs), `ExpTwoDead` (pairwise commuting involutive card
maps on `Fin n`, n ≥ 3).

`TGD (Fin 2)` is false (the edge against the empty graph), so `two_group_odd_step` starts at n = 3;
n = 3 itself is `orbits_le_two_dead` of r82 (a 2-group on 3 points has orbits of size ≤ 2), not
restated here. With that, `TwoGroupDead` is equivalent to its restriction to even n [paper].

## 2. Item 1: what combines over orbits

`adm_inf` splits (G, K) along P-invariant sets of pairs. Three per-orbit strengthenings fail:

| Candidate | Verdict | Witness |
|---|---|---|
| every P-orbit of points contains a hole without defect | false | forest 4 + 2: both points of the 2-orbit defective; forest 4 + 4 + 2 (10 points): one 4-orbit fully defective [script `orb_2_2_1.txt`, checked by `v1_check_system.py`] |
| the largest orbit of any 2-group contains one | false as stated | the same 10-point system (group not Sylow). For the Sylow forests 4+2, 8+2, 8+4 the largest tree always has one [script] |
| the holes of one orbit suffice (partial deck: card maps only for z in an orbit B, σ bijective on B, \|B\| ≥ 3) | false | 12 points, A = 8 leaves, B = 4 leaves, G[A] complete; all four B-holes defective [script `pd_3_2.txt`, checked]. True in the tests with \|A\| ≤ \|B\|: 4+4, 2+4, 1+4, 4+8 |

What is available per invariant set W (a union of orbits), exactly [lean `cross_degree`; the
second line is [paper] from `Adm` and Kelly's degree on the pair set W × (V − W)]:
- for w ∈ W and u ∉ W: `[G(u,w)] − [K(f_w u, σ w)] = d_W(u) − d′_W(f_w u)`, with d_W(u) the number
  of G-neighbours of u in W and d′_W the same in K. So the hole w has no defect towards V − W iff
  f_w carries the function d_W on V − W to d′_W;
- every hole outside W carries d_W to d′_W exactly.

So the pieces combine if one finds an orbit O and w ∈ O with: f_w restricted to O is an
isomorphism G[O] → K[O], and f_w carries d_O to d′_O on V − O. The second condition is about the
action of f_w *outside* its orbit, where f_w is a full isomorphism that varies with w in a coset
of a 2-group of automorphisms. A statement about O alone cannot see it (the partial-deck witness
above). The form that is closed under the splitting is the family form:

```lean
def TGDFam (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (ι : Type) (G K : ι → SimpleGraph V) (P : Subgroup (Equiv.Perm V)), IsPGroup 2 P →
    ∀ f : V → Equiv.Perm V, (∀ z, f z ∈ P) → Function.Bijective (fun z => f z z) →
    (∀ i, Adm (G i) (K i) f) → ∃ z, ∀ i, IsIso (G i) (K i) (f z)
```
`TGDFam V → TGD V` [lean]. The converse is the combination problem. [script] no alive family
system: 8 leaves with 2 and with 3 graphs, 8 + 2 leaves with 2 graphs, 4 and 4 + 2 leaves.
Taking the tree levels as further graphs, `TGDFam` is vertex reconstruction of edge-coloured
complete graphs whose colouring refines a binary tree metric (with card maps of every system).

Quantitative [script `s3_signatures.py`, `s2_defsets8.sh`, `run_s1.sh`], σ bijective, one tree:
- 4 leaves: at most 2 defective holes, never two siblings.
- 8 leaves: at most 4 defective holes (813 defect signatures in normal form). A set of four holes
  can be simultaneously defective iff it has two holes in each half; three holes of one half can
  be defective only if the other half has none.
- 16 leaves: 8 defective holes occur (also a whole quarter); 9 not decided.
- forests: 4 + 4: at most 4 of 8; 8 + 2: 6 of 10 occur.
No law for general depth was extracted from these. "At most half of the holes of a transitive
system are defective" fits depth 2 and 3 and is a candidate statement, not a result.

## 3. Items 2 and 3: structure, and the elementary abelian case

**Involutive relative maps** [lean]. For holes w ≠ z with h = f_z⁻¹ f_w an involution moving both:
h preserves G except possibly on {w, z}, {hw, hz}; if these two pairs agree, both holes are
without defect. So with a defect at every hole, h moves an edge {w, z} to a non-edge {hw, hz} or
back: h is an automorphism of G minus (or plus) one edge that is not an automorphism of G.

**Central involution** [lean]. If c² = 1 commutes with all card maps (in a tree group: the
product of all sibling transpositions) and the relative map of z and cz is an involution moving
z, both are without defect. Otherwise that relative map fixes z, hence σ(cz) = cσ(z), or it is
not an involution. For Stockmeyer's system the relative map of z, z̄ is the identity.

**Elementary abelian P** (every element an involution). [paper; steps 1, 2 are [lean]]
Assume a defect at every hole.
1. Pairs inside the orbit of the hole carry no defect (`partner_pair` with m = m′ = c ∈ P).
   So a transitive elementary abelian system has no defect at all (n ≥ 3).
2. Two holes of one orbit O have card maps that agree on O (`exp_two_same_orbit`; P is regular
   on O). Call the common restriction τ_O.
3. Normal form: replace K by its relabelling under τ = ⊔ τ_O and P by the product Q of its
   orbit restrictions (still elementary abelian, same orbits). Now σ = id and f_w is the
   identity on the orbit of w; write t_w for f_w as an element of ∏_{O′ ≠ O} Q|O′.
4. For x ∈ O and every w ∈ O − x: N_K(x) − O = t_w (N_G(x) − O). The hole x is defective iff
   t_x (N_G(x) − O) ≠ t_w (N_G(x) − O).
5. Hence t_x t_w is not in the stabiliser S_x of N_G(x) − O, while t_w t_w′ ∈ S_x for w, w′ ≠ x:
   **the vectors t_w, w ∈ O, are affinely independent over F₂**, so
   |O| ≤ 1 + Σ_{O′ ≠ O} log₂|O′| for every orbit O.
6. Two orbits of sizes 2^a, 2^b ≥ 2: 2^a ≤ b + 1 and 2^b ≤ a + 1 force a = b = 1, which is
   `orbits_le_two_dead`. Fixed points are removed by `TGD_fixed_point`.

So: elementary abelian with at most two non-trivial orbits is dead. For more orbits the count in
5 does not suffice (three orbits of size 4 pass it). Further [paper]: if w ∈ O has a defect
towards O′, then all but at most two holes z ∈ O′ have f_z = f_w on O, and those z have no defect
towards O; if two holes of O have a defect towards O′, at most one hole of O′ acts on O
differently. I did not close the general count. [script] no alive elementary abelian system on
orbit structures 4², 4³, 4⁴, 4⁵, 8·4, 8·4², 8·4⁴, 8², 8²·4², 8³·4, 8⁴, 16·8 and ten more that also
have orbits of size 2 (lists in `s1_results.log`, `s1_results_rerun.log`, `s1_ea.log`); 16² timed out.

**Not obtained.** P abelian but not elementary (relative maps of order 4 and more:
`rel_involution` does not apply); orbits of size ≤ 4 beyond what the SAT runs cover;
`FreeInvolutionDead`. The checked `kelly_fixed_point_parity` / `_localization` need a common
automorphism of G and K; a 2-group system supplies none (P does not preserve G), and I found no
P-set on which a mod-2 fixed-point count applies. For a P-invariant family of labelled
configurations on fewer than n points the counts in G and K agree [paper, Kelly's argument];
this is the hypothesis restated, not a tool.

## 4. Script evidence

All in `twogroup/`. `s1_sat_forest.py DEPTHS [options]` (pysat, CaDiCaL 1.5.3, from a scratch
virtualenv): variables G, K (normal form f_{z0} = id, so K = G off the star of z0), a portrait
bit per (hole, inner node); clauses for the card condition, a defect at every hole, σ injective.
`run_s1.sh` reruns the batch (60 s cap each, 16 at a time via `borg schedule run`);
`s1_results.log`, `s1_results_rerun.log` (five runs repeated with less load), `s1_ea.log`.

| Run | Result |
|---|---|
| graphs, forests 2+1 (n = 3), 4, 4+1, 4+2, 4+2+1, 8, 8+1, 8+2, 8+2+1, 8+4, 8+4+1, 8+4+2 | UNSAT each (0 to 59 s). n = 15 follows from 14 by `two_group_odd_step` |
| graphs, 4+4, 4+4+4 | UNSAT |
| graphs, 16; 8+8; 4+4+4+4 | no answer in 60 s |
| tournaments, 2+1, 4+1, 8+1, 16+1 | SAT (positive control) |
| tournaments 8+1 with the Kelly degree per pair orbit added, or with `pinned_pair` added | UNSAT: these are the graph-specific steps |
| tournaments 8+1 with `cross_degree` added | SAT: that lemma is generic |
| graphs, 8 leaves, σ not required injective | SAT (the r82 near misses) |
| family of 2 or 3 graphs on 8 leaves; 2 graphs on 8+2 | UNSAT |
| elementary abelian (`--ea`) | section 3 |

Soundness of the encoder: SAT answers are re-verified by `v1_check_system.py`, written
separately, on explicit permutations and edge lists (`v1_examples.log`); UNSAT at 8 leaves agrees
with the two exhaustive C scans of round 82 and its review; the tournament runs show the instance
is satisfiable when the graph-specific counts are absent. Adding the implied lemmas as clauses
(`--deg`, `--pin`, `--xdeg`) does not shorten the graph runs.

`n0_nearmiss.c` (the r82 scan, printing): in all 58 near misses on 8 leaves every hole z ≠ z0 has
its defective maps into **one** target (y = 1 in 50 triples, y = 2 in 8). They are graphs for
which seven cards of G equal one card of K up to P; this is what bijectivity of σ excludes.

## 5. Item 4: a counterexample on 16 points

Not built. Designs tried through the encoder: the full tree group on 16 leaves (time out), the
group of 8 + 8 (time out; `s4_cubes33.sh`: 93 of 128 cubes on the top-level swaps of the first
tree are UNSAT in 0.2 s, exactly those violating bijectivity; the other 35 exceed 60 s each),
elementary abelian groups on 16 to 32 points (UNSAT). The round-82 review's hill climb reached 4
defective holes at 16 points; SAT gives 8 quickly and cannot decide 9. If "at most half" is the
law, a counterexample needs a different group, not a larger tree.

## 6. Filters

- Tournaments: `common_side`, `cross_degree`, `fixed_point_step` hold for them (no symmetry or
  count used) [paper; script for `cross_degree`]. `rel_involution` uses symmetry on the pairs
  {w, hw}, {z, hz}; `rel_involution_dead`, `central_pair_dead`, `exp_two_same_orbit` use
  `two_hole` and `partner_pair`, false for tournaments (r82 anchors). Stockmeyer's T_k plus a
  vertex is found by the encoder at 3, 5, 9, 17 points.
- 3-uniform hypergraphs: all statements here are about a binary relation. Kocay's system shares
  maps between z and z̄ (r81), which for graphs is `shared_map`.
- Restatement: for the constant system of a global isomorphism the triggers of
  `rel_involution_dead`, `central_pair_dead`, `exp_two_same_orbit` are never met (relative maps
  are trivial). They read only the maps and one adjacency bit; none is equivalent to G ≅ K.

## 7. Item 5: consequence for a hypothetical non-reconstructible graph

Let (G, K) be hypomorphic, K ≇ G, n ≥ 3, f any choice of card maps. [lean, plus the compiled
normal form of the r82 review for the word "relative"]
1. If holes w ≠ z have an involutive relative map h = f_z⁻¹ f_w moving both, then G has exactly
   one of the pairs {w, z}, {hw, hz}, and h preserves all other pairs.
2. If an involution c commutes with every card map and moves w, the relative map of w and cw
   fixes w or is not an involution.
3. If the card maps pairwise commute and are involutions, holes of one orbit of the group they
   generate have card maps agreeing on that orbit.
4. If every card map fixes a vertex p, then for z ≠ p the pair {z, p} carries no defect of f_z
   (`common_side` with W = V − p), and the system restricted to V − p decides (`fixed_point_step`);
   a 2-group of card maps on an odd number of vertices reduces to n − 1.
5. If `TwoGroupDead` held: the relative maps never generate a 2-group. Known only for n ≤ 15 at
   script level.

**No leaf conjunct and no H1 fact meets any of these.** The leaves supply an involution τ ∈ Aut G
and walk data; they do not supply an involutive or 2-power relative map, a permutation commuting
with all card maps, or a common fixed vertex. Item 2 with c = τ would need every card map to
commute with τ, which is the trigger of `centraliser_criterion` (r82) and is not available.

## 8. Handoff

- **Target and consumer.** `TwoGroupDead` (r82). Consumer: "the relative maps of a counterexample
  do not generate a 2-group"; no leaf consumes it.
- **Removed.** Odd n; common fixed points; transitive elementary abelian; elementary abelian with
  two orbits [paper]. **Remains.** Everything else, in particular one tree of 16 leaves.
- **Next fully quantified missing statement** (typed in `relative.lean`, no proof):

  ```lean
  def ExpTwoDead : Prop :=
    ∀ n : ℕ, 3 ≤ n → ∀ (G K : SimpleGraph (Fin n)) (f : Fin n → Equiv.Perm (Fin n)),
      (∀ z, f z * f z = 1) → (∀ z w, f z * f w = f w * f z) →
      Function.Bijective (fun z => f z z) → Adm G K f → ∃ z, IsIso G K (f z)
  ```
  Reduced on paper (section 3, steps 1 to 5) to: finite F₂-torsors O_i, a graph G on their union,
  vectors t_w ∈ ∏_{j ≠ i} F₂^{a_j} for w ∈ O_i, such that t_w (G − w) does not depend on w off the
  star of w; then some w has t_w N_G(w) = t_w′ N_G(w) for w′ in its orbit. A builder should first
  formalise steps 3 to 6 for two orbits (ingredients compiled), then attack the count for three.
- **Second open statement**: `TGDFam (Fin 8)` and `TGD (Fin 16)`; only the SAT runs speak to them.
