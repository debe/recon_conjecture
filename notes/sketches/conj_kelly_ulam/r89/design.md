# Round 89, angle DESIGN: which holes must stay uncovered

Ideator handoff, 2026-12-30. **Nothing here is checked.** **[local]** = `lake env lean` exit 0, no gap marker, axioms
`propext, Classical.choice, Quot.sound`, not reviewed; **[script]** = explicit named graphs or groups, one evaluator;
**[derived]** = paper argument, unreviewed. No gate, desk, git or borg action; no tracked file edited.

## 0. Verdict

- **No scheme drives the uncovered holes to zero.** Self-similar versions only move the whole problem to a smaller
  coloured graph (§3).
- **There is a conserved quantity for port schemes** (§1). It is the Nash-Williams / Alon–Caro–Krasikov–Roditty (ACKR)
  overlap law, known since 1989. New here is only its use as a limit on covered holes. The covered ports pay for
  themselves with automorphisms of the uncovered core.
- The reason given in r82 for blow-ups ("the minimum class is never covered") is avoidable: an **empty** class removes it
  (§2) [local]. The core stays uncovered.
- **One candidate worth keeping: `HolExp`** (§4): a defect at every hole needs a group of order at least 2^n. It is false
  for tournaments and implies `TwoGroupDead` [local]. It has **no leaf consumer**.
- Both r88-review filters were applied (§5). They fail on the small schemes. The colour-refinement failure is
  not intrinsic: a 56-vertex scheme passes that filter on all cards and still covers only 4 holes.
- Recommendation: no deep budget for a leaf from this angle.

## 1. The conserved quantity [local]

Port scheme: `V = Z ⊔ W`, core `Z` equal in `G` and `K`, ports `W` independent, card maps at port holes keep `Z` and `W`
apart. Let `A = Aut G[Z]`, and `S`, `T` the sets of port neighbourhoods in `G`, `K`. For `X ⊆ S` let `E(X, T)` be the number
of `g ∈ A` whose overlap `{s ∈ S : gs ∈ T}` is exactly `X`. If every port hole is covered, by a bijection, and `K ≇ G`:

    E(X, S) − E(X, T) = (−1)^{|S∖X|} · |Stab_A(S)|      for every X ⊆ S.

The right side depends on neither `T` nor the card maps. So every `X` of even co-size is realised by some core automorphism,
and `2^{|W|−1} ≤ |Aut G[Z]|`.

File `lean/Recon/Scratch/r89_design/Overlap.lean` (imports `Mathlib` only; archive `design/Overlap.lean.txt`).

| Declaration | Content |
|---|---|
| `overlap_index` | the identity above, for any finite group acting on any type |
| `overlap_bound` | `2 ^ (|S| − 1) * |Stab S| ≤ |A|` (ACKR 1989, Cor. 2.4, one deleted element) |
| `port_bound` | graph form: port neighbourhoods pairwise different in `G` and in `K` ⟹ `G ≅ K` or `2 ^ (|W| − 1) ≤ |Aut G[Z]|` |
| `zero_class_covers` | §2 |

Consequences [derived]:
- With `u = |Z|` uncovered holes, `n − u ≤ 1 + log₂(u!)`. So with twin-free ports the uncovered share is at least about
  `1/log₂ n`. The blow-ups of arXiv:2608.11930 escape only through large twin classes, which H1 forbids (classes ≤ 2).
- ACKR p. 158 already has a vertex application (2-connected bipartite graphs, `|B| ≥ 1 + log₂(|A|!)`, distinct neighbourhoods);
  see `groups_and_harmonic.md` S1. `port_bound` is close to it.

**With edges among the ports.** `PortEdges.lean`, `port_edges_bound` [local]: any graph on `W`, equal edge counts, still gives
`G ≅ K` or `|W| ≤ |Aut G[Z]|` (two holes with the same core map share a card map, then `two_hole`). The exponential law
breaks at one step: the realised subsets of an overlap are then the independent sets of a defect graph, not a full
cube, so inclusion–exclusion no longer isolates one `X`. `PortEdgesExp` (exponential form) is typed, truth unknown.

## 2. The minimum class is not the obstruction [local]

`min_class_not_covered` (r82) assumes `1 ≤ a i`. Take class sizes `(0, 1, 2)` against `(1, 0, 2)` on a core with an automorphism
`N1 → N2 → N3 → N1`: all three port holes are covered by a bijection (`zero_class_covers`). In general the sizes
`(0, 1, …, r−1)` with core group `Alt(r)` cover every port [derived]; this is the Vandermonde determinant being
translation invariant. The price [derived]: full port coverage with `K ≇ G` forces every value `m ≥ 1` among the sizes to
come with `m − 1`, so there are at most `r(r−1)/2` ports. Either a class is lost (r82) or the number of ports is
bounded by the core.

## 3. Self-similar schemes [derived]

Suppose the core holes are covered too, by maps fixing every port. Then `(Z; N_1, …, N_r)` and its image are two
coloured graphs of order `n − |W|` with equal coloured decks and no isomorphism: the full coloured problem, smaller. The
recursion is well-founded, so it ends at a pair with no kept core. A counterexample therefore needs, at some level,
card maps that do not keep any split into core and ports. This agrees with r81 §4 ("a finite minimal seed has no
gadgets") and r80 (`starPin_step`); it is not new.

| Family | Uncovered | Reason |
|---|---|---|
| blow-ups (r82) | minimum class | avoidable by an empty class |
| blow-ups, §2, parity cores | the core | the core pays by the overlap law; its own holes are the coloured problem |
| twists under H1 (r88) | carriers' product, defect vertices, hubs | `carriers_le_half` has the same shape (each covered slot costs symmetries); hubs not explained |
| Stockmeyer, Kocay | none | a pair, or a triple, through two holes is not fixed by a count (r81) |

## 4. The candidate for whole systems

```lean
def HolExp : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (G K : SimpleGraph (Fin n)) (P : Subgroup (Equiv.Perm (Fin n)))
    (f : Fin n → Equiv.Perm (Fin n)), (∀ z, f z ∈ P) → Function.Bijective (fun z => f z z) →
    Adm G K f → (∀ z, ¬ IsIso G K (f z)) → 2 ^ n ≤ Nat.card P
```
- **Mechanism.** §1 with `Z = ∅`: every hole that carries a defect should double the group.
- **Wall.** It uses all n maps (wall 6) and is no restatement: its trigger never holds for the constant system of a global
  isomorphism (wall 3). It is graph-specific (wall 8): Stockmeyer's pair on 5 points has maps in a group of order 4 (r82 review).
- **Nearest record.** `rev_hol_card` (|Hol| > n) and `TwoGroupDead` (r82, r83).
- **Consumer [local].** `twoGroupDead_of_holExp : HolExp → TwoGroupDead` (a 2-group on n points has order below 2^n). No leaf
  conjunct bounds the group of the card maps, so **no leaf consumes it**.
- **The constant.** The bound `2^(n−1)` for all n is equivalent to `2^n`: take disjoint copies of a system [derived].
- **Kill test [script]** `holexp_sat.py`, SAT over (G, K, f) for a named group. No system of order below 2^n was found.

| Result | Groups (order, points) |
|---|---|
| none | S4 on 4+4, 4+4+4, 6, 4+6, 4+3 (24); S4×S4 over S3 on 4+4 (96); S5 on 5+5 and on 10 (120); PSL(2,7) on 8 (168); (S3×S3):2 on 9 (72) |
| timeout | S5 on 5+10; PGL(2,11) on 12; AGL(2,3) on 9 |
| above 2^n | S4 on 4, S5 on 5: a system exists (controls); PGL(2,5) on 6: none; PGL(2,7) on 8: timeout |

The "none" answers have one evaluator and no proof certificate. r83's runs on 2-groups (n ≤ 15) and r82's group scans agree.

- **Next obligation.** `HolExp` itself; a first case is `TwoGroupDead` at n = 16. I have no proof idea: the step that fails is the
  one named at the end of §1.
- **Odds.** `HolExp` true: perhaps 1 in 3. Leaf progress from it: below 1 in 100.

## 5. The two filters of the r88 review [script]

Logs `design/filters.log`, `design/cfi_ports.log`. "CR partner": the multisets of colour-refinement types of the cards are
matched. Patterns: induced counts up to order 5 only (not computed for the last row).

| Scheme | n | covered holes | CR(G) = CR(K) | cards with CR partner | patterns ≤ 5 |
|---|---|---|---|---|---|
| zero class (0,1,2), core with C3 | 14 | 4 (3 ports + 1) | no | 4 | equal |
| A4 selector (0,1,2,3) | 18 | 6 | no | 6 | equal |
| A4 selector (2,3,4,5) (r82) | 26 | 12 | no | 12 | equal |
| parity core, 3 / 4 / 5 ports | 18 / 26 / 38 | 3 / 4 / 5 | no | 3 / 4 / 5 | equal |
| parity core over K4 (CFI type), 4 ports | 56 | 4 | **yes** | **56 of 56** | not computed |

- **Colour refinement: fails on the small schemes, not intrinsic to the mechanism.** In the small cores refinement reads the
  parity from the ports. Over K4 every gadget has three inner edges and it cannot. The 56-vertex pair passes the filter
  completely, and 52 holes stay uncovered. So the filter does not explain the uncovered holes.
- **Pattern counts: failure is intrinsic at the top order only.** Equality of all counts below n is the deck, so it fails as soon as
  one hole is uncovered. A pattern containing the whole core and missing a port has equal counts, so a separating pattern
  contains all ports or misses a core vertex [derived]. Orders 6 and above were not computed.
- **H1 was not imposed on these schemes.** The 56-vertex graph has 6 colour classes, so it is far from H1. None was tested for
  leaf membership. They are not progress toward a counterexample.
- A conflict between blind holes and the filters was looked for and not found for port schemes. For H1 twists it was not examined.

## 6. Files and commands

- `lean/Recon/Scratch/r89_design/{Overlap,PortEdges}.lean`; archives `design/*.lean.txt`. From `lean/`:
  `lake env lean Recon/Scratch/r89_design/<File>.lean`, exit 0, linter and deprecation warnings only. Whole proofs, except the
  `def`s `HolExp`, `PortEdgesExp`, `TwoGroupDead` (statements only). `two_hole` is copied from r81.
- `design/filters.py <path to r82/rung2>`, `design/cfi_ports.py`, `design/holexp_sat.py [seconds]` (needs python-sat; it was
  installed in a scratch virtualenv), logs beside them; `holexp_psl27.log` is one rerun with a 105 s limit. In `filters.log` the
  "of them ports" column is meaningless for the two selector rows (vertices are relabelled there).

Literature: ACKR, J. Combin. Theory Ser. B 47 (1989) 153–161, as digested in `notes/literature/groups_and_harmonic.md` S1.
arXiv:2608.11930 through r82 §5. Novelty of `HolExp`: UNVERIFIED, not searched.


## Correction after review (r90/review.md)
§4: "2^(n-1) is equivalent to 2^n by disjoint copies" is wrong as argued; an untouched copy of G cannot map onto a copy of K.
§2: `zero_class_covers` does not say that the two graphs are non-isomorphic, so "not the obstruction [local]" is too strong.
