# Round 96, line NEARAUT: near-automorphisms, twin gap, Jordan
Status: **nothing checked, nothing proposed; no gate, no desk write, no commit.** 2027-01-02. Tags:
**[local]** = `lake env lean` exit 0, no placeholder, axioms `propext`, `Classical.choice`, `Quot.sound`;
**[paper]** = my argument, unreviewed; **[script]** = explicit graphs, refuter or definition check only;
UNVERIFIED = literature not read beyond the abstract. Not independently reviewed.

## 0. Verdict
- The proposed dichotomy is false as stated and true in a weaker form. True form [local]: with twin gap k
  (any two vertices are told apart by more than k others) an isomorphism between two c-vertex-deleted
  subgraphs either is the restriction of an automorphism or differs from every automorphism at more than
  k − c points (`gap_dichotomy`). There is nothing in between, and "in between" is exactly near-twins.
- First case decided [local]: if every isomorphism between two-vertex-deleted subgraphs extends to an
  automorphism, G is reconstructible (`ext_all_reconstructible`); one ordered pair suffices
  (`strongPair_reconstructible`). Not new in substance: it is round 45 `SYM` plus round 74 `TwoCardDet`
  (`strongPair_twoCardDet` [local]), and by rounds 45 and 74 no leaf member satisfies either hypothesis.
- Second case not closed by any class result: exact twins are already open (`OneTwinClassStatement`,
  round 94; Brignall–Georgiou–Waters); near-twins at distance ≥ 1 have no result at all.
- Jordan-type theorems say nothing [local + paper]: every transposition is a near-automorphism with defect
  set its own support (`presOff_swap`), so the group generated is the symmetric group for every graph; and a
  relative card map of small support already forces near-twins (`rel_support_gap`).
- What remains is the third kind, near-automorphisms far from Aut(G) (pseudo-similar pairs of pairs, rounds
  45–47): CE12, Paley(13) − v, C19^5 − v and paths [script].

## 1. Definitions (G only)
```lean
def PresOff (G) (S : Finset (Fin n)) (ψ : Equiv.Perm (Fin n)) : Prop :=      -- defect set S
  ∀ x y, x ∉ S → y ∉ S → (G.Adj (ψ x) (ψ y) ↔ G.Adj x y)
def IsAut (G) (α) : Prop := ∀ x y, G.Adj (α x) (α y) ↔ G.Adj x y
noncomputable def twinDist (G) (x y) : ℕ := {v | v ≠ x ∧ v ≠ y ∧ ¬ (G.Adj x v ↔ G.Adj y v)}.ncard
def TwinGap (G) (k : ℕ) : Prop := ∀ x y, x ≠ y → k < twinDist G x y
noncomputable def distOff (S) (ψ α) : ℕ := {x | x ∉ S ∧ ψ x ≠ α x}.ncard
def StrongPair (G) (s t) : Prop := ∀ ψ a, a ≠ s → ψ a = t → PresOff G {s, a} ψ → IsAut G ψ
def SemiPair (G) (s t) : Prop := ∀ ψ a, a ≠ s → ψ a = t → PresOff G {s, a} ψ →
    IsAut G ψ ∨ IsAut G (ψ * Equiv.swap s a)
```

`PresOff G S ψ` is an isomorphism G − S → G − ψS written as a permutation; its values on S carry no
information, so for S = {s, a} "ψ extends" means ψ or ψ ∘ (s a) is an automorphism. The relative map
g_t ∘ g_s⁻¹ of a local system (round 95) satisfies `PresOff G {s, g_s t}` and sends g_s t to t (`rel_presOff`,
`rel_data`). Distance is counted off S.

## 2. Lean artifacts [local]
Draft: `lean/Recon/Scratch/r96_nearaut/nearaut.lean` (683 lines; gitignored, archive with the round).
Imports: `Mathlib`, `Recon.Basic`, checked `L_found_intertwining_card_extension` (`fill`, `fillHole`,
`fillBijective`, `cardAdj`), checked `L_kelly_edge_count`. Part 0 (165 lines) is copied from the round 95
draft (`LocalSystem`, `Glues`, `glue`, `DL2G`, `dl2g_reconstructible`, `localSystem_coincidence`).
Command: `cd lean && lake env lean Recon/Scratch/r96_nearaut/nearaut.lean`. Output: nine `#print axioms`
lines, each with the three standard axioms; no error, no warning. Whole proofs compile.

| Name | Statement |
|---|---|
| `near_twins_of_close` | `PresOff G S ψ → IsAut G α → x ∉ S → ψ x ≠ α x →` `x ≠ α⁻¹ψx ∧ twinDist G x (α⁻¹ψx) ≤ S.card + distOff S ψ α` |
| `gap_dichotomy` | `TwinGap G k → PresOff G S ψ → IsAut G α → (∀ x ∉ S, ψ x = α x) ∨ k < S.card + distOff S ψ α` |
| `near_aut_code` | `TwinGap G k → PresOff G S ψ → PresOff G S' ψ' →` agree off `S ∪ ψ⁻¹ψ'S'` `∨ k < S.card + S'.card + N`, N the number of x with `ψ x ≠ ψ' x` |
| `presOff_symm`, `presOff_mul` | inverse has defect set ψS; product ψ'ψ has defect set `S ∪ ψ⁻¹S'` |
| `glues_of_rel_aut` | local system on `univ`, glued graph with as many edges as G, `s ≠ t`, relative map an automorphism ⟹ `Glues` |
| `strongPair_reconstructible` | `3 ≤ n → s ≠ t → StrongPair G s t → Recon.Reconstructible G` |
| `semi_all_reconstructible` | `3 ≤ n → (∀ s t, s ≠ t → SemiPair G s t) → Recon.Reconstructible G` |
| `ext_all_reconstructible` | `3 ≤ n →` every ψ with `PresOff G {s, a} ψ`, `a ≠ s`, agrees off `{s, a}` with an automorphism `→ Reconstructible G` |
| `stable_gap_reconstructible` | `3 ≤ n → TwinGap G (d + 2) →` every such ψ has an automorphism with `distOff {s, a} ψ α ≤ d` `→ Reconstructible G` |
| `rel_support_gap` | `TwinGap G k`, local system with the right edge count that does not glue, `s ≠ t` ⟹ `k < 2 + N`, N the number of y with `g t ((g s).symm y) ≠ y` |
| `strongPair_twoCardDet` | `StrongPair G u v → TwoCardDet G u v` (round 74 definition, copied) |
| `presOff_swap` | `PresOff G {x, y} (Equiv.swap x y)` |

Proof ideas. `gap_dichotomy`: if ψx ≠ αx off S, then x and y = α⁻¹ψx are told apart only by vertices of S
or by vertices where ψ and α differ. `glues_of_rel_aut`: the copy G^{g_s} and the glued graph agree off s
and, by the automorphism, off t; the pair {s, t} is settled by the number of edges (`two_hole`).
`semi_all`: if no relative map is an automorphism, every swapped one is; then all s ≠ t are twins in the
glued graph (`twins_of_semi`), and the glued graph and G are both complete or both empty.

## 3. Task 1: the dichotomy and its failures
- **False form.** "Every defect-2 near-automorphism is close to an automorphism, or G has a large
  homogeneous part." [script `nearaut.py named`] CE12: Aut of order 2, twin gap 3, 126 non-extending maps, all
  at distance 6 to 10 out of 10 points. Paley(13) − v: gap 5, 792 non-extending, all at distance 9 of 10.
  P8: distances 1 to 6 of 6, every value taken. No homogeneous part: the gap is the least twin distance.
- **True form** (`gap_dichotomy`, `near_aut_code`): trichotomy by distance d to Aut(G): d = 0 (extends);
  0 < d, which forces two vertices with twinDist ≤ c + d; and the statement that d ≤ k − c is impossible.
  C19^5 − v shows both non-zero kinds at once [script]: gap 1, distances {1, 2, 4} and {13, …, 16} of 16.
- **Far kind = truncated symmetry** [paper; Godsil–Kocay second-hand, UNVERIFIED]: P_n is a window of the
  infinite path, C19^5 − v a window of C19^5; the far maps are restrictions of automorphisms of the larger
  graph. The bounded-defect near-automorphisms modulo agreement off defect sets form a local group
  (`presOff_mul`, `near_aut_code`); a counterexample is n pairwise distinct elements at defect distance ≤ 2
  from each other under the exact cocycle law. This is the round 77 cocycle in other words: a restatement.
- **Scale mismatch** [paper]: stability, NIP, VC bounds, twin-width contractions and regularity work up to
  εn changes per vertex; hypomorphs differ by one star (fewer than n pairs), below that resolution. Ulam
  stability of almost-homomorphisms does not apply: the cocycle law of card maps is exact, the error sits in
  adjacency. The one matching result is Kun–Thom (arXiv:1901.03963, abstract only, UNVERIFIED): clusters of
  almost-automorphisms of expanders form a group; `gap_dichotomy` is the elementary analogue with the twin
  gap in the role of expansion.

## 4. Task 2: the first case
- d = 0: yes, `ext_all_reconstructible` [local]. With d > 0 and twin gap > d + 2: yes, it reduces to d = 0
  (`stable_gap_reconstructible`). With d > 0 and no gap: **open**. [paper] For Aut(G) trivial it says that all card
  maps agree pairwise off d + 2 points, and the unsolved content is whether two hypomorphs that differ by
  moving few edges at one vertex between near-twins are isomorphic.
- **Where symmetry of adjacency enters:** only in `two_hole` (graphs that agree off one pair and have
  equally many edges are equal; for `strongPair_twoCardDet` the degree of u). For tournaments this step
  fails and so does the theorem: in Stockmeyer's pairs two holes share one card map (round 81 MARKED), so a
  relative map is the identity, yet the pair containing both holes is reversed. Everything else in the file
  uses a binary relation only.
- [script, definition check] `brute.py 6`: the brute-force reading of `StrongPair`/`SemiPair` over all
  permutations agrees with the card-isomorphism enumeration on all 205 graphs with 3 ≤ n ≤ 6. Graphs with a
  strong pair or all pairs semi-strong: 2, 6, 11, 50, 442 of 4, 11, 34, 156, 1044 (n = 3..7, `atlas 7`): the
  hypotheses are not vacuous. No instance against `gap_dichotomy` for n ≤ 7 (encoding check).
- [script] G24 (n = 24, Aut of order 72, gap 11): all 19596 non-identity maps extend; 288 strong pairs. So G24,
  which has no tame vertex (round 81), is in the first case. CE12 has 48 strong pairs; P8, Paley(13) − v,
  C19^5 − v, C13^3 − v and `FCOf?` have none; `F?qb?` has 12. Half-switchings and W20 were not run.

## 5. Task 3: Jordan-type theorems
- Group level: dead. `presOff_swap` puts every transposition among the defect-2 near-automorphisms, so they
  generate Sym(V) for every G. For the group Hol of one system (round 82): Hol ⊇ Alt(V) is compatible with
  G ≅ H (complete graph, arbitrary card maps), so "primitive with an element of small support" (Jordan,
  Babai, Liebeck–Saxl; UNVERIFIED) gives no statement about G.
- Bounded level [local]: a product of j relative card maps is a near-automorphism with defect set of at most
  2j vertices (`presOff_mul`); if it is not the identity off that set, it moves more than k − 2j points, k the
  twin gap (`gap_dichotomy` with α = 1; for j = 1 `rel_support_gap`: the card maps of a counterexample differ
  pairwise at more than k − 2 points, extending round 30 `targetRel_support_ge_three` and round 81
  `shared_map`). Small support therefore forces near-twins and nothing else.

## 6. Restatement and failing-setting checks
- `ext_all`, `semi_all`: proper sufficient conditions, inside round 45 `SYM` (which adds non-regular and
  lands in T+ and W3). `strongPair`: inside `TwoCardDet` [local]. Leaf members have no `TwoCardDet` pair
  (`no_det_of_c11`, round 74, local there, not rerun) and carry unmatched coincidences in every degree class
  (`leaf_unmatched_coincidence`, round 45). **So no statement here reaches a leaf.**
- `gap_dichotomy`, `near_aut_code`, `rel_support_gap`: hold for any binary relation, hence for tournaments;
  they are structure lemmas, not reconstruction results. 3-uniform hypergraphs: the analogue of `two_hole`
  needs one triple, and Kocay's maps are wrong on the triples through both holes (round 81), so it fails.
- Infinite graphs: `two_hole` uses a finite edge count. Odds that this line closes a leaf: below 1 %. It adds
  a vocabulary (defect, distance to Aut, twin gap) and one constraint (card maps form a code of distance
  > k − 2), no new class.

## 7. Next fully quantified missing lemma
First case without the gap (consumer: the dichotomy for every d; d = 0 is `ext_all_reconstructible`):
```lean
∀ d : ℕ, ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ G : SimpleGraph (Fin n),
  (∀ (ψ : Equiv.Perm (Fin n)) (s a : Fin n), a ≠ s → PresOff G {s, a} ψ →
    ∃ α : Equiv.Perm (Fin n), IsAut G α ∧ distOff {s, a} ψ α ≤ d) → Recon.Reconstructible G
```
Statement only; no proof route. Test instance [paper, not a reduction]: H is G with the edge sp replaced by
sq, where `twinDist G p q ≤ 1`; does `Hypomorphic G H` give `G ≃g H`? Equal degree sequences give
deg p = deg q + 1 and no contradiction. If this is out of reach the line stops: the far kind is the wall of
rounds 45–47 and 72–78, and whether leaf members have close or far coincidences is not known.

## 8. Literature
- Brignall, Georgiou, Waters, arXiv:1112.1509: in `options_combinatorial.md` (O1); open there: one interval of
  size 2 with pseudo-similar structure. Kocay 1984, Godsil–Kocay: second-hand. Kun–Thom, arXiv:1901.03963, and
  S. Ivanov, arXiv:2609.00394 (chains of pseudo-similar deletions from a broken orbit): abstracts only.

Scripts (Scratch directory, gitignored): `nearaut.py named | atlas <n> | g6 <graph6> | g6file <file> <i> fixed`,
`brute.py <nmax>`; logs `g24.log`, `atlas7.log`.
