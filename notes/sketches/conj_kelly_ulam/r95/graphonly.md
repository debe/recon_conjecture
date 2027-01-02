# Round 95, line GRAPHONLY: a theorem about one graph

Status: **nothing checked, nothing proposed; no gate, no desk write, no commit.** 2027-01-02. Tags:
**[local]** = `lake env lean` exit 0, no placeholder, three standard axioms; **[paper]** = my argument,
unreviewed; **[script]** = evidence on explicit graphs, never a result; UNVERIFIED = literature not read.

## 0. Verdict

- The deck can be removed from every statement, verbatim [local]. That changes the language, not the
  problem: the weakest G-only property I can show sufficient is **equivalent** to reconstructibility.
- The G-only properties form one ladder `L2G G T` in the set T of vertices used: more vertices, weaker
  property; T = all is the restatement. P, D, T, T+, U, W3, PC+ certify rungs |T| ≤ 3; walk classes use all.
- No inductive strengthening found: after deleting a class that every card map keeps, the statement
  about the rest is false at small order (§5). First blocker: a triple T with `DL2G G T` outside the
  checked classes (§6), i.e. control of all isomorphisms between two-vertex-deleted subgraphs.

## 1. The common form

A hypomorph H of G, relabelled so that card x of H matches card x of G, is the same thing as a family
of relabellings g_x of G (g_x fixes x; g_x is the inverse card map) that agree on overlaps:

```lean
def LocalSystem (G : SimpleGraph (Fin n)) (T : Set (Fin n)) (g : Fin n → Equiv.Perm (Fin n)) : Prop :=
  (∀ t ∈ T, g t t = t) ∧
  ∀ s ∈ T, ∀ t ∈ T, ∀ x y : Fin n, x ≠ s → x ≠ t → y ≠ s → y ≠ t →
    (G.Adj (g s x) (g s y) ↔ G.Adj (g t x) (g t y))
def Glues (G) (T) (g) : Prop := ∃ h : Equiv.Perm (Fin n), ∀ t ∈ T, ∀ x y : Fin n, x ≠ t → y ≠ t →
    (G.Adj (h x) (h y) ↔ G.Adj (g t x) (g t y))
def L2G (G) (T) : Prop := ∀ g, LocalSystem G T g → Glues G T g
def Covers (T : Set (Fin n)) : Prop := ∀ x y : Fin n, ∃ t ∈ T, t ≠ x ∧ t ≠ y     -- three elements suffice
def DL2G (G) (T) : Prop := ∀ g, LocalSystem G T g →
    (glue G T g).edgeSet.ncard = G.edgeSet.ncard → Glues G T g
```

`glue G T g` is the graph x ~ y :⇔ ∃ t ∈ T, t ∉ {x, y}, g_t x ~ g_t y, built from G alone. What the deck
does not identify enters in one place: cards are unlabelled and not matched to each other, so the g_t
are arbitrary permutations and nothing relates g_s to g_t beyond the overlap condition.

Where the known conditions sit (all G-only already): two cards plus degrees (`TwoCardDet`, rounds 72–74)
fails on every leaf member (`no_det_of_c11`, local compile there); P, D, T, T+, U, PC+, W3 (checked) are
certificates from two or three cards plus Kelly counts; three cards are `L2G G T`, with the number of
edges `DL2G G T`; all cards are `reconstructible_iff_cocycle` (round 77) and the equivalence below.

## 2. Lean artifacts [local]

Draft: `lean/Recon/Scratch/r95_graphonly/graphonly.lean` (342 lines; gitignored, archive with the round).
Imports: `Mathlib`, `Recon.Basic`, checked `L_found_intertwining_card_extension` (`fill`, `fillHole`,
`fillBijective`, `cardAdj`), checked `L_kelly_edge_count`. Command:
`cd lean && lake env lean Recon/Scratch/r95_graphonly/graphonly.lean`. Output: seven `#print axioms`
lines, each within the three standard axioms; no error, no warning. Whole proofs compile.

| Name | Statement |
|---|---|
| `l2g_reconstructible` | `Covers T → L2G G T → Recon.Reconstructible G` |
| `l2g_mono` | `Covers T → T ⊆ T' → L2G G T → L2G G T'` |
| `reconstructible_iff_l2g_univ` | `3 ≤ n → (Recon.Reconstructible G ↔ L2G G Set.univ)` |
| `conjecture_iff_l2g` | `Recon.ReconstructionConjecture ↔ ∀ n, 3 ≤ n → ∀ G : SimpleGraph (Fin n), L2G G Set.univ` |
| `dl2g_reconstructible` | `3 ≤ n → Covers T → DL2G G T → Recon.Reconstructible G` (uses `kelly_edge_count`) |
| `localSystem_coincidence` | for s, t ∈ T, g_t ∘ g_s⁻¹ is an isomorphism G − {s, g_s t} → G − {g_t s, t} |
| `rigid_l2g` | `(∀ s ∈ T, ∀ t ∈ T, s ≠ t → RigidPair G s t) → L2G G T` |
| `structureTarget_consumer` | `3 ≤ n0 → ClassReconstructible C → StructureTarget C k n0 → ∀ n ≥ n0, ∀ G, Reconstructible G` |

`RigidPair G s t`: every permutation ψ with ψ a = t, a ≠ s, that preserves adjacency off {s, a} is the
identity off {s, a}. With `Covers T` it gives `rigid_reconstructible`, the three-vertex form of the
Müller/Bollobás condition (attribution UNVERIFIED): the consumer test for the ladder, no new class.

## 3. The weakest sufficient property

`L2G G Set.univ`: every family of relabellings of G that agree on overlaps comes from one relabelling.
Sufficient, and **a restatement** (both directions compiled). Each member with T a proper subset says
"the cards at T, placed, determine G" and is not known to follow from the conjecture. So there is no
weakest non-restatement property; the choice is how many cards one must control.

One-graph variant [paper]: in a graph X, if X − p and X − q are hypomorphic then X − p ≅ X − q (amalgamate
G and H over a common card). Equivalent to the conjecture one order lower.

## 4. What the failures look like

- [local] `rigid_l2g`: a system that does not glue has, at some pair s ≠ t of T, a relative map that is
  not the identity: an isomorphism G − {s, a} → G − {b, t} with {s, a} ≠ {b, t}, or a non-trivial
  automorphism of G − {s, t}. Failure at T is a cocycle of such maps over T that is not a coboundary.
- [paper] Three mechanisms produce them: automorphisms of G (rounds 45, 82); pseudo-similar pairs
  (round 46); and the parity switch: vertices x, y, z and four further vertices, pairwise non-adjacent
  and equal outside {x, y, z}, with traces ∅, xy, xz, yz; replacing the traces by x, y, z, xyz keeps the
  cards at x, y, z and the number of edges (a 2 × 2 × 2 table with fixed two-way margins, the local form
  of the CFI/Kocay twist). [script] smallest instance `F?qb?`, `FCOf?` (n = 7), not isomorphic.
- [script, `rn3.py`, exhaustive n ≤ 8] graphs where **no** triple has the three-card property: plain
  3, 0, 6, 0, 12 at n = 4..8; with the number of edges 0, 0, 0, 0, 2, both regular-type (regular,
  disconnected or co-disconnected). Not determined by any two cards plus the number of edges:
  2, 1, 16, 8, 56; those outside the three classes all have a non-trivial automorphism.
- [script, `rn9.py`, exhaustive n = 9, 274668 graphs] every graph is determined by some three cards plus
  the number of edges; 21 are not determined by any two: 7 regular-type, 14 with a non-trivial
  automorphism and no twins. The two scripts agree at n = 8 (56 and 2).
- [script, `tri.py`] CE12 (`KqIUVHqMSxHq`), C19^5 − v (n = 18) and Paley(13) − v: no graph with the same
  number of edges shares three cards with them, so **every** triple works (816 of 816 for C19^5 − v).
  W20, G24 and the half-switchings were not run (all re-attachments are enumerated; too slow there).

Reading: the hard examples are hard for the certificate classes (W3 and T+ see counts only), not for the
three-card property; the difficulty is showing `DL2G G T` for a class. "Many coincidences force an
automorphism, a module or an equitable partition" was not refuted at the two-card level for n ≤ 9 (no
evidence beyond), and I have no argument: pseudo-similar pairs are the case no automorphism explains.

## 5. Induction and stronger statements

- Coloured reconstruction is equivalent to the conjecture (`rc_iff_colRC`, round 80); its induction step
  deletes a class C that every card map keeps (any colour class) and labels the rest by traces on C.
- [paper + script] The statement this needs, "a coloured graph is determined by the cards outside one
  colour class", is **false** when the rest is small: the parity switch gives two coloured graphs on 3 + 4
  vertices with the same three red cards. So the cards of the deleted class stay: no drop in size.
- A local system restricts to the card G − w only if g_t fixes w: the pinned case of rounds 14 and 80.
- Stronger G-only candidates the refuter did not kill: `StructureTarget C (fun _ => 3) n0` (§6) and
  "trivial automorphism group ⇒ two cards plus the number of edges determine G". No source found
  (UNVERIFIED; Barrus–West 2010, abstract only: drn = 2 for almost all graphs). No argument for either.

## 6. Best target and first blocker

```lean
def StructureTarget (C : (n : ℕ) → SimpleGraph (Fin n) → Prop) (k : ℕ → ℕ) (n0 : ℕ) : Prop :=
  ∀ n : ℕ, n0 ≤ n → ∀ G : SimpleGraph (Fin n),
    C n G ∨ ∃ T : Set (Fin n), Covers T ∧ T.ncard ≤ k n ∧ DL2G G T
```

With k = n this is the conjecture; with k = 3 and C = regular ∨ disconnected ∨ complement disconnected,
three cards and the number of edges determine every other graph. Statement and consumer only.

**Next missing lemma, fully quantified.** For every n ≥ n0 and every G on `Fin n` that is connected,
co-connected and not regular there are distinct a, b, c such that every `g` with
`LocalSystem G {a, b, c} g` and `(glue G {a, b, c} g).edgeSet.ncard = G.edgeSet.ncard` satisfies
`Glues G {a, b, c} g`. Input needed: all isomorphisms G − {a, x} → G − {y, b}; known only when rigid.

## 7. Checks

- **Restatement?** `L2G G univ`: yes, equivalence compiled. `L2G G T`, `DL2G G T` for proper T and
  `StructureTarget` with k < n: no, stronger than the conjecture. `RigidPair` fails as soon as some
  G − {s, t} has a non-trivial automorphism: a proper certificate, far from the core.
- **Failing settings.** Every compiled lemma uses only that adjacency is a binary relation; the same
  arguments give the tournament statements, and the 3-uniform ones with `Covers` read on triples. None
  is the graph-specific ingredient. `StructureTarget` fails at Stockmeyer's pairs for every k unless C
  contains them; the edge-count hypothesis of `DL2G` is vacuous for tournaments.
- **Odds.** That this route closes a leaf or the conjecture: below 1 %. That the k = 3 target is true
  for all n: unknown, no basis for a number.

## 8. Difference from rounds 1–94

Little. The leaves are G-only classes already (round 42); the K-free cocycle form is round 77; two- and
three-card residuals are rounds 72–78; card-map systems rounds 81–83. New: the ladder with monotonicity
and the edge-count rung [local]; CE12, C19^5 − v, Paley(13) − v are determined by every three cards plus
the edge count [script]; the parity switch as the reason class-deletion induction fails [paper + script].

Scripts in `lean/Recon/Scratch/r95_graphonly/`: `rn3.py <nmax>`, `rn9.py`, `tri.py ce12|c19|pal13|<g6>`.
