# r97 descent line: no exchange rule; the billiard of a card-map system; second sitting verdict

Nothing here is checked. [lean] = local `lake env lean`, exit 0, standard axioms. [script] = a script
in this folder. [paper] = my derivation, unreviewed. No claim about the conjecture.
Files: `Billiard.lean`, `Theta3.lean`, `compile.out`, `compile3.out`, `controls.py/.out`, `controls2.py/.out`.

## 1. Verdict
- No descent. Potentials minimised over choices are constant on rigid decks (one system per pair,
  r30); moves between pairs lose hypomorphism unless they have an invariant set (r30 exterior descent).
- Survivor of sitting 1: the billiard Theta on ordered pairs and `billiard_law` [lean].
- Sitting 2: **beyond the round 96 pair deck the billiard gives only localisation to Theta-orbits.**
  The Theta3 law is a telescoping identity, generic, signs only. No new constraint on defect sets
  that separates graphs from tournaments was found. `TwoGroupDead` is not settled.

## 2. Candidates of sitting 1 and kill reasons (S_v = p_v(G) delta K, a star at v)
| # | Potential / move | Verdict |
|---|---|---|
| 1 | min over pi of \|E(pi G) delta E(K)\|, compose with relative maps | T8 near-automorphism line; alignment unique on distinct decks |
| 2 | min of total defect over card-map choices | r30 `rigid_no_descent_at_min`: no second system (T6 type) |
| 3 | interpolant K delta S_u delta S_v | shares 2 cards with G, not n |
| 4 | move one edge of S_v | shares 1 card; k-of-n arguments fail T1 (about 2n/3 common cards, Bowler-Brown-Fenner, UNVERIFIED) |
| 5 | alternating-trail switch of G delta K | cards of the switched graph are not cards of G |
| 6 | delete a system-closed set | keeps hypomorphism; is r30 exterior descent (T8) |
| 7 | star metric between the two S_n-orbits | distance 2 allows parity codes; distance 3 is pair rigidity (r58) |
| 8 | K = majority of the p_v(G) | uniform averaging (T8), restatement (T6) |
| 9 | rung "one rotated edge" | a rung, unproved |
| 10 | billiard | survivor, sections 3 and 4 |

## 3. The tool [lean, `Billiard.lean`]
`IsSystem G K p := (∀ v, p v v = v) ∧ ∀ v x y, x ≠ v → y ≠ v → (K.Adj (p v x) (p v y) ↔ G.Adj x y)`.
`theta p : Equiv.Perm (V × V)`, `(b, a) ↦ (c, (p c)⁻¹ a)`, `c = p a b` (other b, pivot a). One step is
the relative map `(p c)⁻¹ p a`. Orbits are chains G-pair {b,a}, K-pair {a,c}, G-pair {c,a'}, ...
```lean
theorem degree_eq (h : IsSystem G K p) (hn : 3 ≤ Fintype.card V) (v : V) : G.degree v = K.degree v
theorem theta_keeps_type (h : IsSystem G K p) (b a : V) : Nonempty (G.induce ({b, a}ᶜ : Set V) ≃g
    G.induce ({(theta p (b, a)).1, (theta p (b, a)).2}ᶜ : Set V))
theorem billiard_law (h : IsSystem G K p) (hn : 3 ≤ Fintype.card V)
    (S : Finset (V × V)) (hS : ∀ z, z ∈ S ↔ theta p z ∈ S) (i j : ℕ) :
    (S.filter (fun z : V × V => G.degree z.1 = i ∧ G.degree z.2 = j ∧ G.Adj z.1 z.2)).card =
      (S.filter (fun z : V × V =>
        K.degree (p z.2 z.1) = i ∧ K.degree z.2 = j ∧ K.Adj (p z.2 z.1) z.2)).card ∧ (same with ¬)
theorem defect_partner (h) (hn) (S) (hS) (z : V × V) (hz : z ∈ S)          -- new in sitting 2
    (hG : ¬ G.Adj z.1 z.2) (hK : K.Adj (p z.2 z.1) z.2) : ∃ w ∈ S, G.Adj w.1 w.2 ∧
    ¬ K.Adj (p w.2 w.1) w.2 ∧ G.degree w.1 = G.degree z.1 + 1 ∧ G.degree w.2 = G.degree z.2
theorem iso_of_degree_preserving (h) (v : V) (hv : ∀ x, x ≠ v → K.degree (p v x) = G.degree x)
    (x y : V) : K.Adj (p v x) (p v y) ↔ G.Adj x y
```
Proof shape of `billiard_law` (`band_law`): (deg other, deg pivot) lies on two adjacent anti-diagonals
(degree = card degree + one adjacency bit); one marginal is kept by the card map at the pivot, the other
is transported by Theta using `degree_eq` and symmetry of K.Adj; two marginals fix a two-diagonal band.

## 4. Second sitting

### 4.1 Theta3 [lean, `Theta3.lean`]: correct, and it is telescoping
`theta3 p (x, b, a) = (q x, c, (p c)⁻¹ a)`, `q = (p c)⁻¹ p a`. The coordinator's observation is right:
no rigidity of two-vertex-deleted subgraphs is needed.
```lean
theorem theta3_pivot (h : IsSystem G K p) (S : Finset (V × V × V)) (hS : ∀ t, t ∈ S ↔ theta3 p t ∈ S)
    (hd : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2) : ∑ t ∈ S, ((if K.Adj (p t.2.2 t.1) t.2.2 then (1 : ℤ)
    else 0) - (if G.Adj t.1 t.2.2 then (1 : ℤ) else 0)) = 0
theorem theta3_other  -- the same with the map at the other vertex b = t.2.1, hd : x ≠ a ∧ b ≠ a
theorem break_lemma (g : Equiv.Perm V) (B : Set V)
    (hg : ∀ x y, x ∉ B → y ∉ B → (G.Adj (g x) (g y) ↔ G.Adj x y)) (v y : V) (m : ℕ)
    (hv : (g ^ m) v = v) (hy : (g ^ m) y = y) (hm : 0 < m)
    (hfree : ∀ j, 0 < j → j < m → (g ^ j) v ∉ B ∧ (g ^ j) y ∉ B) : G.Adj (g v) (g y) ↔ G.Adj v y
theorem no_defect_of_single_break (h : IsSystem G K p) (u v y : V) (huv : u ≠ v)
    (hya : y ≠ (p v).symm u) (m : ℕ) (hm : 0 < m) (hv : (((p u)⁻¹ * p v) ^ m) v = v)
    (hy : (((p u)⁻¹ * p v) ^ m) y = y) (hfree : ∀ j, 0 < j → j < m →
      (((p u)⁻¹ * p v) ^ j) v ∉ ({v, (p v).symm u} : Set V) ∧
      (((p u)⁻¹ * p v) ^ j) y ∉ ({v, (p v).symm u} : Set V)) : K.Adj v (p v y) ↔ G.Adj v y
```
Restatement check, strict. `theta3_pivot` is "the sum of F∘Theta3 − F over an invariant set is 0" for
F = [x ~ a], plus the identification of the increment with the defect of p_a at x. The identification
says only that K is well defined: every p_c with c off the pair pulls the K-pair {p_a x, a} back to a
G-pair of the same adjacency. It uses no degree, no edge count, no symmetry. It holds on all 1468
Theta3-orbits of the five tournament pairs [script E], and the same telescoping works for 3-uniform
hypergraphs with two passengers. It constrains signed sums only. With K = G and card automorphisms it
says that the defects met along a closed chain of relative maps cancel. **Empty as a tool.**
The one form that constrains the SIZE of a defect set is `no_defect_of_single_break`: a cycle of one
relative map q = p_u⁻¹ p_v cannot carry a single break, so a defect of p_v at y forces y or u into the
q-cycle of v, or u into the q-cycle of y, or the cycle length of y not to divide that of v. Also
generic (true for tournaments); it extends r83 `rel_involution` from q² = 1 to any order.

### 4.2 Combination: what the billiard adds to the pair deck
- `defect_partner` [lean]: an up-defect (b, a) with degrees (i, j) has a down-defect (b', a') with
  degrees (i + 1, j) in the same Theta-orbit. So every orbit with a defect has two of opposite sign and
  matching profile, and the orbit with its mirror image has at least two clean darts [paper: closed walk on a path].
- No Theta-orbit equals its mirror image under (b, a) ↦ (a, b) [paper: Theta = s∘θ with s, θ fixed-point-free
  involutions; a dihedral action on one cycle would give s or θ a fixed point; script D: 0 of all orbits].
  So "no defect on a swap-invariant orbit" is vacuous.
- **Not beyond the pair deck:** on a class of pairs with fixed two-vertex-deleted type, `defect_partner`
  follows from the ordered pair deck and the bijection (b, a) ↦ (p a b, a). The billiard only replaces
  "same type class" by "same Theta-orbit" (the partner is reached by a product of relative maps).
  I found no statement about sizes of defect sets, orbit lengths or the number of clean maps that
  uses this localisation. Orbit length >= 2 and evenness of the defect count are all it gives.

### 4.3 `TwoGroupDead` (r82, r83): not settled, nothing new proved
- Correction: in a 2-group system the orbits of Theta and Theta3 do NOT have power-of-two size
  (lengths 3, 5, 6, 7 occur for C4, C8, 2C4 systems [script D]). Only the orbits of the group do.
- Every orbit R of the group on darts is Theta-invariant, so `billiard_law` applies to the subsystem
  (G ∩ R, K ∩ R) of r82 `adm_inf` with R-degrees. On a non-self-opposite R its defect total is the
  edge count of the subsystem; nothing beyond r82 `adm_degree` per hole came out.
- Already dead in r82/r83, so not redone: group of order <= n (regular, semiregular, cyclic p-groups),
  orbits of size <= 2, odd n, common fixed point, elementary abelian with <= 2 non-trivial orbits.
- [paper, from `no_defect_of_single_break`] For a hole v and a hole u in a third orbit of an abelian
  group, with q = f_u⁻¹ f_v: defects of v inside its own orbit lie at q^i v with q^(2i) ≠ 1 on that orbit,
  in opposite pairs ±i; defects towards another orbit O' vanish when ord(q|O') divides ord(q|O).
  This recovers r83 steps 1-2 (exponent 2) and does not close the abelian case.
- Exact missing statement (r83 `ExpTwoDead` without the involution hypothesis; `Adm`, `IsIso` as in r82):
  `∀ n, 3 ≤ n → ∀ (G K : SimpleGraph (Fin n)) (f : Fin n → Equiv.Perm (Fin n)), (∀ z w, f z * f w = f w * f z)
  → Function.Bijective (fun z => f z z) → Adm G K f → ∃ z, IsIso G K (f z)`. Not typed, no proof.

### 4.4 Hypergraph control (5 points, complements of E(P5) and E(K3+K2)) [script F, G]
All 12 alignments, 2400 systems: pivot degrees agree in all; codegree sums telescope on every
Theta-orbit in all; the profile law (degree, degree, codegree) fails in all 2400; the analogue of
`defect_partner` fails in all 2400. The failing step is the band: for graphs degree = card degree +
one bit, for 3-uniform hypergraphs it is card degree + a codegree in 0..n−2, and two marginals do not
fix a band of width n − 1. So the one graph-specific consequence is already false there (T3 holds).

## 5. Controls of sitting 1 [script `controls.py 6`]
Graph test bed (K = relabelled G, arbitrary card isomorphisms, 1092 sampled systems, defects up to 6):
law holds everywhere (tests the encoding only). Tournaments, all hypomorphic non-isomorphic pairs on
5 and 6 points (1 + 4 families, brute force; identification with Stockmeyer's pairs not done): pivot
scores differ in every sampled system, orbit law and ordered pair deck fail. Reason: the arc count of
a card is constant, so `degree_eq` has no analogue. If pivot scores agreed, a skew form would hold.

## 6. Tests for `billiard_law` + `defect_partner`
| Test | Verdict |
|---|---|
| T1 system | pass: an orbit composes many maps |
| T2 direction | pass, narrow: only `degree_eq` and symmetry of K.Adj; Theta3 and break lemma fail T2 (generic) |
| T3 arity | pass: false on the 5-point control (4.4) |
| T4, T5 | pass: finite counting; `degree_eq` needs 3 <= n |
| T6 renaming | pass, because weak: true identity for card automorphisms of one graph |
| T7 not blind | **fail in substance**: excludes no graph; not more than the pair deck localised to orbits |
| T8 new | partly: orbitwise form and break lemma not found by grep; the parity line has Theta = s∘θ (its candidate 6) |

## 7. Reproduce, handoff, odds
`cd lean && lake env lean Recon/Scratch/r97_tool/descent/Billiard.lean` and `.../Theta3.lean`: exit 0,
linter warnings only; imports `Mathlib` only; whole proofs. `python3 controls.py 6`, `python3
controls2.py 6` (about a minute each). Before gate use: drop `#print axioms`, replace `def ... where`.
Consumer: none on a leaf. `defect_partner` is an orbitwise form of `kelly_adjacent_pair_deck`;
`no_defect_of_single_break` is a tool for the r82/r83 holonomy tables.
Next formal obligation, if the line is continued at all: the abelian statement of 4.3, starting with
two orbits of a product A × B via the paper lemma in 4.3 (needs a clean reference hole, which two
orbits do not supply; that is the gap).
Odds: the billiard reaching a leaf, under 1 percent. `TwoGroupDead` through the billiard, about 1
percent; the break lemma helping the abelian case, about 10 percent. Recommendation: stop this line.
