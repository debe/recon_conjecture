# Round 97, line PARITY: an obstruction invariant with a parity

Thinker handoff, 2027-01-02. **Nothing here is checked.** [lean] = local `lake env lean`, exit 0, standard
axioms. [script] = a script in this folder. [paper] = my derivation, unreviewed. Novelty: UNVERIFIED.

## 0. Outcome
- The invariant asked for exists and is of first order: the **parity of the defect** |D_v| of the card map
  p_v, D_v = {u : the pair (v,u) of G is not carried to the pair (v, p_v u) of K}.
  - Graphs: |D_v| is even (Kelly degree; r82 `adm_degree`). Known.
  - Tournaments: **sign law** [lean `card_map_sign`]: sgn(p_v) = (−1)^{|D_v|} · c(G,K), c independent of v.
    Relative form [lean `relative_sign`]: sgn(p_u⁻¹ p_v) = (−1)^{|D_u| + |D_v|}. And |D_v| ≡ s_G(v) + s_K(v)
    (scores) [script]. So the sign of a relative map of a tournament pair is the parity of the score mismatch.
- **It is not a tool for graphs.** It is identically 0 on every graph system (test T7), the half "invariant 0
  gives an isomorphism" restricted to graphs is the conjecture (T6), and Kocay's 3-uniform pairs also have
  invariant 0 (T3). Section 4 says why no parity invariant calibrated on Stockmeyer can do better.
- By-product that is usable: **untwisting** [lean `untwist_adm`, `untwist_defect`, `untwist_symm`]. On a set
  of pairs carrying an orientation preserved by the maps, a tournament system is a graph system with the same
  maps and the same defects. Tournaments differ from graphs only on pairs that the maps can turn around.

## 1. Candidates and kills (free invention)

Notation: aligned system (p_v), q_uv = p_u⁻¹ p_v, darts = ordered pairs, s = swap of a dart.

| # | Definition | One-line theorem aimed at | Verdict |
|---|---|---|---|
| 1 | ε_v = sgn(p_v), sgn(q_uv) | symmetric A forces ε constant | **Dead for graphs, T6.** With K = G the maps s_v in Aut(G − v) are chosen independently and can be odd: `graph_sign_free` [lean], 3 points. The constraint sits on the tournament side (sign law). |
| 2 | sign of the induced permutation on 2-subsets versus ordered pairs | parity differs by the arity of the action | [paper] a transposition gives n − 2 two-cycles on 2-subsets, 2(n − 2) + 1 on ordered pairs: signs sgn(p)^n and sgn(p). Correct, and it is the source of candidate 8; alone it says nothing about (G, K): p_v maps E(G − v) to a different set, a sign needs an order on both. Dead, no invariant. |
| 3 | 2-cocycle or torsor on the complex cards / two-vertex-deleted subgraphs | class vanishes for graphs | q_uv q_vw q_wu = 1 by construction, so the class in Sym(V) is trivial; the class with values in near-automorphisms is trivial iff K ≅ G. **T6 restatement**, and T8 (generated groups of near-automorphisms). |
| 4 | Σ_w \|D_w\| mod 2, mod 4; m_w = \|D_w\|/2 mod 2 | second-order parity for graphs | mod 2: zero for graphs and for tournaments (candidate 6). mod 4: free per card (P5, centre card: s = (a b) gives m = 1, s = (a b)(d e) gives m = 0), no coupling between cards. **Dead, T6.** |
| 5 | F₂ quadratic form Q_G(x) = e(G[x]) mod 2; Q_G∘p_v⁻¹ + Q_K = x_v·ℓ_v(x) | Arf or Gauss sum of the system | Rank ≤ 2 perturbation per card; the sums are line R4 `gauss_sum_char2` and `deep/arf_card_sums`. **Dead, T8 and T1** (one card at a time). For tournaments x^T A x = C(\|x\|,2) for every tournament: no form. |
| 6 | Two free involutions on darts: s and θ = Φ s Φ⁻¹, Φ = the vertex rotations p_v⁻¹; cycles of sθ | each ⟨s, θ⟩-cycle carries an even number of defect darts | [paper] true, but true for tournaments as well (the cycles have even length, so orientations alternate consistently). **Dead, T2.** Number of faces mod 2 = Π sgn(p_v) · const, free. |
| 7 | Orientation character: a dart orbit of Hol = ⟨q_uv⟩ is self-opposite if it contains a dart and its reverse | Kelly balance holds in an orbit iff it is self-opposite or symmetrised | [lean, untwisting] + [script]: Stockmeyer at 9 and 17 points has 7 and 9 dart orbits, exactly one self-opposite (the pairs {z, z̄}), and the unbalanced defect sits only there. For graphs it is r82 `adm_inf` + `adm_degree` in other words. **Survives as a calibration of T2, not as a graph tool (T7, T8).** |
| 8 | Twist class: fix an order T₀; a tournament T is the F₂-vector t = T + T₀ on pairs, and p acts by p·t + c(p), c(p) = the inversion set of p | \|D_v\| ≡ sgn(p_v) + d(G,K) for tournaments, ≡ 0 for graphs | **The survivor** [lean]. [paper] c is a 1-cocycle of S_n in F₂^{pairs}; H¹ = F₂² by Shapiro (n ≥ 4), and c is the class "sign on the swapped pair". Graphs are the trivial class. |

## 2. Lean artefacts
Files (import `Mathlib` only; own definitions, no fidelity review), from `lean/`:
`lake env lean Recon/Scratch/r97_tool/parity/SignLaw.lean` and `.../Untwist.lean`: both exit 0, no output.
These are **proof compilations**. Axioms of `card_map_sign`, `relative_sign`: the three standard ones.

```lean
def tau (T : Fin n → Fin n → Prop) [DecidableRel T] (i j : Fin n) : ℤ :=
  if i = j then 0 else if T i j then 1 else -1
def IsTournament (T : Fin n → Fin n → Prop) : Prop := ∀ i j, i ≠ j → (T i j ↔ ¬ T j i)
def pairProd (f : Fin n → Fin n → ℤ) : ℤ := ∏ j, ∏ i ∈ Iio j, f i j
def defect (G K) (p : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => u ≠ v ∧ ¬(G v u ↔ K (p v) (p u))

theorem card_map_sign (hG : IsTournament G) (hK : IsTournament K) (p : Equiv.Perm (Fin n)) (v : Fin n)
    (hp : ∀ x y, x ≠ v → y ≠ v → (G x y ↔ K (p x) (p y))) :
    (Equiv.Perm.sign p : ℤ) * pairProd (tau K) = (-1) ^ (defect G K p v).card * pairProd (tau G)
theorem relative_sign (hG) (hK) (pu pv : Equiv.Perm (Fin n)) (u v : Fin n) (hu : …) (hv : …) :
    (Equiv.Perm.sign (pu⁻¹ * pv) : ℤ) = (-1) ^ ((defect G K pu u).card + (defect G K pv v).card)
theorem graph_sign_free : ∃ G pu pv, symmetric, irreflexive, card maps at holes 0 and 2 of (G, G),
    both defects empty, Equiv.Perm.sign (pu⁻¹ * pv) = -1          -- on Fin 3

def untwist (R ω T : V → V → Prop) : V → V → Prop := fun x y => R x y ∧ (T x y ↔ ω x y)
-- untwist_symm: R symmetric, ω antisymmetric on R, T a tournament ⇒ untwist R ω T symmetric
theorem untwist_adm (f : V → V) (z : V) (hRf : ∀ x y, R x y ↔ R' (f x) (f y))
    (hωf : ∀ x y, R x y → (ω x y ↔ ω' (f x) (f y)))
    (hT : ∀ x y, x ≠ z → y ≠ z → (T x y ↔ T' (f x) (f y))) :
    ∀ x y, x ≠ z → y ≠ z → (untwist R ω T x y ↔ untwist R' ω' T' (f x) (f y))
theorem untwist_defect … (hzu : R z u) :
    (untwist R ω T z u ↔ untwist R' ω' T' (f z) (f u)) ↔ (T z u ↔ T' (f z) (f u))
```
External fact used: Mathlib `Equiv.Perm.prod_Iio_comp_eq_sign_mul_prod`. `hp` does not need p v = v.
Not in Lean: the score form; the statement with a group P and its orbits (R and ω are data in the lemmas).

## 3. Control: Stockmeyer [script]
`stock.py` (B_k, C_k on 2^k + 1 points), `sys_stock.py` (aligned system); run `python3 orbits.py 3` (or 4).
- 9 points: defect sizes 1 (eight holes) and 8 (hole 0); sgn(p_0) = +1, all others −1; relative sign law
  holds for all 81 pairs; score mismatch parity equals defect parity at every hole. 17 points: the same
  with 16 and sixteen 1's.
- Dart orbits of Hol: 7 (9 points), 9 (17 points); one self-opposite orbit each, of size n − 1, holding the
  single unbalanced defect of every hole z ≠ 0. Hole 0 has 8 (16) defects in an orientable orbit, balanced
  4 + 4 (8 + 8), as untwisting predicts. Unbalanced defects on orientable orbits: 0.
- 5 points: alignment is not unique; the law holds for the alignment found. These runs check the lemma
  and its encoding; they are not evidence about any conjecture.

## 4. Tests T1 to T8 for the survivor, and what kills the family

| Test | Result |
|---|---|
| T1 system | pass, weakly: the relative form couples every pair of holes |
| T2 direction | pass: `tau_antisymm` is the step; for symmetric relations the law is false (`graph_sign_free`) and \|D_v\| is even instead |
| T3 arity | **fail** for the half "invariant 0 ⇒ isomorphic": Kocay's structures are symmetric, degrees are in the deck, invariant 0, not isomorphic |
| T4 finite | pass (sign and counts) |
| T5 order 2 | pass on the graph side (Kelly degree needs n ≥ 3; K₂ against 2K₁ has an odd defect) |
| T6 renaming | **fail**: on graphs the invariant is always 0, so "invariant 0 ⇒ isomorphic" is the conjecture |
| T7 not blind | **fail**: identically 0 on G24, srg minus a vertex, C19^5 minus a vertex |
| T8 new | partly: the graph half is Kelly degree; Stockmeyer's different degree-associated deck is in `fields_menu.md` (Egrot–Hirsch). Sign law and untwisting: not found by grep in `notes/` |

**Why the whole parity family dies [paper].** Tournaments are graphs with the action of S_n twisted by a
non-trivial class in H¹(S_n, F₂^{pairs}); graphs are the trivial class. A quantity "forced to vanish by
A = Aᵀ and free otherwise" is a quantity that detects the twist. Such a quantity is constant on graph
systems, hence blind there (T7), and any converse "zero ⇒ isomorphic" contains the conjecture (T6). What
Stockmeyer shows is exhausted at first order by the sign law: the odd defect on the one self-opposite
orbit. A degree-aligned tournament pair has all relative maps even; no non-isomorphic such pair is known
(Ramachandran's degree-associated conjecture, cited in `fields_menu.md` §2, UNVERIFIED here). So **T2 has
no positive control at second order**; the control with invariant 0 that still fails is Kocay (T3).

## 5. What the by-product gives, exactly
- [lean + paper] Let all maps of a tournament system lie in a group P. On every P-orbit of pairs that no
  element of P turns around, the system is a graph system (`untwist_adm`), so r82 `adm_degree` balances
  the defect there. A group of odd order turns no pair around: **tournament systems in odd-order groups
  and graph systems in odd-order groups satisfy the same map-only statements** (family form).
- For `TwoGroupDead`: the graph-specific content is exactly Kelly balance on the self-opposite orbits of
  the 2-group (pairs whose two points some element exchanges). This agrees with the r83 SAT line "tournaments 8 + 1
  with the Kelly degree per pair orbit added: UNSAT". It does not settle `TwoGroupDead`.
- [paper] If `TGDFam V` (r83) holds, then every tournament system in a 2-group with σ bijective has a hole
  whose defects all lie in self-opposite orbits. Stockmeyer: every hole z ≠ 0.

## 6. Handoff
- **Target and consumer.** None on a leaf. Consumer of untwisting: test T2 of the spec, and the tournament
  column of the r82/r83 tables.
- **Next fully quantified missing statement** (not typed): for a finite group P ≤ Sym(V) and a P-orbit O of
  unordered pairs with no g ∈ P, {x, y} ∈ O, g x = y ∧ g y = x, there is ω with `ω (g x) (g y) ↔ ω x y` for
  g ∈ P and `ω x y ↔ ¬ ω y x` on O. Then `untwist_adm` + r82 `adm_degree` give per-orbit balance for
  tournaments. Pure group action, no graph content.
- **Odds.** A tool passing T1 to T8 from this line: under 2 %. Untwisting helping `TwoGroupDead`: about 5 %.
