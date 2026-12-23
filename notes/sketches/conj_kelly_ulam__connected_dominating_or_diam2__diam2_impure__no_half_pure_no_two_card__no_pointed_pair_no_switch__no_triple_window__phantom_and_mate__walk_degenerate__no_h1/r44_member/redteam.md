# r44 red team: fidelity of `eval_leaf.py` / `literal.py` on W3, T+, T, PC+

Status: evidence only. Nothing here is checked. This review found no concrete flaw. It is a
development handoff, not acceptance.

Lean sources (each statement body is on line 14 of its file):
- leaf `S_<P>__walk_degenerate__no_h1.lean`, line 14 (16 conjuncts, listed below);
- D-cyc `S_<P>__walk_degenerate__h1_cyclic__no_rigid_connected__r.lean`, line 14.

The span from `G.Connected` up to the WR clause (`… → δ = 0)`) is token-identical in the
two files once parentheses are removed (compared by script). Both files therefore share C0
through WR, and they differ only in the H1 layer.

## 1. Quantifier-by-quantifier comparison

The conjunct order is the leaf's, line 14: C0 is 3 conjuncts, then P, GLUE, D, N, PP (T+),
SW (T), AB (U), TW (W3), PH (PC+), BS4, CR1, WR, H1.

**T+ `pointed_pair_asymmetric` (PP)**: faithful in both `c_PP` and `lit_PP`.
- `∃ u v, u ≠ v`. The code takes Aut(G)-orbit representatives of ordered pairs. Every
  clause is Aut(G)-invariant, so this loses nothing.
- Degree guard. Adjacent: `deg u + 1 ≠ deg v ∧ deg u ≠ deg v`. Non-adjacent:
  `deg u ≠ deg v ∧ deg u ≠ deg v + 1`. The code matches, including which side gets the
  `+1`.
- S2 is the set of ordered pairs with `∃ e : G−p1 ≃g G−u, e p2 = v`. It is the full
  pointed-type class. The code does not stop at orbit representatives here.
- S1 has three parts:
  - pairs whose 2-card is ≅ G−{u,v}, in both orders of each unordered pair;
  - with pointed type ≠ that of (u,v);
  - and with pointed type not equal to that of (y′,x′) for any (x′,y′) ∈ S2. The code
    builds the set `R = {pt(y,x) : (x,y) ∈ S2}`, which is exactly Lean's `∃ x' y', … ∧ ∃ e
    : G−p1 ≃g G−y', e p2 = x'`.
- `<` is strict in the code too.
- Window: `∀ (x,y) ∈ S2, ∀ g : Aut(G−{x,y}), deg_G (g z) = deg_G z`.
  - It is checked for every (x,y) in S2, not only for (u,v).
  - Degrees are taken in G, not in the card.
  - The test on generators is valid because the degree-preserving elements form a subgroup.

**T `pointed_pair_symmetric` (SW)**: faithful in both.
- `∃ κ : G−u ≃g G−v, κ v = u` is coded as pt(u,v) = pt(v,u).
- S1 and S2 are as in Lean. Unlike T+, S1 has no mate exclusion, and the code has none
  either.
- The window applies only at (u,v): every automorphism of G−{u,v} preserves G-degrees.
  This matches the Lean text, where `g` ranges over `G.induce {u,v}ᶜ` only.

**W3 `pointed_triple_window` (TW)**: faithful in both.
- `∃ u v w`, pairwise distinct. The code runs over orbit representatives and dedups by
  `(tt2, tt1, Adj u v, deg v)`. That key determines T1, T2 and the window condition. A
  skipped triple could only hide a witness, so this can never cause a false "in class".
- T2: `∃ e : G−p1 ≃g G−u` with p2 ↦ v and p3 ↦ w. This is the doubly pointed card with
  ordered marks. The code uses separate cells `[[v],[w],rest]`.
- T1 has four parts:
  - `∃ e : G−{p1,p2} ≃g G−{u,v}, e p3 = w`. Ordered triples are used, and both orders of
    (p1,p2) are included.
  - The degree window compares **deg p1 against deg v** (not u), and it branches on
    `Adj u v` (not `Adj p1 p2`). Adjacent: `deg p1 + 1 = deg v ∨ deg p1 = deg v`.
    Non-adjacent: `deg p1 = deg v ∨ deg p1 = deg v + 1`. Both scripts copy these unusual
    choices exactly.
  - Mate exclusion: no (x′,y′,z′) ∈ T2 with `e : G−p1 ≃g G−y'` mapping p2 ↦ x′ and
    p3 ↦ z′. The code uses `R = {tt2(y,x,z) : (x,y,z) ∈ T2}` and is correct.
  - `<` is strict.
- Window: `∀ (x,y,z) ∈ T2, ∀ g ∈ Aut(G−{x,y}) with g z = z`, the disjunction (g preserves
  N(x) ∩ V(card)) ∨ (g preserves deg_G) holds per element.
  - `c_TW` tests generators of the stabiliser: `aut_group` with cells `[[z], rest]`. The
    reduction "a group is the union of two subgroups only if it equals one of them" is
    correct. It also uses the right group, Stab_z and not Aut(G−{x,y}).
  - N(x) is not determined by the pointed card. The code still evaluates the window for
    every element of T2 (cached per Aut(G)-orbit, which is sound). It is never copied
    along pointed-isomorphism classes.
  - `lit_TW` loops over all isomorphisms with `g[z] == z`.

**PC+ `slice_determined` (PH)**: `lit_PH` is faithful. `c_PH` is faithful, subject to one
paper reduction, which I checked and accept as a sketch.
- Lean: `∃ u v, u ≠ v ∧ ∀ K, H1 → H2 → H3 → Nonempty (G ≃g K)`.
  - H1 asks for a bijection matching (deg, neighbour-degree sum) jointly. That is equality
    of multisets of pairs, which is what both scripts test.
  - H2 ranges over every r ≠ s with G−{r,s} ≅ G−{u,v} and equates
    #{p : (K−p1, p2) ≅ (G−r, s)} for K and for G.
  - H3 equates #{p : K−{p1,p2} ≅ G−{u,v}} for K and for G.
- `c_PH` reduction:
  - H2 at (r,s) = (u,v) has a right-hand side ≥ 1, so K has a card ≅ G−u.
  - Hypotheses and conclusion are invariant under relabelling K. So K ≅ (G−u) + a vertex
    with neighbour set N.
  - H1 forces |N| = deg u (edge count) and the card-degree profile of N. The recursion
    `t_d = m_d + t_{d−1} − need_d` is right.
  - H2 targets are the pointed types of both orders of every pair in the 2-type class.
    H3 counts unordered pairs ×2.
  - A 2-type with no surviving K gives "in class". A "?" on any type aborts to "?", which
    is conservative.
  - One limit: the reduction itself is a paper step. It is not Lean-checked.

**Omitted or merged conjuncts.** None is omitted.
- C0 merges three conjuncts. That is harmless, since edist ≤ 2 already implies
  connectivity.
- The H1 column is `¬ ∃ τ` in the leaf and `∃ τ` in D-cyc. `verdict()` uses it with the
  correct polarity in both.
- D-cyc's CYC clause (`∀ τ, H1 τ → ¬ (fromRel r).IsAcyclic`):
  - `matching_graph` drops loops, which `fromRel` also drops.
  - Isolated vertices outside the representatives do not affect acyclicity.
  - Faithful as far as I read. I did not review RC, g, q or p.

## 2. Independent re-derivation (`redteam_check.py`)

Method:
- New code: networkx VF2 with node colours for marks, and the WL hash used only as an
  iso-invariant bucket filter.
- It imports none of the author's files.
- W3 is evaluated literally, with no generator shortcut. It covers every ordered triple
  (u,v,w), T1 and T2 over all ordered triples, and every element of Stab_z(Aut(G−{x,y}))
  for every (x,y,z) ∈ T2.
- T+ and T are evaluated literally over all ordered pairs, with every automorphism
  enumerated.
- Run: `python3 -I redteam_check.py c19|cay`, about 20 s each.

| | C19^5 − v (n=18) | Cay(Z7⋊Z3) − v (n=20) | author |
|---|---|---|---|
| C0 | T (diam 2, codiam 2) | T (2, 2) | same |
| W3 in class | yes: 1064 witness triples of 4896, e.g. (0,6,1), \|T1\|=0, \|T2\|=4; max \|Stab_z\| = 4 | yes: 1728 of 6840, e.g. (0,4,1), \|T1\|=0, \|T2\|=2; all stabilisers trivial | same witnesses and counts |
| T+ in class | yes, (0,6), \|S1\|=0, \|S2\|=4 | yes, (0,4), 0, 2 | same |
| T in class | yes, (0,17), \|S1\|=2, \|S2\|=4 | no | same |
| PC+ in class | yes via u=0: one N ≠ N(u) passes H1, and it gives K ≅ G | yes via u=0: same | "0 H1-candidates" (they discard K ≅ G first; consistent) |
| \|Aut G\|, rank U, dim H1 | 2, 9, 9 | 1, 3, 17 | same |
| H1 involutions | identity fails; the reflection x ↦ 17−x passes (f∘τ = −f on an exact sympy basis of U^⊥) | only the identity, and it fails | same |

The W3 verdict is fully decided by literal computation on both graphs. Nothing was left
unchecked for W3.

The PC+ verdict depends on the paper reduction K ≅ (G−u)+N. Within that reduction the
enumeration over all N with |N| = deg u is complete.

CR1 holds on both graphs: dim H1 ≥ 2 means two independent integral vectors exist. This
matches the author's results.

The report's §3.10 claim, that an H1 involution forces every Aut(G)-orbit to have size
≤ 2, has a short proof. Every vector in U is constant on Aut(G)-orbits. The orbit
indicator of {x, τx} lies in Sym(τ) ⊆ U, so the orbit of x is contained in {x, τx}. The
claim is consistent with |Aut| = 2 here. This is a paper argument, not checked.

## 3. Not checked

- The implementations of P, GLUE, D, N, AB, BS4, CR1 and WR were not read in depth. The
  near-miss verdicts do not depend on them, because exclusion needs one failed conjunct.
- The D-cyc clauses RC, g, q and p were not reviewed.
- The other 151 C0-true graphs were not re-run. The claim "every one is in W3" rests on
  `c_TW`. It is now independently confirmed on these two graphs and, by the author, against
  `literal.py` for n ≤ 7.

## Verdict per conjunct (for the four that carry the exclusions)

| conjunct | Lean (line 14) | `eval_leaf.py` | `literal.py` |
|---|---|---|---|
| T+ / PP | `¬ ∃ u v, u ≠ v ∧ (Adj → …) ∧ (¬Adj → …) ∧ S1.ncard < S2.ncard ∧ ∀ x y, … → ∀ g, deg-preserving` | faithful | faithful |
| T / SW | `¬ ∃ u v, u ≠ v ∧ (∃ κ, κ v = u) ∧ … < … ∧ ∀ g : Aut(G−{u,v}), deg-preserving` | faithful | faithful |
| W3 / TW | `¬ ∃ u v w, … T1.ncard < T2.ncard ∧ ∀ x y z, … → ∀ g, g z = z → N(x)-preserving ∨ deg-preserving` | faithful | faithful |
| PC+ / PH | `¬ ∃ u v, u ≠ v ∧ ∀ K, H1 → H2 → H3 → G ≃g K` | faithful, modulo the paper reduction to K ≅ (G−u)+N | faithful (n ≤ 7 only) |
| C0 | `G.Connected ∧ Gᶜ.Connected ∧ ∀ u v, edist ≤ 2 ∧ …ᶜ ≤ 2` | faithful | faithful |
| H1 (spot check) | `¬ ∃ τ, τ∘τ = id ∧ aut ∧ ∀ w f, … → f∘τ = −f` | faithful: Sym(τ) ⊆ U ⇔ the Lean clause over ℤ, by scaling | faithful |
