# R34 independent review

Nothing here is a checked result. "Compiled" means local `lake env lean` only.
Probe: `r34_review.lean` in this step's Scratch directory (builder source plus
namespace `Recon.R34Review`); exit 0, standard three axioms.

## 1. Soundness: no flaw found
Source recompiles unchanged, exit 0; `joinedConstraints` and `certificateSound` use only
propext, Classical.choice, Quot.sound. Patterns have at most 8 vertices, hence n >= 9;
rooted maps are homs. `certificateSound` has no extra hypothesis.
Separates is satisfiable at n = 9: path 0-...-8 plus chord 1-3 has walk rank 9
(exact sympy, one fixed graph). That instance has corank 0, so it is already covered.

## 2. Redundancy
Let L be the integer vectors orthogonal to all walk vectors and degree indicators.
Separates forces rank L <= 2. Rank <= 1 is contained in walk_degree_corank_one.
Only rank L = 2 is new relative to that class. No example with rank exactly 2 is known
here, and containment of that part in walk-rigid-apex is undecided.

Sketch (not formalized): if rank L = 2 and the aligned defect D is nonzero, D is a
symmetric form on L with zero diagonal. Its binary quadratic form vanishes at every
(f_x, g_x), and these span the plane, so it splits into two rational lines. After a basis
change f, g have disjoint supports S, T, values +-1 there, and D = +-(f g^T + g f^T).
So G has a complete/empty switch pattern between S+-, T+-. Without motifs, every other
rank-2 graph is already reconstructible. The motif equations then force c3 and c4 both
orthogonal to f, or both to g. Hence Separates is stronger than needed at rank 2:
it suffices to exclude those two cases, e.g. c3.f and c3.g both nonzero.

## 3. Applicability: UNDECIDED
Compiled: `cards_distinct` (Separates G and card G x iso card G y imply x = y), `rigid`
(Aut G trivial), via `walks_eq_of_card_iso`.
Consequences for the residual (paper reading of the clauses):
- rank L = 2 exactly, by the negated corank-one clause;
- the no_h1 clause is then automatic: an involution would be the identity, so f = -f and L = 0;
- the swapped-card (kappa) clause and the near-regular equal-cards clause are automatic;
- impurity needs, at every u, isomorphic TWO-vertex-deleted graphs with different adjacency.
  Distinct one-vertex cards do not exclude that, so there is no contradiction here;
- the negated walk-rigid-apex needs, at every x, a nonzero d in the annihilator for G - x.
  It satisfies d . deg_G = -#{y : d_y = -1} < 0, so d is not in L(G). It is therefore not
  limited by rank L(G) = 2, and again gives no contradiction.
No witness satisfying all clauses is known.

## 4. Hole-0 interpretation: correct
Recomputed the hole-0 certificate from the listed edges: 30 * N(0) equals the stated
combination. By the actual Lean clause, d is 0/-1 on N(x), 0/1 off it, d x = 0, and
orthogonal to walks and degree classes of G - x. So d sums to 0 on N(x), hence vanishes
there; w_0 gives total sum 0, hence it vanishes elsewhere. The graph is in the class.
The span condition is sufficient for walk-rigid-apex, not equivalent to it.
