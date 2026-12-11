"""Red team r25: attack arf_card_sums C4.3(d)(i) (balanced signature + connected matching
graph => every hypomorphic matching twist is a cut), the candidate first F-empty target T1
of deep/ideas/triage.md.

Encoding (fidelity notes):
- tau ranges over ALL involutive automorphisms of G with at least one 2-orbit (F arbitrary;
  F-empty is the special case). The Lean target fixes one tau; quantifying over all tau is
  a stronger (more attackable) claim.
- rep x = min(x, tau x); M joins reps i != j with G.Adj(i,j) xor G.Adj(i,tau j)  (verbatim
  the `fromRel` of S_found_matching_twist_normal_form, restricted to non-fixed reps).
- twist Q complements all four pairs between the orbits of every block in Q (= (G \\ D) u (D \\ G)).
- cut S = M-edges with exactly one end in S. N_G = {ij in E(M) : not G.Adj(i,j)}.
- Hypothesis "balanced": N_G is a cut. "M connected": reps form one M-component.
- Hypomorphy is GENERAL deck equality (weaker hypothesis than the Lean target's identity
  alignment), so a witness here would refute the paper claim; no H1 is assumed, matching
  the notebook's "no H1, no alignment".
Conclusion checked: Q is a cut.
"""
import itertools, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), *[".."] * 2, "tools", "search"))
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from small_graphs import deck_key


def involutions(G):
    seen = set()
    for m in GraphMatcher(G, G).isomorphisms_iter():
        if all(m[m[x]] == x for x in G) and any(m[x] != x for x in G):
            key = tuple(sorted(m.items()))
            if key not in seen:
                seen.add(key)
                yield m


def check_tau(G, t, dk=None):
    n = G.number_of_nodes()
    reps = [x for x in G if x < t[x]]
    adj = lambda a, b: G.has_edge(a, b)
    ME = [(i, j) for i, j in itertools.combinations(reps, 2) if adj(i, j) != adj(i, t[j])]
    Mg = nx.Graph(); Mg.add_nodes_from(reps); Mg.add_edges_from(ME)
    if not nx.is_connected(Mg):
        return True
    cuts = set()
    for k in range(len(reps) + 1):
        for S in itertools.combinations(reps, k):
            S = set(S)
            cuts.add(frozenset(e for e in ME if (e[0] in S) != (e[1] in S)))
    NG = frozenset(e for e in ME if not adj(*e))
    if NG not in cuts:
        return True
    rep = {x: min(x, t[x]) for x in G}
    for k in range(len(ME) + 1):
        for Q in itertools.combinations(ME, k):
            Q = frozenset(Q)
            if Q in cuts:
                continue
            K = G.copy()
            for (i, j) in Q:
                for a in (i, t[i]):
                    for b in (j, t[j]):
                        if K.has_edge(a, b): K.remove_edge(a, b)
                        else: K.add_edge(a, b)
            if dk is None:
                dk = deck_key(G)
            if deck_key(K) == dk:
                print("WITNESS tau", t, "Q", sorted(Q), file=sys.stderr)
                return False
    return True


def claim(G):
    dk = None
    for t in involutions(G):
        if not check_tau(G, t):
            return False
    return True
