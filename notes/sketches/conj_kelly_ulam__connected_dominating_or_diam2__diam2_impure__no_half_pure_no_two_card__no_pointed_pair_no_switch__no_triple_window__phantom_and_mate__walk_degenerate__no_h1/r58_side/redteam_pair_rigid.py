"""Red-team probe (round 58 review) of the side child `pair_rigid` (option B).

Evidence only, never a result.  Independent re-implementation (does not import witness.py).

claim(G) returns False (a witness) when G satisfies
  C0:    connected, co-connected, diam G <= 2, diam G^c <= 2 (first leaf conjunct, D line),
  noH1:  the integral-H1 kernel K (vectors orthogonal to every walk vector A^k 1, k <= n, and
         every degree-class indicator) is nonzero and no involutive automorphism tau
         (identity included) has f o tau = -f on K  (last leaf conjunct, Lean form),
  B:     the option-B side predicate, target form OR source form, Lean binders literally
         (isolated degree value, degree window on r w.r.t. s, marking hypothesis on f,
         conclusion only at w of non-isolated degree).
So a witness shows the side family meets the cheap superset C0 & noH1 of the leaf.  The other
leaf conjuncts (half_pure, two_card, pointed_pair, switch, triple_window, phantom, mate,
walk_degenerate details, BS4, WR, CR1) are NOT encoded.

Run as a script for counts:  python3 redteam_pair_rigid.py <n_max>
"""
import itertools
import sys
import networkx as nx
import sympy
from networkx.algorithms.isomorphism import GraphMatcher


def c0(G):
    Gc = nx.complement(G)
    return (nx.is_connected(G) and nx.is_connected(Gc) and nx.diameter(G) <= 2
            and nx.diameter(Gc) <= 2)


def kernel(G):
    n = G.number_of_nodes()
    rows, w = [], [1] * n
    for _ in range(n + 1):
        rows.append(list(w))
        w = [sum(w[y] for y in G[x]) for x in range(n)]
    for d in set(dict(G.degree()).values()):
        rows.append([1 if G.degree(x) == d else 0 for x in range(n)])
    return [list(v) for v in sympy.Matrix(rows).nullspace()]


def no_h1(G):
    K = kernel(G)
    if not K:
        return False  # identity is an H1 involution
    n = G.number_of_nodes()
    for t in GraphMatcher(G, G).isomorphisms_iter():
        if all(t[t[x]] == x for x in range(n)):
            if all(f[t[x]] == -f[x] for f in K for x in range(n)):
                return False
    return True


def isos(G, A, B):
    """All isomorphisms G - A -> G - B as dicts (A, B vertex sets)."""
    GA = G.subgraph([x for x in G if x not in A])
    GB = G.subgraph([x for x in G if x not in B])
    if sorted(d for _, d in GA.degree()) != sorted(d for _, d in GB.degree()):
        return []
    return list(GraphMatcher(GA, GB).isomorphisms_iter())


def side_ok(G, z, r, v, s, deg, iso_val):
    """Body for fixed z, r, v, s: window -> forall f, marking -> conclusion."""
    adj = G.has_edge
    if adj(z, r):
        if not (deg[r] == deg[s] or deg[r] == deg[s] + 1):
            return True
    else:
        if not (deg[r] == deg[s] or deg[r] + 1 == deg[s]):
            return True
    for f in isos(G, {z, r}, {v, s}):
        if not all(deg[f[w]] == deg[w] for w in f if iso_val(deg[w])):
            continue
        if not all(adj(v, f[w]) == adj(z, w) for w in f if not iso_val(deg[w])):
            return False
    return True


def B(G, plain=False):
    n = G.number_of_nodes()
    deg = dict(G.degree())
    vals = set(deg.values())
    iso_val = (lambda e: False) if plain else (lambda e: (e + 1) not in vals and (e - 1) not in vals)
    V = range(n)
    for s, z in itertools.permutations(V, 2):  # target form
        if all(side_ok(G, z, r, v, s, deg, iso_val) if not plain else
               all(all(G.has_edge(v, f[w]) == G.has_edge(z, w) for w in f)
                   for f in isos(G, {z, r}, {v, s}))
               for r in V if r != z for v in V if v != s):
            return True
    if plain:
        return False
    for r, z in itertools.permutations(V, 2):  # source form
        if all(side_ok(G, z, r, v, s, deg, iso_val)
               for s in V if s != z for v in V if v != s):
            return True
    return False


def claim(G):
    return not (c0(G) and no_h1(G) and B(G))


if __name__ == "__main__":
    sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
    from small_graphs import all_graphs
    for n in range(4, int(sys.argv[1]) + 1):
        tot = c = h = b = p = 0
        for G in all_graphs(n):
            tot += 1
            if not c0(G):
                continue
            c += 1
            if not no_h1(G):
                continue
            h += 1
            bb = B(G)
            pp = B(G, plain=True)
            assert bb or not pp, "plain must imply marked target form"
            b += bb
            p += pp
        print(f"n={n} graphs={tot} C0={c} C0&noH1={h} B={b} plain={p} notB={h - b}")
