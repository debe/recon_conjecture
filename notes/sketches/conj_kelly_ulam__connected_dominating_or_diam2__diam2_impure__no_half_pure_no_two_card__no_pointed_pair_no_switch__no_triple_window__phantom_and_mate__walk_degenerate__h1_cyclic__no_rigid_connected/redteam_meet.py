"""Red-team probe (round 39): do children g, q of the r39 reduction meet a CHEAP SUPERSET of S's class?

Evidence only, never a result.  claim(G) returns False (a "witness") when G satisfies
  cheapS:  connected, co-connected, diam G <= 2, diam G^c <= 2, integral kernel rank >= 2
           (walk_degenerate), some integral-H1 involution exists, every H1 involution has a
           cyclic matching graph, and no H1 involution meets the checked sibling (SIB) class;
and in addition A_g or A_q holds.  Omitted from cheapS (not encoded): the conjuncts
half_pure, two_card, pointed_pair, switch, triple_window, phantom, mate.  A_p is not encoded.
So a witness only shows g/q meet a superset of S's class; no witness means g/q do not even meet
that superset on the graphs searched.
Faithfulness: H1 is the Lean kernel form (w_k for k <= n suffice by Cayley-Hamilton; degree
classes by neighbour count); involutions include the identity; rigid/exotic/QR follow the
Lean binders literally (exotic: x fixed, pi involution fixing x and P, nontrivial, automorphism
off x, S a tau-invariant subset of P with no matching edge leaving it, |P \\ S| = |supp pi|).
"""
import itertools
import networkx as nx
import sympy
from networkx.algorithms.isomorphism import GraphMatcher

def kernel(G):
    n = G.number_of_nodes(); A = nx.to_numpy_array(G, nodelist=range(n), dtype=int)
    rows = []; w = [1]*n
    for _ in range(n + 1):
        rows.append(list(w)); w = [int(sum(A[x][y]*w[y] for y in range(n))) for x in range(n)]
    for d in set(dict(G.degree()).values()):
        rows.append([1 if G.degree(x) == d else 0 for x in range(n)])
    return [list(v) for v in sympy.Matrix(rows).nullspace()]

def involutions(G):
    n = G.number_of_nodes(); seen = []
    for m in GraphMatcher(G, G).isomorphisms_iter():
        if all(m[m[x]] == x for x in range(n)): seen.append(tuple(m[x] for x in range(n)))
    return seen

def h1(t, K):
    return all(f[t[x]] == -f[x] for f in K for x in range(len(t)))

def mgraph(G, t):
    n = len(t); M = nx.Graph(); M.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if i != j and i < t[i] and j < t[j] and (G.has_edge(i, j) != G.has_edge(i, t[j])):
                M.add_edge(i, j)
    return M

def cyclic(M):
    return M.number_of_edges() > M.number_of_nodes() - nx.number_connected_components(M)

def orbits_P(t):
    return [(i, t[i]) for i in range(len(t)) if i < t[i]]

def rigid(G, t):
    orbs = orbits_P(t)
    P = [v for o in orbs for v in o]
    for perm in itertools.permutations(range(len(orbs))):
        for flips in itertools.product([0, 1], repeat=len(orbs)):
            g = list(range(len(t)))
            for k, (a, b) in enumerate(orbs):
                c, d = orbs[perm[k]]
                if flips[k]: c, d = d, c
                g[a], g[b] = c, d
            if all(G.has_edge(g[a], g[b]) == G.has_edge(a, b) for a in P for b in P if a != b):
                if not all(g[v] == v or g[v] == t[v] for v in range(len(t))): return False
    return True

def cut_ok(G, t):
    orbs = orbits_P(t)
    for r in range(1, len(orbs)):
        for Sorb in itertools.combinations(orbs, r):
            S = {v for o in Sorb for v in o}
            out = [b for o in orbs if o not in Sorb for b in o]
            if not any(G.has_edge(a, b) != G.has_edge(a, t[b]) for a in S for b in out): return False
    return True

def exotic(G, t):
    n = len(t); F = [v for v in range(n) if t[v] == v]; orbs = orbits_P(t)
    P = [v for o in orbs for v in o]
    sizes = set()
    for r in range(len(orbs) + 1):
        for Sorb in itertools.combinations(orbs, r):
            S = {v for o in Sorb for v in o}; out = [b for b in P if b not in S]
            if all(G.has_edge(a, b) == G.has_edge(a, t[b]) for a in S for b in out): sizes.add(len(out))
    for x in F:
        rest = [v for v in F if v != x]
        for pi_img in itertools.permutations(rest):
            pi = list(range(n))
            for a, b in zip(rest, pi_img): pi[a] = b
            if not all(pi[pi[v]] == v for v in range(n)): continue
            supp = sum(1 for v in range(n) if pi[v] != v)
            if supp == 0 or supp not in sizes: continue
            if all(G.has_edge(pi[a], pi[b]) == G.has_edge(a, b) for a in range(n) for b in range(n) if a != b and a != x and b != x):
                return True
    return False

def qr(G, t, x):
    n = len(t); orbs = sorted({tuple(sorted((v, t[v]))) for v in range(n) if v != x})
    Q = nx.Graph()
    for o in orbs: Q.add_node(o, lab=(len(set(o)), G.has_edge(o[0], o[1]) if o[0] != o[1] else False))
    for o, p in itertools.combinations(orbs, 2):
        c = sum(G.has_edge(a, b) for a in set(o) for b in set(p))
        if c: Q.add_edge(o, p, c=c)
    gm = GraphMatcher(Q, Q, node_match=lambda a, b: a['lab'] == b['lab'], edge_match=lambda a, b: a['c'] == b['c'])
    return sum(1 for _ in gm.isomorphisms_iter()) == 1

def classify(G):
    n = G.number_of_nodes()
    if n < 3 or not nx.is_connected(G): return None
    C = nx.complement(G)
    if not nx.is_connected(C) or nx.diameter(G) > 2 or nx.diameter(C) > 2: return None
    K = kernel(G)
    if len(K) < 2: return None
    H = [t for t in involutions(G) if h1(t, K)]
    if not H: return None
    if not all(cyclic(mgraph(G, t)) for t in H): return None
    two = lambda t: sum(1 for v in range(n) if t[v] == v) >= 2
    nF = lambda t: sum(1 for v in range(n) if t[v] == v)
    if any(rigid(G, t) and cut_ok(G, t) and nF(t) <= n - nF(t) and two(t) for t in H): return None
    Ag = any(rigid(G, t) and two(t) and not exotic(G, t) for t in H)
    Aq = any(qr(G, t, x) for t in H for x in range(n) if t[x] == x)
    return (Ag, Aq)

def claim(G):
    r = classify(G)
    return not (r is not None and (r[0] or r[1]))
