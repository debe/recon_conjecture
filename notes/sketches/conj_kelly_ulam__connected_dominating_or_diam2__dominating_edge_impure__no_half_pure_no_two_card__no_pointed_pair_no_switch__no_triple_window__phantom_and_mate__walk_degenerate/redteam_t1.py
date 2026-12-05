"""Red team checks of t1.md paper lemmas (not of the Lean statement of the step).

claim(G) checks, for every graph G:
  DC identity  sum_w d_j(G-w) = (n-2-j) d_j(G) + (j+1) d_{j+1}(G), 0 <= j <= n-3   (t1 §3)
  Lemma DT     for every involutive automorphism tau and every edge, the type condition
               of the table in t1 §4 is equivalent to the edge being dominating
  Fact BP      triangle-free + dominating edge => N(x), N(y) independent partition,
               max degree = max(deg x, deg y), deg x + deg y = n, Delta-vertices complete
               to the other side                                               (t1 §7)
Faithfulness: these are the sketch's paper claims, encoded directly; the step's Lean
statement is not encoded (the sketch reports STUCK on it).
"""
import itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher


def Z(G, x, y):
    return set(G) - set(G[x]) - set(G[y]) - {x, y}


def d(G, j):
    return sum(1 for x, y in G.edges() if len(Z(G, x, y)) == j)


def dc_ok(G):
    n = G.number_of_nodes()
    for j in range(0, n - 2):
        lhs = sum(d(G.subgraph(set(G) - {w}).copy(), j) for w in G)
        rhs = (n - 2 - j) * d(G, j) + (j + 1) * d(G, j + 1)
        if lhs != rhs:
            return False
    return True


def dominating(G, x, y):
    return G.has_edge(x, y) and not Z(G, x, y)


def dt_ok(G):
    for tau in GraphMatcher(G, G).isomorphisms_iter():
        if any(tau[tau[v]] != v for v in G) or all(tau[v] == v for v in G):
            continue
        F = [v for v in G if tau[v] == v]
        pairs = sorted({tuple(sorted((v, tau[v]))) for v in G if tau[v] != v})
        pid = {}
        for i, (a, b) in enumerate(pairs):
            pid[a] = (i, +1)
            pid[b] = (i, -1)
        def vert(i, s):
            return pairs[i][0] if s == +1 else pairs[i][1]
        def kind(i, k):
            e = [G.has_edge(vert(i, a), vert(k, b)) for a in (1, -1) for b in (1, -1)]
            c = sum(e)
            if c == 0: return 0
            if c == 4: return 1
            assert c == 2
            return 'm'
        def sig(i, k):
            return +1 if G.has_edge(vert(i, 1), vert(k, 1)) else -1
        def inner(i):
            return G.has_edge(*pairs[i])
        def adjF(f, i):  # fixed vertex to pair: complete or empty
            return G.has_edge(f, vert(i, 1))
        for x, y in G.edges():
            for (x, y) in ((x, y), (y, x)):
                dom = dominating(G, x, y)
                if x in F and y in F:
                    cond = all(G.has_edge(o, x) or G.has_edge(o, y) for o in F if o not in (x, y)) and \
                        all(adjF(x, k) or adjF(y, k) for k in range(len(pairs)))
                elif x in F and y not in F:
                    j, _ = pid[y]
                    cond = all(G.has_edge(o, x) or adjF(o, j) for o in F if o != x) and \
                        all(adjF(x, k) or kind(k, j) == 1 for k in range(len(pairs)) if k != j)
                elif x not in F and y in F:
                    continue  # symmetric orientation handles it
                elif pid[x][0] == pid[y][0]:
                    i = pid[x][0]
                    cond = all(adjF(f, i) for f in F) and \
                        all(kind(i, k) != 0 for k in range(len(pairs)) if k != i)
                else:
                    (i, a), (j, b) = pid[x], pid[y]
                    X1 = (kind(i, j) != 'm') or (inner(i) and inner(j))
                    X2 = all(adjF(f, i) or adjF(f, j) for f in F)
                    X3 = True
                    for k in range(len(pairs)):
                        if k in (i, j): continue
                        if kind(i, k) == 1 or kind(j, k) == 1: continue
                        if kind(i, k) == 'm' and kind(j, k) == 'm' and a * b == -sig(i, k) * sig(j, k):
                            continue
                        X3 = False
                    cond = X1 and X2 and X3
                if cond != dom:
                    return False
    return True


def bp_ok(G):
    n = G.number_of_nodes()
    if n < 3 or any(len(c) == 3 for c in nx.enumerate_all_cliques(G) if len(c) <= 3):
        return True
    D = max(dict(G.degree()).values()) if n else 0
    for x, y in G.edges():
        if not dominating(G, x, y):
            continue
        P, R = set(G[x]), set(G[y])
        if P & R or P | R != set(G): return False
        if any(G.has_edge(a, b) for a, b in itertools.combinations(P, 2)): return False
        if any(G.has_edge(a, b) for a, b in itertools.combinations(R, 2)): return False
        if D != max(len(P), len(R)) or len(P) + len(R) != n: return False
        for v in G:
            if G.degree(v) == D:
                other = R if v in P else P
                if not other <= set(G[v]): return False
    return True


def claim(G):
    return dc_ok(G) and dt_ok(G) and bp_ok(G)


def _flat(G, u, nbrs):
    K = G.copy()
    K.remove_edges_from([(u, w) for w in list(G[u])])
    K.add_edges_from((u, w) for w in nbrs)
    return K


def bu_ok(G):
    """Theorem BU steps 4-6 and the BU+ gluing step, on G alone.
    Steps 4-6: for u of max degree and q != u, if I = (V-u) - N_{G-u}(q) is independent of
    size Delta, then the re-attachment G+(u ~ I) is G (q in T_u) or G^flat_u with
    l(u) = 2Delta+1-n.  BU+: if 2Delta >= n+2, l(u) = 2Delta+1-n, l in L_u and
    G - l ~= G^flat_u - l, then G ~= G^flat_u."""
    n = G.number_of_nodes()
    if n < 4 or not nx.is_connected(G):
        return True
    if any(len(c) == 3 for c in nx.enumerate_all_cliques(G) if len(c) <= 3):
        return True
    if not any(dominating(G, x, y) for x, y in G.edges()):
        return True
    D = max(dict(G.degree()).values())
    for u in G:
        if G.degree(u) != D:
            continue
        T = set(G[u]); S = set(G) - T
        L = {w for w in T if G.degree(w) == 1}
        flat_nbrs = (S - {u}) | L
        for q in set(G) - {u}:
            I = (set(G) - {u}) - (set(G[q]) - {u})
            if len(I) != D or any(G.has_edge(a, b) for a, b in itertools.combinations(I, 2)):
                continue
            if q in T:
                if I != T: return False
            else:
                if len(L) != 2 * D + 1 - n or I != flat_nbrs: return False
        if 2 * D >= n + 2 and len(L) == 2 * D + 1 - n and L:
            Gf = _flat(G, u, flat_nbrs)
            l = min(L)
            A = G.copy(); A.remove_node(l)
            B = Gf.copy(); B.remove_node(l)
            if nx.is_isomorphic(A, B) and not nx.is_isomorphic(G, Gf):
                return False
    return True


_claim_old = claim


def claim(G):
    return _claim_old(G) and bu_ok(G)
