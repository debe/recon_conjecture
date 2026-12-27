#!/usr/bin/env python3
"""r75 red-team review: independent re-check of the explicit witnesses TW4, K10, hz(4,8), half(6).

Written from the Lean texts (r74_tw.lean / r75_rigid.lean / r75_det.lean / leaf conjuncts), with
no import of the round-44 evaluator or of any round-74/75 script.  networkx VF2 for (pointed)
isomorphism, sympy for the exact rational kernel.  Evidence only, not a result.

Checks
  pos    : connected, co-connected, (D line) both diameters <= 2 / (E line) a dominating edge,
           C15 (an involutive automorphism tau with H1w), C16 (EVERY involutive automorphism with
           H1w, the identity included, has a cyclic matching graph).
  twins  : twin pairs (Twin G a b of r75_rigid.lean).
  tplus  : Tplus n G (r74_tw.lean, rfl-equal to the trusted pointed_pair_asymmetric body).
  tame   : TameTriple at a given triple and |T1|, |T2| of W3 there.
  k10    : the r74 K10 claim at (12,14) and the r75 TwoCardDetP failure at (13,14), the latter by
           enumerating every N (no triple enumeration).
Usage: python3 rev_check.py
"""
import itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
import sympy as sp


def from_g6(s):
    data = [ord(c) - 63 for c in s]
    n = data[0]
    bits = []
    for d in data[1:]:
        bits += [(d >> i) & 1 for i in (5, 4, 3, 2, 1, 0)]
    G = nx.Graph()
    G.add_nodes_from(range(n))
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                G.add_edge(i, j)
            k += 1
    return G


def half(m):
    G = nx.Graph()
    G.add_nodes_from(range(2 * m))
    G.add_edges_from((i, m + j) for i in range(m) for j in range(m) if i <= j)
    return G


def diam_le2(G):
    n = G.number_of_nodes()
    for s in G:
        d = nx.single_source_shortest_path_length(G, s)
        if len(d) < n or max(d.values()) > 2:
            return False
    return True


def dominating_edge(G):
    n = G.number_of_nodes()
    return any(all(x in (u, v) or G.has_edge(x, u) or G.has_edge(x, v) for x in G)
               for u, v in G.edges())


def automorphisms(G):
    return [tuple(m[x] for x in range(G.number_of_nodes()))
            for m in GraphMatcher(G, G).isomorphisms_iter()]


def kernel(G):
    n = G.number_of_nodes()
    A = sp.Matrix(nx.to_numpy_array(G, nodelist=range(n)).astype(int).tolist())
    cols = [sp.ones(n, 1)]
    for _ in range(1, n):
        cols.append(A * cols[-1])
    deg = [G.degree(x) for x in range(n)]
    for d in sorted(set(deg)):
        cols.append(sp.Matrix([1 if deg[x] == d else 0 for x in range(n)]))
    U = sp.Matrix.hstack(*cols)
    return U.T.nullspace()


def h1(ker, tau):
    return all(all(f[tau[x]] == -f[x] for x in range(len(tau))) for f in ker)


def mg_cyclic(G, tau):
    n = len(tau)
    reps = [i for i in range(n) if i < tau[i]]
    par = {r: r for r in reps}

    def find(x):
        while par[x] != x:
            x = par[x]
        return x
    for i, j in itertools.combinations(reps, 2):
        if G.has_edge(i, j) != G.has_edge(i, tau[j]):
            a, b = find(i), find(j)
            if a == b:
                return True
            par[a] = b
    return False


def positive(G, line='D'):
    n = G.number_of_nodes()
    out = {'conn': nx.is_connected(G), 'coconn': nx.is_connected(nx.complement(G))}
    out['C2'] = diam_le2(G) and diam_le2(nx.complement(G)) if line == 'D' else dominating_edge(G)
    aut = automorphisms(G)
    ker = kernel(G)
    inv = [t for t in aut if all(t[t[x]] == x for x in range(n))]
    h1inv = [t for t in inv if h1(ker, t)]
    out['|Aut|'] = len(aut)
    out['dimker'] = len(ker)
    out['#H1 involutions'] = len(h1inv)
    out['C15'] = len(h1inv) > 0
    out['C16'] = all(mg_cyclic(G, t) for t in h1inv)
    out['ok'] = all(out[k] for k in ('conn', 'coconn', 'C2', 'C15', 'C16'))
    return out, h1inv


def twins(G):
    n = G.number_of_nodes()
    return [(a, b) for a, b in itertools.combinations(range(n), 2)
            if all(G.has_edge(a, t) == G.has_edge(b, t) for t in range(n) if t not in (a, b))]


# ---------- (pointed) cards and exact isomorphism classes ----------

def pcard(G, removed, marks):
    H = G.subgraph([x for x in G if x not in removed]).copy()
    for x in H:
        H.nodes[x]['m'] = marks.index(x) if x in marks else -1
    return H


NM = staticmethod(lambda a, b: a['m'] == b['m'])


def iso(H1, H2):
    return GraphMatcher(H1, H2, node_match=lambda a, b: a['m'] == b['m']).is_isomorphic()


class Classes:
    """Exact isomorphism classes of marked graphs: WL-hash buckets, then VF2 against reps."""
    def __init__(self):
        self.buckets, self.n = {}, 0

    def cid(self, H):
        h = (nx.weisfeiler_lehman_graph_hash(H, node_attr='m', iterations=4), H.number_of_edges())
        for rep, c in self.buckets.setdefault(h, []):
            if iso(rep, H):
                return c
        self.n += 1
        self.buckets[h].append((H, self.n))
        return self.n


def deg(G, x):
    return G.degree(x)


def sep(G, u, v):
    """degree separation of C7."""
    du, dv = deg(G, u), deg(G, v)
    if G.has_edge(u, v):
        return du + 1 != dv and du != dv
    return du != dv and du != dv + 1


def aut2_ok(G, x, y, pred):
    """every automorphism g of G - {x, y} satisfies pred(g)."""
    H = pcard(G, {x, y}, [])
    return all(pred(g) for g in GraphMatcher(H, H, node_match=lambda a, b: a['m'] == b['m']).isomorphisms_iter())


def tplus(G):
    """Tplus n G (r74_tw.lean): returns the list of witness pairs (empty = outside T+)."""
    n = G.number_of_nodes()
    P, T = Classes(), Classes()
    pc = {(a, b): P.cid(pcard(G, {a}, [b])) for a in range(n) for b in range(n) if a != b}
    tc = {}
    for a, b in itertools.combinations(range(n), 2):
        tc[(a, b)] = tc[(b, a)] = T.cid(pcard(G, {a, b}, []))
    wit = []
    for u, v in itertools.permutations(range(n), 2):
        if not sep(G, u, v):
            continue
        S2 = [p for p in pc if pc[p] == pc[(u, v)]]
        mates = {pc[(y, x)] for (x, y) in S2}
        S1 = [p for p in tc if tc[p] == tc[(u, v)] and pc[p] != pc[(u, v)] and pc[p] not in mates]
        if not len(S1) < len(S2):
            continue
        if all(aut2_ok(G, x, y, lambda g: all(deg(G, g[t]) == deg(G, t) for t in g)) for (x, y) in S2):
            wit.append((u, v, len(S1), len(S2)))
    return wit


def tame_at(G, u, v, w):
    """TameTriple clauses at (u, v, w) (r75_rigid.lean), plus |T1|, |T2| of W3 there."""
    n = G.number_of_nodes()
    P, T = Classes(), Classes()
    trip = [t for t in itertools.permutations(range(n), 3)]
    pc = {t: P.cid(pcard(G, {t[0]}, [t[1], t[2]])) for t in trip}
    T2 = [t for t in trip if pc[t] == pc[(u, v, w)]]
    mates = {pc[(y, x, z)] for (x, y, z) in T2}        # (G-p1,p2,p3) ~ (G-y',x',z')
    tc = {t: T.cid(pcard(G, {t[0], t[1]}, [t[2]])) for t in trip}
    a = G.has_edge(u, v)
    dv = deg(G, v)

    def window(p1):
        d = deg(G, p1)
        return (d + 1 == dv or d == dv) if a else (d == dv or d == dv + 1)
    T1 = [t for t in trip if tc[t] == tc[(u, v, w)] and window(t[0]) and pc[t] not in mates]
    autc = True
    for (x, y, z) in T2:
        Nx = set(G[x])
        H = pcard(G, {x, y}, [z])
        for g in GraphMatcher(H, H, node_match=lambda a_, b_: a_['m'] == b_['m']).isomorphisms_iter():
            pres_n = all((g[t] in Nx) == (t in Nx) for t in g)
            pres_d = all(deg(G, g[t]) == deg(G, t) for t in g)
            if not (pres_n or pres_d):
                autc = False
                break
        if not autc:
            break
    return {'|T1|': len(T1), '|T2|': len(T2), 'aut clause': autc, 'TameTriple here': autc and not T1,
            'W3 here': autc and len(T1) < len(T2)}


def profile_key(G):
    return sorted((G.degree(x), sum(G.degree(y) for y in G[x])) for x in G)


def detP_fail(G, u, v):
    """TwoCardDetP G u v fails  <=>  exists N (u not in N) with reext G u N having G's profile,
    a card at some p != u isomorphic to G - v, and reext G u N not isomorphic to G."""
    n = G.number_of_nodes()
    base = G.copy()
    base.remove_edges_from([(u, x) for x in list(G[u])])
    key = profile_key(G)
    Gv = pcard(G, {v}, [])
    others = [x for x in range(n) if x != u]
    bad = []
    for N in itertools.combinations(others, G.degree(u)):   # profile fixes deg u
        K = base.copy()
        K.add_edges_from((u, x) for x in N)
        if profile_key(K) != key:
            continue
        if not any(iso(pcard(K, {p}, []), Gv) for p in others):
            continue
        if not nx.is_isomorphic(K, G):
            bad.append(N)
    return bad


if __name__ == '__main__':
    TW4 = from_g6('PQYWOKB?~~~~roro}]^feKK{')
    K10 = from_g6('OQ`@Wys]FByUBK?rWFp`~')
    HZ = from_g6('S?bFFb~?F`}A{D{F]BW^wBv_NTg]do]ek')
    H6 = half(6)
    print('half(6) == archived graph6 up to iso:', nx.is_isomorphic(H6, from_g6('K??CEB_{Fo^_')))
    for name, G, line in [('TW4', TW4, 'D'), ('K10', K10, 'D'), ('hz(4,8)', HZ, 'D'),
                          ('half(6)', H6, 'E'), ('half(6) as D', H6, 'D')]:
        out, taus = positive(G, line)
        print(name, 'n', G.number_of_nodes(), 'm', G.number_of_edges(), out)
        for t in taus:
            print('   H1 involution', t, 'MG cyclic', mg_cyclic(G, t))
    print('TW4 twin pairs', twins(TW4))
    print('TW4 TameTriple at (0,1,8):', tame_at(TW4, 0, 1, 8))
    print('hz(4,8) Tplus witnesses:', tplus(HZ))
    print('half(6) Tplus witnesses:', tplus(H6))
    print('K10 Tplus witnesses (first 3):', tplus(K10)[:3])
    # K10 at (12,14): the r74 claim S2 = {(12,14)}, S1 = {(13,15),(15,13)}
    G = K10
    P, T = Classes(), Classes()
    n = G.number_of_nodes()
    pc = {(a, b): P.cid(pcard(G, {a}, [b])) for a in range(n) for b in range(n) if a != b}
    tc = {(a, b): T.cid(pcard(G, {a, b}, [])) for a in range(n) for b in range(n) if a != b}
    S2 = [p for p in pc if pc[p] == pc[(12, 14)]]
    mates = {pc[(y, x)] for (x, y) in S2}
    S1 = [p for p in tc if tc[p] == tc[(12, 14)] and pc[p] != pc[(12, 14)] and pc[p] not in mates]
    _, taus = positive(G, 'D')
    print('K10 (12,14): S2', S2, 'S1', S1, ' tau fixes 12..15:', [taus[0][x] == x for x in (12, 13, 14, 15)])
    print('K10 TwoCardDetP failures at (13,14): N =', detP_fail(G, 13, 14))
