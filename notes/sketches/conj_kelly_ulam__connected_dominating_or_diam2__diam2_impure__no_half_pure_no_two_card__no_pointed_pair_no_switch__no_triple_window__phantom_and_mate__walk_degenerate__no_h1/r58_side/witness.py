"""r58 witness check for the side classes (ONE graph; not an enumeration of the conjecture).

Finds (seeded random draw, first hit) and then re-verifies from its graph6 string one graph G with
  C0:   G connected, G^c connected, diam G <= 2, diam G^c <= 2   (the leaf's first conjunct)
  noH1: no involutive automorphism tau (identity included) acting as -1 on
        K = {f : f orthogonal to all walk vectors A^k 1 and to all degree-class indicators}
        (the leaf's last conjunct)
  PairRigid(s, z): for all r != z, v != s, every isomorphism f : G-{z,r} -> G-{v,s} satisfies
        f(w) ~ v  <=>  w ~ z   for all w outside {z, r}.
The other (negated, checked-class) conjuncts of the leaf are NOT decided here.
Usage: witness.py search <seed> | witness.py verify <graph6>
"""
import sys, random, itertools
from fractions import Fraction
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher


def c0(G):
    Gc = nx.complement(G)
    return (nx.is_connected(G) and nx.is_connected(Gc) and nx.diameter(G) <= 2
            and nx.diameter(Gc) <= 2)


def rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    rk = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                m = rows[i][c] / rows[rk][c]
                rows[i] = [a - m * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def span_rows(G):
    V = sorted(G)
    n = len(V)
    rows = []
    w = {v: 1 for v in V}
    for _ in range(n + 1):
        rows.append([w[v] for v in V])
        w = {v: sum(w[u] for u in G[v]) for v in V}
    for d in set(dict(G.degree()).values()):
        rows.append([1 if G.degree(v) == d else 0 for v in V])
    return rows


def no_h1(G):
    """True iff no involutive automorphism (identity included) acts as -1 on K."""
    V = sorted(G)
    n = len(V)
    rows = span_rows(G)
    rk = rank(rows)
    for m in GraphMatcher(G, G).isomorphisms_iter():
        if any(m[m[v]] != v for v in V):
            continue
        # tau = -1 on K  <=>  f + f.tau = 0 for all f in K  <=>  e_x + e_tau(x) in rowspace for all x
        ok = True
        for x in V:
            e = [0] * n
            e[V.index(x)] += 1
            e[V.index(m[x])] += 1
            if rank(rows + [e]) != rk:
                ok = False
                break
        if ok:
            return False
    return True


def pair_rigid_at(G, s, z):
    V = sorted(G)
    for r in V:
        if r == z:
            continue
        A = G.subgraph([u for u in V if u not in (z, r)])
        for v in V:
            if v == s:
                continue
            B = G.subgraph([u for u in V if u not in (v, s)])
            if A.number_of_edges() != B.number_of_edges():
                continue
            for f in GraphMatcher(A, B).isomorphisms_iter():
                for w in A:
                    if G.has_edge(v, f[w]) != G.has_edge(z, w):
                        return False
    return True


def gap_rigid_triples(G):
    """Family A: x != y of equal degree d, no other vertex of degree d-1, d, d+1, and z such that
    every isomorphism f : J-z -> J-v (J = G-x-y, v in J) with f(N(y)) = N(y) or f(N(y)) = N(x)
    (on the common domain) satisfies f(w) ~ v <=> w ~ z."""
    V = sorted(G)
    out = []
    for x, y in itertools.permutations(V, 2):
        d = G.degree(x)
        if G.degree(y) != d or any(abs(G.degree(w) - d) <= 1 for w in V if w not in (x, y)):
            continue
        for z in V:
            if z in (x, y):
                continue
            A = G.subgraph([u for u in V if u not in (x, y, z)])
            ok = True
            for v in V:
                if v in (x, y) or not ok:
                    continue
                B = G.subgraph([u for u in V if u not in (x, y, v)])
                for f in GraphMatcher(A, B).isomorphisms_iter():
                    m1 = all(G.has_edge(y, f[w]) == G.has_edge(y, w) for w in A)
                    m2 = all(G.has_edge(x, f[w]) == G.has_edge(y, w) for w in A)
                    if (m1 or m2) and any(G.has_edge(v, f[w]) != G.has_edge(z, w) for w in A):
                        ok = False
                        break
            if ok:
                out.append((x, y, z))
    return out


def report(G):
    V = sorted(G)
    print("graph6:", nx.to_graph6_bytes(G, header=False).decode().strip())
    print("n =", len(V), " m =", G.number_of_edges(), " degrees:", sorted(dict(G.degree()).values()))
    print("C0 (conn, co-conn, diam<=2, co-diam<=2):", c0(G),
          " diam:", nx.diameter(G), " co-diam:", nx.diameter(nx.complement(G)))
    print("|Aut| =", sum(1 for _ in GraphMatcher(G, G).isomorphisms_iter()))
    rows = span_rows(G)
    print("rank(walk vectors + degree indicators) =", rank(rows), "of", len(V))
    print("no integral-H1 involution:", no_h1(G))
    pr = [(s, z) for s in V for z in V if s != z and pair_rigid_at(G, s, z)]
    print("PairRigid pairs (s, z):", len(pr), "of", len(V) * (len(V) - 1), " first:", pr[:6])
    gr = gap_rigid_triples(G)
    print("GapRigid triples (x, y, z):", len(gr), " first:", gr[:6])
    return bool(pr)


if sys.argv[1] == "searchA":
    rnd = random.Random(int(sys.argv[2]))
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    tries = 0
    while True:
        tries += 1
        G = nx.gnp_random_graph(n, 0.5, seed=rnd.randrange(10 ** 9))
        if not c0(G):
            continue
        if gap_rigid_triples(G) and no_h1(G):
            print("tries:", tries)
            report(G)
            break
elif sys.argv[1] == "search":
    rnd = random.Random(int(sys.argv[2]))
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 9
    tries = 0
    while True:
        tries += 1
        G = nx.gnp_random_graph(n, 0.5, seed=rnd.randrange(10 ** 9))
        if not c0(G):
            continue
        if rank(span_rows(G)) == n:
            continue
        if not no_h1(G):
            continue
        V = sorted(G)
        if any(pair_rigid_at(G, s, z) for s in V for z in V if s != z):
            print("tries:", tries)
            report(G)
            break
else:
    G = nx.from_graph6_bytes(sys.argv[2].encode())
    ok = report(G)
    print("WITNESS OK" if ok and c0(G) and no_h1(G) else "NOT A WITNESS")
