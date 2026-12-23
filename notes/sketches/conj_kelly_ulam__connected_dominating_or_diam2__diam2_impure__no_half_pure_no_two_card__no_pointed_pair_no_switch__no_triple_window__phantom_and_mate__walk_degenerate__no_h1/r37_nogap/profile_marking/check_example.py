"""Control for notebook.md (round 37, line profile_marking).

One explicit hand-built graph per run; no enumeration, no sampling.  The script only
evaluates the hypotheses of Theorems N, Q, P, S, K and Claims 6, 7 on the graph named and prints the
normal-form data.  It proves nothing.

Usage: python3 check_example.py [E9|E10|E10b|E10d|E10e]
"""
import sys
from itertools import combinations
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher


def build(name):
    G = nx.Graph()
    if name == "E9":
        # Z_9 with the reflection i -> -i; x = 1, y = 8.
        n = 9
        E = [(i, (i + 1) % n) for i in range(n)]
        E += [(0, 3), (0, 6), (1, 5), (8, 4), (2, 7), (2, 5), (7, 4), (3, 6), (1, 4), (8, 5)]
        G.add_nodes_from(range(n))
        G.add_edges_from(E)
        return G, 1, 8
    if name == "E10":
        # Reflection s: 1<->8, 2<->7, 3<->6, 4<->5, fixed points 0 and 9; x = 1, y = 8.
        n = 10
        E = [(0, 1), (0, 8), (0, 3), (0, 6), (9, 2), (9, 7), (9, 4), (9, 5), (0, 9),
             (1, 2), (8, 7), (2, 3), (7, 6), (3, 4), (6, 5), (4, 5),
             (1, 5), (8, 4), (1, 6), (8, 3), (2, 6), (7, 3)]
        G.add_nodes_from(range(n))
        G.add_edges_from(E)
        return G, 1, 8
    if name == "E10b":
        # E10 without the edge 0-9 (so that the complement has diameter 2).
        G, x, y = build("E10")
        G.remove_edge(0, 9)
        return G, x, y
    if name == "E10d":
        # E10b with the reflection-invariant pair of edges 9-3, 9-6 added.
        G, x, y = build("E10b")
        G.add_edges_from([(9, 3), (9, 6)])
        return G, x, y
    if name == "E10e":
        # E10b with the reflection-invariant pair of edges 0-4, 0-5 added.
        G, x, y = build("E10b")
        G.add_edges_from([(0, 4), (0, 5)])
        return G, x, y
    raise SystemExit("unknown example")


def iso(A, B):
    return nx.faster_could_be_isomorphic(A, B) and nx.is_isomorphic(A, B)


def minus(G, *vs):
    H = G.copy()
    H.remove_nodes_from(vs)
    return H


def auts(G):
    return list(GraphMatcher(G, G).isomorphisms_iter())


def pair_type(G, s, t):
    c = len(set(G[s]) & set(G[t]))
    ds, dt = sorted((G.degree(s), G.degree(t)))
    return (int(G.has_edge(s, t)), ds, dt, c)


def shadow(tp):
    b, e1, e2, c = tp
    out = {tp, (b, *sorted((e1 - 1, e2)), c), (b, *sorted((e1, e2 - 1)), c),
           (b, e1 - 1, e2 - 1, c - 1)}
    return out


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else "E10"
    G, x, y = build(name)
    n = G.number_of_nodes()
    V = list(G.nodes)
    W = [v for v in V if v not in (x, y)]
    d = G.degree(x)
    print("example", name, "n", n, "edges", G.number_of_edges())
    print("degrees", dict(G.degree()))
    print("diam G", nx.diameter(G), "diam complement", nx.diameter(nx.complement(G)))
    print("deg x, deg y", d, G.degree(y), "adjacent", G.has_edge(x, y))
    print("twins", set(G[x]) - {y} == set(G[y]) - {x})
    print("R1 witnesses (deg in d-1..d+1)", [w for w in W if abs(G.degree(w) - d) <= 1])
    F = minus(G, x)
    print("G-x ~ G-y", iso(F, minus(G, y)))
    print("|Aut G|", len(auts(G)))
    print("vertices with card ~ F", [v for v in V if iso(minus(G, v), F)])
    J = minus(G, x, y)
    # 2-cards
    deckF = [minus(F, z) for z in F.nodes]
    T = {p: minus(G, *p) for p in combinations(V, 2)}
    inD = [p for p in T if any(iso(T[p], K) for K in deckF)]
    print("pairs with 2-card in deck(F):", len(inD), "expected for gap", 2 * n - 3)
    print("  (G1) W-pairs with 2-card in deck(F):", [p for p in inD if x not in p and y not in p])
    isJ = [p for p in T if iso(T[p], J)]
    print("  pairs with 2-card ~ J:", isJ)
    print("  (U1) holds:", all(x in p or y in p for p in isJ))
    YJ = [u for u in F.nodes if iso(minus(F, u), J)]
    orb = {a[y] for a in auts(F)}
    print("  Y_J in F:", YJ, " Aut(F).y:", sorted(orb), " (U2) holds:", set(YJ) == orb)
    # pointed count of the checked Theorem T: good = pointed like (G-x; y), bad = 2-card J, not good
    def pointed_iso(K1, r1, K2, r2):
        if not nx.faster_could_be_isomorphic(K1, K2):
            return False
        return any(m[r1] == r2 for m in GraphMatcher(K1, K2).isomorphisms_iter())
    good = [(s_, t) for s_ in V for t in V if s_ != t and pointed_iso(minus(G, s_), t, F, y)]
    badp = [(s_, t) for s_ in V for t in V if s_ != t and tuple(sorted((s_, t))) in isJ
            and (s_, t) not in good]
    print("  pointed count: |good| =", len(good), " |bad| =", len(badp),
          " hole-swapping:", (y, x) in good)
    # per-card marking by the 2-card rule (Claim 6) and card-rigidity of J (Theorem K)
    EG = [p for p in inD if x not in p and y not in p]
    clean = [z for z in W if not any(iso(T[p], minus(G, x, z)) or iso(T[p], minus(G, y, z))
                                     for p in EG)]
    print("  clean z (W-card marked by the 2-card rule):", clean)
    rigid = []
    for z in W:
        ok = True
        Jz = minus(J, z)
        for v in W:
            Jv = minus(J, v)
            if not nx.faster_could_be_isomorphic(Jz, Jv):
                continue
            for m in GraphMatcher(Jz, Jv).isomorphisms_iter():
                if {m[t] for t in J[z]} != set(J[v]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            rigid.append(z)
    print("  J card-rigid at:", rigid, " clean and rigid:", [z for z in clean if z in rigid])
    # candidate pairs in each W-card (Claim 7): 2-card rule, 3-card rule, degree, adjacency
    deckJ = [minus(J, z) for z in J.nodes]
    eps0 = G.has_edge(x, y)
    for w in W:
        K = minus(G, w)
        cand = [u for u in K.nodes if K.degree(u) in (d, d - 1)
                and any(iso(minus(K, u), Q) for Q in deckF)]
        pc = [p for p in combinations(cand, 2) if K.has_edge(*p) == eps0
              and any(iso(minus(K, *p), Q) for Q in deckJ)]
        orbit = {frozenset((a[x], a[y])) for a in auts(K)}
        extra = [p for p in pc if frozenset(p) not in orbit]
        print("  card at", w, ": candidates", cand, " candidate pairs", pc,
              " outside Aut(card).{x,y}:", extra)
    # hole swapping and normal form data
    A = frozenset(set(G[x]) - {y})
    C = frozenset(set(G[y]) - {x})
    Gam = auts(J)
    Om = {frozenset(g[v] for v in C) for g in Gam}
    print("|Aut J|", len(Gam), "|Omega|", len(Om), "A in Omega", A in Om)
    degG = dict(G.degree())
    print("Aut(J) preserves G-degrees (hypothesis of Theorem T):",
          all(degG[g[v]] == degG[v] for g in Gam for v in W))
    SC = [g for g in Gam if frozenset(g[v] for v in C) == C]
    orbA = {frozenset(h[v] for v in A) for h in SC}
    sep = all(B in orbA for B in Om if len(B & C) == len(A & C))
    print("(Sep): every B in Omega with |B cap C| = |A cap C| lies in Gamma_C.A:", sep)
    orbitals = {}
    for B in Om:
        key = min(tuple(sorted((tuple(sorted(g[v] for v in B)), tuple(sorted(g[v] for v in C)))))
                  for g in Gam)
        orbitals.setdefault(key, []).append(sorted(B))
    print("symmetrised Gamma-classes of {B, C}, B in Omega:", len(orbitals))
    for k, Bs in orbitals.items():
        print("   |B cap C| =", len(set(Bs[0]) & C), " size", len(Bs))
    # control of Theorem N in extension form on this one F: every H = F + N' with |N'| = d,
    # a second card isomorphic to F and s(J, H) = s(J, G) must be some G(B, C, eps), B in Omega.
    eps = int(G.has_edge(x, y))
    sJ = len(isJ)
    nf = []
    for B in Om:
        K = J.copy()
        K.add_node(x); K.add_node(y)
        K.add_edges_from((x, t) for t in B)
        K.add_edges_from((y, t) for t in C)
        if eps:
            K.add_edge(x, y)
        nf.append(K)
    FV = list(F.nodes)
    tested = hits = bad = isoG = 0
    for Np in combinations(FV, d):
        H = F.copy()
        H.add_node(x)
        H.add_edges_from((x, t) for t in Np)
        tested += 1
        second = [t for t in FV if H.degree(t) == d and iso(minus(H, t), F)]
        if not second:
            continue
        if sum(1 for p in combinations(H.nodes, 2) if iso(minus(H, *p), J)) != sJ:
            continue
        hits += 1
        if not any(iso(H, K) for K in nf):
            bad += 1
        if iso(H, G):
            isoG += 1
    print("extension control: subsets", tested, " with a second F-card and s(J)=", sJ, ":", hits,
          " not of normal form:", bad, " isomorphic to G:", isoG)
    # pair types, colour classes, colour degrees
    types = {p: pair_type(G, *p) for p in T}
    occ = sorted(set(types.values()))
    comp = {t: i for i, t in enumerate(occ)}
    changed = True
    while changed:
        changed = False
        for a in occ:
            for b in occ:
                if comp[a] != comp[b] and shadow(a) & shadow(b):
                    m = min(comp[a], comp[b])
                    for t in occ:
                        if comp[t] in (comp[a], comp[b]):
                            comp[t] = m
                    changed = True
    cols = sorted(set(comp.values()))
    print("occurring pair types", len(occ), "colour classes", len(cols))
    t0 = types[tuple(sorted((x, y)))]
    near = [p for p in T if set(p) != {x, y} and shadow(types[p]) & shadow(t0)]
    print("type of {x,y}", t0, " pairs near it (PG fails if non-empty):", near)

    def cd(v):
        vec = [0] * len(cols)
        for t in V:
            if t != v:
                vec[cols.index(comp[types[tuple(sorted((v, t)))]])] += 1
        return tuple(vec)
    # walk-triangle rule (Theorem Q): iota(v) = (deg, sum of neighbour degrees, triangles)
    def iota(v):
        return (G.degree(v), sum(G.degree(t) for t in G[v]),
                sum(1 for p in combinations(G[v], 2) if G.has_edge(*p)))
    i0 = iota(x)
    print("iota(x), iota(y):", i0, iota(y))
    ordered_types = {(types[p][0], G.degree(p[0]), G.degree(p[1]), types[p][3]) for p in T} | \
                    {(types[p][0], G.degree(p[1]), G.degree(p[0]), types[p][3]) for p in T}
    imit, imit10 = [], []
    for u in W:
        for w in V:
            if w == u:
                continue
            b = int(G.has_edge(u, w))
            c = len(set(G[u]) & set(G[w]))
            du, su, tu = iota(u)
            card = (du - b, su - b * G.degree(w) - c, tu - b * c)
            for b1 in (0, 1):
                if card[0] != i0[0] - b1:
                    continue
                c1 = i0[1] - b1 * G.degree(w) - card[1]
                if c1 < 0 or card[2] != i0[2] - b1 * c1:
                    continue
                imit.append((u, w))
                if (b1, i0[0], G.degree(w), c1) in ordered_types:
                    imit10.append((u, w))
    print("walk-triangle rule: (u, w) with u in W imitating a hole in the card at w:", imit)
    print("  the same with the type restricted to occurring types (r35 Theorem 10):", imit10)
    D0 = cd(x)
    print("cd(x) == cd(y)", D0 == cd(y), D0)
    bad = []
    for w in W:
        diff = [a - b for a, b in zip(cd(w), D0)]
        if sorted(diff) in ([0] * len(cols), [-1] + [0] * (len(cols) - 2) + [1]):
            bad.append(w)
    print("colour-degree gap of Theorem P fails at:", bad)


main()
