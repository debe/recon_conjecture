"""Sanity control for Claims 3, 6, 7, 10 on three hand-built graphs (no search).
Each graph is G = G* - u0 for an explicit G* with a cyclic automorphism of
order m on u_0..u_{m-1}; the pair is x = u_1, y = u_{m-1}.
  variant "chiral3": m = 3, x,y expected not similar, every card map exchanges
                     the holes (R1b-like normal form), not extending;
  variant "mirror3": m = 3 with a reflection, x,y exchanged by an automorphism;
  variant "chiral5": m = 5, the graph of check_free_witness.py (l = 3).
For each: all card maps theta, O_a, whether they extend; Gamma = Aut(J);
Claim 3 (Theta|J = {g : gC = A} when O_a = {y}); Claim 6 (N2's factorisation
fails at g = t in both orders when A != C); Claim 7a (if t preserves
1_A + 1_C then tA = C); Claim 5c (number of attachments); Claim 10 (f1, f2 in
integral H1, independent). It also reports whether the hypotheses U and U3
of Claims 11 and 14 hold at the pair (information only).
"""
import sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
import numpy as np

def build(variant):
    m = 5 if variant == "chiral5" else 3
    Gs = nx.Graph()
    for i in range(m):
        u, v, w = ("u", i), ("v", i), ("w", i)
        Gs.add_edge(u, ("u", (i + 1) % m))
        Gs.add_edge(v, u); Gs.add_edge(v, ("u", (i + 1) % m))
        Gs.add_edge(w, v)
        if variant == "chiral5": Gs.add_edge(w, ("u", (i + 2) % m))
        if variant == "chiral3": Gs.add_edge(w, u)
        if variant == "mirror3": Gs.add_edge(w, ("u", (i + 2) % m))
    return Gs, m

ok_all = True
for variant in ["chiral3", "mirror3", "chiral5"]:
    Gs, m = build(variant)
    G = Gs.copy(); G.remove_node(("u", 0))
    x, y = ("u", 1), ("u", m - 1)
    d = G.degree(x); eps = int(G.has_edge(x, y))
    A = set(G[x]) - {y}; C = set(G[y]) - {x}
    aut = list(GraphMatcher(G, G).isomorphisms_iter())
    similar = any(p[x] == y for p in aut)
    exch = any(p[x] == y and p[y] == x for p in aut)
    F = G.copy(); F.remove_node(x); Fy = G.copy(); Fy.remove_node(y)
    isos = list(GraphMatcher(F, Fy).isomorphisms_iter())
    Oa = {next(k for k, v in th.items() if v == x) for th in isos}
    ext = [({k for k, v in th.items() if v in G[y]} == set(G[x])) for th in isos]
    J = G.copy(); J.remove_nodes_from([x, y])
    Gam = list(GraphMatcher(J, J).isomorphisms_iter())
    img = lambda g, S: {g[v] for v in S}
    print(f"[{variant}] n={G.number_of_nodes()} d={d} eps={eps} twins={A == C} "
          f"|Aut G|={len(aut)} similar={similar} exchanged={exch} "
          f"card maps={len(isos)} extending={sum(ext)} O_a={sorted(Oa)} |Gamma|={len(Gam)}")
    ok = bool(isos) and A != C
    # R1 witness
    r1 = [v for v in G if v not in (x, y) and abs(G.degree(v) - d) <= 1]
    print("   R1 witnesses:", len(r1))
    if Oa == {y}:
        # Claim 3: Theta|J = {g in Gamma : gC = A}
        tj = {tuple(sorted((k, v) for k, v in th.items() if k != y)) for th in isos}
        gj = {tuple(sorted(g.items())) for g in Gam if img(g, C) == A}
        c3 = (tj == gj)
        # Claim 6 at (x,y) with g = t and at (y,x) with g = t^-1
        c6 = True
        for th in isos:
            t = {k: v for k, v in th.items() if k != y}
            tinv = {v: k for k, v in t.items()}
            for h in Gam:
                if img(h, C) == C and img(t, img(h, A)) == A: c6 = False
                if img(h, A) == A and img(tinv, img(h, C)) == C: c6 = False
        # Claim 7a
        c7 = True
        for th in isos:
            t = {k: v for k, v in th.items() if k != y}
            pres = all((t[w] in A) + (t[w] in C) == (w in A) + (w in C) for w in J)
            if pres and img(t, A) != C: c7 = False
        dp = all(all((g[w] in A) + (g[w] in C) == (w in A) + (w in C) for w in J) for g in Gam)
        GA = {tuple(sorted(g.items())) for g in Gam if img(g, A) == A}
        GC = {tuple(sorted(g.items())) for g in Gam if img(g, C) == C}
        # number of attachments N* with F + N* isomorphic to G (Claim 5c)
        Rset = [z for z in G if nx.is_isomorphic(nx.restricted_view(G, [z], []), F)]
        autF = sum(1 for _ in GraphMatcher(F, F).isomorphisms_iter())
        att = set()
        for z in Rset:
            Gz = G.copy(); Gz.remove_node(z)
            for psi in GraphMatcher(Gz, F).isomorphisms_iter():
                att.add(frozenset(psi[v] for v in G[z]))
        c5 = (len(att) * len(aut) == len(Rset) * autF)
        print(f"   O_a={{y}}: Claim3={c3} Claim6(N2 fails at g=t)={c6} Claim7a={c7} "
              f"Gamma preserves 1_A+1_C: {dp}  |Gamma_A|={len(GA)} |Gamma_C|={len(GC)} "
              f"Gamma_A=Gamma_C: {GA == GC}")
        print(f"   |R|={len(Rset)} |Aut F|={autF} attachments={len(att)} Claim5c count: {c5}")
        ok = ok and c5
        ok = ok and c3 and c6 and c7
    # Claim 10
    gn = list(G.nodes()); gi = {v: i for i, v in enumerate(gn)}
    AG = nx.to_numpy_array(G, nodelist=gn, dtype=object)
    f1 = np.array([0] * len(gn), dtype=object); f1[gi[x]] = 1; f1[gi[y]] = -1
    f2 = np.array([int(v in A) - int(v in C) for v in gn], dtype=object)
    h1 = True; wv = np.array([1] * len(gn), dtype=object)
    for k in range(len(gn) + 1):
        if f1.dot(wv) != 0 or f2.dot(wv) != 0: h1 = False
        wv = AG.dot(wv)
    for j in set(dict(G.degree()).values()):
        ind = np.array([int(G.degree(v) == j) for v in gn], dtype=object)
        if f1.dot(ind) != 0 or f2.dot(ind) != 0: h1 = False
    print(f"   Claim10: f1,f2 in H1: {h1}, f2 != 0: {any(f2 != 0)}")
    ok = ok and h1 and any(f2 != 0)
    # Hypotheses U and U3 of Claims 11 and 14 (reported, not asserted)
    import itertools
    nodesG = list(G.nodes())
    copies = [P for P in itertools.combinations(nodesG, 2)
              if nx.is_isomorphic(nx.restricted_view(G, P, []), J)]
    cardsJ = [nx.restricted_view(J, [w], []) for w in J]
    exotic = 0
    for T in itertools.combinations(nodesG, 3):
        if x in T and y in T: continue
        GT = nx.restricted_view(G, T, [])
        if any(nx.faster_could_be_isomorphic(GT, c) and nx.is_isomorphic(GT, c) for c in cardsJ):
            exotic += 1
    # H2 of Claim 14: degree- and bit-filtered candidates in the cards G - z, z in J
    h2bad = 0
    for z in J:
        for P in itertools.combinations([v for v in nodesG if v != z], 2):
            if set(P) == {x, y}: continue
            pp, qq = P
            if int(G.has_edge(pp, qq)) != eps: continue
            if not all(G.degree(v) - int(G.has_edge(v, z)) in (d - 1, d) for v in P): continue
            GT = nx.restricted_view(G, (z,) + P, [])
            if any(nx.faster_could_be_isomorphic(GT, c) and nx.is_isomorphic(GT, c) for c in cardsJ):
                h2bad += 1
    print(f"   copies of J: {len(copies)} (U: {len(copies) == 1}); exotic 3-sets: {exotic} "
          f"(U3: {exotic == 0}); filtered exotic (z, P): {h2bad} (H2: {h2bad == 0})")
    # Claim 18: Delta = (copies of J inside R) - (copies of J inside S minus R)
    Rv = {z for z in G if nx.is_isomorphic(nx.restricted_view(G, [z], []), F)}
    Sv = set().union(*map(set, copies))
    eR = sum(1 for P in copies if set(P) <= Rv); eO = sum(1 for P in copies if not (set(P) & Rv))
    jv = {z: sum(1 for P in copies if z in P) for z in Sv}
    MF = [v for v in F if nx.is_isomorphic(nx.restricted_view(F, [v], []), J)]
    lhs = len(Rv) * len(MF) - sum(jv[z] for z in Sv - Rv)
    print(f"   |R|={len(Rv)} |S|={len(Sv)} |M_F|={len(MF)} e_R={eR} e_(S-R)={eO} Delta={eR - eO} "
          f"deck formula 2*Delta={lhs}: {lhs == 2 * (eR - eO)}")
    ok = ok and Rv <= Sv and lhs == 2 * (eR - eO)
    ok_all = ok_all and ok
print("ALL CHECKS PASS" if ok_all else "FAILURE")
sys.exit(0 if ok_all else 1)
