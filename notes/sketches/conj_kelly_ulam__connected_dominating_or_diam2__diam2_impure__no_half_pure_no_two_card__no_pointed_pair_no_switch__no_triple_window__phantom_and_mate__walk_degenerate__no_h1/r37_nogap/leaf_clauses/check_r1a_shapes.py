"""Sanity control for Claim 15 on ONE hand-built graph (chiral5 of
check_pair_clauses.py; no search over graphs).  It checks the hypotheses of
Claim 15 at the pair x = u_1, y = u_4, then builds every graph of the three
shapes (mixed G(gA, C, eps), pure G(gC, C, eps), pure G(gA, A, eps), g in
Gamma = Aut(J)) and checks Claim 15(d).  For every shape graph not isomorphic
to G it reports the first invariant that separates it from G (information
only: degree multiset, number of copies of J, number of F-cards, pointed
census of the F-cards, deck).
"""
import sys, itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

m = 5
Gs = nx.Graph()
for i in range(m):
    u, v, w = ("u", i), ("v", i), ("w", i)
    Gs.add_edge(u, ("u", (i + 1) % m)); Gs.add_edge(v, u); Gs.add_edge(v, ("u", (i + 1) % m))
    Gs.add_edge(w, v); Gs.add_edge(w, ("u", (i + 2) % m))
G = Gs.copy(); G.remove_node(("u", 0))
x, y = ("u", 1), ("u", m - 1)
d = G.degree(x); eps = int(G.has_edge(x, y))
A = frozenset(G[x]) - {y}; C = frozenset(G[y]) - {x}
F = G.copy(); F.remove_node(x); Fy = G.copy(); Fy.remove_node(y)
J = G.copy(); J.remove_nodes_from([x, y])
isos = list(GraphMatcher(F, Fy).isomorphisms_iter())
autF = sum(1 for _ in GraphMatcher(F, F).isomorphisms_iter())
th = isos[0]
a = next(k for k, v in th.items() if v == x); b = th[y]
Gam = list(GraphMatcher(J, J).isomorphisms_iter())
img = lambda g, S: frozenset(g[v] for v in S)

def copiesJ(K):
    return [frozenset(P) for P in itertools.combinations(K.nodes(), 2)
            if nx.is_isomorphic(nx.restricted_view(K, P, []), J)]
def card(K, z):
    L = K.copy(); L.remove_node(z); return L
def Fcards(K):
    return [z for z in K if nx.is_isomorphic(card(K, z), F)]
def pointed_census(K):
    """for each F-card K - z and each v: is (K - z, v) of type (F, y) or (F, a)?"""
    ty = ta = 0
    for z in Fcards(K):
        for psi in GraphMatcher(card(K, z), F).isomorphisms_iter():
            for v in K:
                if v == z: continue
                ty += (psi[v] == y); ta += (psi[v] == a)
    return ty, ta
def same_deck(K1, K2):
    c2 = [card(K2, z) for z in K2]
    for z in K1:
        c = card(K1, z)
        j = next((i for i, e in enumerate(c2)
                  if nx.faster_could_be_isomorphic(c, e) and nx.is_isomorphic(c, e)), None)
        if j is None: return False
        c2.pop(j)
    return True
def shape(B, Cset):
    """J + x(B) + y(Cset) + eps*xy"""
    H = J.copy()
    H.add_node(x); H.add_node(y)
    H.add_edges_from((x, v) for v in B); H.add_edges_from((y, v) for v in Cset)
    if eps: H.add_edge(x, y)
    return H

ok = True
cop = copiesJ(G)
hyp = (len(isos) == 1 and autF == 1 and a != y and b != a
       and set(cop) == {frozenset({x, y}), frozenset({x, a}), frozenset({y, b})})
print(f"n={G.number_of_nodes()} d={d} eps={eps} card maps={len(isos)} |Aut F|={autF} "
      f"a={a} b={b} copies of J={len(cop)}  hypotheses of Claim 15: {hyp}")
ok &= hyp
# (a)
Rset = Fcards(G)
Jdel = [v for v in F if nx.is_isomorphic(card(F, v), J)]
a_ok = (set(Rset) == {x, y} and set(Jdel) == {y, a} and all(img(g, C) != A for g in Gam))
print(f"Claim 15(a): R={{x,y}}: {set(Rset) == {x, y}}; J-vertices of F = {{y,a}}: {set(Jdel) == {y, a}}; "
      f"A not in Gamma.C: {all(img(g, C) != A for g in Gam)}")
ok &= a_ok
print("pointed census of G (type (F,y), type (F,a)):", pointed_census(G))
GA = [g for g in Gam if img(g, A) == A]; GC = [g for g in Gam if img(g, C) == C]
prod = {tuple(sorted({k: g1[g2[k]] for k in g2}.items())) for g1 in GA for g2 in GC}
print(f"|Gamma|={len(Gam)} |Gamma_A|={len(GA)} |Gamma_C|={len(GC)} |Gamma_A Gamma_C|={len(prod)}")
degG = sorted(dict(G.degree()).values())
def report(name, H):
    iso = nx.is_isomorphic(H, G)
    if iso: return iso, "isomorphic to G"
    if sorted(dict(H.degree()).values()) != degG: return iso, "degree multiset differs"
    cH = copiesJ(H)
    if len(cH) != len(cop): return iso, f"copies of J: {len(cH)} vs {len(cop)}"
    fH = Fcards(H)
    if len(fH) != 2: return iso, f"F-cards: {len(fH)} vs 2"
    if pointed_census(H) != pointed_census(G): return iso, f"pointed census {pointed_census(H)}"
    if not same_deck(H, G):
        # split the cards by their number of J-vertices (0, 1, 2) and compare class by class
        def split(K):
            out = {0: [], 1: [], 2: []}
            for z in K:
                L = card(K, z)
                k = sum(1 for v in L if nx.is_isomorphic(card(L, v), J))
                out.setdefault(k, []).append(L)
            return out
        sH, sG = split(H), split(G)
        def sub_equal(l1, l2):
            l2 = list(l2)
            if len(l1) != len(l2): return False
            for c in l1:
                j = next((i for i, e in enumerate(l2) if nx.is_isomorphic(c, e)), None)
                if j is None: return False
                l2.pop(j)
            return True
        det = ", ".join(f"{k} J-vertices: {len(sH.get(k, []))} cards, match={sub_equal(sH.get(k, []), sG.get(k, []))}"
                        for k in sorted(set(sH) | set(sG)) if sH.get(k) or sG.get(k))
        tw = set(H[x]) - {y} == set(H[y]) - {x}
        return iso, ("deck differs although degree multiset, copies of J, F-cards, pointed census agree; "
                     f"x,y twins in H: {tw}; cards by number of J-vertices: {det}")
    return iso, "SAME DECK AS G"
seen = set()
for g in Gam:
    ginv = {v: k for k, v in g.items()}
    key = tuple(sorted(g.items()))
    # mixed: B = g^-1 A
    B = img(ginv, A); H = shape(B, C); iso, why = report("mixed", H)
    exp = key in prod
    print(f"mixed  G(g^-1 A, C): iso to G={iso} (Claim 15(d) expects {exp}); {why}")
    ok &= (iso == exp) and why != "SAME DECK AS G"
    for nm, B2, C2 in (("pure C G(gC, C)", img(g, C), C), ("pure A G(gA, A)", img(g, A), A)):
        if (nm[:6], B2) in seen: continue
        seen.add((nm[:6], B2))
        H = shape(B2, C2); iso, why = report(nm, H)
        print(f"{nm}: iso to G={iso} (Claim 15(d) expects False); {why}")
        ok &= (not iso) and why != "SAME DECK AS G"
# Claim 17: the R1a normal form in J-coordinates (tau0 : J - a -> J - b)
tau0 = {k: v for k, v in th.items() if k not in (y, a)}
NJ = lambda v: frozenset(J[v])
inv0 = {v: k for k, v in tau0.items()}
c17 = (set(tau0) == set(J) - {a} and set(tau0.values()) == set(J) - {b}
       and nx.is_isomorphic(card(J, a), card(J, b))
       and all(J.has_edge(p_, q_) == J.has_edge(tau0[p_], tau0[q_])
               for p_, q_ in itertools.combinations(tau0, 2))
       and C - {a} == img(inv0, NJ(b)) and A - {b} == img(tau0, NJ(a))
       and (a in C) == (b in A))
# rebuild G from (J, a, b, tau0, bit c, eps)
cb = int(a in C)
C2 = img(inv0, NJ(b)) | ({a} if cb else frozenset()); A2 = img(tau0, NJ(a)) | ({b} if cb else frozenset())
G2 = shape(A2, C2)
c17 = c17 and set(map(frozenset, G2.edges())) == set(map(frozenset, G.edges()))
# end-card orbits of Claim 15(e): o(G - a) = Gamma.T(A), o(G - b) = Gamma.T'(C)
T = lambda Sset: frozenset(tau0[v] for v in Sset if v != a) | ({b} if eps else frozenset())
Tp = lambda Sset: frozenset(inv0[v] for v in Sset if v != b) | ({a} if eps else frozenset())
def one_vertex_ext(Sset):
    L = J.copy(); L.add_node("new"); L.add_edges_from(("new", v) for v in Sset); return L
e17 = (nx.is_isomorphic(card(G, a), one_vertex_ext(T(A)))
       and nx.is_isomorphic(card(G, b), one_vertex_ext(Tp(C))))
print(f"Claim 17 (normal form by tau0, rebuild of G): {c17}; end cards G-a = J+v(T(A)), G-b = J+v(T'(C)): {e17}")
ok &= c17 and e17
print("ALL CHECKS PASS" if ok else "FAILURE")
sys.exit(0 if ok else 1)
