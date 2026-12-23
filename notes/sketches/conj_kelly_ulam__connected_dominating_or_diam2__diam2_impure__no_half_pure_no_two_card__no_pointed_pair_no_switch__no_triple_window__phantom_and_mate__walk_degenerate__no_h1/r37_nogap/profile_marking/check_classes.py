"""Control for Theorem S of notebook.md (round 37, line profile_marking).

For one hand-built graph of check_example.py and EVERY ordered pair (u, v), u != v, evaluate
literally the predicate of the frozen statement of the checked Theorem T
(pointed_pair_symmetric) and the predicate of the Lean draft IntClass
and IntClass2 (r37_profile_sep.lean.txt).  One graph per run; no enumeration of graphs.

Usage: python3 check_classes.py [E9|E10|E10d|E10e|TW8|CH11|CH11b|CH11c]
"""
import sys
from itertools import permutations
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

src = open("check_example.py").read().rsplit("\nmain()", 1)[0]
ns = {}
exec(compile(src, "check_example.py", "exec"), ns)
build, iso, minus, auts = ns["build"], ns["iso"], ns["minus"], ns["auts"]


def pointed_iso(K1, a, K2, b):
    """Is there an isomorphism K1 -> K2 mapping a to b?"""
    A, B = K1.copy(), K2.copy()
    nx.set_node_attributes(A, {t: int(t == a) for t in A.nodes}, "m")
    nx.set_node_attributes(B, {t: int(t == b) for t in B.nodes}, "m")
    return GraphMatcher(A, B, node_match=lambda p, q: p["m"] == q["m"]).is_isomorphic()


def build_extra(name):
    """Hand-built graphs for the comparison of the classes (not in check_example.py)."""
    if name == "TW8":      # path 0-1-2-3-4-5 plus twins x = 6, y = 7 joined to {0, 1, 3}
        G = nx.path_graph(6)
        G.add_edges_from((t, w) for t in (6, 7) for w in (0, 1, 3))
        return G
    if name.startswith("CH11"):
        # J: 9 vertices a_i = i, b_i = 3 + i, c_i = 6 + i (i mod 3), rotation r: i -> i + 1;
        # edges a_i a_{i+1}, a_i b_i, b_i c_i, c_i a_{i+1}, b_i a_{i+1}.  x = 9, y = 10,
        # N(y) = C, N(x) = r C.
        a, b, c = (lambda i: i % 3), (lambda i: 3 + i % 3), (lambda i: 6 + i % 3)
        J = nx.Graph()
        for i in range(3):
            J.add_edges_from([(a(i), a(i + 1)), (a(i), b(i)), (b(i), c(i)),
                              (c(i), a(i + 1)), (b(i), a(i + 1))])
        r = {a(i): a(i + 1) for i in range(3)} | {b(i): b(i + 1) for i in range(3)} | \
            {c(i): c(i + 1) for i in range(3)}
        C = {"CH11": [0, 3], "CH11b": [0, 7], "CH11c": [3, 7, 0]}[name]
        G = J.copy()
        G.add_edges_from((10, t) for t in C)
        G.add_edges_from((9, r[t]) for t in C)
        return G
    return None


name = sys.argv[1] if len(sys.argv) > 1 else "E10e"
G = build_extra(name)
if G is None:
    G, _, _ = build(name)
print("degrees", dict(G.degree()), " |Aut G| =", len(auts(G)))
V = list(G.nodes)
card = {t: minus(G, t) for t in V}
in_T, in_Int, in_Int2, rows = [], [], [], []
for u, v in permutations(V, 2):
    if not pointed_iso(card[u], v, card[v], u):          # kappa : G-u -> G-v with v -> u
        continue
    J = minus(G, u, v)
    good = [(p, q) for p, q in permutations(V, 2) if pointed_iso(card[p], q, card[u], v)]
    bad = [(p, q) for p, q in permutations(V, 2)
           if iso(minus(G, p, q), J) and (p, q) not in good]
    count = len(bad) < len(good)
    Gam = auts(J)
    W = list(J.nodes)
    t_last = all(G.degree(g[z]) == G.degree(z) for g in Gam for z in W)
    base = sum(1 for z in W if G.has_edge(v, z) and G.has_edge(u, z))
    int_last = True
    for g in Gam:
        if sum(1 for z in W if G.has_edge(v, z) and G.has_edge(u, g[z])) != base:
            continue
        if not any(all(G.has_edge(v, h[z]) == G.has_edge(v, z) for z in W) and
                   all(G.has_edge(u, h[z]) == G.has_edge(u, g[z]) for z in W) for h in Gam):
            int_last = False
            break
    int2_last = True
    for g in Gam:
        if sum(1 for z in W if G.has_edge(v, z) and G.has_edge(u, g[z])) != base:
            continue
        keep = any(all(G.has_edge(v, h[z]) == G.has_edge(v, z) for z in W) and
                   all(G.has_edge(u, h[z]) == G.has_edge(u, g[z]) for z in W) for h in Gam)
        swap = any(all(G.has_edge(v, h[z]) == G.has_edge(u, g[z]) for z in W) and
                   all(G.has_edge(u, h[z]) == G.has_edge(v, z) for z in W) for h in Gam)
        if not (keep or swap):
            int2_last = False
            break
    rows.append((u, v, len(good), len(bad), len(Gam), t_last, int_last, int2_last))
    if count and t_last:
        in_T.append((u, v))
    if count and int_last:
        in_Int.append((u, v))
    if count and int2_last:
        in_Int2.append((u, v))
print("example", name)
print("(u, v) with kappa: |good|, |bad|, |Aut(G-u-v)|, last conjunct of T, of IntClass, of IntClass2")
for r in rows:
    print("  ", r)
print("pairs satisfying the predicate of Theorem T:", in_T)
print("pairs satisfying the predicate of IntClass:", in_Int)
print("pairs satisfying the predicate of IntClass2:", in_Int2)
