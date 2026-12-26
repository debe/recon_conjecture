# A pseudo-similar witness inside the metric clauses (diam G = 2 and diam of the complement = 2), n = 11.
# Not an H1 graph; it only shows that the metric clauses do not rescue the unrestricted form.
import random, networkx as nx
from pseudo import build, rooted_iso, colwalk, profile
rng = random.Random(3)
for trial in range(20000):
    H = build(4, rng, p=0.5)
    x0, x1, x2 = (0, 0), (1, 0), (2, 0)
    G = H.copy(); G.remove_node(x0)
    if not nx.is_connected(G) or nx.diameter(G) != 2: continue
    Gc = nx.complement(G)
    if not nx.is_connected(Gc) or nx.diameter(Gc) != 2: continue
    if rooted_iso(G, x1, x2): continue
    nodes = sorted(G.nodes()); A, d, idx = colwalk(G, nodes)
    u, v = idx[x1], idx[x2]
    r3 = profile(A, d, u, 3) == profile(A, d, v, 3); r4 = profile(A, d, u, 4) == profile(A, d, v, 4)
    if not r3 and not r4:
        Gi = nx.relabel_nodes(G, idx)
        C1 = Gi.copy(); C1.remove_node(u); C2 = Gi.copy(); C2.remove_node(v)
        print("n = 11, diam G = 2, diam complement = 2; edges:", sorted(Gi.edges()))
        print("pseudo-similar vertices", u, v, ": cards isomorphic:", nx.is_isomorphic(C1, C2), "; similar:", rooted_iso(Gi, u, v))
        print("degree-coloured closed 3-walk profiles equal:", r3, "; closed 4-walk profiles equal:", r4)
        break
