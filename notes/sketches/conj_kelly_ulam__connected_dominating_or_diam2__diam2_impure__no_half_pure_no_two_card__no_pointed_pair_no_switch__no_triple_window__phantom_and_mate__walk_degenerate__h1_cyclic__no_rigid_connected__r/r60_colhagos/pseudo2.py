import itertools, random
import networkx as nx, numpy as np
from pseudo import build, rooted_iso, colwalk, profile
rng = random.Random(7)
seen = set(); best = []
for trial in range(20000):
    H = build(3, rng, p=rng.choice([0.3, 0.4, 0.5, 0.6]))
    x0, x1, x2 = (0, 0), (1, 0), (2, 0)
    G = H.copy(); G.remove_node(x0)
    if rooted_iso(G, x1, x2): continue
    nodes = sorted(G.nodes()); A, d, idx = colwalk(G, nodes)
    key = nx.weisfeiler_lehman_graph_hash(G)
    if key in seen: continue
    seen.add(key)
    u, v = idx[x1], idx[x2]
    p3u, p3v = profile(A, d, u, 3), profile(A, d, v, 3)
    p4u, p4v = profile(A, d, u, 4), profile(A, d, v, 4)
    z3 = [k for k in p3v if k not in p3u]      # G-count at u zero, K-count at u (= G-count at v) positive
    z4 = [k for k in p4v if k not in p4u]
    if z3 and z4:
        Gi = nx.relabel_nodes(G, idx)
        dm = nx.diameter(Gi) if nx.is_connected(Gi) else None
        Gc = nx.complement(Gi); dc = nx.diameter(Gc) if nx.is_connected(Gc) else None
        best.append((Gi.number_of_edges(), sorted(Gi.edges()), u, v, z3, z4, list(map(int, d)), dm, dc))
best.sort()
for b in best[:6]: print(b)
print(len(best))
