import sys, numpy as np, networkx as nx
G = nx.from_graph6_bytes(open(sys.argv[1]).read().strip().encode()); n = G.number_of_nodes(); L = int(sys.argv[2])
tau = [x ^ 1 if x < 2*L else x for x in range(n)]
reps = list(range(0, 2*L, 2))
MG = {(r, s) for r in reps for s in reps if r < s and (G.has_edge(r, s) != G.has_edge(r, s+1))}
Q = MG   # Q = all MG edges
rep = [min(x, tau[x]) for x in range(n)]
K = G.copy()
for x in range(2*L):
    for y in range(x+1, 2*L):
        if rep[x] != rep[y] and (min(rep[x], rep[y]), max(rep[x], rep[y])) in Q:
            if K.has_edge(x, y): K.remove_edge(x, y)
            else: K.add_edge(x, y)
assert all(K.has_edge(tau[x], tau[y]) == K.has_edge(x, y) for x in range(n) for y in range(n))
AG = nx.to_numpy_array(G, nodelist=range(n), dtype=object); AK = nx.to_numpy_array(K, nodelist=range(n), dtype=object)
PG = np.identity(n, dtype=object); PK = np.identity(n, dtype=object); first = None
for k in range(1, 16):
    PG = PG.dot(AG); PK = PK.dot(AK)
    d = [x for x in range(n) if PG[x, x] != PK[x, x]]
    if d and first is None: first = k
    print(f"k={k}: closed-walk counts differ at {len(d)} vertices")
print("same degree sequence per vertex:", all(G.degree(x) == K.degree(x) for x in range(n)))
sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
