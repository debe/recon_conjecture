# Calibration: pseudo-similar vertices u,v (G-u ~ G-v, no automorphism u->v).
# K = G with u,v swapped is identically card-aligned with G.  Test: are degree-coloured
# closed-walk counts at u and v equal?
import itertools, random, sys
import networkx as nx
import numpy as np

def rooted_iso(G, u, v):
    G1 = G.copy(); G2 = G.copy()
    nx.set_node_attributes(G1, {x: (1 if x == u else 0) for x in G1}, 'r')
    nx.set_node_attributes(G2, {x: (1 if x == v else 0) for x in G2}, 'r')
    return nx.is_isomorphic(G1, G2, node_match=lambda a, b: a['r'] == b['r'])

def build(m, rng, p=0.5):
    # H on Z3 x [m] with rotation automorphism
    V = [(i, j) for i in range(3) for j in range(m)]
    H = nx.Graph(); H.add_nodes_from(V)
    # orbits of pairs under rotation
    seen = set()
    for a, b in itertools.combinations(V, 2):
        key = frozenset([a, b])
        if key in seen: continue
        orb = []
        for r in range(3):
            aa = ((a[0] + r) % 3, a[1]); bb = ((b[0] + r) % 3, b[1])
            orb.append((aa, bb)); seen.add(frozenset([aa, bb]))
        if rng.random() < p:
            H.add_edges_from(orb)
    return H

def colwalk(G, nodes):
    idx = {x: i for i, x in enumerate(nodes)}
    n = len(nodes)
    A = np.zeros((n, n), dtype=np.int64)
    for a, b in G.edges(): A[idx[a], idx[b]] = A[idx[b], idx[a]] = 1
    d = A.sum(axis=1)
    return A, d, idx

def profile(A, d, i, length):
    # dict: tuple of degrees of intermediate vertices -> count, for closed walks at i
    n = len(d)
    res = {}
    def rec(cur, word, left):
        if left == 0:
            if A[cur, i]:
                res[tuple(word)] = res.get(tuple(word), 0) + 1
            return
        for x in range(n):
            if A[cur, x]:
                rec(x, word + [int(d[x])], left - 1)
    rec(i, [], length - 1)
    return res

if __name__ == '__main__':
    rng = random.Random(1)
    found = 0
    for trial in range(4000):
        m = rng.choice([3, 4])
        H = build(m, rng, p=rng.choice([0.3, 0.5]))
        x0, x1, x2 = (0, 0), (1, 0), (2, 0)
        G = H.copy(); G.remove_node(x0)
        G1 = G.copy(); G1.remove_node(x1)
        G2 = G.copy(); G2.remove_node(x2)
        assert nx.is_isomorphic(G1, G2)
        if rooted_iso(G, x1, x2): continue
        found += 1
        nodes = sorted(G.nodes())
        A, d, idx = colwalk(G, nodes)
        u, v = idx[x1], idx[x2]
        out = []
        for L in (2, 3, 4):
            pu, pv = profile(A, d, u, L), profile(A, d, v, L)
            out.append(pu == pv)
        # plain closed walks
        plain = all((np.linalg.matrix_power(A, k)[u, u] == np.linalg.matrix_power(A, k)[v, v]) for k in range(1, 9))
        print(f"n={len(nodes)} pseudo-similar pair: plain closed tie {plain}; coloured L=2,3,4 equal: {out}; g6={nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G, ordering='sorted'), header=False).decode().strip()} u={u} v={v}")
        if found >= 12: break
    print("found", found)
