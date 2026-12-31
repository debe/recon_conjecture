"""All graphs on N<=7 (atlas) or all one-vertex extensions to N=8 (dedup by certificate). psi irreducible, corank>=3,
aligned K=QGQ != G. Counts WR / not WR, R a permutation / not. Args N"""
import sys, networkx as nx
from multiprocessing import Pool
from networkx.generators.atlas import graph_atlas_g
from core import *
def work(E_n):
    E, n = E_n; A = cover.adj(E, n)
    free0 = cover.null(cover.walks(A, n), n)[0]
    if len(free0) < 3: return None
    free, bas = null(walks(A, n), n); c = len(bas)
    if c < 3: return None
    ir, p = irreducible(restrict(mat(A, n), free, bas))
    if not ir: return (n, c, 'red')
    PU = proj(bas, n); X0, comp, sw = switches(A, n, PU)
    if not sw: return (n, c, 'irr-noK')
    R = [[F(int(i == j))-2*PU[i][j] for j in range(n)] for i in range(n)]
    g, u = cover.wr(A, n)
    qp = any(isperm(Qmat(PU, D, n)) or isperm(Qmat(PU, D, n, 1)) for D, _ in sw)
    allq = all(isperm(Qmat(PU, D, n)) or isperm(Qmat(PU, D, n, 1)) for D, _ in sw)
    G = nx.Graph(E); G.add_nodes_from(range(n))
    return (n, c, 'K', bool(g), isperm(R), allq, nx.to_graph6_bytes(G, header=False, nodes=range(n)).decode().strip(), str(p.as_expr()))
if __name__ == '__main__':
    N = int(sys.argv[1]); L = []
    for G in graph_atlas_g():
        n = G.number_of_nodes()
        if N <= 7 and n == N: L.append((list(G.edges()), n))
        if N == 8 and n == 7:
            for m in range(128): L.append((list(G.edges())+[(7, i) for i in range(7) if m >> i & 1], 8))
    from collections import Counter
    C = Counter(); ex = {}
    with Pool(12) as P:
        for r in P.imap_unordered(work, L, 64):
            if r is None: continue
            k = r[:3] if r[2] != 'K' else r[:6]; C[k] += 1
            if r[2] == 'K': ex.setdefault(k, set()).add(r[6:])
    print('N', N, 'graphs (with repetition for N=8)', len(L)); print('keys: n, corank, K, inWR, R perm, every K has Q or Q\' a permutation')
    for k in sorted(C, key=str): print(k, C[k], sorted(ex.get(k, []))[:4])
