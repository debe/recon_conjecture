"""isomorphism classes of the n=8 graphs with psi irreducible, corank>=3, K != G, not WR: diameters, Aut, Q type, exotic card maps."""
import networkx as nx
from multiprocessing import Pool
from networkx.generators.atlas import graph_atlas_g
from small import work
from family import *
if __name__ == '__main__':
    L = [(list(G.edges())+[(7, i) for i in range(7) if m >> i & 1], 8) for G in graph_atlas_g() if G.number_of_nodes() == 7 for m in range(128)]
    with Pool(12) as P: H = [r[6] for r in P.imap_unordered(work, L, 64) if r and r[2] == 'K' and not r[3]]
    cl = []
    for s in sorted(set(H)):
        g = nx.from_graph6_bytes(s.encode())
        if not any(nx.is_isomorphic(g, h) for _, h in cl): cl.append((s, g))
    dm = lambda g: nx.diameter(g) if nx.is_connected(g) else 'disc'
    for s, G in cl:
        A, n = fromg6(s); _, bas = null(walks(A, n), n); PU = proj(bas, n); print(s, 'diam', dm(G), dm(nx.complement(G)), info(A, n))
        for D, K in switches(A, n, PU)[2]:
            Q = Qmat(PU, D, n); Q2 = Qmat(PU, D, n, 1); KK = nx.Graph([(a, b) for a in range(n) for b in K[a]]); out = []
            for x in range(n):
                T = Q if D[x] == 1 else Q2; ms = []
                for f in nx.isomorphism.GraphMatcher(G.subgraph([v for v in range(n) if v != x]).copy(), KK.subgraph([v for v in range(n) if v != x]).copy()).isomorphisms_iter():
                    f = dict(f); f[x] = x; P = [[int(f[v] == u) for v in range(n)] for u in range(n)]
                    assert mul(mul(T, P), T) == [list(r) for r in zip(*P)]      # step 1 with the reflection fixing x
                    ms.append('=Q' if P == T else 'exotic')
                out.append(ms)
            print('   D', D, 'Q perm', isperm(Q), "Q' perm", isperm(Q2), 'maps per hole', out)
