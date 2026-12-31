"""psi irreducible, corank>=3, aligned K=QGQ != G on larger graphs.
mode show G6...: details.
mode gm a b h N seed: A|B|hub, A and B regular inside, half-biregular between, hub uniform on A and on B (h may be 0).
mode ext N seed: random extensions of the n=8 non-WR graphs by hub vertices chosen uniform on the P_U-blocks.
Reports WR membership, DWC1, whether R / Q / Q' is a permutation."""
import sys, random, networkx as nx
from collections import Counter
from multiprocessing import Pool
from core import *
def info(A, n, full=False):
    if len(cover.null(cover.walks(A, n), n)[0]) < 3: return None
    free, bas = null(walks(A, n), n); c = len(bas)
    ir, p = irreducible(restrict(mat(A, n), free, bas))
    if not ir: return ('reducible',)
    PU = proj(bas, n); X0, comp, sw = switches(A, n, PU)
    if not sw: return ('irr-noK', c)
    g, u = cover.wr(A, n)
    R = [[F(int(i == j))-2*PU[i][j] for j in range(n)] for i in range(n)]
    np_ = [D for D, _ in sw if not isperm(Qmat(PU, D, n)) and not isperm(Qmat(PU, D, n, 1))]
    r = ('K', c, 'WR' if g else ('WR?' if u else 'notWR'), 'DWC1' if cover.dwc1(A, n) else 'notDWC1', 'Rperm' if isperm(R) else 'Rnonperm', 'K!=~G' if np_ else 'K=~G')
    if full:
        G = nx.Graph([(a, b) for a in range(n) for b in A[a] if a < b]); G.add_nodes_from(range(n)); Gc = nx.complement(G)
        dm = lambda H: nx.diameter(H) if nx.is_connected(H) else 'disc'
        print('  WR vertices', g, 'X0', X0, 'blocks', comp, 'deg', [len(a) for a in A], 'diam', dm(G), dm(Gc),
              '|Aut|', sum(1 for _ in nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter()))
        print('  psi', p.as_expr(), 'edges', sorted(G.edges()))
        cc = [len(null(walks(A, n, x)+[[int(i == x) for i in range(n)]], n)[0]) for x in range(n)]
        print('  card coranks', cc, '; bound dim W - 1 =', n-c-1, '(for x outside X0)')
        for D, K in sw:
            H = nx.Graph([(a, b) for a in range(n) for b in K[a] if a < b]); H.add_nodes_from(range(n))
            ok = [x for x in range(n) if nx.is_isomorphic(nx.subgraph_view(G, filter_node=lambda v: v != x), nx.subgraph_view(H, filter_node=lambda v: v != x))]
            print('  D', D, 'cards that agree', ok, 'K iso G', nx.is_isomorphic(G, H))
    return r
def regular(m, d, rng): return list(nx.random_regular_graph(d, m, seed=rng.randrange(1 << 30)).edges()) if d else []
def bireg(a, b, rng):
    """each A-vertex sees b/2 of B, each B-vertex a/2 of A"""
    M = [[int((i+j*1) % 2) for j in range(b)] for i in range(a)]
    for _ in range(20*a*b):
        i, k = rng.sample(range(a), 2); j, l = rng.sample(range(b), 2)
        if M[i][j] and M[k][l] and not M[i][l] and not M[k][j]: M[i][j] = M[k][l] = 0; M[i][l] = M[k][j] = 1
    return M
def gm(arg):
    a, b, h, s = arg; rng = random.Random(s); E = []
    da = rng.choice([d for d in range(a) if a*d % 2 == 0]); db = rng.choice([d for d in range(b) if b*d % 2 == 0])
    E += regular(a, da, rng)+[(a+u, a+v) for u, v in regular(b, db, rng)]
    M = bireg(a, b, rng); E += [(i, a+j) for i in range(a) for j in range(b) if M[i][j]]
    for u in range(a+b, a+b+h):
        if rng.random() < .5: E += [(u, i) for i in range(a)]
        if rng.random() < .5: E += [(u, a+i) for i in range(b)]
        E += [(u, v) for v in range(a+b, u) if rng.random() < .5]
    return info(cover.adj(E+[(0, 0)][:0], a+b+h), a+b+h) if E and max(map(max, E)) == a+b+h-1 else None
def fromg6(s):
    G = nx.from_graph6_bytes(s.encode()); n = G.number_of_nodes(); return [set(G[v]) for v in range(n)], n
if __name__ == '__main__':
    if sys.argv[1] == 'show':
        for s in sys.argv[2:]: A, n = fromg6(s); print(s); print('  ', info(A, n, True))
    if sys.argv[1] == 'gm':
        a, b, h, N, seed = map(int, sys.argv[2:])
        with Pool(12) as P: C = Counter(P.imap_unordered(gm, [(a, b, h, seed*10**6+i) for i in range(N)], 4))
        print('gm', a, b, h, 'samples', N); [print('  ', k, v) for k, v in sorted(C.items(), key=str)]
