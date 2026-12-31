"""(a) card walk corank <= dim W - 1 at x outside X0 when psi is irreducible; (b) step 8: eigenvector w of the card matrix
in the -1 space of a card automorphism (K = G, Q = 1, so C = P^-1) whose eigenvalue is a MAIN eigenvalue of G with (R1)_x != 0 there."""
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from core import *
viol = tot = 0; eq = 0; hits = []; bad6 = []; autn = 0
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 3: continue
    A = [set(G[v]) for v in range(n)]
    free, bas = null(walks(A, n), n); c = len(bas)
    if c < 2: continue
    ir, psi = irreducible(restrict(mat(A, n), free, bas))
    if not ir: continue
    PU = proj(bas, n); phi = charp(mat(A, n)); mu = sp.div(phi, psi)[0]
    for x in range(n):
        if PU[x][x] == 0: continue
        fx, bx = null(walks(A, n, x)+[[int(i == x) for i in range(n)]], n); tot += 1
        viol += len(bx) > n-c-1; eq += len(bx) == n-c-1
        H = G.subgraph([v for v in range(n) if v != x]).copy()
        for f in nx.isomorphism.GraphMatcher(H, H).isomorphisms_iter():
            if all(f[v] == v for v in f): continue
            autn += 1
            if any(f[f[v]] != v for v in f): bad6.append((nx.to_graph6_bytes(G, header=False).decode().strip(), x)); continue
            fr, N = null([[int(i == v)+int(i == f[v]) for i in range(n)] for v in f]+[[int(i == x) for i in range(n)]], n)
            pN = charp(restrict(mat(A, n, x), fr, N)); g = sp.gcd(pN, phi)
            if g.degree() > 0: hits.append((nx.to_graph6_bytes(G, header=False).decode().strip(), x, str(g.as_expr()), str(psi.as_expr()), f))
print('pairs (G,x) x outside X0:', tot, 'violations of corank bound', viol, 'equality', eq)
print('non-trivial card automorphisms', autn, 'not involutive (would contradict step 1)', len(bad6))
print('step 8: N_x shares an eigenvalue with A_G:', len(hits)); [print('  ', h) for h in hits[:6]]
