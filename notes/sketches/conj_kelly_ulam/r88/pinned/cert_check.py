"""Direct certificate check (no library): the stored permutation is a card map between K - u and G - u that
moves the widow; twin test; matching neighbours.   usage: cert_check.py <witness with hole/cardmap lines>"""
import sys
L = dict(l.split(' ', 1) for l in open(sys.argv[1]).read().strip().split('\n'))
n = int(L['n']); tau = list(map(int, L['tau'].split())); u = int(L['hole']); f = list(map(int, L['cardmap'].split()))
E = {frozenset(map(int, e.split('-'))) for e in L['edges'].split()}
Q = {frozenset(map(int, e.split('-'))) for e in L['Q'].split()}
G = [[int(frozenset((x, y)) in E) for y in range(n)] for x in range(n)]
rep = [min(v, tau[v]) for v in range(n)]
K = [[G[x][tau[y]] if frozenset((rep[x], rep[y])) in Q else G[x][y] for y in range(n)] for x in range(n)]
a = tau[u]; b = f[a]; c = f.index(a)
assert sorted(f) == list(range(n)) and f[u] == u and a != u
V = [x for x in range(n) if x != u]
print('f : K - u -> G - u isomorphism:', all(K[x][y] == G[f[x]][f[y]] for x in V for y in V))
print('f : G - u -> K - u isomorphism:', all(G[x][y] == K[f[x]][f[y]] for x in V for y in V))
print('hole', u, 'widow', a, 'image b =', b, '(tau b =', tau[b], ') c =', c, ' pinned:', b == a)
print('a, b twins in G - u:', all(G[a][z] == G[b][z] for z in V if z not in (a, b)))
print('matching neighbours of the hole pair:', [j for j in range(n) if j not in (u, a) and tau[j] != j and G[a][j] != G[a][tau[j]]])
print('tears off {u, a, c, tau c}:', [z for z in V if z not in (a, c, tau[c]) and f[tau[z]] != tau[f[z]]])
print('K == G as labelled graphs:', K == G)
