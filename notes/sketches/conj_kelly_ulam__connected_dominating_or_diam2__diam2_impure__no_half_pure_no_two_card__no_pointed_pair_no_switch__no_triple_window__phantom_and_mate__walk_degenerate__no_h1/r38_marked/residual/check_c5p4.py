"""Control for r38 residual notebook, Claims A, B, F and Example X.
One hand-built graph: J = C_5[P_4] (lexicographic product, 20 vertices), no enumeration.
Checks: J and its complement connected; an explicit non-extending card automorphism at
every vertex (card-rigid nowhere); Gamma = Z_2 wr D_5 of order 320 acts by automorphisms;
for one explicit C and A = rot(C): gap, both diameters <= 2 for G = G(A, C, 0),
number of symmetrised orbitals on Omega, trace injectivity off each copy,
J-degree gap (Claim A) and typed interlacing at every vertex (Claim B).
"""
from itertools import combinations, product

K, P = 5, 4
W = [(i, p) for i in range(K) for p in range(P)]
idx = {w: n for n, w in enumerate(W)}

def adjJ(u, v):
    if u == v:
        return False
    (i, p), (j, q) = u, v
    if i == j:
        return abs(p - q) == 1
    return (i - j) % K in (1, K - 1)

N = {w: frozenset(u for u in W if adjJ(w, u)) for w in W}

def connected(vs, adj):
    vs = list(vs); seen = {vs[0]}; st = [vs[0]]
    while st:
        a = st.pop()
        for b in vs:
            if b not in seen and adj(a, b):
                seen.add(b); st.append(b)
    return len(seen) == len(vs)

print('J connected:', connected(W, adjJ), ' J^c connected:',
      connected(W, lambda a, b: a != b and not adjJ(a, b)))
print('J-degrees:', sorted(set(len(N[w]) for w in W)))

# card-rigid nowhere: explicit automorphism of J - z not preserving N(z)
def is_aut_of_card(z, f):
    V = [w for w in W if w != z]
    return all(adjJ(u, v) == adjJ(f[u], f[v]) for u, v in combinations(V, 2))

crn = True
for z in W:
    i, p = z
    rest = [q for q in range(P) if q != p]
    # the non-trivial automorphism of P_4 - p on the copy of z
    if p in (0, 3):          # P_3 left: reverse it
        m = {rest[0]: rest[2], rest[1]: rest[1], rest[2]: rest[0]}
    elif p == 1:             # {0} + {2,3}: swap 2,3
        m = {0: 0, 2: 3, 3: 2}
    else:                    # {0,1} + {3}: swap 0,1
        m = {0: 1, 1: 0, 3: 3}
    f = {w: ((w[0], m[w[1]]) if w[0] == i else w) for w in W if w != z}
    ok = is_aut_of_card(z, f) and frozenset(f[u] for u in N[z]) != N[z]
    crn = crn and ok
print('explicit non-extending card automorphism at every vertex:', crn)

# Gamma generators
def rot(w): return ((w[0] + 1) % K, w[1])
def refl(w): return ((-w[0]) % K, w[1])
def flip(i):
    return lambda w: (w[0], P - 1 - w[1]) if w[0] == i else w
gens = [rot, refl] + [flip(i) for i in range(K)]
for g in gens:
    assert all(adjJ(u, v) == adjJ(g(u), g(v)) for u, v in combinations(W, 2))
# close the group as permutation tuples
def as_perm(g): return tuple(idx[g(w)] for w in W)
gp = [as_perm(g) for g in gens]
ident = tuple(range(len(W)))
group = {ident}; frontier = [ident]
while frontier:
    new = []
    for h in frontier:
        for g in gp:
            c = tuple(g[h[k]] for k in range(len(W)))
            if c not in group:
                group.add(c); new.append(c)
    frontier = new
print('|Gamma| generated:', len(group))

def act(g, X): return frozenset(W[g[idx[w]]] for w in X)

C = frozenset([(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (3, 1)])
A = frozenset(rot(w) for w in C)
Omega = {act(g, C) for g in group}
print('d = |C| =', len(C), ' |Omega| =', len(Omega), ' A != C:', A != C)
pairs = {}
for X in Omega:
    if X == C: continue
    key = None
    orb = frozenset(frozenset([act(g, X), act(g, C)]) for g in group)
    pairs.setdefault(orb, []).append(X)
print('symmetrised orbitals off the diagonal:', len(pairs),
      ' intersection sizes:', sorted(len(v[0] & C) for v in pairs.values()))
for i in range(K):
    Mi = frozenset((i, p) for p in range(P))
    tr = {X - Mi for X in Omega}
    print('  trace off copy', i, 'injective on Omega:', len(tr) == len(Omega))

# G = G(A, C, 0)
eps = 0
V = W + ['x', 'y']
def adjG(u, v):
    if u == v: return False
    if u in ('x', 'y') and v in ('x', 'y'): return eps == 1
    if u == 'x': return v in A
    if v == 'x': return u in A
    if u == 'y': return v in C
    if v == 'y': return u in C
    return adjJ(u, v)
deg = {v: sum(adjG(v, u) for u in V) for v in V}
delta = deg['x']
print('delta =', delta, ' deg y =', deg['y'], ' W-degrees in G:', sorted(set(deg[w] for w in W)),
      ' gap:', all(deg[w] not in (delta - 1, delta, delta + 1) for w in W))
def diam2(adj):
    for u, v in combinations(V, 2):
        if not adj(u, v) and not any(adj(u, t) and adj(t, v) for t in V):
            return False
    return True
print('diam(G) <= 2:', diam2(adjG), ' diam(G^c) <= 2:',
      diam2(lambda u, v: u != v and not adjG(u, v)))
# Claim A
print('Claim A: no J-degree delta-1:', all(len(N[w]) != delta - 1 for w in W))
# Claim B: typed interlacing at every z (side, 4-type, deg+ , deg-)
Wp = frozenset(w for w in W if len(N[w]) >= delta)
def kappa(w):
    return (w in Wp, (w in A, w in C), len(N[w] & Wp), len(N[w] - Wp))
def interlaced(z):
    s = (1, 0) if z in Wp else (0, 1)
    for w in N[z]:
        kw = kappa(w)
        for u in W:
            if u == z or u in N[z]: continue
            ku = kappa(u)
            if kw[:2] == ku[:2] and (kw[2] - ku[2], kw[3] - ku[3]) == s:
                return True
    return False
il = [interlaced(z) for z in W]
print('Claim B: typed-interlaced vertices:', sum(il), 'of', len(W),
      ' (a non-interlaced vertex makes J marked-card-rigid there)')
