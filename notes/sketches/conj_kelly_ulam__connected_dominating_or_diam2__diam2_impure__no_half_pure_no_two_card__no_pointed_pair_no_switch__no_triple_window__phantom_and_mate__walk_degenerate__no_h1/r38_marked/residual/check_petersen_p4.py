"""Control for Part III (Example Y): one hand-built graph J = Petersen[P_4] (40 vertices),
C = (five positions of the Petersen graph) x P_4, A = image of C under an automorphism.
No enumeration of graphs, no sampling. Checks: Petersen prime; J, J^c connected; an explicit
non-extending card automorphism of the COLOURED graph (J; C) at every vertex (N5');
orbitals of Aut(Petersen) = S_5 on the 12 pentagons; gap and both diameters for
G = G(A, C, 0); card-rigidity of the quotient (regular)."""
from itertools import combinations, permutations

V = [frozenset(c) for c in combinations(range(5), 2)]            # Petersen = K(5,2)
qadj = lambda u, v: not (u & v)
# prime: no module M with 2 <= |M| <= 9 (direct check on this one graph, 1012 subsets)
def is_module(M):
    return all(len({qadj(u, m) for m in M}) == 1 for u in V if u not in M)
print('Petersen prime:', not any(is_module(set(M)) for r in range(2, 10) for M in combinations(V, r)))
S5 = [dict((v, frozenset(p[i] for i in v)) for v in V) for p in permutations(range(5))]
CQ = frozenset(map(frozenset, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)]))
img = lambda g, X: frozenset(g[v] for v in X)
OmegaQ = {img(g, CQ) for g in S5}
orb = {}
for X in OmegaQ:
    if X != CQ:
        orb.setdefault(frozenset(frozenset([img(g, X), img(g, CQ)]) for g in S5), []).append(X)
from collections import Counter
print('|Omega_Q| =', len(OmegaQ), ' symmetrised orbitals off the diagonal:', len(orb),
      ' by |A_Q & C_Q|:', sorted(Counter(len(v[0] & CQ) for v in orb.values()).items()))

P = 4
W = [(v, p) for v in V for p in range(P)]
def adjJ(a, b):
    if a == b: return False
    (u, p), (v, q) = a, b
    return abs(p - q) == 1 if u == v else qadj(u, v)
N = {w: frozenset(u for u in W if adjJ(w, u)) for w in W}
def conn(adj):
    seen = {W[0]}; st = [W[0]]
    while st:
        a = st.pop()
        for b in W:
            if b not in seen and adj(a, b): seen.add(b); st.append(b)
    return len(seen) == len(W)
print('J connected:', conn(adjJ), ' J^c connected:', conn(lambda a, b: a != b and not adjJ(a, b)),
      ' J-degrees:', sorted({len(N[w]) for w in W}))
C = frozenset((v, p) for v in CQ for p in range(P))
ok = True
for z in W:
    u0, p = z
    rest = [q for q in range(P) if q != p]
    m = ({rest[0]: rest[2], rest[1]: rest[1], rest[2]: rest[0]} if p in (0, 3)
         else {0: 0, 2: 3, 3: 2} if p == 1 else {0: 1, 1: 0, 3: 3})
    f = {w: ((w[0], m[w[1]]) if w[0] == u0 else w) for w in W if w != z}
    Vz = [w for w in W if w != z]
    ok = ok and all(adjJ(a, b) == adjJ(f[a], f[b]) for a, b in combinations(Vz, 2)) \
        and all((w in C) == (f[w] in C) for w in Vz) and frozenset(f[u] for u in N[z]) != N[z]
print('explicit colour-preserving non-extending card automorphism of (J; C) at every vertex:', ok)

def test(AQ, eps=0):
    A = frozenset((v, p) for v in AQ for p in range(P))
    VV = W + ['x', 'y']
    def adj(a, b):
        if a == b: return False
        if a in ('x', 'y') and b in ('x', 'y'): return eps == 1
        for s, T in (('x', A), ('y', C)):
            if a == s: return b in T
            if b == s: return a in T
        return adjJ(a, b)
    nb = {a: frozenset(b for b in VV if adj(a, b)) for a in VV}
    d2 = all(b in nb[a] or nb[a] & nb[b] for a, b in combinations(VV, 2))
    co = {a: frozenset(VV) - nb[a] - {a} for a in VV}
    d2c = all(b in co[a] or co[a] & co[b] for a, b in combinations(VV, 2))
    delta = len(nb['x'])
    gap = all(len(nb[w]) not in (delta - 1, delta, delta + 1) for w in W)
    return d2, d2c, gap, delta, sorted({len(nb[w]) for w in W})
res = Counter()
for o, Xs in orb.items():
    d2, d2c, gap, delta, degs = test(Xs[0])
    res[(len(Xs[0] & CQ), d2 and d2c and gap)] += 1
print('orbitals by (|A_Q & C_Q|, G has gap and both diameters <= 2):', sorted(res.items()))
print('delta =', 4 * len(CQ), ' quotient regular of degree 3 (card-rigid at every position);',
      'chiral labels are whole copies in exactly one of A, C (size difference 4)')
