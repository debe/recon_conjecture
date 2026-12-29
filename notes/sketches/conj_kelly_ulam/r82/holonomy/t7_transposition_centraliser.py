# T7. "All card maps commute with one involution c" is NOT a death criterion when c has fixed
# points.  Explicit witness on 14 vertices: three paths P4 (Pi1, Pi2, Pi3), a joined to all of
# Pi1, b joined to all of Pi2.  Every card map below fixes a and b, so it commutes with c = (a b);
# each one is a card automorphism of G - z fixing z, and none extends to G.
import itertools
V = list(range(14)); a, b = 12, 13
P = [[0,1,2,3],[4,5,6,7],[8,9,10,11]]
E = set()
for p in P:
    for i in range(3): E.add(frozenset((p[i], p[i+1])))
for v in P[0]: E.add(frozenset((a, v)))
for v in P[1]: E.add(frozenset((b, v)))
def perm(swaps):
    m = {v: v for v in V}
    for (x, y) in swaps: m[x], m[y] = y, x
    return m
theta = {}
for p in P:                                   # the P4 system p-q-r-s: (q s), (r s), (p q), (p r)
    p0, q, r, s = p
    theta[p0] = perm([(q, s)]); theta[q] = perm([(r, s)]); theta[r] = perm([(p0, q)]); theta[s] = perm([(p0, r)])
theta[a] = perm(list(zip(P[0], P[2])))        # exchange Pi1 and Pi3
theta[b] = perm(list(zip(P[1], P[2])))        # exchange Pi2 and Pi3
c = perm([(a, b)])
ok_adm = all((frozenset((u, v)) in E) == (frozenset((theta[z][u], theta[z][v])) in E)
             for z in V for u, v in itertools.combinations(V, 2) if z not in (u, v))
defect = all(any((frozenset((z, u)) in E) != (frozenset((theta[z][z], theta[z][u])) in E) for u in V if u != z) for z in V)
fix = all(theta[z][z] == z for z in V)
comm = all(theta[z][c[v]] == c[theta[z][v]] for z in V for v in V)
c_aut = all((frozenset((u, v)) in E) == (frozenset((c[u], c[v])) in E) for u, v in itertools.combinations(V, 2))
print('admitted by (G, G):', ok_adm, '; every map fixes its hole:', fix, '; defect at every hole:', defect,
      '; every map commutes with c = (a b):', comm, '; c is an automorphism of G:', c_aut)
