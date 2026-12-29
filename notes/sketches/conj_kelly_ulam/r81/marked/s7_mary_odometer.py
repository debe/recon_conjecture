# S7. m-ary odometer towers (control for the paper claim in marked.md section 4):
#   V = (Z/m)^n, f_z(x): add 1 to digit 0; while the digits seen so far agree with z, add 1 to the next digit.
#   (m = 2 is Stockmeyer's system.)  Orbits of the pair moves on unordered pairs (graphs) and on
#   ordered pairs (tournaments: an invariant tournament exists iff no orbit equals its transpose).
import sys, itertools
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
def run(m, n):
    V = list(itertools.product(range(m), repeat=n)); idx = {v: i for i, v in enumerate(V)}; N = len(V)
    def f(z, x):
        y = list(x)
        for i in range(n):
            y[i] = (x[i] + 1) % m
            if x[i] != z[i]:
                break
        return tuple(y)
    F = [[idx[f(z, x)] for x in V] for z in V]
    assert all(sorted(r) == list(range(N)) for r in F)
    rows, cols = [], []
    for z in range(N):
        for u in range(N):
            for v in range(N):
                if u != v and u != z and v != z:
                    rows.append(u * N + v); cols.append(F[z][u] * N + F[z][v])
    nc, lab = connected_components(coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(N * N, N * N)), directed=False)
    orb = lambda u, v: lab[u * N + v]
    self_transposed = any(orb(u, v) == orb(v, u) for u in range(N) for v in range(N) if u != v)
    cap_t = sum(1 for z in range(N) if any(orb(z, u) != orb(F[z][z], F[z][u]) for u in range(N) if u != z))
    # unordered: merge each orbit with its transpose
    cap_g = sum(1 for z in range(N) if any(
        orb(z, u) not in (orb(F[z][z], F[z][u]), orb(F[z][u], F[z][z])) and
        orb(u, z) not in (orb(F[z][z], F[z][u]), orb(F[z][u], F[z][z])) for u in range(N) if u != z))
    shared = sum(1 for z in range(N) for y in range(z + 1, N) if F[z] == F[y])
    print(f'm={m} n={n} ({N} points): pairs of holes with the same card map: {shared}; '
          f'tournament-type relation possible: {not self_transposed}; holes that can carry a defect: '
          f'ordered pairs {cap_t}/{N}, unordered pairs {cap_g}/{N}')
for m, n in ((2, 3), (2, 4), (3, 2), (3, 3), (4, 2), (5, 2)):
    run(m, n)
