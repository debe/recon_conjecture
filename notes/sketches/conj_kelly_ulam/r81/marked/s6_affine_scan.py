# S6. Design D4: affine card systems on Z/N ("2-adic Cayley" for N = 2^n, "Paley-type" for N prime).
#   f_z(x) = sigma(z) + alpha * (x - z),  sigma(z) = beta * z + c,  alpha, beta units mod N.
# A graph admits the system iff it is a union of pair orbits; tameness and colour classes as in S4.
# usage: python3 s6_affine_scan.py N
import sys
from math import gcd
import numpy as np
from collections import Counter
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
N = int(sys.argv[1])
X = np.arange(N)
iu, iv = np.triu_indices(N, 1)
npairs = len(iu)
PI = np.zeros((N, N), dtype=np.int64); PI[iu, iv] = np.arange(npairs); PI[iv, iu] = np.arange(npairs)
units = [a for a in range(1, N) if gcd(a, N) == 1]
stat = Counter(); cands = []
for al in units:
    for be in units:
        for c in range(N):
            F = (be * X[:, None] + c + al * (X[None, :] - X[:, None])) % N      # F[z][x]
            rows, cols = [], []
            for z in range(N):
                keep = (iu != z) & (iv != z)
                rows.append(PI[iu[keep], iv[keep]]); cols.append(PI[F[z][iu[keep]], F[z][iv[keep]]])
            rows = np.concatenate(rows); cols = np.concatenate(cols)
            nc, lab = connected_components(coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(npairs, npairs)), directed=False)
            capable = sum(1 for z in range(N)
                          if np.any(lab[PI[z, X[X != z]]] != lab[PI[F[z][z], F[z][X[X != z]]]]))
            r = np.repeat(X, N).reshape(N, N).T.ravel(); cc = F.ravel() + N
            ncol, _ = connected_components(coo_matrix((np.ones(len(r)), (r, cc)), shape=(2 * N, 2 * N)), directed=False)
            key = ('all holes defect-capable' if capable == N else ('some holes capable' if capable else 'tame'),
                   'colours>1' if ncol > 1 else 'colours=1', 'alpha=beta (one shared map)' if al == be else 'alpha!=beta')
            stat[key] += 1
            if capable == N and ncol > 1:
                cands.append((al, be, c, nc, ncol))
print(f'N={N}: {len(units) ** 2 * N} affine systems')
for k, v in sorted(stat.items()):
    print('  ', k, v)
print('candidates (every hole defect-capable, more than one colour class):', cands[:10], len(cands))
