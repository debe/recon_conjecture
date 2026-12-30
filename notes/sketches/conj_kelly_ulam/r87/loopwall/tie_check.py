#!/usr/bin/env python3
"""Round 87 LOOPWALL.  Test of the candidate lemma `pinned_tie` on recorded witnesses (not a search).
For a witness (n / tau / edges) and the swapped block (a0, c0):
  for every moved vertex w: does (A_G^k)[w][w] = (A_K^k)[w][w] hold for all k <= 2n ("tie at w")?
  the signed triangle sum at the pair of a0:  sum over common M-neighbour pairs v of sigma(a0,c0,v).
Own code; exact integers; shares nothing with the Lean file."""
import sys
L = dict(l.split(' ', 1) for l in open(sys.argv[1]).read().strip().split('\n'))
n = int(L['n']); tau = list(map(int, L['tau'].split()))
a0 = int(sys.argv[2]); c0 = int(sys.argv[3])
A = [[0]*n for _ in range(n)]
for e in L['edges'].split():
    x, y = map(int, e.split('-')); A[x][y] = A[y][x] = 1
K = [r[:] for r in A]
for x in (a0, tau[a0]):
    for y in (c0, tau[c0]):
        K[x][y] = K[y][x] = A[x][tau[y]]
def mul(X, Y): return [[sum(X[i][k]*Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def ties(X, Y):
    PX = [[int(i == j) for j in range(n)] for i in range(n)]; PY = [r[:] for r in PX]
    ok = [True]*n; first = [None]*n
    for k in range(1, 2*n + 1):
        PX = mul(PX, X); PY = mul(PY, Y)
        for w in range(n):
            if ok[w] and PX[w][w] != PY[w][w]: ok[w] = False; first[w] = k
    return ok, first
ok, first = ties(A, K)
mv = [x for x in range(n) if tau[x] != x]
print('witness', sys.argv[1], 'n', n, 'block', (a0, c0))
print('moved vertices with the closed-walk tie for all k <= 2n:', [w for w in mv if ok[w]])
print('first failing k at the others:', {w: first[w] for w in mv if not ok[w]})
g = lambda x, y: A[x][y] - A[x][tau[y]]
reps = sorted({min(x, tau[x]) for x in mv})
com = [v for v in reps if v not in (min(a0, tau[a0]), min(c0, tau[c0])) and g(a0, v) and g(c0, v)]
print('common M-neighbour pairs of the block:', com, ' signs sigma(a,c,v):', [g(a0, c0)*g(c0, v)*g(v, a0) for v in com],
      ' sum:', sum(g(a0, c0)*g(c0, v)*g(v, a0) for v in com))
