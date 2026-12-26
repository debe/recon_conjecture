#!/usr/bin/env python3
"""r56 red-team review: ONE explicit member of the WD family with cyclic M_tau (no enumeration
of graphs). W1 = X1 x K2 (round-55 witness, Schweitzer-Schweitzer minimal asymmetric X1),
vertices 2i+e on Fin 12 with the Lean order, tau = sheet swap (x xor 1).

Encodes the Lean child `walk_diag` literally:
  H1      : integer f orthogonal to all walk vectors and degree-class indicators is
            tau-antisymmetric.  Since every walk/degree vector is tau-invariant, this is
            equivalent to rank(walk + degree vectors) = number of tau-orbits (span = Sym).
  M       : fromRel (i < tau i and j < tau j and not (i~j <-> i~tau j)), symmetrised, loopless.
  B a b   : if a < tau a and b < tau b then [a~b] - [a~tau b] else 0  (diagonal included).
  B^Q a b : (-1 if s(a,b) in Q else 1) * B a b.
  WD      : for all Q subset E(M): (for all k, i: (B^Q)^k i i = B^k i i) -> Q is a cut of M.
The diagonal sequences of B and B^Q (12 x 12) satisfy linear recurrences of order <= 12 each,
so their difference satisfies one of order <= 24: checking k = 0..24 decides "for all k".
"""
import itertools
from fractions import Fraction

X1 = [(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (2, 5)]
m, n = 6, 12
tau = lambda x: x ^ 1
adj = [[False] * n for _ in range(n)]
for (i, j) in X1:                      # all edges negative: 2i ~ 2j+1, 2i+1 ~ 2j
    for e in (0, 1):
        a, b = 2 * i + e, 2 * j + (e ^ 1)
        adj[a][b] = adj[b][a] = True
A = lambda a, b: adj[a][b]
assert all(A(tau(x), tau(y)) == A(x, y) for x in range(n) for y in range(n))
assert all(tau(tau(x)) == x for x in range(n))

def rank(rows):
    rows = [[Fraction(v) for v in r] for r in rows]; rk = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

vecs, w = [], [1] * n
for _ in range(n + 1):
    vecs.append(w[:]); w = [sum(w[y] for y in range(n) if A(x, y)) for x in range(n)]
deg = [sum(A(x, y) for y in range(n)) for x in range(n)]
for d in set(deg): vecs.append([1 if deg[x] == d else 0 for x in range(n)])
orbits = len({min(x, tau(x)) for x in range(n)})
r = rank(vecs)
print('H1: rank(walk+degree) =', r, 'orbits =', orbits); assert r == orbits

rel = lambda i, j: i < tau(i) and j < tau(j) and (A(i, j) != A(i, tau(j)))
ME = sorted({frozenset((i, j)) for i in range(n) for j in range(n) if i != j and (rel(i, j) or rel(j, i))},
            key=sorted)
print('E(M) =', [tuple(sorted(e)) for e in ME])
# cyclic: |E| >= |V(nonisolated)| on a connected support means a cycle; check triangle 0,2,4
assert {frozenset((0, 2)), frozenset((0, 4)), frozenset((2, 4))} <= set(ME)

B = [[(int(A(a, b)) - int(A(a, tau(b)))) if (a < tau(a) and b < tau(b)) else 0 for b in range(n)]
     for a in range(n)]
def mul(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def diags(M_, K=2 * n + 1):
    P = [[int(i == j) for j in range(n)] for i in range(n)]; out = []
    for _ in range(K): out.append([P[i][i] for i in range(n)]); P = mul(P, M_)
    return out
dB = diags(B)
cuts = set()
for S in itertools.product([0, 1], repeat=n):
    cuts.add(frozenset(e for e in ME if len({S[v] for v in e}) == 2))
tie, bad = 0, []
for bits in itertools.product([0, 1], repeat=len(ME)):
    Q = {e for e, b in zip(ME, bits) if b}
    BQ = [[(-1 if frozenset((a, b)) in Q else 1) * B[a][b] for b in range(n)] for a in range(n)]
    if diags(BQ) == dB:
        tie += 1
        if frozenset(Q) not in cuts: bad.append(Q)
print('subsets Q:', 2 ** len(ME), ' with diagonal tie:', tie, ' distinct cuts:', len(cuts),
      ' non-cut ties:', len(bad))
assert not bad and tie == len(cuts)
print('W1 is in the WD family (H1, cyclic M, WD holds; every tie is a cut). OK')
