#!/usr/bin/env python3
"""Round 75 (line RIGID): independent re-check of the explicit graph TW4 (no import of the
round-44 evaluator).  graph6 PQYWOKB?~~~~roro}]^feKK{ , n = 17.
Checks, with exact rational arithmetic (sympy):
  1. G and its complement are connected with diameter <= 2;
  2. tau = (0 1)(2 3)...(14 15), 16 fixed, is an involutive automorphism;
  3. integral H1 for tau: every f orthogonal to all walk vectors A^k 1 (k < n suffices by
     Cayley-Hamilton) and to all degree-class indicators is tau-antisymmetric, i.e. the left
     kernel of [walk vectors | degree indicators] is contained in {f : f o tau = -f};
  4. the matching graph (i < tau i, j < tau j, not (i~j <-> i~tau j)) contains a cycle;
  5. the tau-orbits {8,9}, {10,11}, {12,13}, {14,15} are twin pairs (equal neighbourhoods
     outside the pair).
With the compiled lemma `not_rigidTriple_of_four_twins` (r75_rigid.lean), 5 gives: TW4 has no
rigid triple.  Evidence about the candidate Prop `ResidualRigidTriple`, not a result.
Usage: python3 verify_tw4.py
"""
import itertools
import sympy as sp

G6 = 'PQYWOKB?~~~~roro}]^feKK{'


def from_g6(s):
    data = [ord(c) - 63 for c in s]
    n = data[0]
    bits = []
    for d in data[1:]:
        bits += [(d >> i) & 1 for i in (5, 4, 3, 2, 1, 0)]
    adj = [[0] * n for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i][j] = adj[j][i] = 1
            k += 1
    return n, adj


def diam(adj):
    n = len(adj)
    worst = 0
    for s in range(n):
        dist = {s: 0}
        todo = [s]
        while todo:
            nxt = []
            for x in todo:
                for y in range(n):
                    if adj[x][y] and y not in dist:
                        dist[y] = dist[x] + 1
                        nxt.append(y)
            todo = nxt
        if len(dist) < n:
            return None
        worst = max(worst, max(dist.values()))
    return worst


n, adj = from_g6(G6)
comp = [[0 if i == j else 1 - adj[i][j] for j in range(n)] for i in range(n)]
print('n', n, 'edges', sum(map(sum, adj)) // 2, ' diam', diam(adj), ' co-diam', diam(comp))
tau = [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 16]
print('tau involutive automorphism:',
      all(tau[tau[x]] == x for x in range(n)) and
      all(adj[tau[x]][tau[y]] == adj[x][y] for x in range(n) for y in range(n)))
A = sp.Matrix(adj)
one = sp.ones(n, 1)
cols = [one]
for k in range(1, n):
    cols.append(A * cols[-1])
deg = [sum(r) for r in adj]
for d in sorted(set(deg)):
    cols.append(sp.Matrix([1 if deg[x] == d else 0 for x in range(n)]))
U = sp.Matrix.hstack(*cols)                     # n x (n + #degree classes)
ker = U.T.nullspace()                           # f with f^T U = 0
anti = all(all(f[tau[x]] == -f[x] for x in range(n)) for f in ker)
orbits = len({frozenset((x, tau[x])) for x in range(n)})
print('rank U', U.rank(), ' tau-orbits', orbits, ' dim kernel', len(ker),
      ' kernel tau-antisymmetric (integral H1):', anti)
reps = [i for i in range(n) if i < tau[i]]
E = [(i, j) for i, j in itertools.combinations(reps, 2) if adj[i][j] != adj[i][tau[j]]]
parent = {r: r for r in reps}


def find(x):
    while parent[x] != x:
        x = parent[x]
    return x


cyc = False
for i, j in E:
    a, b = find(i), find(j)
    if a == b:
        cyc = True
    else:
        parent[a] = b
print('matching graph edges', E, ' has a cycle:', cyc)
tw = [(a, tau[a]) for a in reps
      if all(adj[a][t] == adj[tau[a]][t] for t in range(n) if t not in (a, tau[a]))]
print('twin tau-orbits:', tw)
