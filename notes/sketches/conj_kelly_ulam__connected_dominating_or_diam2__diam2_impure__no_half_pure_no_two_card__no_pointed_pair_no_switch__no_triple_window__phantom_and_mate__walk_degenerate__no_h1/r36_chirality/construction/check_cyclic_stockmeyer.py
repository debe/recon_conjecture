# Orbit-form analogue of CS for tournaments, one named family.
# R_m(T_n; pat): m (odd) copies of Stockmeyer's (T_n; odd, even) in a circle; for 1 <= d <= (m-1)/2,
# u_i -> v_{i+d} iff (col u == col v) == pat (otherwise v_{i+d} -> u_i).  The rotation r of the
# copies is an automorphism, so every pair (A, C) = (r^s C, C) satisfies the orbit hypothesis.
# Colour classes tried: all unions C of the 2m blocks (copy i, parity), all shifts s.
# Reported: |Aut|, and the largest number of common ordered-coloured cards over the pairs with
# A != C.  A tournament has odd-order Aut, so any pair with all cards common would refute the
# tournament analogue of CS in its orbit form.
import itertools
from cstruct import *

def odd(z):
    s = 1 if z > 0 else -1
    z = abs(z)
    while z % 2 == 0:
        z //= 2
    return s * z

def ring(n, m, pat):
    p = 2 ** n
    N = m * p
    arc = lambda a, b: a != b and odd(b - a) % 4 == 1
    M = [[0] * N for _ in range(N)]
    for i in range(m):
        for a in range(p):
            for b in range(p):
                if arc(a + 1, b + 1):
                    M[i * p + a][i * p + b] = 1
            for d in range(1, (m - 1) // 2 + 1):
                j = (i + d) % m
                for b in range(p):
                    if ((a % 2 == b % 2) == pat):
                        M[i * p + a][j * p + b] = 1
                    else:
                        M[j * p + b][i * p + a] = 1
    assert all(M[x][y] + M[y][x] == 1 for x in range(N) for y in range(N) if x != y)
    return (M, [0] * N), p

for m, n, pat in [(3, 1, True), (3, 1, False), (3, 2, True), (3, 2, False), (3, 3, True), (3, 3, False),
                  (5, 1, True), (5, 1, False)]:
    S, p = ring(n, m, pat)
    N = m * p
    blocks = [(i, e) for i in range(m) for e in (0, 1)]
    bset = lambda i, e: {i * p + a for a in range(p) if a % 2 == e}
    best = 0; arg = None; full = []
    seen = set()
    for r in range(1, len(blocks)):
        for Cb in itertools.combinations(blocks, r):
            C = set().union(*(bset(i, e) for i, e in Cb))
            for s in range(1, m):
                A = {((x // p + s) % m) * p + x % p for x in C}
                if A == C:
                    continue
                key = (frozenset(A), frozenset(C))
                if key in seen or (key[1], key[0]) in seen:
                    continue
                seen.add(key)
                cc = common_cards(bicolour(S, A, C), bicolour(S, C, A))
                if cc > best:
                    best, arg = cc, (Cb, s)
                if cc == N:
                    full.append((Cb, s))
    print(f'm={m} copies of T_{n}, pattern {"same" if pat else "diff"}: order {N}, |Aut| = {count_isos(S, S, 100000)}, '
          f'pairs tried {len(seen)}, max common coloured cards {best}/{N} at {arg}; all-common pairs: {full}')
