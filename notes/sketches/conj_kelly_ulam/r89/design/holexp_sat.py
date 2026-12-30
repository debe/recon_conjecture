#!/usr/bin/env python3
"""Round 89 DESIGN: kill test for HolExp. For a named permutation group A on n points: is there a system f_z in A,
sigma(z)=f_z(z) bijective, all f_z card maps G-z -> K-sigma z, with a defect at every hole?  (needs python-sat)"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153, Glucose4
def close(gens):
    n = len(gens[0]); e = tuple(range(n)); S = {e}; fr = [e]
    while fr:
        nf = []
        for a in fr:
            for g in gens:
                b = tuple(g[a[i]] for i in range(n))
                if b not in S: S.add(b); nf.append(b)
        fr = nf
    return sorted(S)
def solve(A, limit):
    n = len(A[0]); c = itertools.count(1); prs = list(itertools.combinations(range(n), 2))
    G = {p: next(c) for p in prs}; K = {p: next(c) for p in prs}; o = lambda a, b: (a, b) if a < b else (b, a)
    F = [[next(c) for _ in A] for _ in range(n)]; s = Glucose4()
    e = A.index(tuple(range(n))); s.add_clause([F[0][e]])          # normal form f_0 = 1
    for z in range(n):
        s.add_clause(F[z])
        for i, g in enumerate(A):
            f = F[z][i]; D = []
            for u, v in prs:
                a, b = G[u, v], K[o(g[u], g[v])]
                if z in (u, v): d = next(c); D.append(d); s.add_clause([-d, a, b]); s.add_clause([-d, -a, -b])
                else: s.add_clause([-f, -a, b]); s.add_clause([-f, a, -b])
            s.add_clause([-f] + D)
    for t in range(n):
        T = [next(c) for _ in range(n)]
        for z in range(n):
            for i, g in enumerate(A):
                if g[z] == t: s.add_clause([-F[z][i], T[z]])
        for z, w in itertools.combinations(range(n), 2): s.add_clause([-T[z], -T[w]])
    tm = threading.Timer(limit, s.interrupt); tm.start()
    r = s.solve_limited(expect_interrupt=True); tm.cancel(); return r
def mob(q, mats, inf=True):                                         # action on PG(1,p), p prime
    def act(m, x):
        a, b, cc, d = m
        if x == q: return q if cc == 0 else a * pow(cc, -1, q) % q
        den = (cc * x + d) % q
        return q if den == 0 else (a * x + b) * pow(den, -1, q) % q
    return [tuple(act(m, x) for x in range(q + 1)) for m in mats]
def cat(*ps):
    out = []; 
    for p in ps: k = len(out); out += [k + x for x in p]
    return tuple(out)
def pairs(p): L = list(itertools.combinations(range(len(p)), 2)); return tuple(L.index(tuple(sorted((p[a], p[b])))) for a, b in L)
I4 = (0, 1, 2, 3); a4, b4 = (1, 2, 3, 0), (1, 0, 2, 3); a5, b5 = (1, 2, 3, 4, 0), (1, 0, 2, 3, 4)
v1, v2 = (1, 0, 3, 2), (2, 3, 0, 1); I5 = tuple(range(5))
f7a, f7b = tuple((x + 1) % 7 for x in range(7)), tuple([0, 1, 4, 3, 2, 6, 5])   # translation; see order printed
aff = lambda f: tuple(3 * ((f(x, y))[0] % 3) + (f(x, y))[1] % 3 for x in range(3) for y in range(3))
GR = {
 'S4 on 4 (control)': [a4, b4], 'S5 on 5 (control)': [a5, b5],
 'S4 diag 4+4': [cat(a4, a4), cat(b4, b4)], 'S4 diag 4+4+4': [cat(a4, a4, a4), cat(b4, b4, b4)],
 'S4 on 6 pairs': [pairs(a4), pairs(b4)], 'S4 on 4+6': [cat(a4, pairs(a4)), cat(b4, pairs(b4))],
 'S4 on 4+3': [cat(a4, (0, 2, 1)), cat(b4, (1, 0, 2))],
 'S4xS4 over S3, 4+4': [cat(a4, a4), cat(b4, b4), cat(v1, I4), cat(v2, I4)],
 'S5 diag 5+5': [cat(a5, a5), cat(b5, b5)], 'S5 on 10 pairs': [pairs(a5), pairs(b5)], 'S5 on 5+10': [cat(a5, pairs(a5)), cat(b5, pairs(b5))],
 'PGL(2,5) on 6': mob(5, [(1, 1, 0, 1), (2, 0, 0, 1), (0, 1, 1, 0)]),
 'PGL(2,7) on 8': mob(7, [(1, 1, 0, 1), (3, 0, 0, 1), (0, 1, 1, 0)]), 'PSL(2,7) on 8': mob(7, [(1, 1, 0, 1), (2, 0, 0, 1), (0, 6, 1, 0)]),
 'PGL(2,11) on 12': mob(11, [(1, 1, 0, 1), (2, 0, 0, 1), (0, 1, 1, 0)]),
 'AGL(2,3) on 9': [aff(lambda x, y: (x + 1, y)), aff(lambda x, y: (x + y, y)), aff(lambda x, y: (y, x)), aff(lambda x, y: (2 * x, y))],
 'S3 wr S2 on 9 grid': [aff(lambda x, y: (x + 1, y)), aff(lambda x, y: (2 * x, y)), aff(lambda x, y: (y, x))],
}
for name, g in GR.items():
    A = close(g); n = len(A[0]); t = time.time(); r = solve(A, 25 if len(sys.argv) < 2 else float(sys.argv[1]))
    print(f"{name}: n={n} |A|={len(A)} 2^n={2**n} {'below' if len(A) < 2**n else 'above'} -> "
          f"{'ALIVE' if r else 'none' if r is False else 'timeout'} ({time.time()-t:.1f}s)", flush=True)
