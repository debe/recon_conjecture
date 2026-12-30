#!/usr/bin/env python3
"""Round 88 MOSTBLIND: which subsets of the TRI5 constraints are consistent (debug of tri5.py)."""
import sys, itertools
from mb import Design
def build(holes, matchings, nonm=True, chiinv=False, same_mate=False):
    pairs = [('ta', 'a'), ('tc', 'c'), ('td', 'd')]
    pairs += [(f'y{k}', f'ty{(-k) % 3}') for k in range(3)] + [(f'x{k}', f'tx{(-k) % 3}') for k in range(3)]
    fixed = ['fp', 'm', 'f', 'g'] + [f'n{k}' for k in range(3)] + [f'p{k}' for k in range(3)] + [f'q{k}' for k in range(3)]
    names = [v for p in pairs for v in p] + fixed
    D = Design(names, pairs, Q=[('a', 'c')])
    ysp = [('y0', 'y1', 'y2'), ('ty0', 'ty1', 'ty2')]
    ysp2 = [('y0', 'y2', 'y1'), ('ty0', 'ty2', 'ty1')] if chiinv else ysp
    phi = D.perm(cycles=[('tc', 'c', 'f'), ('td', 'd', 'g'), ('ty0', 'y0', 'n0'), ('ty2', 'y1', 'n1'), ('ty1', 'y2', 'n2'),
                         ('x0', 'x1', 'x2'), ('tx0', 'tx1', 'tx2')])
    psi = D.perm(cycles=[('ta', 'a', 'fp')] + ysp + [('tx0', 'x0', 'p0'), ('tx2', 'x1', 'p1'), ('tx1', 'x2', 'p2')])
    mm = 'fp' if same_mate else 'm'; qq = 'p' if same_mate else 'q'
    chi = D.perm(cycles=[('tc', 'c', 'f'), ('ta', 'a', mm)] + ysp2 + [('tx0', 'x0', qq + '0'), ('tx2', 'x1', qq + '1'), ('tx1', 'x2', qq + '2')])
    chiK = D.comp(chi, D.switch(['c']))
    H = {'phi': ('ta', phi), 'psi': ('tc', psi), 'chi': ('td', chiK)}
    for h in holes:
        u, f = H[h]; D.hole(u, f); D.hole(D.names[D.tau[D.ix[u]]], D.conj(f))
    for x, y in matchings: D.matching(x, y)
    if nonm:
        for q in ['y0', 'y1', 'y2', 'x0', 'x1', 'x2']:
            i, j = D.ix['c'], D.ix[q]; D.S.eq((i, j), (i, D.tau[j]))
    return D
M = [('a', 'c'), ('c', 'd'), ('d', 'y0'), ('y0', 'x0'), ('a', 'x0')]
for opts in ({}, {'chiinv': True}):
    print('options', opts)
    for r in range(1, 4):
        for hs in itertools.combinations(['phi', 'psi', 'chi'], r):
            res = []
            for k in range(len(M) + 1):
                for ms in itertools.combinations(M, k):
                    D = build(hs, ms, **opts)
                    if not D.S.ok: res.append(ms)
            minimal = [ms for ms in res if not any(set(o) < set(ms) for o in res)]
            print('  holes', hs, ' minimal inconsistent matching sets:', minimal)
