#!/usr/bin/env python3
"""Round 88 MOSTBLIND: closed walks i - j - z - c0 - c1 - c2 - i (r = 3) for three consecutive blind pairs.
Sound pruning: a consistent closed table restricts to consistent open chains, so c2 is taken from the list
'x at i' and c1 from the list 'w behind x' of tri_open.py, and c0 from the list 'y at z'.
usage: tri_close3.py"""
import itertools
from tri_open import build, base, core, rep, cat, SING, TRIP
def lst(kind): return list(itertools.product(SING if kind == 's' else TRIP, repeat=3))
Y = []; X = []
for kind in 'st':
    for t in lst(kind):
        tab = dict(base); tab['y'] = t
        if not (cat(t[0]) == 'F' or cat(t[1]) == 'L' or cat(t[2]) == 'L') and \
           build(core + [('y', kind)], tab, [('i', 'j'), ('j', 'z'), ('z', rep('y', kind))]).S.ok: Y.append((kind, t))
        tab = dict(base); tab['x'] = t
        if not (cat(t[0]) == 'L' or cat(t[1]) == 'F' or cat(t[2]) == 'F') and \
           build(core + [('x', kind)], tab, [('i', 'j'), ('j', 'z'), (rep('x', kind), 'i')]).S.ok: X.append((kind, t))
print('types of c0 (at z):', len(Y), ' types of c2 (at i):', len(X))
tested = 0; good = []
for k2, t2 in X:
    W = []
    for k1 in 'st':
        for t1 in lst(k1):
            if any({cat(t1[m]), cat(t2[m])} == {'L', 'F'} for m in range(3)): continue
            tab = dict(base); tab['x'] = t2; tab['w'] = t1
            if build(core + [('x', k2), ('w', k1)], tab,
                     [('i', 'j'), ('j', 'z'), (rep('x', k2), 'i'), (rep('w', k1), rep('x', k2))]).S.ok: W.append((k1, t1))
    for k1, t1 in W:
        for k0, t0 in Y:
            if any({cat(t0[m]), cat(t1[m])} == {'L', 'F'} for m in range(3)): continue
            tested += 1
            tab = dict(base); tab['c0'] = t0; tab['c1'] = t1; tab['c2'] = t2
            D = build(core + [('c0', k0), ('c1', k1), ('c2', k2)], tab,
                      [('i', 'j'), ('j', 'z'), ('z', rep('c0', k0)), (rep('c0', k0), rep('c1', k1)),
                       (rep('c1', k1), rep('c2', k2)), (rep('c2', k2), 'i')])
            if D.S.ok: good.append((k0, t0, k1, t1, k2, t2))
print('closed tables tested after pruning:', tested, ' consistent:', len(good))
for g in good[:20]: print('  ', g)
