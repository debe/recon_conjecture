#!/usr/bin/env python3
"""Round 88 MOSTBLIND: open chains  w - x - i - j - z - y  with the forced A4 pattern on i and j
(i: H/La+/Lb+, j: La+/H/Lb+, z: La+/F/H; columns phi/psi/chi).  Which block types can be attached?
Types as in tri_types.py.  Output: the consistent types of y (at z), of x (at i), and of w behind each x."""
import sys, itertools
from mb import Design
SING = ['F', 'La+', 'La-', 'Lb+', 'Lb-']
TRIP = ['F', 'S+', 'S-', 'Ea+', 'Ea-', 'Eb+', 'Eb-']
def cat(t): return 'F' if t == 'F' else ('S' if t[0] == 'S' else ('H' if t == 'H' else 'L'))
def cycles(B, kind, t):
    if t in ('F', 'H'): return []
    inv = t.endswith('-')
    if kind == 's': c = [(f't{B}', B, f'{B}{t[1]}')]
    elif t[0] == 'S': c = [(f'{B}0', f'{B}1', f'{B}2'), (f't{B}0', f't{B}1', f't{B}2')]
    else:
        s = t[1]; c = [(f't{B}0', f'{B}0', f'{B}{s}0'), (f't{B}2', f'{B}1', f'{B}{s}1'), (f't{B}1', f'{B}2', f'{B}{s}2')]
    return [tuple(reversed(x)) for x in c] if inv else c
def build(blocks, table, matchings):
    pairs = []; fixed = []
    for B, kind in blocks:
        ts = table[B]
        if kind == 's':
            pairs.append((f't{B}', B))
            for s in 'ab':
                if any(t[:2] == 'L' + s for t in ts): fixed.append(f'{B}{s}')
        else:
            pairs += [(f'{B}{k}', f't{B}{(-k) % 3}') for k in range(3)]
            for s in 'ab':
                if any(t[:2] == 'E' + s for t in ts): fixed += [f'{B}{s}{k}' for k in range(3)]
    D = Design([v for p in pairs for v in p] + fixed, pairs, Q=[('i', 'j')])
    maps = []
    for mu in range(3):
        cyc = []
        for B, kind in blocks: cyc += cycles(B, kind, table[B][mu])
        maps.append(D.perm(cycles=cyc))
    phi, psi, chi = maps
    chiK = D.comp(chi, D.switch(['j']))
    for u, f in (('ti', phi), ('tj', psi), ('tz', chiK)):
        D.hole(u, f); D.hole(u[1:], D.conj(f))
    for a, b in matchings: D.matching(a, b)
    return D
base = {'i': ('H', 'La+', 'Lb+'), 'j': ('La+', 'H', 'Lb+'), 'z': ('La+', 'F', 'H')}
core = [('i', 's'), ('j', 's'), ('z', 's')]
rep = lambda B, kind: B if kind == 's' else B + '0'
if __name__ == '__main__':
    xs = []
    for kind in 'st':
        for t in itertools.product(SING if kind == 's' else TRIP, repeat=3):
            if cat(t[0]) == 'L' or cat(t[1]) == 'F' or cat(t[2]) == 'F': continue
            tab = dict(base); tab['x'] = t
            if build(core + [('x', kind)], tab, [('i', 'j'), ('j', 'z'), (rep('x', kind), 'i')]).S.ok: xs.append((kind, t))
    print('x at i:', [k + ':' + '/'.join(t) for k, t in xs])
    for kx, tx in xs:
        if tx[1].endswith('-'): continue       # one orientation is enough
        for kw in 'st':
            res = []
            for t in itertools.product(SING if kw == 's' else TRIP, repeat=3):
                if any({cat(t[m]), cat(tx[m])} == {'L', 'F'} for m in range(3)): continue
                tab = dict(base); tab['x'] = tx; tab['w'] = t
                D = build(core + [('x', kx), ('w', kw)], tab, [('i', 'j'), ('j', 'z'), (rep('x', kx), 'i'), (rep('w', kw), rep('x', kx))])
                if D.S.ok: res.append('/'.join(t))
            print(f'  behind x = {kx}:{"/".join(tx)}:  w kind {kw}: {res}')
