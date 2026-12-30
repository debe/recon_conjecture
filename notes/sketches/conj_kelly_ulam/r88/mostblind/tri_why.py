#!/usr/bin/env python3
"""Round 88 MOSTBLIND: where does the closed walk i - j - z - c0 - c1 - i fail?
For the natural closing tables (c0 from the list at z, c1 from the list at i) drop holes and matchings and
report the minimal inconsistent combinations."""
import itertools
from mb import Design
from tri_open import cycles, cat, SING, TRIP, base, rep
def build(blocks, table, matchings, holes):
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
    H = {'phi': ('ti', phi), 'psi': ('tj', psi), 'chi': ('tz', D.comp(chi, D.switch(['j'])))}
    for h in holes:
        u, f = H[h]; D.hole(u, f); D.hole(u[1:], D.conj(f))
    for a, b in matchings: D.matching(a, b)
    return D
if __name__ == '__main__':
    cases = [('t', ('Ea+', 'S+', 'S+'), 't', ('S+', 'Ea+', 'Eb+')),
             ('t', ('Ea+', 'F', 'F'), 't', ('S+', 'Ea+', 'Eb+')),
             ('t', ('S+', 'F', 'F'), 't', ('S+', 'Ea+', 'Eb+')),
             ('t', ('Ea+', 'S+', 'S-'), 't', ('S-', 'Ea+', 'Eb+')),
             ('s', ('La+', 'F', 'F'), 't', ('F', 'Ea+', 'Eb+'))]
    for k0, t0, k1, t1 in cases:
        tab = dict(base); tab['c0'] = t0; tab['c1'] = t1
        blocks = [('i', 's'), ('j', 's'), ('z', 's'), ('c0', k0), ('c1', k1)]
        M = [('i', 'j'), ('j', 'z'), ('z', rep('c0', k0)), (rep('c0', k0), rep('c1', k1)), (rep('c1', k1), 'i')]
        print(f"c0 = {k0}:{'/'.join(t0)}  c1 = {k1}:{'/'.join(t1)}")
        for hs in (('phi',), ('psi',), ('chi',), ('phi', 'psi'), ('phi', 'chi'), ('psi', 'chi'), ('phi', 'psi', 'chi')):
            bad = []
            for size in range(0, len(M) + 1):
                for sub in itertools.combinations(M, size):
                    if any(set(b) <= set(sub) for b in bad): continue
                    if not build(blocks, tab, sub, hs).S.ok: bad.append(sub)
            print('   holes', hs, ' minimal inconsistent matching sets:', bad if bad else 'none (consistent)')
