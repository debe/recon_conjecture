#!/usr/bin/env python3
"""Round 88 MOSTBLIND: the local rule behind the failure of three consecutive blind pairs.
Two blocks B, C joined by ONE matching, the two card maps psi (hole tj) and chi (hole tz, twist moved to j z),
no other matching forced.  B is a two-mate block (psi and chi are lines with different mates).
Output: the (psi, chi) types of C for which the system is consistent."""
import itertools
from tri_why import build
from tri_open import SING, TRIP, base, rep, cat
def two_mate(kind):
    L = 'L' if kind == 's' else 'E'
    return [(f'{L}{s}{o1}', f'{L}{t}{o2}') for s, t in (('a', 'b'), ('b', 'a')) for o1 in '+-' for o2 in '+-']
def is_two_mate(t): return cat(t[0]) == 'L' and cat(t[1]) == 'L' and t[0][1] != t[1][1]
for kB in 'st':
    for tB in two_mate(kB):
        for kC in 'st':
            ok = []
            for tC in itertools.product(SING if kC == 's' else TRIP, repeat=2):
                tab = dict(base); tab['B'] = ('F',) + tB; tab['C'] = ('F',) + tC
                D = build([('i', 's'), ('j', 's'), ('z', 's'), ('B', kB), ('C', kC)], tab,
                          [(rep('B', kB), rep('C', kC))], ('psi', 'chi'))
                if D.S.ok: ok.append(tC)
            bad = [t for t in ok if not is_two_mate(t)]
            print(f'B = {kB}:{"/".join(tB)}  C kind {kC}: consistent types {len(ok)}, of which not two-mate: {bad}')
