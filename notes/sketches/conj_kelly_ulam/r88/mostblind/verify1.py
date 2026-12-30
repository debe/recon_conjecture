#!/usr/bin/env python3
"""Round 88 MOSTBLIND: first check of a witness with r84/marking/mlib.py (networkx VF2, exact rank).
usage: verify1.py <witness>"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'r84', 'marking'))
from mlib import TG
lines = dict(l.split(' ', 1) for l in open(sys.argv[1]).read().strip().split('\n'))
n = int(lines['n']); tau = list(map(int, lines['tau'].split()))
names = lines['names'].split()
E = [tuple(map(int, e.split('-'))) for e in lines['edges'].split()]
Q = [tuple(sorted(map(int, e.split('-')))) for e in lines['Q'].split()]
T = TG(n, E, tau, names)
rk, orb = T.h1()
print(f'n={n} edges={len(T.E)} orbits={orb} rank={rk} H1={rk == orb} metric(G conn, Gc conn, diam, diam c)={T.metric()}')
print('Q cut:', T.is_cut(Q), ' K iso G:', T.iso(Q))
bl = T.blind(Q)
print(f'blind holes ({len(bl)} of {n}):', [names[x] for x in bl])
for x in bl:
    maps = T.card_maps(Q, x, limit=20)
    print(f'   hole {names[x]}: {len(maps)} card map(s) (limit 20); widow fixed in {sum(1 for g in maps if tau[x] == x or g[tau[x]] == tau[x])};'
          f' widow image(s): {sorted({names[g[tau[x]]] for g in maps if tau[x] != x})}')
