#!/usr/bin/env python3
"""Round 88 MOSTBLIND: consistency test of the compiled lemma `fixed_blind_of_card_h1` on a witness.
For every tau-fixed vertex x: exact H1 rank of G with x isolated (rank = number of orbits means H1),
next to blindness of the hole x.  The lemma predicts: blind and K not iso G  =>  H1 fails.
usage: m1_h1.py <witness>"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'r84', 'marking'))
from mlib import TG
lines = dict(l.split(' ', 1) for l in open(sys.argv[1]).read().strip().split('\n'))
n = int(lines['n']); tau = list(map(int, lines['tau'].split())); names = lines['names'].split()
E = [tuple(map(int, e.split('-'))) for e in lines['edges'].split()]
Q = [tuple(sorted(map(int, e.split('-')))) for e in lines['Q'].split()]
T = TG(n, E, tau, names); bl = set(T.blind(Q))
bad = 0
for x in range(n):
    if tau[x] != x: continue
    Tx = TG(n, [e for e in E if x not in e], tau, names)
    rk, orb = Tx.h1()
    ok = (rk == orb)
    if ok and x in bl: bad += 1
    print(f'  fixed {names[x]:>6}: blind={x in bl!s:5}  H1 of G with it isolated: rank {rk} of {orb} -> {ok}')
print('violations of the lemma:', bad)
