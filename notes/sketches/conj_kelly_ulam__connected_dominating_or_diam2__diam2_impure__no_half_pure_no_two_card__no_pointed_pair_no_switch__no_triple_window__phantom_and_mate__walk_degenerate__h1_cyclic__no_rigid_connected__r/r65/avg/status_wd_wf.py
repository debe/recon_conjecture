#!/usr/bin/env python3
"""WD / WF status of ONE explicit graph (script only).  For every nonempty set Q of MG edges modulo cuts
(only when the cycle space is small: dimension <= 12), report whether Q is diagonal-tied (pmlib.diag_tie:
diag((B^Q)^k) = diag(B^k) for all k <= 2n+1; a tied non-cut Q refutes WDCond) and, for tied Q, the number of
cards G - v, G^Q - v that are NOT fractionally isomorphic (0 = the WF hypothesis holds for Q).
Usage: status_wd_wf.py <g6> <npairs>"""
import sys, itertools
import networkx as nx
from avg_lib import prof_from_g6
sys.path.insert(0, __import__('avg_lib').RDIR + "/r61_pm_leaf")
from pmlib import card_frac_separated
arg = sys.argv[1]
try: s = open(arg).read().strip()
except (FileNotFoundError, OSError): s = arg
P = prof_from_g6(s, int(sys.argv[2]))
T = nx.minimum_spanning_tree(P.MG) if P.medges else nx.Graph()
co = [e for e in P.medges if not T.has_edge(*e)]   # cotree edges: representatives of Q modulo cuts
print(f"n={P.n} |E(MG)|={len(P.medges)} cycle-space dimension={len(co)}")
assert len(co) <= 12
tied = []
for r in range(1, len(co) + 1):
    for Q in itertools.combinations(co, r):
        assert not P.is_cut(Q)
        if P.diag_tie(Q) is None: tied.append(Q)
print(f"non-cut classes: {2**len(co)-1}; diagonal-tied: {len(tied)} => WDCond for tau: {len(tied) == 0}")
for Q in tied[:4]:
    bad = card_frac_separated(P, Q)
    print(f"  tied Q={list(Q)}: Q-odd girth {P.odd_girth(Q)}; cards not fractionally isomorphic: {len(bad)} of {P.n} (0 = WF hypothesis)")
