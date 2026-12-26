import itertools, networkx as nx, sys
from lin_search2 import with_hubs
from cheap_lib import Prof, span_profile
m = int(sys.argv[1]); hits = 0
for a1h2, b1h2, b2h2, hh, b1h1 in itertools.product((m - 1, m - 2, m - 3), (0, 1), (m, m - 1), (0, 1), (1, 2)):
    hubs = [(2, m, b1h1, m - 1, 0), (a1h2, m, b1h2, b2h2, hh)]
    for dbl in [(), (2, 4, 3, 6), (3, 5, 4, 7), (2, 6, 3, 7), (4, 6, 5, 8), (3, 7, 4, 8), (5, 7, 6, 9)]:
        n, A, tau = with_hubs(m, 1, dbl, hubs)
        try:
            P = Prof(n, A.tolist(), tau)
        except AssertionError:
            continue
        met = P.metric()
        if dbl == ():
            if met != (True, True, 2, 2):
                break
            continue
        if met != (True, True, 2, 2) or not P.H1 or nx.is_forest(P.MG):
            continue
        ranks, _ = span_profile(P, 5)
        print(f"m={m} dbl={dbl} hubs={hubs} n={n} p={P.p} orbits={P.orbits} D={P.D} r={P.r} H1={P.H1} ranks<=5 {ranks}", flush=True)
        hits += 1
        if hits >= 6:
            sys.exit()
