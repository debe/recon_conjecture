import sys
from homsys import *
from fractions import Fraction
emax = int(sys.argv[1])
for e in range(5, emax + 1):
    graphs, reg, dense, rk, piv, M = level(e)
    nc = len(reg.items)
    print(f"e={e}: equations {len(graphs)}, unknowns {nc}, rank {rk}, corank {nc-rk}", flush=True)
    free = [j for j in range(nc) if j not in piv]
    # kernel basis: for each free column f, vector with x_f = 1, x_piv[i] = -M[i][f]
    for f in free[:6]:
        vec = {f: Fraction(1)}
        for i, p in enumerate(piv):
            if M[i][f] != 0: vec[p] = -M[i][f]
        print("  kernel vector:")
        for j, c in sorted(vec.items()):
            print(f"    {c}  * {describe(reg.items[j])}")
