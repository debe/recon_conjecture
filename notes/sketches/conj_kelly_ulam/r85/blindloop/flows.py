#!/usr/bin/env python3
"""Round 85 BLINDLOOP.  Flow criterion on sampled systems.
For the two card maps f (hole 0) and h (hole 2) of a system: N = integer functions on V whose sum over
every f-orbit and over every h-orbit is zero (the cycle space of the bipartite orbit multigraph).
Reports dim N and dim (N cap tau-invariant functions).  The Lean theorem `mutual_flow_anti` says that
under the mutual normal form and H1 the second number is 0.  usage: flows.py <log> [-v]"""
import sys
from bl import parse_sys
P = 1000003
def rank_mod(rows):
    rows = [r[:] for r in rows]; rk = 0; m = len(rows[0]) if rows else 0
    for c in range(m):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]; iv = pow(rows[rk][c], P - 2, P)
        for i in range(rk + 1, len(rows)):
            if rows[i][c] % P:
                f = rows[i][c] * iv % P
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def orbits(n, f):
    seen, out = set(), []
    for v in range(n):
        if v in seen: continue
        o = [v]; seen.add(v); w = f[v]
        while w != v: o.append(w); seen.add(w); w = f[w]
        out.append(o)
    return out
def main():
    tot = {}; seen = set()
    for line in open(sys.argv[1]):
        if not line.startswith('SYS') or line in seen: continue
        seen.add(line)
        n, I, F, tau, holes = parse_sys(line)
        (u0, f), (u1, h) = holes
        rows = [[int(v in o) for v in range(n)] for o in orbits(n, f) + orbits(n, h)]
        dimN = n - rank_mod(rows)
        # tau-invariant functions: coordinates = tau-orbits
        reps = sorted({min(v, tau[v]) for v in range(n)})
        rows2 = [[sum(r[v] for v in {o, tau[o]}) for o in reps] for r in rows]
        dimNt = len(reps) - rank_mod(rows2)
        key = (dimNt > 0)
        tot[key] = tot.get(key, 0) + 1
        if '-v' in sys.argv: print(n, I, F, 'dim N =', dimN, 'dim N^tau =', dimNt)
    print(sys.argv[1], 'systems:', len(seen), ' with a tau-invariant flow:', tot.get(True, 0), ' without:', tot.get(False, 0))
if __name__ == '__main__': main()
