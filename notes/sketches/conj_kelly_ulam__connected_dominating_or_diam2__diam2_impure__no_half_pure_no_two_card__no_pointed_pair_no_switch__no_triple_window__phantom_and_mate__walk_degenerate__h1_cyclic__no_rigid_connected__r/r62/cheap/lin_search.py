#!/usr/bin/env python3
"""Round 62, line CHEAP: construction attempt for a leaf-clause graph with slow rank growth of the rooted-count
span (threshold-type structure, so s' is a constant fraction of n).  Script only; construction search stopped at
the first hits, not an enumeration.

Positions 1..m on two sides U, V.  U-U: i + j > m.  V-V: i + j <= m.  U-V: i + j > m + c.  Some U positions are
doubled into tau-pairs (twins), and the blocks between consecutive doubled positions of a 4-cycle are replaced by
perfect-matching blocks (so MG contains that 4-cycle)."""
import sys, itertools
import numpy as np, networkx as nx
from cheap_lib import Prof, span_profile


def build(m, c, dbl, sideV_dbl=()):
    verts = []  # (side, pos, copy)
    for i in range(1, m + 1):
        verts.append((0, i, 0))
        if i in dbl:
            verts.append((0, i, 1))
    for j in range(1, m + 1):
        verts.append((1, j, 0))
    # order: pairs first
    pairs = [(v, (v[0], v[1], 1)) for v in verts if v[2] == 0 and v[0] == 0 and v[1] in dbl]
    order = [x for pr in pairs for x in pr] + [v for v in verts if not (v[0] == 0 and v[1] in dbl)]
    n = len(order); idx = {v: k for k, v in enumerate(order)}
    cyc = list(dbl)
    match = {frozenset((cyc[k], cyc[(k + 1) % len(cyc)])) for k in range(len(cyc))} if len(cyc) >= 3 else set()
    A = np.zeros((n, n), dtype=int)
    for x, y in itertools.combinations(order, 2):
        (sx, ix, cx), (sy, iy, cy) = x, y
        if sx == 0 and sy == 0:
            if ix == iy:
                e = 0
            elif frozenset((ix, iy)) in match:
                e = int(cx == cy)
            else:
                e = int(ix + iy > m)
        elif sx == 1 and sy == 1:
            e = int(ix + iy <= m)
        else:
            e = int(ix + iy > m + c)
        A[idx[x], idx[y]] = A[idx[y], idx[x]] = e
    p = len(pairs)
    tau = [k ^ 1 if k < 2 * p else k for k in range(n)]
    return n, A, tau


if __name__ == "__main__":
    hits = 0
    for m in range(8, 15):
        for c in (-2, -1, 0, 1, 2):
            for dbl in itertools.permutations(range(2, m), 4):
                if dbl[0] != min(dbl) or dbl[1] > dbl[3]:
                    continue
                n, A, tau = build(m, c, dbl)
                try:
                    P = Prof(n, A.tolist(), tau)
                except AssertionError:
                    continue
                if not P.H1 or P.metric() != (True, True, 2, 2) or nx.is_forest(P.MG):
                    continue
                ranks, _ = span_profile(P, 5)
                print(f"m={m} c={c} dbl={dbl} n={n} p={P.p} orbits={P.orbits} D={P.D} r={P.r} ranks<=5 {ranks}"
                      f" graph6 {nx.to_graph6_bytes(nx.from_numpy_array(A), header=False).decode().strip()}", flush=True)
                hits += 1
                break
            if hits >= 6:
                sys.exit()
