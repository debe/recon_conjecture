#!/usr/bin/env python3
"""Round 61: construct ONE graph in the stage-1 regime (1+3D+r<=n, H1, diam 2/2) that keeps the signed
matching structure of W2 (matrix B on the 8 representatives, inner edges, hence the non-cut diagonal-tied Q)
and has only D = 2 distinct degrees, constant on each side of the bipartite matching graph K_{4,4}.
Only the complete/empty blocks between pairs that are not MG-adjacent, the fixed vertices and their
attachments are re-chosen (seeded random completion; first hit is printed).  No enumeration of graphs for
the conjecture; this is a search for one calibration witness.  Usage: python3 build_witness.py [seed] [f]"""
import os, sys, random, itertools
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof

G2 = nx.from_graph6_bytes(b"R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO")
A2 = nx.to_numpy_array(G2, nodelist=range(19), dtype=int)
tau2 = [x ^ 1 if x < 16 else x for x in range(19)]
P2 = Prof(19, A2.tolist(), tau2)
reps = P2.reps                      # 0,2,...,14
side = nx.bipartite.color(P2.MG)    # MG = K_{4,4}
X = [a for a in reps if side[a] == 0]; Y = [a for a in reps if side[a] == 1]
assert len(X) == 4 and len(Y) == 4 and len(P2.medges) == 16


def build(seed, f):
    rnd = random.Random(seed)
    n = 16 + f
    for attempt in range(200000):
        A = np.zeros((n, n), dtype=int)
        A[:16, :16] = A2[:16, :16]
        # re-choose the homogeneous blocks inside each side
        for S in (X, Y):
            for a, b in itertools.combinations(S, 2):
                v = rnd.randint(0, 1)
                for x in (a, a + 1):
                    for y in (b, b + 1):
                        A[x, y] = A[y, x] = v
        base = A[:16, :16].sum(1)
        assert all(base[a] == base[a + 1] for a in reps)
        dX = rnd.randint(max(base[a] for a in X), min(base[a] for a in X) + f) if max(base[a] for a in X) <= min(base[a] for a in X) + f else None
        dY = rnd.randint(max(base[a] for a in Y), min(base[a] for a in Y) + f) if max(base[a] for a in Y) <= min(base[a] for a in Y) + f else None
        if dX is None or dY is None:
            continue
        for a in reps:
            need = (dX if a in X else dY) - base[a]
            for j in rnd.sample(range(f), need):
                for x in (a, a + 1):
                    A[x, 16 + j] = A[16 + j, x] = 1
        vals = {dX, dY}
        if len(vals) == 1:
            vals = vals | {rnd.choice([dX - 2, dX - 1, dX + 1, dX + 2])}
        # fixed-fixed edges: random, then accept only if all fixed degrees land in vals
        for i, j in itertools.combinations(range(f), 2):
            A[16 + i, 16 + j] = A[16 + j, 16 + i] = rnd.randint(0, 1)
        deg = A.sum(1)
        if not all(deg[16 + j] in vals for j in range(f)):
            continue
        if len(set(deg.tolist())) != 2:
            continue
        tau = [x ^ 1 if x < 16 else x for x in range(n)]
        P = Prof(n, A.tolist(), tau)
        if not P.H1:
            continue
        m = P.metric()
        if m != (True, True, 2, 2):
            continue
        if not (1 + 3 * P.D + P.M <= n):
            continue
        return attempt, P
    return None, None


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    f = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    att, P = build(seed, f)
    if P is None:
        print("no hit"); sys.exit(1)
    G = P.graph()
    print("seed", seed, "f", f, "attempt", att)
    print("graph6", nx.to_graph6_bytes(G, header=False).decode().strip())
    print("n", P.n, "p", P.p, "D", P.D, "degrees", P.degvals, "r", P.r, "rankW", P.rankW, "orbits", P.orbits, "H1", P.H1, "metric", P.metric())
    print("deg per rep X", [P.deg[a] for a in X], "Y", [P.deg[a] for a in Y], "fixed", [P.deg[v] for v in P.fixed])
