#!/usr/bin/env python3
"""Round 62, line SEP: construct ONE calibration graph W8 with UNIFORM decoration.

It keeps the signed matching structure of W2 / W7 (matrix B on the 8 representatives: the signed K_{4,4}
of a 4 x 4 Hadamard matrix, no inner edges) and makes every homogeneous block between two pairs on the
same side of K_{4,4} equal to the constant vX (side X) or vY (side Y).  Only the fixed vertices and their
attachments are random (seeded; the first hit is printed).  Accepted only if: tau involutive automorphism,
H1 (rank form), exactly 2 distinct degrees, diam G = diam Gc = 2, stage-1 regime 1 + 3D + max(r, D) <= n.
One witness, no enumeration.  Usage: python3 build_w8.py [seed] [f] [vX] [vY]"""
import os, sys, random, itertools
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof

G2 = nx.from_graph6_bytes(b"R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO")
A2 = nx.to_numpy_array(G2, nodelist=range(19), dtype=int)
reps = list(range(0, 16, 2))
X = [0, 2, 4, 6]; Y = [8, 10, 12, 14]


def build(seed, f, vX, vY, tries=400000):
    rnd = random.Random(seed)
    n = 16 + f
    base0 = np.zeros((n, n), dtype=int)
    for a in X:
        for b in Y:
            for x in (a, a + 1):
                for y in (b, b + 1):
                    base0[x, y] = base0[y, x] = A2[x, y]
    for S, v in ((X, vX), (Y, vY)):
        for a, b in itertools.combinations(S, 2):
            for x in (a, a + 1):
                for y in (b, b + 1):
                    base0[x, y] = base0[y, x] = v
    for attempt in range(tries):
        A = base0.copy()
        # every pair of side X gets tX fixed neighbours, every pair of side Y gets tY (degrees constant per side)
        tX = rnd.randint(1, f - 1); tY = rnd.randint(1, f - 1)
        for a in reps:
            for j in rnd.sample(range(f), tX if a in X else tY):
                for x in (a, a + 1):
                    A[x, 16 + j] = A[16 + j, x] = 1
        for i, j in itertools.combinations(range(f), 2):
            A[16 + i, 16 + j] = A[16 + j, 16 + i] = rnd.randint(0, 1)
        deg = A.sum(1)
        if len(set(deg.tolist())) != 2:
            continue
        tau = [x ^ 1 if x < 16 else x for x in range(n)]
        P = Prof(n, A.tolist(), tau)
        if not P.H1:
            continue
        if P.metric() != (True, True, 2, 2):
            continue
        if not (1 + 3 * P.D + P.M <= n):
            continue
        return attempt, P
    return None, None


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    f = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    vX = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    vY = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    att, P = build(seed, f, vX, vY)
    if P is None:
        print("no hit"); sys.exit(1)
    G = P.graph()
    print("seed", seed, "f", f, "vX", vX, "vY", vY, "attempt", att)
    print("graph6", nx.to_graph6_bytes(G, header=False).decode().strip())
    print("n", P.n, "p", P.p, "D", P.D, "degrees", P.degvals, "r", P.r, "rankW", P.rankW, "orbits", P.orbits,
          "H1", P.H1, "metric", P.metric())
    print("fixed attachments (reps):", {v: [a for a in reps if P.A[a, v]] for v in P.fixed})
