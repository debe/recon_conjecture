"""Round 84 TWIN: W2(m), a prime variant of W1(m) = C5[P_m]. [script], exact arithmetic.

P_m on 0..m-1; host path h0-h1-h2-h3; every path vertex joined to h0 and h3; one extra pair z, z':
z ~ p_0, h0, h1, z' and z' ~ p_{m-1}, h3, h2, z.  tau = reflection (p_i <-> p_{m-1-i}, h0<->h3, h1<->h2, z<->z').
"""
from twin_lib import *
from witness import report


def w2(m):
    h0, h1, h2, h3, z, zp = range(m, m + 6)
    E = [(i, i + 1) for i in range(m - 1)] + [(h0, h1), (h1, h2), (h2, h3)]
    E += [(i, h0) for i in range(m)] + [(i, h3) for i in range(m)]
    E += [(z, 0), (z, h0), (z, h1), (z, zp), (zp, m - 1), (zp, h3), (zp, h2)]
    tau = [m - 1 - i for i in range(m)] + [h3, h2, h1, h0, zp, z]
    return graph(m + 6, E), tau


def main():
    for m in (10, 12, 14, 16, 20):
        A, tau = w2(m)
        c = (m - 1) // 2
        report(f"W2({m})", A, tau, twins=[("x_c|x_c-1", c, c - 1), ("x_c-1|x_c-2", c - 1, c - 2),
                                          ("x_c-2|x_c-3", c - 2, c - 3)])
        # matching graph on the pair orbits: a block with exactly two edges
        orbs = [o for o in orbits(tau) if len(o) == 2]
        medges = [(i, j) for i in range(len(orbs)) for j in range(i + 1, len(orbs))
                  if sum(A[u][v] for u in orbs[i] for v in orbs[j]) == 2]
        comp = list(range(len(orbs)))
        def find(x):
            while comp[x] != x:
                x = comp[x]
            return x
        for i, j in medges:
            comp[find(i)] = find(j)
        ncomp = len({find(i) for i in range(len(orbs))})
        print(f"   matching graph: {len(orbs)} pairs, {len(medges)} edges, {ncomp} components, cycle rank {len(medges) - len(orbs) + ncomp}")


if __name__ == "__main__":
    main()
