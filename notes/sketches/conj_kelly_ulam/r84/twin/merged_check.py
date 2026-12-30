"""Round 84 TWIN: sanity check of the reading of `merged_count` (la.lean).  [script], explicit graphs.

For a fixed vertex f of (G, tau) and two pair orbits A1, A2 that lie in one stable colour class of G - f:
    c_f + kappa <= N - 1,
c_f = number of stable classes of G - f counted on orbits, kappa = first walk length separating A1, A2 in G,
N = number of tau-orbits of G.  Test family: G - f = cycle C_2m (tau = reflection without fixed vertex),
f joined to the two vertices of one axis edge.  Not ring-bearing; this only tests the inequality.
"""
from twin_lib import graph, quotient, colour_refinement, delete, walk_depth, h1_data, diameter, complement


def cyc(m):
    n = 2 * m
    E = [(i, (i + 1) % n) for i in range(n)] + [(0, n), (n - 1, n)]
    tau = [n - 1 - i for i in range(n)] + [n]
    return graph(n + 1, E), tau


for m in (5, 8, 11):
    A, tau = cyc(m)
    N, r, D, dimU = h1_data(A, tau)
    orbs, Ab = quotient(A, tau)
    idx = {o: i for i, o in enumerate(orbs)}
    f = 2 * m
    col = colour_refinement(delete(A, f))          # vertices 0..2m-1 keep their names
    cf = len(set(col))
    rows = []
    for j in range(m - 1):
        a1, a2 = idx[tuple(sorted({j, tau[j]}))], idx[tuple(sorted({j + 1, tau[j + 1]}))]
        merged = col[j] == col[j + 1]
        kap = walk_depth(Ab, a1, a2)
        rows.append((j, merged, kap, cf + kap <= N - 1))
    print(f"m={m}: n={2 * m + 1} N={N} H1={'YES' if dimU == N else 'NO'} diam={diameter(A)},{diameter(complement(A))}"
          f" c_f={cf}; (j, merged in G-f, kappa, c_f+kappa<=N-1): {rows}")
