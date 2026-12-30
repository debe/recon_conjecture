"""Round 84, line TWIN: explicit witnesses for question A/C. [script]; exact rational arithmetic.

Run: python3 witness.py            (about a minute)

W1(m)   path P_m substituted into C5 (a module): D2 on both sides, H1, slope-one tree filtration.
W1'(m)  the same with the module destroyed at the two path ends (prime).
G16     the graph of arf_card_sums C3.1 (H1, K_{2,4} ring with negative digons, twins).
G16h    G16 substituted into C5 (D2 on both sides).
No graph is enumerated or sampled; every graph here is written down explicitly.
"""
import sys
from twin_lib import *


def report(name, A, tau, twins=(), kmax=None):
    n = len(A)
    assert is_aut(A, tau), name
    N, r, D, dimU = h1_data(A, tau)
    orbs, Ab = quotient(A, tau)
    F = sum(1 for o in orbs if len(o) == 1)
    I = N - F
    mods = modules(A)
    bases = tree_filtration(Ab, kmax or N)
    dims = [len(b) for b in bases]
    print(f"== {name}: n={n} N={N} |I|={I} |F|={F} edges={sum(map(sum, A)) // 2} graph6={to_graph6(A)}")
    print(f"   diam(G)={diameter(A)} diam(G^c)={diameter(complement(A))}  prime={not mods}"
          f"  (non-trivial modules found: {len(mods)})")
    print(f"   walk rank r={r}  degrees D={D}  dim U={dimU}  H1={'YES' if dimU == N else 'NO'}")
    cr = colour_refinement(A)
    print(f"   stable classes={len(set(cr))} (orbits {N})")
    print(f"   dim P_k, k=0..: {dims}   excess dim P_k-(k+1): {[d - k - 1 for k, d in enumerate(dims)]}")
    idx = {o: i for i, o in enumerate(orbs)}
    for lab, u, v in twins:
        x, y = idx[tuple(sorted({u, tau[u]}))], idx[tuple(sorted({v, tau[v]}))]
        print(f"   twins {lab}: tree depth k={twin_depth(bases, x, y)}  walk depth kappa={walk_depth(Ab, x, y)}"
              f"  deg {sum(A[u])},{sum(A[v])}")
    return orbs, Ab, bases


def path_host(m, prime=False):
    """P_m on 0..m-1, host path h0-h1-h2-h3 on m..m+3, every path vertex joined to h0 and h3."""
    h0, h1, h2, h3 = m, m + 1, m + 2, m + 3
    E = [(i, i + 1) for i in range(m - 1)] + [(h0, h1), (h1, h2), (h2, h3)]
    for i in range(m):
        if not (prime and i == 0):
            E.append((i, h0))
        if not (prime and i == m - 1):
            E.append((i, h3))
    tau = [m - 1 - i for i in range(m)] + [h3, h2, h1, h0]
    return graph(m + 4, E), tau


def g16():
    """arf_card_sums C3.1.  Pairs A0,A1,R0,R0',R1,R1',m (two sheets each), fixed f, f'."""
    names = ["A0", "A1", "R0", "R0p", "R1", "R1p", "m"]
    v = {}
    for i, nm in enumerate(names):
        v[nm, 1], v[nm, -1] = 2 * i, 2 * i + 1
    f, fp = 14, 15
    E = []
    s = {"R0": 1, "R0p": -1, "R1": 1, "R1p": -1}
    for X in s:
        for a in (1, -1):
            E.append((v["A0", a], v[X, a]))          # sigma(A0 X) = +
            E.append((v["A1", a], v[X, a * s[X]]))    # sigma(A1 X) = s(X)
    for Y in ("A0", "A1", "R1"):
        for a in (1, -1):
            for b in (1, -1):
                E.append((v["m", a], v[Y, b]))        # complete blocks
    E.append((v["A1", 1], v["A1", -1]))               # iota_{A1} = 1
    for a in (1, -1):
        E += [(f, v["R0", a]), (f, v["A0", a]), (fp, v["R0p", a]), (fp, v["A1", a])]
    E.append((f, fp))
    tau = [i ^ 1 for i in range(14)] + [f, fp]
    return graph(16, E), tau, v


def substitute_c5(A, tau, sym=True):
    """Join every old vertex to h0 and h3 of a new path h0-h1-h2-h3."""
    n = len(A)
    B = [row + [0] * 4 for row in A] + [[0] * (n + 4) for _ in range(4)]
    h0, h1, h2, h3 = n, n + 1, n + 2, n + 3
    for a, b in [(h0, h1), (h1, h2), (h2, h3)] + [(i, h0) for i in range(n)] + [(i, h3) for i in range(n)]:
        B[a][b] = B[b][a] = 1
    return B, list(tau) + ([h3, h2, h1, h0] if sym else [h0, h1, h2, h3])


def substitute_dom_edge(A, tau):
    """E-leaf analogue: new vertices x, y, z with x ~ every old vertex, x ~ y, y ~ z (dominating edge xy)."""
    n = len(A)
    B = [row + [0] * 3 for row in A] + [[0] * (n + 3) for _ in range(3)]
    x, y, z = n, n + 1, n + 2
    for a, b in [(x, y), (y, z)] + [(i, x) for i in range(n)]:
        B[a][b] = B[b][a] = 1
    return B, list(tau) + [x, y, z]


def has_dominating_edge(A):
    n = len(A)
    return any(A[u][v] and all(w in (u, v) or A[u][w] or A[v][w] for w in range(n))
               for u in range(n) for v in range(u))


def main():
    for m in (10, 14):
        A, tau = path_host(m)
        c = (m - 1) // 2
        report(f"W1({m}) = C5[P_{m}]", A, tau, twins=[("centre", c, c - 1)])
        A, tau = path_host(m, prime=True)
        report(f"W1'({m}) prime variant", A, tau, twins=[("centre", c, c - 1)])
    A, tau, v = g16()
    tw = [("A=(R0,R0')", v["R0", 1], v["R0p", 1]), ("C=(R1,R1')", v["R1", 1], v["R1p", 1])]
    report("G16 (C3.1)", A, tau, twins=tw)
    B, tb = substitute_c5(A, tau)
    report("G16h = C5[G16]", B, tb, twins=tw)
    B, tb = substitute_dom_edge(A, tau)
    report("G16e = G16 inside a dominating-edge host (E-leaf analogue)", B, tb, twins=tw)
    print(f"   dominating edge: {has_dominating_edge(B)}  (diam(G^c) finite means co-connected)")


if __name__ == "__main__":
    sys.exit(main())
