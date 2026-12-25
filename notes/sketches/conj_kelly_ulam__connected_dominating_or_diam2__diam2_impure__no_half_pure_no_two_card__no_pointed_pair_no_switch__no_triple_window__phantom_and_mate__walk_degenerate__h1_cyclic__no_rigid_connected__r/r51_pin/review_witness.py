"""Red-team check (round 51 review): one explicit graph in PinX but not in Pin.

Not an enumeration. It evaluates the class texts `Pin` (verbatim text of the checked
`...__p`) and `PinX` (draft `r51_pin.lean`) on ONE hand-built graph, by brute force over
all permutations. Faithfulness notes are inline; every conjunct is quantified exactly as in
the Lean text (tau ranges over all permutations of Fin n; u over all tau-moved vertices).

Integral H1 is evaluated as: every tau-symmetric rational vector lies in the rational span of
the walk vectors A^k 1 (k < n suffices, Cayley-Hamilton) and the degree-class indicators.
This is equivalent to the Lean text: the Lean kernel condition is linear, its rational
solution space has an integer basis, and (span W u D)-perp is inside the antisymmetric space
iff the symmetric space (the perp of the antisymmetric one) is inside span(W u D).
"""
import itertools
from fractions import Fraction

def rank(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    r = 0
    if not m:
        return 0
    cols = len(m[0])
    for c in range(cols):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c] / m[r][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
    return r

class G:
    def __init__(self, n, edges):
        self.n = n
        self.adj = [[False] * n for _ in range(n)]
        for a, b in edges:
            self.adj[a][b] = self.adj[b][a] = True
    def deg(self, x, S=None):
        S = range(self.n) if S is None else S
        return sum(1 for y in S if self.adj[x][y])

def is_aut(g, p, S):
    return all(g.adj[x][y] == g.adj[p[x]][p[y]] for x in S for y in S)

def autos(g, S):
    S = list(S)
    for img in itertools.permutations(S):
        p = dict(zip(S, img))
        if is_aut(g, p, S):
            yield p

def iso_exists(g, S1, S2):
    S1, S2 = list(S1), list(S2)
    if len(S1) != len(S2):
        return False
    d1 = sorted(g.deg(x, S1) for x in S1)
    d2 = sorted(g.deg(x, S2) for x in S2)
    if d1 != d2:
        return False
    for img in itertools.permutations(S2):
        p = dict(zip(S1, img))
        if all(g.adj[x][y] == g.adj[p[x]][p[y]] for x in S1 for y in S1):
            return True
    return False

def h1(g, tau):
    n = g.n
    vecs = []
    w = [1] * n
    for _ in range(n + 1):
        vecs.append(list(w))
        w = [sum(w[y] for y in range(n) if g.adj[x][y]) for x in range(n)]
    for d in set(g.deg(x) for x in range(n)):
        vecs.append([1 if g.deg(x) == d else 0 for x in range(n)])
    orbits = {frozenset((x, tau[x])) for x in range(n)}
    sym = [[1 if x in o else 0 for x in range(n)] for o in orbits]
    return rank(vecs) == rank(vecs + sym)

def order(p, S):
    k, q = 1, dict(p)
    while any(q[x] != x for x in S):
        q = {x: p[q[x]] for x in S}
        k += 1
    return k

def inv(p):
    return {v: k for k, v in p.items()}

def conds(g, tau, u):
    """Return (p1, p2, p3, p3x) at (tau, u); requires tau u != u."""
    n = g.n
    tu = tau[u]
    U = [x for x in range(n) if x not in (u, tu)]
    # p1: decorated quotient of the other orbits is rigid
    orbs = sorted({frozenset((x, tau[x])) for x in U}, key=sorted)
    blk = lambda P, R: sum(1 for x in P for y in R if g.adj[x][y])
    p1 = True
    for e in itertools.permutations(range(len(orbs))):
        if e == tuple(range(len(orbs))):
            continue
        if all(len(orbs[i]) == len(orbs[e[i]]) for i in range(len(orbs))) and all(
                blk(orbs[i], orbs[j]) == blk(orbs[e[i]], orbs[e[j]])
                for i in range(len(orbs)) for j in range(len(orbs))):
            p1 = False
            break
    # p2: in G - u, t u is the only b with (G-u)-b iso (G-u)-tu
    V1 = [x for x in range(n) if x != u]
    p2 = all(b == tu or not iso_exists(g, [x for x in V1 if x != b], [x for x in V1 if x != tu])
             for b in V1)
    # automorphisms of X = G[U], odd order, inverted by T (kappa T kappa = T)
    ks = [k for k in autos(g, U) if order(k, U) % 2 == 1
          and all(k[tau[k[x]]] == tau[x] for x in U)]
    p3 = all(g.deg(k[x]) % 2 == g.deg(x) % 2 for k in ks for x in U)
    A = {x for x in U if g.adj[tu][x]}
    Lset = {x for x in U if g.adj[u][x] != g.adj[tu][x]}
    p3x = True
    for k in ks:
        ki = inv(k)
        # Lean: A(kappa^{-1} x) <-> not (A x <-> J x), so J x = A x xor A(kappa^{-1} x)
        J = {x for x in U if (x in A) != (ki[x] in A)}
        if J and all((tau[x] in J) == (x in J) for x in U) and J <= Lset:
            p3x = False
    return p1, p2, p3, p3x, len(ks)

def report(name, g):
    n = g.n
    print("==", name, "n =", n)
    taus = [p for p in autos(g, range(n)) if all(p[p[x]] == x for x in range(n))]
    pin = pinx = False
    for tau in taus:
        if not h1(g, tau):
            continue
        for u in range(n):
            if tau[u] == u:
                continue
            p1, p2, p3, p3x, nk = conds(g, tau, u)
            print("  H1 tau", [tau[x] for x in range(n)], "u", u,
                  "p1", p1, "p2", p2, "p3", p3, "p3x", p3x, "#kappa", nk)
            pin |= p1 and p2 and p3
            pinx |= p1 and p2 and p3x
    print("  Pin:", pin, " PinX:", pinx)

if __name__ == "__main__":
    # X = net (triangle 0,1,2 with pendants 3-0, 4-1, 5-2); u = 6, t u = 7.
    # tau = (0 1)(3 4)(6 7).  A = N(t u) cap X = {0, 3, 5}; N(u) cap X = tau A = {1, 4, 5}.
    base = [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)]
    for uu in (False, True):
        e = base + [(7, 0), (7, 3), (7, 5), (6, 1), (6, 4), (6, 5)] + ([(6, 7)] if uu else [])
        report("net + pair, u~tu=%s" % uu, G(8, e))
    # The core plus one tau-fixed vertex 8 adjacent to all of X = {0..5} (kappa-compatible),
    # not adjacent to u = 6 or t u = 7, and u not adjacent to t u.  Found by a short random
    # search over kappa-compatible one/two-vertex extensions (tools: networkx), re-checked here
    # by plain brute force over all 9! permutations.
    e9 = base + [(7, 0), (7, 3), (7, 5), (6, 1), (6, 4), (6, 5)] + [(8, x) for x in range(6)]
    report("core + apex 8 over X", G(9, e9))
    # Non-implication p1 & p2 & H1 =/=> p3x at a fixed triple: same X (net + apex 8), but
    # A = N(t u) cap X = {0}, N(u) cap X = {1}.  At (tau, u = 6): H1, p1, p2 hold, p3x fails
    # (kappa = (0 1 2)(3 4 5) or its inverse, J = {0, 1}).
    e9o = base + [(8, x) for x in range(6)] + [(7, 0), (6, 1)]
    g = G(9, e9o)
    tau = {i: v for i, v in enumerate([1, 0, 2, 4, 3, 5, 7, 6, 8])}
    print("== obstructed triple: H1", h1(g, tau), "(p1, p2, p3, p3x, #kappa) =", conds(g, tau, 6))
