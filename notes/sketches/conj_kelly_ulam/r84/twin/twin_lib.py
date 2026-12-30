"""Round 84, line TWIN: exact helpers (rational arithmetic, no sampling, no enumeration).

Everything here is a [script] check of explicit witnesses; nothing is a ledger result.
Graphs are 0/1 adjacency matrices (lists of lists); tau is a list (a permutation of range(n)).
"""
from fractions import Fraction
from itertools import combinations


def rank(rows):
    """Exact rank of a list of rational vectors."""
    rows = [[Fraction(x) for x in r] for r in rows if any(r)]
    rk, col, ncol = 0, 0, len(rows[0]) if rows else 0
    while rk < len(rows) and col < ncol:
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        p = rows[rk][col]
        rows[rk] = [x / p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                c = rows[i][col]
                rows[i] = [a - c * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk


class Basis:
    """Incremental exact row space."""

    def __init__(self, dim):
        self.dim = dim
        self.rows = []  # reduced rows, each with a pivot column
        self.piv = []

    def reduce(self, v):
        v = [Fraction(x) for x in v]
        for r, p in zip(self.rows, self.piv):
            if v[p] != 0:
                c = v[p]
                v = [a - c * b for a, b in zip(v, r)]
        return v

    def add(self, v):
        v = self.reduce(v)
        p = next((i for i, x in enumerate(v) if x != 0), None)
        if p is None:
            return False
        v = [x / v[p] for x in v]
        for i, r in enumerate(self.rows):
            if r[p] != 0:
                c = r[p]
                self.rows[i] = [a - c * b for a, b in zip(r, v)]
        self.rows.append(v)
        self.piv.append(p)
        return True

    def contains(self, v):
        return not any(self.reduce(v))

    def __len__(self):
        return len(self.rows)


def graph(n, edges):
    A = [[0] * n for _ in range(n)]
    for u, v in edges:
        assert u != v
        A[u][v] = A[v][u] = 1
    return A


def complement(A):
    n = len(A)
    return [[0 if i == j else 1 - A[i][j] for j in range(n)] for i in range(n)]


def diameter(A):
    n = len(A)
    best = 0
    for s in range(n):
        dist = {s: 0}
        front = [s]
        while front:
            nxt = []
            for u in front:
                for v in range(n):
                    if A[u][v] and v not in dist:
                        dist[v] = dist[u] + 1
                        nxt.append(v)
            front = nxt
        if len(dist) < n:
            return None
        best = max(best, max(dist.values()))
    return best


def is_aut(A, tau):
    n = len(A)
    return all(A[tau[i]][tau[j]] == A[i][j] for i in range(n) for j in range(n)) and \
        all(tau[tau[i]] == i for i in range(n))


def orbits(tau):
    return sorted({tuple(sorted({i, tau[i]})) for i in range(len(tau))})


def quotient(A, tau):
    """Orbits and the quotient matrix Abar[x][y] = number of neighbours in orbit y of a vertex of x."""
    orbs = orbits(tau)
    Ab = [[sum(A[x[0]][v] for v in y) for y in orbs] for x in orbs]
    return orbs, Ab


def matvec(M, v):
    return [sum(a * b for a, b in zip(row, v)) for row in M]


def walk_vectors(Ab, kmax):
    N = len(Ab)
    w = [Fraction(1)] * N
    out = [w]
    for _ in range(kmax):
        w = matvec(Ab, w)
        out.append(w)
    return out


def h1_data(A, tau):
    """Returns (N, r, D, dim U). H1 (rational, equivalently the integral annihilator form) iff dim U == N."""
    orbs, Ab = quotient(A, tau)
    N = len(orbs)
    W = walk_vectors(Ab, N)
    degs = [sum(A[x[0]]) for x in orbs]
    ind = [[1 if d == dd else 0 for d in degs] for dd in sorted(set(degs))]
    return N, rank(W), len(ind), rank(W + ind)


def modules(A):
    """All non-trivial modules found as closures of pairs (enough to decide primality)."""
    n = len(A)
    found = set()
    for u, v in combinations(range(n), 2):
        M = {u, v}
        changed = True
        while changed:
            changed = False
            for z in range(n):
                if z in M:
                    continue
                vals = {A[z][m] for m in M}
                if len(vals) > 1:
                    M.add(z)
                    changed = True
        if len(M) < n:
            found.add(frozenset(M))
    return found


def tree_filtration(Ab, kmax):
    """dims of P_k (span of rooted tree counts with <= k edges) on orbit functions, and bases.

    P_0 = <1>; P_k is spanned by P_{k-1}, Abar P_{k-1}, and the products P_a * P_b (a + b = k, a, b >= 1).
    Returns the list of Basis objects (index k).
    """
    N = len(Ab)
    gens = [[[Fraction(1)] * N]]  # generators of level k (a spanning list)
    bases = [Basis(N)]
    bases[0].add(gens[0][0])
    for k in range(1, kmax + 1):
        B = Basis(N)
        new = []
        for g in gens[k - 1]:
            if B.add(g):
                new.append(g)
        for g in gens[k - 1]:
            h = matvec(Ab, g)
            if B.add(h):
                new.append(h)
        for a in range(1, k // 2 + 1):
            for g in gens[a]:
                for h in gens[k - a]:
                    p = [x * y for x, y in zip(g, h)]
                    if B.add(p):
                        new.append(p)
        gens.append(new)
        bases.append(B)
        if len(B) == N:
            break
    return bases


def twin_depth(bases, x, y):
    """Least k such that some g in P_k has g(x) != g(y); None if never within the computed range."""
    for k, B in enumerate(bases):
        if any(r[x] != r[y] for r in B.rows):
            return k
    return None


def walk_depth(Ab, x, y):
    N = len(Ab)
    for k, w in enumerate(walk_vectors(Ab, N)):
        if w[x] != w[y]:
            return k
    return None


def colour_refinement(A):
    """Stable colouring as canonical nested tuples (comparable across graphs)."""
    n = len(A)
    col = [0] * n
    while True:
        sig = [(col[v], tuple(sorted(col[u] for u in range(n) if A[v][u]))) for v in range(n)]
        ranks = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [ranks[s] for s in sig]
        if len(set(new)) == len(set(col)):
            return new
        col = new


def delete(A, x):
    return [[A[i][j] for j in range(len(A)) if j != x] for i in range(len(A)) if i != x]


def to_graph6(A):
    n = len(A)
    assert n <= 62
    bits = [A[i][j] for j in range(1, n) for i in range(j)]
    while len(bits) % 6:
        bits.append(0)
    s = chr(n + 63)
    for i in range(0, len(bits), 6):
        s += chr(63 + int("".join(map(str, bits[i:i + 6])), 2))
    return s
