#!/usr/bin/env python3
"""r44: brute-force transcription of the leaf's Lean class predicates (n <= 6).

Independent of eval_leaf.py: no colour refinement, no orbit shortcuts, no coset arguments.
Every `Nonempty (… ≃g …)` is decided by trying all bijections; every `∀ g : … ≃g …` runs
over the full list of isomorphisms; `∀ K` / `∀ D` run over all graphs on Fin n.
Each function returns in_class for the sibling predicate (the leaf has its negation).
"""
import itertools
from itertools import combinations, permutations, product
from collections import Counter
import sympy


class L:
    def __init__(self, n, edges):
        self.n = n
        self.V = list(range(n))
        self.E = frozenset(frozenset(e) for e in edges)
        self.nb = {v: frozenset(w for w in self.V if frozenset((v, w)) in self.E) for v in self.V}
        self.deg = {v: len(self.nb[v]) for v in self.V}
        self._iso = {}

    def adj(self, a, b):
        return b in self.nb[a]

    def isos(self, S1, S2):
        """All isomorphisms G[S1] -> G[S2]."""
        key = (frozenset(S1), frozenset(S2))
        if key not in self._iso:
            self._iso[key] = isos_between(self.nb, S1, self.nb, S2)
        return self._iso[key]

    def minus(self, *xs):
        return [v for v in self.V if v not in xs]


def isos_between(nb1, S1, nb2, S2):
    S1 = sorted(S1)
    S2 = sorted(S2)
    if len(S1) != len(S2):
        return []
    out = []
    for perm in permutations(S2):
        m = dict(zip(S1, perm))
        if all((b in nb1[a]) == (m[b] in nb2[m[a]]) for a, b in combinations(S1, 2)):
            out.append(m)
    return out


def iso2(G, x, y, x2, y2):
    return len(G.isos(G.minus(x, y), G.minus(x2, y2))) > 0


def lit_C0(G):
    def dist(nb, u, v):
        d = {u: 0}
        todo = [u]
        while todo:
            a = todo.pop(0)
            for b in nb[a]:
                if b not in d:
                    d[b] = d[a] + 1
                    todo.append(b)
        return d.get(v, 10 ** 9)
    co = {v: frozenset(w for w in G.V if w != v and w not in G.nb[v]) for v in G.V}
    conn = all(dist(G.nb, 0, v) < 10 ** 9 for v in G.V)
    coconn = all(dist(co, 0, v) < 10 ** 9 for v in G.V)
    return conn and coconn and all(dist(G.nb, u, v) <= 2 and dist(co, u, v) <= 2 for u in G.V for v in G.V)


def lit_P(G):
    V, deg = G.V, G.deg
    return any(all((G.adj(x, y) == G.adj(x2, y2))
                   for x, y, x2, y2 in product(V, repeat=4)
                   if deg[x] == deg[u] and deg[x2] == deg[u] and x != y and x2 != y2 and iso2(G, x, y, x2, y2))
               for u in V)


def lit_GLUE(G):
    V = G.V
    subsets = [frozenset(T) for k in range(G.n + 1) for T in combinations(V, k)]
    for u, v in permutations(V, 2):
        W = G.minus(u, v)
        if not all(frozenset(T) == frozenset(W) for T in subsets if G.isos(W, T)):
            continue
        A = G.isos(W, W)
        if all(any(all(G.adj(v, h[x]) == G.adj(v, x) for x in W) and
                   all(G.adj(u, g[h[x]]) == G.adj(u, x) for x in W) for h in A) for g in A):
            return True
    return False


def lit_D(G):
    V, deg = G.V, G.deg
    for u in V:
        ok = True
        for j in range(G.n + 2):
            A = all(G.adj(x2, y2) for y in V if G.adj(u, y) and deg[y] == j + 1
                    for x2, y2 in product(V, repeat=2)
                    if deg[x2] == deg[u] and x2 != y2 and iso2(G, u, y, x2, y2))
            B = all(not G.adj(x2, y2) for y in V if y != u and not G.adj(u, y) and deg[y] == j
                    for x2, y2 in product(V, repeat=2)
                    if deg[x2] == deg[u] and x2 != y2 and iso2(G, u, y, x2, y2))
            if not (A or B):
                ok = False
                break
        if ok:
            return True
    return False


def lit_nonext(G, u, u1):
    return any(G.adj(u, x) and not G.adj(u1, al[x]) for al in G.isos(G.minus(u), G.minus(u1)) for x in G.minus(u))


def lit_N(G):
    V, deg = G.V, G.deg
    n1 = any(all(deg[x] == d or deg[x] == d + 1 for x in V) for d in range(G.n + 1))
    n2 = all(len(G.isos(G.minus(x), G.minus(y))) > 0 for x in V for y in V if deg[x] == deg[y])
    n3 = any(lit_nonext(G, u, u1) for u in V for u1 in V)
    return n1 and n2 and n3


def ptd(G, p1, p2, r, s):
    """∃ e : G−p1 ≃g G−r, ∀ z, z = p2 → e z = s   (p1 ≠ p2 assumed by the callers)."""
    return any(e[p2] == s for e in G.isos(G.minus(p1), G.minus(r)))


def lit_PP(G):
    V, deg = G.V, G.deg
    P2 = list(permutations(V, 2))
    for u, v in P2:
        if G.adj(u, v) and not (deg[u] + 1 != deg[v] and deg[u] != deg[v]):
            continue
        if not G.adj(u, v) and not (deg[u] != deg[v] and deg[u] != deg[v] + 1):
            continue
        S2 = [p for p in P2 if ptd(G, p[0], p[1], u, v)]
        S1 = [p for p in P2 if iso2(G, p[0], p[1], u, v)
              and not ptd(G, p[0], p[1], u, v)
              and not any(ptd(G, x2, y2, u, v) and ptd(G, p[0], p[1], y2, x2) for x2, y2 in P2)]
        if not len(S1) < len(S2):
            continue
        if all(deg[g[z]] == deg[z] for (x, y) in S2 for g in G.isos(G.minus(x, y), G.minus(x, y)) for z in G.minus(x, y)):
            return True
    return False


def lit_SW(G):
    V, deg = G.V, G.deg
    P2 = list(permutations(V, 2))
    for u, v in P2:
        if not any(k[v] == u for k in G.isos(G.minus(u), G.minus(v))):
            continue
        S1 = [p for p in P2 if iso2(G, p[0], p[1], u, v) and not ptd(G, p[0], p[1], u, v)]
        S2 = [p for p in P2 if ptd(G, p[0], p[1], u, v)]
        if not len(S1) < len(S2):
            continue
        W = G.minus(u, v)
        if all(deg[g[x]] == deg[x] for g in G.isos(W, W) for x in W):
            return True
    return False


def lit_AB(G):
    V, deg = G.V, G.deg
    s = {x: sum(deg[y] for y in G.nb[x]) for x in V}
    B = G.n * G.n + 2
    Amat = sympy.Matrix(G.n, G.n, lambda i, j: 1 if G.adj(i, j) else 0)
    for a in range(-B, B + 1):
        # b is forced by x = 0
        b = s[0] - a * deg[0]
        if not all(s[x] == a * deg[x] + b for x in V):
            continue
        for u1 in V:
            lam = a - deg[u1]
            if (Amat - lam * sympy.eye(G.n)).det() == 0:
                continue
            if any(lit_nonext(G, u, u1) for u in V):
                return True
    return False


def lit_TW(G):
    V, deg = G.V, G.deg
    P3 = list(permutations(V, 3))
    rel2 = set()   # ((p1,p2,p3),(u,v,w)): ∃ e : G−p1 ≃ G−u, e p2 = v ∧ e p3 = w
    for p1 in V:
        for u in V:
            for e in G.isos(G.minus(p1), G.minus(u)):
                for p2, p3 in permutations(G.minus(p1), 2):
                    rel2.add(((p1, p2, p3), (u, e[p2], e[p3])))
    rel1 = set()   # ∃ e : G−{p1,p2} ≃ G−{u,v}, e p3 = w
    for p1, p2 in permutations(V, 2):
        for u, v in permutations(V, 2):
            for e in G.isos(G.minus(p1, p2), G.minus(u, v)):
                for p3 in G.minus(p1, p2):
                    rel1.add(((p1, p2, p3), (u, v, e[p3])))
    for t in P3:
        u, v, w = t
        T2 = [p for p in P3 if (p, t) in rel2]
        mates = {(y2, x2, z2) for (x2, y2, z2) in T2}
        T1 = []
        for p in P3:
            if (p, t) not in rel1:
                continue
            if G.adj(u, v) and not (deg[p[0]] + 1 == deg[v] or deg[p[0]] == deg[v]):
                continue
            if not G.adj(u, v) and not (deg[p[0]] == deg[v] or deg[p[0]] == deg[v] + 1):
                continue
            if any((p, m) in rel2 for m in mates):
                continue
            T1.append(p)
        if not len(T1) < len(T2):
            continue
        ok = True
        for (x, y, z) in T2:
            W = G.minus(x, y)
            for g in G.isos(W, W):
                if g[z] != z:
                    continue
                if not (all(G.adj(x, g[t2]) == G.adj(x, t2) for t2 in W) or all(deg[g[t2]] == deg[t2] for t2 in W)):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def all_graphs_on(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [pairs[i] for i in range(len(pairs)) if (mask >> i) & 1]


def lit_PH_Ks(G, masks):
    """For every graph K on Fin n (edge mask in `masks`) satisfying H1 and not isomorphic to G:
    its pointed-card counts against every (r,s) and its 2-deleted counts against every (u,v)."""
    V, deg = G.V, G.deg
    n = G.n
    P2 = list(permutations(V, 2))
    pairs = list(combinations(range(n), 2))
    sG = sorted((deg[x], sum(deg[y] for y in G.nb[x])) for x in V)
    Ks = []
    for mask in masks:
        K = L(n, [pairs[i] for i in range(len(pairs)) if (mask >> i) & 1])
        if sorted((K.deg[x], sum(K.deg[y] for y in K.nb[x])) for x in V) != sG:
            continue
        if isos_between(G.nb, V, K.nb, V):
            continue    # G ≅ K: the implication holds for this K
        cpt = {}
        for r, s in P2:
            c = 0
            for p1 in V:
                es = isos_between(K.nb, K.minus(p1), G.nb, G.minus(r))
                for p2 in V:
                    if p2 != p1 and any(e[p2] == s for e in es):
                        c += 1
            cpt[(r, s)] = c
        c2 = {(u, v): sum(1 for p in P2 if isos_between(K.nb, K.minus(*p), G.nb, G.minus(u, v))) for u, v in P2}
        Ks.append((cpt, c2))
    return Ks


def lit_PH(G, Ks=None):
    V = G.V
    n = G.n
    P2 = list(permutations(V, 2))
    cntG_pt = {(r, s): sum(1 for p in P2 if ptd(G, p[0], p[1], r, s)) for r, s in P2}
    cntG_2 = {(u, v): sum(1 for p in P2 if iso2(G, p[0], p[1], u, v)) for u, v in P2}
    if Ks is None:
        Ks = lit_PH_Ks(G, range(1 << (n * (n - 1) // 2)))
    for u, v in P2:
        bad = False
        for (cpt, c2) in Ks:
            h2 = all(cpt[(r, s)] == cntG_pt[(r, s)] for r, s in P2 if iso2(G, r, s, u, v))
            h3 = c2[(u, v)] == cntG_2[(u, v)]
            if h2 and h3:
                bad = True
                break
        if not bad:
            return True
    return False


def canon_small(nb, S):
    S = list(S)
    best = None
    for perm in permutations(range(len(S))):
        code = tuple(1 if S[perm[j]] in nb[S[perm[i]]] else 0 for i in range(len(S)) for j in range(i + 1, len(S)))
        if best is None or code < best:
            best = code
    return (len(S), best)


def counts_le4(nb, n):
    c = Counter()
    for k in range(0, 5):
        if k < n:
            for S in combinations(range(n), k):
                c[canon_small(nb, S)] += 1
    return c


def lit_BS4(G):
    V, deg = G.V, G.deg
    n = G.n

    def allowed(w, y):
        for y1, w1 in product(V, repeat=2):
            if y1 in (w, y) or w1 in (w, y):
                continue
            if G.adj(w, y):
                c = ((not G.adj(w, y1) or deg[y1] == deg[y] + 1) and (G.adj(w, y1) or deg[y1] == deg[y])
                     and (not G.adj(y, w1) or deg[w1] == deg[w] + 1) and (G.adj(y, w1) or deg[w1] == deg[w]))
            else:
                c = ((not G.adj(w, y1) or deg[y1] == deg[y]) and (G.adj(w, y1) or deg[y1] + 1 == deg[y])
                     and (not G.adj(y, w1) or deg[w1] == deg[w]) and (G.adj(y, w1) or deg[w1] + 1 == deg[w]))
            if c and iso2(G, w, y1, y, w1):
                return True
        return False
    al = {(w, y): allowed(w, y) for w, y in permutations(V, 2)}
    base = counts_le4(G.nb, n)
    for dedges in all_graphs_on(n):
        if not all(al[(a, b)] and al[(b, a)] for a, b in dedges):
            continue
        D = L(n, dedges)
        if not all(sum(1 for y in D.nb[v] if G.adj(v, y) and deg[y] == k) ==
                   sum(1 for y in D.nb[v] if not G.adj(v, y) and deg[y] == k) for v in V for k in range(n + 1)):
            continue
        H = L(n, [tuple(e) for e in (G.E ^ D.E)])
        if counts_le4(H.nb, n) != base:
            continue
        if not isos_between(G.nb, V, H.nb, V):
            return False
    return True


def walk_rows(nbfn, V, kmax):
    rows = []
    w = {v: 1 for v in V}
    for _ in range(kmax + 1):
        rows.append([w[v] for v in V])
        w = {v: sum(w[y] for y in nbfn(v)) for v in V}
    return rows


def h1_matrix(G):
    V = G.V
    rows = walk_rows(lambda v: G.nb[v], V, 2 * G.n)
    rows += [[1 if G.deg[v] == j else 0 for v in V] for j in range(G.n + 1)]
    return sympy.Matrix(rows)


def lit_CR1(G):
    return G.n - h1_matrix(G).rank() <= 1


def lit_WR(G):
    V = G.V
    for x in V:
        rows = walk_rows(lambda y: frozenset() if y == x else G.nb[y] - {x}, V, 2 * G.n)
        # rows[k][x] = 1 for k = 0 and 0 after, as in the Lean recursion
        cdeg = {y: len(G.nb[y] - {x}) for y in V}
        rows += [[1 if cdeg[y] == j else 0 for y in V] for j in range(G.n + 1)]
        choices = [[0] if y == x else ([0, -1] if G.adj(x, y) else [0, 1]) for y in V]
        rigid = True
        for d in product(*choices):
            if any(d) and all(sum(a * b for a, b in zip(r, d)) == 0 for r in rows):
                rigid = False
                break
        if rigid:
            return True
    return False


def lit_H1_taus(G):
    V = G.V
    ns = h1_matrix(G).nullspace()
    out = []
    for perm in permutations(V):
        if any(perm[perm[x]] != x for x in V):
            continue
        if any(G.adj(perm[x], perm[y]) != G.adj(x, y) for x in V for y in V):
            continue
        if all(f[perm[x]] == -f[x] for f in ns for x in V):
            out.append(perm)
    return out


def is_acyclic(n, adjfn):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for a, b in combinations(range(n), 2):
        if adjfn(a, b):
            ra, rb = find(a), find(b)
            if ra == rb:
                return False
            parent[ra] = rb
    return True


def lit_tau(G, tau):
    """Returns dict of the per-τ class predicates of the D-cyc clauses."""
    V, n = G.V, G.n
    perms = list(permutations(V))

    def r(i, j):
        return i < tau[i] and j < tau[j] and not (G.adj(i, j) == G.adj(i, tau[j]))
    acyclic = is_acyclic(n, lambda a, b: a != b and (r(a, b) or r(b, a)))
    moved = [v for v in V if tau[v] != v]
    fixed = [v for v in V if tau[v] == v]
    rigid = all(all(g[v] == v or g[v] == tau[v] for v in V) for g in perms
                if all(g[v] == v for v in fixed) and all(g[tau[v]] == tau[g[v]] for v in V)
                and all(G.adj(g[a], g[b]) == G.adj(a, b) for a in moved for b in moved))
    subsets = [set(S) for k in range(n + 1) for S in combinations(V, k)]
    cut = all(any(a in S and tau[b] != b and b not in S and not (G.adj(a, b) == G.adj(a, tau[b])) for a in V for b in V)
              for S in subsets
              if all(tau[a] != a for a in S) and all(tau[a] in S for a in S) and S and any(tau[b] != b and b not in S for b in V))
    two = any(x != y and tau[x] == x and tau[y] == y for x in V for y in V)
    rc = rigid and cut and len(fixed) <= len(moved) and two
    exotic = any(tau[x] == x and all(pi[pi[v]] == v for v in V) and all(pi[v] == v for v in moved) and pi[x] == x
                 and any(pi[f] != f for f in V)
                 and all(G.adj(pi[a], pi[b]) == G.adj(a, b) for a in V for b in V if a != x and b != x)
                 and any(all(tau[a] != a for a in S) and all(tau[a] in S for a in S)
                         and all(G.adj(a, b) == G.adj(a, tau[b]) for a in S for b in V if tau[b] != b and b not in S)
                         and len([b for b in V if tau[b] != b and b not in S]) == len([f for f in V if pi[f] != f])
                         for S in subsets)
                 for x in V for pi in perms)
    g = rigid and two and not exotic
    q = any(tau[x] == x and all(all(e[v] == v or e[v] == tau[v] for v in V) for e in perms
                                if e[x] == x and all(e[tau[v]] == tau[e[v]] for v in V)
                                and all(((G.adj(e[a], e[b]) and G.adj(e[a], tau[e[b]])) == (G.adj(a, b) and G.adj(a, tau[b])))
                                        and ((G.adj(e[a], e[b]) or G.adj(e[a], tau[e[b]])) == (G.adj(a, b) or G.adj(a, tau[b])))
                                        for a in V for b in V if a != x and b != x))
            for x in V)
    # pinned
    orbs = sorted({frozenset((x, tau[x])) for x in V}, key=sorted)

    def block(P, R):
        return sum(1 for x in P for y in R if G.adj(x, y))
    p = False
    for u in V:
        if tau[u] == u:
            continue
        i = frozenset((u, tau[u]))
        rest = [o for o in orbs if o != i]
        c1 = all(all(e[k] == k for k in range(len(rest))) for e in permutations(range(len(rest)))
                 if all(len(rest[k]) == len(rest[e[k]]) for k in range(len(rest)))
                 and all(block(rest[a], rest[b]) == block(rest[e[a]], rest[e[b]]) for a in range(len(rest)) for b in range(len(rest))))
        a = tau[u]
        c2 = all(b == a for b in V if b != u and G.isos(G.minus(u, b), G.minus(u, a)))
        U = G.minus(u, tau[u])
        c3 = True
        for k in G.isos(U, U):
            o = 1
            cur = dict(k)
            while any(cur[x] != x for x in U):
                cur = {x: k[cur[x]] for x in U}
                o += 1
            if o % 2 == 1 and all(k[y] == tau[x] for x in U for y in U if tau[k[x]] == y):
                if not all(G.deg[k[x]] % 2 == G.deg[x] % 2 for x in U):
                    c3 = False
        if c1 and c2 and c3:
            p = True
    return {'acyclic': acyclic, 'RC': rc, 'g': g, 'q': q, 'p': p, 'rigid': rigid, 'cut': cut, 'exotic': exotic}


ALL = {'P': lit_P, 'GLUE': lit_GLUE, 'D': lit_D, 'N': lit_N, 'PP': lit_PP, 'SW': lit_SW, 'AB': lit_AB,
       'TW': lit_TW, 'PH': lit_PH, 'BS4': lit_BS4, 'CR1': lit_CR1, 'WR': lit_WR}
