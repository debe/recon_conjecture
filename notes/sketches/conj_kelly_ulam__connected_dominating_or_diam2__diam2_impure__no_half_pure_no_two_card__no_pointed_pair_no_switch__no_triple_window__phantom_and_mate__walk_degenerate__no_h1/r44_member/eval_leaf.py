#!/usr/bin/env python3
"""r44: evaluator of the class predicates of the two diameter-2 leaves (D-noH1, D-cyc __r).

Evidence only, never a result. Each function `c_<NAME>(ctx)` returns (in_class, detail) for
one SIBLING class predicate, i.e. the body under the `not` in the leaf's Lean text; the
leaf's conjunct is the negation. `C0` is the positive plain-class conjunct. The mapping to
the Lean text is documented per function (and in report.md). An independent brute-force
transcription of the same Lean text lives in literal.py (all permutations; n <= 6) and is
compared with this file by validate.py.

Graphs are `Gr` objects on vertices 0..n-1. Isomorphism tests use individualise-and-refine
built on `tools/search/small_graphs._refine` (the repository's colour refinement).
"""
import sys, os, itertools, time
from fractions import Fraction
from collections import defaultdict, Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'tools', 'search'))
from small_graphs import _refine  # noqa: E402

# ----------------------------------------------------------------------------- engine


def refine(adj, cells):
    return _refine(adj, [list(c) for c in cells if len(c)])


def sig(adj, cells):
    """Invariant of an equitable ordered partition: cell sizes and quotient rows."""
    where = {v: i for i, c in enumerate(cells) for v in c}
    out = []
    for c in cells:
        cnt = defaultdict(int)
        for u in adj[c[0]]:
            cnt[where[u]] += 1
        out.append((len(c), tuple(sorted(cnt.items()))))
    return tuple(out)


def _target(cells):
    best = None
    for i, c in enumerate(cells):
        if len(c) > 1 and (best is None or len(c) < len(cells[best])):
            best = i
    return best


def _indiv(cells, t, v):
    return cells[:t] + [[v], [u for u in cells[t] if u != v]] + cells[t + 1:]


def find_iso(A, ca, B, cb):
    """One isomorphism (dict) of vertex-coloured graphs (A, ca) -> (B, cb) mapping the i-th
    cell onto the i-th cell, or None. Complete: `refine` is isomorphism-invariant, so an
    isomorphism maps refined cells to refined cells in order, and every image of the
    individualised vertex is tried."""
    ca = refine(A, ca)
    cb = refine(B, cb)
    if len(ca) != len(cb) or sig(A, ca) != sig(B, cb):
        return None
    t = _target(ca)
    if t is None:
        m = {ca[i][0]: cb[i][0] for i in range(len(ca))}
        for a in A:
            if frozenset(m[x] for x in A[a]) != B[m[a]]:
                return None
        return m
    v = ca[t][0]
    na = _indiv(ca, t, v)
    for w in cb[t]:
        m = find_iso(A, na, B, _indiv(cb, t, w))
        if m is not None:
            return m
    return None


def _orbit(v, gens):
    orb = {v}
    todo = [v]
    while todo:
        x = todo.pop()
        for g in gens:
            y = g[x]
            if y not in orb:
                orb.add(y)
                todo.append(y)
    return orb


def aut_group(A, cells):
    """(strong generators, order) of the colour-preserving automorphism group."""
    levels = []
    c = refine(A, cells)
    while True:
        t = _target(c)
        if t is None:
            break
        v = c[t][0]
        levels.append((c, t, v))
        c = refine(A, _indiv(c, t, v))
    gens = []
    order = 1
    for (c, t, v) in reversed(levels):
        orb = _orbit(v, gens)
        na = _indiv(c, t, v)
        for w in c[t][1:]:
            if w in orb:
                continue
            m = find_iso(A, na, A, _indiv(c, t, w))
            if m is not None:
                gens.append(m)
                orb = _orbit(v, gens)
        order *= len(orb)
    return gens, order


def group_elements(gens, verts, cap=600000):
    """All elements (tuples indexed by position in verts) of <gens>, or None above cap."""
    verts = list(verts)
    pos = {v: i for i, v in enumerate(verts)}
    gs = [tuple(pos[g[v]] for v in verts) for g in gens]
    ident = tuple(range(len(verts)))
    seen = {ident}
    todo = [ident]
    while todo:
        x = todo.pop()
        for g in gs:
            y = tuple(g[i] for i in x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
                if len(seen) > cap:
                    return None
    return [{verts[i]: verts[e[i]] for i in range(len(verts))} for e in seen]


class Typer:
    """Isomorphism classes of coloured structures (invariant bucket + pairwise test)."""

    def __init__(self):
        self.buckets = defaultdict(list)
        self.reps = []

    def cid(self, adj, cells, tag=()):
        rc = refine(adj, cells)
        key = (tag, len(adj), sum(len(a) for a in adj.values()), sig(adj, rc))
        for (i, a2, c2) in self.buckets[key]:
            if find_iso(adj, rc, a2, c2) is not None:
                return i
        i = len(self.reps)
        self.reps.append((adj, rc))
        self.buckets[key].append((i, adj, rc))
        return i


def colour_cells(verts, keyfn):
    groups = defaultdict(list)
    for v in verts:
        groups[keyfn(v)].append(v)
    keys = sorted(groups)
    return [groups[k] for k in keys], tuple((k, len(groups[k])) for k in keys)


def rank_fr(rows):
    """Exact rank of a list of integer rows (fraction elimination)."""
    basis = []  # list of (pivot index, row)
    r = 0
    for row in rows:
        row = [Fraction(x) for x in row]
        for (p, b) in basis:
            if row[p] != 0:
                f = row[p]
                row = [x - f * y for x, y in zip(row, b)]
        p = next((i for i, x in enumerate(row) if x != 0), None)
        if p is not None:
            row = [x / row[p] for x in row]
            basis.append((p, row))
            r += 1
    return r


class Span:
    """Incremental exact row span."""

    def __init__(self):
        self.basis = []

    def reduce(self, row):
        row = [Fraction(x) for x in row]
        for (p, b) in self.basis:
            if row[p] != 0:
                f = row[p]
                row = [x - f * y for x, y in zip(row, b)]
        return row

    def add(self, row):
        row = self.reduce(row)
        p = next((i for i, x in enumerate(row) if x != 0), None)
        if p is None:
            return False
        row = [x / row[p] for x in row]
        self.basis.append((p, row))
        return True

    def contains(self, row):
        return all(x == 0 for x in self.reduce(row))

    @property
    def rank(self):
        return len(self.basis)


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        p = self.p
        r = x
        while p.setdefault(r, r) != r:
            r = p[r]
        while p[x] != r:
            p[x], x = r, p[x]
        return r

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            if a < b:
                self.p[b] = a
            else:
                self.p[a] = b


class Gr:
    def __init__(self, n, edges, name=''):
        self.n = n
        self.name = name
        adj = {v: set() for v in range(n)}
        for a, b in edges:
            assert a != b
            adj[a].add(b)
            adj[b].add(a)
        self.adj = {v: frozenset(s) for v, s in adj.items()}
        self.deg = {v: len(self.adj[v]) for v in range(n)}
        self.V = list(range(n))

    @staticmethod
    def from_nx(H, name=''):
        nodes = list(H.nodes())
        idx = {v: i for i, v in enumerate(nodes)}
        return Gr(len(nodes), [(idx[a], idx[b]) for a, b in H.edges()], name)

    def edges(self):
        return [(a, b) for a in self.V for b in self.adj[a] if a < b]

    def sub(self, removed):
        rem = frozenset(removed)
        return {v: self.adj[v] - rem for v in self.V if v not in rem}

    def minus(self, removed, name=''):
        keep = [v for v in self.V if v not in set(removed)]
        idx = {v: i for i, v in enumerate(keep)}
        return Gr(len(keep), [(idx[a], idx[b]) for a, b in self.edges() if a in idx and b in idx], name)

    def complement(self, name=''):
        return Gr(self.n, [(a, b) for a, b in itertools.combinations(self.V, 2) if b not in self.adj[a]], name)

    def g6(self):
        import networkx as nx
        H = nx.Graph()
        H.add_nodes_from(self.V)
        H.add_edges_from(self.edges())
        return nx.to_graph6_bytes(H, header=False).decode().strip()


# ----------------------------------------------------------------------------- context


class Ctx:
    """Caches for one graph: Aut(G), orbit representatives, isomorphism types of
    2-deleted subgraphs (T2), pointed cards (PT), cards (T1c) and triple structures."""

    def __init__(self, G):
        self.G = G
        n = G.n
        self.n = n
        self.adj = G.adj
        self.deg = G.deg
        self.gens, self.order = aut_group(G.adj, [G.V])
        V = G.V
        # vertex orbits
        uf = UF()
        for v in V:
            for g in self.gens:
                uf.union(v, g[v])
        self.vrep = {v: uf.find(v) for v in V}
        # ordered pairs
        uf = UF()
        for p in itertools.permutations(V, 2):
            for g in self.gens:
                uf.union(p, (g[p[0]], g[p[1]]))
        self.oprep = {p: uf.find(p) for p in itertools.permutations(V, 2)}
        self.opair_reps = sorted(set(self.oprep.values()))
        # card types
        ty = Typer()
        cache = {}
        self.c1 = {}
        for v in V:
            r = self.vrep[v]
            if r not in cache:
                cache[r] = ty.cid(G.sub([r]), [[x for x in V if x != r]])
            self.c1[v] = cache[r]
        # 2-types (unordered)
        ty = Typer()
        cache = {}
        self.t2 = {}
        for p in itertools.combinations(V, 2):
            r = self.oprep[p]
            r = min(r, self.oprep[(p[1], p[0])])
            if r not in cache:
                cache[r] = ty.cid(G.sub(r), [[x for x in V if x not in r]])
            self.t2[p] = self.t2[(p[1], p[0])] = cache[r]
        self.t2_members = defaultdict(list)       # unordered pairs
        for p in itertools.combinations(V, 2):
            self.t2_members[self.t2[p]].append(p)
        # pointed types (G - p1, p2 marked)
        ty = Typer()
        cache = {}
        self.pt = {}
        for p in itertools.permutations(V, 2):
            r = self.oprep[p]
            if r not in cache:
                cache[r] = ty.cid(G.sub([r[0]]), [[r[1]], [x for x in V if x not in r]], ('p',))
            self.pt[p] = cache[r]
        self.pt_members = defaultdict(list)
        for p in itertools.permutations(V, 2):
            self.pt_members[self.pt[p]].append(p)
        self._presdeg = {}
        self._triples = None
        self._autcard = {}

    # ---- "every automorphism of G - {x,y} preserves G-degrees"
    def presdeg(self, x, y):
        r = min(self.oprep[(x, y)], self.oprep[(y, x)])
        if r not in self._presdeg:
            A = self.G.sub(r)
            gens, _ = aut_group(A, [list(A)])
            self._presdeg[r] = all(self.deg[g[z]] == self.deg[z] for g in gens for z in A)
        return self._presdeg[r]

    def autcard(self, u):
        if u not in self._autcard:
            A = self.G.sub([u])
            self._autcard[u] = aut_group(A, [list(A)])
        return self._autcard[u]

    # ---- triples
    def triples(self):
        if self._triples is None:
            V = self.G.V
            uf = UF()
            for p in itertools.permutations(V, 3):
                for g in self.gens:
                    uf.union(p, (g[p[0]], g[p[1]], g[p[2]]))
            rep = {p: uf.find(p) for p in itertools.permutations(V, 3)}
            ty1, ty2 = Typer(), Typer()
            c1, c2 = {}, {}
            tt1, tt2 = {}, {}
            for p in itertools.permutations(V, 3):
                r = rep[p]
                if r not in c2:
                    c2[r] = ty2.cid(self.G.sub([r[0]]), [[r[1]], [r[2]], [x for x in V if x not in r]], ('pp',))
                tt2[p] = c2[r]
                q = (min(p[0], p[1]), max(p[0], p[1]), p[2])
                r = rep[q]
                if r not in c1:
                    c1[r] = ty1.cid(self.G.sub(r[:2]), [[r[2]], [x for x in V if x not in r]], ('p',))
                tt1[p] = c1[r]
            m1, m2 = defaultdict(list), defaultdict(list)
            for p in itertools.permutations(V, 3):
                m1[tt1[p]].append(p)
                m2[tt2[p]].append(p)
            self._triples = (rep, tt1, tt2, m1, m2)
        return self._triples


# ----------------------------------------------------------------------------- C0


def c_C0(ctx):
    """Lean: G.Connected ∧ Gᶜ.Connected ∧ ∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2."""
    G = ctx.G

    def diam(adj):
        worst = 0
        for s in adj:
            dist = {s: 0}
            todo = [s]
            while todo:
                nxt = []
                for x in todo:
                    for y in adj[x]:
                        if y not in dist:
                            dist[y] = dist[x] + 1
                            nxt.append(y)
                todo = nxt
            if len(dist) < len(adj):
                return None
            worst = max(worst, max(dist.values()))
        return worst
    d1 = diam(G.adj)
    d2 = diam(G.complement().adj)
    ok = d1 is not None and d2 is not None and d1 <= 2 and d2 <= 2
    return ok, f'diam={d1} codiam={d2}'


# ----------------------------------------------------------------------------- P, D, GLUE, N


def c_P(ctx):
    """pure_degree_class. Lean: ∃ u, ∀ x y x' y', deg x = deg u → deg x' = deg u → x ≠ y →
    x' ≠ y' → G−{x,y} ≅ G−{x',y'} → (Adj x y ↔ Adj x' y'). Depends on u only through
    d = deg u: no two unordered pairs with an endpoint of degree d, equal 2-type and
    different adjacency."""
    G = ctx.G
    for d in sorted(set(G.deg.values())):
        seen = {}
        ok = True
        for p in itertools.combinations(G.V, 2):
            if G.deg[p[0]] == d or G.deg[p[1]] == d:
                a = p[1] in G.adj[p[0]]
                if seen.setdefault(ctx.t2[p], a) != a:
                    ok = False
                    break
        if ok:
            return True, f'degree {d}'
    return False, ''


def c_D(ctx):
    """level_half_pure. Lean: ∃ u, ∀ j, (∀ y, Adj u y → deg y = j+1 → F(u,y)) ∨
    (∀ y, y ≠ u → ¬Adj u y → deg y = j → F(u,y)), where F(u,y) = every ordered (x',y')
    with deg x' = deg u, x' ≠ y', G−{u,y} ≅ G−{x',y'} has the adjacency of (u,y)."""
    G = ctx.G
    fc = {}

    def forced(u, y):
        key = (G.deg[u], ctx.t2[(u, y)], y in G.adj[u])
        if key not in fc:
            d, t, a = key
            fc[key] = all((q in G.adj[p]) == a for (p, q) in ctx.t2_members[t]
                          if G.deg[p] == d or G.deg[q] == d)
        return fc[key]
    for u in G.V:
        good = True
        for j in range(G.n + 1):
            A = all(forced(u, y) for y in G.adj[u] if G.deg[y] == j + 1)
            B = all(forced(u, y) for y in G.V if y != u and y not in G.adj[u] and G.deg[y] == j)
            if not (A or B):
                good = False
                break
        if good:
            return True, f'u={u}'
    return False, ''


def c_GLUE(ctx):
    """Lean: ∃ u v, u ≠ v ∧ (∀ T : Finset, G−{u,v} ≅ G[T] → T = {u,v}ᶜ) ∧ ∀ g ∈ Aut(G−{u,v}),
    ∃ h ∈ Aut(G−{u,v}), h preserves N(v) ∧ g∘h preserves N(u). First part: the 2-type of
    {u,v} occurs once (T must have n−2 vertices). Second part: A = A_u·A_v for the set
    stabilisers of N(u), N(v) in A = Aut(G−{u,v}); checked by |A_u||A_v| = |A||A_u ∩ A_v|."""
    G = ctx.G
    for t, mem in ctx.t2_members.items():
        if len(mem) != 1:
            continue
        u, v = mem[0]
        A = G.sub([u, v])
        W = list(A)
        oA = aut_group(A, [W])[1]
        cu, _ = colour_cells(W, lambda z: z in G.adj[u])
        cv, _ = colour_cells(W, lambda z: z in G.adj[v])
        cuv, _ = colour_cells(W, lambda z: (z in G.adj[u], z in G.adj[v]))
        oU = aut_group(A, cu)[1]
        oV = aut_group(A, cv)[1]
        oUV = aut_group(A, cuv)[1]
        if oU * oV == oA * oUV:
            return True, f'(u,v)=({u},{v}) |A|={oA}'
    return False, f'{sum(1 for m in ctx.t2_members.values() if len(m) == 1)} unique 2-cards, none factorises'


def nonext_into(ctx, u1):
    """∃ u, ∃ α : G−u ≃g G−u1, ∃ x, Adj u x ∧ ¬Adj u1 (α x). The isomorphisms G−u → G−u1 are
    a·α0 with a ∈ Aut(G−u1); deg u = deg u1 (equal card sizes), so some α is non-extending
    iff Aut(G−u1) moves N(u1) or α0(N(u)) ≠ N(u1) for some u with an isomorphic card."""
    G = ctx.G
    gens, _ = ctx.autcard(ctx.vrep[u1])
    r1 = ctx.vrep[u1]
    N1 = G.adj[r1]
    if any(frozenset(g[x] for x in N1) != N1 for g in gens):
        return True
    A1 = G.sub([r1])
    for u in sorted(set(ctx.vrep.values())):
        if u == r1 or ctx.c1[u] != ctx.c1[r1]:
            continue
        A = G.sub([u])
        m = find_iso(A, [list(A)], A1, [list(A1)])
        assert m is not None
        if frozenset(m[x] for x in G.adj[u]) != N1:
            return True
    return False


def c_N(ctx):
    """two_card_narrow. Lean: (∃ d, ∀ x, deg x = d ∨ deg x = d+1) ∧ (∀ x y, deg x = deg y →
    G−x ≅ G−y) ∧ ∃ u u' α : G−u ≃g G−u', ∃ x, Adj u x ∧ ¬Adj u' (α x)."""
    G = ctx.G
    ds = sorted(set(G.deg.values()))
    n1 = len(ds) == 1 or (len(ds) == 2 and ds[1] == ds[0] + 1)
    n2 = all(len({ctx.c1[v] for v in G.V if G.deg[v] == d}) == 1 for d in ds)
    n3 = any(nonext_into(ctx, u) for u in sorted(set(ctx.vrep.values())))
    return (n1 and n2 and n3), f'degrees_narrow={n1} same_degree_same_card={n2} nonextending_card_iso={n3}'


# ----------------------------------------------------------------------------- PP, SW, AB


def c_PP(ctx):
    """pointed_pair_asymmetric. Lean: ∃ u v, u ≠ v ∧ (Adj u v → deg u+1 ≠ deg v ∧ deg u ≠ deg v)
    ∧ (¬Adj u v → deg u ≠ deg v ∧ deg u ≠ deg v+1) ∧ |S1| < |S2| ∧ ∀ (x,y) ∈ S2, every
    automorphism of G−{x,y} preserves G-degrees; S2 = ordered pairs with pointed card
    (G−p1,p2) ≅ (G−u,v); S1 = ordered pairs with G−{p1,p2} ≅ G−{u,v}, not in S2, and with
    pointed type not equal to that of (y',x') for any (x',y') ∈ S2."""
    G = ctx.G
    for (u, v) in ctx.opair_reps:
        du, dv = G.deg[u], G.deg[v]
        a = v in G.adj[u]
        if a and not (du + 1 != dv and du != dv):
            continue
        if not a and not (du != dv and du != dv + 1):
            continue
        c = ctx.pt[(u, v)]
        S2 = ctx.pt_members[c]
        R = {ctx.pt[(y, x)] for (x, y) in S2}
        n1 = 0
        for (p, q) in ctx.t2_members[ctx.t2[(u, v)]]:
            for pp in ((p, q), (q, p)):
                if ctx.pt[pp] != c and ctx.pt[pp] not in R:
                    n1 += 1
        if not n1 < len(S2):
            continue
        if all(ctx.presdeg(x, y) for (x, y) in S2):
            return True, f'(u,v)=({u},{v}) |S1|={n1} |S2|={len(S2)}'
    return False, ''


def c_SW(ctx):
    """pointed_pair_symmetric. Lean: ∃ u v, u ≠ v ∧ (∃ κ : G−u ≃g G−v, κ v = u) ∧
    |{p : p1 ≠ p2, G−{p1,p2} ≅ G−{u,v}, (G−p1,p2) ≇ (G−u,v)}| < |{p : (G−p1,p2) ≅ (G−u,v)}|
    ∧ every automorphism of G−{u,v} preserves G-degrees."""
    G = ctx.G
    for (u, v) in ctx.opair_reps:
        c = ctx.pt[(u, v)]
        if ctx.pt[(v, u)] != c:
            continue
        S2 = ctx.pt_members[c]
        n1 = sum(1 for (p, q) in ctx.t2_members[ctx.t2[(u, v)]] for pp in ((p, q), (q, p))
                 if ctx.pt[pp] != c)
        if n1 < len(S2) and ctx.presdeg(u, v):
            return True, f'(u,v)=({u},{v}) |S1|={n1} |S2|={len(S2)}'
    return False, ''


def c_AB(ctx):
    """unique_switch (affine neighbour-degree sums, non-singular shift, non-extending card
    isomorphism). Lean: ∃ a b : ℤ, (∀ x, Σ_{y~x} deg y = a·deg x + b) ∧ ∃ u', (∀ f : V → ℤ,
    A f = (a − deg u') f → f = 0) ∧ ∃ u α : G−u ≃g G−u', ∃ x, Adj u x ∧ ¬Adj u' (α x)."""
    G = ctx.G
    s = {x: sum(G.deg[y] for y in G.adj[x]) for x in G.V}
    pts = sorted(set((G.deg[x], s[x]) for x in G.V))
    ds = sorted(set(G.deg.values()))
    reps = sorted(set(ctx.vrep.values()))
    ne = [u for u in reps if nonext_into(ctx, u)]
    if len(pts) != len(ds):
        return False, 'neighbour-degree sum not a function of degree'
    if len(ds) == 1:
        # a is free (b = s − a·d): choose a with a − d not an eigenvalue; always possible.
        return (len(ne) > 0), f'regular; nonextending targets={ne}'
    (d1, s1), (d2, s2) = pts[0], pts[1]
    if (s2 - s1) % (d2 - d1) != 0:
        return False, 'slope not integral'
    a = (s2 - s1) // (d2 - d1)
    b = s1 - a * d1
    if any(sv != a * d + b for d, sv in pts):
        return False, 'not affine'
    out = []
    for u1 in ne:
        lam = a - G.deg[u1]
        M = [[(1 if y in G.adj[x] else 0) - (lam if x == y else 0) for y in G.V] for x in G.V]
        nonsing = rank_fr(M) == G.n
        out.append((u1, lam, nonsing))
        if nonsing:
            return True, f'a={a} b={b} u\'={u1} shift={lam} nonsingular'
    return False, f'a={a} b={b} nonextending targets (u\', a−deg u\', nonsingular)={out}'


# ----------------------------------------------------------------------------- TW


def c_TW(ctx):
    """pointed_triple_window. Lean: ∃ u v w distinct, |T1| < |T2| ∧ ∀ (x,y,z) ∈ T2,
    ∀ g ∈ Aut(G−{x,y}), g z = z → (g preserves N(x)) ∨ (g preserves G-degrees).
    T2 = distinct triples with (G−p1; p2, p3) ≅ (G−u; v, w). T1 = distinct triples with
    (G−{p1,p2}; p3) ≅ (G−{u,v}; w), the degree window on deg p1 against deg v, and no
    (x',y',z') ∈ T2 with (G−p1; p2, p3) ≅ (G−y'; x', z'). The stabiliser condition is
    checked on generators: a group is not the union of two proper subgroups."""
    G = ctx.G
    rep, tt1, tt2, m1, m2 = ctx.triples()
    sc = {}

    def stabcond(x, y, z):
        r = rep[(x, y, z)]
        if r not in sc:
            x, y, z = r
            A = G.sub([x, y])
            gens, _ = aut_group(A, [[z], [t for t in A if t != z]])
            Nx = G.adj[x] - {y}
            a1 = all(frozenset(g[t] for t in Nx) == Nx for g in gens)
            a2 = all(G.deg[g[t]] == G.deg[t] for g in gens for t in A)
            sc[r] = a1 or a2
        return sc[r]
    done = set()
    for r in sorted(set(rep.values())):
        u, v, w = r
        key = (tt2[r], tt1[r], v in G.adj[u], G.deg[v])
        if key in done:
            continue
        done.add(key)
        T2m = m2[tt2[r]]
        R = {tt2[(y, x, z)] for (x, y, z) in T2m}
        a = v in G.adj[u]
        dv = G.deg[v]
        cnt = 0
        for p in m1[tt1[r]]:
            d1 = G.deg[p[0]]
            if a and not (d1 + 1 == dv or d1 == dv):
                continue
            if (not a) and not (d1 == dv or d1 == dv + 1):
                continue
            if tt2[p] in R:
                continue
            cnt += 1
        if not cnt < len(T2m):
            continue
        if all(stabcond(*p) for p in T2m):
            return True, f'(u,v,w)={r} |T1|={cnt} |T2|={len(T2m)}'
    return False, ''


# ----------------------------------------------------------------------------- PH


def _struct_counts_pointed(Kadj, Kdeg, targets):
    """targets: list of (card adjacency, refined cells, edge count). Returns the number of
    ordered pairs (p1,p2), p1 ≠ p2, with (K−p1, p2) isomorphic to each target."""
    V = list(Kadj)
    eK = sum(Kdeg.values()) // 2
    counts = [0] * len(targets)
    for p1 in V:
        e1 = eK - Kdeg[p1]
        idx = [i for i, t in enumerate(targets) if t[2] == e1]
        if not idx:
            continue
        A = {v: Kadj[v] - {p1} for v in V if v != p1}
        for p2 in A:
            rc = refine(A, [[p2], [x for x in A if x != p2]])
            sg = sig(A, rc)
            for i in idx:
                if targets[i][3] == sg and find_iso(A, rc, targets[i][0], targets[i][1]) is not None:
                    counts[i] += 1
    return counts


def c_PH(ctx, deadline=None, max_candidates=400000):
    """slice_determined. Lean: ∃ u v, u ≠ v ∧ ∀ K, (H1: ∃ bijection τ matching degree and
    neighbour-degree sum) → (H2: ∀ r ≠ s with G−{r,s} ≅ G−{u,v}: #{p : (K−p1,p2) ≅ (G−r,s)}
    = #{p : (G−p1,p2) ≅ (G−r,s)}) → (H3: #{p : K−{p1,p2} ≅ G−{u,v}} equal for K and G) →
    G ≅ K. The body depends on (u,v) only through the 2-type c of {u,v}. H2 at (r,s) = (u,v)
    forces a card of K isomorphic to G−u, and every hypothesis and the conclusion are
    isomorphism-invariant in K, so K ranges over G−u plus one new vertex with neighbour set
    N; H1 forces |N| = deg u and the degree multiset, which fixes how many vertices of each
    card-degree lie in N. The enumeration over N is exhaustive.
    Returns in_class = True iff some 2-type c admits no K ≇ G satisfying H1, H2, H3."""
    G = ctx.G
    n = G.n
    sG = {x: sum(G.deg[y] for y in G.adj[x]) for x in G.V}
    msG = sorted((G.deg[x], sG[x]) for x in G.V)
    cntG = Counter(G.deg.values())
    Gcells = refine(G.adj, [G.V])
    Gsig = sig(G.adj, Gcells)
    cand_cache = {}

    def candidates(u):
        if u in cand_cache:
            return cand_cache[u]
        A = G.sub([u])
        cdeg = {y: len(A[y]) for y in A}
        classes = defaultdict(list)
        for y in A:
            classes[cdeg[y]].append(y)
        need = Counter(cntG)
        need[G.deg[u]] -= 1
        t = {}
        prev = 0
        feasible = True
        for d in range(0, n + 1):
            m = len(classes.get(d, []))
            td = m + prev - need.get(d, 0)
            if td < 0 or td > m:
                feasible = False
                break
            t[d] = td
            prev = td
        out = []
        if feasible and prev == 0 and sum(t.values()) == G.deg[u]:
            ds = [d for d in sorted(classes) if True]
            total = 1
            for d in ds:
                total *= _comb(len(classes[d]), t[d])
            if total > max_candidates:
                cand_cache[u] = None
                return None
            for choice in itertools.product(*[itertools.combinations(classes[d], t[d]) for d in ds]):
                N = frozenset(x for ch in choice for x in ch)
                if N == G.adj[u]:
                    continue
                if deadline and time.time() > deadline:
                    raise TimeoutError
                Kadj = {y: (A[y] | {u}) if y in N else A[y] for y in A}
                Kadj[u] = N
                Kdeg = {y: len(Kadj[y]) for y in Kadj}
                msK = sorted((Kdeg[x], sum(Kdeg[y] for y in Kadj[x])) for x in Kadj)
                if msK != msG:
                    continue
                kc = refine(Kadj, [list(Kadj)])
                if sig(Kadj, kc) == Gsig and find_iso(Kadj, kc, G.adj, Gcells) is not None:
                    continue
                out.append((Kadj, Kdeg))
        cand_cache[u] = out
        return out

    witnesses = {}
    for c, mem in sorted(ctx.t2_members.items()):
        u, v = mem[0]
        cands = candidates(u)
        if cands is None:
            return None, f'type {c}: too many candidate neighbourhoods at u={u}'
        A2 = G.sub([u, v])
        A2c = refine(A2, [list(A2)])
        A2sig = sig(A2, A2c)
        e2 = sum(len(a) for a in A2.values()) // 2
        nG3 = 2 * len(mem)
        # pointed targets
        pts = sorted({ctx.pt[q] for (r, s) in mem for q in ((r, s), (s, r))})
        targets = []
        for pi in pts:
            (r, s) = ctx.pt_members[pi][0]
            Ar = G.sub([r])
            rc = refine(Ar, [[s], [x for x in Ar if x != s]])
            targets.append((Ar, rc, sum(len(a) for a in Ar.values()) // 2, sig(Ar, rc)))
        gcounts = [len(ctx.pt_members[pi]) for pi in pts]
        found = None
        for (Kadj, Kdeg) in cands:
            if deadline and time.time() > deadline:
                raise TimeoutError
            eK = sum(Kdeg.values()) // 2
            # H3
            cnt = 0
            for p, q in itertools.combinations(list(Kadj), 2):
                if eK - Kdeg[p] - Kdeg[q] + (1 if q in Kadj[p] else 0) != e2:
                    continue
                B = {x: Kadj[x] - {p, q} for x in Kadj if x != p and x != q}
                bc = refine(B, [list(B)])
                if sig(B, bc) == A2sig and find_iso(B, bc, A2, A2c) is not None:
                    cnt += 2
            if cnt != nG3:
                continue
            if _struct_counts_pointed(Kadj, Kdeg, targets) != gcounts:
                continue
            found = Kadj
            break
        if found is None:
            return True, f'2-type of {(u, v)} (class size {len(mem)}): no K among {len(cands)} H1-candidates'
        witnesses[c] = found
    return False, f'every 2-type ({len(witnesses)}) has a non-isomorphic K'


def _comb(n, k):
    import math
    return math.comb(n, k) if 0 <= k <= n else 0


# ----------------------------------------------------------------------------- BS4


def count4(adj):
    """Numbers of induced subgraphs on 2, 3, 4 vertices by isomorphism type. (edge count,
    sorted degree sequence) is a complete invariant for graphs on at most 4 vertices."""
    V = sorted(adj)
    c = Counter()
    for k in (2, 3, 4):
        if k >= len(V):
            continue
        for S in itertools.combinations(V, k):
            Sset = set(S)
            ds = tuple(sorted(len(adj[x] & Sset) for x in S))
            c[(k, ds)] += 1
    return c


def allowed_pairs(ctx):
    """Lean (first hypothesis on D): D.Adj w y → ∃ y₁ w₁ ∉ {w,y}, degree conditions ∧
    G−{w,y₁} ≅ G−{y,w₁}."""
    G = ctx.G
    A = set()
    V = G.V
    dg = G.deg
    for w in V:
        for y in V:
            if w == y:
                continue
            a = y in G.adj[w]
            ok = False
            for y1 in V:
                if y1 == w or y1 == y:
                    continue
                if a:
                    c1 = (dg[y1] == dg[y] + 1) if y1 in G.adj[w] else (dg[y1] == dg[y])
                else:
                    c1 = (dg[y1] == dg[y]) if y1 in G.adj[w] else (dg[y1] + 1 == dg[y])
                if not c1:
                    continue
                t = ctx.t2[(w, y1)]
                for w1 in V:
                    if w1 == w or w1 == y:
                        continue
                    if a:
                        c2 = (dg[w1] == dg[w] + 1) if w1 in G.adj[y] else (dg[w1] == dg[w])
                    else:
                        c2 = (dg[w1] == dg[w]) if w1 in G.adj[y] else (dg[w1] + 1 == dg[w])
                    if c2 and ctx.t2[(y, w1)] == t:
                        ok = True
                        break
                if ok:
                    break
            if ok:
                A.add((w, y))
    return A


def bs4_certificate_ok(ctx, Dedges, allowed=None):
    """Literal check that D (set of unordered pairs) satisfies the three hypotheses of the
    Lean clause and that G Δ D is not isomorphic to G. Returns (ok, reason)."""
    G = ctx.G
    if allowed is None:
        allowed = allowed_pairs(ctx)
    D = {v: set() for v in G.V}
    for a, b in Dedges:
        D[a].add(b)
        D[b].add(a)
        if (a, b) not in allowed or (b, a) not in allowed:
            return False, 'edge not allowed'
    for v in G.V:
        c = Counter()
        for y in D[v]:
            c[G.deg[y]] += 1 if y in G.adj[v] else -1
        if any(c.values()):
            return False, 'not balanced'
    H = {v: frozenset(G.adj[v] ^ D[v]) for v in G.V}
    if count4(H) != count4(G.adj):
        return False, 'counts differ'
    if find_iso(H, [G.V], G.adj, [G.V]) is not None:
        return False, 'isomorphic'
    return True, 'certificate'


def srg_params(adj):
    V = list(adj)
    ks = {len(adj[v]) for v in V}
    if len(ks) != 1:
        return None
    lam, mu = set(), set()
    for a, b in itertools.combinations(V, 2):
        (lam if b in adj[a] else mu).add(len(adj[a] & adj[b]))
    if len(lam) > 1 or len(mu) > 1:
        return None
    return (len(V), ks.pop(), lam.pop() if lam else None, mu.pop() if mu else None)


def c_BS4(ctx, mates=None, exhaustive_limit=18):
    """aligned_switch_kelly4. Lean: ∀ D, (D ⊆ allowed pairs) → (D balanced at every vertex and
    degree level) → (G Δ D and G have equal induced counts on ≤ 4 vertices) → G ≅ G Δ D.
    in_class = False needs a witness D (checked literally by bs4_certificate_ok).
    in_class = True is decided literally only when the allowed set is small (exhaustive);
    for G = S − v or G = S with S strongly regular it is decided by the paper lemma in
    report.md (every admissible G Δ D is S' − v' for an SRG S' with the parameters of S),
    given a complete list `mates` of the SRGs with those parameters. Otherwise None."""
    G = ctx.G
    A = allowed_pairs(ctx)
    Au = sorted({(min(a, b), max(a, b)) for (a, b) in A})
    npairs = G.n * (G.n - 1) // 2
    base = count4(G.adj)
    if len(Au) <= exhaustive_limit:
        for k in range(1, len(Au) + 1):
            for D in itertools.combinations(Au, k):
                ok, _ = bs4_certificate_ok(ctx, D, A)
                if ok:
                    return False, f'witness D={D} (|allowed|={len(Au)}, exhaustive)'
        return True, f'|allowed|={len(Au)} of {npairs}; exhaustive over all D'
    # strongly regular shortcut
    ds = sorted(set(G.deg.values()))
    S = None
    if len(ds) == 1:
        if srg_params(G.adj):
            S = ('self', srg_params(G.adj))
    elif len(ds) == 2 and ds[1] == ds[0] + 1:
        ext = {v: set(G.adj[v]) for v in G.V}
        ext[G.n] = set()
        for v in G.V:
            if G.deg[v] == ds[0]:
                ext[v].add(G.n)
                ext[G.n].add(v)
        ext = {v: frozenset(s) for v, s in ext.items()}
        if srg_params(ext):
            S = ('minus_vertex', srg_params(ext))
    if S is None or mates is None or S[1] not in mates:
        return None, f'|allowed|={len(Au)} of {npairs}; no decision procedure (not SRG-derived or no mate list)'
    kind, par = S
    notes = []
    for M in mates[par]:
        if kind == 'self':
            cands = [(M, None)]
        else:
            mg, _ = aut_group(M.adj, [M.V])
            uf = UF()
            for v in M.V:
                for g in mg:
                    uf.union(v, g[v])
            cands = [(M.minus([v]), v) for v in sorted({uf.find(v) for v in M.V})]
        for (H, v) in cands:
            if count4(H.adj) != base:
                continue
            if find_iso(H.adj, [H.V], G.adj, [G.V]) is not None:
                continue
            # a non-isomorphic mate with equal counts: try to place it
            hc, _ = colour_cells(H.V, lambda z: H.deg[z])
            gc, _ = colour_cells(G.V, lambda z: G.deg[z])
            import random
            rnd = random.Random(1)
            for attempt in range(200 if len(Au) < npairs else 1):
                m = {}
                for ch, cg in zip(hc, gc):
                    cg2 = list(cg)
                    if attempt:
                        rnd.shuffle(cg2)
                    m.update(dict(zip(ch, cg2)))
                E2 = {(min(m[a], m[b]), max(m[a], m[b])) for a, b in H.edges()}
                D = E2 ^ set(G.edges())
                ok, why = bs4_certificate_ok(ctx, D, A)
                if ok:
                    return False, f'witness: {M.name} − {v} placed on V(G); |D|={len(D)}; |allowed|={len(Au)} of {npairs}'
            notes.append(f'{M.name}−{v}: equal counts, non-isomorphic, no placement inside allowed set found')
    if notes:
        return None, '; '.join(notes) + f'; |allowed|={len(Au)} of {npairs}'
    return True, f'paper lemma: no SRG{par} mate has the 4-counts of G except G itself; |allowed|={len(Au)} of {npairs}'


# ----------------------------------------------------------------------------- walk clauses


def walk_span(adj, V, extra_rows=()):
    """Span of the walk vectors A^k·1 (k ≥ 0) and extra rows; the Krylov sequence is cut at
    the first dependent vector (later ones are then dependent too)."""
    sp = Span()
    rows = []
    w = {v: 1 for v in V}
    for _ in range(len(V) + 1):
        row = [w[v] for v in V]
        if not sp.add(row):
            break
        rows.append(row)
        w = {v: sum(w[y] for y in adj[v]) for v in V}
    for r in extra_rows:
        if sp.add(r):
            rows.append(list(r))
    return sp, rows


def h1_space(ctx):
    G = ctx.G
    degrows = [[1 if G.deg[v] == d else 0 for v in G.V] for d in sorted(set(G.deg.values()))]
    sp, rows = walk_span(G.adj, G.V, degrows)
    return sp


def c_CR1(ctx):
    """walk_degree_corank_one. Lean: any two integer vectors orthogonal to all walk vectors
    and summing to zero on every degree class are linearly dependent, i.e. the lattice H1
    has rank ≤ 1; rank H1 = n − rank(span(walk vectors, degree-class indicators))."""
    sp = h1_space(ctx)
    h = ctx.n - sp.rank
    return h <= 1, f'rank H1 = {h} (walk+degree rank {sp.rank})'


def c_WR(ctx, mitm_limit=34):
    """walk_rigid_apex. Lean: ∃ x, ∀ δ : V → ℤ with δ x = 0, δ ∈ {0,−1} on N(x), δ ∈ {0,1}
    off N[x], zero sum on every degree class of the card G−x, orthogonal to every walk
    vector of the card: δ = 0. For each x (Aut(G)-orbit representatives) a nonzero δ is
    searched: first 1_{gN(x)} − 1_{N(x)} for a generator g of Aut(G−x) moving N(x) (verified
    exactly), otherwise an exact meet-in-the-middle over all sign-admissible 0/±1 vectors."""
    G = ctx.G
    undecided = []
    for x in sorted(set(ctx.vrep.values())):
        A = G.sub([x])
        W = list(A)
        cd = {y: len(A[y]) for y in W}
        degrows = [[1 if cd[y] == d else 0 for y in W] for d in sorted(set(cd.values()))]
        sp, rows = walk_span(A, W)
        rows = rows + degrows
        Nx = G.adj[x]
        found = False
        gens, _ = ctx.autcard(x)
        for g in gens:
            gN = frozenset(g[t] for t in Nx)
            if gN != Nx:
                d = [(1 if (y in gN and y not in Nx) else 0) - (1 if (y in Nx and y not in gN) else 0) for y in W]
                assert all(sum(a * b for a, b in zip(r, d)) == 0 for r in rows)
                found = True
                break
        if found:
            continue
        if len(W) > mitm_limit:
            undecided.append(x)
            continue
        sgn = [(-1 if y in Nx else 1) for y in W]
        cols = [tuple(r[i] * sgn[i] for r in rows) for i in range(len(W))]
        half = len(W) // 2

        def sums(idx):
            out = {(0,) * len(rows): 0}
            cur = [((0,) * len(rows), 0)]
            for bit, i in enumerate(idx):
                new = []
                for (vec, mask) in cur:
                    nv = tuple(a + b for a, b in zip(vec, cols[i]))
                    new.append((nv, mask | (1 << bit)))
                cur = cur + new
            return cur
        L = sums(list(range(half)))
        Rr = sums(list(range(half, len(W))))
        table = {}
        for vec, mask in L:
            table.setdefault(vec, []).append(mask)
        for vec, mask in Rr:
            neg = tuple(-a for a in vec)
            for lm in table.get(neg, ()):
                if lm or mask:
                    found = True
                    break
            if found:
                break
        if not found:
            return True, f'x={x}: no nonzero admissible δ (exact search over {len(W)} coordinates)'
    if undecided:
        return None, f'undecided at x in {undecided} (card too large for exact search, no moving automorphism)'
    return False, 'every vertex has a nonzero admissible δ'


def h1_involutions(ctx, cap=600000):
    """Lean (H1 τ): τ∘τ = id, τ an automorphism, f∘τ = −f for every integer f orthogonal to
    all walk vectors and with zero sum on every degree class. Over ℚ this is
    H1 ⊆ Antisym(τ), i.e. Sym(τ) ⊆ H1^⊥ = U (span of walk vectors and degree indicators):
    every τ-orbit indicator lies in U (tested exactly). dim Sym(τ) ≥ n/2, so no τ exists
    when rank U < n/2 (no group enumeration needed then). Returns (list of τ, note) or
    (None, note) when the group is too large to enumerate."""
    G = ctx.G
    n = G.n
    sp = h1_space(ctx)
    if 2 * sp.rank < n:
        return [], f'rank U = {sp.rank} < n/2: no involution can have Sym(τ) ⊆ U'
    els = group_elements(ctx.gens, G.V, cap)
    if els is None:
        return None, f'|Aut| = {ctx.order} too large to enumerate'
    out = []
    for e in els:
        if any(e[e[v]] != v for v in G.V):
            continue
        ok = True
        seen = set()
        for v in G.V:
            if v in seen:
                continue
            seen.update((v, e[v]))
            if not sp.contains([1 if z in (v, e[v]) else 0 for z in G.V]):
                ok = False
                break
        if ok:
            out.append(e)
    return out, f'rank U = {sp.rank}, |Aut| = {ctx.order}, H1 involutions: {len(out)}'


# ----------------------------------------------------------------------------- D-cyc clauses (per τ)


def matching_graph(G, tau):
    """Vertices: 2-cycles {i, τ i}; edge when ¬(Adj i j ↔ Adj i (τ j)). Lean: fromRel of
    r i j := i < τ i ∧ j < τ j ∧ ¬(Adj i j ↔ Adj i (τ j)) (r is symmetric for an
    automorphism τ, and independent of the representatives)."""
    reps = [i for i in G.V if i < tau[i]]
    E = {i: set() for i in reps}
    for i, j in itertools.combinations(reps, 2):
        if (j in G.adj[i]) != (tau[j] in G.adj[i]):
            E[i].add(j)
            E[j].add(i)
    return reps, E


def components(reps, E):
    comp = []
    seen = set()
    for r in reps:
        if r in seen:
            continue
        c = {r}
        todo = [r]
        while todo:
            x = todo.pop()
            for y in E[x]:
                if y not in c:
                    c.add(y)
                    todo.append(y)
        seen |= c
        comp.append(c)
    return comp


def tau_acyclic(G, tau):
    reps, E = matching_graph(G, tau)
    m = sum(len(E[i]) for i in reps) // 2
    return m == len(reps) - len(components(reps, E))  # forest iff |E| = |V| − #components


def _pairs_gadget(adj, verts, tau):
    """Graph on verts plus one hub per 2-cycle; hubs in their own colour class."""
    A = {v: set(adj[v]) for v in verts}
    hubs = []
    for v in verts:
        if v < tau[v]:
            h = ('h', v)
            hubs.append(h)
            A[h] = {v, tau[v]}
            A[v].add(h)
            A[tau[v]].add(h)
    return {v: frozenset(s) for v, s in A.items()}, hubs


def tau_pair_rigid(G, tau):
    """Lean: ∀ g : Perm, (g fixes τ-fixed vertices) → (g commutes with τ) → (g preserves
    adjacency among τ-moved vertices) → ∀ v, g v = v ∨ g v = τ v. Such g restricted to the
    moved set P are the automorphisms of G[P] preserving the partition into 2-cycles."""
    P = [v for v in G.V if tau[v] != v]
    if not P:
        return True
    sub = {v: G.adj[v] & frozenset(P) for v in P}
    A, hubs = _pairs_gadget(sub, P, tau)
    gens, _ = aut_group(A, [P, hubs])
    return all(g[h] == h for g in gens for h in hubs)


def tau_cut_connected(G, tau):
    reps, E = matching_graph(G, tau)
    return len(components(reps, E)) <= 1


def tau_exotic(G, tau):
    """Exotic datum (Lean, clause g): x fixed, π an involution fixing x and every moved
    vertex, π ≠ id, automorphism of G−x, and a τ-invariant set S of moved vertices closed
    under matching edges with |moved − S| = |supp π|."""
    F = [v for v in G.V if tau[v] == v]
    reps, E = matching_graph(G, tau)
    sizes = [2 * len(c) for c in components(reps, E)]
    reach = {0}
    for s in sizes:
        reach |= {r + s for r in reach}
    for x in F:
        rest = [v for v in F if v != x]
        if len(rest) > 10:
            return None
        for pi in _involutions(rest):
            supp = [v for v in rest if pi[v] != v]
            if not supp or len(supp) not in reach:
                continue
            full = {v: pi.get(v, v) for v in G.V}
            if all((full[b] in G.adj[full[a]]) == (b in G.adj[a])
                   for a in G.V for b in G.V if a != x and b != x and a < b):
                return True
    return False


def _involutions(items):
    items = list(items)
    if not items:
        yield {}
        return
    a = items[0]
    for rest in _involutions(items[1:]):
        d = dict(rest)
        d[a] = a
        yield d
    for i in range(1, len(items)):
        b = items[i]
        for rest in _involutions(items[1:i] + items[i + 1:]):
            d = dict(rest)
            d[a] = b
            d[b] = a
            yield d


def _layered(verts, weight, vcol, tau=None):
    """Encode a symmetric integer-weighted structure (weights 0..7) on verts as a vertex-
    coloured graph: three bit layers, vertical paths, optional hubs for τ 2-cycles."""
    A = defaultdict(set)
    L = 3
    for v in verts:
        for l in range(L - 1):
            A[(v, l)].add((v, l + 1))
            A[(v, l + 1)].add((v, l))
    for a, b in itertools.combinations(verts, 2):
        w = weight(a, b)
        assert 0 <= w < 8
        for l in range(L):
            if (w >> l) & 1:
                A[(a, l)].add((b, l))
                A[(b, l)].add((a, l))
    cells_key = {}
    for v in verts:
        for l in range(L):
            A[(v, l)]
            cells_key[(v, l)] = (0, l, vcol(v))
    if tau is not None:
        for v in verts:
            if v < tau[v]:
                h = ('h', v)
                A[h] |= {(v, 0), (tau[v], 0)}
                A[(v, 0)].add(h)
                A[(tau[v], 0)].add(h)
                cells_key[h] = (1, 0, 0)
    A = {v: frozenset(s) for v, s in A.items()}
    cells, _ = colour_cells(list(A), lambda z: cells_key[z])
    return A, cells


def tau_quotient_rigid_at(G, tau, x):
    """Lean (clause q): ∀ e : Perm, e x = x → e commutes with τ → e preserves, for a, b ≠ x,
    (Adj a b ∧ Adj a τb) and (Adj a b ∨ Adj a τb) → ∀ v, e v = v ∨ e v = τ v."""
    W = [v for v in G.V if v != x]

    def t(a, b):
        return (1 if b in G.adj[a] else 0) + (1 if tau[b] in G.adj[a] else 0)
    A, cells = _layered(W, t, lambda v: (t(v, v), tau[v] == v), tau)
    gens, _ = aut_group(A, cells)
    return all(g[(v, 0)] in ((v, 0), (tau[v], 0)) for g in gens for v in W)


def tau_pinned(G, tau, ctx):
    """Lean (clause p): ∃ u moved, (p1) the quotient by τ with the orbit of u deleted,
    decorated by orbit sizes and block edge counts, has no nontrivial automorphism; (p2)
    τu is the only b ≠ u with G−u−b ≅ G−u−τu; (p3) every automorphism κ of G−{u,τu} of odd
    order with τκτ = κ⁻¹ preserves the parity of G-degrees."""
    orbs = sorted({(min(v, tau[v]), max(v, tau[v])) for v in G.V})

    def block(P, R):
        return sum(1 for a in set(P) for b in set(R) if b in G.adj[a])
    for u in G.V:
        if tau[u] == u:
            continue
        i = (min(u, tau[u]), max(u, tau[u]))
        rest = [o for o in orbs if o != i]
        A, cells = _layered(rest, block, lambda o: (len(set(o)), block(o, o)))
        gens, _ = aut_group(A, cells)
        if not all(g[(o, 0)] == (o, 0) for g in gens for o in rest):
            continue
        t = ctx.t2[(u, tau[u])]
        if any(b != u and b != tau[u] and ctx.t2[(u, b)] == t for b in G.V):
            continue
        X = G.sub([u, tau[u]])
        xg, xo = aut_group(X, [list(X)])
        els = group_elements(xg, list(X), 200000)
        if els is None:
            return None
        ok = True
        for k in els:
            if not all(k[tau[k[x]]] == tau[x] for x in X):
                continue
            # order
            o = 1
            cur = dict(k)
            while any(cur[x] != x for x in X):
                cur = {x: k[cur[x]] for x in X}
                o += 1
            if o % 2 == 1 and any(G.deg[k[x]] % 2 != G.deg[x] % 2 for x in X):
                ok = False
                break
        if ok:
            return True
    return False


# ----------------------------------------------------------------------------- driver

COMMON = ['P', 'GLUE', 'D', 'N', 'PP', 'SW', 'AB', 'TW', 'PH', 'BS4', 'CR1', 'WR']


def evaluate(G, mates=None, skip=(), budget=None, log=None):
    """Returns dict: conjunct name -> (leaf conjunct value True/False/None, detail).
    Leaf conjunct value for a sibling class X is `not in_class`."""
    res = {}
    t0 = time.time()
    ctx = Ctx(G)
    res['_aut'] = ctx.order
    ok, det = c_C0(ctx)
    res['C0'] = (ok, det)
    fns = {'P': c_P, 'GLUE': c_GLUE, 'D': c_D, 'N': c_N, 'PP': c_PP, 'SW': c_SW, 'AB': c_AB,
           'TW': c_TW, 'CR1': c_CR1, 'WR': c_WR,
           'PH': lambda c: c_PH(c, deadline=(time.time() + budget) if budget else None),
           'BS4': lambda c: c_BS4(c, mates)}
    order = ['P', 'D', 'N', 'GLUE', 'PP', 'SW', 'AB', 'CR1', 'WR', 'BS4', 'TW', 'PH']
    for name in order:
        if name in skip:
            res[name] = (None, 'skipped')
            continue
        t1 = time.time()
        try:
            inc, det = fns[name](ctx)
        except TimeoutError:
            inc, det = None, 'time budget exceeded'
        res[name] = (None if inc is None else (not inc), det)
        if log:
            log(f'  {G.name} {name}: in_class={inc} ({time.time() - t1:.1f}s) {det}')
    taus, note = h1_involutions(ctx)
    res['H1'] = (None if taus is None else len(taus) > 0, note)
    if taus:
        cyc, rc, gg, qq, pp = [], [], [], [], []
        for tau in taus:
            F = [v for v in G.V if tau[v] == v]
            P = [v for v in G.V if tau[v] != v]
            rigid = tau_pair_rigid(G, tau)
            two = len(F) >= 2
            cyc.append(not tau_acyclic(G, tau))
            rc.append(rigid and tau_cut_connected(G, tau) and len(F) <= len(P) and two)
            ex = tau_exotic(G, tau) if (rigid and two) else False
            gg.append(None if ex is None else (rigid and two and not ex))
            qq.append(any(tau_quotient_rigid_at(G, tau, x) for x in F))
            pp.append(tau_pinned(G, tau, ctx))
        res['CYC'] = (all(cyc), f'per τ cyclic={cyc}')
        for nm, lst in (('RC', rc), ('g', gg), ('q', qq), ('p', pp)):
            res[nm] = (None if any(v is None for v in lst) else not any(lst), f'per τ in_class={lst}')
        res['_taus'] = [[tau[v] for v in G.V] for tau in taus]
    res['_time'] = round(time.time() - t0, 1)
    return res


def verdict(res):
    common = ['C0'] + COMMON
    vals = [res[c][0] for c in common]
    fail = [c for c in common if res[c][0] is False]
    unk = [c for c in common if res[c][0] is None]
    h1 = res['H1'][0]
    out = {}
    if fail or h1 is True:
        out['D-noH1'] = 'no'
    elif unk or h1 is None:
        out['D-noH1'] = 'undecided'
    else:
        out['D-noH1'] = 'MEMBER'
    extra = ['CYC', 'RC', 'g', 'q', 'p']
    if fail or h1 is False or any(res.get(c, (None,))[0] is False for c in extra):
        out['D-cyc'] = 'no'
    elif unk or h1 is None or any(res.get(c, (None,))[0] is None for c in extra):
        out['D-cyc'] = 'undecided'
    else:
        out['D-cyc'] = 'MEMBER'
    return out, fail, unk
