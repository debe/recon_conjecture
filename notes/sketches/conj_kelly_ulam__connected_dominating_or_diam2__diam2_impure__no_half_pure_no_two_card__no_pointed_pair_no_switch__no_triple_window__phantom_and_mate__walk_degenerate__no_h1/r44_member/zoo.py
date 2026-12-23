#!/usr/bin/env python3
"""r44: named graphs (constructions only; no enumeration, no sampling)."""
import itertools
from eval_leaf import Gr, aut_group, UF, srg_params


def from_adjfn(verts, adjfn, name):
    verts = list(verts)
    idx = {v: i for i, v in enumerate(verts)}
    return Gr(len(verts), [(idx[a], idx[b]) for a, b in itertools.combinations(verts, 2) if adjfn(a, b)], name)


def cycle(n):
    return Gr(n, [(i, (i + 1) % n) for i in range(n)], f'C{n}')


def circulant(n, S, name):
    S = {s % n for s in S} | {(-s) % n for s in S}
    return from_adjfn(range(n), lambda a, b: (a - b) % n in S, name)


def paley(q):
    sq = {(i * i) % q for i in range(1, q)}
    return circulant(q, sq, f'Paley({q})')


def andrasfai(k):
    n = 3 * k - 1
    return circulant(n, [j for j in range(n) if j % 3 == 1], f'Andrasfai({k})')


def rook(m):
    V = [(i, j) for i in range(m) for j in range(m)]
    return from_adjfn(V, lambda a, b: (a[0] == b[0]) != (a[1] == b[1]), f'Rook({m}x{m})')


def shrikhande():
    D = {(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)}
    V = [(i, j) for i in range(4) for j in range(4)]
    return from_adjfn(V, lambda a, b: ((a[0] - b[0]) % 4, (a[1] - b[1]) % 4) in D, 'Shrikhande')


def triangular(m):
    V = list(itertools.combinations(range(m), 2))
    return from_adjfn(V, lambda a, b: len(set(a) & set(b)) == 1, f'T({m})')


def kneser(m):
    V = list(itertools.combinations(range(m), 2))
    return from_adjfn(V, lambda a, b: len(set(a) & set(b)) == 0, f'Kneser({m},2)')


def switch(G, X, name):
    X = set(X)
    return from_adjfn(G.V, lambda a, b: (b in G.adj[a]) != ((a in X) != (b in X)), name)


def chang(i):
    T = triangular(8)
    V = list(itertools.combinations(range(8), 2))
    sets = {1: [(0, 1), (2, 3), (4, 5), (6, 7)],
            2: [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (0, 7)],
            3: [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (3, 7)]}
    return switch(T, [V.index(e) for e in sets[i]], f'Chang{i}')


def schlafli():
    T = triangular(8)
    S = switch(T, T.adj[0], 'tmp')
    assert not S.adj[0]
    G = S.minus([0], 'Schlafli')
    return G


def clebsch():
    V = list(itertools.product(range(2), repeat=4))
    D = {(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)}
    return from_adjfn(V, lambda a, b: tuple(x ^ y for x, y in zip(a, b)) in D, 'Clebsch')


def petersen():
    G = kneser(5)
    G.name = 'Petersen'
    return G


def line_graph(G, name):
    E = G.edges()
    return from_adjfn(E, lambda a, b: len(set(a) & set(b)) == 1, name)


def complete(n):
    return Gr(n, list(itertools.combinations(range(n), 2)), f'K{n}')


def k33():
    return Gr(6, [(i, 3 + j) for i in range(3) for j in range(3)], 'K3,3')


def hoffman_singleton():
    V = [(t, h, j) for t in range(2) for h in range(5) for j in range(5)]

    def adj(a, b):
        if a[0] == b[0]:
            if a[1] != b[1]:
                return False
            d = (a[2] - b[2]) % 5
            return d in ((1, 4) if a[0] == 0 else (2, 3))
        if a[0] == 1:
            a, b = b, a
        return (a[1] * b[1] + a[2]) % 5 == b[2]
    return from_adjfn(V, adj, 'HoffmanSingleton')


def higman_sims():
    """∞, 22 points, 77 blocks of S(3,6,22) (octads of the extended Golay code through two
    fixed coordinates)."""
    g = 0b101011100011  # x^11+x^9+x^7+x^6+x^5+x+1, generator of the [23,12] Golay code
    words = set()
    for m in range(1 << 12):
        w = 0
        for i in range(12):
            if (m >> i) & 1:
                w ^= g << i
        if bin(w).count('1') % 2:
            w |= 1 << 23
        words.add(w)
    octads = [w for w in words if bin(w).count('1') == 8]
    assert len(octads) == 759, len(octads)
    blocks = [frozenset(i - 2 for i in range(2, 24) if (w >> i) & 1) for w in octads if (w & 3) == 3]
    assert len(blocks) == 77 and all(len(b) == 6 for b in blocks)
    V = ['inf'] + list(range(22)) + blocks

    def adj(a, b):
        ka = 0 if a == 'inf' else (1 if isinstance(a, int) else 2)
        kb = 0 if b == 'inf' else (1 if isinstance(b, int) else 2)
        if ka > kb:
            a, b, ka, kb = b, a, kb, ka
        if (ka, kb) == (0, 1):
            return True
        if (ka, kb) == (1, 2):
            return a in b
        if (ka, kb) == (2, 2):
            return not (a & b)
        return False
    return from_adjfn(V, adj, 'HigmanSims')


def gq_w3():
    pts = []
    for v in itertools.product(range(3), repeat=4):
        nz = next((x for x in v if x), None)
        if nz == 1:
            pts.append(v)
    assert len(pts) == 40
    return from_adjfn(pts, lambda a, b: (a[0] * b[1] - a[1] * b[0] + a[2] * b[3] - a[3] * b[2]) % 3 == 0, 'GQ(3,3)=W(3)')


def vertex_orbit_reps(G):
    gens, order = aut_group(G.adj, [G.V])
    uf = UF()
    for v in G.V:
        for g in gens:
            uf.union(v, g[v])
    reps = sorted({uf.find(v) for v in G.V})
    sizes = {r: sum(1 for v in G.V if uf.find(v) == r) for r in reps}
    return reps, sizes, order


def edge_orbit_reps(G):
    gens, order = aut_group(G.adj, [G.V])
    uf = UF()
    for e in G.edges():
        for g in gens:
            a, b = g[e[0]], g[e[1]]
            uf.union(e, (min(a, b), max(a, b)))
    return sorted({uf.find(e) for e in G.edges()})


def minus_edge(G, e, name):
    return Gr(G.n, [f for f in G.edges() if f != e], name)


def srg_mates():
    """Complete lists of strongly regular graphs per parameter set (literature; UNVERIFIED
    in this repository: Shrikhande 1959 for (16,6,2,2); Chang 1959/1960 and Hoffman 1960 for
    (28,12,6,4); Seidel 1968 for (16,5,0,2), (27,16,10,8) and complements; Gewirtz 1969 /
    Higman-Sims for (100,22,0,6); Hoffman-Singleton 1960 for (50,7,0,1); small cases by
    Brouwer's tables). Paley(29) is deliberately absent: there are 41 SRG(29,14,6,7)."""
    lst = [[shrikhande(), rook(4)], [triangular(8), chang(1), chang(2), chang(3)],
           [clebsch()], [clebsch().complement('coClebsch')], [schlafli()],
           [schlafli().complement('coSchlafli')], [paley(13)], [paley(17)], [rook(3)],
           [petersen()], [triangular(5)], [kneser(6)], [triangular(6)], [cycle(5)],
           [kneser(7)], [triangular(7)], [hoffman_singleton()], [higman_sims()]]
    out = {}
    for L in lst:
        par = srg_params(L[0].adj)
        assert par is not None and all(srg_params(M.adj) == par for M in L), L[0].name
        out[par] = L
    # the complements of a complete list form a complete list for the complementary parameters
    for par, L in list(out.items()):
        Lc = [M.complement('co' + M.name) for M in L]
        cpar = srg_params(Lc[0].adj)
        if cpar is not None and cpar not in out:
            out[cpar] = Lc
    return out


def targets():
    """name -> Gr. S − v is taken for one vertex per Aut(S)-orbit."""
    out = {}

    def add_minus_v(S, tag=None):
        reps, sizes, order = vertex_orbit_reps(S)
        for r in reps:
            nm = f'{S.name} − v' + ('' if len(reps) == 1 else f' (orbit of size {sizes[r]}, v={r})')
            out[nm] = S.minus([r], nm)

    def add_minus_e(S):
        for e in edge_orbit_reps(S):
            nm = f'{S.name} − e' + (f' (e={e})')
            out[nm] = minus_edge(S, e, nm)

    add_minus_v(shrikhande())
    for i in (1, 2, 3):
        add_minus_v(chang(i))
    add_minus_v(triangular(8))
    add_minus_v(clebsch())
    add_minus_v(clebsch().complement('coClebsch'))
    add_minus_v(schlafli())
    add_minus_v(schlafli().complement('coSchlafli=GQ(2,4)'))
    add_minus_v(rook(4))
    add_minus_v(paley(13))
    add_minus_v(paley(17))
    for H, nm in ((complete(4), 'L(K4)'), (petersen(), 'L(Petersen)'), (k33(), 'L(K3,3)')):
        L = line_graph(H, nm)
        out[nm] = L
        add_minus_v(L)
    add_minus_v(petersen())
    add_minus_v(kneser(6))
    add_minus_v(triangular(6))
    add_minus_v(kneser(7))
    add_minus_v(triangular(7))
    for k in (3, 4, 5, 6):
        A = andrasfai(k)
        out[A.name] = A
        add_minus_v(A)
    add_minus_e(shrikhande())
    add_minus_e(clebsch())
    add_minus_e(paley(13))
    add_minus_e(petersen())
    add_minus_e(rook(4))
    out['Shrikhande'] = shrikhande()
    out['C5'] = cycle(5)
    return out


def big_targets():
    out = {}
    for S in (hoffman_singleton(), gq_w3(), higman_sims()):
        nm = f'{S.name} − v'
        out[nm] = S.minus([0], nm)
    return out


# ----------------------------------------------------------------------------- second batch


def latin_square_graph(table, name):
    """L_3 of a Latin square: cells adjacent when they share row, column or symbol."""
    m = len(table)
    V = [(i, j) for i in range(m) for j in range(m)]
    return from_adjfn(V, lambda a, b: a[0] == b[0] or a[1] == b[1] or table[a[0]][a[1]] == table[b[0]][b[1]], name)


def cayley_table(elems, mul):
    idx = {e: i for i, e in enumerate(elems)}
    return [[idx[mul(a, b)] for b in elems] for a in elems]


def group_tables():
    out = {}
    for m in (5, 6, 7, 8):
        out[f'Z{m}'] = cayley_table(list(range(m)), lambda a, b, m=m: (a + b) % m)
    s3 = list(itertools.permutations(range(3)))
    out['S3'] = cayley_table(s3, lambda a, b: tuple(a[b[i]] for i in range(3)))
    z23 = list(itertools.product(range(2), repeat=3))
    out['Z2^3'] = cayley_table(z23, lambda a, b: tuple(x ^ y for x, y in zip(a, b)))
    z42 = [(a, b) for a in range(4) for b in range(2)]
    out['Z4xZ2'] = cayley_table(z42, lambda a, b: ((a[0] + b[0]) % 4, a[1] ^ b[1]))
    # dihedral group of order 8 and quaternion group as permutation / matrix-free tables
    d4 = [(r, s) for r in range(4) for s in range(2)]
    out['D4'] = cayley_table(d4, lambda a, b: ((a[0] + (b[0] if a[1] == 0 else -b[0])) % 4, a[1] ^ b[1]))
    q8 = [(r, s) for r in range(4) for s in range(2)]      # x^r y^s, y^2 = x^2, y x = x^-1 y
    out['Q8'] = cayley_table(q8, lambda a, b: ((a[0] + (b[0] if a[1] == 0 else -b[0]) + (2 if a[1] and b[1] else 0)) % 4, a[1] ^ b[1]))
    return out


def lex_product(G, H, name):
    V = [(a, b) for a in G.V for b in H.V]
    return from_adjfn(V, lambda x, y: (y[0] in G.adj[x[0]]) or (x[0] == y[0] and y[1] in H.adj[x[1]]), name)


def strong_product(G, H, name):
    V = [(a, b) for a in G.V for b in H.V]

    def adj(x, y):
        a = x[0] == y[0] or y[0] in G.adj[x[0]]
        b = x[1] == y[1] or y[1] in H.adj[x[1]]
        return a and b
    return from_adjfn(V, adj, name)


def kneser3(m):
    V = list(itertools.combinations(range(m), 3))
    return from_adjfn(V, lambda a, b: not (set(a) & set(b)), f'Kneser({m},3)')


def mycielski(G, name):
    n = G.n
    edges = list(G.edges())
    for a, b in G.edges():
        edges += [(a, n + b), (b, n + a)]
    edges += [(n + i, 2 * n) for i in range(n)]
    return Gr(2 * n + 1, edges, name)


def pair_orbit_reps(G):
    gens, order = aut_group(G.adj, [G.V])
    uf = UF()
    for p in itertools.combinations(G.V, 2):
        for g in gens:
            a, b = g[p[0]], g[p[1]]
            uf.union(p, (min(a, b), max(a, b)))
    return sorted({uf.find(p) for p in itertools.combinations(G.V, 2)})


def targets2():
    import networkx as nx
    out = {}

    def add(G):
        out[G.name] = G

    def add_minus_v(S, also_self=False):
        if also_self:
            add(S)
        reps, sizes, order = vertex_orbit_reps(S)
        for r in reps:
            nm = f'{S.name} − v' + ('' if len(reps) == 1 else f' (orbit size {sizes[r]}, v={r})')
            out[nm] = S.minus([r], nm)

    def add_minus_2(S):
        for (a, b) in pair_orbit_reps(S):
            nm = f'{S.name} − {{{a},{b}}} ({"adjacent" if b in S.adj[a] else "non-adjacent"})'
            out[nm] = S.minus([a, b], nm)

    # complements of the first batch's SRG − v
    for S in (shrikhande(), rook(4), chang(1), chang(2), chang(3), triangular(8), triangular(5)):
        add_minus_v(S.complement('co' + S.name))
    add_minus_v(paley(29))
    # SRG minus two vertices
    for S in (shrikhande(), clebsch(), rook(4), paley(13), paley(17), petersen(), schlafli(), chang(1), chang(2), chang(3), rook(3)):
        add_minus_2(S)
    # Latin square graphs of group tables
    for nm, tab in group_tables().items():
        add_minus_v(latin_square_graph(tab, f'L3({nm})'))
    add_minus_v(kneser3(8))
    # Mycielski graphs, Chvatal and the networkx small named graphs
    c5 = cycle(5)
    m4 = mycielski(c5, 'Groetzsch=M(C5)')
    add_minus_v(m4, True)
    add_minus_v(mycielski(m4, 'M(Groetzsch)'), True)
    add_minus_v(mycielski(petersen(), 'M(Petersen)'), True)
    for fn in ('chvatal_graph', 'moebius_kantor_graph', 'pappus_graph', 'heawood_graph', 'frucht_graph',
               'icosahedral_graph', 'dodecahedral_graph', 'desargues_graph', 'cubical_graph', 'krackhardt_kite_graph',
               'sedgewick_maze_graph', 'truncated_tetrahedron_graph', 'house_x_graph', 'tutte_graph', 'truncated_cube_graph'):
        H = Gr.from_nx(getattr(nx, fn)(), fn.replace('_graph', ''))
        add_minus_v(H, True)
        add_minus_v(H.complement('co-' + H.name), True)
    # products with C5
    for H, nm in ((complete(2), 'C5[K2]'), (Gr(2, [], ''), 'C5[2K1]'), (c5, 'C5[C5]'), (Gr(3, [(0, 1), (1, 2)], ''), 'C5[P3]')):
        add_minus_v(lex_product(c5, H, nm), True)
    add_minus_v(strong_product(c5, c5, 'C5⊠C5'), True)
    add_minus_v(lex_product(petersen(), complete(2), 'Petersen[K2]'), True)
    # complements of Andrasfai − v and of cycle powers − v
    for k in (4, 5, 6):
        A = andrasfai(k)
        add_minus_v(A.complement('co' + A.name), True)
    return out


# ----------------------------------------------------------------------------- third batch


def frobenius_cayley(p, q, r, t):
    """Cayley graph of Z_p ⋊ Z_q ((a,b)(c,d) = (a + r^b c, b + d), r of order q mod p) with
    connection set B ∪ B⁻¹, B = {(1,0)} ∪ {(2^i − 1 mod p, 1) : 0 ≤ i < t} (an interval of a's gives an extra reflection). For odd pq the group has no
    involution; when the graph is a GRR (|Aut| = pq), deleting a vertex gives the
    Godsil–Kocay situation: trivial automorphism group and pseudosimilar vertices."""
    els = [(a, b) for a in range(p) for b in range(q)]

    def mul(x, y):
        return ((x[0] + pow(r, x[1], p) * y[0]) % p, (x[1] + y[1]) % q)

    def inv(x):
        b = (-x[1]) % q
        return ((-pow(r, b, p) * x[0]) % p, b)
    B = [(1, 0)] + [((2 ** i - 1) % p, 1) for i in range(t)]
    C = set(B) | {inv(x) for x in B}
    assert all(mul(x, inv(x)) == (0, 0) for x in els)
    return from_adjfn(els, lambda x, y: mul(inv(x), y) in C, f'Cay(Z{p}⋊Z{q}; t={t})')


def targets3():
    out = {}
    for (p, q, r) in ((7, 3, 2), (13, 3, 3), (11, 5, 3)):
        for t in range(2, 9):
            S = frobenius_cayley(p, q, r, t)
            gens, order = aut_group(S.adj, [S.V])
            if order != p * q or (p == 7 and t > 3):
                continue
            nm = f'{S.name} [GRR, deg {S.deg[0]}] − v'
            out[nm] = S.minus([0], nm)
            Sc = S.complement('co' + S.name)
            nm = f'{Sc.name} [GRR, deg {Sc.deg[0]}] − v'
            out[nm] = Sc.minus([0], nm)
    return out
