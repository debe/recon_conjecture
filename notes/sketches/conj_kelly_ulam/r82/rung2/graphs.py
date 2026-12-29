#!/usr/bin/env python3
"""Round 82, line RUNG2: named ambient graphs (explicit constructions and published lists only).
spec examples: srg25:0  srg26:3  srg28:1  srg29:5  paley:13  lattice:5  triangular:7  petersen
clebsch  shrikhande  schlafli  hamming:3,3  johnson:6,3  kneser:7,2  cube:4  heawood  pappus
desargues  coxeter  dodecahedron  tuttecoxeter  crown:5  g6:<graph6>   suffix ~ = complement"""
import os, itertools
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
FILES = {'srg25': 'sr251256.g6', 'srg26': 'sr261034.g6', 'srg28': 'sr281264.g6', 'srg29': 'sr291467.g6',
         'srg16': 'sr16.g6', 'srg36': 'sr361446.g6', 'srg40': 'sr401224.g6'}

def named(spec):
    comp = spec.endswith('~')
    if comp:
        spec = spec[:-1]
    name, _, arg = spec.partition(':')
    if name in FILES:
        lines = open(os.path.join(HERE, 'data', FILES[name])).read().split()
        G = nx.from_graph6_bytes(lines[int(arg)].encode())
    elif name == 'g6':
        G = nx.from_graph6_bytes(arg.encode())
    elif name == 'paley':
        q = int(arg); sq = {(x * x) % q for x in range(1, q)}
        G = nx.Graph(); G.add_nodes_from(range(q))
        G.add_edges_from((x, y) for x in range(q) for y in range(x + 1, q) if (y - x) % q in sq)
    elif name == 'lattice':
        m = int(arg); G = nx.cartesian_product(nx.complete_graph(m), nx.complete_graph(m))
    elif name == 'hamming':
        d, q = map(int, arg.split(',')); G = nx.complete_graph(q)
        for _ in range(d - 1):
            G = nx.convert_node_labels_to_integers(nx.cartesian_product(G, nx.complete_graph(q)))
    elif name == 'triangular':
        G = nx.line_graph(nx.complete_graph(int(arg)))
    elif name == 'johnson' or name == 'kneser':
        m, k = map(int, arg.split(','))
        V = [frozenset(c) for c in itertools.combinations(range(m), k)]
        G = nx.Graph(); G.add_nodes_from(range(len(V)))
        want = (k - 1) if name == 'johnson' else 0
        G.add_edges_from((i, j) for i in range(len(V)) for j in range(i + 1, len(V)) if len(V[i] & V[j]) == want)
    elif name == 'cube':
        G = nx.hypercube_graph(int(arg))
    elif name == 'crown':
        m = int(arg); G = nx.Graph()
        G.add_edges_from(((0, i), (1, j)) for i in range(m) for j in range(m) if i != j)
    elif name == 'sel':
        # weighted selector blow-up S_r(a) of arXiv:2608.11930 (ports = false-twin classes of sizes a_i,
        # pair vertices q_ij ~ P_i, P_j; selector vertices z_F (F in the even orbit of the seed X_r:
        # clique on the first r/2 labels, matching i -- i + r/2), z_F ~ q_ij iff ij in E(F); the z_F a clique)
        a = [int(x) for x in arg.split(',')]; r = len(a); k = r // 2
        seed = frozenset(frozenset(e) for e in list(itertools.combinations(range(k), 2)) + [(i, i + k) for i in range(k)])
        def even(p):
            return sum(1 for i in range(r) for j in range(i + 1, r) if p[i] > p[j]) % 2 == 0
        fam = sorted({frozenset(frozenset(p[x] for x in e) for e in seed) for p in itertools.permutations(range(r)) if even(p)},
                     key=lambda F: sorted(tuple(sorted(e)) for e in F))
        G = nx.Graph()
        P = [[('p', i, c) for c in range(a[i])] for i in range(r)]
        for i in range(r): G.add_nodes_from(P[i])
        for i, j in itertools.combinations(range(r), 2):
            G.add_edges_from((('q', i, j), x) for x in P[i] + P[j])
        Z = [('z', n) for n in range(len(fam))]
        G.add_edges_from(itertools.combinations(Z, 2))
        for n, F in enumerate(fam):
            G.add_edges_from((Z[n], ('q',) + tuple(sorted(e))) for e in F)
        G = nx.convert_node_labels_to_integers(G, ordering='sorted')
    elif name == 'petersen': G = nx.petersen_graph()
    elif name == 'heawood': G = nx.heawood_graph()
    elif name == 'pappus': G = nx.pappus_graph()
    elif name == 'desargues': G = nx.desargues_graph()
    elif name == 'dodecahedron': G = nx.dodecahedral_graph()
    elif name == 'coxeter': G = nx.coxeter_graph()
    elif name == 'tuttecoxeter': G = nx.LCF_graph(30, [-13, -9, 7, -7, 9, 13], 5)
    elif name == 'clebsch':
        G = nx.Graph(); G.add_nodes_from(range(16))
        G.add_edges_from((x, y) for x in range(16) for y in range(x + 1, 16) if bin(x ^ y).count('1') in (1, 4))
    elif name == 'shrikhande':
        G = nx.Graph(); V = [(a, b) for a in range(4) for b in range(4)]
        D = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
        G.add_nodes_from(V)
        G.add_edges_from((u, w) for u in V for w in V if u < w and ((u[0] - w[0]) % 4, (u[1] - w[1]) % 4) in D)
    elif name == 'schlafli':
        # 27 lines: a_i, b_i (i<6), c_ij; adjacency = skew lines complement convention: use the
        # collinearity graph of GQ(2,4) complement = srg(27,16,10,8): vertices adjacent iff lines are skew
        A = [('a', i) for i in range(6)]; B = [('b', i) for i in range(6)]
        C = [('c', i, j) for i in range(6) for j in range(i + 1, 6)]
        V = A + B + C
        def meet(x, y):
            if x[0] == 'a' and y[0] == 'a' or x[0] == 'b' and y[0] == 'b': return False
            if {x[0], y[0]} == {'a', 'b'}: return x[1] != y[1]
            if x[0] == 'c' and y[0] == 'c': return not ({x[1], x[2]} & {y[1], y[2]})
            c, o = (x, y) if x[0] == 'c' else (y, x)
            return o[1] in (c[1], c[2])
        G = nx.Graph(); G.add_nodes_from(V)
        G.add_edges_from((x, y) for i, x in enumerate(V) for y in V[i + 1:] if not meet(x, y))
    else:
        raise SystemExit('unknown spec ' + spec)
    G = nx.convert_node_labels_to_integers(G, ordering='sorted') if name not in FILES and name not in ('g6', 'sel') else G
    if comp:
        G = nx.complement(G)
    return G
