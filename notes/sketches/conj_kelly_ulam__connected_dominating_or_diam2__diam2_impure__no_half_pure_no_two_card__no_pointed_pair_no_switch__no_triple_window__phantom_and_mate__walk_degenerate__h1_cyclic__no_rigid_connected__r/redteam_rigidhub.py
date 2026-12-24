# Red team, round 48: literal check of TwoRigid / RigidHub hypotheses on ONE named graph.
# Not a search. Independent of the author's sanity_cycle_powers.py.txt:
#  * graph taken from the graph6 string itself (and compared with C19^5 - v by isomorphism);
#  * tau found from the full automorphism group (networkx VF2), not assumed;
#  * integral H1 decided in EXACT rational arithmetic (sympy), in the literal form
#    "every integer f orthogonal to all walk vectors and all degree-class indicators is
#    tau-antisymmetric", via the equivalent condition  Sym_tau  is contained in  W
#    (W = span of walk vectors A^k 1, k < n, and degree indicators; W is tau-symmetric);
#  * rigidAt decided by brute force over ALL permutations of the remaining orbits.
# Fidelity notes are at the bottom of review.md.
import itertools, sys
import networkx as nx
import sympy

G6 = b"Q~~zx{^BwN_^?^?NoB}?^w@~oBw"
G = nx.from_graph6_bytes(G6)
n = G.number_of_nodes()
V = list(range(n))
adj = lambda a, b: G.has_edge(a, b)

# compare with C19^5 - v
C = nx.circulant_graph(19, range(1, 6)); C.remove_node(0)
print("n =", n, "edges =", G.number_of_edges(), "iso to C19^5 - v:", nx.is_isomorphic(G, C))

# D2H1 metric part
Gc = nx.complement(G)
d2 = nx.is_connected(G) and nx.is_connected(Gc) and nx.diameter(G) <= 2 and nx.diameter(Gc) <= 2
print("connected, co-connected, both diameters <= 2:", d2)

# automorphisms
auts = [dict(m) for m in nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()]
print("|Aut| =", len(auts))
invs = [a for a in auts if any(a[x] != x for x in V) and all(a[a[x]] == x for x in V)]
print("nontrivial involutive automorphisms:", len(invs))

def H1(t):
    A = sympy.Matrix(n, n, lambda i, j: 1 if adj(i, j) else 0)
    w = sympy.ones(n, 1); cols = []
    for _ in range(n + 1):
        cols.append(w); w = A * w
    for d in sorted({G.degree(x) for x in V}):
        cols.append(sympy.Matrix([1 if G.degree(x) == d else 0 for x in V]))
    W = sympy.Matrix.hstack(*cols)
    # every column of W is tau-symmetric (sanity):
    assert all(W[t[x], c] == W[x, c] for x in V for c in range(W.cols))
    orbs = sorted({frozenset({x, t[x]}) for x in V}, key=min)
    Sym = sympy.Matrix.hstack(*[sympy.Matrix([1 if x in o else 0 for x in V]) for o in orbs])
    rW = W.rank(); rWS = sympy.Matrix.hstack(W, Sym).rank()
    return rW == rWS, rW, len(orbs)

def analyse(t):
    orb = lambda x: frozenset({x, t[x]})
    Om = sorted({orb(x) for x in V}, key=min)
    blk = {(P, R): sum(1 for x in P for y in R if adj(x, y)) for P in Om for R in Om}
    match = lambda x, y: orb(x) != orb(y) and t[x] != x and t[y] != y and (adj(x, y) != adj(x, t[y]))
    def rigidAt(i):
        rest = [p for p in Om if p != i]
        cnt = 0
        for perm in itertools.permutations(rest):
            e = dict(zip(rest, perm))
            if all(len(p) == len(e[p]) for p in rest) and \
               all(blk[(p, q)] == blk[(e[p], e[q])] for p in rest for q in rest):
                cnt += 1
        return cnt == 1, cnt  # identity always counts
    rig = {i: rigidAt(i) for i in Om}
    return orb, Om, blk, match, rig

def reach(edge, s, targets):
    seen = {s}; st = [s]
    while st:
        a = st.pop()
        for b in V:
            if b not in seen and a != b and (edge(a, b) or edge(b, a)):  # fromRel symmetrises
                seen.add(b); st.append(b)
    return all(x in seen for x in targets)

for t in invs:
    ok, rW, m = H1(t)
    print("tau fixed points:", [x for x in V if t[x] == x], " orbits:", m, " rank W:", rW,
          " integral H1:", ok)
    orb, Om, blk, match, rig = analyse(t)
    print("rigidAt per orbit (rigid, #block-preserving perms):",
          [(sorted(i), rig[i]) for i in Om])
    pairs = []
    for u in V:
        for u2 in V:
            if t[u] == u or t[u2] == u2 or orb(u) == orb(u2) or match(u, u2): continue
            if not (rig[orb(u)][0] and rig[orb(u2)][0]): continue
            Nu = [x for x in V if match(u, x)]
            edge = lambda c, e: match(c, e) and orb(c) not in (orb(u), orb(u2)) \
                and orb(e) not in (orb(u), orb(u2))
            if all(reach(edge, x, Nu) for x in Nu[:1]):  # reachability is an equivalence
                pairs.append((u, u2))
    print("TwoRigid witness pairs (u,u'):", len(pairs), pairs[:4])
    if pairs:
        u, u2 = pairs[0]
        Nu = [x for x in V if match(u, x)]
        print("  witness", (u, u2), ": matching neighbours of u:", Nu,
              " orbits hit:", len({orb(x) for x in Nu}),
              " block(u,u'):", blk[(orb(u), orb(u2))])
    # matching graph on orbits: edges / is it a cycle-containing graph; degree of hub
    MGo = nx.Graph(); MGo.add_nodes_from(range(len(Om)))
    idx = {o: k for k, o in enumerate(Om)}
    for x in V:
        for y in V:
            if match(x, y): MGo.add_edge(idx[orb(x)], idx[orb(y)])
    print("orbit matching graph: edges", MGo.number_of_edges(), "connected", nx.is_connected(MGo),
          "cyclic", MGo.number_of_edges() >= MGo.number_of_nodes())

# Clause p2 of the checked sibling __p (unique partner in the card G - u) for the unique tau:
# fails at every moved u, so C19^5 - v is not in __p (nor in found_pinned_parity_reconstruction's
# class).  q, g and h1_rigid_connected need a tau-fixed vertex; tau is fixed-point free here.
for t in invs:
    fails = []
    for u in V:
        H = G.copy(); H.remove_node(u)
        A = H.copy(); A.remove_node(t[u])
        others = [b for b in H if b != t[u] and nx.is_isomorphic(nx.restricted_view(H, [b], []), A)]
        fails.append(bool(others))
    print("p2 fails at every moved u:", all(fails))
