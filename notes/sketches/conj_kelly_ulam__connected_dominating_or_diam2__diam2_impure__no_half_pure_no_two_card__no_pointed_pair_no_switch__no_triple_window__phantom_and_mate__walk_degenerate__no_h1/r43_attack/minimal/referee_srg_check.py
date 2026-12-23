"""Referee check for r43 minimal, Proposition F (named graphs only, no enumeration).

For S in {Paley(9), Paley(13), Paley(17), Paley(29), Shrikhande, Chang-1} and G = S - v:
  1. D2 and DSR of G (step 1 of Proposition F);
  2. membership of G in three CHECKED sibling classes of the leaf, evaluated literally
     from their Lean predicates:
       pure_degree_class (Lemma P), level_half_pure (Theorem D), two_card_narrow (N).
If G lies in any of them, G is not in the leaf class (the leaf conjoins their negations).
"""
import itertools, sys
import networkx as nx

def paley(q):
    # q prime here (9 handled separately)
    sq = {(i * i) % q for i in range(1, q)}
    G = nx.Graph(); G.add_nodes_from(range(q))
    for a in range(q):
        for b in range(a + 1, q):
            if (b - a) % q in sq:
                G.add_edge(a, b)
    return G

def rook33():
    return nx.cartesian_product(nx.complete_graph(3), nx.complete_graph(3))

def shrikhande():
    G = nx.Graph()
    V = [(i, j) for i in range(4) for j in range(4)]
    G.add_nodes_from(V)
    D = [(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)]
    for (a, b) in V:
        for (c, d) in D:
            G.add_edge((a, b), ((a + c) % 4, (b + d) % 4))
    return G

def chang1():
    L = nx.line_graph(nx.complete_graph(8))
    M = {(0, 1), (2, 3), (4, 5), (6, 7)}
    X = set(M)
    G = nx.Graph(); G.add_nodes_from(L.nodes())
    for u, v in itertools.combinations(L.nodes(), 2):
        adj = L.has_edge(u, v)
        if (u in X) != (v in X):
            adj = not adj
        if adj:
            G.add_edge(u, v)
    return G

def srg_params(S):
    nodes = list(S.nodes()); degs = {S.degree(v) for v in nodes}
    assert len(degs) == 1
    k = degs.pop(); lam = set(); mu = set()
    for a, b in itertools.combinations(nodes, 2):
        c = len(set(S[a]) & set(S[b]))
        (lam if S.has_edge(a, b) else mu).add(c)
    assert len(lam) == 1 and len(mu) == 1, (lam, mu)
    return len(nodes), k, lam.pop(), mu.pop()

def d2(G):
    C = nx.complement(G)
    return nx.diameter(G) <= 2 and nx.diameter(C) <= 2

def dsr(G):
    phi = {}
    for a, b in itertools.permutations(G.nodes(), 2):
        key = (G.has_edge(a, b), G.degree(a), G.degree(b))
        c = len(set(G[a]) & set(G[b]))
        phi.setdefault(key, set()).add(c)
    return all(len(s) == 1 for s in phi.values()), {k: min(v) for k, v in phi.items()}

class IsoClasses:
    def __init__(self):
        self.reps = []  # (hash, graph, id)
    def cid(self, H):
        h = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
        for (hh, R, i) in self.reps:
            if hh == h and nx.is_isomorphic(R, H):
                return i
        i = len(self.reps); self.reps.append((h, H, i)); return i

def two_cards(G):
    ic = IsoClasses(); cid = {}
    for a, b in itertools.combinations(G.nodes(), 2):
        c = ic.cid(G.subgraph([w for w in G.nodes() if w not in (a, b)]).copy())
        cid[(a, b)] = cid[(b, a)] = c
    return cid

def one_cards(G):
    ic = IsoClasses()
    return {a: ic.cid(G.subgraph([w for w in G.nodes() if w != a]).copy()) for a in G.nodes()}

def pure_degree_class(G, cid):
    deg = dict(G.degree()); V = list(G.nodes())
    for u in V:
        ok = True
        for x, y in itertools.permutations(V, 2):
            if deg[x] != deg[u] or not ok: continue
            for x2, y2 in itertools.permutations(V, 2):
                if deg[x2] == deg[u] and cid[(x, y)] == cid[(x2, y2)] and G.has_edge(x, y) != G.has_edge(x2, y2):
                    ok = False; break
        if ok: return True, u
    return False, None

def level_half_pure(G, cid):
    deg = dict(G.degree()); V = list(G.nodes())
    def forced(u, y):
        for x2, y2 in itertools.permutations(V, 2):
            if deg[x2] == deg[u] and cid[(u, y)] == cid[(x2, y2)] and G.has_edge(x2, y2) != G.has_edge(u, y):
                return False
        return True
    for u in V:
        fy = {y: forced(u, y) for y in V if y != u}
        good = True
        for j in range(len(V) + 1):
            A = all(fy[y] for y in V if y != u and G.has_edge(u, y) and deg[y] == j + 1)
            B = all(fy[y] for y in V if y != u and not G.has_edge(u, y) and deg[y] == j)
            if not (A or B): good = False; break
        if good: return True, u
    return False, None

def two_card_narrow(G, c1, limit=20000):
    deg = dict(G.degree()); V = list(G.nodes()); ds = sorted(set(deg.values()))
    if not (len(ds) <= 2 and (len(ds) == 1 or ds[1] == ds[0] + 1)): return False, 'degrees'
    for x, y in itertools.combinations(V, 2):
        if deg[x] == deg[y] and c1[x] != c1[y]: return False, 'same-degree cards differ'
    for u in V:
        for u2 in V:
            if c1[u] != c1[u2]: continue
            A = G.subgraph([w for w in V if w != u]); B = G.subgraph([w for w in V if w != u2])
            gm = nx.algorithms.isomorphism.GraphMatcher(A, B)
            for t, al in enumerate(gm.isomorphisms_iter()):
                for xx in G[u]:
                    if not G.has_edge(u2, al[xx]):
                        return True, (u, u2, xx)
                if t > limit: break
    return False, 'no non-extending card iso found (bounded search)'

def run(name, S):
    nu, k, lam, mu = srg_params(S)
    v = next(iter(S.nodes()))
    G = S.copy(); G.remove_node(v)
    G = nx.convert_node_labels_to_integers(G)
    hyp = nu >= 9 and mu >= 2 and nu - 2 * k + lam >= 2
    isdsr, _ = dsr(G)
    cid = two_cards(G); c1 = one_cards(G)
    P = pure_degree_class(G, cid); D = level_half_pure(G, cid); N = two_card_narrow(G, c1)
    print(f'{name}: srg{(nu, k, lam, mu)} PropF-hyp={hyp} n={G.number_of_nodes()} D2={d2(G)} DSR={isdsr} '
          f'#1-card-types={len(set(c1.values()))} #2-card-types={len(set(cid.values()))} '
          f'pure_degree_class={P[0]} level_half_pure={D[0]} two_card_narrow={N}')
    sys.stdout.flush()

if __name__ == '__main__':
    run('Paley(9)', nx.convert_node_labels_to_integers(rook33()))
    for q in (13, 17, 29):
        run(f'Paley({q})', paley(q))
    run('Shrikhande', shrikhande())
    run('Chang-1', chang1())
