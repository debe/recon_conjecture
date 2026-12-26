# Formal hom-equation system, level by number of edges e.
# Unknowns: rooted connected graphs (F,rho) with e edges, rho neither a leaf nor a cut vertex.
# Equations (E): for each connected F' with e edges:
#   sum over nonempty U (pairwise distance >= 3) of (-1)^(|U|+1) [F'/U rooted at U] = 0
# with leaf-rooted (L, uses H1) and cut-rooted (C) terms dropped (tied by lower levels).
import itertools, sys
import networkx as nx
from fractions import Fraction

def canon_key(G, root=None):
    H = G.copy()
    for x in H: H.nodes[x]['r'] = 1 if x == root else 0
    return nx.weisfeiler_lehman_graph_hash(H, node_attr='r', iterations=4), H

class Registry:
    def __init__(self): self.b = {}; self.items = []
    def get(self, G, root=None):
        k, H = canon_key(G, root)
        for idx in self.b.get(k, []):
            if nx.is_isomorphic(self.items[idx], H, node_match=lambda a, b: a['r'] == b['r']):
                return idx
        self.items.append(H); self.b.setdefault(k, []).append(len(self.items) - 1)
        return len(self.items) - 1

def connected_graphs(e):
    reg = Registry(); G = nx.Graph(); G.add_edge(0, 1); reg.get(G)
    cur = [G]
    for _ in range(e - 1):
        reg2 = Registry(); nxt = []
        for G in cur:
            n = G.number_of_nodes()
            cands = []
            for u in G: cands.append((u, n))
            for u, v in itertools.combinations(G.nodes(), 2):
                if not G.has_edge(u, v): cands.append((u, v))
            for u, v in cands:
                H = G.copy(); H.add_edge(u, v)
                before = len(reg2.items); reg2.get(H)
                if len(reg2.items) > before: nxt.append(H)
        cur = nxt
    return cur

def merge(F, U):
    """Merge the vertex set U of F into one root; returns (graph, root) or None if multi-edge."""
    U = list(U); r = U[0]
    H = nx.Graph(); H.add_nodes_from(x for x in F if x not in U[1:])
    cnt = 0
    for a, b in F.edges():
        a2 = r if a in U else a; b2 = r if b in U else b
        if H.has_edge(a2, b2): return None
        H.add_edge(a2, b2)
    return H, r

def good_sets(F):
    V = list(F.nodes())
    dist = dict(nx.all_pairs_shortest_path_length(F))
    res = []
    def rec(i, cur):
        if cur: res.append(list(cur))
        for j in range(i, len(V)):
            if all(dist[V[j]][u] >= 3 for u in cur):
                cur.append(V[j]); rec(j + 1, cur); cur.pop()
    rec(0, [])
    return res

def is_prime(H, r):
    if H.degree(r) <= 1: return False
    K = H.copy(); K.remove_node(r)
    return nx.is_connected(K)

def rank_Q(rows, ncols):
    M = [[Fraction(x) for x in row] for row in rows]
    rk = 0; piv = []
    for c in range(ncols):
        p = None
        for i in range(rk, len(M)):
            if M[i][c] != 0: p = i; break
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        inv = 1 / M[rk][c]; M[rk] = [x * inv for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        piv.append(c); rk += 1
    return rk, piv, M

def level(e, verbose=False):
    graphs = connected_graphs(e)
    reg = Registry(); rows = []
    for F in graphs:
        row = {}
        for U in good_sets(F):
            m = merge(F, U)
            if m is None: continue
            H, r = m
            if not is_prime(H, r): continue
            idx = reg.get(H, r)
            row[idx] = row.get(idx, 0) + (-1) ** (len(U) + 1)
        rows.append(row)
    # make sure all prime rooted graphs with e edges are registered
    for F in graphs:
        for r in F:
            if is_prime(F, r): reg.get(F, r)
    nc = len(reg.items)
    dense = [[row.get(j, 0) for j in range(nc)] for row in rows]
    rk, piv, M = rank_Q(dense, nc)
    return graphs, reg, dense, rk, piv, M

def describe(H):
    r = [x for x in H if H.nodes[x]['r'] == 1][0]
    lab = {x: i for i, x in enumerate(sorted(H.nodes(), key=lambda x: (x != r, str(x))))}
    es = sorted(tuple(sorted((lab[a], lab[b]))) for a, b in H.edges())
    return f"root=0 n={H.number_of_nodes()} edges={es}"

if __name__ == '__main__':
    emax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for e in range(2, emax + 1):
        graphs, reg, dense, rk, piv, M = level(e)
        nc = len(reg.items)
        print(f"e={e}: connected graphs (equations) {len(graphs)}, prime rooted unknowns {nc}, rank {rk}, corank {nc - rk}")
        if nc - rk > 0 and nc - rk <= 12:
            free = [j for j in range(nc) if j not in piv]
            for j in free: print("   free:", describe(reg.items[j]))
