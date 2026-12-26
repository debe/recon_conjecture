# (1) numerical validation of the universal identities behind the formal system, on random graphs:
#     #homs F' -> G with v in the image  =  sum over nonempty independent U of (-1)^(|U|+1) hom((F'/U, rho_U) -> (G, v))
#     leaf rule: hom((F,rho),(G,v)) = sum_x A_vx hom((F-rho, rho'),(G,x));  cut rule: product over branches.
# (2) the level-5 equations in readable form, and certificates for the 8 unknowns.
import random, itertools, sys
import networkx as nx
from fractions import Fraction
from homsys import *

def homs_rooted(F, G, root=None, v=None, avoid=None):
    """number of homomorphisms F -> G (optionally root -> v; optionally avoiding the vertex `avoid`)."""
    order = list(nx.dfs_preorder_nodes(F, source=root if root is not None else next(iter(F))))
    assert len(order) == F.number_of_nodes()
    pos = {x: i for i, x in enumerate(order)}
    back = [[y for y in F[x] if pos[y] < pos[x]] for x in order]
    img = {}
    def rec(i):
        if i == len(order): return 1
        x = order[i]; tot = 0
        if i == 0 and root is not None: cands = [v]
        elif back[i]: cands = list(G[img[back[i][0]]])
        else: cands = list(G.nodes())
        for c in cands:
            if c == avoid: continue
            if all(G.has_edge(img[y], c) for y in back[i]):
                img[x] = c; tot += rec(i + 1)
        return tot
    return rec(0)

def indep_sets(F):
    V = list(F.nodes()); res = []
    def rec(i, cur):
        if cur: res.append(list(cur))
        for j in range(i, len(V)):
            if all(not F.has_edge(V[j], u) for u in cur):
                cur.append(V[j]); rec(j + 1, cur); cur.pop()
    rec(0, []); return res

def merge_simple(F, U):
    U = list(U); r = U[0]
    H = nx.Graph(); H.add_nodes_from(x for x in F if x not in U[1:])
    for a, b in F.edges():
        H.add_edge(r if a in U else a, r if b in U else b)
    return H, r

rng = random.Random(5)
G = nx.gnp_random_graph(7, 0.55, seed=11)
nchecks = 0
for e in range(1, 7):
    for F in connected_graphs(e):
        for v in list(G.nodes())[:3]:
            lhs = homs_rooted(F, G) - homs_rooted(F, G, avoid=v)
            rhs = 0
            for U in indep_sets(F):
                H, r = merge_simple(F, U)
                rhs += (-1) ** (len(U) + 1) * homs_rooted(H, G, root=r, v=v)
            assert lhs == rhs, (e, F.edges(), v, lhs, rhs)
            nchecks += 1
        # leaf rule and cut rule
        for r in F:
            v = 0
            if F.degree(r) == 1 and F.number_of_nodes() > 2:
                rp = next(iter(F[r])); F2 = F.copy(); F2.remove_node(r)
                assert homs_rooted(F, G, r, v) == sum(homs_rooted(F2, G, rp, x) for x in G[v]); nchecks += 1
            elif F.degree(r) > 1:
                K = F.copy(); K.remove_node(r); comps = list(nx.connected_components(K))
                if len(comps) > 1:
                    prod = 1
                    for c in comps: prod *= homs_rooted(F.subgraph(list(c) + [r]).copy(), G, r, v)
                    assert homs_rooted(F, G, r, v) == prod; nchecks += 1
print("universal identities (inclusion-exclusion, leaf rule, cut rule) verified on G(7, .55):", nchecks, "checks, all graphs F' with <= 6 edges")

names5 = {}
def nm(H):
    return describe(H)
for e in (3, 4, 5, 6):
    graphs, reg, dense, rk, piv, M = level(e)
    print(f"\nlevel e={e}: {len(graphs)} equations, {len(reg.items)} prime rooted unknowns, rank {rk}")
    if e <= 5:
        for j, H in enumerate(reg.items): print(f"   u{j}: {nm(H)}")
        for F, row in zip(graphs, dense):
            if any(row):
                print("   eq from F' =", sorted(tuple(sorted(x)) for x in F.edges()), ":",
                      " + ".join(f"({c})*u{j}" for j, c in enumerate(row) if c), "= 0")
