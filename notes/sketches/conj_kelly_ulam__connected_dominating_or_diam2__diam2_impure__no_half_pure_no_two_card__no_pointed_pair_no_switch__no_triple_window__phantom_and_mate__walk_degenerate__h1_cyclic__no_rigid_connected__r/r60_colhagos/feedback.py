# Does level 7 feed back on the level-6 kernel direction omega?
from homsys import *
from fractions import Fraction
import networkx as nx

g6, reg6, dense6, rk6, piv6, M6 = level(6)
nc6 = len(reg6.items)
free = [j for j in range(nc6) if j not in piv6]
assert len(free) == 1
f = free[0]
ker = {f: Fraction(1)}
for i, p in enumerate(piv6):
    if M6[i][f] != 0: ker[p] = -M6[i][f]
def omega_coeff(H, r):
    """coefficient c such that delta h(H,r) = c * omega, for a 6-edge rooted prime graph."""
    assert H.number_of_edges() == 6 and is_prime(H, r)
    before = len(reg6.items); idx = reg6.get(H, r); assert len(reg6.items) == before
    return ker.get(idx, Fraction(0))

def merge_simple(F, U):
    U = list(U); r = U[0]
    H = nx.Graph(); H.add_nodes_from(x for x in F if x not in U[1:])
    for a, b in F.edges():
        a2 = r if a in U else a; b2 = r if b in U else b
        H.add_edge(a2, b2)
    return H, r

def indep_sets(F):
    V = list(F.nodes()); res = []
    def rec(i, cur):
        if cur: res.append(list(cur))
        for j in range(i, len(V)):
            if all(not F.has_edge(V[j], u) for u in cur):
                cur.append(V[j]); rec(j + 1, cur); cur.pop()
    rec(0, []); return res

g7 = connected_graphs(7)
reg7 = Registry(); rows = []; low = []
for F in g7:
    row = {}; lo = [Fraction(0)] * 3   # coefficients of omega, A omega, D omega
    for U in indep_sets(F):
        s = (-1) ** (len(U) + 1)
        H, r = merge_simple(F, U)
        e = H.number_of_edges()
        if e == 7:
            if is_prime(H, r):
                idx = reg7.get(H, r); row[idx] = row.get(idx, 0) + s
            elif H.degree(r) == 1:
                rp = list(H.neighbors(r))[0]; H2 = H.copy(); H2.remove_node(r)
                if is_prime(H2, rp): lo[1] += s * omega_coeff(H2, rp)
            else:
                K = H.copy(); K.remove_node(r)
                comps = list(nx.connected_components(K))
                br = [H.subgraph(list(c) + [r]).copy() for c in comps]
                sizes = sorted(b.number_of_edges() for b in br)
                if sizes == [1, 6]:
                    b6 = [b for b in br if b.number_of_edges() == 6][0]
                    if is_prime(b6, r): lo[2] += s * omega_coeff(b6, r)
        elif e == 6:
            if is_prime(H, r): lo[0] += s * omega_coeff(H, r)
        # e <= 5: tied
    rows.append(row); low.append(lo)
nc7 = len(reg7.items)
# left kernel: row-reduce [M | I]
aug = [[Fraction(row.get(j, 0)) for j in range(nc7)] + [Fraction(1 if i == k else 0) for k in range(len(rows))] for i, row in enumerate(rows)]
rk = 0
for c in range(nc7):
    p = next((i for i in range(rk, len(aug)) if aug[i][c] != 0), None)
    if p is None: continue
    aug[rk], aug[p] = aug[p], aug[rk]
    inv = 1 / aug[rk][c]; aug[rk] = [x * inv for x in aug[rk]]
    for i in range(len(aug)):
        if i != rk and aug[i][c] != 0:
            fct = aug[i][c]; aug[i] = [a - fct * b for a, b in zip(aug[i], aug[rk])]
    rk += 1
print("level 7: equations", len(rows), "unknowns", nc7, "rank", rk)
for i in range(rk, len(aug)):
    comb = aug[i][nc7:]
    rel = [sum(comb[k] * low[k][t] for k in range(len(rows))) for t in range(3)]
    print("  left-kernel relation:  (%s) omega + (%s) A omega + (%s) D omega = 0" % tuple(rel))
