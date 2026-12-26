# Calibration of the pairing method (PM) on the ONE explicit graph W2 (round 57, n = 19, H1, diam 2/2).
# W2 is NOT hypomorphic to its twist; this only measures the G-only parameters of the method:
#   r_w = Krylov dimension of the walk vectors, D = number of distinct degrees, o = number of tau-orbits,
#   s  = least size such that rooted TREE hom-count vectors with <= s vertices span the tau-invariant vectors,
#   s' = the same with all connected rooted patterns.
import sys, itertools
R = "conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r"
sys.path.insert(0, f"/home/db/repositories/recon_conjecture/notes/sketches/{R}/r57/signedspec")
from profile_lib import build, twist, diam, comp, h1_rank, rank_q, Bmat
import networkx as nx
from homsys import Registry
from homsys_check import homs_rooted

H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
NP = 8
medges = {(r, 4 + c): H[r][c] for r in range(4) for c in range(4)}
Qp = [(1, 5), (1, 6), (2, 5), (2, 6)]
n, adj = build(NP, medges, 0, 3, 0.5, 0.5)
G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((a, b) for a in range(n) for b in range(a) if adj[a][b])
o = NP + (n - 2 * NP)
print("W2: n =", n, "diam", diam(adj), "diam complement", diam(comp(adj)), "H1 rank", h1_rank(adj), "orbits", o)
rows = []; w = [1] * n; rw = 0
for k in range(n):
    rows.append(list(w)); r = rank_q(rows)
    if r == rw: break
    rw = r; w = [sum(adj[x][y] * w[y] for y in range(n)) for x in range(n)]
degs = [sum(r) for r in adj]; D = len(set(degs))
print("r_w =", rw, " D =", D, " max(r_w, D) =", max(rw, D))

def rooted_patterns(m, trees_only):
    """all connected rooted graphs on exactly m vertices, up to rooted isomorphism."""
    reg = Registry(); out = []
    if m <= 7:
        from networkx.generators.atlas import graph_atlas_g
        cands = [g for g in graph_atlas_g() if g.number_of_nodes() == m and m >= 1 and (m == 1 or nx.is_connected(g))]
    for g in cands:
        if trees_only and g.number_of_edges() != m - 1: continue
        for r in g:
            before = len(reg.items); reg.get(g, r)
            if len(reg.items) > before: out.append((g, r))
    return out

for trees_only in (True, False):
    vecs = []; found = None
    for m in range(1, 7):
        pats = rooted_patterns(m, trees_only)
        for g, r in pats:
            vecs.append([homs_rooted(g, G, r, x) for x in range(n)])
        rk = rank_q(vecs)
        print(("trees" if trees_only else "all connected patterns"), "size <=", m, ": rooted patterns so far", len(vecs), "rank", rk, "of", o, flush=True)
        if rk == o: found = m; break
        if not trees_only and m == 5: break
    print("  =>", "s" if trees_only else "s'", "=", found)
