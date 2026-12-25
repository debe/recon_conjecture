"""Independent re-check of the r53 twist witness (red team). Builds G with witness.py build(0) (copy witness.py minus its last line main() to wit_build.py in the scratch dir below), K from the Lean tw definition; checks graph6 labelling, H1 over Q, non-cut by brute force, spectra at deletion depth 0-4, induced 4-6 vertex counts."""
import itertools, collections
import networkx as nx
from sympy import ZZ, QQ
from sympy.polys.matrices import DomainMatrix

import sys
sys.path.insert(0, "/tmp/claude-1000/s/425738153279/scratchpad")
import wit_build as W
n, A, mset = W.build(0)
g = nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from((x, y) for x in range(n) for y in range(x) if A[x][y])
# check graph6 labelling of the logged strings against the script labelling
G6G = b"T`DCPGA?OA?OVyVtG?O_AO?OOAD??WX`brKB"
G6K = b"T`DCPGA?OA?OVyVtA?Q?AC?P?AD??WX`brKB"
gl = nx.from_graph6_bytes(G6G); kl = nx.from_graph6_bytes(G6K)
print("logged G6 of G equals script-labelled G:", set(map(frozenset, gl.edges())) == set(map(frozenset, g.edges())),
      "; iso:", nx.is_isomorphic(gl, g))
NP = 9
tau = lambda x: x ^ 1 if x < 2 * NP else x
assert all(A[tau(x)][tau(y)] == A[x][y] for x in range(n) for y in range(n))
print("tau involutive automorphism of G: True")

def cp(M):
    if not M: return (1,)
    return tuple(DomainMatrix([[ZZ(v) for v in r] for r in M], (len(M), len(M)), ZZ).charpoly())

# H1, Lean def: every tau-symmetric real f lies in span{A^k 1 (k in N)} + span{deg indicators}
vecs = []; w = [1] * n
for _ in range(n + 1):
    vecs.append(w); w = [sum(A[x][y] * w[y] for y in range(n)) for x in range(n)]
deg = [sum(r) for r in A]
for d in sorted(set(deg)): vecs.append([int(deg[x] == d) for x in range(n)])
# all vectors tau-symmetric?
assert all(v[tau(x)] == v[x] for v in vecs for x in range(n))
rk = DomainMatrix([[QQ(v) for v in r] for r in vecs], (len(vecs), n), QQ).rank()
orbits = len({min(x, tau(x)) for x in range(n)})
print("H1 (rank over Q of walk+degree vectors == #tau-orbits):", rk, orbits, rk == orbits)

# M per Lean: fromRel (i < tau i and j < tau j and not (A i j <-> A i (tau j)))
rep = lambda x: min(x, tau(x))
Medges = {frozenset((i, j)) for i in range(n) for j in range(n) if i != j and i < tau(i) and j < tau(j)
          and A[i][j] != A[i][tau(j)]}
# Lean twist: D = (fromEdgeSet Q).comap rep ; twist = (G \ D) sup (D \ G)
best = None
for r in range(1, 4):
    pass
# recover Q from K: the set of rep-pairs where K differs from G
Q = {frozenset((2 * W.pairs[("A", 0)], 2 * W.pairs[("R", 0)])), frozenset((2 * W.pairs[("A", 0)], 2 * W.pairs[("Rp", 0)]))}
print("Q (rep vertex pairs) =", sorted(tuple(sorted(e)) for e in Q), "Q subset M:", Q <= Medges)
D = lambda x, y: rep(x) != rep(y) and frozenset((rep(x), rep(y))) in Q
TW = [[int((A[x][y] and not D(x, y)) or (D(x, y) and not A[x][y])) if x != y else 0 for y in range(n)] for x in range(n)]
B = TW
k = nx.Graph(); k.add_nodes_from(range(n)); k.add_edges_from((x, y) for x in range(n) for y in range(x) if B[x][y])
print("logged G6 of K iso to tw G tau Q:", nx.is_isomorphic(kl, k), "; equal as labelled graphs:", set(map(frozenset, kl.edges())) == set(map(frozenset, k.edges())))
reps = sorted({rep(x) for x in range(n) if x < tau(x)})
cuts = set()
for bits in range(2 ** len(reps)):
    S = {reps[i] for i in range(len(reps)) if bits >> i & 1}
    cuts.add(frozenset(e for e in Medges if len(e & S) == 1))
print("Q is a cut (brute force over all S of reps):", frozenset(Q) in cuts)
print("G iso K:", nx.is_isomorphic(g, k))
cG, cK = cp(A), cp(B)
comp = lambda M: [[int(i != j) - M[i][j] for j in range(len(M))] for i in range(len(M))]
dele = lambda M, S: [[M[i][j] for j in range(len(M)) if j not in S] for i in range(len(M)) if i not in S]
print("charpoly equal:", cG == cK, "; complements:", cp(comp(A)) == cp(comp(B)))
print("cards (identity aligned) equal charpoly:", all(cp(dele(A, {v})) == cp(dele(B, {v})) for v in range(n)))
# second level
pairs = list(itertools.combinations(range(n), 2))
p2G = {S: cp(dele(A, set(S))) for S in pairs}
p2K = {S: cp(dele(B, set(S))) for S in pairs}
bad = [S for S in pairs if p2G[S] != p2K[S]]
print("2-deleted charpolys differing (identity alignment):", len(bad), "of", len(pairs), bad[:10])
print("multiset of all 2-deleted charpolys equal:", collections.Counter(p2G.values()) == collections.Counter(p2K.values()))
perv = [v for v in range(n) if collections.Counter(p2G[tuple(sorted((u, v)))] for u in range(n) if u != v)
        != collections.Counter(p2K[tuple(sorted((u, v)))] for u in range(n) if u != v)]
print("vertices v where multiset {charpoly(G-v-u)}_u != {charpoly(K-v-u)}_u :", perv)
# card complements and second level complements
print("card complements equal:", all(cp(comp(dele(A, {v}))) == cp(comp(dele(B, {v}))) for v in range(n)))
# simple Kelly counts
tri = lambda h: sum(nx.triangles(h).values()) // 3
print("degree seq equal:", sorted(d for _, d in g.degree()) == sorted(d for _, d in k.degree()),
      "edges:", g.number_of_edges(), k.number_of_edges(), "triangles:", tri(g), tri(k))
# induced 4-vertex subgraph type counts (Kelly data for hypomorphs)
def sig(h):
    c = collections.Counter()
    for S in itertools.combinations(range(n), 4):
        sub = h.subgraph(S)
        c[(sub.number_of_edges(), tuple(sorted(d for _, d in sub.degree())))] += 1
    return c
print("induced 4-vertex (edges,degseq) type counts equal:", sig(g) == sig(k))

def canon(h, S):
    S = list(S); m = len(S)
    adjm = [[int(h.has_edge(S[i], S[j])) for j in range(m)] for i in range(m)]
    degs = [sum(r) for r in adjm]
    best = None
    # permutations sorted by degree class only
    order = sorted(range(m), key=lambda i: degs[i])
    groups = [list(gp) for _, gp in itertools.groupby(order, key=lambda i: degs[i])]
    for combo in itertools.product(*[itertools.permutations(gp) for gp in groups]):
        p = [i for gp in combo for i in gp]
        code = tuple(adjm[p[i]][p[j]] for i in range(m) for j in range(i + 1, m))
        if best is None or code > best: best = code
    return (tuple(sorted(degs)), best)

for m in (5, 6):
    cG = collections.Counter(canon(g, S) for S in itertools.combinations(range(n), m))
    cK = collections.Counter(canon(k, S) for S in itertools.combinations(range(n), m))
    print(f"induced {m}-vertex iso-type counts equal:", cG == cK, "; #types differing:", sum(1 for t in set(cG) | set(cK) if cG[t] != cK[t]))
for m in (3, 4):
    mG = collections.Counter(cp(dele(A, set(S))) for S in itertools.combinations(range(n), m))
    mK = collections.Counter(cp(dele(B, set(S))) for S in itertools.combinations(range(n), m))
    print(f"multiset of charpoly(G - S), |S| = {m}, equal:", mG == mK)
