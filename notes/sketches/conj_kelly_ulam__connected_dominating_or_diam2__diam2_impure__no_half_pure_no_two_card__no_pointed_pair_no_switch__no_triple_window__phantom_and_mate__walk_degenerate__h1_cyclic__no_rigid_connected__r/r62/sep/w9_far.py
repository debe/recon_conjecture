#!/usr/bin/env python3
"""Round 62, line SEP: ONE explicit graph W9 testing `Stage1CutSharp` (and `Stage1Cut`) WITHOUT the
diameter clauses.  Scripts only; nothing here is a result.

Construction ("far decoration").  L = the 16 pair vertices of W2/W7/W8 with the signed K_{4,4} of the
4 x 4 Hadamard matrix, all homogeneous blocks empty, no inner edges.  C = a random connected cubic graph on
m vertices (seeded).  Eight edges y_a z_a of C, pairwise far apart, are subdivided by u_a, and a fixed vertex
g_a is joined to u_a and to both vertices of the pair a.  Degrees: 5 (pair vertices) and 3 (all others).
The pairs are told apart only by WHERE their gadget sits in C, which no connected pattern on <= 8 vertices
that covers a Q-odd 4-cycle can reach.

Checked: tau involutive automorphism; exactly 2 degrees; H1 (rank of the walk vectors over a 61-bit prime
equals the number of orbits; this is a lower bound for the rational rank, and the number of orbits is an
upper bound, so the rational rank form of H1 holds); least Krylov bound r = number of orbits; regime;
k0 = n - max(r, D); Q not a cut; diagonal tie (WD hypothesis); metric clauses (expected to FAIL: the graph
is sparse); and, for every vertex x and every k <= KMAX, EXACT equality of the multisets of rooted connected
induced subgraphs on k vertices through x in G and in G^Q (for all k' <= k this is equivalent to equality of
all rooted homomorphism counts `rh F rho . x` of patterns on <= k vertices).
Usage: python3 w9_far.py [seed] [m] [KMAX]"""
import sys, itertools, random, time
from collections import Counter
import networkx as nx

SELFTEST = len(sys.argv) > 1 and sys.argv[1] == "selftest"   # run the comparison (6) on W8, where it must FAIL at size 5
if SELFTEST:
    sys.argv[1:] = ["1", "0", "5"]
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
m = int(sys.argv[2]) if len(sys.argv) > 2 else 300
KMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 8
PRIME = (1 << 61) - 1

G2 = nx.from_graph6_bytes(b"R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO")
reps = list(range(0, 16, 2)); X = [0, 2, 4, 6]; Y = [8, 10, 12, 14]
rnd = random.Random(seed)


def build():
    for attempt in range(2000):
        C = nx.random_regular_graph(3, m, seed=rnd.randint(0, 10**9))
        if not nx.is_connected(C):
            continue
        edges = list(C.edges()); rnd.shuffle(edges)
        chosen = []
        dist = dict(nx.all_pairs_shortest_path_length(C, cutoff=5))
        for (y, z) in edges:
            # locally tree-like: no cycle of length <= 6 through the edge, no triangle at its ends, and the
            # depth-4 balls of different gadgets disjoint and non-adjacent (endpoints at distance >= 4)
            H = C.copy(); H.remove_edge(y, z)
            try:
                if nx.shortest_path_length(H, y, z) <= 5:
                    continue
            except nx.NetworkXNoPath:
                continue
            if any(C.has_edge(a_, b_) for v in (y, z) for a_, b_ in itertools.combinations(list(C[v]), 2)):
                continue
            if any(dist[y].get(w, 99) <= 3 or dist[z].get(w, 99) <= 3 for e in chosen for w in e):
                continue
            chosen.append((y, z))
            if len(chosen) == 8:
                break
        if len(chosen) < 8:
            continue
        n = 16 + 16 + m
        G = nx.Graph(); G.add_nodes_from(range(n))
        for a in X:
            for b in Y:
                for x in (a, a + 1):
                    for y_ in (b, b + 1):
                        if G2.has_edge(x, y_):
                            G.add_edge(x, y_)
        off = 32
        for (y, z) in C.edges():
            G.add_edge(off + y, off + z)
        for i, a in enumerate(reps):
            g, u = 16 + i, 24 + i
            y, z = chosen[i]
            G.remove_edge(off + y, off + z)
            G.add_edges_from([(u, off + y), (u, off + z), (g, u), (g, a), (g, a + 1)])
        return attempt, G, n
    return None, None, None


if SELFTEST:
    att, G, n = 0, nx.from_graph6_bytes(b"T????AiTTJjUe^XnQvzR}K{~??u^wPw?K?NK"), 21
else:
    att, G, n = build()
assert G is not None, "no cubic graph with 8 far tree-like edges; raise m"
tau = [x ^ 1 if x < 16 else x for x in range(n)]
adj = [0] * n
for a, b in G.edges():
    adj[a] |= 1 << b; adj[b] |= 1 << a
assert all(((adj[tau[x]] >> tau[y]) & 1) == ((adj[x] >> y) & 1) for x in range(n) for y in range(n))
deg = [bin(adj[x]).count("1") for x in range(n)]
print(f"{'SELFTEST on W8' if SELFTEST else 'W9'}: seed {seed}, m {m}, attempt {att}; n = {n}, edges = {G.number_of_edges()}")
print("graph6", nx.to_graph6_bytes(G, header=False).decode().strip())
print(f"(1) tau = (0 1)(2 3)...(14 15), fixed 16..{n-1}: involutive automorphism ok; p = 8, orbits = {n-8}")
print(f"    degrees {sorted(set(deg))}: D = {len(set(deg))}")


def rank_mod(rows, p=PRIME):
    rows = [[x % p for x in r] for r in rows]
    rk = 0
    ncol = len(rows[0])
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rk_row = [(v * inv) % p for v in rows[rk]]
        rows[rk] = rk_row
        for i in range(len(rows)):
            if i != rk and rows[i][col]:
                f = rows[i][col]
                ri_ = rows[i]
                rows[i] = [(a - f * b) % p for a, b in zip(ri_, rk_row)]
        rk += 1
    return rk


nbrs = [[y for y in range(n) if (adj[x] >> y) & 1] for x in range(n)]
w = [[1] * n]
for _ in range(n):
    w.append([sum(w[-1][y] for y in nbrs[x]) for x in range(n)])
inds = [[1 if deg[x] == d else 0 for x in range(n)] for d in sorted(set(deg))]
rkW = rank_mod(w + inds)
rkK = rank_mod(w)
orbits = n - 8
print(f"(2) rank mod 2^61-1 of walk vectors wv_0..wv_n and degree indicators: {rkW}; of the walk vectors alone: {rkK}; "
      f"orbits {orbits}  => H1 (rank form): {rkW == orbits}")
H1 = rkW == orbits
r = rkK if rkK == orbits else None      # Krylov sequence of full dimension: least bound = dimension
D = len(set(deg))
print(f"(3) least Krylov bound r = {r} (only certified when the Krylov rank equals the number of orbits); "
      f"regime 1+3D+r <= n: {None if r is None else (1+3*D+r, n, 1+3*D+r <= n)}; k0 = n - max(r, D) = {None if r is None else n - max(r, D)}")
c1 = nx.is_connected(G); Gc = nx.complement(G); c2 = nx.is_connected(Gc)
print(f"(4) metric clauses (conn G, conn Gc, diam G, diam Gc) = {(c1, c2, nx.diameter(G) if c1 else None, nx.diameter(Gc) if c2 else None)}"
      f"  => the D-line clause diam G <= 2 {'holds' if c1 and nx.diameter(G) <= 2 else 'FAILS'}")
MG = nx.Graph(); MG.add_nodes_from(reps)
MG.add_edges_from((a, b) for a, b in itertools.combinations(reps, 2) if G.has_edge(a, b) != G.has_edge(a, b + 1))
print(f"    MG edges {MG.number_of_edges()} (K_4,4), cyclic: True" + ("" if SELFTEST else "; homogeneous blocks between pairs all empty; no inner edges"))
B = {(a, b): int(G.has_edge(a, b)) - int(G.has_edge(a, b + 1)) for a in reps for b in reps}


def is_cut(Q):
    Qs = {frozenset(e) for e in Q}; lab = {reps[0]: 0}; st = [reps[0]]
    while st:
        a = st.pop()
        for b in MG[a]:
            t = lab[a] ^ (frozenset((a, b)) in Qs)
            if b not in lab:
                lab[b] = t; st.append(b)
            elif lab[b] != t:
                return False
    return True


def diag_tie(Q, kmax):
    Qs = {frozenset(e) for e in Q}
    M0 = [[B[(a, b)] for b in reps] for a in reps]
    M1 = [[B[(a, b)] * (-1 if frozenset((a, b)) in Qs else 1) for b in reps] for a in reps]
    mul = lambda P_, Q_: [[sum(P_[i][t] * Q_[t][j] for t in range(8)) for j in range(8)] for i in range(8)]
    P0 = M0; P1 = M1
    for k in range(1, kmax + 1):
        if any(P0[i][i] != P1[i][i] for i in range(8)):
            return k
        P0 = mul(P0, M0); P1 = mul(P1, M1)
    return None


Q = [(2, 10), (2, 12), (4, 10), (4, 12)]
assert all(MG.has_edge(a, b) for a, b in Q)
print(f"(5) Q = {Q}: inside E(MG) True; cut {is_cut(Q)}; shortest Q-odd cycle 4 (a 4-cycle of K_4,4 with 1 or 3 edges in Q); "
      f"first k <= 2n+2 with diag((B^Q)^k) != diag(B^k): {diag_tie(Q, 2*n+2)} (None = WD hypothesis holds, so WDCond FAILS)")
Qs_ = {frozenset(e) for e in Q}
rep = [min(v, tau[v]) for v in range(n)]
adjK = list(adj)
for x in range(16):
    for y in range(16):
        if rep[x] != rep[y] and frozenset((rep[x], rep[y])) in Qs_:
            adjK[x] ^= 1 << y


def cr_joint_differs(v):
    """True iff G - v and TW - v are told apart by colour refinement run on their disjoint union."""
    keep = [x for x in range(n) if x != v]
    nb = {}
    for x in keep:
        nb[(0, x)] = [(0, y) for y in keep if (adj[x] >> y) & 1]
        nb[(1, x)] = [(1, y) for y in keep if (adjK[x] >> y) & 1]
    col = {u: 0 for u in nb}
    ncol = 1
    while True:
        sig = {u: (col[u], tuple(sorted(col[w_] for w_ in nb[u]))) for u in nb}
        order = {s_: i for i, s_ in enumerate(sorted(set(sig.values())))}
        col = {u: order[sig[u]] for u in nb}
        if len(order) == ncol:
            break
        ncol = len(order)
    return Counter(col[(0, x)] for x in keep) != Counter(col[(1, x)] for x in keep)


t0 = time.time()
wf_bad = [v for v in range(n) if cr_joint_differs(v)]
print(f"(5b) same-index cards NOT fractionally isomorphic (colour refinement on the disjoint union): {len(wf_bad)} of {n}"
      f" (vertices {wf_bad if len(wf_bad) <= 20 else str(wf_bad[:20]) + '...'}); 0 would be the WF hypothesis ({time.time()-t0:.0f}s)", flush=True)


def canon(rows):
    k = len(rows)
    col = [0 if i == 0 else 1 + bin(rows[i]).count("1") * 2 + (rows[i] & 1) for i in range(k)]
    while True:
        sig = [(col[i], tuple(sorted(col[j] for j in range(k) if (rows[i] >> j) & 1))) for i in range(k)]
        keys = {s: t for t, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        done = len(set(new)) == len(set(col))
        col = new
        if done:
            break
    cells = {}
    for i in range(k):
        cells.setdefault(col[i], []).append(i)
    order_cells = [cells[c] for c in sorted(cells)]
    best = None
    for perm in itertools.product(*[itertools.permutations(c) for c in order_cells]):
        order = [v for c in perm for v in c]
        code = 0
        for i in range(k):
            ri_ = rows[order[i]]
            for j in range(i + 1, k):
                code = (code << 1) | ((ri_ >> order[j]) & 1)
        if best is None or code < best:
            best = code
    return (tuple(len(c) for c in order_cells), best)


cache = {}


def key(ad, S):
    k = len(S)
    rows = []
    for i in range(k):
        mm = ad[S[i]]; r_ = 0
        for j in range(k):
            if (mm >> S[j]) & 1:
                r_ |= 1 << j
        rows.append(r_)
    t = tuple(rows)
    c = cache.get(t)
    if c is None:
        c = canon(rows); cache[t] = c
    return c


def rooted_deck(ad, x, kmax):
    """Counter of canonical rooted types of the connected induced subgraphs through x on <= kmax vertices."""
    out = Counter()
    nb = [[y for y in range(n) if (ad[v] >> y) & 1] for v in range(n)]

    def rec(S, Smask, ext, excl):
        out[key(ad, S)] += 1
        if len(S) == kmax:
            return
        ext = list(ext)
        while ext:
            v = ext.pop()
            excl2 = excl | (1 << v)
            new = [y for y in nb[v] if not ((Smask | excl2) >> y) & 1 and y not in ext]
            rec(S + (v,), Smask | (1 << v), ext + new, excl2)
            excl = excl2
    rec((x,), 1 << x, [y for y in nb[x]], 1 << x)
    return out


t0 = time.time()
bad = []; tot = 0
for x in [v for v in range(n) if v <= tau[v]]:
    dG = rooted_deck(adj, x, KMAX); dK = rooted_deck(adjK, x, KMAX)
    tot += sum(dG.values())
    if dG != dK:
        ks = sorted({sum(t[0]) for t in set(dG) | set(dK) if dG[t] != dK[t]})
        bad.append((x, ks[0]))
print(f"(6) rooted connected induced subgraphs on <= {KMAX} vertices, all roots x <= tau x: {tot} subgraphs of G compared; "
      f"roots where G and TW differ (root, least size): {bad} ({time.time()-t0:.0f}s)")
print(f"    => every rooted pattern on <= {KMAX} vertices has the same rooted counts in TW and G at every vertex: {not bad}")
if H1 and r is not None:
    print(f"VERDICT: H1 {H1}; regime {1+3*D+r <= n}; k0 = {n - max(r, D)}; Q not a cut; ties for all patterns on <= {KMAX} vertices: {not bad}"
          f"  => hypothesis of Stage1CutSharp holds and its conclusion fails: {H1 and 1+3*D+r <= n and not bad and KMAX >= n - max(r, D) and not is_cut(Q)}")
