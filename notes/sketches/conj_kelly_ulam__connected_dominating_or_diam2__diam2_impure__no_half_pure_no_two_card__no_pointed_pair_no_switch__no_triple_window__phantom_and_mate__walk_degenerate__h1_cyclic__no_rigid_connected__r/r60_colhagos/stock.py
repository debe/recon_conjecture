# Tournament kill test: Stockmeyer pair B_k, C_k (order 2^k + 1), aligned by hypomorphism.
# Question: do plain / score-coloured closed directed walk counts agree at aligned vertices?
import networkx as nx, numpy as np, itertools
def odd(x):
    x = abs(x) if x > 0 else x
    s = 1 if x > 0 else -1; x = abs(x)
    while x % 2 == 0: x //= 2
    return s * x
def stock(k):
    N = 2 ** k
    A = nx.DiGraph(); A.add_nodes_from(range(1, N + 1))
    for i in range(1, N + 1):
        for j in range(1, N + 1):
            if i != j and odd(j - i) % 4 == 1: A.add_edge(i, j)
    B = A.copy(); C = A.copy(); B.add_node(0); C.add_node(0)
    for i in range(1, N + 1):
        if i % 2 == 1: B.add_edge(i, 0); C.add_edge(0, i)
        else: B.add_edge(0, i); C.add_edge(i, 0)
    return B, C, N
for k in (2, 3):
    B, C, N = stock(k)
    assert all(B.has_edge(a, b) != B.has_edge(b, a) for a, b in itertools.combinations(B.nodes(), 2))
    print("k =", k, "order", N + 1, "B iso C:", nx.is_isomorphic(B, C))
    sig = {0: 0}; ok = True
    for v in range(1, N + 1):
        w = N + 1 - v
        Bv = B.copy(); Bv.remove_node(v); Cw = C.copy(); Cw.remove_node(w)
        if not nx.is_isomorphic(Bv, Cw): ok = False
        sig[v] = w
    print("  hypomorphic via v -> 2^k+1-v:", ok)
    nodes = list(range(0, N + 1)); n = len(nodes)
    MB = np.array([[int(B.has_edge(a, b)) for b in nodes] for a in nodes], dtype=object)
    MC = np.array([[int(C.has_edge(sig[a], sig[b])) for b in nodes] for a in nodes], dtype=object)   # C relabelled: aligned by identity
    sB = [int(x) for x in MB.sum(axis=1)]; sC = [int(x) for x in MC.sum(axis=1)]
    print("  scores index-wise equal:", sB == sC)
    def mp(M, j):
        R = np.eye(n, dtype=object)
        for _ in range(j): R = R.dot(M)
        return R
    plain = [j for j in range(1, 2 * n) if any(mp(MB, j)[v][v] != mp(MC, j)[v][v] for v in range(n))]
    print("  lengths (< 2n) where plain closed-walk counts differ at some aligned vertex:", plain)
    def col(M, s, v, L):
        res = {}
        def rec(cur, word, left):
            if left == 0:
                if M[cur][v]: res[tuple(word)] = res.get(tuple(word), 0) + 1
                return
            for x in range(n):
                if M[cur][x]: rec(x, word + [s[x]], left - 1)
        rec(v, [], L - 1); return res
    for L in (3, 4):
        bad = [v for v in range(n) if col(MB, sB, v, L) != col(MC, sC, v, L)]
        print("  score-coloured closed %d-walks differ at vertices:" % L, bad)
