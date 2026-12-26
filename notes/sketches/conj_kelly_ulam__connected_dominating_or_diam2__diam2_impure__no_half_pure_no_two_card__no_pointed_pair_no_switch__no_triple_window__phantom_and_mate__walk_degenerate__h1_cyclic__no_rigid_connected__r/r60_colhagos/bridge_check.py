# Script check of the two bridge Props (TailBridge, StarBridge) with the Lean definitions of
# tailPattern / starPattern, on explicit small cases (brute-force homomorphism counts).
import itertools, random
import networkx as nx
def from_rel(N, r):
    g = nx.Graph(); g.add_nodes_from(range(N))
    for a in range(N):
        for b in range(N):
            if a != b and (r(a, b) or r(b, a)): g.add_edge(a, b)
    return g
def tail(F, k, rho, j):
    return from_rel(k + j, lambda a, b: (a < k and b < k and F.has_edge(a, b)) or (a == rho and b == k) or (k <= a and b == a + 1))
def star(F, k, rho, m):
    return from_rel(k + m, lambda a, b: (a < k and b < k and F.has_edge(a, b)) or (a == rho and k <= b))
def homs(P, X, fixed=None):
    V = list(P.nodes()); cnt = 0
    for img in itertools.product(list(X.nodes()), repeat=len(V)):
        if fixed and img[fixed[0]] != fixed[1]: continue
        if all(X.has_edge(img[a], img[b]) for a, b in P.edges()): cnt += 1
    return cnt
rng = random.Random(2); checks = 0
for trial in range(6):
    X = nx.gnp_random_graph(5, 0.6, seed=trial)
    k = rng.choice([1, 2, 3]); F = nx.gnp_random_graph(k, 0.7, seed=10 + trial); rho = rng.randrange(k)
    rh = {x: homs(F, X, (rho, x)) for x in X}
    w = {x: 1 for x in X}
    for j in range(0, 4):
        assert homs(tail(F, k, rho, j), X) == sum(rh[x] * w[x] for x in X); checks += 1
        w = {x: sum(w[y] for y in X[x]) for x in X}
    for m in range(0, 4):
        assert homs(star(F, k, rho, m), X) == sum(rh[x] * X.degree(x) ** m for x in X); checks += 1
print("TailBridge and StarBridge hold in", checks, "explicit instances (n = 5, k <= 3, j, m <= 3)")
