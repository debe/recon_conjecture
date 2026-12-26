"""Independent literal check of ONE witness for PR-plus minus PR (evidence only).
Does not import calib.py or the r58 scripts.  Graph: K3 x K3 minus a vertex, graph6 Gd[ci[.

PR-plus is evaluated with the Lean binders literally, by brute force:
  H   = every graph that agrees with G off z   (all 2^(n-1) neighbourhoods A of z),
  tau = every permutation with tau z = z and deg_H(tau u) = deg_G(u) for all u,
  target form at (s, z): G - s ~ H - tau(s)  ->  G ~ H.
not-PR is certified per ordered pair by an explicit (r, v, f, w) violating the r58 body
(target form for the pair read as (s, z), source form for the pair read as (r, z))."""
import itertools, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

G6 = sys.argv[1] if len(sys.argv) > 1 else "Gd[ci["
G = nx.from_graph6_bytes(G6.encode())
n = G.number_of_nodes()
V = list(range(n))
deg = dict(G.degree())
vals = set(deg.values())
adj = G.has_edge
Gc = nx.complement(G)
print("graph6", G6, "n", n, "m", G.number_of_edges(), "degrees", sorted(deg.values()))
print("connected", nx.is_connected(G), "co-connected", nx.is_connected(Gc),
      "diam", nx.diameter(G), "co-diam", nx.diameter(Gc))
assert nx.is_connected(G) and nx.is_connected(Gc) and nx.diameter(G) <= 2 and nx.diameter(Gc) <= 2
isolated = lambda e: (e + 1) not in vals and (e - 1) not in vals
print("isolated degree values:", [e for e in vals if isolated(e)])


def sub(K, drop):
    return K.subgraph([x for x in V if x not in drop])


# ---------------- PR-plus, target form, literal binders
def target_ok(s, z):
    others = [x for x in V if x != z]
    for k in range(n):
        for A in itertools.combinations(others, k):
            H = G.copy()
            H.remove_edges_from([(z, w) for w in list(G[z])])
            H.add_edges_from((z, w) for w in A)
            dH = dict(H.degree())
            if dH[z] != deg[z]:
                continue  # tau z = z forces deg_H z = deg_G z
            rs = set()
            for perm in itertools.permutations(others):
                tau = dict(zip(others, perm)); tau[z] = z
                if all(dH[tau[u]] == deg[u] for u in V):
                    rs.add(tau[s])
            for r in rs:
                if nx.is_isomorphic(sub(G, {s}), sub(H, {r})) and not nx.is_isomorphic(G, H):
                    return False
    return True


pairs = [(s, z) for s in V for z in V if s != z]
good = [(s, z) for (s, z) in pairs[:6] if target_ok(s, z)]
print("PR-plus target form holds (literal brute force) at pairs:", good, "of the first 6 pairs tested")
assert good, "expected a PR-plus pair"


# ---------------- not PR: an explicit violation for every ordered pair, both forms
def window(z, r, s):
    if adj(z, r):
        return deg[r] == deg[s] or deg[r] == deg[s] + 1
    return deg[r] == deg[s] or deg[r] + 1 == deg[s]


def violation(z, r, v, s):
    """An iso f : G-{z,r} -> G-{v,s} in the window, preserving isolated degrees, with a w of
    non-isolated degree where (v ~ f w) != (z ~ w)."""
    if r == z or v == s or not window(z, r, s):
        return None
    A, B = sub(G, {z, r}), sub(G, {v, s})
    for f in GraphMatcher(A, B).isomorphisms_iter():
        assert all(adj(f[a], f[b]) == adj(a, b) for a in f for b in f if a != b)
        if not all(deg[f[w]] == deg[w] for w in f if isolated(deg[w])):
            continue
        for w in f:
            if not isolated(deg[w]) and adj(v, f[w]) != adj(z, w):
                return (r, v, f, w)
    return None


first = None
for (h, z) in pairs:
    t = next((x for x in (violation(z, r, v, h) for r in V for v in V) if x), None)   # target, s = h
    u = next((x for x in (violation(z, h, v, s) for s in V if s != z for v in V) if x), None)  # source, r = h
    assert t is not None, ("target form holds at", h, z)
    assert u is not None, ("source form holds at", h, z)
    first = first or (h, z, t)
print("not PR: every one of the", len(pairs), "ordered pairs has an explicit violation in target AND source form")
h, z, (r, v, f, w) = first
print(f"example: s={h} z={z} r={r} v={v} f={f} w={w}: v~f(w) is {adj(v, f[w])}, z~w is {adj(z, w)}")
print("WITNESS OK: C0, not PR, PR-plus")
