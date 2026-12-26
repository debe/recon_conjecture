#!/usr/bin/env python3
"""Round 55, line asym (fields_menu 7.2): ONE explicit witness W2 (no enumeration table).

W2: base B = Cay(Z_2^5, S) - 0 for an explicit connection set S with trivial vertex stabiliser.  Signature sigma = "the s0-edges inside the hyperplane W are negative",
Q = all s0-edges.  Checked:
  1. Aut(B) = 1 (so the decorated base is asymmetric);
  2. for EVERY vertex a of B the translation t_a is a non-trivial automorphism of B - a
     (vertex-deletion-critical asymmetry, 31 vertices; the family is infinite in k);
  3. Q is not a cut of B and of no B - v (T is empty);
  4. t_a carries the twist ([t_a* sigma] = [sigma] + [Q] on B - a) for a outside W  (branch beta),
     and preserves [sigma] for a in W minus 0 (branch alpha; t_a x swap is a fixed-point-free
     involution of the cover commuting with the sheet swap);
  5. H1 FAILS: rank(walk vectors, degree indicators) < 31.  (This is forced for every weighted
     Cayley structure on Z_2^k minus a vertex: see handoff, Lemma Z.)
"""
import random, sys
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from fractions import Fraction

k = 5; N = 1 << k
def cay(S):
    G = nx.Graph(); G.add_nodes_from(range(N))
    for g in range(N):
        for s in S: G.add_edge(g, g ^ s)
    return G
def _refine(H, col):
    while True:
        sig = {v: (col[v], tuple(sorted(col[u] for u in H[v]))) for v in H}
        ids = {x: i for i, x in enumerate(sorted(set(sig.values())))}
        new = {v: ids[sig[v]] for v in H}
        if len(set(new.values())) == len(set(col.values())): return new
        col = new
def _count(H, c1, c2, cap):
    c1, c2 = _refine(H, c1), _refine(H, c2)
    if sorted(c1.values()) != sorted(c2.values()): return 0
    cls = {}
    for v, c in c1.items(): cls.setdefault(c, []).append(v)
    big = [c for c in sorted(cls) if len(cls[c]) > 1]
    if not big:
        inv = {c: v for v, c in c2.items()}
        f = {v: inv[c1[v]] for v in H}
        return int(all(H.has_edge(f[x], f[y]) for x, y in H.edges))
    c = big[0]; v = min(cls[c]); tot = 0; top = max(c1.values()) + 1
    for w in sorted(u for u in H if c2[u] == c):
        d1 = dict(c1); d1[v] = top; d2 = dict(c2); d2[w] = top
        tot += _count(H, d1, d2, cap - tot)
        if tot >= cap: break
    return tot
def n_aut(H, cap=3):
    """number of automorphisms (capped), by individualisation and colour refinement"""
    c0 = {v: 0 for v in H}
    return _count(H, c0, dict(c0), cap)
def is_cut(H, Qset):
    col = {}
    for s in H.nodes:
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            p = st.pop()
            for q in H[p]:
                want = col[p] ^ (frozenset((p, q)) in Qset)
                if q not in col: col[q] = want; st.append(q)
                elif col[q] != want: return False
    return True

S = [1, 3, 8, 10, 12, 13, 17, 18, 20, 21, 22, 24, 27, 29]      # explicit; elements of Z_2^5 as 5-bit integers
Gam = cay(S); assert nx.is_connected(Gam)
B = Gam.subgraph(range(1, N)).copy()
assert n_aut(B) == 1
print("S =", sorted(S), " |S| =", len(S)); print("1. |Aut(B)| = 1 (B = Cay(Z_2^5,S) - 0, 31 vertices)")
# hyperplane W = kernel of a character chi with some s0 in S inside W and s0 in span(S \ s0)
def chi(c, g): return bin(c & g).count("1") & 1
found = None
for c in range(1, N):
    for s0 in S:
        if chi(c, s0) == 0 and nx.is_connected(cay([s for s in S if s != s0])):
            found = (c, s0); break
    if found: break
c, s0 = found
inW = lambda g: chi(c, g) == 0
sig = {frozenset((g, g ^ s0)) for g in range(1, N) if inW(g) and (g ^ s0) != 0}
Q = {frozenset((g, g ^ s0)) for g in range(1, N) if (g ^ s0) != 0}
assert not is_cut(B, Q)
assert all(not is_cut(B.subgraph([x for x in B if x != v]), Q) for v in B)
print("3. Q (all s0-edges, s0 =", s0, ") is not a cut of B nor of any B - v: T is empty")
beta = alpha = 0
for a in range(1, N):
    Ba = B.subgraph([x for x in B if x != a])
    t = lambda x: x ^ a
    assert all(Ba.has_edge(t(x), t(y)) for x, y in Ba.edges)          # 2.
    pull = lambda e: frozenset(t(x) for x in e)
    d_carry = {e for e in map(frozenset, Ba.edges) if ((pull(e) in sig) ^ (e in sig) ^ (e in Q))}
    d_keep = {e for e in map(frozenset, Ba.edges) if ((pull(e) in sig) ^ (e in sig))}
    carries, keeps = is_cut(Ba, d_carry), is_cut(Ba, d_keep)
    assert carries != keeps
    assert carries == (not inW(a))
    beta += carries; alpha += keeps
print("2. every B - a has the non-trivial automorphism t_a")
print(f"4. t_a carries the twist at {beta} vertices (a outside W), preserves [sigma] at {alpha} (a in W\\0)")
def rank(rows):
    rows = [[Fraction(v) for v in r] for r in rows]; rk = 0
    for cc in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][cc] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        rows[rk] = [v / rows[rk][cc] for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][cc] != 0:
                f = rows[i][cc]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
nodes = sorted(B); idx = {v: i for i, v in enumerate(nodes)}
vecs = []; w = [1] * len(nodes)
for _ in range(len(nodes)):
    vecs.append(w[:]); w = [sum(w[idx[y]] for y in B[x]) for x in nodes]
deg = [B.degree(x) for x in nodes]
for d in set(deg): vecs.append([1 if deg[i] == d else 0 for i in range(len(nodes))])
r = rank(vecs)
print("5. rank(walk+degree) of the quotient =", r, "of", len(nodes), "=> H1 fails:", r < len(nodes))
assert r < len(nodes)
print("W2 OK")
