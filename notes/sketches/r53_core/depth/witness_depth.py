#!/usr/bin/env python3
"""Round 54, line depth: the covered / uncovered deleted sets on the ONE round-53 witness.

Same graph as notes/sketches/r53_core/twist/witness.py (decorated CFI necklace, l = 3, n = 21,
seed 0), K built from the Lean definition of `tw`.  No enumeration over graphs: one pair (G, K).

Checks (exact integer arithmetic for characteristic polynomials):
  * the full set Adm of permutations s commuting with tau that satisfy the hypothesis h_sigma of
    `twist_blind` (restricted to s = id on the tau-fixed points, which loses nothing for covering);
  * for d = 1, 2, 3: which d-sets S are Covered (PtGood: s x = x, or tau x, s x in S) and which are
    OrbCovered (OrbGood: s x = x, or s x = tau x, or tau x, s x in S), for some s in Adm;
  * the compiled statements on this instance: PtGood => charpoly(K - S) = charpoly(G - S);
    OrbGood => charpoly(K - S) = charpoly(G - s S);
  * sharpness on this instance: Unc d = {S : charpoly(K - S) != charpoly(G - S)}?
  * depth-d spectral decks (multisets) equal?  equal after removing the OrbUnc sets?
  * structural description: OrbUnc 3 = transversals of the three R-layers.
Also emits graph6 strings in the IDENTITY node order (fix of the round-53 labelling defect) and
verifies them by decoding.
"""
import itertools, random, sys
from collections import Counter
import numpy as np
import networkx as nx

L = 3
pairs = {}
idx = 0
for v in range(L):
    for nm in ("A", "R", "Rp"):
        pairs[(nm, v)] = idx; idx += 1
NP = idx
names = {p: f"{nm}{v}" for (nm, v), p in pairs.items()}
def vs(p): return (2 * p, 2 * p + 1)

def build(seed, nfix=3):
    """Verbatim from round-53 witness.py."""
    rnd = random.Random(seed)
    n = 2 * NP + nfix
    adj = [[0] * n for _ in range(n)]
    def add(a, b): adj[a][b] = adj[b][a] = 1
    medges = []
    for v in range(L):
        A, R, Rp, A1 = pairs[("A", v)], pairs[("R", v)], pairs[("Rp", v)], pairs[("A", (v + 1) % L)]
        for (p, q, sign) in ((A, R, +1), (R, A1, +1), (Rp, A1, +1), (A, Rp, -1)):
            medges.append((min(p, q), max(p, q)))
            if sign > 0: add(2 * p, 2 * q); add(2 * p + 1, 2 * q + 1)
            else:        add(2 * p, 2 * q + 1); add(2 * p + 1, 2 * q)
    mset = set(medges)
    for p in range(NP):
        for q in range(p + 1, NP):
            if (p, q) not in mset and rnd.random() < 0.3:
                for a in vs(p):
                    for b in vs(q): add(a, b)
    for f in range(2 * NP, n):
        for p in range(NP):
            if rnd.random() < 0.4:
                for a in vs(p): add(a, f)
        for g in range(2 * NP, f):
            if rnd.random() < 0.5: add(f, g)
    return n, adj, mset

def charpoly(M):
    """Faddeev-LeVerrier over the integers (exact; Python ints in numpy object arrays)."""
    n = len(M)
    A = np.array(M, dtype=object)
    B = np.array([[int(i == j) for j in range(n)] for i in range(n)], dtype=object)
    c = [1]
    for k in range(1, n + 1):
        AB = A.dot(B)
        tr = sum(AB[i][i] for i in range(n))
        assert tr % k == 0
        ck = -tr // k
        c.append(ck)
        B = AB
        for i in range(n): B[i][i] += ck
    return tuple(c)

def minor(M, S):
    keep = [i for i in range(len(M)) if i not in S]
    return [[M[i][j] for j in keep] for i in keep]

def g6(adj):
    n = len(adj)
    g = nx.Graph(); g.add_nodes_from(range(n))
    g.add_edges_from((x, y) for x in range(n) for y in range(x) if adj[x][y])
    s = nx.to_graph6_bytes(g, nodes=range(n), header=False).decode().strip()
    h = nx.from_graph6_bytes(s.encode())
    assert all(h.has_edge(x, y) == bool(adj[x][y]) for x in range(n) for y in range(x)), "graph6 order"
    return s

def main():
    n, adj, mset = build(0)
    T = lambda x: x ^ 1 if x < 2 * NP else x
    rep = lambda x: min(x, T(x))
    assert all(adj[T(x)][T(y)] == adj[x][y] for x in range(n) for y in range(n))
    A0, R0, Rp0 = pairs[("A", 0)], pairs[("R", 0)], pairs[("Rp", 0)]
    Qp = {(min(A0, R0), max(A0, R0)), (min(A0, Rp0), max(A0, Rp0))}
    # Lean `Dg`: (fromEdgeSet Q).comap rep, Q = {s(rep, rep)}
    Q = {frozenset((2 * a, 2 * b)) for (a, b) in Qp}
    D = lambda x, y: rep(x) != rep(y) and frozenset((rep(x), rep(y))) in Q
    K = [[(1 - adj[x][y]) if D(x, y) else adj[x][y] for y in range(n)] for x in range(n)]
    N = lambda B, x, y: B[x][y] - B[x][T(y)]
    print("graph6 G (identity node order):", g6(adj))
    print("graph6 K (identity node order):", g6(K))

    # ---- the full admissible set (identity on tau-fixed points) ----
    Mg = nx.Graph(); Mg.add_nodes_from(range(NP)); Mg.add_edges_from(mset)
    auts = [tuple(m[p] for p in range(NP)) for m in nx.isomorphism.GraphMatcher(Mg, Mg).isomorphisms_iter()]
    sgn = [[(-1 if D(x, y) else 1) * N(adj, x, y) for y in range(n)] for x in range(n)]
    adm = []
    for sb in auts:
        for bits in itertools.product((0, 1), repeat=NP):
            s = [2 * sb[x // 2] + ((x & 1) ^ bits[x // 2]) for x in range(2 * NP)] + list(range(2 * NP, n))
            if all(sgn[x][y] == N(adj, s[x], s[y]) for x in range(2 * NP) for y in range(2 * NP)):
                assert all(sgn[x][y] == N(adj, s[x], s[y]) for x in range(n) for y in range(n))
                assert all(s[T(x)] == T(s[x]) for x in range(n))
                adm.append((sb, tuple(s)))
    print(f"|Aut(M_tau)| = {len(auts)}; admissible s (identity on tau-fixed points): {len(adm)}; "
          f"orbit permutations realised: {len({sb for sb, _ in adm})}")
    def moved_orbits(sb): return frozenset(names[p] for p in range(NP) if sb[p] != p)
    mins = {moved_orbits(sb) for sb, _ in adm}
    mins = sorted((m for m in mins if not any(o < m for o in mins)), key=sorted)
    print("inclusion-minimal sets of orbits moved by an admissible orbit permutation:",
          [sorted(m) for m in mins])
    S_adm = [s for _, s in adm]

    def ptgood(S, s):  return all(s[x] == x or (T(x) in S and s[x] in S) for x in S)
    def orbgood(S, s): return all(s[x] == x or s[x] == T(x) or (T(x) in S and s[x] in S) for x in S)

    layer = lambda v: set(vs(pairs[("R", v)])) | set(vs(pairs[("Rp", v)]))
    cpG, cpK = {}, {}
    def cg(S):
        if S not in cpG: cpG[S] = charpoly(minor(adj, S))
        return cpG[S]
    def ck(S):
        if S not in cpK: cpK[S] = charpoly(minor(K, S))
        return cpK[S]

    for d in (0, 1, 2, 3):
        subsets = [frozenset(c) for c in itertools.combinations(range(n), d)]
        unc, orbunc, diff = set(), set(), set()
        thm_pt = thm_orb = True
        for S in subsets:
            sp = next((s for s in S_adm if ptgood(S, s)), None)
            so = next((s for s in S_adm if orbgood(S, s)), None)
            if sp is None: unc.add(S)
            else: thm_pt &= ck(S) == cg(S)
            if so is None: orbunc.add(S)
            else: thm_orb &= ck(S) == cg(frozenset(so[x] for x in S))
            if ck(S) != cg(S): diff.add(S)
        dk, dg = Counter(ck(S) for S in subsets), Counter(cg(S) for S in subsets)
        dk2 = Counter(ck(S) for S in subsets if S not in orbunc)
        dg2 = Counter(cg(S) for S in subsets if S not in orbunc)
        print(f"depth {d}: {len(subsets)} sets; Unc = {len(unc)}; OrbUnc = {len(orbunc)}; "
              f"pointwise charpoly(K-S) != charpoly(G-S) at {len(diff)}")
        print(f"   compiled statements hold on covered sets: same-S {thm_pt}; s-image {thm_orb}")
        print(f"   {{pointwise different}} == Unc: {diff == unc}   (subset: {diff <= unc})")
        print(f"   spectral decks equal: {dk == dg}; equal on the OrbCovered sets alone: {dk2 == dg2}")
        if orbunc:
            trans = {frozenset(c) for c in itertools.product(*[sorted(layer(v)) for v in range(L)])}
            print(f"   OrbUnc == transversals of the R-layers of the {L} gadgets: {orbunc == trans}")
            du = Counter(ck(S) for S in orbunc); gu = Counter(cg(S) for S in orbunc)
            sk = [sum(ck(S)[i] for S in orbunc) for i in range(n - d + 1)]
            sg = [sum(cg(S)[i] for S in orbunc) for i in range(n - d + 1)]
            print(f"   on OrbUnc: decks equal {du == gu}; polynomials common to both decks "
                  f"{sum((du & gu).values())} of {len(orbunc)}; sum of charpolys equal {sk == sg}")
            if sk != sg:
                j = next(i for i in range(n - d + 1) if sk[i] != sg[i])
                print(f"   first differing coefficient of the summed charpoly over OrbUnc: "
                      f"x^{n - d - j} (K: {sk[j]}, G: {sg[j]})")
        if d == 2:
            pred = {frozenset((x, y)) for x in layer(0)
                    for p in (pairs[("A", 0)], pairs[("R", 2)], pairs[("Rp", 2)]) for y in vs(p)}
            print(f"   Unc 2 == {{x in R-layer 0}} x {{y in A0, R2, R'2}}: {unc == pred}")

main()
