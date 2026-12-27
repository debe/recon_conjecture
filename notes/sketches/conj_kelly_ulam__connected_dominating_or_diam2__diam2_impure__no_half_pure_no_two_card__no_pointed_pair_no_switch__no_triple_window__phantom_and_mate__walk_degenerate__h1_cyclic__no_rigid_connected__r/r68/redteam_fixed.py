#!/usr/bin/env python3
"""Round 68 red-team: independent re-check of the calibration witnesses F9, F12 (no code shared with
build_f*.py / pmlib.py) and a test of the leaf's early conjuncts on them.  Scripts only, nothing here is a result.

Encodings (literal on Fin n, vertex x = fixed vertex):
  H1(G, tau): tau involutive automorphism and rank_Q(walk vectors + degree indicators) = number of tau-orbits
     (all generators are tau-invariant, so the Lean clause 'annihilator is tau-antisymmetric' <=> span = Sym).
  FixedWalkRecog: N(x) is a union of classes of 'equal diagonals of (del A x)^k for all k' on V - x
     (k = 0..n suffices by Cayley-Hamilton).
  FixedCRRecog / plain: colour refinement on del A x (x kept as an isolated vertex, as in Lean) from the walk seed /
     trivial seed, iterated to stability.
  __q at x: checked by exhibiting one quotient automorphism e (fixing x, commuting with tau, preserving both
     unsigned type bits off x) that is not orbitwise -> __q hypothesis FALSE at x.
  C4 (leaf conjunct 4, 'no_two_card'):  NOT (exists u, forall x y x' y', deg x = deg x' = deg u, x != y, x' != y',
     G-{x,y} iso G-{x',y'} -> (x~y <-> x'~y')).  Membership needs: for EVERY degree value d a violating pair.
"""
import sys, itertools
from fractions import Fraction
import networkx as nx
import numpy as np

sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
from small_graphs import canon  # exact canonical form (individualise-and-refine)

GRAPHS = {
    "F9": (b"PlzTrnjtxYbsxCuGycNOd?ro", 17),
    "F12": (b"X@?F~yiT\\JjUe[XkqpbQX~?B{?Fw?^w?W?~y?N|]EXrWXer{rrN", 25),
}


def rank_q(rows):
    rows = [[Fraction(int(v)) for v in r] for r in rows]
    rk = 0
    m = len(rows[0]) if rows else 0
    for c in range(m):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def cr(A, seed_key, n):
    col = [seed_key(v) for v in range(n)]
    while True:
        ids = {c: i for i, c in enumerate(sorted(set(col), key=repr))}
        c0 = [ids[c] for c in col]
        new = [(c0[v], tuple(sum(int(A[v][y]) for y in range(n) if c0[y] == k) for k in range(len(ids))))
               for v in range(n)]
        if len(set(new)) == len(set(c0)):
            return c0
        col = new


def recog(classes, Nx, x, n):
    by = {}
    for v in range(n):
        if v != x:
            by.setdefault(classes[v], []).append(v)
    mixed = [c for c in by.values() if 0 < sum(1 for v in c if v in Nx) < len(c)]
    return len(mixed) == 0, mixed


def check(name, g6, n):
    G = nx.from_graph6_bytes(g6)
    assert G.number_of_nodes() == n
    A = nx.to_numpy_array(G, nodelist=range(n), dtype=int).astype(object)
    x = n - 1
    tau = [v ^ 1 if v < x else v for v in range(n)]
    assert all(tau[tau[v]] == v for v in range(n))
    aut = all(A[tau[a]][tau[b]] == A[a][b] for a in range(n) for b in range(n))
    deg = [int(sum(A[v])) for v in range(n)]
    w = [np.array([1] * n, dtype=object)]
    for _ in range(n + 1):
        w.append(A.dot(w[-1]))
    inds = [[1 if deg[v] == d else 0 for v in range(n)] for d in sorted(set(deg))]
    rk = rank_q([list(r) for r in w] + inds)
    orbits = n - sum(1 for v in range(n) if tau[v] != v) // 2
    print(f"== {name}: n={n}, tau aut={aut}, rankW={rk}, orbits={orbits}, H1={rk == orbits}")
    Gc = nx.complement(G)
    print("   conn G, conn Gc, diam G, diam Gc:", nx.is_connected(G), nx.is_connected(Gc), nx.diameter(G), nx.diameter(Gc))
    # MG on representatives
    reps = [v for v in range(n) if v < tau[v]]
    MG = nx.Graph(); MG.add_nodes_from(reps)
    MG.add_edges_from((a, b) for a, b in itertools.combinations(reps, 2) if A[a][b] != A[a][tau[b]])
    print("   MG: edges", MG.number_of_edges(), "acyclic", nx.is_forest(MG), "components", nx.number_connected_components(MG))
    # card at x
    A0 = A.copy()
    for v in range(n):
        A0[x][v] = A0[v][x] = 0
    P = [np.identity(n, dtype=object)]
    for _ in range(n + 1):
        P.append(P[-1].dot(A0))
    wd = {v: tuple(int(P[k][v][v]) for k in range(n + 1)) for v in range(n)}
    Nx = {v for v in range(n) if A[x][v]}
    ok0, mixed0 = recog(wd, Nx, x, n)
    seeded = cr(A0, lambda v: wd[v], n)
    plain = cr(A0, lambda v: 0, n)
    oks, mixs = recog(seeded, Nx, x, n)
    okp, mixp = recog(plain, Nx, x, n)
    print("   FixedWalkRecog:", ok0, "| seeded CR recog:", oks, "| plain CR recog:", okp, "mixed:", mixp)
    # are the walk classes exactly the tau-orbits on V - x ?
    walkcls = {}
    for v in range(n):
        if v != x:
            walkcls.setdefault(wd[v], set()).add(v)
    print("   walk classes == tau orbits:", all(len(c) <= 2 and (len(c) == 1 or tau[min(c)] == max(c)) for c in walkcls.values()),
          "#classes", len(walkcls))
    # __q witness: swap two orbit pairs that plain CR merges
    if mixp:
        c = sorted(mixp[0]); pairs = sorted({(min(v, tau[v]), max(v, tau[v])) for v in c})
        (a1, a2), (b1, b2) = pairs[:2]
        found = None
        for e_map in ({a1: b1, a2: b2, b1: a1, b2: a2}, {a1: b2, a2: b1, b1: a2, b2: a1}):
            e = [e_map.get(v, v) for v in range(n)]
            comm = all(e[tau[v]] == tau[e[v]] for v in range(n))
            ty = all(((A[e[a]][e[b]] and A[e[a]][tau[e[b]]]) == (A[a][b] and A[a][tau[b]])) and
                     ((A[e[a]][e[b]] or A[e[a]][tau[e[b]]]) == (A[a][b] or A[a][tau[b]]))
                     for a in range(n) for b in range(n) if a != x and b != x)
            orbitwise = all(e[v] in (v, tau[v]) for v in range(n))
            if comm and ty and not orbitwise:
                found = e_map
        print("   non-orbitwise quotient automorphism of G - x (=> __q hypothesis false at x):", found)
    # automorphism group size (for uniqueness of the H1 involution)
    nauts = sum(1 for _ in nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    print("   |Aut G| =", nauts)
    # leaf conjunct C4 on pair cards
    keys = {}
    for a, b in itertools.combinations(range(n), 2):
        H = G.copy(); H.remove_nodes_from([a, b])
        keys[(a, b)] = canon(nx.convert_node_labels_to_integers(H))
    def key(a, b):
        return keys[(min(a, b), max(a, b))]
    by = {}
    for (a, b), k in keys.items():
        by.setdefault(k, []).append((a, b))
    coinc = {k: v for k, v in by.items() if len(v) > 1}
    print("   pair-card iso classes:", len(by), "of", len(keys), "; classes with >1 pair:", len(coinc))
    mixedadj = [v for v in coinc.values() if len({int(A[a][b]) for a, b in v}) > 1]
    print("   pair-card classes containing both an edge and a non-edge:", len(mixedadj), mixedadj[:5])
    good_degrees = set()
    for cls in mixedadj:
        ordered = [(a, b) for a, b in cls] + [(b, a) for a, b in cls]
        for (p, q), (r, s) in itertools.product(ordered, ordered):
            if A[p][q] != A[r][s] and deg[p] == deg[r]:
                good_degrees.add(deg[p])
    alld = sorted(set(deg))
    print("   C4 (no_two_card) requires a violating pair for every degree", alld, "; degrees with one:", sorted(good_degrees),
          "=> C4 holds:", set(alld) <= good_degrees)


if __name__ == "__main__":
    for nm in (sys.argv[1:] or GRAPHS):
        check(nm, *GRAPHS[nm])
