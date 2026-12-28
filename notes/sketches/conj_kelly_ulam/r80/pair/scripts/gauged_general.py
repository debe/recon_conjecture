#!/usr/bin/env python3
"""r80 PAIR: false-instance screen for gauged coloured reconstruction (a candidate lemma, not the
conjecture).  Structures: (graph on n vertices, colouring c : V -> {0..k-1}) modulo a group GAMMA
of colour permutations.  Card = vertex-deleted structure, again modulo GAMMA (each card may use its
own element of GAMMA; no condition on the deleted vertex).  A violation is a pair of
non-isomorphic structures with equal decks.  Exhaustive over all graphs and colourings.
Usage: gauged_general.py <pattern> <nmax>      patterns: see PATTERNS below.
Uses r79/scripts/colrc.py (orbit representatives under Young subgroups)."""
import sys, os, itertools, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'r79', 'scripts'))
from colrc import apply_perm, delete, reps

def closure(k, gens):
    idp = tuple(range(k)); G = {idp}; frontier = [idp]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                gh = tuple(h[g[i]] for i in range(k))
                if gh not in G: G.add(gh); new.append(gh)
        frontier = new
    return sorted(G)

PATTERNS = {
    # name: (k, generators)
    'pair':   (4, [(0, 2, 1, 3)]),              # the pair step: swap "only x" <-> "only y"
    'id4':    (4, []),                          # control: plain ColRC with 4 colour names
    'bip':    (2, [(1, 0)]),                    # unordered bipartition
    'k3s2':   (3, [(1, 0, 2)]),                 # one swap, one fixed colour
    'k3c3':   (3, [(1, 2, 0)]),                 # cyclic gauge of order 3
    'k3s3':   (3, [(1, 0, 2), (1, 2, 0)]),      # unordered tripartition
    'k4free': (4, [(1, 0, 3, 2)]),              # fixed-point-free involution
    'k4rev':  (4, [(3, 2, 1, 0)]),              # (0 3)(1 2)
    'k4v4':   (4, [(1, 0, 3, 2), (2, 3, 0, 1)]),# Klein four-group, regular
    'k4c4':   (4, [(1, 2, 3, 0)]),              # cyclic of order 4
    'k4s4':   (4, [(1, 0, 2, 3), (1, 2, 3, 0)]),# unordered 4-partition
    'pairpt': (8, [(0, 2, 1, 3, 4, 6, 5, 7)]),  # pair step followed by a named vertex (bit 4)
}

def canon(c, masks, gamma, cidx, SH):
    """min over gamma of (colour-vector id, orbit representative) after recolouring and sorting."""
    n = len(c); best = None
    for g in gamma:
        d = [g[x] for x in c]
        order = sorted(range(n), key=lambda i: (d[i], i))
        p = [0] * n
        for pos, i in enumerate(order): p[i] = pos
        cs = tuple(d[i] for i in order)
        key = cidx(cs) * SH + reps(cs)[apply_perm(masks, n, p)]
        best = key if best is None else np.minimum(best, key)
    return best

def run(name, n):
    k, gens = PATTERNS[name]; gamma = closure(k, gens)
    cid = {}
    def cidx(c):
        if c not in cid: cid[c] = len(cid)
        return cid[c]
    SH = 1 << 22
    N = 1 << (n * (n - 1) // 2); ar = np.arange(N, dtype=np.int64)
    decks = []; classes = []; seen_orbit = set()
    for counts in itertools.product(range(n + 1), repeat=k):
        if sum(counts) != n: continue
        # one colour-count vector per GAMMA-orbit is enough for the list of structures
        orb = min(tuple(counts[g.index(i)] for i in range(k)) for g in gamma)
        if orb in seen_orbit: continue
        seen_orbit.add(orb)
        c = tuple(col for col, m in enumerate(counts) for _ in range(m))
        keys = np.empty((N, n), dtype=np.int64)
        for v in range(n):
            keys[:, v] = canon(c[:v] + c[v + 1:], delete(ar, n, v), gamma, cidx, SH)
        keys.sort(axis=1)
        decks.append(keys); classes.append(canon(c, ar, gamma, cidx, SH))
    K = np.concatenate(decks); C = np.concatenate(classes)
    order = np.lexsort(K.T[::-1]); ks = K[order]; cs_ = C[order]
    same = np.all(ks[1:] == ks[:-1], axis=1); viol = same & (cs_[1:] != cs_[:-1])
    inv = {v: kk for kk, v in cid.items()}
    print('%-7s |GAMMA|=%d k=%d n=%d: structures %d, deck collisions %d'
          % (name, len(gamma), k, n, len(np.unique(C)), int(viol.sum())))
    for i in np.nonzero(viol)[0][:4]:
        a, b = int(cs_[i]), int(cs_[i + 1])
        print('     e.g.', inv[a // SH], bin(a % SH), ' vs ', inv[b // SH], bin(b % SH))
    sys.stdout.flush()

if __name__ == '__main__':
    name = sys.argv[1]; nmax = int(sys.argv[2]); nmin = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    for n in range(nmin, nmax + 1): run(name, n)
