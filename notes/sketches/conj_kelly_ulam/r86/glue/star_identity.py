#!/usr/bin/env python3
"""Round 86 GLUE, identity check [script].  tau-side of the glued Theorem K, for arbitrary twists.

For G with an involutive automorphism tau (pairs I, fixed vertices F), Q a set of matching
blocks, K = G^Q, l = Q-girth, Zs = the Q-odd l-cycles of the matching graph M, and trees
T_1..T_j with root-symmetrised counts rho_i(y) = sum_v hom((T_i, v), (Y, y)):

    sum over closed l-walks y of prod_i (sum_m rho_i(y_m))   [in K]  -  [in G]
        =  -4 l * sum_{Z in Zs} sigma_G(Z) * prod_i rho_i(Z),        rho_i(Z) = sum_{orbits on Z} rho_i.

The left side is the hom count of C_l with T_1..T_j glued on at single points in all ways
(all blocks attached directly to the cycle).  No hypomorphy is assumed or tested: this is an
identity for every twist, not evidence about the conjecture.  Exact integer arithmetic.
"""
import itertools, random, sys

def build(m, phi, rng, pm=0.45, pc=0.2, pin=0.3, pf=0.4):
    n = 2 * m + phi
    A = [[0] * n for _ in range(n)]
    sign = {}
    def put(a, b):
        A[a][b] = A[b][a] = 1
    for i in range(m):
        if rng.random() < pin:
            put(2 * i, 2 * i + 1)
        for j in range(i + 1, m):
            r = rng.random()
            if r < pm:
                s = rng.choice([1, -1]); sign[(i, j)] = s
                for a in (0, 1):
                    put(2 * i + a, 2 * j + (a if s == 1 else 1 - a))
            elif r < pm + pc:
                for a in (0, 1):
                    for b in (0, 1):
                        put(2 * i + a, 2 * j + b)
    for f in range(phi):
        v = 2 * m + f
        for i in range(m):
            if rng.random() < pf:
                put(v, 2 * i); put(v, 2 * i + 1)
        for g in range(f + 1, phi):
            if rng.random() < 0.5:
                put(v, 2 * m + g)
    return n, A, sign

def twist(n, A, sign, Q):
    B = [row[:] for row in A]
    for (i, j) in Q:
        for a in (0, 1):
            for b in (0, 1):
                B[2 * i + a][2 * j + b] ^= 1; B[2 * j + b][2 * i + a] ^= 1
    return B

def cycles(m, edges):
    adj = {i: set() for i in range(m)}
    for (i, j) in edges:
        adj[i].add(j); adj[j].add(i)
    out = []
    def dfs(start, path, seen):
        v = path[-1]
        for w in adj[v]:
            if w == start and len(path) >= 3 and path[1] < path[-1]:
                out.append(tuple(path))
            elif w > start and w not in seen:
                dfs(start, path + [w], seen | {w})
    for s in range(m):
        dfs(s, [s], {s})
    return out

TREES = {  # adjacency lists
    'K2': {0: [1], 1: [0]},
    'P3': {0: [1], 1: [0, 2], 2: [1]},
    'P4': {0: [1], 1: [0, 2], 2: [1, 3], 3: [2]},
    'S3': {0: [1, 2, 3], 1: [0], 2: [0], 3: [0]},
    'Y': {0: [1, 2, 3], 1: [0], 2: [0], 3: [0, 4], 4: [3]},
}

def rooted(T, v, par, A, n):
    """vector y -> hom((T rooted at v, away from par), (Y, y))"""
    res = [1] * n
    for c in T[v]:
        if c == par:
            continue
        sub = rooted(T, c, v, A, n)
        nb = [sum(sub[z] for z in range(n) if A[y][z]) for y in range(n)]
        res = [res[y] * nb[y] for y in range(n)]
    return res

def rho(T, A, n):
    tot = [0] * n
    for v in T:
        r = rooted(T, v, None, A, n)
        tot = [tot[y] + r[y] for y in range(n)]
    return tot

def walk_sum(n, A, l, rhos):
    nb = [[z for z in range(n) if A[y][z]] for y in range(n)]
    total = 0
    j = len(rhos)
    def rec(start, v, depth, sums):
        nonlocal total
        if depth == l:
            if A[v][start]:
                p = 1
                for s in sums:
                    p *= s
                total += p
            return
        for z in nb[v]:
            rec(start, z, depth + 1, tuple(sums[i] + rhos[i][z] for i in range(j)))
    for s in range(n):
        rec(s, s, 1, tuple(r[s] for r in rhos))
    return total

def main():
    rng = random.Random(86)
    tests = nonzero = fails = withF = 0
    names = list(TREES)
    tries = 0
    while tests < 240 and tries < 20000:
        tries += 1
        m = rng.choice([4, 5, 6]); phi = rng.choice([0, 1, 2])
        n, A, sign = build(m, phi, rng)
        E = list(sign)
        if not E:
            continue
        Q = [e for e in E if rng.random() < 0.4]
        cyc = cycles(m, E)
        odd = [c for c in cyc if sum(1 for k in range(len(c))
               if tuple(sorted((c[k], c[(k + 1) % len(c)]))) in Q) % 2 == 1]
        if not odd:
            continue
        l = min(len(c) for c in odd)
        if l > 5:
            continue
        Zs = [c for c in odd if len(c) == l]
        K = twist(n, A, sign, Q)
        j = rng.choice([1, 2, 3])
        Ts = [TREES[rng.choice(names)] for _ in range(j)]
        rG = [rho(T, A, n) for T in Ts]
        rK = [rho(T, K, n) for T in Ts]
        assert rG == rK, "tree counts must not see the twist"
        assert all(r[2 * i] == r[2 * i + 1] for r in rG for i in range(m))
        lhs = walk_sum(n, K, l, rK) - walk_sum(n, A, l, rG)
        rhs = 0
        for Z in Zs:
            s = 1
            for k in range(l):
                s *= sign[tuple(sorted((Z[k], Z[(k + 1) % l])))]
            p = 1
            for r in rG:
                p *= sum(r[2 * i] for i in Z)
            rhs += s * p
        rhs *= -4 * l
        tests += 1
        withF += (phi > 0)
        nonzero += (rhs != 0)
        if lhs != rhs:
            fails += 1
            print("FAIL", m, phi, l, j, lhs, rhs)
    print(f"tests {tests}  with fixed vertices {withF}  nonzero rhs {nonzero}  failures {fails}")

main()
