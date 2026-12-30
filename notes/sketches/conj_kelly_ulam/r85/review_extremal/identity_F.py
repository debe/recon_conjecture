"""Own check of the closed formula, sign included, with fixed vertices, extra matching edges, inner edges:
glueSum(K) - glueSum(G) = -4 eps sum_a [dA(w_p) dC(w_a w_{q-a}) + dC(w_p) dA(w_a w_{q-a})],
eps = sign of W_11 (computed, not fitted). The graphs are not hypomorphs; this tests an identity."""
import random, itertools
import networkx as nx
rng = random.Random(11)

def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c) if x and y) for c in Bt] for r in A]

def glue(A, l, p, q):
    n = len(A)
    w = [[1] * n]
    for _ in range(max(p, q)):
        w.append([sum(x * y for x, y in zip(r, w[-1])) for r in A])
    pw = [[[int(i == j) for j in range(n)] for i in range(n)]]
    for _ in range(max(l, p)):
        pw.append(mul(pw[-1], A))
    H2 = [sum(w[a][y] * w[q - a][y] for a in range(q + 1)) for y in range(n)]
    H1 = [w[p][y] * pw[l][y][y]
          + sum(w[p][x] * pw[k][x][y] * pw[l - k][x][y] for k in range(1, l) for x in range(n))
          + sum(pw[l][x][x] * pw[d][x][y] * w[p - d][y] for d in range(1, p + 1) for x in range(n))
          for y in range(n)]
    return sum(x * y for x, y in zip(H1, H2)), w

res = {}
for tr in range(45):
    e, f = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)][tr % 5]
    k = 4
    Ep = [3]
    for _ in range(e):
        Ep.append(k); k += 1
    c = Ep[-1]
    C1, C2 = k, k + 1
    k += 2
    Fp = [0]
    if f:
        Fp = []
        for _ in range(f):
            Fp.append(k); k += 1
        Fp.append(0)
    d = Fp[0]
    N = k + rng.randint(0, 2)
    nf = rng.randint(0, 3)
    n = 2 * N + nf
    L = e + f + 4
    s = {}
    for x, y, v in [(0, 1, 1), (1, 3, 1), (0, 2, 1), (2, 3, -1), (c, C1, 1), (C1, d, 1), (c, C2, 1), (C2, d, -1)] + \
            [(x, y, rng.choice([1, -1])) for R in (Ep, Fp) for x, y in zip(R, R[1:])]:
        s[frozenset((x, y))] = v
    Q = {frozenset((3, 1)), frozenset((3, 2))}
    Wv = [0, 1] + Ep + [C1] + (Fp[:-1] if f else [])
    assert len(Wv) == L
    eps = 1
    for i in range(L):
        eps *= s[frozenset((Wv[i], Wv[(i + 1) % L]))]
    ringE = set(s)
    rest = [frozenset(z) for z in itertools.combinations(range(N), 2) if frozenset(z) not in s]
    for z in rng.sample(rest, 3):
        s[z] = rng.choice([1, -1])
        for cy in nx.simple_cycles(nx.Graph([tuple(t) for t in s]), length_bound=L):
            E = {frozenset((cy[i], cy[(i + 1) % len(cy)])) for i in range(len(cy))}
            if len(E & Q) % 2 and (len(cy) < L or not E <= ringE):
                del s[z]
                break
    comp = [tuple(z) for z in rest if z not in s and rng.random() < .5]
    inn = [x for x in range(N) if rng.random() < .5]
    fixo = [(2 * N + j, x) for j in range(nf) for x in range(N) if rng.random() < .5]
    ff = [z for z in itertools.combinations(range(2 * N, n), 2) if rng.random() < .5]

    def build(tw):
        A = [[0] * n for _ in range(n)]
        def E(u, v): A[u][v] = A[v][u] = 1
        for z, v in s.items():
            x, y = z
            v = -v if tw and z in Q else v
            for h in (0, 1): E(x + h * N, y + (h if v == 1 else 1 - h) * N)
        for x, y in comp:
            for h in (0, 1):
                for g in (0, 1): E(x + h * N, y + g * N)
        for x in inn: E(x, x + N)
        for u, x in fixo: E(u, x); E(u, x + N)
        for u, v in ff: E(u, v)
        return A
    G, K = build(0), build(1)
    dA = lambda t: t[1] - t[2]
    dC = lambda t: t[C1] - t[C2]
    for p in (1, 2, 3):
        for q in (1, 2, 3):
            g, w = glue(G, L, p, q)
            h, _ = glue(K, L, p, q)
            pr = lambda a: [x * y for x, y in zip(w[a], w[q - a])]
            r = -4 * eps * sum(dA(w[p]) * dC(pr(a)) + dC(w[p]) * dA(pr(a)) for a in range(q + 1))
            t = res.setdefault(((e, f), nf > 0, len(s) > len(ringE)), [0, 0, 0])
            t[0] += 1; t[1] += r != 0; t[2] += (h - g) != r
for k_, v in sorted(res.items()):
    print("(e,f), F nonempty, extra M edges:", k_, " tests/nonzero/failures", v)
