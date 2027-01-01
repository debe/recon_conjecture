# r92 mwk: exact identity checks (fractions). Checks of identities/encodings only, not evidence for a theorem.
import random
from fractions import Fraction as Q
from itertools import permutations, combinations, product

def solve(M, b):
    n = len(M); M = [r[:] + [v] for r, v in zip(M, b)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[p] = M[p], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0: M[r] = [a - M[r][i] * c for a, c in zip(M[r], M[i])]
    return [r[-1] for r in M]
def xs(A, t, rhs=None):
    n = len(A)
    return solve([[(t if i == j else 0) - Q(A[i][j]) for j in range(n)] for i in range(n)], rhs or [Q(1)] * n)
def inj(F, G):
    k = len(F)
    for p in permutations(range(len(G)), k):
        if all(G[p[a]][p[b]] == F[a][b] for a in range(k) for b in range(a)): yield p
def ext(F, J):
    k = len(F); return [r + [int(a in J)] for a, r in enumerate(F)] + [[int(a in J) for a in range(k)] + [0]]
def rg(n, pr=0.5):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i): A[i][j] = A[j][i] = int(random.random() < pr)
    return A
def sub(A, S): return [[A[i][j] for j in S] for i in S]
def prod(it):
    v = Q(1)
    for a in it: v *= a
    return v
random.seed(7)

# C1: multi-parameter descent (1'): arbitrary vertex functions h_a on F, new vertex carries x(s).
for _ in range(20):
    n = random.choice([5, 6]); G = rg(n); k = random.randint(1, 3); F = rg(k); s = Q(random.randint(n + 1, 40))
    x = xs(G, s); xF = xs(F, s)
    h = [[Q(random.randint(-5, 5)) for _ in range(n)] for _ in range(k)]
    W = sum(prod(h[a][p[a]] for a in range(k)) for p in inj(F, G))
    Js = [J for r in range(k + 1) for J in combinations(range(k), r)]
    R = sum((1 + sum(xF[a] for a in J)) * sum(prod(h[a][p[a]] for a in range(k)) * x[p[k]] for p in inj(ext(F, J), G)) for J in Js)
    assert (sum(x) - sum(xF)) * W == R
print('C1 multi-parameter descent ok')

# C2: edge and P3 (hom form) with distinct parameters are functions of the walk multiset.
for _ in range(10):
    n = 6; G = rg(n); s, t, u = Q(11), Q(17), Q(29)
    xs_, xt, xu = xs(G, s), xs(G, t), xs(G, u)
    e = sum(G[i][j] * xs_[i] * xt[j] for i in range(n) for j in range(n))
    assert e == t * (sum(xs_) - sum(xt)) / (t - s) - sum(xs_)
    p3 = sum(G[i][j] * G[j][k] * xs_[i] * xt[j] * xu[k] for i in range(n) for j in range(n) for k in range(n))
    assert p3 == sum((s * xs_[j] - 1) * xt[j] * (u * xu[j] - 1) for j in range(n))
print('C2 edge/P3 two- and three-parameter closed forms ok')

# C3: on a card C = G - v, cell sums of x^G over an equitable partition <=> cell counts of N(v).
def orbits(A):
    n = len(A); par = list(range(n))
    def f(a):
        while par[a] != a: a = par[a]
        return a
    for p in permutations(range(n)):
        if all(A[p[i]][p[j]] == A[i][j] for i in range(n) for j in range(i)):
            for i in range(n): par[f(i)] = f(p[i])
    cl = {}
    for i in range(n): cl.setdefault(f(i), []).append(i)
    return list(cl.values())
cnt = 0
while cnt < 6:
    n = 7; G = rg(n); v = 0; S = list(range(1, n)); C = sub(G, S); orb = orbits(C)
    if len(orb) == n - 1: continue
    t = Q(19); x = xs(G, t); xC = xs(C, t); N = [G[v][i] for i in S]
    for O in orb:
        rO = xs(C, t, [Q(int(i in O)) for i in range(n - 1)])     # R_C 1_O, constant on orbits
        assert all(len({rO[i] for i in P}) == 1 for P in orb)
        assert sum(x[S[i]] for i in O) == sum(xC[i] for i in O) + x[v] * sum(rO[P[0]] * sum(N[i] for i in P) for P in orb)
    cnt += 1
print('C3 orbit sums of x^G on a card <=> orbit counts of N(v) ok')

# C4: symmetrised MWK1 at order n-2 equals the labelled two-subdeck expression.
def iso(A, B):
    n = len(A)
    return any(all(B[p[i]][p[j]] == A[i][j] for i in range(n) for j in range(i)) for p in permutations(range(n)))
for _ in range(6):
    n = 6; G = rg(n); s, t = Q(13), Q(23); xs_, xt = xs(G, s), xs(G, t)
    u0, v0 = random.sample(range(n), 2); S0 = [i for i in range(n) if i not in (u0, v0)]; F = sub(G, S0); k = n - 2
    T = sum(sum(xs_[p[b]] * prod(xt[p[a]] for a in range(k) if a != b) for b in range(k)) for p in inj(F, G))
    aut = sum(1 for _ in inj(F, F)); z = [1 / a for a in xt]; r = [a / b for a, b in zip(xs_, xt)]
    pairs = [(u, v) for u in range(n) for v in range(u) if iso(F, sub(G, [i for i in range(n) if i not in (u, v)]))]
    assert T == aut * prod(xt) * sum(z[u] * z[v] * (sum(r) - r[u] - r[v]) for u, v in pairs)
print('C4 MWK1 at order n-2 = labelled two-subdeck datum ok')

# C5: H1-type twist. Pairs (2j, 2j+1); block types 0 empty, 2 complete, +1 parallel, -1 crossed matching.
def build(p, typ, inner):
    n = 2 * p; A = [[0] * n for _ in range(n)]
    for j in range(p):
        A[2 * j][2 * j + 1] = A[2 * j + 1][2 * j] = inner[j]
        for k in range(j):
            ty = typ[j][k]
            for a in (0, 1):
                for b in (0, 1):
                    e = 1 if ty == 2 else 0 if ty == 0 else int((a == b) == (ty == 1))
                    A[2 * j + a][2 * k + b] = A[2 * k + b][2 * j + a] = e
    return A
for _ in range(20):
    p = 6; typ = [[0] * p for _ in range(p)]
    for j in range(p):
        for k in range(j): typ[j][k] = typ[k][j] = random.choice([0, 2, 1, -1, 1, -1])
    inner = [random.randint(0, 1) for _ in range(p)]
    ME = [(j, k) for j in range(p) for k in range(j) if abs(typ[j][k]) == 1]
    Qs = set(e for e in ME if random.random() < 0.5)
    typQ = [r[:] for r in typ]
    for (j, k) in Qs: typQ[j][k] = typQ[k][j] = -typ[j][k]
    G = build(p, typ, inner); K = build(p, typQ, inner)
    for L in (3, 4, 5):
        for js in permutations(range(p), L):
            if js[0] != min(js) or js[1] > js[-1]: continue
            ed = [tuple(sorted((js[m], js[(m + 1) % L]), reverse=True)) for m in range(L)]
            if not all(e in ME for e in ed): continue
            def named(A):   # closed walks v_1..v_L with v_m in pair js[m]: trace form with pair indicators
                return sum(all(A[2 * js[m] + c[m]][2 * js[(m + 1) % L] + c[(m + 1) % L]] for m in range(L)) for c in product((0, 1), repeat=L))
            sg = prod(Q(typ[a][b]) for a, b in ed); odd = sum(e in Qs for e in ed) % 2
            assert named(G) == 1 + sg and named(K) == 1 + sg * (-1) ** odd
            # content form: transversals of the pair set, sign (-1)^{edges}; needs M_tau[U] Eulerian
            U = sorted(js); inU = [(a, b) for (a, b) in ME if a in U and b in U]
            deg = {j: sum(j in e for e in inU) for j in U}
            def content(A):
                tot = 0
                for c in product((0, 1), repeat=L):
                    S = [2 * U[m] + c[m] for m in range(L)]
                    tot += (-1) ** sum(A[S[a]][S[b]] for a in range(L) for b in range(a))
                return tot
            if all(d % 2 == 0 for d in deg.values()):
                assert content(G) * (-1) ** sum(e in Qs for e in inU) == content(K) and abs(content(G)) == 2 ** L
            else:
                assert content(G) == 0 == content(K)
print('C5 pair-indicator trace and content sign-sum on twists ok')

# C6: affine-in-z closure: Sym_F(h/(1+ch)) * prod_V(1+ch) = sum_j c^j/j! sum over j-extensions of Sym(h).
def allgraphs(k):
    pr = [(i, j) for i in range(k) for j in range(i)]
    for bits in product((0, 1), repeat=len(pr)):
        A = [[0] * k for _ in range(k)]
        for (i, j), b in zip(pr, bits): A[i][j] = A[j][i] = b
        yield A
for _ in range(4):
    n = 5; G = rg(n); k = 2; F = rg(k); h = [Q(random.randint(1, 7), random.randint(1, 5)) for _ in range(n)]; c = Q(3, 7)
    lhs = sum(prod(h[i] / (1 + c * h[i]) for i in p) for p in inj(F, G)) * prod(1 + c * a for a in h)
    rhs = Q(0); fact = 1
    for j in range(0, n - k + 1):
        if j: fact *= j
        tot = sum(sum(prod(h[i] for i in p) for p in inj(X, G)) for X in allgraphs(k + j) if sub(X, list(range(k))) == F)
        rhs += c ** j * tot / fact
    assert lhs == rhs
print('C6 closure of the symmetric family under z -> z + c ok')
