# r93 cr: vacuity test (rank mod a prime) of the powers-only system S_3 for ONE explicit family:
# the signed double covers of the looped half graph H_p (i ~ j iff i + j >= p + 1, 1 <= i, j <= p).
# Quotient matrix C = [i + j >= p + 1]; g(t) = (t - C)^{-1} 1 on the p pairs; n = 2p.
# Rows: g(t0)^e1 (x) g(t0)^e2 (x) g(t0)^e3 on ordered triples, e_m >= 1, e1+e2+e3 <= n-1, several t0.
import sys, numpy as np
P = 2147483629
def inv(a): return pow(int(a), P - 2, P)
def solve_mod(M, b):
    n = len(M); M = [[v % P for v in r] + [c % P] for r, c in zip(M, b)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i]); M[i], M[p] = M[p], M[i]
        iv = inv(M[i][i]); M[i] = [v * iv % P for v in M[i]]
        for r in range(n):
            if r != i and M[r][i]:
                f = M[r][i]; M[r] = [(a - f * c) % P for a, c in zip(M[r], M[i])]
    return [r[-1] for r in M]
class Inc:
    # incremental row space mod P
    def __init__(self, n): self.n = n; self.rows = np.zeros((0, n), dtype=np.int64); self.piv = []
    def add(self, V):
        V = np.array(V, dtype=np.int64) % P
        for r, c in zip(self.rows, self.piv):
            f = V[:, c].copy(); nz = np.nonzero(f)[0]
            if len(nz): V[nz] = (V[nz] - (f[nz, None] * r[None, :]) % P) % P
        for v in V:
            for r, c in zip(self.rows[len(self.rows) - self._new:] if self._new else [], self.piv[len(self.piv) - self._new:] if self._new else []):
                if v[c]: v = (v - v[c] * r) % P
            nz = np.nonzero(v)[0]
            if len(nz) == 0: continue
            c = nz[0]; v = v * inv(v[c]) % P
            self.rows = np.vstack([self.rows, v[None, :]]); self.piv.append(c); self._new += 1
    _new = 0
    def addblock(self, V):
        self._new = 0; self.add(V); return len(self.piv)
def run(p, nt, C=None, label='half graph'):
    n = 2 * p
    if C is None: C = [[1 if i + j >= p - 1 else 0 for j in range(p)] for i in range(p)]
    es = [(a, b, c) for a in range(1, n) for b in range(1, n) for c in range(1, n) if a + b + c <= n - 1]
    inc = Inc(p ** 3); res = []
    for k in range(nt):
        t0 = 3 * n + 7 + 11 * k
        g = solve_mod([[(t0 if i == j else 0) - C[i][j] for j in range(p)] for i in range(p)], [1] * p)
        assert len(set(g)) == p
        pw = np.array([[pow(v, e, P) for v in g] for e in range(n)], dtype=np.int64)
        rows = [((pw[a][:, None, None] * pw[b][None, :, None]) % P * pw[c][None, None, :] % P).reshape(-1) for (a, b, c) in es]
        res.append(inc.addblock(rows))
        if res[-1] == p ** 3 or (len(res) > 3 and res[-1] == res[-3]): break
    print(f'{label} p={p} n={n} p^3={p**3} ranks after 1.. parameters: {res}', flush=True)
if __name__ == '__main__':
    for p in (int(a) for a in sys.argv[1:]): run(p, 40)
