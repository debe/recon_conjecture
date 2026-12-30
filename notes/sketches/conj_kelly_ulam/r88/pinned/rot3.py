"""Round 88 PINNED: 3-cycle rotational designs over arbitrary 2-generated permutation groups.
Gamma = <g,t> <= S_d, t an involution.  W = union of transitive Gamma-sets (types: 'p' points, 'q' ordered pairs of
distinct points, 's' 2-subsets, 'r' regular).  X random Gamma-invariant graph on W.  H = <g^3, g^-2 t g>.
A = random union of H-orbits with tA != A.  G = X + a(A) + b(gA) + b'(g^2A) + u(tA) + inner edges; K = block ij swapped.
f = g on W, (a b b'), u fixed: card map K-u -> G-u with f(a)=b.
"""
import sys, random, itertools, collections
from fractions import Fraction

def comp(p, q): return tuple(p[i] for i in q)          # p after q
def pinv(p):
    r = [0]*len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def closure(gens, cap=2000):
    e = tuple(range(len(gens[0]))); S = {e}; fr = [e]
    while fr:
        nf = []
        for x in fr:
            for s in gens:
                y = comp(s, x)
                if y not in S:
                    S.add(y); nf.append(y)
                    if len(S) > cap: return None
        fr = nf
    return S
def gset(kind, d, El):
    if kind == 'p': pts = [(i,) for i in range(d)]; act = lambda p, x: (p[x[0]],)
    elif kind == 'q': pts = [(i, j) for i in range(d) for j in range(d) if i != j]; act = lambda p, x: (p[x[0]], p[x[1]])
    elif kind == 's': pts = [(i, j) for i in range(d) for j in range(i+1, d)]; act = lambda p, x: tuple(sorted((p[x[0]], p[x[1]])))
    elif kind == 'r': pts = sorted(El); act = lambda p, x: comp(p, x)
    return pts, act
def orbits_of(pts, act, gens):
    seen = set(); out = []
    for x in pts:
        if x in seen: continue
        o = {x}; fr = [x]
        while fr:
            nf = []
            for y in fr:
                for s in gens:
                    z = act(s, y)
                    if z not in o: o.add(z); nf.append(z)
            fr = nf
        seen |= o; out.append(sorted(o))
    return out

class Design:
    def __init__(self, g, t, kinds):
        d = len(g); self.g, self.t = g, t
        El = closure([g, t]); self.El = El; self.order = len(El)
        # W: one transitive orbit per kind entry (first orbit of that G-set, or random)
        self.W = []; self.perm = {}
        gperm = []; tperm = []
        off = 0; self.blocks = []
        for kd in kinds:
            pts, act = gset(kd[0], d, El)
            orbs = orbits_of(pts, act, [g, t])
            o = orbs[int(kd[1:]) % len(orbs)] if len(kd) > 1 else orbs[0]
            ix = {x: off+i for i, x in enumerate(o)}
            gperm += [ix[act(g, x)] for x in o]; tperm += [ix[act(t, x)] for x in o]
            self.blocks.append((off, len(o))); off += len(o)
        self.nW = off; self.gp = gperm; self.tp = tperm
        gp, tp = gperm, tperm
        g2 = [gp[gp[x]] for x in range(off)]; g3 = [gp[g2[x]] for x in range(off)]
        g2i = [0]*off
        for x in range(off): g2i[g2[x]] = x
        s = [g2i[tp[gp[x]]] for x in range(off)]            # g^-2 t g
        self.g2 = g2
        self.horb = self._orb([g3, s], list(range(off)))
        # is t in H on W?  (tA == A for all H-invariant A iff every H-orbit is t-invariant)
        self.dead = all(sorted(tp[x] for x in o) == o for o in self.horb)
        # edge orbitals of Gamma on W
        seen = {}; self.eorb = []
        for x in range(off):
            for y in range(x+1, off):
                if (x, y) in seen: continue
                o = {(x, y)}; fr = [(x, y)]
                while fr:
                    nf = []
                    for (p, q) in fr:
                        for P in (gp, tp):
                            z = (min(P[p], P[q]), max(P[p], P[q]))
                            if z not in o: o.add(z); nf.append(z)
                    fr = nf
                for z in o: seen[z] = len(self.eorb)
                self.eorb.append(sorted(o))
    def _orb(self, perms, pts):
        seen = set(); out = []
        for x in pts:
            if x in seen: continue
            o = {x}; fr = [x]
            while fr:
                nf = []
                for y in fr:
                    for P in perms:
                        z = P[y]
                        if z not in o: o.add(z); nf.append(z)
                fr = nf
            seen |= o; out.append(sorted(o))
        return out
    def sample(self, rng, pe=0.5, pa=0.5):
        nW = self.nW; gp, tp = self.gp, self.tp
        E = set()
        for o in self.eorb:
            if rng.random() < pe: E.update(o)
        A = set()
        for o in self.horb:
            if rng.random() < pa: A.update(o)
        tA = {tp[x] for x in A}
        if tA == A: return None
        gA = {gp[x] for x in A}; ggA = {gp[x] for x in gA}
        assert {gp[x] for x in ggA} == A and {tp[x] for x in gA} == ggA
        a, u, b, bp = nW, nW+1, nW+2, nW+3; n = nW+4
        ii = rng.randint(0, 1); ij = rng.randint(0, 1)
        for x in A: E.add((x, a))
        for x in tA: E.add((x, u))
        for x in gA: E.add((x, b))
        for x in ggA: E.add((x, bp))
        if ii: E.add((a, u))
        if ij: E.add((b, bp)); EG = E | {(a, bp), (u, b)}; EK = E | {(a, b), (u, bp)}
        else: EG = E | {(a, b), (u, bp)}; EK = E | {(a, bp), (u, b)}
        tau = list(tp) + [u, a, bp, b]; f = list(gp) + [b, u, bp, a]
        return n, tau, f, EG, EK, (a, u, b, bp)

def adj(n, E):
    M = [[0]*n for _ in range(n)]
    for x, y in E: M[x][y] = M[y][x] = 1
    return M
P = (1 << 61) - 1
def h1(n, tau, M):
    """rank mod P of walk vectors + degree classes on orbit reps (lower bound for the rational rank)."""
    orb = sorted({min(v, tau[v]) for v in range(n)}); w = [1]*n; R = []
    nb = [[y for y in range(n) if M[x][y]] for x in range(n)]
    for _ in orb:
        R.append([w[o] % P for o in orb]); w = [sum(w[y] for y in nb[x]) % P for x in range(n)]
    d = [len(x) for x in nb]
    R += [[int(d[o] == j) for o in orb] for j in set(d)]
    rk = 0; C = len(orb)
    for c in range(C):
        p = next((i for i in range(rk, len(R)) if R[i][c]), None)
        if p is None: continue
        R[rk], R[p] = R[p], R[rk]; iv = pow(R[rk][c], P-2, P)
        for i in range(rk+1, len(R)):
            if R[i][c]:
                q = R[i][c]*iv % P; R[i] = [(x-q*y) % P for x, y in zip(R[i], R[rk])]
        rk += 1
    return rk, C

if __name__ == '__main__':
    d = int(sys.argv[1]); maxord = int(sys.argv[2]); seed = int(sys.argv[3]); kindsets = sys.argv[4:]
    rng = random.Random(seed)
    seen = set()
    for T in range(4000):
        g = list(range(d)); rng.shuffle(g); g = tuple(g)
        # random involution
        pts = list(range(d)); rng.shuffle(pts); t = list(range(d)); m = rng.randint(1, d//2)
        for i in range(m): t[pts[2*i]] = pts[2*i+1]; t[pts[2*i+1]] = pts[2*i]
        t = tuple(t)
        El = closure([g, t], cap=maxord)
        if El is None: continue
        key = (len(El), tuple(sorted(collections.Counter(len(c) for c in []).items())))
        for ks in kindsets:
            kinds = ks.split(',')
            try: D = Design(g, t, kinds)
            except Exception as ex: continue
            if D.dead or D.nW > 60: continue
            sig = (len(El), ks, D.nW, len(D.horb), len(D.eorb), tuple(D.gp), tuple(D.tp))
            if sig in seen: continue
            seen.add(sig)
            best = None
            for _ in range(60):
                r = D.sample(rng, rng.choice([0.3, 0.5, 0.7]), rng.choice([0.3, 0.5, 0.7]))
                if r is None: continue
                n, tau, f, EG, EK, _ = r
                rk, no = h1(n, tau, adj(n, EG))
                if best is None or no-rk < best: best = no-rk
                if no == rk:
                    print('HIT', 'g', g, 't', t, 'ord', len(El), ks, 'n', n, flush=True); break
            print('ord', len(El), 'g', g, 't', t, ks, 'nW', D.nW, 'Horb', len(D.horb), 'eorb', len(D.eorb), 'min defect', best, flush=True)
