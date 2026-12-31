"""r91 ATTACK calibration on explicit graphs (not evidence): checks the single-hole claims of attack.md
on every card map of every aligned K = QAQ of one graph.  Usage: python3 calib.py <graph6> [...]"""
import sys, itertools
from fractions import Fraction as F
sys.path.insert(0, '/home/db/repositories/recon_conjecture/notes/sketches/conj_kelly_ulam/r91/audit')
import core
import networkx as nx
import sympy as sp

def rank(rows):
    return sp.Matrix([[sp.Rational(a.numerator, a.denominator) if isinstance(a, F) else a for a in r] for r in rows]).rank() if rows else 0

def run(g6):
    Gx = nx.from_graph6_bytes(g6.encode()); n = Gx.number_of_nodes()
    A = [set(Gx[u]) for u in range(n)]
    W = core.walks(A, n); free, bas = core.null(W, n)
    c = len(bas)
    PU = core.proj(bas, n) if bas else [[F(0)]*n for _ in range(n)]
    X0, comp, sw = core.switches(A, n, PU)
    print(g6, 'n', n, 'corank', c, 'X0', X0, 'blocks', comp, 'psi', core.charp(core.restrict(core.mat(A, n), free, bas)).as_expr())
    Rm = [[F(int(i == j)) - 2*PU[i][j] for j in range(n)] for i in range(n)]
    print('  unit rows of R (S0):', [u for u in range(n) if any(Rm[u][v] == 1 for v in range(n))])
    for D, K in sw:
        Qs = {+1: core.Qmat(PU, D, n, -1), -1: core.Qmat(PU, D, n, +1)}   # hole sign -> reflection fixing it
        iso = nx.is_isomorphic(Gx, nx.Graph([(u, v) for u in range(n) for v in K[u] if u < v] + [(u, u) for u in ()]))
        print('  D', D, 'K iso G:', iso, 'Q perm:', core.isperm(Qs[1]), "Q' perm:", core.isperm(Qs[-1]))
        for x in range(n):
            if x in X0: print('   hole', x, 'in X0, skipped'); continue
            Q = Qs[D[x]]
            S = [u for u in range(n) if any(Q[u][v] == 1 for v in range(n))]
            T = [u for u in range(n) if u not in S]
            refl = [u for u in range(n) if Q[u][u] != 1]          # coordinates Q moves
            r = rank([[F(int(i == j)) - Q[i][j] for j in range(n)] for i in range(n)])
            others = [u for u in range(n) if u != x]; cnt = 0; shapes = {}; bad = {}; cyc = set()
            for p in itertools.permutations(others):
                f = dict(zip(others, p)); f[x] = x
                if any((f[v] in K[f[u]]) != (v in A[u]) for u in others for v in others if u < v): continue
                cnt += 1
                finv = {f[u]: u for u in f}
                # dihedral: Q(f u, v) = Q(u, f v)
                assert all(Q[f[u]][v] == Q[u][f[v]] for u in range(n) for v in range(n)), 'dihedral'
                # S and T preserved
                assert all(f[u] in S for u in S) and all(f[u] in T for u in T), 'S/T'
                # no fixed point among moved coordinates; orbit indicators fixed by Q
                orbs = []; seen = set()
                for u in range(n):
                    if u in seen: continue
                    o = [u]; seen.add(u)
                    while f[o[-1]] not in seen: seen.add(f[o[-1]]); o.append(f[o[-1]])
                    orbs.append(o)
                for o in orbs:
                    ind = [int(u in o) for u in range(n)]
                    assert [sum(Q[u][v]*ind[v] for v in range(n)) for u in range(n)] == ind, 'Fix(P) in Fix(Q)'
                assert all(f[u] != u for u in refl), 'fixed point'
                # C = Q P ; dim N = n - r - #orbits
                C = [[Q[u][f[v]] for v in range(n)] for u in range(n)]
                dN = rank([[F(int(i == j)) - C[i][j] for j in range(n)] for i in range(n)])
                assert dN == n - r - len(orbs), ('dimN', dN, n, r, len(orbs))
                # blocks: f permutes the blocks of P_U among moved coordinates, f^2 fixes each
                blk = {u: i for i, cc in enumerate(comp) for u in cc}
                for cc in comp:
                    if cc[0] in T:
                        if not (len({blk[f[u]] for u in cc}) == 1 and all(blk[f[f[u]]] == blk[u] for u in cc)): bad['blocks'] = bad.get('blocks', 0) + 1
                # cycles of length >= 3 inside T: Q is anti-circulant there, row sums 1, norm bound on the diagonal
                for o in orbs:
                    if len(o) >= 3 and o[0] in T:
                        l = len(o); h = {}
                        for i in range(l):
                            for j in range(l):
                                assert h.setdefault((i+j) % l, Q[o[i]][o[j]]) == Q[o[i]][o[j]], 'anticirculant'
                        assert sum(h.values()) == 1 and sum(a*a for a in h.values()) <= 1, 'row'
                        assert sum(Q[u][u]**2 for u in o) <= (1 if l % 2 else 2), 'norm'
                        cyc.add((tuple(o), tuple(str(h[m]) for m in range(l))))
                ext = all((f[v] in K[x]) == (v in A[x]) for v in others)
                key = (tuple(sorted(len(o) for o in orbs)), dN, ext)
                shapes[key] = shapes.get(key, 0) + 1
            print('   hole', x, 'sign', D[x], 'S', S, 'T', T, 'rank(1-Q)', r, 'card maps', cnt, '(cycle type, dim N, extends):', shapes, 'T-block failures', bad, 'T-cycles (cycle, h):', sorted(cyc))
for g in sys.argv[1:]: run(g)
