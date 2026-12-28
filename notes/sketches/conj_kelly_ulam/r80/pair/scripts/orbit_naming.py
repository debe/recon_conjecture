#!/usr/bin/env python3
"""r80 PAIR, task 3: G-only tests for "every card map respects one tau-orbit".
Evidence on explicit graphs only; nothing here is a result.

For a graph G with an integral-H1 involution tau (found by r75/rev/rev_check.positive) and every
moved orbit P = {x, tau x}:
  N0(P)    necessary for ANY condition on G alone that forces every card map of every hypomorph
           to keep P: take K = G.  N0(P) := every automorphism of every card G - w, w not in P,
           maps P onto P.
  PIN(P)   sufficient (round-14 Lemma PIN, set form): for w not in P and p in P, a card map at w
           sending p to z' gives x1 != z' with  G - z' - x1 ~ G - w - p,
           deg z' = deg p - [w~p] + b,  deg x1 - [x1~z'] = deg w - b   (b in {0,1}).
           viol_a(P) := number of (w, p) with such (z', x1), z' outside P + {w, tau w}.
  TAU(P)   the copy (z', x1) = (tau w, tau p) always passes the 2-card test.  It is excluded by
           degree unless deg w - deg p + [w~p] in {0,1}, and by walks unless p and tau w have
           the same walk numbers and closed-walk numbers in the card G - w (handoff, section 3).
           viol_t(P) := number of (w, p), w moved, where neither excludes it.
  Named(P) := viol_a = 0 and viol_t = 0.
  WM       r77 `deck_walk_move`: a card map at w sending p to z' forces the G-only identity
           WalkMove G w p z' :  2 R_pw N_w (N_z' - N_p) = N_w^2 (R_z'z' - R_pp) - (N_z' - N_p)^2 R_ww
           (R = (1 - tA)^-1, N_v = row sum).  Tested as an identity of rational functions at 3
           random points modulo 2^61 - 1 (a failure is exact; a pass is exact up to probability
           about 1e-15).  viol_w(P) := number of (w, p) with some z' outside P + {w, tau w} that
           passes PIN and WalkMove.  Named+(P) := viol_w = 0 and viol_t = 0.
  ROW      r77 class WalkMoveFree: some card t with no degree-changing walk move (reconstructible
           with no hypothesis, compiled in r77).  Printed for comparison with the column form.
  V1       pure walk form (the Lean candidate ColWalkFree): number of (w, p), w outside P, with
           some z' outside P + {w} such that WalkMove G w p z'.   V2: the same with the degree
           window deg z' - deg p + [w~p] in {0,1} added.
Usage (repository root): orbit_naming.py <r75/rev dir> [name ...]"""
import sys, itertools
sys.path.insert(0, sys.argv[1])
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from rev_check import positive, from_g6, half

KNOWN = {
    'CE12': 'KqIUVHqMSxHq', 'CE14': 'MuxpowM@sFWMwM[F?', 'hz48': 'S?bFFb~?F`}A{D{F]BW^wBv_NTg]do]ek',
    'TW4': 'PQYWOKB?~~~~roro}]^feKK{', 'K10': 'OQ`@Wys]FByUBK?rWFp`~', 'A': 'Q~~zx{^BwN_^?^?NoB}?^w@~oBw',
    'DS8': 'Urh^xfKNMB}NoU{v`}ny|o\\BMa}?`pyBGANxoFJ?', 'W2': 'R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO',
    'DT93': 'NrhP_FrNXbFzNo~C^`?', 'DTS148': 'NqK{QHylVw^`rLrp`wo',
}
CAP = 200000

def walks(A, verts, L):
    """walk numbers and closed-walk numbers of every vertex of the induced graph on verts."""
    idx = {v: i for i, v in enumerate(verts)}; m = len(verts)
    B = [[A[u][v] for v in verts] for u in verts]
    P = [[int(i == j) for j in range(m)] for i in range(m)]
    tot = {v: [] for v in verts}; clo = {v: [] for v in verts}
    for _ in range(L + 1):
        for v in verts:
            tot[v].append(sum(P[idx[v]])); clo[v].append(P[idx[v]][idx[v]])
        P = [[sum(P[i][k] * B[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
    return {v: (tuple(tot[v]), tuple(clo[v])) for v in verts}

MOD = (1 << 61) - 1
def resolvent(A, t):
    n = len(A)
    M = [[((1 if i == j else 0) - t * A[i][j]) % MOD for j in range(n)] + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c])
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], MOD - 2, MOD)
        M[c] = [x * inv % MOD for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % MOD for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]

def run(name, G):
    n = G.number_of_nodes()
    out, taus = positive(G, 'D')
    print(f'== {name}: n={n} m={G.number_of_edges()} positive(D)={out}')
    if not taus:
        print('   no integral-H1 involution; skipped'); return
    tau = taus[0]
    A = [[int(G.has_edge(i, j)) for j in range(n)] for i in range(n)]
    deg = [sum(r) for r in A]
    orbits = sorted({tuple(sorted((x, tau[x]))) for x in range(n) if tau[x] != x})
    # automorphisms of the cards
    card_aut = {}; capped = False
    for w in range(n):
        H = G.subgraph([v for v in range(n) if v != w])
        L = []
        for k, m in enumerate(GraphMatcher(H, H).isomorphisms_iter()):
            if k >= CAP: capped = True; break
            L.append(m)
        card_aut[w] = L
    sizes = sorted(len(card_aut[w]) for w in range(n))
    # 2-card isomorphism classes
    reps = []; cls = {}
    for a, b in itertools.combinations(range(n), 2):
        H = G.subgraph([v for v in range(n) if v not in (a, b)])
        key = (H.number_of_edges(), tuple(sorted(d for _, d in H.degree())))
        for i, (k2, H2) in enumerate(reps):
            if k2 == key and nx.is_isomorphic(H, H2):
                cls[(a, b)] = cls[(b, a)] = i; break
        else:
            reps.append((key, H)); cls[(a, b)] = cls[(b, a)] = len(reps) - 1
    cw = {w: walks(A, [v for v in range(n) if v != w], n) for w in range(n)}
    import random
    rnd = random.Random(80)
    RS = []
    for _ in range(3):
        R = resolvent(A, rnd.randrange(2, MOD - 1)); RS.append((R, [sum(r) % MOD for r in R]))
    def walkmove(w, p, z):
        return all((2 * R[p][w] * N[w] * (N[z] - N[p]) - N[w] * N[w] * (R[z][z] - R[p][p])
                    + (N[z] - N[p]) ** 2 * R[w][w]) % MOD == 0 for R, N in RS)
    res = []
    for P in orbits:
        n0 = all(set(m[p] for p in P) == set(P) for w in range(n) if w not in P for m in card_aut[w])
        va = vt = vw = v1 = v2 = 0
        for w in range(n):
            if w in P: continue
            for p in P:
                bad = False; badw = False
                for z in range(n):
                    if z in P or z == w or z == tau[w]: continue
                    for x1 in range(n):
                        if x1 == z or cls[(z, x1)] != cls[(w, p)]: continue
                        if any(deg[z] == deg[p] - A[w][p] + b and deg[x1] - A[x1][z] == deg[w] - b for b in (0, 1)):
                            bad = True
                            if walkmove(w, p, z): badw = True
                            break
                    if badw: break
                va += bad; vw += badw
                zs = [z for z in range(n) if z not in P and z != w and walkmove(w, p, z)]
                v1 += bool(zs); v2 += any((deg[z] - deg[p] + A[w][p]) in (0, 1) for z in zs)
                if tau[w] != w:
                    degopen = (deg[w] - deg[p] + A[w][p]) in (0, 1)
                    vt += degopen and cw[w][p] == cw[w][tau[w]]
        res.append((P, n0, va, vt, vw, v1, v2))
    print(f'   tau={tau}  moved orbits={len(orbits)}  fixed={sum(1 for x in range(n) if tau[x]==x)}'
          f'  |Aut(card)| sorted={sizes}{" (capped)" if capped else ""}  2-card classes={len(reps)} of {n*(n-1)//2} pairs')
    for P, n0, va, vt, vw, v1, v2 in res:
        print(f'   P={P} deg={deg[P[0]]}  N0={n0}  viol_a={va}/{2*(n-2)}  viol_t={vt}  viol_w={vw}  Named={va == 0 and vt == 0}  Named+={vw == 0 and vt == 0}  V1={v1}  V2={v2}')
    rowfree = [t for t in range(n) if not any(deg[y] != deg[w] and walkmove(t, w, y)
               for w in range(n) if w != t for y in range(n) if y != t and y != w)]
    print(f'   ROW (r77 WalkMoveFree, unconditional): vertices with no degree-changing walk move: {len(rowfree)} of {n}')
    print(f'   SUMMARY {name}: orbits {len(orbits)}, N0 holds at {sum(r[1] for r in res)}, Named at {sum(1 for r in res if r[2] == 0 and r[3] == 0)},'
          f' Named+ at {sum(1 for r in res if r[4] == 0 and r[3] == 0)},'
          f' V1=0 at {sum(1 for r in res if r[5] == 0)}, V2=0 at {sum(1 for r in res if r[6] == 0)},'
          f' min viol_a {min(r[2] for r in res)}, min viol_t {min(r[3] for r in res)}, min viol_w {min(r[4] for r in res)}')
    sys.stdout.flush()

if __name__ == '__main__':
    names = sys.argv[2:] or list(KNOWN) + ['half6']
    for nm in names:
        G = half(6) if nm == 'half6' else from_g6(KNOWN[nm])
        run(nm, G)
