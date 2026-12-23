#!/usr/bin/env python3
"""r44: two-parameter named family C_n^k − v (and Andrasfai(k) − v): which members satisfy
C0 and have an integral-H1 involution? Only these two conjuncts are evaluated here."""
import zoo
from eval_leaf import Gr, aut_group, c_C0, h1_involutions, h1_space


class Lite:
    def __init__(self, G):
        self.G = G
        self.n = G.n
        self.gens, self.order = aut_group(G.adj, [G.V])


hits = []
rows = 0
for n in range(7, 41):
    for k in range(2, (n - 1) // 2):
        S = zoo.circulant(n, range(1, k + 1), f'C{n}^{k}')
        G = S.minus([0], f'C{n}^{k} − v')
        ctx = Lite(G)
        c0 = c_C0(ctx)[0]
        rows += 1
        if not c0:
            continue
        taus, note = h1_involutions(ctx)
        if taus:
            hits.append((G.name, note))
        print(G.name, 'C0', c0, 'H1', None if taus is None else len(taus), note, flush=True)
for k in range(3, 14):
    A = zoo.andrasfai(k)
    G = A.minus([0], A.name + ' − v')
    ctx = Lite(G)
    print(G.name, 'C0', c_C0(ctx))
print('family members examined', rows, 'C0 and H1:', hits)
