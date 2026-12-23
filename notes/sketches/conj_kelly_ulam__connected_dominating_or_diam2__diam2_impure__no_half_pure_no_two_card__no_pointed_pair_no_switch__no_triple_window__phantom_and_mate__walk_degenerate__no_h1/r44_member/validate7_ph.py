#!/usr/bin/env python3
"""r44: literal PH (all 2^21 graphs K on 7 vertices, in parallel chunks) against c_PH on
7-vertex named graphs, including one where c_PH meets a non-empty candidate list."""
import sys, time, multiprocessing as mp
import eval_leaf as E
import literal as Lt
import zoo

GRAPHS = {}


def build():
    A = zoo.andrasfai(3)
    GRAPHS['Andrasfai(3) − v'] = A.minus([0], 'Andrasfai(3) − v')
    GRAPHS['C7'] = zoo.cycle(7)
    GRAPHS['co-C7'] = zoo.cycle(7).complement('co-C7')
    GRAPHS['P7'] = E.Gr(7, [(i, i + 1) for i in range(6)], 'P7')
    GRAPHS['Moser spindle'] = E.Gr(7, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)], 'Moser spindle')


def chunk(args):
    name, lo, hi = args
    build()
    G = GRAPHS[name]
    return Lt.lit_PH_Ks(Lt.L(G.n, G.edges()), range(lo, hi))


if __name__ == '__main__':
    build()
    N = 1 << 21
    step = N // 56
    with mp.Pool(14) as pool:
        for name, G in GRAPHS.items():
            t = time.time()
            fast = E.c_PH(E.Ctx(G))
            Ks = []
            for part in pool.imap_unordered(chunk, [(name, lo, min(N, lo + step)) for lo in range(0, N, step)]):
                Ks.extend(part)
            lit = Lt.lit_PH(Lt.L(G.n, G.edges()), Ks)
            print(f'{name}: literal in_class={lit} (non-isomorphic K passing H1: {len(Ks)}); fast={fast}; '
                  f'{"AGREE" if lit == fast[0] else "MISMATCH"} ({time.time() - t:.0f}s)', flush=True)
