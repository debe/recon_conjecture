#!/usr/bin/env python3
"""Round 84 MARKING, task C: a two-pair construction (kappa-mechanism of W3 used twice).

Vertices (22): a u | b v | X1 = c_k z_k w_k | X2 = c'_k z'_k w'_k  (k in Z_3).
tau: a<->u, b<->v, c_k<->c_{-k}, z_k<->w_{-k} (same primed).
kappa = shift on X1 (identity elsewhere), kappa' = shift on X2.
Forced part:  a ~ c0 c1,  u ~ c0 c2,  b ~ Z,  v ~ W,  c_{k+1} ~ z_k,  c_k ~ w_{k+1}   (and primed, a <-> b).
Then for Q = {block (a-pair, c-pair)}:  kappa^-1 + id : G - u -> K - u,  and with Q' = {block (b-pair, c'-pair)},
Q + Q' is a cut of M, so K - v ~ G - v through kappa'.  M has the cycle  a - c - p0 - b - c' - p0' - a, odd for Q.
Free part: tau/kappa/kappa'-invariant decorations, chosen by a seeded random draw until H1 holds.
This is ONE explicit graph (a design), not an enumeration; nothing here is a result."""
import random, sys, itertools
import networkx as nx
from mlib import TG, substitute
import frame_witness as fw

names = ['a', 'u', 'b', 'v'] + [f'{o}{k}' for o in 'czw' for k in range(3)] + [f"{o}{k}'" for o in 'czw' for k in range(3)]
ix = {x: i for i, x in enumerate(names)}
def V(o, k, h): return ix[f"{o}{k % 3}" + ("'" if h else '')]

def build(par):
    E = set()
    def add(p, q):
        if p != q: E.add(frozenset((p, q)))
    a, u, b, v = 0, 1, 2, 3
    for h, (p, q, p2, q2) in enumerate(((a, u, b, v), (b, v, a, u))):
        # half h: (p, q) is the pair twisted at C^h; (p2, q2) is matched with Z^h/W^h
        add(p, V('c', 0, h)); add(p, V('c', 1, h)); add(q, V('c', 0, h)); add(q, V('c', 2, h))
        for k in range(3):
            add(p2, V('z', k, h)); add(q2, V('w', k, h))
            add(V('c', k + 1, h), V('z', k, h)); add(V('c', k, h), V('w', k + 1, h))
            if par[f'tC{h}']: add(V('c', k, h), V('c', k + 1, h))
            if par[f'tZ{h}']: add(V('z', k, h), V('z', k + 1, h)); add(V('w', k, h), V('w', k + 1, h))
            for d in par[f'ZW{h}']: add(V('z', k, h), V('w', k + d, h))
            if par[f'pZ{h}']: add(p, V('z', k, h)); add(p, V('w', k, h)); add(q, V('z', k, h)); add(q, V('w', k, h))
            if par[f'p2C{h}']: add(p2, V('c', k, h)); add(q2, V('c', k, h))
    for k in range(3):
        for l in range(3):
            if par['cc']: add(V('c', k, 0), V('c', l, 1))
            if par['cz']:
                add(V('c', k, 0), V('z', l, 1)); add(V('c', k, 0), V('w', l, 1))
            if par['zc']:
                add(V('z', k, 0), V('c', l, 1)); add(V('w', k, 0), V('c', l, 1))
            if par['zz']:
                for o in 'zw':
                    for o2 in 'zw':
                        add(V(o, k, 0), V(o2, l, 1))
    if par['au']: add(a, u)
    if par['bv']: add(b, v)
    if par['ab']:
        add(a, b); add(a, v); add(u, b); add(u, v)
    tau = list(range(22)); tau[0], tau[1], tau[2], tau[3] = 1, 0, 3, 2
    for h in (0, 1):
        for k in range(3):
            tau[V('c', k, h)] = V('c', -k, h); tau[V('z', k, h)] = V('w', -k, h); tau[V('w', k, h)] = V('z', -k, h)
    return TG(22, [tuple(e) for e in E], tau, names)

def draw(rng):
    par = {}
    for h in (0, 1):
        par[f'tC{h}'] = rng.random() < .5; par[f'tZ{h}'] = rng.random() < .5
        par[f'ZW{h}'] = [d for d in range(3) if rng.random() < .5]
        par[f'pZ{h}'] = rng.random() < .5; par[f'p2C{h}'] = rng.random() < .5
    for key in ('cc', 'cz', 'zc', 'zz', 'au', 'bv', 'ab'):
        par[key] = rng.random() < .5
    return par

if __name__ == '__main__':
    rng = random.Random(84)
    for trial in range(2000):
        par = draw(rng)
        T = build(par)
        rk, orb = T.h1()
        if rk != orb:
            continue
        Q = [tuple(sorted((T.rep[0], T.rep[V('c', 1, 0)])))]
        if T.is_cut(Q) or T.iso(Q):
            continue
        print('trial', trial, 'parameters', par)
        print(f"n={T.n} edges={len(T.E)} orbits={orb} rank={rk} H1=True metric={T.metric()}")
        print('graph6:', nx.to_graph6_bytes(T.graph(), header=False).decode().strip())
        print('tau:', T.tau)
        print('E(MG):', [(names[i], names[j]) for i, j in T.medges])
        print('Q =', [(names[i], names[j]) for i, j in Q], ' cut:', T.is_cut(Q), ' K iso G:', T.iso(Q))
        bl = T.blind(Q)
        print('blind holes:', [names[x] for x in bl])
        for x in bl:
            maps = T.card_maps(Q, x, limit=50)
            print(f"  hole {names[x]}: {len(maps)} card map(s); orbitwise {sum(T.orbitwise(m) for m in maps)};"
                  f" widow fixed {sum(m[T.tau[x]] == T.tau[x] for m in maps)}; torn pairs of the first: {[names[r] for r in T.torn(maps[0], x)]}")
        degs = [T.deg(v) for v in range(T.n)]
        print('degree window [2, n-3]:', min(degs) >= 2 and max(degs) <= T.n - 3, (min(degs), max(degs)))
        if not (T.metric()[2] == 2 and T.metric()[3] == 2):
            Ts = substitute(T, fw.FRAME_M, fw.FRAME_E, range(fw.FRAME_K))
            rk2, orb2 = Ts.h1()
            print(f"frame substitution: n={Ts.n} H1={rk2 == orb2} metric={Ts.metric()} blind holes: {[Ts.names[x] for x in Ts.blind(Q)]}")
        break
    else:
        print('no parameter choice with H1 and a non-isomorphic twist in 2000 draws')
