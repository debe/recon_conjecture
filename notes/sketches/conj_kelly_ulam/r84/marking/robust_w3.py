#!/usr/bin/env python3
"""Round 84 MARKING: the hole-robust partition T^x (marking_survives C1.5) on the D2H1 graph W3 at its
blind pair hole u, and on G9* at f.  One explicit graph each; nothing here is a result."""
import os, io, contextlib, runpy
from mlib import TG, substitute
import frame_witness as fw

def robust(T, x):
    t = T.tau
    orbs = []
    for v in range(T.n):
        if v == x:
            continue
        if t[v] == x:
            orbs.append((v,))            # the widow
        elif v <= t[v]:
            orbs.append(tuple(sorted({v, t[v]})))
    cls = {o: 0 for o in orbs}
    while True:
        ncls = len(set(cls.values()))
        def m(u):
            cnt = [0] * ncls
            for o in orbs:
                for w in o:
                    if T.adj(u, w):
                        cnt[cls[o]] += 1
            return tuple(cnt)
        mv = {o: {m(u) for u in o} for o in orbs}
        new = {}; nid = 0
        for c in sorted(set(cls.values())):
            members = [o for o in orbs if cls[o] == c]
            comp = {o: None for o in members}
            for o in members:
                if comp[o] is not None:
                    continue
                comp[o] = nid; st = [o]
                while st:
                    a = st.pop()
                    for b in members:
                        if comp[b] is None and mv[a] & mv[b]:
                            comp[b] = nid; st.append(b)
                nid += 1
            new.update(comp)
        if len(set(new.values())) == ncls:
            return new
        cls = new

def show(name, T, x, maps):
    cls = robust(T, x)
    groups = {}
    for o, c in cls.items():
        groups.setdefault(c, []).append('{' + ','.join(T.names[v] for v in o) + '}')
    print(f"{name}: hole {T.names[x]}; classes of T^x:", sorted(groups.values()))
    def key(v):
        return (v,) if T.tau[v] == x else tuple(sorted({v, T.tau[v]}))
    for g in maps:
        ok = all(cls[key(v)] == cls[key(g[v])] for v in g)
        print("   card map preserves the classes:", ok, "; torn pairs:", [T.names[r] for r in T.torn(g, x)])

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, '..', '..', '..',
    'conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r',
    'r57', 'cardsign', 'witness_w3.py')
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(R)
    T9, Q9 = fw.g9()
names = ['a', 'u', 'c0', 'c1', 'c2', 'x0', 'y0', 'x1', 'y2', 'x2', 'y1']
W3 = TG(11, [tuple(e) for e in g['E']], [g['tau'][v] for v in range(11)], names)
Q = [tuple(sorted(e)) for e in g['Q']]
show('W3 (D2H1, n=11)', W3, 1, W3.card_maps(Q, 1))
S9 = substitute(T9, fw.FRAME_M, fw.FRAME_E, range(fw.FRAME_K))
show('G9* (D2H1, n=17)', S9, 8, S9.card_maps(Q9, 8))
