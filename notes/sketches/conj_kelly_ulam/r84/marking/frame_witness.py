#!/usr/bin/env python3
"""Round 84 MARKING, task A: G9 and G11 (marking_survives C1.4, C2.5) and their frame substitutions.
Explicit graphs only.  Nothing here is a result about the conjecture."""
from mlib import TG, substitute

FRAME_M, FRAME_K = 8, 4
FRAME_E = [(0, 1), (0, 3), (0, 4), (0, 6), (0, 7), (1, 4), (2, 3), (2, 5), (2, 6), (2, 7), (3, 7), (4, 5), (4, 7), (6, 7)]

def g9():
    names = ['a', "a'", 'b', "b'", 'r', "r'", 's', "s'", 'f']
    ix = {x: i for i, x in enumerate(names)}
    E = ["a b", "a' b'", "a r", "a' r'", "r b", "r' b'", "s b", "s' b'", "a s'", "a' s",
         "r s", "r s'", "r' s", "r' s'", "r r'", "s s'", "b b'", "f r", "f r'"]
    tau = [1, 0, 3, 2, 5, 4, 7, 6, 8]
    return TG(9, [tuple(ix[x] for x in e.split()) for e in E], tau, names), [(ix['a'], ix['b'])]

def g11():
    names = ['a', "a'", 'b', "b'", 'r', "r'", 's', "s'", 'c', "c'", 'e']
    ix = {x: i for i, x in enumerate(names)}
    E = ["a b", "a' b'", "a r", "a' r'", "r b", "r' b'", "s b", "s' b'", "a s'", "a' s",
         "r s", "r s'", "r' s", "r' s'", "c r", "c r'", "c' r", "c' r'", "r r'", "s s'", "b b'", "c c'",
         "e s", "e s'"]
    tau = [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10]
    return TG(11, [tuple(ix[x] for x in e.split()) for e in E], tau, names), [(ix['a'], ix['b'])]

def report(name, T, Q):
    rk, orb = T.h1()
    degs = [T.deg(v) for v in range(T.n)]
    print(f"== {name}: n={T.n} edges={len(T.E)} orbits={orb} rank(walks,deg classes)={rk} H1={rk == orb}")
    print(f"   (G conn, Gc conn, diam G, diam Gc) = {T.metric()}  min deg {min(degs)} max deg {max(degs)}")
    print(f"   E(MG) = {[(T.names[i], T.names[j]) for i, j in T.medges]}  Q = {[(T.names[i], T.names[j]) for i, j in Q]}"
          f"  Q cut: {T.is_cut(Q)}  K iso G: {T.iso(Q)}")
    bl = T.blind(Q)
    print(f"   holes x with K - x iso G - x: {[T.names[x] for x in bl]}")
    Mdeg = {r: 0 for r in T.reps}
    for i, j in T.medges:
        Mdeg[i] += 1; Mdeg[j] += 1
    for x in bl:
        maps = T.card_maps(Q, x)
        kind = 'fixed' if T.tau[x] == x else f"pair, deg_M = {Mdeg[T.rep[x]]}"
        print(f"   hole {T.names[x]} ({kind}): {len(maps)} card maps; orbitwise: {sum(T.orbitwise(g) for g in maps)};"
              f" tearing a pair off the hole pair: {sum(bool(T.torn(g, x)) for g in maps)};"
              f" widow fixed: {sum(1 for g in maps if T.tau[x] == x or g[T.tau[x]] == T.tau[x])}")

if __name__ == '__main__':
    for nm, (T, Q) in (('G9', g9()), ('G11', g11())):
        report(nm, T, Q)
        Ts = substitute(T, FRAME_M, FRAME_E, range(FRAME_K))
        degs = [Ts.deg(v) for v in range(Ts.n)]
        fr = degs[T.n:]
        print(f"   frame degrees in G*: {fr}; distinct: {len(set(fr)) == len(fr)}; disjoint from G-vertex degrees: {not set(fr) & set(degs[:T.n])}")
        report(nm + '* (frame m=8, k=4)', Ts, Q)
