#!/usr/bin/env python3
"""Find words theta in the card maps with theta(G) = a tau-twist of G (swap form) in a feasible system."""
import sys, random, itertools
from bl import System, parse_sys
rng = random.Random(85)
lines = [l for l in open(sys.argv[1]) if l.startswith('SYS')]
idx = int(sys.argv[2])
n, I, F, tau, holes = parse_sys(lines[idx])
S = System(n, tau, Q=[(0, 2)])
for u, f in holes: S.hole(u, f)
for i in range(3): S.matching(2 * i, 2 * ((i + 1) % 3))
E = S.colour(rng)
adj = lambda x, y: frozenset((x, y)) in E
rep = S.rep
gens = {'f': holes[0][1], 'g': holes[1][1], 't': tau}
inv = lambda p: [p.index(v) for v in range(n)]
gens['F'] = inv(gens['f']); gens['G'] = inv(gens['g'])
def comp(word):
    p = list(range(n))
    for ch in reversed(word):      # rightmost acts first
        p = [gens[ch][p[v]] for v in range(n)]   # wrong order guard below
    return p
def apply_word(word):
    p = list(range(n))
    for ch in reversed(word):
        g = gens[ch]; p = [g[p[v]] for v in range(n)]
    return p
def twist_of(theta):
    """is theta(G) a swap-twist of G?  returns the set of twisted blocks or None"""
    ti = inv(theta); Q = set()
    for x, y in itertools.combinations(range(n), 2):
        img = adj(ti[x], ti[y])            # theta(G).Adj(x,y)
        if img == adj(x, y): continue
        if rep[x] == rep[y] or tau[x] == x or tau[y] == y: return None
        if img != adj(x, tau[y]): return None
        Q.add(frozenset((rep[x], rep[y])))
    # consistency: twisted blocks must be swapped everywhere
    for b in Q:
        i, j = tuple(b)
        for x in (i, tau[i]):
            for y in (j, tau[j]):
                if adj(ti[x], ti[y]) != adj(x, tau[y]): return None
    return Q
print('system', idx, 'n', n, 'holes', [(u, [c for c in []]) for u, f in holes])
found = {}
for L in range(1, 8):
    for word in itertools.product('fgFGt', repeat=L):
        word = ''.join(word)
        if any(a + b in ('fF', 'Ff', 'gG', 'Gg', 'tt') for a, b in zip(word, word[1:])): continue
        th = apply_word(word)
        if all(th[v] in (v, tau[v]) for v in range(n)): continue
        key = tuple(th)
        if key in found: continue
        Q = twist_of(th)
        if Q is not None:
            found[key] = word
            mv = {v: th[v] for v in range(n) if th[v] not in (v, tau[v])}
            print(f"word {word}: theta(G) = G^Q, Q = {sorted(tuple(sorted(b)) for b in Q)}; moved off orbit: {mv}")
    if len(found) >= 6: break
