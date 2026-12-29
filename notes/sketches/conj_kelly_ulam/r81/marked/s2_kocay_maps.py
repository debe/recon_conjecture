# S2. Kocay's 9-vertex pair X^3, Y^3 (as rebuilt in round 36 from Cooper-Okur arXiv:2312.16152,
# Defs 9-13): the card maps themselves, and the defect of each extended card map.
#   Gamma on Z/8 (labels 1..8): {i-1,i,i+1}, {i-3,i,i+3} (i = 1..8), {i,i+2,i+4} (i = 1..4)
#   link L0: classes mod 4 joined (1,2),(3,0);  L1: (1,0),(2,3).  X = Gamma + apex*L0, Y = Gamma + apex*L1.
# For each hole z: all bijections g of Z/8 with g(Gamma - z) = Gamma - g(z) and g(L0 - z) = L1 - g(z).
import itertools
def m8(i): return (i - 1) % 8 + 1
G = set()
for i in range(1, 9):
    G.add(frozenset((m8(i - 1), i, m8(i + 1)))); G.add(frozenset((m8(i - 3), i, m8(i + 3))))
for i in range(1, 5):
    G.add(frozenset((i, m8(i + 2), m8(i + 4))))
def link(pairs):
    cls = lambda r: [j for j in range(1, 9) if j % 4 == r]
    return {frozenset((a, b)) for (r, s) in pairs for a in cls(r) for b in cls(s)}
L0, L1 = link([(1, 2), (3, 0)]), link([(1, 0), (2, 3)])
V = list(range(1, 9))
print('Gamma triples invariant under i -> i+1:', sorted(sorted(e) for e in G if frozenset(m8(v + 1) for v in e) in G).__len__(), 'of', len(G))
print('non-invariant part:', sorted(sorted(e) for e in G if frozenset(m8(v + 1) for v in e) not in G or frozenset(m8(v - 1) for v in e) not in G))
def cyc(g):
    seen, out = set(), []
    for v in V:
        if v not in seen:
            c = [v]; seen.add(v); w = g[v]
            while w != v:
                c.append(w); seen.add(w); w = g[w]
            out.append(tuple(c))
    return out
auts = [dict(zip(V, q)) for q in itertools.permutations(V)
        if all(frozenset(q[v - 1] for v in e) in G for e in G)]
print('|Aut Gamma| =', len(auts), [cyc(a) for a in auts])
print('Aut Gamma maps L0 to L1:', [all(frozenset(a[v] for v in e) in L1 for e in L0) for a in auts])
for z in V:
    found = []
    for q in itertools.permutations(V):
        g = dict(zip(V, q)); w = g[z]
        if not all((frozenset(g[v] for v in e) in G) for e in G if z not in e):
            continue
        if sum(1 for e in G if z not in e) != sum(1 for e in G if w not in e):
            continue
        if not all((frozenset(g[v] for v in e) in L1) for e in L0 if z not in e):
            continue
        if sum(1 for e in L0 if z not in e) != sum(1 for e in L1 if w not in e):
            continue
        found.append(g)
    for g in found:
        badG = [sorted(e) for e in G if z in e and frozenset(g[v] for v in e) not in G]
        missG = [sorted(e) for e in G if g[z] in e and frozenset({k for k in V if g[k] in e}) not in G]
        badL = [sorted(e) for e in L0 if z in e and frozenset(g[v] for v in e) not in L1]
        print(f'hole {z} -> {g[z]}: cycles {cyc(g)}; Gamma triples at the hole sent to non-triples: {badG}; '
              f'triples at the image not hit: {missG}; link pairs at the hole sent wrong: {badL}')
