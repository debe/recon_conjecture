# Hypergraph side of the sanity test.  Named objects only: Kocay's 3-uniform pair X^3, Y^3 on
# 9 vertices, as restated in Cooper-Okur arXiv:2312.16152, Defs 9-13 (n = 3):
#   vertices 0 (apex) and 1..8 (indices mod 8, representatives 1..8);
#   Gamma = {i-1,i,i+1} (i=1..8) + {i-3,i,i+3} (i=1..8) + {i,i+2,i+4} (i=1..4);
#   X = Gamma + {0,a,b}: a,b in classes (1,2) or (3,0) mod 4;  Y: classes (1,0) or (2,3) mod 4.
# A 3-graph is handled through its incidence graph (vertices and edges as nodes), so that the
# coloured-isomorphism code of cstruct.py applies.
from cstruct import *

def m8(i):
    return (i - 1) % 8 + 1

def gamma():
    E = set()
    for i in range(1, 9):
        E.add(frozenset((m8(i - 1), i, m8(i + 1))))
        E.add(frozenset((m8(i - 3), i, m8(i + 3))))
    for i in range(1, 5):
        E.add(frozenset((i, m8(i + 2), m8(i + 4))))
    return E

def link(pairs):
    cls = lambda r: [j for j in range(1, 9) if j % 4 == r]
    return {frozenset((0, a, b)) for (r, s) in pairs for a in cls(r) for b in cls(s)}

def incidence(V, E, vcol):
    V = sorted(V); E = sorted(E, key=sorted)
    n = len(V) + len(E)
    pos = {v: i for i, v in enumerate(V)}
    M = [[0] * n for _ in range(n)]
    for k, e in enumerate(E):
        for v in e:
            M[pos[v]][len(V) + k] = M[len(V) + k][pos[v]] = 1
    return M, [('v', vcol.get(v, 0)) for v in V] + [('e', len(e)) for e in E]

def hcard(V, E, z):
    return [v for v in V if v != z], {e for e in E if z not in e}

def common(V, E1, E2, col1, col2, only=None):
    zs = [z for z in V if only is None or z in only]
    d2 = [incidence(*hcard(V, E2, z), col2) for z in zs]
    used = [False] * len(zs); c = 0
    for z in zs:
        a = incidence(*hcard(V, E1, z), col1)
        for k in range(len(zs)):
            if not used[k] and iso(a, d2[k]):
                used[k] = True; c += 1; break
    return c

V = list(range(9))
G = gamma()
X = G | link([(1, 2), (3, 0)])
Y = G | link([(1, 0), (2, 3)])
print('edges: Gamma', len(G), ' X', len(X), ' Y', len(Y))
print('X iso Y:', iso(incidence(V, X, {}), incidence(V, Y, {})),
      '; common cards (plain 3-graphs):', common(V, X, Y, {}, {}), 'of 9')
ap = {0: 'apex'}
print('with the apex marked: X iso Y:', iso(incidence(V, X, ap), incidence(V, Y, ap)),
      '; common cards at the 8 non-apex vertices:', common(V, X, Y, ap, ap, only=set(range(1, 9))), 'of 8')
print('|Aut Gamma| =', count_isos(incidence(V[1:], G, {}), incidence(V[1:], G, {}), 100000),
      '; |Aut X| =', count_isos(incidence(V, X, {}), incidence(V, X, {}), 100000))
# vertex 2-colourings of Gamma (the literal analogue of CS): residue classes mod 2 and mod 4
W = V[1:]
for mod in (2, 4):
    for a in range(mod):
        for c in range(a + 1, mod):
            A = {v for v in W if v % mod == a}; C = {v for v in W if v % mod == c}
            c1 = {v: (v in A, v in C) for v in W}; c2 = {v: (v in C, v in A) for v in W}
            cc = common(W, G, G, c1, c2)
            ach = iso(incidence(W, G, c1), incidence(W, G, c2))
            print(f'(Gamma; class {a}, class {c} mod {mod}): common coloured cards {cc}/8, achiral {ach}')

# unions of residue classes mod 4 as colour classes, on Gamma (8 vertices) and on X (9 vertices)
import itertools
subsets = [frozenset(s) for r in (1, 2) for s in itertools.combinations(range(4), r)]
for name, VV, EE in (('Gamma', W, G), ('X', V, X)):
    flagged = []
    rows = []
    for Ar, Cr in itertools.combinations(subsets, 2):
        if len(Ar) != len(Cr):
            continue
        A = {v for v in W if v % 4 in Ar}; C = {v for v in W if v % 4 in Cr}
        c1 = {v: (v in A, v in C) for v in VV}; c2 = {v: (v in C, v in A) for v in VV}
        cc = common(VV, EE, EE, c1, c2)
        ach = iso(incidence(VV, EE, c1), incidence(VV, EE, c2))
        rows.append((sorted(Ar), sorted(Cr), cc, ach))
        if cc == len(VV) and not ach:
            flagged.append((sorted(Ar), sorted(Cr)))
    print(name, ': (A residues, C residues, common cards, achiral):')
    for r in rows:
        print('   ', r)
    print(name, 'Kelly-achiral and not achiral:', flagged)
