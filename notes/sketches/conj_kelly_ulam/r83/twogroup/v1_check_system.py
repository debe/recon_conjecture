# R83 V1: independent check of a card system printed by s1_sat_forest.py (reads its stdout).
# Separately written from the encoder: works on explicit permutations and edge sets only.
# Checks: every f[z] is a permutation preserving every level partition of the forest of complete
# binary trees given by DEPTHS (so all maps lie in the 2-group of the forest); sigma bijective;
# card condition off the hole; lists the defect pairs of every hole with their level.
import sys, ast, itertools
depths = [int(x) for x in sys.argv[1].split(',')]
G = K = None; f = {}
for line in sys.stdin:
    line = line.strip()
    if line.startswith('G0 ='): G = set(map(frozenset, ast.literal_eval(line[4:])))
    elif line.startswith('K0 ='): K = set(map(frozenset, ast.literal_eval(line[4:])))
    elif line.startswith('f['):
        z = int(line[2:line.index(']')]); f[z] = ast.literal_eval(line[line.index('=') + 1:].strip())
if G is None:
    print('no system in input'); sys.exit(0)
n = sum(2 ** k for k in depths)
# position of a leaf: (tree, index inside the tree)
pos = []
for t, k in enumerate(depths):
    pos += [(t, i) for i in range(2 ** k)]
def level(u, v):
    """0 = different trees; otherwise j >= 1 with u, v in one block of size 2^j but not 2^(j-1)"""
    (t, i), (t2, i2) = pos[u], pos[v]
    if t != t2: return 0
    j = 0
    while i != i2: i //= 2; i2 //= 2; j += 1
    return j
ok = True
for z, p in f.items():
    if sorted(p) != list(range(n)): ok = False; print('not a permutation', z)
    for u, v in itertools.combinations(range(n), 2):
        if level(u, v) != level(p[u], p[v]) or pos[u][0] != pos[p[u]][0]: ok = False; print('not a forest automorphism', z, u, v)
print('all maps are automorphisms of the forest', depths, ':', ok)
holes = sorted(f)
sig = [f[z][z] for z in holes]
print('holes', holes, 'sigma', sig, 'injective', len(set(sig)) == len(sig), 'onto the hole set', sorted(sig) == holes)
print('|E(G)| =', len(G), '|E(K)| =', len(K))
adm = True
for z in holes:
    p = f[z]
    for u, v in itertools.combinations(range(n), 2):
        if z in (u, v): continue
        if (frozenset((u, v)) in G) != (frozenset((p[u], p[v])) in K): adm = False
print('card condition off every hole:', adm)
ndef = 0
for z in holes:
    p = f[z]
    d = [(u, level(z, u), int(frozenset((z, u)) in G)) for u in range(n) if u != z and
         (frozenset((z, u)) in G) != (frozenset((p[z], p[u])) in K)]
    ndef += bool(d)
    print('hole %2d -> %2d  defect pairs (u, level, G(z,u)): %s' % (z, p[z], d))
print('holes with a defect:', ndef, 'of', len(holes))
