#!/usr/bin/env python3
"""Round 88 MOSTBLIND: three consecutive blind pairs i - j - z; which TYPE TABLES are consistent?

A search over explicit designs (type tables), not over graphs.  Walk of the matching graph:
i - j - z - c_1 - ... - c_r - i, Q = {i j}, deg_M(j) = 2.  Three pinned card maps of order 3 inverted by tau:
phi (hole ti), psi (hole tj), chi (hole tz, for the twist moved to j z).  Each block gets one type per map:
  single pair B = {tB, B}:   F fixed | La+/La-/Lb+/Lb- line with mate Ba or Bb, cycle (tB B mate) or inverse
  triple B = {B_k, tB_k}:    F | S+/S- spread (B0 B1 B2)(tB0 tB1 tB2) | Ea+/Ea-/Eb+/Eb- three lines (tB0 B0 n0)(tB2 B1 n1)(tB1 B2 n2)
Forced: i: phi H, psi La+, chi L?;  j: phi La+, psi H, chi La+ or Lb+;  z: phi L?, psi F, chi H.
For each table the union-find system of bl.py decides consistency of the six prescribed card maps with the
walk matchings.  Consistent tables are printed; `draw` tries seeded colourings for H1.
usage: tri_types.py r [draw] [part k of m]"""
import sys, itertools, random
from mb import Design, h1_defect
r = int(sys.argv[1]) if len(sys.argv) > 1 else 2
draw = 'draw' in sys.argv
part = None; COUNT = "count" in sys.argv
if 'part' in sys.argv:
    q = sys.argv.index('part'); part = (int(sys.argv[q + 1]), int(sys.argv[q + 2]))
SING = ['F', 'La+', 'La-', 'Lb+', 'Lb-']
TRIP = ['F', 'S+', 'S-', 'Ea+', 'Ea-', 'Eb+', 'Eb-']
def cat(t): return 'F' if t == 'F' else ('S' if t[0] == 'S' else ('H' if t == 'H' else 'L'))
def cycles(B, kind, t):
    if t in ('F', 'H'): return []
    inv = t.endswith('-')
    if kind == 's':
        c = [(f't{B}', B, f'{B}{t[1]}')]
    elif t[0] == 'S':
        c = [(f'{B}0', f'{B}1', f'{B}2'), (f't{B}0', f't{B}1', f't{B}2')]
    else:
        s = t[1]
        c = [(f't{B}0', f'{B}0', f'{B}{s}0'), (f't{B}2', f'{B}1', f'{B}{s}1'), (f't{B}1', f'{B}2', f'{B}{s}2')]
    return [tuple(reversed(x)) for x in c] if inv else c
def build(conn, table):
    """conn: list of kinds 's'/'t' for connectors; table: dict block -> (tphi, tpsi, tchi)"""
    blocks = [('i', 's'), ('j', 's'), ('z', 's')] + [(f'c{k}', conn[k]) for k in range(len(conn))]
    pairs = []; fixed = []
    for B, kind in blocks:
        ts = table[B]
        if kind == 's':
            pairs.append((f't{B}', B))
            for s in 'ab':
                if any(t[:2] == 'L' + s for t in ts): fixed.append(f'{B}{s}')
        else:
            pairs += [(f'{B}{k}', f't{B}{(-k) % 3}') for k in range(3)]
            for s in 'ab':
                if any(t[:2] == 'E' + s for t in ts): fixed += [f'{B}{s}{k}' for k in range(3)]
    names = [v for p in pairs for v in p] + fixed
    D = Design(names, pairs, Q=[('i', 'j')])
    maps = []
    for mu in range(3):
        cyc = []
        for B, kind in blocks: cyc += cycles(B, kind, table[B][mu])
        maps.append(D.perm(cycles=cyc))
    phi, psi, chi = maps
    chiK = D.comp(chi, D.switch(['j']))
    for u, f in (('ti', phi), ('tj', psi), ('tz', chiK)):
        D.hole(u, f); D.hole(u[1:], D.conj(f))
    rep = lambda B, kind: B if kind == 's' else B + '0'
    seq = [rep(B, k) for B, k in blocks]
    for a, b in zip(seq, seq[1:] + seq[:1]): D.matching(a, b)
    for B, kind in blocks[3:]:                       # deg_M(j) = 2
        for v in ([B] if kind == 's' else [B + '0', B + '1', B + '2']):
            i, j = D.ix['j'], D.ix[v]; D.S.eq((i, j), (i, D.tau[j]))
    return D
def ok_pair(tA, tB, twisted_for):
    """per-map compatibility of adjacent blocks (types tA, tB triples)"""
    for mu in range(3):
        a, b = cat(tA[mu]), cat(tB[mu])
        if {a, b} == {'L', 'F'}: return False
        if 'H' in (a, b):
            o = b if a == 'H' else a
            if mu == twisted_for:
                if o != 'L': return False
            elif o == 'L': return False
    return True
count = 0; good = []
for conn in itertools.product('st', repeat=r):
    for ichi in ('La+', 'La-', 'Lb+', 'Lb-'):
        for jchi in ('La+', 'Lb+'):
            for zphi in ('La+', 'La-'):
                base = {'i': ('H', 'La+', ichi), 'j': ('La+', 'H', jchi), 'z': (zphi, 'F', 'H')}
                opts = [[t for t in itertools.product(SING if k == 's' else TRIP, repeat=3)] for k in conn]
                opts[0] = [t for t in opts[0] if cat(t[0]) != 'F' and cat(t[1]) != 'L' and cat(t[2]) != 'L']
                opts[-1] = [t for t in opts[-1] if cat(t[0]) != 'L' and cat(t[1]) != 'F' and cat(t[2]) != 'F']
                for choice in itertools.product(*opts):
                    table = dict(base); table.update({f'c{k}': choice[k] for k in range(r)})
                    seq = ['i', 'j', 'z'] + [f'c{k}' for k in range(r)]
                    good_adj = True
                    for q in range(len(seq)):
                        A, B = seq[q], seq[(q + 1) % len(seq)]
                        tw = {('i', 'j'): 0, ('j', 'z'): 2}.get((A, B))
                        # psi's twisted block is also i j
                        tA, tB = table[A], table[B]
                        for mu in range(3):
                            a, b = cat(tA[mu]), cat(tB[mu])
                            if {a, b} == {'L', 'F'}: good_adj = False
                            if 'H' in (a, b):
                                o = b if a == 'H' else a
                                twisted = ((A, B) == ('i', 'j') and mu in (0, 1)) or ((A, B) == ('j', 'z') and mu == 2)
                                if twisted and o != 'L': good_adj = False
                                if not twisted and o == 'L': good_adj = False
                        if not good_adj: break
                    if not good_adj: continue
                    # a connector fixed by all three maps next to moved blocks is covered by the rules; skip all-F walks
                    count += 1
                    if part and count % part[1] != part[0]: continue
                    if COUNT: continue
                    D = build(conn, table)
                    if D.S.ok: good.append((conn, table, D))
print(f'r = {r}: tables passing the adjacency rules: {count}; consistent systems: {len(good)}')
for conn, table, D in good:
    line = ' '.join(f"{B}:{'/'.join(table[B])}" for B in ['i', 'j', 'z'] + [f'c{k}' for k in range(r)])
    msg = ''
    if draw:
        best = None
        for seed in range(150):
            E = D.S.colour(random.Random(seed), fixed=D.fixed)
            if E is None: msg = ' forced edges inconsistent'; break
            adj = [[int(frozenset((x, y)) in E) for y in range(D.n)] for x in range(D.n)]
            d = h1_defect(D.n, D.tau, adj)
            if best is None or d < best[0]: best = (d, seed)
            if d == 0: break
        else: pass
        if not msg: msg = f' n={D.n} least H1 defect {best[0]} (seed {best[1]})'
    print('  CONSISTENT', ''.join(conn), line, msg)
