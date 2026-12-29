# R83 TWOGROUP, script S1.  SAT encoding of "an alive card system inside the automorphism
# group of a forest of complete binary trees".
#
#   usage: s1_sat_forest.py DEPTHS [options]
#     DEPTHS    comma list of tree depths, e.g. 3  or  3,1  or 4   (a tree of depth k has 2^k leaves)
#     --nobij   drop bijectivity of sigma (kill test of the encoder: 8 leaves must become SAT)
#     --nonorm  do not use the normal form f_{z0} = id (K gets its own variables everywhere)
#     --cube B  fix the top portrait bits of the holes 1..len(B) of tree 0 to the bits of B (cube split)
#     --deg     add the (implied) Kelly degree equalities per invariant pair set, as counters
#     --graphs c  c graphs at once (an edge colouring with up to 2^c colours); defect in at least one
#     --holes t   partial deck: only the leaves of tree t are holes (sigma bijective on them)
#     --pin     add the (implied) pinned-pair lemma as clauses
#     --xdeg    add the (implied) cross-degree lemma for every tree of the forest
#     --ea      restrict to the elementary abelian group (translations on every tree)
#     --dimacs F   only write the CNF to F
#     --tournament positive control: the same question for tournaments (Stockmeyer: k,0 must be SAT)
#
# Variables: G_uv (all pairs), K_uv (star of z0 only in normal form), portrait bits p[z][node],
# defect selectors.  The group is the full forest group, which contains a conjugate of every
# 2-group on the same number of points whose orbit sizes fit the trees (Sylow when the depths
# are distinct).  UNSAT = no alive system for any pair of graphs on these leaves in this group.
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.formula import CNF

args = sys.argv[1:]
depths = [int(x) for x in args[0].split(',')]
nobij = '--nobij' in args
nonorm = '--nonorm' in args
cube = args[args.index('--cube') + 1] if '--cube' in args else ''
dimacs = args[args.index('--dimacs') + 1] if '--dimacs' in args else None

# leaves and nodes
leaves = []            # (tree, bits tuple)
for t, k in enumerate(depths):
    for bits in itertools.product((0, 1), repeat=k):
        leaves.append((t, bits))
n = len(leaves)
lid = {l: i for i, l in enumerate(leaves)}
nodes = []             # (tree, prefix tuple) with len(prefix) < depth
for t, k in enumerate(depths):
    for d in range(k):
        for bits in itertools.product((0, 1), repeat=d):
            nodes.append((t, bits))
nid = {x: i for i, x in enumerate(nodes)}

nv = 0
def new():
    global nv
    nv += 1
    return nv

holes_tree = int(args[args.index('--holes') + 1]) if '--holes' in args else None   # partial deck
HOLES = [z for z in range(n) if holes_tree is None or leaves[z][0] == holes_tree]
z0 = HOLES[0]
ncol = int(args[args.index('--graphs') + 1]) if '--graphs' in args else 1   # several graphs at once
GvL = []; KvL = []
for _c in range(ncol):
    Gv = {}
    for u in range(n):
        for v in range(u + 1, n):
            Gv[(u, v)] = new()
    Kv = {}
    for u in range(n):
        for v in range(u + 1, n):
            if nonorm or u == z0 or v == z0:
                Kv[(u, v)] = new()
            else:
                Kv[(u, v)] = Gv[(u, v)]
    GvL.append(Gv); KvL.append(Kv)
col = 0
tour = '--tournament' in args      # control: arcs instead of edges (G_uv means u -> v for u < v)
def gv(u, v): return GvL[col][(min(u, v), max(u, v))] * (-1 if tour and u > v else 1)
def kv(u, v): return KvL[col][(min(u, v), max(u, v))] * (-1 if tour and u > v else 1)
pv = [[new() for _ in nodes] for _ in range(n)]     # pv[z][node]

cnf = CNF()
add = cnf.append

def path(u):
    t, bits = leaves[u]
    return [nid[(t, bits[:d])] for d in range(len(bits))]

def images(us):
    """all consistent images of the leaves in us: yields (list of images, list of (node, bit))"""
    nds = []
    for u in us:
        for x in path(u):
            if x not in nds:
                nds.append(x)
    for vals in itertools.product((0, 1), repeat=len(nds)):
        val = dict(zip(nds, vals))
        ims = []
        for u in us:
            t, bits = leaves[u]
            ims.append(lid[(t, tuple(b ^ val[nid[(t, bits[:d])]] for d, b in enumerate(bits)))])
        yield ims, list(val.items())

def neg_lits(z, assign):
    """clause part: NOT (portrait of z agrees with assign)"""
    return [(-pv[z][x] if b else pv[z][x]) for x, b in assign]

# --ea: elementary abelian subgroup: the portrait bit depends only on the tree and the depth,
# so every map is a translation x -> x + t on each tree (the group (Z/2)^k, regular on each tree)
if '--ea' in args:
    for z in range(n):
        for (t, pre), x in nid.items():
            x0 = nid[(t, (0,) * len(pre))]
            if x != x0:
                add([-pv[z][x], pv[z][x0]]); add([pv[z][x], -pv[z][x0]])

# normal form
if not nonorm:
    for x in range(len(nodes)):
        add([-pv[z0][x]])

# card map conditions
for z in HOLES:
    if z == z0 and not nonorm:
        continue
    for u in range(n):
        for v in range(u + 1, n):
            if u == z or v == z:
                continue
            for (y, y2), assign in images([u, v]):
                c = neg_lits(z, assign)
                for col in range(ncol):
                    a, b = gv(u, v), kv(y, y2)
                    if a == b:
                        continue
                    add(c + [-a, b]); add(c + [a, -b])

# defects.  D[z] -> the hole z has a defect (in at least one of the graphs).
#   default: D[z] for every hole;  --defects t: only for the holes of tree t;
#   --mindef m: at least m holes with D[z];  --defset a,b,c: exactly these holes are required
Dv = {}
for z in HOLES:
    sel = []
    for col in range(ncol):
        for u in range(n):
            if u == z:
                continue
            d = new(); sel.append(d)
            if z == z0 and not nonorm:
                a, b = gv(z, u), kv(z, u)
                add([-d, a, b]); add([-d, -a, -b])
            else:
                for (y, y2), assign in images([z, u]):
                    c = neg_lits(z, assign)
                    a, b = gv(z, u), kv(y, y2)
                    if a == b:
                        add(c + [-d])
                    else:
                        add(c + [-d, a, b]); add(c + [-d, -a, -b])
    Dv[z] = new()
    add([-Dv[z]] + sel)
col = 0
if '--defects' in args:
    dt = int(args[args.index('--defects') + 1])
    for z in HOLES:
        if leaves[z][0] == dt:
            add([Dv[z]])
elif '--defset' in args:
    for z in args[args.index('--defset') + 1].split(','):
        add([Dv[int(z)]])
elif '--mindef' in args:
    m_ = int(args[args.index('--mindef') + 1])
    from pysat.card import CardEnc, EncType
    ce = CardEnc.atleast(lits=[Dv[z] for z in HOLES], bound=m_, top_id=nv, encoding=EncType.seqcounter)
    nv = max(nv, ce.nv)
    for cl in ce.clauses:
        add(cl)
else:
    for z in HOLES:
        add([Dv[z]])

# sigma injective
if not nobij:
    for z in HOLES:
        for w in HOLES:
            if w <= z or leaves[z][0] != leaves[w][0]:
                continue
            az = list(images([z])); aw = list(images([w]))
            for (yz,), asz in az:
                for (yw,), asw in aw:
                    if yz == yw:
                        add(neg_lits(z, asz) + neg_lits(w, asw))

# redundant Kelly constraints (--deg): for every invariant set of pairs (a level of one tree, or
# all pairs between two trees) the hole z and its target have equally many neighbours in it.
if '--deg' in args:
    def counter(lits):
        """c[j] <-> at least j+1 of lits are true (both directions)"""
        prev = []
        for x in lits:
            cur = []
            for j in range(len(prev) + 1):
                a = prev[j] if j < len(prev) else None          # at least j+1 before
                b = prev[j - 1] if j >= 1 else True             # at least j before
                o = new()
                # o <-> a or (x and b)
                if a is None:
                    if b is True:
                        add([-o, x]); add([o, -x])
                    else:
                        add([-o, x]); add([-o, b]); add([o, -x, -b])
                else:
                    if b is True:
                        add([-o, a, x]); add([o, -a]); add([o, -x])
                    else:
                        add([-o, a, x]); add([-o, a, b]); add([o, -a]); add([o, -x, -b])
                cur.append(o)
            prev = cur
        return prev
    def classes(z):
        t, bits = leaves[z]
        out = []
        for lev in range(len(bits)):       # leaves of the same tree with common prefix of length lev exactly
            out.append([u for u in range(n) if leaves[u][0] == t and u != z and
                        leaves[u][1][:lev] == bits[:lev] and leaves[u][1][lev] != bits[lev]])
        for t2 in range(len(depths)):
            if t2 != t:
                out.append([u for u in range(n) if leaves[u][0] == t2])
        return out
    cG = [[counter([gv(z, u) for u in cl]) for cl in classes(z)] for z in range(n)]
    cK = [[counter([kv(z, u) for u in cl]) for cl in classes(z)] for z in range(n)]
    for z in range(n):
        for (y,), assign in images([z]):
            c = neg_lits(z, assign)
            for a, b in zip(cG[z], cK[y]):
                for p, q in zip(a, b):
                    add(c + [-p, q]); add(c + [p, -q])

# redundant clauses (--pin): the compiled lemma pinned_pair of r82: if f_x(z) = f_z(z) then
# G(x, z) <-> K(f_x x, f_x z).  Implied for graphs when sigma is bijective and n >= 3.
if '--pin' in args and holes_tree is None and not nobij:
    for x in range(n):
        for z in range(n):
            if x == z:
                continue
            for (y, y2), assign in images([x, z]):
                for (yz,), asz in images([z]):
                    if yz != y2:
                        continue
                    c = neg_lits(x, assign) + neg_lits(z, asz)
                    a, b = gv(x, z), kv(y, y2)
                    if a != b:
                        add(c + [-a, b]); add(c + [a, -b])

# redundant clauses (--xdeg): the cross-degree lemma (R83, compiled as cross_degree_defect):
# for a tree W of the forest, a hole w in W and a vertex u outside W,
#   |N_G(u) & W| - G(u,w) = |N_K(f_w u) & W| - K(f_w u, sigma w).
if '--xdeg' in args:
    def counter2(lits):
        prev = []
        for x in lits:
            cur = []
            for j in range(len(prev) + 1):
                a = prev[j] if j < len(prev) else None
                b = prev[j - 1] if j >= 1 else True
                o = new()
                if a is None:
                    if b is True:
                        add([-o, x]); add([o, -x])
                    else:
                        add([-o, x]); add([-o, b]); add([o, -x, -b])
                else:
                    if b is True:
                        add([-o, a, x]); add([o, -a]); add([o, -x])
                    else:
                        add([-o, a, x]); add([-o, a, b]); add([o, -a]); add([o, -x, -b])
                cur.append(o)
            prev = cur
        return prev
    for t in range(len(depths)):
        Wt = [x for x in range(n) if leaves[x][0] == t]
        if len(Wt) < 2:
            continue
        cg = {u: counter2([gv(u, x) for x in Wt]) for u in range(n) if u not in Wt}
        ck = {u: counter2([kv(u, x) for x in Wt]) for u in range(n) if u not in Wt}
        for w in Wt:
            if w not in HOLES or (w == z0 and not nonorm):
                continue
            for u in cg:
                for (y, sw), assign in images([u, w]):
                    c = neg_lits(w, assign)
                    a, b = gv(u, w), kv(y, sw)
                    A, B = cg[u], ck[y]
                    m_ = len(A)
                    for i in range(m_):
                        # a = b : A[i] <-> B[i]
                        add(c + [a, b, -A[i], B[i]]); add(c + [a, b, A[i], -B[i]])
                        add(c + [-a, -b, -A[i], B[i]]); add(c + [-a, -b, A[i], -B[i]])
                    # a = 1, b = 0 : count_G = count_K + 1
                    add(c + [-a, b, A[0]])
                    for i in range(m_ - 1):
                        add(c + [-a, b, -A[i + 1], B[i]]); add(c + [-a, b, A[i + 1], -B[i]])
                    add(c + [-a, b, -B[m_ - 1]])
                    # a = 0, b = 1 : count_K = count_G + 1
                    add(c + [a, -b, B[0]])
                    for i in range(m_ - 1):
                        add(c + [a, -b, -B[i + 1], A[i]]); add(c + [a, -b, B[i + 1], -A[i]])
                    add(c + [a, -b, -A[m_ - 1]])

# cube: top portrait bit of tree 0 for the holes 1, 2, ...
for i, ch in enumerate(cube):
    lit = pv[HOLES[i + 1]][nid[(leaves[z0][0], ())]]
    add([lit if ch == '1' else -lit])

# second cube: --cubeB B fixes the top portrait bit of tree 1 for the first len(B) holes of tree 1
if '--cubeB' in args:
    cb = args[args.index('--cubeB') + 1]
    hb = [z for z in HOLES if leaves[z][0] == 1]
    for i, ch in enumerate(cb):
        lit = pv[hb[i]][nid[(1, ())]]
        add([lit if ch == '1' else -lit])

if dimacs:
    cnf.nv = nv
    cnf.to_file(dimacs)
    print('wrote', dimacs, 'vars', nv, 'clauses', len(cnf.clauses)); sys.exit(0)

t0 = time.time()
s = Cadical153(bootstrap_with=cnf.clauses)
res = s.solve()
print('TOURNAMENT' if tour else 'GRAPH', 'graphs', ncol, 'depths', depths, 'holes', holes_tree, 'n', n, 'nobij', nobij, 'nonorm', nonorm, 'cube', repr(cube), 'opts', ' '.join(a for a in args[1:]), 'vars', nv,
      'clauses', len(cnf.clauses), '->', 'SAT' if res else 'UNSAT', 'time %.1fs' % (time.time() - t0))
if res:
    m = set(x for x in s.get_model() if x > 0)
    for col in range(ncol):
        G = [(u, v) for (u, v), x in GvL[col].items() if x in m]
        K = [(u, v) for (u, v), x in KvL[col].items() if x in m]
        print('G%d =' % col, G); print('K%d =' % col, K)
    for z in HOLES:
        val = {x: (1 if pv[z][x] in m else 0) for x in range(len(nodes))}
        f = []
        for u in range(n):
            t, bits = leaves[u]
            f.append(lid[(t, tuple(b ^ val[nid[(t, bits[:d])]] for d, b in enumerate(bits)))])
        print('f[%d] =' % z, f)
