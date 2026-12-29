# S8. Kill test of the "next missing statement" of marked.md section 8 at n = 2 (4 leaves):
# every family (f_z) of automorphisms of the binary tree on {0,1}^2 with z -> f_z(z) bijective,
# every graph admitting it (union of pair orbits): is some f_z a full automorphism?
import itertools
V = range(4)                     # leaf x = x0 + 2*x1; sibling pairs {0,2}, {1,3} share bit 0... use bit 0 as root split
def tree_auts():
    out = []
    for p in itertools.permutations(V):
        # root split by bit 0: blocks {0,2} and {1,3}; a tree automorphism preserves the block system
        if {frozenset((p[0], p[2])), frozenset((p[1], p[3]))} == {frozenset((0, 2)), frozenset((1, 3))}:
            out.append(p)
    return out
W = tree_auts()
pairs = list(itertools.combinations(V, 2))
bad = 0; fam = 0
for F in itertools.product(W, repeat=4):
    if sorted(F[z][z] for z in V) != list(V):
        continue
    fam += 1
    par = {q: q for q in pairs}
    def find(q):
        while par[q] != q:
            q = par[q]
        return q
    for z in V:
        for (u, v) in pairs:
            if z not in (u, v):
                a, b = find((u, v)), find(tuple(sorted((F[z][u], F[z][v]))))
                par[a] = b
    orbs = sorted({find(q) for q in pairs})
    for bits in range(1 << len(orbs)):
        E = {q for q in pairs if (bits >> orbs.index(find(q))) & 1}
        if all(any((tuple(sorted((z, u))) in E) != (tuple(sorted((F[z][z], F[z][u]))) in E) for u in V if u != z)
               for z in V):
            bad += 1
print('tree automorphisms:', len(W), '; families with bijective z -> f_z(z):', fam,
      '; (family, graph) pairs with a defect at every hole:', bad)
