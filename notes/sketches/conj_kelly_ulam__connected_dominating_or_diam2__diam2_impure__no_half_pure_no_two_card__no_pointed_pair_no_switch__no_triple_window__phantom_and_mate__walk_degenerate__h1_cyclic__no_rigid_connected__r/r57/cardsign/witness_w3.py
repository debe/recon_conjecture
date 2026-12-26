#!/usr/bin/env python3
"""Round 57, line cardsign: ONE explicit witness W3 (n = 11), no enumeration of graphs.

W3 = the pinned_pair_sep C1.8 graph (round 17) with two hand-chosen tau-symmetric additions:
the triangle c0 c1 c2, and c0 joined to a and u.  Everything is on Fin 11 in the literal Lean
encoding of the leaf (rep = min x (tau x), M = fromRel(...), twist = (G \\ D) sup (D \\ G)).

Checked here, on this single graph:
  (1) tau is an involutive automorphism of G.
  (2) H1: the walk vectors and degree-class indicators span Fix(tau) (exact rational rank).
  (3) metric clauses of the leaf: G and G^c connected, diam G <= 2, diam G^c <= 2.
  (4) M, Q = {s(0,3)}; Q is not a cut (all 2^11 vertex subsets, literal cut definition).
  (5) f (= kappa on X, a -> a) is an isomorphism K - u -> G - u, not orbitwise, f(a) = a.
  (6) K is not isomorphic to G.
  (7) the hole pair lies on a shortest Q-odd cycle (Q-girth 3); the Q-odd triangles through the
      hole and their G-signs (twin structure AT THE HOLE).
  (8) the compiled profile `rel_lemma_T`: with S_f (swap set) and D_f (moved names),
      every M-edge ij off D_f has (ij in Q) <-> (i in S_f xor j in S_f); every Q-odd triangle meets D_f.
  (9) the signed closed-walk diagonal tie (B^Q)^k_ii = B^k_ii: at which representatives and k it fails.
 (10) which same-index cards of K and G agree.
 (11) ALL isomorphisms K - u -> G - u (this one pair of cards) and whether any is orbitwise.

Nothing here is a result about the conjecture.  K is NOT a hypomorph of G.
"""
import itertools
from fractions import Fraction
import networkx as nx

n = 11
A_, U_, C0, C1, C2, X0, Y0, X1, Y2, X2, Y1 = range(11)
xs = {0: X0, 1: X1, 2: X2}; ys = {0: Y0, 1: Y1, 2: Y2}; cs = {0: C0, 1: C1, 2: C2}
E = set()
def add(p, q): E.add(frozenset((p, q)))
for k in range(3):
    add(xs[k], xs[(k + 1) % 3]); add(ys[k], ys[(k + 1) % 3])
    add(cs[k], xs[k]); add(cs[k], ys[k])
    add(xs[k], ys[(k + 1) % 3])
    add(A_, xs[k]); add(U_, ys[k])
    add(cs[k], cs[(k + 1) % 3])          # new: c-triangle
add(A_, C1); add(U_, C2)
add(A_, C0); add(U_, C0)                 # new: c0 ~ a, u
adj = lambda p, q: frozenset((p, q)) in E
tau = {A_: U_, U_: A_, C0: C0, C1: C2, C2: C1, X0: Y0, Y0: X0, X1: Y2, Y2: X1, X2: Y1, Y1: X2}
V = list(range(n))
print('edges (%d):' % len(E), sorted(tuple(sorted(e)) for e in E))
print('tau:', [tau[v] for v in V])

# (1)
assert all(tau[tau[v]] == v for v in V)
assert all(adj(tau[p], tau[q]) == adj(p, q) for p in V for q in V if p != q)
print('(1) tau involutive automorphism: ok')

# (2) H1 by exact rational rank
def rank(rows):
    rows = [r[:] for r in rows]; rk = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][col] != 0:
                fac = rows[r][col] / rows[rk][col]
                rows[r] = [p - fac * q for p, q in zip(rows[r], rows[rk])]
        rk += 1
    return rk
deg = [sum(adj(p, q) for q in V if q != p) for p in V]
w = [Fraction(1)] * n; vecs = [w]
for _ in range(n):
    w = [sum(w[q] for q in V if q != p and adj(p, q)) for p in V]; vecs.append(w)
vecs += [[Fraction(int(deg[p] == d)) for p in V] for d in sorted(set(deg))]
orbits = sorted({frozenset((v, tau[v])) for v in V}, key=sorted)
assert all(vec[v] == vec[tau[v]] for vec in vecs for v in V)
print('(2) degrees', deg, ' rank(walk, degree classes) =', rank(vecs), ' dim Fix(tau) =', len(orbits))
assert rank(vecs) == len(orbits) == 6

# (3) metric clauses
G = nx.Graph(); G.add_nodes_from(V); G.add_edges_from(tuple(e) for e in E)
Gc = nx.complement(G)
assert nx.is_connected(G) and nx.is_connected(Gc)
print('(3) G connected, G^c connected, diam G =', nx.diameter(G), ', diam G^c =', nx.diameter(Gc))
assert nx.diameter(G) <= 2 and nx.diameter(Gc) <= 2

# (4) M, Q, twist: literal Lean encoding
rep = lambda v: min(v, tau[v])
Mrel = lambda i, j: i < tau[i] and j < tau[j] and (adj(i, j) != adj(i, tau[j]))
Madj = lambda i, j: i != j and (Mrel(i, j) or Mrel(j, i))
Medges = sorted((i, j) for i in V for j in V if i < j and Madj(i, j))
Q = {frozenset((rep(A_), rep(C1)))}
assert all(Madj(*tuple(e)) for e in Q)
Dadj = lambda p, q: rep(p) != rep(q) and frozenset((rep(p), rep(q))) in Q
Kadj = lambda p, q: p != q and ((adj(p, q) and not Dadj(p, q)) or (Dadj(p, q) and not adj(p, q)))
def cut(S):
    return {frozenset((i, j)) for (i, j) in Medges if (i in S) != (j in S)}
is_cut = any(cut(set(S)) == Q for r in range(n + 1) for S in itertools.combinations(V, r))
print('(4) M edges:', Medges, ' Q =', sorted(tuple(sorted(e)) for e in Q), ' Q is a cut:', is_cut)
assert not is_cut
EK = sorted((p, q) for p in V for q in V if p < q and Kadj(p, q))
print('    K edges differing from G: removed', sorted(tuple(sorted(e)) for e in E - {frozenset(e) for e in EK}),
      'added', sorted(e for e in EK if frozenset(e) not in E))

# (5) the card map at the hole u = 1
kappa = {C0: C1, C1: C2, C2: C0, X0: X1, X1: X2, X2: X0, Y0: Y1, Y1: Y2, Y2: Y0}
f = dict(kappa); f[A_] = A_
card = [v for v in V if v != U_]
assert sorted(f) == card and sorted(f.values()) == card
assert all(adj(f[p], f[q]) == Kadj(p, q) for p in card for q in card if p != q)
orbitwise = all(f[v] in (v, tau[v]) for v in card)
print('(5) f =', f, ': K - u -> G - u is an isomorphism; orbitwise:', orbitwise, '; f(a) = a:', f[A_] == A_)
assert not orbitwise

# (6)
K = nx.Graph(); K.add_nodes_from(V); K.add_edges_from(EK)
print('(6) K isomorphic to G:', nx.is_isomorphic(K, G))
assert not nx.is_isomorphic(K, G)

# (7) shortest Q-odd cycles; signs = product over darts of (+1 if G.Adj d.fst d.snd else -1)
reps = [v for v in V if v < tau[v]]
sign_e = lambda i, j: 1 if adj(i, j) else -1
def cycles_of_length(L):
    out = set()
    for seq in itertools.permutations(reps, L):
        if seq[0] != min(seq) or seq[1] > seq[-1]: continue
        if all(Madj(seq[t], seq[(t + 1) % L]) for t in range(L)): out.add(seq)
    return sorted(out)
qgirth = None
for L in range(3, len(reps) + 1):
    odd = [z for z in cycles_of_length(L)
           if sum(frozenset((z[t], z[(t + 1) % L])) in Q for t in range(L)) % 2 == 1]
    if odd:
        qgirth = L
        print('(7) Q-girth =', L, '; Q-odd cycles of that length with G-sign:')
        for z in odd:
            s = 1
            for t in range(L): s *= sign_e(z[t], z[(t + 1) % L])
            print('     ', z, 'sign', s)
        for v in reps:
            ss = []
            for z in odd:
                if v in z:
                    s = 1
                    for t in range(L): s *= sign_e(z[t], z[(t + 1) % L])
                    ss.append(s)
            print('      at rep', v, ': signs of Q-odd %d-cycles through it:' % L, ss,
                  '(twin structure)' if (1 in ss and -1 in ss) else '')
        break
assert qgirth == 3

# (8) the compiled profile (rel_lemma_T): swap set S_f and moved names D_f
def sw(k):    # some vertex of the orbit of k, other than the hole, is sent to its tau-partner (and not fixed)
    return any(v != U_ and f[v] != v for v in {k, tau[k]})
def moved(k): # some vertex of the orbit of k, other than the hole, leaves its orbit
    return any(v != U_ and f[v] not in (v, tau[v]) for v in {k, tau[k]})
Sf = [k for k in V if sw(k)]; Df = [k for k in V if moved(k)]
print('(8) moved names D_f =', Df, '; swap set S_f =', Sf)
for (i, j) in Medges:
    if not moved(i) and not moved(j):
        assert (frozenset((i, j)) in Q) == (sw(i) != sw(j)), (i, j)
print('    rel_lemma_T holds on the', sum(1 for (i, j) in Medges if not moved(i) and not moved(j)),
      'M-edges off D_f (of', len(Medges), ')')
print('    every Q-odd triangle meets D_f:',
      all(any(moved(v) for v in z) for z in cycles_of_length(3)
          if sum(frozenset((z[t], z[(t + 1) % 3])) in Q for t in range(3)) % 2 == 1))

# (9) diagonal tie
def Bmat(neg):
    B = [[0] * n for _ in V]
    for p in V:
        for q in V:
            if p < tau[p] and q < tau[q]:
                val = int(p != q and adj(p, q)) - int(p != tau[q] and adj(p, tau[q]))
                if neg and p != q and frozenset((p, q)) in Q: val = -val
                B[p][q] = val
    return B
def mul(P, R): return [[sum(P[i][k] * R[k][j] for k in V) for j in V] for i in V]
B0, B1 = Bmat(False), Bmat(True)
P0 = [[int(i == j) for j in V] for i in V]; P1 = [r[:] for r in P0]
fails = {}
for k in range(1, 2 * n + 1):
    P0, P1 = mul(P0, B0), mul(P1, B1)
    for i in reps:
        if P0[i][i] != P1[i][i]: fails.setdefault(i, []).append(k)
print('(9) diagonal tie fails at (rep: first k):', {i: ks[0] for i, ks in fails.items()},
      '; holds for all k <= %d at reps:' % (2 * n), [i for i in reps if i not in fails])

# (10)
agree = [v for v in V if nx.is_isomorphic(K.subgraph([p for p in V if p != v]), G.subgraph([p for p in V if p != v]))]
print('(10) same-index cards that agree:', agree)

# (11) every card map at the hole
from networkx.algorithms.isomorphism import GraphMatcher
Ku, Gu = K.subgraph(card).copy(), G.subgraph(card).copy()
maps = [dict(mm) for mm in GraphMatcher(Ku, Gu).isomorphisms_iter()]
print('(11) number of isomorphisms K - u -> G - u:', len(maps), '; orbitwise ones:',
      sum(all(g[v] in (v, tau[v]) for v in card) for g in maps), '; fixing a:', sum(g[A_] == A_ for g in maps))
assert f in maps and not any(all(g[v] in (v, tau[v]) for v in card) for g in maps)
print('ALL CHECKS PASSED')
