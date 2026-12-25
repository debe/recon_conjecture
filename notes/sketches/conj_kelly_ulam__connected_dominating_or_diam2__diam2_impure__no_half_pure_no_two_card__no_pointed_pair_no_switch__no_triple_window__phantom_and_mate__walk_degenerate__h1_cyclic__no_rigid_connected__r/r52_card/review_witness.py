"""Red-team check (round 52 review): explicit graphs evaluated against PinObsYS, PinX and
RigidHub, by brute force.  Not an enumeration: a short hand-made list of candidates.

Faithfulness to the Lean texts (class_text.txt = PinObsYS body; trusted pin_x and r__h bodies):
- tau ranges over ALL involutive automorphisms of G (found with networkx VF2, which lists every
  automorphism); u over all tau-moved vertices.
- orbits, atO, block (ordered pairs, internal blocks included), matching, rigidAt: verbatim.
- PinAt (p2): for every b != u, (G-u)-b iso (G-u)-(tau u) implies b = tau u (networkx iso).
- obs: kappa an automorphism of G[W v] of odd order with kappa(tau(kappa x)) = tau x; then the
  Lean condition  A(kappa^-1 x) <-> not (A x <-> J x)  determines J x = A x xor A(kappa^-1 x).
- inL: J tau-invariant, J x -> x adjacent to exactly one of v, tau v.
- const: J constant on the matching neighbours of v.
- Compat: enumerated over D as a tau-invariant function (orbit subsets), alpha, beta in {F,T};
  the five clauses verbatim.  J2 ranges over all inL sets at y (tau-invariant subsets of L_y).
- Integral H1 is checked in rational-span form as in the round-51 review (equivalent).
- RigidHub: TransGen of the step relation; computed as reachability in the step digraph
  (step a b requires matching u a and matching u b; x = y needs a step cycle, which exists
  via atO x = atO x).
"""
import itertools
import sys
from fractions import Fraction
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher


def rank(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    r = 0
    if not m:
        return 0
    for c in range(len(m[0])):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c] / m[r][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
    return r


class Ctx:
    def __init__(self, n, edges):
        self.n = n
        self.g = nx.Graph()
        self.g.add_nodes_from(range(n))
        self.g.add_edges_from(edges)
        self.adj = [[self.g.has_edge(a, b) for b in range(n)] for a in range(n)]

    def autos(self, S):
        h = self.g.subgraph(S)
        return [dict(m) for m in GraphMatcher(h, h).isomorphisms_iter()]

    def iso(self, S1, S2):
        return nx.is_isomorphic(self.g.subgraph(S1), self.g.subgraph(S2))

    def deg(self, x):
        return sum(self.adj[x])

    def h1(self, tau):
        n = self.n
        vecs, w = [], [1] * n
        for _ in range(n + 1):
            vecs.append(list(w))
            w = [sum(w[y] for y in range(n) if self.adj[x][y]) for x in range(n)]
        for d in set(self.deg(x) for x in range(n)):
            vecs.append([1 if self.deg(x) == d else 0 for x in range(n)])
        orbs = {frozenset((x, tau[x])) for x in range(n)}
        sym = [[1 if x in o else 0 for x in range(n)] for o in orbs]
        return rank(vecs) == rank(vecs + sym)


class Tau:
    def __init__(self, c, tau):
        self.c, self.t = c, tau
        n = c.n
        self.orb = {x: frozenset((x, tau[x])) for x in range(n)}
        self.Om = sorted(set(self.orb.values()), key=sorted)
        self.Lcache = {}

    def block(self, P, R):
        return sum(1 for x in P for y in R if self.c.adj[x][y])

    def matching(self, x, y):
        t, a = self.t, self.c.adj
        return (self.orb[x] != self.orb[y] and t[x] != x and t[y] != y
                and a[x][y] != a[x][t[y]])

    def rigid(self, i):
        if not hasattr(self, '_rc'):
            self._rc = {}
        if i not in self._rc:
            self._rc[i] = self._rigid(i)
        return self._rc[i]

    def _rigid(self, i):
        os_ = [p for p in self.Om if p != i]
        k = len(os_)
        B = [[self.block(os_[a], os_[b]) for b in range(k)] for a in range(k)]
        for e in itertools.permutations(range(k)):
            if e == tuple(range(k)):
                continue
            if all(len(os_[a]) == len(os_[e[a]]) for a in range(k)) and all(
                    B[a][b] == B[e[a]][e[b]] for a in range(k) for b in range(k)):
                return False
        return True

    def pin(self, u):
        n, tu = self.c.n, self.t[u]
        V1 = [x for x in range(n) if x != u]
        ref = [x for x in V1 if x != tu]
        return all(b == tu or not self.c.iso([x for x in V1 if x != b], ref) for b in V1)

    def W(self, v):
        return [x for x in range(self.c.n) if x not in self.orb[v]]

    def obs_sets(self, v):
        if not hasattr(self, '_oc'):
            self._oc = {}
        if self.orb[v] not in self._oc or v not in self._oc:
            self._oc[v] = self._obs_sets(v)
        return self._oc[v]

    def _obs_sets(self, v):
        """All J (as frozensets) with some kappa satisfying obs v kappa J."""
        t, a = self.t, self.c.adj
        U = self.W(v)
        tv = t[v]
        out = set()
        for k in self.c.autos(U):
            # odd order
            o, q = 1, dict(k)
            while any(q[x] != x for x in U):
                q = {x: k[q[x]] for x in U}
                o += 1
            if o % 2 == 0:
                continue
            if not all(k[t[k[x]]] == t[x] for x in U):
                continue
            ki = {b: a_ for a_, b in k.items()}
            out.add(frozenset(x for x in U if a[tv][x] != a[tv][ki[x]]))
        return out

    def L(self, v):
        a, t = self.c.adj, self.t
        return frozenset(x for x in self.W(v) if a[v][x] != a[t[v]][x])

    def inL(self, v, J):
        t = self.t
        return all((t[x] in J) == (x in J) for x in self.W(v)) and J <= self.L(v)

    def const(self, v, J):
        M = [x for x in self.W(v) if self.matching(v, x)]
        return len({x in J for x in M}) <= 1

    def inL_sets(self, v):
        orbs = sorted({self.orb[x] for x in self.L(v)}, key=sorted)
        for bits in itertools.product([False, True], repeat=len(orbs)):
            yield frozenset(x for o, b in zip(orbs, bits) if b for x in o)

    def compat(self, u, y, J1, J2):
        n, t = self.c.n, self.t
        ou, oy = self.orb[u], self.orb[y]
        moved_orbs = [o for o in self.Om if len(o) == 2]
        Wu, Wy = self.W(u), self.W(y)
        for bits in itertools.product([False, True], repeat=len(moved_orbs)):
            Dm = dict(zip(moved_orbs, bits))
            D = lambda x: Dm.get(self.orb[x], False)
            ok2 = all(D(a_) == D(b) for a_ in range(n) for b in range(n)
                      if self.matching(a_, b) and self.orb[a_] not in (ou, oy)
                      and self.orb[b] not in (ou, oy))
            if not ok2:
                continue
            for al in (False, True):
                for be in (False, True):
                    c3 = all((x in J1) == (al == D(x)) for x in Wu
                             if self.matching(u, x) and self.orb[x] != oy)
                    c4 = all((x in J2) == (be == D(x)) for x in Wy
                             if self.matching(y, x) and self.orb[x] != ou)
                    c5 = (not self.matching(u, y)) or (((y in J1) == (u in J2)) == (al == be))
                    if c3 and c4 and c5:
                        return True
        return False

    def ycond(self, u, verbose=False):
        t = self.t
        for J1 in self.obs_sets(u):
            if not self.inL(u, J1):
                continue
            if self.const(u, J1):
                if verbose:
                    print('     obstruction J1', sorted(J1), 'constant')
                continue
            good = None
            for y in range(self.c.n):
                if t[y] == y or self.orb[y] == self.orb[u] or not self.rigid(self.orb[y]):
                    continue
                py = self.pin(y)
                oy = self.obs_sets(y) if py else None
                if all(self.const(y, J2) for J2 in self.inL_sets(y)
                       if (not py or J2 in oy) and self.compat(u, y, J1, J2)):
                    good = y
                    break
            if verbose:
                print('     obstruction J1', sorted(J1), 'nonconstant; witness y =', good)
            if good is None:
                return False
        return True

    def p3x(self, u):
        return not any(J and self.inL(u, J) for J in self.obs_sets(u))

    def rigidhub(self, u):
        t = self.t
        n = self.c.n
        Mu = [x for x in range(n) if self.matching(u, x)]
        if not Mu:
            return True
        rig = {o: self.rigid(o) for o in self.Om if len(o) == 2}

        def reach_off(u2, a_, b):
            ou, o2 = self.orb[u], self.orb[u2]
            g = nx.Graph()
            g.add_nodes_from(range(n))
            for c in range(n):
                for e in range(n):
                    if c != e and (c == t[e] or (self.matching(c, e) and self.orb[c] not in (ou, o2)
                                                 and self.orb[e] not in (ou, o2))):
                        g.add_edge(c, e)
            return nx.has_path(g, a_, b)

        step = nx.DiGraph()
        step.add_nodes_from(Mu)
        for a_ in Mu:
            for b in Mu:
                ok = self.orb[a_] == self.orb[b]
                if not ok:
                    for u2 in range(n):
                        if (t[u2] != u2 and self.orb[u2] not in (self.orb[u], self.orb[a_], self.orb[b])
                                and rig[self.orb[u2]] and reach_off(u2, a_, b)):
                            ok = True
                            break
                if ok:
                    step.add_edge(a_, b)
        for x in Mu:
            for y in Mu:
                if x == y:
                    if not any(nx.has_path(step, z, x) for z in step.successors(x)):
                        return False
                elif not nx.has_path(step, x, y):
                    return False
        return True


def diam2(c):
    g, h = c.g, nx.complement(c.g)
    return nx.is_connected(g) and nx.is_connected(h) and nx.diameter(g) <= 2 and nx.diameter(h) <= 2


def report(name, n, edges, verbose=True):
    c = Ctx(n, edges)
    print('==', name, 'n =', n, 'edges', len(edges), 'D2 (diam G, diam Gc <= 2):', diam2(c))
    taus = [p for p in c.autos(list(range(n))) if all(p[p[x]] == x for x in range(n))
            and any(p[x] != x for x in range(n))]
    print('   |Aut| =', len(c.autos(list(range(n)))), ' nontrivial involutions:', len(taus))
    res = {'PinObsY': False, 'PinX': False, 'RigidHub': False}
    for tau in taus:
        if not c.h1(tau):
            print('   tau', [tau[x] for x in range(n)], 'H1 fails')
            continue
        T = Tau(c, tau)
        print('   tau', [tau[x] for x in range(n)], 'H1 holds')
        for u in range(n):
            if tau[u] == u:
                continue
            r = T.rigid(T.orb[u])
            p2 = T.pin(u)
            px = T.p3x(u)
            rh = r and T.rigidhub(u)
            yc = T.ycond(u, verbose=verbose and r and p2) if (r and p2) else None
            print('     u', u, 'p1', r, 'p2', p2, 'p3x', px, 'L_u', sorted(T.L(u)),
                  'RigidHub', rh, 'YCond', yc)
            res['PinX'] |= r and p2 and px
            res['RigidHub'] |= rh
            res['PinObsY'] |= bool(r and p2 and yc)
    print('   RESULT', res)
    return res


if __name__ == '__main__':
    net = [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)]
    apex = [(8, x) for x in range(6)]
    # tau = (0 1)(3 4)(6 7); u = 6, t u = 7; A = N(7) cap X.  kappa = (0 1 2)(3 4 5).
    # A = {0, 3}: kappa A = {1, 4} = tau A, a FULL obstruction with L_u = {0,1,3,4}, two orbits.
    cands = {
        'G10a: net+apex8, A={0,3}': (9, net + apex + [(7, 0), (7, 3), (6, 1), (6, 4)]),
        'G10b: net+apex8, A={0,3,8}': (9, net + apex + [(7, 0), (7, 3), (6, 1), (6, 4), (6, 8), (7, 8)]),
        'G10c: net+apex8, A={0,3}, u~tu': (9, net + apex + [(7, 0), (7, 3), (6, 1), (6, 4), (6, 7)]),
        'G10d: net+apex8, A={0,3,8}, u~tu': (9, net + apex + [(7, 0), (7, 3), (6, 1), (6, 4), (6, 8), (7, 8), (6, 7)]),
        # Found by a short random search (scratch, seed 1, 41 tries) over kappa-invariant
        # attachments of two tau-fixed vertices; D2 metric holds.  8 ~ 0..5, 9 ~ {3,4,5,6,7},
        # u = 6 ~ {1,4,7,9}, tu = 7 ~ {0,3,6,9}.  A = N(7) cap X = {0,3,9}, kappa A = tau A.
        'G10: D2 full-obstruction witness': (10, net + [(6, 1), (6, 4), (6, 7), (7, 0), (7, 3)]
                                              + apex + [(9, 3), (9, 4), (9, 5), (9, 6), (9, 7)]),
    }
    sel = sys.argv[1:] or list(cands)
    for k in cands:
        if any(k.startswith(s) for s in sel):
            n, e = cands[k]
            report(k, n, e)
