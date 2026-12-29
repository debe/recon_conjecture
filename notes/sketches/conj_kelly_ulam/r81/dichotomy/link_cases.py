#!/usr/bin/env python3
"""Round 81, line DICHOTOMY: evaluate the pair structure of `linked_structure` on ONE explicit graph.

For each vertex t list the traces nu != N(t), |nu| = deg t, whose re-attachment K_t has G's
closed-walk/walk profile at t and the same multiset of profiles off t (the r78 `wholemap.py` test,
re-implemented here).  Pick one K_t per vertex (the first match; `--all` uses every match).  For
every ordered pair t != s and EVERY isomorphism theta : K_t -> K_s classify
  A: theta(t) = s          B: theta fixes t and s          C: otherwise
and test the compiled conclusions: the 2-card isomorphism (L1), the two exotic clauses, and for
every involutive automorphism alpha of K_t the mirror form (`reattach_aut_mirror`).
No search over graphs: one explicit graph per run.  Exact integer arithmetic.
usage: link_cases.py A | P4 | g6 <graph6> [--all]"""
import sys, itertools
import networkx as nx
import numpy as np
from networkx.algorithms.isomorphism import GraphMatcher

def profiles(A):
    n = len(A)
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    prof = [[] for _ in range(n)]
    for _ in range(n + 1):
        for v in range(n):
            prof[v].append((M[v][v], sum(M[v])))
        M = [[sum(M[i][k] * A[k][j] for k in range(n) if M[i][k]) for j in range(n)] for i in range(n)]
    return [tuple(p) for p in prof]

P = 268435399
def profiles_mod(A):
    n = A.shape[0]
    M = np.eye(n, dtype=np.int64)
    out = []
    for _ in range(n + 1):
        out.append(np.stack([np.diagonal(M), M.sum(axis=1) % P], axis=1))
        M = (M @ A) % P
    return np.stack(out, axis=1).reshape(n, -1)

def load(argv):
    if argv[1] == 'P4':
        return nx.path_graph(4)
    if argv[1] == 'A':
        G = nx.circulant_graph(19, [1, 2, 3, 4, 5]); G.remove_node(0)
        return nx.convert_node_labels_to_integers(G)   # vertex i-1 is the residue i
    return nx.from_graph6_bytes(argv[2].encode())

def matches(G, A, t, PGm, PGx):
    n = len(A)
    others = [v for v in range(n) if v != t]
    N = frozenset(v for v in others if A[t, v])
    B = A.copy(); B[t, :] = 0; B[:, t] = 0
    tgt_rows = sorted(map(tuple, PGm[others].tolist()))
    tgt_exact = sorted(PGx[v] for v in others)
    res = []
    for nu in itertools.combinations(others, len(N)):
        if frozenset(nu) == N:
            continue
        K = B.copy(); K[t, list(nu)] = 1; K[list(nu), t] = 1
        PK = profiles_mod(K)
        if tuple(PK[t]) != tuple(PGm[t]) or sorted(map(tuple, PK[others].tolist())) != tgt_rows:
            continue
        PKx = profiles(K.tolist())
        if PKx[t] != PGx[t] or sorted(PKx[v] for v in others) != tgt_exact:
            continue
        res.append(frozenset(nu))
    return res

def reattach(G, t, nu):
    K = G.copy()
    K.remove_edges_from([(t, v) for v in list(K[t])])
    K.add_edges_from((t, v) for v in nu)
    return K

def main():
    G = load(sys.argv)
    use_all = '--all' in sys.argv
    n = G.number_of_nodes()
    A = np.array([[int(G.has_edge(i, j)) for j in range(n)] for i in range(n)], dtype=np.int64)
    PGm, PGx = profiles_mod(A), profiles(A.tolist())
    adj = lambda a, b: G.has_edge(a, b)
    fam = {}
    for t in range(n):
        m = matches(G, A, t, PGm, PGx)
        tame = [nx.is_isomorphic(G, reattach(G, t, nu)) for nu in m]
        print(f"t={t}: non-identical whole-map re-attachments {len(m)}, isomorphic to G {sum(tame)}")
        if m:
            fam[t] = [reattach(G, t, nu) for nu in (m if use_all else m[:1])]
    missing = [t for t in range(n) if t not in fam]
    print("vertices with no non-identical re-attachment:", missing)
    cnt = {'A': 0, 'B': 0, 'C': 0}
    bad = 0; nolink = 0; pairs = 0; ex_t_fail = 0; ex_s_fail = 0
    caseA_pairs = set(); caseB_pairs = set()
    for t in fam:
        for s in fam:
            if s == t:
                continue
            for Kt in fam[t]:
                for Ks in fam[s]:
                    pairs += 1
                    found = False
                    for th in GraphMatcher(Kt, Ks).isomorphisms_iter():
                        found = True
                        inv = {v: k for k, v in th.items()}
                        y = inv[s]; x = th[t]
                        case = 'A' if x == s else ('B' if (x == t and th[s] == s) else 'C')
                        cnt[case] += 1
                        if case == 'A': caseA_pairs.add((t, s))
                        if case == 'B': caseB_pairs.add((t, s))
                        rest = [a for a in range(n) if a not in (t, y)]
                        # (L1) 2-card isomorphism G - {t, y} -> G - {x, s}
                        if any(adj(th[a], th[b]) != adj(a, b) for a in rest for b in rest if a < b):
                            bad += 1
                        if case != 'A':
                            # exotic at t: some z off {t, y} with G.Adj(x, th z) != G.Adj(t, z)
                            if not any(adj(x, th[z]) != adj(t, z) for z in rest):
                                ex_t_fail += 1
                            if not any(adj(s, th[z]) != adj(y, z) for z in rest):
                                ex_s_fail += 1
                    if not found:
                        nolink += 1
    print(f"ordered pairs of re-attachments: {pairs}; pairs with no isomorphism: {nolink}")
    print("isomorphisms by case:", cnt)
    print("case A at pairs:", sorted(caseA_pairs))
    print("case B at pairs:", sorted(caseB_pairs))
    print(f"(L1) violations: {bad}; exotic-at-t failures: {ex_t_fail}; exotic-at-s failures: {ex_s_fail}")
    # mirror form
    mir_bad = 0; rows = []
    for t in fam:
        for Kt in fam[t]:
            for al in GraphMatcher(Kt, Kt).isomorphisms_iter():
                if all(al[v] == v for v in range(n)) or any(al[al[v]] != v for v in range(n)):
                    continue
                y = al[t]
                if y == t:
                    rows.append((t, t)); continue
                rest = [a for a in range(n) if a not in (t, y)]
                ok = all(adj(al[a], al[b]) == adj(a, b) for a in rest for b in rest if a < b)
                ok = ok and all(Kt.has_edge(t, z) == adj(y, al[z]) for z in rest)
                mir_bad += (not ok)
                rows.append((t, y))
    print("involutions of the re-attachments, (t, alpha t):", rows)
    print("mirror-form violations:", mir_bad)

main()
