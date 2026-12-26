# On the pair (W2, K = W2^Q) (NOT hypomorphic; walk-diagonal blind): do Kelly-countable global counts
# of the pairing method separate it?  Pattern: C_4 with rooted patterns F_1..F_4 (<= 4 vertices each)
# glued at its four vertices: at most 16 < 19 vertices.  hom = sum over closed 4-walks of prod h_{F_i}(x_i).
import sys, itertools
import numpy as np
exec(open('pm_w2.py').read().split("for trees_only in")[0].replace('print("W2', '#print("W2').replace('print("r_w', '#print("r_w'))
Kl = twist(adj, NP, Qp)
K = nx.Graph(); K.add_nodes_from(range(n)); K.add_edges_from((a, b) for a in range(n) for b in range(a) if Kl[a][b])
pats = []
for m in range(1, 5): pats += rooted_patterns(m, False)
hG = [[homs_rooted(g, G, r, x) for x in range(n)] for g, r in pats]
hK = [[homs_rooted(g, K, r, x) for x in range(n)] for g, r in pats]
tied = [i for i in range(len(pats)) if hG[i] == hK[i]]
print("rooted patterns with <= 4 vertices:", len(pats), "; index-wise equal in W2 and its twist:", len(tied))
print("rank of the equal ones:", rank_q([hG[i] for i in tied]), "of", o)
AG = np.array(adj, dtype=object); AK = np.array(Kl, dtype=object)
def psi(A, hs):
    M = A.copy()
    M = np.diag(np.array(hs[0], dtype=object)).dot(A)
    for h in hs[1:]: M = M.dot(np.diag(np.array(h, dtype=object))).dot(A)
    return int(np.trace(M))
diff = 0; tot = 0; first = None
for combo in itertools.combinations_with_replacement(range(len(pats)), 4):
    for perm in set(itertools.permutations(combo)):
        tot += 1
        a = psi(AG, [hG[i] for i in perm]); b = psi(AK, [hK[i] for i in perm])
        if a != b:
            diff += 1
            if first is None: first = (perm, a, b)
    if tot > 6000: break
print("global counts hom(C_4 with four hung patterns) compared:", tot, "; different:", diff)
if first:
    perm, a, b = first
    print("first separating pattern: C_4 with hung rooted patterns",
          [(sorted(pats[i][0].edges()), pats[i][1]) for i in perm], "vertices:", 4 + sum(pats[i][0].number_of_nodes() - 1 for i in perm),
          " hom into W2:", a, " into twist:", b)
# plain walk diagonal blindness for reference
blind = all(np.linalg.matrix_power(AG, k)[v][v] == np.linalg.matrix_power(AK, k)[v][v] for k in range(1, 12) for v in range(n))
print("plain closed-walk counts agree at every vertex (k <= 11):", blind)
