#!/usr/bin/env python3
"""Round 66, line ROOM (script only; nothing here is a result).  Hub criterion of `hub_cut` on ONE explicit graph.
For every component of MG with an edge: is there a hub i (a representative) such that, with
alpha(j) = least alpha >= 1 with (B^alpha)[i, j] != 0  (B = signed matrix; alpha = a j + 1 of the Lean statement),
every j of the component has 2*alpha(j) - 1 + 2*s0 <= n and every MG edge jk has alpha(j) + alpha(k) - 1 + 3*s0 <= n ?
Usage: hub_check.py <g6 or file> <npairs> <s0>"""
import sys, os, glob
import numpy as np, networkx as nx
REPO = "/home/db/repositories/recon_conjecture"
RDIR = glob.glob(REPO + "/notes/sketches/*__no_rigid_connected__r")[0]
sys.path.insert(0, RDIR + "/r65/avg")
from avg_lib import prof_from_g6
arg = sys.argv[1]
try: s = open(arg).read().strip()
except (FileNotFoundError, OSError): s = arg
npairs = int(sys.argv[2]); s0 = int(sys.argv[3])
P = prof_from_g6(s, npairs)
n = P.n
G = P.graph(); Gc = nx.complement(G)
d2 = nx.is_connected(G) and nx.is_connected(Gc) and nx.diameter(G) <= 2 and nx.diameter(Gc) <= 2
print(f"n={n} pairs={P.p} fixed={len(P.fixed)} H1={P.H1} D2={d2} |E(MG)|={len(P.medges)} s0={s0}")
B = np.array(P.B, dtype=object)
amax = (n + 1 - 2 * s0) // 2            # 2*alpha - 1 + 2*s0 <= n
pw = [None, B]
for _ in range(2, max(amax, 1) + 1): pw.append(pw[-1].dot(B))
ok_all = True
for comp in nx.connected_components(P.MG):
    comp = sorted(comp)
    E = [(a, b) for a, b in P.medges if a in comp]
    if not E: continue
    girth = min((len(c) for c in nx.minimum_cycle_basis(P.MG.subgraph(comp))), default=0)
    best = None
    for i in comp:
        al = {}
        for j in comp:
            al[j] = next((a for a in range(1, amax + 1) if pw[a][i, j] != 0), None)
        if any(al[j] is None for j in comp): continue
        worst = max(al[a] + al[b] for a, b in E)
        if best is None or worst < best[0]: best = (worst, i, al)
    if best is None:
        print(f"  component of size {len(comp)} ({len(E)} edges): NO hub with all entries nonzero within alpha <= {amax}")
        ok_all = False; continue
    worst, i, al = best
    fits = worst - 1 + 3 * s0 <= n
    ok_all &= fits
    longest = max(len(c) for c in nx.minimum_cycle_basis(P.MG.subgraph(comp))) if girth else 0
    print(f"  component of size {len(comp)} ({len(E)} edges, cycle rank {len(E)-len(comp)+1}, basis cycle lengths {girth}..{longest}): "
          f"best hub {i}: max alpha {max(al.values())}, max edge sum {worst}; needs {worst - 1 + 3*s0} <= n={n}: {fits}")
cheap = P.p * s0 + 1 <= n
print(f"hub criterion (range of hub_cut): {ok_all};   cheap range for all lengths (pairs*s0+1 <= n): {cheap}")

# ---- one-pin variant (`hub_cut_lin`): a = alpha - 1; bnd(j) as large as the range allows; independence of the
# truncated sequences beta -> (B^(beta+1))[k, i], beta < bnd(j), over the MG-neighbours k of j (exact rank over Q)
sys.path.insert(0, RDIR + "/r61_pm_leaf")
from pmlib import rank_q
bmax = n - 2 * s0
pwl = [None, B]
for _ in range(2, max(bmax, 1) + 2): pwl.append(pwl[-1].dot(B))
ok_lin = True
for comp in nx.connected_components(P.MG):
    comp = sorted(comp)
    E = [(a, b) for a, b in P.medges if a in comp]
    if not E: continue
    found = None; why = None
    for i in comp:
        al = {j: next((a for a in range(1, amax + 1) if pw[a][i, j] != 0), None) for j in comp}
        if any(al[j] is None for j in comp): why = "a hub entry vanishes in range"; continue
        good = True
        for j in comp:
            nb = sorted(P.MG.neighbors(j))
            bnd = min([n - 2 * s0 - 1 - (al[j] - 1)] + [n - 2 * s0 - (al[k] - 1) for k in nb])
            if bnd < len(nb): good = False; why = f"range too short at {j}: bnd {bnd} < degree {len(nb)}"; break
            rows = [[int(pwl[b + 1][k, i]) for b in range(bnd)] for k in nb]
            if rank_q(rows) < len(nb): good = False; why = f"dependent sequences at {j} (hub {i}, bnd {bnd})"; break
        if good: found = i; break
    print(f"  one-pin variant, component of size {len(comp)}: " + (f"hub {found} works" if found is not None else f"no hub ({why})"))
    ok_lin &= found is not None
print(f"one-pin hub criterion (range of hub_cut_lin): {ok_lin}")
