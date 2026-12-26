#!/usr/bin/env python3
"""Round 65, line AVG: ONE explicit graph (script only; nothing here is a result).
Usage: one_graph.py <g6 string or file> <npairs> [--s0 S] [--t T] [--cycle a,b,c | --all]
 (a) metric clauses, integral H1 (rank form), MG, spanning costs s0 (all patterns) and t (trees) by cheap_lib
     (exact ranks over Q, atlas patterns on <= 7 vertices) unless given;
 (b) for the chosen chordless cycle(s) Z of MG: EXHAUSTIVE enumeration of the data of `LocalClass`
     covering the pairs of Z: every U meeting every pair of Z with |U| <= n - 2 s0, every root (J = []),
     and every single pin when |U| <= n - 3 s0; rigid data, counting data, and the uniform sums of
     `loc_of_piso_count` for every k."""
import sys, time
import networkx as nx
from avg_lib import prof_from_g6, cost, chordless_cycles, enum_data, parse
arg = sys.argv[1]
try: s = open(arg).read().strip()
except (FileNotFoundError, OSError): s = arg
npairs = int(sys.argv[2]); args = sys.argv[3:]
P = prof_from_g6(s, npairs); n = P.n
print(f"(a) n={n} p={P.p} fixed={len(P.fixed)} metric(conn, coconn, diam, codiam)={P.metric()} H1(rank form)={P.H1} "
      f"rankW={P.rankW} orbits={P.orbits} D={P.D} |E(MG)|={len(P.medges)} MG edges={sorted(P.medges)}")
if "--s0" in args: s0 = int(args[args.index("--s0") + 1]); print("    s0 given:", s0)
else:
    s0, ranks, _ = cost(P, 7); print(f"    ranks (all patterns, by size) {ranks} => s0 = {s0}")
if "--t" in args: t = int(args[args.index("--t") + 1]); print("    t given:", t)
else:
    t, tr, _ = cost(P, 7, trees_only=True); print(f"    ranks (trees, by size) {tr} => t = {t}")
print(f"    s0 + t <= n: {s0 + t <= n}")
cyc = sorted(chordless_cycles(P.MG), key=len)
print(f"    chordless cycles of MG: {len(cyc)}, lengths {sorted(len(c) for c in cyc)}")
if "--cycle" in args: todo = [[int(x) for x in args[args.index("--cycle") + 1].split(",")]]
elif "--all" in args: todo = cyc
else: todo = cyc[:1]
k0, k1 = n - 2 * s0, n - 3 * s0
for Z in todo:
    g = len(Z)
    print(f"(b) cycle Z={Z} (|Z|={g}); range J=[]: |Z| <= k <= {k0} ({'nonempty' if g <= k0 else 'EMPTY'}); one pin: k <= {k1} "
          f"({'nonempty' if g <= k1 else 'empty'}); two pins: k <= {n - 4*s0} ({'NOT CHECKED' if g <= n - 4*s0 else 'empty'}); "
          f"cheap |Z|*s0+1 <= n: {g*s0+1 <= n}; all pinned |Z|*(s0+1)+2*s0 <= n: {g*(s0+1)+2*s0 <= n}")
    if g > k0: continue
    t0 = time.time(); rep = enum_data(P, Z, k0, k1 if g <= k1 else 0)
    print(rep.rstrip()); print(f"    ({time.time()-t0:.1f}s)")
    r = parse(rep)
    print(f"    VERDICT for Z: a datum in range exists: {r['count'] + r['count1'] > 0}")
