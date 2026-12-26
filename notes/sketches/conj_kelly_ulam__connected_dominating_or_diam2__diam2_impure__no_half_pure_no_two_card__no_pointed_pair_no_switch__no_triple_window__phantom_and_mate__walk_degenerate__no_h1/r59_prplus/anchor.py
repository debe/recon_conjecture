"""Encoding anchor (evidence only): stop at the FIRST graph outside PR-plus, and the first one
that is also C0 (connected, co-connected, both diameters <= 2).  Reports witnesses only."""
import sys
import networkx as nx
sys.dont_write_bytecode = True
sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
from small_graphs import all_graphs
import calib

first, first_c0 = None, None
for n in range(3, int(sys.argv[1]) + 1):
    for G in all_graphs(n):
        if first is not None and not calib.rt.c0(G):
            continue
        tgt, src, _ = calib.prplus(G)
        if tgt or src:
            continue
        g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
        if first is None:
            first = g6
            print("first graph outside PR-plus:", g6, "n =", n, flush=True)
        if calib.rt.c0(G):
            first_c0 = g6
            print("first C0 graph outside PR-plus:", g6, "n =", n, flush=True)
            break
    if first_c0:
        break
print("done", first, first_c0)
