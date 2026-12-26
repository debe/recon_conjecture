#!/usr/bin/env python3
"""Round 65, line AVG: helpers (scripts only; nothing here is a result)."""
import os, sys, subprocess, itertools
import numpy as np, networkx as nx
REPO = "/home/db/repositories/recon_conjecture"
import glob
RDIR = glob.glob(REPO + "/notes/sketches/*__no_rigid_connected__r")[0]
sys.path.insert(0, RDIR + "/r62/cheap")
from cheap_lib import Prof, cost  # noqa: E402
HERE = os.path.dirname(os.path.abspath(__file__))

def prof_from_g6(s, npairs):
    G = nx.from_graph6_bytes(s.encode()); n = G.number_of_nodes()
    tau = [x ^ 1 if x < 2 * npairs else x for x in range(n)]
    A = nx.to_numpy_array(G, nodelist=range(n), dtype=int)
    return Prof(n, A.tolist(), tau)

def chordless_cycles(MG):
    return [c for c in nx.chordless_cycles(MG) if len(c) >= 3]

def enum_data(P, W, kmax0, kmax1):
    """exhaustive enumeration (C) of all data covering the pairs of W; returns the report text."""
    n = P.n
    lines = [str(n), " ".join(map(str, P.tau))]
    for x in range(n):
        lines.append("".join("1" if P.A[x, y] else "0" for y in range(n)))
    lines.append(str(len(W))); lines.append(" ".join(map(str, W)))
    lines.append(f"{kmax0} {kmax1}")
    out = subprocess.run([os.path.join(HERE, "datum_enum")], input="\n".join(lines) + "\n", capture_output=True, text=True)
    assert out.returncode == 0, out.stderr
    return out.stdout

def parse(report):
    head = report.splitlines()[0].replace("|", " ").split()
    return dict(data=int(head[1]), rigid=int(head[3]), count=int(head[5]), data1=int(head[8]), count1=int(head[10]))
