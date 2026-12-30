#!/usr/bin/env python3
"""Round 90 CLOSE: check on the witness with all four A-cards agreeing that the composite of two card maps at
same-sign holes x1, x2, completed by x1 -> x2, is an automorphism of G - r (r the common image of the mate), fixes B
pointwise, and does NOT extend to G; same for an opposite-sign pair (flip of a and b).  usage: pi12_check.py FILE"""
import sys, ast, re, networkx as nx
txt = open(sys.argv[1]).read().splitlines()
E = ast.literal_eval(txt[0].split('edges', 1)[1].strip()); n = 1 + max(max(e) for e in E)
G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
f = {}
for l in txt[1:5]:
    m = re.match(r'\s*f_(\d+): (\{.*\})', l); f[int(m.group(1))] = ast.literal_eval(m.group(2))
def comp(x, xp):
    """f_xp^{-1} o f_x, completed by x -> xp; defined off r = f_x^{-1}(xp)."""
    inv = {w: v for v, w in f[xp].items()}
    r = next(v for v, w in f[x].items() if w == xp); rt = inv[x]
    pi = {v: inv[f[x][v]] for v in f[x] if v != r}; pi[x] = xp
    return r, rt, pi
for x, xp in ((0, 1), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)):
    r, rt, pi = comp(x, xp)
    dom = sorted(pi)
    iso = sorted(pi.values()) == [v for v in range(n) if v != rt] and all(G.has_edge(pi[u], pi[v]) == G.has_edge(u, v) for u in dom for v in dom if u != v)
    ext = all(G.has_edge(rt, pi[v]) == G.has_edge(r, v) for v in dom)
    print(f'holes {x},{xp}: removed hub vertex {r} -> {rt}; isomorphism G-{r} -> G-{rt}: {iso}; on A: {[pi.get(v) for v in range(4)]}; on B: {[pi[v] for v in range(4, 8)]}; extends to G: {ext}')
