#!/usr/bin/env python3
"""Is RingSettingFEmpty contradictory for a silly reason?  For each (e,f) with max <= 1: a graph with ALL
hypotheses of the setting except aligned cards (hc), checked verbatim: tau a fixed-point-free involutive
automorphism, integral H1 (walk + degree vectors separate the orbits), Q inside M, the digons and the four
windings cycles, windings Q-odd, no Q-odd cycle of M shorter than l, the Q-odd l-cycles exactly the windings,
Q not a cut.  Prints how many of the n vertex pairs of cards agree (hc needs all).  Exact arithmetic."""
import itertools, random, sys
from fractions import Fraction
import networkx as nx

def rank(rows):
    rows=[[Fraction(x) for x in r] for r in rows]; r=0
    for c in range(len(rows[0])):
        p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]
        for i in range(r+1,len(rows)):
            if rows[i][c]:
                t=rows[i][c]/rows[r][c]; rows[i]=[a-t*b for a,b in zip(rows[i],rows[r])]
        r+=1
    return r

def ring(e,f):
    # lower vertices: b=B[0]..c=B[e], d=D[0]..a=D[f], x0,x1,y0,y1
    B=list(range(e+1)); D=list(range(e+1,e+f+2)); N=e+f+6; x=[N-4,N-3]; y=[N-2,N-1]
    a,b,c,d=D[-1],B[0],B[-1],D[0]
    W=lambda s,t:[a,x[s]]+B+[y[t]]+D[:-1]
    M=set()
    for s in (0,1):
        for t in (0,1):
            z=W(s,t); M|={frozenset((z[i],z[(i+1)%len(z)])) for i in range(len(z))}
    Q={frozenset((a,x[0])),frozenset((a,x[1]))}
    return N,M,Q,W,x,y,(a,b,c,d)

def cyc_edges(z): return frozenset(frozenset((z[i],z[(i+1)%len(z)])) for i in range(len(z)))

def build(N,M,sign,full,inner):
    n=2*N; A=[[0]*n for _ in range(n)]
    def add(u,v): A[u][v]=A[v][u]=1
    for p in M:
        i,j=tuple(p)
        if sign[p]>0: add(i,j); add(i+N,j+N)
        else: add(i,j+N); add(j,i+N)
    for i,j in full:
        for u in (i,i+N):
            for v in (j,j+N): add(u,v)
    for i in inner: add(i,i+N)
    return A

def h1_walks(A,N,m):
    n=2*N; w=[1]*n; rows=[]
    for _ in range(m):
        rows.append(w[:N]); w=[sum(w[v] for v in range(n) if A[u][v]) for u in range(n)]
    return rows

random.seed(86)
for e,f in ((0,0),(0,1),(1,0),(1,1)):
    N,M,Q,W,x,y,_=ring(e,f); l=e+f+4
    H=nx.Graph([tuple(p) for p in M])
    cycles=list(nx.simple_cycles(H))
    odd=[z for z in cycles if len(cyc_edges(z)&Q)%2]
    winds={cyc_edges(W(s,t)) for s in (0,1) for t in (0,1)}
    assert len(winds)==4 and all(len(z)==l and len(set(z))==l for z in (W(s,t) for s in (0,1) for t in (0,1)))
    assert min(map(len,odd))==l and {cyc_edges(z) for z in odd if len(z)==l}==winds
    assert any(len(cyc_edges(z)&Q)%2 for z in cycles)          # hence Q is not a cut
    others=[(i,j) for i in range(N) for j in range(i) if frozenset((i,j)) not in M]
    best=None
    for _ in range(4000):
        sign={p:1 for p in M}
        a=_dummy=None
        # product sign pattern: route x0 negative, route y0 negative
        for z,p in ((x[0],None),(y[0],None)):
            q=next(q for q in M if z in q); sign[q]=-1
        full=[o for o in others if random.random()<.4]; inner=[i for i in range(N) if random.random()<.4]
        A=build(N,M,sign,full,inner)
        rows=h1_walks(A,N,N)
        if rank(rows)==N:
            score=max(rows[-1])
            if best is None or score<best[0]: best=(score,sign,full,inner,A,rows)
    if best is None: print((e,f),"no H1 instance found"); continue
    score,sign,full,inner,A,rows=best; n=2*N
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((u,v) for u in range(n) for v in range(u) if A[u][v])
    s2={p:(-s if p in Q else s) for p,s in sign.items()}
    K0=build(N,M,s2,full,inner); K=nx.Graph(); K.add_nodes_from(range(n)); K.add_edges_from((u,v) for u in range(n) for v in range(u) if K0[u][v])
    def card(X,v): Y=X.copy(); Y.remove_node(v); return Y
    ok=sum(nx.is_isomorphic(card(G,v),card(K,v)) for v in range(n))
    print(f"(e,f)={(e,f)} n={n} l={l}: all hypotheses except hc hold; cards aligned at {ok}/{n} vertices; walk rank {N}; max walk entry {score}")
    print("  neg blocks",[tuple(sorted(p)) for p in M if sign[p]<0]," full",full," inner",inner)
    print("  M",sorted(tuple(sorted(p)) for p in M)," Q",sorted(tuple(sorted(p)) for p in Q))
    print("  walk rows",rows)
