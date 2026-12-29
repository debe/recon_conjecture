# exhaustive on all graphs with n<=7 (networkx atlas): SchurianNoRung2 r (r=1,2,3,4) literally; degree-level rung 2
import sys,itertools,networkx as nx
from iso import *
from collections import Counter
def auts(A):
    n=len(A);res=[]
    deg=[bin(x).count('1') for x in A]
    def rec(f):
        k=len(f)
        if k==n:res.append(tuple(f));return
        for b in range(n):
            if b not in f and deg[b]==deg[k] and all((A[i]>>k&1)==(A[f[i]]>>b&1) for i in range(k)):rec(f+[b])
    rec([]);return res
part,parts=int(sys.argv[1]),int(sys.argv[2]); st=Counter(); ex={}
for num,g in enumerate(nx.graph_atlas_g()):
    n=g.number_of_nodes()
    if n<1 or num%parts!=part: continue
    A=[sum(1<<w for w in g[v]) for v in range(n)]; Au=auts(A)
    for r in range(1,min(n,5)):
        orb={}
        for R in itertools.combinations(range(n),r):
            if R in orb: continue
            for p in Au: orb[tuple(sorted(p[x] for x in R))]=R
        ds={}
        for R in orb: ds.setdefault(tuple(sorted(bin(x).count('1') for x in sub(A,set(R)))),[]).append(R)
        reps=set(orb.values())
        for l in ds.values():
            for R in l:
                if R not in reps: continue
                for Q in {orb[x] for x in l}:
                    if Q==orb[R]: continue
                    if all(any(orb[tuple(sorted(Z))]==Q for Z in itertools.combinations(R+(t,),r)) for t in range(n) if t not in R):
                        ok=iso(sub(A,set(R)),sub(A,set(Q))) is not None
                        st[(r,'trigger, iso' if ok else 'COUNTEREXAMPLE')]+=1
                        if not ok: ex.setdefault(r,(nx.to_graph6_bytes(g,header=False).decode().strip(),R,Q,n))
print(part,dict(st),ex)
