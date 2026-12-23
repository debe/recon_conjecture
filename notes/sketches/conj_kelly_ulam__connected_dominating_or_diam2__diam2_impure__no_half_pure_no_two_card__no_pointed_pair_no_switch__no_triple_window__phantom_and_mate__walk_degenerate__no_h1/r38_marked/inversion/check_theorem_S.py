# Regression test of the bookkeeping in Theorem S on one hand-built graph, J = P4[P4].
# For three explicit C, every A, B in Omega and every split-rigid R of block 1: whenever there
# are V and marked isomorphisms f1 : X_A[U] -> X_B[V], f2 : X_A[R] -> X_B[W-V], the pair {B,C}
# must be Gamma-equivalent to one of the candidates of Theorem S. Also reports how often the
# split witness exists for a pair that is NOT equivalent to {A,C} (the alternative of (S2)).
import itertools
from check_split_rigid import lexP4, embeddings
n,adj=lexP4([(0,1),(1,2),(2,3)],4)
auts=embeddings(adj,n,list(range(n)))
W=frozenset(range(n))
def im(g,X): return frozenset(g[v] for v in X)
def equiv(P,Q):
    P=frozenset(P); 
    return any(frozenset((im(g,Q[0]),im(g,Q[1])))==P for g in auts)
def small_isos(X,Y):
    X=list(X); out=[]
    for p in itertools.permutations(list(Y)):
        if all(adj[X[i]][X[j]]==adj[p[i]][p[j]] for i in range(len(X)) for j in range(i)):
            out.append(dict(zip(X,p)))
    return out
Rs=[[4,7],[5,6],[4,5,6],[4,5,7]]
Cs=[[0,1,4,5,8,10,13],[0,4,5,9,10,15],[1,4,6,8,9,12]]
tot=wit=alt=0
for Cl in Cs:
    C=frozenset(Cl); Om=sorted({im(g,C) for g in auts},key=sorted)
    print('C=',Cl,'|Omega|=',len(Om))
    for R in Rs:
        Rf=frozenset(R); U=sorted(W-Rf)
        embs=embeddings(adj,n,U)
        autR=small_isos(R,R)
        for A in Om:
            if A==C: continue
            cands=[]
            for h in autR:
                hA=frozenset(h[v] for v in A&Rf); hC=frozenset(h[v] for v in C&Rf)
                cands.append(((A-Rf)|hA,(C-Rf)|hC))
                if len(hA)==len(hC): cands.append(((A-Rf)|hC,(C-Rf)|hA))
            for B in Om:
                tot+=1
                found=False
                for e in embs:
                    f=dict(zip(U,e)); V=frozenset(e)
                    fa=frozenset(f[v] for v in A if v in f); fc=frozenset(f[v] for v in C if v in f)
                    if {fa,fc}!={B&V,C&V}: continue
                    comp=W-V
                    for f2 in small_isos(R,comp):
                        ga=frozenset(f2[v] for v in A&Rf); gc=frozenset(f2[v] for v in C&Rf)
                        if {ga,gc}=={B&comp,C&comp}: found=True; break
                    if found: break
                if found:
                    wit+=1
                    assert any(equiv((B,C),c) for c in cands), (Cl,R,sorted(A),sorted(B))
                    if not equiv((B,C),(A,C)): alt+=1
print('triples (R,A,B) tested:',tot,' with a split witness:',wit,' of which not equivalent to {A,C}:',alt)
