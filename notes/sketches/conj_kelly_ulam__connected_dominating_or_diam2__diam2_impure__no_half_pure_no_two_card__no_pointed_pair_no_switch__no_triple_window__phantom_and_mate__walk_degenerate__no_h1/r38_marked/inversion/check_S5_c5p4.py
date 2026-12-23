# Regression test of Corollary S5 on J = C5[P4] (one hand-built graph), R = block 0, U = W - R.
# For explicit C, a few A in Omega and every B in Omega: if a split witness exists (V, marked
# isomorphisms X_A[U] -> X_B[V] and X_A[R] -> X_B[W-V]), then {B,C} must be equivalent to {A,C}.
# Also counts the pairs that pass the weaker "U-marginal" test of r35 Claim 13 (a marked
# embedding of X_A[U] into X_B exists) without being equivalent: these are the pairs that the
# complement type removes.
import itertools
from check_split_rigid import lexP4, embeddings
n,adj=lexP4([(i,(i+1)%5) for i in range(5)],5)
auts=embeddings(adj,n,list(range(n)))
W=frozenset(range(n)); R=[0,1,2,3]; Rf=frozenset(R); U=sorted(W-Rf)
embs=embeddings(adj,n,U)
print('|Aut|=',len(auts),' embeddings of J[U]:',len(embs))
def im(g,X): return frozenset(g[v] for v in X)
def small_isos(X,Y):
    X=list(X); out=[]
    for p in itertools.permutations(list(Y)):
        if all(adj[X[i]][X[j]]==adj[p[i]][p[j]] for i in range(len(X)) for j in range(i)):
            out.append(dict(zip(X,p)))
    return out
# explicit mark sets: (block,position) lists
def S(*bp): return frozenset(4*b+p for b,p in bp)
Cs=[S((0,0),(0,1),(1,1),(1,2),(2,0),(3,1)),  # the C of ../residual/check_c5p4.py
    S((0,0),(0,1),(1,0),(2,1),(3,3)), S((0,0),(1,1),(2,0),(2,2),(4,3)), S((0,0),(0,2),(1,0),(1,1),(2,3),(3,1))]
for C in Cs:
    Om=sorted({im(g,C) for g in auts},key=sorted)
    stab=[g for g in auts if im(g,C)==C]
    # representatives A of S-orbits on Omega - {C}
    reps=[]; seen=set()
    for A in Om:
        if A==C or A in seen: continue
        reps.append(A)
        for g in stab: seen.add(im(g,A))
    reps=reps[:12]
    rotC=frozenset((v+4)%20 for v in C)
    if rotC!=C and rotC not in reps: reps.append(rotC)   # A = rot(C)
    wit=marg=bad=0
    for A in reps:
        eqA={B for B in Om if any({im(g,A),im(g,C)}=={B,C} for g in auts)}
        for B in Om:
            m=False; w=False
            for e in embs:
                f=dict(zip(U,e)); V=frozenset(e)
                fa=frozenset(f[v] for v in A if v in f); fc=frozenset(f[v] for v in C if v in f)
                if {fa,fc}!={B&V,C&V}: continue
                m=True
                comp=W-V
                for f2 in small_isos(R,comp):
                    ga=frozenset(f2[v] for v in A&Rf); gc=frozenset(f2[v] for v in C&Rf)
                    if {ga,gc}=={B&comp,C&comp}: w=True; break
                if w: break
            if m and B not in eqA: marg+=1
            if w:
                wit+=1
                if B not in eqA: bad+=1
    print('C=',sorted(C),'|Omega|=',len(Om),' A tested:',len(reps),' split witnesses:',wit,
          ' non-equivalent with a split witness:',bad,' non-equivalent passing the U-marginal test only:',marg)
