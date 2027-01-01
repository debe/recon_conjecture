# sanity check of the decomposition tr((X A_K)^L) - tr((X A_G)^L) = tr((X_I B^Q)^L) - tr((X_I B)^L)
# for a matching twist K = G^Q of a graph with an involutive automorphism (single graphs, exact arithmetic)
import random
from fractions import Fraction as Fr
def solve(M,b):
    n=len(M);M=[r[:]+[v] for r,v in zip(M,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0);M[i],M[p]=M[p],M[i]
        M[i]=[v/M[i][i] for v in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:M[r]=[a-M[r][i]*b for a,b in zip(M[r],M[i])]
    return [r[-1] for r in M]
def mul(A,B):
    n=len(A);return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def trpow(M,L):
    n=len(M);P=[[Fr(int(i==j)) for j in range(n)] for i in range(n)]
    for _ in range(L):P=mul(P,M)
    return sum(P[i][i] for i in range(n))
random.seed(7)
for trial in range(6):
    p=random.choice([3,4,5]);f=random.choice([0,1,2]);n=2*p+f
    A=[[0]*n for _ in range(n)]
    def se(a,b,v=1):A[a][b]=A[b][a]=v
    B=[[0]*p for _ in range(p)]
    for j in range(p):
        if random.random()<.5:se(2*j,2*j+1);B[j][j]=-1
        for k in range(j):
            r=random.choice(['e','c','m+','m-','m+','m-'])
            if r=='c':
                for a in (0,1):
                    for b in (0,1):se(2*j+a,2*k+b)
            elif r=='m+':se(2*j,2*k);se(2*j+1,2*k+1);B[j][k]=B[k][j]=1
            elif r=='m-':se(2*j,2*k+1);se(2*j+1,2*k);B[j][k]=B[k][j]=-1
        for u in range(2*p,n):
            if random.random()<.5:se(2*j,u);se(2*j+1,u)
    for u in range(2*p,n):
        for v in range(2*p,u):
            if random.random()<.5:se(u,v)
    edges=[(j,k) for j in range(p) for k in range(j) if B[j][k]!=0]
    Q=[e for e in edges if random.random()<.5]
    AK=[r[:] for r in A];BQ=[r[:] for r in B]
    for (j,k) in Q:
        BQ[j][k]=BQ[k][j]=-B[j][k]
        for a in (0,1):
            for b in (0,1):
                AK[2*j+a][2*k+b]=AK[2*k+b][2*j+a]=1-A[2*j+a][2*k+b]
    t=Fr(37)
    x=solve([[(t if i==j else 0)-Fr(A[i][j]) for j in range(n)] for i in range(n)],[Fr(1)]*n)
    xK=solve([[(t if i==j else 0)-Fr(AK[i][j]) for j in range(n)] for i in range(n)],[Fr(1)]*n)
    assert x==xK and all(x[2*j]==x[2*j+1] for j in range(p))
    XA=[[x[i]*A[i][j] for j in range(n)] for i in range(n)]
    XAK=[[x[i]*AK[i][j] for j in range(n)] for i in range(n)]
    XB=[[x[2*i]*B[i][j] for j in range(p)] for i in range(p)]
    XBQ=[[x[2*i]*BQ[i][j] for j in range(p)] for i in range(p)]
    for L in range(1,8):
        assert trpow(XAK,L)-trpow(XA,L)==trpow(XBQ,L)-trpow(XB,L),(trial,L)
    print("ok",trial,n,p,len(Q),[str(trpow(XBQ,L)-trpow(XB,L))[:12] for L in (3,4,5)])
