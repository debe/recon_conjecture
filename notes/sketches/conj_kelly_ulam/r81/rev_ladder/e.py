# 'iff' of section 1: F with automorphism pi (Z_m on r orbits), traces B, pi B ; G=F+B, K=F+pi B  (K mate of G, isomorphic). S=F+v(piB)+t(B)
import random,numpy as np
from collections import Counter
def allp(A,L):
    P=np.array([[int(i==j) for j in range(len(A))] for i in range(len(A))],dtype=object);o=[]
    for k in range(L): o.append(P);P=P.dot(A)
    return o
def pr(o,i): return tuple(X[i,i] for X in o)+tuple(X[i].sum() for X in o)
random.seed(1);cnt=Counter();best=None
for it in range(3000):
    m,r=random.choice([(3,2),(3,3),(4,2),(5,2)]);n=m*r
    A=np.zeros((n+2,n+2),dtype=object);A[:]=0
    for a in range(r):
        for b in range(a,r):
            for s in range(m):
                if (a==b and s==0) or random.random()<.5: continue
                for i in range(m):
                    x,y=a*m+i,b*m+(i+s)%m;A[x,y]=A[y,x]=1
    B=[w for w in range(n) if random.random()<.5];pi=lambda w:(w//m)*m+(w%m+1)%m
    v,t=n,n+1
    for w in B: A[t,w]=A[w,t]=1;A[v,pi(w)]=A[pi(w),v]=1
    o=allp(A,8);full=[pr(o,i) for i in range(n+2)]
    kv=[i for i in range(n+2) if i!=v];kt=[i for i in range(n+2) if i!=t]
    q=allp(A[np.ix_(kv,kv)],26);u=allp(A[np.ix_(kt,kt)],26)
    a=[pr(q,j) for j in range(n+1)];b=[pr(u,j) for j in range(n+1)]
    mate=a[n]==b[n] and Counter(a)==Counter(b)
    T=lambda z:Counter((full[w],tuple(X[w,z] for X in o)) for w in range(n+2))
    tri=T(v)==T(t);cnt[(mate,tri)]+=1
    if mate and not tri and (best is None or n<best[0]): 
        best=(n,sorted((i,j) for i in range(n+2) for j in range(i) if A[i,j]),'v',v,'t',t,'R_vv=R_tt',all(X[v,v]==X[t,t] for X in o),'N_v=N_t',full[v]==full[t],'first k where {(R_ww,N_w,R_wv)} differ',next(L for L in range(1,9) if Counter((pr(o[:L],w),tuple(X[w,v] for X in o[:L])) for w in range(n+2))!=Counter((pr(o[:L],w),tuple(X[w,t] for X in o[:L])) for w in range(n+2)))-1)
print(cnt);print(best)
