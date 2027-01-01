# Referee checks for Sections 2-5 (exact arithmetic; own code, nothing from the supplement).
# A: sign rows in Lemma 4.2.  B: the end-row comparison.  C: Lemma 3.1 with B = A on small graphs.
# D: f_i^2 = p_i q - q_i p (Lemma 2.1).  E: identity T H^2 = 2QRH - Q^3 and residue limit (Lemma 4.1).
from itertools import combinations, product
from fractions import Fraction as Q
import random
def changes(row):
    c=0;s=[]
    for v in row:
        c+=v
        if c: s.append(1 if c>0 else -1)
    return sum(a!=b for a,b in zip(s,s[1:]))
tau=lambda j:(-1)**(j//2)
def flips(s): return [j for j in range(1,len(s)) if j%2==0 and s[j-1]!=s[j]]
def patterns(p,below):           # below = support nodes smaller than x_i
    l=p+1;out=[]
    for pos in combinations(range(2*l),l):
        s=[-1]*(2*l)
        for i in pos:s[i]=1
        if changes(s)<p-1:continue
        f=flips(s)
        if below==0: ok=(f==[])
        else:
            q=s.index(-s[0])+1   # first node of the sign lying entirely above x_i
            ok=len(f)==1 and 1<=f[0]<=q-1
        if ok: out.append(tuple(s))
    return out
for p in range(3,8):
    t=tuple(tau(j) for j in range(1,2*p+3)); u=tuple(-v if j in(0,2) else v for j,v in enumerate(t))
    neg=lambda s:tuple(-v for v in s)
    assert set(patterns(p,0))=={t,neg(t)}, p
    assert set(patterns(p,1))=={u,neg(u)}, p
print("A ok: row shapes are exactly the two stated, p=3..7")
def row(m,p,i,om):               # left end row i in {1,2}, omissions om
    sup=[k for k in range(1,m+1) if k!=i and k not in om]
    s=[tau(j) for j in range(1,len(sup)+1)]
    if sup[0]<i: s[0]*=-1;s[2]*=-1
    r=[0]*m
    for k,v in zip(sup,s): r[k-1]=v
    return r
def end(m,p,i,om):
    if i<=2:return row(m,p,i,om)
    return row(m,p,m+1-i,[m+1-k for k in om])[::-1]
def bad(m,p,rows):
    for a,b in combinations(rows,2):
        for e in(1,-1):
            w=[x+e*y for x,y in zip(a,b)]
            if any(w) and changes(w)<p-1:return True
    return False
for p in range(3,10):
    m=2*p+3; assert bad(m,p,[end(m,p,i,[]) for i in(1,2)])
    m=2*p+4; ends=(1,2,m-1,m); surv=[]
    for om in product(range(1,m+1),repeat=4):
        o=dict(zip(ends,om))
        if any(o[i]==i for i in ends):continue
        if any((o[i]==j)!=(o[j]==i) for i,j in combinations(ends,2)):continue
        if o[1] in(2,m) or o[m]==m-1:continue
        if not bad(m,p,[end(m,p,i,[o[i]]) for i in ends]):surv.append(om)
    assert not surv,(p,surv)
print("B ok: no end-row configuration survives m=2p+3, 2p+4, p=3..9")
def solve(M,b):
    n=len(M);M=[r[:]+[v] for r,v in zip(M,b)]
    for i in range(n):
        q=next(r for r in range(i,n) if M[r][i]!=0);M[i],M[q]=M[q],M[i]
        M[i]=[v/M[i][i] for v in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:M[r]=[a-M[r][i]*c for a,c in zip(M[r],M[i])]
    return [r[-1] for r in M]
def rank(R):
    R=[r[:] for r in R];k=0
    for c in range(len(R[0])):
        q=next((r for r in range(k,len(R)) if R[r][c]!=0),None)
        if q is None:continue
        R[k],R[q]=R[q],R[k]
        for r in range(k+1,len(R)):
            f=R[r][c]/R[k][c];R[r]=[a-f*b for a,b in zip(R[r],R[k])]
        k+=1
        if k==len(R):break
    return k
def det(M):
    M=[r[:] for r in M];n=len(M);d=Q(1)
    for i in range(n):
        q=next((r for r in range(i,n) if M[r][i]!=0),None)
        if q is None:return Q(0)
        if q!=i:M[i],M[q]=M[q],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i];M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return d
def xs(A,t):
    n=len(A);return solve([[(t if i==j else 0)-Q(A[i][j]) for j in range(n)] for i in range(n)],[Q(1)]*n)
def lem31(A):
    n=len(A);t=Q(101,3);x=xs(A,t)
    if len(set(x))<n:return None
    x2=[v*v for v in x]
    return rank([[Q(1)]*n,x,x2,[sum(A[i][j]*x2[j] for j in range(n)) for i in range(n)]])==4
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
cnt=0
for g in graph_atlas_g():
    if len(g)>=3:
        r=lem31(nx.to_numpy_array(g,dtype=int).tolist())
        if r is not None: cnt+=1; assert r
random.seed(1);c2=0
for _ in range(3000):
    n=random.randint(8,11);A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):A[i][j]=A[j][i]=random.randint(0,1)
    r=lem31(A)
    if r is not None:c2+=1;assert r
print("C ok: Lemma 3.1 with B=A:",cnt,"graphs n<=7 (all), ",c2,"random n=8..11")
for _ in range(60):
    n=random.randint(3,6);A=[[0]*n for _ in range(n)];t=Q(17,2)
    for i in range(n):
        for j in range(i):A[i][j]=A[j][i]=random.randint(0,1)
    N=[[(t if i==j else 0)-Q(A[i][j]) for j in range(n)] for i in range(n)];J=[[v+1 for v in r] for r in N]
    mn=lambda M,i:[[v for b,v in enumerate(r) if b!=i] for a,r in enumerate(M) if a!=i]
    p,q=det(N),det(J);x=xs(A,t)
    assert q-p==p*sum(x)
    for i in range(n):assert (p*x[i])**2==det(mn(N,i))*q-det(mn(J,i))*p
print("D ok")
for _ in range(200):
    y,z,h=[Q(random.randint(-9,9)) for _ in range(3)];U,V=y+z,y*z
    assert y**4-z**4==(y-z)*(U**3-2*U*V) and y**3-z**3==(y-z)*(U*U-V)
    q_,r_,t_=h*U,h*(U*U-V),h*(U**3-2*U*V);assert t_*h*h==2*q_*r_*h-q_**3
def lim(a,b,u,w):
    e=Q(1,10**7);X=[u+e*i for i in range(1,a+1)]+[w+e*i*i for i in range(1,b+1)]
    def dP(i):
        v=Q(1)
        for j,y in enumerate(X):
            if j!=i:v*=X[i]-y
        return v
    return sum(X[i]/dP(i) for i in range(a))/sum(1/dP(i) for i in range(a))
for a in range(2,6):
    for b in range(2,6):assert abs(lim(a,b,3,7)-(3+Q(4*(a-1),a+b-2)))<Q(1,1000)
print("E ok")
