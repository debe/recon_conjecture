# independent check of the two recurrences and the pole formula (exact arithmetic)
import random
from fractions import Fraction as Q
from itertools import permutations,combinations,product
def solve(M,b):
    n=len(M);M=[r[:]+[v] for r,v in zip(M,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0);M[i],M[p]=M[p],M[i]
        M[i]=[v/M[i][i] for v in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:M[r]=[a-M[r][i]*b for a,b in zip(M[r],M[i])]
    return [r[-1] for r in M]
t=Q(23)
def xs(A):
    n=len(A);return solve([[(t if i==j else 0)-Q(A[i][j]) for j in range(n)] for i in range(n)],[Q(1)]*n)
def inj(F,G):
    k=len(F)
    for p in permutations(range(len(G)),k):
        if all(G[p[a]][p[b]]==F[a][b] for a in range(k) for b in range(a)):yield p
def W(F,e,G,x):
    s=Q(0)
    for p in inj(F,G):
        v=Q(1)
        for a,i in enumerate(p):v*=x[i]**e[a]
        s+=v
    return s
def ext(F,J):
    k=len(F);return [r+[int(a in J)] for a,r in enumerate(F)]+[[int(a in J) for a in range(k)]+[0]]
def rg(n):
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):A[i][j]=A[j][i]=random.randint(0,1)
    return A
random.seed(5);c=0
for _ in range(25):
    n=random.choice([4,5,6]);G=rg(n);x=xs(G);k=random.randint(1,min(3,n-1));F=rg(k);xF=xs(F)
    Js=[J for r in range(k+1) for J in combinations(range(k),r)]
    one=[1]*k
    assert (sum(x)-sum(xF))*W(F,one,G,x)==sum((1+sum(xF[a] for a in J))*W(ext(F,J),one+[1],G,x) for J in Js)
    e=[random.randint(1,2) for _ in range(k)]
    for a in range(k):
        up=lambda b:[v+(i==b) for i,v in enumerate(e)]
        assert t*W(F,up(a),G,x)==W(F,e,G,x)+sum(W(F,up(b),G,x) for b in range(k) if F[a][b])+sum(W(ext(F,J),e+[1],G,x) for J in Js if a in J)
    c+=1
print("ok",c)
