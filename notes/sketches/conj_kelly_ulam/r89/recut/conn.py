# connected unlabelled counts by (n,j) via log of bivariate series, compare with total number of two-block relations
from polya import T
from math import comb
import sys
from fractions import Fraction
n=24; J=75
tab={m:T(m,J) for m in range(1,n+1)}
# G(x,y)=exp(sum_k C(x^k,y^k)/k).  n*g_n = sum_{m} a_m g_{n-m}, a_m(y)=sum_{d|m} d*C_d(y^{m/d})
def mul(a,b):
    r=[0]*(J+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:J+1-i]):
                if y: r[i+j]+=x*y
    return r
Cn={};g={0:[1]+[0]*J}; g.update(tab)
A={}
for m in range(1,n+1):
    s=[m*x for x in g[m]]
    for k in range(1,m):
        p=mul(A[k],g[m-k]); s=[a-b for a,b in zip(s,p)]
    A[m]=s; c=s[:]
    for d in range(1,m):
        if m%d==0:
            for i,x in enumerate(Cn[d]):
                if x and i*(m//d)<=J: c[i*(m//d)]-=d*x
    Cn[m]=[x//m for x in c]
assert sum(Cn[6][:16])==112 and sum(Cn[7][:22])==853
for nn in (12,14,16,18,20,24):
    t=tab[nn]; best=min(((sum(t[k]*t[j-k] for k in range(1,j//2+1))/Cn[nn][j],j) for j in range(nn-1,min(J,nn*(nn-1)//4)+1)))
    print('n',nn,'min over layers of (#relations / #connected unknowns), layer',best,flush=True)
