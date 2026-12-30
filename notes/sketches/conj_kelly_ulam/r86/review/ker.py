import sys
from isolib import *
from sympy import Matrix
for p in sys.argv[1:]:
    n,t,A=read(p);B=twist(n,t,A,0,2);orb=sorted({min(v,t[v]) for v in range(n)});w=[1]*n;R=[]
    for _ in orb:
        R.append([w[o]*(2 if t[o]!=o else 1) for o in orb]);w=[sum(w[y] for y in range(n) if A[x]>>y&1) for x in range(n)]
    d=[bin(a).count('1') for a in A]
    R+=[[int(d[o]==k)*(2 if t[o]!=o else 1) for o in orb] for k in set(d)]
    N=Matrix(R).nullspace();print(p,'defect',len(N),'KisoG',bool(isos(B,A,range(n))))
    for v in N: print('   kernel (value per vertex of orbit):',{o:str(x) for o,x in zip(orb,v) if x})
    for f in isos(B,A,[x for x in range(n) if x!=0],4): print('   f(1)=',f[1],cyc(f))
