from fractions import Fraction
from math import gcd, factorial, comb, log2
import sys
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield []; return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield [k]+p
def T(n,J):
    tot=[0]*(J+1); F=factorial(n)
    for p in parts(n):
        cyc={}
        for i,a in enumerate(p):
            for k in ([a]*((a-1)//2)): cyc[k]=cyc.get(k,0)+1
            if a%2==0: cyc[a//2]=cyc.get(a//2,0)+1
            for b in p[i+1:]:
                g=gcd(a,b); l=a*b//g; cyc[l]=cyc.get(l,0)+g
        z=1
        for k in set(p): z*=k**p.count(k)*factorial(p.count(k))
        w=F//z; poly=[0]*(J+1); poly[0]=1
        for l,m in cyc.items():
            new=[0]*(J+1)
            for t in range(0,min(m,J//l)+1):
                c=comb(m,t)
                for s in range(0,J-l*t+1): new[s+l*t]+=c*poly[s]
            poly=new
        for s in range(J+1): tot[s]+=w*poly[s]
    return [x//F for x in tot]
for n in (map(int,sys.argv[1:]) if __name__=="__main__" else ()):
    N=n*(n-1)//2; J=min(N//2,int(log2(factorial(n)))+8)
    t=T(n,J); out=[]
    for j in range(n-1,J+1):
        unk=t[j]  # all graphs; disconnected ones are few for j>>n (upper bound of unknowns)
        eq=sum(t[k]*t[j-k] for k in range(1,j//2+1))
        out.append((j,round(eq/unk,3)))
    print('n',n,'log2 n!',round(log2(factorial(n)),1),'eq/unknown by layer',out,flush=True)
