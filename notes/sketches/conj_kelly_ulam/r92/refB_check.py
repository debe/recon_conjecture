# Exact spot checks of algebraic steps in Sections 6-10 (identities and sign claims only; no evidence for the theorem).
from fractions import Fraction as F
from math import comb
import random, itertools
import sympy as sp
random.seed(1)
z=sp.symbols('z')
def mul(a,b,n=None):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def powser(c,m,N): # (c+h)^m through h^N, m any integer, c!=0
    r=[F(c)**m]
    for k in range(1,N+1): r.append(r[-1]*F(m-k+1,k)/c)
    return r
def res(u,K,a,m,i):
    N=m[i]-1; s=[F(0)]*(N+1)
    if a[i]==u:
        if K<=N: s[K]=F(1)
    else: s=powser(F(a[i]-u),K,N)
    for j in range(len(a)):
        if j!=i: s=mul(s,powser(F(a[i]-a[j]),-m[j],N))[:N+1]
    return s[N]
# Lemmas 8.1 / 8.2
c1=c2=hit=0
for _ in range(6000):
    r=random.choice([2,3,4]); a=sorted(random.sample(range(-6,7),r)); m=[random.randint(1,4) for _ in a]; B=sum(m)
    u=F(random.randint(-16,16),random.choice([1,2,3])); K=random.randint(0,B-2)
    if u not in a:
        c1+=1
        if all(res(u,K,a,m,i)==0 for i in range(r)):
            hit+=1; assert K>0 and r==2 and a[0]<u<a[1]
    if r<4:
        c2+=1; assert any(res(u,B+random.randint(0,4),a,m,i)!=0 for i in range(r))
print('8.1',c1,'zero-residue instances',hit,' 8.2',c2)
# (10) and the derivative fact of 7.1
for _ in range(25):
    l=random.randint(2,6); b=random.sample([x for x in range(-7,9) if x],l); s=random.randint(1,l)
    Q=sp.expand(sp.prod([z-x for x in b])); C=sum(Q.coeff(z,k)*z**k for k in range(s))
    rhs=z**(s-1)/Q*sum(x*sp.expand(sp.cancel(Q/(z-x))).coeff(z,s-1)/(z-x) for x in b)
    assert sp.cancel(sp.diff(C/Q,z)-rhs)==0
cnt=0
for _ in range(60):
    l=random.randint(2,6); b=random.sample(range(-9,10),l); k=random.randint(1,l-1)
    Q=sp.expand(sp.prod([z-x for x in b]))
    for rt in sp.Poly(sp.diff(Q,z,k),z).nroots(n=40):
        sg={sp.sign(sp.re(sp.diff(sp.expand(sp.cancel(Q/(z-x))),z,k).subs(z,rt))) for x in b}
        assert len(sg)==1 and 0 not in sg; cnt+=1
print('(10) ok; derivative fact at',cnt,'roots')
# mu formula in 8.3, telescoping in 10.1
for a in range(2,7):
    for b in range(2,7):
        f=lambda mu:(powser(F(-3),-b,a-1)[a-2]+(0-mu)*powser(F(-3),-b,a-1)[a-1])
        assert f(F(3*(a-1),a+b-2))==0
al,be=sp.Integer(2),sp.Integer(5)
for l in range(1,8):
    for s in range(1,l+1):
        for u in range(0,s):
            h=sp.Poly(sp.expand((z**u)*(z+al-be)**(l-u-1)),z); q=sp.Poly(sp.expand((z+al-be)*h.as_expr()),z)
            v=sum(q.coeff_monomial(z**k)*(be-al)**k for k in range(s))
            assert v==-(be-al)**s*h.coeff_monomial(z**(s-1))!=0
# parameter arithmetic: (12)-(15), case list of 6.2 (ranges p<=40)
cases=set(); orders=set(); D6=set()
for p in range(3,41):
  for s in range(1,45):
    for de in (0,1):
      q=min(p,2*s+1+2*de)
      for e in range(0,6):
        for m in range(2*p+5,3*q+8):
          n=m+e; J=(n-q-2)//2; N=n-1-q
          if n<14: continue
          for D in range(1,8):
            if D==1 and e<=1: continue
            if m>=2*p+2*s+1 and N+J-de<=m-D-1:
              cases.add((de,e,D)); d=(3+e)*(D-1); bm=m//D
              assert n-q-d>=bm
              b=q-e-J+2-D
              if b>=2: D6.add((e,D,b,J-q)); assert p==q and m<2*p+2*s+3
          if de==0 and J<=q-e-1 and m>=2*p+2*s-1:
              if m==2*p+2*s-1: continue
              assert e==0; j=n-2*p-2*s; orders.add((n-3*q,J-q,2*(p-q)+(2*s+1-q)+j,j))
print('6.2 cases (delta,e,D):',sorted(cases),' after drop (e,D,b,J-q):',D6)
print('(n-3q,J-q,slack,j):',sorted(orders))
# level-count step in 9.2
for De in (2,3):
    for r in range(4,2*De+2):
        for S in itertools.combinations(range(2*De+1),r):
            assert any((y-x)*(w-y)*(w-x)%(De*De) for x,y,w in itertools.combinations(S,3))
print('9.2 levels ok')
# section 10: 2Ax^2 = Ex^2+..., Ex=(2t+1)x-..., Y expansion, checked with A'=A on random graphs (identities linear in A+A')
for _ in range(5):
    n=6; A=sp.zeros(n); t=sp.Integer(17)
    for i in range(n):
        for j in range(i): A[i,j]=A[j,i]=random.randint(0,1)
    o=sp.ones(n,1); x=(t*sp.eye(n)-A).LUsolve(o); E=2*A-(sp.ones(n)-sp.eye(n)); sq=lambda v:v.applyfunc(lambda y:y*y)
    assert E*x==(2*t+1)*x-(2+sum(x))*o and 2*A*sq(x)==E*sq(x)+sum(sq(x))*o-sq(x)
    X=t**2*x-t*o; assert t**2*A*sq(x)==2*X-A*o+A*sq(X)/t**2
print('matrix identities ok')
