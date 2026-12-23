# Sanity check of the sign-twist normal form on ONE hand-built graph with a swap hypomorph.
import sympy as sp, itertools
n=7
E=[(0,1),(0,2),(1,3),(2,4),(3,5),(4,6),(3,4),(5,0),(6,0),(1,6),(2,5)]
A=sp.zeros(n,n)
for a,b in E: A[a,b]=A[b,a]=1
# tau = (1 2)(3 4)(5 6) automorphism?
tau=[0,2,1,4,3,6,5]
assert all(A[tau[i],tau[j]]==A[i,j] for i in range(n) for j in range(n))
def swapmat(u,v):
    P=sp.eye(n); P[u,u]=P[v,v]=0; P[u,v]=P[v,u]=1; return P
P=swapmat(3,4); B=P*A*P
print("B==A:",B==A)
# aligned hypomorph check: char polys of cards agree
x=sp.symbols('x')
for v in range(n):
    idx=[i for i in range(n) if i!=v]
    assert A.extract(idx,idx).charpoly(x)==B.extract(idx,idx).charpoly(x)
one=sp.ones(n,1)
W=sp.Matrix.hstack(*[A**k*one for k in range(n)])
WB=sp.Matrix.hstack(*[B**k*one for k in range(n)])
print("walk matrices equal:",W==WB,"rank",W.rank())
Wb=W.columnspace(); Wm=sp.Matrix.hstack(*Wb)
PW=Wm*(Wm.T*Wm).inv()*Wm.T; PU=sp.eye(n)-PW
Ub=sp.Matrix.hstack(*PU.columnspace())
# A restricted to U in basis Ub
AU=(Ub.T*Ub).inv()*Ub.T*A*Ub
cp=sp.factor(AU.charpoly(x).as_expr()); print("charpoly on U:",cp)
fl=sp.factor_list(AU.charpoly(x).as_expr())[1]
Bn=A*PW
for f,m in fl:
    assert m==1
    # projection onto ker f(A) cap U
    fA=sp.zeros(n,n); 
    co=sp.Poly(f,x).all_coeffs()
    for c in co: fA=fA*A+c*sp.eye(n)
    K=sp.Matrix.hstack(*[PU*k for k in fA.nullspace()]); K=sp.Matrix.hstack(*K.columnspace())
    Pf=K*(K.T*K).inv()*K.T
    fB=sp.zeros(n,n)
    for c in co: fB=fB*B+c*sp.eye(n)
    KB=sp.Matrix.hstack(*[PU*k for k in fB.nullspace()]); KB=sp.Matrix.hstack(*KB.columnspace())
    PfB=KB*(KB.T*KB).inv()*KB.T
    # find signing D with PfB = D Pf D
    found=None
    for s in itertools.product([1,-1],repeat=n-1):
        D=sp.diag(1,*s)
        if D*Pf*D==PfB and D*A*Pf*D==B*PfB: found=D; break
    print("factor",f,"signing",None if found is None else [found[i,i] for i in range(n)], "diag Pf",[Pf[i,i] for i in range(n)])
    Bn=Bn+found*A*Pf*found
print("normal form reproduces B:",Bn==B)
