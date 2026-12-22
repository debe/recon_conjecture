import sympy as sp, itertools
lam=sp.symbols('lam')
def charpoly(M): return sp.expand((lam*sp.eye(M.shape[0])-M).det())
def build(AJ,A,C,eps):
    m=AJ.shape[0]; M=sp.zeros(m+2,m+2)
    M[2:,2:]=AJ
    for u in A: M[0,2+u]=M[2+u,0]=1
    for u in C: M[1,2+u]=M[2+u,1]=1
    M[0,1]=M[1,0]=eps
    return M
# test 1: J=C6, C={0,1}, A={2,3}, eps=1
m=6; AJ=sp.zeros(m,m)
for i in range(m): AJ[i,(i+1)%m]=AJ[(i+1)%m,i]=1
C=[0,1];A=[2,3];eps=1
G=build(AJ,A,C,eps)
R=(lam*sp.eye(m)-AJ).inv()
one=lambda S: sp.Matrix([1 if i in S else 0 for i in range(m)])
r=(one(C).T*R*one(C))[0]; rA=(one(A).T*R*one(A))[0]; q=(one(A).T*R*one(C))[0]
print('rA==rC', sp.simplify(r-rA)==0)
print('formula', sp.simplify(charpoly(G)-charpoly(AJ)*((lam-r)**2-(eps+q)**2))==0)
# matching identity on same example: m_k(G) decomposition
def matchings(M):
    n=M.shape[0]; E=[(i,j) for i in range(n) for j in range(i+1,n) if M[i,j]]
    cnt={}
    def rec(idx,used,k):
        cnt[k]=cnt.get(k,0)+1
        for t in range(idx,len(E)):
            i,j=E[t]
            if i not in used and j not in used: rec(t+1,used|{i,j},k+1)
    rec(0,frozenset(),0); return cnt
def sub(M,rem):
    keep=[i for i in range(M.shape[0]) if i not in rem]; return M.extract(keep,keep)
mG=matchings(G)
for k in range(0,5):
    mk=lambda M,j: matchings(M).get(j,0) if j>=0 else 0
    rhs=mk(AJ,k)+sum(mk(sub(AJ,[u]),k-1) for u in A)+sum(mk(sub(AJ,[v]),k-1) for v in C)+eps*mk(AJ,k-1)+sum(mk(sub(AJ,[u,v]),k-2) for u in A for v in C if u!=v)
    print(k,mG.get(k,0),rhs)
