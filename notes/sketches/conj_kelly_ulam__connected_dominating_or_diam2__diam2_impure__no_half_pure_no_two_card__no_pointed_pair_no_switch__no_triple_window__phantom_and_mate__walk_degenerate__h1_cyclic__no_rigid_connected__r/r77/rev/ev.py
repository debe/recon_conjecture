# reviewer's own evaluator (r77rev). exact integer / Fraction arithmetic.
import itertools, sys
import networkx as nx
from fractions import Fraction as F
from networkx.algorithms.isomorphism import GraphMatcher as GM
def adj(G):
    n=len(G); return [[int(G.has_edge(i,j)) for j in range(n)] for i in range(n)]
def mm(A,B):
    n=len(A); Bt=list(zip(*B)); return [[sum(x*y for x,y in zip(r,c)) for c in Bt] for r in A]
def powers(A,L):
    n=len(A); P=[[int(i==j) for j in range(n)] for i in range(n)]; o=[P]
    for _ in range(L): P=mm(P,A); o.append(P)
    return o
def conv(a,b): 
    L=len(a); return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(L)]
class W:
    def __init__(s,G):
        s.G=G; s.n=n=len(G); s.A=adj(G); L=3*n+3; s.L=L
        s.P=powers(s.A,L)
        s.R=lambda x,y:[p[x][y] for p in s.P]
        s.N=[[sum(p[x]) for p in s.P] for x in range(n)]
        s.deg=[sum(r) for r in s.A]
        s.D=[s.R(x,x) for x in range(n)]
    def move(s,t,w,y):
        d=[a-b for a,b in zip(s.N[y],s.N[w])]
        lhs=[2*c for c in conv(conv(s.R(w,t),s.N[t]),d)]
        a=conv(conv(s.N[t],s.N[t]),[p-q for p,q in zip(s.D[y],s.D[w])]); b=conv(conv(d,d),s.D[t])
        return all(l==p-q for l,p,q in zip(lhs,a,b))
    def moves(s,t,first=False):
        o=[]
        for w in range(s.n):
            for y in range(s.n):
                if w!=t and y!=t and s.deg[w]!=s.deg[y] and s.deg[y]-s.deg[w]==1-2*s.A[w][t] and s.move(t,w,y):
                    o.append((w,y))
                    if first: return o
        return o
    def wmf(s): return [t for t in range(s.n) if not s.moves(t,True)]
def rowbasis(rows):
    B=[];pv=[]
    for r in rows:
        r=[F(x) for x in r]
        for b,p in zip(B,pv):
            if r[p]: 
                c=r[p]; r=[x-c*y for x,y in zip(r,b)]
        p=next((i for i,x in enumerate(r) if x),None)
        if p is None: continue
        c=r[p]; r=[x/c for x in r]
        for i,b in enumerate(B):
            if b[p]: c=b[p]; B[i]=[x-c*y for x,y in zip(b,r)]
        B.append(r);pv.append(p)
    return B,pv
def walkdeg(A,dele=None):
    n=len(A); M=[[0 if dele in(i,j) else A[i][j] for j in range(n)] for i in range(n)]
    w=[1]*n; rows=[w]
    for _ in range(n): w=[sum(a*b for a,b in zip(r,w)) for r in M]; rows.append(w)
    dg=[sum(r) for r in M]
    for d in set(dg): rows.append([int(x==d) for x in dg])
    return rows
def kernel(rows,n):
    B,pv=rowbasis(rows); free=[j for j in range(n) if j not in pv]; K=[]
    for f in free:
        v=[F(0)]*n; v[f]=F(1)
        for b,p in zip(B,pv): v[p]=-b[f]
        K.append(v)
    return K
def wr_witness(A,x):
    """nonzero delta violating WR at x or None (enumeration over free coordinates of the row space)"""
    n=len(A); rows=walkdeg(A,x)+[[int(i==x) for i in range(n)]]
    B,pv=rowbasis(rows); free=[j for j in range(n) if j not in pv]
    val=lambda y:(0,-1) if A[x][y] else (0,1)
    for c in itertools.product(*[val(f) for f in free]):
        if not any(c): continue
        d=[0]*n
        for f,v in zip(free,c): d[f]=v
        ok=True
        for b,p in zip(B,pv):
            v=-sum(b[f]*z for f,z in zip(free,c) if z)
            if p==x: ok= v==0
            elif v not in val(p): ok=False
            if not ok: break
            d[p]=int(v)
        if ok: return d
    return None
def h1inv(G):
    n=len(G);A=adj(G);K=kernel(walkdeg(A),n); o=[]
    for m in GM(G,G).isomorphisms_iter():
        if all(m[m[x]]==x for x in m) and all(f[m[x]]==-f[x] for f in K for x in range(n)): o.append([m[x] for x in range(n)])
    return o,len(K)
def MG(G,t):
    M=nx.Graph(); R=[i for i in range(len(G)) if i<t[i]]; M.add_nodes_from(R)
    M.add_edges_from((i,j) for i,j in itertools.combinations(R,2) if G.has_edge(i,j)!=G.has_edge(i,t[j])); return M
def wd(G,inv):
    """walk_diag membership"""
    n=len(G)
    for t in inv:
        M=MG(G,t); R=sorted(M); ix={r:i for i,r in enumerate(R)}; E=list(M.edges()); m=len(R)
        B=[[int(G.has_edge(a,b))-int(G.has_edge(a,t[b])) for b in R] for a in R]
        dg=lambda X:[[p[i][i] for i in range(m)] for p in powers(X,m)] if m else []
        d0=dg(B); good=True
        for s in itertools.product((1,-1),repeat=len(E)):
            C=[r[:] for r in B]
            for e,z in zip(E,s):
                i,j=ix[e[0]],ix[e[1]]; C[i][j]*=z; C[j][i]*=z
            if dg(C)!=d0: continue
            H=nx.Graph(); H.add_nodes_from(R)   # Q cut <=> parity-consistent colouring
            col={}
            cut=True
            for r in R:
                if r in col: continue
                col[r]=0; st=[r]
                while st:
                    a=st.pop()
                    for b in M[a]:
                        z=s[next(k for k,e in enumerate(E) if set(e)=={a,b})]
                        c=col[a]^(z==-1)
                        if b not in col: col[b]=c; st.append(b)
                        elif col[b]!=c: cut=False
            if not cut: good=False;break
        if good: return True
    return False
def dwc1(G): return len(kernel(walkdeg(adj(G)),len(G)))<=1
def positives(G):
    n=len(G); C=nx.complement(G)
    inv,k=h1inv(G)
    return dict(conn=nx.is_connected(G),coconn=nx.is_connected(C),diam=nx.is_connected(G) and nx.is_connected(C) and nx.diameter(G)<=2 and nx.diameter(C)<=2,H1=inv,ker=k,cyc=bool(inv) and all(not nx.is_forest(MG(G,t)) for t in inv))
def g6(s): return nx.from_graph6_bytes(s.encode())
