# Witness for the regime of deg_inner_instance_ind / pm_stage1 (round 60 review).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools, numpy as np, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from sympy import Matrix
n=14; p=7
E=[(0,1),(0,4),(0,7),(0,8),(0,10),(1,5),(1,7),(1,12),(1,13),(2,3),(2,4),(2,6),(2,9),(2,10),(2,11),(2,12),(3,7),(3,9),(3,11),(3,12),(4,6),(4,9),(4,10),(4,11),(4,13),(5,6),(5,8),(5,9),(5,10),(5,12),(5,13),(6,8),(6,11),(6,12),(6,13),(7,8),(7,11),(8,12),(9,10),(9,11),(9,13),(11,13),(12,13)]
G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
tau=lambda x: x+p if x<p else x-p
adj=lambda x,y: G.has_edge(x,y)
# H1 parts 1,2 (Lean definition, verbatim conditions)
assert all(tau(tau(x))==x for x in range(n))
assert all(adj(tau(x),tau(y))==adj(x,y) for x in range(n) for y in range(n))
A=Matrix(n,n,lambda i,j: 1 if adj(i,j) else 0)
deg=[G.degree(x) for x in range(n)]
w=[Matrix([1]*n)]
for k in range(n+1): w.append(A*w[-1])   # wv G k, k<=n+1 (Cayley-Hamilton: enough)
kry=Matrix.hstack(*w).rank()
r=next(r for r in range(1,n+2) if Matrix.hstack(*w[:r]).rank()==kry)
inds=[Matrix([1 if deg[x]==d else 0 for x in range(n)]) for d in sorted(set(deg))]
ns=Matrix.hstack(*(w+inds)).T.nullspace()
h1=all(all(v[tau(x)]==-v[x] for x in range(n)) for v in ns)
D=len(set(deg))
print('n',n,'edges',G.number_of_edges(),'graph6',nx.to_graph6_bytes(G,header=False).decode().strip())
print('degrees',sorted(set(deg)),'D =',D,' Krylov dim =',kry,' minimal r with KrylovBound =',r)
print('H1 (part 3, exact nullspace over Q):',h1,' dim W-perp =',len(ns),' rank W =',n-len(ns),' orbits =',n-p)
print('regime 1+3D+r<=n:',1+3*D+r,'<=',n,1+3*D+r<=n,'; 1+4D<=n:',1+4*D<=n)
# KrylovBound G r false for r-1 (so r is sharp), true for r
print('KrylovBound false at r-1:', Matrix.hstack(*w[:r-1]).rank()<kry)
Gc=nx.complement(G)
print('connected G, Gc:',nx.is_connected(G),nx.is_connected(Gc),' diam G =',nx.diameter(G),' diam Gc =',nx.diameter(Gc))
# automorphisms
auts=list(GraphMatcher(G,G).isomorphisms_iter())
invs=[a for a in auts if all(a[a[x]]==x for x in range(n)) and any(a[x]!=x for x in range(n))]
print('|Aut| =',len(auts),' nontrivial involutions =',len(invs))
def h1_of(t):
    return all(all(v[t[x]]==-v[x] for x in range(n)) for v in ns)
def mg(t):
    M=nx.Graph(); reps=[i for i in range(n) if i<t[i]]; M.add_nodes_from(reps)
    for i in reps:
        for j in reps:
            if i!=j and (adj(i,j)!=adj(i,t[j])): M.add_edge(i,j)
    return M
for t in invs:
    M=mg(t)
    print(' involution',[t[x] for x in range(n)],'H1:',h1_of(t),' MG edges',M.number_of_edges(),
          ' MG acyclic:',nx.is_forest(M),' girth-ish cycle basis lengths',sorted(len(c) for c in nx.cycle_basis(M)),
          ' MG diam',nx.diameter(M) if nx.is_connected(M) else 'disc')
# s': least s such that rooted hom-count vectors of patterns on <= s vertices span the tau-invariant space
An=np.array([[1 if adj(i,j) else 0 for j in range(n)] for i in range(n)],dtype=np.int64)
def rooted(F,root):
    k=F.number_of_nodes(); nodes=list(F.nodes()); others=[v for v in nodes if v!=root]
    vec=np.zeros(n,dtype=np.int64)
    for x in range(n):
        for img in itertools.product(range(n),repeat=k-1):
            phi=dict(zip(others,img)); phi[root]=x
            if all(An[phi[a],phi[b]] for a,b in F.edges()): vec[x]+=1
    return vec
vecs=[]
from networkx.generators.atlas import graph_atlas_g
atlas=graph_atlas_g()
for s in range(1,6):
    for F in atlas:
        if F.number_of_nodes()!=s: continue
        if s==5 and F.number_of_edges()>6: continue  # keep it cheap; only needed if rank < 7 at s=4
        for root in F.nodes(): vecs.append(rooted(F,root))
    rk=Matrix(np.array(vecs).T.tolist()).rank()
    print("rooted patterns on <=",s,"vertices: span rank",rk,"(target",n-p,")")
    if rk==n-p: print("s' =",s); break
# WDCond (checked walk_diag module) for tau; the leaf excludes graphs with an H1 involution for
# which "diag tie of all powers of B^Q -> Q cut" holds (a weakening of WDCond).
from review_wd import wd_fails
print("WDCond counter-Q (None = WDCond holds, so G is NOT in the open leaf):", wd_fails(adj, n, [tau(x) for x in range(n)]))
