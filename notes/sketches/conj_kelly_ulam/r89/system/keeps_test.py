"""Kill test for ExoticKeeps on a r88 witness: K = G^Q. For each hole z with card maps, all unpinned, list the pair
sets Z containing the pair of z whose matching graph M[Z] has all degrees even and an odd number of Q-blocks, and
test whether some card map q : G - z -> K - z keeps the pairs of Z off the hole.  usage: keeps_test.py <witness>"""
import sys, itertools, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
L=dict(l.split(' ',1) for l in open(sys.argv[1]).read().strip().split('\n'))
n=int(L['n']);tau=list(map(int,L['tau'].split()));nm=L['names'].split()
E={frozenset(map(int,e.split('-'))) for e in L['edges'].split()}
Q=[tuple(map(int,e.split('-'))) for e in L['Q'].split()]
G=[[int(frozenset((x,y)) in E) for y in range(n)] for x in range(n)]
K=[r[:] for r in G]
for p,q in Q:
    for x in (p,tau[p]):
        for y in (q,tau[q]): K[x][y]=K[y][x]=G[x][tau[y]]
P=[x for x in range(n) if x<tau[x]]
pid={x:i for i,x in enumerate(P)}; pid.update({tau[x]:i for i,x in enumerate(P)})
M=[[int(i!=j and G[P[i]][P[j]]!=G[P[i]][tau[P[j]]]) for j in range(len(P))] for i in range(len(P))]
Qp={frozenset((pid[a],pid[b])) for a,b in Q}
S=[]
for m in range(1,1<<len(P)):
    Z=[i for i in range(len(P)) if m>>i&1]
    if all(sum(M[i][j] for j in Z)%2==0 for i in Z) and sum(1 for e in Qp if e<=set(Z))%2: S.append(frozenset(Z))
def par(A,U): return sum(A[x][y] for x,y in itertools.combinations(U,2))%2
for Z in S[:200]:   # constancy of the parity on transversals, opposite in K
    vals={(par(G,U),par(K,U)) for U in itertools.product(*[(P[i],tau[P[i]]) for i in Z])} if len(Z)<=8 else set()
    assert len(vals)<=1 and all(a!=b for a,b in vals),(Z,vals)
print('pairs',len(P),'odd even-sets',len(S))
def gr(A,u):
    H=nx.Graph();H.add_nodes_from(v for v in range(n) if v!=u)
    H.add_edges_from((x,y) for x in range(n) for y in range(x) if A[x][y] and u not in(x,y));return H
for z in range(n):
    if tau[z]==z: continue
    maps=list(itertools.islice(GraphMatcher(gr(G,z),gr(K,z)).isomorphisms_iter(),500))
    if not maps: continue
    pinned=sum(q[tau[z]]==tau[z] for q in maps)
    Zs=[Z for Z in S if pid[z] in Z and len(Z)<n]
    def keep(q,Z):
        R=[x for i in Z if i!=pid[z] for x in (P[i],tau[P[i]])]
        return all(q[x] in R and q[tau[x]]==tau[q[x]] for x in R)
    bad=[Z for Z in Zs if not any(keep(q,Z) for q in maps)]
    print('hole',nm[z],'maps',len(maps),'pinned',pinned,'odd sets through z',len(Zs),'kept',len(Zs)-len(bad),
      'smallest not kept',[nm[P[i]] for i in min(bad,key=len)] if bad else None)
