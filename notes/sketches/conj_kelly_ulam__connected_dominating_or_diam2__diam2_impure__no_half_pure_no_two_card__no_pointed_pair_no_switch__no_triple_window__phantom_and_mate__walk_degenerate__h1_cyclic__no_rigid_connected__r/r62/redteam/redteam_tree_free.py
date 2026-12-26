import sys, itertools, numpy as np, networkx as nx

G = nx.from_graph6_bytes(open(sys.argv[1] if len(sys.argv) > 1 else 'w8.g6').read().strip().encode()); n=G.number_of_nodes()
tau=[x^1 if x<16 else x for x in range(n)]
reps=[x for x in range(16) if x<tau[x]]
MG=[(a,b) for a,b in itertools.combinations(reps,2) if G.has_edge(a,b)!=G.has_edge(a,b+1)]
Q={MG[0]}; print("Q =",Q,"(single MG edge; a single edge of K4,4 is never a cut? cycle through it is Q-odd)")
rep=[min(x,tau[x]) for x in range(n)]
K=G.copy()
for x in range(16):
    for y in range(16):
        if x<y and rep[x]!=rep[y] and tuple(sorted((rep[x],rep[y]))) in Q:
            if K.has_edge(x,y): K.remove_edge(x,y)
            else: K.add_edge(x,y)
AG=nx.to_numpy_array(G,nodelist=range(n),dtype=object); AK=nx.to_numpy_array(K,nodelist=range(n),dtype=object)
# rooted trees up to 9 vertices
trees={1:[()]}
def parts(rem,maxs,maxi):
    if rem==0: yield (); return
    for s in range(min(rem,maxs),0,-1):
        top = maxi if s==maxs else len(trees[s])-1
        for i in range(top,-1,-1):
            for r in parts(rem-s,s,i): yield ((s,i),)+r
for k in range(2,10): trees[k]=sorted(set(parts(k-1,k-1,len(trees[k-1])-1)))
vg={};vk={};bad=0
for k in range(1,10):
    for i,t in enumerate(trees[k]):
        hg=np.ones(n,dtype=object); hk=np.ones(n,dtype=object)
        for (s,j) in t: hg=hg*(AG.dot(vg[(s,j)])); hk=hk*(AK.dot(vk[(s,j)]))
        vg[(k,i)]=hg; vk[(k,i)]=hk; bad+= int(any(hg!=hk))
print("rooted trees on <= 9 vertices with a differing vector, single-edge twist:",bad,"of",len(vg))
# a non-tree pattern: rooted closed walks of length 4 (diagonal of A^4) and triangles
d4 = lambda A: [ (np.linalg.matrix_power(A.astype(np.int64),4))[x,x] for x in range(n)]
print("diag A^4 differs:", d4(AG)!=d4(AK), "; triangles at x differ:", [x for x in range(n) if (np.linalg.matrix_power(AG.astype(np.int64),3))[x,x]!=(np.linalg.matrix_power(AK.astype(np.int64),3))[x,x]])
from collections import Counter
sys.path.insert(0,"/home/db/repositories/recon_conjecture/tools/search")
from small_graphs import deck_key
print("hypomorphic (same deck):", deck_key(G)==deck_key(K))
