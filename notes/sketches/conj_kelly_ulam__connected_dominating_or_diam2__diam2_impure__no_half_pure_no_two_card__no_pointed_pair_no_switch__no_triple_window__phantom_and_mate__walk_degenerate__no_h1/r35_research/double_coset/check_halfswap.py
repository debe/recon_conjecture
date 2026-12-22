# One hand-built pair: J = K ⊔ K, K a 12-vertex graph with Aut(K)=Z3 (checked below).
# G: x ~ {t1, t1'}, y ~ {t0, t0'}  (a=(g,g));  H: x ~ {t1, t0'}, y ~ {t0, t1'}  (half-swap).
import sympy as sp, itertools, networkx as nx
def K(off):
    E=[]
    t=lambda i: off+i%3; u=lambda i: off+3+i%3; v=lambda i: off+6+i%3; l=lambda i: off+9+i%3
    for i in range(3):
        E+= [(t(i),t(i+1)),(t(i),u(i)),(u(i),v(i)),(v(i),t(i+1)),(u(i),l(i))]
    return E
EK=K(0)
gK=nx.Graph(EK)
auts=[m for m in nx.algorithms.isomorphism.GraphMatcher(gK,gK).isomorphisms_iter()]
print('|Aut K|=',len(auts),' images of (t0,t1):',sorted({(m[0],m[1]) for m in auts}))
EJ=K(0)+K(12); x,y=24,25
def build(Ax,Cy,eps=0):
    g=nx.Graph(EJ); g.add_nodes_from([x,y])
    g.add_edges_from((x,a) for a in Ax); g.add_edges_from((y,c) for c in Cy)
    if eps: g.add_edge(x,y)
    return g
G=build([1,13],[0,12]); H=build([1,12],[0,13])
print('G iso H:',nx.is_isomorphic(G,H))
lam=sp.symbols('lam')
def cp(g): 
    M=sp.Matrix(nx.to_numpy_array(g,nodelist=sorted(g),dtype=int)); return sp.factor_list(M.charpoly(lam).as_expr())
print('charpoly equal:',cp(G)==cp(H))
def match(g):
    nodes=sorted(g); pos={v:k for k,v in enumerate(nodes)}
    nbm=[sum(1<<pos[w] for w in g[v]) for v in nodes]
    from functools import lru_cache
    import sys; sys.setrecursionlimit(100000)
    @lru_cache(None)
    def f(mask):
        if mask==0: return (1,)
        i=(mask&-mask).bit_length()-1; rest=mask&~(1<<i); res=list(f(rest)); z=nbm[i]&rest
        while z:
            j=(z&-z).bit_length()-1; z&=z-1; gg=f(rest&~(1<<j))
            if len(res)<len(gg)+1: res+=[0]*(len(gg)+1-len(res))
            for k,c in enumerate(gg): res[k+1]+=c
        return tuple(res)
    return f((1<<len(nodes))-1)
print('matching poly equal:',match(G)==match(H))
def trees(g):
    L=sp.Matrix(nx.laplacian_matrix(g,nodelist=sorted(g)).toarray()); return L[1:,1:].det()
print('spanning trees:',trees(G),trees(H))
# decks
def deck(g): return [g.subgraph([w for w in g if w!=v]).copy() for v in sorted(g)]
dG,dH=deck(G),deck(H); used=set(); common=0
for a in dG:
    for k,b in enumerate(dH):
        if k not in used and nx.faster_could_be_isomorphic(a,b) and nx.is_isomorphic(a,b):
            used.add(k); common+=1; break
print('common cards (greedy matching):',common,'of',len(dG))
