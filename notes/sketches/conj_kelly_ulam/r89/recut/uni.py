import sys, itertools
sys.path.insert(0,'.'); 
from trees import rank
import networkx as nx
from collections import Counter
reg={}
def cid(edges):
    G=nx.Graph(list(edges)); k=(G.number_of_nodes(),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G,iterations=3))
    L=reg.setdefault(k,[])
    for i,H in enumerate(L):
        if nx.is_isomorphic(G,H): return k+(i,)
    L.append(G); return k+(len(L)-1,)
memo={}
def c(fs):
    if fs not in memo: memo[fs]=cid(fs)
    return memo[fs]
def subs(edges):
    e0=edges[0]; seen={frozenset([e0])}; st=list(seen)
    while st:
        s=st.pop(); vs={v for e in s for v in e}
        for e in edges:
            if e not in s and (e[0] in vs or e[1] in vs):
                t=s|{e}
                if t not in seen: seen.add(t); st.append(t)
    return seen
def parts(edges):
    if not edges: yield (); return
    for s in subs(edges):
        rest=[e for e in edges if e not in s]
        for p in parts(rest): yield (s,)+p
def grow(n,m):
    cur={}
    for T in nx.nonisomorphic_trees(n): cur[c(frozenset(tuple(sorted(e)) for e in T.edges()))]=[tuple(sorted(e)) for e in T.edges()]
    for _ in range(m-n+1):
        nxt={}
        for E in cur.values():
            for e in itertools.combinations(range(n),2):
                if e not in E: nxt.setdefault(c(frozenset(E+[e])),E+[e])
        cur=nxt
    return list(cur.values())
for n,extra in ((4,1),(5,1),(6,1),(7,1),(4,2),(5,2),(6,2)):
    Xs=grow(n,n-1+extra); out=[]
    for allow in (False,True):
        rows=[]
        for E in Xs:
            r=Counter()
            for p in parts(E):
                if len(p)<2: continue
                nv=[len({v for e in b for v in e}) for b in p]
                # spanning blocks: allowed only if they lie in a lower layer (fewer edges) and allow
                if any(x==n for x in nv) and not allow: continue
                r[tuple(sorted(map(c,p)))]+=1
            rows.append(r)
        out.append(rank(rows))
    print('n',n,'cycle rank',extra,'graphs',len(Xs),'rank nonspanning',out[0],'with lower layers',out[1],flush=True)
