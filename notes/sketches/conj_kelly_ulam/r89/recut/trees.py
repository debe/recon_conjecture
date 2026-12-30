import networkx as nx, sys, time
from collections import Counter
from functools import lru_cache
P=(1<<61)-1
canon={}
def ahu(edges):
    k=frozenset(edges)
    if k in canon: return canon[k]
    adj={}
    for a,b in edges: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    # centres
    deg={v:len(adj[v]) for v in adj}; left=set(adj); 
    while len(left)>2:
        L=[v for v in left if deg[v]<=1]
        for v in L:
            left.discard(v)
            for u in adj[v]:
                deg[u]-=1
    def r(v,p): return '('+''.join(sorted(r(u,v) for u in adj[v] if u!=p))+')'
    s=max(r(c,None) for c in left); canon[k]=(len(edges),s); return canon[k]
def conn(block):
    par={}
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for a,b in block:
        par.setdefault(a,a); par.setdefault(b,b)
    c=len(par)
    for a,b in block:
        x,y=f(a),f(b)
        if x!=y: par[x]=y; c-=1
    return c==1
def conn_sub_containing(edges):
    # all connected edge subsets containing edges[0]
    e0=edges[0]; seen={frozenset([e0])}; st=list(seen)
    while st:
        s=st.pop(); vs={v for e in s for v in e}
        for e in edges:
            if e not in s and (e[0] in vs or e[1] in vs):
                t=s|{e}
                if t not in seen: seen.add(t); st.append(t)
    return seen
def parts(edges,maxb):
    if not edges: yield (); return
    if maxb==0: return
    for s in conn_sub_containing(edges):
        rest=[e for e in edges if e not in s]
        for p in parts(rest,maxb-1): yield (ahu(s),)+p
def rank(rows):
    ids={}
    rows=[{ids.setdefault(k,len(ids)):v for k,v in r.items()} for r in rows]; rk=0; piv={}
    for r in rows:
        while r:
            k=min(r); 
            if k in piv:
                q=piv[k]; f=r[k]
                for kk,vv in q.items():
                    nv=(r.get(kk,0)-f*vv)%P
                    if nv: r[kk]=nv
                    else: r.pop(kk,None)
            else:
                inv=pow(r[k],-1,P); piv[k]={a:b*inv%P for a,b in r.items()}; rk+=1; break
    return rk
for n in range(4,int(sys.argv[1])+1) if __name__=='__main__' else ():
    t=time.time(); 
    for mb in ((2,99)):
        rows=[]
        for T in nx.nonisomorphic_trees(n):
            E=[tuple(sorted(e)) for e in T.edges()]
            rows.append(Counter(tuple(sorted(p)) for p in parts(E,mb) if len(p)>1))
        print(n,'blocks<=',mb,'trees',len(rows),'rank',rank(rows),round(time.time()-t,1),flush=True)
