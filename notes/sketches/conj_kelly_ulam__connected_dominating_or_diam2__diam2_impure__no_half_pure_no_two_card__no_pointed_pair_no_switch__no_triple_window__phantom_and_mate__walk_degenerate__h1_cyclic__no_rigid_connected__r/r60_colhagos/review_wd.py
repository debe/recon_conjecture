import itertools, numpy as np, networkx as nx
def wd_fails(adj, n, t):
    """Return a non-cut Q (list of MG edges) whose B^Q has the same diagonal of all powers as B
    (WDCond of the checked walk_diag module, k <= 2n+1 suffices), or None if WDCond holds."""
    reps=[i for i in range(n) if i<t[i]]
    B=np.zeros((n,n),dtype=object)
    for a in reps:
        for b in reps:
            B[a,b]=int(adj(a,b))-int(adj(a,t[b]))
    M=nx.Graph(); M.add_nodes_from(reps)
    for a in reps:
        for b in reps:
            if a!=b and adj(a,b)!=adj(a,t[b]): M.add_edge(a,b)
    T=nx.minimum_spanning_tree(M); co=[e for e in M.edges() if not T.has_edge(*e)]
    def diags(Bm):
        out=[]; P=np.identity(n,dtype=object)
        for k in range(2*n+2):
            out.append(tuple(P[i,i] for i in range(n))); P=P.dot(Bm)
        return out
    base=diags(B)
    for m in range(1,len(co)+1):
        for sub in itertools.combinations(co,m):
            BQ=B.copy()
            for a,b in sub: BQ[a,b]*=-1; BQ[b,a]*=-1
            if diags(BQ)==base: return list(sub)   # Q = chords subset: never a cut (odd on its fundamental cycle)
    return None
