"""Red team r25: T1b mechanism test. For tau-invariant G (p pairs, f fixed points), balanced signature,
connected cyclic M, and every non-cut Q, check that half the cover-pair count at k = n - p,
a = E* (max half-deleted edge count) has different parity for G and twist Q. Deck-free; not implied by
McKay n <= 13. Evidence only."""
import itertools, random, sys
import networkx as nx
def cover_count(G, n, k, a):
    V = range(n); full = set(V)
    good = [frozenset(U) for U in itertools.combinations(V, k) if G.subgraph(U).number_of_edges() == a]
    gs = set(good); c = 0
    for U1 in good:
        for U2 in good:
            if U1 | U2 == full: c += 1
    return c
def run(p, f, sample=None, seed=3):
    # pairs (i, i+p) for i<p, fixed points 2p..2p+f-1
    n = 2*p + f; t = {}
    for i in range(p): t[i]=i+p; t[i+p]=i
    for x in range(2*p, n): t[x]=x
    pairs = list(itertools.combinations(range(p),2))
    rng = random.Random(seed); tested = bad = 0
    def gen():
        nconf = 2**p * 4**len(pairs) * 2**(p*f) * 2**(f*(f-1)//2)
        it = range(nconf) if sample is None else (rng.randrange(nconf) for _ in range(sample))
        for code in it:
            yield code
    for code in gen():
        G = nx.Graph(); G.add_nodes_from(range(n))
        for i in range(p):
            if code & 1: G.add_edge(i, i+p)
            code >>= 1
        ME = []
        for (i,j) in pairs:
            b = code & 3; code >>= 2
            if b==1: G.add_edges_from([(i,j),(i+p,j+p)]); ME.append((i,j))
            elif b==2: G.add_edges_from([(i,j+p),(i+p,j)]); ME.append((i,j))
            elif b==3: G.add_edges_from([(i,j),(i+p,j+p),(i,j+p),(i+p,j)])
        for i in range(p):
            for x in range(2*p, n):
                if code & 1: G.add_edges_from([(i,x),(i+p,x)])
                code >>= 1
        for x,y in itertools.combinations(range(2*p,n),2):
            if code & 1: G.add_edge(x,y)
            code >>= 1
        Mg = nx.Graph(); Mg.add_nodes_from(range(p)); Mg.add_edges_from(ME)
        if not nx.is_connected(Mg) or len(ME) < p: continue
        cuts=set()
        for kk in range(p+1):
            for S in itertools.combinations(range(p),kk):
                S=set(S); cuts.add(frozenset(e for e in ME if (e[0] in S)!=(e[1] in S)))
        NG = frozenset(e for e in ME if not G.has_edge(*e))
        if NG not in cuts: continue
        k = n - p
        # E* = max edge count of a half-deleted graph = e(G) restricted: compute from a positive section
        a = None
        for kk in range(p+1):
            for S in itertools.combinations(range(p),kk):
                if frozenset(e for e in ME if (e[0] in S)!=(e[1] in S)) == NG:
                    keep = [ (i+p if i in S else i) for i in range(p)] + list(range(2*p,n))
                    a = G.subgraph(keep).number_of_edges(); break
            if a is not None: break
        cG = cover_count(G, n, k, a)
        for kk in range(1, len(ME)+1):
            for Q in itertools.combinations(ME, kk):
                if frozenset(Q) in cuts: continue
                K = G.copy()
                for (i,j) in Q:
                    for u in (i,i+p):
                        for v in (j,j+p):
                            if K.has_edge(u,v): K.remove_edge(u,v)
                            else: K.add_edge(u,v)
                cK = cover_count(K, n, k, a); tested += 1
                if (cG//2 - cK//2) % 2 == 0:
                    bad += 1; print("PARITY MECHANISM FAILS", p, f, nx.to_graph6_bytes(G,header=False), Q, cG, cK); return
    print(f"p={p} f={f}: tested {tested} (G balanced, M connected cyclic, Q non-cut): cover-count parity always separates")
run(3,0); run(3,1); run(4,0,sample=3000); run(3,2,sample=3000); run(4,1,sample=1500)
