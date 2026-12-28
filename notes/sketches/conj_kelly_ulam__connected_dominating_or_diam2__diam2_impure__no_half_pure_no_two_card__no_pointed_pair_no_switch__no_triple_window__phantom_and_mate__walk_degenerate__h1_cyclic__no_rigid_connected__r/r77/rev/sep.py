from ev import *
import random, time
seed=int(sys.argv[1]); T=float(sys.argv[2]); rnd=random.Random(seed)
seen=0; both0=0; A1=[];A2=[]; t0=time.time(); cnt=0
def orbgraph():
    m=rnd.choice([2,2,3,3,4,4,5,6]); r=rnd.randint(2,5); fx=rnd.randint(0,2)
    while m*r+fx>14 : r-=1
    if r<1: r=1
    n=m*r+fx; G=nx.empty_graph(n); p=rnd.choice([.3,.5,.5])
    for a in range(r):
        for s in range(1,m//2+1):
            if rnd.random()<p: G.add_edges_from((a*m+i,a*m+(i+s)%m) for i in range(m))
        for b in range(a+1,r):
            for s in range(m):
                if rnd.random()<p: G.add_edges_from((a*m+i,b*m+(i+s)%m) for i in range(m))
        for f in range(fx):
            if rnd.random()<.5: G.add_edges_from((a*m+i,m*r+f) for i in range(m))
    if fx==2 and rnd.random()<.5: G.add_edge(m*r,m*r+1)
    reps=[a*m for a in range(r)]+[m*r+f for f in range(fx)]
    # optional defect: flip one edge
    if rnd.random()<.4:
        u,v=rnd.sample(range(n),2)
        G.remove_edge(u,v) if G.has_edge(u,v) else G.add_edge(u,v)
        reps=list(range(n))
    return G,reps
while time.time()-t0<T:
    G,reps=orbgraph(); n=len(G)
    if n<4 or len(set(dict(G.degree()).values()))<2: continue
    cnt+=1; w=W(G)
    try:
        wmf=any(not w.moves(t,True) for t in reps)
        wr=any(wr_witness(w.A,t) is None for t in reps)
    except Exception as e: continue
    g=nx.to_graph6_bytes(G,header=False).decode().strip()
    if wmf and not wr: A1.append((n,g))
    elif wr and not wmf: A2.append((n,g))
    elif not wr: both0+=1
print(seed,'graphs',cnt,'neither',both0,'WMF\\WR',len(A1),sorted(A1)[:6],'WR\\WMF',len(A2),sorted(A2)[:6])
