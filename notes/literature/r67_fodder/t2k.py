import itertools, sys
def t2k(k):
    V=[('v',i) for i in range(k)]+[('w',i) for i in range(k)]
    idx={v:j for j,v in enumerate(V)}
    E=set()
    def add(a,b): E.add(frozenset((idx[a],idx[b])))
    for i in range(k):
        add(('v',i),('v',(i+1)%k)); add(('w',i),('w',(i+1)%k))
        add(('v',i),('w',(i+1)%k)); add(('v',i),('w',(i-1)%k))
    return len(V),sorted(tuple(sorted(e)) for e in E)
def rank2(rows):
    rows=[r for r in rows]; r=0; piv={}
    basis=[]
    for x in rows:
        for b in basis:
            if x ^ b < x: x ^= b
        if x: basis.append(x); basis.sort(reverse=True)
    return len(basis)
for k in range(4,15):
    n,E=t2k(k); m=len(E); eid={e:j for j,e in enumerate(E)}
    adj={u:set() for u in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    four=[]
    for a in range(n):
        for b,c in itertools.combinations(sorted(adj[a]),2):
            for d in adj[b]&adj[c]:
                if d!=a:
                    cyc=[(a,b),(b,d),(d,c),(c,a)]
                    four.append(sum(1<<eid[tuple(sorted(e))] for e in cyc))
    print(k,'n',n,'m',m,'cycle dim',m-n+1,'4-cycle span',rank2(four))
