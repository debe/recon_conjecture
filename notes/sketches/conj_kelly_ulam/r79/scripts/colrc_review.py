# independent: pure python, set-of-edges, canonical form = min over all colour-aware relabelings
import itertools,sys
from collections import defaultdict
from functools import lru_cache
@lru_cache(None)
def canon(cols,E):
    n=len(cols);o=sorted(range(n),key=lambda v:cols[v]);cl=defaultdict(list)
    for v in o: cl[cols[v]].append(v)
    best=None
    for ps in itertools.product(*[itertools.permutations(cl[k]) for k in sorted(cl)]):
        s=[v for p in ps for v in p];pos={v:i for i,v in enumerate(s)}
        t=tuple(sorted(tuple(sorted((pos[a],pos[b]))) for a,b in E))
        if best is None or t<best: best=t
    return tuple(sorted(cols)),best
def card(cols,E,v):
    f=lambda a:a-(a>v)
    return canon(cols[:v]+cols[v+1:],tuple((f(a),f(b)) for a,b in E if v not in(a,b)))
def run(n):
    P=list(itertools.combinations(range(n),2));seen=set();decks=defaultdict(set)
    # every colouring by names 0..n-1, sorted (order of vertices irrelevant), incl. non-partition-normalised
    for cols in itertools.combinations_with_replacement(range(min(n,4) if n>4 else n),n):
        for m in range(1<<len(P)):
            E=tuple(p for i,p in enumerate(P) if m>>i&1);k=canon(cols,E)
            if k in seen: continue
            seen.add(k);decks[tuple(sorted(card(cols,E,v) for v in range(n)))].add(k)
    return len(seen),sum(len(s)-1 for s in decks.values())
for n in range(2,6): print(n,run(n),flush=True)
# claim 4 with fixed sigma: G=K=C5, sigma(i)=2i
C=lambda a,b:(a-b)%5 in(1,4)
sg=[2*i%5 for i in range(5)]
def isos(x):
    A=[v for v in range(5) if v!=x];B=[v for v in range(5) if v!=sg[x]]
    for p in itertools.permutations(B):
        f=dict(zip(A,p))
        if all(C(a,b)==C(f[a],f[b]) for a in A for b in A if a!=b): yield f
L=[list(isos(x)) for x in range(5)]
print('cards iso',all(L),'named z for fixed sigma:',[z for z in range(5) if all(any(f[z]==sg[z] for f in L[x]) for x in range(5) if x!=z)])
