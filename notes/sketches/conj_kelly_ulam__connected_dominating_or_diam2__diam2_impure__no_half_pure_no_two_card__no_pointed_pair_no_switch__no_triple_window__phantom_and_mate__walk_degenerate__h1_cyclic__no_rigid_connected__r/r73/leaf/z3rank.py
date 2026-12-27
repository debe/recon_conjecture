import itertools, random, numpy as np, networkx as nx
from fractions import Fraction
pts=[p for p in itertools.product(range(3),repeat=3) if any(p)]
idx={p:i for i,p in enumerate(pts)}
neg=lambda p: tuple((-x)%3 for x in p)
reps=[p for p in pts if p<neg(p)]
rnd=random.Random(5); best=0
for t in range(300):
    m=rnd.choice([3,4,5,6,7,8]); C=set()
    for p in rnd.sample(reps,m): C.add(p); C.add(neg(p))
    A=np.zeros((26,26),dtype=object)
    for a in pts:
        for b in pts:
            if a!=b and tuple((x-y)%3 for x,y in zip(a,b)) in C: A[idx[a],idx[b]]=1
    w=np.array([1]*26,dtype=object); vs=[]
    for _ in range(27): vs.append(list(w)); w=A.dot(w)
    deg=A.sum(1)
    for d in set(deg): vs.append([int(x==d) for x in deg])
    import sympy
    r=sympy.Matrix(vs).rank()
    best=max(best,r)
print('max exact rank of walk+degree vectors over 300 seeded connection sets:',best,'(H1 needs 13)')
