"""tie_dichotomy's second alternative vs the CycleWall hypothesis T (abstract signed graph)"""
import itertools
V=[1,2,3,'x','X','y','Y']; S={}
def e(a,b,s): S[a,b]=S[b,a]=s
e(1,2,1);e(2,3,1);e(3,1,1);e(2,'x',1);e(2,'X',1);e('y',3,1);e('Y',3,1);e('x','y',1);e('x','Y',-1);e('X','y',-1);e('X','Y',1)
Q={frozenset((1,2))}
cy=[]
def go(s,p):
    for b in V:
        if (p[-1],b) in S:
            if b==s and len(p)>2: cy.append(tuple(p))
            elif V.index(b)>V.index(s) and b not in p: go(s,p+[b])
for s in V: go(s,[s])
odd={}
for c in cy:
    ed=[frozenset((c[i],c[(i+1)%len(c)])) for i in range(len(c))]
    if len(set(ed)&Q)%2:
        g=1
        for i in range(len(c)): g*=S[c[i],c[(i+1)%len(c)]]
        odd[frozenset(ed)]=(len(c),g,frozenset(c))
print('Q-odd cycles (len,sign,verts):',sorted((l,g,sorted(map(str,v))) for l,g,v in odd.values()))
print('no odd closed walk avoids a vertex of {1,2,3}:',all(all(not(frozenset((1,2))<=set(V)-{w}) or w==3 and not [b for b in V if (1,b) in S and b not in(2,3)] for _ in[0]) for w in(1,2,3)))
for l,g,v in odd.values():
    if l==5 and all({h for m,h,u in odd.values() if m==5 and x in u}=={1,-1} for x in v): print('5-cycle with every vertex on Q-odd 5-cycles of both signs:',sorted(map(str,v)))
# diagonal ties fail at k=3
import numpy as np
B=np.array([[S.get((a,b),0) for b in V] for a in V]); C=B.copy(); C[0,1]*=-1;C[1,0]*=-1
print([k for k in range(1,9) if (np.diag(np.linalg.matrix_power(B,k))!=np.diag(np.linalg.matrix_power(C,k))).any()],'tie failures')
