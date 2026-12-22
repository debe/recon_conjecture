"""One fixed graph, exact arithmetic only; no graph search or deck comparison."""
import json
from pathlib import Path
import sympy as s
from collections import deque

n = 14
edges = set()
def edge(x, y):
    assert x != y
    edges.add(tuple(sorted((x, y))))
# Balanced cross block, with no edges internal to either four-vertex part.
for x in (0, 1):
    for y in (6, 7): edge(x, y)
for x in (2, 3):
    for y in (4, 5): edge(x, y)
# The six outside-neighbour positions for each of the eight block vertices.
attachments = [(0,1,2), (3,4,5), (0,3,4), (1,2,5),
               (0,1,3), (2,4,5), (0,2,4), (1,3,5)]
for x, positions in enumerate(attachments):
    for p in positions: edge(x, 8+p)
# Fixed outside graph: two triangles, three joining edges, and two extra edges.
for p,q in [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),
            (0,3),(1,5),(2,4),(0,4),(1,3)]: edge(8+p, 8+q)
A = s.zeros(n)
for x,y in edges: A[x,y] = A[y,x] = 1

def data(M):
    m=M.rows
    w=s.ones(m,1)
    walks=[]
    for _ in range(m):
        walks.append(w)
        w=M*w
    deg=list(M*s.ones(m,1))
    levels=sorted(set(deg))
    indicators=[s.Matrix([int(d == k) for d in deg]) for k in levels]
    W=s.Matrix.hstack(*walks)
    U=s.Matrix.hstack(W,*indicators)
    return W,U,deg,levels
W,U,deg,levels=data(A)
c3=s.Matrix((A**3).diagonal()).T
c4=s.Matrix((A**4).diagonal()).T
B=s.Matrix.hstack(*U.T.nullspace())
d=B.cols
pairs=[(i,j) for i in range(d) for j in range(i,d)]
forms=[B[:,i]*B[:,j].T + (B[:,j]*B[:,i].T if i != j else s.zeros(n)) for i,j in pairs]
old=s.Matrix([[F[v,v] for F in forms] for v in range(n)])
extra=s.Matrix([[(a.T*F*b)[0] for F in forms] for a,b in [(c3,c3),(c3,c4),(c4,c4)]])
a=s.Matrix([1,1,-1,-1]+[0]*10)
b=s.Matrix([0]*4+[1,1,-1,-1]+[0]*6)
X=a*b.T+b*a.T
def diameter(M):
    m=M.rows
    longest=0
    for start in range(m):
        distances={start:0}
        todo=deque([start])
        while todo:
            x=todo.popleft()
            for y in range(m):
                if M[x,y] and y not in distances:
                    distances[y]=distances[x]+1
                    todo.append(y)
        if len(distances) != m: return None
        longest=max(longest,max(distances.values()))
    return longest
report={
 'scope':'One fixed graph; tests certificates, not graph reconstruction. No enumeration/sampling.',
 'n':n, 'edges':[list(e) for e in sorted(edges)], 'degrees':[int(x) for x in deg],
 'walk_rank':W.rank(), 'old_space_rank':U.rank(),
 'enriched_rank':s.Matrix.hstack(U,c3,c4).rank(),
 'old_zero_diagonal_matrix_dimension':len(pairs)-old.rank(),
 'new_matrix_dimension':len(pairs)-old.col_join(extra).rank(),
 'explicit_X_nonzero':X != s.zeros(n),
 'explicit_X_symmetric':X==X.T,
 'explicit_X_zero_diagonal':all(X[i,i]==0 for i in range(n)),
 'explicit_X_kills_old_space':X*U==s.zeros(n,U.cols),
 'explicit_X_motif_values':[int((p.T*X*q)[0]) for p,q in [(c3,c3),(c3,c4),(c4,c4)]],
 'diameter':diameter(A), 'complement_diameter':diameter(s.ones(n)-s.eye(n)-A),
 'card_tests':[]
}
for v in range(n):
    vertices=[x for x in range(n) if x != v]
    C=A.extract(vertices,vertices)
    WC,UC,dc,lc=data(C)
    nb=s.Matrix([A[v,x] for x in vertices])
    rank=UC.rank()
    entry={'hole':v,'card_walk_rank':WC.rank(),'card_space_rank':rank,
           'neighbourhood_in_card_space':s.Matrix.hstack(UC,nb).rank()==rank}
    if entry['neighbourhood_in_card_space']:
        indices=list(UC.rref()[1])
        basis=UC[:,indices]
        solution=basis.gauss_jordan_solve(nb)[0]
        scale=s.ilcm(*[z.q for z in solution])
        coefficients=[int(scale*z) for z in solution]
        assert basis*s.Matrix(coefficients)==scale*nb
        entry.update({'basis_column_indices':indices,'scale':int(scale),
                      'integer_coefficients':coefficients,'exact_certificate_verified':True})
    report['card_tests'].append(entry)
p=Path(__file__).with_name('fixed_control.json')
p.write_text(json.dumps(report,indent=2)+'\n')
for key,value in report.items():
    if key not in ('edges','card_tests'): print(f'{key}: {value}')
print('Card holes with an exact neighbourhood-span certificate:',
      [e['hole'] for e in report['card_tests'] if e['neighbourhood_in_card_space']])
print('Detailed certificates:',p)
