import os, sys
RD = sys.argv[1]
sys.path.insert(0, os.path.join(RD, 'r73', 'leaf'))
N = int(sys.argv[2]); half = [int(x) for x in sys.argv[3].split(',')]
sys.argv = sys.argv[:1]
import cand
from eval_leaf import Gr, evaluate, verdict
C = sorted(set(half) | {(-c) % N for c in half})
E = sorted({(min(a, (a + c) % N), max(a, (a + c) % N)) for a in range(N) for c in C} | {(0, 1)})
res = evaluate(Gr(N, E, 'CE'), budget=900)
for k in res:
    print(k, res[k])
