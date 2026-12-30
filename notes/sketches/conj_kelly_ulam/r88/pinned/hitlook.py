import sys, re, random, ast, collections
from rot3 import *
seen=set(); rng=random.Random(5); out=collections.Counter()
for line in open(sys.argv[1]):
    if not line.startswith('HIT'): continue
    m = re.match(r"HIT g (\(.*?\)) t (\(.*?\)) ord (\d+) (\S+) n (\d+)", line)
    g = ast.literal_eval(m.group(1)); t = ast.literal_eval(m.group(2)); ks = m.group(4)
    if (g,t,ks) in seen: continue
    seen.add((g,t,ks)); D = Design(g,t,ks.split(','))
    for _ in range(100):
        r = D.sample(rng, 0.5, 0.5)
        if r is None: continue
        n, tau, f, EG, EK, (a,u,b,bp) = r
        M = adj(n, EG); rk, no = h1(n, tau, M)
        if rk != no: continue
        W = range(n-4)
        sA = {x for x in W if M[a][x] != M[u][x]}; sB = {x for x in W if M[b][x] != M[bp][x]}
        mx = sum(1 for x in W for y in W if x < y and tau[x] != x and tau[y] != y and y != tau[x] and M[x][y] != M[x][tau[y]])//2
        fixt = sum(1 for x in W if tau[x]==x)
        key = (m.group(3), ks, n, 'fix', fixt, 'splitA', len(sA)//2, 'splitB', len(sB)//2, 'both', len(sA & sB)//2, 'MXedges', mx)
        out[key] += 1
        if len(sys.argv) > 2 and mx > 0 and len(sA) > 0 and out[key] == 1:
            print(key); print(' g', D.gp, 't', D.tp); print(' edges', sorted(EG))
        break
for k,v in sorted(out.items()): print(v, k)
