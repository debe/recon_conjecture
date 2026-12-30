import sys,glob
sys.path.insert(0,glob.glob('/home/db/repositories/recon_conjecture/notes/sketches/*diam2_impure*__walk_degenerate__no_h1/r44_member')[0])
from eval_leaf import Gr,evaluate,verdict
import networkx as nx
from rv import load
n,tau,E,Q,nm=load(sys.argv[1]); g=nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(E)
r=evaluate(Gr.from_nx(g,'G'),budget=15,log=lambda s:print(s,flush=True))
for k,v in r.items():
    if k not in('P','D','N','GLUE','PP','SW','AB','CR1','WR','BS4','TW','PH'): print(k,str(v)[:200])
print(verdict(r))
