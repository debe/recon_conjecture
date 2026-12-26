#!/usr/bin/env python3
"""Round 57, line cardsign: numeric sanity check, on the two explicit witnesses W3 and W5 only, of
the PAPER observation (**) of handoff.md (not a proof, not Lean):

  for an apex twist (Q inside the star of the hole pair i in M) and v outside the hole pair,
  the walk-count sequences from v in the two cards K - u and G - u satisfy
      { W_{K-u}(v), W_{K-u}(tau v) } = { W_{G-u}(v), W_{G-u}(tau v) }   (as multisets)
  exactly when the diagonal tie holds at the representative of v;
  and W_{K-u}(a) = W_{G-u}(a) for the widow a when the tie holds at the hole pair.

It re-executes the witness scripts (their own checks run again) and reads their variables.
"""
import io, contextlib, runpy, os
here = os.path.dirname(os.path.abspath(__file__))
def load(name):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        ns = runpy.run_path(os.path.join(here, name))
    return ns
def walks(vertices, adjf, L):
    vs = list(vertices)
    w = {v: 1 for v in vs}; seq = {v: [1] for v in vs}
    for _ in range(L):
        w = {v: sum(w[q] for q in vs if q != v and adjf(v, q)) for v in vs}
        for v in vs: seq[v].append(w[v])
    return {v: tuple(s) for v, s in seq.items()}
for name, holekey, akey in (('witness_w3.py', 'U_', 'A_'), ('witness_w5.py', 'hole', None)):
    ns = load(name)
    V, tau, adj, Kadj, n = ns['V'], ns['tau'], ns['adj'], ns['Kadj'], ns['n']
    hole = ns[holekey]; a = tau[hole]
    card = [v for v in V if v != hole]
    WG = walks(card, adj, 2 * n); WK = walks(card, Kadj, 2 * n)
    fails = ns['fails']
    tie_ok = lambda v: min(v, tau[v]) not in fails
    bad = []
    for v in card:
        if v == a or tau[v] == v: continue
        same = sorted((WK[v], WK[tau[v]])) == sorted((WG[v], WG[tau[v]]))
        if same != tie_ok(v): bad.append(v)
    fixed_ok = all(WK[v] == WG[v] for v in card if tau[v] == v)
    print(name, ': pairs where [multiset equality] <=> [tie at the pair] FAILS:', bad,
          '; widow: W_K-u(a) == W_G-u(a):', WK[a] == WG[a], '(tie at hole pair:', tie_ok(a), ')',
          '; fixed vertices have equal card series:', fixed_ok)
    f = ns['f']
    assert all(WG[f[v]] == WK[v] for v in card)       # transport by the card map (trivial)
    # is W_{G-u} separating tau-orbits on the card (condition CWS at the hole)?
    cls = {}
    for v in card: cls.setdefault(WG[v], []).append(v)
    mixed = [c for c in cls.values() if any(w not in (c[0], tau[c[0]]) for w in c)]
    print('    CWS at the hole (card walk series separate tau-orbits):', not mixed,
          '' if not mixed else '; number of mixed classes: %d' % len(mixed))
