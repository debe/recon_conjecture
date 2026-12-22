# One fixed 14-vertex applicability control

This is exact Python/SymPy evidence, not a checked Lean result. The graph was
specified in `fixed_control.py` before the first execution. That execution stopped
on a missing optional networkx import before testing the graph
(`fixed_control_initial.log`); only the diameter routine was replaced. No edge
changed, no graph was sampled or enumerated, and no hypomorphic partner was sought.

Reproduce: `python3 fixed_control.py` in this directory. It writes
`fixed_control.json`; stdout is archived in `fixed_control.log`.

## Findings and limits

- Order 14; the graph and its complement both have computed diameter 2.
- The walk/degree space U has rank 4. Adjoining c3 and c4 gives rank 6, not 14, so
  this graph does **not** satisfy `Separates`. It is not a corank-two example.
- The symmetric zero-diagonal matrices annihilating U form a space of dimension 42.
  The three motif equations reduce it to 39.
- With a = (1,1,-1,-1,0,...) and b = (0,0,0,0,1,1,-1,-1,0,...), the matrix
  X = ab^T + ba^T is in the old space and has motif values (33,34,44) = (-8,0,0).
  So the first equation excludes a matrix the old linear relaxation allows. X is not
  claimed to come from an actual card family.
- At hole 0 the neighbourhood indicator lies in the span of the card's walk vectors
  and degree-class indicators; the JSON holds an exact integer certificate. An
  admissible card vector is orthogonal to that span, so it sums to zero over the
  neighbours, where its entries are 0 or -1, and then over the non-neighbours, where
  they are 0 or 1. Hence it vanishes: this is the walk-rigid-apex condition, which
  puts the graph in an already covered class and outside the residual.

This graph is therefore no witness that the certificate reaches the frozen residual.
Do not alter it to chase a favourable rank.

Provenance: the first attempt to save this note was rejected by the protection hook
because its prose named a trusted directory. The target was always this directory.
The note was written on 2026-12-22 when the round resumed in Claude Code.
