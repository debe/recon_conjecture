# Round 85 brief: the tight ring, and the fully blind loop

Setting, target and rules 1–8 as in `../r84/brief.md`; read it first. New facts from round 84 (local
compiles, review running): diameter ≤ 2 can be added by framing, so it constrains only cards at fixed
vertices (`../r84/marking.md`, `../r84/twin.md`); at a moved hole with a matching neighbour of the widow
every card map of a non-isomorphic pair tears a τ-pair (`tears_of_noniso`); hidden twists exist at one pair
(W3, n = 11) and at two pairs (T22, n = 22).

- EXTREMAL: the smallest ring case (F = ∅, two digons, connectors e = f = 1) is squeezed to p + q = n − 6.
- BLINDLOOP: `CycleBlindDead`: can every pair on a closed walk with an odd number of twisted blocks be blind?

Before calling anything new, grep `deep/` under the walk_degenerate directory (rounds 18–27 have few round
reports). A result about configurations that no hypomorphic pair is assumed for must say so.
