# Round 86 brief: order-n information by gluing two patterns

Setting, target and rules 1–8 as in `../r84/brief.md`; read it first, and `../r85/extremal.md` in full.

**What is new.** `glue_count_eq` (local compile, `lean/Recon/Scratch/r85_extremal/glue.lean`): for aligned
cards and patterns with |U₁| + |U₂| ≤ n + 1, both < n, the sum over all one-point gluings of hom counts is
the same in G and K. The glued patterns have up to n vertices, one more than Kelly's lemma allows. It needs no
H1, no involution, no ring. On the ring R(2,2;e,f) it raises the budget to n + 1 ≤ e + f + 4 + p + q and
empties e = f = 1, conditional on paper C4.10(a).

**Prior work to check before calling anything new:** round 53 (`notes/rounds/53.md`, Kocay's lemma for
spanning counts, local compile), `deep/spanning_counts/`, round 60 to 66 (pairing method, budgets
k + r ≤ n), round 72–73 (Kocay forms), Theorem K in `t4.md` §6.

Lines: RINGCLOSE (builder: make the small rings unconditional), GLUE (thinker: how far does the lemma reach).
