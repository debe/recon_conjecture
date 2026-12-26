# audit_r59: are the earlier H1-cyclic side splits empty on their parents? (red team, 2026-12-26)

Status: **evidence and one compiled development lemma; nothing checked or submitted** (no gate/desk/git/borg). `<R>` = this directory's step id. Question, after
round 59 found PR ⊆ PC+ (`r59_clauses`): for each checked side child S with parent P, is P ∧ S
(a) provably empty, (b) provably non-empty, or (c) undecided?

## Verdict: all eight undecided (c). No emptiness proof, no member of any parent

The D and E side texts are byte-identical (`desk.py status`). The E bases differ from the D
bases only in C0: a dominating edge replaces diameter ≤ 2. So the D and E verdicts are the same.

| side child (round) | screen | ancestor clause ⇒ ¬S? | best witness of S, and why it is not in P |
|---|---|---|---|
| `__x__pin_x` (51) | n/a | none found | G9 (r51): PinX∖Pin. Fails C0 (diam 3); in P, GLUE, D, T+, W3, PC+ (36/36 pairs), WR |
| `__x__rest__y` (52) | n/a | none found | G10 (r52): C0, H1, ¬PinX, ¬RigidHub; in P, GLUE, D, T+, T, W3, PC+ (45/45), BS4, WR |
| `__x__rest__r__walk_diag` (56) | n/a | ¬DWC1: **no** (compiled, below); ¬WR: no mechanism | W1 (r56): H1, CYC, WD. Fails C0; in P, D, T+, W3, PC+ (65/66), WR |
| `__x__rest__r__r__wf` (57) | n/a | as walk_diag; ¬WD ⇏ ¬WF on G-only data | W2 (n=19), W6 (n=30): C0, H1, CYC, WF∖WD; in P, GLUE, D, T+, T, W3, PC+, WR |

H1 layer: W2 also lies in `__p`, PinX, RigidHub and PinObsY (`audit_hlayer.log`). So W2 is a D2 ∧ H1C member of
`pin_x`, but ¬p and ¬h exclude it. W6 lies in `h1_rigid_connected`, `__g`, `__q` and `__p` (`audit_profile.log`).
So no WF∖WD witness gets past even the H1-layer ancestors. W1 and W6 on PinX/h/y: run not finished.

## The screen does not apply to any of the four (read from the checked L files)

The round-59 screen needs a proof that uses, of the hypomorph, only the degree multiset, two
cards and one 2-card class. Every one of the four proofs starts from all n aligned cards:
- `pin_x` and `y` use `reconstructibleOfAligned`, then `alignedTwist`, i.e. `pm_rows` of the
  checked `found_matching_twist_normal_form`, with `cards : ∀ v, card G v ≃g card K v`. Then
  `pairIso`, `pinOfCard` (the card at u, or at y), and `isoOfGlobalCut`.
- `walk_diag` and `wf` use `closed_tie`, i.e. `hagos_induction` on all cards (lines 608–620), with
  `pm_rows` and `signed_tie` on `hcards : ∀ v, …`.

So PC+ ⊇ S does not follow from the screen. PC+ gives K the degree and neighbour-degree-sum
multiset, card multiplicities and the 2-card count, and nothing that feeds the twist normal form.

## Compiled: ¬DWC1 is redundant on every H1-cyclic parent

`lean/Recon/Scratch/<R>/audit_dwc1.lean` (generator `audit_gen.py.txt` + template `audit_body.lean.txt`). `H1C`
and `NotDWC1` are verbatim cuts of the `…__h1_cyclic` conjunct and the `…__walk_degenerate`
conjunct. They were extracted by script from the `desk.py status` text and occur once.
- `notDWC1_of_h1c (n G) : H1C n G → NotDWC1 n G`. Proof: ¬IsAcyclic gives an edge of the
  fromRel matching graph, so there are two representatives a ≠ b with a < τa and b < τb, and
  then b ∉ {a, τa}. Take f = e_a − e_{τa} and g = e_b − e_{τb}. Walk vectors are τ-invariant
  (induction plus `Equiv.sum_comp`), and degrees are τ-invariant. So f and g are in the DWC1
  kernel, and evaluating a·f + b·g = 0 at a and at b kills both coefficients.
- `paths_{D,E}_{X,rest,restr,restrr}` and `redundant_…`: for the parents of `pin_x`
  (`__x`), `y` (`__x__rest`), `walk_diag` (`__x__rest__r`) and `wf` (`__x__rest__r__r`), D and E,
  `S_parent = ClassReconstructible C` by `rfl`. Every C n G gives H1C (path `.1^k.2`) and NotDWC1
  (path `.1^(k+1).2.1`), and H1C → NotDWC1. These are typechecked against the real statement
  modules, so the paths are checked by the kernel.
- So on this line the DWC1 conjunct adds nothing beyond H1C. If DWC1 could exclude walk_diag or
  wf, H1C alone would have to. It does not on G-only data: W1 ∈ H1C ∩ WD, and W2, W6 ∈ H1C ∩
  WF∖WD (archived scripts r56, r57, re-run below). Compile result: see the end.

¬WR (every x has a non-zero sign-admissible, degree-balanced, walk-orthogonal δ on G − x) is a
per-vertex existential about cards. WD and WF are universal statements about the signed matrix
B on the matching graph. I found no route from either to the other. Every available witness lies
**in** WR, so the data cannot test "¬WR ⇒ ¬WD" either way.

## Script evidence (explicit graphs only; no enumeration)

- `audit_pcplus.py` / `.log`: exact PC+ decision at a pair, written independently of r44
  `c_PH`. It reduces to K = (G − u) + u joined to N, with |N| = deg u. The pointed hypothesis at
  (r, s) equals card-type multiplicity, because the pointed count = #{p1 : K − p1 ≅ G − r} ·
  |Aut(G−r)·s|. That reduction is paper, not compiled. G9 and G10: PC+ at every pair, including
  the pinned pair (6, 7). W1: PC+ at 65 of 66 pairs. It finds a phantom at (8, 9), N = {10}, so the
  "not in class" branch runs (r44 noted that its `c_PH` never had that branch exercised).
- `audit_profile.py` / `.log`: the r44 `eval_leaf.py` (validated there against literal brute
  force on n ≤ 7; same-author caveat) on G9, G10, W1, W2, W6. Each one fails at least 7 base
  conjuncts, always including P, D, T+, W3, PC+ and WR. BS4 is undecided on W1, W2 and W6. So no
  side witness comes near any parent. This is calibration only: a failed conjunct of a witness
  says nothing about emptiness.

## Why no (a) and no (b)

- (a) needs S ⇒ (some ancestor's sufficient condition). The natural one is
  **PinX ⇒ PC+ at (u, τu)**, which G9 and G10 are consistent with. It would have to replace the
  all-card twist normal form by PC+ data at one pair. The candidate phantoms at (u, τu) are the
  K_κ = X + τu∼A + u∼κ⁻¹τA, for odd κ ∈ Aut X inverted by τ. Here K_κ − u ≅ G − u and
  K_κ − τu ≅ G − τu. Whether p3x (no star obstruction) excludes them through PC+'s degree,
  card-multiplicity and 2-card counts is open. I have no argument for it or against it.
- (b) needs a member of P: a graph with a phantom at **every** pair (¬PC+), a failure of every one
  of P, GLUE, D, N, T+, T, U and W3, plus ¬BS4 and ¬WR, plus the H1 layer, plus S. No graph ever
  evaluated (r44: 153 C0 graphs; here, 5 witnesses) is outside PC+ and W3.

## Exact open obligation (the first (a)-candidate, fully quantified; statement only, not compiled)

`∀ n (G : SimpleGraph (Fin n)), <pin_x body> → ∃ u v, u ≠ v ∧ <PC+ body at (u, v)>`. That is,
PinX ⊆ `slice_determined` (PC+ text as in `r59_clauses`). If it holds, it kills `pin_x` on all
four leaves above it. Because `YCond` uses the same pinned pair, it would be the template for `y`.
It is not known to be true.

## Compile result (audit_dwc1.lean, 238 lines; archive `audit_dwc1.lean.txt`, log `audit_dwc1.compile.log`)

`cd lean && borg schedule run --label audit --cpu 1 -- lake env lean Recon/Scratch/<R>/audit_dwc1.lean`: exit 0, no errors, 0 `sorry`, only deprecation warnings (`push_neg`, `Set.mem_setOf_eq`). All 9
`#print axioms` lines read `[propext, Classical.choice, Quot.sound]`. Imports: Mathlib and the eight
trusted statement modules of the parents. The paths `.1^k.2` / `.1^(k+1).2.1` were first computed by
a paren-parser over the statement text, and the kernel then confirmed them. (A first attempt with
`.1^(k+2).2` landed on ¬BS4 and was rejected by the compiler.) This is a development artifact, not
a gate submission.
