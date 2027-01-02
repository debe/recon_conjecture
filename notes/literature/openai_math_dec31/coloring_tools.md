# openai/math, 31 December release: plane colouring papers and the new Lean tooling

2027-01-02. Nothing here is checked. Source: `/home/db/repositories/math`, commits `0364b3e06d..HEAD`, read only.
Every openai/math claim is UNVERIFIED. Tags: [ms] what the manuscript says, [derived] own paper argument, [local] own Lean run
with our pinned v4.36.0.

**Verdict.** No candidate for the missing card map. The kernel SAT method works inside our gate rules and is worth remembering.

Paths: P7 = `preprints/The-chromatic-number-of-the-Euclidean-plane-is-seven-December-9-2026/build/sections`,
PF = `preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections`, L = `lean/OAI`.

## 1. What was read

- P7 in full: `intro`, `overview`, `assembly`, `part1`–`part7`, `verification`, `consequences`. In large part: `voices` (to the
  hexagon lemma), `orbit` (to the curvature lemma), `lift` (to the product increments), `sea` (first half), `logic` (model
  and building rules), `skeleton` (opening), `band` (the invariant).
- PF: `intro`, `overview`; the openings of `targets` and `effective`.
- **Not read:** the other P7 sections (`local`, `six`, `parity`, `crowns`, `pipes`, `squares`, `knots`, `ribbon`, `wheels`,
  `surgery`, `carrier`, `tiles`, `pants`, `modes`, `frontier`, …), known only through `overview`; the rest of PF; the 610 files
  of `L/Geometry/PlaneColoring`, listed but not opened. `lean/docs/158.md` says PF is not formalised.

## 2. Mechanisms of the proof, and their analogue for cards

f_z : G − z → H − z is the card map at hole z; I_z is the set of bijections V(G) → V(H) that restrict to a card map at z.

| # | Mechanism [ms] | Exact analogue for cards [derived] | Gives more than deck counts? |
|---|---|---|---|
| 1 | Comparison transport (`overview`, `sea`, `lift`): a bit b on pairs of pieces with b(P,Q) = b(P′,Q′) across two contacts of the same colours. On a product of two walks the signed changes of b sum to 0 round each square, so a nonzero integral confines a whole component | b = adjacency, moved by g = f_w⁻¹f_z. A_G(x,y) = A_G(gx,gy) except where a hole is touched | No. This is the group of composites (`r79/algebra.md` §3.4; `iso_iff_comp_one`, r77). The signs need a cyclic order of three colours and a plane; composites have neither |
| 2 | Voices (`voices`, `thm:voices`): solutions of λX = m·BX are carried across edges by invertible linear maps that keep the amplitude at matched endpoints | A linear map T with T A_G = A_H T, built from matched edges. Mismatched edges are exactly the stars at the holes | No. Orthogonal or stochastic intertwiners exist already from walk data (`r79/analysis.md`, `r79/probphys.md` averaged couplings) |
| 3 | Mass Lemma (`orbit`, `lem:orbit-mass`): the signed number of ports representing a functional is conserved and equals 1, so the transport sends evaluations to evaluations | On the walk space W = span{Aᵉ1}, two vertices give the same evaluation iff their walk sequences agree, and the mass is the class size | No. It returns the walk partition we start from. Outside W, conservation needs each edge matched at both ends, that is an isomorphism |
| 4 | Table reduction (`band`, `def:band-invariant`; `schedule`): keep local records, delete those without a compatible neighbour; every realised configuration keeps compatible records | Records = card maps f_z; f_z and f_w compatible = one bijection induces both | No. For n ≥ 3, I_z ∩ I_w = Iso(G,H) (`r79/combconvex.md`), so one compatible pair is already the conclusion. Weaker compatibility is Sherali–Adams, equal to refinement (dead) |
| 5 | Regular cover (`regular`, as described in `overview`): minimise supports in an invariant law; compactness of averages gives a limit object | Minimise the support of a law on card maps, or take a limit of counterexamples | No. Finite sets need no compactness, and the limit is an infinite graph, where reconstruction is false |
| 6 | Pair law from independent draws (PF `overview`, citing `lem:projection`): P(ω(0)=i, ω(z)=j) = E[p_x(i) p_{x+h}(j)] | Replace a card map by its class-wise average | No. Averaging keeps block sums only, which is the vanishing fold of r94. Rounding back to a map is the missing step |
| 7 | Curvature (`orbit`, `lem:orbit-finite`): valences 5 and 10, no two 10s adjacent, so the surface is finite; the orbit is infinite | A surface whose vertices are cycles of composites | No. The contradiction is finite against infinite; G is finite, and no faces are given |
| 8 | Two holes (`lift`, `frontier`): loops confined round two holes accumulate on one piece, which then lies on two unit circles with one centre | Two deleted vertices z, w and nested sets fixed by composites | No. It needs accumulation in a compact plane region |
| 9 | Finite witness (`cor:finite`, de Bruijn–Erdős) | A finite set of cards that forces H ≅ G | Trivial for finite G |

**Why nothing transfers.** In the plane, one distance |x − y| tests two comparisons at once: the two endpoints share a metric that
exists before any colouring. Two cards share only G − z − w, and agreement of f_z and f_w on it is what we want to prove. The
mechanisms pay with planarity, a cyclic order or an infinite supply of points; none of these comes from symmetry of A.

**Filters.** Rows 1, 2 and 4 run unchanged for tournaments until the last step, so they cannot be the missing argument. Rows 1 and
4 hold when H is a relabelling of G, and their trigger ("some closed walk has trivial defect", "two maps are compatible") is
equivalent to H ≅ G. Row 3 is a tautology for every aligned pair.

**Grep before writing** (winding, curvature, plane colouring in `fields_menu.md`, `undeepened_lines.md`, `openai_math_r73/`, `r79/`): one
hit, the winding sign of the CFI necklace N2 (`undeepened_lines.md`, row 12), a different object. The mechanisms are new as sources, but their card translations are the dead items named above.

## 3. Lean tooling

| Part (under L) | What it does | Use here |
|---|---|---|
| `Tactic/SIMD` (78 files) | Stores a table as one big natural number, bit k of row i at position k·n + i (`Packed.lean`), and proves `∀ i < n, P i` with whole-column bit operations. The kernel does `Nat` and/or/xor/shift on literals with fast big-number arithmetic | the idea |
| `Tactic/SAT` (18) | Checks unit-propagation (RUP) proofs for clauses with a free "slot" variable. `SAT/Check/RUP.lean` (`RUP`, `valid_of_rup`), `SAT/Interface.lean` (`Entails`); each job is closed by reflexivity (`SAT/Emit.lean`) | the idea |
| `Tactic/FiniteModel` (36) | Turns rule schemas written in Lean into clauses and connects the SAT result back to the rules | no |
| `Tactic/RelationalAlgebra` (33) | Replays derivations about finite relations (joins, deletions without support) as column equations | no |
| `Tactic/{Cost,Jets,TinyLinarith,MonoidalDiagram,Langlands}` | Tactics for exponents, derivative bounds, small linear goals, string diagrams, asymptotics | no |
| `Combinatorics/DegreeTwo` (2) | `exists_neighbors_of_free_involution`: a connected graph of degree ≤ 2 with a free involution that inverts no edge has all degrees 2. `Walk.lean`: bi-infinite walks | elementary: a path reversed has a fixed vertex or an inverted edge. No new fact for Kocay chains |
| `Combinatorics/Langlands` (71, headers only; one file opened in part) | Ranked lattices, flags, cyclic-weight walks. `MatchClosure.lean` corrects a near-uniform map to a bijection by Hall's theorem | no: the bijection preserves no adjacency |

- **Axioms.** No `native_decide`, `ofReduceBool` or `axiom` declaration in `Tactic/`, `PlaneColoring/` or `Combinatorics/` [grep]. I did not
  build it or print axioms. The code relies on elaborators and macros, so it cannot pass our gate as it stands.
- **Sizes [ms].** The paper's check used 167,014 squares and a 10 MB table. The Lean build generates its certificates outside
  Lean; their size is not stated in the files I read.

### The method under our gate rules [local]

I wrote a plain checker, no meta code: a clause is a bit mask over 2m literals, the table is a `Lean.RArray`, and a proof step is
a list of earlier clause numbers from CaDiCaL (shipped with our toolchain, `--lrat`).

```lean
def ng (m r : Nat) : Nat := cond (Nat.blt r (Nat.shiftLeft 1 m)) (Nat.shiftLeft r m) (Nat.shiftRight r m)
def go (c : Nat → Nat) (m i : Nat) (hs : List Nat) : Nat → Bool := List.rec (fun _ => false) (fun h _ ih L =>
  cond (Nat.blt h i) ((fun r => cond (Nat.beq r 0) true (cond (Nat.beq (Nat.land r (Nat.sub r 1)) 0)
    (ih (Nat.lor L (ng m r))) false)) (Nat.xor (c h) (Nat.land (c h) L))) false) hs
def steps (c : Nat → Nat) (m : Nat) (H : List (List Nat)) : Nat → Bool := List.rec (fun _ => true)
  (fun h _ ih i => cond (go c m i h (c i)) (ih (Nat.succ i)) false) H
-- steps_sound: steps c m H i = true → (∀ h < i, clause h holds) → ∀ h < i + H.length, clause h holds   (about 80 lines)
```

Each run ends in `final`: no assignment satisfies all input clauses. Axioms printed: `propext`, `Classical.choice`, `Quot.sound`.

| Instance (unsatisfiable) | Variables | Clauses | Steps | Hints | Source size | Time, Mathlib import included |
|---|---|---|---|---|---|---|
| pigeonhole 7 into 6 | 42 | 133 | 1,015 | 15,721 | 105 KB | 8 s |
| random 3-SAT | 300 | 3,000 | 1,968 | 36,081 | 390 KB | 22 s |
| random 3-SAT, harder | 200 | 1,100 | 5,521 | 104,410 | 802 KB | 46 s |

**Saved:** `lean/Recon/Scratch/satcheck/` (gitignored, so this machine only): `Check.lean` (checker, `steps_sound`, small example),
`gen.py` (generator, needs CaDiCaL), `AxiomTest.lean` (axiom print, append before compiling). With `noncomputable` the
code-generation error is gone. Rerun [local], exit 0, the three standard axioms: 3,000 clauses 17 s (392 KB); 1,100 clauses,
5,521 steps 38 s (803 KB, over the gate's file limit). A proof with one hint removed is rejected. The gate was not run.

- **Limit.** The binding limit is our 512 KiB per file, about 50,000 hints with this text format, not kernel time. Larger proofs
  need a split into reduction children or hints packed into big numbers.
- **What it is for.** A finite leftover case of an all-n proof, once stated as clauses. It is not evidence for the conjecture.
- **What it is not for.** "All hypomorphic pairs on n vertices are isomorphic" needs a permutation variable per card, about n³
  variables and on the order of n⁵ clauses [derived], with heavy symmetry. Those n are known anyway (McKay, n ≤ 13).
