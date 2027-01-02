# openai/math, 31 December 2026: gravity, Navier-Stokes, vacuum collapse, new analysis Lean

**Nothing here is a result. Verdict: nothing usable, neither for a proof nor for a counterexample.**
Source: `/home/db/repositories/math`, commits `0364b3e06d..HEAD`, read only, nothing built. All manuscript facts are [ms],
UNVERIFIED. [derived] = my short paper argument, not reviewed. Target: a card isomorphism that keeps the walk classes
(N3 in `notes/sketches/conj_kelly_ulam/r94/classes.md` §3), or a pair of graphs where none exists.

## 1. What was read

Paths are under `/home/db/repositories/math/preprints/<folder>/build/main.tex`; folders are abbreviated.

| Paper | Depth |
|---|---|
| Tidal observation and steering (`Tidal-observation-…`) | introduction; Theorem `CI:prony` with proof; §`sub:CI.4`; fixed-point step of §`sub:CI.5`; part of Theorem `T:lemma`; Lemma `CG:counts` with proof |
| Universal computation (`Universal-computation-…`) | introduction (not all of the method section); Theorem `3:info` with proof |
| Navier-Stokes I (`…-I-Vorticity-…`) | abstract; Lemma `cost:quadrature`, Corollary `cost:permutation` with proofs |
| Navier-Stokes III (`…-III-Pressure-…`) | part of the introduction, Theorem `th:experiment` (statement) |
| Navier-Stokes IV (`…-IV-Stability-…`) | abstract; §`GC.b2` "Closing the bit return"; the conditional-permutation passage |
| Navier-Stokes V (`…-V-Returning-…`) | abstract; §`sec:remove` with Corollary `cor:obs` and proof |
| Vacuum I (`…-I-Failure-…`) | abstract; Theorem `thm:futures` and its sampling corollary (statements) |
| Vacuum IV (`…-IV-Stabilization-…`) | abstract; `main:many` (statement); the face-sign test before Lemma `iv:Ma3.2` |
| Vacuum VI (`…-VI-Black-hole-…`) | abstract; one proof using Kakutani-Fan-Glicksberg |
| Newtonian explosions; Sharp phase-volume; Symplectic approximation; Navier-Stokes II; Vacuum II, III, V | abstract only |

No paper was read in full. All were also searched for fixed-point, degree, permutation, relabelling and indistinguishability
terms, with capped output. The proofs of the main theorems were not opened.

**Lean** (`lean/OAI/{Analysis,MathematicalPhysics,GeometricTopology,Topology}`, 25,287 added files): folder names for most parts,
capped keyword searches; no file mentions `SimpleGraph`. Statements read, partly: `Analysis/{AffineReturn, FixedPoint, MomentProblem,
MetricEntropy, SequenceSpaces, PlaneSpectrum}` and `GeometricTopology/Continuum`. Not opened: the other `Analysis` folders,
all of `MathematicalPhysics` and `Topology`.

## 2. Mechanisms and the step where each fails

### P1. Observability: Prony nodes, then motion removes the ambiguity (`CI:prony`, `sub:CI.4`)
- [ms] Moments Σ wᵢbᵢᵐ give nodes and weights through a Hankel matrix H = V diag(wᵢbᵢ²) Vᵀ. First and second time derivatives recover the distance. The result holds only up to permutation and a reflection per site. Labels come from a prescribed order of the moduli, and reflections from a prescribed sign.
- Hypothesis: the nodes are distinct. Sites with one node give only their summed weight.
- Graph form: the moments are walk counts, and equal nodes are vertices of one walk class. So the method assumes what is missing; the distinct case is the walk-rigidity setting of round 93.
- [derived] "Motion" adds nothing. If A_G and A_H have a common equitable partition with equal quotients, and the perturbations B_G, B_H also have constant and equal block row sums (J, class diagonals, degrees), then A_G + tB_G and A_H + tB_H act by the same quotient on class-constant vectors. All walk counts and all t-derivatives agree, also vertex by vertex in a class. The srg(25,12,5,6) cards in `classes.md` §3 are such a pair.
- **Fails:** labels are an input. Separation, not transport.

### P2. Hidden state with identical local readings: secret sharing (`CG:counts`) — the encoding lead
- [ms] A bit is split by additive pads over parties. Over a full population of roles, the multiset of readings that miss a party is the same for both values of the bit.
- Exact form for graphs. Roles are functions r : [N] → {0,1}; 𝓡₀ ≠ 𝓡₁ are multisets of roles with equal restrictions to every [N]∖{i} (N ≥ 2). Build the incidence graphs G₀, G₁ with party vertices i and role vertices r, i ~ r iff r(i) = 1.
- **Killed** [derived]. The kernel of all (N−1)-marginals is spanned by the parity character, so 𝓡₀ − 𝓡₁ = c·(−1)^{|r|} with c ≠ 0. Party degrees agree, but the numbers of role vertices of odd degree differ by |c|·2^{N−1}. The degree sequences differ, so G₀ and G₁ are not hypomorphic. Roles are vertices too, and deleting one shows the rest.
- Separate gadgets per role fail sooner: one deletion leaves every other role whole.
- With party relabelling allowed per card, or uniform relabelling of one graph as the population, "equal readings" is hypomorphy itself (probphys.md M1 and M2): a restatement.

### P3. Topological fixed points (NS V `sec:remove`, NS IV `GC.b2`, Vacuum IV and VI)
- [ms] If F : [−r,r]ˡ → ℝˡ is continuous and ‖F(b) − b‖ < r, then F has a zero (Brouwer). This makes finitely many readings exact and closes the loop in which each layer prepares the next. Vacuum VI uses convex-valued images.
- **Fails:** card maps form a finite set with no continuity and no small error. Convexifying to doubly stochastic matrices gives a fractional isomorphism, which the block averages of a common equitable partition already supply; nothing makes it a permutation matrix. The parity (door) version failed in `r79/combconvex.md` §2.3.
- Lean `Analysis/FixedPoint/Cubical/Schauder.lean` (mod-2 degree) has the same scope.

### P4. Self-consistency loop with delayed cancellation (NS III `th:experiment`, NS IV)
- [ms] A disturbance a(t) is answered by −a(t−d), so every subinterval integral stays small, and the cascade is stable.
- Graph form: the refinement ladder of `classes.md` §3, where each round prepares the next partition.
- **Fails:** it controls sizes, while the ladder needs R = 0 exactly. Once the ladder ends, every tree identity is 0 = 0.

### P5. Averaging over a short list of permutations (NS I `cost:quadrature`, `cost:permutation`)
- [ms] A weighted list of permutations, polynomial in N at fixed degree m, averages every degree-m monomial as the whole symmetric group does.
- **Fails:** it concerns averages over many permutations, at small m. N3 asks for one permutation; the deck is at order n − 1. Same class as the Thorp/Fourier item (probphys.md M2).

### P6. Same past, different futures (Vacuum I `thm:futures`, Vacuum IV `main:many`)
- [ms] One interior has many nonisometric extensions; readings agree to all orders at the crossing and differ later.
- Graph form: one card with several one-vertex extensions. That is the ordinary situation at a single card. The papers fix **one** interior; a counterexample must match all n cards at once. **Fails:** no consistency across deletions.

### P7. Measured permutations and random laws (Tidal `T:lemma`(ii), Universal `3:info`)
- [ms] A reversible circuit permutes cells as a function of measured bits; two readers share much information.
- **Fails:** the permutation may depend only on measured data, so it cannot separate members of a walk class. Shared information is about probability laws and gives no map.

## 3. Checks

- Graph symmetry: P1 uses a symmetric Hankel matrix, but that is a fact about moments, not about A = Aᵀ. P2 to P7 never use it.
- Restatement: the relabelled forms of P2 are equivalent to hypomorphy. The other items have no graph statement beyond known ones.
- Already in `notes/`: CFI and parity hiding (`fields_menu.md` §2, `openai_math_r73/sweepA_lean.md` F3, F5); source names and return maps (`r79/analysis.md` M1, M2); marginals (`r79/probphys.md` M1, M2). New here: only the two short [derived] kills in P1, P2.

**Do not redo:** moment or Prony recovery with perturbed A; secret-sharing incidence graphs; Brouwer on averaged card maps.
