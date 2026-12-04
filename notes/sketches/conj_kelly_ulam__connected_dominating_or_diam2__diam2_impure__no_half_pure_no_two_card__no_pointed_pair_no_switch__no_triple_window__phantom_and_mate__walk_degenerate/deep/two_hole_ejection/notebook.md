# Notebook: `two_hole_ejection` (deep line: simultaneous apex images at two moved holes)

Step `…__phantom_and_mate__walk_degenerate` (frozen). **Everything in this file is a paper
argument. Nothing here is checked.** No graph was enumerated, sampled or counted and no search
tool was run.

## Goal

**Lemma ML (signed-cover problem; `notes/rounds/16.md`, t4 §9, t5 §6).** Setting H1: τ is an
involutive automorphism of G and 𝒰(G) = Fix(τ) (𝒰 = span of walk vectors and degree-class
indicators). M_τ is the matching graph on the τ-pairs, σ its signature. K = G^Q is an aligned
hypomorph (K − v ≅ G − v for every v) obtained by flipping the matchings on Q ⊆ E(M_τ).
**To do:** show Q is a cut of M_τ (equivalently G^Q ≅ G), or give an explicit hand-verified
counterexample (n ≥ 14). This line attacks the pinned apex kernel O1 of
`../pinned_pair_sep/notebook.md` first; closing O1 for all n is a valid intermediate result.

**Setting of the line (PAO configuration, pinned_pair_sep C1.4).** Apex pair a, u = τa, survivor
graph X = G − {a, u}, G = Ext(X; A), K = Ext(X; κA), κ ∈ Aut(X) of odd order with τκτ = κ⁻¹,
κA = A △ P_J. The pinned apex maps act on X as κ at hole u and as κ⁻¹ at hole a. J = split pairs
carrying the twist, L = the other split pairs.

**Seed (from `../moved_hole/notebook.md`).**
- (i) Orbit balance: for a κ-orbit Θ, Σ_{v∈Θ∩J, w∈L} ε(v)ε(w) m(v,w) = 0, no uniqueness premise.
- (ii) Ejection bound: with U_j = [G − {u, v_j}], A_j = [G − {a, v_j}], D_j = U_{j−1} − A_j, a chart
  at v_j ejecting e_j apices from the pair gives ‖D_{j+1} − D_j‖₁ ≤ 2e_j.
- (iii) Charts at two holes agreeing on K − {v, w} is equivalent to a global isomorphism fixing
  both holes; it may never be assumed.
- This line: at one κ-moved hole v an aligned map f : K − v → G − v fixes both b = f(u) and
  c = f(a) at once: G − {u, κ⁻¹v} ≅ G − {v, b} and G − {a, κv} ≅ G − {v, c}, b ≠ c, b ~ c iff u ~ a.
  Restrict further at a second moved hole and compose with the pinned maps.
- Kill test: if the first lemma needs uniqueness of a 2- or 3-deletion type it reduces to R3/TB
  (conditional class only); then switch to a construction attempt (ONE explicit family).

## Verified lemmas

- **C1.1 (common-card gauge and chart dictionary) (refereed, sitting 1).** PAO configuration,
  K′ := X + a(A) + u(𝔟⁻) (edge au iff ι), 𝔟⁺ = τA = κB ⊔ τA_0, 𝔟⁻ = κ⁻²τA = κ⁻¹B ⊔ τA_0,
  𝔛^± := (X; A, 𝔟^±), C := G − u = X + a(A), η := τκ (an involution of X). (1) κ̂⁻¹ = κ⁻¹ ∪ id_{a,u}
  and η̂ = η ∪ (a u) are isomorphisms K → K′; so G − u = K′ − u = C literally, G = C + u(𝔟⁺),
  K ≅ C + u(𝔟⁻). (2) Fix-type charts at v ↔ isomorphisms θ : 𝔛⁻ − κ⁻¹v → 𝔛⁺ − v (θ = f|_X ∘ κ);
  swap-type charts at v ↔ isomorphisms p : 𝔛⁻ − ηv → 𝔛⁺ − v (p = f|_X ∘ η). (3) A fix-type chart
  at v gives c(κ⁻¹v) = c(v) and c(ηv) = c(τv); a swap-type chart gives E(v) = 0 = E(τv). (4) K ≅ G
  by an isomorphism preserving {a, u} iff 𝔛⁻ ≅ 𝔛⁺. (5) Under (FL): η_M (η on Mov, identity on
  Fixκ ∪ {a}) satisfies η_M A = A, η_M 𝔟⁺ = 𝔟⁻, and is an isomorphism C → C^♯ := X^{Q″} + a(A)
  (Q″ = matching blocks between κ-moved and κ-fixed pairs); K ≅ C + u(η_M 𝔟⁺); for x ∈ Mov,
  E(x) = 0 iff C^♯ − x ≅ C − x; for z ∈ Fixκ, C^♯ − z ≅ C − z. No H1.
- **C1.2 (simultaneous apex images: the row identity) (refereed, sitting 1).** PAO configuration,
  z ∈ V(X), f any chart at z, b := f(u), c′ := f(a). (1) b ≠ c′ and b ~_G c′ iff ι = 1.
  (2) G − {z, b} ≅ C − κ⁻¹z and G − {z, c′} ≅ C − ηz. (3) Σ_{y ∈ V(X)∖z}([G − {z, y}] − [K − {z, y}])
  = E(z) + E(τz) = [G − {z, b}] + [G − {z, c′}] − [G − {z, u}] − [G − {z, a}]. (4) If f is
  pair-preserving, E(z) + E(τz) = 0; in general ‖E(z) + E(τz)‖₁ ≤ 2e(f). (5) For y ∈ V(X) ∖ z and a
  chart f_y at y: G − {u, κ⁻¹z, κ⁻¹y} ≅ K − {u, z, y} ≅ G − {b, z, f(y)} ≅ G − {f_y(u), f_y(z), y}.
- **C1.3 (walk typing of single apex images; half-cover) (refereed, sitting 1).** PAO
  configuration, v ∈ V(X), f any chart at v; φ = R_X 1_B, (R_X b_J)(v) = φ(v) − φ(κ⁻¹v),
  Z_J = supp R_X b_J, Z = supp R_X b_L. (1) f(u) = u or f(a) = a ⇒ (R_X b_J)(v) = 0.
  (2) f(u) = a or f(a) = u ⇒ (R_X b_L)(v) = 0. (3) Under (NM): if κv ∉ {v, τv}, then v ∈ Z_J or
  κv ∈ Z_J. (4) Hence under (NM), for such v, at one of the holes v, κv every chart moves both u and
  a off themselves; fix-type charts cannot exist at both. No alignment. Referee note: uses Lemma RS
  (re-derived on paper in P-C2.4) and (NM), cited to t4 §1.
- **C1.4 (two consecutive holes: removal-similarity x ≈ ηx) (refereed, sitting 1).** PAO
  configuration with (NM), v with κv ∉ {v, τv}. (1) If a chart at v sends a to u, or a chart at κv
  sends u to a, then E(v) = 0, i.e. G − {u, v} ≅ G − {a, κv}. (2) If pair-preserving charts exist at
  v and at κv, one of them is of swap type and E(v) = 0. (3) If every hole of the ⟨κ⟩-orbit Θ of v
  has a pair-preserving chart, E ≡ 0 on Θ ∪ τΘ. Referee note: in (3) Θ ⊆ Mov because of the header
  hypothesis κv ≠ v; the statement is not claimed for κ-fixed holes, where a fix-type chart gives
  no information on E(v) = c(τv) − c(v).
- **C1.5 (a forced removal-similarity that is a similarity makes J saturated) (refereed,
  sitting 1).** PAO configuration with CO(X), G without non-identity automorphisms of odd order,
  Λ = O ⋊ E, Λ_A the stabiliser of A. If x ∈ V(X) has O_x = 1 and (x ∈ F or τx ∉ Ox), and some
  λ ∈ Λ_A maps x to ηx, then J is saturated (under H1, Q is a cut).
- **C1.6 (class TH) (refereed, sitting 1).** H1, a pair i with (QA) at i and (card-pin) of
  P-C1.14, and v ∈ V(X) with (t1) for every z ∈ Ov, P_i is the only 2-set T ⊆ V ∖ z with
  G − z − T ≅ G − z − P_i; (t2) every y ∈ V(X) with G − {u_i, y} ≅ G − {u_i, v} is λv for an
  automorphism λ of G − u_i fixing u′_i; (t3) O_v = 1, and v ∈ F or τv ∉ Ov. Then every aligned
  hypomorph of G is isomorphic to G. Conditional on Theorem PM, QD(b) and Prop ISO, exactly as
  P-C1.14 (no new dependency).
- **C1.7 (ejection dichotomy) (refereed, sitting 1).** PAO configuration. (1) If J is saturated,
  every hole z ∈ V(X) has a pair-preserving chart (π̂⁻¹ or τ̂π̂⁻¹); no H1. (2) Under H1, if K is
  aligned and at some hole every chart ejects, then K ≇ G and (G, K) is a non-reconstructible pair
  (so n ≥ 14). (3) Under H1, K ≅ G forces J saturated (Prop ISO). Referee note: (2) is the general
  fact that any non-cut aligned PAO twist under H1 is a counterexample to the conjecture itself;
  the ejection hypothesis only selects one way of seeing it.
- **C1.8 (dichotomy at a hole of Z_J) (refereed, sitting 1).** PAO configuration, v ∈ Z_J, f a
  chart at v, b = f(u), c′ = f(a). Exactly one of: (i) swap type, E(v) = 0 = E(τv); (ii) c′ = u,
  b ∈ V(X): E(v) = 0 and (R_X b_L)(v) = 0; (iii) b = a, c′ ∈ V(X): E(τv) = 0 and (R_X b_L)(v) = 0;
  (iv) b, c′ ∈ V(X): with y_a = f⁻¹(a), y_u = f⁻¹(u) ∈ V(X) ∖ v, X − v ≅ G − {v, b, c′} and
  X − {v, y_a, y_u} ≅ X − {v, b, c′}. Under (NM), for every x with κx ∉ {x, τx} some
  z ∈ {x, κx} has E(z) = 0 or E(τz) = 0, or every chart at z is a double ejection (vacuously if no
  chart exists). Corollary: under (NM), a ⟨κ⟩-orbit Θ with |Θ| = 3 and Θ ∩ τΘ = ∅ has
  Θ ∪ τΘ ⊆ Z_J.
- **C1.9 (pair-defect parity of a chart) (refereed, sitting 1).** G τ-symmetric, K = G^Q in apex
  form, v ∈ V(X), f a chart at v, D_v = {{a, y}, {u, y} : y ∈ P_J ∖ v}. (1) Every f-orbit on
  unordered pairs of V ∖ v contains an even number of pairs of D_v. (2) Fix type: every cycle of
  f|_{X−v} has an even number of points of P_J ∖ v; no fix-type chart at v ∈ P_J. (3) Swap type:
  every even-length cycle has an even number of points of P_J ∖ v; at v ∈ P_J some odd-length cycle
  has an odd number of them. (4) If f is pair-preserving with f(P_J ∖ v) = P_J ∖ v, f maps G − v
  onto K − v as well, f² is a common automorphism, and f^{m′} (m′ the odd part of ord f) is a chart
  of 2-power order with the same property. (Typo in the argument: "which is 1" means "this is
  item 1".)
- **C1.10 (a single twin-type ejection is replaced by a swap-type chart) (refereed, sitting 1).**
  PAO configuration, v ∈ V(X), f a chart at v with f(a) = u, x := f(u) ∈ V(X), y := f⁻¹(a). Then
  y ∈ V(X) ∖ v, [x ∈ τA] = ι, and f restricts to h : X − {v, y} → X − {v, x}. If h extends to
  g ∈ Aut(X − v): (1) N_X(x) ∖ v = A ∖ {v, x}, (a x) ∈ Aut(G − v), (a x) ∘ f is a chart at v, and under
  (NM) a and x differ in G exactly at v; (2) g(κA ∖ v) = τA ∖ v, g(τκA ∖ v) = A ∖ v, and
  g ∪ (a u) = (a x) ∘ f is a swap-type chart at v. Same for case (iii) after τ̂-conjugation. The
  double-ejection remark after it is not part of the verified statement.
- **C2.1 (typing by 2-card types alone; exact ejection bound on Z_J) (refereed, sitting 2).** PAO
  configuration, z ∈ V(X), t_u = c(z), t_a = c(τz), s_u = c(κ⁻¹z), s_a = c(ηz) (the four apex
  entries of row z of the 2-decks of G and K), E(z) = s_a − t_u, E(τz) = s_u − t_a. (1) s_u = t_u
  or s_a = t_a ⇒ (R_X b_J)(z) = 0. (2) s_a = t_u or s_u = t_a ⇒ (R_X b_L)(z) = 0. (3) For z ∈ Z_J,
  with ε(z) := [E(z) ≠ 0] + [E(τz) ≠ 0]: ‖E(z) + E(τz)‖₁ = 2ε(z); for every chart f at z,
  f(u) ∈ V(X) unless E(τz) = 0 and f(a) ∈ V(X) unless E(z) = 0, so e(f) ≥ ε(z). (4) For z ∈ Z:
  E(z) ≠ 0 ≠ E(τz), every chart has f(u) ∈ {u} ∪ V(X), f(a) ∈ {a} ∪ V(X), f(u) = u only if
  s_u = t_u, f(a) = a only if s_a = t_a. (5) For z ∈ Z_J ∩ Z: norm 4 and every chart is a double
  ejection. No chart is assumed in (1), (2) and the norm identity. Referee note: rests on Lemma
  RS (P-Sitting 2 §0) and first passage through a in C; the four lines use ηB = B, ηA_0 = τA_0,
  κA_0 = A_0, κB = τB (P-C1.5.2).
- **C2.2′ (C2.2 with the hypothesis J ≠ ∅ added) (refereed, sitting 2; repaired by the
  referee).** PAO configuration with J ≠ ∅ (equivalently κ ≠ 1, by P-C2.5.1), CO(X), G without
  non-identity automorphisms of odd order; x ∈ V(X) with O_x = 1 and (x ∈ F or τx ∉ Ox); then
  ηx ≠ x; W := V(X) ∖ {x, ηx}. (1) If p : C − ηx → C − x is an isomorphism with p(a) = a,
  p(x) = ηx, then p(W) = W, and if p_W²(N_X(x) ∩ W) = N_X(x) ∩ W (e.g. p_W an involution),
  p̄ := p_W ∪ {a ↦ a, x ↦ ηx, ηx ↦ x} ∈ Aut(C), p̄|_X ∈ Λ_A maps x to ηx, and J is saturated.
  (2) A swap-type chart f at x with g = f|_{X−x} gives such a p = g ∘ η (p(x) = ηx iff g fixes ηx);
  for x ∈ F a fix-type chart gives p = g ∘ κ. (3) Conversely, if J = N ∩ S with π_S ∈ E(X) and
  (x ∈ F or π_S x = τx), then λ := κ⁻¹π_S is an involution in Λ_A with λx = ηx, and
  (λ ∪ id_a)|_{V(C)∖{ηx}} satisfies all hypotheses of (1) with p_W an involution.
- **C2.3 (sign transport by a pair-preserving chart) (refereed, sitting 2).** G τ-symmetric,
  K = G^Q in apex form (Q = {ij : j ∈ J}), L = N ∖ J, v ∈ V(X), f a pair-preserving chart at v,
  g := f|_{X−v} ∈ Aut(X − v), ε = +1 on A ∩ P_N, −1 on τA ∩ P_N. (1) S_A ∘ g = S_A on V(X) ∖ v, so
  g(P_N ∖ v) = P_N ∖ v. (2) Fix type: g keeps ε on P_L ∖ v and reverses it on P_J ∖ v; every
  g-cycle in P_N ∖ v has an even number of points of P_J; g fixes no point of P_J ∖ v; no
  fix-type chart at v ∈ P_J. (3) Swap type: g reverses ε on P_L ∖ v and keeps it on P_J ∖ v; every
  g-cycle in P_N ∖ v has an even number of points of P_L, so its length has the parity of its
  number of P_J-points; g fixes no point of P_L ∖ v; no swap-type chart at v ∈ P_L. (4) If every
  g-cycle in P_N ∖ v has length ≤ 2 (e.g. g an involution), g preserves P_J ∖ v and P_L ∖ v, and
  by C1.9.4 f exchanges K − v and G − v. No H1, no walk series.

## Open

_See the end of the latest sitting._

## Tried and failed

_No numbered claim of sitting 1 failed refereeing (C1.1–C1.10 all verified). The dead ends
listed inside Sitting 1 are the thinker's own and stand as recorded there._

- **C2.2 as stated (refereed, sitting 2: flawed in a degenerate case).** The header's
  "(then ηx ≠ x)" and the step "λ ≠ 1 because … ηx ≠ x" in the argument of item 3 fail when
  κ = 1 (J = ∅) and x ∈ F: then ηx = κ⁻¹x = x, λ = π_S may be the identity, and the map p of
  item 3 would need p(x) = ηx with x ∉ dom p. Explicit instance: G = path a – x – u, X = {x},
  A = {x}, κ = 1, J = ∅ (CO(X) and Aut(G) = ℤ/2 hold). Repair: add J ≠ ∅ (equivalently κ ≠ 1,
  P-C2.5.1); the repaired statement C2.2′ checks line by line and is listed under Verified
  lemmas. The flaw does not touch the non-cut kernel, where J ≠ ∅ always.

## Sittings

### Sitting 1

Date 2026-12-04. Outcome: **progress; not a proof of ML, not a counterexample.** New claims
C1.1–C1.10 (C1.8–C1.10 are in the Addendum), each with a complete paper argument. Nothing here is
checked. No graph was enumerated, sampled or counted; no search tool was run; no example graph
is introduced.
The kill test of the seed fired (see "Kill test" below): the first lemma, as posed, needs a
uniqueness-type premise.

#### 0. Conventions

All notation of `../pinned_pair_sep/notebook.md` (Sitting 1 §0, Sitting 2 §0) is kept; its claims
are cited as P-C1.x, P-C2.x. A **PAO configuration** is (X, τ, A, κ, J) as in P-C1.4:
τ, κ ∈ Aut(X), τ² = 1, κ of odd order, τκτ = κ⁻¹, κA = A △ P_J with J a set of τ-pairs split by A.
G = Ext(X; A) = X + a(A) + u(τA), K = Ext(X; κA) = X + a(κA) + u(τκA) (edge au iff ι in both).
- B := A ∩ V_J, A_0 := A ∩ V_0 (P-C1.5): κB = τB, κA_0 = A_0, κτA_0 = τA_0, B △ τB = P_J,
  A_0 △ τA_0 = P_L.
- **η := τκ** ∈ Aut(X). η² = τκτκ = κ⁻¹κ = 1; ηκ = κ⁻¹η; ηB = B; ηA_0 = τA_0; η(κB) = κ⁻¹B.
- **𝔟⁺ := τA = κB ⊔ τA_0** and **𝔟⁻ := κ⁻²τA = κ⁻¹B ⊔ τA_0** (κ⁻² fixes τA_0).
- **C := G − u = X + a(A)** (the apex card). For x ∈ V(X): c(x) := the isomorphism type of
  C − x = G − {u, x}, and **E(x) := c(ηx) − c(x)** in the free abelian group on types. E(ηx) = −E(x).
- τ̂ := τ ∪ (a u) ∈ Aut(G) ∩ Aut(K). So G − {a, x} ≅ G − {u, τx}: its type is c(τx).
- A **chart at z** (z ∈ V(X)) is an isomorphism f : K − z → G − z. It is **pair-preserving** if
  f{a, u} = {a, u}; then it is of **fix type** (f(a) = a) or **swap type** (f(a) = u). Otherwise it
  **ejects**; e(f) := |{a, u} ∖ f{a, u}| ∈ {0, 1, 2}.
- (NM) "names are walk series": W_G(x) = W_G(y) implies y ∈ {x, τx}. It holds under H1 (t4 §1).
- Mov, Fixκ as in P-Sitting 2 §0. Where stated, (FL): κ fixes P_L pointwise (true under H1 when K
  is aligned, P-C1.10.4). Under (FL): **η_M** := η on Mov, the identity on Fixκ ∪ {a}; it is an
  involution of V(C).

#### C1.1 The common-card gauge and the chart dictionary

**Claim.** For a PAO configuration put K′ := X + a(A) + u(𝔟⁻) (edge au iff ι) and
𝔛^± := (X; A, 𝔟^±), the graph X with two distinguished vertex sets. Then:
1. κ̂⁻¹ := κ⁻¹ ∪ id_{a,u} and η̂ := η ∪ (a u) are isomorphisms K → K′. Hence
   G − u = K′ − u = C **literally**, G = C + u(𝔟⁺) and K ≅ C + u(𝔟⁻).
2. (Dictionary.) Let v ∈ V(X). Fix-type charts at v correspond bijectively to isomorphisms
   θ : 𝔛⁻ − κ⁻¹v → 𝔛⁺ − v (graph isomorphisms X − κ⁻¹v → X − v mapping A onto A and 𝔟⁻ onto 𝔟⁺,
   holes removed), by θ = f|_X ∘ κ. Swap-type charts at v correspond bijectively to isomorphisms
   p : 𝔛⁻ − ηv → 𝔛⁺ − v, by p = f|_X ∘ η.
3. (First colour.) A fix-type chart at v gives c(κ⁻¹v) = c(v) and c(ηv) = c(τv). A swap-type
   chart at v gives c(ηv) = c(v) and c(κ⁻¹v) = c(τv), i.e. E(v) = 0 = E(τv).
4. K ≅ G by an isomorphism preserving {a, u} iff 𝔛⁻ ≅ 𝔛⁺.
5. (Mirror form, under (FL); this is P-C2.6.3 read in the K′ gauge.) η_M A = A, η_M 𝔟⁺ = 𝔟⁻, and η_M is an isomorphism
   C → C^♯ := X^{Q″} + a(A), where Q″ is the set of matching blocks between κ-moved and κ-fixed
   pairs (P-C2.6). So K ≅ C + u(η_M 𝔟⁺), and for x ∈ Mov: E(x) = 0 iff C^♯ − x ≅ C − x; for
   z ∈ Fixκ always C^♯ − z ≅ C − z.

**Argument.**
1. κ⁻¹(κA) = A and κ⁻¹(τκA) = κ⁻²τA = 𝔟⁻ (as κ⁻¹τκ = κ⁻²τ). η̂ sends a to u and u to a:
   the new neighbourhood of u is η(κA) = τκ²A = κ⁻²τA = 𝔟⁻, the new one of a is
   η(τκA) = τκτκA = A. The pair {a, u} keeps its state.
2. κ̂ : K′ → K maps κ⁻¹v to v and fixes a, u; so F := f ∘ κ̂ is an isomorphism K′ − κ⁻¹v → G − v
   with F(a) = f(a), F(u) = f(u). f is of fix type iff F fixes a and u iff θ := F|_X maps
   X − κ⁻¹v onto X − v with θ(A ∖ κ⁻¹v) = A ∖ v and θ(𝔟⁻ ∖ κ⁻¹v) = 𝔟⁺ ∖ v. η̂ : K′ → K (an
   involution as a permutation) maps ηv to v and exchanges a, u; so F̃ := f ∘ η̂ has F̃(a) = f(u),
   F̃(u) = f(a), and f is of swap type iff F̃ fixes a and u iff p := F̃|_X is as stated. Both
   correspondences are inverted by composing with κ̂⁻¹, resp. η̂.
3. θ ∪ id_a : C − κ⁻¹v → C − v and p ∪ id_a : C − ηv → C − v are isomorphisms (first colour).
   For the second colour use t₊ := τ, t₋ := κ⁻²τ ∈ Aut(X): t₊𝔟⁺ = A and t₋𝔟⁻ = κ⁻²τκ⁻²τA = A.
   So t₊θt₋⁻¹ ∪ id_a is an isomorphism C − t₋κ⁻¹v → C − τv, and t₋κ⁻¹v = κ⁻²τκ⁻¹v = κ⁻¹τv = ηv.
   Likewise t₊pt₋⁻¹ ∪ id_a : C − t₋ηv → C − τv with t₋ηv = κ⁻²τ·τκ v = κ⁻¹v. Finally
   E(τv) = c(ητv) − c(τv) = c(κ⁻¹v) − c(τv).
4. An isomorphism K′ → G fixing a and u restricts to an isomorphism 𝔛⁻ → 𝔛⁺ and conversely.
   One that exchanges a and u restricts to μ ∈ Aut(X) with μA = 𝔟⁺, μ𝔟⁻ = A; then τμ maps A to
   τ𝔟⁺ = A and 𝔟⁻ to τA = 𝔟⁺.
5. V_J ⊆ Mov (P-C2.6.1), so B, κ^{±1}B ⊆ Mov and ηB = B, η(κB) = κ⁻¹B. By (FL),
   A_0 ∩ Mov = τA_0 ∩ Mov, and it is κ-invariant, so η fixes it as a set. On Fixκ, η_M is the
   identity. This gives η_M A = A and η_M 𝔟⁺ = 𝔟⁻. η is an automorphism of X[Mov]; for z ∈ Fixκ
   the set N_X(z) ∩ Mov is κ-invariant, so η maps it to τ(N_X(z) ∩ Mov) = N_X(τz) ∩ Mov. So
   η_M X is X with every matching block between a moved pair and a fixed pair flipped, i.e.
   X^{Q″}. For x ∈ Mov, η_M maps C − ηx onto C^♯ − x; for z ∈ Fixκ it maps C − z onto C^♯ − z. ∎

Reading. In this gauge G and K are two one-vertex extensions of the same card C, by 𝔟⁺ and
by its mirror image η_M 𝔟⁺; η_M is *not* an automorphism of C unless Q″ = ∅ (then J is
saturated, P-C2.6.1), but it carries C onto the hub-twisted copy C^♯. As I remember it, this is
the outer shape of Stockmeyer's tournament pairs: a base with an involution ι that is not an
automorphism, the base minus x isomorphic to the base minus ιx, and two ι-mirror one-vertex
extensions. **UNVERIFIED**: I did not re-read the construction, and the repository's note
(`notes/literature/card_maps_beyond_counts.md` §2.1) locates the tournament twist inside an
antipodal pair, which a graph excludes. So the resemblance is only at the level "base plus
mirror extension"; it suggests that a proof of O1 has to use H1 or τ̂ at the second attachment.

#### C1.2 Simultaneous apex images: the row identity

**Claim.** PAO configuration, z ∈ V(X), f any chart at z, b := f(u), c′ := f(a). Then:
1. b ≠ c′, and b ~_G c′ iff ι = 1.
2. G − {z, b} ≅ C − κ⁻¹z and G − {z, c′} ≅ C − ηz. (Also G − {z, u} = C − z and
   G − {z, a} ≅ C − τz.)
3. Σ_{y ∈ V(X)∖z} ([G − {z, y}] − [K − {z, y}]) = E(z) + E(τz)
   = [G − {z, b}] + [G − {z, c′}] − [G − {z, u}] − [G − {z, a}].
4. If f is pair-preserving, E(z) + E(τz) = 0. In general ‖E(z) + E(τz)‖₁ ≤ 2e(f).
5. (Second hole.) For y ∈ V(X) ∖ z and any chart f_y at y:
   G − {u, κ⁻¹z, κ⁻¹y} ≅ K − {u, z, y} ≅ G − {b, z, f(y)} ≅ G − {f_y(u), f_y(z), y}.

**Argument.** 1: f is an isomorphism of the cards. 2: f restricts to K − {z, u} → G − {z, b}, and
κ̂⁻¹ maps K − {u, z} onto K′ − {u, κ⁻¹z} = C − κ⁻¹z; f restricts to K − {z, a} → G − {z, c′}, and η̂
maps K − {a, z} onto K′ − {u, ηz} = C − ηz (C1.1.1). 3: f is a bijection V ∖ z → V ∖ z with
K − {z, y} ≅ G − {z, f(y)}, so Σ_{y ∈ V∖z}[K − {z, y}] = Σ_{y′ ∈ V∖z}[G − {z, y′}]. The terms y = u, a
on the left are c(κ⁻¹z) + c(ηz); the terms y′ = u, a on the right are c(z) + c(τz). Subtract, and
use E(τz) = c(κ⁻¹z) − c(τz) (ητ = κ⁻¹). 4: if f{a, u} = {a, u}, the four types in 3 cancel in
pairs; each ejected apex leaves at most two uncancelled terms. 5: κ ∪ id_a : G − u → K − u
maps κ⁻¹z, κ⁻¹y to z, y; then restrict f, resp. f_y. ∎

So the D-track of the predecessor is D_{j+1} = −E(v_j), and its variation identity is item 3: the
only content of "simultaneous images" at one hole is that two prescribed G-only 2-card types,
c(κ⁻¹z) and c(ηz), occur in row z of the 2-deck of G at two distinct vertices b, c′ with the
adjacency of the apex pair. Items 2 and 5 are G-only coincidences; none is contradictory by
itself (see Kill test).

#### C1.3 Walk typing of single apex images, and the half-cover lemma

Here φ := R_X 1_B, R_X b_J = φ − P_κφ, i.e. (R_X b_J)(v) = φ(v) − φ(κ⁻¹v) (P-C1.10.1);
Z_J := supp(R_X b_J), Z := supp(R_X b_L).

**Claim.** PAO configuration, v ∈ V(X), f any chart at v (pair-preserving or not).
1. If f(u) = u or f(a) = a, then (R_X b_J)(v) = 0.
2. If f(u) = a or f(a) = u, then (R_X b_L)(v) = 0.
3. (Half-cover.) Assume (NM). If κv ∉ {v, τv}, then v ∈ Z_J or κv ∈ Z_J.
4. Hence, under (NM), for every v with κv ∉ {v, τv}: at one of the holes v, κv **every** chart
   f has f(u) ≠ u and f(a) ≠ a. In particular fix-type charts cannot exist at both.

No alignment is used. Items 1, 2 extend P-C2.4.2–3 from pair-preserving charts to all charts.

**Argument.**
1. Let f(u) = u. By C1.2.2 with b = u, C − v = G − {v, u} ≅ C − κ⁻¹v. Lemma RS in C gives
   W_C(κ⁻¹v) = W_C(v). First passage through a: W_C(x) = W_X(x) + t·W_C(a)·(R_X 1_A)(x) for
   x ∈ V(X); W_X is κ-invariant and W_C(a) is invertible, so (R_X 1_A)(κ⁻¹v) = (R_X 1_A)(v).
   1_A = 1_B + 1_{A_0} and R_X 1_{A_0} is κ-invariant, so φ(κ⁻¹v) = φ(v). If instead f(a) = a,
   then τ̂fτ̂ is a chart at τv sending u to τ̂f(a) = u, so (R_X b_J)(τv) = 0, and R_X b_J is
   τ-antisymmetric.
2. Let f(u) = a. By C1.2.2 with b = a: G − {v, a} ≅ C − κ⁻¹v, and G − {v, a} ≅ C − τv. So
   W_C(κ⁻¹v) = W_C(τv), hence (R_X 1_A)(κ⁻¹v) = (R_X 1_A)(τv). The left side is
   φ(κ⁻¹v) + (R_X 1_{A_0})(v). The right side is (R_X 1_{τA})(v) = (R_X 1_{κB})(v) + (R_X 1_{τA_0})(v)
   = φ(κ⁻¹v) + (R_X 1_{τA_0})(v). So (R_X(1_{A_0} − 1_{τA_0}))(v) = 0, and 1_{A_0} − 1_{τA_0} = b_L
   (P-C1.5.3). If f(a) = u, apply this to τ̂fτ̂ at τv (it sends u to a) and use antisymmetry.
3. P-C1.10.2 (no alignment needed): W_G(κv) − W_G(v) = t·W_G(a)·(φ(κv) − φ(κ⁻¹v)). If
   v, κv ∉ Z_J then φ(v) = φ(κ⁻¹v) and φ(κv) = φ(v), so W_G(κv) = W_G(v), and (NM) gives
   κv ∈ {v, τv}.
4. From 1 and 3. ∎

Reading. Z_J is τ-invariant, and in general not κ-invariant; on a κ-orbit with Θ ∩ τΘ = ∅ no two cyclically
consecutive points lie outside Z_J, so at more than half of the points of Θ every chart takes
both apex vertices off themselves. On Mov swap type is walk-consistent everywhere (Z ⊆ Fixκ under
H1 and alignment), so walk data never force an ejection and never forbid one.

#### C1.4 Two consecutive holes: the removal-similarity x ≈ ηx

**Claim.** PAO configuration with (NM); v ∈ V(X) with κv ∉ {v, τv}.
1. If some chart at v sends a to u, or some chart at κv sends u to a, then E(v) = 0, i.e.
   C − v ≅ C − ηv, i.e. **G − {u, v} ≅ G − {a, κv}**.
2. If there are pair-preserving charts at v and at κv, then at least one of them is of swap type
   and E(v) = 0.
3. (Pure orbits.) If every hole of the ⟨κ⟩-orbit Θ of v has a pair-preserving chart, then
   E ≡ 0 on Θ ∪ τΘ: every x ∈ Θ ∪ τΘ is removal-similar in the apex card C to ηx. In the notation
   of the predecessor: U_j = A_{j+1} for all j, also when Θ ∩ τΘ = ∅.

**Argument.** 1: if f(a) = u, C1.2.2 with c′ = u gives C − v = G − {v, u} ≅ C − ηv. If f′ is a
chart at κv with f′(u) = a, C1.2.2 with b = a gives G − {κv, a} ≅ C − κ⁻¹κv = C − v, and
G − {κv, a} ≅ C − τκv = C − ηv. Then G − {u, ηv} ≅ G − {a, τηv} = G − {a, κv} by τ̂. 2: by C1.3.4
the two charts are not both of fix type; a swap-type chart at v sends a to u, one at κv sends u
to a. 3: for x ∈ Θ with κx ∉ {x, τx} use 2. κx = x does not occur (Θ ⊆ Mov or the claim is
empty), and if κx = τx then ηx = x and E(x) = 0 trivially. τΘ is the ⟨κ⟩-orbit of τv, and
τ̂-conjugation carries pair-preserving charts at x to pair-preserving charts at τx. ∎

Compared with the predecessor: there "every hole admits a pair-preserving chart" gave D constant,
and D = 0 only for τΘ = Θ. With the half-cover lemma D = 0 on every pure orbit. By C1.1.5, under
(FL) the conclusion of 3 says: on Θ ∪ τΘ the hub-twisted card C^♯ = η_M C is an aligned
hypomorph of C. It is isomorphic to C (by η_M), so no contradiction with anything arises; what
is forced is that η_M, which is not an automorphism of C, acts by removal-similarities.

#### C1.5 If the forced removal-similarity is a similarity, the twist is a cut

**Claim.** PAO configuration with CO(X), G without non-identity automorphisms of odd order (both
hold under H1 with (QA) at i), Λ = O ⋊ E, Λ_A the stabiliser of A. Let x ∈ V(X) with trivial
stabiliser O_x = 1 and with x ∈ F or τx ∉ Ox. If some λ ∈ Λ_A maps x to ηx, then J is saturated
(K ≅ G; under H1, Q is a cut).

**Argument.** λ = κ_λπ_S with κ_λ ∈ O, π_S ∈ E (P-C1.3), and π_S x ∈ {x, τx}; ηx = κ⁻¹τx.
- If x ∈ F: κ_λ x = κ⁻¹x, so κκ_λ ∈ O_x = 1.
- If x ∉ F and π_S x = x: κ_λ x = κ⁻¹τx, so τx = κκ_λ x ∈ Ox, excluded.
- If x ∉ F and π_S x = τx: κ_λτx = κ⁻¹τx, so κκ_λ ∈ O_{τx}. For κ″ ∈ O: κ″τx = τx iff
  τκ″τx = x iff κ″⁻¹x = x. So O_{τx} = O_x = 1.
In the surviving cases κ_λ = κ⁻¹, so κ⁻¹π_S ∈ Λ_A, and P-C2.5.3 (ii) ⇒ (i) gives saturation. ∎

So in a non-cut kernel, on every orbit to which C1.4 applies and on which O acts freely without
τ-invariant orbit, x and ηx are **pseudo-similar** in C = G − u (removal-similar, not similar by
an automorphism fixing a). Pseudo-similarity alone is not contradictory: graphs in which every
vertex has a pseudo-similar mate exist (Lauri, Discrete Math. 267 (2003) 197–211, abstract only,
**UNVERIFIED**; Kimble–Schwenk–Stockmeyer, J. Graph Theory 5 (1981), **UNVERIFIED**).

#### C1.6 Class TH (G-only; what the two-hole line gives without a new idea)

**Claim.** Assume H1 and a pair i with (QA) at i and (card-pin) of P-C1.14, and a vertex
v ∈ V(X), X = G − P_i, O the odd-order automorphisms of X, such that
- (t1) for every z ∈ Ov: P_i is the only 2-set T ⊆ V ∖ z with G − z − T ≅ G − z − P_i;
- (t2) for every y ∈ V(X) with G − {u_i, y} ≅ G − {u_i, v}: y = λv for an automorphism λ of
  G − u_i fixing u′_i;
- (t3) O_v = 1, and v ∈ F or τv ∉ Ov.

Then every aligned hypomorph of G is isomorphic to G. (Conditional on Theorem PM and QD(b),
exactly as P-C1.14.)

**Argument.** As in P-C1.14, an aligned hypomorph is K = G^Q, it has a pinned card map at u_i, and
P-C1.4 gives the PAO normal form K₁ = Ext(X; κA), aligned, with [Q] = [{ij : j ∈ J}]. If κ = 1
then J = ∅. Otherwise κv ≠ v and κv ≠ τv by (t3). A chart f at z ∈ {v, κv} maps P_i to a 2-set T
with G − z − T ≅ K₁ − z − P_i = X − z = G − z − P_i, so T = P_i by (t1). C1.4.2 gives
C − v ≅ C − ηv, (t2) gives λ ∈ Λ_A with λv = ηv, and C1.5 makes J saturated. ∎

(t1) is a 3-deletion uniqueness and (t2) a no-pseudo-similarity condition on 2-cards through
u_i: both are of the R3/TB kind (restrictions of TB to cards through u_i and through Ov), and TH
is incomparable with TB and with KF′. Whether TH has members inside the step is not known. I do
not recommend a build.

#### C1.7 The ejection dichotomy (outcome of the construction attempt)

**Claim.** PAO configuration.
1. If J is saturated, every hole z ∈ V(X) has a pair-preserving chart. (No H1.)
2. Under H1: if K is aligned and at some hole every chart ejects, then K ≇ G, i.e. (G, K) is a
   pair of non-isomorphic hypomorphic graphs, a counterexample to the reconstruction conjecture
   itself (so n ≥ 14 by McKay's verification).
3. Under H1, K ≅ G forces J saturated (Prop ISO). So an aligned PAO configuration with J not
   saturated and K ≅ G exists only outside H1.

**Argument.** 1: J = N ∩ S for a union S of components of M − i, so π_S ∈ Aut(X), π_S A =
A △ P_J = κA, π_SτA = τκA, and π̂ := π_S ∪ id_{a,u} is an isomorphism G → K. If π_S z = z, then
π̂⁻¹ is a fix-type chart at z; otherwise π_S z = τz and τ̂π̂⁻¹ is a swap-type chart at z. 2: by 1,
J is not saturated; under H1 K ≇ G (Prop ISO); K − x ≅ G − x for x ∈ V(X) by alignment and for
x ∈ {a, u} by the pinned maps. 3: Prop ISO. ∎

So the fallback of the seed, "one explicit aligned PAO family with e ≥ 1 at every moved hole",
has no calibration value: inside H1 such a family is a counterexample to the reconstruction
conjecture, and outside H1 (K ≅ G through an isomorphism that moves τ-orbits) it would only show
that the first lemma needs H1, which P-C1.8 and t5 §2.6 already show for the apex cards. I did
not construct one, and I have no evidence that one exists.

#### Kill test: outcome

The first lemma of the seed ("the pair (b, c′) chosen at v, with its restriction at a second
hole, forces e = 0 or a 3-deletion coincidence that contradicts H1 plus (QA) on X") **fails the
kill test.** What the simultaneous choice provides is exactly C1.2: two G-only 2-card
coincidences (item 2) and a chain of G-only 3-deletion coincidences (item 5).
- Walk typing (C1.3) constrains a chart only through an apex that lands on an apex. For
  b = f(u) ∈ V(X), Lemma N gives W_G(u) − W_G(b) = t·W_G(v)·(R_{G−v}δ_v)(b) ≠ 0, and the only
  walk-level constraint on δ_v is δ_v ⊥ 𝒰(G − v); the step's residual (¬WR) supplies such vectors at every
  vertex. So H1 does not contradict an ejecting chart, and (QA) on X says nothing about
  G − {v, b, c′}, which need not be τ-symmetric.
- To exclude b ∉ {a, u} one needs that the type c(κ⁻¹v) occurs in row v of the 2-deck of G only at
  apex vertices, or that X − v occurs in G − v only at P_i ((t1) of C1.6). Both are uniqueness
  premises of the R3/TB kind. The resulting statement is the conditional class TH (C1.6).
- The fallback construction has no calibration value (C1.7).

So this line does not prove ML. What it adds without any uniqueness premise is C1.1–C1.5 and
C1.7.

#### What this sitting covers and what it leaves open

- **O1 (PAO kernel): still open.** New necessary conditions on a non-cut kernel (H1, K aligned,
  PAO normal form): for every v ∈ V(X) with κv ∉ {v, τv}, either
  - (E) at v or at κv every chart ejects an apex vertex, or
  - (S) G − {u, v} ≅ G − {a, κv}, i.e. v is removal-similar in the apex card C = G − u to its
    mirror image ηv (C1.4); and if O acts freely on the orbit of v and that orbit is not
    τ-invariant, v and ηv are pseudo-similar there, not similar (C1.5).
  At the holes of Z_J (more than half of every such orbit, C1.3) no chart keeps an apex vertex
  in place, and at the holes of Z no chart exchanges them or sends one onto the other.
- **Why it does not close.** In the pure case (S) the configuration is a card C with a mirror
  η_M that is not an automorphism but maps moved vertices to removal-similar ones, and two
  mirror extensions (C1.1.5 and the reading after C1.1). Excluding it needs control of
  the exotic automorphisms of X − v (those that move N_X(v)); H1 controls only G, and every tool
  on record that controls a deleted graph asks for asymmetry of a deleted quotient (QD(a), QD(b),
  P-C2.2, P-C2.3) or for uniqueness of a deletion type (TB, KF′, TH).
- New open items:
  - **O8.** On a pure orbit (S) holds, and under the freeness hypotheses of C1.5 a non-cut
    kernel has v and ηv pseudo-similar in C. Can this happen at every v of an orbit pair when
    the isomorphisms come from swap-type charts, p_v = g_vη with g_v ∈ Aut(X − v),
    g_v(κA ∖ v) = τA ∖ v, g_v(τκA ∖ v) = A ∖ v? The chain of p_v runs from v to ηv. If it has
    length 1 (p_v(v) = ηv) and p_v is an involution off {v, ηv}, then p_v extended by ηv ↦ v is
    an element of Λ_A mapping v to ηv, and C1.5 applies.
  - **O9.** At a hole of Z_J the possible apex images are (f(u), f(a)) ∈ {(a, u)} ∪ {(a, x), (x, u),
    (x, y) : x, y ∈ V(X)}. Is e(f) = 1 excluded under H1?
  - **O10.** If all hub blocks sit at one κ-fixed pair s, then Q″ ⊆ star(s) and K ≅ G^{Q″} is in
    apex form at s as well. Does a pin at u_s with (QA) at s give a second PAO structure that is
    incompatible with the first? Not developed; no claim is made.

#### Blocked: three sub-routes, and the one pursued

1. *Pure orbits* (pursued): typing of all charts and the half-cover lemma give D ≡ 0 on every
   pure orbit (C1.3, C1.4), and a closure when the forced removal-similarity is a similarity
   (C1.5). Stops at pseudo-similarity (O8).
2. *Two pair-preserving charts of different type* (swap at a moved v, fix at w ∈ Z), composed on
   K − {v, w}: with g_v, g_w their restrictions to X, the map τg_wg_v⁻¹ is an isomorphism
   (X; A, τA) − {v, g_v(w)} → (X; A, τA) − {τw, τg_w(v)}, i.e. a G-only 2-card coincidence fixing
   a and u. Nothing contradicts it without TB at (v, w).
3. *Two apexes* (O10). Needs two pins; not developed.

#### Lean notes

| Piece | Statement shape | Mathlib | Risk |
|---|---|---|---|
| C1.1.1–2, C1.2 | `Iso` restrictions and compositions on `SimpleGraph.induce` of complements | `SimpleGraph.Iso`, `SimpleGraph.induce`, `Equiv.Perm` | medium (bookkeeping of holes) |
| C1.3.1–2 | need Lemma RS coefficientwise | as the checked walk files, `Matrix.mulVec` | high |
| C1.3.3 | one line from P-C1.10.2 and (NM) | — | low once P-C1.10 exists |
| C1.5 | subgroup computation in O ⋊ E | `MulAction.stabilizer`, P-C1.3 | medium |
| C1.6 | long ∀-statement (three uniqueness clauses) | no new `structure` | high (fidelity) |

No build is recommended: nothing here closes a child of the step.

#### Where this could break

- **C1.1.** The identities ηκ = κ⁻¹η, κ⁻¹τκ = κ⁻²τ and κ⁻²τA_0 = τA_0 (P-C1.5.2). Item 5 needs (FL)
  and V_J ⊆ Mov.
- **C1.2.** Only restrictions of f, κ̂⁻¹, η̂, τ̂. The type identity in item 3 uses ητ = κ⁻¹.
- **C1.3.** Lemma RS (paper; its literature source is UNVERIFIED in P-Sitting 2), first passage
  through a in C, and P-C1.10.2. (NM) is the only use of H1.
- **C1.4.** Rests on C1.3.4; the exceptional points κx = τx are handled by ηx = x.
- **C1.5.** Rests on P-C1.3 (Burnside) and P-C2.5.3; "similar" means similar by an automorphism of
  C fixing a.
- **C1.6.** Conditional on Theorem PM and QD(b), like P-C1.14.
- **C1.7.** Prop ISO (t4 §3.2).
- **Prior.** Neutral. Nothing here is evidence for or against ML.

#### Sources

- In this repo: `../pinned_pair_sep/notebook.md` (P-C1.3–C1.5, P-C1.10, P-C1.14, P-C2.4–C2.6,
  P-C2.9), `../moved_hole/notebook.md` (orbit balance, ejection bound), t4 §§1, 3.2, 4.1
  (names, Prop ISO, Lemma N), `../ideas/triage.md` (R3, TB), `notes/rounds/16.md`, `17.md`,
  `notes/literature/card_maps_beyond_counts.md` §§1.2, 2.1.
- Lauri, *Constructing graphs with several pseudosimilar vertices or edges*, Discrete Math. 267
  (2003) 197–211, and Kimble–Schwenk–Stockmeyer, *Pseudosimilar vertices in a graph*, J. Graph
  Theory 5 (1981): cited from a web search of abstracts in this sitting, not opened
  (**UNVERIFIED**). McKay's verification for n ≤ 13: as in the project map.
- C1.1–C1.7 are my own paper arguments of this sitting, **not refuter-checked**.

#### Addendum to Sitting 1 (written after re-reading C1.1–C1.7 line by line)

Clarification for the Kill test: in "Lemma N" there, for a chart f at v put
δ_v := 1_{f(N_K(v))} − 1_{N_G(v)} on V ∖ v. First passage through v in G and in K, with
W_K = W_G pointwise (twists keep walk series) and f an isomorphism of the cards, gives
W_K(x) − W_G(f(x)) = t·W_G(v)·(R_{G−v}δ_v)(f(x)) for x ≠ v; take x = u.

#### C1.8 The dichotomy at a hole of Z_J: one removal-similarity, or double ejection

**Claim.** PAO configuration, v ∈ Z_J, f a chart at v, b := f(u), c′ := f(a). Exactly one of:
- (i) f is of swap type; then E(v) = 0 and E(τv) = 0.
- (ii) c′ = u and b ∈ V(X); then E(v) = 0, i.e. G − {u, v} ≅ G − {a, κv}, and (R_X b_L)(v) = 0.
- (iii) b = a and c′ ∈ V(X); then E(τv) = 0, i.e. G − {a, v} ≅ G − {u, κ⁻¹v}, and
  (R_X b_L)(v) = 0.
- (iv) (double ejection) b, c′ ∈ V(X). Then y_a := f⁻¹(a) and y_u := f⁻¹(u) lie in V(X) ∖ v,
  X − v ≅ G − {v, b, c′} (a graph that contains a and u), and
  X − {v, y_a, y_u} ≅ X − {v, b, c′}.

Hence, under (NM), for every x ∈ V(X) with κx ∉ {x, τx} there is z ∈ {x, κx} such that either
E(z) = 0 or E(τz) = 0, or every chart at z is a double ejection.

**Argument.** By C1.3.1, b ≠ u and c′ ≠ a, so (b, c′) ∈ {(a, u)} ∪ ({a} × V(X)) ∪ (V(X) × {u}) ∪
V(X)², which are the four cases. (i): C1.1.3. (ii): C1.2.2 with c′ = u gives c(v) = c(ηv);
C1.3.2 gives the walk condition. (iii): C1.2.2 with b = a gives [G − {v, a}] = c(κ⁻¹v), and
[G − {v, a}] = c(τv); so E(τv) = c(κ⁻¹v) − c(τv) = 0, and by τ̂ this reads
G − {a, v} ≅ G − {u, κ⁻¹v}; C1.3.2. (iv): f maps K − {v, a, u} = X − v onto G − {v, b, c′};
a, u are vertices of G − v outside {b, c′}, so they have preimages y_a, y_u ∈ V(X) ∖ v, and f
maps X − {v, y_a, y_u} onto G − {v, b, c′, a, u} = X − {v, b, c′}. The last sentence is C1.3.3
(one of x, κx lies in Z_J). ∎

**Corollary (orbits of length 3).** Under (NM), if Θ is a ⟨κ⟩-orbit with |Θ| = 3 and Θ ∩ τΘ = ∅,
then Θ ∪ τΘ ⊆ Z_J: at every hole of Θ ∪ τΘ every chart is of one of the types (i)–(iv).
*Argument.* For x ∈ Θ, κx ∉ {x, τx}, so by P-C1.10.2 and (NM) φ(κx) ≠ φ(κ⁻¹x) = φ(κ²x), i.e.
(R_X b_J)(κ²x) = φ(κ²x) − φ(κx) ≠ 0; x was arbitrary in Θ, and Z_J is τ-invariant. ∎
(The hub orbits of P-C2.6.2 may have length 3, so this is the minimal hub situation.)

So the pure/ejecting split of the predecessor is refined to: a non-cut kernel has, on every
free orbit pair, at more than half of the holes, either one of the two G-only 2-card
coincidences G − {u, z} ≅ G − {a, κz}, G − {a, z} ≅ G − {u, κ⁻¹z}, or a double ejection with its
3-deletion coincidence inside X − z. Neither alternative is contradictory on its own evidence.

#### Dead ends of this sitting (for the referee's list)

1. *The first lemma of the seed as posed.* It needs uniqueness of a 2- or 3-deletion type
   (Kill test). Without it, ejection is unconstrained at walk level.
2. *A walk or closed-walk contradiction from the forced removal-similarity C − x ≅ C − ηx.*
   (R_X 1_A)(ηx) = (R_X 1_A)(x) − (R_X b_L)(x), so W_C(ηx) = W_C(x) holds exactly when
   (R_X b_L)(x) = 0, and then R_C(ηx, ηx) = R_C(x, x) as well; (R_X b_L)(x) = 0 is automatic on
   Mov under H1 and alignment. (Agrees with the recorded dead end on walk data.)
3. *Pseudo-similarity theory as an obstruction.* No general theorem forbids every moved vertex
   having a pseudo-similar mate (Lauri 2003, UNVERIFIED citation); the obstruction, if any, must
   come from the second attachment 𝔟⁺ versus η_M 𝔟⁺.
4. *The 2-coloured reformulation* (𝔛⁻ versus 𝔛⁺, C1.1.4): it is the original question for G and K
   restated on X; all coloured Kelly counts agree because G and K are hypomorphic.
5. *The rotational family* H_δ = X + a(A) + u(κ^{δ−1}τA) (G = H_1, K ≅ H_{−1}, all with the two
   apex cards of G; cf. quotient_descent C1.13 (d)): alignment relates only δ = 1 and δ = −1, and
   H1 is known only for δ = 1.
6. *Construction attempt.* No aligned PAO family with ejection at every moved hole was found, and
   by C1.7 any such family is either a counterexample to the reconstruction conjecture or lies
   outside H1.
7. *Kelly counts on transversals of shortest Q-odd cycles* would give sign-balance statements of
   the PM⁺ / Theorem K kind (t4 §6); that is another line and was not pursued here.

#### C1.9 Pair-defect parity of a chart (a constraint that is not walk data)

**Claim.** G τ-symmetric, K = G^Q in apex form (Q = {ij : j ∈ J}), v ∈ V(X), f a chart at v, read
as a permutation of V ∖ v. Put D_v := {{a, y}, {u, y} : y ∈ P_J ∖ v}. Then:
1. Every orbit of f on the unordered pairs of V ∖ v contains an even number of pairs of D_v.
2. If f is of fix type, every cycle of g := f|_{X−v} contains an even number of points of
   P_J ∖ v. So there is no fix-type chart at v ∈ P_J.
3. If f is of swap type, every cycle of g of even length contains an even number of points of
   P_J ∖ v. So at v ∈ P_J a swap-type chart has a cycle of odd length through an odd number of
   points of P_J ∖ v.
4. If f is pair-preserving and f(P_J ∖ v) = P_J ∖ v, then f exchanges K − v and G − v, f² is a
   common automorphism of both, and the odd power f^{m′} (m′ the odd part of the order of f) is a
   chart of 2-power order with the same property.

**Argument.** E(K) △ E(G) = {a, u} × P_J, because every y ∈ P_J has exactly one neighbour in
{a, u} and the twist exchanges it. So for a pair e ⊆ V ∖ v: [f(e) ∈ E(G)] = [e ∈ E(K)] ≡
[e ∈ E(G)] + [e ∈ D_v] (mod 2). Summing over an f-orbit of pairs, the two sums of [· ∈ E(G)]
agree, which is 1. 2: the orbit of {a, y} is {{a, y′} : y′ in the g-cycle of y}. 3: for a g-cycle
of even length the orbit of {a, y} consists of {a, g^{2k}y} and {u, g^{2k+1}y}, one pair for each
point of the cycle; |P_J ∖ v| is odd for v ∈ P_J. 4: such an f maps D_v to D_v, so it commutes
with H ↦ H △ D_v on graphs on V ∖ v; from f(K − v) = G − v we get f(G − v) = K − v; odd powers
of f do the same. ∎

In the saturated case the charts π̂⁻¹ and τ̂π̂⁻¹ of C1.7.1 are involutions of this kind. I did not
find a way to force f(P_J ∖ v) = P_J ∖ v (equivalently, for fix type, g(A ∖ v) = κA ∖ v) in general.
**O11.** Can a pair-preserving chart always be chosen with f(P_J ∖ v) = P_J ∖ v, hence of 2-power
order and exchanging K − v and G − v? I have no argument either way, and I have not worked out
what a positive answer would give.

#### C1.10 A single ejection of twin type can be replaced by a swap-type chart

This is the analogue, at a third vertex, of Lemma U (P-C1.11) for the apex card.

**Claim.** PAO configuration (no H1, no alignment beyond the chart itself), v ∈ V(X), f a chart
at v with f(a) = u and x := f(u) ∈ V(X) (case (ii) of C1.8). Put y := f⁻¹(a). Then y ∈ V(X) ∖ v,
[x ∈ τA] = ι, and f restricts to an isomorphism h : X − {v, y} → X − {v, x}. If h extends to an
automorphism g of X − v (then g(y) = x), then:
1. N_X(x) ∖ v = A ∖ {v, x}; a and x are twins in G − v, f′ := (a x) ∘ f is a chart at v, and
   under (NM) the neighbourhoods of a and x in G differ exactly at v;
2. g(κA ∖ v) = τA ∖ v and g(τκA ∖ v) = A ∖ v, so g ∪ (a u) is a **swap-type chart** at v.
The same holds for case (iii) (f(u) = a, f(a) ∈ V(X)) after conjugation by τ̂.

**Argument.** y ≠ a because f(a) = u, and y ≠ u because f(u) = x ≠ a. ι = [a ~_K u] =
[f(a) ~_G f(u)] = [u ~_G x]. f maps K − {v, a, u, y} = X − {v, y} onto G − {v, u, x, a} =
X − {v, x}. Let g extend h. K and G agree on X, so for w ∈ V(X) ∖ {v, y}:
- w ~_X y iff w ~_K y iff h(w) ~_G a iff h(w) ∈ A; and w ~_X y iff h(w) ~_X x. As h is onto
  X − {v, x}, this is N_X(x) ∖ v = A ∖ {v, x}. With [x ~ u] = ι = [a ~ u], a and x have the same
  neighbours in G − v outside {a, x}: the transposition (a x) is an automorphism of G − v. If
  a and x also agreed at v they would be twins in G, so W_G(x) = W_G(a), which (NM) excludes
  for x ∉ {a, u}.
- w ∈ κA iff w ~_K a iff h(w) ~_G u iff h(w) ∈ τA. And y ∈ κA iff y ~_K a iff a ~_G u iff ι = 1
  iff x ∈ τA. So g(κA ∖ v) = τA ∖ v.
- w ∈ τκA iff w ~_K u iff h(w) ~_G x iff h(w) ∈ A (by the first item). And y ∈ τκA iff y ~_K u
  iff a ~_G x iff x ∈ A. So g(τκA ∖ v) = A ∖ v.
Hence g ∪ {a ↦ u, u ↦ a} maps K − v onto G − v; it equals (a x) ∘ f. For case (iii), τ̂fτ̂ is a chart at τv of case
(ii), and τ̂-conjugation carries swap-type charts at τv to swap-type charts at v. ∎

So in the list (i)–(iv) of C1.8, a single ejection is either removable (twin type; then (i)
holds at v) or **exotic**: the isomorphism h : X − {v, y} → X − {v, x} does not extend to X − v.
For a double ejection with f(y_a) = a, f(y_u) = u, the same computation gives: if the
restriction to X − {v, y_a, y_u} extends to g ∈ Aut(X − v) with g(y_a) = f(a), g(y_u) = f(u), then
f(a) is a twin of a and f(u) a twin of u outside {v, f(a), f(u)}, and g ∪ id_{a,u} is a fix-type
chart iff [f(u) ~ a] = [f(a) ~ u]. I state this only as a remark; the remaining bit is not
controlled.

**Updated picture of the O1 kernel at a hole v ∈ Z_J** (C1.3, C1.8, C1.10): either a swap-type
chart exists at v, or every chart at v is an exotic single ejection or a double ejection. As
soon as one chart at v is not a double ejection, E(v) = 0 or E(τv) = 0.

### Sitting 2

Date 2026-12-04. Outcome: **progress (small); not a proof of ML, not a counterexample.** New
claims C2.1–C2.3, each with a complete paper argument. Nothing here is checked. No graph was
enumerated, sampled or counted; no search tool was run; no example graph is introduced.
Notation as in Sitting 1 §0. O1 stays open, and my assessment at the end is that this line has
no further route to ML without a new idea about exotic automorphisms of X − z.

What the sitting adds, in one paragraph. (a) The ejection count of the seed is a **G-only
quantity** on Z_J: the number of apex vertices that every chart at z must eject is at least
ε(z) = [E(z) ≠ 0] + [E(τz) ≠ 0], and ‖E(z) + E(τz)‖₁ = 2ε(z) exactly; the typing behind it needs
no chart at all, only coincidences of 2-card types (C2.1). (b) The remark in O8 is made exact:
a removal-similarity x ≈ ηx whose Kocay chain has length 1 and whose square keeps N_X(x) is a
similarity, and then J is saturated; conversely a saturated J always supplies such a map
(C2.2). (c) A pair-preserving chart transports the attachment signs: its restriction g to X − v
preserves P_N ∖ v, keeps the sign on one of P_J, P_L and reverses it on the other. This gives,
with no walk series, "no fix-type chart at P_J, no swap-type chart at P_L", and strengthens the
parity statement C1.9.3 (C2.3).

#### C2.1 Typing by 2-card types alone; the exact ejection bound on Z_J

For z ∈ V(X) write the four apex entries of row z of the two 2-decks:
t_u := [G − {z, u}] = c(z), t_a := [G − {z, a}] = c(τz), s_u := [K − {z, u}] = c(κ⁻¹z),
s_a := [K − {z, a}] = c(ηz) (the last two by C1.1.1, as in the proof of C1.2.2). So
E(z) = s_a − t_u and E(τz) = s_u − t_a.

**Claim.** PAO configuration, z ∈ V(X). No chart is assumed in 1, 2 and in the norm identity
of 3.
1. If s_u = t_u or s_a = t_a, then (R_X b_J)(z) = 0.
2. If s_a = t_u (i.e. E(z) = 0) or s_u = t_a (i.e. E(τz) = 0), then (R_X b_L)(z) = 0.
3. Let z ∈ Z_J and ε(z) := [E(z) ≠ 0] + [E(τz) ≠ 0]. Then ‖E(z) + E(τz)‖₁ = 2ε(z). For every
   chart f at z: f(u) ∈ V(X) unless E(τz) = 0, and f(a) ∈ V(X) unless E(z) = 0. So e(f) ≥ ε(z).
4. Let z ∈ Z. Then E(z) ≠ 0 ≠ E(τz), and for every chart f at z: f(u) ∈ {u} ∪ V(X),
   f(a) ∈ {a} ∪ V(X), with f(u) = u only if s_u = t_u and f(a) = a only if s_a = t_a.
5. For z ∈ Z_J ∩ Z: ‖E(z) + E(τz)‖₁ = 4 and every chart at z is a double ejection. (For an
   aligned hypomorph Z_J ∩ Z = ∅ by P-C1.9, so this case is then empty.)

**Argument.** Lemma RS (P-Sitting 2 §0): C − x ≅ C − y gives W_C(x) = W_C(y). First passage
through a: W_C(x) = W_X(x) + t·W_C(a)·(R_X 1_A)(x) for x ∈ V(X), W_C(a) invertible, and W_X is
invariant under κ, τ, η. For μ ∈ Aut(X) and S ⊆ V(X): (R_X 1_S)(μx) = (R_X 1_{μ⁻¹S})(x). With
ηA = B ⊔ τA_0, κA = κB ⊔ A_0, τA = κB ⊔ τA_0 and (R_X 1_{κB}) = P_κφ:
- (R_X 1_A)(z) = φ(z) + (R_X 1_{A_0})(z);
- (R_X 1_A)(τz) = (R_X 1_{τA})(z) = φ(κ⁻¹z) + (R_X 1_{τA_0})(z);
- (R_X 1_A)(κ⁻¹z) = (R_X 1_{κA})(z) = φ(κ⁻¹z) + (R_X 1_{A_0})(z);
- (R_X 1_A)(ηz) = (R_X 1_{ηA})(z) = φ(z) + (R_X 1_{τA_0})(z).

1. s_u = t_u is C − κ⁻¹z ≅ C − z: the third and first lines agree, so φ(κ⁻¹z) = φ(z).
   s_a = t_a is C − ηz ≅ C − τz: the fourth and second lines agree, so φ(z) = φ(κ⁻¹z).
   And (R_X b_J)(z) = φ(z) − φ(κ⁻¹z).
2. s_a = t_u: the fourth and first lines agree, so (R_X(1_{A_0} − 1_{τA_0}))(z) = 0.
   s_u = t_a: the third and second lines agree, same conclusion. b_L = 1_{A_0} − 1_{τA_0}.
3. E(z) + E(τz) = s_a + s_u − t_u − t_a. On Z_J, by 1, s_u ≠ t_u and s_a ≠ t_a. So a positive
   term can cancel a negative one only through s_a = t_u (E(z) = 0) or s_u = t_a (E(τz) = 0);
   coincidences between the two positive or the two negative terms do not change the norm.
   This gives 0, 2, 4 for ε(z) = 0, 1, 2. For a chart f, C1.2.2 gives [G − {z, f(u)}] = s_u
   and [G − {z, f(a)}] = s_a. f(u) = u would give s_u = t_u; f(u) = a gives s_u = t_a, i.e.
   E(τz) = 0. f(a) = a would give s_a = t_a; f(a) = u gives s_a = t_u, i.e. E(z) = 0.
4. By 2, on Z: s_a ≠ t_u and s_u ≠ t_a. So f(u) ≠ a, f(a) ≠ u, and the rest as in 3.
5. From 3 and 4. ∎

Reading.
- Items 1, 2 contain C1.3.1–2 (a chart with f(u) = u gives s_u = t_u, and so on) and say more:
  the walk typing is a property of the function c on V(X), i.e. of the rows of the 2-deck of
  G through u, and of κ. No chart enters.
- Item 3 is the **ejection bound of the line in closed form**. With D_{j+1} = −E(v_j) (Sitting
  1) the predecessor's bound ‖D_{j+1} − D_j‖₁ ≤ 2e_j is replaced, on Z_J, by the pointwise
  statement e(f) ≥ ε(z), and ε is computed from G and κ alone. Summed over the holes of
  (Θ ∪ τΘ) ∩ Z_J (a τ-invariant set, more than half of Θ ∪ τΘ when Θ ∩ τΘ = ∅, by C1.3.3):
  Σ_z e(f_z) ≥ Σ_z ε(z) = 2·|{z ∈ (Θ ∪ τΘ) ∩ Z_J : E(z) ≠ 0}|.
- The bound is not a contradiction. ε(z) ≥ 1 says only that a prescribed 2-card through u,
  C − κ⁻¹z or C − ηz, occurs in row z of the 2-deck of G at a vertex of X (C1.2.2). Whether
  H1 forces ε ≡ 0 on Z_J is open (O12 below); ε ≡ 0 is the pure case of C1.4.

#### C2.2 A removal-similarity x ≈ ηx with a chain of length one (exact form of the remark in O8)

**Claim.** PAO configuration with CO(X), G without non-identity automorphisms of odd order
(hypotheses of C1.5; both hold under H1 with (QA) at i). Let x ∈ V(X) with O_x = 1 and with
x ∈ F or τx ∉ Ox (then ηx ≠ x). Put W := V(X) ∖ {x, ηx}.
1. Let p : C − ηx → C − x be an isomorphism with p(a) = a and p(x) = ηx. Then p(W) = W; put
   p_W := p|_W. If p_W²(N_X(x) ∩ W) = N_X(x) ∩ W, then
   p̄ := p_W ∪ {a ↦ a, x ↦ ηx, ηx ↦ x} is an automorphism of C, p̄|_X ∈ Λ_A maps x to ηx, and
   **J is saturated.** The hypothesis on p_W² holds if p_W is an involution.
2. (Sources of p.) A swap-type chart f at x with g := f|_{X−x} gives p = g ∘ η (C1.1.2–3); then
   p(x) = ηx iff g fixes ηx, and p_W = (gη)|_W. For x ∈ F a fix-type chart gives p = g ∘ κ in the
   same way (ηx = κ⁻¹x).
3. (Converse.) If J is saturated, J = N ∩ S with π_S ∈ E(X), and x ∈ F or π_S x = τx, then
   λ := κ⁻¹π_S is an involution in Λ_A with λx = ηx, and p := (λ ∪ id_a) restricted to
   V(C) ∖ {ηx} satisfies all hypotheses of 1, with p_W an involution.

**Argument.**
1. p is a bijection V(C) ∖ {ηx} → V(C) ∖ {x} with p(a) = a and p(x) = ηx, so it maps
   W = V(C) ∖ {a, x, ηx} onto itself. Check p̄ on all pairs of V(C).
   - Pairs inside W ∪ {a}: p̄ = p there.
   - {x, w} with w ∈ W ∪ {a}: x ~ w iff p(x) ~ p(w) iff ηx ~ p̄(w). (i)
   - {ηx, w} with w ∈ W ∪ {a}: wanted is ηx ~ w iff x ~ p̄(w). By (i) applied to p̄⁻¹(w):
     ηx ~ w iff x ~ p̄⁻¹(w). For w = a both sides read x ~ a. For w ∈ W:
     p_W⁻¹(w) ∈ N_X(x) iff p_W(w) = p_W²(p_W⁻¹(w)) ∈ N_X(x), by the hypothesis.
   - {x, ηx} is mapped to itself.

   So p̄ ∈ Aut(C) and it fixes a, hence preserves N_C(a) = A: λ := p̄|_X ∈ Λ_A and λx = ηx.
   C1.5 gives saturation.
2. C1.1.2–3: p = f|_X ∘ η is an isomorphism 𝔛⁻ − ηx → 𝔛⁺ − x and p ∪ id_a : C − ηx → C − x.
   p(x) = g(ηx). For x ∈ F: θ = g ∘ κ : C − κ⁻¹x → C − x.
3. π_S A = A △ P_J = κA, so λA = A. By P-C2.5.2 every non-identity element of Λ_A is an
   involution; λ ≠ 1 because λx = κ⁻¹π_S x, which is κ⁻¹τx = ηx if π_S x = τx and κ⁻¹x = ηx if
   x ∈ F, and ηx ≠ x. So λ exchanges x and ηx, λ ∪ id_a ∈ Aut(C), and its restriction p has
   p(x) = ηx and p_W = λ|_W of order ≤ 2. ∎

Reading. For the vertices of item 3, "J saturated" is **equivalent** to the existence of a
removal-similarity C − ηx ≅ C − x fixing a, of chain length 1, whose square keeps N_X(x). So in
a non-cut kernel every isomorphism p : C − ηx → C − x fixing a (in particular every p coming
from a swap-type chart) has either
- chain length ≥ 2: p(x) ≠ ηx, i.e. the chart's g moves ηx; or
- chain length 1 and p_W² moves N_X(x) ∩ W: then p_W has order divisible by 4 or by an odd
  prime; if p_W has odd order, the condition says that x and ηx are not twins off {x, ηx}.

This does not close O8. It says precisely which pseudo-similarities remain.

#### C2.3 Sign transport by a pair-preserving chart (no walk series)

**Claim.** G τ-symmetric, K = G^Q in apex form, Q = {ij : j ∈ J}, L = N ∖ J, v ∈ V(X), f a
pair-preserving chart at v, g := f|_{X−v} ∈ Aut(X − v). For x ∈ P_N let ε(x) := +1 if x ∈ A and
−1 if x ∈ τA. Then:
1. S_A(gx) = S_A(x) for all x ∈ V(X) ∖ v. So g(P_N ∖ v) = P_N ∖ v.
2. If f is of fix type: ε(gx) = ε(x) for x ∈ P_L ∖ v and ε(gx) = −ε(x) for x ∈ P_J ∖ v. Every
   cycle of g inside P_N ∖ v contains an even number of points of P_J ∖ v. g fixes no point of
   P_J ∖ v. No fix-type chart exists at v ∈ P_J.
3. If f is of swap type: ε(gx) = −ε(x) for x ∈ P_L ∖ v and ε(gx) = ε(x) for x ∈ P_J ∖ v. Every
   cycle of g inside P_N ∖ v contains an even number of points of P_L ∖ v, so its length has
   the parity of its number of points of P_J ∖ v. g fixes no point of P_L ∖ v. **No swap-type
   chart exists at v ∈ P_L.**
4. If every cycle of g inside P_N ∖ v has length ≤ 2 (for instance if g is an involution), then
   g(P_J ∖ v) = P_J ∖ v and g(P_L ∖ v) = P_L ∖ v, and by C1.9.4 f exchanges K − v and G − v.

No H1, no alignment beyond the chart, no Lemma RS.

**Argument.** Put A′ := A △ P_J = N_K(a) ∖ u; then N_K(u) ∖ a = τA′ = τA △ P_J. f is an
isomorphism of the cards, so g(A′ ∖ v) = A ∖ v and g(τA′ ∖ v) = τA ∖ v (fix type), resp.
g(A′ ∖ v) = τA ∖ v and g(τA′ ∖ v) = A ∖ v (swap type).
1. A point of P_J lies in exactly one of A, τA and in exactly one of A′, τA′; off P_J the sets
   agree. So 1_{A′} + 1_{τA′} = S_A, and in both types S_A(gx) = 1_{A′}(x) + 1_{τA′}(x) = S_A(x).
   P_N = {S_A = 1}.
2. For x ∈ P_N ∖ v: 1_A(gx) = 1_{A′}(x), which is 1_A(x) on P_L and 1 − 1_A(x) on P_J. g permutes
   P_N ∖ v; around a cycle the product of the factors ε(gx)/ε(x) is 1, so the number of factors
   −1 is even. A fixed point is a cycle with one point. |P_J ∖ v| is odd for v ∈ P_J.
3. For x ∈ P_N ∖ v: 1_{τA}(gx) = 1_{A′}(x) and 1_{τA} = 1 − 1_A on P_N, so
   1_A(gx) = 1 − 1_{A′}(x): the sign is reversed on P_L and kept on P_J. Same cycle argument;
   the length of a cycle inside P_N ∖ v is its number of P_J-points plus its number of
   P_L-points. |P_L ∖ v| is odd for v ∈ P_L.
4. A cycle of length 1 lies in P_L (fix type) or P_J (swap type). A cycle {x, gx} of length 2
   has an even number of points in P_J (fix) resp. P_L (swap), so both points lie in the same
   one of P_J, P_L. Then C1.9.4 applies. ∎

Reading.
- Item 3 contains C1.9.3 and gives the P_L half of C2.4.4/C1.3 (P_L ⊆ Z) by counting signs
  only. For Lean this is the cheap form of "the type of a pair-preserving chart is dictated at
  the split pairs": finite permutations and a product of signs, no power series.
- O11 after this claim: a pair-preserving chart always has g(P_N ∖ v) = P_N ∖ v; the open part is
  whether g can mix P_J ∖ v with P_L ∖ v. It cannot when g is an involution on P_N ∖ v (item 4).
  A mixing cycle has length ≥ 3 and passes through both sets an even number of times in the
  set whose sign it reverses.
- For a non-cut kernel under H1 and alignment (P_L ⊆ Fixκ, P_J ⊆ Mov): a swap-type chart at a
  moved hole moves every vertex of P_L, and a fix-type chart at a κ-fixed hole moves every
  vertex of P_J.

#### Kill test and status of the line after two sittings

The kill test fired in Sitting 1 and nothing in this sitting reverses it. The first lemma of
the seed is available only under a uniqueness premise. With C2.1 the cheapest such premise is a
2-deletion one (instead of the 3-deletion (t1) of C1.6):

- (t1′) for z ∈ {v, κv}: no 2-card G − {z, y} with y ∈ V(X) ∖ z is isomorphic to a 2-card
  G − {u_i, x} with x ∈ V(X).

Under (t1′) every chart at z has f(u), f(a) ∈ {a, u} (C1.2.2), so it is pair-preserving, and
class TH goes through with (t1′) in place of (t1). (t1′) is a restriction of TB (triage R3) to
rows v, κv and u_i of the 2-deck. I record it as a remark; it is a conditional class of the
R3/TB kind, possibly empty in the step, and **no build is recommended**.

The construction fallback keeps the verdict of C1.7: inside H1 an aligned PAO family with
forced ejection is a counterexample to the reconstruction conjecture; I did not find one and
have no evidence for one.

**Assessment.** The quantity the seed wanted bounded is now exact on Z_J (C2.1.3), and the
zero-ejection case is reduced to pseudo-similarities of a precise shape (C2.2). Neither a
forced ejection (ε(z) ≥ 1) nor a pure orbit (ε ≡ 0) is contradictory with the tools on record.
In both cases the missing statement is about automorphisms of X − z that move N_X(z) (exotic
automorphisms), on which H1 says nothing. I see no further route inside this line; a third
sitting on the same seed is not recommended.

#### What this sitting leaves open

- **O1 (PAO kernel): still open.** Necessary conditions added for a non-cut kernel (H1, K
  aligned, PAO normal form):
  - at every z ∈ Z_J each chart ejects at least ε(z) apex vertices, ε(z) ∈ {0, 1, 2} read off
    the function c (C2.1);
  - for x with O_x = 1 and (x ∈ F or τx ∉ Ox): no isomorphism C − ηx → C − x fixing a has chain
    length 1 with p_W² keeping N_X(x) (C2.2);
  - a swap-type chart reverses the attachment sign exactly on P_L, a fix-type chart exactly
    on P_J; neither fixes a point of the set it reverses (C2.3).
- **O8 (refined).** In a pure orbit, every p_x = g_x η has chain length ≥ 2 (g_x moves ηx) or
  p_W of order divisible by 4 or by an odd prime with p_W² moving N_X(x) ∩ W. Is the first
  alternative excluded when x ∈ P_J? (By C2.3.3 a swap-type g fixes no point of P_L; it may fix
  points of P_J.) No argument found.
- **O11 (reduced).** g(P_N ∖ v) = P_N ∖ v always; open is whether a pair-preserving chart can be
  chosen with no g-cycle through both P_J and P_L.
- **O12 (new).** Under H1 and alignment, is ε ≡ 0 on Z_J, i.e. E(z) = 0 for every z ∈ Z_J? A
  positive answer would make every moved orbit "type-pure" without any statement about
  charts. A negative instance is a forced ejection. The natural tool is the 2-card walk
  certificate of triage R3 (block inversion of the 2 × 2 resolvent minor for
  G − {z, y} ≅ G − {u, κ⁻¹z}); it is G-only, so dead end 5 does not apply. Not run here.
- O9, O10 of Sitting 1: untouched.

#### Blocked: three sub-routes, and the ones pursued

1. *Types instead of charts* (pursued): read the ejection off the 2-deck rows. Gives C2.1 and
   O12. Stops because a type coincidence does not produce a chart, and a missing coincidence
   only forces an ejection.
2. *Similarity from the chain of a removal-similarity* (pursued): C2.2. Stops at chains of
   length ≥ 2 and at p_W² ≠ 1.
3. *Parity without walks* (pursued): C2.3. Gives typing at P_J and P_L and reduces O11; no
   contradiction, because every constraint is satisfied by the charts of a cut (C1.7.1), and
   I found no parity that separates a cut from a non-cut.

Not pursued: a second apex (O10); FPK at n − 2 over the moved pairs.

#### Dead ends of this sitting (for the referee's list)

1. *Odd-orbit pin at a τ-fixed hole.* For v ∈ F, τ̂ acts on the Aut(G − v)-orbit of f(P_i); the
   orbit of P_i is the only odd one, and a chart preserving P_i exists, as soon as P_i is the
   only τ-invariant 2-set T with G − v − T ≅ X − v up to twists. Under (QA) at (i, v) that
   hypothesis reads D̄ − v − j ≇ D̄ − v − i for j ≠ i, and together with (QA) at (i, v) it
   gives Aut(D̄ − v) = 1 (an automorphism fixing i restricts to D̄ − v − i; one moving i to j
   gives D̄ − v − i ≅ D̄ − v − j). So the resulting class lies inside QD(a). This confirms the
   sketch in the Remark after P-C2.7.
2. *A congruence modulo an odd prime for the rotational family.* With
   N_F(p, q) := #{W′ ⊆ V(X) : X[W′] + a(κ^p A) + u(κ^q τA) ≅ F}, κ gives
   N_F(p, q) = N_F(p + 1, q + 1) and nothing else; the Kelly summand is not ⟨κ⟩-invariant, so
   no fixed-point count modulo p arises. (Agrees with the dead end of P-Sitting 1.)
3. *Theorem H for the pair (C, C^♯) of C1.1.5.* Row sums of A_{C^♯} − A_C against walk vectors
   of C vanish identically: at a hub vertex because Σ_{v∈Θ}(φ(v) − φ(κ⁻¹v)) = 0, at a moved
   vertex by P-C1.13.2. Small Kelly counts through a and u vanish because 1_A alternates at
   the points of P_J along each orbit (P-C1.5.4). Walk-blind, as recorded.
4. *A second parity in the hub gauge.* For a chart f at v ∈ Mov, the permutation τ̂fς maps
   G^{Q″} − τv to G − τv, so each of its orbits on pairs meets the hub blocks evenly. This is
   a constraint on τ̂fς, not on f, and I could not combine it with C1.9.
5. *Composing the swap-type charts at x and at ηx.* p_x ∘ p_{ηx} is an automorphism of
   (X − x; A ∖ x), but it loses the second attachment (it maps 𝔟⁻ ∖ x to p_x(𝔟⁺ ∖ ηx)).
6. *Degree bookkeeping of a double ejection at z ∈ P_J.* The card degrees of f(a), f(u),
   f⁻¹(a), f⁻¹(u) are forced (d, d − 1, d − 1, d for z ∈ A), and the edge count of
   X − z ≅ G − {z, f(u), f(a)} is consistent with them. No contradiction.

#### Lean notes

| Piece | Statement shape | Mathlib | Risk |
|---|---|---|---|
| C2.1.1–2 | Lemma RS coefficientwise plus four first-passage identities | as the checked walk files, `Matrix.mulVec` | high |
| C2.1.3–5 | case split on equalities of four isomorphism types | `SimpleGraph.Iso` on `SimpleGraph.induce`, `Nonempty` | medium once 1–2 exist |
| C2.2.1 | extend an `Iso` of two one-vertex-deleted induced subgraphs to an automorphism | `SimpleGraph.Iso`, `Equiv.swap`, `Equiv.Perm` | low |
| C2.3 | permutation of a finite set with a sign function; product around a cycle | `Equiv.Perm.cycleOf`, `Equiv.Perm.SameCycle`, `Finset.prod` over an orbit, `Int.units` | low–medium |

C2.3 is the only piece I would consider for a build, and only as a helper: it replaces the
walk-series typing at P_J and P_L by a finite sign count.

#### Where this could break

- **C2.1.** The four first-passage lines use ηA = B ⊔ τA_0, κA = κB ⊔ A_0, τA = κB ⊔ τA_0
  (Sitting 1 §0, P-C1.5.2) and (R_X 1_S)(μx) = (R_X 1_{μ⁻¹S})(x) for μ ∈ Aut(X); for μ = η note
  η⁻¹ = η, for μ = κ⁻¹ the set is κS. Lemma RS is the paper lemma of P-Sitting 2 §0. The types
  s_u, s_a are those of C1.2.2.
- **C2.2.** Rests on C1.5 (hence on P-C1.3 and P-C2.5.3). The check of p̄ uses p(W) = W, which
  needs p(a) = a and p(x) = ηx. Item 3 uses P-C2.5.2 for "λ is an involution".
- **C2.3.** Needs only that K is G with the apex incidences exchanged on P_J and that f
  preserves {a, u}. The cycle argument needs g(P_N ∖ v) = P_N ∖ v (item 1).
- **Prior.** Neutral. Nothing here is evidence for or against ML.

#### Sources

- In this repo: Sitting 1 of this notebook (C1.1–C1.10); `../pinned_pair_sep/notebook.md`
  (P-C1.5, P-C1.9, P-C1.10, P-C1.13, P-C2.4, P-C2.5, P-C2.7, Lemma RS in P-Sitting 2 §0);
  `../moved_hole/notebook.md`; `../ideas/triage.md` (R3, TB, QD(a)); t4 §§1, 4; t5 §4.1 (FPK).
- No literature result is used in C2.1–C2.3. They are my own paper arguments of this sitting,
  **not refuter-checked**.
