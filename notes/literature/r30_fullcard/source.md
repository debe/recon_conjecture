# Round 30: filled vertex-card maps and source automorphism cosets

**Primary source:** W. L. Kocay, “Hypomorphisms, orbits, and reconstruction,”
*Journal of Combinatorial Theory, Series B* **44**(2) (April 1988), 187–200,
[DOI 10.1016/0095-8956(88)90087-1](https://doi.org/10.1016/0095-8956(88)90087-1).
**Full text not obtained.** These page numbers are bibliographic, not pages read.

- [Crossref](https://api.crossref.org/works/10.1016/0095-8956(88)90087-1)
  confirms the citation. The DOI reaches Elsevier's Linking Hub; the
  [publisher landing page](https://www.sciencedirect.com/science/article/pii/0095895688900871)
  and its public PDF route returned HTTP 403 (publisher delivery error, not
  evidence of a paywall). [Elsevier API metadata](https://api.elsevier.com/content/article/PII:0095895688900871?httpAccept=text%2Fxml)
  marks it an open-archive article, but returned only metadata. Full-view/PDF
  API requests returned 429; the abstract-view API returned 401.
- [OpenAlex](https://api.openalex.org/works/https://doi.org/10.1016/0095-8956(88)90087-1),
  [Semantic Scholar](https://www.semanticscholar.org/paper/14638dd1897060643829353f106eccf6d8962595)
  and [OpenAIRE](https://api.openaire.eu/search/publications?doi=10.1016%2F0095-8956%2888%2990087-1&format=json)
  did not expose a usable public PDF location; their open records point back
  at the DOI. [CORE 82006538](https://core.ac.uk/outputs/82006538/) returned 403.
- The [archived author home page](https://web.archive.org/web/20090203033228/http://bkocay.cs.umanitoba.ca/BillKocay.html)
  has no article or publication-list link; the original host does not resolve.
  The [University of Manitoba repository search](https://mspace.lib.umanitoba.ca/search?query=hypomorphisms%2C%20orbits%2C%20and%20reconstruction)
  returned zero items for the title and author queries.
- **Secondary text read:** [zbMATH 0595.05051](https://zbmath.org/3957159)
  ([API](https://api.zbmath.org/v1/document/_search?search_string=ti%3Ahypomorphisms%20au%3Akocay)).
  The review defines hypomorphism by a vertex bijection and independent
  existence of matching card isomorphisms, and says that the article
  investigates those isomorphisms and reconstructibility. It gives **no**
  theorem statement, hypothesis on symmetry or degrees, coherence criterion,
  or graph-specific restriction. All such attributions to 1988 are **UNVERIFIED**.

## Exact follow-up citation: Ille–Kocay (2008)

P. Ille and W. Kocay, “Graph Reconstruction by Permutations,” *Ars
Combinatoria* **86** (2008), 321–343, [publisher](https://combinatorialpress.com/ars-articles/volume-086-ars-articles/graph-reconstruction-by-permutations/),
[public scan](https://combinatorialpress.com/article/ars/Volume%20086/volume-86-paper-29.pdf).
Read the scan by local OCR: pp. 321–326, 329–331, 336, and p. 343 (reference
[4] and conclusion). On p. 322 the authors explicitly cite [4], the 1988
article, for applying partial permutations to reconstruction. That does not
attribute any of the following numbered results to 1988.

The setup on pp. 321–323 is finite simple graphs on a common vertex set, with
\(G-i\cong H-i\) at every \(i\), obtained from ordinary hypomorphism by
relabeling \(H\). Choose a card isomorphism independently at each vertex and
fill it by \(q_i(i)=i\). Write \(G^p\) for transport of \(G\) by \(p\), and
use the paper's left-to-right product: \(r=q_i q_j^{-1}\) means first \(q_i\),
then \(q_j^{-1}\). For at least three vertices, the whole graphs have equal
edge counts and the degrees match at each aligned hole. There is **no**
global asymmetry, card rigidity, degree-class restriction, or H1 hypothesis.
The conditional results below require relations on the **chosen maps**, not
coherence built into the definition of hypomorphism.

- **Lemma 1.8 and Corollary 1.9, p. 324: exact match to the builder's
  direction.** If \(i\ne j\) and \(q_i q_j^{-1}\in\operatorname{Aut}(G)\),
  then \(G^{q_i}=G^{q_j}=H\); in particular this holds if \(q_i=q_j\).
  The automorphism condition equates the two transported graphs. Each agrees
  with \(H\) away from its own target hole, leaving only the unordered pair
  \(\{i,j\}\) potentially different. Equal edge counts eliminate it. The
  only full-deck input to this argument is the equal edge count. The
  single-unordered-pair step uses simple undirected adjacency: two opposed
  directed arcs can differ while retaining the same count. **Lean:** short
  using `extE_a`, `extE_adj`, and `L_kelly_edge_count`; isolate the last pair.
- **Lemmas 2.1–2.2, pp. 325–326; unequal-cycle branch of Theorem 2.7,
  p. 330.** Assume \(G^r=G^{r^{-1}}\), equivalently
  \(r^2\in\operatorname{Aut}(G)\). Then \(r\) preserves the graph of
  discrepancies \(G\mathbin{\triangle}G^r\); every discrepant unordered pair
  meets both \(\{j,q_j^{-1}(i)\}\) and \(\{i,q_i^{-1}(j)\}\). The first
  restriction comes from agreement off the two target holes after transport
  by \(q_j\); the second follows by applying \(r^{-1}\) to the first.
  Theorem 2.7's relevant implication: if the \(r\)-cycles of \(i,j\) are
  distinct and have unequal lengths, then \(G\cong H\). No restrictions on
  degrees beyond the equalities already furnished by the deck. This is a
  restriction on the location of actual adjacency disagreements, not just
  their count. In an asymmetric graph the square condition is exactly
  \(r^2=1\); it need not make \(r\) itself a global automorphism. One fixed
  hole and one moved hole give the unequal-cycle case. When both holes are
  fixed, p. 331 explicitly leaves that case open in general under this
  relation; two fixed holes do not give an extension criterion here.
- **Lemmas 3.1–3.2, p. 331, and Theorem 3.10, p. 336.** For distinct
  \(i,j,k\), assume \(G'=G^{q_i q_j^{-1}}=G^{q_i q_k^{-1}}\). Then
  \(q_j q_k^{-1}\in\operatorname{Aut}(G')\). Every discrepancy pair of
  \(G,G'\) must meet both \(A=\{j,q_j^{-1}(i)\}\) and
  \(B=\{k,q_k^{-1}(i)\}\): off each set the corresponding partial
  composition preserves adjacency. If these sets are disjoint, only the
  four cross-pairs can differ (Lemma 3.2). With that four-distinct-vertices
  hypothesis, Theorem 3.10 concludes that \(H\) equals one of
  \(G^{q_i},G^{q_j},G^{q_k}\). The argument propagates possible discrepancies
  through partial maps and rules out remaining cases by edge and degree
  counts. **Lean:** the support inclusion is short using `extE_adj` and
  `SimpleGraph.comap_symm`; the full theorem would require case and cycle
  bookkeeping, and its premise is not supplied by the deck.

## Campaign verdict and one finite handoff (local derivations)

For each target hole, allow **every** filled card isomorphism, and identify
maps modulo precomposition by a global source automorphism. Lemma 1.8 implies
that for a non-isomorphic pair the sets of cosets from **distinct target
holes** are disjoint: a coset has one and the same transported graph, and
agreement off both holes plus equal edge counts forces that graph to be
\(H\). This uses no consistency between choices. If \(G\) is asymmetric,
cosets are singletons; extra symmetry of a card gives extra possible maps,
not an equality of two maps. Theorem 3.10 does **not** solve that problem:
\(G'\) is isomorphic to \(G\), so asymmetry forces \(q_j=q_k\) in Lemma 3.1,
contradicting the four-distinct-vertices premise. The involution condition in
§2 can apply without either kind of rigidity, but supplies no existence of
such a pair from independent card maps. No source read here forces any of
these compatibility relations from the full deck.

**Lean-statable helper, not a reconstruction statement.** The one-fixed-hole
involution case of §2 gives a specifically chosen extension (a local
sharpening of the cited implication). Use `extE` from the checked
`L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric`
namespace (on `origin/main` at `2113de6`):

```lean
∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (i j : Fin n)
  (fi : Recon.card G i ≃g Recon.card H i)
  (fj : Recon.card G j ≃g Recon.card H j),
  let qi := extE fi
  let qj := extE fj
  let r := qi.trans qj.symm
  3 ≤ n → Recon.Hypomorphic G H → i ≠ j →
  Function.Involutive r → r i = i → r j ≠ j →
  ∀ x y, G.Adj x y ↔ H.Adj (qj x) (qj y)
```

Indeed \(r(i)=i\) implies \(q_j(i)=i\). The degree at \(i\) in card \(j\)
then agrees, as does its full degree, so \(\{i,j\}\) agrees by `deg_extE`
and `deg_T0` in that namespace. Any other possible discrepancy of
\(G^{q_j},H\) is \(\{j,u\}\) with \(u\ne i\). It pulls back to a pair
\(\{j,q_j^{-1}(u)\}\) in \(G\mathbin{\triangle}G^r\), which by two-hole
support must hit \(\{i,r(j)\}\). The sole candidate is then
\(\{j,r(j)\}\), fixed as an *unordered* pair by the involution, so it is
not a discrepancy. This excludes a concrete relative-map pattern in a
non-isomorphic pair even when the cards have automorphisms. I found no
matching declaration on main; `S_found_intertwining_card_extension` instead
assumes actual graph automorphisms and intertwining of a single card map.
This helper should be a short builder addition via the filled-map and degree
APIs, not an extra root. No Lean compilation or gate operation in this source
check; forcing the relative-map condition is still the mathematical gap.
