# Round 33 outcome: inverse transport does not force the B1 anchor

**No new B1 case closed. AnchorAtMin, ForceCompletion, and the frozen leaf remain
open. No gate submission or checked increment.**

One bounded direct build tested the necessary anchor condition using the actual
inverse card family and globally legal realignment, instead of repeating round
32's failed marginal-to-joint inference. The builder stopped early at a
mathematical construction gap. The initially quota-interrupted independent review
was completed on the user's December 21 continuation, without another research
line or deep sitting.

## What compiled locally

- An actual inverse card family, with the source-hole cast explicitly justified.
- Transport of the disagreement set and relative-support cardinality.
- Equivalence of global minimality over **all** competing alignments, families,
  and distinct pairs, in the two graph directions.
- Equivalence of exterior agreement for an already supplied full card
  isomorphism and its inverse. This equivalence constructs no card isomorphism.
- An independent reviewer probe excluding the exact proposed replacement map
  under minimality, even without the bad-anchor assumption.

All relevant complete sources and axiom checks reproduce locally. The anchor
attempt itself still exits 1 with an unsolved existential. No successful source
imports or assumes that failed theorem. The residual predicate stays on G only;
no no_h1-specific assumption is used by the new transport or exclusion lemmas.

## The actual barrier

Let P be the filled map at pivot x, D the source disagreement set, and z a
nonpivot point of D. The proposed inverse realignment needs one whole map

    H - P(z) ≃ G - z

whose filled permutation agrees with P inverse outside P(D). The supplied inverse
row with target hole z instead has source hole σ(z); under a bad anchor those
source holes differ, and that supplied row already disagrees on the exterior.
Inverting the proposed replacement map gives exactly a forward map

    G - z ≃ H - P(z)

agreeing with P outside D. Such a map would agree with P also at interior z and
therefore contradict global minimality after a legal realignment. The independent
probe confirms its nonexistence **without** assuming the bad anchor. Deriving it
from a bad anchor would still suffice for contradiction, but the duality does not
derive it: that missing implication is not a smaller existence problem. It is not
a counterexample to B1 and does not rule out all inverse-family methods.

Stop this direct transport attempt. Do not retry the forbidden-row construction
as if it were an available consequence of inversion, and do not count another
transport equivalence as anchor forcing. No further attack is authorized within
this round; a deep continuation needs a selected new line and explicit budget.

## Artifacts and evidence

- [Builder handoff](../r33_build/handoff.md), [complete auxiliary source](../r33_build/source.lean.txt),
  [failed anchor attempt](../r33_build/attempt.lean.txt), [failed goal](../r33_build/attempt.log).
- [Independent review](../r33_review_resume/review.md),
  [independent exclusion probe](../r33_review_resume/negative_suffix.lean.txt),
  [probe compilation](../r33_review_resume/negative.log),
  [source compilation](../r33_review_resume/source.log),
  [axiom audit](../r33_review_resume/axioms.log).
- [Parent reproduction](../r33_parent/build-reproduce.log).

Auxiliary source exit 0; unchanged anchor attempt exit 1; axiom query exit 0;
independent exclusion probe exit 0. Axiom sets are subsets of propext,
Classical.choice, and Quot.sound. Source SHA-256:
`e21bf04ef594cac7bdeea426b9ec9b4f5286bdb7c1c8a2e15139c8bf897c6167`.
Failed-attempt SHA-256:
`9ab4c6c424e54d1bcb2eb129dd118215a1e426ff2227f487c2e03bf92186d451`.

The earlier review's provenance remains intact under r33_review. No work is
represented as continuing during the gap between the quota stop and the user's
resumption. Publishing these archives through CI does not promote the local
lemmas to checked declarations.
