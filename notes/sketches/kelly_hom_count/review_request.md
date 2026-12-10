# Independent fidelity review request — not executed

Review `kelly_hom_count`, its generated statement, `Recon.Basic`, and the author
handoff. The author has not supplied either independent review.

Use two separate Sol reviewer sessions once the human installs the Freehand hook:

1. **Back-translation.** Read the Lean statement before its English description.
   Expand Hypomorphic, the graph homomorphism type and Nat.card. Check every
   binder, the strict size bound, n=0/1/2 boundaries, and empty/disconnected F.
2. **Testing/formal semantics.** Distinguish arbitrary maps from injective or
   induced embeddings; inspect the actual Hom API. Use finite examples or a
   minimal Lean probe to test that reading, not to search for a counterexample
   to the main conjecture. Check that the proof does not silently strengthen
   the statement's hypotheses. Reproduce compilation when practical.

Each reviewer must be independent of the author, write their own report under
notes/sketches/kelly_hom_count/, and record a fidelity verdict through the desk.
A source review or successful compilation does not itself approve or freeze the
root. Only the human may approve after the two passes. Do not call it checked
until an authorized gate submission has green CI and is merged.
