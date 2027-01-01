# Fidelity review B (testing): found_distinct_walks. Verdict: pass

Meaning only; nothing here is evidence that the statement is true.
Statement sha256 bfba3cea8748213a18e16e0f7fb24396f5d6f592b5fb509ad2388d3479befe68.

Local compiler probes, `lean/Recon/Scratch/found_distinct_walks/fidb.lean` (gitignored; compiles,
axioms propext, Classical.choice, Quot.sound only):
- `uniq`, `cnt_isW`: exactly one w satisfies the two hypotheses, and it is the number of Mathlib
  walks of length k from x with any end vertex. So the universal quantifier over w is neither
  vacuous nor stronger than intended, and the integer values lose nothing.
- `fidelity`: S_found_distinct_walks is equivalent to the literal English (n >= 14, any two
  distinct vertices differ in the walk count at some length k, then every hypomorphic H on Fin n
  is isomorphic to G).
- `inhabited14`: an explicit 20-edge graph on 14 vertices is in the class (w_1, w_2, w_3 already
  separate its vertices), so the class is not empty.
- `twins_out`: two distinct vertices with equal neighbourhoods exclude G.
- `regular_out`: a regular graph on n >= 2 vertices is never in the class.

Exact script `fidb.py` in the same folder: the recursion equals brute-force walk enumeration in
1155 cases (n <= 5, k <= 4); no class member with n <= 7 has adjacent or non-adjacent twins or is
regular; 1905 of 2000 random graphs on 14 vertices (p = 0.4) are in the class.

Other points:
- 14 <= n is stated in both title and English. The extra 3 <= n in ClassReconstructible is implied.
- The hypothesis is on G only; H is arbitrary on Fin n. The English says the same.
- Fin n against arbitrary n-vertex types is the repository convention and loses nothing.
- Conclusion is not assumed: the hypothesis mentions neither H nor the deck.
- Downstream use: none is stated in the record, so none was assessed.
