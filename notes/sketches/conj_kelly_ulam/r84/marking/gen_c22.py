#!/usr/bin/env python3
"""Generate lean/Recon/Scratch/r84_marking/C22.lean = round-70 file + Pin.lean body + tail.
(Scratch files cannot import each other; rounds 57-70 used the same concatenation.)"""
import os, re
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..', '..'))
R = ('conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__'
     'no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r')
base = open(os.path.join(ROOT, 'lean/Recon/Scratch', R, 'r70_moved.lean')).read()
base = '\n'.join(l for l in base.split('\n') if not l.startswith('#print axioms'))
pin = open(os.path.join(ROOT, 'lean/Recon/Scratch/r84_marking/Pin.lean')).read()
pin = pin.split('namespace Recon.Scratch.R84Pin', 1)[1].split('end Recon.Scratch.R84Pin', 1)[0]
tail = r'''
/-! ## Round 84 tail: marking_survives C2.2 (round 21, paper) compiled.  Local artifact only. -/

namespace Recon.Scratch.R84Pin
''' + pin + r'''
end Recon.Scratch.R84Pin

namespace Recon.Scratch.R84C22

open SimpleGraph
open Recon.Scratch.R67S Recon.Scratch.R68F Recon.Scratch.R69A Recon.Scratch.R70M
open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rigid_connected__r__x__rest__r__walk_diag

variable {n : ℕ}

/-- **C2.2.**  Integral H1, `K` identically card-aligned, `u` moved, the hole pair has a matching
block to another pair.  A card map `G - u → K - u` that commutes with `τ` off the hole pair
(no pin assumed) forces `G ≅ K`.  Step 1 is `widow_pin_of_comm`; the rest is round 70's
`moved_intertwine_iso`. -/
theorem c22 (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
    (g : ∀ x, Recon.card G x ≃g Recon.card K x) (u : Fin n) (hu : τ u ≠ u)
    (f : Equiv.Perm (Fin n)) (hf : IsoOff G K u f)
    (hc : ∀ z, z ≠ u → z ≠ τ u → f (τ z) = τ (f z))
    (hmatch : ∃ j, j ≠ u ∧ j ≠ τ u ∧ ¬ (G.Adj (τ u) j ↔ G.Adj (τ u) (τ j))) :
    Nonempty (G ≃g K) := by
  have hKaut := aligned_aut hn G τ h1 K (fun v => ⟨g v⟩)
  obtain ⟨j, hj, hj', hm⟩ := hmatch
  have hpin : f (τ u) = τ u :=
    Recon.Scratch.R84Pin.widow_pin_of_comm G K τ h1.1 hKaut u hu f ⟨hf.1, hf.2⟩ hc j hj hj' hm
  exact moved_intertwine_iso hn G K τ h1 g u hu ⟨f, hf, hpin, hc⟩

/-- Contrapositive, the form used in the profile: for `K ≇ G` every card map at a moved hole
whose pair has a matching neighbour tears a pair. -/
theorem tears_of_noniso (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
    (g : ∀ x, Recon.card G x ≃g Recon.card K x) (hno : ¬ Nonempty (G ≃g K)) (u : Fin n)
    (hu : τ u ≠ u)
    (hmatch : ∃ j, j ≠ u ∧ j ≠ τ u ∧ ¬ (G.Adj (τ u) j ↔ G.Adj (τ u) (τ j)))
    (f : Equiv.Perm (Fin n)) (hf : IsoOff G K u f) :
    ∃ z, z ≠ u ∧ z ≠ τ u ∧ f (τ z) ≠ τ (f z) := by
  by_contra hcon
  push Not at hcon
  exact hno (c22 hn G K τ h1 g u hu f hf hcon hmatch)

end Recon.Scratch.R84C22

#print axioms Recon.Scratch.R84C22.c22
#print axioms Recon.Scratch.R84C22.tears_of_noniso
'''
out = os.path.join(ROOT, 'lean/Recon/Scratch/r84_marking/C22.lean')
open(out, 'w').write(base + '\n' + tail)
print('wrote', out, len((base + tail).split('\n')), 'lines')
