#!/usr/bin/env python3
"""Rebuild lean/Recon/Scratch/r80_pair/ColWalk.lean (run from the repository root):
r77_deck.lean (lines 1-6643, without its axiom reports) + body of Pair.lean + ColWalk_bridge."""
import glob
R = glob.glob('lean/Recon/Scratch/conj_kelly_ulam__*__h1_cyclic__no_rigid_connected__r')[0]
deck = open(R + '/r77_deck.lean').read().split('\n')[:6643]
pair = open('lean/Recon/Scratch/r80_pair/Pair.lean').read()
body = pair[pair.index('/-!\nr80, line PAIR'):pair.index('#print axioms')]
bridge = open('notes/sketches/conj_kelly_ulam/r80/pair/ColWalk_bridge.lean.txt').read()
open('lean/Recon/Scratch/r80_pair/ColWalk.lean', 'w').write(
    '\n'.join(deck) + '\n\n\n/-! # r80 PAIR: body of `Recon/Scratch/r80_pair/Pair.lean`, appended verbatim -/\n\n'
    + body + '\n' + bridge)
