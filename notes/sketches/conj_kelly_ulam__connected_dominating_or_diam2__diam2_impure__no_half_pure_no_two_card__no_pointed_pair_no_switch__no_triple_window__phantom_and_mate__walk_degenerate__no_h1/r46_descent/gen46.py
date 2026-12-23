"""Assemble r46_descent.lean: verbatim leaf predicate (read-only from the trusted statement
file) followed by the hand-written body.  Usage: python3 gen46.py <body.lean> <out.lean>"""
import re, sys, pathlib
R = pathlib.Path('/home/db/repositories/recon_conjecture')
P = 'conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__'
LEAF = P + 'no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1'
SDIR = R / 'lean' / 'Recon' / 'Statements'


def pred(step):
    s = (SDIR / f'S_{step}.lean').read_text()
    m = re.search(r'Recon\.ClassReconstructible \((fun n G => .*)\)\n\n/-- Negated twin', s, re.S)
    assert m, step
    return m.group(1)


body = pathlib.Path(sys.argv[1]).read_text()
hdr = f'''import Mathlib
import Recon.Statements.S_{LEAF}
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__pure_degree_class

/-! Round 46 thinker probe (assembled by `gen46.py` from `r46_descent_body.lean`, both archived
in `notes/sketches/<D-noH1>/r46_descent/`; compiler artifact only, nothing here is checked).
The leaf predicate below is copied verbatim from the trusted statement file; the `rfl`
example pins the copy. -/

namespace Recon.Scratch.r46_descent

open SimpleGraph

/-- verbatim class predicate of the leaf D-noH1 -/
def LeafPred : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  {pred(LEAF)}

example : Recon.Statements.S_{LEAF} = Recon.ClassReconstructible LeafPred := rfl

'''
pathlib.Path(sys.argv[2]).write_text(hdr + body)
