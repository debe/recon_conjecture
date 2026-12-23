"""Assemble r47_cardext.lean: verbatim leaf predicate (read-only from the trusted statement
file), verbatim line ranges of the compiled r46 and r45 drafts (plumbing, Cfg0, clause
readings, T+/W3 pieces), then
the hand-written r47 body.  Usage: python3 gen47.py <body.lean> <out.lean>"""
import re, sys, pathlib
R = pathlib.Path('/home/db/repositories/recon_conjecture')
P = 'conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__'
LEAF = P + 'no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1'
SDIR = R / 'lean' / 'Recon' / 'Statements'
R46 = R / 'lean' / 'Recon' / 'Scratch' / LEAF / 'r46_descent.lean'
R45 = R / 'lean' / 'Recon' / 'Scratch' / LEAF / 'r45_sym.lean'


def pred(step):
    s = (SDIR / f'S_{step}.lean').read_text()
    m = re.search(r'Recon\.ClassReconstructible \((fun n G => .*)\)\n\n/-- Negated twin', s, re.S)
    assert m, step
    return m.group(1)


def r46(lo, hi, src=R46):
    lines = src.read_text().split('\n')
    return '\n'.join(lines[lo - 1:hi]) + '\n'


body = pathlib.Path(sys.argv[1]).read_text()
hdr = f'''import Mathlib
import Recon.Statements.S_{LEAF}
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__pure_degree_class

/-! Round 47 thinker probe (assembled by `gen47.py` from `r47_cardext_body.lean`, both archived
in `notes/sketches/<D-noH1>/r47_cardext/`; compiler artifact only, nothing here is checked).
The leaf predicate below is copied verbatim from the trusted statement file; the `rfl`
example pins the copy.  The blocks marked r46 / r45 are verbatim line ranges of the compiled
drafts `r46_descent.lean` and `r45_sym.lean`. -/

namespace Recon.Scratch.r47_cardext

open SimpleGraph

/-- verbatim class predicate of the leaf D-noH1 -/
def LeafPred : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  {pred(LEAF)}

example : Recon.Statements.S_{LEAF} = Recon.ClassReconstructible LeafPred := rfl

/-! ## r46 verbatim: plumbing (lines 23-93) -/

'''
out = hdr + r46(23, 93) + '\n/-! ## r46 verbatim: `Cfg0` (lines 438-513) -/\n\n' + r46(438, 513) \
    + '\n/-! ## r46 verbatim: clause readings and fidelity pins (lines 535-610) -/\n\n' + r46(535, 610) \
    + '\n/-! ## r45 verbatim: `deg_aut` (93-106), `OutWin` (127-133), T+ pieces (647-657), W3 pieces (664-674) -/\n\n' \
    + r46(93, 106, R45) + '\n' + r46(127, 133, R45) + '\n' + r46(647, 657, R45) + '\n' + r46(664, 674, R45) \
    + '\n' + body
pathlib.Path(sys.argv[2]).write_text(out)
