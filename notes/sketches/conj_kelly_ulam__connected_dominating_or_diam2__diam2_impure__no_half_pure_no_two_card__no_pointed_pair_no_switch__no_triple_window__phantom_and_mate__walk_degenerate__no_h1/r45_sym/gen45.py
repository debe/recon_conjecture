"""Assemble r45_sym.lean: verbatim predicate copies (read-only from the statement files)
followed by the hand-written body.  Usage: python3 gen45.py <body.lean>"""
import re, sys, pathlib
R = pathlib.Path('/home/db/repositories/recon_conjecture')
P = 'conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__'
LEAF = P + 'no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1'
W3 = P + 'no_half_pure_no_two_card__no_pointed_pair_no_switch__pointed_triple_window'
TP = P + 'no_half_pure_no_two_card__pointed_pair_asymmetric'
SDIR = R / 'lean' / 'Recon' / 'Statements'


def pred(step):
    s = (SDIR / f'S_{step}.lean').read_text()
    m = re.search(r'Recon\.ClassReconstructible \((fun n G => .*)\)\n\n/-- Negated twin', s, re.S)
    assert m, step
    return m.group(1)


body = (pathlib.Path(sys.argv[1])).read_text()
hdr = f'''import Mathlib
import Recon.Statements.S_{LEAF}
import Recon.Statements.S_{W3}
import Recon.Statements.S_{TP}
import Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__pure_degree_class

/-! Round 45 thinker probe (assembled by `gen45.py` from `r45_sym_body.lean`, both archived in
`notes/sketches/<D-noH1>/r45_sym/`; compiler artifact only, nothing here is checked).
The three predicates below are copied verbatim from the trusted statement files; the `rfl`
examples pin the copies. -/

namespace Recon.Scratch.r45_sym

open SimpleGraph

/-- verbatim class predicate of the leaf D-noH1 -/
def LeafPred : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  {pred(LEAF)}

/-- verbatim class predicate of `pointed_triple_window` (W3) -/
def W3Pred : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  {pred(W3)}

/-- verbatim class predicate of `pointed_pair_asymmetric` (T+) -/
def TPlusPred : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  {pred(TP)}

example : Recon.Statements.S_{LEAF} = Recon.ClassReconstructible LeafPred := rfl
example : Recon.Statements.S_{W3} = Recon.ClassReconstructible W3Pred := rfl
example : Recon.Statements.S_{TP} = Recon.ClassReconstructible TPlusPred := rfl

'''
out = R / 'lean' / 'Recon' / 'Scratch' / LEAF / 'r45_sym.lean'
out.write_text(hdr + body + '\nend Recon.Scratch.r45_sym\n')
print(out)
