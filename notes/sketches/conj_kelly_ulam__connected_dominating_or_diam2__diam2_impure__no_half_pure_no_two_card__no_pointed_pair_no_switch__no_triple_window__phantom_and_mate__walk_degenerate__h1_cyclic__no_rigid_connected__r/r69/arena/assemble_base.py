import sys, glob
root = '/home/db/repositories/recon_conjecture/lean/Recon/Scratch/'
R = glob.glob(root + '*__no_rigid_connected__r')[0]
kry = open(R + '/r68_krylov.lean').read().split('\n')
fx = open(R + '/r68_fixed.lean').read().split('\n')
def rng(L, a, b):  # 1-based inclusive
    return L[a-1:b]
out = []
out.append('import Mathlib')
out.append('import Recon.Checked.L_kelly_hom_count')
out.append(kry[2])
out.append('')
out.append('''/-! Round 69, line ARENA2.  Scratch: NOT a checked result.

Part I (namespace `R67S`): verbatim extracts of `r68_krylov.lean` (rooted counts, the one-point
union bridge, `pm_cheap`, trees, constraint systems, `pins_tie`), because Scratch modules cannot
be imported.  Part II (namespace `R68F`): verbatim copy of `r68_fixed.lean`.  Part III
(namespace `R69A`): the round 69 additions. -/
''')
out.append('namespace Recon.Scratch.R67S')
out.append('')
out += rng(kry, 14, 17)
out.append('')
ranges = [(981,1020),(1064,1205),(1493,1500),(2369,2657),(2669,2800),(3524,3679),(3714,3824)]
# 3524-3679: constraint systems up to csP_wedge; need pins_tie (starts after exact_tie)
for a,b in ranges:
    out += rng(kry, a, b)
    out.append('')
out.append('end Recon.Scratch.R67S')
out.append('')
out += rng(fx, 12, 886)
open('Base.lean','w').write('\n'.join(out) + '\n')
print(len(out))
