"""Exact checks of two fixed algebraic tables, not graph search or Lean acceptance."""
from fractions import Fraction as F
from math import prod


def mm(a, b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def signed_ring():
    # Order: a, b, A1, A2, C1, C2. Include nonconstant inner bits.
    inner = [0, 1, 1, 0, 1, 0]
    c = [[0]*6 for _ in range(6)]
    for i in range(6):
        c[i][i] = -inner[i]
    for j, sign in zip(range(2,6), (1,-1,1,-1)):
        c[0][j] = c[j][0] = 1
        c[1][j] = c[j][1] = sign
    k = [row[:] for row in c]
    for j in (2,3):
        k[1][j] = k[j][1] = -c[1][j]
    c2,k2 = mm(c,c),mm(k,k)
    c3,k3 = mm(c2,c),mm(k2,k)
    expected2 = [[0]*6 for _ in range(6)]
    expected23 = [[0]*6 for _ in range(6)]
    for i,x in ((2,1),(3,-1)):
        for j,y in ((4,1),(5,-1)):
            expected2[i][j] = expected2[j][i] = -4*x*y
            expected23[i][j] = expected23[j][i] = 2*x*y*(2*inner[i]+2*inner[j]+inner[0]+inner[1])
    assert [[k2[i][j]**2-c2[i][j]**2 for j in range(6)] for i in range(6)] == expected2
    assert [[k2[i][j]*k3[i][j]-c2[i][j]*c3[i][j] for j in range(6)] for i in range(6)] == expected23
    assert sum(expected23[i][j] for i in (2,3) for j in (4,5)) == 0
    print('Signed-ring tables (2) and (5): exact identities match this fixed control.')


# Elements a+b*lambda, lambda^2=14/3. No floating-point arithmetic.
def q(a=0,b=0): return F(a),F(b)
def add(x,y): return x[0]+y[0],x[1]+y[1]
def mul(x,y): return x[0]*y[0]+F(14,3)*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def power(x,k):
    out=q(1)
    for _ in range(k): out=mul(out,x)
    return out

def spectral_control():
    nodes=(-3,-2,-1,1,2,3)
    eigen=[q(t) for t in nodes]+[q(0,1)]
    w=[q(F(1,prod(t-u for u in nodes if u!=t))) for t in nodes]+[q()]
    x=[q(1)]*7
    y=[q(t,1) for t in nodes]+[q(0,-6)]
    def moment(v,z,k):
        out=q()
        for vi,zi,theta in zip(v,z,eigen):
            out=add(out,mul(mul(vi,zi),power(theta,k)))
        return out
    assert [moment(x,y,k) for k in range(3)] == [q()]*3
    assert moment(x,y,3) == q(F(196,3))
    assert next(k for k in range(7) if moment(x,w,k)!=q()) == 5
    assert next(k for k in range(7) if moment(y,w,k)!=q()) == 4
    print('Spectral control: walk depths 5 and 4; mixed moments 0,0,0,196/3.')


if __name__ == '__main__':
    signed_ring()
    spectral_control()
    print('Algebra controls only. No claim is checked by these calculations.')
