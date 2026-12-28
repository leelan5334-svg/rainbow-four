"""Independent exact checks on the ternary-average construction (standard library).

The profile inequality is certified on entire intervals with Bernstein coefficients.
The small grids are regression checks. The general grid proof is in Lean.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial
from collections import defaultdict


def check(b, msg):
    if not b:
        raise ArithmeticError(msg)


class Poly:
    """A polynomial with rational coefficients in increasing powers."""
    def __init__(self, *cs):
        a = [Q(c) for c in cs]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        self.c = tuple(a)

    def __call__(self, x):
        v = 0
        for c in reversed(self.c):
            v = x*v + c
        return v

    def __add__(self, q):
        q = aspoly(q)
        a = [0]*max(len(self.c), len(q.c))
        for coeff in [self.c, q.c]:
            for j, x in enumerate(coeff):
                a[j] += x
        return Poly(*a)
    __radd__ = __add__

    def __neg__(self):
        return Poly(*[-c for c in self.c])

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return q + (-self)

    def __mul__(self, q):
        q = aspoly(q)
        a = [0]*(len(self.c)+len(q.c)-1)
        for i, c in enumerate(self.c):
            for j, b in enumerate(q.c):
                a[i+j] += c*b
        return Poly(*a)
    __rmul__ = __mul__

    def __truediv__(self, c):
        return self * (Q(1)/c)

    def integral(self):
        return Poly(0, *(v/(i+1) for i,v in enumerate(self.c)))

    def bernstein(self, left, right):
        v = aspoly(self(Poly(left, right-left))).c
        n = len(v)-1
        return [sum(v[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]


def aspoly(q):
    return q if isinstance(q, Poly) else Poly(q)


X = Poly(0, 1)
lam = Q(2913,2500)
gap = Q(1,500000)
slope = Q(6,5)/lam
drop = (1+slope)/4
t = Q(19,10)-Q(18,5)*X
p = Q(19,36)
a = (Q(19,10)-p)*Q(5,18)
b = (Q(19,10)-a)*Q(5,18)
knots = [Q(0),a,b,p,Q(1)]
f0 = 1-drop+slope*X
f2 = 1-f0.integral()(t)/(3*lam)
f1 = f0(a) + (f2(b)-f0(a))*(X-a)/(b-a)
pieces = [f0,f1,f2,Poly(1)]
primitives = []
area = Q(0)
for lo,hi,f in zip(knots, knots[1:], pieces):
    integral = f.integral()
    integral = integral + area - integral(lo)
    primitives.append(integral)
    area = integral(hi)


def profile():
    check(a == Q(247,648) and b == Q(4921,11664), "breakpoints")
    for i, (lo,hi,f) in enumerate(zip(knots, knots[1:], pieces)):
        coeffs = f.bernstein(lo,hi)
        check(Q(2,5) <= coeffs[0] <= coeffs[-1] <= 1 and coeffs == sorted(coeffs), "profile shape")
        if i:
            check(f(lo) == pieces[i-1](lo), "jump")
    check(area > 3*lam/4 + Q(3,200000), "area")
    # Split at every preimage of a knot under both branches of the integral.
    cuts = {Q(0),Q(1),Q(1,4),a,b,p}
    for r in knots:
        for cut in ((r-Q(7,10))*Q(5,6), (Q(19,10)-r)*Q(5,18)):
            if 0 < cut < 1:
                cuts.add(cut)
    cuts = sorted(cuts)

    def at(branches,x):
        return next(g for u,v,g in zip(knots,knots[1:],branches) if u <= x <= v)

    coeffs = []
    for lo,hi in zip(cuts,cuts[1:]):
        mid = (lo+hi)/2
        y = Q(7,10)+Q(6,5)*X
        if y(mid) < 1:
            G = at(primitives,y(mid))(y)
        elif y(mid) < Q(4,3):
            G = area + (area-at(primitives,t(mid))(t))/3
        else:
            G = Poly(Q(4,3)*area)
        residual = G-lam*at(pieces,mid)
        coeffs.extend(residual.bernstein(lo,hi))
    c = min(coeffs)
    check(c >= Q(3,200000), "negative subeigenfunction margin")
    check(c > Q(1,100000) + 2*gap + 4*Q(1,10**7), "grid losses")
    check(Q(4,3)*area < Q(7,6), "negative control: proposed larger lambda must fail here")
    exp9 = sum(Q(946,1000)**i/factorial(i) for i in range(9))
    check(exp9 > Q(2500,971) and 8*Q(946,1000) < Q(2751,1000)**2, "logarithm bound")
    print(f"Profile: {len(cuts)-1} polynomial intervals, {len(coeffs)} Bernstein coefficients.")
    print(f"Exact integral of f: {area}")
    print(f"Minimum certified residual: {c} > 3/200000. Grid, rate and exponent checks passed.")


def folded(u,p):
    """Raw coordinates u_i/p on the circle of circumference 3."""
    w = list(u)
    out = []
    # The gap is smaller than one mesh interval for these test grids.
    state = p
    for i,z in enumerate(w):
        if not (0 < z and 3*z < 4*p and 10*z < 7*p+12*state and z != p):
            return None
        out.append(z)
        if z > p:
            state = 4*p-3*z
            for j in range(i+1,len(w)):
                w[j] = (p-3*w[j]) % (3*p)
        else:
            state = z
    return tuple(out) if 4*w[-1] > p and 3*w[-1] < 2*p else None


def small_grid(p,d):
    """Independently generate all triples, allowing x=y, and all matching means."""
    P = 3*p
    kept = [(x,z) for x in product(range(P),repeat=d) if (z := folded(x,p)) is not None]
    rev = defaultdict(list)
    inv = 100*500000**2
    weights = [inv**(d-1-i) for i in range(d)]

    def sq(u):
        return sum(x*x*w for x,w in zip(u,weights))
    heights = [sq(a) for x,a in kept]
    for i,(u,_) in enumerate(kept):
        rev[tuple(3*x % P for x in u)].append(i)
    table = [[sq([x-y for x,y in zip(u,v)]) for _,v in kept] for _,u in kept]
    total = nonconstant = 0
    for i,j,k in combinations_with_replacement(range(len(kept)),3):
        vector = tuple((x+y+z) % P for x,y,z in zip(kept[i][0],kept[j][0],kept[k][0]))
        for l in rev[vector]:
            total += 1
            nonconstant += i != k or i != l
            check(kept[i][1][0]+kept[j][1][0]+kept[k][1][0] >= 3*kept[l][1][0], "negative carry")
            defect = heights[i]+heights[j]+heights[k]-3*heights[l]
            check(max(table[i][j],table[i][k],table[j][k]) <= 4*defect, "energy")
    check(nonconstant > 0, "empty positive control")
    print(f"Grid denominator {p}, dimension {d}: {len(kept)} points, {total} relations, "
          f"{nonconstant} nonconstant, all tests passed (summands unordered).")


if __name__ == "__main__":
    profile()
    for pair in ((7,2),(5,3),(4,4)):
        small_grid(*pair)
    print("PASS. Exact profile certificate and finite circle regressions.")
