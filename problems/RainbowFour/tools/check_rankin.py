"""Small exact tests of the Rankin step, independent of the Lean construction.

Use least common multiples rather than products to clear denominators.
Enumerate the values at d+1 nodes, which uniquely determine a polynomial.
No condition on the erased value or on repetition of remaining values.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def equations(nodes, d):
    basis = nodes[:d + 1]
    require(len(set(nodes)) == len(nodes) > d, "Invalid interpolation set")
    for x in nodes[d + 1:]:
        coeffs = [prod(Q(x - v, u - v) for v in basis if v != u) for u in basis]
        b = lcm(*(a.denominator for a in coeffs))
        aa = tuple(int(a*b) for a in coeffs)
        require(all(b*x**j == sum(a*u**j for u, a in zip(basis, aa))
                    for j in range(d + 1)), "Interpolation identity")
        yield b, aa


def extend(values, eqs, allowed):
    rest = []
    for b, aa in eqs:
        q, r = divmod(sum(a*x for a, x in zip(aa, values)), b)
        if r or q not in allowed:
            return None
        rest.append(q)
    return values + tuple(rest)


def lifts(seq, eqs, digits):
    width = len(seq) - len(eqs)
    for row in zip(*(digits[x] for x in seq)):
        if any(b*y != sum(a*z for a, z in zip(aa, row[:width]))
               for (b, aa), y in zip(eqs, row[width:])):
            return False
    return True


def check(nodes, d, D=3, m=2):
    eqs = tuple(equations(nodes, d))
    K = max(b + sum(map(abs, aa)) + 1 for b, aa in eqs)
    B = D * 2**((K-1).bit_length())
    digits = {sum(a*B**i for i, a in enumerate(v)): v for v in product(range(D), repeat=m)}
    require(len(digits) == D**m and max(digits) < B**m, "Invalid digit box")
    cases = matches = nonconstant = repeated = 0
    for values in product(digits, repeat=d+1):
        cases += 1
        seq = extend(values, eqs, digits)
        if seq is None:
            continue
        require(lifts(seq, eqs, digits), ("Digit carry", nodes, d, seq))
        matches += 1
        if len(set(seq)) > 1:
            nonconstant += 1
            repeated += len(set(seq)) < len(seq)

    # Every fibre of a nonconstant polynomial of degree at most 2d has
    # size at most 2d. Thus R below is flat, without testing any congruence.
    require(len(nodes) > 2*d, "Insufficient nodes for the radius test")
    R = range((len(nodes)-1)//(2*d))
    M = 1 + m*D*D
    w = {x: sum(a*a for a in v) for x, v in digits.items()}
    require(len(R) * 2*d < len(nodes) and max(R) < M, "Bad radius set")
    hist = Counter(y+M-r for y in w.values() for r in R)
    t = max(hist, key=hist.get)
    selected = {x for x, y in w.items() if y+M-t in R}
    require(0 <= min(hist) <= max(hist) < 2*M and len(selected) == hist[t], "Layer count")
    require(D**m * len(R) <= 2*M * len(selected), "Layer too small")
    for values in product(selected, repeat=d+1):
        require(len(set(values)) == 1 or extend(values, eqs, selected) is None,
                ("Forbidden polynomial on shell", nodes, d, values))
    return cases, matches, nonconstant, repeated


def main():
    tests = [(tuple(x for x in range(k) if x != j), d)
             for k in range(4, 11) for j in range(k) for d in range(1, 4) if 2*d < k-1]
    tests += [(tuple(map(Q, ("-3/2", "-1", "0", "3/5", "2", "7/3", "6", "11"))), 3),
              ((-2, -1, 0, 1, 2), 2)]
    rows = [check(xs, d, D=5 if xs == (-2, -1, 0, 1, 2) else 3) for xs, d in tests]
    total, matches, moving, repeated = map(sum, zip(*rows))
    require(moving > repeated > 0, "Missing nonconstant or repeated-value controls")
    # A base without headroom really can have spurious lifts.
    digits = {i: (i % 3, i // 3) for i in range(9)}
    eqs = tuple(equations((0, 1, 2), 1))
    require(extend((1, 2), eqs, digits) == (1, 2, 3) and not lifts((1, 2, 3), eqs, digits),
            "Unsafe-base control did not detect a carry")
    print(f"Rankin: {len(tests)} pattern-degree pairs, {total} input tuples, {matches} lifts.")
    print(f"Nonconstant lifts: {moving}, including {repeated} with repeated values.")
    print("PASS. All translated layers were flat. The unsafe base-3 control failed to lift as expected.")


if __name__ == "__main__":
    main()
