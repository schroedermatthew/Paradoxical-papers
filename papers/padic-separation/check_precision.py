"""Small exact examples for the discriminant congruence and Laurent precision."""
from itertools import product
from math import comb, inf


def evaluate(coefficients, x):
    v = 0
    for a in reversed(coefficients):
        v = v*x + a
    return v


def discriminant(coefficients):
    if len(coefficients) == 2:
        return 1
    if len(coefficients) == 3:
        c, b, a = coefficients
        return b*b - 4*a*c
    d, c, b, a = coefficients
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d


def congruence():
    total = broken = 0
    for n in (2, 3):
        for f in product(range(-3, 4), repeat=n+1):
            if not f[-1]:
                continue
            for x in range(-5, 6):
                value = evaluate(f, x)
                g = [sum(f[j]*comb(j, i)*x**(j-i) for j in range(i, n+1))
                     for i in range(1, n+1)]
                diff = discriminant(f) - g[0]**2*discriminant(g)
                assert (diff % value == 0) if value else (diff == 0)
                if value:
                    # Negative control drops the squared derivative.
                    broken += int((discriminant(f) - discriminant(g)) % value != 0)
                total += 1
    assert broken
    return total, broken


def valuation(z, p):
    if z == 0:
        return inf
    v = 0
    while z % p == 0:
        z //= p
        v += 1
    return v


def precision():
    finite = infinite = 0
    for r in (1, 2):
        for x in (1, 3, -7, 11, 23):
            for p in (2, 3, 5):
                if x % p == 0:
                    continue
                # A common factor x**r clears negative powers without changing
                # any congruence since x is a unit.
                values = [evaluate(a, x) for a in
                          product(range(-r, r+1), repeat=2*r+1)]
                if len(set(values)) != len(values):
                    s = inf
                    infinite += 1
                else:
                    s, modulus = 0, 1
                    while len({v % modulus for v in values}) != len(values):
                        s, modulus = s+1, modulus*p
                    finite += 1
                top = max(valuation(evaluate(f, x), p)
                          for f in product(range(-2*r, 2*r+1), repeat=2*r+1)
                          if any(f))
                assert s == 1+top, (r, x, p, s, top)
    assert finite and infinite
    return finite, infinite


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without -O.")
    print("Discriminant identities and failed controls:", congruence())
    print("Finite and infinite precision cases:", precision())
