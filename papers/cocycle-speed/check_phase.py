"""Exact examples for the finite phase factor of Theorem B. Python 3.10+."""
from fractions import Fraction
from itertools import product
from math import ceil, gcd


def transition(k, b, p, h):
    end = (p - k*h) % b
    return end, (k*h + end - p)//b


def check():
    if not __debug__:
        raise ValueError("Run without -O.")
    identities = labels = bad_sign = 0
    for k, b in product(range(1, 10), repeat=2):
        orbit = range(0, b, gcd(k, b))
        assert sum(Fraction(transition(k, b, p, 1)[1], len(orbit))
                   for p in orbit) == Fraction(k, b)
        for p in orbit:
            zero = [h for h in range(-b-1, b+2)
                    if transition(k, b, p, h)[1] == 0]
            assert len(zero) <= ceil(b/k)
            assert [h for h in zero if transition(k, b, p, h)[0] == p] == [0]
            labels += 1
            for l, h in product(range(-4, 5), repeat=2):
                p1, d1 = transition(k, b, p, l)
                p2, d2 = transition(k, b, p1, h)
                assert transition(k, b, p, l+h) == (p2, d1+d2)
                # Compare the two ways to move one basis lamp. Linearity gives
                # the array identity on sums of the tested basis lamps.
                for i, j in product(range(-2, 3), range(k)):
                    left = divmod(k*(i+h) + j + p2, b)
                    site, component = divmod(k*i + j + p1, b)
                    assert left == (site+d2, component)
                    # Negative control uses the pre-move phase on the left.
                    bad_sign += int(divmod(k*(i+h) + j + p1, b) != left)
                    identities += 1
    assert bad_sign > 0
    print(f"PASS: 81 rank pairs, {labels} phases, {identities} lamp identities. "
          f"Using the old phase failed {bad_sign} identities.")


if __name__ == "__main__":
    check()
