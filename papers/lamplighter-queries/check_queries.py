"""Finite checks for both proofs of Lemma 6, using only the standard library."""
from collections import Counter
from fractions import Fraction as F

DEPTH = 3
ADDRESSES = 2**DEPTH - 1
SIZE = 2**ADDRESSES


def transcript(bits):
    """Read a new address at every internal node of the complete binary tree."""
    i = 0
    path = []
    while i < ADDRESSES:
        path.append(i)
        i = 2*i + 1 + ((bits >> i) & 1)
    return i - ADDRESSES, path


def refreshed(bits, path, fresh):
    for j, address in enumerate(path):
        mask = 1 << address
        bits = (bits & ~mask) | (((fresh >> j) & 1) << address)
    return bits


def walsh(values):
    """Unnormalized Walsh coefficients in bitmask order."""
    a = values[:]
    step = 1
    while step < len(a):
        for base in range(0, len(a), step*2):
            for i in range(base, base + step):
                a[i], a[i+step] = a[i] + a[i+step], a[i] - a[i+step]
        step *= 2
    return a


def check():
    assert __debug__, "Use Python without -O"
    runs = [transcript(x) for x in range(SIZE)]
    visits = Counter(i for _, path in runs for i in path)
    reveal = [F(visits[i], SIZE) for i in range(ADDRESSES)]
    assert reveal == [1, F(1, 2), F(1, 2)] + [F(1, 4)]*4
    for depth in range(DEPTH+1):
        law = Counter()
        for x, (leaf, path) in enumerate(runs):
            for fresh in range(1 << depth):
                prefix = leaf >> (DEPTH - depth)
                law[prefix, refreshed(x, path[:depth], fresh)] += 1
        assert len(law) == SIZE * 2**depth and set(law.values()) == {1}

    # Negative control. Keeping the last original bit reveals the leaf's last bit.
    broken = Counter((leaf, refreshed(x, path[:-1], fresh))
                     for x, (leaf, path) in enumerate(runs)
                     for fresh in range(2**DEPTH))
    assert len(broken) == SIZE * 2**(DEPTH - 1)

    trials = positive = 0
    thresholds = [F(1, 2**18 * DEPTH**2), F(1, 4), F(1, 2), F(3, 4), F(1)]
    for table in range(2**(2**DEPTH)):
        values = [1 - 2*((table >> leaf) & 1) for leaf, _ in runs]
        coeff = walsh(values)
        assert sum(c*c for c in coeff) == SIZE**2
        spectrum = {mask: F(c*c, SIZE**2) for mask, c in enumerate(coeff)
                    if mask and c}
        assert all(mask.bit_count() <= DEPTH for mask in spectrum)
        # The paper bounds the weighted score for arbitrary sets of
        # nonconstant coefficients. Also test unequal weights on all terms.
        weights = {mask: F(1 + mask % 5, 5) for mask in spectrum}
        score = sum(F(abs(coeff[mask]), SIZE) * w for mask, w in weights.items())
        charge = sum(w*w*sum(d for i, d in enumerate(reveal) if mask & (1 << i))
                     for mask, w in weights.items())
        assert score**2 <= DEPTH * charge
        for tau in thresholds:
            heavy = sum(1 << i for i, d in enumerate(reveal) if d >= tau)
            mass = charge = F(0)
            for mask, weight in spectrum.items():
                if not (mask & heavy):
                    mass += weight
                    charge += weight * sum(d for i, d in enumerate(reveal)
                                           if mask & (1 << i))
            assert mass**2 <= DEPTH * charge <= DEPTH**2 * tau * mass
            # An additional test with the resampling factor two.
            assert mass**2 <= DEPTH * (2*charge) <= 2 * DEPTH**2 * tau * mass
            positive += int(mass > 0)
            trials += 1
    assert positive > 0 and trials == 256*len(thresholds)
    print(f"PASS: {SIZE} inputs, all transcript prefixes, negative control, 256 weighted scores, "
          f"{trials} spectral checks ({positive} with positive retained mass).")


if __name__ == "__main__":
    check()
