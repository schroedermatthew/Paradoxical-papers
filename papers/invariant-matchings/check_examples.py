"""Exact finite tests of the depth, routing, divisibility and degree-four examples.

Run with Python 3, standard library only. All interval integrals use rational
arithmetic. The checks do not establish the existence of a limiting system,
a measurable obstruction or any of the topological and Borel conclusions.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def reject(reason, check, *args):
    """Require this particular failure, even with Python optimization enabled."""
    try:
        check(*args)
    except AssertionError as error:
        if str(error) != reason:
            raise
    else:
        raise AssertionError(f"Deliberate error went undetected: {reason}")


def arm_data(d, q):
    require(d >= 3 and q > 1 and d % q == 0, "degree and divisor")
    p = d // q
    weights = (d - p,) * p + (-p,) * (d - p)
    # The first p arms have positive coefficients. Label their disjoint
    # (q-1)-tuples of negative partners in consecutive order.
    groups = [(i, *range(p + i * (q - 1), p + (i + 1) * (q - 1))) for i in range(p)]
    require(sorted(j for group in groups for j in group) == list(range(d)), "arm partition")
    for group in groups:
        require(len(group) == q and sum(weights[j] for j in group) == 0, "group sum")
    tagged = set(groups[0])
    for selected in (True, False):
        require(sum(c for j, c in enumerate(weights) if (j in tagged) == selected) == 0,
                "tag sum")
    return weights, groups, tagged


def load_vectors(d, k):
    # The d-1 ordered separator positions among k+d-1 positions specify
    # the unique sizes of d consecutive blocks of stars, including empty ones.
    for cuts in combinations(range(1, k + d), d - 1):
        boundaries = (0, *cuts, k + d)
        yield tuple(b - a - 1 for a, b in zip(boundaries, boundaries[1:]))


def balanced(weights, loads, k, q):
    if sum(c * t for c, t in zip(weights, loads)) != 0:
        return False
    require(k % q == 0, "balanced load at a forbidden count")
    return True


def check_ports(k, q, weights, tagged, arms, identity):
    require(len(arms) == len(identity) == len(weights), "port count")
    require(sum(arms) == k and min(arms) >= 0 and balanced(weights, arms, k, q),
            "hub equation")
    for j, (load, through) in enumerate(zip(arms, identity)):
        require(load == (k // q if j in tagged else 0), "wrong arm load")
        require(through >= 0 and load + through == k, "port equation")


def transfer(d, q, groups, sign):
    # Rows represent old layers of mass 1 and columns the new ones.
    matrix = [[Fraction(i == j) for j in range(d)] for i in range(d)]
    amount = Fraction(d // q, 10 * d * d)
    for positive, *negative in groups:
        for partner in negative:
            src, dst = (partner, positive) if sign == 1 else (positive, partner)
            matrix[src][src] -= amount
            matrix[src][dst] += amount
    return matrix


def check_transfer(weights, tagged, sign, matrix):
    d = len(weights)
    epsilon = Fraction(1, 10 * d * d)
    for row in matrix:
        require(min(row) >= 0 and sum(row) == 1, "source masses")
    for j, col in enumerate(zip(*matrix)):
        require(sum(col) == 1 + sign * weights[j] * epsilon > 0, "target masses")
    # Equal totals alone would allow exchanges across the boundary. Check
    # every piece of each old layer, including when the complement is empty.
    for i, row in enumerate(matrix):
        require(sum(row[j] for j in tagged) == int(i in tagged), "common selected union")


def check_arms():
    cases = vectors = zeros = witnesses = 0
    for d in range(3, 11):
        for q in range(2, d + 1):
            if d % q:
                continue
            weights, groups, tagged = arm_data(d, q)
            cases += 1
            for sign in (-1, 1):
                check_transfer(weights, tagged, sign, transfer(d, q, groups, sign))
            for k in range(11):
                total = hits = 0
                for loads in load_vectors(d, k):
                    require(sum(loads) == k and min(loads) >= 0, "load domain")
                    hits += balanced(weights, loads, k, q)
                    total += 1
                require(total == comb(k + d - 1, d - 1), "incomplete enumeration")
                vectors += total
                zeros += hits
                if k % q:
                    require(hits == 0, "unexpected balanced loads")
                    continue
                # The total on positive arms must be k/q. Independently
                # count weak compositions on the two parts of the arm set.
                p, unit = d // q, k // q
                expected = comb(unit + p - 1, p - 1) * comb(k - unit + d - p - 1, d - p - 1)
                require(hits == expected, "balanced vector count")
                arms = [unit if i in tagged else 0 for i in range(d)]
                identity = [k - unit if i in tagged else k for i in range(d)]
                check_ports(k, q, weights, tagged, arms, identity)
                witnesses += 1
    print(f"PASS {cases} pairs (d,q), 3 <= d <= 10, q > 1 dividing d, 0 <= k <= 10")
    print(f"PASS {vectors} load vectors, {zeros} balanced, {witnesses} port witnesses")
    print(f"PASS {2 * cases} signed layer transfers including q = d")


def absolute_area(width, left, right):
    """Integral of the absolute value of a linear function on one segment."""
    if left * right >= 0:
        return width * (abs(left) + abs(right)) / 2
    # The zero splits the segment into triangles with bases proportional
    # to the absolute endpoint heights.
    return width * (left * left + right * right) / (2 * (abs(left) + abs(right)))


def quantile_distance(shifts, weights, length, center):
    """Integrate |Q(t) - (center + length*t)| from t=0 to t=1."""
    endpoints = sorted({x for a in shifts for x in (a, a + length)})
    mass = sum(weights)
    t = distance = Fraction(0)
    for x, y in zip(endpoints, endpoints[1:]):
        active = sum(w for a, w in zip(shifts, weights) if a <= x < a + length)
        if not active:
            continue
        # On (x,y) the CDF rises at a constant rate. Its inverse traverses
        # [x,y] linearly in the following fraction of the unit interval.
        width = Fraction((y - x) * active, mass * length)
        left = x - (center + length * t)
        t += width
        right = y - (center + length * t)
        distance += absolute_area(width, left, right)
    require(t == 1, "quantile total")
    return distance


def check_mixture(shifts, weights, length, radius, center):
    distance = quantile_distance(shifts, weights, length, center)
    mass = sum(weights)
    mean = Fraction(sum(a * w for a, w in zip(shifts, weights)), mass)
    variance = sum(w * (a - mean) ** 2 for a, w in zip(shifts, weights)) / mass
    require(distance == variance / length, "variance identity")
    require(distance <= Fraction(radius ** 2, length), "flat mixture bound")


def check_intervals():
    tests = fractional = 0
    for radius in (1, 2, 3):
        grid = range(-radius, radius + 1)
        for size in (1, 2, 3):
            for shifts in combinations(grid, size):
                for weights in product((1, 2, 3), repeat=size):
                    mean = Fraction(sum(x * w for x, w in zip(shifts, weights)), sum(weights))
                    for length in (2 * radius + Fraction(1, 3), 2 * radius + 1, 5 * radius):
                        check_mixture(shifts, weights, length, radius, mean)
                        tests += 1
                        fractional += mean.denominator != 1
    require(absolute_area(Fraction(1), -1, 2) == Fraction(5, 6), "split triangle area")
    print(f"PASS {tests} continuous mixtures, {fractional} nonintegral means")


def generated(generators, limit):
    found = {0}
    for k in range(1, limit + 1):
        if any(k - generator in found for generator in generators):
            found.add(k)
    return found


def check_cross(t0, t1, limit):
    for source, target in ((t0, t1), (t1, t0)):
        require(all(3 * k in target for k in source if k <= limit), "cross rule")


def check_example():
    # Compute through 3*limit so the two tests include the whole source range.
    limit = 100
    bound = 3 * limit
    m, t0, t1 = [generated(g, bound) for g in ((4,), (2,), (4, 6))]
    require(m == set(range(0, bound + 1, 4)), "clopen list")
    require(t0 == set(range(0, bound + 1, 2)), "side zero list")
    require(t1 == {0, *range(4, bound + 1, 2)}, "side one list")
    require(4 in m and m < (t0 & t1) == t1 < t0, "four-regular strict inclusions")
    check_cross(t0, t1, limit)
    print(f"PASS degree four lists through {bound} and both cross rules through {limit}")


def check_endpoint(d, k, x, y):
    """Test all star types for a table constant on each interface."""
    h = d - 1
    require(x[-1] == 0 and len(x) == len(y) + 1, "terminal convention")
    require(all(isinstance(v, int) and 0 <= v <= k for v in x + y), "table values")
    require(d * x[0] == k - 1, "initial deficit")
    for j, load in enumerate(y):
        require(h * x[j] + load == k, "source star")
        require(h * load + x[j + 1] == k, "target star")


def check_depth():
    endpoints = cases = 0
    for d in range(3, 9):
        h = d - 1
        for m in range(1, 4):
            k = h ** (2 * m)
            x = [(k - h ** (2 * j)) // d for j in range(m + 1)]
            y = [(k + h ** (2 * j + 1)) // d for j in range(m)]
            check_endpoint(d, k, x, y)
            require(k % d == 1, "endpoint belongs to the initial multiples")
            endpoints += 1
            # Work backwards from b_m. At each step maximize Y_j-k and
            # then b_j subject to the two integer inequalities in §3.2.
            for count in range(k):
                deficit = count
                for _ in range(m):
                    surplus = deficit // h
                    deficit = surplus // h
                require(deficit == 0 and 0 <= surplus < h, "depth bound")
                cases += 1
            # At k-1 the surplus bound is h-1. Enumerate every possible
            # vector of nonnegative differences, including smaller totals.
            # A deficient source would retain h strictly positive entries.
            require(surplus == h - 1, "maximum surplus before endpoint")
            for total in range(surplus + 1):
                for differences in load_vectors(d, total):
                    require(sum(v > 0 for v in differences) < h, "retained entries")
    print(f"PASS {cases} subthreshold counts and {endpoints} endpoints, "
          "3 <= d <= 8, 1 <= m <= 3")


def check_mark(d, n, edge_residue, missing_residue):
    """For unit load, check every block containing the missing mark r(n)."""
    r = (n - 1) // 2 if n % 2 else 1 - n // 2
    demand = int((r - missing_residue) % d == 0)
    for start in range(r - d + 1, r + 1):
        old = sum((mark - edge_residue) % d == 0
                  for mark in range(start, start + d) if mark != r)
        require(old + demand == 1, "terminal residue")
    return demand


def check_routes():
    cases = 0
    for d in range(3, 11):
        for n in range(2, 14):
            for residue in (0, -1):
                demand = check_mark(d, n, residue, residue)
                if n == 4:
                    require(demand == -residue, "Figure 2 demand")
                identity = [1 - demand if j <= n else 1 for j in range(2 * n)]
                shift = [demand if j < n else 0 for j in range(2 * n)]
                for j in range(2 * n):
                    require(identity[j] + shift[j] + demand * (j == n) == 1, "cycle side 0")
                    require(identity[j] + shift[j-1] + demand * (j == 0) == 1, "cycle side 1")
                cases += 1
    print(f"PASS {cases} finite routes with residues 0 and -1, 3 <= d <= 10, 2 <= n <= 13")


def controls():
    # Flatten one negative coefficient. A single unit on it now escapes the test.
    reject("balanced load at a forbidden count", balanced, (2, 2, -2, 0), (0, 0, 0, 1), 1, 2)
    weights, groups, tagged = arm_data(4, 2)
    reject("port equation", check_ports, 2, 2, weights, tagged, (1, 0, 1, 0), (2, 2, 1, 2))
    reject("target masses", check_transfer, weights, tagged, 1, transfer(4, 2, groups, -1))
    crossed = transfer(4, 2, groups, 1)
    for i in (0, 1):
        crossed[i][i] -= Fraction(1, 100)
        crossed[i][1-i] += Fraction(1, 100)
    reject("common selected union", check_transfer, weights, tagged, 1, crossed)
    reject("variance identity", check_mixture, (-1, 1), (1, 2), 3, 1, 0)
    # If the shifted endpoint regions overlap, the identity may be strict.
    require(quantile_distance((-1, 1), (1, 1), 1, 0) == Fraction(3, 4), "short interval")
    reject("variance identity", check_mixture, (-1, 1), (1, 1), 1, 1, 0)
    reject("cross rule", check_cross, generated((2,), 6), generated((4,), 6), 2)
    # At d=3 and m=2 the endpoint is 16, with x=(5,4,0) and y=(6,8).
    reject("initial deficit", check_endpoint, 3, 16, [6, 4, 0], [6, 8])
    reject("target star", check_endpoint, 3, 16, [5, 3, 0], [6, 8])
    # Changing only one finite-mark test breaks the terminal sum in Figure 2.
    reject("terminal residue", check_mark, 3, 4, 0, -1)
    print("PASS 10 negative controls and the short-interval boundary example")


if __name__ == "__main__":
    check_arms()
    check_intervals()
    check_example()
    check_depth()
    check_routes()
    controls()
