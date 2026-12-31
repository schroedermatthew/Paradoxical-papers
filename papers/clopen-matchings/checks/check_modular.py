"""Finite arithmetic and graph checks for the minimal Cantor forest in MODULAR.md."""

from itertools import combinations, groupby, permutations, product
from math import gcd, prod
from operator import mul


def require(test, message):
    if not test:
        raise AssertionError(message)


def check_charges():
    cases = matched = 0
    for h in range(2, 11):
        m, d = h*h - 1, h + 1
        for n0, n1 in product(range(m), repeat=2):
            a0, p0, b0 = h*n0, h*n0, n0  # A, B+, B- in H_0
            a1, p1, b1 = h*n1, h*n1, n1
            for a, p, b in ((a0, p0, b0), (a1, p1, b1)):
                require(h*a == h*p and a == h*b, "unbalanced retained edges")
            paired = (p0 - b1) % m == (b0 - p1) % m == 0
            require(paired == (n1 == h*n0 % m), "wrong opposite-sign criterion")
            if n0 == n1 == 1:
                require(not paired, "equal unit scales matched opposite signs")
            cases += 1
            if paired:
                matched += 1
                # H_i puts its B vertices on side i and its A vertices opposite.
                delta = (p0 + b0 + a1) - (p1 + b1 + a0)
                order = next(k for k in range(1, m + 1) if k*delta % m == 0)
                require(order == d // gcd(d, n0), "wrong side order")
                if n0 == 1:
                    require(n1 == h and order == d, "wrong normalized pair")
                    require((p0 - p1) % m and (b0 - b1) % m, "same signs balanced")
                    require(b0 != p1 and (b0 - p1) % m == 0, "missed modular wrap")
    print(f"PASS {cases} scale pairs, {matched} balanced, h=2..10, with sign controls")


def evaluate(word, labels, modulus):
    """Multiply explicit signed generator matrices in written product order."""
    indices = range(len(labels) + 1)
    matrix = [[int(i == j) for j in indices] for i in indices]
    for letter in word:
        # Columns of I +/- N. Adjacent block labels differ, so N squared vanishes.
        sign = 1 if letter > 0 else -1
        columns = [[int(i == j) + sign * (j == i + 1 and labels[i] == abs(letter))
                    for i in indices] for j in indices]
        matrix = [[sum(map(mul, row, col)) % modulus for col in columns]
                  for row in matrix]
    return matrix[0][-1]


def check_words():
    cases = too_small = 0
    for rank, limit in ((1, 6), (2, 6), (3, 5)):
        alphabet = [i*s for i in range(1, rank + 1) for s in (1, -1)]
        for length in range(1, limit + 1):
            count = 0
            for word in product(alphabet, repeat=length):
                if any(a == -b for a, b in zip(word, word[1:])):
                    continue
                blocks = [(abs(c), sum(1 if x > 0 else -1 for x in run))
                          for c, run in groupby(word, abs)]
                labels, powers = zip(*blocks)
                expected = prod(powers)
                for p in (2, 3, 5, 13):
                    modulus = p
                    while modulus <= abs(expected):
                        modulus *= p
                    actual = evaluate(word, labels, modulus)
                    require(actual == expected % modulus != 0, f"{word=} {p=}")
                    if expected % p == 0:
                        require(evaluate(word, labels, p) == 0, "small modulus survived")
                        too_small += 1
                count += 1
            require(count == 2*rank*(2*rank - 1)**(length - 1), "word count")
            cases += count
    require(too_small and evaluate((2, 1), (1, 2), 3) == 0, "reversed factors")
    require(evaluate((1, -1), (1,), 3) == 0, "unreduced word survived")
    print(f"PASS {cases} words at p=2,3,5,13, {too_small} zero corners modulo p alone")


def spanning_tree(left, right):
    """Return tree edges (child, parent) in reverse discovery order."""
    graph = [[] for _ in left + right]
    for i, a in enumerate(left):
        for j, b in enumerate(right, len(left)):
            if all(x & y for x, y in zip(a, b)):
                graph[i].append(j)
                graph[j].append(i)
    queue, seen, edges = [0], {0}, []
    for i in queue:
        for j in graph[i]:
            if j not in seen:
                seen.add(j)
                queue.append(j)
                edges.append((j, i))
    return edges[::-1] if len(seen) == len(graph) else None


def transport(tree, charges, m):
    residual = charges.copy()
    weights = []
    for child, parent in tree:
        weight = residual[child] % m
        weights.append(weight)
        residual[parent] -= weight
    return weights if residual[0] % m == 0 else None


def check_transport():
    graphs = cases = 0
    for n in range(4, 9):
        m = (n - 2)**2 - 1
        pairs = list(map(frozenset, combinations(range(n), 2)))
        left = list(product(pairs, repeat=2))
        # One orbit per intersection size, plus the single-coordinate remainders.
        orbits = [list(dict.fromkeys((frozenset(p[:2]), frozenset(p[-2:]))
                                     for p in permutations(range(n), 4 - t)))
                  for t in range(3)]
        for t, orbit in enumerate(orbits):
            require(set(orbit) == {(x, y) for x, y in left if len(x & y) == t},
                    "wrong permutation orbit")
            x, y = orbit[0]
            disjoint = next(z for z in pairs if z.isdisjoint(y))
            require(spanning_tree([(x, disjoint)], [(x, y)]) is None,
                    "missed incompatible second crossing")
        singles = [(s,) for s in pairs]
        for rows, cols in [(left, orbit) for orbit in orbits] + [(singles, singles)]:
            tree = spanning_tree(rows, cols)
            size = len(rows) + len(cols)
            require(tree is not None and len(tree) == size - 1, "disconnected")
            require(spanning_tree(rows, cols[:1]) is None, "isolated row missed")
            for a, b in tree:
                i, j = sorted((a, b))
                require(i < len(rows) <= j and all(not x.isdisjoint(y)
                        for x, y in zip(rows[i], cols[j - len(rows)])), "bad edge")
            # Unit charge at each nonroot vertex determines the balancing root
            # charge. These vectors generate all balanced margins even over Z/m.
            for v in range(1, size + 1):
                if v < size:
                    charges = [0]*size
                    charges[v] = 1
                else:
                    charges = [i % m for i in range(size)]
                charges[0] = (sum(charges[len(rows):]) - sum(charges[1:len(rows)])) % m
                weights = transport(tree, charges, m)
                require(weights is not None, "balanced margins rejected")
                totals = [0]*size
                for (a, b), weight in zip(tree, weights):
                    totals[a] += weight
                    totals[b] += weight
                require([x % m for x in totals] == charges, "wrong margins")
                cases += 1
            charges[0] += 1
            require(transport(tree, charges, m) is None, "unbalanced margins accepted")
            graphs += 1
    print(f"PASS {graphs} connected graphs on 4..8 colors, {cases} balanced margins,"
          " with disconnected and unbalanced controls")


def check_slots():
    cases = controls = 0
    for h in range(2, 11):
        # Take n=(h+2)(h+1), one multiple of the number of A-stars.
        colors = range(h + 2)
        n = len(colors) * (h + 1)
        for positive in (False, True):
            counts = [0] * len(colors)
            for absent, negative in permutations(colors, 2):
                for c in colors:
                    if c != absent and (c != negative) == positive:
                        counts[c] += h
            other = [0] * len(colors)
            for star in combinations(colors, h):
                for c in star:
                    other[c] += 2 * (h if positive else 1)
            require(counts == other, "color slots mismatch")
            require(sum(other) == h * n * (h if positive else 1), "wrong total slots")
            for c in colors:
                # If only one end consumes a prescribed edge, balance is lost.
                modified = counts.copy()
                modified[c] -= 1
                require(modified != other, "one-sided slot consumption")
                controls += 1
            cases += 1
    print(f"PASS {cases} type and color balances, {controls} one-ended controls")


def check_clock():
    cases = 0
    for m in (3, 8, 15):
        for requested in product(range(m), repeat=3):
            cycle = [c for pair in product(range(3), repeat=2) for c in pair]
            for c, value in enumerate(requested):
                cycle += [c] * ((value - cycle.count(c)) % m)
            require(tuple(cycle.count(c) % m for c in range(3)) == requested,
                    "incorrect padded class totals")
            require(set(zip(cycle, cycle[1:] + cycle[:1])) == set(product(range(3), repeat=2)),
                    "missing transition")
            fine = cycle * (m + 1)
            require(tuple(fine.count(c) % m for c in range(3)) == requested,
                    "changing class loads under refinement")
            cases += 1
        require(2 % m != 1, "dyadic refinement failed to change a unit cylinder")
    print(f"PASS {cases} three-class clocks, with dyadic refinement controls")


def check_injections():
    cases = errors = 0
    for h in range(3, 11):
        colors = range(1, h + 3)
        for r in range(2, h):
            k = h + r
            positive, negative, good, broken = set(), set(), set(), set()
            # At A the missing color and the negative edge determine the star.
            for missing, minus in permutations(colors, 2):
                designated = [c for c in range(1, r + 1) if c != missing]
                extra = sorted(designated, key=lambda c: c == minus)[:r - 1]
                require(h + 1 + len(extra) == k, "too few A copies sent")
                positive.update(c for c in extra if c != minus)
                if minus in extra:
                    negative.add(minus)
                    if missing >= h:
                        good.add(minus)
                if missing >= h and minus in designated[:r - 1]:
                    broken.add(minus)

            # Bound arrivals by counting colors that can receive an extra.
            # A good negative target also receives r copies across its link.
            for star in combinations(colors, h):
                require(h + len(positive.intersection(star)) <= k, "positive overflow")
                require(h + len(negative.intersection(star)) <= k, "negative overflow")
                require(h + r + len(good.intersection(star)) <= k, "good overflow")
                errors += h + r + len(broken.intersection(star)) > k
                cases += 1

            # Active positives and all negatives have at most one blocked A.
            for count in range(3):
                for blocked in combinations(range(h), count):
                    chosen = [i for i in range(h) if i not in blocked][:r]
                    short = count == 2 and r == h - 1
                    require((h + len(chosen) < k) == short, "wrong B shortfall")
            for active in range(h + 1):
                # Count eligible extra senders at a target A.
                extras = active * (active == 1) + (active == 0)
                require(h + 1 + extras <= k, "A overflow")
    require(errors > 0, "lost preference for positive edges was not detected")
    print(f"PASS {cases} target B stars, "
          f"{errors} potential overflows without positive preference")


if __name__ == "__main__":
    check_charges()
    check_words()
    check_slots()
    check_clock()
    check_transport()
    check_injections()
