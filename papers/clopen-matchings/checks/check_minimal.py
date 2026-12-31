"""Finite checks of the Cantor forest construction, games and copy counts."""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def require(test, message):
    if not test:
        raise AssertionError(message)


def expected_count(n, s, t):
    """Two ordered pairs of missing sets, with overlaps s and t.

    Fix the first pair (A,C). Count pairs (B,D) of overlap t with
    A meeting B and C meeting D, by inclusion-exclusion. In the last
    term i counts the elements of B in C when B misses A and D misses C.
    """
    per_set = comb(2, t) * comb(n - 2, 2 - t)
    both_miss = sum(comb(2 - s, i) * comb(n - 4 + s, 2 - i)
                    * comb(2 - i, t) * comb(n - 4 + i, 2 - t)
                    for i in range(3))
    return (comb(n, 2) - 2 * comb(n - 2, 2)) * per_set + both_miss


def check_colors():
    cases = errors = 0
    for n in range(4, 9):
        pairs = list(map(frozenset, combinations(range(n), 2)))
        for t in range(3):
            # All permutations of one pair of two-element sets of overlap t.
            orbit = {(frozenset(p[:2]), frozenset(p[2-t:4-t]))
                     for p in permutations(range(n))}
            require(orbit == {(b, d) for b, d in product(pairs, repeat=2)
                              if len(b & d) == t}, "missing permutation")
            for a, c in product(pairs, repeat=2):
                expected = expected_count(n, len(a & c), t)
                actual = sum(bool(a & b and c & d) for b, d in orbit)
                require(actual == expected > 0, "incompatible crossing requirements")
                errors += sum(bool(a & b) for b, d in orbit) != expected
                cases += 1
    require(errors > 0, "ignored second crossing was not detected")
    print(f"PASS {cases} incidence counts on 4..8 colors, "
          f"{errors} incorrect when the second constraint is dropped")


def check_odometer():
    def transitions(labels):
        return set(zip(labels, labels[1:] + labels[:1]))

    for n in range(1, 65):
        labels = [v for pair in product(range(n), repeat=2) for v in pair]
        size = 1 << (len(labels) - 1).bit_length()
        labels += [0] * (size - len(labels))
        required = set(product(range(n), repeat=2))
        require(transitions(labels) == required, "missing transition")
        if n > 1:
            broken = list(range(n)) + [n - 1] * (size - n)
            require(transitions(broken) != required, "missed absent transition 0 to 0")

        # Identify the two sections in each forest via their internal paths.
        # The second crossing at L(x) must land at the first crossing at x.
        first = [(3 * i + 1) % size for i in range(size)]
        second_inverse = {first[i - 1]: i for i in range(size)}
        returned = [second_inverse[y] for y in first]
        require(returned == list(range(1, size)) + [0], "wrong return map")
        if size > 2:
            wrong = {first[(i + 1) % size]: i for i in range(size)}
            require([wrong[y] for y in first] != returned, "missed inverse return")
    print("PASS 64 dyadic codings and returns, with transition and inverse controls")


def witness(word):
    """Complete partial permutations along the walk 0,1,...,len(word)."""
    points = set(range(len(word) + 1))
    maps = {abs(a): {} for a in word}
    for i, a in enumerate(word):
        u, v = (i, i + 1) if a > 0 else (i + 1, i)
        f = maps[abs(a)]
        require(u not in f and v not in f.values(), "not a partial permutation")
        f[u] = v
    for a, f in list(maps.items()):
        f.update(zip(sorted(points - f.keys()), sorted(points - set(f.values()))))
        require(set(f) == set(f.values()) == points, "not a permutation")
        maps[-a] = {v: u for u, v in f.items()}
    return maps


def check_walks():
    cases = errors = 0
    for generators, limit in ((1, 6), (2, 6), (3, 5)):
        alphabet = [sign * i for i in range(1, generators + 1) for sign in (1, -1)]
        for length in range(1, limit + 1):
            count = 0
            for word in product(alphabet, repeat=length):
                if any(a == -b for a, b in zip(word, word[1:])):
                    continue
                maps = witness(word)
                # Left multiplication in traversal order gives g_last ... g_first.
                forward = backward = tuple(range(length + 1))
                for letter in word:
                    forward = tuple(maps[letter][i] for i in forward)
                    backward = tuple(backward[maps[letter][i]] for i in range(length + 1))
                require(forward[0] == length, "walk did not reach its endpoint")
                errors += backward[0] != length
                count += 1
            require(count == 2 * generators * (2 * generators - 1)**(length - 1),
                    "wrong reduced word count")
            cases += count
    require(errors > 0, "reversed multiplication was not detected")
    print(f"PASS {cases} reduced walks, {errors} incorrect endpoints in reverse order")


def check_threshold():
    cases = pairs = errors = 0
    for d in range(3, 6):
        colors = range(d + 1)
        stars = list(combinations(colors, d - 1))
        for n in range(6):
            # At B the largest d-1 entries give the tightest constraint.
            lists = [v for v in product(range(n + 1), repeat=d + 1)
                     if sum(sorted(v)[2:]) <= n]
            best = 0
            for a in lists:
                # Fix the negative color t and minimize over all positive stars.
                least = [min(sum(a[c] for c in s) for s in stars if t not in s)
                         for t in colors]
                for b in lists:
                    best = max(best, min(least[t] + b[t] for t in colors))
            q, r = divmod(n, d - 1)
            require(best == d * q + max(0, r - 1), f"wrong maximum at {d=}, {n=}")
            require((best != n + q) == (r != 0), "unexpected correction")
            errors += best != n + q
            pairs += len(lists)**2
            cases += 1
    require(errors > 0, "omitted remainder correction was not detected")
    print(f"PASS {cases} thresholds on {pairs} ordered list pairs, "
          f"{errors} incorrect without the remainder correction")


def check_injections():
    cases = omissions = marks = overflow = forced = 0
    for h in range(2, 11):
        d, colors = h + 1, range(1, h + 3)
        for j in range(1, 32, 2):
            previous = 1 + d * sum(h**i for i in range(j - 1))
            ball = 1 + d * (h**j - 1) // (h - 1)
            require(2 * previous <= ball, "insufficient odd distance marks")
            marks += 1
            if h == 2 and j > 1:
                require(3 * previous > ball, "missed oversized mark alphabet")

        # Separation lets each A number its unique protected edge zero.
        for wanted in range(h + 1):
            rows = [[int(i != (0 if a < wanted else 1)) for i in range(d)]
                    for a in range(h)]
            require(all(sum(row) == h for row in rows), "wrong omission at A")
            require(sum(row[0] for row in rows) + wanted == h, "wrong load at B")
            omissions += 1
        conflicting = [int(i not in (0, 1)) for i in range(d)]
        require(sum(conflicting) < h, "missed conflicting omissions")

        for r in range(2, h):
            k = h + r
            arrivals = {c: set() for c in colors}
            for missing, edge in permutations(colors, 2):
                available = [c for c in range(1, r + 1) if c != missing]
                avoiding = [c for c in available if c != edge]
                if missing >= h:
                    require(len(avoiding) >= r - 1, "reserved B cannot start empty")
                forced += len(avoiding) < r - 1
                for extra in combinations(available, r - 1):
                    require(d + len(extra) == k and missing not in extra, "wrong initial A load")
                    arrivals[edge].add(edge in extra)
                    if edge not in extra:
                        shifted = (edge,) + extra[1:]
                        require(len(shifted) == len(set(shifted)) == k - d
                                and set(shifted) - set(extra) == {edge},
                                "shift failed to preserve A load")

            # Only the incoming bit at each edge matters. The all-zero
            # pattern also tests every prescribed load at a reserved B.
            for star in combinations(colors, h):
                require(all(False in arrivals[c] for c in star), "missing zero pattern")
                for initial in product(*(arrivals[c] for c in star)):
                    t = sum(initial)
                    require(h + t <= k, "initial B overflow")
                    free = [i for i, sent in enumerate(initial) if not sent]
                    for goal in (range(r + 1) if t == 0 else (r,)):
                        final = list(initial)
                        for i in free[:goal - t]:
                            final[i] = True
                        require(sum(final) == goal, "wrong protected B load")
                        cases += 1
                    overflow += h + t + len(free[:r]) > k
    require(forced > 0, "missed forced arrivals without the reserved color condition")
    require(overflow > 0, "missed overflows when ignoring initial arrivals")
    print(f"PASS {cases} B load adjustments, {omissions} omission counts, "
          f"{marks} odd radii, {overflow} overflows when ignoring initial arrivals")


def feasible_stars(h, k, ignore_links=False):
    """Eliminate b, e, u, v monotonically from the six inequalities in Section 8."""
    colors = range(h + 2)

    def extremes(values, select):
        total = sum(values)
        return [total - values[i] - select(values[:i] + values[i+1:]) for i in colors]

    def lower(values):
        return extremes(values, max)

    def upper(values):
        return extremes(values, min)

    # By color symmetry sort a, but keep every ordering of c relative to it.
    for a in combinations_with_replacement(range(k + 1), h + 2):
        demand = upper(a)
        if max(demand) > k:
            continue
        # Choose b as small as possible, then u and v as large as possible.
        b = [max(0, k - x) for x in lower(a)]
        need = upper(b)
        if max(need) > k:
            continue
        if ignore_links:
            return True
        # The two link constraints now require lower(c) >= need
        # and lower(e) >= demand, both coordinate by coordinate.
        for c in product(range(k + 1), repeat=h + 2):
            if sum(c) > k + 2 * (k // h):
                continue  # the two smallest entries are at most floor(k/h)
            if any(x < y for x, y in zip(lower(c), need)):
                continue
            e = [k - x for x in upper(c)]  # largest possible e
            if min(e) >= 0 and all(x >= y for x, y in zip(lower(e), demand)):
                return True
    return False


def check_full_space():
    cases = errors = 0
    for h in range(2, 5):
        for k in range(1, 2 * h + 1):
            expected = k in (h, h + 1, 2 * h)
            require(feasible_stars(h, k) == expected, f"wrong full space at {h=}, {k=}")
            errors += feasible_stars(h, k, ignore_links=True) != expected
            cases += 1
    require(errors == 3, "missing link constraints did not expose all three gaps")
    print(f"PASS {cases} full-space decisions, {errors} incorrect without link constraints")

    slots = short = 0
    for h in range(4, 11):
        colors = range(h + 2)
        for q in range(2, h - 1):
            for r in range(q + 1, h):
                k = h * q + r
                for s in combinations(colors, h):
                    positive = sum(q + (i < r) for i in s)
                    require(positive + q >= k and positive <= k, "wrong positive slots")
                    require(h * q + r == k and h * q + q + 1 <= k, "wrong other slots")
                    short += positive + q - 1 < k
                    slots += 1
    require(0 < short < slots, "deleting one source slot was not detected")
    print(f"PASS {slots} positive edge sets with r > q >= 2, {short} short after one slot is lost")


def check_path_states():
    states = ["AP", "AN", "PA", "PN", "NA", "NP"]

    def determinant_plus_identity(matrix):
        result = 0
        for p in permutations(range(6)):
            term = (-1)**sum(i > j for i, j in combinations(p, 2))
            for i, j in enumerate(p):
                term *= matrix[i][j] + (i == j)
            result += term
        return result

    for h in range(2, 21):
        stars = {"A": "P"*h + "N", "P": "A"*h + "N", "N": "A"*h + "P"}
        rows = []
        for vertex, parent in states:
            children = stars[vertex].replace(parent, "", 1)
            rows.append([children.count(child) if target == vertex else 0
                         for child, target in states])
        expected = 2 * h * (h + 1)
        require(determinant_plus_identity(rows) == expected, "wrong determinant")
        # From rows 2,6,3 of M-I derive (h-1)(z_1+(h+1)z_3)=0.
        coefficients = [0, h, 1, 0, 0, 1]
        combination = [sum(coefficients[i] * (rows[i][j] - (i == j))
                           for i in range(6)) for j in range(6)]
        require(combination == [h-1, 0, h*h-1, 0, 0, 0], "wrong difference")
        rows[0][2] += 1
        require(determinant_plus_identity(rows) != expected, "counted parent twice")
    print("PASS 19 path matrices and difference identities, with extra-parent controls")


def main():
    check_colors()
    check_odometer()
    check_walks()
    check_threshold()
    check_injections()
    check_full_space()
    check_path_states()


if __name__ == "__main__":
    main()
