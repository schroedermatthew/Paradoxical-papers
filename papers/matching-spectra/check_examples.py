"""Exact finite checks for Paper 2. Standard library only.

The tests cover finite instances of the slot, permutation, frequency,
mixing and cone calculations. They do not establish the infinite constructions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def attainable(gens, end):
    seen = {0}
    for n in range(1, end + 1):
        if any(n - g in seen for g in gens):
            seen.add(n)
    return seen


def examples():
    m = attainable((3, 7), 60)
    s = attainable((3, 5, 7), 60)
    check(s - m == {5, 8, 11}, "Figure 1")
    check(set(range(61)) - s == {1, 2, 4}, "Figure 1 omissions")
    check(attainable((4, 6), 24) == {0} | set(range(4, 25, 2)), "word comparison")
    check(attainable((4, 2), 24) == set(range(0, 25, 2)), "Corollary 5")
    check(4 not in attainable((3, 5, 7), 6), "failed count included")


def check_extensions():
    """Check reciprocity with the same list and the comparison of two colors."""
    tested = 0
    for d, total in [(3, (2, 1)), (4, (1, 2)), (5, (1, 1, 2))]:
        colors = set(range(1, d + 2))
        zero = tuple(0 for _ in total)

        def legal(row, terminal):
            size = d - int(terminal)
            seen = {c for c, _ in row}
            if len(row) != size or len(seen) != size or not seen <= colors:
                return False
            sums = tuple(map(sum, zip(*(value for _, value in row))))
            return all(x <= y for x, y in zip(sums, total)) if terminal else sums == total

        for v in product(*(range(a+1) for a in total)):
            other = tuple(t-x for t, x in zip(total, v))
            for a, b in permutations(sorted(colors), 2):
                common = sorted(colors - {a, b})
                tail = list(zip(common, [other] + [zero] * (d-2)))
                full = [(a, v)] + tail
                terminal = [(a, v)] + [(c, zero) for c in common[:-1]]
                check(legal(full, False) and legal([(b, v)] + tail, False), "color comparison")
                check(legal(terminal, True), "terminal extension")
                # Both endpoints keep the same row. The pivot points forward
                # at intermediate levels and is discarded at the last.
                for j, edge in enumerate(full):
                    for pivot in range(d):
                        backward = full[:pivot] + full[pivot + 1:]
                        check((edge == full[pivot]) == (j == pivot), "wrong forward position")
                        check((edge in backward) == (j != pivot), "wrong backward position")
                        check(legal(backward, True), "illegal terminal after deletion")
                        sums = tuple(map(sum, zip(*(value for _, value in backward))))
                        deficit = tuple(t - x for t, x in zip(total, sums))
                        missing = colors - {c for c, _ in backward}
                        check(len(missing) == 2, "wrong number of missing colors")
                        for c in missing:
                            check(legal(backward + [(c, deficit)], False),
                                  "deficit did not restore a full list")
                check(not legal(full, True), "terminal accepted d edges")
                check(not legal(terminal + [(a, other)], False), "repeated color")
                tested += 1
    print(tested, "ordered color comparisons, reciprocal stars and terminal extensions")


def slots(lists, m, corrupt=False):
    d = len(lists[0])
    h = d - 1
    last = 2*m
    mass = [h**last] + [d*h**(last-i) for i in range(1, last + 1)]
    if corrupt:
        mass[last] += 1
    check(sum(mass[::2]) - sum(mass[1::2]) == 1 or corrupt, "side difference")
    tests = 0
    for level in range(last):
        forward = Counter(e for row in lists for e in (row if level == 0 else row[-1:]))
        back = Counter(e for row in lists for e in row[:-1])
        for e in set(forward) | set(back):
            if not forward[e] or not back[e]:
                return False, tests
            # Compare the mass of one fixed pair of endpoint lists and slots.
            a = Fraction(mass[level], len(lists)*back[e])
            b = Fraction(mass[level+1], len(lists)*forward[e])
            if a != b:
                return False, tests
            tests += 1
    return True, tests


def check_slots():
    """Legacy regression for averaging over ordered lists with a fixed last slot."""
    cases = total = 0
    for d, target in [(3, (2, 1)), (4, (1, 2))]:
        box = list(product(*(range(i+1) for i in target)))
        lists = [tuple(zip(colors, row)) for row in product(box, repeat=d)
                 if tuple(map(sum, zip(*row))) == target
                 for colors in permutations(range(1, d+2), d)]
        for m in (1, 2, 3):
            good, n = slots(lists, m)
            check(good, "reciprocal masses")
            total += n
            check(not slots(lists, m, True)[0], "changed terminal mass passed")
            check(not slots([lists[0]], m)[0], "asymmetric single list passed")
            cases += 1
        # Repeat for each last block, fixing the first block on color 1.
        for z in product(range(3), repeat=d):
            if sum(z) != 2:
                continue
            rows = list(permutations([(i+1, (int(i == 0), v)) for i, v in enumerate(z)]))
            good, n = slots(rows, 2)
            check(good, "coordinate law")
            total += n
            actual = Counter(row[-1][1][-1] for row in rows)
            check({v: Fraction(d*a, factorial(d)) for v, a in actual.items()} == Counter(z),
                  "terminal charge")
            cases += 1
    print(cases, "legacy list and depth cases,", total, "reciprocal masses")


def check_pivot_slots():
    """One fixed ordered list. Each positive level uses every pivot position."""
    cases = 0
    for d, m in product(range(3, 6), range(1, 4)):
        h, last = d - 1, 2*m
        for deficits in combinations_with_replacement(range(3), d):
            if sum(deficits) != 2:
                continue
            row = list(enumerate(deficits))
            mass = [h**last]
            forward = Counter({edge: mass[0] for edge in row})
            discarded = Counter()
            for level in range(1, last+1):
                copies = h**(last-level)
                mass.append(d*copies)
                back, out = Counter(), Counter()
                for pivot in range(d):
                    for slot, edge in enumerate(row):
                        if slot != pivot:
                            back[edge] += copies
                        elif level == last:
                            discarded[edge[1]] += copies
                        else:
                            out[edge] += copies
                check(forward == back, ("unpaired incidence", row, level))
                back[row[0]] -= 1
                check(forward != back, "missing reciprocal slot passed")
                forward = out
            check(not forward and discarded == Counter(deficits), "discarded multiplicities")
            check(sum(mass[::2]) - sum(mass[1::2]) == 1, "fixed-list side difference")
            cases += 1
    print(cases, "fixed-list pivot balances and terminal multiplicities")


def word_ball(d, radius):
    """Reduced words in d involutions, with left steps truncated at the boundary."""
    words = [()]
    for length in range(1, radius + 1):
        words.extend(w for w in product(range(d), repeat=length)
                     if all(a != b for a, b in zip(w, w[1:])))
    index = {w: i for i, w in enumerate(words)}

    def step(a, w):
        v = w[1:] if w[:1] == (a,) else (a,) + w
        return index.get(v, index[w])

    return words, [tuple(step(a, w) for w in words) for a in range(d)]


def compose(p, q):
    return tuple(p[i] for i in q)


def separates(words, steps):
    identity = tuple(range(len(words)))
    if not all(compose(p, p) == identity for p in steps):
        return False
    for target, w in enumerate(words):
        x = 0
        for a in reversed(w):
            x = steps[a][x]
        if x != target:
            return False
    return True


def check_word_balls():
    tests = 0
    for d, radius in product(range(2, 6), range(1, 5)):
        words, steps = word_ball(d, radius)
        count = d * sum((d-1)**j for j in range(radius))
        check(len(words) == count + 1, "wrong distance palette")
        check(separates(words, steps), ("word indistinguishable from identity", d, radius))
        check(not separates(words, [steps[1]] + steps[1:]), "identified two generators")
        tests += count
    # Color two small finite permutation groups, keeping two prescribed colors.
    for d, radius in [(3, 1), (2, 2)]:
        words, steps = word_ball(d, radius)
        group = list(permutations(range(len(words))))
        moves = []
        for w in words[1:]:
            p = group[0]
            for a in reversed(w):
                p = compose(steps[a], p)
            moves.append(p)
        near = {x: {compose(p, x) for p in moves} for x in group}
        check(all(x not in near[x] and len(near[x]) == len(moves) for x in group),
              "short reduced return on a permutation fiber")
        marks = {group[0]: 0, moves[0]: 1}
        for x in group:
            if x not in marks:
                used = {marks[y] for y in near[x] if y in marks}
                marks[x] = next(i for i in range(len(words)) if i not in used)

        def proper():
            return all(marks[x] != marks[y] for x in group for y in near[x])

        check(proper() and marks[group[0]] == 0 and marks[moves[0]] == 1, "distance marks")
        marks[moves[0]] = 0
        check(not proper(), "conflicting prescribed marks passed")
    print(tests, "nonempty reduced words on finite balls and 2 finite distance colorings")


def check_frequencies():
    """All events of Sym(3) x Sym(2), including a noncommutative factor."""
    group = list(product(permutations(range(3)), permutations(range(2))))
    identity = group[0]
    sections = [{x[:n] + identity[n:] for x in group} for n in range(3)]

    def average(U, sample):
        return Fraction(sum(x in U for x in sample), len(sample))

    mu = {}
    for size in range(len(group)+1):
        for subset in combinations(group, size):
            U = frozenset(subset)
            for n, reps in enumerate(sections):
                if all((x in U) == (x[:n] + identity[n:] in U) for x in group):
                    value = average(U, reps)
                    check(mu.setdefault(U, value) == value, "inconsistent finite projections")
            check(mu[U] == Fraction(size, len(group)), "incorrect prefix frequency")
    cuts = [frozenset(x for x in group if test(*x)) for test in
            (lambda p, q: p[0] == 0, lambda p, q: q[0] == 1, lambda p, q: p[0] == q[0])]
    for U, value in mu.items():
        for cut in cuts:
            check(mu[U & cut] + mu[U - cut] == value, "split on distinct prefixes")
    for a in group:
        left = {x: tuple(map(compose, a, x)) for x in group}
        right = {x: tuple(map(compose, x, a)) for x in group}
        for U, value in mu.items():
            for move in (left, right):
                check(mu[frozenset(x for x in group if move[x] in U)] == value,
                      "translation changed frequency")
    unit = frozenset([identity])
    check(average(cuts[1], sections[1]) != mu[cuts[1]], "insufficient prefix passed")
    check(average(unit, group[:-1] + [identity]) != mu[unit], "biased sample passed")
    print(len(mu), "events checked for prefix consistency, splits and both translations")


def check_rational_mixing():
    """Fix clopen values in turn on three two-point orbits of an involution."""
    points = range(6)
    tests = [U for size in range(7) for U in combinations(points, size)]
    # First hit values 1, 1/2 and 0 so that all three comparison cases occur.
    tests.insert(0, tests.pop(tests.index((0, 1, 2))))
    witnesses = [tuple(Fraction(int(x//2 == i), 2) for x in points) for i in range(3)]
    # This fourth witness needs unequal coefficients to reach the first target.
    witnesses.append(tuple((u+v)/2 for u, v in zip(witnesses[1], witnesses[2])))
    fixed = {}

    def mass(p, U):
        return sum((p[x] for x in U), Fraction())

    def valid(p, old):
        return (sum(p) == 1 and all(p[x] == p[x ^ 1] >= 0 for x in points)
                and all(p[x] > 0 for x in points if old[x] > 0)
                and all(mass(p, U) == c for U, c in fixed.items()))

    for U in tests:
        lo, *_, hi = sorted(witnesses, key=lambda p: mass(p, U))
        target = (mass(lo, U) + mass(hi, U)) / 2
        fixed[U] = target
        updated = []
        for p in witnesses:
            x = mass(p, U)
            q = lo if x > target else hi if x < target else p
            y = mass(q, U)
            a = (target - y) / (x - y) if x != target else Fraction(1, 2)
            check(0 < a < 1, "endpoint mixing")
            mix = tuple(a*u + (1-a)*v for u, v in zip(p, q))
            check(valid(mix, p), "lost an earlier value, invariance or support")
            updated.append(mix)
        if len(fixed) == 1:
            check(not valid(witnesses[1], hi), "zero weight erased the positive witness")
            check(updated[-1][0] == Fraction(1, 6), "incorrect unequal mixing weights")
        witnesses = updated
    check(len(set(witnesses)) == 1 and min(witnesses[0]) > 0, "incomplete support")
    check(not valid((Fraction(1, 6),)*6, witnesses[0]), "earlier fixed value changed")
    print(len(tests), "successive rational restrictions preserving support and invariance")


def test_pruning():
    """Legacy regression for the leaf-deletion argument of the preceding edition."""
    # Root 0. Every row records the parent of each nonroot vertex in order.
    # Cases are a path, a Y, and a tree with two branching points.
    cases = 0
    for parents in [(0, 1, 2, 3), (0, 0, 1, 1), (0, 0, 1, 1, 2)]:
        n = len(parents)+1
        dist = [[0 if a == b else n for b in range(n)] for a in range(n)]
        for i, parent in enumerate(parents, 1):
            dist[i][parent] = dist[parent][i] = 1
        for k, a, b in product(range(n), repeat=3):
            dist[a][b] = min(dist[a][b], dist[a][k]+dist[k][b])
        for j, palette in [(1, 4), (2, 10)]:
            for center in range(n):
                order = sorted(range(n), key=lambda x: (dist[center][x], x))
                # Enumerate all legal colorings recursively, with the deepest vertex last.
                previous = [tuple(k for k in range(i) if dist[order[i]][order[k]] <= j)
                            for i in range(n)]
                def extend(row):
                    if len(row) == n:
                        yield row
                        return
                    used = {row[k] for k in previous[len(row)]}
                    for c in range(palette):
                        if c not in used:
                            yield from extend(row + (c,))
                counts = Counter(extend(()))
                for i in reversed(range(n)):
                    smaller = Counter()
                    for row, mult in counts.items():
                        smaller[row[:-1]] += mult
                    expected = palette - len(previous[i])
                    check(len(smaller)*expected == len(counts), "incorrect extension count")
                    check(set(smaller.values()) == {expected*next(iter(counts.values()))},
                          "nonuniform restriction")
                    counts = smaller
                    cases += 1
    # Deleting the middle of a 3-vertex path instead of a leaf leaves either
    # two or three choices, depending on whether its endpoints agree.
    check({4-len(set(pair)) for pair in product(range(4), repeat=2)} == {2, 3},
          "wrong deletion order went undetected")
    print(cases, "legacy leaf-deletion checks")


def check_avoidance():
    """Enumerate forbidden positions up to reordering the rows."""
    def has_permutation(rows):
        return any(all(j not in row for row, j in zip(rows, perm))
                   for perm in permutations(range(len(rows))))

    cases = 0
    for n in range(1, 6):
        # The largest s with n > 2s also covers every smaller bound.
        s = (n - 1) // 2
        choices = [row for size in range(s + 1) for row in combinations(range(n), size)]
        for rows in combinations_with_replacement(choices, n):
            if any(sum(j in row for row in rows) > s for j in range(n)):
                continue
            check(has_permutation(rows), ("no permitted permutation", rows))
            cases += 1
    check(not has_permutation(((0,), (0,), (0,))), "ignored column constraint")
    check(not has_permutation(((0, 1), (0, 1), ())), "two rows have only one neighbor")
    print(cases, "forbidden matrices up to row permutation for sizes 1 through 5")


def cone_value(t, coordinates):
    """None represents the absorbing value p."""
    return None if max(coordinates) >= t else tuple(coordinates)


def check_small_cones():
    for d in (4, 5):
        cone = list(product(range(2), repeat=d)) + [None]

        def add(x, y):
            if x is None or y is None:
                return None
            return cone_value(2, [a + b for a, b in zip(x, y)])

        u = (1,) * d
        check(add(u, u) is None and all(add(None, c) != u for c in cone), "obstruction")
        for x, y, z in product(cone, repeat=3):
            check(add(add(x, y), z) == add(x, add(y, z)), ("associativity", x, y, z))
    print("All associativity triples at t = 2 in degrees 4 and 5")


def block_values_agree(t, blocks):
    # A triple (a, b, z) means a A_j maps onto b B_j plus Y (z=1) or Z (z=2).
    for j, (a, b, _) in enumerate(blocks):
        source = [0] * len(blocks)
        target = [1] * len(blocks)
        source[j] += a
        target[j] += b
        if cone_value(t, source) is not None or cone_value(t, target) is not None:
            return False
    return True


def valid_loads(k, blocks, identity, loads, other_maps=()):
    """Count incidences on every piece of X, Y and Z."""
    d = len(blocks)
    if len(identity) != d or len(loads) != d or min(identity + loads) < 0:
        return False
    totals = [identity.copy(), identity.copy(), [0] * d]
    for target in other_maps:  # Each of these whole-sheet maps carries unit load.
        for j in range(d):
            totals[0][j] += 1
            totals[target][j] += 1
    for j, ((a, b, target), load) in enumerate(zip(blocks, loads)):
        totals[0][j] += a * load
        totals[1][j] += b * load
        for i in range(d):
            totals[target][i] += load
    return all(row == [k] * d for row in totals)


def check_thresholds():
    cases = 0
    for d in range(4, 25):
        for t in range(2, d + 1):
            for variant in (False, True):
                if d < max(t + 2 + int(variant), 2 * t - 1):
                    continue
                # The return and d-2-t further maps supplement the first identity.
                others = [1] * (d - 1 - t)
                blocks = [(t, t, 2)] * d
                if variant:
                    others[-1] = 2
                    blocks[-1] = (t, t, 1)
                check(block_values_agree(t, blocks), ("slot values", d, t, variant))
                units = [1] * d
                check(valid_loads(d, blocks, units, units, others), ("degree", d, t, variant))
                # Only the extra experiments with a redirected last block
                # and t > 2 can need the degree witness at the top endpoint.
                redirected_endpoint = variant and d == 2 * t - 1
                witnesses = {d} if redirected_endpoint else set()
                for k in range(t, 2 * t - int(redirected_endpoint)):
                    identity = [k - t] * k + [k] * (d - k)
                    loads = [1] * k + [0] * (d - k)
                    check(valid_loads(k, blocks, identity, loads), ("loads", d, t, variant, k))
                    witnesses.add(k)
                edges = attainable(witnesses, 500)
                allowed = {k for k in range(501)
                           if cone_value(t, [k] * d) == cone_value(t, [2 * k] * d)}
                check(edges == allowed == {0} | set(range(t, 501)), ("threshold", d, t, variant))
                cases += 1
    print(cases, "block constructions through degree 24, thresholds through 500 copies")


def check_block_controls():
    # At t=3 and d=5 the band ends at the degree. No return edge is loaded.
    standard = [(3, 3, 2)] * 5
    check(valid_loads(5, standard, [2] * 5, [1] * 5), "degree endpoint")
    check(not valid_loads(5, standard, [2] * 5, [1] * 4 + [0]), "missing last block")
    # t=2, d=5 with identities to both right sheets.
    blocks = [(2, 2, 2)] * 4 + [(2, 2, 1)]
    identity = [0, 0, 2, 2, 2]
    loads = [1, 1, 0, 0, 0]
    check(valid_loads(2, blocks, identity, loads), "two-copy witness")
    check(not block_values_agree(2, [(1, 2, 2)] + blocks[1:]), "missing input slot")
    check(not valid_loads(2, [(2, 1, 2)] + blocks[1:], identity, loads), "missing output slot")
    check(not valid_loads(2, blocks, [1] + identity[1:], loads), "wrong identity load")
    # At k=1 the same recipe has correct sums but a negative load.
    check(not valid_loads(1, blocks, [-1, 1, 1, 1, 1], [1, 0, 0, 0, 0]), "negative load")
    # Moving the exceptional target to the first block preserves degrees but spoils k=2.
    swapped = blocks[::-1]
    check(valid_loads(5, swapped, [1] * 5, [1] * 5, [1, 2]), "swapped degrees")
    check(not valid_loads(2, swapped, identity, loads), "wrong whole-sheet target")


if __name__ == "__main__":
    examples()
    check_extensions()
    check_pivot_slots()
    check_slots()
    check_word_balls()
    check_frequencies()
    check_rational_mixing()
    test_pruning()
    check_avoidance()
    check_small_cones()
    check_thresholds()
    check_block_controls()
    print("PASS including permutation, projection, mixing, deletion, mass, slot, load and target controls")
