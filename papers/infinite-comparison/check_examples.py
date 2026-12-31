"""Finite checks for Dynamical Comparison in Infinite Dimensions.

Run with python -B check_examples.py. No files or third-party packages are
needed. These examples test finite steps only. They cannot establish comparison,
amenability, the existence of towers or any asymptotic estimate.
"""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def subsets(items):
    """All nonempty subsets, in a fixed order."""
    for size in range(1, len(items) + 1):
        yield from combinations(items, size)


def greedy(sources, neighborhoods, moves, target, by_points):
    """Discrete greedy packing. Each row maps permutations to labels.

    Return None if the strict hypothesis fails. Otherwise count target losses
    and record whether any moves gave the same labeled destination.
    """
    tests = [(j, x) for j, source in enumerate(sources) for x in source]
    remainder = list(map(set, sources))
    open_sets = list(map(set, neighborhoods))
    cores = {tag: set(target) for row in moves for tag in row.values()}
    differences = {
        (i, j): {tuple(d.index(y) for y in b)
                 for d, tag in row.items() for b, label in other.items() if tag == label}
        for i, row in enumerate(moves) for j, other in enumerate(moves)
    }

    def counts(j, x):
        left = {(i, g[x] if by_points else g)
                for i, neighborhood in enumerate(open_sets)
                for g in differences[i, j] if g[x] in neighborhood}
        right = {(tag, b[x]) if by_points else b
                 for b, tag in moves[j].items() if b[x] in cores[tag]}
        return left, right

    previous = [counts(j, x) for j, x in tests]
    if any(len(left) >= len(right) for left, right in previous):
        return None
    merged = any(len(right) < sum(b[x] in target for b in moves[j])
                 for (j, x), (_, right) in zip(tests, previous))
    used = set()
    losses = 0
    for i, row in enumerate(moves):
        for d, tag in row.items():
            old = open_sets[i]
            preimage = {x for x in old if d[x] in cores[tag]}
            piece = remainder[i] & preimage
            images = {(tag, d[x]) for x in piece}
            require(used.isdisjoint(images) and all(y in target for _, y in images),
                    "Two pieces collided or left the target")
            used.update(images)
            remainder[i] -= piece
            open_sets[i] = old - preimage
            cores[tag] -= {d[x] for x in old}
            require(remainder[i] <= open_sets[i], "Lost a source point")
            # Include every original test point, even after it was covered.
            for k, (j, x) in enumerate(tests):
                before_left, before_right = previous[k]
                left, right = counts(j, x)
                lost = before_right - right
                if by_points:
                    charges = {(i, d.index(y)) for label, y in lost if label == tag}
                else:
                    charges = {(i, tuple(d.index(y) for y in b)) for b in lost}
                require(len(charges) == len(lost) and charges <= before_left - left,
                        "A lost destination has no distinct source charge")
                require(len(left) < len(right), "Strict inequality failed during packing")
                losses += len(lost)
                previous[k] = left, right
    require(not any(remainder), "Incomplete cover")
    return losses, merged


def check_greedy():
    points = (0, 1, 2)
    group = tuple(permutations(points))
    # Four fixed label rules: constant, image of 0, parity and injective.
    labels = ({g: 0 for g in group}, {g: g[0] for g in group},
              {g: sum(g[i] > g[j] for i, j in combinations(points, 2)) % 2
               for g in group}, {g: g for g in group})
    cases = strict = merged = losses = 0
    for moves, label in product(subsets(group), labels):
        row = {g: label[g] for g in moves}
        for neighborhood in subsets(points):
            for source, core in product(subsets(neighborhood), subsets(points)):
                cases += 1
                result = greedy([source], [neighborhood], [row], core, True)
                if result is not None:
                    strict += 1
                    losses += result[0]
                    merged += result[1]
    # Each point is outside U, in U minus P or in P, with P nonempty.
    require(cases == 63 * 4 * (3**3 - 2**3) * 7 and 0 < merged < strict < cases,
            "Incomplete S3 enumeration or no coincident destinations")
    # Two indexed copies of the same source. All cyclic shifts carry one label.
    shifts = tuple(tuple((x + d) % 4 for x in range(4)) for d in range(4))
    orders = 0
    for order in permutations(shifts):
        rows = [dict.fromkeys(order, 0), dict.fromkeys(reversed(order), 0)]
        for core in combinations(range(4), 3):
            result = greedy([(0,), (0,)], [(0,), (0,)], rows, core, False)
            require(result is not None and result[0] > 0, "Missing two-source packing")
            orders += 1
    # Two permutations fix 0. Counting moves on the right but points on the
    # left would incorrectly allow the equality case 1 = 1.
    tied = {g: 0 for g in group if g[0] == 0}
    require(greedy([(0,)], [(0,)], [tied], (0,), True) is None,
            "Accepted duplicate destinations as a strict surplus")
    print(f"S3 point counts in {cases} systems, {strict} strict covers, "
          f"{merged} with coincident labeled destinations, {losses} charged losses.")
    print(f"Group element counts in {orders} two-source cyclic tests. Equality rejected.")


def check_intervals():
    """Four cumulative endpoints on a grid with spacing 1/(2(p+1))."""
    cases = ties = 0
    for p in range(1, 9):
        for ends in combinations_with_replacement(range(2 * (p + 1) + 1), 4):
            used = set()
            for left, right in zip((0,) + ends, ends):
                tags = {s for s in range(1, p + 1) if left < 2 * s < right}
                if right - left > 2:
                    require(tags, "A long open interval missed every tag")
                elif right - left == 2 and not tags:
                    ties += 1
                require(used.isdisjoint(tags), "Repeated target tag")
                used.update(tags)
            cases += 1
    require(cases == sum(comb(2 * p + 6, 4) for p in range(1, 9)) and ties > 0,
            "Missing interval cases or endpoint control")
    print(f"{cases} interval tests for p = 1 to 8. "
          f"{ties} threshold intervals had no interior tag.")


def check_factor():
    """Regular action of D_17 x C_13 over its action on the 17-gon.

    The factor action sends z to a + (-1)^e z under (a,e,k). The fiber
    of 0 is its stabilizer. The last coordinate allows proper boxes B.
    """
    def multiply(g, h):
        a, e, k = g
        b, f, l = h
        return ((a + (-1)**e * b) % 17, e ^ f, (k + l) % 13)

    def difference(g, h):
        a, e, k = g
        return multiply(((-1)**(e + 1) * a % 17, e, -k % 13), h)

    group = set(product(range(17), range(2), range(13)))
    fiber = {g for g in group if g[0] == 0}
    target = {g for g in group if g[1] == 0}
    moves = {(0, 0, 0), (0, 1, 1)}
    require(all(sum(multiply(d, x) in target for d in moves) == 1 for x in group),
            "Base moves do not cover by the target")

    def counts(translates, box, bound, control=False):
        blocks = [{multiply(d, t)[0] for d in moves} for t in translates]
        split = all(a.isdisjoint(b) for a, b in combinations(blocks, 2))
        require(split != control, "Unexpected overlap of projected blocks")
        collision = {difference(multiply(d, t), multiply(e, t))
                     for t in translates for d, e in product(moves, repeat=2)} & fiber
        expanded = {difference(b, multiply(s, c))
                    for b, s, c in product(box, collision, box)}
        require(len(expanded) <= bound * len(box), "Stabilizer bound failed")
        rows = [multiply(d, multiply(t, b)) for t, b, d in product(translates, box, moves)]
        family = set(rows)
        left = {difference(a, b) for a, b in product(family, repeat=2)} & fiber
        lower = len(translates) * len(box)
        require(lower > bound * len(box) * len(moves), "Too few translates for the bound")
        sizes = set()
        for x in fiber:
            good = {a for a in family if multiply(a, x) in target}
            sizes.add(len(good))
            if control:
                require(len(good) * len(moves) < lower, "Overlapping blocks escaped control")
            else:
                require(left <= expanded and len(left) < len(good), "Bad source bound")
                require(len(good) * len(moves) >= lower, "Too few distinct moves")
        require(len(sizes) == 1, "The number of good moves varied on the fiber")
        return len(left), sizes.pop()

    results = [counts([(i, 0, 0) for i in range(3)], fiber, 1)]
    for radius in range(3):
        box = {g for g in fiber if min(g[2], 13 - g[2]) <= radius}
        results.append(counts([(i, 0, 0) for i in range(7)], box, 3))
    counts([(0, 0, i) for i in range(3)], fiber, 1, control=True)
    print(f"Factor bounds on all {len(fiber)} fiber points, (differences, good moves) "
          f"{results}. Overlapping blocks broke the lower bound.")


def reduce_word(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == letter.swapcase():
            stack.pop()
        else:
            stack.append(letter)
    return "".join(stack)


def check_hall():
    """Compare every subset bound with an actual assignment of repeated labels."""
    def inject(neighbors, m):
        owners = {}

        def insert(copy, visited):
            for value in sorted(neighbors[copy[0]]):
                if value in visited:
                    continue
                visited.add(value)
                if value not in owners or insert(owners[value], visited):
                    owners[value] = copy
                    return True
            return False

        requests = list(product(range(len(neighbors)), range(m)))
        if not all(insert(copy, set()) for copy in requests):
            return False
        require(len(owners) == len(requests) and set(owners.values()) == set(requests)
                and all(value in neighbors[i] for value, (i, _) in owners.items()),
                "Invalid injection of repeated labels")
        return True

    letters = "UuWw"
    prefixes = {reduce_word(a + b) for a, b in product(["", *letters], repeat=2)}
    labels = ["", *letters, "uW", "wU"]
    choices = [{reduce_word(p + word) for p in prefixes} for word in labels]
    require(len(prefixes) == 17 and len(set.union(*choices)) < sum(map(len, choices)),
            "Expected overlaps among the radius-two prefix sets")
    for m in (1, 2, 3, 4):
        for broken in (False, True):
            rows = choices.copy()
            if broken:
                # Individually the first two labels have m options, jointly only m.
                rows[0] = rows[1] = set(sorted(rows[0] & rows[1])[:m])
                require(len(rows[0]) == m, "Invalid Hall control")
            margins = [len(set.union(*part)) - m * len(part) for part in subsets(rows)]
            require((min(margins) >= 0) != broken and inject(rows, m) != broken,
                    "Expansion or assignment failed for repeated labels")
    print("Hall tests on 127 nonempty subsets of seven labels for each m = 1 to 4. "
          "All four deficient variants rejected.")


IDENTITY = (1, 0, 0, 1)
GENERATORS = {"U": (1, 2, 0, 1), "W": (1, 0, 2, 1)}


def inverse(matrix):
    a, b, c, d = matrix
    require(a * d - b * c == 1, "Expected determinant one")
    return d, -b, -c, a


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def apply(matrix, point):
    a, b, c, d = matrix
    x, y = point
    return a * x + b * y, c * x + d * y


def check_columns():
    """Assign the inverse column with larger absolute first entry."""
    letters = GENERATORS | {k.lower(): inverse(g) for k, g in GENERATORS.items()}
    words = [("", IDENTITY)]
    frontier = words.copy()
    for _ in range(6):
        frontier = [(word + k, multiply(g, h)) for word, g in frontier
                    for k, h in letters.items() if not word.endswith(k.swapcase())]
        words.extend(frontier)
    owners = {}
    smaller = set()
    for word, a in words:
        x, y = (apply(inverse(a), v) for v in [(1, 0), (0, 1)])
        require(tuple(c % 2 for c in x) == (1, 0) and tuple(c % 2 for c in y) == (0, 1),
                "Column parities changed")
        require(abs(x[0]) != abs(y[0]), "Tie in the chosen column")
        if abs(x[0]) < abs(y[0]):
            x, y = y, x
        require(x not in owners, "Repeated assignment to the larger inverse column")
        owners[x] = word
        smaller.add(y)
    require(len(owners) == 1 + 4 * sum(3**j for j in range(6)), "Missing words")
    require(len(smaller) < len(owners), "Choosing the smaller column produced no collision")
    print(f"Distinct assigned columns for {len(owners)} reduced words through length six. "
          "Selecting smaller columns produced a collision.")


def check_digits():
    """Use the spaced matrices and compare the affine reads with (10)."""
    sites = [(1, 0), (0, 1), (2, -3), (-1, -2)]
    corrections = [IDENTITY, GENERATORS["U"], GENERATORS["W"], inverse(GENERATORS["W"])]
    step = 2
    require(multiply(GENERATORS["U"], (1, -2, 0, 1)) == IDENTITY,
            "Expected a label collision for step one")
    rows = matrices = broken = 0
    for d, base in product(range(5), range(2, 5)):
        seen = set()
        for a in corrections:
            offsets = [apply(inverse(a), v) for v in sites[:d]]
            slopes = [(2 * step * c[1], 0) for c in offsets]
            reads = {}
            wrong_reads = {}
            for digits in product(range(base), repeat=d):
                terms = [t * base**i for i, t in enumerate(digits)]
                n = sum(terms)
                matrix = multiply(a, (1, -2 * step * n, 0, 1))
                require(matrix not in seen, "Repeated quotient label")
                seen.add(matrix)
                shift = tuple(sum(t * b[k] for t, b in zip(terms, slopes)) for k in (0, 1))
                u = apply(matrix, shift)
                for j, (v, c, b) in enumerate(zip(sites, offsets, slopes)):
                    read = apply(inverse(matrix), (v[0] - u[0], v[1] - u[1]))
                    rhs = tuple(c[k] + sum(terms[i] * (b[k] - slopes[i][k])
                                           for i in range(d) if i != j) for k in (0, 1))
                    require(read == rhs, "Affine read disagrees with (10)")
                    key = j, digits[:j] + digits[j + 1:]
                    require(reads.setdefault(key, read) == read, "Dependence on omitted digit")
                    wrong = apply(inverse(matrix), (v[0] + u[0], v[1] + u[1]))
                    broken += wrong_reads.setdefault(key, wrong) != wrong
            require(len(set(reads.values())) <= len(reads) == d * base**max(0, d - 1),
                    "Too many read sites or incorrect description count")
            rows += 1
        require(len(seen) == len(corrections) * base**d, "Missing labels across corrections")
        matrices += len(seen)
    require(broken > 0, "Wrong translation sign went undetected")
    print(f"Spaced shears in {rows} rows, {matrices} matrix tests for d = 0 to 4, M = 2 to 4. "
          "Step one repeated a label. Reversing the sign restored dependence on an omitted digit.")


def check_lists():
    """Count the lists and compare to enumeration for one corrected site."""
    for b in range(1, 64):
        base = b * (b - 1) + 2
        require(b * (b - 1)**base < b**base, "Radix bound failed")
    require(4 * (4 - 1)**2 >= 4**2, "A small radix should fail the estimate")
    b = 2
    base = b * (b - 1) + 2
    # For d = 1, |D| = 1 and |E| = 2 there are two constant patterns.
    lists = list(product(range(b), repeat=base))
    misses = [{lst for lst in lists if x not in lst} for x in range(b)]
    require(all(len(bad) == (b - 1)**base for bad in misses), "Bad-list count failed")
    good = set(lists).difference(*misses)
    require(len(good) == 14 and all(set(lst) == {0, 1} for lst in good),
            "Successful list count failed")
    print("Radix bound for b = 1 to 63, with a failed small-radix control. "
          "Exactly 14 of 16 binary lists meet both one-site patterns.")


if __name__ == "__main__":
    check_greedy()
    check_intervals()
    check_hall()
    check_factor()
    check_digits()
    check_columns()
    check_lists()
    print("All finite checks passed. No infinite action or limiting conclusion was tested.")
