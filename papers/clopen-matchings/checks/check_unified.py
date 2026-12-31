"""Finite checks of UNIFIED.md §2 and CUBIC.md §§2–5. No external dependencies."""

from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def partitions(points):
    if not points:
        yield ()
        return
    for tail in partitions(points[1:]):
        yield ((points[0],),) + tail
        for i, cell in enumerate(tail):
            yield tail[:i] + ((points[0],) + cell,) + tail[i + 1:]


def direct_count(cells, moves):
    """Try all constant choices and check each vertex's required inverse."""
    count = 0
    choices = [[i for i, move in enumerate(moves) if cell[0] in move]
               for cell in cells]
    for candidate in product(*choices):
        assigned = {point: label for cell, label in zip(cells, candidate)
                    for point in cell}
        if all(assigned.get(moves[label][point], label ^ 1) == label ^ 1
               for point, label in assigned.items()):
            count += 1
    return count


def coefficient(cells, moves, omit_conflicts=False):
    owner = {point: c for c, cell in enumerate(cells) for point in cell}
    edges = {}
    for i, move in enumerate(moves):
        for point, target in move.items():
            if point in owner:
                slot = owner[point], i
                edges.setdefault(slot, set())
                if target in owner:
                    edges[slot].add((owner[target], i ^ 1))
    # Accumulate just the square-free coefficients, indexed by cell masks.
    counts = Counter({0: 1})
    while edges:
        pending = [next(iter(edges))]
        component = set()
        while pending:
            slot = pending.pop()
            if slot not in component:
                component.add(slot)
                pending.extend(edges.pop(slot))
        support = {c for c, i in component}
        if len(component) != len(support) and not omit_conflicts:
            continue
        mask = sum(1 << c for c in support)
        counts.update({old | mask: number for old, number in counts.items()
                       if old & mask == 0})
    return counts[(1 << len(cells)) - 1]


def check_incidence():
    total = 0
    fails = 0
    points = (0, 1, 2)
    other = (3, 4, 5)
    split = list(partitions(points))
    bipartitions = [left + right for left in split for right in partitions(other)]
    for bipartite in (True, False):
        if bipartite:
            allowed = list(permutations(other))
            families = bipartitions
        else:
            allowed = [perm for perm in permutations(points)
                       if all(x != y for x, y in zip(points, perm))]
            families = split
        for pair in product(allowed, repeat=2):
            moves = []
            for mapping in pair:
                moves.extend((dict(zip(points, mapping)), dict(zip(mapping, points))))
            for family in families:
                for size in range(len(family) + 1):
                    for cells in combinations(family, size):
                        actual = direct_count(cells, moves)
                        require(coefficient(cells, moves) == actual,
                                "coefficient differs from vertex check")
                        total += 1
                        fails += coefficient(cells, moves, True) != actual
    require(fails > 0, "missed incompatible slots")
    print(f"PASS {total} cell tests, {fails} discrepancies when conflicts ignored")


def branch(w):
    """Split a nonterminal weight as evenly as possible."""
    step = 2 if w > 0 else 1
    half = step + 3 * ((abs(w) - 2 * step) // 6)
    first = -half if w > 0 else half
    return first, -w - first


def build_tree(a, b):
    # Walk to each extremum and back to 1 along reversed and forward splits.
    spine = []
    for goal in (-a, b):
        route = []
        w = goal
        while w != 1:
            x, y = branch(w)
            route.append((w, x, y))
            w = x
        spine.extend((x, w, y) for w, x, y in reversed(route))
        spine.extend(route)
    spine.extend([(1, -2, 1), (-2, 1, 1)])
    weights = []
    children = []
    depths = []

    def add(w, depth, position=None):
        if w == 1 and position is None:
            depths.append(depth)
            return 0
        i = len(weights)
        weights.append(w)
        children.append(None)
        if position is None:
            x, y = branch(w)
        else:
            old, x, y = spine[position]
            require(w == old, "disconnected spine")
            position = position + 1 if position + 1 < len(spine) else None
        left = add(x, depth + 1, position)
        right = add(y, depth + 1)
        children[i] = (left, right)
        return i

    add(1, 0, 0)
    require((min(weights), max(weights)) == (-a, b), "wrong extrema")
    require(all(w % 3 == 1 and w + weights[l] + weights[r] == 0
                for w, (l, r) in zip(weights, children)), "bad weight rule")
    require(any(i + 1 in depths for i in depths), "no consecutive depths")
    return weights, children, depths


def reachable(children, k):
    """Solve the state equations without using any weights or residues."""
    for root in range(k + 1):
        counts = [root] + [0] * (len(children) - 1)
        for i in range(len(children) - 1, 0, -1):
            left, right = children[i]
            counts[i] = k - counts[left] - counts[right]
        left, right = children[0]
        if root + counts[left] + counts[right] == k and min(counts) >= 0:
            return True
    return False


def word_balance(weights, children, reverse=False):
    """Split each initial state along the arrows of which it is the source."""
    arrows = [(child, parent) for parent, pair in enumerate(children)
              for child in pair]
    if reverse:
        arrows = [(target, source) for source, target in arrows]

    def split(counts):
        result = [0] * len(weights)
        for source, target in arrows:
            result[target] += counts[source]
        return result

    def expand(counts, take):
        gained = split(split(take))
        return [n - x + y for n, x, y in zip(counts, take, gained)]

    signed = [(1 - w) // 3 for w in weights]
    copies = 1
    while copies < max(map(abs, signed)):
        copies *= 4
    first = [copies] * len(weights)
    second = [copies + 1] * len(weights)
    return (expand(first, [max(v, 0) for v in signed]) ==
            expand(second, [max(-v, 0) for v in signed]))


def clock_rank(depths, period, omit_leaf=False):
    """Rank of the root recurrence modulo 65537, by elimination."""
    modulus = 65537
    matrix = [[0] * period for _ in range(period)]
    for i in range(period):
        matrix[i][i] = 1
        for depth in depths[int(omit_leaf):]:
            matrix[i][(i - depth) % period] -= (-1)**depth
    rank = 0
    for col in range(period):
        pivot = next((j for j in range(rank, period)
                      if matrix[j][col] % modulus), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        base = matrix[rank]
        inv = pow(base[col], -1, modulus)
        for j in range(rank + 1, period):
            factor = (matrix[j][col] * inv) % modulus
            if factor:
                matrix[j] = [(x - factor * y) % modulus
                             for x, y in zip(matrix[j], base)]
        rank += 1
    return rank


def check_trees():
    cases = [(a, b) for a in range(2, 51, 3) for b in range(1, 51, 3)
             if a <= 2 * b and b <= 2 * a] + [(101, 100)]
    reversed_failures = 0
    broken_clocks = 0
    checks = 0
    for a, b in cases:
        weights, children, depths = build_tree(a, b)
        require(word_balance(weights, children), "word expansion columns differ")
        reversed_failures += not word_balance(weights, children, True)
        p = max(depths) + 2
        while any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            p += 1
        require(clock_rank(depths, 2 * p) == 2 * p - 1, "extra clock modes")
        broken_clocks += clock_rank(depths, 2 * p, True) != 2 * p - 1
        for k in range(110):
            expected = k >= (0, b, a)[k % 3]
            require(reachable(children, k) == expected, (a, b, k))
            checks += 1
    require(reversed_failures and broken_clocks, "failed controls")
    print(f"PASS {len(cases)} weighted trees, clock ranks and word expansions")
    print(f"PASS {checks} integer feasibility tests for k=0..109")
    print(f"Controls caught {reversed_failures} reversed matrices and "
          f"{broken_clocks} missing leaves")


if __name__ == "__main__":
    check_incidence()
    check_trees()
