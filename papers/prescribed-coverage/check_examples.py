"""Finite checks for Paper 1. Run with Python 3.9+ and no -O flag.

The partition test counts exactly, including signs and duplicate factors.
The later tests check finite estimates and examples, not infinite theorems.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, floor


def involutions(points):
    """Partial fixed-point-free involutions, including the empty map."""
    if not points:
        yield {}
        return
    x, *rest = points
    yield from involutions(rest)
    for y in rest:
        for f in involutions([v for v in rest if v != y]):
            yield {x: y, y: x, **f}


def partitions(points):
    if not points:
        yield ()
        return
    x, *rest = points
    for p in partitions(rest):
        yield ((x,),) + p
        for i, cell in enumerate(p):
            yield p[:i] + ((x,) + cell,) + p[i + 1:]


def direct(maps, cells, choices):
    """Enumerate cell assignments and enforce inverse choices pointwise."""
    count = 0
    for labels in product(*choices):
        pick = {v: label for cell, label in zip(cells, labels) for v in cell}
        if all(pick.get(maps[label][v], label ^ 1) == label ^ 1
               for v, label in pick.items()):
            count += 1
    return count


def coefficient(maps, cells, choices):
    """Build the implication graph and multiply its square-free factors."""
    edges = {(i, label): set() for i, options in enumerate(choices)
             for label in options}
    for (i, label), neighbors in edges.items():
        image = {maps[label][v] for v in cells[i]}
        for j, cell in enumerate(cells):
            if not image.isdisjoint(cell):
                neighbors.add((j, label ^ 1))

    unseen = set(edges)
    poly = Counter({0: 1})
    while unseen:
        component = set()
        todo = [unseen.pop()]
        while todo:
            vertex = todo.pop()
            component.add(vertex)
            for other in edges[vertex] & unseen:
                unseen.remove(other)
                todo.append(other)
        indices = {i for i, label in component}
        if len(indices) != len(component):
            continue
        mask = sum(1 << i for i in indices)
        # A repeated variable cannot contribute to the desired monomial.
        poly.update({old | mask: c for old, c in poly.items() if not old & mask})
    return poly[(1 << len(cells)) - 1]


def check_partitions():
    swap = {0: 1, 1: 0}
    signs = (0, 1)
    assert coefficient([swap] * 2, [(0, 1)], [signs]) == 0
    assert coefficient([swap] * 2, [(0,), (1,)], [signs] * 2) == 2
    assert coefficient([swap] * 2, [(0,)], [signs]) == 2
    assert coefficient([], [(0,)], [()]) == 0

    counts = Counter()
    for n in range(1, 6):
        parts = list(partitions(range(n)))
        for a, b in product(involutions(range(n)), repeat=2):
            # Each map occurs with both signs. Toggling its low bit inverts it.
            maps = (a, a, b, b)
            avail = [tuple(i for i, f in enumerate(maps) if v in f)
                     for v in range(n)]
            for p in parts:
                if any(len({avail[v] for v in cell}) > 1 for cell in p):
                    continue
                for size in range(1 + len(p)):
                    for cells in combinations(p, size):
                        choices = [avail[cell[0]] for cell in cells]
                        expected = direct(maps, cells, choices)
                        actual = coefficient(maps, cells, choices)
                        assert actual == expected, (maps, p, cells, expected, actual)
                        counts[actual > 0] += 1
    print("Partition tests, positive and zero coefficients:", counts[True], counts[False])


def ball(graph, start, radius):
    """Vertices within the given distance of the start."""
    seen = {start}
    layer = {start}
    for _ in range(radius):
        layer = {y for x in layer for y in graph[x]} - seen
        seen |= layer
    return seen


def path(size):
    return {x: {x - 1, x + 1} & set(range(size)) for x in range(size)}


def check_constants():
    # Section 4.5, bounded lists. Here kappa is Delta(Delta+1).
    for n, degree in product(range(1, 41), range(1, 9)):
        e, kappa = Q(1, n), degree * (degree + 1)
        steps = ceil(8 * kappa / e**2)
        assert e**2 / (16 * kappa * (steps + 1)) >= (e**2 / (12 * kappa))**2
    # The number 12 cannot be replaced by 11. Take e=1 and one label per vertex.
    assert Q(1, 16 * 2 * (16 + 1)) < Q(1, 11 * 2)**2

    # Section 4.6, the two cases and the final margin.
    for e in (Q(n, 40) for n in range(1, 40)):
        for q in range(2, floor(2 / e) + 1, 2):
            a = 2 * e / (1 + q)
            b = a / (q + 1)
            for inside, outside in product(range(12), repeat=2):
                excess = max(a * outside, Q(2 * inside, q) - outside)
                assert excess >= b * (inside + outside)
            assert (1 + b / 2) * (1 + Q(1, ceil(3 / b))) <= 1 + b
            assert b / (4 + b) == e / (2 * (1 + q)**2 + e)
            assert b / (4 + b) >= e**3 / (2 * (2 + e)**2 + e**3)

    # Section 6.2. Follow the recursion and compare it with the formulas.
    def distances(margin, removal, count):
        for _ in range(count):
            left = removal(margin)
            yield 2 * floor(2 / margin) + 2 * ceil(6 / left) + 2
            margin = left / 2

    def bipartite(a):
        return a**3 / (2 * (2 + a)**2 + a**3)

    for e in (Q(1, 9), Q(1, 3), Q(1, 2), Q(3, 4), Q(99, 100)):
        for j, s in enumerate(distances(e, bipartite, 4), 1):
            assert s <= ceil((7 / e)**(3**j))
        for degree in range(1, 6):
            kappa = degree * (degree + 1)
            for j, s in enumerate(distances(e, lambda a: (a**2 / (12 * kappa))**2, 3), 1):
                assert s <= ceil((7 * kappa / e)**(4**j))
    # The number 7 cannot be replaced by 6 near e=1.
    e = Q(99, 100)
    assert next(distances(e, bipartite, 1)) > ceil((6 / e)**3)
    print("Constants of Lemma 4.1 and formulas for the distances passed")


def check_sparse():
    # Lemma 5.1. Worst integer layer bound, including its rounding.
    for delta in (Q(1, 2), Q(1, 3), Q(2, 7), Q(5, 13)):
        R = ceil(6 / delta)
        for size in range(1, 501):
            assert delta * size - 3 * (size // R) >= delta * size / 2
        # R-1 no longer guarantees the displayed arithmetic estimate.
        assert delta * (R - 1) - 3 < delta * (R - 1) / 2

    # Section 6.4. A path with m removed pairs at each of k sites. One endpoint
    # of a pair is adjacent to its site. The other endpoint is the center.
    for t, m, k in product((2, 3, 4, 16, 64), range(1, 4), range(1, 5)):
        s = 2 * t
        for size in range(1, t):
            assert 2 + size - 1 + 2 <= t + 2 <= s
            assert 2 + size - 1 + 1 < t + 4
        sites = [i * (s - 3) for i in range(k)]
        size = max(t, sites[-1] + 1)
        ends = [(x, arm) for arm in range(m) for x in sites]
        enlarged = path(size)
        for end in ends:
            enlarged[end] = {end[0]}
            enlarged[end[0]].add(end)
        # Centers of two different pairs have distance |x-y|+4.
        chosen = []
        for end in ends:
            if all(abs(end[0] - other[0]) + 4 > s for other in chosen):
                chosen.append(end)
        assert len(chosen) == k
        occupied = set()
        for end in chosen:
            assert sum(abs(end[0] - other[0]) + 4 <= s for other in ends) == m
            near = ball(enlarged, end, t - 1)
            assert len(near) >= t and occupied.isdisjoint(near)
            occupied |= near
        assert k * t <= len(enlarged)
        assert len(ends) <= Q(2 * m, t) * len(enlarged)
        # With endpoints only 2t-2 apart the balls would share their midpoint.
        line = path(2 * t - 1)
        assert ball(line, 0, t - 1) & ball(line, 2 * t - 2, t - 1) == {t - 1}

    # Section 6.5. A rational tail bound from 1/j^2 <= 1/(j-1) - 1/j, for the
    # margin 1/3 and M=13.
    loss = sum(Q(2, 13 * j * j) for j in range(1, 101))
    assert loss + Q(2, 13 * 100) < Q(1, 3)
    assert Q(2, 6) >= Q(1, 3)  # The first term alone excludes M = 6.
    # Test the strict coding threshold on the first eight batches.
    for i, length, n in product(range(8), range(5), (1, 2, 5, 52)):
        limits = [n * (j * j + 1) for j in range(2**i, 2**(i+1))]
        N = max(limits) // 2 + length + 1
        assert all(2 * N - 2 * length > d for d in limits)
        assert not all(2 * (N-1) - 2 * length > d for d in limits)
    print("Layer, path packing, schedule and coding thresholds passed")


def prepend(letter, word):
    return word[1:] if word.startswith(letter.upper()) else letter + word


def stay_or_move(letter, word):
    """The rule of Section 6.5 for one source sheet."""
    return word if word.startswith(letter.upper()) else letter + word


def expand(words, action=prepend):
    return words | {action(c, w) for c in "ab" for w in words}


def check_free_group():
    # Uppercase letters denote inverses. Test the radius-two Cayley ball.
    letters = "abAB"
    ball = [""] + list(letters) + [x + y for x in letters for y in letters
                                  if x.swapcase() != y]
    assert len(set(ball)) == 17
    count = 0
    for size in range(1, 5):
        for sample in combinations(ball, size):
            first = expand(set(sample))
            assert len(first) >= 2 * size + 1
            assert len(expand(first)) >= 4 * size + 3
            images = {stay_or_move(c, w) for c in "ab" for w in sample}
            assert len(images) == 2 * size and images <= first
            count += 1
    # On a finite cyclic quotient the full set fails the three-sheet bound.
    def cyclic(c, x):
        return (x + (1 if c == "a" else 2)) % 7

    full = set(range(7))
    assert len(expand(expand(full, cyclic), cyclic)) < 2 * len(full)
    print("Free-group samples of sizes 1 through 4:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check_partitions()
    check_constants()
    check_sparse()
    check_free_group()
