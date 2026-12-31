"""Finite checks for DENSE.md and the final star choice in FORESTS.md."""

from collections import deque
from fractions import Fraction
from itertools import product


def require(test, description):
    if not test:
        raise AssertionError(description)


def spanning_forest(q, side):
    """In each side-bit class join two stars along their central edge."""
    classes = [[[], []] for _ in range(2)]
    for color in range(q + 2):
        first, second = color % 2, (color // 2) % 2
        if side == 1:
            first, second = second, first
        classes[first][second].append(color)
    edges = []
    for left, right in classes:
        edges.extend((left[0], vertex) for vertex in right)
        edges.extend((vertex, right[0]) for vertex in left[1:])
    require(len(edges) == q, "wrong forest size")
    return edges


def edge_colors(q):
    forests = [spanning_forest(q, side) for side in range(2)]
    rule = {}
    for side in range(2):
        edges = forests[side]
        for b, roots in enumerate(forests[1 - side]):
            distance = dict.fromkeys(roots, 0)
            queue = deque(roots)
            while queue:
                vertex = queue.popleft()
                for edge in edges:
                    if vertex in edge:
                        for neighbor in edge:
                            if neighbor not in distance:
                                distance[neighbor] = distance[vertex] + 1
                                queue.append(neighbor)
            require(len(distance) == q + 2, "root missing from a tree")
            for a, edge in enumerate(edges):
                rule[side, a, b] = max(edge, key=distance.__getitem__)
    return rule


def proper(q, rule):
    for side, a, b in product(range(2), range(q), range(q)):
        child_colors = {rule[1 - side, c, a] for c in range(q)}
        if len(child_colors) != q or rule[side, a, b] in child_colors:
            return False
    return True


def unique_flux(q, period, length, drop_child=False):
    """Solve (1) with k=1 over all prefix and time states by exact elimination."""
    states = list(product(range(period), product(range(q), repeat=length)))
    index = {state: i for i, state in enumerate(states)}
    size = len(states)
    rows = []
    for i, (time, prefix) in enumerate(states):
        row = [Fraction(0)] * (size + 1)
        row[i] = row[-1] = Fraction(1)
        for a in range(q - int(drop_child)):
            child = ((time - 1) % period, ((a,) + prefix)[:length])
            row[index[child]] += 1
        rows.append(row)
    for i in range(size):
        pivot = next((r for r in range(i, size) if rows[r][i]), None)
        if pivot is None:
            return False
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [entry / rows[i][i] for entry in rows[i]]
        for r, row in enumerate(rows):
            if r != i and row[i]:
                rows[r] = [x - row[i] * y for x, y in zip(row, rows[i])]
    return all(row[-1] == Fraction(1, q + 1) for row in rows)


def check_residues(q, n, omit_last=False):
    length = 2 * 3**n
    modulus = q**length - 1
    larger = q ** (3 * length) - 1
    for state in range(length):
        old = pow(q, -state, modulus)
        refined = sum(pow(q, -state - r * length, larger)
                      for r in range(3 - int(omit_last)))
        if (refined - old * (larger // modulus)) % larger:
            return False
    for k in range(1, 4 * (q + 1) + 1):
        same_weight = k * (q - 1) % (q**2 - 1) == 0
        if same_weight != (k % (q + 1) == 0):
            return False
    return True


def all_stars(d, palette_size):
    """Check every pair of exceptional colors, with -1 meaning no exception."""
    colors = set(range(palette_size))
    for plus, minus in product(range(-1, palette_size), repeat=2):
        if not any(len(colors - {last, plus}) >= d - 1
                   for last in colors - {minus}):
            return False
    return True


def main():
    for q in range(2, 13):
        rule = edge_colors(q)
        require(proper(q, rule), "improper palette")
        rule[0, 0, 0] = rule[1, 0, 0]
        require(not proper(q, rule), "missed parent-child collision")
        for n in range(3):
            require(check_residues(q, n), "weight mismatch")
            require(not check_residues(q, n, True), "missed a missing lift")
        d = q + 1
        require(all_stars(d, d + 1), "failed star choice")
        require(not all_stars(d, d), "missed equal exceptions with d colors")
    print("PASS degrees 3..13: proper palettes, weights at levels 0..2, star choices")
    print("PASS controls: forced collision, omitted lift, undersized palette")
    cases = list(product((2, 3), (2, 6), (0, 1, 2)))
    for q, period, length in cases:
        require(unique_flux(q, period, length), "nonconstant or wrong flux")
        require(not unique_flux(q, period, length, True), "missed a missing child")
    print("PASS 12 exact rational flux systems and 12 missing-child controls")


if __name__ == "__main__":
    main()
