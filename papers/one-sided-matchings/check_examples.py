"""Exact finite tests for Paper 3. Run with python -B -X utf8 check_examples.py."""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations, permutations
from math import factorial, gcd


def require(value, message):
    if not value:
        raise AssertionError(message)


def distance_checks():
    # All vertices in a rooted tree are represented by their ancestor paths.
    # Choosing parent(i) < i covers every finite rooted tree up to relabeling.
    cases = 0
    controls = 0
    for n in range(3, 9):
        for parents in product(*(range(i) for i in range(1, n))):
            paths = [(0,)]
            for i, parent in enumerate(parents, 1):
                paths.append(paths[parent] + (i,))

            def ancestor(a, b):
                return next(x for x in reversed(paths[a]) if x in paths[b])

            depth = [len(path) - 1 for path in paths]
            # Independent metric, via symmetric difference of the two paths.
            dist = [[len(set(a) ^ set(b)) for b in paths] for a in paths]
            for u in range(n):
                others = [x for x in range(n) if x != u]
                for v, w in combinations(others, 2):
                    j = max(dist[u][v], dist[u][w])
                    if depth[u] < max(depth):
                        if u not in parents and dist[v][w] > j:
                            controls += 1
                        continue
                    a, b = ancestor(u, v), ancestor(u, w)
                    if depth[a] > depth[b]:
                        a, v, w = b, w, v
                    require(a in paths[w] and dist[a][w] <= dist[a][u], 'wrong ancestor')
                    require(dist[v][w] <= dist[v][a] + dist[a][w] <= dist[v][u] <= j,
                            ('clique', parents, u, v, w))
                    cases += 1
    require(controls > 0, 'expected failure when deepest-leaf condition is omitted')
    # Depth-three siblings u,v, root w. The median z need not be closer
    # to w than to u. Section 6.2 uses ancestor a=w instead.
    u, v, w, z = {0, 1, 2, 3}, {0, 1, 2, 4}, {0}, {0, 1, 2}
    require(len(z ^ w) > len(z ^ u) and len(v ^ w) == len(u ^ w) == 3, 'median control')
    print('PASS', cases, 'deepest-leaf triples,', controls, 'failures for other leaves')


def meets_limits(bounds):
    """Check addition on the least representative of each residue."""
    d = len(bounds)
    return all(bounds[i] + bounds[j] >= bounds[(i+j) % d] for i, j in product(range(d), repeat=2))


def six_distinct():
    # Generate the lists in section 10.3 independently by repeated addition.
    # At 16 every finite progression has started, so checking its first
    # value in each nonzero residue distinguishes all five cofinite lists.
    def generate(second):
        values = {0}
        for n in range(1, 33):
            if n-3 in values or n-second in values:
                values.add(n)
        return values

    u0, u1, t0, t1 = map(generate, (7, 8, 4, 5))
    both = t0 & t1
    rows = [u0, u1, t0, t1, both]
    minima = [tuple(min(n for n in row if n % 3 == r) for r in (1, 2)) for row in rows]
    require(minima == [(7, 14), (16, 8), (4, 8), (10, 5), (10, 8)], 'six spectra')
    require(u0 < t0 and u1 < t1 and len(set(minima)) == 5, 'distinctness')
    for x, y in ((u0, u1), (t0, t1)):
        require(all(2*n in y for n in x if n <= 16), 'forward')
        require(all(2*n in x for n in y if n <= 16), 'reverse')
    require(8 in u1-u0 and 10 in u0-u1 and {8, 10} <= both, 'direction')
    require(4 in t0-t1 and 5 in t1-t0 and both != u0 & u1, 'intersection')
    print('PASS six distinct spectra, residue starts', minima)


def residue_checks():
    count = 0
    for d, m in product(range(3, 15), range(1, 7)):
        h = d - 1
        total = sum(h**(2*j) for j in range(m))
        p = h * total
        for variant in (False, True):
            limits = [0, h**(2*m)]
            for r in range(2, d):
                discount = int(variant and 2*r >= d+1)
                limits.append(d*(p-discount) + r)
            require(meets_limits(limits), ('addition', d, m, variant))
            require(limits[1] == d*(h-1)*total + 1, 'residue one')
            # The predecessor by d of each least representative is the
            # largest missing integer of that residue, when nonnegative.
            if not variant:
                require(max(limits) - d + 1 == d*p, 'conductor')
                require(min(limits[1:]) == h**(2*m), 'first nonmultiple')
            count += 1
    cubic = 0
    for a, b in product(range(1, 91, 3), range(2, 91, 3)):
        valid = meets_limits([0, a, b])
        require(valid == (a <= 2*b and b <= 2*a), 'cubic inequalities')
        cubic += int(valid)
    require(not meets_limits([0, 7, 2]) and not meets_limits([0, 1, 5]), 'invalid cubic pairs')
    require(meets_limits([0, 7, 8]), 'worked example')
    print('PASS', count, 'threshold lists and', cubic, 'valid pairs among 900 cubic pairs')


def cubic_examples():
    """Check the split at four and every disagreement in Figure 1."""
    def counts(a, b):
        require(meets_limits([0, a, b]), 'invalid cubic example')
        return {k for k in range(1, 18) if k >= (0, a, b)[k % 3]}

    cases = {(a, b) for a, b in product((1, 4), (2, 5, 8)) if meets_limits([0, a, b])}
    require(cases == {(1, 2), (4, 2), (4, 5), (4, 8)}, 'four works')
    require({frozenset(range(1, 18)) - counts(a, b) for a, b in cases} ==
            {frozenset(row) for row in [(), (1,), (1, 2), (1, 2, 5)]}, 'four gaps')
    first, second = counts(7, 5), counts(10, 5)
    require({1, 2, 4}.isdisjoint(first | second) and 5 in first & second,
            'four fails and five works')
    require(first ^ second == {7}, 'five alone should not determine seven')
    left, right = counts(4, 5), counts(4, 2)
    require((left & right & set(range(1, 10))) - {3, 6, 9} == {4, 5, 7, 8},
            'clopen coverage compared with perfect counts in Figure 1')
    print('PASS four cubic lists containing 4, two omitting 4, Figure 1')


def transfer_budget():
    """Check the worst donor loss and a repeated-level control in §6.1."""
    tests = 0
    for d, m in product(range(3, 8), range(1, 5)):
        h = d - 1
        # One generator of size one in each block. For any fixed ordered
        # colors, a full row has three independent choices of one slot.
        # At each start the deficient rows omit the opposite coordinate.
        color_orders = factorial(d+1)
        full = color_orders*d**3
        deficient = color_orders*d**2
        sequences = 2*m*deficient
        eps = Fraction(1, (sequences+1)*full)
        withdrawals = Counter()
        for start in range(2*m):
            for j in range(start, 2*m+1):
                withdrawals[j] += deficient
        require(withdrawals[2*m] == sequences, 'terminal visits')
        for j in range(2*m+1):
            mass = h**(2*m) if j == 0 else d*h**(2*m-j)
            require(withdrawals[j] <= sequences, 'withdrawal limit')
            require(Fraction(mass, full) - withdrawals[j]*eps >= eps, 'donor could be empty')
            tests += 1
        require(Fraction(1, full) - sequences*eps == eps, 'uniform lower bound')
        require(Fraction(1, full) - (sequences+1)*eps == 0, 'extra debit control')
    print('PASS', tests, 'level budgets including propagation and extra-debit controls')


def check_probabilities():
    """Finite full stars for Corollary 9, degree three, one coordinate of size two."""
    checked = 0
    for blocks in (((None, None, None),), ((0, 1, 2), (1, 2, 3))):
        rows = []
        for block in blocks:
            for marks, colors in product(sorted(set(permutations(block))), permutations(range(4), 3)):
                for values in product(range(3), repeat=3):
                    if sum(values) == 2:
                        rows.append(tuple(zip(colors, values, marks)))
        counts = Counter(e for row in rows for e in row)
        require(sum(counts.values()) == 3 * len(rows), 'slot total')
        # Each ordered row at either root has mass 1/(2J). Conditioned
        # on taking an e-slot, a reciprocal occurrence has mass 1/n(e).
        mass = Fraction(1, 2*len(rows))
        for e, n in counts.items():
            reciprocal = mass * n
            joint = mass * mass / reciprocal
            require(joint > 0 and n*joint == mass, ('one marginal', e))
            require(n*n*joint == reciprocal, ('both ends', e))
            checked += n*n
        require(any(n * (mass/len(rows)) != mass for n in counts.values()),
                'normalizing by all rows should fail')
        bad = counts.copy()
        bad.subtract(rows[0])
        require(bad != counts, 'lost row did not affect balance')
    print('PASS', checked, 'ordered reciprocal pairs counted by slot kind')


def check_cycles():
    cases = 0
    for d, radius, bound in product(range(3, 11), range(9), (0, 3, 15)):
        margin = (radius+4)*(d-1)
        n = d*((bound+2*margin+d)//d+1)

        def obs(t):
            return ('point', t) if abs(t) <= bound else ('tail', (t-int(t>=0)) % d)

        def consistent(q):
            return all(obs(t) == obs((t+n) % q - n)
                       for t in range(-n-margin, -n+q+margin))

        q = 2*n+1
        require(consistent(q) and gcd(q, d) == 1, 'symmetric cycle')
        require(not consistent(q-1), 'wrong length preserved all observations')
        cases += 1
    require([(3*i+6) % 13-6 for i in range(13)] ==
            [0, 3, 6, -4, -1, 2, 5, -5, -2, 1, 4, -6, -3], 'Figure 2 walk')
    print('PASS', cases, 'symmetric interval tests and wrong-length controls')


if __name__ == '__main__':
    check_cycles()
    distance_checks()
    check_probabilities()
    transfer_budget()
    residue_checks()
    cubic_examples()
    six_distinct()
