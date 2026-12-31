"""Finite checks of the delayed copy counts. Run with standard-library Python 3."""

from functools import cache
from itertools import combinations, permutations, product


def require(test, message):
    if not test:
        raise AssertionError(message)


def threshold(d, m, r):
    h = d - 1
    if r == 0:
        return 0
    if r == 1:
        return (h**(2*m) - 1) // d
    return h * (h**(2*m) - 1) // (h*h - 1)


@cache
def stars(d, excluded=None):
    """All h-element color sets, excluding a prescribed parent color if present."""
    return tuple(combinations([i for i in range(d+1) if i != excluded], d-1))


def extreme(values, excluded, operation):
    return operation(sum(values[i] for i in star)
                     for star in stars(len(values)-1, excluded))


def next_list(k, values, operation):
    return tuple(k - extreme(values, i, operation) for i in range(len(values)))


def initial_lists(d, k, prefix=(), remaining=None):
    """Permute colors together. Only the largest d entries count toward the cap."""
    if not prefix:
        for least in range(k//d + 1):
            yield from initial_lists(d, k, (least,), k)
        return
    slots = d + 1 - len(prefix)
    if not slots:
        yield prefix
        return
    for value in range(prefix[-1], remaining//slots + 1):
        yield from initial_lists(d, k, prefix + (value,), remaining - value)


def check_first_step(d, k, a, b):
    q, r = divmod(k, d)
    require(sum(a[1:]) <= k, "illegal initial list")
    require(sum(a) <= k + q, "initial total")
    if r == 0:
        return
    if max(a) <= q:
        require(min(b) >= q+r, "uniform branch")
    else:
        require(min(b) >= q+1, "positive branch")
        if r >= 2:
            require(sum(v >= q+2 for v in b) >= r, "too few large entries")


def feasible(d, m, k, a):
    # Smaller b never hurts a target. Larger a never hurts a source.
    # Thus optimizing each coordinate in turn tests all possible continuations.
    for i in range(m):
        b = tuple(max(0, value) for value in next_list(k, a, min))
        if i == 0:
            check_first_step(d, k, a, b)
        if i+1 < m:
            a = next_list(k, b, max)
            if min(a) < 0:
                return False
    return extreme(b, None, max) <= k


def check_games():
    cases = lists = 0
    for d, m in ((3, 1), (3, 2), (4, 1), (5, 1)):
        limit = max(d*threshold(d, m, r)+r for r in range(d)) + d
        for k in range(limit+1):
            q, r = divmod(k, d)
            found = False
            for a in initial_lists(d, k):
                lists += 1
                found |= feasible(d, m, k, a)
            require(found == (q >= threshold(d, m, r)), (d, m, k, found))
            cases += 1
    print(f"PASS {cases} retained games, {lists} legal sorted initial lists")


def check_monotonicity():
    cases = 0
    for d, m in product(range(3, 12), range(1, 6)):
        for r in range(1, d):
            q = threshold(d, m, r)
            k = d*q+r
            # Distribute r increments among 1 to r colors. Include the
            # uniform branch and a coordinatewise smaller list in each test.
            for width in range(r+1):
                values = [q]*(d+1)
                if width:
                    for index in range(r):
                        values[index % width] += 1
                a = tuple(sorted(values))
                smaller = (a[0]-1,) + a[1:]
                for i in range(m):
                    b = next_list(k, a, min)
                    larger = next_list(k, smaller, min)
                    if i == 0:
                        check_first_step(d, k, a, b)
                        check_first_step(d, k, smaller, larger)
                    require(all(x <= y for x, y in zip(b, larger)), "source order")
                    if i+1 < m:
                        a = next_list(k, b, max)
                        smaller = next_list(k, larger, max)
                        require(all(x >= y for x, y in zip(a, smaller)), "target order")
                require(extreme(b, None, max) <= extreme(larger, None, max),
                        "terminal order")
                cases += 1
    print(f"PASS {cases} initial list pairs and monotone signed continuations")


def check_recurrences():
    cases = 0
    for d, m in product(range(3, 12), range(1, 6)):
        h = d-1
        for r in range(1, d):
            bound = threshold(d, m, r)
            for q in (bound-1, bound, bound+1):
                k = d*q + r
                special = tuple(int(r >= 2 and i < r) for i in range(d+1))
                a = tuple(q+s for s in special)
                require(sum(a)-min(a) <= k, "initial cap")
                # Signed continuation preserves lower bounds even if a cap
                # becomes negative. At and above the bound check legality too.
                for i in range(m):
                    b = next_list(k, a, min)
                    if r == 1:
                        base = (h**(2*i+1)+1)//d
                    else:
                        base = (h**(2*i+2)-1)//(h*h-1)
                    require(b == tuple(q+base+s for s in special), "outgoing list")
                    if q >= bound:
                        require(min(a+b) >= 0 and max(a+b) <= k, "illegal weight")
                    if i+1 < m:
                        a = next_list(k, b, max)
                require(k - extreme(b, None, max) == q-bound, "terminal slack")
                cases += 1
    print(f"PASS {cases} recurrence checks at and either side of the predicted bound")


def check_boundaries():
    cases = 0
    for d, m in product(range(3, 12), range(1, 6)):
        h = d-1
        for r in range(1, d):
            q = threshold(d, m, r)
            k = d*q+r
            # Without color preferences, child subtrees can realize independent
            # extrema. The affine formula is checked at both endpoints.
            low, high = q, q+1
            for depth in range(1, 2*m+1):
                low, high = k-h*high, k-h*low
                size = h**depth
                if depth % 2:
                    base = q + r*(size+1)//d
                    expected = (base-size, base)
                else:
                    base = q - r*(size-1)//d
                    expected = (base, base+size)
                require((low, high) == expected, "wrong residual formula")
                if depth < 2*m:
                    require(low >= 0 and high <= k, "interior range")
            # In a minimizing completion a T_0 boundary edge gets an extra
            # exactly when its color is special. For an ordinary color include
            # all r special colors on the other d-1 edges of the T_0 star.
            minima = tuple(int(i < r) for i in range(d+1))
            for _ in range(2*m-1):
                minima = tuple(extreme(minima, i, min) for i in range(d+1))
            extras = extreme(minima, None, min)
            require(low + extras == 0, "minimum terminal deficit")
            require(high <= k, "terminal capacity")
            require(low + extras - 1 < 0, "one unit below the bound")
            cases += 1
    print(f"PASS {cases} exact boundary minima and unrestricted interior ranges")


def check_repairs():
    cases = moved = 0
    for d, m in product(range(3, 7), range(1, 4)):
        colors = range(d+1)
        h = d-1
        for r in range(1, d):
            q = threshold(d, m, r)
            k = d*q+r
            for phase in range(d+1):
                # Build an explicit colored terminal ball, represented by its
                # boundary colors in depth-first order. Parent colors never recur
                # at the same star. Each boundary edge has a distinct T_0.
                boundary = [None]
                for depth in range(2*m):
                    children = []
                    for index, parent in enumerate(boundary):
                        order = [(j+phase+index+depth) % (d+1) for j in colors]
                        children.extend([j for j in order if j != parent][:h])
                    boundary = children
                extras, omitted = [], []
                for index, color in enumerate(boundary):
                    missing = (index+phase) % (d+1)
                    if missing == color:
                        missing = (missing+1) % (d+1)
                    omitted.append(missing)
                    present = [j for j in colors if j != missing]
                    extras.append(set(present[:r]))

                def propagate():
                    weights = [q + (c in group) for c, group in zip(boundary, extras)]
                    for depth in range(1, 2*m+1):
                        weights = [k-sum(weights[j:j+h]) for j in range(0, len(weights), h)]
                        if depth < 2*m:
                            require(min(weights) >= 0, "negative interior load")
                    return weights[0]

                deficit = propagate()
                count = sum(c in group for c, group in zip(boundary, extras))
                require(0 <= deficit <= count, "cannot remove enough extras")
                require(deficit == q-r*(h**(2*m)-1)//d+count, "deficit identity")
                remaining = deficit
                for index, (color, group) in enumerate(zip(boundary, extras)):
                    if not remaining:
                        break
                    if color not in group:
                        continue
                    missing = omitted[index]
                    other = next(j for j in colors if j != missing and j not in group)
                    group.remove(color)
                    group.add(other)
                    require(len(group) == r and missing not in group, "invalid transfer")
                    remaining -= 1
                    moved += 1
                require(remaining == 0 and propagate() == 0, "repair failed")
                cases += 1
    require(moved > 0, "no transfers exercised")
    print(f"PASS {cases} constructed terminal balls, {moved} extras redirected")


def check_controls():
    expected = {(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 1, 1)}
    require(set(initial_lists(3, 2)) == expected, "small list control")
    require(not feasible(3, 1, 2, (0, 0, 1, 1)), "full degree cap ignored")
    require(feasible(3, 1, 4, (1, 1, 1, 1)), "valid list rejected")
    # Ignoring the color rule can leave a deficit of -3 at d=4, m=1, r=3.
    require(threshold(4, 1, 3)-3*(9-1)//4 == -3, "missing color control")
    try:
        check_first_step(4, 3, (0, 0, 1, 1, 1), (1, 1, 1, 2, 2))
    except AssertionError as error:
        require(str(error) == "too few large entries", "wrong failed predicate")
    else:
        raise AssertionError("accepted damaged outgoing list")
    print("PASS hand-enumerated list, feasible/infeasible, color and damaged-list controls")


def check_charges_and_colors():
    cases = wrong = star_cases = 0
    for d, m in product(range(3, 12), range(1, 6)):
        h = d-1
        a = [d*h**(2*m-1-2*j) for j in range(m)]
        t = [h**(2*m)] + [d*h**(2*m-2*j) for j in range(1, m+1)]
        require(h*a[0] == d*t[0], "initial balance")
        require(all(a[j-1] == h*t[j] for j in range(1, m+1)), "forward slots")
        require(all(h*a[j] == t[j] for j in range(1, m)), "backward slots")
        require(sum(t)-sum(a) == 1 and t[-1] == d, "charge difference")
        modulus = d*d
        require(d*t[-1] % modulus == 0, "terminal charge")
        for k in range(1, 3*d+1):
            value = k*d*(sum(t)-sum(a)) % modulus
            require((value == 0) == (k % d == 0), "charge order")
            wrong += (value % d == 0) != (k % d == 0)
            cases += 1

    for d in range(3, 12):
        extra = list(range(4, d+2))
        for side, origin in product((0, 1), ("R", "J")):
            # Local numbering puts the terminal's added color at 2.
            incoming = 1 if origin == "R" else 3-side
            for colors in ([2, 1] + extra, [2+side, incoming] + extra):
                require(len(colors) == len(set(colors)) == d, "auxiliary degree")
                require(set(colors) <= set(range(1, d+2)), "palette")
                star_cases += 1
            if origin == "J":
                require(len(set([2, 2] + extra)) < d, "color collision control")
    require(wrong > 0, "smaller modulus failed to lose information")
    print(f"PASS {cases} charge tests, {wrong} errors modulo d, "
          f"{star_cases} auxiliary stars with collision controls")


def cycle_stars(d):
    return tuple(tuple(c for c in range(d+1) if c not in (i, (i+1) % (d+1)))
                 for i in range(d+1))


def check_cycle():
    cases = games = ordered_lists = 0
    for d in range(3, 12):
        h = d-1
        palette = range(d+1)
        terminal = cycle_stars(d)
        cover_size = (d+2)//2
        require(all(len(star) == h for star in terminal), "terminal size")
        require(all(sum(c in star for star in terminal) == h for c in palette),
                "unequal terminal multiplicities")
        require((d+1)*(1-d) % (d*d) == 1, "charge normalization")
        for r in range(1, d):
            # Minimize the largest number of preferred colors seen at a terminal.
            worst, chosen = min((max(len(set(star).intersection(group))
                                     for star in terminal), group)
                                for group in combinations(palette, r))
            drop = int(r >= cover_size)
            require(worst == r-drop, "wrong cycle cover")
            for m in range(1, 6):
                q = threshold(d, m, r)-drop
                k = d*q+r
                require(q >= threshold(d, m, 1), "interior weights")
                minima = tuple(int(i in chosen) for i in palette)
                for _ in range(2*m-1):
                    minima = tuple(extreme(minima, i, min) for i in palette)
                extras = min(sum(minima[i] for i in star) for star in terminal)
                require(q-r*(h**(2*m)-1)//d+extras == 0, "cycle terminal deficit")
                cases += 1

    # An arbitrary color permutation need not preserve the cycle.
    # Test every ordering of each legal sorted initial list.
    for d, limit in ((3, 10), (4, 15)):
        terminal = cycle_stars(d)
        for k in range(limit+1):
            q, r = divmod(k, d)
            found = False
            for a in initial_lists(d, k):
                for ordered in set(permutations(a)):
                    b = tuple(max(0, value) for value in next_list(k, ordered, min))
                    found |= all(sum(b[i] for i in star) <= k for star in terminal)
                    ordered_lists += 1
            require(found == (q >= threshold(d, 1, r)-int(2*r >= d+1)),
                    ("cycle game", d, k))
            if d == 3:
                require(found == (k == 0 or k >= 3), "cubic cycle threshold")
            games += 1
    heavy = (3, 2, 3, 2)
    require(max(sum(heavy[i] for i in star) for star in cycle_stars(3)) == 5
            and extreme(heavy, None, max) == 6, "unrestricted star control")
    print(f"PASS {cases} cycle bounds, {games} one-level games, "
          f"{ordered_lists} ordered initial lists covered")


def check_eventual():
    cases = wrong = 0
    for d, bound in product(range(2, 24), range(1, 16)):
        s = d//2
        start = s*(d*bound-1)
        # Above one full block the offset repeats and the baseline increases.
        for k in range(start, start+d):
            a = (k+s)//d
            offset = abs(k-d*a)
            require(a >= offset*bound, "negative multiplicity")
            require(d*a+offset >= k >= d*a-offset, "coverage and capacity")
            cases += 1
        k = start-1
        a = (k+s)//d
        wrong += a < abs(k-d*a)*bound
    require(wrong > 0, "smaller baseline control")
    print(f"PASS {cases} eventual rounding cases, "
          f"{wrong} insufficient baselines one step earlier")


if __name__ == "__main__":
    check_controls()
    check_games()
    check_monotonicity()
    check_recurrences()
    check_boundaries()
    check_repairs()
    check_charges_and_colors()
    check_cycle()
    check_eventual()
