"""Exact finite checks for Paper 6. Run python check_examples.py, also with -O.

These examples check arithmetic, local choices and a finite iteration.
They do not test the existence of infinite flows or minimal actions.
"""

from itertools import combinations, product
from math import comb, gcd


def check(condition, context):
    if not condition:
        raise AssertionError(context)


def residues(steps, modulus):
    """Walk the finite cyclic group from 0 using the given positive steps."""
    reached = {0}
    pending = [0]
    while pending:
        start = pending.pop()
        for step in steps:
            end = (start + step) % modulus
            if end not in reached:
                reached.add(end)
                pending.append(end)
    return reached


def check_joins():
    # The difference of the two steps for k is k. Thus the subgroup contains
    # min(J), and reducing modulo min(J) retains the entire divisibility test.
    families = 0
    for size in range(1, 13):
        for indices in combinations(range(1, 13), size):
            families += 1
            modulus = min(indices)
            expected = set(range(0, modulus, gcd(*indices)))
            for h in range(5):
                q = 2*h + 4
                steps = [k*p for k in indices for p in (q, q+1)]
                check(residues(steps, modulus) == expected, ("join", indices, q))
    check(families == 4095, "nonempty subsets")
    # For 6 and 10 the period is 2. Using copies 4 and 6 misses 2 modulo 12.
    check(2 in residues([24, 30, 40, 50], 12), "consecutive copies")
    check(2 not in residues([24, 36, 40, 60], 12), "even copies")
    print(f"{families} nonempty subsets of 1-12, each at five values of q")


def valid_start(values, k, capacity):
    return sum(values) == k and max(map(abs, values)) < capacity


def check_divisors():
    # Local signed outward values with divergence d and sample bound B_d=d+1.
    # Two slots determine the third. Use the same strict bound for every d|k.
    pairs = triples = 0
    for k in range(1, 13):
        divisors = [d for d in range(1, k+1) if k % d == 0]
        capacity = 1 + max((k//d)*(d+1) for d in divisors)
        for d in divisors:
            pairs += 1
            bound = d+1
            for x, y in product(range(-bound, bound+1), repeat=2):
                z = d-x-y
                if abs(z) > bound:
                    continue
                scaled = tuple((k//d)*v for v in (x, y, z))
                check(valid_start(scaled, k, capacity),
                      ("scaled divergence or slack", d, k, scaled))
                triples += 1
    check((pairs, triples) == (35, 2990), "divisor counts")
    # At k=2 the bound B_2+1 alone leaves no slack for twice (2,-1,0).
    check(not valid_start((4, -2, 0), 2, 4), "saturated edge")
    check(not valid_start((2, -1, 0), 2, 5), "unscaled divergence")
    print(f"{pairs} divisor pairs through 12 and {triples} signed triples")


def prefix_mask(selected, q):
    return sum(1 << j for j in selected) & ((1 << (q+1)) - 1)


def check_selections():
    configurations = pairs = 0
    for h in range(5):
        q = 2*h + 4
        rank = q + 2*h + 4
        masks = set()
        for size in range(h+1):
            for blocked in combinations(range(rank), size):
                eligible = [j for j in range(rank) if j not in blocked]
                # Allow the full signed divergence range independently of the
                # blocked positive labels. Other incident edges may contribute.
                for p, prescribed in product((q, q+1), range(-h, h+1)):
                    selected = eligible[:p-prescribed+1]
                    check(len(selected) >= 3 and len(selected)-1+prescribed == p,
                          ("residual", h, blocked, p, prescribed))
                    mask = prefix_mask(selected, q)
                    check(mask.bit_count() >= q+1-h, ("prefix", h, blocked, p))
                    masks.add(mask)
                    configurations += 1
        # Overlap depends only on the prefixes. All masks missing at most h
        # labels occur, so comparing the distinct masks covers every pair.
        check(len(masks) == sum(comb(q+1, i) for i in range(h+1)), ("masks", h))
        smallest = min((a & b).bit_count() for a, b in product(masks, repeat=2))
        check(smallest == q+1-2*h == 5, ("common labels", h, smallest))
        pairs += len(masks)**2
    # At h=1, p=6 and prescribed divergence 1, six labels suffice.
    # Arbitrary choices from twelve eligible labels can be disjoint.
    first, last = range(6), range(6, 12)
    check(set(first).isdisjoint(last) and prefix_mask(last, 6).bit_count() < 6,
          "unordered selection")
    check((configurations, pairs) == (253482, 1250654), "selection counts")
    print(f"{configurations} selections and {pairs} ordered prefix pairs for h=0-4")


def visits_all_layers(targets, start, k):
    layer = start
    visited = set()
    for step in range(k):
        visited.add(layer)
        layer = targets[1 + step % (len(targets)-1)][layer]
    return layer == start and len(visited) == k


def check_lifts():
    paths = 0
    for k, h in product(range(1, 13), range(5)):
        q = 2*h + 4
        rank = q + 2*h + 4
        # Label 0 represents an extra arrow. Every positive tree label advances.
        targets = {j: [(i + int(j != 0)) % k for i in range(k)]
                   for j in range(rank+1)}
        for j, ends in targets.items():
            check(sorted(ends) == list(range(k)), ("incoming lifts", k, j))
            layers = list(range(k))
            expected = layers[1:] + layers[:1] if j else layers
            check(ends == expected, ("layer shift", k, j))
        for start in range(k):
            # The common label may vary at every step. Cycle through the basis.
            check(visits_all_layers(targets, start, k), ("layer orbit", k, start))
            paths += 1
    check(paths == 390, "lift count")
    # A stationary lift is bijective but cannot visit both layers at k=2.
    check(not visits_all_layers({0: [0, 1], 1: [0, 1]}, 0, 2), "stationary lift")
    print(f"{paths} lifted paths for k=1-12 and h=0-4")


def fill(count, capacity, target):
    """Start at the lower bound and distribute increments in label order."""
    if abs(target) > count*capacity:
        raise ValueError("insufficient signed capacity")
    left = target + count*capacity
    row = []
    for _ in range(count):
        increment = min(left, 2*capacity)
        row.append(increment - capacity)
        left -= increment
    return tuple(row)


def check_updates():
    rows = balances = 0
    for h, ell, capacity in product(range(5), range(1, 5), range(1, 4)):
        q = 2*h + 4
        threshold = q+1+h+ell+2
        # Test the stated lower bound and the least D meeting it.
        degree = (threshold + ell + h + ell-1)//ell
        available = degree*ell - ell - h
        check(available-ell < threshold <= available, ("least D", h, ell))
        residual = (q+1+h)*capacity
        incoming = ell*capacity
        for count in sorted({threshold, available}):
            for reserve in (0, 1):
                free = count-reserve
                limit = free*capacity
                totals = {}
                previous = (-capacity,)*free
                for target in range(-limit, limit+1):
                    row = fill(free, capacity, target)
                    check(len(row) == free and sum(row) == target and
                          all(-capacity <= a <= b <= capacity for a, b in zip(previous, row)),
                          ("signed monotonicity", free, capacity, target))
                    totals[target] = sum(row)
                    previous = row
                    rows += 1
                # The incoming arrows matter only through their signed sum.
                fixed = reserve*capacity
                for r, total, value in product(range(-residual, residual+1),
                                               range(-incoming, incoming+1),
                                               range(-fixed, fixed+1)):
                    target = r + total - value
                    check(target in totals and totals[target] + value - total == r,
                          ("balance", h, ell, capacity, count, r, total, value))
                    balances += 1
        # With one fewer arrow than the threshold, the positive extreme
        # and a reserved outgoing value -C demand too much from the others.
        try:
            fill(threshold-2, capacity, residual+incoming+capacity)
        except ValueError:
            pass
        else:
            raise AssertionError(("insufficient reserve", h, ell, capacity))
    check((rows, balances) == (12996, 442692), "update counts")
    print(f"{rows} monotone rows and {balances} signed balances with or without a reserve")


def check_feedback():
    # Two vertices with h=0, ell=2, D=6, C=1. Each has twelve outgoing
    # arrows. The reserved arrow and the middle adjustable arrow go to
    # the other vertex. The remaining ten go to the boundary.
    values = (-1, 0, 1)
    states = list(product(values, repeat=2))
    cases = 0
    for fixed, residual in product(states, product(range(-5, 6), repeat=2)):
        def update(state):
            return tuple(fill(11, 1, residual[i] + fixed[1-i] + state[1-i] - fixed[i])
                         for i in range(2))

        def step(state):
            return tuple(row[5] for row in update(state))

        current = (-1, -1)
        for _ in range(5):  # At most four strict increases of the two entries.
            following = step(current)
            if following == current:
                break
            check(all(a <= b for a, b in zip(current, following)), ("iteration", current))
            current = following
        check(step(current) == current, ("stabilization", fixed, residual))
        for state in states:
            if step(state) == state:
                check(all(a <= b for a, b in zip(current, state)), ("least", current, state))
        for i, row in enumerate(update(current)):
            divergence = sum(row) + fixed[i] - fixed[1-i] - current[1-i]
            check(divergence == residual[i], ("feedback balance", fixed, residual))
        if fixed == residual == (0, 0):
            check(step((-1, 1)) == (1, -1) and step((1, -1)) == (-1, 1),
                  "an arbitrary start need not stabilize")
        cases += 1
    check(cases == 1089, "feedback case count")
    print(f"{cases} two-vertex feedback systems with one reserved arrow per vertex")


if __name__ == "__main__":
    check_joins()
    check_divisors()
    check_selections()
    check_lifts()
    check_updates()
    check_feedback()
    print("PASS including negative controls")
