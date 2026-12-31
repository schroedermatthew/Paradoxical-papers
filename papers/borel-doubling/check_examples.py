"""Finite checks for Paper 7. Run with python check_examples.py.

Only the standard library is needed. The checks concern finite paths, stars,
past trees and inequalities. They do not test determinacy or Borel selection.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import ceil, comb, factorial


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def cutoff_identity(path, shift=True):
    """Read one path from left to right. A step is (direction, height gain
    along the arrow). Blank edges can be tested in either direction.
    """
    heights = [0]
    for sign, gain in path:
        heights.append(heights[-1] + sign * gain)
    for cutoff in range(min(heights) - 1, max(heights) + 2):
        balance = [0] * len(heights)
        for i, (sign, gain) in enumerate(path):
            tail, head = (i, i + 1) if sign == 1 else (i + 1, i)
            at_head = cutoff - heights[head]
            at_tail = cutoff - heights[tail] - (gain if shift else 0)
            target = heights[-1] - heights[head]
            balance[head] += sign * (target <= at_head)
            balance[tail] -= sign * (target <= at_tail)
        expected = [0] * len(heights)
        if heights[-1] <= cutoff:
            expected[0] -= 1
            expected[-1] += 1
        if balance != expected:
            return False
    return True


def check_cutoffs():
    steps = list(product((-1, 1), (0, 1, 3)))
    count = 0
    for length in range(5):
        for path in product(steps, repeat=length):
            check(cutoff_identity(path), ("cutoff", path))
            count += 1
    check(count == 1555, "missing paths")
    check(not cutoff_identity([(1, 1)], shift=False), "unshifted tail accepted")

    # Every incoming n-subset can lie on a weak upper median side. Testing
    # the smallest lower side suffices, since adding colors only helps.
    stars = 0
    for n in (2, 3):
        palette = range(4 * n + 1)
        lower = [set(row) for row in combinations(palette, 2 * n + 1)]
        for chosen in combinations(palette, n):
            for row in lower:
                check(len(row.difference(chosen)) >= n + 1, ("median", chosen, row))
                stars += 1
        check(len(set(range(2 * n)).difference(range(n))) < n + 1,
              "a smaller median side sufficed")

    # Reachable integral values in a finite box, starting just before -R.
    # At the threshold k=n the rank bijection allows a positive fixed tail.
    cases = 0
    box = range(-8, 9)
    for n in range(2, 9):
        fixed = {b for b in box if n * b <= (n + 1) * b - 1}
        check(fixed == set(range(1, 9)), ("fixed tail", n))
        for k, radius in product(range(1, n + 1), range(6)):
            possible = {0}
            for t in range(-radius, radius + 1):
                allowance = k if t < radius else -1
                possible = {b for a in possible for b in box
                            if n * b <= (n + 1) * a + allowance}
                if k < n:
                    check(possible and max(possible) <= 0, ("recurrence", n, k, t))
            check(bool(possible & fixed) == (k == n and radius > 0),
                  ("stabilization", n, k, radius))
            cases += 1
    print(count, "paths,", stars, "median choices,", cases, "cutoff recurrences")


def patch_totals(star, internal, time, gain, invert=True, shift=True):
    """Compare raw boundary terms with adjusted terms on all incidences.
    Slots 2i and 2i+1 are inverses. Entries -1, 0, 1 mean in, blank, out.
    The integer tables depend on both time and sign.
    """
    def blank(q, slot):
        return (q + 2 * (slot // 2) + 1) * (-1) ** slot

    def arrow(q, direction):
        return (direction + 1) * (q - 2)

    raw = adjusted = 0
    for slot, sign in enumerate(star):
        if slot != internal:
            if sign == 0:
                raw -= blank(time, slot)
            elif sign == 1:
                raw -= arrow(time - gain, slot)
            else:
                raw += arrow(time, slot ^ 1)
        if sign == -1:
            adjusted += arrow(time, slot ^ 1) - blank(time, slot ^ int(invert))
        elif sign == 1:
            q = time - gain
            adjusted -= arrow(q, slot) - blank(q + gain if shift else q, slot)
    return raw, adjusted


def check_signed_slots():
    # One higher level, three generator pairs. Join slots 0 and 1 across
    # the internal edge. Every star has exactly one outgoing arrow.
    stars = [s for s in product((-1, 0, 1), repeat=6) if s.count(1) == 1]
    count = 0
    for time, gain, sign in product((-2, 0, 3), (1, 3, 7), (-1, 0, 1)):
        left = [patch_totals(s, 0, time, gain) for s in stars if s[0] == sign]
        right = [patch_totals(s, 1, time - sign * gain, gain)
                 for s in stars if s[1] == -sign]
        for (a, b), (c, d) in product(left, right):
            check(a + c == b + d, ("boundary", time, gain, sign, a, b, c, d))
            count += 1
    check(count == 9 * (80**2 + 2 * 32 * 80), "missing two-vertex patches")
    # The same arrow comes out on the left and enters on the right.
    for error in ({"shift": False}, {"invert": False}):
        a, b = patch_totals((1, 0, 0, 0, 0, 0), 0, 2, 1, **error)
        c, d = patch_totals((1, -1, 0, 0, 0, 0), 1, 1, 1, **error)
        check(a + c != b + d, ("incorrect slot convention accepted", error))

    pairs = 0
    both_cheap = True
    for cap in (1, 2, 3):
        largest = 0
        # Determine the fourth sign by equality of pair sums.
        for a, b, c in product(range(-10, 11), repeat=3):
            d = a + b - c
            if max(a, b) > cap or min(c, d) < -cap:
                continue
            v, w = max(a, b), min(c, d)
            check(w <= v, ("outgoing cost exceeds incoming maximum", a, b, c, d))
            both_cheap &= max(c, d) <= v
            check(max(a, b) >= (a + b + 1) // 2 and min(c, d) <= (a + b) // 2,
                  ("half-integral rounding", a, b, c, d))
            largest = max(largest, abs(a), abs(b), abs(c), abs(d))
            pairs += 1
        check(largest == 3 * cap, ("threefold bound or sharpness", cap))
    # Requiring both outgoing signs to be cheap would fail at equal sums.
    check(not both_cheap, "outgoing maximum control")
    print(count, "two-vertex patches,", pairs, "equal-sum pairs")


def check_integer_medians():
    # A synthetic higher level with epsilon_j=1/16, T=1 and W=16.
    # Reserve any pair for the outgoing arrow. Every remaining expensive
    # pair can contribute its maximum A on one incoming sign. The patch
    # bounds the sum of these chosen values by T*W.
    def two_cheap(values, reserved):
        expensive = sum(v for i, v in enumerate(values) if i != reserved and v > 1)
        return expensive > 16 or sum(v <= 1 for v in values) >= 2

    palettes = 0
    for values in combinations_with_replacement((-1, 0, 1, 2), 19):
        for reserved in range(len(values)):
            check(two_cheap(values, reserved), ("cheap pairs", values, reserved))
            palettes += 1
    check(palettes == 19 * comb(22, 3), "missing reserved pairs")
    check(not two_cheap((0,) + (2,) * 9, 1), "insufficient palette accepted")

    # M is the median of the pair maxima. Compare the original singleton
    # inequality to the increment bound at the largest possible new M.
    def largest_median(n, k, previous, allowance, epsilon):
        rhs = (n + 1) * previous + allowance + epsilon * (k - previous)
        return rhs // n

    steps = 0
    for n in range(2, 31):
        epsilon = Fraction(1, 4 * n)
        for k in range(1, n):
            for previous, allowance in product(range(-4 * n, 1), (k, -1)):
                weight = k - previous
                current = largest_median(n, k, previous, allowance, epsilon)
                growth = (1 - epsilon) * previous + allowance + epsilon * k
                check(n * (current - previous) <= growth < n * (current + 1 - previous),
                      ("median increment", n, k, previous, allowance))
                check(k - current >= weight and (allowance != -1 or current < previous),
                      ("monotonicity or stabilization", n, k, previous, allowance))
                steps += 1
    # At k=n the zero median can rise to one. If epsilon*k reaches one,
    # stabilization at zero is possible even with the terminal allowance.
    check(largest_median(2, 2, 0, 2, Fraction(1, 8)) == 1, "threshold control")
    check(largest_median(3, 2, 0, -1, Fraction(1, 2)) == 0, "terminal error control")
    print(palettes, "reserved pairs,", steps, "integer median steps for 2 <= n <= 30")


def record_step(n, k, depth, previous, denominator):
    # The largest admissible integer ceil(b(t)) when the error term is
    # (k + depth)/denominator. 'previous' is floor(b(t-1)).
    def upper(allowance):
        scaled = ((n + 1) * previous + allowance) * denominator + k + depth
        return scaled // (n * denominator)

    if depth <= k:
        return upper(k) <= 0 and upper(-1) < previous
    return upper(k) < -depth


def check_records():
    count = 0
    for n in range(2, 31):
        for k in range(1, n):
            for depth in range(4 * n + 1):
                # Before the first deep drop, allow every nonpositive
                # preceding floor consistent with the record. After it the
                # preceding floor must itself attain the new record.
                options = range(-depth, 1) if depth <= k else (-depth,)
                for previous in options:
                    check(record_step(n, k, depth, previous, 4 * n),
                          ("record", n, k, depth, previous))
                    count += 1
    check(not record_step(2, 1, 2, -2, 2), "oversized error accepted")
    print(count, "signed median record steps for 2 <= n <= 30")


def check_delays():
    # Synthetic data (number of vertices, height spread) for four levels.
    # Scale each palette inequality by 1/epsilon_j to keep it integral.
    cases = 0
    for n in (2, 3, 5):
        heights = [1]
        costs = [2 * (4 * n + 1) * 3 * (n + 3)]
        patches = [(1, 0), (4, 3), (3, 1), (7, 8)]
        for j, (size, spread) in enumerate(patches, start=1):
            gain = spread + 2 + max(heights)
            for delta, older in product(range(-spread, spread + 1), heights):
                local = delta - gain  # relative to current induction step
                check(max(local, local + 1, local + older) < 0,
                      ("future dependence", n, j, delta, older))
                cases += 1
            cap = n + 3 + 2 * size + size * sum(costs)
            scale = (4 * n) * 2**j
            pairs = cap * scale + 3
            epsilon = Fraction(1, 4 * n)
            charge = size * (1 + epsilon + sum(costs))
            price = epsilon / 2**j
            check(charge <= cap < (pairs - 2) * price, ("palette", n, j))
            check((pairs - 3) * price <= cap, "undersized palette accepted")
            costs.append(2 * pairs * 3 * cap)
            heights.append(gain)
            # Omitting the delay beyond spread+max(old heights) would
            # refer back to the current step on the farthest boundary.
            check(spread - (gain - 2) + max(heights[:-1]) == 0,
                  "zero-delay control")
    print(cases, "earlier-step dependencies and 12 signed palette thresholds")


def odd_pairs(parent, parity=1):
    paths = [{0}]
    for vertex in range(1, len(parent)):
        paths.append(paths[parent[vertex]] | {vertex})
    past = [sum(x in path for path in paths) for x in range(len(parent))]
    used = []
    for x in range(len(parent)):
        row = [v for v, p in enumerate(parent) if p == x and past[v] % 2 == parity]
        if len(row) % 2:
            row.append(x)
        for a, b in zip(row[::2], row[1::2]):
            if not 1 <= len(paths[a] ^ paths[b]) <= 2:
                return False
            used.extend((a, b))
    # Only the root can be passed up out of this finite past.
    return sorted(used) == list(range(len(parent) % 2, len(parent)))


def check_pasts():
    count = 0
    for size in range(1, 9):
        for row in product(*(range(i) for i in range(1, size))):
            check(odd_pairs((-1,) + row), ("odd past", row))
            count += 1
    check(count == sum(factorial(i) for i in range(8)), "missing increasing trees")
    check(not odd_pairs((-1, 0), parity=0), "even child accepted")
    print(count, "increasing rooted trees through eight vertices")


def check_exchanges():
    count = 0
    for radius in (1, 2, 3):
        legs = [(a, b) for a in range(radius) for b in range(radius - a)]
        blocked = set()
        for (a, b), (c, d) in product(legs, repeat=2):
            if max(a + d, b + c) > radius:
                blocked.add((a, b, c, d))
            count += 1
        expected = {(2, 0, 0, 2), (0, 2, 2, 0)} if radius == 3 else set()
        check(blocked == expected, ("opposite crossings", radius, blocked))
    # Dropping either length test admits a forbidden exchange.
    check({a + d for a, b, c, d in blocked} == {0, 4}
          and {b + c for a, b, c, d in blocked} == {0, 4}, "one-sided control")
    print(count, "ordered pairs of opposite crossings at radii one to three")


def signed_stalls(n, short, end_capacity=1):
    """Check the local inequalities of §15.4 with bounded signed counts.

    Keep the least possible incoming flow and the greatest outgoing flow
    for each pair of relevant totals. Only these extrema can make the
    divergence inequality easiest to satisfy.
    """
    rows = set()
    for first, middle, last, back_last, back in product(
            range(2), range(1 if short else 5), range(2), range(2), range(5)):
        ell = last - back_last
        p = first + middle + ell - back
        u = min(p, middle + ell)
        k = (0 if p <= 0 else 5 if ell >= 1 else 4 if u >= 2 else
             3 if u >= 1 and p >= 2 else 2 if u >= 1 else 1)
        check(p <= first + u, ("signed input", p, u, first))
        rows.add((k, p, first, last, u, ell))

    def totals(count, options, cap, extreme):
        best = {(0, 0): 0}
        for _ in range(count):
            new = {}
            for (a, b), p in best.items():
                for c, d, q in options:
                    if a + c <= cap:
                        key = (a + c, b + d)
                        new[key] = extreme(new.get(key, p + q), p + q)
            best = new
        return best

    stalled = set()
    for k in range(1, 6):
        ins = {(l, u, p) for s, p, f, l, u, e in rows if s >= k}
        outs = {(f, e, p) for s, p, f, l, u, e in rows if s <= k}
        incoming = totals(n, ins, end_capacity, min)
        outgoing = totals(n+1, outs, 1, max)
        if any(u - e <= 1 and p <= q for (_, u), p in incoming.items()
               for (_, e), q in outgoing.items()):
            stalled.add(k)
    return stalled


def check_signed_scores():
    for n in range(2, 6):
        check(not signed_stalls(n, True), ("radius two", n))
        if n >= 3:
            check(not signed_stalls(n, False), ("radius three", n))
    check(2 in signed_stalls(2, False), "binary obstruction lost")
    check(5 in signed_stalls(2, True, 2), "duplicate final arrival not detected")
    print("35 signed score increases, binary and final-arrival controls")


def score(n, last, middle, first):
    if last:
        return 4 if n == 2 else 5
    if middle >= 2:
        return 3 if n == 2 else 4
    if middle:
        return 3 if n >= 3 and first else 2
    return int(first > 0)


def check_scores():
    layouts = expected = 0
    stalled = set()
    for n in range(2, 6):
        # Assume no positive output carries a last step. Each incoming
        # middle traversal consumes an opposed output. At least one
        # positive output must remain, so the sum of middles is at most n.
        records = [r for r in product(range(2), range(n + 1), range(2)) if any(r)]
        for inputs in combinations_with_replacement(records, n):
            last, middle, first = map(sum, zip(*inputs))
            if last > 1 or middle > n:
                continue
            level = min(score(n, *r) for r in inputs)
            flow = last + middle + first
            slots = n + 1 - middle
            # Test the minimal allocations. At least flow-last outgoing
            # middles and at least flow positive traversals are required.
            # Discard extras, replacing a missing middle with the unique
            # possible first step on slot zero (up to output permutation).
            # Scores are monotone when adding traversals.
            for start in range(last + 1):
                amount = flow - start
                expected += comb(amount + slots - 1, slots - 1)
                for row in combinations_with_replacement(range(slots), amount):
                    best = max(score(n, 0, row.count(i), int(start and i == 0))
                               for i in range(slots))
                    if best <= level:
                        marked = last and any(not ends and mids for ends, mids, _ in inputs)
                        check(n == 2 and marked and best == level,
                              ("score failed to increase", n, inputs, start, row))
                        stalled.add(level)
                    layouts += 1
    check(layouts == expected and stalled == {2, 3}, ("binary stalls", stalled))
    # With inputs L, M, M at n=3, omitting the required extra traversal
    # would leave M, M on the two available outputs and tie at score two.
    check(score(3, 0, 1, 0) == 2 < score(3, 0, 1, 1), "missing start control")
    print(layouts, "local allocations for 2 <= n <= 5, binary stalls at 2 and 3")


def binary_meetings(extra_slot=False):
    """Overestimate the possible score transitions at a binary meeting.

    Each positive input records (last, middle, first) as in check_scores.
    Every input middle ends at a distinct one of three outgoing neighbors.
    """
    records = [r for r in product(range(2), range(4), range(2)) if any(r)]
    for inputs in combinations_with_replacement(records, 2):
        last, middle, first = map(sum, zip(*inputs))
        if last > 1 or middle > 3:
            continue
        a, b = sorted(score(2, *r) for r in inputs)
        # A positive last output wins the highest score. Ignore any mark
        # in this case, making both the local and the layer tests harder.
        yield a, b, score(2, 1, 0, 0), False

        # Otherwise every incoming middle ends on an opposed excursion.
        # Each consumes a distinct outgoing edge of flow zero. Its return
        # and every incoming first must each use one positive output middle.
        slots = 3 - middle + int(extra_slot)
        if slots == 0:
            continue
        marked = bool(last and any(not ends and mids for ends, mids, _ in inputs))
        for row in combinations_with_replacement(range(slots), middle + first):
            # Additional middles only matter through multiplicity two.
            # At least one middle is compulsory, so a further first cannot
            # change the best score. Allow even unused slots to get extras.
            for extra in product(range(3), repeat=slots):
                best = max(score(2, 0, row.count(i) + extra[i], 0) for i in range(slots))
                yield a, b, best, marked


def check_binary_density():
    weights = {2: 0, 3: 2, 4: 6}

    def valid(a, b, out, marked, penalty=5):
        return 2 * (weights[out] + penalty * marked) >= 4 + weights[a] + weights[b]

    layouts = 0
    transitions = set()
    for a, b, out, marked in binary_meetings():
        layouts += 1
        check(out >= 2, ("first binary layer", a, b, out, marked))
        if a >= 2:
            check(valid(a, b, out, marked), ("binary weight", a, b, out, marked))
            transitions.add((a, b, out, marked))
    check({(2, 2, 3, False), (2, 4, 2, True), (3, 4, 4, False)} <= transitions,
          "missing tight binary cases")
    check(any(not valid(*row, penalty=4) for row in transitions),
          "smaller mark penalty accepted")
    check(any(a >= 2 and not valid(a, b, out, marked)
              for a, b, out, marked in binary_meetings(extra_slot=True)),
          "reusing an excursion slot accepted")

    # Minimize the sum of the marked fractions over complete binary trees,
    # keeping each possible root score. Each child contributes half its sum.
    # The maximum fraction is at least this average over the layers.
    costs = {s: Fraction(0) for s in weights}
    for height in range(1, 33):
        costs = {s: min(marked + (costs[a] + costs[b]) / 2
                        for a, b, out, marked in transitions if out == s)
                 for s in weights}
        check(5 * min(costs.values()) >= 2 * height - 6, ("binary layers", height, costs))

    # A level splits into blocks of size 2^r. Use the smallest permitted
    # number of layers, since the bound increases with that number.
    def guaranteed(size, layers):
        return ceil(Fraction((2 * layers - 6) * size, 5 * layers))

    for r in range(65):
        size = 2**r
        check(guaranteed(size, 6 * size + 1) == (2 * size + 4) // 5,
              ("binary rounding", r))
    check(guaranteed(8, 48) == 3 and guaranteed(8, 49) == 4,
          "nonstrict layer bound accepted")
    print(layouts, "binary allocations,", len(transitions), "weighted transitions,",
          "32 tree heights and 65 depth roundings for the 2/5 bound")


if __name__ == "__main__":
    check_cutoffs()
    check_signed_slots()
    check_integer_medians()
    check_records()
    check_delays()
    check_pasts()
    check_exchanges()
    check_signed_scores()
    check_scores()
    check_binary_density()
    print("PASS including negative controls. Finite checks only.")
