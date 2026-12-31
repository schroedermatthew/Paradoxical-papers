"""Exact finite checks for optimal pieces. Run with python -B check_examples.py.

Only the standard library is needed. The checks cover printed numbers, tables
and finite counting arguments. They do not construct the motions and do not
replace the proofs, which have been checked with Lean.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def scale(k, x):
    return tuple(k*a for a in x)


def add(x, y, k=1):
    return tuple(a+k*b for a, b in zip(x, y, strict=True))


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def apply(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def multiply(a, b):
    return tuple(apply(transpose(b), row) for row in a)


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * a * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]) if a)


def rank(rows):
    rows, count = [list(map(Q, r)) for r in rows], 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(count, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[count], rows[pivot] = rows[pivot], rows[count]
        for i in range(count+1, len(rows)):
            k = rows[i][j] / rows[count][j]
            rows[i] = [a - k*b for a, b in zip(rows[i], rows[count])]
        count += 1
    return count


def qmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def star(x):
    return (x[0], -x[1], -x[2], -x[3])


def check_blocks():
    """Section 5.2: the letters and the blocks of dimension three, four and five."""
    unit = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    big = {"u": (-3, 4, 0, 0), "u'": (-3, -4, 0, 0), "s": (-3, 0, 0, 4), "s'": (-3, 0, 0, -4)}
    for x, y in product(big, repeat=2):
        a, b = big[x], big[y]
        real = qmul(a, b)[0]
        inverse = x != y and x[0] == y[0]
        require(real == (-7 if x == y else 25 if inverse else 9), "real part of two letters")
        require(qmul(qmul(a, b), a) == add(scale(2*real, a), star(b), -25), "product of three letters")
        require((real % 5 == 0) == inverse, "adjacent letters modulo five")
    u, s = scale(Q(1, 5), big["u"]), scale(Q(1, 5), big["s"])

    def centers(b, sigma, e, project, solve):
        v = add(project(sigma(e)), sigma(e), -1)
        require(b(e) == e and b(v) != v, "axis and offset")
        z0 = solve(scale(-1, v))
        z1, z2 = solve(add(z0, v, -1)), solve(add(b(z0), v, -1))
        require(sigma(z1) == add(z0, v, -1), "inverse of sigma")
        return v, z0, z1, z2

    for name, power in (("three", 1), ("three", 2), ("three", 5), ("four", 1)):
        w = (1, 0, 0, 0)
        for _ in range(power):
            w = qmul(w, u)
        left = s if name == "three" else qmul(s, s)
        def b(x):
            return qmul(qmul(w, x), star(w))
        def sigma(x):
            return qmul(qmul(left, x), star(s)) if name == "three" else qmul(left, x)
        def solve(x):
            return qmul(qmul(star(left), x), s) if name == "three" else qmul(star(left), x)
        e, f = (unit[1], unit[2]) if name == "three" else (unit[0], unit[3])
        require(sigma(e) == add(scale(Q(-7, 25), e), f, Q(-24, 25)), "sigma e")
        require(sigma(f) == add(scale(Q(24, 25), e), f, Q(-7, 25)), "sigma f")
        axis = (unit[1],) if name == "three" else (unit[0], unit[1])
        v, z0, z1, z2 = centers(b, sigma, e, lambda x: tuple(
            sum(dot(x, a)*a[i] for a in axis) for i in range(4)), solve)
        require(v == scale(Q(24, 25), f), "offset")
        k, cosine = Q(24, 625), dot(b(f), f)
        require(z0 == scale(k, add(scale(24, e), f, 7)), "z0")
        require(sigma(z1) == scale(k, add(scale(24, e), f, -18)), "z1")
        require(sigma(z2) == scale(k, add(add(scale(24, e), b(f), 7), f, -25)), "z2")
        squares = [dot(z, z)/k**2 for z in (z0, z1, z2)]
        require(squares == [625, 900, 1250-350*cosine] and squares[1] < squares[2], "norms increase")
        require([dot(z, f)/k for z in (z0, z1, z2)] == [7, Q(702, 25), (751-49*cosine)/25],
                "inner products with f")
        require(rank([v, b(v)]) == 2 and all(dot(a, v) == 0 for a in axis), "span of the offset")

    # Dimension five: symmetric matrices of trace zero, b by the square of u.
    def turn(q):
        columns = [qmul(qmul(q, unit[i]), star(q))[1:] for i in (1, 2, 3)]
        return transpose(columns)

    b3, sigma3 = turn(qmul(u, u)), turn(s)
    def act(g):
        return lambda x: sum(multiply(multiply(g, (x[:3], x[3:6], x[6:])), transpose(g)), ())
    basis = ((1,0,0, 0,1,0, 0,0,-2), (0,1,1, 1,0,1, 1,1,0), (-1,-1,1, -1,1,0, 1,0,0),
             (1,-1,0, -1,-1,1, 0,1,0), (-1,0,-1, 0,1,1, -1,1,0))
    require(all(dot(a, c) == 6*(i == j) for i, a in enumerate(basis) for j, c in enumerate(basis)),
            "trace basis")
    e = (2,0,0, 0,-1,0, 0,0,-1)
    v, z0, z1, z2 = centers(act(b3), act(sigma3), e, lambda x: scale(Q(dot(x, e), 6), e),
                            act(transpose(sigma3)))
    sigma = act(sigma3)
    require(sigma(e) == scale(Q(1, 625), (-478,504,0, 504,1103,0, 0,0,-625)), "sigma e")
    require(v == scale(Q(-72, 625), (0,7,0, 7,12,0, 0,0,-12)), "offset")
    require(z0 == scale(Q(72, 5**8), (9264,-1673,0, -1673,-1764,0, 0,0,-7500)), "z0")
    require(sigma(z1) == scale(Q(72, 5**8), (9264,2702,0, 2702,5736,0, 0,0,-15000)), "z1")
    require(sigma(z2)[2] != 0 and sigma(e)[2] == 0, "z2")
    ratios = [dot(z, z)/dot(v, v) for z in (z0, z1, z2)]
    require(ratios == [1, Q(57332, 24125), Q(113298687556, 47119140625)]
            and ratios == sorted(ratios), "norm ratios")
    images = [v]
    for _ in range(3):
        images.append(act(b3)(images[-1]))
    require(rank(images) == 4, "span in dimension five")
    print("16 pairs of letters, blocks of dimension 3, 4 and 5. Squared norm ratios in dimension 5:",
          ", ".join(map(str, ratios)))


def check_edges():
    """Sections 8.2 and 10: matrices of rank one modulo p and the two weights of an edge."""
    p, half = 13, 7
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return tuple(k % p for k in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))
    def adjugate(x):
        return tuple(k % p for k in (x[3], -x[1], -x[2], x[0]))
    def one(r, t):  # the column (1, r) times the row (t, -1)
        return tuple(k % p for k in (t, -1, r*t, -r))
    def minus(x, y):
        return tuple((a-b) % p for a, b in zip(x, y))
    def shift(r):
        return (half, 0, r, -half % p)
    for r, t in product(range(p), repeat=2):
        a = one(r, t)
        require(adjugate(a) == minus((0,)*4, one(t, r)), "adjugate")
        require(mul(a, a) == tuple((t-r)*x % p for x in a), "square")
        require(minus(mul(shift(r), a), mul(a, shift(t))) == a, "offset of a letter")
        back = adjugate(a)
        require(minus(mul(shift(t), back), mul(back, shift(r))) == back, "offset of an inverse letter")

    count = 0
    for a, b, c in product(range(p), repeat=3):
        x = (a, b, c, -a % p)
        letters = {}
        for t in range(p):  # is (t, -1) an eigenvector of x, acting on rows?
            first, second = (t*a-c) % p, (t*b+a) % p
            value = -second % p
            if first == value*t % p:
                letters[t] = value
                other = (-1-value) % p
                require(2*value + 2*other == 2*(p-1), "weights of an edge")
        if any(x):
            require(len(letters) <= 2, "too many lines of eigenvectors")
            if 0 in letters.values():
                require(len(letters) == 1, "nilpotent matrix")
        require(sum(2*value for value in letters.values()) <= 2*p, "weights at a point")
        count += len(letters)
    require(count == p*p*p, "letters at all points")
    print(f"{p*p} matrices of rank one and {p**3} traceless matrices over F_{p}, both weights")


def words(length):
    """Reduced words in the letters 1, -1, 2, -2."""
    layer, result = [()], [()]
    for _ in range(length):
        layer = [w + (a,) for w in layer for a in (1, -1, 2, -2) if not w or w[-1] != -a]
        result += layer
    return result


def check_general_position():
    """Sections 8.7 and 11.5: the determinants for explicit matrices."""
    for x in product(((1, 0), (0, 1)), repeat=8):
        a, b = x[:4], x[4:]
        rows = [(c[0]*d[1], -c[0]*d[0], c[1]*d[1], -c[1]*d[0]) for c, d in zip(a, b)]
        A = {(i, j): det([a[i], a[j]]) for i, j in combinations(range(4), 2)}
        B = {(i, j): det([b[i], b[j]]) for i, j in combinations(range(4), 2)}
        require(det(rows) == A[0,2]*A[1,3]*B[0,1]*B[2,3] - A[0,1]*A[2,3]*B[0,2]*B[1,3],
                "determinant of four matrices of rank one")
    for u in combinations(range(-3, 6), 4):
        value = ((u[2]-u[0])*(u[3]-u[1])*(u[1]**2-u[0]**2)*(u[3]**2-u[2]**2)
                 - (u[1]-u[0])*(u[3]-u[2])*(u[2]**2-u[0]**2)*(u[3]**2-u[1]**2))
        require(value == -_product(u[j]-u[i] for i, j in combinations(range(4), 2)), "four different letters")
    for x in product(range(-2, 3), repeat=6):
        pairs = (x[:2], x[2:4], x[4:])
        value = det([(a*b, a*a, b*b) for a, b in pairs])
        require(abs(value) == abs(_product(det([y, z]) for y, z in combinations(pairs, 2))), "three squares")

    root = {1: 1, -1: 2, 2: 3, -2: 4}
    def column(word, power, X, start):
        x = start
        for a in reversed(word):
            t, r, D = root[abs(a)]**power, root[-abs(a)]**power, X**power
            m = (t, -1, t*r+D, -r)
            if a < 0:
                m = (-r, 1, -(t*r+D), t)
            x = (m[0]*x[0]+m[1]*x[1], m[2]*x[0]+m[3]*x[1])
        return x
    short = words(2)
    for four in combinations(short, 4):
        def value(X):
            rows = []
            for w in four:
                x, y = column(w, 1, X, (1, 0)), column(w, 2, X, (1, 0))
                rows.append((x[0]*y[1], -x[0]*y[0], x[1]*y[1], -x[1]*y[0]))
            return det(rows)
        require(any(value(X) for X in (1, 7, 50)), f"four images {four}")
    pairs = [(w, i) for w in short for i in (5, 6)]
    for (w, i), (z, j) in combinations(pairs, 2):
        require(any(det([column(w, 1, X, (1, i)), column(z, 1, X, (1, j))]) for X in (1, 7, 50)),
                "two images in dimension three")
    print(f"{len(list(combinations(short, 4)))} quadruples and {len(list(combinations(pairs, 2)))} pairs "
          "of images under short words are independent")


def _product(values):
    result = 1
    for v in values:
        result *= v
    return result


def check_certificates():
    """Sections 9.3 to 9.6: B edges, the point T and the cubic."""
    c, s = Q(-3, 5), Q(4, 5)
    turn = ((c, -s, 0, 0), (s, c, 0, 0), (0, 0, 0, -1), (0, 0, 1, 0))
    back = transpose(turn)
    w, e, d = (2, -1, 2, -2), (1, 0, 1, 0), (0, 1, 0, 3)
    def functional(vector, i):  # the vector whose product with X_0 is X_i . vector
        for _ in range(i):
            vector = apply(back, vector)
        return vector
    table = {5: (("w",1,5), ("w",2,6), ("w",3,10), ("w",4,6), ("w",5,5)),
             1: (("d",0,3), ("d",1,3), ("w",1,10)),
             2: (("d",0,5), ("d",2,1), ("w",1,6)),
             3: (("w",1,11), ("w",2,10), ("w",3,11)),
             4: (("w",1,6), ("w",2,5), ("w",3,1))}
    for length, terms in table.items():
        base = [] if length == 5 else [functional(e, 0), functional(e, length)]
        rows = [functional(w if kind == "w" else d, i) for kind, i, _ in terms]
        total = (0,)*4
        for row, (_, _, k) in zip(rows, terms):
            require(k > 0, "positive coefficients")
            total = add(total, row, k)
        require(rank(base + rows) == 4, f"only the zero vector, length {length}")
        require(rank(base + [total]) == len(base), f"relation of length {length}")
        wrong = add(total, rows[0])
        require(rank(base + [wrong]) > len(base), "a wrong coefficient passed")
    T = (0, -3, 0, 1)
    require(dot(T, w) == 1 and dot(apply(turn, T), w) == 1, "no B edge at T")
    values, x = [], T
    for _ in range(5):
        x = apply(back, x)
        values.append(dot(x, e))
    require(values == [Q(-7,5), Q(72,25), Q(-257,125), Q(-1008,625), Q(12473,3125)], "table for T")

    # The cubic at points (c, s) of the circle with rational coordinates.
    for t in range(-6, 7):
        c, s = Q(1-t*t, 1+t*t), Q(2*t, 1+t*t)
        c3, s3 = 4*c**3-3*c, 3*s-4*s**3
        for x in ((1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)):
            value = dot(x, (c, s, c3, s3))
            k = (x[0]+x[2], x[1]+3*x[3], x[0]-3*x[2], x[1]-x[3])
            require(value == dot(k, (c**3, c*c*s, c*s*s, s**3)), "coefficients of the cubic")
    require((T[0]+T[2], T[1]+3*T[3], T[0]-3*T[2]) == (0, 0, 0) and T[1]-T[3] < 0, "triple zero at T")
    print("5 relations for B edges with controls, the point T, the cubic at 13 angles")


def check_scales():
    """Constants in Sections 9.4, 9.5, 11.3 and 11.4."""
    steps = [sum(x) for k in (1, 2, 3) for x in product((2, -3), repeat=k)]
    require(0 not in steps and 3*23 == 69 and 69**3 < 2**19, "24 steps in dimension four")
    require(2*4 + 3*2*23 == 146 < 147, "length of walks in dimension four")
    require((32//2 * 4)**2 == 2**12 < 2**13, "17 steps in dimension three")
    # The estimate of the interpolation factor, for all admissible first times.
    for a, b in product((1, 2), repeat=2):
        times, last = (0, a, a+b), 32
        for i in range(3):
            factor = _product(Q(last-times[k], 2) / Q(abs(times[i]-times[k]), 4) for k in range(3) if k != i)
            require(factor <= 2**12, "interpolation factor")
    D = 0
    for m in range(1, 13):
        D = 3*D + 64
        require(D == 32*(3**m-1), "recurrence for the length")
        W = D + 1
        if m == 1:
            continue
        angle = [Q((2*W+5)**i, (2*W+5)**m) for i in range(m)]  # in units of 2 pi/m
        for p in range(m):
            require((2*W+4)*angle[p] < 1, "angles and phases")
            error = angle[p]/(W+2)
            require(all(2*angle[i] < error for i in range(p)), "slower rows")
            require(2*angle[p] + error <= 4*angle[p], "errors of two pins")
            require(2*W*angle[p] + 4*angle[p] < 1, "pins separate the colors")
            require(angle[p] - (W-1)*error == 3*error, "a fast step cannot be undone")
    print("Interpolation bounds, walk lengths and angles for 2 to 12 rows")


def check_runs():
    """Section 11.4: three runs of the largest color, or two marks, always give a contradiction."""
    def contradiction(runs, left=0, right=0):
        # Zero stands for an end without a mark. No edge of color i touches a mark of color i.
        if left == runs[0] or right == runs[-1]:
            return True
        colors = (left,) + runs + (right,)
        pins = [(0, left)] if left else []
        for i in range(1, len(colors)-1):
            if colors[i-1] > colors[i] < colors[i+1]:
                pins.append((i, colors[i]))  # both ends of this run are shallow
        if right:
            pins.append((len(colors)-1, right))
        for (i, a), (j, b) in combinations(pins, 2):
            between = colors[i:j+1]
            p = max(colors[max(i, 1):min(j, len(colors)-2)+1])
            if p in between[1:-1] and a != p != b:
                return True  # a step of the largest color between two pins
        return False

    count = repeated = marked = 0
    for length in range(1, 9):
        for runs in product(range(1, 5), repeat=length):
            if any(a == b for a, b in zip(runs, runs[1:])):
                continue
            count += 1
            if runs.count(max(runs)) >= 3:
                require(contradiction(runs), f"three runs of the largest color {runs}")
                repeated += 1
            for left, right in product(range(1, 5), repeat=2):
                require(contradiction(runs, left, right), f"two marks {left}, {runs}, {right}")
                marked += 1
    require((count, repeated, marked) == (13120, 3546, 209920), "run coverage")
    require(not contradiction((2, 1, 2)), "permitted pattern rejected")
    print(f"{count} walks of 1 to 8 runs over four colors, {repeated} with at least three runs "
          f"of the largest color, {marked} choices of two marks")


def check_forced_choices():
    """Section 7: forced choices on paths and small trees."""
    for length in range(8):
        edges = [(i, i+1) for i in range(length)]
        for count in range(3):
            for marks in product(range(length+1), repeat=count):
                choices = edges + [(i,) for i in marks]
                matches = sum(len(set(p)) == len(p) for p in product(*choices))
                require(matches == (length+1, 1, 0)[count], "spare source on a path")

    # Trees of targets of degree three. A walk through targets of degree two has one spare source,
    # so it is contracted to a point. A mark occupies this point.
    trees, cases, controls, finished = [((0, 1, 2),)], 0, 0, 0
    for size in range(1, 5):
        sources = range(2*size+1)
        for tree in trees:
            for amount in range(4):
                for marks in combinations(sources, amount):
                    used, left = set(marks), list(tree)
                    conflict = False
                    while True:  # one stage: all forced targets choose at the same time
                        free = [[x for x in t if x not in used] for t in left]
                        forced = [f[0] for f in free if len(f) == 1]
                        conflict |= any(not f for f in free) or len(set(forced)) < len(forced)
                        if conflict or not forced:
                            break
                        left = [t for t, f in zip(left, free) if len(f) > 1]
                        used |= set(forced)
                    deficit = any(len(set().union(*part) - set(marks)) < len(part)
                                  for k in range(1, size+1) for part in combinations(tree, k))
                    require(conflict == deficit, f"Hall condition {tree}, {marks}")
                    if conflict:
                        controls += 1
                        continue
                    cases += 1
                    finished += not left
                    for k in range(1, len(left)+1):
                        for part in combinations(left, k):
                            require(len(set().union(*part) - used) > k, "surplus after the stages")
        if size < 4:
            trees = [tree + ((x, 2*size+1, 2*size+2),) for tree in trees for x in sources]
    print(f"{cases} trees with up to four targets of degree three and three marks, "
          f"{finished} of them completely forced, {controls} obstructed controls")


def check_centers():
    """Section 9.8: labels near the center, compared by reduced words."""
    rows = [("1", "D1", "E1"), ("1", "D2", "E2"), ("1", "D3", "E3"), ("1", "R", "s"), ("1", "u", "v")]
    moving = {"s", "u", "v"}
    def point(word, center):
        # The word is a list of letters, the first one is applied last. A letter ends with ' if inverse.
        result = []
        for a in [x for x in word if x not in ("1", "1'")]:
            inverse = a[:-1] if a.endswith("'") else a + "'"
            if result and result[-1] == inverse:
                result.pop()
            else:
                result.append(a)
        while center == "0" and result and result[-1].strip("'") not in moving:
            result.pop()
        return tuple(result), center
    centers = [((), "0"), (("s'",), "0"), (("u'",), "0"), ((), "x2"), ((), "x3")]
    places = {point(a, z) for a, z in centers}
    zero, tests = ((), "0"), 0
    for (a, z), (a1, z1) in product(centers, repeat=2):
        for row in rows:
            for g, g1 in product(row, repeat=2):
                if g != g1 and point((g,)+a, z) == point((g1,)+a1, z1):
                    require(point((g,)+a, z) == zero, "two labels lost")
        for i, row in enumerate(rows):
            for j, row1 in enumerate(rows):
                for g, h in product(row, repeat=2):
                    if point((g,)+a, z) == zero:
                        continue
                    here = point((h+"'", g)+a, z)
                    for g1, h1 in product(row1, repeat=2):
                        if (i, h) != (j, h1) and point((g1,)+a1, z1) != zero:
                            tests += 1
                            if here == point((h1+"'", g1)+a1, z1):
                                require(here in places, "a common source remains")
    print(f"{tests} pairs of labels near the center for five rows")


def check_counts():
    """Piece totals and the numerical inequalities in Sections 6 and 7."""
    for m in range(2, 13):
        for dimension in (3, 4, 5):
            most = max(a+b+c for a in range(m+1) for b in range(m+1) for c in range(m+1)
                       if a+b+c <= m and a <= 1 and b <= 1 and (dimension == 3 or c <= 1)
                       and (dimension < 5 or not (b and c)))
            upper = 3*m if dimension == 3 else 4*m-3 if dimension == 4 and m >= 3 else 4*m-2
            require(3*most + 4*(m-most) == upper and (m > 2 or upper == 6), "piece count")
    # The surplus of connected sets of targets, see the proof of the criterion.
    for labels, W in ((6, 1), (6, 257), (9, 147)):
        N = 24*(labels**2+1)**W
        loss = 1 - Q(1, 4*N+2)
        require(loss*(1+Q(1, 4*N+1)) == 1, "edge bound inverted")
        require(loss*(2+Q(18, N)) >= 2+Q(1, N), "large sets")
        require(loss*(2*N+1) > 2*N, "small sets with a target of degree three")
    # The balance for sets of targets in the general construction, with the final bound.
    for k1, k2, extra in product(range(6), range(6), range(4)):
        k = k1 + k2
        for p0, p1, q in product(range(12), repeat=3):
            if p1+2*q <= k and 2*p0 <= k1+extra and 2*p0+2*p1 <= k+extra and q <= k2+extra:
                require(10*(p0+p1+q) <= 9*k+7*extra, "balance")
    require(Q(9+45+1, 100)*3 + 1 < 3, "conclusion for few ends")
    print("Piece totals for 2 to 12 copies in dimensions 3, 4 and 5, margins of the criterion")


if __name__ == "__main__":
    check_blocks()
    check_edges()
    check_general_position()
    check_certificates()
    check_scales()
    check_runs()
    check_forced_choices()
    check_centers()
    check_counts()
    print("PASS including negative controls")
