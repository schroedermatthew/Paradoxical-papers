"""The goal is truth, not credit.

Finite tests for "Comparison and Orbit Equivalence for Actions of Amenable Groups".
A finite test can find a mistake. It cannot replace a proof. Limits, compactness,
Baire category and measures are not tested.

Every test is also run once with a rule that has been changed on purpose
(WRONG = True). It must then fail. This shows that the test sees the rule.
Run:  python -B check_actions.py
"""
import contextlib
import io
import itertools
import math
import random
from collections import Counter, deque
from fractions import Fraction

WRONG = False

def bfs(adj, start, limit=10**9):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        if dist[u] == limit:
            continue
        for w in sorted(adj[u]):
            if w not in dist:
                dist[w] = dist[u] + 1
                queue.append(w)
    return dist


# ---------------------------------------------------------------- 1
# Lemma 1 (reserve) and Lemma 2 (few unmatched points)

def reserve_case(n, t, spread, tight, rng):
    m = n + 1
    slots = sorted(((y, j) for y in range(t) for j in range(n)),
                   key=lambda s: s[0] + rng.uniform(0, spread))
    most = n * t // m
    s = most if tight else rng.randint(1, most)
    used = [slots[i] for i in sorted(rng.sample(range(len(slots)), m * s))]
    J = {(x, i): used[m * x + i] for x in range(s) for i in range(m)}
    graph = {('A', x): set() for x in range(s)}
    graph.update({('B', y): set() for y in range(t)})
    for (x, _), (y, _) in J.items():
        graph['A', x].add(('B', y))
        graph['B', y].add(('A', x))
    H = {y: {z[1] for a in graph['B', y] for z in graph[a]} - {y} for y in range(t)}
    taken = {y: [] for y in range(t)}
    for (y, j) in J.values():
        taken[y].append(j)
    empty = {y: m - len(taken[y]) for y in range(t)}
    assert min(empty.values()) >= 1

    stars = {}
    for y in range(t):
        ball = list(bfs(H, y, n - 1 if WRONG else n))
        assert sum(empty[z] for z in ball) >= m, 'ball with too few empty slots'
        star, total = [], 0
        for z in ball:
            if total >= m:
                break
            star.append(z)
            total += empty[z]
        assert len(star) <= m
        stars[y] = star
    order = list(range(t))
    rng.shuffle(order)
    owner, centers = {}, []
    for y in order:
        if all(z not in owner for z in stars[y]):
            centers.append(y)
            for z in stars[y]:
                owner[z] = y
    kept = set(centers)
    for y in range(t):
        if y not in owner:
            near = [z for z in bfs(H, y, 2 * n) if z in kept]
            assert near, 'no center within 2n steps'
            owner[y] = near[0]
    fiber = {c: [] for c in centers}
    for y in range(t):
        fiber[owner[y]].append(y)

    back = {v: k for k, v in J.items()}
    K, P, R = {}, {}, set()
    for c, ys in fiber.items():
        v = sum(empty[y] for y in ys)
        r = v // m
        assert 1 <= r <= len(ys)
        R.update(ys[:r])
        room = [(y, j) for y in ys[r:] for j in range(m)]
        full = [(y, j) for y in ys for j in sorted(taken[y])]
        assert len(full) <= len(room)
        for slot, new in zip(full, room):
            K[back[slot]] = new
        places = [(y, j) for y in ys[:r] for j in range(2 * m - 1)]
        assert len(ys) <= len(places)
        P.update(zip(ys, places))
    assert len(K) == m * s and len(set(K.values())) == m * s
    assert len(P) == t and len(set(P.values())) == t
    assert all(y not in R for y, _ in K.values()) and all(y in R for y, _ in P.values())
    for x in range(s):
        d = bfs(graph, ('A', x))
        assert all(d[('B', K[x, i][0])] <= 8 * n + 1 for i in range(m))
    for y in range(t):
        assert bfs(graph, ('B', y))[('B', P[y][0])] <= 8 * n
    return s, m, K


def short_augment(s, m, K, q):
    """A matching in the graph of K without augmenting paths of length <= 2q-1."""
    nb = {x: sorted({K[x, i][0] for i in range(m)}) for x in range(s)}
    mate, partner = {}, {}
    while True:
        prev, frontier, end = {}, [x for x in range(s) if x not in mate], None
        seen = set(frontier)
        for _ in range(q):
            nxt = []
            for x in frontier:
                for y in nb[x]:
                    if y in prev:
                        continue
                    prev[y] = x
                    if y not in partner:
                        end = y
                        break
                    if partner[y] not in seen:
                        seen.add(partner[y])
                        nxt.append(partner[y])
                if end is not None:
                    break
            if end is not None or not nxt:
                break
            frontier = nxt
        if end is None:
            return mate, partner
        y = end
        while y is not None:
            x = prev[y]
            y_old = mate.get(x)
            mate[x], partner[y] = y, x
            y = y_old


def test_reserve():
    rng = random.Random(1)
    cases = left_over = 0
    for n in range(1, 6):
        for trial in range(160):
            t = rng.choice([1, 2, 3, n, n + 1, 25, 80])
            if n * t // (n + 1) == 0:
                continue
            s, m, K = reserve_case(n, t, rng.choice([0, 1, 3, 40]), trial % 2 == 0, rng)
            cases += 1
            for q in (1, 2, 3):
                mate, partner = short_augment(s, m, K, q)
                U = [x for x in range(s) if x not in mate]
                assert (q + 1) * len(U) <= s
                left_over += bool(U)
                now, seen = [(x, i) for x in U for i in range(m)], set()
                for step in range(q + 1):
                    assert not seen.intersection(now)
                    seen.update(now)
                    if step < q:
                        out = [K[p] for p in now]
                        assert all(y in partner for y, _ in out), 'iterate not defined'
                        now = [(partner[y], j) for y, j in out]
                        assert len(set(now)) == len(now)
    print(f'1. Reserve and unmatched points: {cases} random packings of n+1 copies into n, '
          f'n = 1..5, up to 80 targets; {left_over} matchings with unmatched points.')


# ---------------------------------------------------------------- 2
# Lemma 6 and Proposition 7 (germ systems). A point of the model is a chain of cosets
# g0 H0 > g1 H1 > ... > gr Hr of a finite group S. A chain is close to its initial
# segments, so the points close to a chain are the chains that extend it. S acts by
# left multiplication, and chains with different last subgroups have orbits of
# different sizes. A germ at a chain is an isomorphism from the set of its extensions
# to the set of the extensions of another chain.

def compose(a, b):
    """First b, then a."""
    return tuple(a[i] for i in b)


class Model:
    def __init__(self, generators, seeds):
        e = tuple(range(len(generators[0])))
        self.S = self.span(e, generators)
        inv = {g: next(h for h in self.S if compose(g, h) == e) for g in self.S}
        subs = {frozenset([e]), frozenset(self.S)}
        for s in seeds:
            H = self.span(e, s)
            subs |= {frozenset(compose(compose(g, h), inv[g]) for h in H) for g in self.S}
        cosets = {frozenset(compose(g, h) for h in H) for H in subs for g in self.S}
        cosets = sorted(cosets, key=lambda c: (-len(c), sorted(c)))
        chains, new = [], [(c,) for c in cosets]
        while new:
            chains += new
            new = [c + (d,) for c in new for d in cosets if d < c[-1]]
        number = {c: i for i, c in enumerate(chains)}
        self.points = range(len(chains))
        self.parent = [number.get(c[:-1]) for c in chains]
        self.up = [[] for _ in chains]
        for i in self.points:
            j = i
            while j is not None:
                self.up[j].append(i)
                j = self.parent[j]
        self.act = {g: [number[tuple(frozenset(compose(g, h) for h in c) for c in ch)]
                        for ch in chains] for g in self.S}

    @staticmethod
    def span(e, gens):
        H, new = {e}, [e]
        while new:
            new = [k for k in {compose(g, s) for g in new for s in gens} if k not in H]
            H.update(new)
        return sorted(H)

    def orbits(self, F):
        return [sorted({self.act[g][x] for g in F}) for x in self.points]


def solve(M, F, orb, U, relations):
    """Compute the common germ system by induction on the largest class in U.

    Each (mates, germs) input is a closed subrelation with a germ system.
    Return homeomorphisms s_i and the common system on the orbit relation.
    """
    U = set(U)
    cls = {x: [y for y in orb[x] if y in U] for x in U}
    single = {x for x in U if len(cls[x]) == 1}
    sigmas = [{x: x for x in single} for _ in relations]
    gamma = {(x, x): {z: z for z in M.up[x]} for x in single}
    many = U - single
    done = set()
    # In the finite tree, the first nonsingleton roots give disjoint saturated pieces.
    for r in sorted(x for x in many if M.parent[x] not in many):
        if r in done:
            continue
        base = cls[r]
        m = len(base)
        done.update(base)
        O = M.up[r]
        inO = set(O)
        theta = []
        for q in base:
            g = next(g for g in F if M.act[g][r] == q)
            theta.append({z: M.act[g][z] for z in O})
        back = [{w: z for z, w in t.items()} for t in theta]
        assert all(len(inO.intersection(cls[z])) < len(cls[z]) for z in O)
        # Pull back every input on every level, retaining the entire first level.
        small = []
        for mates, germ in relations:
            for j in range(m):
                sub = {x: [back[j][y] for y in mates[theta[j][x]] if y in back[j]]
                       for x in O}
                subgerm = {(x, y): {z: back[j][germ[theta[j][x], theta[j][y]][theta[j][z]]]
                                    for z in M.up[x]} for x in O for y in sub[x]}
                small.append((sub, subgerm))
        tau, g2 = solve(M, F, orb, O, small)
        for (x, y), g in g2.items():
            for j in range(m):
                for k in range(m):
                    gamma[theta[j][x], theta[k][y]] = {theta[j][z]: theta[k][w] for z, w in g.items()}
        # Linked levels use the change of coordinates of the same representative k.
        for i, (mates, germ) in enumerate(relations):
            for j, q in enumerate(base):
                k = next(k for k in range(j + 1) if base[k] in mates[q])
                link = germ[base[k], q]
                t = tau[i * m + k]
                for z in O:
                    sigmas[i][theta[j][z]] = link[theta[k][t[z]]]
    return sigmas, gamma


def check_system(M, cls, gamma):
    """gamma is a germ system on the relation with the classes cls."""
    pairs = 0
    for x in cls:
        for y in cls[x]:
            g = gamma[x, y]
            assert g[x] == y and set(g) == set(M.up[x]) and set(g.values()) == set(M.up[y])
            for z, w in g.items():
                assert w in cls[z]
                if z != x:
                    assert g[M.parent[z]] == M.parent[w]
                assert gamma[z, w] == {v: g[v] for v in M.up[z]}, 'not locally constant'
            for u in cls[x]:
                h = gamma[y, u]
                assert gamma[x, u] == {z: h[w] for z, w in g.items()}, 'not multiplicative'
            pairs += 1
    return pairs


def check_homeo(M, cls, s):
    assert sorted(s) == sorted(s.values()) == sorted(cls)
    for x, y in s.items():
        assert y in cls[x]
        p, q = M.parent[x], M.parent[y]
        assert (p is None) == (q is None) and (p is None or s[p] == q)


def conjugate(gamma, s):
    """The system s gamma s^-1."""
    return {(s[x], s[y]): {s[z]: s[w] for z, w in g.items()} for (x, y), g in gamma.items()}


def random_homeo(M, F, rng):
    """A random isomorphism of the model that moves every point inside its F-orbit."""
    s = {}

    def place(x, y):
        s[x] = y
        for g in [g for g in F if M.act[g][x] == y][:1]:
            kids = [z for z in M.up[x] if M.parent[z] == x]
            stab = [h for h in F if M.act[h][y] == y]
            for z in kids:
                if z in s:
                    continue
                w = M.act[g][z]
                family = sorted({M.act[h][w] for h in stab})
                origin = sorted({M.act[h][z] for h in F if M.act[h][x] == x})
                rng.shuffle(family)
                for a, b in zip(origin, family):
                    place(a, b)
    roots = [x for x in M.points if M.parent[x] is None]
    for r in roots:
        if r not in s:
            orbit = sorted({M.act[g][r] for g in F})
            image = orbit[:]
            rng.shuffle(image)
            for a, b in zip(orbit, image):
                place(a, b)
    return s


def test_germs():
    rng = random.Random(7)
    t12, t34, c4 = (1, 0, 2, 3), (0, 1, 3, 2), (1, 2, 3, 0)
    d13 = (2, 1, 0, 3)
    cases = {
        'S3': (Model([(1, 0, 2), (1, 2, 0)], [[(1, 0, 2)], [(1, 2, 0)]]),
               [[(1, 0, 2)], [(1, 0, 2), (1, 2, 0)]]),
        'dihedral of order 8': (Model([c4, d13], [[d13], [t12, t34], [compose(c4, c4)], [c4]]),
                                [[d13], [d13, compose(c4, c4)], [c4, d13]]),
        'S4': (Model([c4, t12], [[t12], [(1, 2, 0, 3)], [t12, t34]]),
               [[t12], [t12, (1, 2, 0, 3)], [c4, t12]]),
        'C2 x C2 x C2': (Model([(1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 4, 5), (0, 1, 2, 3, 5, 4)],
                               [[(1, 0, 2, 3, 4, 5)], [(1, 0, 3, 2, 4, 5)],
                                [(1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 5, 4)], [(0, 1, 3, 2, 4, 5)]]),
                         [[(1, 0, 2, 3, 4, 5)], [(1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 4, 5)],
                          [(1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 4, 5), (0, 1, 2, 3, 5, 4)]]),
    }
    report = []
    for name, (M, chain) in cases.items():
        e = tuple(range(len(M.S[0])))
        total = 0
        for trial in range(3):
            old = None
            for gens in chain:
                F = Model.span(e, gens)
                orb = M.orbits(F)
                cls = {x: orb[x] for x in M.points}
                known = [] if old is None else [old]
                s, g = solve(M, F, orb, M.points, known)
                if known:
                    check_homeo(M, cls, s[0])
                    g = conjugate(g, s[0])
                    for key, value in old[1].items():
                        assert g[key] == value, 'the old system was not extended'
                total += check_system(M, cls, g)
                twist = random_homeo(M, F, rng)
                check_homeo(M, cls, twist)
                other = conjugate(g, twist)
                (a, b), common = solve(M, F, orb, M.points, [(cls, g), (cls, other)])
                assert conjugate(common, a) == g and conjugate(common, a if WRONG else b) == other
                old = (cls, other)
        report.append(f'{name} ({len(M.points)} chains, {total} pairs)')
    print('2. Common germ systems, extension and conjugacy: ' + ', '.join(report) + '.')


# ---------------------------------------------------------------- 3, 4
# Section 5.4 (exhaustion of the shift) and Lemma 11 (condition (I))

def group(generators):
    e = tuple(range(len(generators[0])))
    elems, new = {e}, [e]
    while new:
        fresh = []
        for g in new:
            for s in generators:
                k = tuple(g[i] for i in s)
                if k not in elems:
                    elems.add(k)
                    fresh.append(k)
        new = fresh
    return e, sorted(elems)


def mul(a, b):
    return tuple(a[i] for i in b)


def closure(e, gens):
    H, new = {e}, [e]
    while new:
        fresh = []
        for g in new:
            for s in gens:
                k = mul(g, s)
                if k not in H:
                    H.add(k)
                    fresh.append(k)
        new = fresh
    return frozenset(H)


def cycle(n, start=0, size=None):
    size = size or n
    p = list(range(size))
    for i in range(n):
        p[start + i] = start + (i + 1) % n
    return tuple(p)


def shift_case(e, G, rng, samples):
    pos = {g: i for i, g in enumerate(G)}
    inv = {g: next(h for h in G if mul(g, h) == e) for g in G}
    move = {g: [pos[mul(inv[g], t)] for t in G] for g in G}
    act = lambda g, x: tuple(x[i] for i in move[g])
    chain = [frozenset([e])]
    while len(chain[-1]) < len(G):
        g = rng.choice([a for a in G if a not in chain[-1]])
        chain.append(closure(e, list(chain[-1]) + [g]))
    r = len(chain) - 1
    base = rng.sample(range(len(G)), len(G))
    window = [sorted({pos[mul(h, G[b])] for h in chain[j] for b in base[:j]}) for j in range(r + 1)]

    def S(j, x):
        return [h for h in chain[j]
                if all(x[move[h][i]] == x[i] for i in window[j])]

    def A(n, m, x):
        P = set(chain[n])
        for j in range(n + 1, m + 1):
            Sj = S(j, x)
            P = {mul(b, a) if WRONG else mul(a, b) for a in P for b in Sj}
        return P
    tests = 0
    for _ in range(samples):
        if rng.random() < .5:
            sub = rng.choice(chain)
            seed = {}
            x = [0] * len(G)
            for t in G:
                key = min(mul(h, t) for h in sub)
                x[pos[t]] = seed.setdefault(key, rng.randint(0, 1))
            x = tuple(x)
        else:
            x = tuple(int(rng.random() < rng.choice([.1, .5, .9])) for _ in G)
        last = None
        for n in range(r + 1):
            Pn = A(n, r, x)
            cls = {act(g, x) for g in Pn}
            assert x in cls and (last is None or last <= cls)
            last = cls
            y = rng.choice(sorted(cls))
            assert {act(g, y) for g in A(n, r, y)} == cls, 'classes are not consistent'
            for m in range(n, r + 1):
                Pm = A(n, m, x)
                for g in chain[m]:
                    assert (act(g, x) in cls) == (g in Pm), 'finite test (10) fails'
                    tests += 1
        assert last == {act(g, x) for g in G}
    return tests


def subgroups(e, G):
    found = {frozenset([e])}
    new = list(found)
    while new:
        fresh = []
        for H in new:
            for g in G:
                if g not in H:
                    K = closure(e, list(H) + [g])
                    if K not in found:
                        found.add(K)
                        fresh.append(K)
        new = fresh
    return found


def least_overgroups(e, G):
    subs = subgroups(e, G)
    worst = 0
    for H in subs:
        over = [K for K in subs if H < K]
        worst = max(worst, sum(1 for K in over if not any(L < K for L in over)))
    return worst


def test_shift():
    rng = random.Random(3)
    q8 = [(1, 2, 3, 0, 5, 6, 7, 4), (4, 7, 6, 5, 2, 1, 0, 3)]
    pad = lambda p, a, b: tuple(range(a)) + tuple(a + i for i in p) + tuple(range(a + len(p), a + len(p) + b))
    examples = {
        'S3 x C4': [cycle(4, 0, 7), pad((1, 2, 0), 4, 0), pad((1, 0, 2), 4, 0)],
        'Q8 x C2': [pad(q8[0], 0, 2), pad(q8[1], 0, 2), tuple(range(8)) + (9, 8)],
        'S4': [(1, 2, 3, 0), (1, 0, 2, 3)],
        'C16': [cycle(16)],
        'D16': [cycle(8), tuple((-i) % 8 for i in range(8))],
    }
    total = 0
    for name, gens in examples.items():
        e, G = group(gens)
        for _ in range(6):
            total += shift_case(e, G, rng, 12)
    print(f'3. Exhaustion of the shift: {len(examples)} groups of order 16 to 24, '
          f'30 chains of subgroups, {total} membership tests.')
    central, dihedral = [], []
    for k in range(1, 5):
        n = 2 ** k
        e, G = group([cycle(n, 0, n + 3), pad((1, 2, 0), n, 0), pad((1, 0, 2), n, 0)])
        central.append(least_overgroups(e, G))
        n = 2 ** (k + 1)
        e, G = group([cycle(n), tuple((-i) % n for i in range(n))])
        dihedral.append(least_overgroups(e, G))
    assert central[-1] == central[-2] == central[-3]
    assert all(a < b for a, b in zip(dihedral, dihedral[1:]))
    print('4. Most minimal overgroups of a subgroup: C2, C4, C8, C16 times S3 gives', central,
          'and dihedral groups of order 8, 16, 32, 64 give', dihedral)


# ---------------------------------------------------------------- 5
# Lemma 12 (labels for the splitting along a closed thin set)

misses = [0]


def split_case(depth, rng):
    paths, C = {0: [()]}, {0: [()]}
    label = {(): ()}
    checked = 0
    levels = [(paths, C)]
    all_c = [()]
    for lev in range(1, depth + 1):
        old_paths, old_C = levels[-1]
        h = {w: len(p) for w, p in old_paths.items()}
        width = rng.randint(1, 3)
        new_C = {v: [] for v in range(width)}
        used = {v: set() for v in range(width)}
        for w, words in old_C.items():
            for c in words:
                for _ in range(rng.choice([1, 1, 2])):
                    v, k = rng.randrange(width), rng.randrange(2)
                    word = c + ((w, v, k),)
                    if word not in new_C[v]:
                        new_C[v].append(word)
                        used[v].add((w, v, k))
        new_paths, new_label = {}, {}
        for v in range(width):
            need = 2 * max(1, len(new_C[v])) * max(h.values())
            mult = max(2, math.ceil(need / sum(h.values()))) + rng.randint(0, 1)
            edges = [(w, v, k) for w in h for k in range(mult)]
            free = [e for e in edges if e not in used[v]]
            names = new_C[v] or [('dummy', v)]
            assert len(free) >= len(names)
            rng.shuffle(free)
            reset = {e: names[i] if i < len(names) else rng.choice(names)
                     for i, e in enumerate(free)}
            rank = {c: i for i, c in enumerate(rng.sample(names, len(names)))}
            new_paths[v] = []
            for w in h:
                for p in old_paths[w]:
                    for k in range(mult):
                        e = (w, v, k)
                        if e in reset:
                            lab = reset[e]
                        else:
                            word = label[p] + (e,)

                            def score(c):
                                a = 0
                                while a < len(word) and word[-1 - a] == c[-1 - a]:
                                    a += 1
                                return a
                            if WRONG:
                                full = [c for c in names if score(c) == len(word)]
                                lab = full[0] if full else min(names, key=score)
                            else:
                                lab = max(names, key=lambda c: (score(c), -rank[c]))
                            if score(lab) < len(word):
                                misses[0] += 1
                        new_paths[v].append(p + (e,))
                        new_label[p + (e,)] = lab
        for v in range(width):
            for c in new_C[v]:
                assert new_label[c] == c, 'a path of C does not carry its own label'
        label.update(new_label)
        levels.append((new_paths, new_C))
        all_c = [c for v in new_C for c in new_C[v]]

    # paths with a common tail from level j on
    segments = [{c[j:n] for c in all_c} for j in range(depth) for n in range(j, depth + 1)]
    index = {}
    pos = 0
    for j in range(depth):
        for n in range(j, depth + 1):
            index[j, n] = segments[pos]
            pos += 1
    for j in range(1, depth):
        groups = {}
        for v in levels[-1][0]:
            for p in levels[-1][0][v]:
                groups.setdefault(p[j:], []).append(p)
        for tail, members in groups.items():
            broken = [n for n in range(j + 1, depth + 1) if tail[:n - j] not in index[j, n]]
            if broken:
                n = broken[0]
                assert len({label[p[:n]] for p in members}) == 1, 'labels differ off R[C]'
            else:
                for p in members:
                    heads, gone = [], set()
                    for n in range(j + 1, depth + 1):
                        lab = label[p[:n]]
                        assert lab[j:] == tail[:n - j], 'label does not end in the segment'
                        if heads and heads[-1] != lab[:j]:
                            gone.add(heads[-1])
                        assert lab[:j] not in gone, 'a discarded head came back'
                        heads.append(lab[:j])
            checked += len(members)
    return checked, len(all_c)


def test_split():
    rng = random.Random(2)
    total = big = 0
    for trial in range(400):
        checked, size = split_case(3 if trial % 4 else 4, rng)
        total += checked
        big = max(big, size)
    print(f'5. Splitting along a closed set: 400 random diagrams, {total} comparisons of a '
          f'path with the others that have its tail, up to {big} paths in C, '
          f'{misses[0]} label changes on used edges.')


# ---------------------------------------------------------------- 6
# Lemma 17: random partitions for actions with stabilizers

def test_tokens():
    rng = random.Random(4)
    e, G = group([(1, 2, 3, 0), (1, 0, 2, 3)])
    points = {'4 points': list(range(4)),
              'pairs': [frozenset(p) for p in itertools.combinations(range(4), 2)],
              'free': G}

    def act(g, x):
        if isinstance(x, int):
            return g[x]
        if isinstance(x, frozenset):
            return frozenset(g[i] for i in x)
        return mul(g, x)
    count = strict = joint = 0
    for name, X in points.items():
        for _ in range(60):
            pool = G
            if rng.random() < .7:   # Q almost invariant under T
                while not 4 <= len(pool) <= 8:
                    pool = sorted(closure(e, rng.sample(G, 2)))
            Q = rng.sample(pool, rng.randint(1, min(5, len(pool))))
            T = [e] + rng.sample(pool, 2)
            QT = [mul(q, t) for q in Q for t in T]
            color = {x: None for x in X}
            conflict = {x: set() for x in X}
            for x in X:
                pts = {act(g, x) for g in QT}
                for a in pts:
                    conflict[a] |= pts - {a}
            for x in rng.sample(X, len(X)):
                color[x] = min(c for c in range(len(X) + 1)
                               if c not in {color[y] for y in conflict[x]})
            for x in X:
                def tokens(z):
                    mult = Counter(act(q, z) for q in Q)
                    return {(color[y], j): y for y, a in mult.items()
                            for j in range(1 if WRONG else a)}
                own = tokens(x)
                assert WRONG or len(own) == len(Q)
                family = [tokens(act(t, x)) for t in T]
                combined = sorted(set().union(*family))
                if len(combined) <= 6:
                    # Every restriction of a uniform order to this union is uniform.
                    bad_orders = 0
                    for order in itertools.permutations(combined):
                        chosen = {next(labels[k] for k in order if k in labels)
                                  for labels in family}
                        bad_orders += len(chosen) > 1
                    bound = sum(len(set(Q) ^ {mul(q, t) for q in Q}) for t in set(T))
                    assert bad_orders * len(Q) <= bound * math.factorial(len(combined))
                    joint += 1
                for t in T:
                    other = tokens(act(t, x))
                    Qt = {mul(q, t) for q in Q}
                    diff = len(set(Q) ^ Qt)
                    assert len(set(own) ^ set(other)) <= diff
                    assert all(own[k] == other[k] for k in set(own) & set(other))
                    union = sorted(set(own) | set(other))
                    if len(union) <= 6:
                        bad = tot = 0
                        for perm in itertools.permutations(union):
                            first = next(own[k] for k in perm if k in own)
                            second = next(other[k] for k in perm if k in other)
                            bad += first != second
                            tot += 1
                        assert bad * len(Q) <= diff * tot
                        strict += bad * len(Q) < diff * tot
                        count += 1
    assert joint > 0
    print(f'6. Random partitions with stabilizers: {count} exact pairwise probabilities, '
          f'the bound was strict in {strict}. Pointwise union bound: {joint} cases.')


# ---------------------------------------------------------------- 7
# Lemma 30 and formula (22) for an explicit action of Z x L with special points.
# Points are (a, b, c) with a, b in {0,1}^DIG and c in Z/M. The group L is generated by
# changes of single coordinates of a and of b and by the map that changes the
# coordinate b_i, where i is the place of the first 1 in a. It fixes the points with
# a = 0, and near them its orbits are larger. T adds 1 to c and changes b by a cocycle.
# Two points are close to depth r if their first r coordinates agree in a, b and c.

def test_products(DIG=6, BITS=5):
    M, low = 2 ** BITS, 2 ** DIG
    heights = {1: 4, 2: 16, 3: 32}
    twist = [(c * c + c // 2) % 4 for c in range(M)]
    points = [(a, b, c) for a in range(low) for b in range(low) for c in range(M)]

    def digits(x):
        a, b, c = x
        out = []
        for i in range(DIG):
            out += [a >> i & 1, b >> i & 1] + ([c >> i & 1] if i < BITS else [])
        return tuple(out)
    rank = {x: digits(x) for x in points}

    def first_one(a):
        return (a & -a).bit_length()          # 0 if a = 0, otherwise the place

    def lamp(x):
        i = first_one(x[0])
        return (x[0], x[1] ^ (1 << i - 1), x[2]) if i else x

    def step(x):
        a, b, c = x
        d = (c + 1) % M
        return (a, b ^ twist[c] ^ twist[d], d)

    def orbit(n, a, b):
        """Name of the orbit of (a, b) for the group L_n."""
        tail, i = a >> n, first_one(a >> n)
        rest = b >> n
        if i and not WRONG:
            rest &= ~(1 << i - 1)
        return tail, rest

    def tower(n, x):
        a, b, c = x
        h = heights[n]
        return orbit(n, a, b ^ twist[c]) + (((c - 3 * (a >> n & 1)) % M) // h,)

    def near(x, r):
        return x[0] % 2 ** r, x[1] % 2 ** r, x[2] % 2 ** min(r, BITS)

    def true_orbit(n, x):
        a, b, c = x
        tail, i = a >> n, first_one(a >> n)
        rest = b >> n
        return tail, rest & ~(1 << i - 1) if i else rest, c

    s = {x: x for x in points}
    old = {x: (x,) for x in points}
    depths, worst = [], []
    for n in (1, 2, 3):
        key = {x: tower(n, s[x]) for x in points}
        cls = {}
        for x in points:
            cls.setdefault(key[x], []).append(x)
        assert all(key[y] == key[x] for x in points for y in old[x][:1]), 'classes do not grow'
        # (C3) Close equivalent points differ by L_n.
        # Also test the finite-depth converse in this model.
        # (T3) the points of a class are evenly distributed over the clusters
        good = DIG + 1
        for r in range(DIG, -1, -1):
            ok = True
            for ys in cls.values():
                groups = {}
                for y in ys:
                    groups.setdefault(near(y, r), []).append(y)
                sizes = {len(g) for g in groups.values()}
                if len(sizes) > 1 or any(len({true_orbit(n, y) for y in g}) > 1 for g in groups.values()):
                    ok = False
                    break
            if ok:
                names = {}
                for x in points:
                    k = (true_orbit(n, x), near(x, r))
                    if names.setdefault(k, key[x]) != key[x]:
                        ok = False
                        break
            if ok:                             # the sets {x : (x, gx) in R_n} are clopen
                for g in (step, lamp):
                    seen = {}
                    for x in points:
                        v = key[g(x)] == key[x]
                        if seen.setdefault(near(x, r), v) != v:
                            ok = False
                            break
            if not ok:
                break
            good = r
        assert good <= DIG - 1, 'no uniform depth'
        depths.append(good)
        # comparison of S and S', and almost invariance
        size_old = max(len(v) for v in old.values())
        full = {}
        for x in points:
            full.setdefault(tower(n, x), set()).add(x)
        part = Fraction(0)
        for k, ys in cls.items():
            S, S1 = full[k], set(ys)
            W = {y for y in S if any(z not in S for z in old[y])}
            assert len(S - S1) <= len(W) and len(S1 - S) <= size_old * len(W)
            for g in (step, lamp, lambda x: (x[0] ^ 1, x[1], x[2])):
                part = max(part, Fraction(sum(g(y) not in S1 for y in ys), len(ys)))
        worst.append(part)
        least = {k: min(ys, key=rank.get) for k, ys in cls.items()}
        s = {x: least[key[x]] for x in points}
        old = {x: cls[key[x]] for x in points}
    assert worst[0] > worst[1] > worst[2]
    print(f'7. Relations of Section 9.3 for Z x L: {len(points)} points, three stages, uniform '
          f'depths {depths} of {DIG}, largest part of a class that leaves it '
          + ', '.join(f'{float(w):.3f}' for w in worst) + '.')


# ---------------------------------------------------------------- 8
# Proposition 23 for Z x C2 x C2: rows and columns of clopen sets, three stages

def cut_circle(M, k, least, rng):
    """k consecutive pieces of the cycle, each with at least `least` points"""
    rest = M - k * least
    marks = sorted(rng.randint(0, rest) for _ in range(k - 1))
    sizes = [least + b - a for a, b in zip([0] + marks, marks + [rest])]
    p, out = rng.randrange(M), []
    for z in sizes:
        out.append((p, p + z))
        p += z
    return out


def spans(p, q, M):
    p, q = p % M, p % M + q - p
    assert q - p < M
    return [(p, q)] if q <= M else [(p, M), (0, q - M)]


def test_columns():
    rng = random.Random(8)
    M, B = 64000, 2                       # points (position, bits), bits in {0, 1, 2, 3}
    rows = [2, 3, 2, 2]                   # b_1, b_2, b_3, b_4
    flips = [1, 3, 3]                     # N_n changes these bits
    reach = 1                             # A_n = {-reach, ..., reach} x N_n
    stages, reaches, grown = [], [], 0
    for n in range(3):
        b, m, a = rows[n], rows[n + 1] + 1, reach
        s = (4 * m + 3) * a
        least = -(-s // (b - 1)) if b > 1 else s
        U = [[[bytearray(M) for _ in range(4)] for _ in range(m)] for _ in range(b)]
        inner = [[[bytearray(M) for _ in range(4)] for _ in range(m)] for _ in range(b)]
        label = [[[-1] * M for _ in range(4)] for _ in range(b)]
        arcs = [[] for _ in range(b)]
        longest = count = 0
        for rest in sorted({z & ~flips[n] for z in range(4)}):
            fiber = [z for z in range(4) if z & ~flips[n] == rest]
            k = b * max(1, M * 9 // (10 * b * least))
            for c, (p, q) in enumerate(cut_circle(M, k, least, rng)):
                i = c % b
                e = (2 * m + 1) * a
                for z in fiber:
                    for j in range(m):
                        w = 2 * (j + 1) * a
                        for u, v in spans(p - w, q + w, M):
                            inner[i][j][z][u:v] = b'\x01' * (v - u)
                    for u, v in spans(p - e, q + e, M):
                        assert max(label[i][z][u:v]) < 0, 'components meet'
                        label[i][z][u:v] = [count] * (v - u)
                arcs[i].append((p - e, q + e, fiber))
                longest = max(longest, q - p + 2 * e)
                count += 1
        for i in range(b):
            for j in range(m):
                for z in range(4):
                    U[i][j][z][:] = inner[i][j][z]
                if n and not WRONG:
                    before, pieces = stages[-1]['U'], stages[-1]['arcs']
                    for h in range(rows[n - 1]):
                        old = before[h][i]
                        for p, q, fiber in pieces[h]:
                            parts = [(z, u, v) for z in fiber for u, v in spans(p, q, M)]
                            if any(int.from_bytes(old[z][u:v], 'big') & int.from_bytes(inner[i][j][z][u:v], 'big')
                                   for z, u, v in parts):
                                for z, u, v in parts:
                                    both = int.from_bytes(U[i][j][z][u:v], 'big') | int.from_bytes(old[z][u:v], 'big')
                                    U[i][j][z][u:v] = both.to_bytes(v - u, 'big')
        # inclusions (22): inner sets, U, inner sets moved by A_n
        for i in range(b):
            for j in range(m):
                wide = [bytearray(M) for _ in range(4)]
                for p, q, fiber in arcs[i]:
                    cut = (2 * (m - j) - 2) * a           # from 2m+1 down to 2(j+1)+1 steps
                    for u, v in spans(p + cut, q - cut, M):
                        for z in fiber:
                            wide[z][u:v] = b'\x01' * (v - u)
                for z in range(4):
                    x = int.from_bytes(inner[i][j][z], 'big')
                    y = int.from_bytes(U[i][j][z], 'big')
                    w = int.from_bytes(wide[z], 'big')
                    assert x & ~y == 0 and y & ~w == 0, 'inclusions'
                    grown += (y & ~x).bit_count()
        for j in range(m):
            for z in range(4):
                cover = 0
                for i in range(b):
                    cover |= int.from_bytes(U[i][j][z], 'big')
                assert cover.bit_count() == M, 'a column does not cover the space'
        masks = [[[sum(U[i][j][z][x] << j for j in range(m)) for x in range(M)] for z in range(4)] for i in range(b)]
        stages.append(dict(U=U, arcs=arcs, label=label, masks=masks, m=m, b=b))
        reaches.append(a)
        reach = longest
    pairs = again = outputs = 0
    most = 0
    for k in range(3):
        moves = [(1, 0), (0, 1), (1, 1)] if k == 0 else [(rng.randint(1, reaches[k]), rng.randrange(4)) for _ in range(2)]
        for step, flip in moves:
            if k == 0:
                flip &= flips[0]
            for z in range(4):
                for x in range(M):
                    y, zz = (x + step) % M, z ^ flip
                    old, seen = None, 0
                    for n in range(k, 3):
                        S = stages[n]
                        columns = 0
                        for i in range(S['b']):
                            d = S['masks'][i][z][x] ^ S['masks'][i][zz][y]
                            if d:
                                assert d & (d - 1) == 0, 'a row separates in two columns'
                                if old is not None:
                                    assert old >> i & 1, 'no separation at the stage before'
                                    again += 1
                                columns |= d
                        size, last = columns.bit_count(), columns >> (S['m'] - 1) & 1
                        if old is None:
                            first = size
                            assert size <= S['b']
                        else:
                            assert size <= old.bit_count() - (old >> (stages[n - 1]['m'] - 1) & 1)
                        seen += last
                        if not last:
                            top = 1 << S['m'] - 1
                            for i in range(S['b']):
                                if S['masks'][i][z][x] & top:
                                    assert S['label'][i][z][x] == S['label'][i][zz][y], 'pair not in F_n'
                        old = columns
                    assert seen <= first
                    outputs += seen
                    most = max(most, seen)
                    pairs += 1
    assert again and outputs and grown
    print(f'8. Rows and columns for Z x C2 x C2: {4 * M} points, rows {rows[:3]}, three stages, '
          f'{grown} points added, {pairs} pairs, {again} separations traced back, '
          f'last column separates at most {most} times.')


# ---------------------------------------------------------------- 9
# Theorem G(c): elements of finite order and finite normal subgroups.
# W is generated by p, c (central, c^2 = 1) and x_1, x_2, ... with x_i^2 = p^e_i c^f_i
# and [x_i, x_j] = c or 1. The element t of order 2 inverts p and takes x_i to x_i p^-e_i.

def test_radicals():
    rng = random.Random(9)
    cases = 0
    sizes = []
    for _ in range(12):
        r = 4
        e = [rng.randrange(3) for _ in range(r)]
        f = [rng.randrange(2) for _ in range(r)]
        w = {(i, j): rng.randrange(2) for i in range(r) for j in range(i)}

        def mul(g, h):
            (v, k, l, s), (vv, kk, ll, ss) = g, h
            if s:
                kk = -kk - sum(a * b for a, b in zip(e, vv))
            both = [a & b for a, b in zip(v, vv)]
            return (tuple(a ^ b for a, b in zip(v, vv)),
                    k + kk + sum(a * b for a, b in zip(e, both)),
                    (l + ll + sum(a * b for a, b in zip(f, both))
                     + sum(w[i, j] for i in range(r) for j in range(i) if v[i] and vv[j])) % 2,
                    s ^ ss)

        one = ((0,) * r, 0, 0, 0)
        p, c, t = ((0,) * r, 1, 0, 0), ((0,) * r, 0, 1, 0), ((0,) * r, 0, 0, 1)
        x = [(tuple(int(i == j) for j in range(r)), 0, 0, 0) for i in range(r)]
        pool = [one, p, c, t] + x

        def word():
            g = one
            for _ in range(rng.randrange(1, 7)):
                g = mul(g, rng.choice(pool))
            return g

        for _ in range(60):
            a, b, d = word(), word(), word()
            assert mul(mul(a, b), d) == mul(a, mul(b, d)), 'not associative'

        def inverse(g):
            h = g
            for _ in range(8):
                if mul(g, h) == one:
                    return h
                h = mul(h, g)
            v, k, l, s = g                       # infinite order: search the exponents
            for kk in range(-40, 41):
                for ll in (0, 1):
                    if mul(g, (v, kk, ll, s)) == one:
                        return (v, kk, ll, s)
            raise AssertionError('no inverse')

        def finite_order(g):
            h = g
            for _ in range(16):
                if h == one:
                    return True
                h = mul(h, g)
            return False

        def conjugates(g, gens, limit=40):
            seen, todo = {g}, [g]
            while todo:
                u = todo.pop()
                for h, hh in gens:
                    z = mul(mul(h, u), hh)
                    if z not in seen:
                        if len(seen) == limit:
                            return None
                        seen.add(z)
                        todo.append(z)
            return seen

        radicals = []
        start = [t] if WRONG else [p, t]
        for n in range(r + 1):
            gens = ([t] if n == 0 and WRONG else [p, c, t] if n else start) + x[:n]
            pairs = [(h, inverse(h)) for h in gens] + [(inverse(h), h) for h in gens]
            top = sum(e) + 2
            ball = [(v, k, l, s) for v in itertools.product((0, 1), repeat=r) if not any(v[n:])
                    for k in range(-top, top + 1) for l in ((0, 1) if n else (0,)) for s in (0, 1)]
            if n == 0 and WRONG:
                ball = [one, t]
            N = {g for g in ball if finite_order(g) and conjugates(g, pairs) is not None}
            assert all(mul(a, b) in N for a in N for b in N), 'not a subgroup'
            assert all(u in N for g in N for u in conjugates(g, pairs)), 'not normal'
            # every element of finite order in W has only finitely many conjugates
            assert all(g in N for g in ball if g[3] == 0 and finite_order(g))
            if radicals:
                assert radicals[-1] <= N, 'the finite normal subgroups do not increase'
            radicals.append(N)
            cases += len(ball)
        sizes.append(len(radicals[-1]))
    print(f'9. Finite normal subgroups in Theorem G(c): 12 groups, five stages, {cases} elements, '
          f'orders at the last stage {sorted(set(sizes))}.')


# ---------------------------------------------------------------- 10
# Proposition 34: bits over open sets, bounded maps

def test_bits():
    rng = random.Random(10)
    M = 48
    full = (1 << M) - 1

    def turn(z, h):
        h %= M
        return ((z << h) | (z >> (M - h))) & full

    agree = failed = 0
    for _ in range(40):
        closed = {rng.randrange(M) for _ in range(rng.randint(1, 12))}
        U0 = [y for y in range(M) if y not in closed]
        mask = [sum(1 << i for i in range(M) if (y - i) % M in U0) for y in range(M)]
        assert all(mask[(y + h) % M] == turn(mask[y], h) for y in range(M) for h in range(M))
        # Singleton clopen sets suffice in this finite model.
        pairs = [(i, y) for i in range(M) for y in range(M) if mask[y] >> i & 1]
        rng.shuffle(pairs)
        base = [0] * M
        for m in range(1, 7):
            for i, y in pairs[(m - 1) * len(pairs) // 6:m * len(pairs) // 6]:
                base[y] |= 1 << i
            if m == 6:
                assert base == mask
            cuts = sorted(rng.sample(range(M), rng.randint(1, 5)))
            t = [max([c for c in cuts if c <= y], default=cuts[-1]) for y in range(M)]
            h = [(t[y] - y) % M for y in range(M)]
            C = [0] * M
            for g in set(h):
                for y in range(M):
                    C[(y + g) % M] |= turn(base[y], g)
            assert all(C[y] & ~mask[y] == 0 for y in range(M)), 'a bit that is not defined'

            def s(y, z):
                yy, zz = (y + h[y]) % M, turn(z, h[y])
                return yy, zz if WRONG else zz & ~C[yy]

            for _ in range(200):
                y, z = rng.randrange(M), rng.getrandbits(M)
                z &= mask[y]
                g = rng.randrange(-3, 4)
                yy = (y + g) % M
                # Lamp data live at the target of the shift.
                S = [i for i in rng.sample(range(M), 3) if mask[yy] >> i & 1]
                zz = turn(z, g) ^ sum(1 << i for i in S)
                assert zz & ~mask[yy] == 0
                ready = t[y] == t[yy] and all(base[y] >> ((i - g) % M) & 1 for i in S)
                if ready:
                    agree += 1
                    assert s(y, z) == s(yy, zz), 'the values differ'
                elif s(y, z) != s(yy, zz):
                    failed += 1
    assert agree and failed
    print(f'10. Bits over open sets: {agree} pairs with equal values, '
          f'{failed} pairs with different values before the condition holds.')


def test_order():
    rng = random.Random(11)
    e, G = group([(1, 2, 3, 0), (1, 0, 2, 3)])
    inv = {g: next(h for h in G if mul(g, h) == e) for g in G}

    def conj(g, H):
        return frozenset(mul(mul(g, k), inv[g]) for k in H)

    def act(g, x):
        return frozenset(mul(g, v) for v in x)

    def size(H):
        return len(H), sorted(H)

    groups = sorted(subgroups(e, G), key=size)
    chosen = {H: min((conj(g, H) for g in G), key=size) for H in groups}
    mover = {H: next(g for g in G if conj(g, H) == chosen[H]) for H in groups}
    normal = {H: [g for g in G if conj(g, H) == H] for H in groups}
    states = sorted(set(chosen.values()), key=size)
    bigger = {H: [S for S in groups if H < S] for H in states}
    possible = {(H, S): {conj(g, S) for g in normal[H]} for H in states for S in bigger[H]}
    pairs = list(possible)

    def make_lists():
        rng.shuffle(pairs)
        lists = {}
        for start in pairs:
            ends, todo = {}, [start]
            while todo:
                H, S = todo.pop()
                if H not in lists:
                    ends.setdefault(H, set()).update(possible[H, S])
                    continue
                for T in possible[H, S]:
                    K = next(K for K in lists[H] if K <= T)
                    if K != T:
                        todo.append((chosen[K], conj(mover[K], T)))
            for H, T in ends.items():
                assert not any(K < S for K in T for S in T), 'conjugate groups are nested'
                first, others = sorted(T, key=size), [K for K in bigger[H] if K not in T]
                lists[H] = others + first if WRONG else first + others
                assert all(next(K for K in lists[H] if K <= S) == S for S in T), 'wrong order'
        return {H: lists.get(H, []) for H in states}

    runs = steps = several = 0
    for _ in range(40):
        lists = make_lists()
        for S in groups:
            ends, ways = set(), set()
            for x in sorted({act(g, S) for g in G}, key=sorted):
                H, way = frozenset([e]), []
                while True:
                    U = frozenset(g for g in G if act(g, x) == x)
                    assert H <= U and H not in way, 'the rule returns to a state'
                    way.append(H)
                    if H == U:
                        break
                    h = rng.choice(normal[H])
                    K = next(K for K in lists[H] if K <= conj(h, U))
                    H, x = chosen[K], act(mover[K], act(h, x))
                    steps += 1
                assert H == chosen[S], 'wrong final state'
                ends.add(min((act(h, x) for h in normal[H]), key=sorted))
                ways.add(tuple(way))
            assert len(ends) == 1, 'the final points are not equivalent'
            several += len(ways) > 1
            runs += 1
    assert several
    print(f'11. Passing from one stabilizer to another: S4 with {len(groups)} subgroups in {len(states)} classes, '
          f'{runs} transitive actions, {steps} steps, different ways to the end in {several} of them.')


# ---------------------------------------------------------------- 12
# Lemma 1. A finite model for the two kinds of orbits of an involution.

def test_star_lists():
    g = (0, 2, 1)
    tags = range(4)
    first = [(0, 1), (1, 1), (1, 2), (2, 1), (3, 1)]
    rest = [(i, j) for i in tags for j in range(1, 5)
            if (i, j) not in first and (i, j) != (1, 4)]
    assert len(rest) == 10
    edges = {(x, i): set() for x in range(3) for i in tags}
    occupied = set()
    for x in range(3):
        for block in (first, rest[:5], rest[5:]):
            slots = [((g[x] if (i, j) == (1, 2) else x, i), j) for i, j in block]
            assert len(set(slots)) == 5 and occupied.isdisjoint(slots)
            occupied.update(slots)
            targets = {y for y, j in slots}
            for y in targets:
                edges[y].update(targets - {y})
    vacancies = {y: {j for j in range(1, 6) if (y, j) not in occupied} for y in edges}
    minima = []
    for x in range(3):
        center = (x, 0)
        ball = set(bfs(edges, center, 4))
        others = sorted(ball - {center})
        minima.append(next(k + 1 for k in range(5)
                           if any(sum(len(vacancies[y]) for y in (center,) + points) >= 5
                                  for points in itertools.combinations(others, k))))
        # The same four identity maps and five slots work on both kinds of orbits.
        star = {(x, i) for i in tags}
        assert center in star and star <= ball and len(star) <= 5
        assert all(5 in vacancies[y] for y in star) and 4 in vacancies[x, 1]
        if WRONG:
            assert len(star) == minima[-1], 'the fixed list need not minimize size'
    assert minima == [4, 3, 3]
    print(f'12. Stars at one fixed point and two interchanged points: minima {minima}, '
          'one four-point list with five specified vacancies works at all three.')


# Section 5.1. In C_(p^k) the subgroup of index p consists of the multiples of p.
def test_generator():
    checks = 0
    for p in (2, 3, 5):
        for k in range(1, 4):
            order = p ** k
            for g in range(1, order):
                if math.gcd(g, order) != 1:
                    continue
                for h in range(0, order, 1 if WRONG else p):
                    assert math.gcd(g - h, order) == 1, 'translation lost the generator'
                    checks += 1
    print(f'13. Translation of a generator: {checks} pairs for p = 2, 3, 5 and k = 1, 2, 3.')


# Theorem F, one transition at time m. The Klein four group acts on the
# cosets of each of its subgroups. All subgroups are their own states.
def test_prefix():
    trivial = frozenset([0])
    whole = frozenset(range(4))
    groups = [frozenset([0, t]) for t in (1, 2, 3)] + [whole]
    tests = 0
    for states in itertools.permutations(groups):
        # Position 1 is occupied by the trivial state.
        position = {group: i for i, group in enumerate(states, 2)}
        for entries in itertools.permutations(groups):
            for stabilizer in [trivial] + groups:
                # Use the characteristic vector of the coset as its code.
                def passes(group, m):
                    return all((j in stabilizer) == ((j ^ u) in stabilizer)
                               for u in group if u < m for j in range(min(m, 4)))

                for m in range(1, 7):
                    present = [k for k in (entries if WRONG else entries[:m])
                               if position[k] <= m]
                    choice = next((k for k in present[:m] if passes(k, m)), None)
                    # Enumerate eligible positions directly. For the identity
                    # coset the first bit already detects any nonfixing move.
                    expected = next((k for i, k in enumerate(entries, 1)
                                     if max(i, position[k]) <= m
                                     and all(u in stabilizer for u in k if u < m)), None)
                    assert choice == expected, 'a skipped position was reused'
                    if m >= 5:
                        assert choice == next((k for k in entries if k <= stabilizer), None)
                    tests += 1
    print(f'14. Finite list rule: {tests} single steps across all list and state orders '
          'at the trivial state of the Klein four group.')


# Proposition 31. S3 acts on a fixed point, on two signs and on three
# letters. More than one group element can realize the same pair.
def test_chart_averages():
    moves = []
    for perm in itertools.permutations(range(3)):
        sign = sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3)) % 2
        moves.append((0, 1 + sign, 2 - sign) + tuple(3 + i for i in perm))
    sizes = (1, 2, 2, 3, 3, 3)
    mass = (6, 3, 3, 2, 2, 2)  # Unnormalized, constant on each orbit.
    pairs = set()
    for move in moves:
        graph = set(enumerate(move))
        if not WRONG:
            graph -= pairs
        assert pairs.isdisjoint(graph), 'a pair received weight twice'
        pairs.update(graph)
        assert all(mass[x] == mass[y] for x, y in graph)
    assert len(pairs) == sum(sizes)
    for mask in range(64):
        for k in (1, 2, 3):
            target = sum(mass[y] for x, y in pairs if sizes[y] == k and mask & (1 << x))
            source = k * sum(m for x, m in enumerate(mass) if sizes[x] == k and mask & (1 << x))
            assert source == target, 'different counts on a stratum'
    print(f'15. Counts on class-size strata: {len(pairs)} distinct pairs from 36 labelled moves, '
          'all 64 subsets, classes of sizes 1, 2 and 3.')


# Additional test of Theorem 9. The bad rule cuts the old mark everywhere.


# ---------------------------------------------------------------- 5
# Lemma 12. Finite nested classes and the rule before clopen extension.

def test_split_labels():
    cases = equal = 0
    for height in (8, 12, 16):
        for bound in (2, 4):
            levels = [1, 2] if bound == 2 else [1, 2, 4]
            blocks = [set(range(b, b + bound)) for b in range(0, height, bound)]
            for size in range(height // (2 * bound) + 1):
                for fixed in itertools.combinations(range(height), size):
                    marked = set(fixed)
                    free = [block for block in blocks if not block & marked]
                    assert len(free) >= size
                    first = min(marked, default=0)
                    labels = {}
                    for block in blocks:
                        if not block & marked:
                            index = free.index(block)
                            label = fixed[index] if index < size and not WRONG else first
                            labels.update(dict.fromkeys(block, label))
                            continue
                        for point in block:
                            for width in levels:
                                start = point // width * width
                                choices = marked.intersection(range(start, start + width))
                                if choices:
                                    labels[point] = min(choices)
                                    break
                    assert set(labels) == set(range(height))
                    assert all(labels[c] == c for c in fixed)
                    for label in set(labels.values()):
                        assert any(all(labels[x] == label for x in block) for block in blocks), (
                            'a label received no entire old class')
                    for width in levels:
                        for start in range(0, height, width):
                            cell = set(range(start, start + width))
                            names = {labels[x] for x in cell}
                            if len(names) > 1:
                                assert names <= cell & marked
                    cases += 1
                    equal += 2 * bound * size == height
    assert equal
    print(f'5. Splitting: {cases} marked subsets on nested classes of heights 8, 12 and 16, '
          f'including {equal} equalities in (11).')


# ---------------------------------------------------------------- 6
# Lemma 17. The cyclic group of order m acts by translation modulo d, d dividing m.

def sweep_subsets(items):
    for size in range(len(items) + 1):
        yield from itertools.combinations(items, size)


def sweep_instance(order, degree, window, steps):
    # We take eta = 1/2. All measures are multiples of the uniform probability.
    points = range(degree)
    covered, charged = set(), set()
    image = list(points)
    tests = []
    for shape in sweep_subsets(window):
        if len({g % degree for g in shape}) < len(shape):
            continue
        positions = {g % degree for g in shape}
        exposed = {g for g in shape if any((t + g) % degree not in positions for t in steps)}
        for charges in sweep_subsets(window):
            if not exposed.issubset(charges):
                continue
            for x in points:
                patch = {(g + x) % degree for g in shape}
                free = patch - covered
                tests.append((patch, len(charges)))
                if len(free) <= 2 * len(charges):
                    continue
                for y in free:
                    image[y] = x
                covered.update(free)
                charged.update((g + x) % degree for g in charges)
                assert 2 * len(charged) <= len(covered)
                for t in steps:
                    for y in points:
                        z = (y + t) % degree
                        if y in covered or z in covered:
                            assert y in charged or z in charged or (
                                y in covered and z in covered and image[y] == image[z])
    assert all(len(patch - covered) <= 2 * cost for patch, cost in tests)
    large = {(t + g) % order for g in window for t in steps}
    for x in points:
        small_counts = Counter((g + x) % degree for g in window)
        big_counts = Counter((g + x) % degree for g in large)
        total = live = 0
        for index in range(len(large)):
            small = {y for y in points if small_counts[y] > index and (not WRONG or not index)}
            big = {y for y in points if big_counts[y] > index}
            assert small <= big
            boundary = {y for y in small if any((y + t) % degree not in small for t in steps)}
            assert len(small - covered) <= 2 * len(boundary)
            assert len(boundary) <= len(steps) * len(big - small)
            total += len(small)
            live += len(small - covered)
        assert total == len(window), 'an occurrence was lost at a stabilizer'
        assert live == sum((g + x) % degree not in covered for g in window)
        assert live <= 2 * len(steps) * (len(large) - len(window))
    misses = {y for y in points if any(image[y] != image[(t + y) % degree] for t in steps)}
    assert misses <= set(points) - covered | charged | {
        (y - t) % degree for y in charged for t in steps}
    return bool(charged), len(tests)


def test_sweep():
    cases = costs = tests = 0
    for order in range(1, 6):
        for degree in range(1, order + 1):
            if order % degree:
                continue
            for window in sweep_subsets(range(order)):
                if not window:
                    continue
                for positive in sweep_subsets(range(1, order // 2 + 1)):
                    steps = {0} | set(positive) | {order - i for i in positive}
                    paid, count = sweep_instance(order, degree, window, steps)
                    tests += count
                    costs += paid
                    cases += 1
    for order in (6, 8, 10):
        paid, count = sweep_instance(order, order, range(5), {0, 1, order - 1})
        tests += count
        costs += paid
        cases += 1
    assert costs
    print(f'6. Sweep: {cases} cyclic examples, {tests} valid shape and center tests, '
          f'{costs} examples charging an exposed level.')


# ---------------------------------------------------------------- 6a
# Lemma 19 without (B). Uniform masses, an implicit supply of zero singleton classes.

def test_smoothing():
    cases = merges = 0
    delta = Fraction(3, 4)
    for bound in (1, 2, 3):
        rounds = int(bound / delta) + 1
        height_bound = (bound + 1) ** bound * bound
        size = 2 * 2 ** rounds * height_bound * (bound + 1) * bound + 1
        eta = Fraction(1, size)
        rho = (bound + 1) * bound * eta
        assert 2 * 2 ** rounds * height_bound * rho < 1
        for length in range(2, 6):
            for scores in itertools.product(range(-bound, bound + 1), repeat=length):
                if sum(scores):
                    continue
                # Each entry is [score, height]. All other classes have height 1 and score 0.
                columns = [[s, bound] for s in scores]
                spare = size - bound * length
                for level in range(bound, 0, -1):
                    offer = [i for i, (s, _) in enumerate(columns) if s == level]
                    slots = []
                    for i, (score, height) in enumerate(columns):
                        if score < 0:
                            quota = (-score + (0 if WRONG else level - 1)) // level
                            assert 0 <= quota <= height
                            slots.extend([i] * quota)
                    assert len(offer) <= len(slots), 'too few slots for the positive level'
                    # Leave one representative aside, with mass eta.
                    attached = offer[1:]
                    if offer:
                        assert len(attached) < len(slots)
                    for i, target in zip(attached, slots):
                        columns[target][0] += level
                        columns[target][1] += columns[i][1]
                        assert -bound <= columns[target][0] < level
                        merges += 1
                    columns = [col for i, col in enumerate(columns) if i not in attached]
                    assert sum(s for s, _ in columns) == 0
                    assert sum(s >= level for s, _ in columns) <= bound - level + 1
                    assert max(h for _, h in columns) <= bound * (bound + 1) ** (bound - level + 1)
                active = sum(s != 0 for s, _ in columns)
                assert active * eta <= rho
                for step in range(rounds):
                    assert len(columns) + spare > 2 * active
                    assert spare >= active
                    spare -= active
                    columns = [[s, h + int(s != 0)] for s, h in columns]
                    assert max(h for _, h in columns) <= 2 ** (step + 1) * height_bound
                    assert spare + sum(h for _, h in columns) == size
                assert all(abs(s) < delta * h for s, h in columns)
                cases += 1
    assert merges
    print(f'6a. Smoothing: {cases} zero-sum score lists with heights 1 to 3, '
          f'{merges} attachments in the descending steps.')


# ---------------------------------------------------------------- 6b
# The second clopen test in Section 7.3. Check class counts after moving old bases.

def test_capture_smoothing():
    delta = Fraction(1, 2)
    tolerance = delta / 2
    bound = 2
    threshold = int(bound / tolerance) + 1
    cases = 0
    for height in range(threshold, 4 * threshold):
        for excess in range(int(tolerance * height) + 1):
            # A cycle per good class, and one cycle through the three bad classes.
            # The tested involution exchanges the two long bad classes and pairs
            # 'excess' points of the first good class with points of the short class.
            bad_size = 3 * threshold - 1
            misses = bad_size + excess
            padding = int(misses * (2 * threshold + 1) * (1 + 2 / tolerance)) + 1
            good = [height, padding]
            slots = []
            for index, h in enumerate(good):
                count = (h + (threshold - 1 if WRONG else 0)) // threshold
                assert threshold * count <= h <= 2 * threshold * count, 'wrong slot count'
                slots.extend([index] * count)
            size = sum(good) + bad_size
            assert misses * (2 * threshold + 1) * (1 + 2 / tolerance) < size
            assert bad_size < len(slots)
            # The clopen set contains the short class and one of the long bad classes.
            # Its preimage minus itself is recorded pointwise on the bad classes.
            signed = [-1] * excess + [0] * (threshold - 1 - excess)
            signed += [-1] * threshold + [1] * threshold
            assert len(signed) == bad_size and sum(signed) + excess == 0
            old = [list(range(i, i + bound)) for i in range(0, threshold - 1, bound)]
            for start in (threshold - 1, 2 * threshold - 1):
                for i in range(start, start + threshold, bound):
                    old.append(list(range(i, min(i + bound, start + threshold))))
            assert sorted(itertools.chain.from_iterable(old)) == list(range(bad_size))
            scores = [excess, 0]
            final = good.copy()
            for part in old:
                target = slots[part[0]]
                scores[target] += sum(signed[i] for i in part)
                final[target] += len(part)
            assert sum(final) == size
            for score, new, original in zip(scores, final, good):
                assert new - original <= tolerance * original
                assert abs(score) <= delta * new
            cases += 1
    print(f'6b. Smoothing after capture: {cases} count tests with short classes and '
          'both signs of excess.')


def test_aligned_columns():
    """Proposition 23 on a cycle times a two-point set, using zero as the output column."""
    M = 3600
    # Points are (position, bit). Stage zero acts on the two cycles separately.
    # Later stages allow a bit flip and divide by the two-element kernel.
    space = {(x, z) for x in range(M) for z in range(2)}
    widths = [10, 300, 12]
    rows = [3, 2, 3, 2]
    a = 1
    previous = None
    loss = {}
    traced = checks = added = output = 0

    def arc(start, length, bits, radius):
        return {((start + j) % M, z)
                for j in range(-radius, min(length + radius, M - radius))
                for z in bits}

    def shift(x, move):
        return ((x[0] + move[0]) % M, x[1] ^ move[1])

    for n, width in enumerate(widths):
        b, l = rows[n:n+2]
        assert M % (b * width) == 0
        radius = (2 * l + 1) * a
        link = (4 * l + 3) * a
        # The gaps decide whether each row consists of separate components
        # for PAP^{-1} or a single component within each quotient cycle.
        separate = link <= (b - 1) * width
        if n < 2:
            assert separate
        else:
            assert link >= M // 2
        fibers = [(0,), (1,)] if n == 0 else [(0, 1)]
        labels = [dict() for _ in range(b)]
        columns = [[set() for _ in range(b)] for _ in range(l + 1)]
        classes = [[] for _ in range(l + 1)]
        for i in range(b):
            pieces = [(7 * n + 3 * bits[0] + j * width, bits)
                      for bits in fibers for j in range(i, M // width, b)]

            def neighborhood(r):
                if 2 * r >= (b - 1) * width:
                    return space
                return set().union(*(arc(s, width, bits, r) for s, bits in pieces))

            label = labels[i]
            if separate:
                for start, bits in pieces:
                    for x in arc(start, width, bits, radius):
                        assert x not in label, 'incompatible centers'
                        label[x] = (start, bits)
            else:
                assert 2 * radius >= (b - 1) * width
                label.update(dict.fromkeys(space, i))
            for j in range(l + 1):
                inner = neighborhood(2 * j * a)
                upper = neighborhood((2 * j + 1) * a)
                zone = columns[j][i]
                zone.update(inner)
                if previous is not None and not WRONG:
                    for cell in previous[i + 1]:
                        if not cell.isdisjoint(inner):
                            zone.update(cell)
                assert inner <= zone <= upper <= label.keys(), 'inclusion (18)'
                added += len(zone - inner)
                parts = {}
                for x in zone:
                    parts.setdefault(label[x], set()).add(x)
                classes[j].extend(parts.values())
        assert all(set().union(*col) == space for col in columns), 'missing point'
        moves = {(step, flip) for step in {0, 1, -1, a, -a, a // 2}
                 for flip in range(1 if n == 0 else 2)}
        for move in sorted(moves | loss.keys()):
            old = loss.get(move)
            current = {}
            for x in space:
                y = shift(x, move)
                split = set()
                for i in range(b):
                    witness = [j for j in range(l + 1)
                               if (x in columns[j][i]) != (y in columns[j][i])]
                    assert len(witness) <= 1, 'one row separates twice'
                    split.update(witness)
                    if witness and old is not None:
                        assert i + 1 in old[x], 'assigned nonzero column did not separate'
                        traced += 1
                    for col in columns:
                        if x in col[i] and y in col[i]:
                            assert labels[i][x] == labels[i][y], 'adjacent points in different classes'
                if old is not None:
                    assert len(split) <= len(old[x] - {0}), 'separation count'
                if 0 not in split:
                    assert all((x in row) == (y in row) and
                               (x not in row or labels[i][x] == labels[i][y])
                               for i, row in enumerate(columns[0])), 'output relation'
                else:
                    output += 1
                current[x] = split
                checks += 1
            loss[move] = current
        previous = classes
        # Within an enlarged arc the circular displacement is at most this.
        a = width - 1 + 2 * radius
    assert added and traced and output
    print(f'Proposition 23. On {len(space)} points in three stages, {checks} pair checks, '
          f'{traced} separations traced to nonzero columns, {output} in column zero.')


def _section8_subgroups(e, G):
    """Conjugacy representatives, canonicalizing elements and possible output labels."""
    inv = {g: next(h for h in G if mul(g, h) == e) for g in G}
    groups = sorted(subgroups(e, G), key=lambda H: (len(H), sorted(H)))
    conj = {(g, H): frozenset(mul(mul(g, k), inv[g]) for k in H)
            for g in G for H in groups}
    chosen = {H: min((conj[g, H] for g in G), key=groups.index) for H in groups}
    mover = {H: min(g for g in G if conj[g, H] == chosen[H]) for H in groups}
    D = {(H, Z): {conj[g, Z] for g in G if conj[g, H] == H}
         for H in groups for Z in groups}
    return groups, conj, chosen, mover, D


def _section8_priority(order, D, conj, mover, altered=False):
    """Compute the increasing finite sets and take U_(r(H)+1) at H."""
    rank = {K: j for j, K in enumerate(order)}
    U = set()
    priority = {}
    for n, H in enumerate(order):
        T = set(order[:n+1])
        for _ in range(n):
            outputs = {W for A in order[:n] for Z in T for W in D[A, Z]}
            new = {conj[mover[K], W] for W in outputs
                   for K in U | set(order[:rank[W]+1])}
            if new <= T:
                break
            T.update(new)
        nxt = U | {W for A in order[:n+1] for Z in T for W in D[A, Z]}
        # The changed rule omits the last enlargement at every state.
        priority[H] = U if altered else nxt
        U = nxt
    return priority


def test_priority_pools():
    """Lemma 27 on every starting state and containing subgroup of S4."""
    rng = random.Random(27)
    e, G = group([(1, 2, 3, 0), (1, 0, 2, 3)])
    groups, conj, chosen, mover, D = _section8_subgroups(e, G)
    states = sorted(set(chosen.values()), key=groups.index)
    transitions = forced = fallback = starts = 0
    for trial in range(10):
        order = list(groups)
        if trial == 1:
            # Place a non-normal subgroup immediately before the trivial state.
            order[0], order[1] = order[1], order[0]
        elif trial:
            rng.shuffle(order)
        rank = {K: j for j, K in enumerate(order)}
        priority = _section8_priority(order, D, conj, mover, WRONG)
        for H0 in states:
            for Z0 in order:
                if not H0 < Z0:
                    continue
                starts += 1
                todo = [(H0, Z0, ())]
                while todo:
                    H, Z, path = todo.pop()
                    assert H <= Z and H not in path, 'strict increase up to conjugacy'
                    assert chosen[Z] == chosen[Z0], 'lost original conjugacy class'
                    if H == Z:
                        assert H == chosen[Z0]
                        continue
                    for W in D[H, Z]:
                        candidates = {K for K in order if H < K <= W}
                        pref = candidates & priority[H]
                        greatest = [K for K in pref if all(J <= K for J in pref)]
                        if greatest:
                            K = greatest[0]
                        else:
                            K = min(candidates, key=rank.get)
                            fallback += 1
                        assert K in priority[H] or rank[K] <= rank[W]
                        if rank[H] >= rank[Z0]:
                            assert len(path) <= rank[H]
                            assert W in priority[H] and K == W, 'first high state missed W'
                            forced += 1
                        after = conj[mover[K], W]
                        if W in priority[H]:
                            assert after == chosen[K], 'priority did not force termination'
                        todo.append((chosen[K], after, path + (H,)))
                        transitions += 1
    assert forced and fallback
    print(f'Lemma 27. Ten numberings of the {len(groups)} subgroups of S4, {starts} starts, '
          f'{transitions} transitions, {forced} forced at the first high state, '
          f'{fallback} by least number.')


def test_priority_steps():
    """Finite tests on the disjoint union of the transitive coset actions of S3."""
    e, G = group([(1, 2, 0), (1, 0, 2)])
    groups, conj, chosen, mover, D = _section8_subgroups(e, G)
    states = set(chosen.values())
    X = {(H, frozenset(mul(g, k) for k in H)) for H in groups for g in G}
    stab = {x: frozenset(g for g in G if frozenset(mul(g, u) for u in x[1]) == x[1])
            for x in X}
    upper = {K: {x for x in X if K <= stab[x]} for K in groups}
    basis = [X, {x for x in X if len(x[1]) == 2}, {x for x in X if len(x[1]) >= 3}]
    basis += [{x} for x in sorted(X, key=lambda p: (groups.index(p[0]), sorted(p[1])))]
    orders = [(a, _section8_priority(a, D, conj, mover)) for a in itertools.permutations(groups)]
    trials = rejected = no_retry = 0
    for m in list(range(len(groups) + 1)) + [len(basis)]:
        passing = {x: {K for K in groups
                      if all(x not in U or not U.isdisjoint(upper[K]) for U in basis[:m])}
                   for x in X}
        for x in X:
            assert {K for K in groups if x in upper[K]} <= passing[x]
            if m == len(basis):
                assert passing[x] == {K for K in groups if K <= stab[x]}
        for order, priority in orders:
            seen = set(order[:m])
            for H in states:
                left = {K for K in seen if H < K}
                for x in X:
                    candidates = left & passing[x]
                    eligible = {K for K in candidates if chosen[K] in seen}
                    # With the altered rule, remove absent successors before choosing.
                    active = eligible if WRONG else candidates
                    preferred = priority[H] & active
                    greatest = [K for K in preferred if all(J <= K for J in preferred)]
                    pick = (greatest[0] if greatest else min(active, key=order.index, default=H))
                    actual = pick if pick in eligible else None
                    # Independently recover the greatest subgroup as the union of
                    # the preferred groups when that union is itself preferred.
                    pool = priority[H] & candidates
                    union = frozenset().union(*pool)
                    best = union if union in pool else next((K for K in order if K in candidates), None)
                    expected = best if best in eligible else None
                    assert actual == expected, 'priority choice recomputed after absence'
                    trials += 1
                    if best is not None and expected is None:
                        rejected += 1
                        no_retry += bool(eligible)
                    if actual is not None:
                        assert H < actual and chosen[actual] in seen
                        assert len(H) < len(chosen[actual])
                    if m == len(basis) and H < stab[x]:
                        assert actual is not None and actual <= stab[x]
                        if stab[x] in priority[H]:
                            assert actual == stab[x]
    assert no_retry
    print(f'Theorem F. {trials} finite choices on the coset spaces of S3, '
          f'{rejected} absent successors, including {no_retry} with other eligible candidates.')


def test_strips():
    """Classify every configuration on an enlarged interval by the two recorded strips."""
    cases = 0
    for radius in range(4):
        for width in range(3):
            bound = radius + width
            bits = range(-bound, bound + 1)
            for step in range(-width, width + 1):
                first = {}
                for values in itertools.product((0, 1), repeat=len(bits)):
                    lamps = dict(zip(bits, values))
                    record = (step, tuple(lamps[c + j] for c in (-radius, radius)
                                          for j in range(-width, width + 1)
                                          if not WRONG or c + j != bound))
                    # Equal shifts cancel. The quotient is supported in the box
                    # precisely when the two exterior restrictions agree.
                    outside = tuple(lamps[i] for i in bits if abs(i) > radius)
                    assert first.setdefault(record, outside) == outside
                    cases += 1
    print(f'Section 8. Two boundary strips, {cases} records for radii 0 to 3 and widths 0 to 2.')


def test_repeated_bits():
    """Allow arbitrary masks of size at most two on three copies of each bit."""
    cases = 0
    for order in range(1, 5):
        for shift in range(order):
            for source, target in itertools.product(range(order), repeat=2):
                # Left rotation acts on the cyclic group. Use singleton indicators
                # as the separating digits and compare the image at tag zero.
                for bit in range(order):
                    expected = (source + shift) % order == bit
                    destination = target == bit
                    for changed in itertools.product((False, True), repeat=3):
                        if sum(changed) > 2:
                            continue
                        image = [expected != flip for flip in changed]
                        seen = image[:1] if WRONG else image
                        if all(value == destination for value in seen):
                            assert expected == destination
                        cases += 1
    print(f'Section 10. Repeated digits, {cases} finite mask tests on cyclic groups of orders 1 to 4.')


def test_port_table():
    """Check the assignment over all tables on two entries with three ports each."""
    cases = 0
    ports = range(3)
    for mask in range(1 << 9):
        pairs = [(i, j) for i in ports for j in ports if mask & (1 << (3 * i + j))]
        possible = [(a, b) for a in ports for b in ports
                    if all(a == i or b == j for i, j in pairs)]
        if possible:
            a, b = possible[0]
            # An uncovered pair would admit both endpoints while avoiding both bills.
            for i, j in pairs:
                if WRONG:
                    b = (b + 1) % 3
                assert i == a or j == b
            cases += 1
    print(f'Section 3. Of 512 two-entry tables, {cases} admit a covering assignment.')


def test_splice():
    cases = 0
    for k in range(3, 7):
        rows = [list(range(6*i, 6*i + 2 + i % 4)) for i in range(k)]
        T = {z: row[(j + 1) % len(row)] for row in rows for j, z in enumerate(row)}
        for a, b, c in itertools.permutations(range(k), 3):
            q, B, C = rows[a][0], rows[b][0], rows[c][0]
            D = [row[int(i == a and not WRONG)] for i, row in enumerate(rows)]
            # Interchange B and C, then insert each other source just after C.
            F = {B: C, C: B}
            for d in D:
                if d != B and d != C:
                    F[d], F[C] = F[C], d
            S = {x: T[F.get(x, x)] for x in T}
            assert S[q] == T[q], 'the selected successor moved'
            assert S[B] == T[C], 'the new spare has the wrong successor'
            assert set(S.values()) == set(T), 'the new map is not a permutation'
            z = q
            for _ in range(len(T) - 1):
                z = S[z]
                assert z != q, 'a short cycle survived the splice'
            assert S[z] == q
            for i, row in enumerate(rows):
                frozen = row[2:] if i == a else row[1:]
                assert all(S[x] == T[x] and x not in (q, B) for x in frozen)
            cases += 1
    print(f'Theorem 9. Splicing cycles and preserving old edges in {cases} cases.')


# Additional test of the class counts in Lemma 29 and the rate in Proposition 31.
def test_class_counts():
    cases = 0
    for n in range(1, 21):
        r = 2 * n
        for h in range(r, 7 * r):
            q = h // r
            assert r * q <= h <= 2 * r * q
            # Both old errors and additions are largest when they reach the quota.
            assert n * (q + q) <= h
        for j in range(1, 16):
            d = j * j + j + 1
            m = n * d + (0 if WRONG else j)
            for h in range(m, 5 * m):
                w = j * (h // m)
                lost, added = w, j * w
                errors = added + h // m + w
                assert n * errors <= h - lost, 'the rate fails the loss estimate'
                cases += 1
    print(f'Lemma 29 and Proposition 31. Reserve sizes and {cases} rate checks.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions.')
    tests = [
        test_reserve, test_germs, test_splice, test_shift, test_split_labels, test_sweep,
        test_smoothing, test_capture_smoothing, test_class_counts, test_products, test_radicals,
        test_bits, test_star_lists, test_generator, test_chart_averages,
        test_aligned_columns, test_priority_pools, test_priority_steps,
        test_strips, test_repeated_bits, test_port_table,
    ]
    historical = [test_split, test_tokens, test_columns, test_order, test_prefix]
    print('Finite checks')
    for test in tests:
        test()
    print('Earlier examples retained for regression testing only')
    for test in historical:
        test()
    tests += historical
    WRONG = True
    for test in tests:
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                test()
        except (AssertionError, KeyError):
            continue
        raise SystemExit(f'{test.__name__} does not notice the changed rule')
    print(f'All tests passed. Each of the {len(tests)} test functions detected its changed rule.')
    print('Finite tests only.')
