"""Exact checks that go with revision 34 of Clopen Perfect Matchings. Standard library only.
Run:  python check_examples.py      (about one minute; exits with 1 if a check fails)

1. The removal step, Lemma 6. Random finite patterns with parallel labels are unfolded into random
   finite covers, so that many copies lie close together. Copies of ears are removed by the rule of
   the proof, and inequality (5) is checked for EVERY finite set on both sides, by a maximum flow.
2. The same step on a real space, the rational projective line, with six motions each of which
   fixes one point and moves all others. Exact arithmetic; the remaining graph is checked near the
   removed sets.
   In 1 and 2 the rule is also broken on purpose, and then the check has to fail.
3. The rotation groups used for Theorem D.
4. Inequality (11), the expansion of rational rotations behind Theorem L, with a control.
5. The two doubling identities for the rational ends of the free group.
6. The rotations of Lemma 11: statement (13) for short words, and parts (iii) and (iv) in dimensions 3 to 12.
7. The graph of Theorem M in exact arithmetic. The smallest ratio |N(F)|/|F| over all sets F of targets
   in finite windows, for two and three copies, with a control in which the caps are not removed. The linear
   inequalities (42) behind Theorem M(c), with an example in dimension four in which five of them have no solution.
8. Graphs that are not bipartite: the constants of Lemma 16, and the removal step of Lemma 19 on
   random covers, where the condition is checked for EVERY finite set; again with a control.
9. The expansion behind Theorem D(c), and the Hall condition behind statement (57) and Theorem Q(d), with a control.
10. Section 12 on finite and eventually periodic words: the new pieces in Lemma 22, for the decompositions in the proof
    of Theorem Q and for the 2m pieces of Theorem I, with a control; and the four sets in the example with Moebius maps.
11. Proposition J: the Euler characteristic in its proof, on random polyhedral sets in simplices. The space of words of the
    free group: the function (60), the equations (3) for pieces of small depth, and the four Borel pieces. With controls.
12. Section 14: the functions of Lemma 29 and the periods that belong to them, the 2m pieces of Theorem S(b), the spaces of
    decompositions, the step from two to three copies in Proposition 34, the coloring in the proof of Proposition 38, Lemma 31
    as it is used for Theorem S(c), coinduced actions of finite groups, the estimate of Lemma 36 for finite groups, and two
    steps of other proofs. Minimal actions: the points of the space in Lemma 32 and its approximately invariant maps; for
    the free-group construction in Section 14.1 the period of the second factor and points that are moved into given open sets by the three steps of the
    proof; and the gap in the proof of [Suz17c, Theorem 4.5]. With controls.
13. Four dimensions: the rank-one identity, six rank and positivity checks, interpolation, and tight unions.
14. Three dimensions: unsigned translated-letter counts and the polar cap checks from revision 21.
15. Three dimensions, three pieces per copy: directed displacement, interpolation, separation
    of the angular scales and a finite search over runs of colors, with and without end marks.
16. Borel doubling on colored trees. Check the clopen ranks, signed path counts, median
    choices, synchronization of finite layers and the integer recurrence.
17. Open comparison. Check the labeled greedy construction, quotient labels, strict interval
    assignments and the free-group prefix estimate.
18. Periods, Section 16. Equations for a choice of ends, weights on cycles, the lower bound for
    F_3 x Z/2 on two finite levels, the cycles in the proof of Proposition 46, the new free generator of Lemma 47 in
    free groups, good sets and repaired flows on F_2 x Z, and the marks of Section 16.10 on three scales, with a
    control. For Section 16.11 we also check the two lists of level values on finite subgroup domains.
19. Dense images and distances in finite Borel compression games.
20. Point counting, row shifts and sumsets in open comparison.
21. Monotone filling on finite truncations, coding and layer arithmetic in Theorem T.
22. Compression, comparison and prefix rules.
23. Ranks, pairing, finite lists, orders and star swaps.
24. Exchanges at radii two and three, local scores and the binary exception.
25. Edge colors, residue weights, star choices and exact flux systems in Section 13.
26. Cell coefficients and attainable copy counts for the cubic forests in Section 13.
27. Integer edge games, return paths and weights for the minimal forests.
28. Invariant charges, clopen partitions and one-sided matching rules.
29. Delayed copy counts, terminal adjustments, charges, cyclic color restrictions and rounding.
These are finite checks. They support the proofs and do not replace them."""
import itertools, random, sys
import runpy
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr
from heapq import heappop, heappush
from math import gcd, isqrt, lcm
from pathlib import Path

sys.setrecursionlimit(10000)

# ------------------------------------------------------------------ expansion of all finite sets
class Flow:
    """maximum flow with integer capacities (Dinic)"""
    def __init__(self, n): self.g = [[] for _ in range(n)]
    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])]); self.g[v].append([u, 0, len(self.g[u]) - 1])
    def run(self, s, t):
        total = 0
        while True:
            level = [-1]*len(self.g); level[s] = 0; queue = deque([s])
            while queue:
                u = queue.popleft()
                for v, c, _ in self.g[u]:
                    if c and level[v] < 0: level[v] = level[u] + 1; queue.append(v)
            if level[t] < 0: return total
            it = [0]*len(self.g)
            def push(u, f):
                if u == t: return f
                while it[u] < len(self.g[u]):
                    e = self.g[u][it[u]]
                    if e[1] and level[e[0]] == level[u] + 1:
                        d = push(e[0], min(f, e[1]))
                        if d: e[1] -= d; self.g[e[0]][e[2]][1] += d; return d
                    it[u] += 1
                return 0
            while True:
                f = push(s, 1 << 60)
                if not f: break
                total += f

def expands(N, factor, outside=lambda v: 0):
    """True exactly when |N(F)| >= factor*|F| for every finite set F of keys of N.
    outside(v) counts further neighbours of v that no other vertex has."""
    factor = Fr(factor); p, q = factor.numerator, factor.denominator
    left = [v for v in N if p > q*outside(v)]
    right = {}
    for v in left:
        for u in N[v]: right.setdefault(u, len(right))
    f = Flow(2 + len(left) + len(right)); need = 0
    for i, v in enumerate(left):
        f.add(0, 2 + i, p - q*outside(v)); need += p - q*outside(v)
        for u in N[v]: f.add(2 + i, 2 + len(left) + right[u], 1 << 50)
    for j in right.values(): f.add(2 + len(left) + j, 1, q)
    return f.run(0, 1) == need

def find_ears(M, N, outside=lambda v: 0):
    """Lemma 3 for a set M of edges (source, target). Returns [(ear, a0, b_end)]; None is an outside neighbour."""
    M, done, result = set(M), set(), []
    covered = {v for e in M for v in e}
    while done != M:
        rest = M - done; taken = {v for e in rest for v in e}
        def free(v): return [u for u in sorted(N[v], key=repr) if u not in taken] + ([None] if outside(v) else [])
        last = None
        for start in sorted(rest, key=repr):
            if not free(start[1]): continue
            prev, queue = {start: None}, deque([start])
            while queue:
                e = queue.popleft()
                if free(e[0]): last = e; break
                for f in sorted(rest, key=repr):
                    if f not in prev and f[1] in N[e[0]]: prev[f] = e; queue.append(f)
            if last: break
        assert last, 'Lemma 3 fails'
        ear = [last]
        while prev[ear[-1]]: ear.append(prev[ear[-1]])
        ear.reverse()
        def pick(c): return next((u for u in c if u in covered), c[0])        # attached ends are the harder case
        result.append((ear, pick(free(ear[0][1])), pick(free(ear[-1][0])))); done |= set(ear)
    return result

# ------------------------------------------------------------------ 1. random patterns and covers
# A vertex is ('A', ...) or ('B', ...). 'Rim' vertices stand for roots of infinite trees: each has two
# further neighbours of its own, counted by outside().
def rim(v): return 2 if v[1] == 'rim' else 0

def neighbours(E, dead=()):
    N = {v: set() for e in E for v in e if v not in dead}
    for a, b in E:
        if a not in dead and b not in dead: N[a].add(b); N[b].add(a)
    return N

def smallest_ratio(N, side):
    """min |N(F)|/|F| over all nonempty finite F on one side, capped at 2; rim vertices never lower it"""
    V = [v for v in N if v[0] == side and not rim(v)]
    return min([Fr(2)] + [Fr(len(set().union(*(N[v] for v in F))), r) for r in range(1, len(V) + 1) for F in itertools.combinations(V, r)])

def random_pattern(rng):
    nA, nB = rng.randint(1, 5), rng.randint(1, 5); E = []
    for a in range(nA):
        for b in range(nB): E += [(('A', a), ('B', b))]*rng.choices([0, 1, 2], [40, 45, 15])[0]
    for a in range(nA): E += [(('A', a), ('B', 'rim', a, k)) for k in range(rng.choice([0, 0, 1, 1, 2]))]
    for b in range(nB): E += [(('A', 'rim', b, k), ('B', b)) for k in range(rng.choice([0, 0, 1, 1, 2]))]
    return E

def random_matching(N, rng):
    """covers every vertex that is not on the rim; it extends to a perfect matching of the infinite graph"""
    m = {}
    def extend():
        todo = [v for v in N if not rim(v) and v not in m]
        if not todo: return True
        v = min(todo, key=lambda v: (sum(u not in m for u in N[v]), rng.random()))
        for u in rng.sample(sorted(N[v], key=repr), len(N[v])):
            if u in m: continue
            m[v], m[u] = u, v
            if extend(): return True
            del m[v], m[u]
        return False
    return m if extend() else None

def largest_tight(N, side):
    V = [v for v in N if v[0] == side and not rim(v)]
    return max((F for r in range(len(V) + 1) for F in itertools.combinations(V, r) if len(set().union(*(N[v] for v in F))) == r), key=len)

def one_trial(rng, rule):
    E = random_pattern(rng)
    if len(E) < 2: return None
    N = neighbours(E); margin = min(smallest_ratio(N, 'A'), smallest_ratio(N, 'B')) - 1
    inner = [v for v in N if not rim(v)]
    if margin <= 0 or not inner: return None
    m = random_matching(N, rng); assert m, 'Lemma 1 fails'
    x = rng.choice(inner); dead = {x, m[x]}
    for side in 'AB':                                                        # Lemma 2
        for v in largest_tight(neighbours(E, dead), side): dead |= {v, m[v]}
    M = {(v, m[v]) for v in dead if v[0] == 'A'}
    N2 = neighbours(E, dead); eps = min(smallest_ratio(N2, 'A') - 1, smallest_ratio(N2, 'B') - 1, margin, Fr(1))
    assert eps > 0, 'Lemma 2 fails'
    eps1 = eps/(2*len(M) + 1)
    sheets = rng.randint(1, 12); perm = []                                   # a random cover
    for a, b in E:
        p = list(range(sheets))
        if not rim(a) and not rim(b): rng.shuffle(p)
        perm.append(p)
    def label(a, b): return rng.choice([i for i, e in enumerate(E) if e == (a, b)])
    def forward(i, s): return perm[i][s]
    def backward(i, s): return perm[i].index(s)
    mu = {e: label(*e) for e in sorted(M, key=repr)}; removed = set(); attached = False
    E_ears = find_ears(M, N, rim)
    for ear, a0, b_end in E_ears:
        link = [label(e[0], f[1]) for e, f in zip(ear, ear[1:])]
        first = label(a0, ear[0][1]) if a0 else None; last = label(ear[-1][0], b_end) if b_end else None
        attached |= a0 in dead or b_end in dead
        def copy(s):
            c = [s]
            for j, f in enumerate(ear[1:]): c.append(backward(mu[f], forward(link[j], c[-1])))
            return c
        density = rng.choice([0.2, 0.5, 0.8]); start = {s for s in range(sheets) if rng.random() < density}
        if rule != 'attached ears ignored':
            for s in range(sheets):
                c = copy(s)
                if a0 and (a0, backward(first, forward(mu[ear[0]], s))) in removed: start.add(s)
                if b_end and (b_end, forward(last, c[-1])) in removed: start.add(s)
        for s in start:
            for e, t in zip(ear, copy(s)):
                if rule == 'ears removed in parts' and rng.random() < 0.3: continue
                removed |= {(e[0], t), (e[1], forward(mu[e], t))}
    left = {(v, s): set() for v in N for s in range(sheets) if (v, s) not in removed}
    for i, (a, b) in enumerate(E):
        for s in range(sheets):
            u, w = (a, s), (b, forward(i, s))
            if u in left and w in left: left[u].add(w); left[w].add(u)
    good = all(expands({v: left[v] for v in left if v[0][0] == side}, 1 + eps1, lambda v: rim(v[0])) for side in 'AB')
    return good, len(M), max(len(e[0]) for e in E_ears), attached

def part1(trials=20000, control=4000):
    ok = True
    for rule, count in (('rule of the proof', trials), ('attached ears ignored', control), ('ears removed in parts', control)):
        rng = random.Random(20261223); runs = fails = long_ears = attached = biggest = 0
        while runs < count:
            r = one_trial(rng, rule)
            if r is None: continue
            runs += 1; fails += not r[0]; biggest = max(biggest, r[1]); long_ears += r[2] > 1; attached += r[3]
        print(f'  {rule:22s}: {runs} covers, inequality (5) fails in {fails}'
              + (f' (patterns up to {biggest} edges, {long_ears} with an ear of length > 1, {attached} with attached ears)' if rule == 'rule of the proof' else ''))
        ok &= (fails == 0) if rule == 'rule of the proof' else (fails > 0)
    return ok

# ------------------------------------------------------------------ 2. the rational projective line
def norm(p, q):
    g = gcd(p, q); p //= g; q //= g
    return (-p, -q) if q < 0 or (q == 0 and p < 0) else (p, q)
def act(M, z): return norm(M[0]*z[0] + M[1]*z[1], M[2]*z[0] + M[3]*z[1])
def mul(A, B): return (A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3], A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3])
def inv(M): return (M[3], -M[1], -M[2], M[0])
# With A = [1 2; 0 1] and B = [1 0; 2 1], the motions B^i A B^-i, i = 1..6, freely generate a free group.
# B^i A B^-i fixes 1/(2i) and moves every other point. Three motions for each of two copies:
MOTION = [((i - 1)//3 + 1, (1 - 4*i, 2, -8*i*i, 1 + 4*i)) for i in range(1, 7)]

class Line:
    """the graph of Corollary C on Q + infinity; removed sets are { z : |G z| < sqrt(2) 10^-m } on a tag"""
    def __init__(self): self.sets = []
    def gone(self, v):
        for tag, G, m, _ in self.sets:
            if tag != v[1]: continue
            P = G[0]*v[0][0] + G[1]*v[0][1]; Q = G[2]*v[0][0] + G[3]*v[0][1]
            if P == 0: return True
            if Q == 0: continue
            d = 2*P.bit_length() + 2*m*3.321928094887362 - 2*Q.bit_length() - 1
            if d < -2.5 or (d <= 2.5 and P*P*10**(2*m) < 2*Q*Q): return True   # sqrt(2) is irrational: no ties
        return False
    def around(self, v):
        out = []
        for i, (j, s) in enumerate(MOTION):
            u = (act(s, v[0]), j) if v[1] == 0 else (act(inv(s), v[0]), 0) if v[1] == j else None
            if u and not self.gone(u): out.append((i, u))
        return out
    def ball(self, x, radius):
        dist, N, queue = {x: 0}, {}, deque([x])
        while queue:
            v = queue.popleft()
            if dist[v] == radius: continue
            N[v] = {u for _, u in self.around(v)}
            for u in N[v]:
                if u not in dist: dist[u] = dist[v] + 1; queue.append(u)
        return dist, N                                                       # N is complete at distance < radius

def tight(N, source_side, dead):
    """the largest tight set inside a window, or None if finite Hall fails there"""
    left = [v for v in N if (v[1] == 0) == source_side and v not in dead]; right = {}
    for v in left:
        for u in N[v] - dead: right.setdefault(u, len(right))
    f = Flow(2 + len(left) + len(right))
    for i, v in enumerate(left):
        f.add(0, 2 + i, 1)
        for u in N[v] - dead: f.add(2 + i, 2 + len(left) + right[u], 1 << 40)
    for j in right.values(): f.add(2 + len(left) + j, 1, 1)
    if f.run(0, 1) < len(left): return None
    reach, queue = {1}, deque([1])
    while queue:
        w = queue.popleft()
        for v, _, k in f.g[w]:
            if v not in reach and f.g[v][k][1]: reach.add(v); queue.append(v)
    return [v for i, v in enumerate(left) if 2 + i not in reach]

def match(F, N, dead):
    m = {}
    def augment(v, seen):
        for u in sorted(N[v] - dead - seen):
            seen.add(u)
            if u not in m or augment(m[u], seen): m[u] = v; return True
        return False
    for v in F: assert augment(v, set())
    return [(v, u) for u, v in m.items()]

def bezout(a, b):
    if b == 0: return (1 if a > 0 else -1, 0)
    q, r = divmod(a, b); x, y = bezout(b, r); return (y, x - q*y)

def line_stage(L, x, digits=30, radius=5):
    """one step of Lemma 6 at x; among the safe edges at x, take one with the largest pattern"""
    while True:
        dist, N = L.ball(x, radius); best = None
        for y in sorted(N[x]):
            dead = {x, y}
            if tight(N, True, dead) is None or tight(N, False, dead) is None: continue
            M = [(x, y) if x[1] == 0 else (y, x)]
            for side in (True, False):
                for v, u in match(tight(N, side, dead), N, dead): M.append((v, u) if side else (u, v)); dead |= {v, u}
            if best is None or len(M) > len(best): best = M
        assert best, 'no safe edge'
        if max(dist[v] for e in best for v in e) <= radius - 2: break
        radius += 1
    M = best
    def label(a, b): return next(i for i, u in L.around(a) if u == b)
    mu = {e: MOTION[label(*e)][1] for e in M}; place, info, attach = {}, [], []
    for n, (ear, a0, b_end) in enumerate(find_ears(M, N)):
        c = ear[0][0][0]; words = [(1, 0, 0, 1)]
        for e, f in zip(ear, ear[1:]): words.append(mul(inv(mu[f]), mul(MOTION[label(e[0], f[1])][1], words[-1])))
        for e, w in zip(ear, words):
            assert act(w, c) == e[0][0]; place[e[0]] = (n, w); place[e[1]] = (n, mul(mu[e], w))
        p, q = bezout(*c); info.append((c, words, (c[1], -c[0], p, q), ear))
        if b_end in place and place[b_end][0] < n:
            k, w = place[b_end]; attach.append((k, n, mul(inv(words[-1]), mul(inv(MOTION[label(ear[-1][0], b_end)][1]), w))))
        if a0 in place and place[a0][0] < n:
            k, w = place[a0]; attach.append((k, n, mul(inv(mu[ear[0]]), mul(MOTION[label(a0, ear[0][1])][1], w))))
    top = max([m for _, _, m, _ in L.sets], default=0); size = [0]*len(info)
    for n in reversed(range(len(info))):                                     # U_r first, U_1 last
        c, words, g, ear = info[n]
        pieces = [(0, mul(g, inv(w))) for w in words] + [(e[1][1], mul(g, inv(mul(mu[e], w)))) for e, w in zip(ear, words)]
        m = max([top] + [len(str(max(map(abs, G)))) + 2 for _, G in pieces])
        for k, n2, phi in attach:
            if k == n:                                                       # (ii): the attaching word maps U_n into U_n2
                assert act(phi, c) == info[n2][0]
                m = max(m, size[n2] + 2, len(str(max(map(abs, mul(info[n2][2], mul(phi, inv(g))))))) + 2)
        size[n] = m + digits
        for tag, G in pieces: L.sets.append((tag, G, size[n], (n, len(info))))
    assert L.gone(x)
    return dict(pattern=len(M), attached=len(attach), centre=info[-1][2], sizes=size, pieces=[(t, G) for t, G, _, _ in L.sets[-2*len(M):]])

def near(G, m, s):                                                          # a rational z with G z about s*sqrt(2)*10^-m
    return act(inv(G), norm(int(s*1414213562373095), 10**(15 + m)))

def windows(L, history, count, rng, between=False):
    bad = done = 0
    while done < count:
        h = rng.choice(history)
        if between:                                                          # between the two sizes of an attached pair
            v = (near(h['centre'], h['sizes'][0], rng.choice([-1, 1])*10**rng.uniform(-4.5, -0.5)), 0)
        else:
            tag, G = rng.choice(h['pieces']); m = next(m for t, G2, m, _ in L.sets if (t, G2) == (tag, G))
            v = (near(G, m, rng.choice([-1, 1])*rng.choice([rng.uniform(1, 3), 10**rng.uniform(0, 6)])), tag)
            if tag == 0:
                s = rng.choice(MOTION)[1]
                for _ in range(rng.choice([0, 0, 1, 5, 50])): v = (act(s, v[0]), 0)
        if L.gone(v): continue
        _, N = L.ball(v, 4); done += 1
        bad += not all(expands({u: N[u] for u in N if (u[1] == 0) == side}, Fr(1001, 1000)) for side in (True, False))
    return bad

def part2(stages=25, count=500, control=150):
    L, rng, history = Line(), random.Random(7), []
    dist, _ = L.ball(((1, 2), 0), 4)
    while len(history) < stages:
        alive = [v for v in dist if not L.gone(v)]; degree = {}
        def deg(v):
            if v not in degree: degree[v] = len({u for _, u in L.around(v)})
            return degree[v]
        x = min(alive, key=lambda v: (min(deg(u) for _, u in L.around(v)), deg(v), rng.random()))   # the tightest place
        history.append(line_stage(L, x))
    pairs = [h for h in history if h['attached']]
    bad = windows(L, history, count, random.Random(1))
    print(f'  {stages} stages, {sum(h["pattern"] > 1 for h in history)} with more than one edge, {len(pairs)} with attached ears')
    print(f'  rule of the proof     : {count} windows next to the removed sets, no positive margin in {bad}')
    keep = list(L.sets); L.sets = []
    for tag, G, m, (n, total) in keep:                                       # break (ii): shrink the attached ear below the first one
        h = next(h for h in history if (tag, G) in h['pieces'])
        L.sets.append((tag, G, h['sizes'][0] + 5 if h['attached'] and n == total - 1 else m, None))
    broken = windows(L, pairs, control, random.Random(2), between=True)
    print(f'  condition (ii) broken : {control} windows, no positive margin in {broken}')
    return bad == 0 and broken > 0

# ------------------------------------------------------------------ 3. Theorem D
def mm(A, B): return [[sum(a*b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def tr(A): return [list(r) for r in zip(*A)]
def det(A): return A[0][0] if len(A) == 1 else sum((-1)**j*A[0][j]*det([r[:j] + r[j+1:] for r in A[1:]]) for j in range(len(A)))
def unit(n): return [[Fr(i == j) for j in range(n)] for i in range(n)]

c, s = Fr(-3, 5), Fr(4, 5)
mu = [[Fr(1), Fr(0), Fr(0)], [Fr(0), c, -s], [Fr(0), s, c]]; nu = [[c, -s, Fr(0)], [s, c, Fr(0)], [Fr(0), Fr(0), Fr(1)]]

def part3():
    e = lambda i, j: [[Fr({r, k} == {i, j}) for k in range(3)] for r in range(3)]
    add = lambda *t: [[sum(w*A[r][k] for w, A in t) for k in range(3)] for r in range(3)]
    d = [[Fr(1), 0, 0], [0, Fr(-1), 0], [0, 0, 0]]; e12, e13, e23 = e(0, 1), e(0, 2), e(1, 2)
    basis = [[[Fr(1), 0, 0], [0, Fr(1), 0], [0, 0, Fr(-2)]], add((1, e12), (1, e13), (1, e23)), add((-1, e12), (1, e13), (-1, d)),
             add((-1, e12), (1, e23), (1, d)), add((-1, e13), (1, e23), (-1, d))]
    dot = lambda A, B: sum(mm(A, B)[i][i] for i in range(3))
    ok = all(dot(A, B) == (6 if i == j else 0) for i, A in enumerate(basis) for j, B in enumerate(basis))
    five = lambda g: tr([[dot(B, mm(mm(g, A), tr(g)))/6 for B in basis] for A in basis])
    ok &= all(mm(five(g), tr(five(g))) == unit(5) and det(five(g)) == 1 for g in (mu, nu, mm(mu, nu)))
    ok &= five(mm(mu, nu)) == mm(five(mu), five(nu))
    print('  dimension 5: basis orthogonal with norm 6, action rational, orthogonal, of determinant 1:', ok)
    q = lambda a, b: (a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
                      a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0])
    E = [tuple(Fr(i == j) for j in range(4)) for i in range(4)]; ok4 = True
    for w, g in (((c, s, Fr(0), Fr(0)), mu), ((c, Fr(0), Fr(0), s), nu)):
        conj = (w[0], -w[1], -w[2], -w[3]); left = tr([q(w, x) for x in E])
        ok4 &= mm(left, tr(left)) == unit(4) and det(left) == 1 and tr([list(q(q(w, x), conj))[1:] for x in E[1:]]) == mm(g, g)
    print('  dimension 4: left multiplications in SO_4(Q), conjugations equal to mu^2 and nu^2:', ok4)
    gens = {'a': mu, 'A': tr(mu), 'b': nu, 'B': tr(nu)}; words, count, free = [('', unit(3))], 0, True
    for _ in range(7):
        words = [(w + x, mm(M, gens[x])) for w, M in words for x in gens if not w or w[-1] != x.swapcase()]
        count += len(words); free &= all(M != unit(3) for _, M in words)
    print(f'  dimension 3: none of the {count} reduced words of length 1 to 7 is the identity:', free)
    sums = all(any((n - 3*a) % 4 == 0 for a in range(n//3 + 1)) for n in range(6, 201))
    print('  every n from 6 to 200 has the form 3a + 4b:', sums)
    return ok and ok4 and free and sums

# ------------------------------------------------------------------ 4. inequality (11)
def power(A, n):
    R = unit(3)
    for _ in range(n): R = mm(R, A)
    return R
def axis(R): return (R[2][1] - R[1][2], R[0][2] - R[2][0], R[1][0] - R[0][1])    # fixed vector of a rotation that is not a half-turn
def on3(R, x): return tuple(sum(a*b for a, b in zip(r, x)) for r in R)
def on5(R, M): return tuple(map(tuple, mm(mm(R, M), tr(R))))                      # symmetric 3x3 matrices of trace zero
def matrix(v): q = sum(a*a for a in v)/3; return tuple(tuple(v[i]*v[j] - (q if i == j else 0) for j in range(3)) for i in range(3))

def surplus(act, G, x, size, rng):
    """|union of the g E, g in G| - (|G|-1)|E| for a set E of at most size points, grown from x by steps h^-1 g"""
    E, seen = [x], {x}
    for _ in range(20*size):
        if len(E) == size: break
        z = act(tr(rng.choice(G)), act(rng.choice(G), rng.choice(E)))
        if z not in seen: seen.add(z); E.append(z)
    return len({act(g, p) for g in G for p in E}) - (len(G) - 1)*len(E)

def part4():
    rng = random.Random(4); found = {0: 0, 1: 0}; bad = tests = 0
    for k in (3, 4, 5, 7):
        G = [mm(mm(power(nu, i), mu), tr(power(nu, i))) for i in range(1, k + 1)]          # nu^i mu nu^-i
        starts = [tuple(Fr(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3)) for _ in range(4)]
        starts += [axis(mm(tr(g), h)) for g, h in itertools.combinations(G, 2)]            # points with a short cycle
        while len(starts) < k*(k - 1)//2 + 16:
            g, h, i, j = (rng.choice(G) for _ in range(4))
            if g != h != i != j != g and not (g == i and h == j): starts.append(axis(mm(mm(tr(g), h), mm(tr(i), j))))
        for v in starts:
            if not any(v): continue
            for act, x in ((on3, v), (on5, matrix(v))):
                for _ in range(6):
                    d = surplus(act, G, x, rng.choice([1, 2, 3, 5, 8, 13, 21]), rng); tests += 1; bad += d < 0
                    if d in found: found[d] += 1
    print(f'  dimensions 3 and 5, 3 to 7 rotations: {tests} sets, (11) fails in {bad}; surplus 0 in {found[0]} and 1 in {found[1]}')
    G = [power(mu, i) for i in range(1, 6)]; E = [on3(power(mu, i), (Fr(1), Fr(2), Fr(3))) for i in range(20)]
    control = len({on3(g, p) for g in G for p in E}) - 4*len(E)
    print('  control, five rotations about one axis: (11) fails:', control < 0)
    return bad == 0 and found[0] > 0 and control < 0

# ------------------------------------------------------------------ 5. rational ends
def reduce(w):
    out = []
    for x in w:
        if out and out[-1] == x.swapcase(): out.pop()
        else: out.append(x)
    return ''.join(out)
def normal(u, v):                                                            # canonical form of the infinite word u v v v ...
    u = reduce(u)
    while u and u[-1].swapcase() == v[0]: u, v = u[:-1], v[1:] + v[0]
    while u and u[-1] == v[-1]: u, v = u[:-1], v[-1] + v[:-1]
    return next((u, v[:d]) for d in range(1, len(v) + 1) if len(v) % d == 0 and v[:d]*(len(v)//d) == v)

def part5():
    points = set()
    for lu in range(4):
        for u in map(''.join, itertools.product('aAbB', repeat=lu)):
            if reduce(u) != u: continue
            for lv in range(1, 4):
                for v in map(''.join, itertools.product('aAbB', repeat=lv)):
                    if all(v[i] != v[(i + 1) % lv].swapcase() for i in range(lv)) and not (u and u[-1].swapcase() == v[0]): points.add(normal(u, v))
    first = lambda e: (e[0] + e[1])[0]
    ok = all((first(e) == x) != (first(normal(x.swapcase() + e[0], e[1])) == x.swapcase()) for e in points for x in 'ab')
    print(f'  both doubling identities hold on {len(points)} eventually periodic words:', ok)
    return ok

# ------------------------------------------------------------------ 6. the rotations of Lemma 11
def qmul(a, b):
    return (a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
            a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0])
def qconj(a): return (a[0], -a[1], -a[2], -a[3])
ONE = (Fr(1), Fr(0), Fr(0), Fr(0)); U4 = (c, s, Fr(0), Fr(0)); S4 = (c, Fr(0), Fr(0), s)      # the quaternions u and s
Q4 = [tuple(Fr(i == j) for j in range(4)) for i in range(4)]
def dot(x, y): return sum(a*b for a, b in zip(x, y))
def apply(A, x): return [dot(r, x) for r in A]
def minus(x, y): return [a - b for a, b in zip(x, y)]
SYM = [[[Fr(x) for x in r] for r in A] for A in (((1, 0, 0), (0, 1, 0), (0, 0, -2)), ((0, 1, 1), (1, 0, 1), (1, 1, 0)),
       ((-1, -1, 1), (-1, 1, 0), (1, 0, 0)), ((1, -1, 0), (-1, -1, 1), (0, 1, 0)), ((-1, 0, -1), (0, 1, 1), (-1, 1, 0)))]
def trace(A, B): return sum(A[i][k]*B[k][i] for i in range(3) for k in range(3))

def rotations(n):
    """b, sigma in SO_n(Q), an orthogonal basis of E = Fix(b), and the vector e"""
    def conjugation(q): return tr([list(qmul(qmul(q, Q4[i]), qconj(q))[1:]) for i in (1, 2, 3)])
    if n == 5:
        five = lambda g: tr([[trace(mm(mm(g, A), tr(g)), B)/6 for B in SYM] for A in SYM])
        e = [trace([[Fr(2), 0, 0], [0, Fr(-1), 0], [0, 0, Fr(-1)]], B)/6 for B in SYM]
        return five(conjugation(U4)), five(conjugation(S4)), [e], e
    four = next(k for k in range(n//4 + 1) if (n - 4*k) % 3 == 0); mats = []
    types = [3]*((n - 4*four)//3) + [4]*four
    for name in 'bs':
        A = [[Fr(0)]*n for _ in range(n)]; at = 0
        for j, d in enumerate(types, 1):
            q = S4
            if name == 'b':
                q = ONE
                for _ in range(j): q = qmul(q, U4)
            B = conjugation(q) if d == 3 else tr([list(qmul(qmul(q, x), qconj(q) if name == 'b' else ONE)) for x in Q4])
            for i in range(d):
                for k in range(d): A[at + i][at + k] = B[i][k]
            at += d
        mats.append(A)
    E, e, at = [], [Fr(0)]*n, 0
    for d in types:
        for i in range(1 if d == 3 else 2): E.append([Fr(k == at + i) for k in range(n)])
        e[at] = Fr(1); at += d
    return mats[0], mats[1], E, e

def project(E, x): return [sum(dot(x, f)/dot(f, f)*f[i] for f in E) for i in range(len(x))]
def special_vectors(b, sigma, E, e):
    v = minus(project(E, apply(sigma, e)), apply(sigma, e)); back = tr(sigma)
    z0 = [-x for x in apply(back, v)]
    return v, z0, apply(back, minus(z0, v)), apply(back, minus(apply(b, z0), v))
def independent(rows):
    rows, r = [list(x) for x in rows], 0
    for col in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][col]/rows[r][col]; rows[i] = [x - f*y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r

def part6():
    letters = {x: tuple(int(5*t) for t in q) for x, q in (('u', U4), ('s', S4), ('U', qconj(U4)), ('S', qconj(S4)))}
    layer, count, ok = [('', (1, 0, 0, 0))], 0, True
    for _ in range(8):
        layer = [(w + x, qmul(q, letters[x])) for w, q in layer for x in letters if not w or w[-1] != x.swapcase()]
        for w, q in layer: count += 1; ok &= any(t % 5 for t in q) and (w[0] == w[-1].swapcase() or q[0] % 5 != 0)
    print(f'  statement (13) holds for all {count} reduced words of length 1 to 8:', ok)
    good, norms5 = True, None
    for n in range(3, 13):
        b, sigma, E, e = rotations(n); v, *z = special_vectors(b, sigma, E, e); orbit = [v]
        for _ in range(n): orbit.append(apply(b, orbit[-1]))
        good &= all(mm(A, tr(A)) == unit(n) for A in (b, sigma)) and all(apply(b, f) == f for f in E) and independent(orbit) == n - len(E)
        good &= all(dot(v, f) == 0 for f in E) and not any(apply(b, x) == x for x in z) and len({dot(x, x) for x in z}) == 3
        if n == 5: norms5 = [dot(x, x)/dot(v, v) for x in z]
    good &= norms5 == [1, Fr(57332, 24125), Fr(118605636, 75390625)]
    print('  Lemma 11 (iii) and (iv) hold in dimensions 3 to 12:', good)
    return ok and good

# ------------------------------------------------------------------ 7. the graph of Theorem M
def worst(N):
    """the smallest value of |N(F)|/|F| over all nonempty sets F of keys of N, by maximum flow"""
    keys = list(N); right = {}
    for v in keys:
        for u in N[v]: right.setdefault(u, len(right))
    p, q = 5, 1
    while True:
        f = Flow(2 + len(keys) + len(right))
        for i, v in enumerate(keys):
            f.add(0, 2 + i, p)
            for u in N[v]: f.add(2 + i, 2 + len(keys) + right[u], 1 << 50)
        for j in right.values(): f.add(2 + len(keys) + j, 1, q)
        if f.run(0, 1) == p*len(keys): return Fr(p, q)
        seen, queue = {0}, deque([0])
        while queue:
            for v, cap, _ in f.g[queue.popleft()]:
                if cap and v not in seen: seen.add(v); queue.append(v)
        F = [v for i, v in enumerate(keys) if 2 + i in seen]
        r = Fr(len(set().union(*(N[v] for v in F))), len(F)); p, q = r.numerator, r.denominator

class Balls:
    """the graph of Section 10 in exact arithmetic, for m copies, with r^2 = 1 + 1/(7*10^60); no point used here has norm r.
    A point is (X, k) and stands for X/(6^6 * 10^30 * 5^k). The rotations a_{j,2}, a_{j,3} are sigma^l b sigma^-l, l = 1, 2, 3, ..."""
    D0 = 6**6*10**30                                                         # in dimension 5 the matrices have denominators 3
    def __init__(self, n, m, caps=True, kappa=Fr(1, 5), lam=Fr(1, 10**5), rho=Fr(1, 10**11)):
        b, sigma, E, e = rotations(n); v, z0, *_ = special_vectors(b, sigma, E, e); self.n, self.m, self.E, self.lam = n, m, E, lam
        def ints(A):                                                         # A = (integral matrix)/(q * 5^k)
            q, k = lcm(*(x.denominator for r in A for x in r)), 0
            while q % 5 == 0: q, k = q//5, k + 1
            return [[int(x*q*5**k) for x in r] for r in A], k, q
        self.b, self.sigma = ints(b), ints(sigma); self.bi, self.si = ints(tr(b)), ints(tr(sigma)); self.a, l, P = {}, 0, unit(n)
        for j in range(1, m):
            for i in (2, 3):
                P = mm(sigma, P); g = mm(mm(P, b), tr(P)); self.a[j, i] = ints(g), ints(tr(g))
        self.w = [lam*x for x in v]; self.W = self.point(self.w); self.c = self.point([lam*x for x in e])
        self.zeta = {0: self.point([lam*x for x in z0])}
        for j in range(2, m): self.zeta[j] = self.point([Fr(3, 10*(j - 1))*lam*x for x in z0])
        w2 = dot(self.w, self.w); eps = Fr(1, 7*10**9); self.w2 = w2; self.r2 = 1 + Fr(1, 7*10**60); self.rho2 = rho*rho*(1 + eps)
        self.al1 = w2/(4*kappa*kappa)*(1 + eps)*(1 if caps else Fr(1, 10**4)); self.al2 = w2*(1 + eps)*(1 if caps else Fr(1, 10**4)); self.memo = {}
    def point(self, x):
        X, k = [Fr(t)*self.D0 for t in x], 0
        while any(t.denominator != 1 for t in X): X, k = [5*t for t in X], k + 1; assert k < 80
        return self.lower([int(t) for t in X], k)
    def lower(self, X, k):
        while k and all(t % 5 == 0 for t in X): X, k = [t//5 for t in X], k - 1
        return tuple(X), k
    def move(self, A, x):
        y = [sum(a*t for a, t in zip(r, x[0])) for r in A[0]]; assert not any(t % A[2] for t in y)
        return self.lower([t//A[2] for t in y], x[1] + A[1])
    def add(self, x, y, sign=1):
        k = max(x[1], y[1]); f, g = 5**(k - x[1]), sign*5**(k - y[1])
        return self.lower([f*s1 + g*s2 for s1, s2 in zip(x[0], y[0])], k)
    def t(self, x): return self.add(self.move(self.sigma, x), self.W)
    def ti(self, x): return self.move(self.si, self.add(x, self.W, -1))
    def square(self, x): return Fr(sum(t*t for t in x[0]), (self.D0*5**x[1])**2)
    def off(self, x):                                                        # squared length of the component orthogonal to E
        return self.square(x) - sum(dot(x[0], f)**2/dot(f, f) for f in self.E)/(self.D0*5**x[1])**2
    def cap(self, x): return self.square(x) > self.r2 - self.al2 and self.off(x) < self.al1
    def small(self, x): return self.square(x) < self.rho2                    # the ball beta
    def source(self, x):
        if x not in self.memo:
            self.memo[x] = (self.square(x) < self.r2 and not self.cap(x) and not self.small(x)
                            and not any(self.small(self.add(x, z, -1)) for z in self.zeta.values()))
        return self.memo[x]
    def rotated(self, T):                                                    # ends of the rotation edges at the target T = (y, j)
        y, j = T; return [y, self.move(self.bi, y)] if j == 0 else [y] + [self.move(self.a[j, i][1], y) for i in (2, 3)]
    def of_target(self, T): return [x for x in self.rotated(T) + ([self.ti(T[0])] if T[1] == 0 else []) if self.source(x)]
    def is_special(self, T): return not all(self.source(x) for x in self.rotated(T))
    def of_source(self, x):
        out = [(x, j) for j in range(self.m)] + [(self.move(self.b, x), 0)] + [(self.move(A, x), j) for (j, i), (A, _) in self.a.items()]; y = self.t(x)
        return out + ([(y, 0)] if self.square(y) < self.r2 and not self.cap(y) and not self.small(y) else [])
    def near(self, rng, off, depth):                                         # a point of P with given distances from E and from the sphere, up to rounding
        g = [rng.gauss(0, 1) for _ in self.E]; h = [rng.gauss(0, 1) for _ in range(self.n)]
        E = [[float(x) for x in f] for f in self.E]
        for f in E: q = dot(h, f)/dot(f, f); h = [x - q*y for x, y in zip(h, f)]
        z = [sum(q*f[i] for q, f in zip(g, E)) for i in range(self.n)]; exact = lambda x: [Fr(int(t*10**15), 10**15) for t in x]
        z, h = exact(z), exact(h); z = project(self.E, z); h = minus(h, project(self.E, h)); off, depth = Fr(off), Fr(depth)
        root = lambda q: Fr(isqrt(int(q*10**60)), 10**30)
        z = [t*root((1 - depth - off*off)/dot(z, z)) for t in z]; h = [t*root(off*off/dot(h, h)) for t in h]
        return self.point([Fr(int((x + y)*10**30), 10**30) for x, y in zip(z, h)])
    def starts(self, rng):
        w, p = float(self.w2)**.5, float(self.al1)**.5; d = lambda j, k, i, y: self.move(self.a[j, k][1], y) if i == 1 else self.move(self.a[j, k][1], self.move(self.a[j, i][0], y))
        cap1, cap2 = self.near(rng, .6*p, .5*w*w), self.near(rng, .9*p, .9*w*w); assert self.cap(cap1) and self.cap(cap2)
        out = {'caps': [d(j, k, i, y) for j in range(1, self.m) for k, i, y in ((2, 1, cap1), (3, 2, cap2))],
               'below the caps': [self.near(rng, .02*p, 1.02*w*w)], 'beside the caps': [self.near(rng, 1.02*p, .001*w*w)],
               'sphere': [self.near(rng, .5, 1e-14)], 'point c': [self.c, self.t(self.c)]}
        for j, z in self.zeta.items():
            out[f'ball {j}'] = [self.move(self.b, z), self.move(self.bi, z), d(1, 2, 1, z), d(self.m - 1, 3, 2, z)]
            out[f'ball {j}, moved'] = [self.ti(z), self.ti(self.move(self.b, z))] + ([self.move(self.b, self.t(z))] if j else [])
        return {name: [x for x in pts if self.source(x)] for name, pts in out.items()}
    def window(self, start, size):
        """sources close to the starting points; steps along b are cheap"""
        heap, seen, order, n = [(0, i, x) for i, x in enumerate(start)], set(), [], len(start)
        while heap and len(order) < size:
            cost, _, x = heappop(heap)
            if x in seen: continue
            seen.add(x); order.append(x)
            for T in self.of_source(x):
                N = self.of_target(T); step = 4 if self.is_special(T) else 40 if T[1] else 1
                for y in N:
                    if y not in seen: n += 1; heappush(heap, (cost + (8 if T[1] == 0 and len(N) == 3 and y == N[2] else step), n, y))
        return order
    def smallest(self, start, size): return worst({T: set(self.of_target(T)) for x in self.window(start, size) for T in self.of_source(x)})

def part7(size=160):
    ok = True
    for n, m in ((3, 2), (4, 2), (5, 2), (3, 3), (4, 3)):
        G = Balls(n, m); found = {name: G.smallest(pts, size) for name, pts in G.starts(random.Random(10*n + m)).items() if pts}
        low = min(found, key=found.get); ok &= found[low] > Fr(101, 100)
        print(f'  dimension {n}, {m} copies: {len(found)} windows, smallest |N(F)|/|F| = {found[low]} = {float(found[low]):.3f} ({low})')
    G = Balls(3, 2, caps=False); w = float(G.w2)**.5; y = G.near(random.Random(1), .2*w, .001*w*w); T = {}     # near a pole of b
    for _ in range(60): y = G.move(G.b, y); T[y, 0] = set(G.of_target((y, 0)))
    r = worst(T); print(f'  control, caps not removed: the ratio falls to {r} = {float(r):.3f}')
    def solve(U, n):                                                         # a vector y with y.u = -1 for all u in U, or y != 0 with y.u = 0 for all u
        M = [list(map(Fr, u)) + [Fr(-1)] for u in U]; pivots = []
        for c in range(n):
            p = next((i for i in range(len(pivots), len(M)) if M[i][c]), None)
            if p is None: continue
            k = len(pivots); M[k], M[p] = M[p], M[k]; M[k] = [a/M[k][c] for a in M[k]]; pivots.append(c)
            for i in range(len(M)):
                if i != k and M[i][c]: M[i] = [a - M[i][c]*b for a, b in zip(M[i], M[k])]
        y = [Fr(0)]*n
        if len(pivots) == len(U):
            for i, c in enumerate(pivots): y[c] = M[i][n]
        else:
            free = next(c for c in range(n) if c not in pivots); y[free] = Fr(1)
            for i, c in enumerate(pivots): y[c] = -M[i][free]
        return y, len(pivots)
    rng = random.Random(42); solved = True; dependent = 0
    for _ in range(3000):
        n = rng.randint(3, 7); k = rng.randint(1, n); U = [[rng.randint(-4, 4) for _ in range(n)] for _ in range(k)]
        if k > 1 and rng.random() < .4: U[-1] = [a - b for a, b in zip(U[0], U[rng.randrange(k - 1)])] if rng.random() < .5 else [-2*a for a in U[0]]
        y, rank = solve(U, n); dependent += rank < k; solved &= any(y) and all(dot(y, u) <= 0 for u in U)
    print(f'  statement (42): at most n vectors in dimension n = 3 to 7, 3000 random cases, {dependent} of them linearly dependent:', solved)
    # Five inequalities as in the proof for a copy of type B and one of type C: v, v', their images under a rotation, and minus the sum of the four.
    a, b, c, d = [Fr(1, 2)]*4; turn = [[a, -b, -c, -d], [b, a, -d, c], [c, d, a, -b], [d, -c, b, a]]; U = [[1, 0, 0, 1], [-1, 0, 1, 0]]
    U += [apply(turn, u) for u in U]; last = [-sum(x) for x in zip(*U)]; none = solve(U, 4)[1] == 4 and any(last) and mm(turn, tr(turn)) == unit(4)
    print('  control, dimension four: five such vectors of rank four whose sum is 0, so that no y != 0 satisfies all inequalities:', none)
    return ok and r < Fr(21, 20) and solved and dependent > 0 and none

# ------------------------------------------------------------------ 8. Tutte margins
def bits(x): return bin(x).count('1')

def tutte_margin(N, inner):
    """min (|S| - o(S))/|S and its odd components| over all nonempty finite S, for a graph in which every vertex outside
    'inner' is the root of an infinite tree. It is enough to take S = N(W)-W for sets W of inner vertices with odd components."""
    bit = {v: i for i, v in enumerate(list(inner) + [v for v in N if v not in inner])}; k = len(inner)
    adj = [sum(1 << bit[u] for u in N[v]) for v in inner]; near, odd, best = [0]*(1 << k), [0]*(1 << k), Fr(1)
    for W in range(1, 1 << k):
        low = (W & -W).bit_length() - 1; near[W] = near[W & (W - 1)] | adj[low]; comp = grow = 1 << low
        while grow:
            step = 0
            while grow: i = (grow & -grow).bit_length() - 1; grow &= grow - 1; step |= adj[i]
            grow = step & W & ~comp; comp |= grow
        rest = odd[W & ~comp] if W & ~comp else 0
        odd[W] = -1 if rest < 0 or bits(comp) % 2 == 0 else rest + 1
        if odd[W] > 0: size = bits(near[W] & ~W); best = min(best, Fr(size - odd[W], size + bits(W)))
    return best

def tutte_pattern(rng, bipartite=False):
    """a random graph with labelled edges on at most 5 inner vertices; ('r', v, i) are roots of infinite trees"""
    k = rng.randint(2, 5); E = []
    for i in range(k):
        for j in range(i):
            if not bipartite or (i - j) % 2: E += [(i, j)]*rng.choices([0, 1, 2], [35, 50, 15])[0]
        E += [(i, ('r', i, q)) for q in range(rng.choice([0, 0, 1, 1, 2]))]
    N = {v: set() for v in range(k)}
    for x, y in E: N.setdefault(y, set()); N[x].add(y); N[y].add(x)
    return k, E, N

def tutte_trial(rng, rule, limit=15):
    k, E, N = tutte_pattern(rng); inner = list(range(k))
    if tutte_margin(N, inner) <= 0: return None
    mate = {}
    def extend():                                                            # a matching that covers all inner vertices
        todo = [v for v in inner if v not in mate]
        if not todo: return True
        v = min(todo, key=lambda v: (sum(u not in mate for u in N[v]), rng.random()))
        for u in rng.sample(sorted(N[v], key=repr), len(N[v])):
            if u in mate: continue
            mate[v], mate[u] = u, v
            if extend(): return True
            del mate[v], mate[u]
        return False
    assert extend(), 'no perfect matching'
    x = rng.choice(inner); Q = {x, mate[x]}
    def rest(dead): return {v: N[v] - dead for v in N if v not in dead}
    def tight(dead):                                                         # a tight set and its odd components, or nothing
        M = rest(dead); left = [v for v in inner if v not in dead]
        for r in range(1, len(left) + 1):
            for W in itertools.combinations(left, r):
                W, seen, comps = set(W), set(), []
                for v in W:
                    if v in seen: continue
                    comp, stack = {v}, [v]
                    while stack:
                        for u in (M[stack.pop()] & W) - comp: comp.add(u); stack.append(u)
                    seen |= comp; comps.append(comp)
                S = set().union(*(M[v] for v in W)) - W
                if all(len(p) % 2 for p in comps) and S and len(comps) == len(S): return S | W
        return None
    while True:                                                              # Lemma 17 (b)
        T = tight(Q)
        if T is None: break
        Q |= T; assert all(mate[v] in Q for v in Q if v in mate), 'Q is not closed under partners'
    assert tutte_margin(rest(Q), [v for v in inner if v not in Q]) > 0, 'Lemma 17 (b) fails'
    label = {}                                                               # one label for every edge, used in both directions
    for i, (u, v) in enumerate(E): label.setdefault((u, v), []).append(i)
    pick = {e: rng.choice(ids) for e, ids in label.items()}
    ears, left = [], set(Q)                                                  # Lemma 18
    outside = lambda v: not isinstance(v, int)                               # roots have further neighbours of their own
    while left:
        def walk(path):
            u = mate[path[-1]]; path = path + [u]
            ends = [y for y in sorted(N[u], key=repr) if y not in left and y != path[-2]] + ([None] if outside(u) else [])
            if ends: return path, next((y for y in ends if y in Q), ends[0])
            for y in sorted(N[u], key=repr):
                if y in left and y not in path:
                    found = walk(path + [y])
                    if found: return found
            return None
        first = next(((v, y) for v in sorted(left, key=repr) for y in sorted(N[v], key=repr) if y not in left and y in Q), None) \
            or next((v, y) for v in sorted(left, key=repr) for y in sorted(N[v], key=repr) + ([None] if outside(v) else []) if y not in left)
        ear, end = walk([first[0]]); ears.append((first[1], ear, end)); left -= set(ear)
    size = sum(v not in Q for v in inner); sheets = rng.randint(1, max(1, limit//k)); perm = []
    for _, y in E:
        p = list(range(sheets))
        if not outside(y): rng.shuffle(p)
        perm.append(p)
    def step(u, v, sheet):                                                   # follow the chosen label from u to v
        if (u, v) in pick: return perm[pick[u, v]][sheet]
        return perm[pick[v, u]].index(sheet)
    gone, attached = set(), False
    for y0, ear, y1 in ears:
        def copy(sheet):
            out = [sheet]
            for u, v in zip(ear, ear[1:]): out.append(step(u, v, out[-1]))
            return out
        attached |= y0 in Q or y1 in Q; start = {q for q in range(sheets) if rng.random() < rng.choice([.2, .5, .8])}
        if rule != 'attached ears ignored':
            for q in range(sheets):
                z = copy(q)
                if y0 in Q and (y0, step(ear[0], y0, q)) in gone: start.add(q)
                if y1 in Q and (y1, step(ear[-1], y1, z[-1])) in gone: start.add(q)
        for q in start: gone |= set(zip(ear, copy(q)))
    H = {(v, q): set() for v in N for q in range(sheets) if (v, q) not in gone}
    for i, (u, v) in enumerate(E):
        for q in range(sheets):
            x1, x2 = (u, q), (v, perm[i][q])
            if x1 in H and x2 in H: H[x1].add(x2); H[x2].add(x1)
    return tutte_margin(H, [x for x in H if not outside(x[0])]), attached

def part8(count=3000, control=1500):
    rng, checked, ok = random.Random(8), 0, True
    while checked < 400:                                                     # Lemma 16: the two best constants determine each other
        k, E, N = tutte_pattern(rng, bipartite=True); hall = []
        for side in (0, 1):
            V = [v for v in range(k) if v % 2 == side]
            hall += [Fr(len(set().union(*(N[v] for v in F))), len(F)) for r in range(1, len(V) + 1) for F in itertools.combinations(V, r)]
        delta = min(hall) - 1
        if delta < 0: continue
        checked += 1; ok &= tutte_margin(N, list(range(k))) == delta/(2 + delta)
    print(f'  Lemma 16: best Tutte margin = d/(2+d) for the best margin d, on {checked} bipartite graphs:', ok)
    for rule, total in (('rule of the proof', count), ('attached ears ignored', control)):
        rng = random.Random(88); done = bad = attached = 0; low = Fr(1)
        while done < total:
            r = tutte_trial(rng, rule)
            if r is None: continue
            done += 1; bad += r[0] <= 0; attached += r[1]; low = min(low, r[0])
        print(f'  Lemma 19, {rule:21s}: {done} covers, {attached} with attached ears, no positive Tutte margin in {bad}, smallest value {low}')
        ok &= bad == 0 if rule == 'rule of the proof' else bad > 0
    return ok

# ------------------------------------------------------------------ 9. m+2 rotations, and statement (57)
def part9():
    ok, rng = True, random.Random(9)
    for m in (2, 3, 4):                                                      # Theorem D(c), sets of targets; nu^i mu nu^-i as in part 4
        G = [mm(mm(power(nu, i), mu), tr(power(nu, i))) for i in range(1, m + 3)]; low = Fr(9)
        for x in ((Fr(3), Fr(4), Fr(0)), (Fr(1), Fr(2), Fr(2)), axis(mm(tr(G[0]), G[1]))):
            T, queue, seen = {}, deque([x]), {x}
            while queue and len(T) < 260:
                z = queue.popleft()
                for j in range(m):
                    for g in (G[0], G[1], G[2 + j]):
                        y = (on3(g, z), j)
                        if y in T: continue
                        T[y] = {on3(tr(h), y[0]) for h in (G[0], G[1], G[2 + j])}
                        for q in T[y] - seen: seen.add(q); queue.append(q)
            low = min(low, worst(T))
        ok &= low >= 1 + Fr(1, m); print(f'  {m} copies of a rational sphere with {m + 2} rotations: smallest |N(F)|/|F| = {low}, at least {1 + Fr(1, m)}')
    # Statement (57). N is free on h_0, ..., h_{k-1}, and H is generated by at most k-1 elements. A point of N/H is a pair of a vertex of the finite
    # graph that Stallings folding gives for H and a reduced word that leaves this graph. The letter i + 1 stands for h_i, and -i - 1 for its inverse.
    def fold(words):
        parent, E = [0], []
        def find(x):
            while parent[x] != x: x = parent[x]
            return x
        for w in words:
            v = 0
            for i, t in enumerate(w):
                u = 0 if i == len(w) - 1 else len(parent)
                if u: parent.append(u)
                E.append((v, t, u) if t > 0 else (u, -t, v)); v = u
        while True:
            seen, change = {}, False
            for u, l, v in E:
                for key, val in (((find(u), l), find(v)), ((find(v), -l), find(u))):
                    if key in seen and find(seen[key]) != find(val): parent[find(val)] = find(seen[key]); change = True
                    seen[key] = find(val)
            if not change: break
        E = {(find(u), l, find(v)) for u, l, v in E}; go = {(u, l): v for u, l, v in E}; go.update({(v, -l): u for u, l, v in E})
        core = {find(0)} | {x for u, _, v in E for x in (u, v)}; return core, go, len(E) - len(core) + 1
    def step(go, x, t):
        v, w = x
        if w: return (v, w[:-1]) if w[-1] == -t else (v, w + (t,))
        return (go[v, t], ()) if (v, t) in go else (v, (t,))
    def orbit(go, x, i):                                                     # a name of the orbit of x under h_i if it is infinite, otherwise None
        v, w = x
        while w and abs(w[-1]) == i: w = w[:-1]
        if w: return i, v, w
        s = v
        while (s, -i) in go:
            s = go[s, -i]
            if s == v: return None
        return i, s
    def matched(points, lists):
        owner = {}
        def augment(y, seen):
            for o in lists[y]:
                if o not in seen:
                    seen.add(o)
                    if o not in owner or augment(owner[o], seen): owner[o] = y; return True
            return False
        return all(augment(y, set()) for y in points)
    good, tested, equal = True, 0, 0
    for k in range(2, 7):
        for trial in range(120):
            words, rank = [], rng.randint(1, k - 1)
            for i in rng.sample(range(1, k + 1), rank):                      # powers of generators, their conjugates, or arbitrary words
                w = []
                while len(w) < (0 if trial % 3 == 0 else rng.randint(1, 3) if trial % 3 == 1 else rng.randint(1, 7)):
                    t = rng.choice([1, -1])*rng.randint(1, k)
                    if not w or w[-1] != -t: w.append(t)
                words.append(w if trial % 3 == 2 else w + [i]*rng.randint(1, 4) + [-t for t in reversed(w)])
            core, go, r = fold(words); layer = [(v, ()) for v in core]; points = list(layer); good &= r <= rank
            for _ in range(2 if k < 5 else 1):
                layer = list({y for x in layer for i in range(1, k + 1) for t in (i, -i) for y in [step(go, x, t)]} - set(points)); points += layer
            lists = {x: [o for i in range(1, k + 1) if (o := orbit(go, x, i))] for x in points}; good &= matched(points, lists)
            for _ in range(40):
                F = rng.sample(points[:len(core)] if rng.random() < .5 else points, rng.randint(1, min(len(core), 10))); o = len({y for x in F for y in lists[x]})
                good &= o >= (k - 1)*len(F) - (k - 2) >= len(F); tested += 1; equal += o == len(F)
    print(f'  statement (57), k = 2 to 6: the inequality for {tested} finite sets, with o = |F| for {equal} of them, and a choice on a large finite part:', good)
    bad = all(all(orbit(fold([[i, i] for i in range(1, k + 1)])[1], (0, ()), j) is None for j in range(1, k + 1)) for k in range(2, 7))
    print('  control, k generators: if H is generated by the squares of all h_i, then the point H of N/H belongs to no infinite orbit:', bad)
    return ok and good and equal > 0 and bad

# ------------------------------------------------------------------ 10. the number of pieces
# A word is a pair (u, v) of tuples of the letters 1, -1, 2, -2, ... for a, a^-1, b, b^-1, ...; it stands for u v v v ..., and for the finite
# word u if v is empty. The last letters of u and v are different and v is no power, so every word is given by exactly one pair.
def times1(t, x):
    u, v = x
    if u: return (u[1:], v) if u[0] == -t else ((t,) + u, v)
    if not v: return (t,), ()
    if v[0] == -t: return (), v[1:] + v[:1]
    return ((), (t,) + v[:-1]) if t == v[-1] else ((t,), v)
def move(g, x):
    for t in reversed(g): x = times1(t, x)
    return x
def back(g): return tuple(-t for t in reversed(g))
def first(x): return (x[0] or x[1] or (0,))[0]                              # 0 for the empty word
def golden(k): return (isqrt(5*k*k) - k)//2                                  # the integral part of k*theta, theta = (sqrt(5) - 1)/2
def balanced(k): return golden(k + 1) - golden(k)                            # the sequence e in the proof of Lemma 22

def absorb(piece, s, e):
    """Lemma 22. piece(x) is the pair (j, i) with x in P_{j,i}, or None for a point that is left over; s[j][i] are the motions, and i begins with 0.
    Returns the function that belongs to the new pieces, and a function that gives the numbers on the way back from x and the way it ends:
    at a point of L, at another point, or not at all."""
    known = {}
    def one(x):                                                              # the number and the next point, or the reason why there is none
        if x not in known:
            p = piece(x); known[x] = 'L' if p is None else 'other' if p[0] > 2 else (p[0] - 1, move(back(s[p[0]][0]), move(s[p[0]][p[1]], x)))
        return known[x]
    def way(x, most=600):
        numbers, seen = [], set()
        while type(q := one(x)) is tuple:
            if len(numbers) == most if most else x in seen: return numbers, 'never'
            seen.add(x); numbers.append(q[0]); x = q[1]
        return numbers, q
    def new(x):
        numbers, end = way(x, 0); k = len(numbers)                           # with most = 0 it stops as soon as a point comes back
        return (1 + e(k + 1), 0) if end == 'L' and all(numbers[i] == e(k - i) for i in range(k)) else piece(x)
    return new, way
def exact(label, s, points):                                                 # every point belongs to one piece, and it is covered exactly once in every copy
    return all(label(x) is not None and all(sum(label(move(back(g), x)) == (j, i) for i, g in enumerate(s[j])) == 1 for j in s) for x in points)
def closed(way, points):                                                     # no way back that never ends looks like the sequence e for ever, statement (52)
    ones = lambda x: list(itertools.accumulate(way(x)[0])); endless = [x for x in points if way(x)[1] == 'never']
    return len(endless), all(any(n not in (golden(N), golden(N) + 1) for N, n in enumerate(ones(x), 1)) for x in endless)

def part10():
    def reduced(r, n, cyclic=False):
        layer, out = [()], [()]
        for _ in range(n): layer = [w + (t,) for w in layer for t in range(-r, r + 1) if t and not (w and w[-1] == -t)]; out += layer
        return [w for w in out if w and w[0] != -w[-1]] if cyclic else out
    def periodic(r, lu, lv):
        prim = [v for v in reduced(r, lv, True) if not any(len(v) % d == 0 and v == v[:d]*(len(v)//d) for d in range(1, len(v)))]
        return [(u, v) for v in prim for u in reduced(r, lu) if not u or u[-1] not in (v[-1], -v[0])]
    # The decompositions in the proof of Theorem Q for the space of all finite and eventually periodic words in a and b. Here U consists of the words that
    # begin with a^-1, and gamma = a. So W consists of the words that begin neither with a nor with a^-1, and two, three or four translates cover the space.
    def stack(c, m):
        g = [(), (2,), (-2,), (2, 2)][:c]; n = c*(m - 1); lists = {2: {1: 1, -1: 1}, 3: {1: 1, -1: 2}, 4: {1: 1, -1: 2, -2: 3}}[c]
        part = lambda y: lists.get(first(y), 0)                              # the r with y in A_r; these sets partition the space, and A_r lies in g_r W
        s = {1: [(), (1,)*n], **{j: [g[r] + (-1,)*(c*(j - 2) + r) for r in range(c)] for j in range(2, m + 1)}}
        def piece(x):
            found = [(1, 0)]*(first(move((-1,)*n, x)) != -1) + [(1, 1)]*(first(x) == -1)
            found += [(j, r) for j in range(2, m + 1) for r in range(c) if part(move(s[j][r], x)) == r]
            assert len(found) < 2, 'the pieces are not disjoint'; return found[0] if found else None
        return piece, s
    points = [(w, ()) for w in reduced(2, 4)] + periodic(2, 2, 3); ok, over, changed, endless, close = True, 0, 0, 0, True
    for c in (2, 3, 4):
        for m in (2, 3, 4):
            piece, s = stack(c, m); new, way = absorb(piece, s, balanced); ok &= exact(new, s, points) and sum(map(len, s.values())) == 2 + c*(m - 1)
            over += sum(piece(x) is None for x in points); changed += sum(piece(x) != new(x) for x in points); n, good = closed(way, points); endless += n; close &= good
    print(f'  Lemma 22 and Theorem Q, c = 2 to 4 and m = 2 to 4: {len(points)} words, 2 + c(m-1) pieces with the motions of the proof make m copies exactly:', ok)
    print(f'  in these 9 cases {over} points are left over at first, {changed} change the piece, and at the {endless} points with an endless way back E is closed:', close)
    piece, s = stack(3, 2); flat = any(piece(x) is None for x in points) and any(end == 'never' and not any(n) for n, end in map(absorb(piece, s, balanced)[1], points))
    print('  control, with e = 0, 0, ... in place of the balanced sequence there is a point whose way back looks like e for ever, so E is not closed:', flat)
    ends = {2: periodic(2, 2, 3), 3: periodic(3, 1, 3), 4: periodic(4, 1, 2)}; four = {1: (1, 0), -1: (1, 1), 2: (2, 0), -2: (2, 1)}; done, two = 0, True
    for r, points in ends.items():
        new, way = absorb(lambda x: four.get(first(x)), {1: [(), (1,)], 2: [(), (2,)]}, balanced); two &= closed(way, points)[1]
        for m in range(2, 7):
            def label(x):
                if new(x) == (1, 1): return 0, 1
                return next(((i + 1, q[1]) for i in range(m - 1) for q in [new(move((-1,)*i, x))] if q[0] == 2), (0, 0))
            two &= exact(label, {0: [(), (1,)*(m - 1)], **{i + 1: [(), (1,)*i + (2,) + (-1,)*i] for i in range(m - 1)}}, points)
        done += len(points)
    print(f'  Theorem I: 2m clopen pieces of the {done} eventually periodic ends in ranks 2 to 4 make m copies exactly, m = 2 to 6:', two)
    ok = ok and close and flat and two
    wide = lambda z, c: z is not None and ((2*z - c)**2 - 3 < 0 or ((2*z - c)**2 - 3)**2 < 8)       # |z - c/2| < (sqrt(2) + 1)/2
    thin = lambda z, c: z is not None and 3 - (2*z - c)**2 > 0 and (3 - (2*z - c)**2)**2 > 8         # |z - c/2| < (sqrt(2) - 1)/2
    def moebius(A, z):
        (p1, q1), (p2, q2) = A; x, y = (1, 0) if z is None else (z.numerator, z.denominator)
        x, y = p1*x + q1*y, p2*x + q2*y; return None if y == 0 else Fr(x, y)
    points = {None} | {Fr(x, y) for y in range(1, 41) for x in range(-200, 201)}; good = True
    for z in points:
        P, P1, Q, Q1 = wide(z, 5), thin(z, -1), thin(z, 1), wide(z, -5); good &= P + P1 + Q + Q1 <= 1
        good &= P != thin(moebius(((1, -2), (-2, 5)), z), -1) and Q != wide(moebius(((5, -2), (-2, 1)), z), -5)
    print(f'  the four sets for the maps ab and ba are disjoint and cover twice, tested at {len(points)} points:', good)
    return ok and good

# ------------------------------------------------------------------ 11. Proposition J
def euler(forms, test, half=1):
    """The Euler characteristic of the bounded set of all x for which test(signs of the forms at x) is true. The form
    (c0, c1, ..., cd) is c0 + c1*x1 + ... + cd*xd. The set is cut into slices xd = t. Between two neighboring heights of
    vertices the slices do not change, so chi is the sum over these heights minus the sum over the intervals between them."""
    d = len(forms[0]) - 1
    if d == 0: return int(test([(f[0] > 0) - (f[0] < 0) for f in forms]))
    def height(rows):                                                        # xd of the common zero of d forms, if there is exactly one
        M = [[Fr(c) for c in f[1:]] + [-Fr(f[0])] for f in rows]
        for i in range(d):
            j = next((j for j in range(i, d) if M[j][i]), None)
            if j is None: return None
            M[i], M[j] = M[j], M[i]; M[i] = [c/M[i][i] for c in M[i]]
            for k in range(d):
                if k != i: M[k] = [a - M[k][i]*b for a, b in zip(M[k], M[i])]
        return M[d - 1][d]
    T = sorted({height(rows) for rows in itertools.combinations(forms, d)} - {None})
    def slice_(t): return euler([(f[0] + f[d]*t,) + tuple(f[1:d]) for f in forms], test, half)
    return sum(slice_(t) for t in T) - half*sum(slice_((s + t)/2) for s, t in zip(T, T[1:]))

def polyhedral(cs, rule, half=1):
    """chi of the set of all x in the simplex x1 + ... + xr = 1, x >= 0, for which rule(signs of c1*x1 + ... + cr*xr, c in cs) holds."""
    r = len(cs[0]); corner = [tuple(int(i == j) for i in range(r)) for j in range(r)]
    forms = [(c[-1],) + tuple(a - c[-1] for a in c[:-1]) for c in corner + [tuple(c) for c in cs]]                 # xr = 1 - x1 - ... - x(r-1)
    return euler(forms, lambda s: min(s[:r]) >= 0 and rule(tuple(s[r:])), half)

def part11(count=600):
    rng = random.Random(11); same = closed = True; broken = 0; values = set()
    for _ in range(80):
        r, m = rng.choice(((2, 2), (2, 3), (3, 1), (3, 2))); cs = [[rng.randint(-3, 3) for _ in range(r)] for _ in range(m)]
        table = {s for s in itertools.product((-1, 0, 1), repeat=m) if rng.random() < .5}; rule = table.__contains__
        i = rng.randrange(r); finer = [c + [c[i]] for c in cs]               # the set A_i is divided, the new set gets the same coefficients
        x = polyhedral(cs, rule); same &= x == polyhedral(finer, rule); values.add(x)
        broken += polyhedral(cs, rule, Fr(1, 2)) != polyhedral(finer, rule, Fr(1, 2))
        closed &= polyhedral(cs, lambda s: min(s) >= 0) in (0, 1) and polyhedral(cs, lambda s: True) == 1
    print('  the Euler characteristic of 80 random polyhedral sets does not change when one of the sets A_i is divided:', same, f'(values {min(values)} to {max(values)})')
    print('  closed convex polyhedral sets have the value 0 or 1, and the simplex has the value 1:', closed)
    print(f'  control, intervals counted with the weight 1/2: fails for {broken} of the 80 sets'); fails = broken

    # The space of finite and infinite reduced words. Clopen sets are given by a depth N, the words of length < N in the set,
    # and the words w of length N for which the set contains all words that begin with w.
    def words(n): return [''] if n == 0 else [w + l for w in words(n - 1) for l in 'aAbB' if not w or w[-1] != l.swapcase()]
    ball = [[w for k in range(n + 1) for w in words(k)] for n in range(8)]
    def inverse(g): return g[::-1].swapcase()
    def times(g, x):
        k = 0
        while k < len(g) and k < len(x) and g[-1 - k] == x[k].swapcase(): k += 1
        return g[:len(g) - k] + x[k:]
    def member(U, w): return w[:U[0]] in U[1]                                # w is a finite word
    def moved(g, U, n): h = inverse(g); return n, {w for w in ball[n] if member(U, times(h, w))}     # the set gU at depth n
    def nu(U, half=Fr(1, 2)): return sum(half if len(w) == U[0] else Fr(-1) for w in U[1])           # definition (60)
    ok = nu((1, set(ball[1]))) == 1 and nu((1, {''})) == -1; broken = 0
    for _ in range(count):
        n = rng.randint(1, 3); U = n, {w for w in ball[n] if rng.random() < .5}; g = rng.choice(ball[3]); m = n + len(g)
        ok &= nu(moved('', U, n + 1)) == nu(U) == nu(moved(g, U, m)); broken += nu(moved(g, U, m), 1) != nu(U, 1)
    print(f'  the function (60) does not depend on the depth and is invariant, {count} random clopen sets:', ok)
    print(f'  control, weight 1 in place of 1/2: fails for {broken} of them')

    def solvable(N, R, m, n=1, ends=False, spare=False, p=2147483629):
        """The equations that follow from (3) for n fibers, pieces of depth N and motions (g, permutation) with |g| <= R,
        modulo the prime p. A decomposition would be a solution. ends: infinite words only. spare: the empty word may be left over."""
        S = [(g, s) for g in ball[R] for s in itertools.permutations(range(n))]; eqs, pivot = [], {}
        def atoms(N): return [w for w in ball[N] if len(w) == N or not ends]
        for w, i in itertools.product(atoms(N), range(n)):
            row = {(k, j, w, i): 1 for k in range(len(S)) for j in range(m)}
            eqs += [({c: 1}, 0) for c in row] if spare and not w else [(row, 1)]
        for j, u, i in itertools.product(range(m), atoms(N + R), range(n)):
            eqs.append(({(k, j, times(inverse(g), u)[:N], s.index(i)): 1 for k, (g, s) in enumerate(S)}, 1))
        for row, b in eqs:                                                   # Gaussian elimination
            while row:
                c = min(row); f = row[c]
                if c not in pivot:
                    t = pow(f, -1, p); pivot[c] = {k: v*t % p for k, v in row.items()}, b*t % p; break
                for k, v in pivot[c][0].items():
                    x = (row.get(k, 0) - f*v) % p
                    if x: row[k] = x
                    else: row.pop(k, None)
                b = (b - f*pivot[c][1]) % p
            else:
                if b: return False
        return True
    cases = [(1, 1, 2), (2, 1, 2), (2, 1, 3), (2, 2, 2), (1, 1, 2, 2), (2, 1, 2, 2)]
    none = not any(solvable(*c) for c in cases); some = all(solvable(*c, **k) for c in ((1, 1, 2), (2, 1, 2), (1, 1, 2, 2)) for k in ({'ends': True}, {'spare': True}))
    print(f'  the equations (3) have no solution for pieces of small depth, {len(cases)} cases with one or two fibers:', none)
    print('  controls, solvable for infinite words alone, and also if the empty word may be left over:', some)
    tail = lambda x: set(x) <= {'B'}                                         # the finite words in the set K
    four = lambda x: ('b' if x[:1] == 'b' or tail(x) else x[0])              # the piece that contains x
    borel = all((four(x) == 'a') != (four(times('A', x)) == 'A') and (four(x) == 'b') != (four(times('B', x)) == 'B') for x in ball[7])
    print(f'  the four Borel pieces cover every finite word of length up to 7 exactly once in each copy:', borel)
    return same and closed and fails > 0 and ok and broken > 0 and none and some and borel

# ------------------------------------------------------------------ 12. compact spaces
def part12(count=300):
    rng = random.Random(12)
    # Words in a free group of rank r: tuples of letters 1, ..., r and their inverses -1, ..., -r.
    def words(r, n): return [()] if n == 0 else [w + (s,) for w in words(r, n - 1) for s in range(-r, r + 1) if s and not (w and w[-1] == -s)]
    def times(g, x):
        k = 0
        while k < len(g) and k < len(x) and g[-1 - k] == -x[k]: k += 1
        return g[:len(g) - k] + x[k:]
    inverse = lambda g: tuple(-s for s in reversed(g))

    # Lemma 29. A clopen set is given by a depth N, the words of length < N in it, and the words w of length N with [w] inside it.
    good = True; broken = 0
    for r, top in ((2, 3), (3, 2), (4, 2), (5, 2)):
        ball = {n: [w for k in range(n + 1) for w in words(r, k)] for n in range(top + 2)}
        lam = lambda w: int(w[-1] > 0)
        def nu(U, point=None): return sum(lam(w) if len(w) == U[0] else (1 - r if point is None else point) for w in U[1])
        def member(U, w): return w[:U[0]] in U[1]
        def moved(g, U, n): h = inverse(g); return n, {w for w in ball[n] if member(U, times(h, w))}
        good &= nu((1, set(ball[1]))) == 1
        for _ in range(count):
            n = rng.randint(1, top); U = n, {w for w in ball[n] if rng.random() < .5}; g = (rng.choice([s for s in range(-r, r + 1) if s]),)
            V = moved((), U, n + 1); T = moved(g, U, n + 1); good &= nu(V) == nu(U) == nu(T); broken += nu(V, -r) != nu(U, -r)
            ends = [sum(lam(w) for w in X[1] if len(w) == X[0]) % (r - 1) for X in (U, V, T)]; good &= len(set(ends)) == 1     # Lemma 29(b)
        good &= sum(map(lam, words(r, 2))) % (r - 1) == 1 % (r - 1)
    print(f'  Lemma 29 in ranks 2 to 5: the functions do not depend on the depth, are invariant and have the value 1, {4*count} random sets:', good)
    print(f'  control, another value at the points: fails for {broken} of them')

    def order(gens, relations, u):
        """The least c >= 1 for which c*u is a combination of the relations with integral coefficients, or None."""
        rows = [dict(x) for x in relations if x]; pivots = []
        for j in gens:                                                       # echelon form over the integers
            here = [x for x in rows if x.get(j)]; rows = [x for x in rows if not x.get(j)]
            while len(here) > 1:
                here.sort(key=lambda x: abs(x[j])); p = here[0]; rest = []
                for x in here[1:]:
                    q = x[j]//p[j]
                    for i, a in p.items():
                        b = x.get(i, 0) - q*a
                        if b: x[i] = b
                        else: x.pop(i, None)
                    (rest if x.get(j) else rows).append(x)
                here = [p] + rest
            if here: pivots.append((j, here[0]))
        c, v, pivot = 1, dict(u), dict(pivots)
        for j in gens:
            a = v.get(j, 0)
            if not a: continue
            if j not in pivot: return None
            t = abs(pivot[j][j])//gcd(a, pivot[j][j]); c *= t; v = {i: t*b for i, b in v.items()}; q = v[j]//pivot[j][j]
            for i, b in pivot[j].items():
                e = v.get(i, 0) - q*b
                if e: v[i] = e
                else: v.pop(i, None)
        return c
    def turned(w, r, e=1): return tuple((abs(s) - 1 + e) % r + 1 if s > 0 else -((abs(s) - 1 + e) % r + 1) for s in w)            # the letter j becomes j + e modulo r
    def period(r, ends, N=2, two=False, cyclic=False):
        """The period of the boundary, or of the space of all words, computed from all sets [w] and {w} with |w| <= N.
        With two=True the space is multiplied by Z/2, and the group as well. With cyclic=True the group also has the cyclic permutation of the basis."""
        atoms = [w for n in range(N + 1) for w in words(r, n) if n == N or not ends]
        def cylinder(w): return {x: 1 for x in atoms if x[:len(w)] == w}
        def minus(x, y): return {i: a for i in set(x) | set(y) if (a := x.get(i, 0) - y.get(i, 0))}
        letters = [(s,) for s in range(-r, r + 1) if s]; relations = []
        for t in letters:
            for n in range(1, N + 1):
                for w in words(r, n):
                    x = times(t, w)
                    if x and len(x) <= N: relations.append(minus(cylinder(w), cylinder(x)))
            if not ends: relations += [minus({w: 1}, {times(t, w): 1}) for n in range(N) for w in words(r, n) if len(times(t, w)) < N]
        if cyclic: relations += [minus({w: 1}, {turned(w, r): 1}) for w in atoms]
        if two:                                                              # two copies, and the element that exchanges them
            relations = [{(j, i): a for j, a in x.items()} for x in relations for i in (0, 1)] + [{(j, 0): 1, (j, 1): -1} for j in atoms]
            atoms = [(j, i) for j in atoms for i in (0, 1)]; return order(atoms, relations, dict.fromkeys(atoms, 1))
        return order(atoms, relations, cylinder(()))
    found = [period(r, True) for r in (2, 3, 4, 5, 6)], [period(r, False) for r in (2, 3, 4)]; periods = found == ([1, 2, 3, 4, 5], [None]*3)
    print(f'  the periods, computed from the sets of depth 2 by integral elimination: boundary of ranks 2 to 6: {found[0]}, all words, ranks 2 to 4: {found[1]}:', periods)
    double = [period(r, True, two=True) for r in (2, 3, 4, 5, 6, 7)]; halves = double == [1, 1, 3, 2, 5, 3]
    print(f'  the same for the product of the boundary with Z/2, ranks 2 to 7, where an even period is divided by 2: {double}:', halves)

    # Lemma 32. The letter 1 is s, and x belongs to g[t], t > 1, if the first letter of g^-1 x is t.
    def red(w):
        out = ()
        for s in reversed(tuple(w)): out = times((s,), out)
        return out
    def far(r, n, last=lambda s: True):                                      # a random reduced word of length n with a condition on its last letter
        w = []
        while len(w) < n:
            s = rng.choice([s for s in range(-r, r + 1) if s])
            if not (w and w[-1] == -s) and (len(w) < n - 1 or last(s)): w.append(s)
        return tuple(w)
    def code(x, r, N): return [times(inverse(g), x)[:1] == (t,) for n in range(N + 1) for g in words(r, n) for t in range(2, r + 1)]
    quotient = True; pairs = 0
    for r, n in ((2, 3), (3, 2)):
        short = [w for k in range(n + 1) for w in words(r, k)]; codes = {w: code(w, r, n) for w in short}
        quotient &= all(codes[w] == code(red(w + (1,)*20), r, n) == code(red(w + (-1,)*20), r, n) for w in short)                  # e(w) = e(wsss...)
        quotient &= all((codes[x] == codes[y]) == all(abs(s) == 1 for s in times(inverse(x), y)) for x in short for y in short); pairs += len(short)**2
    print(f'  Lemma 32: a word w and the ends wsss... and ws^-1s^-1... have the same image, and two of {pairs} pairs of words have it exactly when their path has only the label s:', quotient)
    def walk(x, n): return {x[:i]: Fr(1, n) for i in range(n)}
    def blur(a, n):
        out = {}
        for g, c in a.items():
            for l in range(-n*n, n*n + 1): h = red(g + (1 if l > 0 else -1,)*abs(l)); out[h] = out.get(h, 0) + c/(2*n*n + 1)
        return out
    norm = lambda a, b: sum(abs(a.get(g, 0) - b.get(g, 0)) for g in set(a) | set(b)); near, sharp, coarse = True, Fr(0), 0
    for _ in range(count//5):
        r, n = rng.choice([2, 3]), rng.randint(2, 6); x = far(r, 60); g = far(r, rng.randint(1, 3)); b = blur(walk(x, n), n)
        d = norm(blur(walk(times(g, x), n), n), {times(g, h): c for h, c in b.items()}); near &= d <= Fr(2*len(g), n); sharp = max(sharp, d*n/(2*len(g)))
        w = far(r, rng.randint(0, 4), last=lambda s: abs(s) > 1) if rng.random() < .8 else (); x, y = w + (1,)*60, w + (-1,)*60
        near &= norm(blur(walk(x, n), n), blur(walk(y, n), n)) <= Fr(2, n); coarse += norm(walk(x, n), walk(y, n)) > Fr(2, n)
    print(f'  Lemma 32(c): both estimates for {count//5} random cases, n = 2 to 6 (largest quotient in the first one {float(sharp):.2f}):', near)
    print(f'  control, without the mean over the powers of s the second estimate fails for {coarse} of them')

    # Theorem T. H is free on t_0, ..., t_k, that is on the letters 1, ..., k + 1, and z_0 permutes them cyclically. q takes the letter 1 to z_0 and 2 to t_0.
    turns = [period(k + 1, True, cyclic=True) for k in range(1, 6)] == [1, 2, 3, 4, 5]
    copies = all(sum((times((-j,), v)[:1] == (-j,)) - (v[:1] == (-j,)) for j in range(1, k + 2)) == k for k in range(1, 6) for v in words(k + 1, 2))
    print('  Theorem T: the boundary of H has the period k also with the cyclic permutation z_0, and the constant k is the sum of the differences for k + 1 copies, k = 1 to 5:', turns and copies)
    def image(g, y, k):                                                      # q(g) y
        for s in reversed(g): y = turned(y, k + 1, s) if abs(s) == 1 else times((s//2,), y) if abs(s) == 2 else y
        return y
    def lift(h): return red(t for s in h for t in (1,)*(abs(s) - 1) + ((2,) if s > 0 else (-2,)) + (-1,)*(abs(s) - 1))     # a word g with q(g) = h, for h in H
    def push(x, w, rank, powers):
        """a conjugate h c h^-1 of a member c of the list 'powers' that takes x to a word that begins with w"""
        for a in range(-rank, rank + 1):
            for c in powers:
                if a and a != -w[-1] and c[0] != -a:
                    h = w + (a,)
                    if times(red(h + c + inverse(h)), x)[:len(w)] == w: return h, c
    def reach(r, k, p):
        """Move a random point of the product of V, the boundary of H and (Z/p)^r into a random open set by the three steps in the proof."""
        coset = lambda g: tuple(sum((s > 0) - (s < 0) for s in g if abs(s) == i) % p for i in range(1, r + 1))
        x, y = far(r, 3000), far(k + 1, 600); u, v = far(r, 3, last=lambda s: abs(s) > 1), far(k + 1, 3); z, goal = coset(far(r, 9)), coset(far(r, 9))
        one = tuple(i + 1 for i in range(r) for _ in range((goal[i] - z[i]) % p))                                              # the third coordinate
        h, c = push(image(one, y, k), v, k + 1, [(b,)*(6*p) for b in range(-k - 1, k + 2) if b])                               # the second one
        two = red(lift(h) + lift(c) + lift(inverse(h))); fixed = coset(two) == (0,)*r
        g = times(two, one); loop = (1,)*(k + 1) + (2,) + (-1,)*(k + 1) + (-2,); h, c = push(times(g, x), u, r, [loop*4, inverse(loop)*4])
        three = red(h + c + inverse(h)); fixed &= coset(three) == (0,)*r and image(three, y, k) == y                          # it belongs to N_1 and to the kernel of q
        g = times(three, g); return fixed and times(g, x)[:3] == u and image(g, y, k)[:3] == v and tuple((i + j) % p for i, j in zip(coset(g), z)) == goal
    cases = ((2, 1, 2), (2, 1, 3), (2, 2, 3), (2, 3, 2), (3, 1, 2), (3, 2, 5), (2, 4, 3), (3, 5, 2)); moves = all(reach(*t) for t in cases for _ in range(count//10))
    print(f'  {len(cases)*(count//10)} random points of the product are moved into random open sets by the three elements in the proof:', moves)
    def circle(g, x, i, k):                                                  # [Suz17c, proof of Theorem 4.5]: s = 1 moves k copies in a circle, the other generators act on each copy
        for s in reversed(g):
            if abs(s) > 1: x = times((s,), x)
            elif s == 1: x, i = (x, i + 1) if i < k else (times((1,), x), 1)
            else: x, i = (x, i - 1) if i > 1 else (times((-1,), x), k)
        return x[:40], i
    two = [(2,)*m + (1,) + (-2,)*m + (-1,) for m in (1, 2)]; sample = [far(3, 60) for _ in range(count)]
    still = [[i for i in range(1, k + 1) if all(circle(c, x, i, k) == (x[:40], i) for c in two for x in sample)] for k in range(1, 5)]
    gap = still == [[], [2], [2, 3], [2, 3, 4]] and times(*two) != times(*two[::-1])
    print(f'  the gap: for k = 1 to 4 copies the two commutators, which do not commute, fix all points of the copies {still}:', gap)

    # Theorem S(b): the 2m open or closed pieces of the space of all words in a (1) and b (2), with their motions and copies.
    def pieces(x, m, tail=lambda y: set(y) <= {-2}):
        if x[:1] == (-1,): return 0, (1,)*(m - 1)
        i = next((i for i, s in enumerate(x) if s != 1), len(x))
        if i >= m - 1: return 0, ()
        y, g = x[i:], (-1,)*i                                                # x = a^i y with y in B_1 or in B_2
        return i + 1, g if y[:1] == (2,) or tail(y) else (2,) + g
    def exact(points, m, **k):                                               # every point is covered once in each of the m copies
        motions = [[(), (1,)*(m - 1)]] + [[(-1,)*i, (2,) + (-1,)*i] for i in range(m - 1)]
        return all(sum(pieces(times(inverse(g), v), m, **k) == (j, g) for g in motions[j]) == 1 for v in points for j in range(m))
    finite = [w for n in range(7) for w in words(2, n)]; size = 60
    infinite = {(u + v*size)[:size] for lu in range(4) for u in words(2, lu) for lv in range(1, 4) for v in words(2, lv) if v[-1] != -v[0] and not (u and u[-1] == -v[0])}
    # An infinite word is represented by its first 60 letters; the words b^-1 b^-1 ... and their translates are among them.
    four = all(exact(finite, m) and exact(infinite, m) for m in range(2, 6)); bad = exact(finite, 2, tail=lambda y: False)
    print(f'  Theorem S(b): 2m pieces cover {len(finite)} finite and {len(infinite)} infinite words exactly once in each of m copies, m = 2 to 5:', four)
    print('  control, without the closed set L: fails:', not bad)

    # The spaces of decompositions in Section 14: y(hs, i) = (s, j) for exactly one pair (s, i). First n = 1 and m = 2, from the four pieces above.
    y = lambda g: (lambda c, s: (s, c))(*pieces(inverse(g), 2))
    shift = all(sum(y(times(h, s)) == (s, j) for s in S) == 1 for h in finite for j, S in ((0, [(), (1,)]), (1, [(), (2,)])))
    print('  the function that belongs to this decomposition has the property in the definition of the space of decompositions, n = 1, m = 2:', shift)

    # Proposition 34 with n = 2 and m = 3 on the space of all words. psi maps three copies into two, and only the word 1 in copy 0 is left over.
    def psi(x, j): return (x, 1) if j == 2 else (x if x[:1] == (j + 1,) else times((-1 - j,), x), 0)
    def back(x, i): return (x, 2) if i else None if not x else (x if x[0] > 0 else times((-x[0],), x), abs(x[0]) - 1)      # inverse of psi, None on L
    def inside(x, i):                                                        # does (x, i) belong to E, the union of all psi^l(L)?
        for _ in range(4*size):
            q = back(x, i)
            if q is None: return True
            if q[1] == 2: return False                                       # copy 2 of the domain does not meet the two copies
            x, i = q
        return False
    def theta(x, i): return ((), i) if inside(x, i) else (lambda q: (() if q[0] == x else (-x[0],), q[1]))(back(x, i))      # motion and new copy
    motions = [(), (1,), (2,)]; points = finite + [x for x in infinite if len(x) == size]
    hits = lambda v, j: sum(theta(times(inverse(s), v), i) == (s, j) for s in motions for i in (0, 1))
    third = all(hits(v, j) == 1 for v in points for j in range(3)); inner = sum(inside(x, 0) for x in points)
    print(f'  Proposition 34, two copies into three: every point is covered exactly once, {len(points)} words, {inner} of them in E:', third)
    space = lambda x, g, i: theta(times(inverse(g), x), i)                   # the function that belongs to the point x
    member3 = all(sum(space(x, times(h, s), i) == (s, j) for s in motions for i in (0, 1)) == 1 for x in rng.sample(finite, 40) for h in finite[:161] for j in range(3))
    wrong = all(sum(space(x, times(s, h), i) == (s, j) for s in motions for i in (0, 1)) == 1 for x in rng.sample(finite, 40) for h in finite[:161] for j in range(3))
    print('  the functions that belong to these points have the property for n = 2 and m = 3:', member3); print('  control, sh in place of hs: fails:', not wrong)

    # Proposition 38(a) for X = F_2 and n = 1 to 4. The first copy of X gives the copies 0 and 1 by the four pieces above, and copy i > 1 stays as copy i.
    # The edges from x to tx are colored one after the other with 4n + 1 colors, and the involutions of the colors take the place of the motions.
    recolored = True; disc = [w for n in range(8) for w in words(2, n)]; core = [w for w in disc if len(w) < 6]
    for n in range(1, 5):
        def moves(x): return [(i, *(lambda c, s: (s, c))(*pieces(x, 2))) if i == 0 else (i, (), i + 1) for i in range(n)]         # (i, t, j) with x in P_{t,i,j}
        near, colour = {}, {}
        for x in disc:
            for i, t, j in moves(x):
                y = times(t, x)
                if y != x and (x, y) not in colour:
                    c = min(set(range(4*n + 1)) - set(near.get(x, {})) - set(near.get(y, {}))); colour[x, y] = colour[y, x] = c
                    near.setdefault(x, {})[c] = y; near.setdefault(y, {})[c] = x
        hits = {}
        for x in disc:
            for i, t, j in moves(x): y = times(t, x); c = colour.get((x, y)); z = x if c is None else near[x][c]; hits.setdefault((z, j), []).append((c, i))
        recolored &= max(map(len, near.values())) <= 2*n + 1 and all(len(hits.get((y, j), [])) == 1 for y in core for j in range(n + 1))
        free = lambda x: [c for c in range(4*n + 1) if c not in near.get(x, {})]                                                  # the generators that fix x
        recolored &= all(len(free(x)) >= 2 and all(free(y) for y in near[x].values()) for x in core if x in near)
    print('  Proposition 38(a) for the free group of rank two, n = 1 to 4: 4n + 1 colors are enough, and with the involutions every point is covered once in every copy:', recolored)

    # Lemma 31 as it is used for Theorem S(c): the letters of the subgroup of index k that belong to an infinite word.
    def coded(x, k):
        out, i = [], 0
        for s in x:                                                          # the walk is at the point h a^i of a line L_h
            if abs(s) == 2: out.append((1 + i, s > 0)); continue
            i += s
            if i in (-1, k): out.append((0, s > 0)); i %= k
        return out
    maps = True
    for _ in range(4*count):
        k = rng.randint(1, 5); w = rng.choice(finite); x = times(w, (1,)*80); j = rng.randint(0, k); sign = rng.random() < .5
        d = (1,)*k if j == 0 else (1,)*(j - 1) + (2,) + (-1,)*(j - 1); d = d if sign else inverse(d)
        left, right = coded(times(d, x), k), coded(x, k); right = right[1:] if right[0] == (j, not sign) else [(j, sign)] + right
        n = min(len(left), len(right), 5); maps &= n >= 5 and left[:n] == right[:n] and all(p != (q[0], not q[1]) for p, q in zip(left, left[1:]))
    print(f'  the map from words to the ends of the subgroup of index k commutes with its generators, {4*count} random cases, k = 1 to 5:', maps)

    # Lemmas 25(b) and 26 with finite groups. An element g acts on a set V with values of sum 1 and without fixed points.
    def group(gens):
        G = {tuple(range(len(gens[0])))}; new = G
        while new: new = {tuple(g[h[i]] for i in range(len(h))) for g in gens for h in new} - G; G = G | new
        return sorted(G)
    mult = lambda g, h: tuple(g[i] for i in h)
    cyclic = lambda n, shift=0, size=None: tuple((i + 1 - shift) % n + shift if shift <= i < shift + n else i for i in range(size or n))
    coinduced = True; cases = 0
    A4 = group([(1, 2, 0, 3), (1, 0, 3, 2)]); S3 = group([(1, 2, 0), (1, 0, 2)]); D6 = group([cyclic(6), (0, 5, 4, 3, 2, 1)])
    six = ((1, 0, 3, 4, 2), [Fr(-1)]*2 + [Fr(1)]*3)                          # a two-cycle and a three-cycle
    for G, g, (move, value) in ((S3, (1, 2, 0), (cyclic(3), [Fr(1, 3)]*3)), (S3, (1, 0, 2), (cyclic(2), [Fr(1, 2)]*2)), (A4, (1, 2, 0, 3), (cyclic(3), [Fr(1, 3)]*3)),
                                (A4, (1, 0, 3, 2), (cyclic(2), [Fr(1, 2)]*2)), (D6, cyclic(6), six), (group([cyclic(6), cyclic(6)[:]]), cyclic(6), six)):
        one = tuple(range(len(g))); D, act = [one], {one: tuple(range(len(move)))}
        while mult(g, D[-1]) != one: act[mult(g, D[-1])] = mult(move, act[D[-1]]); D.append(mult(g, D[-1]))
        inv = {h: next(k for k in G if mult(h, k) == one) for h in G}; reps = []
        for h in G:
            if not any(mult(inv[s], h) in act for s in reps): reps.append(h)
        def full(values): return {mult(s, d): act[inv[d]][v] for s, v in zip(reps, values) for d in D}                     # f(s d) = d^-1 f(s)
        space = [full(v) for v in itertools.product(range(len(move)), repeat=len(reps))]; name = lambda f: tuple(f[h] for h in G)
        weight = {name(f): 1 for f in space}
        for f in space:
            for s in reps: weight[name(f)] *= value[f[s]]
        coinduced &= sum(weight.values()) == 1
        for h in G:
            image = [{x: f[mult(inv[h], x)] for x in G} for f in space]                                                    # (h f)(x) = f(h^-1 x)
            coinduced &= all(name(e) in weight and weight[name(e)] == weight[name(f)] for e, f in zip(image, space))
            if h == g: coinduced &= all(e != f for e, f in zip(image, space))
            if h in act: coinduced &= all(e[one] == act[h][f[one]] for e, f in zip(image, space))
        cases += 1
    print(f'  coinduced actions of {cases} pairs of finite groups: the product function is invariant, has the value 1, and g fixes no point:', coinduced)

    # Lemma 36 for finite groups. H acts freely on Z, K acts freely on V, j: Z -> V is injective on the orbits of H and takes them into orbits of K.
    def inverse_table(G): one = tuple(range(len(G[0]))); return one, {h: next(k for k in G if mult(h, k) == one) for h in G}
    S4 = group([(1, 2, 3, 0), (1, 0, 2, 3)]); estimate = True; fails = 0; sharp = Fr(0)
    for _ in range(count//5):
        H, K = rng.choice([(S3, S4), (D6, S4), (A4, S4), (S3, D6)]); eH, iH = inverse_table(H); eK, iK = inverse_table(K)
        gens = rng.sample(H, 2); gens = set(gens) | {iH[g] for g in gens}; length = {eH: 0}; todo = deque([eH])
        while todo:
            g = todo.popleft()
            for t in gens:
                if mult(t, g) not in length: length[mult(t, g)] = length[g] + 1; todo.append(mult(t, g))
        J = dict(zip(H, rng.sample(K, len(H)))); c = lambda h, z: mult(J[mult(h, z)], iK[J[z]])                            # Z = H, V = K, j = J
        E = K if rng.random() < .5 else rng.sample(K, rng.randint(len(K)//2, len(K))); mu = {k: Fr(rng.randint(1, 9)) for k in K}; lam = {}
        for v in K:                                                          # nearly equivariant probabilities on E
            x = {k: mu[mult(iK[v], k)] + (rng.randint(0, 1) if E is not K else 0) for k in E}; t = sum(x.values()); lam[v] = {k: a/t for k, a in x.items()}
        table = lambda N: {g: max(Fr(0), 1 - Fr(length[g], N)) if g in length else Fr(0) for g in H}
        N = rng.randint(2, 12)*len(E); chi = table(N)
        def b(z):
            total = dict.fromkeys(H, Fr(0))
            for k in E:
                xi = {g: chi[g] for g in H if mult(c(iH[g], z), k) in set(E)}; t = sum(xi.values())
                for g, a in xi.items(): total[g] += lam[J[z]][k]*a/t
            return total
        N1 = rng.randint(2, 4); chi1 = table(N1)                             # control: K trivial, so that c(h, z) = 1 for all h
        fails += any(sum(abs(chi1[mult(h, g)] - chi1[g]) for g in H)/sum(chi1.values()) > Fr(2, N1) for h in gens)
        for z in rng.sample(H, 2):
            for h in gens:
                s, v = c(h, z), J[z]; w = mult(s, v); bound = sum(abs(lam[w].get(mult(s, k), 0) - lam[v].get(k, 0)) for k in K) + Fr(2*len(E), N)
                p, q = b(mult(h, z)), b(z); d = sum(abs(p[mult(h, g)] - q[g]) for g in H)
                estimate &= J[mult(h, z)] == w and d <= bound; sharp = max(sharp, d/bound)
    print(f'  the estimate in the proof of Lemma 36 for {count//5} random cases with finite groups (largest quotient {float(sharp):.2f}):', estimate)
    print(f'  control, with c(h, z) = 1 for all h: fails for {fails} of them')

    # The transversal in the proof of Proposition 27, and the numbers q and k in the proof of Theorem R(b).
    ok = True
    for _ in range(count):
        d, n = rng.randint(2, 7), rng.randint(1, 6); points = [(o, i) for o in range(n) for i in range(d)]; step = lambda p, t: (p[0], (p[1] + t) % d)
        cover = [{(o, rng.randrange(d)) for o in range(n) if rng.random() < .6} for _ in range(4)] + [{p} for p in points]; rng.shuffle(cover); T = set()
        for U in cover: T |= U - {step(p, t) for p in T for t in range(d)}
        ok &= sorted(o for o, i in T) == list(range(n))
        q, r, n, k = rng.randint(1, 6), rng.randint(1, 8), rng.randint(1, 9), rng.randint(1, 8); r *= k; n = max(n, q); top = 200
        root = list(range(top + 1))
        def find(i):
            while root[i] != i: i = root[i]
            return i
        for a, b in ((q, q + r), (n, n + k)):
            for i in range(top + 1 - b): root[max(find(a + i), find(b + i))] = min(find(a + i), find(b + i))
        ok &= all((find(i) == find(j)) == (i == j or i >= q and j >= q and (i - j) % k == 0) for i in range(1, 41) for j in range(1, 41))
    print(f'  the transversals in the proof of Proposition 27 and the relation that (63) and the choice of q generate, {count} random cases each:', ok)
    return good and broken > 0 and periods and halves and quotient and near and coarse > 0 and turns and copies and moves and gap and recolored and four and not bad and shift and third and inner > 0 and member3 and not wrong and maps and coinduced and estimate and fails > 0 and ok

def part13():
    """Exact checks for the new argument in dimension four."""
    def prod(values):
        answer = 1
        for entry in values:
            answer *= entry
        return answer

    def det(cols):
        n = len(cols)
        return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1,n))
                   * prod(cols[j][p[j]] for j in range(n))
                   for p in itertools.permutations(range(n)))

    def turn(x):
        a,b,c,d = x
        return (Fr(3*a-4*b,5), Fr(4*a+3*b,5),
                Fr(-117*c-44*d,125), Fr(44*c-117*d,125))

    def orbit(x):
        seq = [x]
        for _ in range(6):
            seq.append(turn(seq[-1]))
        return seq

    e = orbit((1,0,1,0))
    d = orbit((0,1,0,3))
    w = orbit(tuple(-i-j for i,j in zip(d[0],d[1])))
    certs = [(123, [1,1,1]), (134, [Fr(2,5),Fr(7,5),1]),
             (135, [Fr(1176,11825),Fr(1081,1075),1]),
             (135, [Fr(5098,10675),Fr(1399,1525),1]),
             (136, [Fr(376948,2239625),Fr(5617,2875),1]),
             (12356, [Fr(11,30),Fr(779,625),Fr(5453,9375),Fr(779,750),1])]
    passed = broken = altered = 0
    for length,(indices,coeff) in enumerate(certs,1):
        base = [e[0],e[length]] if length<6 else []
        cols = ([d[0],d[length]] if length<6 else []) + w[:length]
        chosen = [cols[int(i)-1] for i in str(indices)]
        def check(weights):
            v = tuple(sum(q*z for q,z in zip(weights,row)) for row in zip(*chosen))
            return (min(weights)>0 and det(base+chosen[:-1])!=0
                    and all(det(base+list(extra)+[v])==0
                            for extra in itertools.combinations(chosen,3-len(base))))
        passed += check(coeff)
        broken += not check([-coeff[0]]+coeff[1:])
        altered += not check([2*coeff[0]]+coeff[1:])
    print('  Lemma 14c, exact ranks and positive relations:',passed,'of 6; sign controls rejected:',broken)
    print('  Positive but incorrect dependencies rejected:',altered,'of 6')
    steps = all(abs(i*i-2*j*j)*3 > i+Fr(3,2)*j for i in range(4) for j in range(4)
                if 0<i+j<=3 and (i,j)!=(1,1))
    # For the pair (1,1) use sqrt(2)>4/3. Otherwise the bound
    # |i-j sqrt(2)| = |i*i-2*j*j|/(i+j sqrt(2)) gives the desired 1/3.
    steps &= 2*9>16 and 2**35>4*360**3 and 3*78+10<300
    print('  Separation, interpolation and path length bounds:',steps)
    # Check the determinant identity for the rank-one matrix columns in Lemma 14b.
    generator = random.Random(1402)
    identity = True
    for _ in range(100):
        A,B = [[(generator.randint(-9,9),generator.randint(-9,9)) for j in range(4)] for k in range(2)]
        entries = [tuple(x*y for x in a for y in b) for a,b in zip(A,B)]
        def pairs(X,i,j,k,l):
            return det([X[i],X[j]])*det([X[k],X[l]])
        right = pairs(A,0,2,1,3)*pairs(B,0,1,2,3)-pairs(A,0,1,2,3)*pairs(B,0,2,1,3)
        identity &= det(entries)==right
    print('  Lemma 14b, rank-one determinant identity in 100 integer examples:',identity)
    # On finite trees of unit-capacity components of degree-two edges, check all
    # degree-three stars with up to 3 marked components and their tight subforests.
    trees = [((0,1,2),)]
    cases = controls = 0
    for k in range(1,5):
        for tree in trees:
            ids = range(2*k+1)
            for marks in itertools.chain.from_iterable(itertools.combinations(ids,r) for r in range(4)):
                used = set(marks)
                allowed = [set(edge)-used for edge in tree]
                if not all(allowed):
                    controls += 1
                    continue
                cases += 1
                tight = set()
                for size in range(1,k+1):
                    for subset in itertools.combinations(range(k),size):
                        nbh = set().union(*(allowed[i] for i in subset))
                        if len(nbh)<size:
                            return False
                        if len(nbh)==size:
                            tight.update(subset)
                if len(set().union(*(allowed[i] for i in tight)))!=len(tight):
                    return False
        if k<4:
            trees = [tree+((j,2*k+1,2*k+2),) for tree in trees for j in range(2*k+1)]
    print('  Local Hall counts and tight unions:',cases,'cases; impossible stars:',controls)
    return passed==broken==altered==6 and steps and identity and cases==14224 and controls==472

def part14():
    """Section 10.2 of revision 21. Work modulo 5 on traceless matrices, then over Q for the boundary."""
    p = 5
    def mul(x, y):
        a,b,c,d = x
        e,f,g,h = y
        return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
    def add(x,y,k=1):
        return tuple((a+k*b)%p for a,b in zip(x,y))
    def outer(v,w):
        return tuple(a*b%p for a in v for b in w)
    def ann(v):
        return (-v[1],v[0])
    zero, eye = (0,0,0,0), (1,0,0,1)
    lines = [(1,i) for i in range(p)]+[(0,1)]
    q,offset = {},{}
    for j in range(3):
        u,v = lines[2*j:2*j+2]
        a,b = j+1,-j-1
        q[a] = outer(v,ann(u))
        x,y,z,w = q[a]
        q[b] = tuple(t%p for t in (w,-y,-z,x))
        for s,im,ker in ((a,v,u),(b,u,v)):
            # Traceless offsets with eigenvalue +1 at the image, except for the central pair.
            scale = pow(sum(i*k for i,k in zip(im,ann(ker))),-1,p)
            offset[s] = add(tuple(2*scale*t for t in outer(im,ann(ker))),eye,-1) if j else zero
    B = {s: add(mul(offset[s],q[s]),mul(q[s],offset[-s]),-1) for s in q}
    def words(g,t,last,remaining,steps):
        count = 0
        if remaining:
            for s in q:
                if s == -last: continue
                G = add(mul(q[s],g),zero)
                T = add(mul(q[s],t),mul(B[s],g))
                n = steps+(abs(s)>1)
                if not any(G) or T != add(zero,G,2*n) or any(T) != bool(n%p):
                    raise ValueError('reduced product or unsigned count failed')
                count += 1+words(G,T,s,remaining-1,n)
        return count
    count = words(eye,zero,0,6,0)
    control = B[-2] != add(zero,q[-2],-2)
    print(f'  (44f) and (44g): {count} reduced words, including inverses and counts divisible by 5; wrong inverse sign rejected:',control)
    # Exact planar relation and the two zeros at endpoints of the proposed B runs.
    def turn(v):
        a,b = v
        return (Fr(-3*a-4*b,5),Fr(4*a-3*b,5))
    w = (1,0)
    w1,w2 = turn(w),turn(turn(w))
    relation = w1[1]!=0 and all(x+Fr(6,5)*y+z==0 for x,y,z in zip(w,w1,w2))
    slopes = True
    for c,s in (w1,w2):
        # f(0)=f(angle)=0 fixes the normal up to scale.
        x,y,z = s,1-c,-s
        slopes &= x+z==x*c+y*s+z==0 and y!=0 and -s*x+c*y==-y
    bounds = 3*360**2 < 2**36 and 2*2+3*78==238 and 2*238+1==477 and 2*477+2 < 1210
    print('  Revision 21 polar caps, planar span, opposite slopes, interpolation and path bounds:',relation and slopes and bounds)
    return count==23436 and control and relation and slopes and bounds


def part15():
    """Section 10.2. The finite word search assumes the geometric conclusions for one run.
    It does not test the limiting argument, the choice of motions or the matching theorem."""
    arm, step, gamma = 39, Fr(3, 2), Fr(1, 1000)  # upper bounds for length, sqrt(2) and gamma_i
    displacement = Fr(1, 80)
    # Each difference between directed times, in units of gamma_i, has
    # magnitude |a - b sqrt(2)|. Bound it below by rationalizing.
    lower = {}
    for length in range(1, arm + 1):
        for a in range(length + 1):
            b = length - a
            lower[a, b] = abs(a*a - 2*b*b) / (a + step*b)
    initial = min(bound for (a, b), bound in lower.items() if a + b <= 2)
    separated = (step**2 > 2 and arm*step*gamma < 3  # no reduction modulo 2 pi needed
                 and initial >= Fr(1, 3) and min(lower.values()) > displacement)
    print(f'  {len(lower)} count pairs, lower bounds in units of gamma_i for the first three times'
          f' and overall, {initial} and {min(lower.values())}:', separated)

    # On |u| <= 1 use |u|/2 <= |sin u| <= |u| for the half differences.
    # If there were 40 steps, b_3 >= M and b_39 <= |f(a_39)|.
    half_span = arm*step / 2
    upper, growth = 3*(30*12)**2, 2**(arm - 3)
    interpolation = (half_span*gamma <= 1 and half_span <= 30
                     and initial / 4 >= Fr(1, 12) and upper < growth)
    print(f'  Interpolation gives at most {upper} M, depth growth at least {growth} M:', interpolation)

    # A = 2W + 2. Allow travel plus a meeting error, and errors at
    # both ends. Two forced phases anywhere cost at most 2 A gamma_m.
    travel = Fr(1, 10)  # A gamma_p in units of Delta
    earlier = Fr(1, 1000)  # A gamma_(p-1) in units of gamma_p, zero for p = 1
    scales = (2*earlier < displacement and travel*(1 + 2*earlier) < 1 and 2*travel < 1)
    print(f'  Two earlier blocks allow at most {2*earlier} gamma_p,'
          f' directed displacement exceeds {displacement} gamma_p:', scales)

    def excluded(runs, left=0, right=0):
        """Look for a local contradiction. Zero denotes an unmarked end."""
        if left == runs[0] or right == runs[-1]:
            return True  # mark incident to its own color
        colors = (left,) + runs + (right,)
        # A local minimum has shallow ends and forces a phase within
        # 2 gamma_i of phi_i somewhere on its run. Marks give exact phases.
        forced = [j for j in range(1, len(colors) - 1)
                  if colors[j-1] > colors[j] < colors[j+1]]
        if left:
            forced.insert(0, 0)
        if right:
            forced.append(len(colors) - 1)
        for i, j in zip(forced, forced[1:]):
            if colors[i] != colors[j]:
                return True  # separation on the whole walk
            between = colors[i+1:j]
            if between:
                p = max(between)
                # Both ends of a unique maximum are reached from forced
                # phases through lower colors. A mark may itself exceed p.
                if p != colors[i] and between.count(p) == 1:
                    return True  # neither a directed run nor two arms can fit
        return False

    # Test all compressed words without assuming the bound on maximal runs.
    # The control has two runs of its largest color and passes the local tests.
    control = not excluded((2, 1, 2))
    colors = range(1, 5)
    words = repeated = marked = 0
    for length in range(1, 9):
        for runs in itertools.product(colors, repeat=length):
            if any(a == b for a, b in zip(runs, runs[1:])):
                continue
            words += 1
            if runs.count(max(runs)) > 2:
                repeated += 1
                if not excluded(runs):
                    print('  Failed to exclude three runs of the largest color:', runs)
                    return False
            for left, right in itertools.product(colors, repeat=2):
                marked += 1
                if not excluded(runs, left, right):
                    print('  Failed to exclude a walk with two marks:', left, runs, right)
                    return False
    print(f'  Four colors, 1 to 8 runs, {words} words. Excluded all {repeated} with at least'
          ' three runs of the largest color. Two-run control retained:', control)
    print(f'  Excluded all {marked} assignments of two end marks.')
    return (separated and interpolation and scales and control and len(lower) == 819
            and (words, repeated, marked) == (13120, 3546, 209920))


# ------------------------------------------------------------------ 16. Borel doubling
class ColoredBall:
    """A tree truncated at a fixed radius. The boundary stars are incomplete."""
    def __init__(self, n, radius, seed):
        rng = random.Random(seed)
        self.n, self.radius = n, radius
        self.colors = range(1, 4*n + 2)
        self.adj = [{}]
        self.depth = [0]
        self.height = [rng.randrange(-10, 11)]
        self.arrows = set()
        for r in range(radius):
            for x in [v for v, depth in enumerate(self.depth) if depth == r]:
                signs = [-1]*n + [1]*(n + 1)
                for sign, _ in self.adj[x].values():
                    signs.remove(sign)
                colors = [c for c in self.colors if c not in self.adj[x]]
                for c, sign in zip(rng.sample(colors, len(signs)), signs):
                    y = len(self.adj)
                    self.adj[x][c] = (sign, y)
                    self.adj.append({c: (-sign, x)})
                    self.depth.append(r + 1)
                    self.height.append(self.height[x] + sign)
                    self.arrows.add((x, y) if sign == 1 else (y, x))

    def star(self, x, sign):
        return sorted((c, y) for c, (s, y) in self.adj[x].items() if s == sign)

    def walk(self, x, steps):
        """Read colors in order of traversal, removing stationary steps and backtracking."""
        path = [x]
        for c in steps:
            if c in self.adj[path[-1]]:
                _, y = self.adj[path[-1]][c]
                if len(path) > 1 and path[-2] == y:
                    path.pop()
                else:
                    path.append(y)
        return tuple(path)

    def layers(self, endpoint, blocked, count):
        """Edge layers in the half rooted at endpoint after deleting the distinguished edge."""
        frontier = {(blocked, endpoint)}
        for _ in range(count):
            frontier = {(x, y) for prev, x in frontier
                        for _, y in self.adj[x].values() if y != prev}
            yield frontier


def signed_cuts(tree, paths, R, k=None):
    # Index crossings by destination height relative to the head of the arrow.
    # Count starts and ends independently in absolute heights for (68).
    h = tree.height
    starts, ends = defaultdict(Counter), Counter()
    events = defaultdict(Counter)
    touched = set()
    for path in paths:
        assert len(path) - 1 <= R and len(path) == len(set(path))
        touched.update(path)
        w = path[-1]
        starts[path[0]][h[w]] += 1
        ends[w] += 1
        for x, y in zip(path, path[1:]):
            edge = (x, y) if (x, y) in tree.arrows else (y, x)
            assert edge in tree.arrows
            events[edge][h[w] - h[edge[1]]] += 1 if edge == (x, y) else -1

    def score(edge, t):
        return sum(count for offset, count in events.get(edge, {}).items() if offset <= t)

    for edge, counts in events.items():
        assert all(-R <= offset <= R for offset in counts)
        assert score(edge, -R - 1) == 0
        assert score(edge, R + 1) == score(edge, R) == sum(counts.values())  # (67)
    if k is not None:
        assert max(ends.values()) <= k
        assert all(sum(a.values()) == k + 1 for a in starts.values())
    for z in touched:
        for t in range(-R - 1, R + 2):
            cut = sum(score((y, z), t) if sign == -1 else -score((z, y), t - 1)
                      for sign, y in tree.adj[z].values())
            retained_ends = ends[z] if t >= 0 else 0
            retained_starts = sum(count for height, count in starts.get(z, {}).items()
                                  if height <= h[z] + t)
            assert cut == retained_ends - retained_starts, (z, t, cut)
            # Only these vertices have the full complement of starts.
            if k is not None and z in starts:
                assert cut <= (k if t < R else -1)
    return score


def synchronized_layers(tree):
    # Interleave the two halves in game order. On an incoming edge the remote
    # player moves first, on an outgoing edge the remote player moves second.
    games = []
    known = {(0, y) for _, y in tree.adj[0].values()}
    for sign, y in tree.adj[0].values():
        near = list(tree.layers(0, y, tree.radius))
        remote = list(tree.layers(y, 0, tree.radius - 1))
        for half in (near, remote):
            for r, layer in enumerate(half, 1):
                assert len(layer) == (2*tree.n)**r
        halves = (remote, near) if sign == -1 else (near, remote)
        turns = list(itertools.chain.from_iterable(zip(*halves)))
        games.append((turns, 0 if sign == -1 else 1))
    for r in range(1, tree.radius):
        pending = set()
        for turns, offset in games:
            i = 2*(r - 1) + offset
            assert all(layer <= known for layer in turns[:i])
            assert turns[i].isdisjoint(known | pending)
            pending.update(turns[i])
        assert pending == {(x, y) for x, adj in enumerate(tree.adj) for _, y in adj.values()
                           if tree.depth[x] == r and tree.depth[y] == r + 1}
        known.update(pending)
    assert len(known) == len(tree.arrows)


def part16():
    """Test finite counts and the order of moves. The infinite game still requires determinacy."""
    balls = [ColoredBall(2, 5, 2026), ColoredBall(3, 4, 12), ColoredBall(4, 3, 24)]
    tree = balls[0]
    R = 4
    paths = set()
    walks = 0
    for x in [0] + [y for _, y in tree.adj[0].values()]:
        for steps in itertools.product(tree.colors, repeat=R):
            path = tree.walk(x, steps)
            assert tree.walk(path[-1], reversed(steps)) == path[::-1]
            paths.add(path)
            walks += 1
    patterns = set()
    for path in paths:
        patterns.add(tuple(tree.height[y] - tree.height[x] for x, y in zip(path, path[1:])))
        signed_cuts(tree, [path], R)
    assert patterns == {p for r in range(R + 1) for p in itertools.product((-1, 1), repeat=r)}
    signed_cuts(tree, [(0,)], 0)
    # Two different tags take the same reverse path. The forward crossing
    # cancels only one of them and only once its higher destination qualifies.
    _, y = tree.star(0, 1)[0]
    score = signed_cuts(tree, [(0,), (0, y), (y, 0), (y, 0)], 1)
    assert [score((0, y), t) for t in (-2, -1, 0, 1)] == [0, -2, -1, -1]
    print(f'  (67) and (68) on {walks} walks, {len(paths)} distinct paths and {len(patterns)} sign patterns.')

    for tree in balls:
        n = tree.n
        for k in range(1, n):
            for R in (1, 2, 3):
                paths = []
                # Give each source k+1 descendants at exactly distance R.
                # Distinct sources cannot share a descendant at that distance.
                for x, depth in enumerate(tree.depth):
                    if depth > tree.radius - R:
                        continue
                    choices = [(x,)]
                    for _ in range(R):
                        choices = [p + (y,) for p in choices for _, y in tree.adj[p[-1]].values()
                                   if tree.depth[y] > tree.depth[p[-1]]]
                    paths.extend(choices[:k + 1])
                signed_cuts(tree, paths, R, k)

        # At k = n, the rank bijection takes one path forward along every arrow.
        score = signed_cuts(tree, tree.arrows, 1)
        for edge in tree.arrows:
            assert [score(edge, t) for t in (-1, 0, 1)] == [0, 1, 1]
        for x, depth in enumerate(tree.depth):
            if depth == tree.radius:
                continue
            assert len(tree.star(x, 1)) == n + 1 and len(tree.star(x, -1)) == n
            for c, (sign, y) in tree.adj[x].items():
                assert tree.adj[y][c] == (-sign, x) and tree.height[y] - tree.height[x] == sign
            if depth > tree.radius - 2:
                continue
            # Read the inverse label at each s*x, including identity and missing colors.
            labels = []
            for s in [0, *tree.colors]:
                y = tree.walk(x, [s])[-1]
                for c, z in tree.star(y, -1):
                    if c == s:
                        assert z == x
                        labels.append(tree.star(z, 1).index((c, y)) + 1)
            assert sorted(labels) == list(range(1, n + 2))
        synchronized_layers(tree)
    print('  Local start and end bounds, ranks at k = n and synchronized layers for n = 2, 3, 4.')

    # All pairs of weak median sides for (69), including ties and full overlap.
    # Every permissible incoming pair must leave three outgoing colors.
    candidates = [mask for mask in range(1 << 9) if bits(mask) >= 5]
    for high in candidates:
        pairs = [a | b for a, b in itertools.combinations((1 << i for i in range(9)), 2)
                 if high & a and high & b]
        for low in candidates:
            assert all(bits(low & ~pair) >= 3 for pair in pairs)
    print(f'  (69) with nine colors, {len(candidates)**2} ordered pairs of median candidate sets.')

    # Exact reachable sets for (70) in a finite box. Include R = 0 and
    # check when a constant continuation is possible at the last step.
    box = range(-12, 13)
    cases = 0
    for n in range(2, 10):
        fixed = {b for b in box if n*b <= (n + 1)*b - 1}
        assert fixed == set(range(1, 13))
        for k in range(1, n + 1):
            for R in range(6):
                possible = {0}  # b_{-R-1}
                for t in range(-R, R + 1):
                    bound = k if t < R else -1
                    possible = {b for a in possible for b in box if n*b <= (n + 1)*a + bound}
                    if k < n:
                        assert max(possible) <= 0
                assert bool(possible & fixed) == (k == n and R >= 1)
                cases += 1
    print(f'  (70) in {cases} cases. A constant continuation exists exactly for k = n and R >= 1.')
    return walks == 39366 and len(candidates) == 256 and cases == 264


# ------------------------------------------------------------------ 17. open comparison
def greedy_packing():
    """Finite cyclic actions with several sources, overlapping neighborhoods and target labels."""
    rng = random.Random(98765)
    valid = losses = 0
    for _ in range(1800):
        n = rng.randrange(5, 14)
        universe = set(range(n))
        m = rng.randrange(1, 4)
        labels = rng.randrange(2, 6)
        active = [{rng.randrange(n)} for _ in range(m)]
        tests = [(j, x) for j in range(m) for x in active[j]]
        neighborhoods = [A | {rng.randrange(n)} for A in active]
        C = universe - {rng.randrange(n)}
        core = [C.copy() for _ in range(labels)]
        available = [universe.copy() for _ in range(labels)]
        # D[i] maps each move to its target label. Only equal labels can collide.
        D = [{d: rng.randrange(labels) for d in rng.sample(range(n), rng.randrange(2, n + 1))}
             for _ in range(m)]
        steps = [(i, d) for i in range(m) for d in D[i]]
        rng.shuffle(steps)
        L = {(i, j): {(b - d) % n for b in D[j] for d in D[i] if D[j][b] == D[i][d]}
             for i, j in itertools.product(range(m), repeat=2)}

        def balance(j, x):
            sources = {(i, g) for i in range(m) for g in L[i, j] if (g + x) % n in neighborhoods[i]}
            targets = {b for b in D[j] if (b + x) % n in core[D[j][b]]}
            return sources, targets

        if any(len(a) >= len(b) for a, b in (balance(j, x) for j, x in tests)):
            continue
        valid += 1
        for i, d in steps:
            old = [balance(j, x) for j, x in tests]
            tag = D[i][d]
            P = neighborhoods[i]
            # Include all required points and allow extra points in the neighborhood.
            W = {x for x in P if (x + d) % n in available[tag] and
                 ((x in active[i] and (x + d) % n in core[tag]) or rng.randrange(2))}
            images = {(x + d) % n for x in W}
            assert images <= available[tag]
            available[tag] -= images
            active[i] -= W
            neighborhoods[i] = {x for x in P if (x + d) % n not in core[tag]}
            assert active[i] <= neighborhoods[i]
            core[tag] -= {(x + d) % n for x in P}
            assert core[tag] <= available[tag]
            # Keep testing the original points, including those already covered.
            for (j, x), (a, b) in zip(tests, old):
                A, B = balance(j, x)
                assert len(A) < len(B)
                lost = b - B
                charges = {(i, (move - d) % n) for move in lost}
                assert len(charges) == len(lost) and charges <= a - A
                losses += len(lost)
        assert all(not S for S in active)
    return valid, losses


def quotient_counts():
    # Semidirect product of (Z/5)^2 by the coordinate swap, times Z/17.
    # The last two coordinates are the quotient label of a move.
    def mul(x, y):
        a, b, s, t = x
        c, d, u, v = y
        if s:
            c, d = d, c
        return ((a + c) % 5, (b + d) % 5, (s + u) % 2, (t + v) % 17)

    def inv(x):
        a, b, s, t = x
        if s:
            a, b = b, a
        return (-a % 5, -b % 5, s, -t % 17)

    M = {(a, b, 0, 0) for a, b in itertools.product(range(5), repeat=2)}
    F = {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0)}
    T = {(0, 0, 0, t) for t in range(6)}
    counts = Counter(mul(f, mul(t, m)) for f, t, m in itertools.product(F, T, M))
    assert max(counts.values()) <= len(F)
    assert all(mul(inv(d), d) == (0, 0, 0, 0) for d in counts)
    L = {mul(inv(a), b) for a, b in itertools.product(counts, repeat=2) if a[2:] == b[2:]}
    assert L == M and len(T)*len(M) > len(F)*len(L)
    assert any(mul(x, y) != mul(y, x) for x, y in itertools.product(M, F))
    return len(counts), len(L)


def part17():
    """Test the finite counting arguments. Finite actions cannot model the full hypotheses."""
    valid, losses = greedy_packing()
    print(f'  Labeled greedy packing in {valid} eligible instances, {losses} charged losses.')
    moves, differences = quotient_counts()
    print(f'  Finite noncommutative extension with {moves} moves, {differences} same-label differences.')

    # Four successive intervals of possibly zero length. On a grid scaled by
    # 2(p+1), the allowed tags have coordinates 2, 4, ..., 2p.
    cases = endpoints = 0
    for p in range(1, 11):
        gap = Fr(1, p) - Fr(1, p + 1)
        delta = gap / 4
        assert Fr(1, p) - 3*delta > Fr(1, p + 1)
        assert Fr(1, p) - 2*delta > Fr(1, p + 1) + delta
        for boundaries in itertools.combinations_with_replacement(range(2*(p + 1) + 1), 4):
            prev = 0
            seen = set()
            for end in boundaries:
                tags = {i for i in range(1, p + 1) if prev < 2*i < end}
                assert tags.isdisjoint(seen)
                seen.update(tags)
                if end - prev > 2:
                    assert tags
                if end - prev == 2 and not tags:
                    endpoints += 1  # equality in the length bound need not suffice
                prev = end
            cases += 1
    print(f'  {cases} interval assignments, {endpoints} endpoint controls with no interior tag.')

    # Compare translated prefixes with prefixes after translation. The
    # symmetric difference gives the numerator of the l1 error for one letter.
    prefixes = 0
    for w in map(''.join, itertools.product('aAbB', repeat=6)):
        if reduce(w) != w:
            continue
        for g in 'aAbB':
            translated = reduce(g + w)
            for m in range(1, 7):
                A = {reduce(g + w[:k]) for k in range(m)}
                B = {translated[:k] for k in range(m)}
                assert len(A) == len(B) == m and len(A ^ B) == 2
                prefixes += 1
    print(f'  Free-group prefix comparisons for one generator or its inverse, {prefixes} cases.')
    return (valid > 100 and losses > 100 and (moves, differences) == (300, 25)
            and (cases, endpoints, prefixes) == (44392, 15000, 23328))


# ------------------------------------------------------------------ Section 16
def shorten(word):                                                           # the reduced form of a word in the letters 1, -1, 2, -2
    out = []
    for t in word:
        if out and out[-1] == -t: out.pop()
        else: out.append(t)
    return out


def random_tree(rng, k, depth):                                              # k + 1 edges begin at every inner vertex; a leaf stands for a set of ends
    parent, edges, inner, leaves = {0: None}, [], [], []                     # edges (u, v) begin at u
    level = [(0, 0)]                                                         # (vertex, sign of the edge to the parent: +1 if it begins at the vertex)
    for i in range(depth + 1):
        fresh = []
        for v, up in level:
            if i == depth: leaves.append(v); continue
            inner.append(v)
            signs = [1]*(k + 1 - (up > 0)) + [-1]*(rng.randint(up < 0, 2) - (up < 0))
            for s in signs:
                w = len(parent); parent[w] = v
                edges.append((v, w) if s > 0 else (w, v)); fresh.append((w, -s))
        level = fresh
    return parent, edges, inner, leaves


def determinant(rows):                                                       # exact, without fractions
    rows, sign, last = [list(r) for r in rows], 1, 1
    for c in range(len(rows) - 1):
        p = next((i for i in range(c, len(rows)) if rows[i][c]), None)
        if p is None: return 0
        if p != c: rows[c], rows[p] = rows[p], rows[c]; sign = -sign
        for i in range(c + 1, len(rows)):
            rows[i] = [(rows[c][c]*x - rows[i][c]*y)//last for x, y in zip(rows[i], rows[c])]
        last = rows[c][c]
    return sign*rows[-1][-1]


def choosing_ends(rng, st):                                                  # (81) with its converse, and the two bases behind (84)
    k = rng.randint(1, 4)
    parent, edges, inner, leaves = random_tree(rng, k, 1 if k == 4 else rng.randint(1, 2))
    below = {v: set() for v in parent}
    for l in leaves:
        v = l
        while v is not None: below[v].add(l); v = parent[v]
    def tail_side(e, l): u, v = e; return l in below[u] if parent[u] == v else l not in below[v]
    found = set()
    for l in leaves:
        p = [tail_side(e, l) for e in edges]
        for v in inner: assert sum(x for e, x in zip(edges, p) if e[0] == v) - sum(x for e, x in zip(edges, p) if e[1] == v) == k
        found.add(tuple(p))
    assert len(found) == len(leaves)
    ways = {l: (1, 1) for l in leaves}                                       # all solutions of (81), counted from the leaves to the root
    for v in reversed(inner):
        counts = Counter({0: 1}); up = None
        for u, w in edges:
            if v not in (u, w): continue
            other, sign = (w, 1) if u == v else (u, -1)
            if other == parent[v]: up = sign; continue
            fresh = Counter()
            for a, n in counts.items():
                for x in (0, 1): fresh[a + sign*x] += n*ways[other][x]
            counts = fresh
        ways[v] = counts[k] if up is None else tuple(counts[k - up*x] for x in (0, 1))
    assert ways[0] == len(leaves)
    chosen = {}                                                              # the edges f_v
    for i, (u, v) in enumerate(edges): chosen.setdefault(u if parent[v] == u else v, []).append(i)
    chosen = {rng.choice(l) for l in chosen.values()}
    delta = [[(e[0] == v) - (e[1] == v) for e in edges] for v in inner]
    rest = [i for i in range(len(edges)) if i not in chosen]
    assert abs(determinant(delta + [[int(i == j) for j in range(len(edges))] for i in rest])) == 1
    far = [v if parent[v] == u else u for u, v in edges]
    assert abs(determinant([[1]*len(leaves)] + [[int(l in below[far[i]]) for l in leaves] for i in rest])) == 1
    st['trees'] += 1; st['ends'] += len(leaves)


def cycle_weights(rng, st):                                                  # (94) and the function mu_x in the proof of Proposition 42
    n = rng.randint(3, 6)
    before = [(rng.randrange(n), int(rng.random() < .3)) if rng.random() < .85 else None for _ in range(n)]
    cycles = set()                                                           # at most one edge ends at v, it begins at before[v][0]
    for v in range(n):
        seen = []
        while before[v] and v not in seen: seen.append(v); v = before[v][0]
        if before[v] and v in seen: cycles.add(frozenset(seen[seen.index(v):]))
    label = {C: {before[v][0]: before[v][1] for v in C} for C in cycles}     # b_C at the beginning of the edge
    assert all(set(label[C]) == C for C in cycles) and sum(map(len, cycles)) == len(set().union(*cycles)) if cycles else True
    critical = [C for C in cycles if not any(label[C].values())]
    def weight(q):                                                           # q: dictionary on a set N of vertices
        x, used = 1, set()
        for C in critical:
            if C <= q.keys(): x *= (not any(q[v] for v in C)) - (-1)**sum(q[v] for v in C); used |= C
        return x*all(not q[v] for v in q if v not in used)
    assert weight({}) == 1
    for m in range(1 << n):
        N = [v for v in range(n) if m >> v & 1]
        for values in itertools.product((0, 1), repeat=len(N)):
            q = dict(zip(N, values)); w = weight(q)
            for v in range(n):
                if v not in q: assert weight({**q, v: 0}) + weight({**q, v: 1}) == w; break
            if not w: continue
            beta = {v: q.get(v, 0) for v in range(n)}
            for C in cycles:
                if not C <= q.keys(): v = min(C - q.keys()); beta[v] = 1 - label[C][v]
            assert not any(all(beta[v] == b for v, b in label[C].items()) for C in cycles)
            st['patterns'] += 1; st['negative'] += w < 0
    st['critical'] += len(critical)


def no_solution(rows, size):                                                 # integers modulo 2^32, packed in fields of 72 bits; the last field is the right side
    word, inverse = (1 << 32) - 1, lambda x: pow(x, -1, 1 << 32)
    fields = sum(1 << 72*j for j in range(size)); mask = (fields | 1 << 72*size)*word
    rows = {sum((c % (1 << 32)) << 72*j for j, c in r.items()) for r in rows}
    for a in range(32):                                                      # all entries are divisible by 2^a, and the pivots by no higher power
        pivots, rest = [], set()
        for v in rows:
            for at, unit, p in pivots:
                x = v >> at & word
                if x: v = v + (-(x >> a)*unit & word)*p & mask
            odd = v & fields << a
            if odd: at = ((odd & -odd).bit_length() - 1)//72*72; pivots.append((at, inverse((v >> at & word) >> a), v))
            elif v: rest.add(v)
        if any((v >> 72*size) % (2 << a) for v in rest): return True
        rows = rest
        if not rows: return False


def torsion(sites, cells):                                                   # is 1 a sum of differences for F_3 x Z/2 on {0,1}^F x E x E ?
    # Z/2 exchanges the digits and the two ends. If we add to every function its image under Z/2, an equation for the constant c
    # becomes an equation for 2c in functions that Z/2 does not change, and conversely. So 2 and 4 stand for the constants 1 and 2.
    letters = [1, -1, 2, -2, 3, -3]
    fine = [(s, t) for s in letters for t in letters if s != -t]             # the first two letters of an end
    def times(t, w): return w[1:] if w and w[0] == -t else (t,) + w
    window = list(dict.fromkeys(list(sites) + [times(-i, s) for i in (1, 2, 3) for s in sites]))
    index = {}
    def unknown(i, digits, ends):                                            # functions that do not change if both digits and ends are exchanged
        if digits[0]: digits, ends = tuple(1 - x for x in digits), ends[::-1]
        return index.setdefault((i, digits, ends), len(index))
    rows, same, total = [], [], 0
    everything = itertools.product(itertools.product((0, 1), repeat=len(window) - 1), fine, fine)
    for number, (more, x, y) in enumerate(everything):
        total += 1
        if cells and number % cells: continue
        digit = dict(zip(window, (0,) + more)); row = Counter()
        four = two = 0
        for i in (1, 2, 3):
            here, there = tuple(digit[s] for s in sites), tuple(digit[times(-i, s)] for s in sites)
            moved = times(i, x)[:1], times(i, y)[:1]
            row[unknown(i, here, (x[:1], y[:1]))] += 1; row[unknown(i, there, moved)] -= 1
            four += sum(z == (i,) for z in moved) - sum(z[0] == i for z in (x, y))      # the equation for the constant 2
            two += (moved[0] == (i,)) - (x[0] == i)                          # with constant digits one of the two ends can be singled out
        assert four == 4 and two == 2
        rows.append(row)
        if not any(more): same.append(row)
    size = len(index)
    assert size == 3*2**(len(sites) - 1)*36
    def answer(rows, constant): return no_solution([{**r, size: constant} for r in rows], size)
    return answer(rows, 2) and not answer(rows, 4) and not answer(same, 2), size, len(rows), total


def zero_sums(rng):                                                          # (101) and the finite space D in the proof of Proposition 46
    k = rng.randint(1, 12); x = [rng.randrange(k) for _ in range(k + 1)]     # the values of the sets U_1, ..., U_{k+1}
    w = Counter()
    for j, a in enumerate(x, 1): w[k - j] += a; w[k + j] += a
    w[k] += 1 - 2*sum(x)
    levels = range(-1, 2*k + 2)
    assert sum(w[j] for j in levels) % k == 1 % k and (sum(j*w[j] for j in levels)) % k == 0
    value, m = Counter(), {j: (w[j] - 1) % k + 1 for j in levels if j >= 0}
    for j, copies in m.items():
        cycle = [j] + [-1]*j; h = [0]
        for a in cycle: h.append(h[-1] - a)
        assert h[-1] == 0 and all(h[i] - h[(i + 1) % (j + 1)] == a for i, a in enumerate(cycle))
        for a in cycle: value[a] += copies
    assert all(value[j] > 0 and (value[j] - w[j]) % k == 0 for j in levels) and sum(value.values()) % k == 1 % k


def divergence_as_differences(rng):                                          # (103) on a finite group with generators of order two and four
    G = list(itertools.permutations(range(4))); one = (0, 1, 2, 3)
    mul = lambda g, h: tuple(g[h[i]] for i in range(4)); inv = lambda g: tuple(sorted(range(4), key=g.__getitem__))
    S = [(1, 0, 2, 3), (1, 2, 3, 0), (3, 0, 1, 2), (0, 1, 3, 2)]
    f = {}
    for v in G:
        for s in S:
            if (v, s) not in f: f[v, s] = rng.randint(-5, 5); f[mul(v, s), inv(s)] = -f[v, s]
    total = 0
    for s in S:
        here, there = f[one, s], f[inv(s), s]                                # f and sf at the pair (1, s)
        if s == inv(s): total += max(here, 0) - max(there, 0)
        elif s < inv(s): total += here - there
    assert total == sum(f[one, s] for s in S)


def fold(generators):                                                        # the folded graph of a subgroup of a free group; edges[v][letter] = w
    boss, edges = [0], [{}]
    def find(v):
        while boss[v] != v: boss[v] = boss[boss[v]]; v = boss[v]
        return v
    def join(v, t, w):
        todo = [(v, t, w), (w, -t, v)]
        while todo:
            v, t, w = todo.pop(); v, w = find(v), find(w)
            old = edges[v].get(t)
            if old is None: edges[v][t] = w; continue
            old = find(old)
            if old == w: continue
            boss[w] = old
            for s, x in edges[w].items(): todo += [(old, s, x), (x, -s, old)]
            edges[w] = {}
    for g in generators:
        v = 0
        for i, t in enumerate(g):
            if i == len(g) - 1: w = 0
            else: w = len(boss); boss.append(w); edges.append({})
            join(v, t, w); v = w
    alive = [v for v in range(len(boss)) if find(v) == v]
    def member(w):
        v = find(0)
        for t in w:
            if t not in edges[v]: return False
            v = find(edges[v][t])
        return v == find(0)
    return member, sum(len(edges[v]) for v in alive)//2 - len(alive) + 1, all(len(edges[v]) == 4 for v in alive)


def new_generator(rng):                                                      # Lemma 47 for subgroups H of Z * Z = <1> * <2>
    H = [w for w in (shorten([rng.choice((1, -1, 2, -2)) for _ in range(rng.randint(2, 9))]) for _ in range(rng.randint(1, 3))) if w]
    if not H: return 0
    member, rank, full = fold(H)
    if full: return 0                                                        # finite index
    ends = set()                                                             # the edges of the paths from the vertex <1> to its images under the generators
    for w in H:
        w = tuple(w); cuts = [i for i in range(1, len(w)) if abs(w[i]) != abs(w[i-1])] + [len(w)]*(abs(w[-1]) == 2)
        ends |= {w[:i] for i in cuts} | ({()} if abs(w[0]) == 2 else set())
    if not ends: return 0                                                    # H fixes the vertex <1>
    inC = lambda x: any(member(shorten(list(x) + list(back(e)))) for e in ends)
    choices = [(tuple(shorten(list(e) + [s*t]*i)), t) for e in sorted(ends) for t in (1, 2) for s in (1, -1) for i in (1, 2, 3)]
    choices = [(x, t) for x, t in choices if not inC(x)]
    if not choices: return 0
    x, t = rng.choice(choices); r = 3 - t                                    # the edge x leaves C at the vertex x<t>, its other vertex is w = x<r>
    a, b = list(x) + [r] + list(back(x)), list(x) + [r, t, -r] + list(back(x))      # f = x*r, a fixes w and moves f to x*r*r, b fixes the other vertex of f
    g = shorten(a + b)
    for m in (1, 2, -1):
        assert fold(H + [shorten((g if m > 0 else list(back(g)))*abs(m))])[1] == rank + 1
    return 1


def free_flow(w, end):                                                       # the numbers p_e for an end of the free group of rank two; divergence 1
    w = list(w); x = list(end)
    while w and x and w[0] == x[0]: w.pop(0); x.pop(0)
    first_letter = -w[-1] if w else x[0]
    return {1: int(first_letter != 1), 2: int(first_letter != 2)}            # the values on the edges from w to w*1 and w*2


class ProductFlow:                                                           # flows on the Cayley graph of F_2 x Z with divergence k = 1 and |f| <= C = 2
    letters = (1, -1, 2, -2, 3, -3)                                          # 3 is the generator of Z
    def __init__(self, ends): self.ends, self.change = ends, {}
    @staticmethod
    def go(v, s): w, n = v; return (w, n + (1 if s > 0 else -1)) if abs(s) == 3 else (w[:-1] if w and w[-1] == -s else w + (s,), n)
    def value(self, v, s):
        if (v, s) in self.change: return self.change[v, s]
        if abs(s) == 3: return 0
        if s < 0: u = self.go(v, s); return -free_flow(u[0], self.ends[u[1] % len(self.ends)])[-s]
        return free_flow(v[0], self.ends[v[1] % len(self.ends)])[s]
    def set(self, v, s, x): self.change[v, s] = x; self.change[self.go(v, s), -s] = -x
    def missing(self, v): return 1 - sum(self.value(v, s) for s in self.letters)


def least(points, gain, weight, scale):                                      # the least value of  2|dU| - gain - weight|U|  for subsets U of the given points, and such a set
    points = list(points); number = {v: i for i, v in enumerate(points)}
    F, bonus = Flow(len(points) + 2), 0; s, t = len(points), len(points) + 1
    for v, i in number.items():
        outside = 0
        for l in ProductFlow.letters:
            w = ProductFlow.go(v, l)
            if w in number: F.add(i, number[w], 2*scale)
            else: outside += 2*scale
        x = outside - gain(v)*scale - round(weight*scale)
        if x > 0: F.add(i, t, x)
        elif x < 0: F.add(s, i, -x); bonus -= x
    value, seen, todo = F.run(s, t) - bonus, {s}, [s]
    while todo:
        for v, c, _ in F.g[todo.pop()]:
            if c and v not in seen: seen.add(v); todo.append(v)
    return value, {points[i] for i in seen if i < s}


def ball(radius, height, center=((), 0)):
    words = {()}
    for _ in range(radius): words |= {tuple(shorten(list(w) + [s])) for w in words for s in (1, -1, 2, -2)}
    return {(tuple(shorten(list(center[0]) + list(w))), center[1] + n) for w in words for n in range(-height, height + 1)}


def repair(rng, st):                                                         # Lemmas 50(a) and 51 for one hole, with k = 1 and C = 2; here |dU| >= 2|U|
    end = lambda: tuple(shorten([rng.choice((1, -1, 2, -2)) for _ in range(60)]))
    room = ball(2, 1); core = set(rng.sample(sorted(room), rng.randint(1, 30))); hole = set(core)
    touch = lambda v: sum(ProductFlow.go(v, s) in hole for s in ProductFlow.letters)
    big = ball(3, 4)
    while True:                                                              # (104) with the constant 2 for all subsets of a larger set
        value, U = least(big - hole, lambda v: 4*touch(v), 2, 1)
        if value >= 0: break
        hole |= U
    f, model = ProductFlow([end() for _ in range(5)]), ProductFlow([end() for _ in range(5)])
    for v in hole:
        for s in ProductFlow.letters: f.set(v, s, model.value(v, s))
    fixed = {(v, s): f.value(v, s) for v in hole for s in ProductFlow.letters}
    wrong = {v: f.missing(v) for v in {ProductFlow.go(v, s) for v in hole for s in ProductFlow.letters} | hole}
    assert all(not wrong[v] for v in hole) and sum(wrong.values()) == 0
    for _ in range(20):                                                      # (108)
        U = {v for v in rng.sample(sorted(big - hole), rng.randint(1, 40))} | {v for v in wrong if wrong[v] and rng.random() < .5}
        beta = sum(f.missing(v) for v in U); out = into = leaving = 0
        for v in U:
            for s in ProductFlow.letters:
                w = ProductFlow.go(v, s)
                if w not in U: leaving += 1
                if w not in U and w not in hole: out += 2 - f.value(v, s); into += 2 + f.value(v, s)
        joined = sum(map(touch, U)); through = sum(f.value(v, s) for v in U for s in ProductFlow.letters if ProductFlow.go(v, s) in hole)
        assert out - beta == 2*(leaving - joined) - len(U) + through and into + beta == 2*(leaving - joined) + len(U) - through
        assert out > beta and into > -beta
    while any(wrong.values()):
        v = min(x for x in wrong if wrong[x] > 0); came = {v: None}; queue = deque([v]); goal = None
        while goal is None:
            x = queue.popleft()                                              # by Lemma 51 the search cannot end without a goal
            for s in ProductFlow.letters:
                y = ProductFlow.go(x, s)
                if y in came or y in hole or f.value(x, s) >= 2: continue
                came[y] = (x, s); queue.append(y)
                if wrong.get(y, 0) < 0: goal = y; break
        wrong[v] -= 1; wrong[goal] += 1; y = goal
        while came[y]: x, s = came[y]; f.set(x, s, f.value(x, s) + 1); y = x; st['steps'] += 1
        st['paths'] += 1
    for v in {v for v, s in f.change}:
        assert f.missing(v) == 0 and all(abs(f.value(v, s)) <= 2 for s in ProductFlow.letters)
    assert all(f.value(v, s) == x for (v, s), x in fixed.items())
    st['holes'] += 1; st['largest'] = max(st['largest'], len(hole)); st['grown'] += hole != core


class Marks:                                                                 # shapes, lists and insertions of Section 16.10 in the group Z with d(v,w) = |v-w|
    def __init__(self, rng, forget=False):
        self.rng, self.forget, self.B, self.lists = rng, forget, {}, {}
        self.D, self.a, self.L, self.R, self.T, self.w, self.q, self.s = {}, {}, {0: 0}, {}, {}, {}, {}, {}
        self.conflicts = 0
    def gap(self, m, n):                                                     # the distance of two holes
        (g, i), (h, j) = m, n; x, y = self.B[i], self.B[j]; best, p, r = 1 << 60, 0, 0
        while p < len(x) and r < len(y):
            z = g + x[p] - h - y[r]; best = min(best, abs(z))
            if z < 0: p += 1
            else: r += 1
        return best
    def close(self, m, n, bound): return abs(m[0] - n[0]) <= self.D[m[1]] + self.D[n[1]] + bound and self.gap(m, n) <= bound
    def inner(self, m): return [(m[0] + g, i) for g, i in self.lists[m[1]]]
    def all(self, outer): return [x for m in outer for x in [m] + self.inner(m)]
    def configuration(self, n, half):                                        # a random marked configuration of stage n on [-half, half]
        if n == 0: return []
        outer, c = self.configuration(n - 1, half), -half + self.rng.randint(0, self.s[n])
        while c <= half:
            outer = self.insert(outer, (c, n)); c += self.rng.randint(self.s[n] + 1, 2*self.s[n] + 1)
        return outer
    def insert(self, outer, new):
        outer = [m for m in outer if not self.close(m, new, self.L[m[1]])] + [new]
        for j in range(new[1] - 1, 0, -1):
            while True:
                centers = sorted(g for g, i in self.all(outer) if i == j)     # all marks, because holes can lie in the gaps of other holes
                v = next((x + self.R[j] + 1 for x, y in zip(centers, centers[1:]) if y - x > 2*self.R[j] + 1), None)
                if v is None: break
                bad = [m for m in outer if m[1] >= j and self.close(m, (v, j), self.L[j])]
                self.conflicts += bool(bad)                                  # by (110) and (111) this does not happen
                if bad: return outer
                outer = [m for m in outer if m[1] >= j or not self.close(m, (v, j), self.L[m[1]])] + [(v, j)]
        return outer
    def design(self, n):
        rng, half = self.rng, 60 + 3*sum(self.q.values()) + 3*sum(self.s.values())
        everything = self.all(self.configuration(n - 1, half))
        A, found = {0} | {rng.randint(-5, 5) for _ in range(3)}, []
        for j in range(n - 1, 0, -1):
            lo, hi = min(A), max(A)
            near_by = [g for g, i in everything if i == j and lo - self.w[j] <= g <= hi + self.w[j] and any(abs(g - x) <= self.w[j] for x in A)]
            for g in set(near_by):
                hole = [g + x for x in self.B[j]]; A |= set(hole)
                A |= {rng.choice(hole) + rng.randint(-self.a[j], self.a[j]) for _ in range(3)}        # points that Lemma 50(b) may add
                found += [(g, j)] + self.inner((g, j))
        self.B[n], self.lists[n] = sorted(A), sorted(set(found)) if not self.forget else []
        smaller = sum(self.q[i] for i in range(1, n))
        self.D[n], self.a[n] = max(A) - min(A), rng.randint(1, 2)
        self.L[n] = max(self.L[n-1], 3, 2*self.a[n]); self.T[n] = self.L[n] + self.D[n]
        self.s[n] = 2*(self.D[n] + 2*sum(2*self.D[j] + self.L[j] + self.R[j] for j in range(1, n))) + self.L[n] + 2*self.R.get(n - 1, 0) + 10
        self.R[n] = max(self.s[n], self.T[n] + smaller + self.a[n] + self.D[n])
        self.w[n] = self.R[n] + self.T[n] + smaller; self.q[n] = self.w[n] + self.D[n] + self.a[n]
        if self.forget: return
        for j in range(1, n):                                                # (110)
            centers = sorted(g for g, i in self.lists[n] if i == j)
            for v in range(min(A) - self.T[j], max(A) + self.T[j] + 1):
                if any(abs(v - x) <= self.T[j] for x in A): assert any(abs(v - g) <= self.R[j] for g in centers)
    def check(self, outer, n, half):                                         # (M2) and (M3)
        marks = sorted(set(self.all(outer))); pairs = 0
        assert len(marks) == len(self.all(outer))
        inside = {(g + h, i, g, j) for g, j in marks for h, i in self.lists[j]}
        for x, m in enumerate(marks):
            for y in range(x + 1, len(marks)):
                o = marks[y]
                if o[0] - m[0] > 2*self.D[n] + self.L[n]: break
                small, large = (m, o) if m[1] <= o[1] else (o, m)
                assert small + large in inside or not self.close(small, large, self.L[small[1]])
                pairs += 1
        for j in range(1, n + 1):
            centers = sorted(g for g, i in marks if i == j)
            assert all(b - a <= 2*self.R[j] + 1 for a, b in zip(centers, centers[1:]))
            assert max(centers[0] + half, half - centers[-1]) <= 2*self.s[n] + 1 + self.D[n]         # near the ends of the interval there may be no marks
        return len(marks), pairs


def check_labels(k, order, d):
    c = k * order
    # Use integer multiples of x = 1/(dc) in Q/Z.
    mod = d * c
    families = [(-c, 2*c, 1), (-(c+1), 2*c+1, 0)]
    if d > 2:
        families.append((0, c, d-2))
    values = Counter()
    used = 0
    for first, repeats, weight in families:
        assert first + repeats*(c+1) == c*(1+repeats)
        values[first] += weight
        values[c+1] += repeats*weight
        used += (repeats+1)*weight
    values[c] = d - used
    actual = {level: w % mod for level, w in values.items()}
    desired = {c: 1, -c: 1, c+1: 0, -c-1: 0}
    if d > 2:
        desired[0] = d-2
    assert actual == desired  # also tests nonempty zero-valued fibers
    assert sum(actual.values()) % mod == d
    assert sum(a*w for a, w in actual.items()) % mod == 0
    assert Fr(order * d, mod).denominator == k


def part18():
    rng = random.Random(25122026)
    st = Counter()
    for _ in range(400): choosing_ends(rng, st)
    print(f'  Choosing ends: {st["trees"]} trees with {st["ends"]} ends, (81) and its converse, and the bases behind (84).')
    for _ in range(1500): cycle_weights(rng, st)
    print(f'  Two forests: {st["patterns"]} patterns with a weight different from 0 on 1500 graphs, {st["negative"]} negative weights.')
    ok = st['negative'] > 1000 and st['critical'] > 500
    for sites, cells in (([()], 0), ([(), (1,)], 7)):
        answer, size, used, total = torsion(sites, cells)
        print(f'  The group F_3 x Z/2: {used} of {total} equations with {size} unknowns. The constant 1 is no sum of differences, 2 is one, and for constant digits 1 is one: {answer}.')
        ok = ok and answer
    for _ in range(5000): zero_sums(rng)
    for _ in range(2000): divergence_as_differences(rng)
    count = sum(new_generator(rng) for _ in range(1500))
    print(f'  Free products: 5000 systems (101) with their cycles; a new free generator for {count} subgroups of Z * Z. Flows: (103) for 2000 flows.')
    ok = ok and count > 700
    for _ in range(60): repair(rng, st)
    print(f'  Repairs on F_2 x Z: {st["holes"]} holes with at most {st["largest"]} points, {st["paths"]} paths with {st["steps"]} edges.')
    ok = ok and st['paths'] > 100 and st['grown'] > 5
    holes = {((), 7), ((), 33)}; tube = {v for n in range(41) for v in ball(2, 0, ((), n))} - holes
    touch = lambda v: sum(ProductFlow.go(v, s) in holes for s in ProductFlow.letters)
    assert least(tube, lambda v: 4*touch(v), 2.8, 10)[0] >= 0                   # twice (105) for C = 1, the constants 1.9 and 0.5, and distance 26
    marks = pairs = 0
    for trial in range(100):
        M = Marks(rng)
        for n in (1, 2, 3): M.design(n)
        half = 3*M.s[3]; a, b = M.check(M.configuration(3, half), 3, half); marks += a; pairs += b
        assert not M.conflicts
    M = Marks(rng, forget=True)
    for n in (1, 2): M.design(n)
    M.configuration(2, 6*M.s[2])
    print(f'  Marks on three scales: {marks} marks and {pairs} pairs of marks that are close to each other. Without the lists there are {M.conflicts} conflicts.')
    ok = ok and M.conflicts > 0
    triples = 0
    for args in itertools.product(range(2, 65), range(1, 33), range(2, 34)):
        check_labels(*args)
        triples += 1
    print(f'  Section 16.11: fundamental-domain labels and total order for {triples} triples of k, subgroup order and index parameter.')
    return ok


def part19():
    def check_0():
        """Finite checks for Sections 2, 3 and 5. Run python -B check_compression.py."""
        from fractions import Fraction
        from itertools import combinations, permutations, product


        def star_checks():
            # All sign patterns on nine colors and every exceptional color in
            # every zero-median pattern.  A strict exception violates conservation.
            cases = 0
            for signs in product((-1, 0, 1), repeat=9):
                if sorted(signs)[4] != 0:
                    continue
                for c, value in enumerate(signs):
                    if not value:
                        continue
                    need = 2 if value > 0 else 3
                    first = [c] + [i for i, x in enumerate(signs)
                                   if i != c and x * value >= 0][:need - 1]
                    other = [i for i, x in enumerate(signs)
                             if i not in first and x * value <= 0][:5 - need]
                    assert len(set(first + other)) == 5
                    inc, out = (first, other) if value > 0 else (other, first)
                    assert len(inc) == 2 and len(out) == 3
                    assert sum(signs[i] for i in inc) > sum(signs[i] for i in out)
                    cases += 1
            print("Strict exceptions checked:", cases)

            choices = list(combinations(range(9), 5))
            for high, low in product(choices, repeat=2):
                assert len(set(low).difference(high[:2])) >= 3
            print("Minimal median candidate-set pairs checked:", len(choices)**2)


        def buffer_checks():
            # One edge enters the new vertex with a arrows from the previous
            # vertex and b back to it. Allow every possible ordering of its tags.
            tested = 0
            for color, a, b in product(range(9), range(3), range(4)):
                # The previous vertex also respects the budgets 3 out, 2 in.
                if b > 2:
                    continue
                rest = [c for c in range(9) if c != color]
                fresh_in = rest[:2-a]
                fresh_out = rest[2-a:5-a-b]
                for ins, outs in product(permutations(range(2)), permutations(range(3))):
                    incoming = [(color, j) for j in range(a)] + [(c, 0) for c in fresh_in]
                    outgoing = [(color, j) for j in range(b)] + [(c, 0) for c in fresh_out]
                    assert len(incoming) == len(set(incoming)) == len(ins)
                    assert len(outgoing) == len(set(outgoing)) == len(outs)
                    assert len(set(fresh_in + fresh_out)) == 5 - a - b
                    assert color not in fresh_in + fresh_out
                    tested += 1
            print("Boundary stars with tag permutations checked:", tested)


        def arithmetic_checks():
            for n in range(2, 65):
                for prior in range(-512, 1):
                    assert ((n + 1) * prior + 1) // n <= 0
                    assert (n * prior <= (n + 1) * prior) == (prior == 0)
                rho = Fraction(n, n + 1)
                weight = 1 - rho
                total = Fraction(0)
                for _ in range(128):
                    nxt = weight * rho
                    assert n * weight == (n + 1) * nxt
                    total += weight
                    weight = nxt
                assert total + rho**128 == 1
            assert ((1 + 1) * 0 + 1) // 1 == 1  # n=1 is genuinely different
            print("Integer estimates and 128 exact balance steps per n checked for n=2..64.")


        def run_local_checks():
            if not __debug__:
                raise RuntimeError("Run without -O to enable assertions.")
            star_checks()
            buffer_checks()
            arithmetic_checks()
            print("PASS. Finite tests only. These do not prove the infinite arguments.")
        run_local_checks()
    check_0()
    def check_1():
        """Finite checks for DISTANCES.md, using only the standard library."""
        from fractions import Fraction
        from itertools import product

        if not __debug__:
            raise RuntimeError("Run with assertions enabled.")


        def check_weights():
            count = 0
            for n in range(2, 10):
                for multiplicities in [(1,n-1)] + ([(1,n-2,1)] if n>=3 else []):
                    bound = 1-Fraction(multiplicities[1], n*(n+1))
                    assert 0 < bound < 1
                    level = [(0,Fraction(1))]
                    for _ in range(8):
                        next_level = []
                        for label, mass in level:
                            subtotal = 0
                            for m, child in zip(multiplicities, (max(0,label-1),label+1,label)):
                                b = n + int(child > 0)
                                weight = mass*m/b
                                assert weight*b == mass*m
                                subtotal += weight
                                next_level.append((child, weight))
                                count += 1
                            assert subtotal <= mass*bound
                        level = next_level
            return f"Weight balance and contraction: {count} pairs, n=2..9, depths 1..8."


        def check_profiles():
            count = 0
            for steps in product((-1, 0, 1), repeat=11):
                values = [0]
                for step in steps:
                    if values[-1]+step < 0:
                        break
                    values.append(values[-1]+step)
                else:
                    count += 1
                    labels = [a + (j-a) % 2 for j, a in enumerate(values)]
                    assert all(abs(a-b) == 1 for a, b in zip(labels, labels[1:]))
                    assert all(a <= b <= a+1 for a,b in zip(values,labels))
            return f"Parity and path inequalities: all {count} nonnegative 11-step profiles."


        def check_branches():
            labels = {"": 0}
            for h in range(8):
                for w in tuple(labels):
                    if len(w) == h:
                        labels[w+"0"] = max(0, labels[w]-1)
                        labels[w+"1"] = labels[w]+1
            count = 0
            for u, a in labels.items():
                for v, b in labels.items():
                    if b != 0:
                        continue
                    common = 0
                    for x, y in zip(u, v):
                        if x != y:
                            break
                        common += 1
                    assert len(u)+len(v)-2*common >= a
                    count += 1
                state = a
                for _ in range(a):
                    state = max(0, state-1)
                assert state == 0
            return f"Distance to zero labels: {count} vertex/exit pairs in depth-8 type tree."


        def check_bits():
            count = 0
            for K in (0, 1, 3, 10, 100):
                C = K+2
                B = C+1
                for bits in product((0,1), repeat=9):
                    count += 1
                    for t, bit in enumerate(reversed(bits)):
                        pos = 2*B*len(bits)-(2*t+1)*B
                        idx, phase = divmod(pos, 2*B)
                        a = bits[idx]*min(phase, 2*B-phase)
                        assert (a+1 > C) == (a+C > C) == bool(bit)
            return f"Reverse midpoint decoding: {count} strings with K in 0,1,3,10,100."


        def run_local_checks():
            results = [f() for f in (check_weights, check_profiles, check_branches, check_bits)]
            results.append("All finite checks passed. Infinite games and Borel selection are not tested.")
            report = "\n".join(results)+"\n"
            print(report, end="")
        run_local_checks()
    check_1()
    return True

def part20():
    def check_0():
        """Small deterministic checks for Open comparison beyond polynomial growth.
        Run with Python 3.9+ and no third-party packages. These tests are illustrative.
        """
        from itertools import combinations, permutations, product

        X = frozenset(range(3))
        S3 = tuple(permutations(sorted(X)))
        report = []


        def subsets(items):
            for size in range(1, len(items) + 1):
                yield from map(frozenset, combinations(sorted(items), size))


        def mul(g, h):
            return tuple(g[i] for i in h)


        def inv(g):
            return tuple(g.index(i) for i in range(len(g)))


        def greedy():
            """Enumerate source, neighborhood, compact target and move sets.
            Discrete topology. For each active point test the loss injection, even
            in runs where the initial inequality fails. No assumption of freeness.
            """
            labels = (
                {g: 0 for g in S3},
                {g: g[0] for g in S3},
                {g: sum(g[i] > g[j] for i, j in combinations(X, 2)) % 2 for g in S3},
                {g: g for g in S3},
            )
            runs = strict = merged = 0
            for moves, label in product(subsets(S3), labels):
                order = sorted(moves)
                differences = {mul(inv(g), h) for g in moves for h in moves
                               if label[g] == label[h]}
                sources = {x: {a[x] for a in differences} for x in X}
                pairs = {x: {(label[b], b[x]) for b in moves} for x in X}
                for U in subsets(X):
                    for P, C in product(subsets(U), subsets(X)):
                        runs += 1
                        R, neighborhood = set(P), set(U)
                        targets = {t: set(C) for t in label.values()}
                        used, covered = set(), set()

                        def counts(x):
                            return (sources[x] & neighborhood,
                                    {(t, y) for t, y in pairs[x] if y in targets[t]})

                        before = {x: counts(x) for x in P}
                        valid = all(len(a) < len(b) for a, b in before.values())
                        if valid:
                            strict += 1
                            merged += any(len(b) < sum(g[x] in C for g in moves)
                                          for x, (a, b) in before.items())
                        for d in order:
                            t = label[d]
                            preimage = {x for x in X if d[x] in targets[t]}
                            piece = R & preimage
                            images = {(t, d[x]) for x in piece}
                            assert piece <= U and all(y in C for _, y in images)
                            assert not used & images
                            used.update(images)
                            covered.update(piece)
                            R.difference_update(piece)
                            targets[t].difference_update({d[x] for x in neighborhood})
                            neighborhood.difference_update(preimage)
                            assert R <= neighborhood
                            for x in P:
                                a, b = before[x]
                                left, right = counts(x)
                                lost = {d.index(y) for tag, y in b - right if tag == t}
                                assert len(lost) == len(b - right) and lost <= a - left
                                assert not valid or len(left) < len(right)
                                before[x] = left, right
                        assert not valid or (not R and covered == P)
            assert 0 < merged < strict < runs
            report.append(f"S3 point counting passed for {runs} cases with {strict} "
                          f"strict covers, including {merged} with duplicate labeled destinations.")


        def shifts():
            # Finite noncommutative row-cover identity. This does not model towers.
            count = 0
            for g, r, q1, q2 in product(S3, repeat=4):
                destinations = set()
                for q, block in ((q1, S3[:2]), (q2, S3[2:])):
                    B = {mul(inv(q), z) for z in block}
                    a = mul(mul(inv(q), r), inv(g))
                    assert inv(a) == mul(mul(g, inv(r)), q)
                    destinations.update(mul(inv(a), z) for z in B)
                assert destinations == set(S3)
                count += 1
            report.append(f"Common right shifts preserved all {count} two-piece S3 row covers.")

            # Use a finite cycle with strictly more positions than forbidden shifts.
            count = 0
            for n in (9, 11):
                for S, T in product(combinations(range(n), 2), repeat=2):
                    for row in combinations(range(n), 2):
                        if len(S) * len(T) * len(row) >= n:
                            continue
                        bad = {(s - t - h) % n for s, t, h in product(S, T, row)}
                        r = min(set(range(n)) - bad)
                        assert all((t + h + r) % n not in S for t, h in product(T, row))
                        count += 1
            assert count > 0
            report.append(f"One common shift separated both lamp supports in {count} cyclic tests.")


        def sumsets():
            # Scale by a common denominator to compute in integers without rounding.
            # s acts by 1/2, 1 or 2, so d=2, r=1, a=5 in Section 14.9.
            count = 0
            for c, length, numerator in product((0, -9, 1, 7), range(1, 25), (1, 2, 4)):
                B = {c * i for i in range(-length, length + 1)}
                differences = {numerator * y - 2 * x for x, y in product(B, repeat=2)}
                total = {2 * i * c + z for i, z in product(range(length), differences)}
                assert len(total) <= 2 * (2 * 5 + 5) * len(B)
                count += 1
            report.append(f"Dyadic sumset bound passed for {count} choices of c, length and scale.")


        def examples():
            def mm(a, b):
                x, y, z, w = a
                r, s, t, u = b
                return x*r + y*t, x*s + y*u, z*r + w*t, z*s + w*u

            identity = (1, 0, 0, 1)
            generators = ((1, 2, 0, 1), (1, -2, 0, 1), (1, 0, 2, 1), (1, 0, -2, 1))
            frontier = [(identity, -1)]
            seen = {identity}
            for k in range(1, 8):
                frontier = [(mm(m, g), i) for m, last in frontier
                            for i, g in enumerate(generators) if (i ^ 1) != last]
                assert len(frontier) == 4 * 3 ** (k - 1)
                for matrix, last in frontier:
                    a, b, c, d = matrix
                    assert a*d - b*c == 1 and matrix not in seen
                    seen.add(matrix)
            report.append(f"All {len(seen)-1} nonempty reduced matrix words through length 7 "
                          "were distinct, nonidentity and of determinant one.")
            sums = {0}
            for k in range(1, 15):
                sums = {x + digit * 2**(k-1) for x in sums for digit in (0, 1)}
                assert sums == set(range(2**k))
            report.append("All binary lamp products distinguished by first coordinate at each length 1 to 14.")


        def run_local_checks():
            if not __debug__:
                raise RuntimeError("Run without -O so Python checks all assertions.")
            greedy()
            shifts()
            sumsets()
            examples()
            report.append("Finite checks only. No general comparison theorem is certified by these tests.")
            output = "\n".join(report) + "\n"
            print(output, end="")
        run_local_checks()
    check_0()
    return True

def part21():
    """Test bounded flow updates, local decoding and k-layer identities."""
    def fill(N, C, target):
        assert -N*C <= target <= N*C
        left = target + N*C
        return tuple(-C + min(2*C, max(0, left - i*2*C)) for i in range(N))

    vectors = codes = layers = 0
    for N in range(1, 22):
        for C in range(1, 8):
            last = (-C,) * N
            for target in range(-C*N, C*N+1):
                v = fill(N, C, target)
                assert sum(v) == target
                assert all(-C <= a <= b <= C for a,b in zip(last,v))
                last = v
                vectors += 1
    # Finite trees with all boundary inputs specified. This tests convergence
    # only at finite depth. The infinite construction uses coordinatewise limits.
    rng = random.Random(2700)
    for _ in range(160):
        C = rng.randint(1, 6)
        residual = [rng.randint(-2*C,2*C) for i in range(127)]
        boundary = [rng.randint(-C,C) for i in range(128)]
        flow = [(-C,)*4]*127
        for t in range(8):
            vals = [v[0] for v in flow] + boundary
            new = [fill(4,C,r + vals[2*i+1]+vals[2*i+2]) for i,r in enumerate(residual)]
            assert all(a<=b for x,y in zip(flow,new) for a,b in zip(x,y))
            if t==7:
                assert flow == new
                for i,v in enumerate(new):
                    assert sum(v)-vals[2*i+1]-vals[2*i+2] == residual[i]
            flow = new
        width = (2*C).bit_length()
        for v in flow:
            old = ''.join(rng.choices('01',k=21))
            bits = ''.join(format(a+C, f'0{width}b') for a in v)+old
            back = tuple(int(bits[j:j+width],2)-C for j in range(0,4*width,width))
            assert v == back and bits[4*width:] == old
            codes += 1
    for k in range(1, 65):
        for h in range(1, 20):
            q = 2*h+4
            m = q+2*h+4
            for p in (q,q+1):
                assert 2 <= p-h and p+h+1 <= m-h
                for j in (0,1):
                    assert sorted((i+j)%k for i in range(k)) == list(range(k))
                entries = [rng.choice((-1,0,1)) for i in range(k)]
                assert sum(p-entries[i]+entries[(i-1)%k] for i in range(k)) == k*p
                layers += 1
            assert k*(q+1)-k*q == k
    print(f'  {vectors} monotone output vectors, 160 truncated trees, {codes} local codes and {layers} layer tests.')
    return True


def part22():
    from itertools import combinations, permutations, product
    from math import comb, gcd, prod
    # The nine-color star. The values of the two cutoff rows may differ.
    n = 2
    colors = range(9)
    rows = [(p,m) for p in [None,*colors] for m in [None,*colors] if p is None or p != m]
    def row(p,m):
        return tuple(int(i == p)-int(i == m) for i in colors)
    def witness(a,b):
        # Maximize inward score by choosing the best remaining three outgoing colors.
        for ins in combinations(colors,n):
            out = sorted(b[i] for i in colors if i not in ins)[:n+1]
            if sum(a[i] for i in ins)-sum(out)>1:
                return True
        return False
    for p,m in rows:
        for u,v in rows:
            assert witness(row(p,m),row(u,v)) == (p is not None and v is not None and p != v)
    zero = row(None,None)
    for bad in [(1,1),(2,0)]:
        assert witness(bad+zero[2:],zero)
        assert witness(zero,tuple(-x for x in bad)+zero[2:])
    # All short length records, including paths that return to empty type.
    for k in range(1,9):
        count = 0
        for steps in product((-1,1),repeat=2*k):
            level = 0
            for step in steps:
                level += step
                if level < 0:
                    break
            else:
                count += (level==0)
        assert count*(k+1)==comb(2*k,k)
    # For an integral matrix with first column (h,k), complete to determinant
    # one and force prescribed source sites onto the union of sublattices.
    ms = (4,3,5)
    sites = ((-2,1),(1,-1),(3,4))
    M = prod(ms)
    matrices = 0
    for h,k in product(range(1,41),repeat=2):
        if gcd(h,k)!=1:
            continue
        b = (-pow(k,-1,h)) % h if h>1 else 0
        d = (k*b+1)//h
        assert h*d-k*b==1 and 1<=d<=k
        inv = lambda x,y: (d*x-b*y,h*y-k*x)
        def crt(axis):
            return sum(-inv(*v)[axis]*(M//m)*pow(M//m,-1,m) for m,v in zip(ms,sites)) % M
        x,y = crt(0),crt(1)
        a,c = -h*x-b*y,-k*x-d*y
        for m,(i,j) in zip(ms,sites):
            r,s = inv(i-a,j-c)
            assert r%m==s%m==0 and (h*r+b*s+a,k*r+d*s+c)==(i,j)
        matrices += 1
    assert matrices > 40**2//4
    # Check the switch on every cycle through the extremes, with a third
    # class allowed, and in both orders. The permutation takes 0 to top.
    cases = 0
    for size in range(2,8):
        t = size-1
        for tail in permutations(range(t)):
            p = (t,)+tail
            for middle in product((0,1,2),repeat=size-2):
                role = (0,)+middle+(1,)
                for start,direction in ((0,p),(t,tuple(p.index(i) for i in range(size)))):
                    pos = direction[start]
                    assert role[pos] == 1-role[start]
                    while role[pos] == 1-role[start]:
                        pos = direction[pos]
                    assert role[pos] in (2,role[start])
                    cases += 1
    # Rule at k reads floor(k/2) recent bits. Its memory grows with k.
    # Check induced permutations and independence from earlier blocks.
    blocks = [(0,1),(1,2),(2,4),(4,8),(8,16)]
    lookups = 0
    for (r,s),(s2,t) in zip(blocks,blocks[1:]):
        assert s==s2
        known = {}
        for x in range(1<<t):
            def field(lo,hi):
                return (x>>lo) % (1<<(hi-lo))
            y = tuple(field(k,k+1) ^ (field(k-k//2,k).bit_count()%2) for k in range(s,t))
            key = (field(r,s),field(s,t))
            assert known.setdefault(key,y)==y
            lookups += 1
        for last in range(1<<(s-r)):
            assert len({known[last,current] for current in range(1<<(t-s))})==1<<(t-s)
    print(f'  {len(rows)**2} cutoff pairs, 8 path counts, {matrices} matrices, {cases} switches and {lookups} block evaluations.')
    return True


def part23():
    """Latest arrivals, finite pasts and removal of loops."""
    from itertools import combinations, combinations_with_replacement, product

    # Rotate the slots so the launch at zero takes n loops before leaving.
    # Vertices never decrease, so no start beyond top can contribute.
    ranks = trees = orders = stars = 0
    for n in range(2, 7):
        def step(v, i):
            return divmod((n+1)*v + (i+1) % (n+1), n)
        top = step(511, n-1)[0]
        visits = [dict() for _ in range(top+1)]
        for v in range(top+1):
            i, age = n, 0
            while v <= top:
                assert i not in visits[v]
                visits[v][i] = age
                v, i = step(v, i)
                age += 1
        rank = [max(row.values()) for row in visits]
        for v in range(512):
            w, j = step(v, max(visits[v], key=visits[v].get))
            assert rank[w] >= visits[w][j] == rank[v]+1
            ranks += 1
        assert rank[0] == n and rank[step(0, n)[0]] <= rank[0]  # earliest fails

    # Increasing labels, children in label order. Count past sizes directly
    # from root paths. Vertex -1 denotes the external parent.
    jumps = set()
    for size in range(1, 7):
        nodes = range(size)
        for tails in product(*(range(v) for v in range(1, size))):
            parent = (-1,) + tails
            paths = [{0}]
            for v in range(1, size):
                paths.append({v} | paths[parent[v]])
            past = [sum(v in path for path in paths) for v in nodes]
            children = [[u for u in nodes if parent[u] == v] for v in nodes]
            def distance(a, b):
                return len(paths[a] ^ paths[b])
            for k in range(2, 7):
                suffix, blocks = {}, []
                for v in reversed(nodes):
                    row = [x for u in children[v] for x in suffix[u]] + [v]
                    cut = len(row) - len(row) % k
                    blocks.extend(row[i:i+k] for i in range(0, cut, k))
                    suffix[v] = row[cut:]
                    assert len(suffix[v]) == past[v] % k
                    assert all(parent[x] in suffix[v][i+1:] for i, x in enumerate(suffix[v][:-1]))
                assert sorted(sum(blocks, suffix[0])) == list(nodes)
                for block in blocks:
                    assert len(block) == k and all(distance(a,b) <= 2*(k-1) for a,b in combinations(block,2))
                    if k == 2:
                        a, b = block
                        assert past[a] % 2 and (parent[a] == b or parent[a] == parent[b])
                        assert past[b] % 2 == (parent[a] != b)
            parity = tuple((len(path)-1) % 2 for path in paths) + (1,)
            for color in product(range(3), repeat=size+1):
                if any(color[v] == color[parent[v]] for v in nodes):
                    continue
                lists = {}
                for v in reversed(nodes):
                    row = [x for u in children[v] for x in lists[u]]
                    p = color[parent[v]]
                    lists[v] = [v]+row if color[v] < p else row+[v]
                    assert distance(v, lists[v][0]) <= 2-p and distance(v, lists[v][-1]) <= p
                order = lists[0]
                assert sorted(order) == list(nodes)
                jumps.update(distance(a,b) for a,b in zip(order, order[1:]))
                if color == parity:
                    assert all(distance(a,b) <= 3 for a,b in zip(order, order[1:]))
                    assert all(distance(a,b) <= 5 for a,b in zip(order, order[2:]))
                orders += 1
            trees += 1
    assert (trees, orders) == (154, 25698) and jumps == {1,2,3,4}  # bound three would fail

    # Three-vertex stars at n=2. Label each exterior target by 3 plus
    # its original source. Moving it between leaves would cost three.
    def valid(before, after):
        return (sorted(sum(before, [])) == sorted(sum(after, []))
                and all(len(row) == 3 and v not in row for v, row in enumerate(after))
                and 4 not in after[2] and 5 not in after[1])
    for rows in product(combinations_with_replacement(range(4), 3), repeat=3):
        if any(sum(r.count(v) for r in rows) > 2 for v in range(3)):
            continue
        if any(v not in rows[0] and 0 not in rows[v] for v in (1,2)):
            continue
        old = [[x if x < 3 else 3+v for x in row] for v,row in enumerate(rows)]
        data = [row.copy() for row in old]
        def swap(v, w, target):
            i, j = data[v].index(v), data[w].index(target)
            data[v][i], data[w][j] = target, v
        while 1 in data[1] and 2 in data[2]:
            swap(1, 2, 2)
        for v, w in ((1,0), (2,0), (0,1)):
            while v in data[v]:
                swap(v, w, next(t for t in data[w] if t != v))
        assert valid(old, data)
        stars += 1
    sample = [[1,2,3], [0,4,4], [0,5,5]]
    assert stars == 313
    assert valid(sample, sample) and not valid(sample, [sample[0], sample[2], sample[1]])
    print(f'  {ranks} rank comparisons, {trees} finite pasts, {orders} orders and {stars} stars.')
    return True


def part24():
    """Opposite crossings and score increases at a single vertex."""
    from itertools import combinations_with_replacement, product
    from math import comb

    pairs = layouts = expected = 0
    for radius in (2, 3):
        # A record is (jump length, one-based crossing position).
        steps = [(d,i) for d in range(1, radius+1) for i in range(1, d+1)]
        for (d,i), (e,j) in product(steps, repeat=2):
            after_swap = (i-1+e-j, j-1+d-i)
            blocked = max(after_swap) > radius
            assert blocked == (d == e == 3 and {i,j} == {1,3})
            pairs += 1

    def score(n, last, middle, first):
        if last:
            return 4 if n == 2 else 5
        if middle >= 2:
            return 3 if n == 2 else 4
        if middle:
            return 3 if n > 2 and first else 2
        return int(first > 0)

    # No positive last output. Each incoming M consumes one opposed slot.
    # Distribute the continuing middle steps over all remaining outputs.
    # If L arrives the center must start too. By symmetry use slot zero,
    # taking a first step with two remaining (the minimal extra score).
    records = [r for r in product(range(2), range(3), range(2)) if any(r)]
    stalled = set()
    for n in range(2, 7):
        for incoming in combinations_with_replacement(records, n):
            last, middle, first = map(sum, zip(*incoming))
            if last > 1:
                continue
            level = min(score(n, *r) for r in incoming)
            slots = n+1-middle
            if level >= 2:
                assert slots <= 2
            if slots < 1:
                continue
            if n > 2 and level >= 2:
                assert level <= 3 and last+middle+first >= (n-1)*(level-1)+1
            expected += comb(middle+first+slots-1, slots-1)
            for allocation in combinations_with_replacement(range(slots), middle+first):
                output = [(allocation.count(i), int(i == 0 and last)) for i in range(slots)]
                assert sum(m+f for m,f in output) == last+middle+first
                best = max(score(n, 0, m, f) for m,f in output)
                if best <= level:
                    assert n == 2 and best == level and last and any(not l and m for l,m,f in incoming)
                    stalled.add(level)
                layouts += 1
    assert pairs == 45 and layouts == expected and stalled == {2, 3}
    # With n=3, L, M, M would tie at level two if the start were dropped.
    assert score(3,0,1,0) == 2 < score(3,0,1,1)

    # Possible binary root scores under strict increase over the smaller
    # input. Two inputs of score four would give two arrivals at the center.
    def levels(allow_exception):
        possible = set(range(1, 5))
        rules = {(a,b,c) for a,b,c in product(possible, repeat=3) if a <= b and a < 4
                 and (c > a or (allow_exception and b == 4 and c == a >= 2))}
        assert len(rules) == (22 if allow_exception else 20)
        for _ in range(4):
            possible = {c for a,b,c in rules if a in possible and b in possible}
            yield possible
    assert list(levels(False)) == [{2,3,4}, {3,4}, {4}, set()]
    assert list(levels(True))[-1] == {2,3,4}
    print(f'  {pairs} crossing pairs, {layouts} local score layouts and four binary levels with and without exceptions.')
    return True


MATCHING_CHECKS = Path(__file__).resolve().parent / 'checks'


def part25():
    checks = runpy.run_path(str(MATCHING_CHECKS / 'check_matchings.py'))
    checks['main']()
    return True


def part26():
    checks = runpy.run_path(str(MATCHING_CHECKS / 'check_unified.py'))
    checks['check_incidence']()
    checks['check_trees']()
    return True


def part27():
    checks = runpy.run_path(str(MATCHING_CHECKS / 'check_minimal.py'))
    checks['main']()
    return True


def part28():
    checks = runpy.run_path(str(MATCHING_CHECKS / 'check_modular.py'))
    checks['check_charges']()
    checks['check_words']()
    checks['check_slots']()
    checks['check_clock']()
    checks['check_transport']()
    checks['check_injections']()
    return True


def part29():
    checks = runpy.run_path(str(MATCHING_CHECKS / 'check_delay.py'))
    checks['check_controls']()
    checks['check_games']()
    checks['check_monotonicity']()
    checks['check_recurrences']()
    checks['check_boundaries']()
    checks['check_repairs']()
    checks['check_charges_and_colors']()
    checks['check_cycle']()
    checks['check_eventual']()
    return True


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    results = []
    for title, part in (('1. Removal step on random covers', part1), ('2. Removal step on the rational projective line', part2),
                        ('3. Rotation groups for Theorem D', part3),
                        ('4. Expansion of rational rotations, inequality (11)', part4), ('5. Rational ends', part5),
                        ('6. The rotations of Lemma 11', part6), ('7. The graph of Theorem M', part7),
                        ('8. Graphs that are not bipartite', part8), ('9. Theorem D(c) and statement (57)', part9),
                        ('10. The number of pieces', part10), ('11. Proposition J', part11), ('12. Compact spaces', part12),
                        ('13. Four-dimensional balls', part13), ('14. Three-dimensional balls, revision 21', part14),
                        ('15. Three-dimensional balls, three pieces per copy', part15),
                        ('16. Borel doubling', part16), ('17. Open comparison', part17),
                        ('18. Periods', part18),
                        ('19. Finite compression', part19),
                        ('20. Comparison beyond polynomial growth', part20),
                        ('21. The common minimal models', part21),
                        ('22. Compression, comparison and prefix rules', part22),
                        ('23. Finite pasts and star swaps', part23),
                        ('24. Crossing exchanges and local scores', part24),
                        ('25. Regular forests and Borel obstructions', part25),
                        ('26. Clopen choices and cubic forests', part26),
                        ('27. Integer edge games and minimal forests', part27),
                        ('28. Invariant charges and clopen divisibility', part28),
                        ('29. Delayed Borel copy counts', part29)):
        print(title, flush=True); results.append(part())
    print('ALL CHECKS PASSED' if all(results) else 'A CHECK FAILED'); sys.exit(0 if all(results) else 1)
