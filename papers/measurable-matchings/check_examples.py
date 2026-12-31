"""Finite checks for the paper on measurable perfect matchings.
Run python check_examples.py with assertions enabled. Standard library only.

1. Components after periodic deletions, finite rotations, alternating paths,
   tails, heads, families and clusters. The estimates for two sides, equality
   sets, factor-critical components and regular graphs.
2. Cut sizes and Laplacian energy in finite regular graphs. Neighborhoods of
   exceptional sets in graphs without a uniform degree assumption.
3. Distance layers in the spectral estimate, the improved threshold identities
   and a complete enumeration of the labeled five-vertex cubic obstructions.

4. Two-time families and odd components for Lemma 6, and the parity rule
   on finite subtrees for Proposition 13.

The tests use finite examples. They do not establish the infinite statements.
"""
from collections import Counter
from fractions import Fraction as Fr
from math import gcd
import itertools
import random
import sys


def bits(x):
    return bin(x).count('1')


FAR = 10**9
def alternating(adj, mate, starts, allowed, limit):
    """The smallest lengths e(v) and o(v) of even and odd alternating paths from the starts inside `allowed`. All paths up to
    the length `limit` are listed, so the values are exact."""
    even, odd, seen, stack = {}, {}, set(), []
    for s in starts:
        even[s] = 0; stack.append((s, 1 << s, 0))
    while stack:
        u, used, length = stack.pop()
        if (u, used) in seen or length + 1 > limit: continue
        seen.add((u, used))
        for v in adj[u]:
            if used >> v & 1 or v not in allowed or mate.get(u) == v: continue
            if length + 1 < odd.get(v, FAR): odd[v] = length + 1
            w = mate.get(v)
            if w is None or w not in allowed or used >> w & 1 or length + 2 > limit: continue
            if length + 2 < even.get(w, FAR): even[w] = length + 2
            stack.append((w, used | 1 << v | 1 << w, length + 2))
    return even, odd


def family_of(adj, mate, y, inside, bound):                                  # the family of the tail y, as a largest set
    F = set(inside) - {y}
    while True:
        e, o = alternating(adj, mate, [y], F | {y}, bound)
        G = {v for v in F if e.get(v, FAR) + o.get(v, FAR) <= bound}
        if G == F: return F
        F = G


def tails_heads_double(e, o, k):
    E = {v for v, l in e.items() if l <= 2*k}
    O = {v for v, l in o.items() if l <= 2*k - 1}
    return E - O, O - E, E & O


def matched_graph(rng, pairs, extra, free):                                  # 2*pairs matched vertices, then the unmatched ones
    n = 2*pairs + free
    adj, mate = {v: set() for v in range(n)}, {}
    for a in range(0, 2*pairs, 2):
        mate[a], mate[a + 1] = a + 1, a
        adj[a].add(a + 1); adj[a + 1].add(a)
    for _ in range(extra):
        a, b = rng.sample(range(n), 2)
        adj[a].add(b); adj[b].add(a)
    return adj, mate, list(range(2*pairs, n))


def stem_graph(rng):                                                         # two unmatched vertices with a long stem and a long odd cycle
    adj, mate = {}, {}
    def new():
        v = len(adj); adj[v] = set(); return v
    def join(a, b): adj[a].add(b); adj[b].add(a)
    def chain(last, pairs):
        out = []
        for _ in range(pairs):
            h, t = new(), new()
            mate[h], mate[t] = t, h
            join(last, h); join(h, t); out += [h, t]; last = t
        return out
    y, z = new(), new(); U = [y, z]
    x = chain(y, rng.randint(4, 8))[-1]
    near = [x]
    if rng.random() < .7:
        short = chain(x, rng.randint(1, 2)); join(short[-1], x); near += short
    cycle = chain(z, rng.randint(4, 8)); join(cycle[-1], z)
    if rng.random() < .3:
        U.append(new()); more = chain(U[-1], rng.randint(1, 3)); join(more[-1], U[-1])
    for _ in range(rng.randint(1, 3)):
        join(rng.choice(near), rng.choice((cycle[0], cycle[1], cycle[2], cycle[-3], cycle[-1])))
    for _ in range(rng.choice((0, 0, 1, 2, 3))):
        a, b = rng.sample(range(len(adj)), 2); join(a, b)
    return adj, mate, U


def one_root(rng, st):
    adj, mate, (x,) = matched_graph(rng, rng.randint(3, 7), rng.randint(6, 18), 1)
    V = set(adj); K = len(V)
    e, o = alternating(adj, mate, [x], V, 2*K)
    for v in V - {x}:
        assert e.get(mate[v], FAR) == (o[v] + 1 if v in o else FAR)                              # (4)
    families, moments = {}, {}
    for k in range(K + 1):
        T, H, B = tails_heads_double(e, o, k)
        assert len(T) == len(H) + 1 and {mate[v] for v in H} == T - {x} and {mate[v] for v in B} == B   # (5)
        O1 = {v for v, l in o.items() if l <= 2*k + 1}
        assert all(y in O1 or z in O1 for y in T for z in adj[y] & T)                            # (6)
        F = families[k] = {y: family_of(adj, mate, y, V, 2*k + 1 - e[y]) for y in T}
        assert all(F[y] <= B and {mate[v] for v in F[y]} == F[y] for y in T)                     # Lemma 5(a)
        late = [y for y in T if y not in O1]
        assert all(adj[y] & B <= F[y] for y in late)                                             # Lemma 5(b)
        assert sum(len(F[y]) for y in late) == len(set().union(*(F[y] for y in late)))           # Lemma 5(c)
        for y in T:
            if any(adj[v] & (B - F[y]) for v in F[y]):
                moments.setdefault(y, []).append((k, len(F[y]), y not in O1))
        st['families'] += sum(1 for y in late if F[y]); st['largest'] = max([st['largest']] + [len(F[y]) for y in late])
    for y, l in moments.items():
        for k, q, _ in l:
            if k + q <= K:
                assert o.get(y, FAR) <= 2*(k + q) - 1 or len(families[k + q][y]) > q             # Lemma 5(d)
                st['moments'] += 1
            assert sum(1 for _, p, tail in l if p == q and tail) <= q                            # fixed-size growth count


def many_roots(rng, st, s=6):
    adj, mate, U = stem_graph(rng) if rng.random() < .5 else \
        matched_graph(rng, rng.randint(4, 8), rng.randint(7, 18), rng.randint(2, 4))
    V = set(adj); d = max(len(a) for a in adj.values())
    e, o = alternating(adj, mate, U, V, len(V))
    shortest = min((o[u] for u in U if u in o), default=FAR)                                     # shortest augmenting path
    for ell in (1, 2, 3):
        tau = 2*ell + 1
        for n in range(len(V)//2 + 1):
            if shortest <= 2*(n + tau) - 1: break
            st['searches'] += 1
            T, H, B = tails_heads_double(e, o, n); X = T | H | B
            X1 = set().union(*tails_heads_double(e, o, n + 1))
            later = tails_heads_double(e, o, n + tau)[2]
            S = {v for v in T if o.get(v, FAR) > 2*(n + tau) - 1}
            assert set(U) <= S and len(T) == len(H) + len(U) and T - S <= later - B              # (8), (9), (14)
            for x in S:                                                                          # (10)
                far = alternating(adj, mate, [x], V, 4*ell + 3)[1]
                for z in S - {x}:
                    assert far.get(z, FAR) >= 4*ell + 3
                    st['sharp'] += far.get(z, FAR) == 4*ell + 3
            C, E = [{x: {x} for x in S}], []                                                     # the clusters
            for k in range(ell + 1):
                E.append({x: set(alternating(adj, mate, [x], C[k][x], 2*k)[0]) for x in S})
                taken, claims = set().union(*C[k].values()), {}
                for x in sorted(S):
                    for w in E[k][x]:
                        for v in adj[w] & B - taken:
                            claims.setdefault(min(v, mate[v]), set()).add(x)
                nxt = {x: set(c) for x, c in C[k].items()}
                for v, xs in sorted(claims.items()):
                    nxt[rng.choice(sorted(xs))] |= {v, mate[v]}
                C.append(nxt)
            dist = {x: alternating(adj, mate, [x], C[ell][x], 2*len(C[ell][x])) for x in S}
            part = [{x: tails_heads_double(*dist[x], k) for x in S} for k in range(ell + 1)]
            for k in range(ell + 1):
                for x in S:
                    t, h, b = part[k][x]
                    assert t | h | b == C[k][x] and t | b == E[k][x] and len(t) == len(h) + 1    # (11), (13)
                owner = {v: x for x in S for v in E[k][x]}
                assert all(owner.get(w, x) == x for v, x in owner.items() for w in adj[v])       # (12)
            for k in range(ell):
                tails = {y: x for x in sorted(S) for y in sorted(part[k][x][0])}
                heads = {v for x in S for v in part[k][x][1]}
                double = {v for x in S for v in part[k][x][2]}
                more = {v for x in S for v in part[k + 1][x][2]} - double
                N = (X1 - X) | (T - S) | {v for x in S for v in C[k + 1][x] - C[k][x]}
                A = H | heads
                assert all(adj[w] - C[k][x] <= A | N for x in S for w in E[k][x])                # (15)
                good = large = growing = 0
                used = set()
                for y, x in tails.items():
                    late = dist[x][1].get(y, FAR) > 2*k + 1
                    F = family_of(adj, mate, y, C[ell][x], 2*k + 1 - dist[x][0][y]) if late else set()
                    small = len(F) <= s
                    Ky = {y} | (F if small else set())
                    assert len(Ky) % 2 == 1 and F <= part[k][x][2] and not Ky & (used | A)
                    used |= Ky
                    grows = small and any(adj[w] & (part[k][x][2] - F) for w in F)
                    large += not small; growing += grows
                    out = {v for w in Ky for v in adj[w]} - Ky - A
                    if not out:                                                                  # good: Ky is a component of G - A
                        good += 1
                        comp, todo = {y}, [y]
                        while todo:
                            fresh = adj[todo.pop()] - A - comp
                            comp |= fresh; todo += fresh
                        assert comp == Ky
                    else:                                                                        # bad: one of the cases of the proof
                        st['bad'] += 1
                        assert out & (N | more) or y in more or not small or grows
                st['good'] += good
                assert len(tails) - good <= d*len(N) + (d + 1)*len(more) + large + growing       # one-step boundary count
                Y = {v for x in sorted(S) if rng.random() < .5 for v in C[k][x]}
                assert sum(len(adj[w] - Y) for w in Y) <= d*(len(heads) + len(H) + len(N))       # bounded-degree crossing count


def removed_integers(rng):                                                   # Proposition 3, a set of integers with period N is removed
    r = rng.randint(2, 5); N, p = rng.randint(6*r, 60), rng.random()
    A = {i for i in range(N) if rng.random() < p}
    behind, count, seen = set(), 0, set()
    for i in range(N):
        if i in A or i in seen or len(A) < r: continue
        comp, todo = {i}, [i]
        while todo:
            j = todo.pop()
            fresh = {(j + a) % N for a in range(-r, r + 1)} - A - comp
            comp |= fresh; todo += fresh
        seen |= comp
        last = [j for j in comp if all((j + a) % N in A for a in range(1, r + 1))]
        if last:                                                             # otherwise the component is infinite
            block = {(last[0] + a) % N for a in range(1, r + 1)}
            assert len(last) == 1 and not block & behind
            behind |= block; count += 1
    assert r*count <= len(A)
    return count


def circle(r, M=10007):                                                      # the sets B_n for the rotation by a/M; the constant 1/r in Proposition 3
    a = 3571; n = (M//(r + 1) + 1)*pow(a, -1, M) % M                         # n*a/M is close to 1/(r+1)
    b = min(min(j*n*a % M, -j*n*a % M) for j in range(1, r + 1))
    B = {x for x in range(M) if n*x % M < b}
    assert len(B) == b and not any((x + j*a) % M in B for x in B for j in range(1, r + 1))
    assert Fr(1, r) - Fr(4*r, M) < Fr(b, M - b) <= Fr(1, r)


def odd_parts(adj):                                                          # for every set of vertices that is kept, its components of odd size
    table = [()]
    for kept in range(1, 1 << len(adj)):
        comp = todo = kept & -kept
        while todo:
            low = todo & -todo; todo ^= low
            fresh = adj[low.bit_length() - 1] & kept & ~comp
            comp |= fresh; todo |= fresh
        rest = table[kept ^ comp]
        table.append((comp,) + rest if bits(comp) % 2 else rest)
    return table


def inside(m):                                                               # the nonempty subsets of m
    s = m
    while s:
        yield s
        s = (s - 1) & m


def enlarge(rng, table, full, count):                                        # from A_i to B_i in the proof of Proposition 10
    seen = 0
    for _ in range(count):
        A = rng.randrange(full + 1); B = A
        for K in table[full ^ A]:
            wrong = [S for S in inside(K) if len(table[K ^ S]) >= bits(S)]
            assert all(len(table[K ^ S]) >= bits(S) + 1 for S in wrong)      # parity
            if wrong and rng.random() < .8: B |= rng.choice(wrong)
        assert bits(B) - len(table[full ^ B]) <= bits(A) - len(table[full ^ A])
        seen += B != A
    return seen


def compare_two_sets(adj, mate, table, st):                                  # the local step in the proof of Proposition 10
    full, strict = (1 << len(adj)) - 1, {}
    def partners(K): return sum(1 << mate[v] for v in range(len(adj)) if K >> v & 1)
    def factor_critical(K):                                                  # (24)
        if K not in strict: strict[K] = all(len(table[K ^ S]) <= bits(S) - 1 for S in inside(K))
        return strict[K]
    covered = sum(1 << v for v in mate)
    found = {}
    for A in range(1, full + 1):
        sound, ends = 0, []
        for K in table[full ^ A]:
            if K & ~covered or not factor_critical(K): continue
            out = partners(K) & ~K
            if bits(out) == 1: sound |= K | out; ends.append((out, K))
        for z, K in ends: found.setdefault(z, []).append((A, K, K | partners(K), sound))
    for z, l in found.items():
        for (A, K, k1, ok1), (B, H, h1, ok2) in itertools.combinations(l, 2):
            if (k1 | h1) & ~(ok1 & ok2):
                st['control'] += K != H; continue
            assert K == H and not K & (A | B) and K in table[full ^ (A & B)]
            st['pairs'] += 1; st['larger'] += bits(K) > 1


def two_sides(rng, st):                                                      # (23)
    p, q = rng.randint(3, 8), rng.randint(3, 8)
    N = [[v for v in range(q) if rng.random() < .35] for _ in range(p)]
    left, right = {}, {}
    for a in rng.sample(range(p), p):
        free = [v for v in N[a] if v not in right]
        if free and rng.random() < .8: b = rng.choice(free); left[a] = b; right[b] = a
    D = [{a for a in range(p) if a not in left}]
    while True:
        new = {v for a in D[-1] for v in N[a]}
        if any(v not in right for v in new): break                           # an augmenting path of length 2 len(D) - 1
        D.append(D[-1] | {right[v] for v in new})
        assert len(D[-1]) >= len(D[0]) + len(new)
        st['steps'] += 1; st['growth'] += len(D[-1]) > len(D[-2])
        if D[-1] == D[-2]: break


def regular_graphs():                                                        # the regular-graph edge count
    graphs = []
    for n in range(4, 10):
        for S in itertools.chain(*(itertools.combinations(range(1, n//2 + 1), r) for r in (1, 2))):
            if gcd(n, *S) == 1:
                graphs.append([sum(1 << w for w in {(v + s) % n for s in S} | {(v - s) % n for s in S}) for v in range(n)])
    graphs.append([sum(1 << (v ^ b) for b in (1, 2, 4)) for v in range(8)])                       # the cube
    graphs.append([sum(1 << w for w in range(6) if (v + w) % 2) for v in range(6)])               # K_{3,3}
    outer = [[(v + 1) % 5, (v - 1) % 5, v + 5] for v in range(5)]
    graphs.append([sum(1 << w for w in l) for l in outer + [[5 + (v + 2) % 5, 5 + (v - 2) % 5, v] for v in range(5)]])   # Petersen
    cases = 0
    for adj in graphs:
        full, d, table = (1 << len(adj)) - 1, bits(adj[0]), odd_parts(adj)
        assert all(bits(a) == d for a in adj)
        for A in range(1, full + 1):
            for r in range(len(table[full ^ A]) + 1):
                for chosen in itertools.combinations(table[full ^ A], r):
                    R = full & ~(A | sum(chosen))
                    assert d*r <= d*bits(A) - sum(bits(adj[v] & ~R) for v in range(len(adj)) if R >> v & 1)
                    cases += 1
    return len(graphs), cases


def part1():
    rng = random.Random(24122026)
    count = sum(removed_integers(rng) for _ in range(5000))
    for r in range(2, 12): circle(r)
    print(f'  Proposition 3: 5000 periodic sets of removed integers, {count} finite components, and rotations of a finite circle.')
    st = Counter()
    for _ in range(12000): one_root(rng, st)
    print(f'  One unmatched vertex: 12000 graphs, {st["families"]} nonempty families, the largest with {st["largest"]} vertices, '
          f'{st["moments"]} cases of Lemma 5(d).')
    ok = count > 5000 and st['families'] > 10000 and st['largest'] >= 10 and st['moments'] > 1000
    st = Counter()
    for _ in range(8000): many_roots(rng, st)
    print(f'  Several unmatched vertices: 8000 graphs, {st["searches"]} choices of n and l, {st["good"]} good and {st["bad"]} bad tails, '
          f'the bound (10) is attained {st["sharp"]} times.')
    ok = ok and min(st['good'], st['bad']) > 10000 and st['sharp'] > 100
    grid = 240                                                               # a = i/240 and b = j/240, both sides multiplied by 8*240^2
    assert all(8*max((i - j)*grid, i*(grid - i), j*(grid - j)) >= min(i + j, 2*grid - i - j)*grid
               for i in range(grid + 1) for j in range(i + 1))
    print(f'  The inequality for a and b in the proof of Proposition 8 on a grid of {(grid + 1)*(grid + 2)//2} points.')
    st = Counter()
    for _ in range(20000): two_sides(rng, st)
    print(f'  Two sides: {st["steps"]} steps of (23) in 20000 graphs, {st["growth"]} of them with growth.')
    ok = ok and st['growth'] > 1000
    st, larger = Counter(), 0
    for _ in range(300):
        n = rng.randint(6, 8); size = rng.uniform(.25, .6)
        adj = [0]*n
        for a, b in itertools.combinations(range(n), 2):
            if rng.random() < size or a % 2 == 0 and b == a + 1: adj[a] |= 1 << b; adj[b] |= 1 << a
        pairs = rng.choice((n//2, n//2, n//2 - 1))
        mate = {v: v ^ 1 for v in range(2*pairs)}
        table = odd_parts(adj)
        larger += enlarge(rng, table, (1 << n) - 1, 100)
        compare_two_sets(adj, mate, table, st)
    print(f'  Proposition 10: {larger} enlarged sets, {st["pairs"]} pairs of sets with a common component, {st["larger"]} of them with more '
          f'than one vertex, {st["control"]} pairs outside the hypothesis with different components.')
    ok = ok and larger > 1000 and st['larger'] > 100 and st['control'] > 100
    graphs, cases = regular_graphs()
    print(f'  Regular graphs: {graphs} vertex-transitive graphs, {cases} choices of a set and of odd components.')
    return ok


def regular_cuts(rng, st):                                                   # the two estimates in the proof of Proposition 11
    d = rng.randint(3, 6); n = rng.choice(range(2*d + 6, 40)); n += n*d % 2
    adj = [{(i + j) % n for j in range(-(d//2), d//2 + 1) if j} | ({(i + n//2) % n} if d % 2 else set()) for i in range(n)]
    assert all(len(a) == d for a in adj)
    def switch(a, b, c, e):                                                  # the edges ab and ce are replaced by ac and be
        if len({a, b, c, e}) == 4 and c not in adj[a] and e not in adj[b]:
            adj[a] ^= {b, c}; adj[b] ^= {a, e}; adj[c] ^= {e, a}; adj[e] ^= {c, b}
    for _ in range(6*n):
        a, c = rng.sample(range(n), 2); switch(a, rng.choice(sorted(adj[a])), c, rng.choice(sorted(adj[c])))
    core = set(rng.sample(range(n), rng.randrange(1, n//2 + 1, 2)))          # an odd set, and then as few edges as possible that leave it
    for _ in range(rng.choice((0, 5*d, 40*d))):
        leave = [(a, b) for a in sorted(core) for b in sorted(adj[a] - core)]
        if len(leave) < 2: break
        (a, b), (c, e) = rng.sample(leave, 2); switch(a, b, c, e)
    assert all(len(a) == d for a in adj)
    for trial in range(60):
        K = {rng.randrange(n)} if trial else core
        for _ in range(rng.randrange(n//2 + 1) if trial else 0):
            edge = sorted({w for v in K for w in adj[v]} - K)
            if not edge: break
            K.add(min(edge, key=lambda v: (-len(adj[v] & K), rng.random())) if rng.random() < .9 else rng.choice(edge))
        cut = sum(len(adj[v] - K) for v in K)
        if len(K) % 2 and cut < d: assert len(K) >= d + 1 + d % 2 and cut <= d - 2 and (d - cut) % 2 == 0; st['small cuts'] += 1
        if len(K) % 2 and cut < d:
            check_layers(adj, K, cut, d)
        W = {w for v in K for w in adj[v]} - K; F = [d if v in K else int(v in W) for v in range(n)]
        energy = sum((F[v] - F[w])**2 for v in range(n) for w in adj[v] if v < w)
        assert energy <= (d - 1)**2*cut + (d - 1)*len(W) <= d*(d - 1)*cut
        st['sets'] += 1


def crowded(rng):                                                            # the estimate for the points near Z in the proof of Proposition 10
    n, r = rng.randint(20, 60), rng.randint(1, 2)
    adj = [set() for _ in range(n)]
    for a in range(1, n):
        for b in {min(rng.randrange(a), rng.randrange(a), rng.randrange(a)) for _ in range(rng.randint(1, 2))}: adj[a].add(b); adj[b].add(a)
    def around(x, r):
        seen = {x}
        for _ in range(r): seen |= {w for v in seen for w in adj[v]}
        return seen
    Z = set(rng.sample(range(n), rng.randint(1, 5))); close = {x for x in range(n) if around(x, r) & Z}
    sizes = [len(around(x, 2*r)) for x in range(n)]
    for D in range(1, n + 1): assert len(close) <= sum(s > D for s in sizes) + D*len(Z)


def part2():
    rng = random.Random(25122026)
    # Start at the same word of the MT19937 stream as the archived experiments.
    # The earlier, unrelated tests consumed 516291 words of 32 bits.
    for _ in range(516291):
        rng.getrandbits(32)
    st = Counter()
    for _ in range(400): regular_cuts(rng, st)
    for _ in range(1500): crowded(rng)
    print(f'  Proposition 11: {st["sets"]} sets in regular graphs, {st["small cuts"]} of them odd with a small cut, tested to four layers.')
    print('  Proposition 10: bounds on neighborhoods of exceptional sets in 1500 graphs.')
    return st['sets'] == 24000 and st['small cuts'] > 20


def check_layers(adj, core, cut, d):
    """Check finite-radius energy with one to four outward layers."""
    s = d+1 if d % 2 == 0 else d+2
    q = Fr(d-2, s)
    t = 1 / (d-1-q)
    lam = q*(1-t)
    assert cut <= q*len(core)
    support = set(core)
    layer = set(core)
    values = [int(v in core) for v in range(len(adj))]
    for j in range(1, 5):
        layer = {w for v in layer for w in adj[v]} - support
        assert len(layer) <= cut*(d-1)**(j-1)
        support.update(layer)
        for v in layer:
            values[v] = t**j
        norm = sum(x*x for x in values)
        energy = sum((values[v]-values[w])**2 for v in support for w in adj[v]
                     if w not in support or v < w)
        error = (d-1)*t**(2*j+1)*len(layer)
        assert energy <= lam*norm + error
        assert error <= q*t*len(core)*((d-1)*t*t)**j


def check_spectral(d):
    s = d+1 if d % 2 == 0 else d+2
    q = Fr(d-2, s)
    t = 1 / (d-1-q)
    assert (d-1)*t*t < 1
    assert (1-t)*(d-1-1/t) == q*(1-t) < q*(1-Fr(1, d))
    if d == 3:
        assert q*(1-t) == Fr(4, 45)


def check_cubic():
    # Enumerate simple labeled internal graphs on five vertices. One vertex
    # has one outgoing edge and all the others have no outgoing edge.
    pairs = list(itertools.combinations(range(5), 2))
    t = Fr(1367, 2500)
    lam = (1-t)*(2-1/t)
    assert Fr(6, 91) < lam < Fr(7758, 100000) < Fr(4, 45)
    assert lam == Fr(132561, 1708750)
    previous = t - Fr(1, 10000)
    previous_lam = (1-previous)*(2-1/previous)
    previous_w = 1-previous_lam/2
    previous_v = (3-previous_lam)*previous_w-2
    assert (3-previous_lam-previous)*previous_v > 2*previous_w
    assert 2*t*t < 1
    w = 1-lam/2
    v = (3-lam)*w-2
    assert 0 < v < w < 1 and (3-lam-t)*v < 2*w
    count = 0
    for edges in itertools.combinations(pairs, 7):
        neighbors = [set() for _ in range(5)]
        for i, j in edges:
            neighbors[i].add(j)
            neighbors[j].add(i)
        deg = list(map(len, neighbors))
        if sorted(deg) != [2, 3, 3, 3, 3]:
            continue
        b = deg.index(2)
        values = [v if i == b else w if i in neighbors[b] else 1
                  for i in range(5)]
        for i, val in enumerate(values):
            adj = sum(values[j] for j in neighbors[i])
            if i == b:
                adj += t*v
            assert 3*val-adj <= lam*val
        count += 1
    assert count == 30
    return count, lam


def part3():
    for d in range(3, 10001):
        check_spectral(d)
    print('  Spectral identities and contraction for degrees 3 through 10000.')
    count, lam = check_cubic()
    print(f'  Cubic core inequalities for all {count} labeled cases, lambda = {lam} = {float(lam):.12f}.')
    return True


def component(adj, start, deleted):
    assert start not in deleted
    seen = {start}
    stack = [start]
    while stack:
        v = stack.pop()
        for w in adj[v] - deleted - seen:
            stack.append(w)
            seen.add(w)
    return seen


def check_cluster(adj, mate, root, count):
    """One finite rooted cluster with its induced matching and search."""
    vertices = set(adj)
    even, odd = alternating(adj, mate, [root], vertices, len(vertices))
    largest_time = max([0, *even.values(), *odd.values()]) // 2 + 1
    levels = [tails_heads_double(even, odd, k) for k in range(largest_time + 9)]
    families = {}
    count["graphs"] += 1
    for k in range(largest_time + 1):
        tails, heads, old = levels[k]
        reached = tails | heads | old
        growth = set().union(*levels[k+1]) - reached
        for s in (1, 2, 3, 4, 6):
            t = k + s
            gained = levels[t+1][2] - old
            deleted = heads | growth | gained
            # In a single cluster the other terms in Z are external.
            persistent = tails & levels[t+1][0]
            assert tails - persistent <= gained
            all_members = set()
            keep = set()
            counts_lost = Counter()
            for y in sorted(persistent):
                if (t, y) not in families:
                    families[t, y] = family_of(adj, mate, y, vertices, 2*t+1-even[y])
                F = families[t, y]
                assert F <= levels[t][2] and F.isdisjoint(all_members)
                all_members.update(F)
                if len(F) > s:
                    counts_lost["large"] += 1
                    continue
                if F & gained:
                    counts_lost["new"] += 1
                    continue
                keep.add(y)
                assert F <= old
                assert all(not (adj[w] & (old - F)) for w in F)
                block = F | {y}
                assert len(block) % 2 == 1 and block.isdisjoint(deleted)
                assert component(adj, y, deleted) == block
                count["retained"] += 1
                if F:
                    count["nonempty family"] += 1
                    if len(F) == s:
                        count["at size bound"] += 1
                if component(adj, y, heads | gained) != block:
                    count["fails without growth"] += 1
            assert counts_lost["new"] <= len(gained)
            assert (s+1)*counts_lost["large"] <= len(levels[t][2])
            assert s*(len(tails) - len(keep) - 2*len(gained)) <= len(levels[t][2])
            count["windows"] += 1


def small_graphs():
    # All labeled graphs containing the fixed matching with 0 as sole root.
    for n in (1, 3, 5):
        mate = {x: 1 + ((x - 1) ^ 1) for x in range(1, n)}
        free = [(x, y) for x, y in itertools.combinations(range(n), 2) if mate.get(x) != y]
        for mask in range(1 << len(free)):
            adj = {0: set(), **{x: {mate[x]} for x in mate}}
            for j, (x, y) in enumerate(free):
                if mask & (1 << j):
                    adj[x].add(y)
                    adj[y].add(x)
            yield adj, mate, 0


def part4():
    count = Counter()
    for adj, mate, root in small_graphs():
        check_cluster(adj, mate, root, count)
    assert count['graphs'] == 261
    rng = random.Random(20261226)
    for _ in range(4000):
        adj, mate, (root,) = matched_graph(rng, rng.randint(3, 9), rng.randint(5, 23), 1)
        check_cluster(adj, mate, root, count)
    assert count['fails without growth'] > 0 and count['at size bound'] > 0
    print(f"  Lemma 6: {count['graphs']} rooted graphs, {count['windows']} time intervals, "
          f"{count['retained']} retained tails, {count['nonempty family']} nonempty families, "
          f"{count['at size bound']} at the size bound.")
    print(f"  Omitting newly reached vertices breaks {count['fails without growth']} component tests.")

    # Every defect assignment on a binary tree of depth three, with the
    # root's parent edge standing for the continuation toward the end.
    failures = 0
    for mask in range(1 << 15):
        parity = [(mask >> i) & 1 for i in range(15)]
        selected = parity.copy()
        for child in range(14, 0, -1):
            selected[(child - 1)//2] ^= selected[child]
        for i in range(15):
            children = selected[2*i+1:2*i+3]
            assert (selected[i] + sum(children)) % 2 == parity[i]
        failures += (sum(selected[1:3]) % 2 != parity[0])
    assert failures == 1 << 14
    print('  Proposition 13: 32768 parity assignments on a 15-vertex binary tree. '
          'Omitting its parent edge fails 16384 times.')
    return True


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    results = []
    for title, part in (('1. Measurable matchings', part1),
                        ('2. Regular cuts, distance layers and neighborhoods', part2),
                        ('3. Proposition 11, improved spectral bounds', part3),
                        ('4. Later families, components and parity', part4)):
        print(title, flush=True)
        results.append(part())
    print('ALL CHECKS PASSED' if all(results) else 'A CHECK FAILED')
    sys.exit(0 if all(results) else 1)
