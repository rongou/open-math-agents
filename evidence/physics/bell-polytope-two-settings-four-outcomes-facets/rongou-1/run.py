"""Exact facet and ridge enumeration, and transport costs for nonlocal fraction."""

import json
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, gcd, prod

N = range(4)
T = tuple(permutations(N))
Z = (0,) * 9


def grid(v):
    return (0, 0, 0, 0, 0) + v[:3] + (0,) + v[3:6] + (0,) + v[6:]


def columns():
    # Lists of assignment positions, with index 9 for an omitted entry.
    return tuple(
        tuple(
            tuple((i - 1) * 3 + j - 1 if i and j else 9 for i, j in zip(rows, p))
            for p in permutations(cols)
        )
        for k in (2, 3, 4)
        for rows in combinations(N, k)
        for cols in combinations(N, k)
    )


sq = columns()


def make(v):
    a = v + (0,)
    scores = tuple(tuple(sum(a[i] for i in p) for p in s) for s in sq)
    gaps = tuple((max(z) - min(z)) * (12 // len(s[0])) for s, z in zip(sq, scores))
    return scores, gaps


@cache
def ray(v):
    return make(v)


def canonical(t):
    best = []
    for p in t:
        q = [0] * 4
        for j, i in enumerate(p):
            q[i] = j
        a = sorted(tuple(q[i] for i in r) for r in t)
        b = sorted(tuple(3 - j for j in r[::-1]) for r in a)
        best.extend((tuple(a), tuple(b)))
    return min(best)


def initial():
    seen = set()
    for orders in combinations_with_replacement(T, 3):
        shape = canonical(orders)
        if shape in seen:
            continue
        seen.add(shape)
        rays = []
        for row, p in enumerate(shape):
            for s in range(1, 4):
                a = [0] * 9
                for j in range(1, 4):
                    a[3 * row + j - 1] = int(j in p[s:]) - int(0 in p[s:])
                rays.append((tuple(a), 511 ^ (1 << len(rays))))
        yield rays


def split(A, vals, b):
    plus = []
    minus = []
    both = []
    for (r, s), f in zip(A, vals):
        if f == 0:
            both.append((r, s | b))
        else:
            (plus if f > 0 else minus).append((r, s, f))
    assert plus and minus
    for x, s, p in plus:
        for y, t, q in minus:
            common = s & t
            if common.bit_count() < 7:
                continue
            if any(z != x and z != y and (m & common) == common for z, m in A):
                continue
            r = tuple(p * h - q * g for g, h in zip(x, y))
            d = gcd(*r)
            both.append((tuple(j // d for j in r), common | b))
    return ([(r, s) for r, s, f in plus] + both, [(r, s) for r, s, f in minus] + both)


def test(rows):
    # Is a fixed index maximal throughout the cone?
    n = len(rows[0])
    if n == 2:
        z = [a - b for a, b in rows]
        if min(z) < 0 < max(z):
            return z
        return
    choice = None
    for r in rows:
        best = max(r)
        if choice is None:
            choice = [i for i, t in enumerate(r) if t == best]
        else:
            choice = [i for i in choice if r[i] == best]
        if not choice:
            break
    if choice:
        return
    target = max(range(n), key=tuple(map(sum, zip(*rows))).__getitem__)
    w = next(r for r in rows if r[target] != max(r))
    challenger = w.index(max(w))
    return [r[target] - r[challenger] for r in rows]


def regions(A, j=18, b=512):
    V = [ray(v)[0] for v, m in A]
    while j < 53:
        vals = [t[j] for t in V]
        d = test(vals)
        if d is None and j >= 36:
            d = test([tuple(-x for x in z) for z in vals])
        if d is not None:
            for B in split(A, d, b):
                yield from regions(B, j, b << 1)
            return
        j += 1
    yield A, b


def clip(A, b):
    # Lift cone with t >= gap on the full grid. Keep the apex as the vertical ray.
    entries = list(zip(*(ray(v)[1] for v, m in A)))
    best = []
    for j in sorted(range(53), key=lambda j: -sum(entries[j])):
        if any(all(r <= s for r, s in zip(entries[j], entries[i])) for i in best):
            continue
        best.append(j)
    # Precompute columns t - w_i for each remaining cut.
    C = []
    for l, (v, m) in enumerate(A):
        h = entries[52][l]
        C.append((v + (h,) + tuple(h - entries[j][l] for j in best), m | b))
    C.append((Z + (1,) * (len(best) + 1), b - 1))
    for i in range(10, 10 + len(best)):
        b <<= 1
        neg = [(r, a) for r, a in C if r[i] < 0]
        if not neg:
            continue
        pos = [(r, a) for r, a in C if r[i] > 0]
        D = pos + [(r, a | b) for r, a in C if not r[i]]
        for x, s in pos:
            for y, t in neg:
                u = s & t
                if u.bit_count() < 8:
                    continue
                if any((j & u) == u and j != s and j != t for _, j in C):
                    continue
                p = x[i]
                q = y[i]
                v = tuple(p * g - q * f for f, g in zip(x, y))
                d = gcd(*v)
                D.append((tuple(j // d for j in v), u | b))
        C = D
    return [r[:10] for r, m in C if any(r[:9])]


def walk():
    S = set()
    R = set()
    n = m = 0
    for i, A in enumerate(initial()):
        for B, b in regions(A):
            n += 1
            S.update(v for v, q in B)
            W = clip(B, b)
            R.update(W)
            m += len(W)
        if i % 5 == 0:
            print("Order class", i, "cones", n, flush=True)
    print("Full cones, nonzero clipped vertices with repetitions", n, m)
    return S, R


def transpose(M):
    return tuple(zip(*M))


def mat(v):
    a = grid(v)
    return tuple(a[i : i + 4] for i in range(0, 16, 4))


def centered(v):
    a = mat(v)
    c = list(map(sum, transpose(a)))
    s = sum(c)
    return tuple(
        tuple(16 * b - 4 * h - 4 * sum(r) + s for b, h in zip(r, c)) for r in a
    )


def neg(M):
    return tuple(tuple(-b for b in a) for a in M)


def covers(v):
    x = centered(v)
    for M in (x, transpose(x)):
        for a, b, c, d in T:
            R = tuple(sorted((r[a], r[b], r[c], r[d]) for r in M))
            yield R
            yield neg(R[::-1])


def canonical_matrix(v):
    return min(covers(v))


def count_orbit(v):
    return sum(
        24 // prod(factorial(m) for m in Counter(M).values()) for M in set(covers(v))
    )


def proof_rank(rows):
    d = {}
    for r in rows:
        while any(r):
            j = next(i for i, h in enumerate(r) if h)
            if j not in d:
                d[j] = r
                break
            q = d[j]
            r = tuple(a * q[j] - r[j] * b for a, b in zip(r, q))
            g = gcd(*r)
            r = tuple(a // g for a in r) if g > 1 else r
    return len(d)


SQ = tuple(tuple(tuple(p.count(i) for i in range(9)) for p in s) for s in sq)


def filtered(v, add):
    s, g = make(v)
    R = set()
    m = max(g)
    for k, row in enumerate(s):
        a, b = max(row), min(row)
        A, B = row.index(a), row.index(b)
        for i, h in enumerate(row):
            u = SQ[k][i]
            j = A if h == a else B if h == b else i
            if i != j:
                R.add(tuple(x - y for x, y in zip(u, SQ[k][j])))
        if add and g[k] == m:
            R.add(tuple(x - y for x, y in zip(SQ[k][A], SQ[k][B])))
    return proof_rank(R) == 8 + int(add)


def group(S, R):
    rep = {}
    for v in sorted(S):
        rep[canonical_matrix(v)] = v
    H = [v for v in rep.values() if filtered(v, False)]
    print(
        "Assignment directions, classes and labelled", len(H), sum(map(count_orbit, H))
    )
    W = {}
    for v in sorted(R):
        assert v[9] == max(make(v[:9])[1])
        W.setdefault(canonical_matrix(v[:9]), v)
    U = [v for v in W.values() if filtered(v[:9], True)]
    print(
        "Normalized costs, classes and labelled",
        len(U),
        sum(count_orbit(v[:9]) for v in U),
    )
    assert sum(map(count_orbit, H)) == 20018
    assert len(H) == len(rep) == 30 and len(U) == len(W) == 415
    return H, U


FULL = (1 << 16) - 1
E = tuple(range(16))


def bits(mask):
    while mask:
        w = mask & -mask
        yield w.bit_length() - 1
        mask ^= w


def union(t):
    out = 0
    for v in t:
        out |= v
    return out


def forest(mask):
    # disjoint component bit sets, one per vertex
    labels = list(range(8))
    edges = []
    for i in bits(mask):
        x = labels[i // 4]
        y = labels[4 + i % 4]
        if x != y:
            labels = [x if z == y else z for z in labels]
            edges.append(i)
    return tuple(edges)


deficit = bytes(7 - len(forest(m)) for m in range(65536))


def trees():
    for e in combinations(E, 7):
        if deficit[sum(1 << j for j in e)]:
            continue
        new = []
        covered = {0}
        while len(new) < 7:
            for j in e:
                x = j // 4
                y = 4 + j % 4
                if (x in covered) ^ (y in covered):
                    a, b = (x, y) if x in covered else (y, x)
                    covered.add(b)
                    new.append((a, b, j))
        yield new


TREES = tuple(trees())


def support(v):
    h = grid(v)
    A = set()
    B = set()
    for tree in TREES:
        p = [0] * 8
        for a, b, j in tree:
            p[b] = h[j] - p[a]
        positive = negative = False
        equality = 0
        for j in E:
            d = p[j // 4] + p[4 + j % 4] - h[j]
            if d > 0:
                positive = True
            elif d < 0:
                negative = True
            else:
                equality |= 1 << j
            if positive and negative:
                break
        if not negative:
            A.add(equality)
        if not positive:
            B.add(equality)
    return tuple(sorted(A)), tuple(sorted(B))


def subsets(T):
    return [(tuple(z), union(z)) for k in range(2, 5) for z in combinations(T, k)]


def cycles():
    out = {}
    for k in (2, 3, 4):
        for I, J in product(combinations(N, k), repeat=2):
            choices = [
                sum(1 << (4 * i + j) for i, j in zip(I, p)) for p in permutations(J)
            ]
            for r, s in combinations(choices, 2):
                if r & s:
                    continue
                m = r | s
                if len(forest(m)) != 2 * k - 1:
                    continue
                z = tuple((r >> j & 1) - (s >> j & 1) for j in E if j // 4 and j % 4)
                out[m] = z
    return out


CYC = cycles()


@cache
def equations(mask):
    if mask.bit_count() + deficit[mask] == 7:
        return ()
    return tuple(v for m, v in CYC.items() if m & mask == m)


def load_maps():
    for p, q in product(T, repeat=2):
        for flip in (0, 1):
            bits = tuple(
                1 << (4 * p[j] + q[i] if flip else 4 * p[i] + q[j])
                for i, j in product(N, repeat=2)
            )
            yield bits


MAPS = list(load_maps())


@cache
def images(m):
    ids = list(bits(m))
    return tuple(sum(p[i] for i in ids) for p in MAPS)


@cache
def row_images(row):
    return tuple(tuple(sorted(t)) for t in zip(*(images(a) for a in row)))


def orient(M):
    a, b = M
    return min(
        (x, y) if x < y else (y, x) for x, y in zip(row_images(a), row_images(b))
    )


def swap(M):
    # swap parties, testing that tightness still factors
    A, B = M
    C = [0] * 4
    D = [0] * 4
    for i, j in product(N, repeat=2):
        for s in bits(A[i] & B[j]):
            C[s // 4] |= 1 << (4 * i + j)
            D[s % 4] |= 1 << (4 * i + j)
    assert all(
        ((C[r] & D[t]) >> (4 * i + j) & 1) == ((A[i] & B[j]) >> (4 * r + t) & 1)
        for i, j, r, t in product(N, repeat=4)
    )
    return tuple(sorted(C)), tuple(sorted(D))


def extend(row):
    for extras in combinations_with_replacement(row, 4 - len(row)):
        yield tuple(sorted(row + extras))


def classification(H):
    # choose all upper and lower contacts, including proper subsets
    classes = {orient(((FULL ^ 15, FULL, FULL, FULL), (FULL,) * 4))}
    valid = 0
    for v in sorted(H):
        A, B = support(v)
        for (a, p), (b, q) in product(subsets(A), subsets(B)):
            s = p & q
            if deficit[s] or any(deficit[x & s] for x in a + b):
                continue
            if (
                proof_rank({c for x in a + b for c in equations(x & s)})
                != s.bit_count() - 8
            ):
                continue
            valid += 1
            for u, w in product(
                extend(tuple(x & s for x in a)), extend(tuple(x & s for x in b))
            ):
                classes.add(orient((u, w)))
    targets = {}
    for K in classes:
        M = orient(swap(K))
        assert M in classes
        targets[K] = min(K, M)
    print(
        "contact systems, distinguished and full classes",
        valid,
        len(classes),
        len(set(targets.values())),
    )
    assert len(targets) == 46 and len(set(targets.values())) == 34
    return targets


def observed(k, l):
    return (1,) + tuple(int(a == b) for a in [k, l] for b in range(3))


VERTICES = [
    tuple(a * b for a in observed(i, j) for b in observed(k, l))
    for i, j, k, l in product(N, repeat=4)
]


def nullvector(rows):
    piv = {}
    for r in rows:
        for i, q in piv.items():
            if r[i]:
                r = tuple(x * q[i] - y * r[i] for x, y in zip(r, q))
                d = gcd(*r)
                if d > 1:
                    r = tuple(x // d for x in r)
        if any(r):
            piv[next(i for i, x in enumerate(r) if x)] = r
    assert len(piv) == 48
    a = [int(i not in piv) for i in range(49)]
    for i, r in reversed(piv.items()):
        t = -sum(x * y for x, y in zip(a, r))
        a = [x * r[i] for x in a]
        a[i] = t
        d = gcd(*a)
        a = [x // d for x in a]
    return a


def verify(keys, emit):
    for z, (r, s) in enumerate(keys):
        tight = [
            64 * i + 16 * j + t
            for i, j in product(N, repeat=2)
            for t in bits(r[i] & s[j])
        ]
        a = nullvector(VERTICES[u] for u in tight)
        slacks = [sum(x * y for x, y in zip(a, v)) for v in VERTICES]
        if min(slacks) < 0:
            a = [-x for x in a]
            slacks = [-x for x in slacks]
        assert (
            min(slacks) == 0 < max(slacks)
            and [j for j, t in enumerate(slacks) if t == 0] == tight
        )
        if emit:
            print(
                json.dumps({"index": z, "masks": [r, s], "normal": a, "tight": tight})
            )


@cache
def orderings(row):
    return sorted(set(permutations(row)))


def row_index(r):
    @cache
    def match(s):
        groups = {}
        for a, b, c, d in orderings(s):
            m = r[0] & a
            n = r[1] & b
            cost = deficit[m] + deficit[n]
            if cost > 2:
                continue
            p = r[2] & c
            q = r[3] & d
            cost += deficit[p] + deficit[q]
            if cost > 2:
                continue
            key = (cost, m | n | p | q, tuple(sorted((m, n, p, q))))
            groups.setdefault(key, []).append((a, b, c, d))
        return sorted((*k, w) for k, w in groups.items())

    return match


@cache
def partial(m, s):
    r = tuple(x & s for x in m)
    d = sum(deficit[x] for x in r)
    if d > 2:
        return d, ()
    return d, tuple(sorted({a for x in r for a in equations(x)}))


@cache
def contact_rank(A, B):
    return proof_rank(A + B)


def adjacency(F, keys, request):
    idx = {}
    weights = Counter()
    for k, f in F.items():
        j = keys.index(f)
        for a, b in zip(*map(row_images, k)):
            for p in ((a, b), (b, a)):
                if p in idx:
                    assert idx[p] == j
                else:
                    idx[p] = j
                    weights[j] += len(orderings(a)) * len(orderings(b))
    print(
        "oriented facets up to Alice outcomes",
        len(idx),
        "labelled",
        sum(weights.values()),
    )
    G = Counter()
    tot = 0
    for i, (r, s) in enumerate(keys):
        a = row_index(r)
        b = row_index(s)
        n = 0
        for (u, v), j in idx.items():
            L = a(u)
            if not L:
                continue
            R = b(v)
            if not R:
                continue
            for h, w, m, I in L:
                if h + R[0][0] > 2:
                    break
                for k, y, p, J in R:
                    if h + k > 2:
                        break
                    S = w & y
                    if deficit[S]:
                        continue
                    l, P = partial(m, S)
                    if l + k > 2:
                        continue
                    e, Q = partial(p, S)
                    if l + e > 2:
                        continue
                    expected = S.bit_count() - 9 + l + e
                    if len(P) + len(Q) < expected:
                        continue
                    if contact_rank(P, Q) != expected:
                        continue
                    n += 1
                    G[i, j] += len(I) * len(J)
                    if request in (i, -2):
                        print(
                            json.dumps(
                                {"source": i, "target": j, "left": I, "right": J}
                            )
                        )
        tot += n
        print("degree", i, n, sum(G[i, j] for j in range(len(keys))))
        a.cache_clear()
        b.cache_clear()
        partial.cache_clear()
        contact_rank.cache_clear()
    assert all(w * weights[i] == G[j, i] * weights[j] for (i, j), w in list(G.items()))
    edges = sum(w * weights[i] for (i, j), w in G.items())
    assert tot == 82479
    assert edges == 2292905408 and sum(weights.values()) == 11665992
    print("records and labelled ridges", tot, edges // 2)


def alt(v):
    m = [
        (k, c)
        for k, c in CYC.items()
        if 24 * abs(sum(x * y for x, y in zip(c, v))) == v[9] * k.bit_count()
    ]
    P = D = 0
    W = []
    for k, c in m:
        a = sum(x * y for x, y in zip(c, v))
        if a < 0:
            c = tuple(-x for x in c)
        W.append(c)
        r = expand(c)
        p = sum(1 << i for i in E if r[i] > 0)
        d = sum(1 << i for i in E if r[i] < 0)
        assert p | d == k and p.bit_count() == d.bit_count()
        P |= p
        D |= d
    assert not P & D and W
    return P, D, W


def search(v):
    A, B = support(v[:9])
    p, d, W = alt(v)

    def match(X, M, n):
        out = defaultdict(list)
        for z in combinations(X, min(len(X), n)):
            u = union(z)
            if u & M == M:
                out[u].append(z)
        return sorted(out.items(), key=lambda t: -t[0].bit_count())

    def reduce(options, keep):
        Z = {}
        for z in options:
            r = tuple(a & keep for a in z)
            eq = frozenset(t for x in r for t in equations(x))
            Z[eq] = r
        return sorted(Z.items(), key=lambda t: -len(t[0]))

    for n in range(2, 13):
        L = match(A, d, n)
        R = match(B, p, n)
        for (u, a), (w, b) in product(L, R):
            X = reduce(a, d | w)
            Y = reduce(b, p | u)
            for h, r in X:
                if len(h) + len(Y[0][0]) + len(W) < 9:
                    break
                for j, s in Y:
                    if len(h) + len(j) + len(W) < 9:
                        break
                    if proof_rank(W + sorted(h | j)) == 9:
                        return n, r, s
    raise ArithmeticError("Unexposed cost")


def expand(c):
    r = [0] * 16
    for i, x in zip((5, 6, 7, 9, 10, 11, 13, 14, 15), c):
        r[i] = x
        r[i // 4 * 4] -= x
        r[i % 4] -= x
        r[0] += x
    return r


def example(v, n, C, D):
    p, d, W = alt(v)
    assert union(C) & d == d and union(D) & p == p
    assert max(len(C), len(D)) <= n <= 8
    # Positive difference on lower contacts and negative on upper.
    z = [sum(r) for r in zip(*map(expand, W))]
    common = union(C) & union(D)

    def distribute(rows, sign):
        m = [sum(t >> i & 1 for t in rows) for i in E]
        target = [max(sign * z[i], 0) + (common >> i & 1) for i in E]
        assert all(bool(v) == bool(x) for v, x in zip(target, m))
        return [[840 * target[i] // m[i] if t >> i & 1 else 0 for i in E] for t in rows]

    X = distribute(D, 1)
    Y = distribute(C, -1)
    mass = sum(map(sum, X))
    assert mass == sum(map(sum, Y))
    diff = [sum(x) - sum(y) for x, y in zip(zip(*X), zip(*Y))]
    assert diff == [840 * x for x in z]
    assert (
        12 * sum(x * y for x, y in zip(grid(v[:9]), diff))
        == v[9] * sum(max(x, 0) for x in diff)
        > 0
    )
    return {
        "cost_numerators": [12 * x for x in grid(v[:9])],
        "cost_denominator": v[9],
        "least": n,
        "lower": X,
        "upper": Y,
        "total": mass,
        "nonlocal_numerator": sum(max(x, 0) for x in diff),
    }


def measurement(U, emit):
    classes = Counter()
    labelled = Counter()
    for v in sorted(U):
        n, C, D = search(v)
        data = example(v, n, C, D)
        classes[n] += 1
        labelled[n] += count_orbit(v[:9])
        if emit:
            print(json.dumps(data))
    print(
        "Minimum outcomes, cost classes, labelled costs",
        [(j, classes[j], labelled[j]) for j in sorted(classes)],
    )
    assert [classes[i] for i in range(2, 9)] == [3, 23, 98, 182, 83, 15, 11]
    assert sum(labelled.values()) == 701378


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--facets", action="store_true")
    parser.add_argument("--neighbors", type=int, default=-1)
    parser.add_argument("--costs", action="store_true")
    parser.add_argument("--directions", action="store_true")
    args = parser.parse_args()
    assert len(TREES) == 4096 and len(CYC) == 204
    H, U = group(*walk())
    if args.directions:
        for v in H:
            print(json.dumps({"direction": grid(v)}))
    F = classification(H)
    keys = sorted(set(F.values()))
    verify(keys, args.facets)
    adjacency(F, keys, args.neighbors)
    measurement(U, args.costs)
    print(json.dumps({"interval": [str(len(keys))] * 2}))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
