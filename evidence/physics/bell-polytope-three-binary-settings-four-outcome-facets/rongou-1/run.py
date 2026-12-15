"""Exact Gale enumeration and noise test for three binary Bob measurements."""

import json
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, gcd, lcm, prod

sites = range(8)
dims = range(4)
B = tuple((1, i & 1, i >> 1 & 1, i >> 2 & 1) for i in sites)


def scale(t, a):
    return tuple(t * x for x in a)


def add(A):
    return tuple(map(sum, zip(*A)))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def primitive(v):
    g = gcd(*v)
    return tuple(x // g for x in v) if g else v


def standard(v):
    w = primitive(v)
    return max(w, scale(-1, w))


def minor3(a, b, c, i, j, k):
    return (
        a[i] * (b[j] * c[k] - b[k] * c[j])
        + a[j] * (b[k] * c[i] - b[i] * c[k])
        + a[k] * (b[i] * c[j] - b[j] * c[i])
    )


def perp(a, b, c):
    return (
        minor3(a, b, c, 1, 2, 3),
        -minor3(a, b, c, 0, 2, 3),
        minor3(a, b, c, 0, 1, 3),
        -minor3(a, b, c, 0, 1, 2),
    )


def rank(rows):
    piv = {}
    for r in rows:
        while any(r):
            i = next(i for i, x in enumerate(r) if x)
            if i not in piv:
                piv[i] = r
                break
            s = piv[i]
            r = primitive(tuple(a * s[i] - b * r[i] for a, b in zip(r, s)))
    return len(piv)


G = tuple(scale((-1) ** i.bit_count(), B[i]) for i in sites)
ZERO = (0,) * 4
CUBE = tuple(
    tuple(sum(B[i][p[t] + 1] << t for t in range(3)) ^ m for i in sites)
    for p in permutations(range(3))
    for m in sites
)


def bases_and_inverses(M):
    for idx in combinations(sites, 4):
        rows = tuple(M[i] for i in idx)
        adj = [scale((-1) ** j, perp(*(rows[:j] + rows[j + 1 :]))) for j in dims]
        det = dot(rows[0], adj[0])
        if det:
            assert abs(det) in (1, 2)
            yield idx, tuple(scale(2 // det, r) for r in adj)


BASIS = tuple(bases_and_inverses(G))


def image(s):
    return add(scale(a, b) for a, b in zip(s, G))


@cache
def columns(u):
    result = set()
    for idx, inv in BASIS:
        w = tuple(dot(a, u) for a in inv)
        if min(w) >= 0:
            v = [0] * 8
            for i, a in zip(idx, w):
                v[i] = a
            assert image(v) == scale(2, u)
            result.add(tuple(v))
    return tuple(sorted(result))


def directions():
    cuts = {standard(perp(*cols)) for cols in combinations(G, 3)}
    rays = set()
    for A in combinations(cuts, 3):
        u = primitive(perp(*A))
        if any(u):
            rays.update((u, scale(-1, u)))

    def essential(u):
        tight = set()
        for idx, inv in BASIS:
            w = [dot(a, u) for a in inv]
            if min(w) >= 0:
                tight.update(standard(a) for a, v in zip(inv, w) if v == 0)
        return rank(tight) == 3

    return sorted(filter(essential, rays))


def circuit(rows):
    # A strictly positive primitive dependence of nullity one.
    n = len(rows)
    r = [list(x) for x in zip(*rows)]
    for i in range(n - 1):
        j = next((j for j in range(i, 4) if r[j][i]), None)
        if j is None:
            return
        r[i], r[j] = r[j], r[i]
        for j in dims:
            if j != i and r[j][i]:
                a, b = r[i], r[j]
                r[j] = [x * a[i] - y * b[i] for x, y in zip(b, a)]
    if any(t[-1] for t in r[n - 1 :]):
        return
    if any(r[i][i] * r[i][-1] >= 0 for i in range(n - 1)):
        return
    m = lcm(*(abs(r[i][i]) for i in range(n - 1)))
    w = primitive(tuple(-r[i][-1] * (m // r[i][i]) for i in range(n - 1)) + (m,))
    assert min(w) > 0 and add(scale(c, u) for c, u in zip(w, rows)) == ZERO
    return w


def all_circuits(R):
    for n in range(2, 6):
        for I in combinations(R, n):
            w = circuit(I)
            if w:
                yield tuple(zip(I, w))


def remap(row, perm):
    return tuple(row[j] for j in perm)


def orbit(u):
    s = columns(u)[0]
    action = tuple(image(remap(s, p)) for p in CUBE)
    assert all(all(a % 2 == 0 for a in r) for r in action)
    return tuple(tuple(a // 2 for a in r) for r in action)


def leaders(R, C):
    actions = {u: orbit(u) for u in R}
    assert all(set(v) <= set(R) for v in actions.values())
    out = set()
    for c in C:
        out.add(min(tuple(sorted((actions[u][i], w) for u, w in c)) for i in range(48)))
    assert out <= set(C)
    return sorted(out)


def partitions(c, k, parts=()):
    if not c:
        yield parts
        return
    if len(parts) < k:
        yield from partitions(c[1:], k, parts + (c[:1],))
    for i in range(len(parts)):
        yield from partitions(
            c[1:], k, parts[:i] + (parts[i] + c[:1],) + parts[i + 1 :]
        )


def encode(T):
    return sum(1 << i for i in T)


ALL = 255


def zeros(s):
    return encode(i for i, t in enumerate(s) if t == 0)


def union(row):
    return row[0] | row[1] | row[2] | row[3]


def intersect(r, s):
    return tuple(a & b for a, b in zip(r, s))


def shape(P):
    z = ALL
    for row in P:
        z &= union(row)
    return tuple(tuple(a & z for a in row) for row in P)


def sort(P):
    return tuple(sorted(tuple(sorted(row)) for row in P))


MAP = tuple(
    bytes(encode(i for i in sites if (1 << p[i]) & a) for a in range(256)) for p in CUBE
)


def act(P, g):
    return sort(tuple(g[m] for m in row) for row in P)


def canonical(P):
    return min(act(P, g) for g in MAP)


# Annihilator dimensions from intersections of subspaces of R^4.
def reduce_basis(rows):
    base = []
    for v in rows:
        for i, r in base:
            if v[i]:
                v = standard(tuple(x * r[i] - y * v[i] for x, y in zip(v, r)))
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            base.append((i, standard(v)))
    return base


@cache
def orthogonal(rows):
    # Extend an echelon basis to a basis of four vectors.
    base = [v for i, v in reduce_basis(rows)]
    k = len(base)
    for i in dims:
        e = tuple(int(i == j) for j in dims)
        if rank(base + [e]) > len(base):
            base.append(e)
    return tuple(standard(perp(*(base[:j] + base[j + 1 :]))) for j in range(k, 4))


def local_data(mask):
    cols = tuple(G[i] for i in sites if not (1 << i) & mask)
    return len(cols) - rank(cols), orthogonal(cols)


DATA = tuple(local_data(i) for i in range(256))
DEF = tuple(h[0] for h in DATA)


@cache
def space(masks):
    return orthogonal(tuple(sorted({n for a in masks for n in DATA[a][1]})))


@cache
def excess(W):
    v = sum(W, ())
    return len(v) - rank(v)


def codim(P):
    z = union(P[0])
    e = sum(DEF[a] for row in P for a in row)
    W = tuple(space(tuple(sorted(set(row)))) for row in P)
    return e + excess(W) - 2 * (8 - z.bit_count())


def facets(L):
    # Index by tight set and retain the unpermuted integer slacks.
    seen = set()
    found = {}

    def consider(masks, slack):
        P = shape(masks)
        if P in seen:
            return
        seen.add(P)
        if codim(P) != 1:
            return
        key = canonical(P)
        if key not in found:
            found[key] = slack

    z = (0,) * 8
    F = (z,) * 4
    pos = ((tuple(i & 1 for i in sites), z, z, z), F, F)
    consider(tuple(tuple(zeros(s) for s in row) for row in pos), pos)
    loads = set()
    for c in L:
        for part in partitions(c, 3):
            if len(part) == 1:
                continue
            U = tuple(
                sorted(
                    [add(scale(w, u) for u, w in v) for v in part]
                    + [ZERO] * (3 - len(part))
                )
            )
            loads.add(U)
    for U in sorted(loads):
        ops = []
        for u in U:
            rows = []
            for t in combinations_with_replacement(columns(u), 4):
                r = tuple(map(zeros, t))
                rows.append((r, t))
            ops.append(rows)
        for a, b, c in product(*ops):
            consider((a[0], b[0], c[0]), (a[1], b[1], c[1]))
    print("loads, distinct masks, classes", len(loads), len(seen), len(found))
    return found


def identical(t):
    return prod(factorial(v) for v in Counter(t).values())


def permutations_count(row):
    return 24 // identical(row)


@cache
def relative(r, s):
    # Only sort the second facet within blocks of equal first labels.
    result = []
    for t in sorted(set(permutations(s))):
        if any(r[i] == r[i + 1] and t[i] > t[i + 1] for i in range(3)):
            continue
        a = intersect(r, t)
        d = sum(DEF[i] for i in a)
        if d <= 2:
            result.append((d, t, a, union(a), identical(r) // identical(zip(r, t))))
    return sorted(result)


def candidates(P, O):
    panels = [
        (s, j, relative(P[0], s[0]), relative(P[1], s[1]), relative(P[2], s[2]))
        for s, j in O
        if relative(P[0], s[0]) and relative(P[1], s[1]) and relative(P[2], s[2])
    ]
    for s, j, x, y, z in panels:
        for d0, t0, a0, c0, h0 in x:
            if d0 + y[0][0] + z[0][0] > 2:
                break
            for d1, t1, a1, c1, h1 in y:
                if d0 + d1 + z[0][0] > 2:
                    break
                for d2, t2, a2, c2, h2 in z:
                    if d0 + d1 + d2 > 2:
                        break
                    c = c0 & c1 & c2
                    if DEF[c]:
                        continue
                    T = (a0, a1, a2)
                    if c != 255:
                        T = tuple(tuple(b & c for b in a) for a in T)
                    if sum(DEF[b] for a in T for b in a) > 2:
                        continue
                    if codim(T) == 2:
                        yield j, (t0, t1, t2), h0 * h1 * h2


def joint(P, Q, g):
    return tuple(
        sorted(tuple(sorted((g[m], g[n]) for m, n in zip(a, b))) for a, b in zip(P, Q))
    )


def side(v, k):
    return tuple(tuple(a[k] for a in row) for row in v)


def orbit_size(v, H):
    den = identical(v) * prod(identical(row) for row in v) * H
    num = 48 * 6 * 24**3
    assert num % den == 0
    return num // den


def ridges(keys, requested=-1, emit=False):
    O = {}
    sizes = []
    stabilizers = []
    for j, Q in enumerate(keys):
        sym = []
        for g in MAP:
            R = act(Q, g)
            if R == Q:
                sym.append(g)
            for s in permutations(R):
                assert O.setdefault(s, j) == j
        sizes.append(orbit_size(Q, len(sym)))
        stabilizers.append(sym)
    assert all(
        DEF[m] == 4 - rank([B[i] for i in sites if m & (1 << i)]) for m in range(256)
    )
    total = sum(sizes)
    assert total == sum(prod(map(permutations_count, a)) for a in O)
    print("labelled facets", total)
    assert total == 23973264
    records = Counter()
    graph = Counter()
    count = 0
    entries = list(O.items())
    for i, P in enumerate(keys):
        for j, Q, h in candidates(P, entries):
            count += 1
            graph[i, j] += h * sizes[i]
            if i == requested or requested == -2:
                print(
                    json.dumps(
                        {"source": i, "neighbor": Q, "target": j, "multiplicity": h}
                    )
                )
            k = min(joint(P, Q, g) for g in stabilizers[i])
            records[i, j, k] += h * sizes[i]
    assert all(graph[i, j] == graph[j, i] for i, j in graph)
    print("compressed maps, ordered orbits", count, len(records))
    histogram = Counter()
    total = flips = 0
    for (i, j, k), s in records.items():
        P, Q = keys[i], side(k, 1)
        assert side(k, 0) == P
        sym = sum(joint(P, Q, g) == k for g in stabilizers[i])
        assert s == orbit_size(k, sym)
        dual = min(joint(Q, P, g) for g in MAP if act(Q, g) == keys[j])
        assert records[j, i, dual] == s
        if (j, i, dual) < (i, j, k):
            continue
        same = (j, i, dual) == (i, j, k)
        if same:
            assert s % 2 == 0
            s //= 2
            flips += 1
        histogram[s] += 1
        total += s
        if emit:
            print(
                json.dumps(
                    {
                        "source": i,
                        "target": j,
                        "second": Q,
                        "orbit": s,
                        "interchangeable": same,
                    }
                )
            )
    assert 2 * total == sum(graph.values())
    print("ridges, orbits, reversible orbits", total, sum(histogram.values()), flips)
    print("orbit sizes", sorted(histogram.items()))
    assert (count, len(records), total, sum(histogram.values()), flips) == (
        67549,
        17060,
        2877374232,
        8631,
        202,
    )
    return graph


def normal(Q):
    vals = tuple(add(row[3] for row in Q))

    def coefficients(t):
        a = (t[0], t[1] - t[0], t[2] - t[0], t[4] - t[0])
        assert all(dot(a, B[i]) == t[i] for i in sites)
        return a

    return primitive(
        coefficients(vals)
        + sum(
            (
                coefficients(tuple(x - y for x, y in zip(s, row[3])))
                for row in Q
                for s in row[:3]
            ),
            (),
        )
    )


def vertices(keys, found, emit):
    V = [
        (a, i, B[i] + sum((B[i] if b == c else ZERO for b in a for c in range(3)), ()))
        for a in product(dims, repeat=3)
        for i in sites
    ]
    assert len(V) == 512 and rank([v for a, i, v in V]) == 40
    for j, P in enumerate(keys):
        # Carry the nonnegative contributions along to the canonical orientation.
        slack = found[P]
        raw = shape(tuple(tuple(zeros(r) for r in row) for row in slack))
        q = next(k for k in range(48) if act(raw, MAP[k]) == P)
        Q = tuple(
            tuple(s for m, s in row)
            for row in sorted(
                sorted((MAP[q][m], remap(s, CUBE[q])) for m, s in zip(r, t))
                for r, t in zip(raw, slack)
            )
        )
        n = normal(Q)
        tight = []
        for v, (a, i, t) in enumerate(V):
            x = dot(n, t)
            assert x >= 0
            assert (x == 0) == all((r[b] >> i) & 1 for r, b in zip(P, a))
            if not x:
                tight.append(v)
        assert rank([V[k][2] for k in tight]) == 39
        if emit:
            print(json.dumps({"index": j, "masks": P, "normal": n, "tight": tight}))


PAIR = (1, -1, -1, 0, 0, 0, 0)
TWO = (1, -1, -1, -1, 1, 1, 1)
THREE = (1, -1, -1, -1, 0, 1, 1)
FOUR = (2, -2, -2, -1, 0, 0, 2)


def sharpness():
    # (before-noise Bob site, affine payoff on the three after-noise answers)
    z = (0, 0, 0, 0)
    m = (-1, 1, 1, 1)
    t = ((1, (0, -1, 1, 1)), (6, z))
    a = ((0, m), (7, z))
    witness = {
        PAIR: [((0, (-1, 1, 1, 0)), (3, z)), ((1, (1, -1, 0, 0)), (2, (1, 0, -1, 0)))],
        TWO: [
            ((1, (1, -1, 0, 0)), (2, (1, 0, -1, 0)), (4, (1, 0, 0, -1))),
            ((0, m), (0, m), (7, z)),
        ],
        THREE: [t, ((3, (1, 0, -1, 0)), (4, (1, 0, 0, -1))), a],
        FOUR: [
            t,
            ((2, (0, 1, -1, 1)), (5, z)),
            a,
            ((3, (2, -1, -1, 0)), (4, (1, 0, 0, -1))),
        ],
    }
    for eq, rows in witness.items():
        assert len({add(B[i] for i, c in row) for row in rows}) == 1
        assert min(sum(min(dot(b, c) for i, c in row) for row in rows) for b in B) == 0
        v = add(
            (d,) + tuple(x * y for x, y in zip(h, B[i][1:])) + h
            for row in rows
            for i, (d, *r) in row
            for h in (tuple(r),)
        )
        assert v == eq


def price(u):
    # Reference signed column linear in u so all the costs are affine.
    idx, adj = BASIS[0]
    base = [0] * 8
    for j, a in zip(idx, adj):
        base[j] = dot(a, u)
    t = []
    for s in columns(u):
        z = [a - b for a, b in zip(s, base)]
        a = z[0]
        h = (z[1] - a, z[2] - a, z[4] - a)
        assert all(dot((a,) + h, b) == e for b, e in zip(B, z))
        t.append((a, h))
    return tuple(
        tuple((a,) + tuple(v * k for v, k in zip(h, b[1:])) + h for a, h in t)
        for b in B
    )


def arrangement():
    hyper = {standard(perp(*x)) for x in combinations(B, 3)}
    bases = tuple(bases_and_inverses(B))
    for v in sorted({standard(perp(*t)) for t in combinations(hyper, 3)}):
        if not v[0] or min(v) < 0 or max(v) > v[0]:
            continue
        feasible = set()
        for I, adj in bases:
            k = [dot(a, v) for a in adj]
            if min(k) >= 0:
                w = [0] * 8
                for i, x in zip(I, k):
                    w[i] = x
                assert add(scale(x, b) for x, b in zip(w, B)) == scale(2, v)
                feasible.add(tuple(w))
        assert feasible
        yield v, sorted(feasible)


def relabel(r, pi):
    return (r[0],) + tuple(r[a + i] for a in (1, 4) for i in pi)


PERMS = list(permutations(range(3)))


def trans(r):
    return min(relabel(r, pi) for pi in PERMS)


def channel_vertices(required):
    V = [
        primitive((2,) + tuple(z[i] for i in range(2) for z in t))
        for t in product(((0, 0), (2, 0), (0, 1)), repeat=3)
    ]
    base = [(0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0), (1, -1, 0, 0, -2, 0, 0)]
    H = sorted({relabel(r, pi) for pi in PERMS for r in base})
    for row in required:
        for q in sorted({relabel(row, pi) for pi in PERMS}):
            s = [dot(r, q) for r in V]
            act = [{j for j, a in enumerate(H) if dot(r, a) == 0} for r in V]
            T = {r for r, m in zip(V, s) if m >= 0}
            for i, x in enumerate(V):
                if s[i] <= 0:
                    continue
                for j, y in enumerate(V):
                    if s[j] >= 0:
                        continue
                    common = act[i] & act[j]
                    if rank([H[h] for h in common]) < 5:
                        continue
                    T.add(primitive(tuple(s[i] * b - s[j] * a for a, b in zip(x, y))))
            V = sorted(T)
            H.append(q)
    assert all(dot(r, h) >= 0 for r in V for h in H)
    assert all(rank([r for r in V if not dot(r, h)]) == 6 for h in H)
    return V


def noise(R, C):
    sharpness()
    A = list(arrangement())
    assert len(A) == 35 and sum(len(W) for _, W in A) == 146
    f = {u: price(u) for u in R}
    safe = set()
    for k, required in [(0, [PAIR, THREE, FOUR]), (3, [PAIR, THREE]), (2, [PAIR, TWO])]:
        V = channel_vertices(required)
        reps = set(map(trans, V))
        tests = (
            [tuple((r,) for r in c) for c in C]
            if not k
            else [p for c in C for p in partitions(c, k)]
        )
        blocks = {g for p in tests for g in p}
        print(
            "channels",
            k or "any",
            "vertices",
            len(V),
            "representatives",
            len(reps),
            "partitions",
            len(tests),
        )
        # Safe for more settings implies safe for fewer. Nontrivial checks
        # are done at the additional vertices, including all biased types.
        for v in sorted(reps - safe):
            costs = {
                u: tuple(min(dot(coeff, v) for coeff in cols) for cols in f[u])
                for u in R
            }
            vals = {g: add(scale(m, costs[u]) for u, m in g) for g in blocks}
            for z, W in A:
                loss = {g: min(dot(p, w) for w in W) for g, p in vals.items()}
                assert all(sum(loss[g] for g in p) >= 0 for p in tests)
            safe.add(v)
    p = (4, 1, 2, 2, 0, 1, 1)
    assert p in channel_vertices([PAIR, THREE])
    assert dot(relabel(FOUR, (2, 1, 0)), p) < 0


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--facets", action="store_true")
    parser.add_argument("--ridges", action="store_true")
    parser.add_argument("--neighbors", type=int, default=-1)
    args = parser.parse_args()
    R = directions()
    C = list(all_circuits(R))
    L = leaders(R, C)
    print("rays, positive circuits, circuit orbits", len(R), len(C), len(L))
    assert (len(R), len(C), len(L)) == (22, 167, 15)
    found = facets(L)
    keys = sorted(found)
    assert len(keys) == 159
    vertices(keys, found, args.facets)
    ridges(keys, args.neighbors, args.ridges)
    noise(R, C)
    print(json.dumps({"interval": [str(len(keys))] * 2}))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
