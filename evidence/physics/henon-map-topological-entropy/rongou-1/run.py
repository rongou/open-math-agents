"""Entropy of the classical Hénon map. SPDX-License-Identifier: Apache-2.0.

Modified from #295224 (7b1597c4d116856cd09eafea264cb13c192d4fdc),
which extends #294639, #286633, #280191, #270634, #263399 and #261688.
See the accompanying README for attribution and the analytic argument.
Changes include directional prefix bounds and their infinite continuation,
length-specific completion costs and tridiagonal interval elimination.
"""

import json
from fractions import Fraction as Q
from math import isqrt

import numpy as np

LO = "0.46469925638150530472874437751318275375134370866588181847733776333828420806284360035578904685950136768245149775"
HI = "137906597/232000000"
S = 10**8
RHO = 65427100
KAPPA = 54557000
ALPHA = 0
BETA = 7500000
LAG = 6
LEVEL = 12


def series(x, n):
    assert x >= 0
    p = u = Q(1)
    for j in range(1, n + 1):
        u = u * x / j
        p += u
    return p, u


def exp_lower(x, n=56):
    return series(x, n)[0]


def exp_hi(x, steps):
    # 0<=x<(steps+2)/2
    assert 0 <= 2 * x < steps + 2
    p = u = Q(1)
    for j in range(1, steps + 1):
        u = u * x / j
        p += u
    return p + 2 * u * x / (steps + 1)


def det_sign(a):
    d = 1
    # fraction free elimination
    n = len(a)
    for k in range(n - 1):
        pivot = a[k][k]
        assert pivot != 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                y = a[i][j] * pivot - a[i][k] * a[k][j]
                assert y % d == 0
                a[i][j] = y // d
        d = pivot
    return a[-1][-1]


def calc_tower(n):
    # compressed tower of Newhouse et al., equations (11), (12).
    r = (2, 2, 2, 2, 5, 5, 6, 5, 2, 2, 6, 7, 6)
    rows = (
        "1111110000110",
        "0000000100001",
        "0000000010000",
        "0000000001000",
        "1120000000000",
        "1100000000000",
        "2000000000000",
        "2220000000000",
        "0000000011000",
        "1111111100000",
        "2222200000000",
        "2220000000000",
        "2222200000000",
    )
    assert len(r) == len(rows) == 13 and sum(r) == 52 and all(len(i) == 13 for i in rows)

    def test(x, y):
        return (
            det_sign(
                [
                    [x**k * (i == j) - int(s) * y**k for j, s in enumerate(row)]
                    for i, (k, row) in enumerate(zip(r, rows))
                ]
            )
            < 0
        )

    x = Q(n)
    d = 10**115
    v = int(d * exp_hi(x, 96)) + 1
    assert test(v, d)
    return v


poly = [(-1330, 420), (1320, 133), (1245, -140), (-1060, -500)]


def markers(d, x, z, outer):
    out = np.ones(len(x), dtype=bool)
    for (a, b), (c, e) in zip(poly, poly[1:] + poly[:1]):
        h, k = c - a, e - b
        if outer:
            out &= h * (300 * (z + (h < 0)) - d * b) - k * (1000 * (x + (k > 0)) - d * a) <= 0
        else:
            out &= h * (300 * (z + (h > 0)) - d * b) - k * (1000 * (x + (k < 0)) - d * a) < 0
    return out


def graph(K=10, start=5, outside=False):
    R = 3 * (1 << start) // 2
    x, z = np.mgrid[-R:R, -R:R].reshape(2, -1).astype(np.int64)
    for k in range(start, K + 1):
        d = 1 << k
        R = 3 * d // 2
        span = 2 * R
        if k > start:
            x = np.repeat(2 * x, 4) + np.tile([0, 0, 1, 1], len(x))
            z = np.repeat(2 * z, 4) + np.tile([0, 1, 0, 1], len(z))
        good = ~markers(d, x, z, False) if outside else markers(d, x, z, True)
        tag = np.sort((x[good] + R) * span + (z[good] + R))
        x = tag // span - R
        z = tag % span - R
        xl = np.minimum(x**2, (x + 1) ** 2)
        xh = np.maximum(x**2, (x + 1) ** 2)
        l = (10 * d * d + 3 * d * z - 14 * xh - 1) // (10 * d)
        h = (10 * d * d + 3 * d * (z + 1) - 14 * xl) // (10 * d) + 1
        cnt = h - l
        f = np.repeat(np.arange(len(x)), cnt)
        y = np.repeat(l - cnt.cumsum() + cnt, cnt) + np.arange(cnt.sum())
        nxt = (y + R) * span + (x[f] + R)
        g = np.minimum(len(x) - 1, np.searchsorted(tag, nxt))
        ok = tag[g] == nxt
        f = f[ok]
        g = g[ok]
        while True:
            a = np.bincount(g, minlength=len(x)) > 0
            b = np.bincount(f, minlength=len(x)) > 0
            ok = a[f] & b[g]
            if ok.all():
                break
            f = f[ok]
            g = g[ok]
        keep = a & b
        p = keep.cumsum() - 1
        f = p[f]
        g = p[g]
        x = x[keep]
        z = z[keep]

    return x, z, f, g


def trap():
    vertices = [(Q(x, 1000), Q(y, 1000)) for x, y in poly]
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    for (x, y), (u, v) in edges:

        def side(a, b, x=x, y=y, u=u, v=v):
            return (u - x) * (b - y) - (v - y) * (a - x)

        assert sum(side(*p) < 0 for p in vertices) == 2
        for (a, b), (c, d) in edges:

            def image(t, a=a, b=b, c=c, d=d, side=side):
                h = a + t * (c - a)
                return side(1 + b + t * (d - b) - Q(7, 5) * h * h, Q(3, 10) * h)

            f = image(0)
            A = (image(1) + image(-1)) / 2 - f
            B = image(1) - f - A
            assert max(f, image(1)) < 0
            if A < 0 and 0 < -B / (2 * A) < 1:
                assert image(-B / (2 * A)) < 0


def geometry():
    trap()
    out, _, _, _ = graph(5, outside=True)
    assert len(out) == 3 and 2 * (int(out.max()) + 1) < -(1 << 5)
    d = 1 << LEVEL
    x, z, f, g = graph(LEVEL)
    assert len(x) == 317622 and len(f) == 974424
    assert 10 * x.min() >= -13 * d and 10 * (x.max() + 1) <= 13 * d
    assert np.all(z[g] == x[f])

    return x, z, f, g


def log_fixed(a, b):
    # Bounds on S**2 times ln(a/b), for 1 <= a/b <= 2.
    assert b <= a <= 2 * b
    g, h = a - b, a + b
    s = S * S
    g2 = g * g
    h2 = h * h
    low = high = 0
    u, v = s * g // h, -(-s * g // h)
    for j in range(1, 24, 2):
        low += u // j
        high -= (-v) // j
        u = u * g2 // h2
        v = -(-v * g2 // h2)
    return 2 * low, 2 * high + 3 * v


LL, LU = log_fixed(2, 1)


def log_up(a, b):
    # Return an integer upper bound on S times ln(a/b).
    assert a > 0 and b > 0
    k = a.bit_length() - b.bit_length()
    a <<= max(-k, 0)
    b <<= max(k, 0)
    if a < b:
        a *= 2
        k -= 1
    return -(-(log_fixed(a, b)[1] + k * (LU if k >= 0 else LL)) // S)


def one(i, d):
    x = max(abs(i), abs(i + 1))
    x = 100 * x + d  # add 0.01 for the complex disk
    d *= 100
    h = 14 * x
    return log_up((h + isqrt(h * h + 30 * d * d) + 1), 10 * d)


def signmetric(x, z):
    if x < 0 <= z:
        return 26
    if z < 0 <= x:
        return -36
    return 0


def weight(x, z, y, d):
    # X coordinates in units of 1/m. Matrix denominators are 10*m.
    m = d * d
    scale = 10 * m
    h = d * x
    l = d * y
    coords = [(h, h + d), (l, l + d)]
    # enclose x_2,x_3,x_4
    for _ in range(3):
        (a, b), (c, e) = coords[-2:]
        low = (scale * m + 3 * m * a - 14 * max(c * c, e * e)) // scale
        x0 = min(max(0, c), e)
        high = -((-scale * m - 3 * m * b + 14 * x0 * x0) // scale)
        # for the final sign even an empty overapproximation can be left loose
        coords.append((low, high))
    p = signmetric(x, z)
    end = {signmetric(i, j) for i in coords[4] for j in coords[3]}
    v = 0
    mat = [(1, 0, 0, 1)]
    for aa, bb in coords[:4]:
        q = max(aa, min(bb, -m // 4))
        v += 14 * q * q + 7 * m * q - 10 * m * m
        mat = [
            (-28 * j * A + 3 * m * C, -28 * j * B + 3 * m * D, scale * A, scale * B)
            for j in (aa, bb)
            for A, B, C, D in mat
        ]
    mx = 0
    # Impose the trace bound on every corner of the four intervals.
    for A, B, C, D in mat:
        e = (
            30 * (100 * A * A + 30 * C * C)
            - 2 * p * (100 * A * B + 30 * C * D)
            + 100 * (100 * B * B + 30 * D * D)
        )
        h = 2 * (30 * A * C - p * (A * D + B * C) + 100 * B * D)
        for q in end:
            mx = max(mx, e + q * h)
    f = log_up(mx, (3000 - p * p) * scale**8)
    # W = log(norm)/4 - kappa*sum(f)/4 - rho
    w = -((-f + 2 * (KAPPA * v // (10 * m * m))) // 8) - RHO
    # A second bound from the positive half line avoids loss at the saddle.
    if p == 0 and end == {0} and all(a >= 0 for a, b in coords[:4]):
        w = min(0, w)
    return w


def potentials(x, f, g, d, w, beta, alpha, s=4, iters=100):
    # memory l=0,1,...,s-1 is the number of previous consecutive
    # positive (x>=1/2) steps, capped at s-1.
    bad = 2 * x[f] < d
    ii = f[bad]
    jj = g[bad]
    ww = w[bad]
    ff = f[~bad]
    gg = g[~bad]
    vv = w[~bad]
    u = np.zeros((s, len(x)), dtype=np.int64)
    for i in range(iters):
        r = np.zeros_like(u)
        out = np.zeros(len(x), np.int64)
        np.maximum.at(out, ii, ww + u[0, jj] + beta + alpha)
        r[:-1] = np.maximum(0, out - alpha)
        r[-1] = out
        for j in range(s):
            np.maximum.at(r[j], ff, vv + u[min(s - 1, j + 1), gg] + (beta if j < s - 1 else 0))
        if np.all(r <= u):
            return (i, u.max())
        u = r
    return (iters, u.max())


def growth(x, z, f, g):
    d = 1 << LEVEL

    # Four-step norm, with the memory of low coordinates.
    w = np.array(
        [weight(int(i), int(j), int(l), d) for i, j, l in zip(x[f], z[f], x[g])],
        dtype=np.int64,
    )
    assert abs(w).max() < 2 * S
    rounds, m = potentials(x, f, g, d, w, BETA, ALPHA, LAG, 100)
    assert rounds < 100 and m < 132000000
    print("Boxes, edges, potential sweeps, scaled maximum", len(x), len(f), rounds, int(m))

    return w


def constants():
    # For x>=0, log(one-step norm) minus kappa * f(x) is concave.
    # Tangent at x=0.63135 with the exact quadratic correction.
    a, b, t, k = Q(7, 5), Q(3, 10), Q(63135, 100000), Q(KAPPA, S)
    h = (a * t) ** 2 + b
    v = isqrt(h.numerator * S**4 // h.denominator)
    y0, y1 = Q(v, S * S), Q(v + 1, S * S)
    assert y0 * y0 <= h <= y1 * y1
    lam = a * t + y1
    slope = max(abs(a / y - k * (2 * a * t + 1 - b)) for y in (y0, y1))
    top = Q(log_up(lam.numerator, lam.denominator), S) - k * (a * t * t + (1 - b) * t - 1)
    rho = Q(RHO, S)
    assert top + slope * slope / (4 * k * a) < rho
    assert exp_hi(rho, 32) < Q(193, 100)
    assert exp_hi(k * Q(338, 100), 32) < 7


FINE = 13
SHORT = 32
LAST = 206
RATE = 7900000
MINREM = 12
NEG = -1000 * S


def neighbours(f, g, mask):
    return np.bincount(f[mask[g]], minlength=len(mask)) > 0


def highs(f, g, high, count):
    ok = np.ones_like(high)
    for _ in range(count):
        ok = neighbours(f, g, high & ok)
    return ok


def two(i, j, d):
    # Squared Frobenius bound after star conjugation, scale (1000*d)^4.
    t = 1000 * d
    a = max(abs(i), abs(i + 1)) * 2800
    b = max(abs(j), abs(j + 1)) * 2800
    h = 28 * d
    diag = 3 * t * t // 10
    corner = max(abs(2800**2 * k * r + diag) for k in (i, i + 1) for r in (j, j + 1))
    u = corner + h * (a + b + h)
    v = u * u + diag * ((a + h) ** 2 + (b + h) ** 2 + diag)
    # Det has modulus .09 even in the perturbed complex product.
    z = v * v - 4 * diag**4
    assert z >= 0
    return -(-log_up(v + isqrt(z) + 1, 2 * t**4) // 2)


def twins(x, f, g, d):
    axis = np.arange(-3 * d // 2, 3 * d // 2)
    L = np.array([one(int(i), d) for i in axis], dtype=np.int64)[x + 3 * d // 2]
    W = np.array([two(int(i), int(j), d) for i, j in zip(x[f], x[g])], dtype=np.int64)
    assert abs(L).max() < 2 * S and abs(W).max() < 4 * S
    return L, W


def relax(L, W, f, g, rate):
    u = np.maximum(0, L - rate)
    for it in range(120):
        q = np.full(len(L), NEG, dtype=np.int64)
        np.maximum.at(q, f, u[g])
        assert q.min() >= 0
        v = np.maximum(0, L - rate)
        np.maximum.at(v, f, np.minimum(L[f] + u[g] - rate, W + q[g] - 2 * rate))
        if np.all(v <= u):
            return it, int(u.max())
        u = v
    return 120, int(u.max())


def two_step(x, f, g, d):
    L, W = twins(x, f, g, d)
    rate = 68000000
    it, cost = relax(L, W, f, g, rate)
    assert it < 120 and exp_hi(Q(cost, S), 40) < 5
    print("Paired growth", it, cost)
    return L, W


def compact(x, f, g):
    mask = x >= 2048
    t = np.full((6, len(x)), -1, dtype=np.int64)
    a = ~mask
    vc = []
    for i in range(6):
        u = np.flatnonzero(a)
        vc.append(u)
        a = mask & neighbours(f, g, a)
    cells = np.concatenate(vc)
    h = np.repeat(np.arange(6), list(map(len, vc)))
    t[h, cells] = np.arange(len(h))
    fm = []
    gm = []
    for i in range(6):
        for j in range(6) if i == 0 else [i - 1]:
            F = t[i, f]
            G = t[j, g]
            ok = (F >= 0) & (G >= 0)
            fm.append(F[ok])
            gm.append(G[ok])
    F = np.concatenate(fm)
    G = np.concatenate(gm)
    off = np.where(np.bincount(F, minlength=len(cells)) == 0)[0]
    F = np.r_[F, off]
    G = np.r_[G, np.full(len(off), len(cells))]
    y = np.argsort(F, kind="stable")
    F = F[y]
    G = G[y]
    index = np.r_[0, 1 + np.flatnonzero(F[1:] != F[:-1])]
    assert np.array_equal(F[index], np.arange(len(h)))
    end = ~mask & highs(f, g, mask, 6)
    return cells, t, G, index, end[cells] & (h == 0)


DIR = (-10, -6, -4, -2, -1, 0, 1, 2, 4, 6, 10)
UNIT = 1 << 27
FAC = 1 << 20


def rays(x, d):
    # Rational directions (q/2,1) and (1,0). Matrix action near a bin midpoint.
    key = []
    grid = np.array(DIR, dtype=np.int64)
    assert d == 4096 and abs(x).max() < 5400

    def ceil(a, b):
        return -((-a) // b)

    for q in (*DIR, None):
        if q == 0:
            key.append(None)
            continue
        k = abs(q) if q else 2
        den = 5 * d * (abs(q) if q else 1)
        num = -14 * (2 * x + 1) * (abs(q) if q else 1)
        if q:
            num += 6 * d if q > 0 else -6 * d
        assert (num >= den * grid[0]).all() and (num <= den * grid[-1]).all()
        j = np.searchsorted(grid * den, num, side="right").clip(1, len(grid) - 1) - 1
        a = num - grid[j] * den
        b = grid[j + 1] * den - num
        left = ceil(k * 8 * FAC * b, 29 * (a + b))
        right = ceil(k * 8 * FAC * a, 29 * (a + b))
        assert left.min() >= 0 and right.min() >= 0 and max(left.max(), right.max()) < 3 * FAC
        error = [ceil(k * 8 * FAC * 14 * (2 * d + p), 29 * 5 * 2 * d * p) for p in (100, 500, 4000)]
        assert 0 < min(error) <= max(error) < FAC
        key.append((j * len(x) + np.arange(len(x)), left, right, error))
    return key


def fan_bounds(x, f, g, start, until):
    cells, states, edges, idx, end = compact(x, f, g)
    d = 4096
    K = rays(x[cells], d)
    points = np.flatnonzero(start > NEG // 2)
    at = states[0, points]
    assert (at >= 0).all()
    raynorm = np.array(
        [1 + isqrt(((5 * q * q + 6) * UNIT**2) // 20) for q in DIR] + [UNIT], dtype=np.int64
    )
    z = DIR.index(0)
    u = end[None, :] * raynorm[:, None]
    # Physical suffix length r. A missing suffix is encoded by all zeros.
    data = {}
    assert LEVEL == 12 and until == 206 and z == 5 and len(cells) < 6 * 10**6
    previous = None
    for r in range(1, until - 3):
        assert 0 <= u.min() and u.max() < 1 << 34
        v = (
            u.copy()
            if r == 1
            else np.maximum.reduceat(np.pad(u, ((0, 0), (0, 1)))[:, edges], idx, axis=1)
        )
        assert v.max() < 1 << 34
        t = 0 if r <= 3 else 1 if r <= 7 else 2
        mult = (1, 5, 40)[t]
        w = v.ravel()
        for k, jet in enumerate(K):
            if jet is None:
                p = v[-1] * ceildiv(24 * FAC, 145)
            else:
                a, L, R, e = jet
                p = w[a] * L + w[a + len(cells)] * R + v[-1] * e[t]
            base = ceildiv(mult * int(raynorm[k]) * 16**r, 29**r)
            u[k] = np.where(v[-1] > 0, np.maximum(base, (p + FAC - 1) >> 20), 0)
        if r == until - 4:
            # From length 201 to 202 even the rounded recurrence
            # is decreasing. The empty-prefix term is nonincreasing.
            assert previous is not None and np.all(u <= previous)
            assert previous.max() < 2 * UNIT
            print("Directional continuation", r, int(previous.max()), int(u.max()), flush=True)
            break
        if r == until - 5:
            previous = u.copy()
        if r + 5 > SHORT:
            groups = {}
            for i, a, b in zip((x[points] // 3).tolist(), u[-1, at].tolist(), u[z, at].tolist()):
                if a > 0:
                    groups[i] = max(groups.get(i, 0), 3 * a * a + 10 * b * b)
            data[r + 5] = {
                i: ceildiv(log_up(p * 29 ** (2 * r), 3 * UNIT**2 * 16 ** (2 * r)), 2)
                for i, p in groups.items()
            }
        if r % 25 == 0:
            print("Length, maximum normalized amplitude", r, int(u.max()), flush=True)
    return data


def coarse(x, z, f, g, w):
    d = 1 << LEVEL
    high = 2 * x >= d

    def propagate(a, src, dst, cost):
        out = np.full(len(x), NEG, dtype=np.int64)
        np.maximum.at(out, dst, a[src] + cost)
        return out

    # W at the last low and following step. Require six following highs.
    end = np.where(high & highs(f, g, high, 4), 0, NEG)
    end = propagate(end, g, f, w)
    end[~high] = NEG
    end = propagate(end, g, f, w)
    end[high] = NEG
    paths = [end]
    start = np.where(highs(g, f, high, 1), 0, NEG)
    for i in range(5):
        start = propagate(np.where(high, start, NEG), f, g, w if i else 0)
    start[high] = NEG
    first = np.flatnonzero(start > NEG // 2)

    two_step(x, f, g, d)  # arbitrary end segments
    amplitudes = fan_bounds(x, f, g, start, LAST)
    out = {}
    U0 = np.full((6, len(x)), NEG, dtype=np.int64)
    for m in range(6, LAST + 1):
        if m >= MINREM:
            for i, bnd in enumerate(paths):
                np.maximum(U0[i], bnd + RATE * (m - 4), out=U0[i])
        scores = start[first] + paths[0][first]
        ok = scores > NEG // 2
        if ok.any():
            assert m not in (6, 7, 8, 10)
            cells = first[ok]
            if m > SHORT:
                bins = {}
                for k, score in zip(x[cells].tolist(), scores[ok].tolist()):
                    a = k // 3
                    bins[a] = max(bins.get(a, NEG), score)
                assert bins.keys() == amplitudes[m].keys()
                out[m] = {k: (-p, amplitudes[m][k]) for k, p in bins.items()}
        else:
            assert m in (6, 7, 8, 10)
        # Paths grouped by number of initial consecutive high cells.
        candidates = [propagate(a, g, f, w) for a in paths]
        paths = [np.where(high, NEG, np.maximum.reduce(candidates))]
        paths += [np.where(high, a, NEG) for a in candidates[:5]]
    gap = max(
        int(np.where(path > NEG // 2, path + RATE * (LAST - 3) - U0[i], NEG).max())
        for i, path in enumerate(paths)
    )
    print("Continuation, iterations, extension slack", RATE, LAST, -gap, flush=True)
    U = np.maximum.accumulate(U0, axis=0)[::-1]
    # Reachable new suffixes are dominated by the normalized envelope.
    # This makes it valid for every larger length, by monotonicity.
    assert gap <= 0
    assert (U[0, first] + start[first]).max() + 4 * RATE <= 3400000
    assert set(out) == set(range(SHORT + 1, LAST + 1))
    return out, U, start


CAP = 7


# Integer matrix products in the star metric. At a fixed layer every
# interval entry has a common implicit denominator (10*d)^steps.
def join(table, key, val):
    old = table.get(key)
    if old is None:
        table[key] = val
    else:
        matrix, potential = val
        table[key] = (
            tuple((min(l, a), max(u, b)) for (l, u), (a, b) in zip(matrix, old[0])),
            max(potential, old[1]),
        )


def extend(M, k, d, left):
    a, b, c, e = M

    def times(v, w, r):
        lo, hi = v
        return lo * w * r, hi * w * r

    def update(v, w, scale):
        vals = [-28 * t * u for t in (k, k + 1) for u in v]
        return min(vals) + scale * d * w[0], max(vals) + scale * d * w[1]

    if left:
        return update(a, c, 3), update(b, e, 3), times(a, 10, d), times(b, 10, d)
    return update(a, b, 10), times(a, 3, d), update(c, e, 10), times(c, 3, d)


def product_log(early, late, d, steps):
    a, b, c, e = early
    A, B, C, D = late

    def dot(u, v, w, t):
        i = [s * r for s in u for r in v]
        j = [s * r for s in w for r in t]
        return max(abs(min(i) + min(j)), abs(max(i) + max(j)))

    u, v, w, t = dot(A, a, B, c), dot(A, b, B, e), dot(C, a, D, c), dot(C, b, D, e)
    return log_up(30 * u * u + 100 * v * v + 9 * w * w + 30 * t * t, 30 * (10 * d) ** (2 * steps))


def chains(cells, edges, x, z, d, m, past, future):
    one = ((1, 1), (0, 0), (0, 0), (1, 1))
    # Negative initial U or positive terminal U, in units of 1/(10*d).
    u = lambda j: 10 * int(x[j]) + 3 * int(z[j])
    out = {}
    for i in range(1, 5):
        e = i + 4 * ((m - i) // 4 + 1)
        assert m + 1 <= e <= m + 4
        early, late = {}, {}
        for a in range(1, CAP + 1):
            good = {v for v in cells[0] if past[a][v]}
            for j in range(i):
                good = {v for t, v, _ in edges[j] if t in good}
            table = {v: (one, -u(v)) for v in good}
            for j in range(i, 5):
                new = {}
                pp = {v: (extend(M, int(x[v]), d, True), p) for v, (M, p) in table.items()}
                for t, v, _ in edges[j]:
                    if t in pp:
                        join(new, v, pp[t])
                table = new
            early[a] = table
        for b in range(1, CAP + 1):
            good = {v for v in cells[m + 4] if future[b][v]}
            for j in range(m + 3, e - 1, -1):
                good = {t for t, v, _ in edges[j] if v in good}
            table = {v: (one, u(v) + 13) for v in good}
            for j in range(e - 1, 4, -1):
                new = {}
                for t, v, _ in edges[j]:
                    if v in table:
                        join(new, t, table[v])
                table = {v: (extend(M, int(x[v]), d, False), p) for v, (M, p) in new.items()}
            late[b] = table
        for a, pre in early.items():
            for b, post in late.items():
                scores = out.setdefault((a, b), {})
                for v in pre.keys() & post.keys():
                    A, U = pre[v]
                    B, V = post[v]
                    l = product_log(A, B, d, e - i)
                    scores.setdefault(v, []).append(l - 2 * ((-KAPPA * (U + V)) // (10 * d)))
    return {
        key: {v: -((-sum(q)) // 8) - m * RHO for v, q in row.items() if len(q) == 4}
        for key, row in out.items()
    }


def short_products(x, z, f, g):
    d = 1 << FINE

    assert len(x) == 751938 and len(f) == 2323969
    assert np.all(z[g] == x[f])
    high = 2 * x >= d

    # masks(t) tests t neighboring highs followed by a low in direction (f,g).
    def runs(f, g, extra):
        mask = ~high
        out = {}
        for i in range(CAP + extra - 1):
            mask = neighbours(f, g, mask)
            if i >= extra:
                out[i - extra + 1] = mask
            mask = high & mask
        out[CAP] = highs(f, g, high, CAP + extra - 1)
        return out

    # At local time 0 the previous n positions are high. At m+4 the next
    # n are high, since m through m+4 already count toward n+5.
    past = runs(g, f, 1)

    past_any = highs(g, f, high, 1)
    future_any = high & highs(f, g, high, 4)
    after = runs(f, g, 1)

    out = {}
    for m in [9, 11]:
        end = m + 4
        # Index 5 is the first low. Index m-1 is the last low.
        rows = [
            high if i < 5 or i >= m else ~high if i == 5 else np.ones_like(high) for i in range(end + 1)
        ]
        rows[0] = rows[0] & past_any
        rows[m - 1] = ~high
        rows[m + 1] = future_any
        rows[m + 4] = high & highs(f, g, high, 1)
        for i in reversed(range(end)):
            rows[i] = rows[i] & neighbours(f, g, rows[i + 1])
        for i in range(1, end + 1):
            rows[i] = rows[i] & neighbours(g, f, rows[i - 1])
        edges = []
        for i in range(end):
            layer = []
            for t in np.flatnonzero(rows[i][f] & rows[i + 1][g]).tolist():
                u, v = int(f[t]), int(g[t])
                layer.append((u, v, 0))
            edges.append(layer)
        cells = [np.flatnonzero(r).tolist() for r in rows]
        table = chains(cells, edges, x, z, d, m, past, after)
        out[m] = table
    return out


# All scalar coordinates are enclosed in units 1/B.
B = 1 << 32


def tighten(lo, hi, z):
    m = 4 + len(lo)
    b = B >> 13
    big = (13 * B + 9) // 10
    L = [-big] + [B // 2] * 6 + [v * b for v in lo] + [B // 2] * 5 + [0]
    H = [big] * 7 + [v * b for v in hi] + [big] * 6
    L[6] = max(L[6], z[0] * b)
    H[6] = min(H[6], z[1] * b)
    for sweep in range(5):
        for j in range(m + 1, 6, -1):
            x = max(abs(L[j]), abs(H[j]))
            y = max(0, L[j], -H[j])
            L[j + 1] = max(L[j + 1], (10 * B * B + 3 * B * L[j - 1] - 14 * x * x) // (10 * B))
            H[j + 1] = min(H[j + 1], -((-10 * B * B - 3 * B * H[j - 1] + 14 * y * y) // (10 * B)))
        for j in range(m + 7, 0, -1):
            if L[j] >= 0 or H[j] <= 0:
                a = (10 * B + 3 * L[j - 1] - 10 * H[j + 1]) * B // 14
                b = (10 * B + 3 * H[j - 1] - 10 * L[j + 1]) * B // 14
                if b < 0:
                    return None
                v = isqrt(max(0, a))
                w = isqrt(b) + 1
                if L[j] < 0:
                    v, w = -w, -v
                L[j] = max(L[j], v)
                H[j] = min(H[j], w)
        if any(v > w for v, w in zip(L, H)):
            return None
    return list(zip(L[2:], H[2:]))


def advance(p, q, X):
    # Interval enclosure for .3 q - 2.8 x p.
    a, b = p
    c, d = q
    u, v = X
    z = (a * u, a * v, b * u, b * v)
    return (3 * B * c - 28 * max(z)) // (10 * B), -((28 * min(z) - 3 * B * d) // (10 * B))


def absmax(v):
    return max(-v[0], v[1])


def absmin(v):
    return max(v[0], -v[1], 0)


def tube_price(tube, m):
    # Only [4,m) is needed; the surrounding high steps cost no excess.
    i, end = 4, m
    U = 10 * tube[i][0] + 3 * tube[i - 1][0] - 10 * tube[end][1] - 3 * tube[end - 1][1]
    A, C, D, E = (B, B), (0, 0), (0, 0), (B, B)
    for j in range(i, end):
        A, C = advance(A, C, tube[j]), A
        D, E = advance(D, E, tube[j]), D
    a, c, d, e = map(absmax, (A, C, D, E))
    g = log_up(30 * a * a + 9 * c * c + 100 * d * d + 30 * e * e, 30 * B * B)
    ans = g - 2 * (KAPPA * U // (10 * B))
    return (m - 4) * RHO + (-ans) // 2


def jbound(tube, m):
    A, C, D, E = (B, B), (0, 0), (0, 0), (B, B)
    layers = []
    norm = B
    peak = B
    for i in range(5, m):
        x = tube[i]
        p = 14 * absmax(x)
        L = (p + isqrt(p * p + 30 * B * B)) // 10 + 1
        layers.append((L, norm))
        A, C = advance(A, C, x), A
        D, E = advance(D, E, x), D
        a, c, d, e = map(absmax, (A, C, D, E))
        norm = isqrt((30 * a * a + 9 * c * c + 100 * d * d + 30 * e * e) // 30) + 1
        peak = max(peak, norm)
    J = max(1, (peak + B - 1) // B)

    def check(J):
        e = 0
        for L, D in layers:
            e = -((-L * e) // B) - ((-28 * (D + e) ** 2) // (1000 * J * B))
            if e > J * B * 10000:
                return False
        return norm + e <= J * B

    while not check(J):
        J += (J + 4) // 5
    return J


def make(m, x, z, f, g, d):
    high = 2 * x >= d
    past = highs(g, f, high, 1)
    future = high & highs(f, g, high, 4)
    end = m + 4
    rows = [high if i < 5 or i >= m else ~high if i == 5 else np.ones_like(high) for i in range(end + 1)]
    rows[0] = rows[0] & past
    rows[m - 1] = ~high
    rows[m + 1] = future
    rows[m + 4] = high & highs(f, g, high, 1)
    for i in reversed(range(end)):
        rows[i] = rows[i] & neighbours(f, g, rows[i + 1])
    for i in range(1, end + 1):
        rows[i] = rows[i] & neighbours(g, f, rows[i - 1])
    edges = []
    for i in range(5, m):
        ok = np.flatnonzero(rows[i][f] & rows[i + 1][g])
        edges.append(list(zip(f[ok].tolist(), g[ok].tolist())))
    cells = [set(np.flatnonzero(r).tolist()) for r in rows[5 : m + 1]]
    return cells, edges, {v: int(x[v]) for r in cells for v in r}


def getgraph(c, U, start, kmax, margin, beta):
    x, f, g, w = (c[k] for k in ("x", "f", "g", "w"))
    n = len(x)
    high = 2 * x >= 4096
    assert np.all(f[1:] >= f[:-1]) and kmax == 26 and MINREM <= SHORT + 1 + 5 - kmax
    ix = np.searchsorted(f, np.arange(len(x) + 1))
    # key = (v,count) count consecutive highs before this step
    first = np.flatnonzero(start + U[0] > -4 * beta - margin)
    a = {int(v): int(start[v]) for v in first}
    layers = [a]
    links = []
    for k in range(5, kmax):
        b = {}
        l = []
        for j, val in a.items():
            u = j % n
            mem = j // n
            new = mem + 1 if high[u] else 0
            if new >= 6:
                continue
            for idx in range(ix[u], ix[u + 1]):
                t = int(g[idx])
                z0 = val + int(w[idx]) + beta
                if z0 + U[new, t] > -4 * beta - margin:
                    v = t + n * new
                    if z0 > b.get(v, NEG):
                        b[v] = z0
                    l.append((j, v))
        layers.append(b)
        links.append(l)
        a = b
    rows = [set(a) for a in layers]
    for i in range(len(links) - 1, -1, -1):
        links[i] = [(j, v) for j, v in links[i] if v in rows[i + 1]]
        rows[i] = {j for j, v in links[i]}
    X = {j: int(x[j % n]) for row in rows for j in row}
    prices = [
        {v: -4 * beta - layer[v] - int(U[v // n, v % n]) for v in r} for layer, r in zip(layers, rows)
    ]
    return rows, links, X, prices


def tubes(cells, edges, X, threshold):
    # A disjoint split at one cell layer, then prune in both directions.
    # Every surviving path remains in exactly one child.

    fwd = []
    rev = []
    for links in edges:
        a, b = {}, {}
        for u, v in links:
            a.setdefault(u, []).append(v)
            b.setdefault(v, []).append(u)
        fwd.append(a)
        rev.append(b)

    def branch(r, lo, hi):
        t = max(range(len(r)), key=lambda j: hi[j] - lo[j])
        if hi[t] - lo[t] <= threshold and hi[0] - lo[0] > 24:
            t = 0
        if hi[t] - lo[t] <= threshold and hi[0] - lo[0] <= 24:
            yield (r, lo, hi)
            return
        mid = (hi[t] + lo[t]) // 2
        l = {u for u in r[t] if X[u] < mid}
        for subset in (l, r[t] - l):
            assert 0 < len(subset) < len(r[t])
            R = r[:]
            L = lo[:]
            H = hi[:]

            def fix(i, s):
                R[i] = s
                v = list(map(X.__getitem__, s))
                L[i], H[i] = min(v), max(v) + 1

            fix(t, subset)
            for j in range(t, len(edges)):
                S = {v for u in R[j] for v in fwd[j][u] if v in r[j + 1]}
                if len(S) == len(r[j + 1]):
                    break
                fix(j + 1, S)
            for j in range(t - 1, -1, -1):
                S = {v for u in R[j + 1] for v in rev[j][u] if v in r[j]}
                if len(S) == len(r[j]):
                    break
                fix(j, S)
            yield from branch(R, L, H)

    lo = [min(map(X.__getitem__, r)) for r in cells]
    hi = [max(map(X.__getitem__, r)) + 1 for r in cells]
    yield from branch(cells, lo, hi)


def spans(lo, hi, a):
    T = (-((5 * B + 6) // 7), 0)
    A, D = (B, B), T
    V, W = (0, 0), (B, B)
    eps = [
        (8 * B * 3 ** (k + 5) + 1000 * 14 ** (k + 5) - 1) // (1000 * 14 ** (k + 5))
        for k in range(1, a + 1)
    ]
    sizes = [(hi[0] - lo[0]) * (B // 4096)] * a
    for i in range(1, len(lo)):
        x = (lo[i - 1] * (B // 4096), hi[i - 1] * (B // 4096))
        A, D = advance(A, D, x), A
        V, W = advance(V, W, x), V
        c = absmin(A)
        if c:
            q = absmax(V)
            r = (hi[i] - lo[i]) * (B // 4096)
            for j, e in enumerate(eps):
                sizes[j] = min(sizes[j], (r * B + e * q + c - 1) // c)
    return sizes


CONDITIONED = 56


def completion_costs(c, U, rows, F):
    # Repeat only the early suffix passes. Retain prices at the states
    # reached by the prefix search at time 26, in order of full length.
    x, f, g, w = (c[k] for k in ("x", "f", "g", "w"))
    assert SHORT == 32 and MINREM == 12
    q = np.array(sorted(rows[-1]))
    mem = q // len(x)
    ids = q % len(x)
    R = np.array([-4 * RATE - F[-1][j] for j in q.tolist()]) - U[mem, ids]
    assert (R > NEG // 2).all()
    high = x >= 2048

    def propagate(a):
        out = np.full(len(x), NEG, dtype=np.int64)
        np.maximum.at(out, f, a[g] + w)
        return out

    end = np.where(high & highs(f, g, high, 4), 0, NEG)
    end = propagate(end)
    end[~high] = NEG
    end = propagate(end)
    end[high] = NEG
    paths = [end]
    v = []
    for m in range(6, CONDITIONED - 20):
        if m >= 12:
            sal = np.maximum.accumulate([p[ids] for p in paths], axis=0)[5 - mem, np.arange(len(q))]
            price = -4 * RATE - R - sal - RATE * (m - 4)
            v.append(np.minimum(price, LIMIT))
        u = [propagate(a) for a in paths]
        paths = [np.where(high, NEG, np.maximum.reduce(u))] + [np.where(high, a, NEG) for a in u[:5]]
    assert len(v) == CONDITIONED - SHORT
    return {j: i for i, j in enumerate(q.tolist())}, np.array(v).T


def beam(c, U, start, kmax, cut, margin, beta, a):
    rows, links, X, F = getgraph(c, U, start, kmax, margin, beta)
    K = [735 * 1000**j // 219**j for j in range(a)]
    assert kmax == 26 and beta == RATE and margin == LIMIT
    position, costs = completion_costs(c, U, rows, F)
    rows0 = {}
    for r, lo, hi in tubes(rows, links, X, cut):
        bins = {X[u] // 3 for u in r[0]}
        lower = max(min(P[u] for u in row) for P, row in zip(F, r))
        by_length = np.maximum(lower, costs[[position[v] for v in r[-1]]].min(axis=0)).tolist()
        sizes = spans(lo, hi, a)
        piece = [max(1, (d * k * 4000 + 3 * B - 1) // (3 * B)) for k, d in zip(K, sizes)]
        for z in bins:
            rows0.setdefault(z, []).append((lower, piece, by_length))
    return rows0, K


def edge_signatures(x, f, g):
    """Type masks indexed by graph vertex. f -> g is a forward edge."""
    high = 2 * x >= (1 << FINE)

    def signature(src, dst, extra):
        # From each vertex, visit exactly n+extra consecutive highs
        # and then a low, or an arbitrary continuation for n>=CAP.
        mask = np.zeros_like(x)
        t = ~high
        for j in range(CAP + extra):
            t = neighbours(src, dst, t)
            n = j - extra
            if n >= 1:
                mask[t] |= 1 << (n - 1)
            t = high & t
        mask[highs(src, dst, high, CAP + extra)] |= 1 << (CAP - 1)
        return mask

    return signature(g, f, 5), signature(f, g, 4)


def high_denominator(ell):
    """A lower bound for the continuant on any ell consecutive highs."""
    lo = Q(7, 5)
    assert ell >= 6
    # Pair uses a previous high as well. c_i c_{i+1} >= 2.6656.
    pair = Q(14, 5) ** 2 * Q(34, 100) + Q(3, 10)
    assert Q(1, 2) * Q(115, 100) - Q(7, 5) * Q(1, 2) ** 3 >= Q(34, 100) and Q(68, 100) * Q(115, 100) - Q(
        7, 5
    ) * Q(68, 100) ** 3 >= Q(34, 100)
    assert Q(3, 10) / (Q(14, 5) * Q(13, 10) + Q(3, 14)) >= Q(7, 90)
    return pair ** ((ell - 1) // 2) * lo ** (ell - 2 * ((ell - 1) // 2))


def tight_expand(tube, m):
    """Difference quotient coefficients use bounds on the high-end slopes."""
    # For >=2 highs, c in [1.4,3.64] and all previous fractions
    # in [0,3/14], giving an absolute slope at least 7/27.
    T = (-((5 * B + 6) // 7), -(7 * B // 27))
    A, D = (B, B), T
    V, W = (0, 0), (B, B)
    for i in range(5, m):
        A, D = advance(A, D, tube[i]), A
        V, W = advance(V, W, tube[i]), V

    def end(X, Y):
        coeff = (7 * B // 90, (3 * B + 13) // 14)
        p = [y * c for c in coeff for y in Y]
        return X[0] + (-max(p)) // B, X[1] - min(p) // B

    return absmin(end(A, D)), absmax(end(V, W))


def prices_on_tube(first, last, past, future, table, cache):
    """Omit a type pair only when the corresponding graph paths are absent."""
    before = after = 0
    for v in first:
        before |= int(past[v])
    for v in last:
        after |= int(future[v])
    if table is None and (before, after) in cache:
        return cache[before, after]
    active = []
    for a in range(CAP):
        if not (before & (1 << a)):
            continue
        for b in range(CAP):
            if not (after & (1 << b)):
                continue
            p = NEG
            if table is not None:
                d = table[a + 1, b + 1]
                vals = [-d[v] for v in first if v in d]
                if not vals:
                    continue
                p = min(vals)
            active.append((a, b, p))
    if table is None:
        cache[before, after] = active
    return active


def divide(X, Y):
    a, b = X
    u, v = Y
    if v < 0:
        a, b, u, v = -b, -a, -v, -u
    assert u > 0
    return a * B // (u if a < 0 else v), -((-b) * B // (v if b < 0 else u))


def prod(X, Y):
    l = [a * b for a in X for b in Y]
    return min(l) // B, -(-max(l) // B)


def iv(a, b, d=10):
    return (a * B // d, -((-b) * B // d))


def shoot(tube, m, a, b, iters=5):
    # a,b are actual number of neighboring high steps capped at 12.
    assert 6 <= a <= 12 and 6 <= b <= 12
    left = 5 - a
    last = m + b
    high = iv(5, 13)
    val = {i: high for i in range(left, last)}
    val.update({i: tube[i] for i in range(0, m + 6)})
    for it in range(iters):
        center = {i: sum(x) // 2 for i, x in val.items()}
        center[left - 1] = center[last] = 0
        slope = (0, 0)
        y = iv(-13, 5 if a < 12 else 13)
        rel = {}
        for i in range(left, last):
            c = center[i]
            l, h = val[i]
            den = ((14 * (c + l) + 3 * slope[0]) // 10, -(-(14 * (c + h) + 3 * slope[1]) // 10))
            if den[0] <= 0 <= den[1]:
                return val
            f = 10 * B * (B - center[i + 1]) + 3 * B * center[i - 1] - 14 * c * c
            rhs = ((f + 3 * B * y[0]) // (10 * B), -(-(f + 3 * B * y[1]) // (10 * B)))
            y = divide(rhs, den)
            slope = divide((B, B), den)
            rel[i] = y, slope
        diff = iv(4, 50 if b < 12 else 94, 100)
        for i in reversed(range(left, last)):
            c = center[i]
            l, h = val[i]
            Y, D = rel[i]
            p, q = prod(D, diff)
            l = max(l, c + Y[0] - q)
            h = min(h, c + Y[1] - p)
            if l > h:
                return None
            val[i] = (l, h)
            diff = (l - c, h - c)
    return val


def scores(x, m):
    out = []
    for i in range(4, 0, -1):
        u = 10 * x[i][0] + 3 * x[i - 1][0]
        A, C, D, E = (B, B), (0, 0), (0, 0), (B, B)
        for j in range(i, m + 4):
            A, C = advance(A, C, x[j]), A
            D, E = advance(D, E, x[j]), D
            e = j + 1
            if e < m:
                continue
            a, c, d, z = map(absmax, (A, C, D, E))
            g = log_up(30 * a * a + 9 * c * c + 100 * d * d + 30 * z * z, 30 * B * B)
            U = u - 10 * x[e][1] - 3 * x[j][1]
            p = (e - i) * RHO + KAPPA * U // (10 * B) - (g + 1) // 2
            out.append((i, e, p))
    return (
        sum(max(p for i, e, p in out if i >= j and e <= j + 4 * (1 + (m - j) // 4)) for j in range(1, 5))
        // 4
    )


def short_covers(x, z, f, g, direct):
    cache = {}
    past, future = edge_signatures(x, f, g)
    result = {}
    for m in (9, *range(11, SHORT + 1)):
        cells, edges, X = make(m, x, z, f, g, 1 << FINE)
        boxes = []
        for layers, lo, hi in tubes(cells, edges, X, 320):
            iz = [int(z[u]) for u in layers[0]]
            r = tighten(lo, hi, (min(iz), max(iz) + 1))
            if r is None:
                continue
            # The last low is m-1. Six intervening highs split the cluster.
            if any(all(r[j][0] >= B // 2 for j in range(i, i + 6)) for i in range(6, m - 6)):
                continue
            active = prices_on_tube(layers[0], layers[-1], past, future, direct.get(m), cache)
            if not active:
                continue
            if m <= 16:
                refined = []
                for a, b, p0 in active:
                    xx = shoot(r, m, a + 6, b + 6)
                    if xx is not None:
                        refined.append((a, b, max(p0, scores(xx, m))))
                active = refined
            p = tube_price(r, m)
            u, v = tight_expand(r, m)
            J = jbound(r, m)
            boxes.append((p, J, u, v, r[5][1] - r[5][0], active))
        result[m] = boxes
        print("Length and surviving tubes", m, len(boxes), flush=True)
    return result


def analytic():
    a, b = Q(7, 5), Q(3, 10)
    c, w, r, h = a, Q(19, 1000), Q(2, 1000), Q(75, 100000)
    decay = Q(29, 100)
    assert (5 * r) ** 2 <= b * w * w and (1 + b + 2 * a * w) < c
    assert decay * (c - 2 * a * w - decay) > b
    assert w * decay / (1 - decay) < Q(8, 1000)
    assert (2 * r * b / Q(54, 100) + h) / (c - 1 - b) < Q(31, 1000)
    assert Q(39, 1000) / (1 - w) < Q(4, 100)
    assert exp_hi(Q(4, 100), 24) < Q(105, 100)
    assert Q(6, 1 << FINE) < h and Q(1, 1 << LEVEL) < h
    # U_0 <= 1.19, U_l >= .19 on high stretches of length >= 3.
    assert 1 + b * Q(13, 10) - a * Q(8, 10) ** 2 < Q(1, 2)
    assert 1 + b * Q(8, 10) - a / 4 <= Q(89, 100)
    assert 1 + b / 2 - a * Q(89, 100) ** 2 + b / 2 >= Q(19, 100)
    assert exp_hi(Q(KAPPA, S), 32) < Q(173, 100)
    assert 1 + b / 2 - a * Q(89, 100) ** 2 > Q(4, 100)
    # Chebyshev coefficient and tail bounds, degree m = ceil(l/3)+3.
    lam, y = Q(787, 100), Q(517, 100)
    assert (lam + 1 / lam) / 2 < 4 and Q(193, 100) ** 3 < lam
    assert (4 * r) ** 2 * (1 + decay**2 / b) < Q(91, 10000) ** 2
    tail = (2 * Q(91, 10000) / 6) * Q(173, 100) * Q(193, 100) ** 6 / (lam**6 * h)
    assert tail / (1 - 1 / lam) < Q(2, 1000)
    assert exp_hi(y / 5, 32) < lam
    assert tail * exp_hi(6 * y / 5, 48) / (1 - exp_hi(y / 5, 32) / lam) < Q(118, 100)
    delta, alpha = Q(118, 1000), Q(158, 1000)
    assert Q(525, 1000) + Q(2, 1000) < delta * Q(449, 100)
    # Output bound and disk Schwarz-Pick.
    D, R, q = Q(647, 100) * h, Q(552, 100), Q(183, 1000)
    assert Q(45, 10) + Q(525, 1000) + Q(118, 100) <= Q(6205, 1000)
    assert 2 * Q(8, 1000) + D * c / (c - 1) < Q(4, 100)
    assert exp_hi(Q(4, 100), 32) * Q(6205, 1000) * h < D
    assert (D**2 + b * (D / c + w * decay**5) ** 2) * R**2 < (r * (R**2 - 16)) ** 2
    assert exp_hi(2 * q, 32) < (R + 1) / (R - 1)
    # Weighted length in each small gap and each of the two outer tails.
    g = Q(251, 100)
    assert delta + Q(4, 10) ** 2 / 4 <= alpha
    assert exp_hi(g, 32) * alpha < 2 * (1 - alpha**2)
    assert exp_lower(g) * delta > 1
    assert delta + Q(45, 100) < 1
    assert exp_hi(q * g / Q(45, 100), 32) * (delta + Q(45, 200)) < 1
    # A medium gap has length in [i/100, (i+1)/100].
    for i in range(40, 90):
        B = delta + Q(i + 1, 200) ** 2
        # 2(1-alpha*B) / (B + sqrt(B**2-alpha**2)) >= exp(2*q*g/L)
        t = 2 * (1 - alpha * B) / exp_hi(2 * q * g / Q(i, 100), 32) - B
        assert B >= alpha and t > 0 and t * t > B * B - alpha * alpha
    assert Q(22, 7) ** 2 * (1 / g + 1 / y) < 32 * q
    # The interpolation equation also yields a sharper decay for W:
    # backwards b/(2*a*q_i + a*W_i + R_{i+1}) has positive real part.
    tau = Q(219, 1000)
    assert tau * (c - a * w) > b
    # Scaled case with one or more extra degrees, K <= lambda^extra.
    assert 1 < lam
    scaled_tail = (2 * Q(91, 10000) / 7) * Q(173, 100) * Q(193, 100) ** 6 / (lam**6 * h)
    scaled_ellipse_ratio = exp_hi(y / 6, 32) / lam
    assert scaled_ellipse_ratio < 1
    assert scaled_tail / (1 - 1 / lam) < Q(2, 1000)
    assert scaled_tail * exp_hi(7 * y / 6, 48) / (1 - scaled_ellipse_ratio) < Q(777, 1000)
    scaled_amplitude = Q(605, 100) * h
    assert exp_hi(Q(4, 100), 32) * (Q(45, 10) + Q(525, 1000) + Q(777, 1000)) * h < scaled_amplitude
    assert 2 * Q(8, 1000) + scaled_amplitude * c / (c - 1) < Q(4, 100)
    scaled_radius_sq = scaled_amplitude**2 + b * (scaled_amplitude / c + 735 * w * tau**6) ** 2
    assert scaled_radius_sq * R**2 < (r * (R**2 - 16)) ** 2


GRID = 10**30


def up(x):
    # ceil enclosure on GRID for exp(x). Scale by 256 and square 8 times.
    a, b = abs(x.numerator), 256 * x.denominator
    assert a <= b
    total = term = GRID
    for k in range(1, 22):
        if x >= 0:
            term = -(-(term * a) // (k * b))
        else:
            term = term * a // (k * b)
        total += term
    z = total + term if x >= 0 else -(-(GRID * GRID) // total)
    for _ in range(8):
        z = -(-z * z // GRID)
    return Q(z, GRID)


A_CERT = Q(828, 100)
S_CERT = Q(989, 10000)
VECTOR = [14719217168, 12031078359, 10726419693, 10000000000, 10453113228, 9629655325, 137013136219]
LIMIT = 65000000


def chart_extra(K):
    degree = 1
    while 787**degree < K * 100**degree:
        degree += 1
    return 4 * degree


def ceildiv(x, y):
    assert y > 0
    return -(-x // y)


def exp_unit(x):
    # A grid upper bound. Clipping from below is safe by monotonicity.
    return int(GRID * up(max(x, Q(-100))))


def high_prices():
    t = up(-S_CERT)
    assert 0 < t < 1
    G = []
    H = []
    for a in range(1, CAP + 1):
        if a < CAP:
            weight = t**a
            arc = weight * (4 * ((a + 7) // 3 + 3) - 1)
        else:
            v = t**3
            weight = t**CAP / (1 - t)
            arc = sum(
                t**n * ((4 * ((n + 7) // 3 + 3) - 1) / (1 - v) + 4 * v / (1 - v) ** 2)
                for n in range(CAP, CAP + 3)
            )
        G.append(ceildiv(GRID * arc.numerator, arc.denominator))
        H.append(ceildiv(GRID * weight.numerator, weight.denominator))
    return G, H


def exact_transfer(short, long, cover, K):
    # G and H are in units of 1/GRID, matrix entries in units of 1/GRID^2.
    A, s = A_CERT, S_CERT
    G, H = high_prices()
    T = [[0] * CAP for _ in range(CAP)]
    ids = range(CAP)
    radii = [Q(8, 1000) * Q(3, 10) ** (a + 6) / high_denominator(a + 6) for a in ids]
    delta = [Q(3, 1000) / high_denominator(b + 6) for b in ids]
    for a, k in enumerate(K):
        assert k == 735 * 1000**a // 219**a
    # Precompute a common denominator for each boundary error pair.
    coefficients = {
        (a, b): (
            B * B * delta[b].numerator * radii[a].denominator,
            B * radii[a].numerator * delta[b].denominator,
            delta[b].denominator * radii[a].denominator,
        )
        for a in ids
        for b in ids
    }
    for m, boxes in short.items():
        for p, J, u, v, w, active in boxes:
            assert 0 <= w and w * 1000 <= 3 * B
            weights = {}
            for a, b, p0 in active:
                price = max(p, p0)
                if price not in weights:
                    weights[price] = exp_unit(-s * m - A * Q(price, S))
                span = w
                if u:
                    x0, x1, den = coefficients[a, b]
                    span = min(w, ceildiv(x0 + x1 * v, den * u))
                # Least integer scale giving the optimal number of derivative
                # splits under this type's scale cap.
                splits = ceildiv(J, K[a])
                k = ceildiv(J, splits)
                assert 1 <= k <= K[a] and k * splits >= J
                ordinary = G[a] * J * max(1, ceildiv(span * 4000, 3 * B))
                scaled = G[a] + chart_extra(k) * H[a]
                refined = scaled * splits * max(1, ceildiv(span * k * 4000, 3 * B))
                T[a][b] += weights[price] * min(ordinary, refined)

    # For fixed z and m, take the stronger of each tube's extra price
    # and the group's excess over m * RATE. Store inclusive/exclusive
    # cumulative sums to evaluate all such cuts without re-sorting.
    from bisect import bisect_right

    special = {}
    for z, entries in cover.items():
        ordered = sorted((d, w) for d, w, _ in entries)
        prices = [d for d, _ in ordered]
        count = [[0] * CAP]
        cost = [[0] * CAP]
        for d, pieces in ordered:
            q = exp_unit(-A * Q(d, S))
            count.append([count[-1][a] + pieces[a] for a in ids])
            cost.append([cost[-1][a] + q * pieces[a] for a in ids])
        special[z] = (prices, count, cost)
    unit = [G[a] + chart_extra(K[a]) * H[a] for a in ids]
    discounts = {}
    subtotal = [0] * CAP
    for m, groups in long.items():
        basic = -s * m - A * Q(m * RATE, S)
        for z, (p, j) in groups.items():
            assert type(p) == int and type(j) == int
            val = -s * m - A * Q(p, S)
            full = exp_unit(val) + exp_unit(val + Q(j, S))
            if p >= m * RATE + LIMIT:
                for a in ids:
                    subtotal[a] += G[a] * full
                continue
            v = -s * m - A * Q(m * RATE + LIMIT, S)
            other = exp_unit(v) + exp_unit(v + Q(j, S))
            y = exp_unit(basic)
            x = exp_unit(basic + Q(j, S))
            boxes = [0] * CAP
            if m <= CONDITIONED:
                for _, pieces, prices in cover.get(z, ()):
                    excess = max(p - m * RATE, prices[m - SHORT - 1])
                    if excess >= LIMIT:
                        continue
                    if excess not in discounts:
                        discounts[excess] = exp_unit(-A * Q(excess, S))
                    q = discounts[excess]
                    for a in ids:
                        boxes[a] += q * pieces[a]
            elif z in special:
                prices, count, cost = special[z]
                cut = p - m * RATE
                i = bisect_right(prices, cut)
                q = exp_unit(-A * Q(cut, S))
                boxes = [q * count[i][a] + cost[-1][a] - cost[i][a] for a in ids]
            for a in ids:
                fast = ceildiv(unit[a] * boxes[a] * (x + K[a] * y), GRID * K[a])
                subtotal[a] += min(G[a] * full, G[a] * other + fast)
    assert exp_lower(Q(595, 1000)) > Q(29, 16)
    r = up(Q(595, 1000) - s - A * Q(RATE, S))
    assert 0 < r < 1 and Q(68, 100) - s - A * Q(BETA, S) < 0
    m = LAST + 1
    q = 4000 * 6 * up(Q(595, 1000) * (m - 5) - s * m - A * (Q(RATE, S) * m - Q(34, 1000))) / (1 - r)
    tail = ceildiv(GRID * q.numerator, q.denominator)
    for a in ids:
        for b in ids:
            T[a][b] += subtotal[a] + tail * G[a]
    assert all(v > 0 for v in VECTOR) and all(x >= 0 for row in T for x in row)
    ratios = [
        ceildiv(10**9 * sum(x * w for x, w in zip(row, VECTOR)), v * GRID**2) for row, v in zip(T, VECTOR)
    ]
    print("Transfer ratios in billionths", ratios, flush=True)
    assert max(ratios) < 999000000
    return (A * Q(RHO, S) + s) / (A + 1)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    constants()
    analytic()
    calc_tower(LO)
    x, z, f, g = geometry()
    w = growth(x, z, f, g)
    long, U, start = coarse(x, z, f, g, w)
    cover, K = beam(dict(x=x, f=f, g=g, w=w), U, start, 26, 220, LIMIT, RATE, CAP)
    print("Prefix group incidences", sum(map(len, cover.values())), flush=True)
    del U, start, w, x, z, f, g
    x, z, f, g = graph(FINE)
    direct = short_products(x, z, f, g)
    short = short_covers(x, z, f, g, direct)
    del x, z, f, g
    upper = exact_transfer(short, long, cover, K)
    assert Q(LO) < upper == Q(HI)
    print(json.dumps({"interval": [LO, HI]}))


if __name__ == "__main__":
    main()
