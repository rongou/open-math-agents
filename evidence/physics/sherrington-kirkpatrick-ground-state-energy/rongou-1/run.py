"""A two-sided Parisi enclosure by slope transport and cubic interpolation.

Adapted under Apache-2.0 from moussan, PR 279357, commit
24cf3ef923de280233bfcb87c2c735ca0a02cdbc, in turn adapted from jaykobdetar,
PR 261972, commit c7be4d2f1dfd1eb395527680fae5e4f97a74c49b.
New trial and grids, transported derivatives, weak and roundoff budgets,
survival scaling and third-derivative integration. See README for credits.
"""

import json
from fractions import Fraction as Q
from itertools import pairwise
from math import factorial, isqrt

import numpy as np

# The integer step heights appear below.
T = np.longdouble
LOG2 = T(3465735902799726547) / T(5000000000000000000)
G0 = T(398942280401432678) / T(10**18)
N = 2048
HEIGHT_DEN = 1 << 35
SUB = 4
TDEN = N**3 * 64
OUT = 1 << 56


def exp_small(z):
    # Exact power-of-two scaling after reduction to [-.36,.36].
    k = np.rint(z / LOG2).astype(np.int32)
    a = z - k * LOG2
    assert abs(k).max() <= 180 and abs(a).max() < T(36) / 100
    v = T(1)
    for j in range(18, 0, -1):
        v = 1 + a * v / j
    return np.ldexp(v, k)


def log_value(x):
    f, k = np.frexp(x)
    assert (f >= T(1) / 2).all() and (f < 1).all() and abs(k).max() <= 64
    a = (f - 1) / (f + 1)
    a2 = a * a
    v = T(1) / 45
    for j in range(43, 0, -2):
        v = T(1) / j + a2 * v
    return LOG2 * k + 2 * a * v


def normal_cdf(x):
    assert abs(x).max() <= 14
    y = x * x
    a = T(1)
    for j in range(420, 0, -1):
        a = 1 + a * y / (2 * j + 1)
    return T(1) / 2 + G0 * x * exp_small(-y / 2) * a


def positive_sqrt(q):
    a = np.sqrt(q)
    assert 0 < a and abs(a * a - q) * T(10**18) <= q
    return a


def last(grid, final_m):
    n, h, remaining = grid
    a = T(final_m) / HEIGHT_DEN
    x = np.arange(n + 1, dtype=T) * h
    sigma = positive_sqrt(T(remaining) / TDEN)
    y = x / sigma
    u = a * sigma
    e = exp_small(a * x)
    z1 = normal_cdf(u + y) * e
    z2 = normal_cdf(u - y) / e
    z = z1 + z2
    v = (z1 - z2) / z
    w = 2 * G0 * exp_small(-(y * y + u * u) / 2) / (sigma * z) + a * (1 - v * v)
    return z, v, w


def size_at_least(t):
    # least nonnegative integer with square >= t
    return 1 + isqrt((t.numerator - 1) // t.denominator)


def schedule(split=SUB):
    """Binary grids with a wider analytic strip for small m sqrt(d)."""
    assert split in (1, SUB)
    assert min(HEIGHTS) * 2000 > HEIGHT_DEN
    assert len(HEIGHTS) == N and 0 < HEIGHTS[0] and max(HEIGHTS) < 1 << 52
    assert all(a <= b for a, b in pairwise(HEIGHTS))
    heights = []
    time_left = []
    for j in range(N, 0, -1):
        cells = SUB
        if j <= 128:
            cells = 8
        if j <= 32:
            cells = 16
        if 2 <= j <= 10:
            cells = 32
        if split == 1:
            cells = 1
        for t in range(0, 64, 64 // cells):
            time_left.append((64 - t) * j**3 + t * (j - 1) ** 3)
            heights.append(HEIGHTS[N - j])
    widths = []
    scales = []
    scale = 1
    for i, (tau, a) in enumerate(zip(time_left, heights, strict=True)):
        dt = tau - (time_left[i + 1] if i + 1 < len(time_left) else 0)
        assert (
            0 < dt <= (TDEN if not i else time_left[i - 1] - tau)
            and 16 * a * a * tau <= 25 * TDEN * HEIGHT_DEN**2
        )
        c2 = Q(a * a * dt, TDEN * HEIGHT_DEN**2)
        if split == SUB:
            assert c2 <= Q(31, 100) ** 2
        if c2 <= Q(11, 100) ** 2:
            width = 7 if split == SUB else 6
        elif c2 <= Q(31, 100) ** 2:
            width = 12 if split == SUB else 10
        else:
            width = 15
        widths.append(width)
        while dt * scale**2 < width**2 * TDEN:
            scale *= 2
        scales.append(scale)
    for i in range(len(scales) - 2, -1, -1):
        scales[i] = max(scales[i], scales[i + 1] // 2)
    grid = []
    for i, (tau, scale) in enumerate(zip(time_left, scales)):
        dt = tau - (time_left[i + 1] if i + 1 < len(time_left) else 0)
        assert dt * scale**2 >= widths[i] ** 2 * TDEN
        n = size_at_least(Q(144 * tau * scale * scale, TDEN)) if i else 0
        assert n <= 12000 and scale < 1 << 30
        grid.append((n, T(1) / scale, tau))
    return heights, grid


def step(grid, heights, i, values):
    # Lattice input to the Gaussian operator and its kernel at t_i.
    n, h, tau = grid[i]
    count, hy, tau2 = grid[i + 1]
    dt = T(tau - tau2) / TDEN
    sd = positive_sqrt(dt)
    a = T(heights[i]) / HEIGHT_DEN
    step = int(h / hy)
    k = size_at_least(Q(196 * (tau - tau2) * int(1 / hy) ** 2, TDEN))
    assert 1 <= step <= 2 and k <= 850 and a * sd < T(9) / 10
    assert a * sd < T(31) / 100
    pad = n * step + k
    value = values[: pad + 1]
    if heights[i] != heights[i + 1]:
        value = exp_small(log_value(value) * (T(heights[i]) / T(heights[i + 1])))
    if pad > count:
        out = exp_small(a * hy * np.arange(count + 1, pad + 1, dtype=T))
        value = np.concatenate((value, out))
    z = np.arange(k, -k - 1, -1, dtype=T) * hy / sd
    kernel = (G0 * hy / sd) * exp_small(-(z * z + a * a * dt) / 2)
    return value, kernel, z, sd, step


def backward(heights, grid):
    """Transport the bounded terminal slope, differentiating once per cell."""
    r = [None] * len(grid)
    obs = [None] * len(grid)
    r[-1], u, w = last(grid[-1], heights[-1])
    obs[-1] = (u, w)
    for i in range(len(grid) - 2, -1, -1):
        v, k, z, sd, st = step(grid, heights, i, r[i + 1])
        cap = len(k) // 2
        vv = np.concatenate((v[cap:0:-1], v))
        r[i] = np.convolve(vv, k, "valid")[::st].copy()
        assert len(r[i]) == grid[i][0] + 1 and r[i].min() > T(9) / 10
        if len(u) < len(v):
            u = np.concatenate((u, np.ones(len(v) - len(u), dtype=T)))
        data = v * u[: len(v)]
        signed = np.concatenate((-data[cap:0:-1], data))
        u = np.convolve(signed, k, "valid")[::st] / r[i]
        slope = np.convolve(signed, k * z, "valid")[::st] / r[i]
        w = slope / sd - T(heights[i]) / HEIGHT_DEN * u * u
        assert abs(u[0]) < T(1) / 10**12
        u[0] = 0
        obs[i] = (u.astype(np.float64), w.astype(np.float64))
    return r, obs


def dispersion(heights, grid, r, obs):
    """Propagate folded masses and record survival and nodal moments."""
    prob = np.ones(1, dtype=T)
    log = []
    for i, (n, h, tau) in enumerate(grid):
        u, w = [a.astype(T) for a in obs[i]]
        assert len(prob) == len(w) == n + 1 and prob.min() >= 0
        moments = (
            np.sum(prob * (1 - u * u)),
            np.sum(prob * w),
            np.sum(prob * w * w),
            w[0],
            np.sum(prob),
        )
        log.append(tuple(int(x * OUT) for x in moments))
        if i == len(grid) - 1:
            break
        value, kernel, _, _, st = step(grid, heights, i, r[i + 1])
        cap = len(kernel) // 2
        norm = prob / r[i]
        norm[0] *= 2
        start = np.zeros(2 * st * n + 1, dtype=T)
        start[::st] = np.concatenate((norm[:0:-1], norm))
        out = np.convolve(start, kernel, "full")[n * st + cap :] * value
        out[0] /= 2
        lim = grid[i + 1][0] + 1
        prob = out[:lim] if len(out) >= lim else np.pad(out, (0, lim - len(out)))
    return log


def ceil_to(x, scale=10**12):
    return Q(-(-x * scale // 1), scale)


def floor_to(x, scale=10**12):
    return Q(x * scale // 1, scale)


def sqrt_down(x):
    assert x >= 0
    g = 10**12
    return Q(isqrt(x.numerator * g * g // x.denominator), g)


def check_rounding(heights, grid):
    """Budget the positive recursion and the pathwise transported slope."""
    assert len(grid) <= 9200
    err = Q(0)
    margins = []
    for i in reversed(range(len(grid))):
        a = Q(heights[i], HEIGHT_DEN)
        length = len(grid) - i
        dt = Q(grid[i][2] - (grid[i + 1][2] if length > 1 else 0), TDEN)
        assert dt >= Q(1, 2**37)
        delta = Q(2, 10**15) if length > 1 else Q(2, 10**14)
        err = ceil_to(err + delta / a, 10**24)
        assert err * a < Q(2, 10**11)
        eu = Q(7 * (length + 24), 10**15)
        ew = ceil_to(2 * eu / sqrt_down(dt), 10**16)
        assert eu < Q(1, 10**10) and ew < Q(1, 10**5)
        margins.append((eu, ew))
    return err, margins[::-1]


def energy(heights, grid, r0, err):
    p = Q(*r0)
    assert 1 < p < Q(11, 10)
    y = (p - 1) / (p + 1)
    f = 2 * sum(y**j / j for j in range(1, 22, 2))
    h0 = Q(heights[0], HEIGHT_DEN)
    tail = 3 * y**23 / h0
    adj = sum(
        Q(x * (y * y - z * z), 4 * HEIGHT_DEN * TDEN**2)
        for x, y, z in zip(
            heights, [a[2] for a in grid], [a[2] for a in grid[1:]] + [0]
        )
    )
    return floor_to(f / h0 + adj - err, 10**19), ceil_to(
        f / h0 + adj + err + tail, 10**19
    )


def cubic_loss(i, a, h, dt, low, high, M, parts):
    """An independent cell bound using a nonnegative third derivative."""
    # Pick four consecutive nodes in the constant-height region.
    k = i - 1 if i and h[i - 1] == h[i] else i
    if k + 2 >= len(dt) or h[k + 2] != h[i]:
        k -= 1
    if k < 0 or k + 2 >= len(dt) or h[k] != h[i] or h[k + 2] != h[i]:
        return None
    assert dt[k] == dt[k + 1] == dt[k + 2] == dt[i]
    b = i - k
    assert b in (0, 1, 2)
    D, G = 10**12, 10**18
    q = int(ceil_to(h[i] * M[k + 3] * dt[i], D) * D)
    if 75 * q > D:
        return None

    # The polynomial p(q*t/D) times D^3. t is time in mesh units from k.
    p = (D**3, 10 * q * D**2, 55 * q * q * D, 130 * q**3)

    def residual(j):
        # 2 G D^3 times [interpolant of pB minus p].
        is_upper = (j == 0) == (b == 1)
        v = []
        for l in range(j, j + 3):
            sign = 1
            for r in range(j, j + 3):
                if r != l:
                    sign *= (2 * b + 1 - 2 * r) * (l - r)
            bound = (
                -(-high[k + l] * G // 1)
                if (sign > 0) == is_upper
                else low[k + l] * G // 1
            )
            v.append(int(bound) * sum(p[r] * l**r for r in range(4)))
        x, y, z = v
        c2 = x - 2 * y + z
        c1 = 2 * (y - x) - (2 * j + 1) * c2
        c0 = 2 * x - j * c1 - j * j * c2
        return tuple(c - 2 * G * r for c, r in zip((c0, c1, c2, 0), p))

    left, right = residual(0), residual(1)

    def values(c, t):
        v0, v1, v2, v3 = c
        # Polynomial times parts^3 and its derivative times parts^2.
        f = ((v3 * t + v2 * parts) * t + v1 * parts**2) * t + v0 * parts**3
        d = (3 * v3 * t + 2 * v2 * parts) * t + v1 * parts**2
        return f, d

    total = 0
    for t in range(b * parts, (b + 1) * parts):
        den = 6 * G * values(p, t)[0]

        def bern(c, t=t):
            x, u = values(c, t)
            y, v = values(c, t + 1)
            return 3 * x, 3 * x + u, 3 * y - v, 3 * y

        bound = [max(abs(x), abs(y)) for x, y in zip(bern(left), bern(right))]
        if max(bound) * 100 > den:
            return None
        # Jensen in the Bernstein basis, (1+sqrt(.99))^2 > 3.97.
        total += -(-(sum(r * r for r in bound) * 100 * 10**30) // (4 * 397 * den**2))
    return ceil_to(a * dt[i] * Q(total, 2 * parts * 10**30), 10**26)


def deductions(heights, grid, log, margins, parts=16):
    # bounds for (1-h), A, B, sup psi_xx.
    m = [Q(i, HEIGHT_DEN) for i in heights]
    tau = [Q(a[2], TDEN) for a in grid]
    dt = [p - q for p, q in pairwise(tau)]
    threshold = []
    target = []
    A = []
    low = []
    high = []
    M = []
    assert len(grid) == 9104
    for (h, a, b, v, surv), (eu, ew) in zip(log, margins, strict=True):
        hh, aa, bb, vv = [Q(int(i), OUT) for i in (h, a, b, v)]
        assert (
            abs(hh) <= Q(11, 10)
            and abs(aa) <= 2
            and Q(1, 4) <= bb <= 2
            and 0 < vv < 500000
        )
        mass = Q(surv + 1, OUT)
        assert 0 < mass < Q(11, 10)
        threshold.append((3 * eu + Q(1, 10**10)) * mass + Q(1, 10**15))
        target.append(hh)
        A.append(aa + ew + Q(4, 10**10))
        eb = 3 * ew + Q(4, 10**10)
        low.append(bb - eb)
        high.append(bb + eb)
        M.append(vv + ew + Q(2, 10**12))

    # Cross-check the increments using the integrated drift identity.
    for i in range(len(dt)):
        slack = 2 * max(margins[i][1], margins[i + 1][1], Q(2, 10**6)) + m[i] * (
            threshold[i] + threshold[i + 1]
        )
        assert abs(A[i + 1] - A[i] - m[i] * (target[i + 1] - target[i])) <= slack
    # bend bounds max(0,-B'') times the squared cell length.
    bend = []
    for i, d in enumerate(dt):
        a = 5 * (m[i] * M[i + 1] * d) ** 2
        assert a < 8
        bend.append(ceil_to(a * max(high[i], high[i + 1]) / (1 - a / 8)))
    jump = sum(
        (m[i] - m[i - 1]) * (abs(tau[i] - target[i]) + threshold[i]) ** 2 / 4
        for i in range(1, len(m))
    )
    # On the last cell 1-h is the remaining integral of B. Bound the
    # cross term from below by integrating positive steps against B.
    final_a = A[-1]
    remaining = tau[-1]
    mass_lo = max(0, target[-1] - threshold[-1])
    mass_hi = target[-1] + threshold[-1]
    last_floor = max(0, final_a - 2 * (margins[-1][1] + Q(4, 10**10)) - m[-1] * mass_hi)
    lower_integral = Q(0)
    prev = Q(0)
    for j in range(1, 257):
        t = remaining * Q(j, 256) ** 2
        rt = sqrt_down(t)
        limit = final_a * (m[-1] + Q(4, 5) / rt)
        factor = sqrt_down(1 / limit)
        capacity = final_a * (m[-1] * t + Q(8, 5) * (rt + Q(1, 10**12)))
        assert factor >= prev
        lower_integral += (factor - prev) * max(0, mass_lo - capacity)
        prev = factor
    tail = (final_a * (remaining + mass_hi) - m[-1] * mass_lo**2 / 2) / 2
    tail -= last_floor * lower_integral
    assert tail >= 0

    # On every subinterval, use affine enclosures for B. Bound its
    # convex loss by a secant in time, trying each extrapolation.
    acc = Q(0)
    for i, d in enumerate(dt):
        left = i > 0 and m[i - 1] == m[i]
        right = i + 1 < len(dt) and m[i + 1] == m[i]
        assert left or right
        if left:
            assert dt[i - 1] == d
        if right:
            assert dt[i + 1] == d
        excess = bend[i] / (8 * parts**2)

        def bounds(t, i=i, excess=excess, left=left, right=right):
            top = (
                (1 - t) * high[i] + t * high[i + 1] + bend[i] * t * (1 - t) / 2 + excess
            )
            bottoms = []
            if left:
                c = max(bend[i - 1], bend[i])
                bottoms.append(
                    low[i] + t * (low[i] - high[i - 1]) - c * t * (1 + t) / 2
                )
            if right:
                c = max(bend[i + 1], bend[i])
                r = 1 - t
                bottoms.append(
                    low[i + 1] + r * (low[i + 1] - high[i + 2]) - c * r * (1 + r) / 2
                )
            above = max(0, sqrt_down(top) + Q(1, 10**12) - 1)
            assert all(0 <= x <= top for x in bottoms)
            return [max(above, 1 - sqrt_down(x)) ** 2 for x in bottoms]

        old = Q(0)
        previous = bounds(Q(0))
        for j in range(1, parts + 1):
            current = bounds(Q(j, parts))
            loss2 = min(x + y for x, y in zip(previous, current)) / 2
            old += ceil_to(A[i] * loss2 * d / (2 * parts), 10**26)
            previous = current
        new = cubic_loss(i, A[i], m, dt, low, high, M, parts)
        acc += old if new is None else min(old, new)
    print(
        "Upper bounds in units of 1e-18 (jumps, terminal, bulk)",
        *[int(ceil_to(y, 10**18) * 10**18) for y in (jump, tail, acc)],
    )
    return ceil_to(jump + tail + acc, 10**18)


def hardware():
    info = np.finfo(T)
    if not __debug__ or info.nmant < 63 or info.maxexp < 1024:
        raise ArithmeticError("Run with assertions and binary extended precision.")
    np.seterr(over="raise", divide="raise", invalid="raise", under="ignore")
    # Exercise the long-double dot and convolution paths at both extremes.
    for length in (1, 1701):
        x = np.zeros(length, dtype=T)
        x[0] = T(1) + T(1) / (1 << 59)
        y = np.convolve(x, np.ones_like(x), "valid")
        assert y.dtype == np.dtype(T) and y[0] == x[0] and y[0] > 1

    def atan(q):
        s = sum((-1) ** j * Q(1, (2 * j + 1) * q ** (2 * j + 1)) for j in range(32))
        return s, s + Q(1, 65 * q**65)

    a, b = atan(5)
    c, d = atan(239)
    pi0 = 16 * a - 4 * d
    pi1 = 16 * b - 4 * c
    s = Q(*G0.as_integer_ratio())
    e = Q(1, 10**18)
    assert (s - e) ** 2 * 2 * pi1 < 1 < (s + e) ** 2 * 2 * pi0
    l = sum(Q(2, j * 3**j) for j in range(1, 51, 2))
    k = Q(*LOG2.as_integer_ratio())
    assert k - e / 5 < l < l + Q(3, 3**51) < k + e / 5
    assert 2 * Q(36, 100) ** 19 / factorial(19) < Q(1, 10**24)
    assert 3 * Q(1, 3) ** 47 < Q(1, 10**21)
    # Tail of the entire normal CDF expansion, |x| <= 14.
    assert 28 * Q(98**421, factorial(421)) < Q(1, 10**60)
    # Strip quadrature factor.
    assert sum((21 * pi0) ** i / factorial(i) for i in range(112)) > 4 * 10**28
    assert sum((24 * pi0) ** i / factorial(i) for i in range(150)) > 4 * 10**32
    assert sum((28 * pi0) ** i / factorial(i) for i in range(155)) > 15 * 10**37
    # Characteristic function bounds in the two wider strips.
    for v, c, k in [(Q(2), Q(11, 100), 40), (Q(6, 5), Q(31, 100), 6)]:
        assert sum((-v * v / 2) ** j / factorial(j) for j in range(24)) > c + Q(1, k)


# Independent evaluation of the primal functional. All operations in this
# section are on integers or Fractions. One unit of the value grid is 2^-100.
BITS = 100
UNIT = 1 << BITS
KUNIT = 1 << 150


def floor_sqrt(x):
    return isqrt(x.numerator // x.denominator)


def exp_pos(x):
    """x represents x/UNIT in [0,110]. Return approximately UNIT*exp(x/UNIT)."""
    assert 0 <= x <= 110 * UNIT
    z = x >> 9
    v = UNIT
    for k in range(24, 0, -1):
        v = UNIT + (z * v >> BITS) // k
    for _ in range(9):
        v = v * v >> BITS
    return v


def log_reduced(x, y):
    # log(x/y) for 1 <= x/y <= 2, by atanh on [0,1/3].
    z = ((x - y) << BITS) // (x + y)
    t = z * z >> BITS
    v = 0
    for j in range(69, 0, -2):
        v = UNIT // j + (v * t >> BITS)
    return (2 * z * v) >> BITS


LN2_GRID = log_reduced(2, 1)


def refresh(x, m, n):
    k = x.bit_length() - 1 - BITS
    assert 0 <= k <= 45
    a = k * LN2_GRID + log_reduced(x, UNIT << k)
    return exp_pos((a * m) // n)


def pi_bounds():
    def arctan(d):
        v = sum(Q((-1) ** j, (2 * j + 1) * d ** (2 * j + 1)) for j in range(44))
        return v, v + Q(1, 89 * d**89)

    a, b = arctan(5)
    c, d = arctan(239)
    p, q = 16 * a - 4 * d, 16 * b - 4 * c
    assert 3 < p < q < 4 and q - p < Q(1, 10**60)
    return p, q


def cdf_fixed(x, g):
    assert abs(x) <= 14 * UNIT
    z = x * x >> BITS
    v = UNIT
    for j in range(420, 0, -1):
        v = UNIT + (v * z >> BITS) // (2 * j + 1)
    # Divide at the end, to retain precision at large arguments.
    return UNIT // 2 + (g * x * v) // (UNIT * exp_pos(z // 2))


def cusp(n, scale, tau, m, pi):
    g = floor_sqrt(UNIT**2 / (2 * pi))
    b = floor_sqrt(Q((m * UNIT) ** 2 * tau, HEIGHT_DEN**2 * TDEN))
    assert 0 < b < 2 * UNIT
    values = []
    for j in range(n + 1):
        y = floor_sqrt(Q((j * UNIT) ** 2 * TDEN, tau * scale**2))
        e = exp_pos(j * m * UNIT // (scale * HEIGHT_DEN))
        v = (e * cdf_fixed(b + y, g) >> BITS) + (UNIT * cdf_fixed(b - y, g)) // e
        values.append(max(v, UNIT))
    return values


def pack(a):
    # Base 2^320. Integer multiplication computes all convolutions at once.
    return int.from_bytes(b"".join(v.to_bytes(40, "little") for v in a), "little")


def primal():
    pi, _ = pi_bounds()
    heights, grid = schedule(1)
    # The spatial spacings are exact binary powers. Check with integers.
    scales = [int(1 / h) for n, h, tau in grid]
    for i, (n, h, tau) in enumerate(grid):
        k = scales[i]
        assert k == 1 << (k.bit_length() - 1) and h * k == 1
        dt = tau - (grid[i + 1][2] if i + 1 < len(grid) else 0)
        assert dt * k * k >= 36 * TDEN
        assert i == 0 or n * n * TDEN >= 144 * tau * k * k
    vals = cusp(grid[-1][0], scales[-1], grid[-1][2], heights[-1], pi)
    for i in reversed(range(len(grid) - 1)):
        n, _, tau = grid[i]
        cnt, _, tau2 = grid[i + 1]
        dt = tau - tau2
        scale = scales[i + 1]
        st, rest = divmod(scale, scales[i])
        m = heights[i]
        assert st in (1, 2) and rest == 0
        assert 100 * m * m * dt <= 81 * TDEN * HEIGHT_DEN**2
        cap = size_at_least(Q(196 * dt * scale**2, TDEN))
        assert cap <= 850
        last_idx = n * st + cap
        v = [refresh(a, m, heights[i + 1]) for a in vals[: last_idx + 1]]
        assert last_idx * m <= 30 * scale * HEIGHT_DEN
        v.extend(
            exp_pos((j * m * UNIT) // (scale * HEIGHT_DEN))
            for j in range(cnt + 1, last_idx + 1)
        )
        pref = floor_sqrt(KUNIT**2 * TDEN / (2 * pi * dt * scale**2))
        assert KUNIT // 1000 <= pref <= KUNIT
        offset = m * m * dt * UNIT // (2 * HEIGHT_DEN**2 * TDEN)
        k = [
            pref * UNIT // exp_pos(offset + j * j * UNIT * TDEN // (2 * dt * scale**2))
            for j in range(cap + 1)
        ]
        assert min(v) > 0 and max(v) < UNIT << 45
        assert 0 <= min(k) and max(k) <= KUNIT
        # v is even. Output index 2*cap+j*st corresponds to spatial site j.
        a = pack(v[cap:0:-1] + v)
        b = pack(k[:0:-1] + k)
        z = (a * b).to_bytes(40 * (len(v) + 3 * cap), "little")
        vals = [
            max(UNIT, int.from_bytes(z[p : p + 40], "little") >> 150)
            for p in range(80 * cap, 80 * cap + 40 * (n * st + 1), 40 * st)
        ]
        assert len(vals) == n + 1
    # Simultaneous log-error budget per step. See proof in README.
    error = sum(Q(HEIGHT_DEN, 10**23 * m) for m in heights)
    assert error < Q(11, 10**19)
    return energy(heights, grid, (vals[0], UNIT), error)


def main():
    hardware()
    lo, hi = primal()
    print("Primal interval", lo, hi, flush=True)
    heights, grid = schedule()
    err, margins = check_rounding(heights, grid)
    values, obs = backward(heights, grid)
    lo2, hi2 = energy(heights, grid, values[0][0].as_integer_ratio(), err)
    assert max(lo, lo2) <= min(hi, hi2)
    moments = dispersion(heights, grid, values, obs)
    cost = deductions(heights, grid, moments, margins)
    low = floor_to(lo - cost, 10**17)
    high = ceil_to(hi, 10**17)
    assert Q("0.763166726566033") < low < high < Q("0.763166726567374")

    def decimal_value(x):
        v = x * 10**17
        assert v.denominator == 1
        return "0." + str(v.numerator).zfill(17)

    print(json.dumps({"interval": [decimal_value(low), decimal_value(high)]}))


# Gamma_j = HEIGHTS[j] / 2**35, j = 0,...,N-1.
HEIGHTS = (
    33843712,
    101489718,
    169060980,
    236563319,
    303994039,
    371351933,
    438635608,
    505843766,
    572975131,
    640028500,
    707002668,
    773896540,
    840708993,
    907438994,
    974085524,
    1040647607,
    1107124330,
    1173514758,
    1239818067,
    1306033398,
    1372159971,
    1438197032,
    1504143832,
    1569999695,
    1635763937,
    1701435929,
    1767015061,
    1832500752,
    1897892450,
    1963189631,
    2028391787,
    2093498452,
    2158509177,
    2223423526,
    2288241111,
    2352961536,
    2417584462,
    2482109544,
    2546536464,
    2610864941,
    2675094683,
    2739225457,
    2803257014,
    2867189142,
    2931021646,
    2994754335,
    3058387060,
    3121919658,
    3185352010,
    3248684003,
    3311915522,
    3375046498,
    3438076856,
    3501006537,
    3563835501,
    3626563720,
    3689191184,
    3751717875,
    3814143821,
    3876469029,
    3938693540,
    4000817400,
    4062840661,
    4124763388,
    4186585665,
    4248307576,
    4309929213,
    4371450696,
    4432872131,
    4494193642,
    4555415375,
    4616537467,
    4677560060,
    4738483332,
    4799307438,
    4860032558,
    4920658874,
    4981186576,
    5041615859,
    5101946937,
    5162180005,
    5222315292,
    5282353021,
    5342293418,
    5402136716,
    5461883163,
    5521533006,
    5581086489,
    5640543875,
    5699905432,
    5759171420,
    5818342110,
    5877417786,
    5936398726,
    5995285213,
    6054077548,
    6112776000,
    6171380907,
    6229892532,
    6288311204,
    6346637219,
    6404870896,
    6463012563,
    6521062502,
    6579021090,
    6636888598,
    6694665386,
    6752351782,
    6809948106,
    6867454713,
    6924871922,
    6982200091,
    7039439561,
    7096590656,
    7153653763,
    7210629194,
    7267517327,
    7324318497,
    7381033080,
    7437661410,
    7494203871,
    7550660801,
    7607032575,
    7663319558,
    7719522103,
    7775640592,
    7831675385,
    7887626841,
    7943495351,
    7999281277,
    8054984975,
    8110606844,
    8166147244,
    8221606554,
    8276985145,
    8332283399,
    8387501683,
    8442640398,
    8497699894,
    8552680568,
    8607582792,
    8662406955,
    8717153420,
    8771822594,
    8826414827,
    8880930535,
    8935370059,
    8989733827,
    9044022184,
    9098235529,
    9152374241,
    9206438708,
    9260429309,
    9314346417,
    9368190436,
    9421961731,
    9475660692,
    9529287696,
    9582843139,
    9636327388,
    9689740829,
    9743083855,
    9796356832,
    9849560161,
    9902694192,
    9955759348,
    10008755967,
    10061684472,
    10114545199,
    10167338571,
    10220064928,
    10272724677,
    10325318189,
    10377845839,
    10430308001,
    10482705066,
    10535037384,
    10587305378,
    10639509365,
    10691649775,
    10743726943,
    10795741258,
    10847693102,
    10899582831,
    10951410834,
    11003177462,
    11054883110,
    11106528132,
    11158112900,
    11209637793,
    11261103163,
    11312509392,
    11363856846,
    11415145875,
    11466376869,
    11517550178,
    11568666164,
    11619725203,
    11670727644,
    11721673861,
    11772564206,
    11823399046,
    11874178735,
    11924903638,
    11975574108,
    12026190503,
    12076753187,
    12127262506,
    12177718814,
    12228122485,
    12278473836,
    12328773264,
    12379021077,
    12429217666,
    12479363343,
    12529458491,
    12579503439,
    12629498537,
    12679444133,
    12729340578,
    12779188213,
    12828987374,
    12878738427,
    12928441685,
    12978097515,
    13027706246,
    13077268209,
    13126783772,
    13176253236,
    13225676973,
    13275055292,
    13324388552,
    13373677064,
    13422921183,
    13472121228,
    13521277542,
    13570390443,
    13619460277,
    13668487358,
    13717472037,
    13766414605,
    13815315431,
    13864174817,
    13912993088,
    13961770577,
    14010507608,
    14059204492,
    14107861563,
    14156479135,
    14205057537,
    14253597080,
    14302098075,
    14350560865,
    14398985738,
    14447373028,
    14495723049,
    14544036107,
    14592312512,
    14640552602,
    14688756651,
    14736925011,
    14785057948,
    14833155806,
    14881218886,
    14929247476,
    14977241914,
    15025202476,
    15073129486,
    15121023240,
    15168884050,
    15216712204,
    15264508021,
    15312271786,
    15360003806,
    15407704394,
    15455373814,
    15503012403,
    15550620436,
    15598198210,
    15645746021,
    15693264178,
    15740752946,
    15788212655,
    15835643561,
    15883045989,
    15930420190,
    15977766496,
    16025085172,
    16072376506,
    16119640800,
    16166878321,
    16214089378,
    16261274234,
    16308433197,
    16355566521,
    16402674526,
    16449757463,
    16496815622,
    16543849305,
    16590858756,
    16637844284,
    16684806158,
    16731744656,
    16778660043,
    16825552629,
    16872422648,
    16919270415,
    16966096173,
    17012900208,
    17059682810,
    17106444214,
    17153184734,
    17199904604,
    17246604129,
    17293283545,
    17339943150,
    17386583188,
    17433203954,
    17479805687,
    17526388680,
    17572953167,
    17619499457,
    17666027765,
    17712538406,
    17759031590,
    17805507628,
    17851966760,
    17898409239,
    17944835337,
    17991245329,
    18037639433,
    18084017958,
    18130381128,
    18176729210,
    18223062470,
    18269381152,
    18315685519,
    18361975821,
    18408252330,
    18454515277,
    18500764933,
    18547001536,
    18593225360,
    18639436627,
    18685635634,
    18731822574,
    18777997750,
    18824161386,
    18870313724,
    18916455037,
    18962585557,
    19008705530,
    19054815219,
    19100914854,
    19147004694,
    19193084961,
    19239155948,
    19285217844,
    19331270931,
    19377315436,
    19423351610,
    19469379696,
    19515399925,
    19561412552,
    19607417815,
    19653415946,
    19699407201,
    19745391806,
    19791370007,
    19837342046,
    19883308150,
    19929268572,
    19975223536,
    20021173289,
    20067118059,
    20113058100,
    20158993618,
    20204924885,
    20250852096,
    20296775525,
    20342695377,
    20388611893,
    20434525325,
    20480435879,
    20526343797,
    20572249319,
    20618152673,
    20664054079,
    20709953795,
    20755852017,
    20801748990,
    20847644967,
    20893540138,
    20939434751,
    20985329046,
    21031223232,
    21077117542,
    21123012216,
    21168907458,
    21214803515,
    21260700613,
    21306598960,
    21352498806,
    21398400355,
    21444303847,
    21490209502,
    21536117542,
    21582028180,
    21627941695,
    21673858219,
    21719778053,
    21765701392,
    21811628445,
    21857559466,
    21903494644,
    21949434222,
    21995378424,
    22041327442,
    22087281543,
    22133240904,
    22179205768,
    22225176358,
    22271152878,
    22317135558,
    22363124624,
    22409120269,
    22455122746,
    22501132253,
    22547149008,
    22593173225,
    22639205154,
    22685244962,
    22731292910,
    22777349189,
    22823414031,
    22869487639,
    22915570242,
    22961662049,
    23007763274,
    23053874142,
    23099994859,
    23146125644,
    23192266718,
    23238418277,
    23284580563,
    23330753768,
    23376938120,
    23423133818,
    23469341098,
    23515560154,
    23561791202,
    23608034474,
    23654290156,
    23700558481,
    23746839659,
    23793133891,
    23839441402,
    23885762400,
    23932097094,
    23978445706,
    24024808435,
    24071185505,
    24117577118,
    24163983487,
    24210404831,
    24256841354,
    24303293270,
    24349760782,
    24396244126,
    24442743473,
    24489259069,
    24535791102,
    24582339806,
    24628905361,
    24675488002,
    24722087924,
    24768705355,
    24815340475,
    24861993524,
    24908664697,
    24955354207,
    25002062259,
    25048789070,
    25095534843,
    25142299793,
    25189084124,
    25235888048,
    25282711768,
    25329555511,
    25376419460,
    25423303848,
    25470208866,
    25517134737,
    25564081654,
    25611049848,
    25658039497,
    25705050848,
    25752084069,
    25799139401,
    25846217036,
    25893317186,
    25940440061,
    25987585866,
    26034754821,
    26081947112,
    26129162972,
    26176402595,
    26223666191,
    26270953975,
    26318266146,
    26365602915,
    26412964504,
    26460351099,
    26507762922,
    26555200189,
    26602663080,
    26650151841,
    26697666646,
    26745207735,
    26792775287,
    26840369531,
    26887990670,
    26935638910,
    26983314462,
    27031017534,
    27078748338,
    27126507070,
    27174293973,
    27222109200,
    27269953020,
    27317825596,
    27365727164,
    27413657926,
    27461618084,
    27509607855,
    27557627452,
    27605677076,
    27653756934,
    27701867254,
    27750008225,
    27798180065,
    27846382987,
    27894617202,
    27942882908,
    27991180336,
    28039509666,
    28087871148,
    28136264951,
    28184691326,
    28233150446,
    28281642547,
    28330167837,
    28378726516,
    28427318806,
    28475944911,
    28524605055,
    28573299428,
    28622028264,
    28670791762,
    28719590138,
    28768423606,
    28817292377,
    28866196656,
    28915136673,
    28964112624,
    29013124726,
    29062173204,
    29111258257,
    29160380099,
    29209538957,
    29258735034,
    29307968541,
    29357239700,
    29406548732,
    29455895829,
    29505281225,
    29554705133,
    29604167763,
    29653669323,
    29703210055,
    29752790141,
    29802409820,
    29852069303,
    29901768799,
    29951508540,
    30001288727,
    30051109578,
    30100971325,
    30150874177,
    30200818344,
    30250804055,
    30300831523,
    30350900967,
    30401012614,
    30451166660,
    30501363354,
    30551602892,
    30601885510,
    30652211409,
    30702580836,
    30752993979,
    30803451094,
    30853952367,
    30904498047,
    30955088345,
    31005723472,
    31056403672,
    31107129147,
    31157900135,
    31208716854,
    31259579518,
    31310488363,
    31361443609,
    31412445476,
    31463494194,
    31514589985,
    31565733074,
    31616923686,
    31668162051,
    31719448384,
    31770782928,
    31822165896,
    31873597515,
    31925078022,
    31976607642,
    32028186588,
    32079815118,
    32131493423,
    32183221767,
    32235000366,
    32286829431,
    32338709228,
    32390639956,
    32442621864,
    32494655173,
    32546740128,
    32598876935,
    32651065859,
    32703307113,
    32755600921,
    32807947545,
    32860347200,
    32912800109,
    32965306532,
    33017866694,
    33070480814,
    33123149162,
    33175871940,
    33228649394,
    33281481786,
    33334369308,
    33387312250,
    33440310796,
    33493365226,
    33546475763,
    33599642648,
    33652866118,
    33706146412,
    33759483785,
    33812878464,
    33866330692,
    33919840710,
    33973408778,
    34027035112,
    34080719968,
    34134463605,
    34188266239,
    34242128134,
    34296049528,
    34350030676,
    34404071803,
    34458173179,
    34512335052,
    34566557639,
    34620841228,
    34675186031,
    34729592331,
    34784060354,
    34838590356,
    34893182595,
    34947837312,
    35002554769,
    35057335203,
    35112178889,
    35167086059,
    35222056985,
    35277091899,
    35332191079,
    35387354769,
    35442583220,
    35497876708,
    35553235459,
    35608659771,
    35664149850,
    35719706021,
    35775328475,
    35831017527,
    35886773392,
    35942596377,
    35998486703,
    36054444655,
    36110470493,
    36166564465,
    36222726866,
    36278957929,
    36335257929,
    36391627150,
    36448065818,
    36504574262,
    36561152671,
    36617801383,
    36674520628,
    36731310692,
    36788171835,
    36845104322,
    36902108459,
    36959184468,
    37016332666,
    37073553289,
    37130846647,
    37188212979,
    37245652599,
    37303165741,
    37360752714,
    37418413781,
    37476149219,
    37533959323,
    37591844343,
    37649804590,
    37707840311,
    37765951837,
    37824139383,
    37882403303,
    37940743822,
    37999161258,
    38057655882,
    38116227989,
    38174877857,
    38233605776,
    38292412032,
    38351296927,
    38410260716,
    38469303737,
    38528426233,
    38587628547,
    38646910912,
    38706273668,
    38765717088,
    38825241473,
    38884847120,
    38944534315,
    39004303363,
    39064154562,
    39124088209,
    39184104602,
    39244204043,
    39304386829,
    39364653273,
    39425003660,
    39485438310,
    39545957515,
    39606561587,
    39667250830,
    39728025548,
    39788886062,
    39849832655,
    39910865656,
    39971985371,
    40033192114,
    40094486180,
    40155867910,
    40217337588,
    40278895553,
    40340542098,
    40402277563,
    40464102244,
    40526016471,
    40588020562,
    40650114829,
    40712299599,
    40774575199,
    40836941937,
    40899400153,
    40961950153,
    41024592286,
    41087326849,
    41150154200,
    41213074642,
    41276088516,
    41339196157,
    41402397880,
    41465694034,
    41529084941,
    41592570936,
    41656152364,
    41719829545,
    41783602833,
    41847472552,
    41911439045,
    41975502659,
    42039663725,
    42103922590,
    42168279597,
    42232735092,
    42297289413,
    42361942916,
    42426695938,
    42491548834,
    42556501958,
    42621555647,
    42686710261,
    42751966153,
    42817323672,
    42882783181,
    42948345028,
    43014009568,
    43079777173,
    43145648184,
    43211622972,
    43277701901,
    43343885320,
    43410173616,
    43476567121,
    43543066240,
    43609671298,
    43676382704,
    43743200794,
    43810125961,
    43877158565,
    43944298988,
    44011547589,
    44078904760,
    44146370873,
    44213946300,
    44281631417,
    44349426624,
    44417332275,
    44485348781,
    44553476504,
    44621715830,
    44690067170,
    44758530878,
    44827107364,
    44895797018,
    44964600214,
    45033517375,
    45102548861,
    45171695093,
    45240956454,
    45310333350,
    45379826173,
    45449435331,
    45519161216,
    45589004245,
    45658964809,
    45729043326,
    45799240189,
    45869555825,
    45939990626,
    46010545019,
    46081219400,
    46152014201,
    46222929830,
    46293966690,
    46365125233,
    46436405845,
    46507808963,
    46579335010,
    46650984411,
    46722757584,
    46794654964,
    46866676970,
    46938824046,
    47011096614,
    47083495109,
    47156019964,
    47228671621,
    47301450504,
    47374357070,
    47447391754,
    47520554980,
    47593847222,
    47667268901,
    47740820480,
    47814502388,
    47888315105,
    47962259046,
    48036334693,
    48110542491,
    48184882893,
    48259356359,
    48333963345,
    48408704335,
    48483579744,
    48558590094,
    48633735805,
    48709017369,
    48784435248,
    48859989918,
    48935681841,
    49011511509,
    49087479374,
    49163585945,
    49239831675,
    49316217053,
    49392742572,
    49469408707,
    49546215944,
    49623164780,
    49700255697,
    49777489192,
    49854865754,
    49932385890,
    50010050073,
    50087858837,
    50165812658,
    50243912040,
    50322157502,
    50400549538,
    50479088662,
    50557775390,
    50636610216,
    50715593680,
    50794726275,
    50874008529,
    50953440973,
    51033024103,
    51112758469,
    51192644588,
    51272682971,
    51352874178,
    51433218722,
    51513717135,
    51594369964,
    51675177748,
    51756141008,
    51837260305,
    51918536183,
    51999969165,
    52081559846,
    52163308713,
    52245216376,
    52327283359,
    52409510219,
    52491897538,
    52574445840,
    52657155730,
    52740027731,
    52823062450,
    52906260427,
    52989622249,
    53073148492,
    53156839714,
    53240696517,
    53324719468,
    53408909157,
    53493266155,
    53577791075,
    53662484480,
    53747346982,
    53832379165,
    53917581634,
    54002954975,
    54088499806,
    54174216724,
    54260106324,
    54346169241,
    54432406051,
    54518817416,
    54605403888,
    54692166152,
    54779104782,
    54866220421,
    54953513687,
    55040985216,
    55128635646,
    55216465580,
    55304475694,
    55392666590,
    55481038939,
    55569593369,
    55658330521,
    55747251065,
    55836355628,
    55925644883,
    56015119476,
    56104780073,
    56194627333,
    56284661922,
    56374884497,
    56465295759,
    56555896339,
    56646686951,
    56737668242,
    56828840924,
    56920205646,
    57011763141,
    57103514041,
    57195459097,
    57287598956,
    57379934356,
    57472465964,
    57565194516,
    57658120687,
    57751245217,
    57844568794,
    57938092162,
    58031815998,
    58125741077,
    58219868072,
    58314197755,
    58408730816,
    58503468035,
    58598410101,
    58693557801,
    58788911831,
    58884472979,
    58980241970,
    59076219570,
    59172406522,
    59268803602,
    59365411554,
    59462231156,
    59559263172,
    59656508384,
    59753967551,
    59851641463,
    59949530904,
    60047636647,
    60145959497,
    60244500230,
    60343259659,
    60442238568,
    60541437768,
    60640858062,
    60740500260,
    60840365174,
    60940453627,
    61040766428,
    61141304404,
    61242068393,
    61343059208,
    61444277706,
    61545724687,
    61647401048,
    61749307577,
    61851445166,
    61953814646,
    62056416874,
    62159252727,
    62262323044,
    62365628715,
    62469170599,
    62572949576,
    62676966524,
    62781222327,
    62885717875,
    62990454049,
    63095431759,
    63200651888,
    63306115359,
    63411823054,
    63517775907,
    63623974822,
    63730420715,
    63837114523,
    63944057154,
    64051249560,
    64158692662,
    64266387411,
    64374334737,
    64482535605,
    64590990956,
    64699701758,
    64808668953,
    64917893536,
    65027376451,
    65137118683,
    65247121217,
    65357385020,
    65467911100,
    65578700437,
    65689754025,
    65801072881,
    65912657996,
    66024510389,
    66136631071,
    66249021065,
    66361681395,
    66474613089,
    66587817187,
    66701294717,
    66815046740,
    66929074286,
    67043378415,
    67157960200,
    67272820675,
    67387960943,
    67503382040,
    67619085083,
    67735071125,
    67851341267,
    67967896606,
    68084738223,
    68201867254,
    68319284770,
    68436991913,
    68554989790,
    68673279531,
    68791862264,
    68910739121,
    69029911251,
    69149379785,
    69269145895,
    69389210721,
    69509575437,
    69630241199,
    69751209196,
    69872480589,
    69994056585,
    70115938355,
    70238127101,
    70360624025,
    70483430348,
    70606547256,
    70729975993,
    70853717778,
    70977773826,
    71102145404,
    71226833730,
    71351840061,
    71477165654,
    71602811772,
    71728779674,
    71855070645,
    71981685952,
    72108626895,
    72235894751,
    72363490830,
    72491416436,
    72619672873,
    72748261468,
    72877183537,
    73006440412,
    73136033440,
    73265963947,
    73396233305,
    73526842855,
    73657793962,
    73789088005,
    73920726358,
    74052710401,
    74185041528,
    74317721139,
    74450750638,
    74584131435,
    74717864956,
    74851952606,
    74986395853,
    75121196107,
    75256354836,
    75391873470,
    75527753511,
    75663996386,
    75800603599,
    75937576628,
    76074916967,
    76212626099,
    76350705560,
    76489156846,
    76627981478,
    76767180995,
    76906756937,
    77046710838,
    77187044260,
    77327758767,
    77468855927,
    77610337304,
    77752204512,
    77894459117,
    78037102741,
    78180136984,
    78323563466,
    78467383821,
    78611599675,
    78756212682,
    78901224482,
    79046636753,
    79192451141,
    79338669358,
    79485293055,
    79632323951,
    79779763747,
    79927614155,
    80075876891,
    80224553703,
    80373646310,
    80523156483,
    80673085972,
    80823436543,
    80974209981,
    81125408050,
    81277032597,
    81429085362,
    81581568229,
    81734482963,
    81887831439,
    82041615480,
    82195836954,
    82350497725,
    82505599648,
    82661144640,
    82817134563,
    82973571348,
    83130456892,
    83287793126,
    83445581988,
    83603825422,
    83762525395,
    83921683837,
    84081302784,
    84241384172,
    84401930029,
    84562942356,
    84724423176,
    84886374516,
    85048798429,
    85211696957,
    85375072175,
    85538926157,
    85703260990,
    85868078768,
    86033381616,
    86199171645,
    86365450985,
    86532221807,
    86699486234,
    86867246462,
    87035504668,
    87204263030,
    87373523777,
    87543289111,
    87713561275,
    87884342493,
    88055635041,
    88227441180,
    88399763187,
    88572603356,
    88745964002,
    88919847434,
    89094255993,
    89269192009,
    89444657866,
    89620655916,
    89797188545,
    89974258169,
    90151867179,
    90330018021,
    90508713111,
    90687954933,
    90867745923,
    91048088595,
    91228985413,
    91410438917,
    91592451608,
    91775026041,
    91958164757,
    92141870341,
    92326145355,
    92510992415,
    92696414126,
    92882413111,
    93068992033,
    93256153524,
    93443900280,
    93632234977,
    93821160324,
    94010679043,
    94200793877,
    94391507563,
    94582822886,
    94774742621,
    94967269571,
    95160406556,
    95354156416,
    95548521989,
    95743506147,
    95939111786,
    96135341792,
    96332199093,
    96529686620,
    96727807341,
    96926564202,
    97125960210,
    97325998380,
    97526681704,
    97728013260,
    97929996085,
    98132633274,
    98335927913,
    98539883120,
    98744502041,
    98949787812,
    99155743629,
    99362372659,
    99569678123,
    99777663263,
    99986331314,
    100195685556,
    100405729271,
    100616465774,
    100827898398,
    101040030486,
    101252865413,
    101466406571,
    101680657375,
    101895621245,
    102111301659,
    102327702069,
    102544825983,
    102762676928,
    102981258426,
    103200574053,
    103420627392,
    103641422040,
    103862961646,
    104085249836,
    104308290300,
    104532086740,
    104756642864,
    104981962427,
    105208049182,
    105434906935,
    105662539493,
    105890950696,
    106120144408,
    106350124519,
    106580894932,
    106812459597,
    107044822456,
    107277987524,
    107511958786,
    107746740294,
    107982336114,
    108218750321,
    108455987047,
    108694050428,
    108932944624,
    109172673847,
    109413242301,
    109654654255,
    109896913966,
    110140025753,
    110383993945,
    110628822899,
    110874517006,
    111121080689,
    111368518373,
    111616834569,
    111866033748,
    112116120462,
    112367099267,
    112618974760,
    112871751559,
    113125434326,
    113380027738,
    113635536518,
    113891965400,
    114149319182,
    114407602655,
    114666820668,
    114926978094,
    115188079844,
    115450130843,
    115713136078,
    115977100553,
    116242029288,
    116507927381,
    116774799928,
    117042652052,
    117311488962,
    117581315840,
    117852137952,
    118123960555,
    118396788996,
    118670628599,
    118945484771,
    119221362931,
    119498268549,
    119776207117,
    120055184173,
    120335205289,
    120616276109,
    120898402234,
    121181589408,
    121465843314,
    121751169758,
    122037574537,
    122325063500,
    122613642540,
    122903317587,
    123194094617,
    123485979637,
    123778978721,
    124073097952,
    124368343468,
    124664721476,
    124962238178,
    125260899869,
    125560712843,
    125861683478,
    126163818174,
    126467123378,
    126771605597,
    127077271360,
    127384127268,
    127692179941,
    128001436096,
    128311902422,
    128623585728,
    128936492835,
    129250630612,
    129566005999,
    129882625955,
    130200497534,
    130519627776,
    130840023844,
    131161692906,
    131484642184,
    131808878979,
    132134410623,
    132461244512,
    132789388076,
    133118848841,
    133449634342,
    133781752194,
    134115210074,
    134450015689,
    134786176834,
    135123701338,
    135462597105,
    135802872077,
    136144534276,
    136487591780,
    136832052713,
    137177925266,
    137525217720,
    137873938354,
    138224095572,
    138575697816,
    138928753588,
    139283271453,
    139639260058,
    139996728087,
    140355684335,
    140716137595,
    141078096804,
    141441570903,
    141806568951,
    142173100043,
    142541173345,
    142910798115,
    143281983676,
    143654739391,
    144029074752,
    144404999265,
    144782522567,
    145161654307,
    145542404262,
    145924782278,
    146308798233,
    146694462134,
    147081784048,
    147470774108,
    147861442554,
    148253799664,
    148647855853,
    149043621566,
    149441107368,
    149840323879,
    150241281830,
    150643992011,
    151048465318,
    151454712733,
    151862745295,
    152272574197,
    152684210631,
    153097665967,
    153512951612,
    153930079075,
    154349059980,
    154769906016,
    155192628974,
    155617240769,
    156043753362,
    156472178855,
    156902529434,
    157334817370,
    157769055068,
    158205255000,
    158643429750,
    159083592035,
    159525754631,
    159969930448,
    160416132499,
    160864373893,
    161314667878,
    161767027774,
    162221467021,
    162677999205,
    163136637986,
    163597397161,
    164060290622,
    164525332399,
    164992536644,
    165461917596,
    165933489654,
    166407267304,
    166883265195,
    167361498051,
    167841980774,
    168324728352,
    168809755916,
    169297078740,
    169786712209,
    170278671854,
    170772973324,
    171269632433,
    171768665100,
    172270087393,
    172773915530,
    173280165870,
    173788854881,
    174299999237,
    174813615693,
    175329721196,
    175848332818,
    176369467810,
    176893143526,
    177419377525,
    177948187503,
    178479591285,
    179013606916,
    179550252540,
    180089546496,
    180631507282,
    181176153563,
    181723504172,
    182273578101,
    182826394521,
    183381972793,
    183940332418,
    184501493112,
    185065474738,
    185632297364,
    186201981226,
    186774546750,
    187350014566,
    187928405464,
    188509740437,
    189094040691,
    189681327594,
    190271622752,
    190864947924,
    191461325125,
    192060776523,
    192663324541,
    193268991769,
    193877801044,
    194489775399,
    195104938082,
    195723312583,
    196344922577,
    196969792008,
    197597945008,
    198229405958,
    198864199475,
    199502350414,
    200143883828,
    200788825093,
    201437199725,
    202089033583,
    202744352717,
    203403183445,
    204065552340,
    204731486242,
    205401012255,
    206074157708,
    206750950266,
    207431417802,
    208115588508,
    208803490820,
    209495153482,
    210190605509,
    210889876209,
    211592995173,
    212299992299,
    213010897776,
    213725742097,
    214444556060,
    215167370787,
    215894217684,
    216625128502,
    217360135286,
    218099270470,
    218842566707,
    219590057095,
    220341775013,
    221097754172,
    221858028674,
    222622632935,
    223391601738,
    224164970220,
    224942773903,
    225725048650,
    226511830712,
    227303156719,
    228099063669,
    228899588987,
    229704770424,
    230514646213,
    231329254914,
    232148635535,
    232972827496,
    233801870630,
    234635805179,
    235474671856,
    236318511769,
    237167366472,
    238021278000,
    238880288807,
    239744441807,
    240613780405,
    241488348459,
    242368190292,
    243253350740,
    244143875109,
    245039809212,
    245941199363,
    246848092376,
    247760535602,
    248678576900,
    249602264663,
    250531647844,
    251466775898,
    252407698878,
    253354467377,
    254307132555,
    255265746156,
    256230360504,
    257201028523,
    258177803724,
    259160740245,
    260149892828,
    261145316837,
    262147068305,
    263155203855,
    264169780807,
    265190857139,
    266218491474,
    267252743137,
    268293672146,
    269341339216,
    270395805762,
    271457133930,
    272525386612,
    273600627410,
    274682920705,
    275772331632,
    276868926099,
    277972770803,
    279083933242,
    280202481719,
    281328485361,
    282462014113,
    283603138803,
    284751931073,
    285908463467,
    287072809395,
    288245043184,
    289425240045,
    290613476131,
    291809828535,
    293014375292,
    294227195407,
    295448368880,
    296677976671,
    297916100799,
    299162824272,
    300418231174,
    301682406602,
    302955436777,
    304237408987,
    305528411620,
    306828534231,
    308137867443,
    309456503146,
    310784534300,
    312122055144,
    313469161099,
    314825948825,
    316192516244,
    317568962550,
    318955388250,
    320351895125,
    321758586361,
    323175566439,
    324602941254,
    326040818114,
    327489305734,
    328948514295,
    330418555435,
    331899542298,
    333391589576,
    334894813464,
    336409331768,
    337935263873,
    339472730811,
    341021855235,
    342582761525,
    344155575724,
    345740425648,
    347337440867,
    348946752755,
    350568494503,
    352202801165,
    353849809727,
    355509659006,
    357182489896,
    358868445176,
    360567669718,
    362280310421,
    364006516312,
    365746438505,
    367500230338,
    369268047319,
    371050047230,
    372846390109,
    374657238367,
    376482756756,
    378323112444,
    380178475052,
    382049016727,
    383934912129,
    385836338538,
    387753475840,
    389686506638,
    391635616270,
    393600992843,
    395582827307,
    397581313523,
    399596648260,
    401629031327,
    403678665563,
    405745756907,
    407830514518,
    409933150732,
    412053881205,
    414192924955,
    416350504393,
    418526845442,
    420722177545,
    422936733811,
    425170750981,
    427424469607,
    429698134058,
    431991992589,
    434306297495,
    436641305077,
    438997275828,
    441374474439,
    443773169932,
    446193635708,
    448636149673,
    451100994305,
    453588456733,
    456098828878,
    458632407501,
    461189494324,
    463770396147,
    466375424920,
    469004897863,
    471659137591,
    474338472207,
    477043235413,
    479773766662,
    482530411212,
    485313520354,
    488123451390,
    490960567946,
    493825239920,
    496717843773,
    499638762559,
    502588386126,
    505567111266,
    508575341818,
    511613488882,
    514681970926,
    517781213993,
    520911651840,
    524073726122,
    527267886551,
    530494591116,
    533754306215,
    537047506897,
    540374677026,
    543736309480,
    547132906408,
    550564979337,
    554033049528,
    557537648078,
    561079316224,
    564658605538,
    568276078219,
    571932307272,
    575627876830,
    579363382396,
    583139431092,
    586956641961,
    590815646278,
    594717087774,
    598661623024,
    602649921683,
    606682666883,
    610760555491,
    614884298500,
    619054621366,
    623272264357,
    627537982936,
    631852548160,
    636216747022,
    640631382934,
    645097276056,
    649615263828,
    654186201316,
    658810961723,
    663490436887,
    668225537684,
    673017194615,
    677866358267,
    682773999876,
    687741111869,
    692768708429,
    697857826070,
    703009524283,
    708224886110,
    713505018803,
    718851054527,
    724264150983,
    729745492168,
    735296289078,
    740917780501,
    746611233732,
    752377945483,
    758219242584,
    764136483009,
    770131056609,
    776204386146,
    782357928214,
    788593174200,
    794911651365,
    801314923832,
    807804593754,
    814382302391,
    821049731302,
    827808603601,
    834660685121,
    841607785841,
    848651761138,
    855794513233,
    863037992663,
    870384199735,
    877835186144,
    885393056527,
    893059970250,
    900838143027,
    908729848831,
    916737421735,
    924863257852,
    933109817395,
    941479626763,
    949975280747,
    958599444766,
    967354857311,
    976244332310,
    985270761752,
    994437118358,
    1003746458267,
    1013201924025,
    1022806747511,
    1032564253095,
    1042477860884,
    1052551090117,
    1062787562704,
    1073191006888,
    1083765261119,
    1094514278047,
    1105442128687,
    1116553006796,
    1127851233445,
    1139341261726,
    1151027681764,
    1162915225874,
    1175008774010,
    1187313359400,
    1199834174505,
    1212576577196,
    1225546097240,
    1238748443127,
    1252189509108,
    1265875382720,
    1279812352524,
    1294006916314,
    1308465789680,
    1323195914991,
    1338204470831,
    1353498881911,
    1369086829420,
    1384976261996,
    1401175407146,
    1417692783321,
    1434537212600,
    1451717833984,
    1469244117473,
    1487125878805,
    1505373295005,
    1523996920807,
    1543007705888,
    1562417013100,
    1582236637704,
    1602478827623,
    1623156304863,
    1644282288162,
    1665870516857,
    1687935276217,
    1710491424137,
    1733554419491,
    1757140352091,
    1781265974434,
    1805948735406,
    1831206815955,
    1857059167015,
    1883525549710,
    1910626578113,
    1938383764677,
    1966819568558,
    1995957447013,
    2025821910191,
    2056438579456,
    2087834249562,
    2120036955070,
    2153076041134,
    2186982239183,
    2221787747843,
    2257526319408,
    2294233352530,
    2331945991374,
    2370703232043,
    2410546036655,
    2451517455852,
    2493662760484,
    2537029583130,
    2581668070459,
    2627631047377,
    2674974193866,
    2723756235972,
    2774039151899,
    2825888394930,
    2879373134513,
    2934566517484,
    2991545951161,
    3050393410664,
    3111195772665,
    3174045178483,
    3239039429279,
    3306282416859,
    3375884593750,
    3447963486783,
    3522644258843,
    3600060324139,
    3680354022908,
    3763677362322,
    3850192831151,
    3940074296896,
    4033507994998,
    4130693621415,
    4231845541043,
    4337194126509,
    4446987243798,
    4561491903591,
    4680996100093,
    4805810862210,
    4936272546044,
    5072745401955,
    5215624454834,
    5365338742664,
    5522354965602,
    5687181606941,
    5860373597809,
    6042537609923,
    6234338076311,
    6436504057699,
    6649837094896,
    6875220214091,
    7113628284949,
    7366139971389,
    7633951564705,
    7918393049231,
    8220946827264,
    8543269623891,
    8887218211993,
    9254879746785,
    9648607690228,
    10071064548156,
    10525272955577,
    11014677049847,
    11543216598264,
    12115417039207,
    12736499512641,
    13412516180638,
    14150517789728,
    14958762674557,
    15846979494196,
    16826700293424,
    17911686535875,
    19118479390117,
    20467118034591,
    21982088073934,
    23693589504272,
    25639255199750,
    27866515220949,
    30435904036559,
    33425772673279,
    36939142143137,
    41113904424404,
    46138409298634,
    52276004752606,
    59905033201488,
    69586702897893,
    82185898886589,
    99098953681850,
    122714493144785,
    157432597776991,
    212195605543075,
    307847249308162,
    504073863339171,
    1041819477203788,
    3602333233586460,
)

if __name__ == "__main__":
    main()
