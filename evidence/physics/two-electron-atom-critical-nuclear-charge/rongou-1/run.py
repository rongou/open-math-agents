"""Two-electron critical charge by a weighted form bound.

Modified from moussan's Apache-2.0 verifier and trials at PR #272539
(311d98833c9d8574775773f9966d1ae81c16e235), in turn adapted from
jaykobdetar's PR #261521 (96e8bfd3fcb6f01eaf43ba0efc2c902ff1271598).
New here are the vector field, global weight certificate, shifted
integrals and bound. The trial data are unchanged.
"""

import itertools
import json
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, gcd, lcm
from math import factorial as fac

import numpy as np

Z = Q("0.91102822407725572")
GRID = 10**60

# x^i y^j w^k has key i*4096+j*64+k. Total degrees never exceed 62.
X, Y, W = 4096, 64, 1
r, s, u = {X: 1, Y: 1}, {X: 1, W: 1}, {Y: 1, W: 1}


def xyz(k):
    return k // X, k // Y % 64, k % 64


def collect(*parts):
    out = defaultdict(int)
    for scale, p in parts:
        for k, v in p.items():
            out[k] += scale * v
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    out = defaultdict(int)
    for i, a in p.items():
        for j, b in q.items():
            out[i + j] += a * b
    return out


def image(p, rates):
    """Return 2 D^2 r s u (H_Z + Z^2/2) p, exponential implicit."""
    D = lcm(2000, 2 * Z.denominator)
    t = int(Z * D)

    def deriv(q, neg):
        # D times a distance derivative including the exponential.
        out = defaultdict(int)
        for step, rate in zip((X, Y, W), rates):
            sign = -1 if step == neg else 1
            for k, c in q.items():
                n = k // step % 64
                if n:
                    out[k - step] += sign * (D // 2) * n * c
                out[k] -= sign * (D // 2000) * rate * c
        return out

    dr, ds, du = (deriv(p, k) for k in (W, Y, X))
    mid = collect(
        (t * t, p), (-1, deriv(dr, W)), (-1, deriv(ds, Y)), (-2, deriv(du, X))
    )
    main = collect((1, mul(u, mid)), (2 * D * D, p), (-4 * D, du))

    def one(a, b, da, neg):
        cross = collect((1, mul(a, a)), (1, mul(u, u)), (-1, mul(b, b)))
        h = collect((1, da), (t, p))
        return mul(b, collect((-2 * D, mul(u, h)), (-1, mul(cross, deriv(du, neg)))))

    return collect(
        (1, mul(mul(r, s), main)), (1, one(r, s, dr, W)), (1, one(s, r, ds, Y))
    ), 2 * D * D


def coefficients(text):
    """Headers are decimal. Subsequent rows are signed integers in radix 62."""
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
    tokens = iter(text.split())
    for first in tokens:
        a = int(first)
        b, c, order, exponent = (int(next(tokens)) for _ in range(4))
        yield from (a, b, c, order)
        assert 0 <= order <= 26 and 0 <= exponent <= 11
        for n in range(order + 1):
            for k in range(n + 1):
                for j in range(n - k + 1):
                    if b == c and j > k:
                        continue
                    value = 0
                    for digit in next(tokens):
                        value = 62 * value + alphabet.index(digit)
                    signed = -(value // 2 + 1) if value % 2 else value // 2
                    yield signed * 10**exponent


def blocks(text, compact=False):
    """Read polynomial-exponential blocks. Store integer numerator polynomials."""
    it = coefficients(text) if compact else iter(map(int, text.split()))
    for a in it:
        b, c, d = next(it), next(it), next(it)
        assert min(a, b, c) > 0 and 0 <= d <= 26
        p = {}
        h = 1000 // gcd(1000, a, b, c)
        den = fac(d) * h**d
        for n in range(d + 1):
            for k in range(n + 1):
                for j in range(n - k + 1):
                    if b == c and j > k:
                        continue
                    i = n - j - k
                    v = (
                        next(it)
                        * (a * h // 1000) ** i
                        * (b * h // 1000) ** j
                        * (c * h // 1000) ** k
                    )
                    v *= h ** (d - n) * (fac(d) // (fac(i) * fac(j) * fac(k)))
                    if v:
                        p[i * X + j * Y + k] = v
                        if b == c:
                            p[i * X + k * Y + j] = v
        if p:
            L, scale = image(p, (a, b, c))
            yield (a, b, c), p, L, den, scale


def mirror(block):
    (a, b, c), p, L, n, d = block

    def swap(q):
        return {i * X + k * Y + j: v for m, v in q.items() for i, j, k in [xyz(m)]}

    return (a, c, b), swap(p), swap(L), n, d


def divide(p, step):
    """Monic division by x+y or x+w, with remainder free of that variable."""
    q = {}
    buckets = [{} for _ in range(64)]
    for k, v in p.items():
        buckets[k // step % 64][k] = v
    for n in range(63, 0, -1):
        for k, v in buckets[n].items():
            if v:
                q[k - step] = v
                old = buckets[n - 1]
                z = k - step + X
                old[z] = old.get(z, 0) - v
    return q, {k: v for k, v in buckets[0].items() if v}


@cache
def small_log(n, d):
    """Bounds on log(n/d) for 1 <= n/d <= 2."""
    assert d <= n <= 2 * d
    a, b = n - d, n + d
    scale = 1 << 864
    lo, hi = scale * a // b, -(-scale * a // b)
    low = high = 0
    # Odd terms of 2*atanh(a/b) through degree 599.
    for m in range(1, 601, 2):
        low += lo // m
        high -= (-hi) // m
        lo = lo * a * a // (b * b)
        hi = -(-hi * a * a // (b * b))
    # Remaining sum <= (2/(1-1/9))*(a/b)^601.
    return Q(2 * low, scale), Q(2 * high + 3 * hi, scale)


@cache
def log_bounds(a, b):
    if a < b:
        l, h = log_bounds(b, a)
        return -h, -l
    e = (a // b).bit_length() - 1
    l, h = small_log(a, b << e)
    p, q = small_log(2, 1)
    return l + e * p, h + e * q


@cache
def pole(a, b, n):
    """Integral of x^n exp(-ax/1000-bv/1000)/(x+v) over x,v >= 0."""
    if a == b:
        h = Q(fac(n), n + 1) * Q(1000, a) ** (n + 1)
        return h, h
    if n:
        l, h = pole(a, b, n - 1)
        t = fac(n - 1) * Q(1000, a) ** n
        l, h = n * l - t, n * h - t
    else:
        l, h = log_bounds(a, b)
    if a < b:
        l, h = h, l
    return l * 1000 / (a - b), h * 1000 / (a - b)


def singular(p, a, b, c, step):
    # The absent variable has rate c, the remaining non-x variable rate b.
    if not p:
        return Q(), Q()
    deg = max(k // step % 64 for k in p)
    powers = [fac(j) * 1000 ** (j + 1) * b ** (deg - j) for j in range(deg + 1)]
    sums = defaultdict(int)
    for k, v in p.items():
        sums[k // X] += v * powers[k // step % 64]
    lo = hi = Q()
    for i, m in sums.items():
        l, h = pole(a, c, i)
        if m < 0:
            l, h = h, l
        lo += l * m
        hi += h * m
    return lo / b ** (deg + 1), hi / b ** (deg + 1)


def transform(p, abc, omit=None):
    """Factorial rescaling then translation by (1,1,1)."""
    degree = max((sum(xyz(k)) for k in p), default=0)
    den = lcm(*abc) // gcd(lcm(*abc), 1000)

    def weights(a):
        return [fac(j) * (den * 1000 // a) ** j for j in range(degree + 1)]

    xx, yy, ww = map(weights, abc)
    factors = [den**t for t in range(degree + 1)]
    coeff = {}
    for key, v in p.items():
        if v:
            i, j, m = xyz(key)
            coeff[key] = v * xx[i] * yy[j] * ww[m] * factors[degree - i - j - m]
    if omit:
        # The other polynomial does not use this variable. Only the constant
        # coefficient of its translated partner can participate in the dot.
        compressed = defaultdict(int)
        for k, v in coeff.items():
            compressed[k - omit * (k // omit % 64)] += v
        coeff = compressed
    for step in (X, Y, W):
        if step == omit:
            continue
        out = defaultdict(int)
        for key, v in coeff.items():
            for d, n in shifts(step, key // step % 64):
                out[key - d] += n * v
        coeff = out
    return coeff, factors[-1]


@cache
def shifts(step, i):
    return [(step * j, comb(i, j)) for j in range(i + 1)]


def dot(U, V, abc):
    """Integrate a product of two polynomials given their transforms."""
    p, n = U
    q, m = V
    if len(p) > len(q):
        p, q = q, p
    a, b, c = abc
    return Q(sum(v * q.get(k, 0) for k, v in p.items()) * 1000**3, a * b * c * n * m)


def pair(left, right):
    """Integrate a pair of unsymmetrized blocks. Only the last moment needs logs."""
    rates, p, L, n, D = left
    other, q, K, m, E = right
    a, b, c = abc = tuple(x + y for x, y in zip(rates, other))
    P = transform(p, abc)
    H = transform(K, abc)
    N = dot(P, transform(mul(mul(r, s), q), abc), abc) / (n * m)
    M = dot(P, H, abc) / (n * m * E)
    # L = r*s*C + r*d(x,y) + s*e(x,w).
    l1, l2 = divide(L, Y)
    C, d = divide(l1, W)
    e, rem = divide(l2, W)
    assert not rem
    reg = dot(transform(C, abc), H, abc)
    lo = hi = reg
    # Multiply L/(rs) by K. For each single pole, divide K by the same
    # linear factor, so only a two-variable polynomial remains over it.
    for J, step, otherstep, rate1, rate2 in ((d, W, Y, b, c), (e, Y, W, c, b)):
        B, R = divide(K, step)
        val = dot(transform(B, abc), transform(J, abc), abc)
        x, y = singular(mul(J, R), a, rate1, rate2, otherstep)
        lo += x + val
        hi += y + val
    return N, M, lo / (n * m * D * E), hi / (n * m * D * E)


def energy_pair(left, right):
    """Just N and M. The upper witness needs no residual-square integral."""
    rates, p, L, n, D = left
    other, q, _, m, _ = right
    abc = tuple(x + y for x, y in zip(rates, other))
    right_transform = transform(q, abc)
    n_val = dot(right_transform, transform(mul(mul(r, s), p), abc), abc)
    m_val = dot(right_transform, transform(L, abc), abc)
    return n_val / (n * m), m_val / (n * m * D)


def energy(rows):
    """Accumulate half the two moments of an exchange-symmetric trial."""
    low, high = [0, 0], [0, 0]
    for i in range(len(rows)):
        left = rows[i]
        swap = mirror(left)
        for j in range(i + 1):
            right = rows[j]
            factor = 1 if i == j else 2
            if left[0][1] == left[0][2] or right[0][1] == right[0][2]:
                choices = (left,)
                factor *= 2
            else:
                choices = (left, swap)
            for new in choices:
                for k, value in enumerate(energy_pair(new, right)):
                    low[k] += factor * (value * GRID // 1)
                    high[k] -= factor * ((-value) * GRID // 1)
    assert all(a <= b for a, b in zip(low, high))
    return low, high


def energy_bound(sums):
    low, high = sums
    assert low[0] > 0
    ratio = Q(high[1], high[0] if high[1] < 0 else low[0])
    assert ratio < 1
    return Z / (1 - ratio)


def self_test():
    # Constant trial polynomial times exp(-r-s). In dx dy dw units the
    # overlap is 1/16 and its 1/u moment is 5/128.
    block = next(blocks("2000 1000 1000 0 1"))
    norm, form, lo, hi = pair(block, block)
    assert norm == Q(5, 128)
    assert form == (1 - 2 * Z + Q(5, 8) + Z * Z / 2) / 16
    assert lo <= hi and lo * norm > form**2
    test = next(blocks("1200 950 250 2 2 -1 3 4 -5 6 3 -1 2 3"))
    assert pair(block, test) == pair(test, block)
    assert pair(block, test) == pair(block, mirror(test))
    assert pole(1000, 1000, 3) == (Q(3, 2), Q(3, 2))
    assert energy_pair(block, test) == pair(block, test)[:2]
    exact = pair(block, test)[2:]
    fast = residual(split_left(block, None), split_right(test), (0, 0, 0))
    assert exact == fast
    a, b = square([block])
    assert a == 2 * (lo * GRID // 1) and b == -2 * ((-hi) * GRID // 1)
    assert square([block], fold=False) == (2 * a, 2 * b)


# Spatial majorant and radial vector field. Every parameter is exact.
UNIT = 10**8
WEIGHT = [
    98875244,
    -98673227,
    19744489,
    -32081862,
    -14100189,
    80159292,
    3065206,
    -28354207,
    -717013,
    6817162,
    189316709,
    149170393,
    602058132,
    -403368193,
    -109197979,
    -324470018,
    -276193425,
    -404550822,
    103003557,
    139933847,
    211879519,
    88714941,
    -22940125,
    -44491445,
    1289892,
]
H = Q(14856274, UNIT)
CONTROL = [
    11438930,
    -29747956,
    54228067,
    49816292,
    -10015425,
    92522429,
    4552320,
    20608064,
    95549344,
    -131806062,
    68156637,
    34881141,
    -42129548,
    151161606,
    -60029321,
    2440222,
]


class Poly:
    """Small exact polynomials using the same exponent keys as the trials."""

    def __init__(self, x):
        self.p = x if isinstance(x, dict) else {0: x}

    def __add__(self, y):
        if not isinstance(y, Poly):
            y = Poly(y)
        return Poly(collect((1, self.p), (1, y.p)))

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        if not isinstance(y, Poly):
            y = Poly(y)
        return Poly(mul(self.p, y.p))

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out = out * self
        return out


def weight_polys(r, s, u):
    """Numerators multiplying 1, exp(-3r), exp(-3s), exp(-r-s)."""
    data = iter(WEIGHT)
    c = next(data)
    t = r + s - u
    p = q = Poly(0)
    for i in range(5):
        a = next(data) + (next(data) * 3 * t if i < 4 else 0)
        p += a * (3 * r) ** i
        q += a * (3 * s) ** i
    m = Poly(0)
    for i in range(5):
        for j in range((4 - i) // 2 + 1):
            a = next(data) + (next(data) * t if i + 2 * j < 4 else 0)
            m += a * (r + s) ** i * (r * s) ** j
    assert next(data, None) is None
    return c, p.p, q.p, m.p


def merge(rows):
    """Add all terms at equal rates, preserving exact block normalizations."""
    out = {}
    for rates, p, L, n, D in rows:
        if rates in out:
            _, q, K, m, E = out[rates]
            assert D == E
            den = lcm(n, m)
            p = collect((den // n, p), (den // m, q))
            L = collect((den // n, L), (den // m, K))
            n = den
        out[rates] = rates, p, L, n, D
    return sorted(out.values(), key=lambda row: -len(row[2]))


def split_left(block, poly):
    """Split poly*L = rs C + r d(x,y) + s e(x,w)."""
    rates, _, L, n, D = block
    T = mul(poly, L) if poly else L
    B, R = divide(T, Y)
    C, d = divide(B, W)
    e, rem = divide(R, W)
    assert not rem
    return rates, n * D, C, d, e


def split_right(block):
    rates, _, K, n, D = block
    return rates, n * D, K, divide(K, W), divide(K, Y)


def residual(left, right, shift):
    rates, n, C, d, e = left
    other, m, K, s_div, r_div = right
    a, b, c = abc = tuple(x + y + z for x, y, z in zip(rates, other, shift))
    lo = hi = dot(transform(C, abc), transform(K, abc), abc)
    for J, (B, R), step, otherstep, k, l in (
        (d, s_div, W, Y, b, c),
        (e, r_div, Y, W, c, b),
    ):
        if not J:
            continue
        val = dot(transform(B, abc, step), transform(J, abc), abc)
        x, y = singular(mul(J, R), a, k, l, otherstep)
        lo += val + x
        hi += val + y
    return lo / (n * m), hi / (n * m)


def square(rows, shift=(0, 0, 0), poly=None, fold=True):
    """In folded mode return half the full integral for a symmetric weight.
    Otherwise return the full integral for a single unsymmetrized weight."""
    orient = []
    for row in rows:
        if row[0][1] == row[0][2]:
            orient.append([(row, 2)])
        else:
            orient.append([(row, 1), (mirror(row), 1)])
    rights = [[(split_right(block), mult) for block, mult in line] for line in orient]
    lo = hi = 0
    for i, line in enumerate(orient):
        lefts = [(split_left(block, poly), mult) for block, mult in line]
        for j in range(i + 1):
            factor = 1 if i == j else 2
            choices = rights[j][:1] if fold else rights[j]
            for left, p in lefts:
                for right, q in choices:
                    m = factor * p * (1 if fold else q)
                    a, b = residual(left, right, shift)
                    lo += m * (a * GRID // 1)
                    hi -= m * ((-b) * GRID // 1)
    assert lo <= hi
    return lo, hi


def endpoint_polys(upper):
    # X denotes r, Y denotes v=s-r. Partial derivatives below hold the
    # other radius fixed and are evaluated before this substitution.
    r = Poly({X: 1})
    v = Poly({Y: 1})
    s = r + v
    S = r + s
    u = S if upper else v
    E = (1 + r) ** 3 * (1 + s) ** 3

    def radial(r, s):
        P = Pr = Poly(0)
        for i in range(4):
            for j in range(4):
                a = Q(CONTROL[4 * i + j] * comb(3, i) * comb(3, j), UNIT)
                P += a * r**i * s**j
                if i:
                    Pr += a * i * r ** (i - 1) * s**j
        Er = 3 * (1 + r) ** 2 * (1 + s) ** 3
        return P, Pr * E - P * Er

    P, B = radial(r, s)
    L, C = radial(s, r)
    D = 2 * H * r * s * S**2 * E**2
    T = 2 * H**2 * r * s * (Z**2 * r * s - Q(5, 2) * Z * S) * E**2
    T += (
        H
        * E
        * (
            (2 * s * S - r * s - 2 * Z * r * s**2) * P
            + (2 * r * S - r * s - 2 * Z * s * r**2) * L
        )
    )
    T += H * r * s * S * (B + C) - r * s * (P**2 + L**2)
    F = (1 + H * Z) * D + u * T
    # Numerator of W is positive at r=1, v=0.
    assert sum(a for k, a in F.p.items() if k % X == 0) > 0
    c, p, q, m = weight_polys(r, s, u)
    return {
        (0, 0): (c * F - UNIT * D).p,
        (3, 0): mul(F.p, p),
        (3, 3): mul(F.p, q),
        (2, 1): mul(F.p, m),
    }


def matrices(polys):
    den = lcm(*(a.denominator for p in polys.values() for a in p.values()))
    d = max(k // X for p in polys.values() for k in p)
    e = max(k // Y % 64 for p in polys.values() for k in p)
    out = {}
    for rates, p in polys.items():
        A = np.zeros((d + 1, e + 1), dtype=object)
        for k, a in p.items():
            i, j, l = xyz(k)
            assert l == 0 and a * den % 1 == 0
            A[i, j] = int(a * den)
        out[rates] = A
    return out


BITS = 1 << 155
ORDER = 18


@cache
def exp_interval(x):
    """Enclose exp(-x) by alternating Taylor bounds and eight squarings."""
    assert 0 <= x <= 256
    term = s = Q(1)
    for j in range(1, 41):
        term *= -Q(x) / (256 * j)
        s += term
    lo = (s - term) * BITS // 1
    hi = -((-s) * BITS // 1)
    assert lo > 0
    for _ in range(8):
        lo = lo * lo // BITS
        hi = -((-hi * hi) // BITS)
    return lo, hi


@cache
def axis(n, k, a, b):
    """Twice midpoint and width for all images x^i exp(-k x), scaled by BITS."""
    m = ORDER
    if b is None:
        M = np.zeros((n + 1, n + 1), dtype=object)
        R = M.copy()
        if k:
            assert k * a >= n and isinstance(a, int)
            _, val = exp_interval(k * a)
            M[0, :] = R[0, :] = [a**i * val for i in range(n + 1)]
        else:
            for i in range(n + 1):
                for j in range(i + 1):
                    M[j, i] = 2 * BITS * comb(i, j) * a ** (i - j)
        return M, R

    # (1+t)^m times the two Taylor polynomials in k(b-a)t/(1+t).
    lo, hi = exp_interval(k * a)
    lower = [0] * (m + 1)
    upper = [0] * (m + 1)
    for j in range(m + 1):
        val = sum(
            (k * (a - b)) ** l * comb(m - l, j - l) * Q(1, fac(l)) for l in range(j + 1)
        )
        low = val if j < m else val - (k * (a - b)) ** m * Q(1, fac(m))
        lower[j] = min(lo * low, hi * low) // 1
        upper[j] = -((-max(lo * val, hi * val)) // 1)
    # Clear a common positive denominator d^n for this entire axis.
    d = lcm(a.denominator, b.denominator)
    A, B = int(a * d), int(b * d)
    M = np.zeros((n + m + 1, n + 1), dtype=object)
    R = M.copy()
    for i in range(n + 1):
        base = [0] * (n + 1)
        for j in range(i + 1):
            for l in range(n - i + 1):
                base[j + l] += (
                    d ** (n - i) * comb(i, j) * A ** (i - j) * B**j * comb(n - i, l)
                )
        base = np.array(base, dtype=object)
        p = np.convolve(base, np.array(lower, dtype=object))
        q = np.convolve(base, np.array(upper, dtype=object))
        M[:, i] = p + q
        R[:, i] = q - p
    return M, R


def positive(A, I, J):
    total = 0
    for (k, l), C in A.items():
        d, e = C.shape
        P, R = axis(d - 1, k, *I)
        Q, S = axis(e - 1, l, *J)
        B = P @ C
        low = B @ Q.T
        if k:
            low -= (R @ abs(C)) @ (abs(Q) + S).T
        if l:
            low -= abs(B) @ S.T
        total += low
    return (total >= 0).all()


def check_spatial():
    edges = [0, Q(1, 4), Q(1, 2), 1, 2, 4, 8, 16, 32, None]
    cells = list(itertools.pairwise(edges))
    count = 0
    for upper in (False, True):
        A = matrices(endpoint_polys(upper))
        tasks = [(I, J, 0) for I in cells for J in cells]
        while tasks:
            I, J, depth = tasks.pop()
            if positive(A, I, J):
                count += 1
                continue
            assert depth < 18, (upper, I, J, depth)
            a, b = I
            c, d = J
            if b is not None and (d is None or b - a >= d - c):
                mid = Q(a + b, 2)
                tasks.extend([((a, mid), J, depth + 1), ((mid, b), J, depth + 1)])
            else:
                assert d is not None
                mid = Q(c + d, 2)
                tasks.extend([(I, (c, mid), depth + 1), (I, (mid, d), depth + 1)])
    print("Verified", count, "rectangles at the two angular endpoints")


def enclosure(lower, upper, plain, radial, both):
    low, high = lower
    c = WEIGHT[0]
    assert c > 0
    g0 = Q(c * plain[0] + radial[0] + both[0], UNIT)
    g1 = Q(c * plain[1] + radial[1] + both[1], UNIT)
    assert 0 < g0 <= g1 < Q(9, 10) * plain[0]
    delta = 1 - Z
    assert delta * low[0] - high[1] > 0
    d = delta * high[0] - low[1]
    den = low[0] - g1 / delta**2
    assert den > 0
    lam = d / den
    assert 0 < lam * H < 1
    return Z / (Z + lam), energy_bound(upper)


def output(lo, hi):
    places = 48
    unit = 10**places
    a = lo * unit // 1
    b = hi * unit // 1 + 1
    old_lo = Q("0.9110282240772557115180109994934627351047")
    old_hi = Q("0.9110282240772557115182812790965924377008")
    assert 0 < old_lo < Q(a, unit) <= lo <= hi < Q(b, unit) < old_hi < 1
    assert Q(b - a, unit) < Q(9, 10) * (old_hi - old_lo)
    print(json.dumps({"interval": ["0." + str(k).zfill(places) for k in (a, b)]}))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to run the certificate")
    self_test()
    check_spatial()
    core = list(blocks(TRIAL, True))
    lower = merge(core + list(blocks(RESIDUAL_CORRECTION, True)))
    upper = merge(core + list(blocks(ENERGY_CORRECTION, True)))
    assert len(core) == 44 and len(lower) == 78
    low = energy(lower)
    high = energy(upper)
    _, p, _, m = weight_polys(Poly(r), Poly(s), Poly(u))
    plain = square(lower)
    radial = square(lower, (3000, 3000, 0), p, False)
    both = square(lower, (2000, 1000, 1000), m)
    output(*enclosure(low, high, plain, radial, both))


# Header: three rates in thousandths, degree, decimal exponent.
TRIAL = """
1200 950 250 19 6
Cx9uiR0cTz5und8TuyUG 1hNTWUAqFe4IkTcEvN9n 10mAqGjercnWMn4KWTjD 4my778OZfII0o02yI9SB DIt2zmLDlorsJoMzVuM 7FrTMIE0Fiyclo5jjiK 2IJnhR3oXYEozvTKfFW da4bZCF2Q02KEr36w6O
QxTgK4dJWL381upNuOK 1cli7wcOURVkB04M3c5g 1cTpJsMEEJsnOCsWSKR otfupNZgcnZaPgU8rd FtF2FMZ3rBrfx0G9eT 3WXZ8wu5UaOoJUyEPn 50tC0t28J4dyUvwZBWh 33bSEu6spmTOlCrpuYd
12616dcUBiltnEXWcBN DsjFqtnW8STaBRDgeiT B8q4v2TGEAVNI6kyQRF Tz4DqhOd6kpjuOdEecJ BpG7WkusQ73chxYr0s 5cpYj0BFD5dcX0dJEc 1jNAp2N4lau4iu0gB0 NOUy7R0jDHwPvqLds
2EYe4QwqIYbr3Vmt6 bgt7PTBh4U8k9OzQ7W L0kWmcVoAzmutHHfOw 70AwXFYOyfWIREXbmS 1gvcTKlVxvo6QBcKNG 1mSLmcbVcbro7lkPA3s 1EnCmLTATtF9SkXirIA RlUaEBGuwVYbtt1a2c
4RouTThyQYme8ofgZ62 4Pr1ZnjQ9enH0X8s9So 6vhYeOAq0nKfvvsQ8tU 1LMsKZYasftBpAvhqf bYm7m5uu1Iav5N81L BNxrTk5p1bxKDbCrL 2PumVbjKEz7qCB8yf B7cAP1EzJBKPDjnR
9gTX1G6ZWmz8X76w 4NpZMRgC5GI5D1EnzH 2GeBDEk7E4oHSwpiT5 kCaUSTDEztnV4eFnl B1PM2Y2hy78czxapD 1Rm5AcpE8GW5jJlUt DNcZEbejvWOx9bH8n1 8JVS7kwNVFxPzyrUvN
2xUGniAPStyLpD0m0h m16x7zCHpTt3tRab5 aTrKN0s7o7sDqWHEAp TlPTgWTjM6MxK7xzzP BWu5rOhlRdMokCwU5t 1F9jrfUvxA8wqUPCC4f 1fdLS2vH1r25JJs1n5v YvMEiVg1rFJvUPfr0l
991mKqblyC3e1X0DQ 3vbhZMcAXoA5D6oUm 1AXowqlzVscyFJ32m ErDRsRsyLbnLZxIs dVUiuZ7BA0Ph5sW 1KaJsP46teL6fQbb uzuEfFJ63ojKUQP UMs7GGvJuZl1x1mvW
Ekjbu54ncKepkGjz2 4lt27Ogd1UghbeS0A 17IrocuCDbztWXybC 80f8QyrY4iVAVsl0 301sgdot69Xi8Ov3 1XXL7m86BEenb0B2ZW sDsr8F8mk1cCRbB3C J039JBUJZe8F7RFpS
4vUtVBRldb0Z168GM nubYdhZmeubbtEeC 4SCvAzXKMmsOIEXiX0 38lwCx0eAhUVHBZS76 1C6FArapohRifAL1Nu Ktlx25dP0s6oh42m2 Axaqov1nyBvqrjyRs6 AzZ6g4CWxxAubZdgVc
4ZaUxv4POmndUtz7Zk GiSMz2V1ViCbXNv8nS bFimbAtal4BIIw4vQE d26914mq0Q4h0sIJx5 xtwnjnjxkL5KqbbT OeCl9Fsc0Eg87ltt 7Bza9MbWfckLH7gX 1OYR3NXL0IFqpCDt
KJpWJuOMYXHMGE AzKMUcBxh1Sp5m8 7AfZOYGZaVK6tFS 3MR3KQtletRs57C 3FpgJidGpkXF35jox 1UreFIXn1EyRntd4D TXtxVlXkFkZHwVpR 6ji6F4GSiqn33CjB
coHI3D8DEzybjoj QJu4rOPXLO62DHK M0w0XuwsOE3cCE4 ATnJv5RK3fLhYbITt 5WGXl9h6QZCWVnG2d 1u4A6urAFalMrJ9WB UCyfCrq546Xuo5RV 4af93fqDWU0wJ41p
iy3xXeXhLyaGvjK VZxQqZJuaMpEySWJL JtFUxNUsCxuySyfKL 7R9ptbrp2jshyUNXV 25ECg3jx7Pe6TfE7b Ov5H9Xj6IMBk6Bfl 1N1GUXhuyy5lhMgB4N 17u5rZsnkhvla5Wjuf
STRROpdQFDcOz8pjB 8ceeAfca1C8EQw12b 2rkQCrKcAWDIhScMNL 3qVEDPfgpbSzNLUZrv 1iyiTXM3twOkmDWjfV 1JfFMLs5DWOBatC3rp CdOIjjF1iCucXugow9 XaH2fm7Ut7wKQwe3gQ
64PsTKTv909j8GU8 2P1HB6QmvmASuUmC gMi3aJtKyQPzcnU 7b98KbJy4O5zcME b9ijZ5wCs0tmmT 1PRPbCfU9AEDpHT sg42qonmXgL3Qh PoaVWpfQSYcW91
AYhHNf2J8wR3Pr Ki96XRTjCOgFkZCI 95ZbgluTuNgDRk7G 2pryPiM6aaPb3d6u catZ6vmqF0ssrGW 2HGgVNmEf9Qu4U4 3X4IEglzsY2e1EF 2hAUAuEot9srHgF
1MpTXTquC9kdAcx 15ucwo7SrcviJcOC2 XbBwMI89UUspC7Vm BOgHAKx2m5WaXqjI 2rLZRs7BCQX1OEDC NxuBUsKjYiLxE50 72Sac5HqM6QRmLj 7tJwYOVEglUKw2v
3Oz3WAWWv0kAvg14w 1xPj7YpwinjfrVVSC idLRrut903FPNSUq CO4H0EpGrCGLdxOy 2HoR0RxfU54FpZoo 4aLJUgMYSvw0zNX 9iktNYpqvH6XsFASm 6uHOO7Wjg3N81s8ju
2l0kcitskmcwEA9dG pY7jnJNYNwGtbaNK BMDruUm7KKrkavJq NghLYwfS6xct9obtC NhWmrWJw3JraoZ2kE AMP3rx9I1P3LGdHEC 3MIQgYACUnUKpJpYE aEqZ9SrN8qV2etKSQ
1GaUKNMtF1M7w8iMB8 cBfFn3eDYweWD1zrm 1FLuf6sVgOJIKXHTrX 40lwZ7DZYkXv07kRTE IRJzRQPGNtftrUPCfr aUWPfc6HNjlAuyD Du4yr45s3ysvtIv 3pdK1YRlJbNHFiN
bScOvf4HD8IGb9 7p9LYKxXbwJrE8 AoBpeviGkheB80 6WWqqqG30OKO8k 371Rbj96Fq8kL0 1J3dWe0KoI8fNW VMdJeyJxIDLIe 21l8K3xs5J03gswF
qrwpQi5SWS5EldL G8iiwKh0J1wBOcH 3LFJzQSIIOUp1SL 1ZjtAQX1BrN3Th RxbOweG0PcBwzg Jr4RroBSmh0nlO A6OveQca2TFK8G 4OeD9KatkYDFLC
6kM2iRx5xUWc3Dip 3A80odyVKwYELZwJ 13ME06sl5R6u3K55 FwGCMfSZUe5NZSj 1lIjHsP2Det6L8H zLzhzWFRsfPU32 w6T6jnOVSTRUPC WEOi5ysGRfk2A4
LRvEgMkMWWcmAStH BSnGbM3x8HD4OpVT 48umdUwZlDHaMQ0Z 18I8S2so3vMkOuHj C7T0hRk8cJgvhRt 1IWWVqD7XAOyDiM 2a4SVMJTEW22nvq 11rmISrpqmfx2wf17
eZRedCcRA4pzifC5 FtlMi1j2yDxNjzYl 4l5AKUxmXhFnGCRd 11Nvw1vsisqfylOn 3MBeYFw3AUtOtgR 2kGsh6ALTcY0DauTL 2Frh9lMyndHmKMduP xjMkN3TrlT7YlBlN
JIZQRO9dfT5N4x77 4kykCeKWViqevsjT 5jMCBaAjSxfvfyWLX 7XKAfRy0KoTIAINIX 3Y2RsodLUl3JW1E1H 1EEAQB8PIoOa5ARrz 37JOtomdhpOHdsa2j OBCe1g8AtNxOszciH
Corn6FcmaVUQ3jKl9 zEwD5p2HXUM17hFmu 1BA5SbbGvBOjriHq5V 8JgHInHmIAkpSez7Vy 3M7Srh7clZpUx5w 1EcgvugVy4aXD5C KBHM9t4ZcSTHa0 2Z1ck1hyd2eSW2
1EAZLJK1UNn2Rh 1HDzuU3Y0fxzsj kiBN1L7QMfDmN MWfXth6DsrI93 9jUVYaa8VOMzh 3ugTMELyFXaWd 1V1pC1Tgxvj0N BgQ7VVUcDBamodM
4j9wl7Lz02Yi0Ms 1OwjyFlsR06EVY2 GWUYN9ZDowCL7Y 1H363ipxrSEMwH 3NpQoy96VnVI3p 2HGMDjjdb8x9bj 1A9yNVRgfYb3Fd WBsWzfhjAC5W5
DCeJ2M7rvHlQ9 dLkaHGSDG3rzDgq HbtFExhO4WyWUgg 5kHb36AMxGFayie 1LOGDHDCu764iAW 67LDtoZSPvK8tS 7vLFtQRQahRFLN 6eaWvEB3IFBF71
3fVZNji3gJ9jBH 1hZnU8sANyy3rh 23N6g2B95G79N3pi 120srSBwYHOHsg5Q Miu899RRwy9aJWG 65Z7nlAWNunMuZm wCZB173FrKi9qI DfuQPgOXKdqkwJ
IRCmJznBqdCA7T BKKbuoVf2lk7m9 6IsOloRAh4hhop5W 3fCPIkAR5nwGYOX8 1PPnk3nDRO0eGu88 PtacowZFFTnQTNQ 5KfNSNOalq5OBli 2IYVs0cs1qCGF2
kjiCf4k5eOKwjB Hp7IX1QOvUYiAMgc CgI0UMUU9xIaUUZ4 5Ibu0K8WXevAS7by 1hclYnHMOEBQFrpS PfWZzYklNv8OeUW 2zr1F7uJQ6QucxE hDcLXaiP5YExqyZm
gdYLbnh1owd96wZK JW3jTJoqR6KftgnC 6jtNb2vv87kg1gnw 1pX1Xq61R6NjriNM 15okaiY7bhHyvxuDW 2EG62TfOeMBkcj4sw 18SMS7vTowiSHmNxq Q2Pk2wqFhh0XgGbE
1sWriX2XTBG4cuk7f 6sZhi4x8Kbv9najIK 41CB6bFe1VVw64vdw UIebdRqfKh1e75dWr JeSalyxX5py9fdkRU 3H1Zi3VsmQh0ucONtB I751LGRMxYwUIv 6Ok1KP36iwtdqz
1azHbDHhmbMQtj 7ku2iE7E52b1X A78WvXrXYR2U0 8vmFeBkCl7mDG 5A8x6wSjvWonM 2Wm44JIfkJusC 17g7v4bYGo8li T9rowXQWCYL0
BjHIoh8VF4tE 4aFbn9x1SId0 11XxIF2ytzHRX4l OjykLTbB7tC40j 75sXFHZUiexC17 1AN0GuRVcyM6w5 GYJ15536ywECE O0zoApEeOuaxC
FVJlmPqa23L2I 7yyfRwuFoG8TQ 3eMS6ur6XeC5G 1YLP8OlBk6OPE dCGHovClYvMI 3U7h1TG2NkqvvDf 1UhpfyezJyL61KX TXpxeeUzodr1Ib
6UcVMXnPYjOVpn 6VBZjnF9UMChv wkOjlVriDatQC j8jfUlO2C3bum OqVaij3KI0IR4 BlrqIARxt0Jgk 56vSXIOaNaM5s BRORxQRdAlKh8Nr
5SEeYOttPfQhpMz 1toUmPfesnq9UsB UcAIUGa3eIe3At 3tnnDIc6K4I5BP 1tLoZjaGEaQ4Wi 21W6o4wZRb5MxK 1Dr5ucr7nUymLA bbKHjl9PEKydm
ZuCYQizuJm4hRLp JPww8yJLscodrWh 7Kxbvj5EHWOKid9 28hyiaaK0vDPsax PZp70PUg48p8DP 1fn26awk45ev8M 5Dk0Rffc4LZ8OA 3dRNZiCydvplFI
1hhPJkuoTjeIpvs7 15QCiFVccGyVHiI3 RcNddmGJ2MQSz2J 8oAepkSgX8LUKVJ 25S9Xj6QTBRuxdB BH6APD619TCtzJ BeMIVnziCwmlHi 4ViTY027iMxQnwsl
3fnPFXbWco5UdTsf 1dg9yti2c2gX08iH YyEREHj6bXCFMRP 9RNPAYGUB6Yrx5J 1aNgKlxMg3VZRcZ 9TcOG0rcLODelOVr C0uSCtWiNjHt8KWn 5ulQMD2arnhHx9NB
2B6lQ9FDgn9c6aV1 e1KIWt1iPvmxYwX 6XkITYaXD5ZhDmE5 bdUMcF7sPjQjNhpB KuJJwQM0tbCnkhXf 8Egz0BClpFbGESjX 1P6NXzp5t4q5kz0qq 1mhKwIChkN6O9uxnb
1AIhwOKU7x9rcHlEJ C7pYcN9PyCgvjVwua 4iQs2olGRMGxBGEBV 19JfaUQyYHugBI6SXA 1SoagYNvFyMCeW V2HzI3ZPx0Niy 72DgwobLDEmgG 1iMW3E6ow91u
1CrtnUWWJCVr9 wiompaZeYzJH XhX1KJWzN1eV GkL9PKvWitAH 7g3SB8uv9cpJ 3LMBx3oKMrA5 1PVVzW7OncyX aD7O5IMHn8T
EeH9wOEJWHp 5CBqra9Tn28X9E 1xL1KwO5csFPvW X3BycgwcIxBxo 4FSQAPIDgZuiy 2O5STTGwCeDfd 2ZYO2Yjid0JDj 1cFXxOROEpL1j
q4kUSgqFiTDn OSqGRqfnMBYR Ao06vpnMBlDJ 4bImN0Pks4Zb 1uzLKb5iCTZ9 HqyDAyJF8SO02E 7Nh6VIYVfnzQgq 2HJVWqaCGfxVfi
SIBY6kXlfTwGk 2G78BbEEz8AJb 6UNOgw86n3R5L 4gJAqEsqePdXn 2ZsPBPykx1I4Z 1FSWCqZmSHBab YnenEt1Q99Fp ExGvwzHyZyVB
xJRqJ2eo9xOl7G R2fnFRE1hTywES 9Cx8QKbKgqxS7a 2HzYIyvkNNjqMs CH4Nv6F6dwB44 EAr7CWVlxZWyd D20SIV5Z5ditb 7mOfYSXskUsTn
3vF2HhSlDJEp1 1nelDBQVmMG5p 33PPzZcgcwqm1dQ 1YWxTBGFZknLyMq ZmibtiivW24nWM ACz1mn5xIpDhf2 1lQcZUMzeK3t90 KggSkxKbukp8l
Y2wnmZtROfUff MuU6BhBtqEVll CBLv6FDqtoFof 9G5tIZ3hlfKBOAM 5Q4zB61CZYL4NOW 2B18HTAuehSdZ9Q gZuoOTXKp383cu 9gJ4I2Xby81ede
PEebRgero6RVm 1HFkENLp3ta0qt 135hTXHzZzcPh9 PvnOyMfkbMFQNzm INrWGTtJZ9kX4MQ 81CxmBsvAQguAxe 2k0BGDBrndpW7h0 jEg9pGE18OGXcI
6iCwh0YWCHDYpm 2Fmv36hDPCvb1j 10nNqzMxblm66IHo yVpbU3sTu15sHkO Su2varOqDg8VsA6 Abgj81vdxlDJKOw 38bSENS9jj0PkEe f7BaAgXGa5u1s0
1eaiFamIQkxvvSXK 35oGerlFAPOTW4XE 1e3ZQEnYXp6ECPS2 e2h3pIthWTBg73C Cp7QDlIbl2SZDgu 1xc08dyROyAAJDIX 9IrPgimubP32OxWI 5gmeuB0DhIJcm8La
2O7UaLJEobOkEYQY c8cN2KfqSri2p17T Pk3xSclY2nkFHyDS JClUX8JkL7oY4VgQ 49spJ6ZfzeJWFJZaN ybPFk8x5CC3egcHI MRBNekFRRRjtB7Hw3 6qgIJ6w9BLejt
2CQV6bp8reWHV RgH9WIi1d4Sv 3iUaAlT35610 7vVpycDMSNhO 5pK3I8JC3wXc 3JjmEYJ8INai 1gOsgIUMB6Ka nMoOfJmWgZo
MOsAq5hqPWm 9w2rDw77LbY 4L2DhxygymO 1sQGKYbGjXw nBYayqpT4M OS3EBdqTuyCMN 8oHHBmyC9fEsV 2GT4n5hnRHRo7
9sB0BIdngqnf HLEIybm7Qp0m Ft24xGjo7SPC 9ljSx8DYgsfU 596yBIYPwGxc 2U3FnnOK6ckO 18gD3A4oqjWi VWE9mmwuBgs
DqH98onx1dw 61wPEsUeCPm 1MbsT5vzt7CMf9 XeEE5KzYasXzd A1wjRDV8pBTId 1iC6ZuS1KD6c3 R0RB27bSDWwm epCcP8tV0pEw
S6HKgKTzxfC0 FYu1dGNtFbTe 7iNxHQau5o8e 3aXWUR92ZYsw 1brL0mKM1Skk i1MwwJ7VLWc 4ZcJAcXZIFdMvf 204vWbtg7z2B0V
fEryBGHbQ8EPh 9aUKux4Xb8oiT ECUf4TmEuEJb 1WJNHL5MGCvTm 1G6w9aZOPJ03y kLp7UyouDvFQ NnVLkqH1mI1M BGuzr0V9lXeO
568dnmzEwvLu EnWscOqou3jW7h 7AYIj5SQQ21HQv 2bcdKLEcfBbWYR icwnhzefg6oy3 6QvQ4HZLgRfaR 2kHuJrcHv2Lz0 3Joa4qhv1Jtr2
2B5qpLQpm6ata 1Agrvr9mNDLSS ZH61vjKmjSd6 joH4kmRPDmlCSl P1pVa0skt2BPUj 9ry0ZPNKUKrl0L 33p1A3i1IOTiFV eUQue85cifRkP
18wPaEQ2wKOkW 7y18BcqKy8PzC 69Ji7Oy1jxbzQ 3Wv2ICQzSkNvC 29JKzm9RfCuwY8V 1N90mnZff5MPfY7 aNFPAWD9npoX6L CKas0y7qIe96s1
3CWLh1Ytlyx7Dn NiVsSEH3htMdB FeD7daxVR2Ziy GVsaovelEDGRq 5eaZkXhYbNGwVOR 4Xc68UdcDQlztgN 27047WQoi89Mqmt lqp3pJIdY3SKaP
E462vwJnxwgOvT 2nARm65oQ8gRnt DoF3wIVtj2Mxm C0vWNXOlMdE7pIp EWXosbzSdU8omfN 7RvfXeyWkuutMUx 2uYVVX8TERwMrjl w02TRa8sqL84H1
ESPZGKL6lWY6fP ARLAUuEoDmzDNPV iPlnLI6Tfj574nn Pj1sYtjGnj5LgxN AkA49aX1yog5qLz 3hGN4vpk8T8mOyL 1RqOLSNNmIS6GleW 232wpesMe0nQkKkp
1OqLc2AKrKbghF9F ctIqi29HYtGzYlp D71HBLZszpXSzp9M 5DGOYwArhIl3NJy9 4bSOXFWeHEAdHafX 1FEso2MwkEm4DMHKe A4jjmik5q4Micvw5 6J7Jn7RSmatksLdgS
SOw0U3ID4YgI 8t5RBn3AxCVk 1MdMzMsk6ZP6 ZLL5cQJRWHn lHSaWBM3UHz WgJMuCdbD7b Ik5bZqDz8FF 9h0UpLRDBuz
4jtwOwWLcsn 2FBUMS20DsB 12iub5JiSLn U0Pae7XTkV DocO910OLh 6OJjRMbZb3 2wwQQtJV4D 1fUsyNmaqEE6S
aGZZoqEH2VXs 8LItOOFORqWo 9AXW8BbgW51 1lKkLYU66S5t 1RCICPkdOR2Z sSCGqWDZXuJ T5gJrDeoe6F ESqfTaIaBDv
6tgjrj3buvj 3DT9zFEWUS1 1UMuMkOrTbL gXftdnCo6P JUtYB9k3bF 5qm7TnWDCb2T4 2G3pkubGnDwvo dSVQD1xsh3uM
59RY8yKYIkK8 3LBOqQ4s3Gc9 3k1cacum561B 2VA4BNmhY6c3 1OYOvqoJXAKR i0AoX8KjEJH LCRrcxOIkIL 9vQaR8Jgr2T
4b5LpqCIwib 27dlnobgQiH JonYKTICfLMzc 8NnLuWHmHVt1E 2h2issYIVwrrE ZGjBxgfq55bo 2qRVz4XYYNNN 8yBqO53kFvwJ
6vXJIThLMrGh 46FYUKZk4owd 29AWlW4prrw5 136G8St4Ish9 UdxfTa6eSbh EByMuFlDI51 12rMRApyUzm1tS U92nHx5aBnCGc
Ahk3YQIANo3Dk 2pEkipu2YsF86 HeUU4GkRnNOQ ICKZVTkCSKHt IKtwNCIfKshp BotMMYyLai4L 6RndWemSASFF 3DTj6wcIOaCP
1WgRmCnWPGe3 3I5qmYv3rorIEu 1hT8DjAaF4rviu emPg7CGO1RWnq CMcQmS5tHNl9U 2NWN1m0rEBoJ2 LUL5vzRixKDD izPwvwWaHdDx
X7eI0crTVMmp J7XILcr0fEEP 9obWrAWdeN0b 9qRXxHunMlRruc 5nZGzZLuYqxJbO 2QZB9EyC74eLmS oRVeXYFzzJVQS CaL7sXuFdTdjg
xPVqyBI85k0Y 1Wy80vZOJ7PhR 1QoUvuGvWwKxp teNYKr0BkW3H RJ2psOZl3BSLfy JFL3KCjqgdY5Vu 8k2J1uOO2yJOqY 3Aifv7uTnXRgEY
v0E4X6GTeZAiK AEx57hRbQn6AM 24pLg2B5GUhor 3ZAZJZInikILX 1472fJ4aAuyYKQ8 zwgzYbBjS4Mo2m UmX6saadu9w2eW BymOQPYbgb3o3A
3qDZyCICRXpfq4 vUN8qNBmsVysY 3NoyYAAILLTxQ 1osdeqovowmrmKc 35mdZxOd4I0naM8 1i7kXVKi5bOzVqK i7CGoJUKGB6DB0 FGYh8azh1ppGaY
4KKVedvEydF6wS 1BmrwETHDQ5SUnF 947ebTYmjijgxLo 5lxrP8TPwdJ7JQ2 2Z7CFCnQTyIFctG wXkibipx660uty XhQLJJR5H6yyUtv OJldDWcl5dNC1eS
IzzJwIbcsQmc7Ow 95X5BUspqGcLSh6 3k24aToPWarD4Dbr saCWH7MIVocvDh2 ydkrSGJ0VWwm3pg K8CJZtu1sz2X4JYJ 15Ll9cRfJTo60VL4 1Z3qmLVm1eVE8GsUD
1lbZdrYeS88L TXAwRsoIOaj 3JzEfrMltff 3uvSCOZuAjY 3uFNq5cmRNg 2fF3HM6nODc 1WnBEWWRFaa oLM5gGVPFm
PUupCAjuy4 Ca6hiFCLiS 6BHrdo7D9c 31oQOdAOwU 1VpRXtDOce lg7eUbCve Pong2DHBu FADjRYhe0
6Q5yIuaUeeXn 24zbOUPrU9z5 QsEAq3KZTTr 4rUUN3WJfzE 9MMeq1u2HZ4 7E94w5AOL8u 4NTlnZNJJ98 2O20Tgh0j2s
1DrhmYL6WeC baOn1aCzfy INN9W5lTNc 8vvjqtLNAu 4Mr474K95c 28HqEFqSx2 131owdeqaW MY9DuL1MIhML
8HZVdHmXE1Gr 2DdahPOgdZYH 92N0RVjckn9 JaRUGFfNwAI IrgUEhmMc0E CLDA9eEKBMk 6ycA6dVXYAo 3dhmB3Oil3y
1oevdxO9N0e t4Sua95su2 Qj5btUlxLm D14iFqmNgS 6KPLE7TZo4 1EiyxTNg4jBd9 VBsFxRwLtVnL 9imEJJyYDyLb
1k4XSlAqa34Z SNbvmJo66zK kC9rORpAHSo Xx66UBaYgTK KBOohnex0vk AnTw0rtj7tU 5RxJNMC1mM8 2fYt5GNVOqU
1IDLTlDNv3M cwaRePhpUk 44pvxK1htTnTX 1owLcLc86cgXR dFVyoQO0fYVT 9gcx47jbVee5 MqDt3fuJGz1 1cF9kg9Ifiqi
1RwJJeizHHXi vSZqz30gtSG VpooBkaH5OI GLCGqCezAxs 82yAVZUbh0c 3tJjSNDBGBc CyQC8vKBXEVVl 6OSmYVsku4F5z
2QZUNN4m4ckZD iCHHF2aVT5Qd 7Fbc2oMk1Gwp 2a5UtwND1tn0 3boCPzvIc8xK 2ZbjSaFxXPSO 1UtKrLT1yD98 mrEw43jgEfe
OIY5taxUuL2 dXlDhyqX3jDgt LqHygP2JRlDrF 8z9VNcu1LobTf 2xbxLgpu0ou0z hGvMGqrodSRl Vbjf6RQuKGX 7zRc4BHdHUkc
6sXF085CKdbS 4Ia7WjYwMW1u 2LAzEdz4FFC4 1paFTyNz5GytVf 1AemL87AEFeiZP WKj06w76Xeu2B BdMVnxNtFYYVR 3ITmsLdiyX4Gt
VHdpiarkMIoR DFV3L73iW30a HF4dswspgY0I C1VtJAGyRIBE 4mVgRW3Ri1DiLH 3mpwhJZKPjnVm7 1pdPvEXYbanIut i0WmSGcjxzEWF
E1xupX84SaVJJ 3Dtgf2NIdjhLX BSAyg9Wfy3j cKDo6M9EyDQw AGX0bPeGhxIfxv BpJOchQjPtYISn 6IrKqctEk5XqXL 2bolGi4HvdZbAR
u9reM6njplItp Fh1ntvzWKK1j1 2MyxoXT3FlWwV AehtF0FI2P6Eqt ZGhgFZSFNZCPjZ LDvrPzVYm3BWgD 9NeWD8c01TbLkN 3TivHuSgH7zDel
160N3ye5dhutBx yDr27mFMBrIyb4 1a4YGmg59YqNveP 17obEoTsriDFGjl X4W29mw8RUsZw7 Cxr3N4blH7LDUJ 9PJxjuaOgeZlHLo 3sTZGNvhI7naXYF
3bNV5Hm5zfvwZkd 1qYEFlye4yQrSbd tfsNQotP6ZrC4UE 6xOQvbwOrEW7gnJ B7DpqFL7hbweIpb 4WAXRior4mXxDIsQ 1lSb93wnWpurCuG KvEYVHFnjHSFdHLG
5EhAw0g8uRw 1V88y4ttpRK 1P77g8smal Ihtxn8N7vN HZVktYabDB BUtiNJjT1Z 6jeCUoXKjP 3fLXufhe7N
1vC1kvuIYh zuJNpPxmz Vy1fWXR8z GyrUANjxv 9GCS6Fzsp 5S8SJpuHD 3VoeAeBLx 2bgGLIUGj
29QSR0Hm3 KFDdvNFOzxS 6cX3PQYzHAA zD5PmHExOO V3IGlvH81l gcZBy7TNNh Uz02LqGDR5 Ix4dtAz5jX
AX1OwR3eLt 5ZAsSLBrfF 2sDdzuAKfn 1SsIKrZErz kgVC9RV7L O5RN6cqer ChL0b9VOt 6qLf05Bf5
3sEiQZdx5 1BEk81X4QgZM Qd4WEzl5w7c 6JuWx33VZTU 8HgBDPpP1f 1VvbELrgN1L 1Iuo0F2Eas7 qh0ujBJgkv
UC4MxJ1Fxx GBoRDeI3QX 8Nbhy2zE8L 4GLfSgLekz 2AXmBFGDwl 16gRWOCZOl ZO7z3UAaZ IDAIvgAqV
45CirOKg0ihC 1cxxc5v2An8A ThrJdKDzHUM 4CfEPY8UF02 2gNiGsRapQN 3EjfyD9jutx 2JdTJOxBCyD 1NvpGcVNKqV
l2u8BK2gID OX6LpixOvn CU2SjUgFpB 6JxrxQzt0T 3DDyCzTwU1 1ds3LivUEx DbbVZg6Jt4eI 5uyoWc9xxd2e
1zRSGna3zrBq S1DoZAjqzsM 1gcoQQpPSSt 7KD4D3mzxeV 67QegJiwAq9 3tQ28BS6a3f 2C9sOL9AYBf 19vNsNTaoKv
ahi3ABMqYL IVsJE94goz 9LzvI0xCA1 hl1ZyAQrEnyy KoRaJNXDov1m 7jN1jwuv601C 2BJdoe7vKMyW GhzqMiP2bIo
DXRFPLhBnt7 FLpxzDD1JJt AiAbiFJlATj 6IojBEYzsE3 3OemrJbuLAL 1kGBfBg5w01 sSi81r19tJ 2BLmAy0drH1wO
199FdlOUO81KO SjRTCykwe6MW 9HPud5Lh2J6e 20R8mRJtpDUW AokYn001ykJ Z5ix7njBdj1 SUqMv3q34r7 Hpm3pH2kzHN
9uFJDq0dmFx 59pYOvyWH4X 6QXptj2mHp8jI 3orwXM3DXISrk 1fPL4mLwtHAQe aoTnV7ycDe1Y A5dyQjIEvqrE 1AHTZUjX2ads
13L94uM0D8vN 19iAUQE7gQGR nIcrU9kL1dj Sc7mpdqWQel HbxOsrsixAJD4 CNNaxyOFkCKo0 5qjuNKV2RdaQM 2FdQcu9dP2e8w
hzhQYDe5Ojte 9ODR8tngopdQ pVa3hAQRoyr 2d8mlCCK4rhj 27JB7MDQRphL gUkJXdWGNTDq2 croukza8MQnwM K4H0rKd7Hw6z8
8GvZhFJ5sVqwq 2rqNilyOYRTTo mX0ZrGwhcrIi 5r2H6APlBbSi 4lI1e5eFrLWB 1D1egCkyHyCBd4 1tJg0JijzUh0Hg 15O6xTu5UP0hZ6
Tdnglk4puxnlA B3DT09sGdhlsI 3T9YSlnVfngZu l4tXPjiftGYq HmsKyAHtp76gj 5ObVGjxGbN3IL4 3ZJCm3vezeeZ6G 1g1VEZSZeJf3qE
f9OM0xRT2ontg EC6hwPdVW85gm I3MV8m2NZGZhcj E0zkWqIJN0B9uE BQXTHPydwCkZSS 5mNwjubYEQVTuA 2PEGtK1O9H7LIu 22z0SugkFPikDNx
TwapeBti5oG3Ca ZQszHpeF6uGODK JZMUtgtnnLHgaC AzJYhTXjCgAYMK1 UYAoVgwIgBx6Ne 1h3avxk0QMOcQya qWZMM2d8HOgoLbl 2tPmf9IbCOSOrk1
3n4pt7S9fsx0tpMf HBAh0Z751Z 2KhoIn6XJ1 BojtbHqJ8 1FtFtoMjW8 yQFH0qTAy euktu1RAW O8AAb88ra
DWia7PHTi 7S84Bfo6c 42VIrJf02 2H33gdbZy 1JZ9bg8IA pqrcxyue Zzu0Sywc Samo1J9Y
P1PSR5Ye Noh7PVNa NIcOVDva yA9SIXBp5f EgBgkarnP3 2E2EW1cahp 2LYcMEbQ0c 2O0JtlOs5s
1kYAkVUB0i 14RuumNpo6 brzaBJAAS KkpYjTkSw B5kB99Rbk 5xxpwVXVo 3D2i5tSFG 1mdX6s4Mc
10y6V2KJm cQ6w2dIE PPgR46HS IfXqHCKM 3MagUs7wihZ 142LKOB2bZ3 Fr8dKBGjQr 2b0agY86Ou
5Pm5NN5qwI 4X5WTLi2Us 2vrjDXfl5G 1iPIQjs4us wmxrUDIVC VSICsBwso GieTZFhsE 8rA78cFRS
4lFsrSog4 2ZgR4r3XC 1QRLs8Lp0 nGxqXOek BQ5U1GBVj2f 4DsiONidwJf 1F5xOkVg2w7 6L89VzLlpP
AUTamO0T2I BG9Tb9fNH0 7u4YV8D7bK 4nbNFrHY0G 2h5opH8Xki 1RvaOLEWve lb41RIML4 P3hHPjGYw
DKI7iEDmM 784OH6pHi 3pySUAa48 bmtr8z8qhwn FeK6KfQ3LYB 5Ey92mgPMo5 12Jg5fOu6Zt CNIhBI5sY6
PzIuO5xV6A KkGBeKKuWu DHnvTKdgCE 7eEFb2lvGS 49uOd5oO0O 2CS3R0zJFu 19VnUUb3M2 bkKULSbO2
K0tQdYzUI 1xVCNBWqLvOZ tSxe3HZ7ZFN KSkhHI6akBV 5Scy6rWapzP QRVqSWUsvB pdl5FWavrK q7LO8b5niE
a878j0eJVg LZpcjTfQsi Bvzut2kZaY 6L4Ip2YAKY 3JKP6NDFSE 1jPqtzJ1Uo 660BKukt6a99 346uj8rvynGB
1E5H06Clgh6H NwFzvADsrAX 4gxjj9PNKjt 13I97XoPjlM 1xC6X3zzCNg 1XOtDgVBN8y y8ZQ4Icuhw Y8n7D3L6Pm
IJjlhB7MEw 9YZC9sQHca ICkLEvgDN8Iv ADIbSzwLthlp 4PC8BXqaWLkf 1Y1kqDiuffvt PPe9sjnjUeB 1lvw0b0UAjr
3sKsjoBUylE 3rrSStnPO2o 2e8A40Wf69k 1YsvjnjbO7O qvkbMsTTTQ pME1WzJnZjtL X6xxIdyDk7QL FOd5qObSz8LD
5tDWWZHramOH 1ph6o00NgEi1 M6WvXADRlHT 4eZ3OfEI50W 8uXqeTHg0YC 6yphEZr1eoa 4Mns9u4K7Dy 28FKGCJVuPB6B
1gFPJBf7ZiXQ3 qZjwxGPxobDj LbMvsvLhPXx5 7TypiX4r0NOb 1z5c7Dx1vQW7 AO6Q33wpXRN H1x6hxCMhls HOBSZP6m6ZC
4ZK8k2LvjxYgZ 56rLXpJXStcQp 2pkhQT9jNN4cn 1F5cVpVRgElyF Sta3ouTWiM59 91bHa7awDBn1 1rP7XbieVjZL GPwT79iamiE
5AWSmggL1SNWf EoGcVP5LHhFZX 9H31kDOLdGXfp 4L5KXlhSPeSsb 1jQCthe3Up8a1 bFrE47l1nrY3 AE4ligoq5lIf M3tzZdyf1tZ2I
ds2XMnywd8tbz TdPX2GC5LLlz9 ErNblAb1w9q9f 6G5wsHFKdAOnz 2L5J2oFaPFkKl 3dJjM2zg1IZCrK 1VaN5mfK3PNeKr 1Tzuyx1uUMCKNX
nz87IVDWWPsnx M64OIvE2vQlmb LThBavBX3Ujcwk 2SL5QzPoZAwzAV 4Qj18gL2d2MjKT 2fBESpYQO7iQUj 1j5S9hyoeHiExpg 27BLuu5PxyITmo
CTuLlcENkglifj 7u6mW2pX7p0d04S lqEqqZ3yFmOdVK YJY9eC1lIheoBja JlXYOy3NU 7x5YTK9tw 2swxx5bZ7 2rlDT2XdV
2c4LPrycp 1g3vwHoBh 11PcYTU93 bJr1hkTp LBqXLkzx CiDV5D4R 7iubI8EZ 5K3vcWhz
3wUN5Bsl 3NVPAA2f 36QjvUjx 35bbRHTR 398vBmXD 3HVsRs2t 3NQKUtGD 1a5ZE8fk50
YMsUOcimm BymIhFEP 5i9iyDlZV 6IsLYxW6T 4NIn3ZxGl 2kXMjbd23 1c3BSqSsJ uA5HkRlp
ViXZFp2N HeXR1HZb AHyz96Vx 65ML62B1 3vxn128p 2gpKVjzf 268R9otZ 1lZiibfz
1d7x561R 6EQACYiLWm 2FnnRnq73w NIhihRJOS 7qO0bLP7V EKkX1t1hH BEPVrxY0d 7P2sLyLc5
4QF4rjaQr 2VK9PUWbb 1OZjMYQB1 lSCqPca5 QRtscIQl EmN69gTz 8Y9jh8Yj 52DUhVnF
3BtWfCtz 233OS0NP MJjHfjDIo4 8eI8DQR07M 2FMO7L8aaW 6FGFTHJ9w SuNMSamRZ RqqMfjNz7
JgdeW3eCf C8eUyurjl 6ywPjSgEL 3tBZhuROn 27j8roniB 1AGYmVm8j dlOAwO0n MFyxeWUd
CYoNbMmz 7AchjUwJ 1DeHYM9JOaE VdhkZzyKXo A3lzucIxik 1pe8i9Upto gRvFK33s9 12vl5zirRJ
pByrvhlCV X5VoYHDG1 JT2BE8QeF Auk76oWMJ 5xUR6bKoZ 3F0UwYFHh 1lqZkdgg1 ymcjOf0j
XaXUOn3n 3yKhtwKhsZC 1nQHpbmafpA e5dPO0yaHA ALzF24Y9VC Di5tYtzac 2ADmJWYWlX 24CDOYB4up
1QsN8gpTbl s2CR8ubgp UhYSDQymf GoHOS9JA9 9605aHdLD 4wBEnhawv 2hED7U6EH CTlVDxhmmgU
68GJtVmMQYO 2Pt1zMeIQ3S kOnRxBjcKI 7yTBjasAsy 3H6flYukXl 4qXy1C3933 3kfaRQNHLb 2OQf1A79RR
1OEA6E1sEn lafkWqrl9 Ph8vwEsOH DolXLKLr7 bii8qvW3NxS KMVlyoafoqQ 8ffKREGSOiI 31PL4ISfheO
lVw163wr6y qWIvP2Qp6 9yWBFVxAr1 9P7fRzNc3R 6S545eHiN1 3sYHbVrDbT 2ArWfQutZB 1AvQBmozBx
1kedrP9eieFU 13rbl6uoyXlO UBGUl9oZjHw BUs0FyrYlyS 3WcamjUDt3i bzJbkasG3E EPmhtmeW67 LodEbQ7ood
GqUQH3K5nB AfqSg5jZLz 68mrvrVri3 4hlsFnSrRBLS 3LJeBvpXZ1Uq 1eW0j0dtTCPU g1gj6QJNEzC EWIP2PpePY0
3jIq4YepWqm 9TmjSX0H0S hB24CJs8eD fgi0R2PQYX SfYbZwGPKh BAW0AHQKDINk ACIiM5f1Mdws 5UnUsactEnj6
2PCD8L9buUik u8y8pmj1dfY HPjPdr7VHgS 3Kjk8t2tJ6A qBmBqvwr1l 1VhSBXPtQ1P JdfeW4MsvAco TrLEyfxQb8tQ
HtVkSmIMi61O 8LWNM2K1KizI 3MDJoyriUQvU 1AVvIwI4xWCo JdPOnlNTJik 1lesndou9eW 299MXzQcvpQB 1KMGkwSYuXcT4
uyRWirt1Vy1q SO2h0ETNaPnW C4vLgzxQUgZM 4YnMy0PE1x08 1SlMEoRdJMww 4Ge1VS9W4qINN 3J7ASsS6WOXc2 2qgpsUuOjwfku
1WoiP1b2uN3aC gPIWCFbILZz2 H1ZBwML7hjVq TvPwyhXDjPQqT 6ZmihJkqznJim 8XYlMEEabMKZO 519SbMDPkuUPs 2LrbcTeNCQ1dY
2Yf3IEbkgCxInp 4QKgdg9hqpGGe OMniN3UgKywQi GAHd116nQYlp2 C4B9g3l3P4pPmX rU9yoyXgQ0BZr 126iYauAM8n4My rGkL0XrJx9U6vn
78K9ZCQdQ29pPf 3d8bIcRdN6EWNX9 2XEr3u7Mp Oqph5D1c 4o0a2yGr 5i906JDM 3G7b4CuG 2MqbWI3i
1ZBvpcDI tkda9ZM be8Da8m NB2keM8 HfQcEMw DkSuyNm ChGx8Mq C3fHQ4i
CYlI50I CsZLW50 DhvOMEC DwGhs3O E4wSDZe D7gYmY6 5odYGjDIX LABNBlEk
GtAUwmNT BFOOxS0A 7ZVfFBH8 63LNiHKI 3x66jco4 2JBIRvNO 1QDxnHra nj4bM5I
UpzXNoU ImGtOri CqGIMH8 9EMx4iy 7lsp9te 6yQcU0s 7RWRRJg 8Ly2mDY
ANAEDrG Eb9niUVZf vUcyocRV 11qykHni5 HGf74RPW GfNQK8JQ FGNyucsa AGvIExuo
6ETSrsHc 3ks6Ng8e 26u8JShg 1EOivxfu hVKb8ZW PjTXr74 FOVS0Cm 9QLyRv8
5UM6qUU 2cY6VQq YzMkT5 diIZHMLiJ 7L9omX0BN 3vswmtT3V 4f1DtRsG Vx5ZpdUK
b5jfR7fe QbnLWXRY Gru7MDNO AB3TU9P0 5mP0OJ6K 3JeZImW4 1rkBT7Se 14j079MO
dIPVVfW OKIuZpW GvHCMvq DQToepm 1qFoGxnFOB Wxs0QZhVd EkX055qvB 1zAptOLFH
eE1qtyem 1MTTKrL7m 15bvbqkEK jFtycDAK RiNINTJy FwVJ040A 94qxJqKo 53yXAdRY
2qxm7MOY 1biYHVQa tTt5Kcy Ss6O3ke 5SAcBk2jL9 21d9l17vVr rsJLiRztr CU4WZL6HD
rYeV0gtv 2jVsaGbSk 2fZF0ooKQ 1vTWmhJay 1DJ4s57Mw i5KnFZQy P6dfzZXE DzZSQAFo
7sb0RyKo 4TyhNHn8 2YwXzOKA GE3kLZovzH 78OlZRkFCV 35gjfp8BXv utyb7Uu3V BT7GRTurR
3u7zAKZpE 66jmzgmtq 4wvcZ6mQa 3Gblxbq58 1xUvdQwbe 17YcMi9aU ciP6rcD6 LbwqZAdW
BzTe6XeW ldEmiRpwwf NwH24SRb7N AjwDrnTysp 3h3C7q1UbH 10YKLcM9up 23zZYbwZL C9O0wxS9e
C96MFaXMm 8ckepajZk 5MGYEplfC 36tC0hnqI 1jt8K6lVO xlpxURZy 2Bb6fhyDXKN 1FVS1LleKIj
aWWc5suYB1 DuaHKqduY9 4Sq6Ziei7T ocZw8Vu9H G7gCPbIkE RQv4mYJnu M0UPsTe5C EQLqoX58a
8aYHq7yEw 4qTXPP1iW 5tzc8umeruz 3vE1l2MIKuH 1xnHnloTNrr oEAAwImXpf Hw1KAyEjtj 4lAu5z2Ynf
IucNSLGv3 pydCgc4wk qxxNlqQ2u boG0cpCyq NRw2dgIS2 EU3VrzWvePv Bv2keh0R9OT 6QcTELlEawl
2pzRMClLIKp 162iolWm6vP Li3FroeC2T 4Ux1bnTcuB rcz3vSohG 1qKGGZixUo 1WneO5ONoa SqhoLKeDrEn
YptqeqzzzmT Ke8oQPdrmYh 9iTTtriIiOn 40M000GnPYn 1QpBpThdZMB PFPvPJx215 2w50rRSz3f 34z9wUSxWq
Nd1WJ3MVpkr 1YR1UySuRgQN 12wnJ8kOc211 WcVwHV7Hq5F EClc5qvw8zN 5VHVDBY42mx 1pqEOxuN1Kv R9R3kf2psZ
35CDWRqm0Iku 3wKn9NiLtvZB 3DKpOKTjDB8f 1jZmKAKkLtLF nEIyfiHdTHt KGw1EmjSxRr 7TJOhEhDZ8f QQrg6gegShF8
8KXsrzX5O5lV 9YZfamw7EzUP 5cbwEG0hbPPX 2hHDpCE8wuQv 1ALtAk5OeYyH 2NoTxolkCwcVk 9LtMXqND0flP R91DN76pAjmd
Hswsu7Y211n3 90LiwI0E6WGt BUGpA0ufMs0Sw d4d3IP2Zh7wQ 19dPYEwtoyOKn thkacdnSIbWR pEH4enZ1ZspUO 6P549ijlJon1I
2e4L1cCjKOFOZ 3VbtZoSkA4ssZ6 bcD9ou9088rpe EP6pJp3rXArCHQ
4000 2000 2000 17 7
I0G9c9DguryqAbKRc 7ce8pc4o8yp35Fs3f 7fdnaUy8HKhKcTKen 35hldX5xMz8LeU6K2 36uZAruv1rv3kQYBO 38RSgmqzNaNwsT0sc 37wuh1G2vF4d3kJic 1C2bWXXj4CPkrCczf
1CZ6bO7XO6qm0V91f 1DCk6WEIWc1YoEmnl 1Cz0nwHLf4EmNJOSF 1DkbcQKeNygFinQbh 1DJIrolrfDaOgxqDr R7jMMa9KDoKA6KB8 RK91oXq1B6hnuoj4 Ra5YPaQ2OkWUSmPy
RUDeoU5IRO5pLeHc RnTybZfSPV2kOd2g S4E8mF61ScucFv72 RbmIs80BlsYDYLTs RyPBKs412sOjMvwU RgvNB2HPEaN1lXe2 9MLim1fANbP4sASX 9R7pyRZeNgCFfwKv
9XCHq7eiKRba5gut 9UnTkIpCBtQsOeb7 9cEG8q332FaW1iZZ 9icOy4FnQTlP4O91 9XS6zmw202ETLH3X 9gF3f22jleCEskDl 9nzalzPuoDVAJif7 9Z6Zb1LKY6Uathgf
9jGFv187UGj5q9S1 9ZmfzqzuH0fRJ5y9 31QCJM63c4xZb9Me 335S5omrFIYb56Ja 35HeWl7NESKldRPs 34MB5WwoBXiTnDmQ 374SvPeDMcKCUyE4 39NX3GAxt6S2N38K
35DtNQrvUq7G57Ji 38SXWGjD15b0qvAG 3BHyuNQlQzUF59u8 3Dis0ykay0MhZJza 35hNSFXxq0cDaMeu 39SVfNzArX24YlUc 3CoSKI4ENB25Vvnk 35nBxxYHzdK4luvI
3A514ACsSabkz6Ny 35Vzmpqs3o8A2R3m u6oOiVD142iFjd9 ufjCxtZgL7XuKYV vQ0U6v1pzrOiREz v536jIToHdvpjol w0yNWqRenhaXwbX wnaqpOYAjAsec6T
vLF9j3PPZv6vmrX wSpfUweV94tfzWl xR8pkenecMMMArr yGP85zodgUQYp9f vSTT039KGsu27Vl wlnuhSLapfxJw2b xvqwr0yCBvYqWpX ywriaJpJlZtjVDV
vQykASc6cDtNcll ww7YOpdir5NJUPH yHyEXFvNNRKOBJb vGz0DYUHG9OcsjR wy1VmOO9X8IA73n uyjG3OgVKaXkSKp FP4SfxvKycpBOXg FZpbtwHdiRtNpVG
FoYLkNKmFfyshUY FhQHLeAZKrLgNJK G03qZJm8AcPJOca GFUzmuPhKFC71ew FlqddUi5OolS77A G8QdfMd89eLXSp8 GRoOVZYYsdzwIzM Gi4u8avCUDkGo7G
FnBq7dG6NKXFoUK GDjUlYpp7LLHpnI Gb4wgaFL7HBwxjm GvJKroe7OLxerxk HCW2rNJjX4wECme FlWCQgLuxYnWCIu GG3EeT9oKJ9sokE GhNkBNU94w0W2ly
H5b1wEpEzONaKN6 FguZHK7osR53xTo GFSs29LIbUoAka8 Gko2sd63oOU4VA4 FZRve7Ex7a15wZS GC3bywa11MVWlh0 FPDYny9Hl5dGatM 3ooohap5NuZHBSX
3rwbqEVXIJI4V0x 3wHScZYYTvDltzz 3u1rAGV8UCa5pFV 3zanzSkxA2UWdhV 448Ni3Goc345iTZ 3v6jnH8uE5cX5yd 41u2cEFJOUtEdef 47g5KX9qZnPNFEX
4CSQJdQK3r2p3oN 3vCPnu0Z0lbvaad 43EaFtOxCtAY5Wv 4AFSdZKktt23iVn 4GGgDEJK3My7W9b 4LJwQyqCpoH6JG7 3uKMfAx6qKANrkX 43bw8MHcjvMWVr5
4Bs66I3F4TAkQcR 4J8X23lmO3ijGEF 4PR0WtDsiVXM391 3sW29JDcQyjqTmv 433ePnNvr0v34vD 4CZdNHOuOZ8NnUR 4L5hz4dGRFT8SXf 3pmxl4ioW4R6JKN
41bL2ogw4OZO3Ef 4CNlXzs0TGG7WQh 3mAlojB6g68ZgGh 3zGgWXxKSYmFz1B 3hhB9YoGqCWtq0b pyboKrEfzurqrM qnPRcUsxdayk8i ry5dQnv4zZW5mE
rJjuylNcMmmg1G sqCIlo0AVtx10s u489q23OsAfiVu rXkouHHGlTSsOM tQ76Y4rTX54QcC uzxUcb9ZevbUKQ wHk23mM3tz09Zk rTrzmDIKIPJjo8
tiFzGacNe9Ecri ve7TIDHAADGVx4 xHvhVcp3ZxqcWI yeBCKExGlimExu r8SmfHwplAreQk tj38TSlwAimkci w14CGBo1J6YLta y10MOjXseE4aj4
zjNWDEczIZ3mwM 11Aio6KazJZfdjU qVwuoNslRVDuao tSvh5RCdNodPI6 w7GZbNGBw943DU yTSifftll5dIoG 10Y38kCuCDBqOgQ pckv3FQLEJ6W2C
swLmoO547r0d9E vxCQ8D52zcGVFY yfoOaU1zLkA944 oTKrjIeZPFNLfI s9mmTQ0C7DkG60 vXMe5jbN6oMRwm n4AgjHw3JTtcrq r7jeObnG3lDG9m
lPmjHOb7YCmIJI 9mroRzKPH9XL0x 9z2LETKPHD9bUZ AGoUCTVsZQr2Zx A6FuI2kAp4Zx1L ATgBYCrSdPnSFX AmCcsvs3T7QuKP A8e1BmAKvJ4g9H
AbjoZ7VqwMCKz9 Azw3F4upbnok5p BJLxHdQxKYwj2L A6HtOat31xEyqn Af5fgw8nyLBQxr B8zUuMufpnK5tx BY72sA2AelvxBb BsaIFSzKVqiRJd
9zHtAWFSmjm4fJ AdqRonEGamtjxj BDUAgh41Y1v4W7 BiL3KyuyOdeXer C8XTFOYxeGR21T CUE78sf5wFVUdb 9nkIuACkyfZuJh AY70m9OaZUJOPn
BDXStRMggE7f3B Bo9tq2YIWDnp7H CK71jpU4mPFATX ClXwKvtdTi6ZpZ 9XlnpQzteKYp9B AO0Sy6hdykPo9H B9GyYkE0ukF2c9 BphhqvtAOjvikb
CRRcZ63bC8HJGt 9DTO7XeeaJU2J1 A9eDIdsjCUAZvH B0oYumhl4P8Mpb Bn6pTcDWgPr4p7 8oyXKlaU4NKrrb 9rA3QyinJ25afR AoIQbEeWUWE3RT
8MPL2FLiYcZpXl 9UgJYthjiLHViJ 7pufVHvNoPyl69 1V4DAYUooQ1mbK 1XdB6F0wAR9mJs 1bUrd83L5M27uC 1Z30ghiwt1ZZ3g 1eDEAgdhTeaxhC
1iEB3g88gvFMbi 1ZKPm3EbxdkA4w 1fnY15u9g49HJQ 1l7Nxy9CbwBxJG 1pJbtdyNQZvpF6 1YUlDpTq1bc4MY 1gHJ8zL8x99msM 1muRdlm2OdGJGm
1sPx93jN6yCZwW 1wpgOJE1fgAARU 1WZKeOP0exQrzy 1ffzrqN8KAimoi 1nczWm9IcV4Tto 1uSBZEgNMdCKI6 20BXHl3sY2Sv9o 24r44IRrQ8hhfs
1TZXnruW06iPrO 1e19GkWCy15w98 1nIh67ZCOkwiZu 1vS7CM5R1h18Ds 22VSN1Y41qjzd0 28Uqeucp6VnR9C 2DSULKmPbjLt0s 1PWqpvgU7Pi6TE
1bKL5c8uQcLhlk 1lxGATQtFGw00U 1vRaLdljlu3zwS 23pQfahImS58Zg 2B90oU0kpn8XoI 1KSmnlaH7hugdO 1XdCo7zRyfAyn2 1jcRhCAZXyaX90
1uSU8CxbKZdG9U 24BTpsAvuXUBMw 1EOz64Y8VJH1RM 1SxT800QWTZK9o 1gK53hzBcdYIjM 1sWlXBBZGQW5By 17NDpkw4HQkTq6 1NKxwsfuWGqFFS
1c65g1j68xpWeS zPSftZFecjDUS 1GngoBxYQWTV3e qXuCqaW5XlQpU AMptgRad3eyWp Aq0hMhOKeXmPr BZFdWpXyn6K6v B4h9OowbmXblD
C3zXh5tdWpIs7 ConbZ3VuJr4ZZ B56QavDln5HUZ CKVh6gUdNpO9B DLQIJTSwYRjpl E8AsczF7CN9bh ArRMNx4aaJO51 CN4l52tSvK47J
DeB8kzx9hOIV1 Eh6oxcH1aB9lv FWErn6VTVzVSl APyHUN14PPiaB CBycyGySU9iIX DjNywYPm5FdBr F2Zs9xsUSDaXV G7wrE94Yg1tUV
GzuDjQGTzvu2r 9kxHDaboJT7WN BnVTiRyLJKYkj DbMvS9LLJsMFD FAw4uXpUVnte9 GWclGEZ84nZ5F HermyAidkiA3Z Ia6jhGMlQ5J3x
8sfHjRuQFejt7 BBxtfjZURbegd DGSNjnYkT2YvJ F6XmG8YecPt23 GietKnNGDz9rh I7FpWmJJrFQyL JInkZfnXDBFxr 7nNzQ5Zsh72rN
ANf3NW1uTjYPH CizE6jaRigSDX Epli8mRuA9FTl GiRxmXDUPYQCp INV3ol1QEcbQd 6VQF9bB5XKGUR 9Mv2AB6R92sIv BzJ4DwQFoU1LX
EMzDNvpy3aJK3 GWPDdlUu4hqUv 516YRIM5vQi2J 8A5H7VYDjKlwj B3mcadSF2sNx9 DiaVud8lq9MJ7 3KngzYFKob3j7 6lX63C8yycA5z
9woDAQmOr5qZp 1SvOOm0Q4WP7Z 5BgIRmVs6uuMl a2ntlh6dnDgG XDzwYFl5YnAW bgAxtbyienae ip0uXbUKjGQM dh2jPrV5vImQ
nVxCres4nPWM usXCA3MYhbi2 dHfL0PXjDKya pn4R2nd9PHWC zpntW7DSAeaS 17TLqXq74jdDI aUJMSSCwoQz0 phD2AASfpZv2
12QwNCjvPfeNs 1ClGqtl20xRtA 1Kk4xqUvHxmz2 VLCzsa9QyPJY nHC6lzcdMWYe 12jAqig0Q4Hnw 1Fl9hjsY8Ynbo 1QRIuhf4XjxZm
1YpsjdwjNXIeG Nsu4YpxzIEqs iZuDSwcOsqp0 10lkJfUPO5TFk 1GWc79NAeMSvc 1Tuv1JDdgdwGo 1f1DQv3xhlkZi 1nuA9UEDCa5no
E9yW2v1wjWz2 beFgpls6T08C wbuhgusk7rUy 1F7GePpuUWZUI 1VEv6wih5G7uY 1j3g3fEBd8cgW 1ueUgmEyKSLA8 246RSJMzTHPKO
2D75uB4Kt6aC SXCrFze5lKBI qIyX0yXKskju 1BaloPaysiwUO 1UTKpnbIo5JdW 1l1g1mbwjLUyQ 1zL05vUUw91kK BupKr8fa4VBP
HHrSQXDh23Nw huJru3sgcW04 160qGDx5HFEls 1RgF6cc8GoQ3g 1kzfoHuOxx7Vk SAkAHixZkRVj 3xVRPvDIRKze XTUSeyRWfdmc
yRKHG7lPsMjM 1MvobMQ5ZPwnY kVA3oXC8Vl9B BOH8MttZ6WTJ L4GxEi5IFNeg owGbu3zRDr7Q 14q6Vd4Auu7Qx ShVCkYGiTL65
6kmlzq767VHs 1R6vZ6JAhTHVh lteOtZz0zQ1z 1pE7JMeuxNolv 42w0jiICG4DG 3VzsFdFp1LwU 2cfXApgfUIa0 3IsLHlcLnE9Q
23gydEenTRQG 18ua7kFvsyKK 3Pm8tXDpJjOg 1ojALbtiuT7c Y8Cv8OA3opK OT0LmxEmOQb 3qXAHFWOU0au 1tSkD13UoQlM
GwJaxTnNrRK 11XUaDfeTRzT 20Uk7qSQWU6f 4aqdvD0s3xIq 2HXj8GVqPNF8 IvHvkiicVKY 1LYGDO9wSwL9 2gRf5mMKSGs9
3iKAQG7WPh4L 5eQXnI0P4d2O 2ycBjzMBPoXi dfke0c0F0be 1My5ieCM69mD 33uPwwTmXn1z 4RlF2szwIEzb 5X98Wdnceant
70xx9KJg4DHg 3yKEnK5PUd12 1GmaQkIJr742 16FVDD3z2BAj 39P15NZOJb9P 4tKO45PBaTJD 6KgzdcBXUN2B 7UApjmrNQ5l7
8g9XoruPSVVi 5GJs9IXv1xmi 2BqjL2it9Ak6 XqsPLUmuPZJ 2xRKZx9jS8bP 53b3m1BugBE5 6r1uRURQZzTp 8MSXgtQsgJCn
Adez3wI8HA1C 6qETxCks7XYO 3OSlyvUHUhS8 HlEOzI6DcM4 2UXHb6f0hvvL 4x8fjeoN1VCD 76my1vJkV2fh Ct89ZwnqqFps
8hgAmMTEsAVY 4sCNqRQq6Bu8 1O7cOnArOlZu 1lDGtbPfLk9r 4aWt7kzD4k8n FQA8TL0NBw5Q AqEuUXjLXiTW 6cbaAUUhijTK
2kjokvAjKYea m0mSxUV6pHd IEHziR8jP7PG DFRTj82ddjVo 8dBpg1kkhOSa 4N5RgEMSXrWG LIxLBeFS6MlS FukFqlmssmta
AtOpIOV9lvTM OdUewpc8Qljs IpVvp3Urftgs SD5AxKtCgrSw 139rd5EQSCzT 10LjMlhDs8uz vSR3xOdWrnP zQ6Ko7gR9qp
sTLpWWEogPl nSP6wSoAWj3 10NiLDP9R7qL rOAhs5ydACR kLAkTG8zXAv fBzyxxjFefr 13DpwHJWPRUV sAyPC5mWV2V
j5L6Pxuc1T7 btvauIrJ4pX WZgkbuC9rTd 17vPYrrqnhbb unt5cf05O2R jeasKKh2LEh aQHCX6jOunJ T3at9c4l3o7
NVC8HGI6Lxh 1EStqohu56YV zF1WleAb3XF m0gHg6URRif aiQWsg04SuL RIfJRNzutLJ JhkG4l4MYYj Drzt2reN8Fx
1MonqAGyt3bJ 15SY0Bus4u2v q7Q062xUN1X cjpleXFgNpB RFz1VqiE5xN HbwzJepO89r 9jlEeUFeZyj 3ZPVrbeFjQD
1Wxbn56YjEdv 1DQetaWay2Pp vwg3ALVeI8P gS0rx2jwD7H Ssgjte4PzQp HAZ6HWhrqav 7FP71Mbf9jx x6bddqWvm2
7VKc4l6nHQi 1irl60AOzBuf 1N7Y4ewmNfU5 13SLMtYDbDcn loVlxcXdkrR W7xrkRUQI8L IKOEmCQj4xb 6LKcr2YZ1oX
3tmAy5s1Xc8 1wVZNw5ebRDB 1YVKgtBXZcsb 1CcGDYnfPHGP smrPkHCMFoz ax0IYpmGdZD L2FcD7hKy5f 6xyTkD3gRcL
2Br8BSt5TA8x 1lXxwUwsNlT7 1NO9ZiIsnQXb 11KVZ7VZO7pL hIwrmiAA689 PExfAk6mpTj 2SsAy9cxREWD 20D8rJBm07fB
1ZjXfnw7tZW9 1BOjazOVMAaV p8oEc3UG0OV 2lVvTAkY5xAF 2GSB0SbrR0c3 1nbdxWJqTwuf 1MwYatdihPeF 35itMMTQtbgT
2YDrYRfKXWh1 22xGe4GXghj3 3RQcDC4cSXUv 2rSHPm47S2vn 3oXKcZapfUw9 58kXtgZhGxQ 52AW44aPgc2 4nShw43nxR2
50CJuWREHfi 4evV3IJQhMm 4PuT9gk5nzK 54CLq8TJORk 4cT2bpcMfZu 4H0uYFG9x38 41hBkOgfpEA 5EHpVVHYBA8
4g2cKx6KWp0 4E7h7uo1lZo 3sN3gDSPAwW 3ccd8VCrkwW 5UO6Vi4zXqk 4pYkhPujoHa 4H7go5BRdLy 3ou2eOp3rhi
3SieLMAzCUC 3COXn1kf2LM 5qRcQbCceq4 54wARFEgCA6 4PuB6i4H9ym 3rA4bFfNjFQ 3OViLewoyT6 31l0aNbJVRs
2khzFPPPsLG 6IOYY7BmbOS 5Q5qXZ9QLlK 4eMsUhz1ppk 3z1XFFxRrIE 3PqpEcEgYTS 2wddUcAiJdG 2ZArfBBDZrY
2HFRlJyJGUU 6qBLS3fkJxo 5qx8gYpLUBU 4yPuQIjlzOI 4CNEWYvTEz2 3WbOvM7Sb3I 2wsOeeTdBS2 2Sy8Le3ElBe
24eR9TxGbD0 1lguB2GlMkQ 7TkTo0HJGeW 6NRbCzuKdIU 5Nxf7v4d85M 4V6I2Mc6SZW 3idEJGhoKdA 32JeyhkUtTS
2RueOBZTKJW 1xBH9gVoNK0 1XrfxR2BJQy 8D2GL63yW74 6zUlN7R4A3c 5subQSw9ecE 4t5y6EAfq6K 3zoKjQmknXm
3Co8Q9Hvmvi 2VpWdR5ZJlw 1udQaftLd3U 91yROi7rkRc 7h1s57px2Pw 6TB2BOREIqU 5MFQnmBfMxy 4M0jFI1Ze0u
3SCpgedBJxO 2eYKUrl2iUY 9wTjN27kdCS 8TxWedqRHnw 78eqqqkZSOM 5uRTBAZaLwQ 4n5xjmRdpCs 3mMjJt3qda2
AwRBX0YGbV0 9MBEfhBnk8w 7tFHvbx71US 6XYO7XYs4p0 5IuS8h3TuO6 C1hQGll7Qkc AJYk6gfAthA 8ioWR4Rq7SK
7FSUAA3qzWG DC3lsnPiM0W BLv1F81gR7A 9dCItIU3rEO ERFWHbWUDy2 CT1e8Kg17pW Fkv0BarAjBQ
1000 900 100 14 5
DcN6VIUqgkFyPh8Rqcja0 10UPAcQcNRt65rladsBP3 IKOCtsKN0o4i2qMJkrBi nSCJCiAJarnT5l6dPgnx 4U5L9keN1Loghne9OLg6 1JncuPYNR24E9RkOz0SZ O6POd4JoZbQj0cmTOqm 3XWBZbOJJpWp67yY8FTa
12OStu7OfZkprp1Lfn8X 2nKZ34J3d9iSgQMqbeqE JHE1gehFuc42X0dxnWB 5gi9uWDHldVrDCzqnIi 1gHWIa8wncFPBe5kbVJ UuszZlTAo4nOoamiyk FArxD0fT0LwP4qsLYjL 4SmxR2omhCymwpmkSSC
1JTslA53TF183OxSQhJ BwwuOvDDed4Lhl1DCaz 3VeBXQT1I0cUWxnlKNM 9NlqbswlDXYCDwjTHNN 1HcoigKheXrRkPXBzwm Na65vxGjjjlhqXxO7T 6zvC1CEvFA8pYHe4DS 25B5rLxxSWJIrdDVpF
cbvBz45JoGH4q8DOw 10UDUddORXEJBcAgIyY IRNN7gpCVZ8EZnvp4z 5RguEiuvGZypKOml1A 1bxHvSIDDwzaXbRCPV n484LazoEnqFOSBI98 ERzWmUSKK5NkPhwU4J 4FJT2whFqOTfAAz4z0
cR9SnPUrPr6VYNpa2q BNugWeSrnmWopcrvIp TMclBJCO7r0xWpfJmS 5478I4w3Cf3Z98LoHT 1VP8wolkZhgzgiLvlM Rq2ym31EfxdX1SGBX 8KFK2bZPduLqJnRmM 2V7IXH85FAI2ZUXpD
krlUsGRTjURbYoxK 3xeq6Izy6VqUOlqaz3 1Al61CxbwBUazlF5SO LZArFbDeb89pJlkDf 6PImGbJdiwvyM5R8i 1uUSLaLcYxg1IfXpZ 36Gse8ijiJcjxIlBOd unkZBRWsF6j27fZoK
GkPsxw3j7hAMY9XZd 4wesw7JL6ksARlB1m 2QEs7LPwNkFoPVtQ3X iXiC2Le74dNb1K4Jk D0xdnEZMUP1Z99aXL 1r09fPFX4MhNARaMnd Zu8gZrYD76rN5m5ec 1ANSqGrdEWAf8O06b5
IwIomaMqG0dwDhSia 5enFb6INICqVYV1Yb 1h3pkUKE3zJA5k5bk Vae2oo4mqE6P3iln 9Y52vuXnpE8DgsBm 2u8I55UtHSixd36X tCVFxKOWfUA645w EkrC5aqNKHXKaRph4
4O3ef8JMnpGKhUf5z 1IyAfldeIXUtasTeI O9yPHQe8bTqeU77b 7EvIHOMcBVDwiJX2 2BJiacZXbaxwCWPn BVRKlE0dfbmfJDJBa 3PVT77GovQQb2N6Wp 10aMf2Y0yNdi8Lcnq
IXT8kP1J26VDLRgX 5VYD8Gg5vV78qVwU 8xpUgu2rL1gibx46q 2f4Co92earvk9L9H1 mTLvt30lr5nvMDW2 EHJbn0IxGVknXdar 6sEoWPUFg6KvnnaJi 27NI7fSjxcCurDYR7
bB28014lA9r1ge1S 4WCuqgMVpebPNjwsY 1yiDzHcipDmB5vTtX 1tCWap3YbCREsSO8P 14R5R1PqwrsqQnlIZ JwvVgNgqGwiDpsTy 60W3zQqGpBmadjQL 1ohZzbsMVM1RChXG
YJAaWtt2NgRvQVB AWRO9vdCTPZ4P42 3Fo2FZW2CspsVop 10yJ9cIlvFIkKz0 pXBUR2dXTTZW9VWt FOXEg6XYtOVmNEYc 4bNuAgWyhGd9vZN1 1NZI9lCg7iOf6yZI
PmlUkwN0YtmGcnL 7p8G71UIAjhBfVC 2OUH9fu6yH0TJ5H e1WWukX60DAtMggR BudWJZd6y0D8PoPm 3XP4ygF7dPVxBXk1 13DY5johy67AimYG JSCgB78qgRcVHJd
5pbIClUrWdmsR7K V4aDh6RY2DTMKdeJ 9FaeGWt6lWwPWjSG 2jDIxx0zYRoRFIN9 nuTsFGIVdNe3DAS ElUGJPMFTADYpY7 NqiqkgKBAU5B31Jd 7HTCcIlCgFkM1rTq
2658CXsZnze5mMLn cL1NIsvi3Pegkfq GLLRA2cuKgAQqEQt 6P9F5lahDmiI18RI 1UB38bt145ERoqoX 21nXyFpGVv2gyeUk AkmNMskPvzrMfAPu 1WaeSH3YBkRR7dTDM
3ToCgRmZU7waVVO4 13CFEjUTSgloGs2b JlDFeXH5GDaXe6I 61LYIOv1a0fDdbF 1qb7BzYfNgV47Wk ZUMuPMXptTeQYn B6BWeIJwKOYAsO 3VQxPEpkjR1Jwp
17LYO3reaCgxQe 2gaNh42nBIb3inG6 o1grIgIbySTGG85 F283vUlRKe73BbQ 4X2B3VmSiCdAEwN 1NEdAAvAjycJeFo Q4ENo2K0E74kHD 83Qmwyj2uQI6PY
2WBJkv3j4uIVlf 24mHPKKSQeDIFBFK cVa1VJcgEbMQRUr BU9JoK6U9CyPiS0 3QV47xx4HobyGpr 11ezw2AapfGpLEa JC4F6yyfCGEpJl 5qPunUkJWFQbjI
1bZGTjMVJzk7kino TkLALF6VYTczXlv 8oQg2g88FQANGUE 2bSa1A3UuLaBZG1 lrMGuQlovh6PzS EAn6eiZ8O5YdF1 1ENqywABvsnzvOMg NBjSskQHFQPHo4b
6lqQp11hgcU1ht6 1z1fltkAIHbL0rl aZ7KUNpiN9YxJI s9dTi1QiDzR87P0 JQBdmROlew9E03b 50anjFWKLjF0d1S 1VFBajSIamSZ65n 7UPihTaDylifkiU
Qoo1wLDvewy7p8X 1hqgCWQvoBlnOfW 3bRelzWOJftcBDvR 1ovOjhZkO6437n3d Por2cA15uD7IvLHl AHlaGAWQCWEbt4L 381pDQfuMET7dMS xFkVjN2neDZqyp
ICyllMMEXyGukc 5dyRcsSNTAvzjt 1le6XYI1oA1Bh8 Ykoq50SWWTXTn B94xHlIr0N16Y 3bxqcDoQZoM8D 1BDSjg1uDBa0k 7tZ2Jfye6WkIJbL
2NuFjFaJa863Sfg ii9ZbccwQ8jlhh DZ8WclTraonEEY 492ZDE3XV2w9ZJ 1HM8N9LYM99qSW OoEoFG2knQ09d 7ruHvJZN65qgU 2Wo4xICtBo8Xp
64SIdS447XpESYz 1pAvmosAnygJUCe XuRS5E73V6xM81 A9zy58aDizeOqu 33czCG6H3wKY9t vYMjRfshHOaVS HfzMMRKLUYxkD 5WiydpqgmLcjC
4fewWSbkCFvmRsl 1Ovjoyhn8dqoOvA PrJRrrN52nJfg1 7eiHuwX4DCyRRa 2Gu3tIH5GpeXb7 fuluL2kZwhiEQ Cabt0ddT5TveF 3ZkB1wNNqK1FPiN
15C5Alsv3A3qG3w JoMXjh8X81WsV9 5n0VRJcSPR8oiQ 1iNBZVH8Z4DUwd USKQAg2QfQ64y 2b6khCIQBo40YrL sBgm2QZC6emDV4 F0EYNGskj8WdWT
4JQzjnJf4v2x12 1OGTkxSeb66fBJ tlaTAyosI8APQn 104Xw2BjbJUgIXW 8cl8LzJKpMsnBH 2tplcLkmEyTevI 6wf4hGdMgbbzPWg 3Qn7gzdvmVlkvOe
MS3oWivcqR7ThE ty61qFLnq1DhAgM NZtdal6vp2MLSoW 5hJtZsaSUWTRzlGU QyCoJPimSqxMU2 8GxGXL6DWN2Dtz 2Y3AydUqMFr1Fy n44Z2t0vjNLA3
FOMG9KTla7pLE 4tGBAjRkvj98v 1Zi0nUjEyGu66 VuMFJ1zLQTZt AXSrKWtSXzZ6 3VhZX7sPCQIF 1AqQ5EhrbjSq KZR2HpDfB7m6c8
6G2BdU2wP82j1j 1u6OjPTDIbWy5C a6MmbAsAMCBX5 B8D7y0WyEoom2 3TYzxt5VxXAdD 16Nu6GniFpkDI M4qGvQa08BTj 7EtzL0GCrUVy
2PT2LgqLHb3l FipekiXXRL0WdC 4ksoePUYI3lDk1 1QnAsSXbwnOfP0 QjBYU0vmA9vfb 85RqRywfVH48o 2TNOYQbXdTQWr lcqRx1QlteDo
F7x3LY4sQRlF 4scverC17RGG C1qBeQXIlQCM08 3d608EUYhzv9tR 15DdDK2M5jDTS6 JwJr5u0MpvftV 5vCADEBwiAtgY 1lefY2OLNXuYZ
X2K803ZqzESQ ALd3hWCubKl7 9AnxeutLIum5ji 2mfS3iJVkwNv8v pFhLR0iapjGkk ExrpYGC9SBaAX 4P4NzGMRXjM0U 1GuqhDlslufAp
MhwMKfyQwlKk 6lW0qrqoRlM6r4 2BRReNvIyjBTWp dCou1yjs7izKe B3nqO9mmrOeCZ 3Ttni7GSsBTHm rzPxQ0MVJrxZ 3MOGovVQIqZsXO
27zeYm8EmZucO5 RamP0Uh8drOFc 6tTfyRldpXvIF 3r0X7djttxScE AQD2uI3VmUYVBx 5XzbXybr9iUZl7 BUSBSD6hjdPNj 1470CX26YiZ3a
1aLDV724KfBoRt3 aJFmegtvGa0EpF 5VwNjbVkwFi3Nh Ano3Zrn4Vrt2arn 4XTIhkqQ7Kbx4gD 13sLyp0wZGOJ6QH5 yQrswlI6ipF9P IijrLwKhtaghM
5pVIsRvx2FNwd 1pcZTfxxUZ62k aAq26XnjLl1b BhJDuQf7OWso 3qSZk16hJfy9 1Hbf39AVwBcg QtRS2eL1EBT 99XD9v3h4eQ
37UZvgtEjnD 13jrlSVsxMw jkkBnRL9tuYSV E28b6RwPIy4C8 4Ix5mFzybpUyv 1KKIbr15zaQPM PfNm3QhV3q37 88H8sme3UeIY
2czVbZeNfT6P rp4OQLP3yXW I6gTd40N5TJ 6Broa4p7jFg 28H7WGScZ6F Yj499nRaRNtN9 AZyEWc8vh32aM 3Cb0QW80crVoX
y4jRlgjssrkU IHooQXDSCINV 5e3Qya4HNY4q 1mGmymrJM217 ZkDYWw3GKTU Bq9Bq9saURN 43F5TxIB3by QOW3xkQv6jfT9
81Fyss4Z5sHUW 2P2MPGU5A46sz iGcdnCkDIp6I D8s7SMz2WLsB 3w24v6pnm1m2 1Bvtm5gHleQr NVi4mz6NUr2 7QMlFz22sTT
K1KPT0Nd3UnLX 66hwFoq0Td0vw 1oua0lAY3oO8R Ww3sOKk8cyHy 9avsWY1biR7Z 2mPpqzsGttRW mWO4XEn2mqF G6dpEhZpW0Y
Erd5QRaNOQyLh 4hLOkip5h3bcE 1OU8i6921erGH OIT9HPDvB6m6 7Lm5cacAbzOJ 1ytRW03WnVR6 SNu5V3ajBI1 8rwJ3zAMKteXr
42nKxh2RZ2ciE 14HcaRhBkFkhD F8Vw3G8Fvj6K 7RrOKkhgONxf ssbXNXr5OxO ArRkgiWHPUQ9Q 7X5umru3Fu6is U6AGbwLD3WDb
5yxpj8LeE6Ht IPr2bYBdyMDp 2BeKECtN1q1rXq iacjUy2xkwJXU 4PJW97SXjsTju 1JRZ74YYrVINx Fwg4fr9WVpT9ds 5iDwn6a2ZaxCP0
ryORgoTEAWnCk 1hCNOA56QGtcl7u jTp1gFDk5hnOV2 A5h9Jqe0D0FHTcA 1ksELZWHb4ZRy Y8F4Ty2eNrNp Alq4ny7gD1z4 3R9gAeaQpHQR
178BHQ1jJq0G Mr0GBAWVrGb 7hgPCRDkkN4 2dkIreWgCq7 ul1AiBg7F8 JkjpA5SAxl 6qXB58NYty 2LU2s2CJp1
mtfL9PYcG 1JiY61cIqiUO4 PJGezUcTQSu1 7q1WdquZCKda 2RVK1fxQSnzL ltd5WXzFg62 FSwtkiQV2Fr 57gYwwN3eNQ
1k3UCUZKIRn bYSwSjkSnU DFz5khE6Kt 4hR401ePAC 1f2agkniPL zWLfcuSho2AI Ito9XE6OYGK7 5kseFvrnFh5C
1kWJNlnWlS8T XGIL21KrzZ4 AOKFtXadNaD 3L17cLnvd04 172NaroPDEX NjvDtqE9Ee 8SxrQV2Ojv 3382pd4voo
kPILvH62SMw6 EDHa698QDQvR 4H06kLRJJxjU 1GhMdUDkYkWT NJTUJ8dAORy 6zK1Ac4S9qV 28KZ3CPz4Ii grQNNeg2kT
E1bVOahF36 55oBrBKWJ7 YxSoBBbc2CFA AkT0eHCIewOV 3DEEM5YQAetQ vvqlVVUqzHp Gdb6ePxW7xA 4mjx0bOIfDF
1K1TbH4fhv0 RNjpzlKCAH 6zufe5W7FC PwwnODDDhWmG 89rvPNH9PEob 2S0EPz3kzFns gl64QFKj6FZ CKtEI0Y0AO2
3SGKJk6H8nV fSv4qijB7O OfNM9Y4rx7 H1VcMMofY7Ry 6SaCJLgDQ0BV 1vogxiLedvcq RosbNAGzoul B8FsZGMIquy
2XBjCezGeQd Gf0LhuFA6h 59LMQQ2yiXkl 8NZ6X738INUf 1ZcYzBnKvZ2y 6v7EXT2Cmc4 NjhJ4PSvr1G 2If63gS8xRa
2DzeMkxkkU8xp eXrM5vMgQDdP nLZ2JPP94u7 2W1RCBJjRnJ2 1xJmv7kN1Hy6 HRlO193tmnTd5 5LyFar4AgVz6P XvSG5E0DsCCR
DDwAyEQs9My8 1yT4kLxRTeIykH iQsPpIxQJcVjp 6NKQvXWLH3Wsr CqG9gpOGB1aFJx 5lYcNTAqEvZ2rZ 1CGm3nMbYxznRoh 2GiaNZs5HVQp
illq7t084sA EMcBWeOBbMl 4fs0m0ex8uM 1YGI3waQa4l Wj3JxJ7zNi BNUh8Qq1CH 41TQDPQOPQ 1QtibbH3Pr
VZv2InpaU B37uRJB7Z 3lJ1RC3se 1DuFxir8z N2vplyq0 1gXwWvrk2abJ WlFo0956GvE AGQEv38qyw5
3F5DmPWmueU 12k65OO8JzZ LRfCK9WZfO 7LO9HlOTV9 2b0zlWzjr2 wGOggjkpd LKc60hNFo 7nEqqMQYx
2oXDgv7Cy zlw7weaP 1FxSzNF4IDrd OBLi9WLgjGe 7Pbw9XflSnl 2GXRuGNhF2s hRcpHOn9Zx DnhoYI2Lag
4Z7mEMsRKJ 1aUGeEapT2 ZhlwtLGQx DPYDlxZ3A 53tQjGLVR 1uMlnWYZE wI4RuHRr0UF I1E0lgAt6j0
5QkLETvXSP7 1biBrKSq8xM TN4lKO0cJX 8n9rLr4h7s 2ibLgSMNBx uODyLpzzY Jhdnai3Ut 7j6mhCapa
2z3ApNO3P hYHL6FFY259 DWx2tsqDNU6 42w5gFrR2Dr 1AMRic7DNWm KJNGF1EPAL 5h1HD1ir4a 1WkdLoCKoJ
V78euDPSO 88xzDdfu3 3uLodsHiQ W9xuitdWMuX AAv45a4dqVC 34OS2MinkmT rV0oUe4yWs EdgaXUODcP
43A5YzPWWK fDZ1PMFPr PZSdd1VvS 2Jn4IP6qW M23sDm1xzn1 7fKiwUGoT9u 2PvzoA6g9ZL arfdLxOu4i
Bpkek92mfB 3iaeRR0XhG hb5kdWlvw 12QgsLaseq 3pdq25ax2QP 7C0ZgNZInh0 2FEb8QIoj15 1nC6chndGQ
J2ljJuCAk9 3fKUF9isgm 52NJ47ISxC 1TmRb3MBj4ae O0Jb5929Enu 2jZW71pJzXJ 2afIiPIWfq1 1agT9qnPkKX
IUTaBH9G3L CiLxm253qBT6 3GDd5mUmRxvK 5V8mg4NVQH4 GKgtSRYEp5D AYDWyCHFcPd 1WQAj2icT9tls StjnR1Z5UJbi
2dlyCdw732yO 1KnHwPMPyqHV AaWhnfFdhk19c 3vbC6nBq7PB5u WCHF7VAw7Tio 15tC8YFQkmLfkW VuegEUypVKiI4 66zQaiNGiZTXxK
1aG9FxZ10b2 VqVyXZCW8N ARCLIRfoeK 3U2Lg3jAZN 1BweD6eO9E Q19TwuiQ1 9MiiiMhg2 3PIXRM4dh
1EHYHRZN4 Qfw8i8wx 8i0KvQ84 2TcR0pBj TgEXt0o 2y1kH3E 8OcLGy7 1A7b5BtUSY8
MvW30k4oj5 7HxYXQPnhM 2LNh7DKMgV m0wsNhyTg GUYoLAWM1 5v1DDyHSG 2CmL2BV6R q5ukbG9s
JtiohHuh 7TDfWPms 2hXR2rJb uM9Ih42 GekhkJt rANprlrCLq GgDyEr6z0l 59JX3Nz4tC
1aFU4P8Q3t UjFnAjacC A0zf1hCor 3T9rSrf18 1HmVgqsRh V8iSVA4w CWWNKcrH 53Ho5ac8
21UzJsvp noPA5wS dLQfzCCnig CI2u8ZCitv 3hq4WkAvra 15XgZycadj JfzNgqFBE 5sIp95Zbf
1rf9PAxrO fFN3QCmH G2sTCvfg 6tOKAiCr 2taMI1gC 1DyHK42l T7e3QPMnNM 99yolSw9hP
2jNU15KXze lvDvW51XJ CtlbGl9PW 3P9Zx2fiH rJDEjDo6 HQ1TQUWX 5M7PFMXw 3FCnU1l1
1MRjJbBM LKTcnONmXk 6qmyXegrmd 242aUBFWky ZUZEw6RuJ 90nAM0aLQ 2ElXRY8vr DbQMcTAI
8Zq1SEbT 48NC6PU3 11coXy83 EnFO9Yn1Im 51u4kWtd1T 1c0Bg1tSfc Q70pJe7Xh 6whwWEwPQ
2Pkkr3wWh a0rGgQXx WsB42X8X JIZmt9qd 62Tz0EI3zq 3kDjVXUzQJ 1Tj7y5AS5y 95i3YC9pD
7eF6AE1dg 4lGc3u3F7 3nC3FVlI9 2ntsnvOiL U1IbG0nI77 6uCTcoD5kd 2TkVExEqeq 19Tdul9dFq
XHIRojs9Y 89vwufLYR HeLYs6OyH 4icxKvqFtHJ wM1tojYsHB 6EzQLfuRCe 8lnnRnyaMu 4L4w45NDRq
nliLsWr3o b3MGStaH1YJ 9IS8plFixIR 7cU6CfyTfv pHUCcAgRT4 UtSK8IMp04 4PAyuvbiuPKD 1MTnoyRXro4N
6UPZqlnsoWr 4Kl5tBP8Er4 URKVkH5aljsl BdHaf2U9hkYj 1NY8HkknOClV 35m3D2UJ80pab 1XZTCOJkjflSx GRMJGv06X6oBj
8000 4000 4000 14 7
KXVADrIGacLz6060p 5GcDR30q27uMAwsbH 4Uf639vNl3Ro57aqD 1SuHKHSJa9ml6Rnf1 1QcBsyBH9GnmA7CSp 1bmKrUZdVaf5kUtIP 1dISuWFviLUYItc8N OpFYxgqj4ZTUWVVp
OdemCHximns2U3bt P5TnUH4H2L0cQfTr OtheAjFlZnRgbKm9 Lqlehd2zjmMj50lj LRVHLvzfErALzA4D 6cJiFWhw0wpwW3NF 6aHikVfmAoCMUNKP 6ZKeA7ml0WWScfhd
6ZaG8ok0PvL38gNx 6Ql6GV7Ct9qh4zen 7Cs8D7dF4op85QIT 6RVDB0P45eFNndyh 77fImGSSxKDM6S2H 7EcweHoik7WdtzCl 1hq5SQ21TVPNMOm3 1hL1y7G1Tgo8oDpR
1gzTfMBakPqlZ29X 1gmcp5szuIilazOX 1gJZaY0iKGWjfjat 1hDiPPNYmw3Ax97J 1fsAmTXYkfs8AJQ3 1hSGFuGqjE6XYKrH 1VpQQpe78Nlds8Yf 1gHbTvRL6ltaSI0X
1WOpT9T4iQ8YPS3l 1TMfZ5e3zhGa6WIz QL5SxBiUJPbj0gr QDL8ohHAcIbJkDB Q6tBTbq0vlVzIKn Q4pJ83RSKZFsofj Pz92Wgoa9GVUdzR PwZTKMO2Q5NG70X
PvB00xtnAq2JSZT PsXuPnknbfwcvbx PX35M1wVuCvxg57 RjhW3K3f4sKUYth PotCMCApGetnsoD PORaYI7hoOuqz7X RrqzlOFrVtHV0BP PQtFfVVupf4FfVt
RQzr1xGGNMggAgl RyYSjBBbIkesXyT 6HHGF0bVGu7yFiv 6FOY0Bet10hH45X 6DqUvjBHXxBbca9 6DHtA7J5n3vvEEH 6C4DDdojrxQRpFv 6Add8HbcIpEVe9l
6AvcByIjN7tRPwL 6ABOyR084CUfxrl 68UCmkmEGfKeICx 6B16L0I7jF40ipR 68JzFlg6bDA71ct 67d3wlhGfXylflJ 69h5jbM2QfXBpB9 5fXwq1rv9FoOAVb
64dzw0dz9A4JRP9 69NIeAjSWhDO2eT 5cl3VTQliC2geSx 63OTMed8B0kGqaZ 5fPvKlo5PFr1DYR 5QD48EYAMVa9DEN 1Qeh2FTlC669frb 1QDZAoWK1U3UN1h
1Pr72YJFq721SDv 1PjO0xKJRnnNyPr 1PRa9RxJm4uQ5QV 1P6s3kGpnalpBmD 1PC907AUNkqE48r 1OyrCYjK6dfzNCn 1OiGePzTfjwRMs5 1OS7hAG3mczgxDX
1Oc0CIMgEGqVS3t 1ORqYEODMzU0dtx 1ON8kFHQRNebr9F 1NUKjBzoJTXKh8P 1Sw25kFGEkj5cnX 1NywaLW2KmCpCg1 1NuZqfU1Cbsit1B 1NLTMF80T8s3Cl7
1SVsjdr6EAHRanJ 1NSaA00BOVmPiJ7 1MXHJ1VFGCeg4qp 1SeYhfB6Scnu8U9 1MWIx5sdNY2G43R 1QlIqtEfK94k3fR 1Sl7FbH0fbhJwtd IugOAt3hj4j1OL
IolCO7TW4locjz IjrerVlUwXMDdn IiBX9BXFJc5NLb IeJe1xNUDwX1h1 IZmoGEY41HaJoh IavlSLAWw3O60b IY5MXLHHGQkXxX IUYwwDO3YULRPL
IQVjozQfMDJDFr ISy46GLkIyX61N IRAd4v6jWmOC4P IOffLz6Ko6Cgrj IKxVaWAngXXO29 IM1yI5ilTOaRo1 IKEFtIhcJZH8Jv IJjmHpbnTciTwX
IHB1vHXm393Wm5 ILM8sU5PqtRJoB HKW5uGkPOBsjKj IAb8YUNrkhFwz9 IBDKrrrjE6J4Qf IEGNA6Ut1TbqiZ HJcTdEIaFSG00P HyS8isgmT3AiBf
I9jEcmrr5M90vN H67AW50UDA8Wgv HnV94quPFDCPef HCPAWzeZOtk3A9 GLR66OMazD1dTd 3pexWnj6RlWONj 3oQHd554hJALJh 3nOYLlj9fTpZPp
3n3jbUNlRSjVmP 3mEuXlRfQqZhRf 3lI7FF2QpDdBBv 3lZ1wBakCEQtLn 3kx45VeVMMoFiH 3kD8vKrehN2WA7 3jKvyMF4vg6HSX 3jvshZxuuBbjSz
3jWg4ekQKpN8Qn 3izcIczzMrsQv3 3iJLx3xUiZnFCP 3hc3bsx4Dz6jm9 3iAEPg15DsTmXn 3hxLVyLPl6Md0R 3hctj1hNBMolfT 3hCsAHOA758fpz
3fyoOXr7sB4aAX 3nvvjr92yYLZN1 3gGJ8xn9F3XJjP 3gDQrDjjWHy1JZ 3gFLJrWzPBC397 3f8xy1w3NxVaR7 3nqtxiQTWg0vhH 3eFKx0EZ3M7I4d
3eLCh4T14ETk2R 3e62flNLdzxXvB 3mAuLqIR9WmBj5 3cMPwv3k94zMrf 3bEp7VyTZrb1zJ 3ll6YRAVRW6PcH 3aLQrfl1Ev7xRL 3g3nJA5rlKQGHf
3kNnQ2uC1jmSAD gAJcP2QUAuqoV fwMCmjMA2dXlN fkmFO0MnWoOUZ fgzlv1EQsc7gN fXmow5yUwoBeP fN9N1ucljyTBz fQAViWCvq9dRp
fJKb0WPFqmdrZ fB2XBZmLjdgFb f1EpRN0tsGNHr f7oQNguJRYLdd f3MU6Ta3g9941 exQ4z3EPwdSMB epw2OnFbZAHtZ egua52xthCtrB
enqjSHzIfsOp7 elnq8fT07tMWD eiENIaWEhq4GT edCdClgvcyNFR eVlKAKsPHoJf7 eRoOGp4bZrZPb eSBjkAwDGNzsZ eScJZmIVzJvsP
eRNp966GEbSnH eOOOgnh2OBoTd eNLv2KGNB2J4L d9Lv1ifudpnqj e4hTKDnfWaoZt e7vKVFrHsZbdH e7reQgSHWqThj eD63u1TBX80Fj
d0AyQHfvwbgVp df2xscIxJzWhz dlcuEsACChQdL dpitjnC49glAP cpvoz91XP4CTJ dB4eeg2MbF3Un dVEmlhKqqBIor cF2YC9KmLl9CN
cbxcBW0SH0M4H cEmZ0UgLaK1hV aNUqYxBtJ6EqZ 7OXK2z79YUswz 7LxR3hxOGELJr 7JnLkfOWVWZZt 7J9PqGbQBEPi5 7HP6SxYpPXN5Z
7FQdDSnqvBx4b 7G6U98R2mkX6b 7ElqaUFJxhoPp 7DD5aP0wfzqwx 7BPGp6r6tcqxL 7Cnyxy4r6ig5H 7BsppoCDY4nUp 7AjcJGsLmMKWH
79LR7RT3FoA6h 77h4Qn7ExW23f 79FOIV0D8O4cN 78jUIVqCedrCB 77zcekQnIY2p7 770l7lnE2dAwv 75ldnHiinqOV9 74Hu23XYPSTip
75QIt4FlfuwxP 75JJ7FcCk4nwJ 74yTELQz85vLd 74OFgT1W9MGJt 73czfeCMJThXZ 72EsHjxWiA6BN 78JDPW8JGszcV 71KZLIcBLU0Pf
71bdkvmszM4LX 71g00P5v2xair 71Vn2uYcUdl63 70vlffXSNrKyn 77ULwmrOt5trT 6wyPv46FBdD7N 6xb4oJm6FzHuB 6yBfypqVCgn8J
6xxllizHNIMiH 75f7JbYKAnqYF 6sOA5PUYNXEut 6tGKGQEOwqNaz 6uJ89UeoiMZkz 71MxIRHMUcHWx 6noRfAQc3mRjj 6nwcaIAdh9Tg9
6yKcV778jLmmV 6jev6l4aQhmbr 6o33lDrcST8Pf 6qKlUymNPrTvj qwibSn1EiJjR qe0F1r9kDb9R qOPvn78ukP1r qJc7cZ17hmWB
q790TTDF6HeN psxhOU3AslaH pxSRuaBK0cJz po6Me2BL8eNp pczlwWHtZ3j5 pQ56pMDMT6aZ pZRBiKrBIGVN pTCfCcCYZDjh
pLANxSjYIG7N pBI5Ny6U01Nb ozWvkbWTDhmH p9RyjHuR8FYt p6MQ87XRAt07 p1OPidXYiaNx ouX1JjMhWxsZ olnOkjvqWS95
ob8QZIUZyCLr ohNxzHdEXCth ohUHAxHM5qSF ofbf4pZENOCF obkVkskVrGAJ oVwiAz9eem09 oO54n6kzndtt oEckcwFOSQH3
oD74M7r83p8p oGU3hqplhtlz oHknQKzpSPC7 oGwZYkP6pj9l oDcJHKKrDpIx o8osPmwjriS9 nSzlgXR0IEWj ngTMfwhghlCB
nnFF2nxyOTg9 nrhB3pRfYO19 ntyTO7s9BdrB ntXx548MbS6B nHmRCIlrvsQd n7GauMITpIIB nHgkNEPOZsAR nOkD2232E0jv
nVRcdFhDH8RP myI2ox0Pe87V mV70JX70op6t mjsQ2hwiUW5h msT3CgHYLUAN mWSxTevh738l loXKkfw01UbF mC43hUlKCNVl
lhr3wJL18gEf kzVlgeZ0AmEF lCXxk16bj8GF jESMfQJsVfZl 8C2TRHelE8kb 88nUNYWNaMl3 861pAOj58N6L 85LUQch8C6yN
833FIcmzDewl 80Y6HuPqDYED 81fBstTw5BjL 7zqRkj7RU1ob 7xojPYiA4stZ 7vYfv5YFnyQB 7xjPjFI8crbJ 7wOEPWjsSexz
7upyFwJXsREp 7t38oeRLeYR1 7r0Z0o6IvaMz 7tX551br4T9X 7sfT5lo0zrNZ 7raicKH38WDd 7qH8nu0FsHKh 7ohMot4C5Mkn
7mqSKZFuYDZt 7p3F3btO31u1 7of4aHwUmqmD 7o3qWkiHFC0l 7nDeF3VlmDrX 7m6njBNuBdXz 7ki7R10acdE9 7j1vlKStaWvB
7kH9eS3ZeWVJ 7kM50oxfqrLH 7kECnZ9xzaDR 7jrQ50BKHRER 7jE83HO4Ysrj 7iJddurKJZp3 7h8946M9bZeL 7h07tNISr5nl
7fCMra9zqADL 7fjlTP8QwU6t 7g4nLd6ANKXz 7gB79PkTTGxd 7g2fGNvMv60L 7fgigSyw1xBL 7gftNlOqSrFn 7Zom4KcfxDwB
7anhvQK3EI6x 7bbQSHlDMPu3 7cAq24aBTN11 7cYcGhGZlQZ5 7e4moc7o44Z5 7U8eV9jpAu2Z 7VXbWJ7HYH09 7WpkdnnHFFOf
7XthakMqeIUt 7aNJvtL9VAkR 7OBPjAzioD7b 7Px4DJoJFvXR 7RpFaiLq6uFZ 7UdmMGGlyJpD 7I2j8qUWNXuX 7K0WrlGI6KaN
7OAgmYCAsMTx 7BzdulsIYy1j 7Ek4wJJKlf2x 78Ej8sCUWsBl
940 900 40 10 5
2AHAgVTLi4eMTCe 29xMgtXALEWDWo 4g7BoA0zYzbFbg vdv7cPdYJikjG1 5TmGbzd3xkXZz 3mLVL09oHC8Tp C6TYSvpIgBqS jzk2IIpFwzn69
1k22rBT25gTb3T Mu4Ov3vvO2s33g 6d4JMN9PhDXW 2FXDXuW259Tc gSPNha9hFFd gwMQqOO6vpr 1mdlFYg9IOcJg 1H27vwhfFdUeY
44YFaJ7v3r1T E56pjlopeuzgo acd3KAYPV5s7C 8K88vSkTRCH8s7 5gwNgHpyLU5 1HNhdeE5n05 aT9oJffaYQ 7GK0jXb7n0
csB4tRZYmv 1vdlKPgXd2kx fANFFGP5yLf Div2FX1cKoM E3jzcX66AqS W8BPrqbzi9Qp Nw21VjTIKNHt 1ENucY0fFe0i
3lJJ5tq5WHry9 B9BFDPFy6BE9d 2jAfD10ecQBOuq 3uKEnDUoLu 1ZlrEwwGe6 NmGODHHaj D3e1T2ht KEiUOugfy
4l4TBpJVy 1QzlbVKWheU KjmoEQ5kJ2 AGGmW1oGOd 1tEVNX62M9 BWgTMLhePO UVomttoQTAm AgqsnDPEyFM
3uYr99qR8lf 42zuAd8iEYP 8A6WaVlU0pkQ 6ONbu28JT59W KPNtmjCgsOp qm3eNpmgIj82 2zWvS9EBxpyxU n4fKbB9iJyqtl
2ReDbHUTl 2bg21RD7t ar4GvPxU QtE5UI0k rDO0FtsE 1RKgEEmOo 1l4PWnGAg peiDUsX6H
OeU6oeLh9 5j4exsBRi 5O7UGELM 5AHPNJuBT 1Y70gZyx1 J87fouLJmB 4fC5AnVtlj 2UN4JQTO28
QJLIlaLaY 2v5LAdAhMj 6dy7Asbuy2X 2Ns5FN7fpgr xTBmVGXHjs zxdT8r8kzC 1lVjfQgp2fXR 1T702QbVSOgd
4hpwsk5RTqA 9bxUBjmIpcHx gqj1WsLalH41 CIEvOl60nNscU 1ORsfs8w 20KgG94s fybXmnX 1F3ZSoE
1lQBQOSR lkeuxzB 6kiCLm7 1F1M8BeU Qur9poYI ZRRNeKcc 7sYP5AK5 6HOnxzdv
CiLq7t6b KzGRBnPJ PalMHaBB 912Aj3tM8 5A6Zn4d0q 1900sKzR9 1dHCaqB5 15tlFjFMe
PP6MWqs6 3NCOeMGrtG rxeml6n5g VAoJllfeR 4xD1OMqhH bkONsksRw 1BlM6CuMfi0 RL3kNRxXEW
C5ZfU3LOHD CdbEDArrtX JPlYA2vFQLo HNx9FG4V7NS u7xlliGxVR 1HcLjUYl97KS 8DFFd70MztUe 2Z0qoH5LPY3O7
2FASUfA 2BX8Gvq DqaY4z HE9jOK ONWcGl e00kkm OzsxsK hD6JYi
1EL6kbk BUJ5EGD KkBTdrH 6kBj6Ui 1InnZ4J KFS8qme 8OW79tE 13CDXVs
E3cSXkV 3g63V7Kn 63HIOusn 1IXIuCRk 17d8IptC 2K5Qgy8o 3n9BXA0Q 4cOYb5mk
1D1lqfm0t qL2pjgGJ B8ntCVre LcFAdJ0 BHfy3Bnp 58yWdt4z SUH8eG3e3 7sJ4jXg7v
4xQeWfcJg kaNY8uqC 661LmeyC5 AE6HXpm6zt 3xaKeGvS4f 1vIdGqHuwU 20b3FlIRVa 2eIw5Fyomfz
2bNQHpnhXfr 8WxGiRTI2e 5ynCv7d6WxR 1EY7jBrYQa5r Q8X7EKeyhcGO 6uD2av 7HlLj1 1fuerm
1R528v ngQCC IgJaa abFz0 1npfq7 19OMbw 1drqEl Jy1JDJ
JdENbF 2P1X1e 1ZdMNL 4zDsdI 5JcF0f 3mVRxh 6Nan85 A3bcp9
11HWti6 2SHsk9Q jR4faZ IUroEk 2ZzFFvl 11FttCF 7DzJA9 1kTE2Bi
LKuqiMk igWCpTU 97IhiDJ 8VPyU7n Hyp0XFV TA8k5Xt ZTyvTYz 6tGQCdNY
5y1yxXHM 1EVfrW5h 2wZYFfD 1JmkqPtO iLnSNdq 2g0LoVIje nvTWN5X2 YfjNLbmN
5D3L8Sth gM3wW3Sg ywOOXcPuq P5V0EZTxK DLeBl1QI9 Dr80xqO7F FOgWHsM3qk H2Urqn2Ebg
vIDdnbrIZ 6FqCyRNKdF 86veETTtv8Q 32jSYlp3GGEX 74a9b 6c3GY 2INyB 231H8
PH2E 1FfvI 1eVxw Anfz 30qGU 54n1C 4Yb8c WUcA6
WjLEQ 7EBYR 6UmBm 3pRUH 2crZF 2rHnD 7xJgw 78RaX
6YQBq 1Oii8O 1Nb7aK C4h5h 2wGVo RZbTh N1JC2 HxGr0
TxjQC fw87s 2jSZI5 9uai6t 2UhU5G 1jAIeF AcvFl6 42xcwG
SVAUa 6vti0N 10hyWel 2pIp729 XJ64hA XHJXUQ 19mRQ3u 1sPKZXk
2HZjaxI K5tL4Cn MLKYFg3 4gBfvDG DHaN9G 599yYi9 3EhufWz 8AtJP2PF
2js7OLdR 29wbqBF2 LUfiffc 2Vfy8aVZ 35Uy2Mo53 1P9X9YElF oJRJ1w3g pNTDgNWq
k0DQFfGYN yzzw3W4yZ 3TEEhPwvS 3o2yLRh1Es T6iPxwZyFH CD679utTxC8
7450 7000 450 12 6
4BgbAYpGdbq 15pQhg0gAas 18q1ftHalIQ 24Zjo9Fh6UL FDx7Hr1lGO FUMmpcev88 Fq0P6Tv1Ja aqJyqFiYrT
bxnR0bBO35 int8pAO7Xc 2rVjHoZgWw 2jxaxxO09C 2c2Dv4wXe2 2VbbPCLjmM 9sapL3qrhn A4Kp8wUyjB
AEzk0Oy8Sv CzG5HTXe58 D3IQ5PrI0Q B9TdFGR7WX 2zmq0t8cZ 9lROcYast H7Jj8K0un OhUEWKJyP
VoOjSJc8t 2cPvBOXw05 2dffSwz18H 2e05SNmheh 2dy6cjmDFz 3WvuMY71Mm 3WwqeMlwu4 3VHiBs6Dr8
3I40UbKlQ5 37RZFSnkxP 1Jwcf9ZnaO 7oPn9Hw1T AlwSVoEWt E0fVAYDc9 HSmJNFtFL L0AV3FBSx
OMbHvPpG9 Y5etddM4B XaOKmeNZF WhQiDOMHT VV33KhWaH UCglQS1i5 xP1ZM6vLe xKE9qOSBu
wcvpZtgTs vTgcbw4tg tGZxYdbx7 qn5cbPgZj nIByYj9oF UNrsjHEwc MDLK7jFX0 TFCR0uCcc
C8Nmy6sX9 DVXKD5wbt EylwrObMJ GXDlB7oQR I9OfOoXaR JmczEuBsZ LLqEHTvsH 9TrTKYJqN
9GkCWpdEl 8w7XbHXjX 8U3sKlZT3 7wB3rWGmX 7NPguB11J DH1ZMba1C D8ohT7rkk CorhrCBDy
CJv2BRqu8 BiPxzVqug Es4pU6ZAB EPjitFstH DfaqqCuRz CgPjkpbDP 92YxOGBqw 7MrXL0jx8
5EJTVKmcw 2hIrhICJQ 6b7NcD4BW ODCTQsaWd 1swUiOiUb 2Gxh00jyj 2gzcUD3WB 38xlOyblZ
3cd7iPYPx 47TZWfv1d 4cSUEozmP 55Xw26Qnz IF30FneF 7yXRUAxT 4N7JNYNw IruL2hxw
ZPMFXnow rSxm6ml6 19ZsHLv1g 3h6BtNzFe 3glOWoUs8 3dRqX5chG 3WxMHQKx8 3NcmRTnDo
3D4MIv5PS 3BKQuNIoD 35KPP5IDN 2us0rZSdn 2g2vGvdq1 2OIBYKRzj 2Z7sWDlxM 2HXUcpmfq
1tQXQPmLo 1P99iMUnm DAzGb1Zn Vj9HJPQO 1PMpaVtD2 3iJZEcEpz 56Q5eo035 9nqQtA4uQ
2O6G8uqCj 2Yr5Pu98P 2k8oHMNM3 2vqAM9Y2L 37pi1AKvr 3JzU6z8ip 3WBRRRgYP 3iFEe4I8H
3trLO30zD ZmtoQOvX YIsWUMaV WKYEsrZB To0B1fcX Qh8Y14jj N1lsWFCF IzrnGrcL
F8J4iwuV RKigBxr6 PtpNkGTk Nlmnr7aW KsD9FI0G HBwl5i8U CqqCOTSk 8JDpkfqQ
pbiZiSkd pLtnJNrh o9wGCEID lwdlfAmZ imY34u8v fBX3CEnN ViKhAgY8 SyuIB3kW
Ou3cj8cG JReMHs9S D0oQA1TY DyjE4SCt 70zEVhq7 1sdxB5um Ct3f1ZwK RHXcGvJX
flg3qwK5 xXSH7SY3 1Sc9mu9cQ 1pjw3qna0 2muFdzHpJ 3fOMtrXf 5XQPXvtN 7YkUlC0v
9kEJynYP C64u2awr EbglHZJ3 HEzYQGc3 JvVSCSCT MX5J9Pch OoS42ibL DKTLJBuC
Ea85cflq FweGxvlO HPUHQp94 IyO3D1wI Kd04xdZE MMz0PnL0 OAxzou8i Py0JCdfg
Chb2v87y CoGLavoa Cn56ne1I CcN1CdDe CGp7Dt7O Bjze7By2 B4OMRCVM AOVuHzcg
6VAG3TTn 6F09pV5d 5nT2TCDX 59LpJWJf 4ILEEiSh 3GlFsgtb 2Cptupyf 7gD1klRW
7W9rbeTG 77uuLh8U 6Trj7Q2q 5aX8ahDO 4al7VJfU 2jPq1zgt 1sZ4UMoz htV3xPz
p0wlQx0 2cReDQV6 1S0Ci8VV 3U0Ah6vx 5xPvU0ff 91q0Q5mL AJh8hBry DoIeHaIe
I6wTXxKS NGgAVKFB Rf5nYP6V ZzADVEG0 HEjdrWHH IBWoAID3 JAQciIrH KANFLSOv
LAK1qrZx M9GVZlvP N6MCYQRr O1CcbFEF OtxvBjqP PlLieLq3 QcDIlxt3 2k4hlWPl
2ghPLaDB 2cKJL64R 2WgQIxb9 2PX4Xluh 2GdVLmQv 25soJF8z 1tYbv5UX 1ggffwN3
1W4JrbIr c0ypD8j l9JAhhx vmmegb3 181IfvUF 1M36SqNL 1c0B4Y2b 1tyLIFuN
2DgGPmnd 2Xn3qZrj 225Ma0cP 250WPxsx 26FKFTpn 25QwFX8p 22JUW2FX 1wmbN9IF
1pRmpttt 1iC2fksp uhtDM20 sRFJ7Zi nxWgrlW h7Icrl0 XwLh60E N2M9Jk6
CIm3qyC jCjL7Bn g3SsgTT aKo36jP RZJ0XTV FYxUBAh 2J9EsxT BSBWRaF
NRHgfrx cr7Ffql wsFfV5P 1KTNdRwB gYZOyZ6 17NVSxkC 1cTP94ga 2Fls6dIw
27SXLNFD 2iCTXdff 3SRMWRgt 4FJfplPG 4jC99J1E 5C6ggm65 P9AZm0c KOdadj4
FEXXpse 9ZC05pU 3IxcaSk 3bLMNxZ B8sG9V1 JBR23yT RRZ6azL ZUDXSvh
gdAhuTT ldcOlHR 1ERyabrw 1IvQGyuc 1NdMhPbU 1SRYaWne 1XG4f51W 1bzHaMJC
1gYb9wMw 1kxsdzZc 1pHVuHZA 1tboXzj8 1xxIzpio Xc3kUhy YN8kbB2 Z1bUpIw
ZWy8YOm ZpXbm60 ZqVpEWo ZUmdHy0 YkglZ6S XiRbVb0 Wncdr4A 2h4dNa7
1eqc2oJ O0y4Pd 19gt0lW 321pCPc 5H0BDgk 7trCHNo Aq9rks6 DorS0K0
8U5R76c 8wLrF2C 98kDRNm 92Kn3dM 8c8Nt3y 7s93LpK 6vntJY0 65PRmuY
5sKndWr 5qlp06F 5Wv9Sft 4v5kIFZ 42wVQcx 31HtcDL 28SJ8HX 2bI7jIa
1vkId9W xGggAo RBFcRF 2MTRQid 4Togc3x 6uJo2e8 8jr3olI AvJqTIE
Dmjjhhg HB5sH0e 4YhJBRj 8KDvKwv CPqcQeH HmwQw4l GH0XPSU K63Bnfg
PDdAWBI XO7WvI3 XbUyXx5 Q7XymAE vdIniVL yXlaEaB 11Y9MF8R 14bhLh0l
17exHaFl 1Aeo2D4h 1DYJpa59 1GIx6zCx 1It3Q6Ap 1LIROFZ7 1NYx8oKp 1PmDCRHR
1S1jsYQH 2tqFXET 2kalMdB 2ZmoIit 2NW5HSb 2A2WpQP 1vKkLQr 1fUWBCp
1OwDpnn 18OWatx spRY9v fjnWQZ bs0Eyv 3W1PRTB 3l954oX 41tq1Kt
4JKCXoF 4auGn3F 4sMwijj 59Rdb4H 5QNOEoz 5hqV7PV 60dGRXR 6JRUmEj
2lIsLdB 2sUPuZl 2yvNbp5 34iQzh7 39VuKM1 3ClyQNX 3Do2qHZ 3CBkU5h
38EkxQ3 34OLYhF T8qePM O0aH8U HdKzYs 9scCYc Hcfo0 BKayGt
P5A2e1 eOSjXt tPuNvT CXEJqm 9uVRjG 8bxvzG 8nYneQ AOPbwA
DISkWO GkE452 JHvtjQ X9m5Mg ZGCddW a0IqBi Zc524g YNr8TO
WxmQ5o Wmgjyu 3V8qAF 1YH37o 7eT3MC FhTnLY QrpwlO d7BPXC
wIdIp9 14htmZd 1DnG0Mt 1Q8nKGF 1epNzs5 C0eaJN 4lpfOM LBMlcE
iMzzOg 1A8rh13 1KdfGij 1bVuoah 2Icr4RY 1zOqUl6 MpmV9l
23100 22000 1100 10 7
51q3iaitzE 1VVbZrtXnk 1dfgftM7TE 1wJbrHpt15 R1XlH9TZM TKTy5vv5I Vhu79sMME XbYl5sdxD
aUy0PFIId gzDW1SPSS 7T8BU8Dsq 864DaZEaE 8jdUt3L8s 9Nmmd5bNy 8ysmf707J 9jWoDUVGn
AVUCucTel B5tCC8jWM C0tYseS9K DQh8S1GnB 1xDvq7kSO 27LlO5OXu 2HVcL2xUa 2RcoO4wkS
2beVuWnDw 2GrQlbf89 2SWkLMdD1 2eF9jwIGT 2q6cjhELF 2j1Y1EX2Y 2wJVioqx4 3A0vUnqIK
35lTwYNwL 3LuWIMCtH 3rDpqR2U6 TeQV8kxq W88518CM YacbHt2A azxUkpA4 dKIiO58y
fYAVrZXg XDt6qp2Z ZzgDYQK7 cig6HSjV fOfk8gSJ i2xPlYrn cya57usy fwlcDdqW
itXtY6Qc lu2qAXvk fXG3Lw7f in5D6zBv mBsdqrIf mE6cUuUe qHCWXJRQ x1gxXo6d
6eYnhCkg 7DHZfQii 7lTg0Bw0 8IUCLqc2 8nclQr5k 9GG4OdLo 9fm25OiY 79ZdieWd
7lXpwdbN 8MDPSTbJ 8vHGNtzb 9SabGPgX 9yKMSDDx 8H7Yv2Zq 8tthHWcK 9V5rXIuC
A5BTbLLi AfPn5oJs 8FZefa5L 8sY4B54t 9Unrs5bh A8vywCxD 97lwOHKw 9nAdP1yK
AVdAcKKK 9ZC8Medx ASCHuOnB DiGRA4ks 1KS5tyHo 1RVIEtIo 1YMohGFe 1eun0IkE
1kyQRrtw 1qLXV0to 1upAaRKm 1yAXi7tw 1MVbvyZR 1U7XEVNv 1bP6Tbu7 1iD8E1YR
1oPa7oD7 1twrTmYB 1yobNtzT 1ZelkN9U 1h3eI5Tm 1nvUNENg 1uI5aE6s 20GBvqoM
26556kqU 1Rpju5Q7 1YtdSmE9 1fS6dKVn 1lmSkTz3 1sRmDNnv 1Yvw6lQI 1fShTFf4
1lnJHYB6 1sr7vgnG 1QTNA8AT 1XDl9Jpd 1eqaZS3V 1hqXxTFe 1sPTxyyO 2ggRoy29
E8Qr5X6 FJScGDo GTq7msW Haed8iM IaoW8eC JRcZ2IY K6FTGGk KVOjMrq
KabKNYY DKZsP8V EfXeq71 Fuk37mN H3ahIuR I4U5nOX IvZ1Dxz Jb5ptGp
K3L91ZB G4bTlPA HJHIEM6 IS3ABjG JT9QMNG KLV3H5e L6Gdi82 LlvcRQS
D6M2cEN ECX65kV F9gmUgp G0QwfHh GocVkwf HgEcrF9 EKCFk12 FJ3gcsO
GB60Rru H1RBU1U I0IytOU B214rwn BneOmmr CX7Tnvh DT8kQpV CpvMG3M
DhywQhE El3Rqgg Bgg0t2P DJdxxLf WT5mihi 1pogKkO 20RwbcU 2ABcMT8
2JCiyUw 2RGWxwm 2Xv5x3q 2cZAKew 2eZT6kE 2d8MJso 2X1aJKg 1bwKyWD
1md5geL 1x6Nwbx 26mOpp7 2F28nPZ 2LSvhv9 2PjuZO1 2RaBL5r 2QYeWYR
22hCadY 2CwwyHk 2Llg2h6 2TLPBeu 2ZbZvEC 2eQA4Pa 2hhMie8 2jPPUgu
1Sb1z6Z 1bmmye7 1jw9nkR 1qoc8Yl 1wKl0QB 212HhO1 25hOga1 1fwMLu2
1mLBJDk 1r6PVgS 1v2q3yG 1zAbqEA 24lQcZu wpL5Tz 12kbeMF 17kkd1N
1ChCz1X 1JSjnRh 1LLfLrA 1OwSUyg 1SCdneG 1XbHzfq iDQQ5B mMxYOz
rwup2X 1FVOZns 1SCV86m 4ZKI6hL B0VQmU BJB8LQ BmNN7C CK2Cfu
CmVmTU D5ANzw DAynWu D236Qk CaLYnc BgOmBQ A2z8qk 4BOtlb
5Vvzqb 6ZO017 7UdUET 8Hb6ET 8uqnqP 9KiXJr 9Tv6Tr 9GkSJT
8WtieB CdHj5A DCiUAy DpVbXY EPbQnc EpWjta F2M4wk F12eEK
Emz1W0 EM5bmY 2voQp9 3jpGFT 4J5TQp 4k7tdl 55FOjX 5LLV9D
5WSU9B 5cPmuF AYb6rk BCji8g Bna76m CHZfhS CctwZU Cu5oD2
DDKhvW 9LtAW 4fUry AfmwO IPq5s JPpi2 5hKn8 7Wze8i
8BwpOa 8mvNts 9LomJ2 A2THQQ fIIOq zGMhg 1JqOPq 1QauYM
5rln9g 6TKIci 77ggsy 2DaP4M 1mjquA Wj3xTq
5090 5000 90 9 5
1JzCIh5m e2o8y6I kb8XAPq 1MkBgOgl 3ZwA5RS 3KVj2Ci 3bX8XEE gIvpb3f
jypepDf hxDaQp0 3efXzMb 2Pgi6EJ 1LkQgPF sJmWqz 8O5SORZ 7l9kNhn
7RCruvl NnI2D5y PeF4eq6 H2oAMH1 AbP1IV 7ppN9h 7vwR3b 3o6VxD
5Xct1K 5Lh4tR jrQSQj 1G3acJn 1MS3AWR 3wz01UQ 3MYlHDq 2x68wkW
Ar7WLBp BlSHFlr 5TNM3hS 9pr0jx 4wagET 2srVWO AEup2A EX8v0e
IH4EFG xk87dp x5tAan uhnOdZ tlxLfT ujhfpn K2BS2f 2r9xkJ
9kENcK 81vwj0 1EOCDpl srLejf d45IwR 4XHccW2 4xKEZJA 1ESQ7wf
HYShmH E1wDwl CNa84n B6w4yV 8qS0CX 5OZco7 1uKwgJ LwY49P
OLKK5X RlDhof UrsgUR WPBokZ XP3k21 PJUrLu NsX3yC LilVVS
Jv3qem IeAVR6 RBz7ru L8VxPK Gy4wsS IxCAlC OhOMSU FmCBNC
9LbnLC 1ddM6yD 1nqTZvX 1EV5HX 7S7BXL 8QjhJ7 8dX2Lf 8YyfGT
8bTDqD 8w8ARL 9IiTT3 9Cm90X ppc3Z 257AMZ 2iD087 3AvhHr
3wy5zN 57Tg9B 6GyHxD AVWFfk BJ904w CL01F0 DFpEYs Dcm55Y
DkSOY4 4BXK8P 3PDBJX 2PlsLJ 1ScWgb apu4B CerbX9 AwKW8T
9mIjin AYHOCh 9Phpy1 6pDe5r 53DmFF Qh56yS TgS5PQ 8Vw64y
2TTgpD 26YAjr 1ur5Al 1nUZSd 1fdE5z 1VOOrn 1IZ9Q9 15OC8d
s1mkf tBp8o 17A4nK 19eYAg 17hLyM 186tWG 1EryYe 1NUTas
1OQotK 18A4Io 1Oyhx0 1YDHN6 1f05J4 1pZSQG 25Y6zc 2Lx1gc
2MFvlF 2XLwUX 2jy7wd 2uvrFj 2yGqZh 2xV4Mv 8sHkD MaACN
clMP3 tLREX 19mxyT 2n8F0O 2QyodM 2BMbeC 2KQD2m 2WOKDw
21ZRWu 1hVvsE 4CDK9r 4ls9CH 2kTPAd FOnUl Hv9v1 JJUot
KQEPl LcBzt Mhqsl NRALN NCwLH LkbuH J4p63 Gsfr0
DDaRk B4gYk 9gmuC 8Lg6G 6j7Ou 4cFWe 2MuRq 7tkA
3TwGL 5HsDf 5lXZZ 5hwMh 5zzhZ 7E92j 8iMKf 912WZ
CF8md EF8Fz FYDqR GbD6B HwXkD Jr3Fz M1Wmj DKWxy
EQSKK FWayK GPrF0 GR5Ss FyQCq 62xQ4 7e0y8 9TDi2
BPqgK DQr9e FSeVR D3gXb BGTUl ByM9J IJ2MX FGQTZ
DKxcJ HbY78 L3A1Y J2QJW
917 900 17 8 4
1lSYjAXv28FaF 1Xg9NxQ0NN5U trZn92WRtDE ZJIXhNDLCapu 148TqtZcq9f VTaanTYDA5 59mZWzlr0P TPXtFYh4SbT
IBr3zyjfCzb 9zXN8XAESSHT UFe7gobFa 84fIVZCxS 5DnxEGKtD 7JiusognJ IgT3uXgGam 9Mm4wrNqew
1kNBZ9eTDK 7smweVb3RBC 5BetBJs0XfO 2PhlQCGc0MF8 5E3uFNNn 7H2dO4LA 6NgifEKy 4VXLhIuC
3GKmo85i 7EkSSWa2F 1s4lMof5l 1YJQc2jyK 28lVjm8xW 4WHSt6AOV3 2OaaEhE7C7 VrExHFIcV
1n2E4maHo27 1G9mlKMmZu5 Ti754de7Nib 1l4pucf 4j6jGpH 2Ibkt3l 1ssF9fn KwTEoF
2UjAJJU hLZDLvG 1x86vlpN 1YND3n1n 14vdiC5F nBCRedF 1PsDrdTPa LXfRRGAk
NjHP7Jkr WCb9Pb6H tvxFmwBry VUXN37JP6 7neyADSX8 KWHhU8WL0w FYpuTE0XV4 4Y1i5wr4b6e
oQMOx 44Wcl PAmnd 16D9fR 6WcmS9 A3LgA3 9QsJ85 OO6bne
lQwzqm JSMFti ITxcXE 1dhuuu XjTOsX 2OHZu9b OpBXa9o IETriX2
CLUP8AS 95pLuhG DDaSFHqJ 2wIYuyZl 4bPnKr7A 69t0nute 8gaiDorUL 5ECm88LdV
1W8Yeksyx 2t0eZ1Szdj 2NfXdf6ouv TeUCyPWPSr 1zACn 7n0XR 2rBkQ Blbwy
cNLE 7dtNQ 4U9DS 3f77s BUgiw 6K7vs 41hkK 9vxRw
yKZiw 1Tue5i 1MVZjE 3J9a2x 4iTLpb 1AjFPf 1fFG9h HxCNQ
5CXvpY LuvBhN 3UZpwHb 2P0wicD 1ZWrMC3 194ey0n 1MPkscCm FdJ4dNS
czsMmjp pW4OetJ wMf3bS4G bqqQrWE8 D04tNsyS H04UMR7pK FUfFxKlDA 1a6FkTMcYa
6Fd9 CGrH 1k7v IEqN Qlss 2nzN 9bGr 780Z
932T GMho mzk0 Cbxp 14wIf 4ThB ZXp3 JKzZ
GG5X 1BZAN pMS9 72TH VypT 4Olz1 6fla3 5rsgf
Bq3b8 9ripI 4lMvV gTA2 60io1 S370D 4HWX2g G8znB8
ATBvNw 6NoyCO 4I1ueo 4Ryrymt T08C6p 30eORVG 3wvKShu 3P655P5F
2Qgmbqz3 12WVusjT nRXKvBU3 pEsbYJSX YMlcwapW
24000 12000 12000 13 8
EsX1NoBv6X1n8 4mkhmxCbVHgaM 4IUd8sfPGS8I2 20HSvSsuX24IU 2895n7OB3mM78 2PG4Dsa3rpu0M 2MXmKOhNG1jVQ hooidyEsnV6s
gFeWtxTfUEay cVwp6jry6v74 d946L7zYKZ4w VUOwqjr2Ekry WcgJStALP9Oo FWK8L77PKSmy FwzTGa9AnAJa Gssli3T9tveA
GiuU2j1EKWys IYwuSWmViU56 LmUxWsLcChxM IGwUWCISsAB6 LssS4dpxURhm LFT2DsVfGqco 5pBBJ0tJCCpE 5lhnMnrEsH2M
5bUl4hWJardK 5dh1cjRaiMVW 5HB6yFj6NSS4 4biQCLR1jty2 5L6LB0naT4nQ 4aUIcJhzDY5c 3H1qceWO4SKG 4ippx388Rt1M
3F8jZqNuqAFc 3WTMA41VONQk 1dUsQGnjiDYM 1elEVKpqEEtO 1hTJsfHGuaqW 1gro8r3p8dPy 1mCab091QMD6 1vSwlvE6lZ74
1l6w0OMIP986 1vZbX0Qi2jg4 2DM3hyqsgUnE 2l29wvuVdevG 1tSygzgF57xM 2DTNiKCLWv9E 2kPEEYsyUG9U 29RBsuk7HT9S
2kw8fVVAw7Zo 2co2CX5baZB0 iys1QoPNgge j0U9xEaWZjQ ilqbclAD1Ti isnoRbPvW74 i9X254LMnXU geoKTheWiY8
iLg3OyUNwla gcYldnUvt5W dRN9xl16xDa X6oIH8KSZBa h0RkUas1DLY dNyX2XXoeh4 XAs6yxVtcLS LNNG8MUOffq
e94A9TFhiwE X3oRaSFiUdW LXl6gSEpHRs Yanzsi3oXtg LKfZu7UsCTO OSS0SeR4nHI 7QEllu7SjfC 7TCWKWGRuyI
7ZGEEUOvE3m 7XGBoCfQeUm 7izJQNzul8K 82hE3QtEqMe 7fPgLzAgvdO 82cX4rCwu8Y 8fh1dsBygrc 9sWTsXshZNU
7wBYf1c4tLC 8fLtYLlvghM 9rlc0icjiC6 C5R3PHtjysg G0bJxDqZKcM 8TlLBcsGLgw 9rA7dZIrdHQ C3Q4rlNIie2
G1VLuD0eV5K 9VySn9LGoS2 C2LDPufWB64 FugCumgKmTk BP0DsEPwBIY FuGYdsyKjJo EgeEEDqUx9a 5GdpyEfoN0i
5HrsAph5oLG 5IlZ2vB9z96 5IwSu0BHMDq 5J6Qvea6dqO 5I0NjhYMmWU 5JMXoSowVia 5Hnn1Sij6VA 5Dg0jSfvsba
53WKs1cb8ws 5IOSsUwmmA0 5DJCqCGdyrE 53Nj2f9Zj3k 4ikJuxpi4yQ 467EVHJOkFM 5EgGQCFiJZq 52vMwc5mgVU
4iaJ8nAzbFo 45sGowEZmx2 2zOKKc4xqYs 55sRK3GtKRQ 4iBOFIulCW4 46AQBmGM5z6 2zHK6BluzSu 4o9jY84KZXe
45uQX59pNOc 30xKMxhVNYw 4Hgo6LYpxTa 30m8CYOOQge 3O28jPgWxEC 9qANwfeUNi 9sQOpti9QC 9xopW5Wkv8
9u6p1iP7gm A5wYK2Xrz4 AQNOPq3VRm 9zl2pPYjSs AQwcXMerN0 BCFZm2NVZs Cot9uGjJS0 AFn8rGvsgy
BD5gQHVqKY CpBOcBWWNW G0FgKYN00U Ls408F05nO AsFtWMpG86 CpC71UfY3u FzW1yspVJY LrTjHGdRCq
WBDezrBo1M nkzPdRRSic CCTCYHEbdI Fwho4Agw5E LmV58XeuNI W6hicNP2kA nXdxcPnqok EnlItPeQ6C
LditmtZOFO Vr99HMN5SU nPjCln3Qt4 JZ3hduXkOS VXVbKcFvRc mfvnxKB0qK RmOMTn0Xoe m98f72twmy
fCqtwbSlSm Utk9H7MUV4 V2DEZAdmWW VBJqmGMn1O VATpDxUX9q VJtsarBvhE VS9Dp49gms VI0J682wtK
VQeRRXt65u VWkaIUXi8U VVvE6zzbmI VO3aZ2uJac VTnwRlOBOo VUSDxRxIja VIb810o63i UlBTh1Tugq
VREOIjV5ho VQHxwvoSps VFvKAkG0Ea Uk43VmAWda Teb59IbmnK ReVZgqCTtG VOyKSft7le VAw3n2CVBk
Ugbi2Q1Csi TcuwpUsRGc RerbGvUdm8 OFgmeDj4Eq VCzQDKTdJC UbVxUeFwWy TZRSQRsXwk RcxGnKNEeG
OHpw9fjWc2 UkUQR0fX64 TVVRaNT5F6 RbTSe3WT8S OGL5KMV0Gi TrLwzFjhqy RaOh49VEZY OLlZEvoaRK
SJd8JEegdQ OOoeJDQLzI PplCAbv9t6 1CDQRZ8RjN 1Cacjsc2El 1D1qxET1ht 1CymcAxBgF 1DTI1fA3gl
1DvLJKEk9H 1DKujpPJzl 1Dn0uDI24R 1E5VYPCABf 1DmvZQbvM1 1DbJDosQL9 1DohcdtUkb 1De8YAKfUt
1CLJQDr4rx 190tM8w9CT 1DeOaqAKCX 1DGVzoxKVp 1C5YzapIb7 18uZtMAd1p 12LP32h17T qOyPtUfEv
1DFt6WUgtN 1BeGricS85 18b8l7MZB3 12D2iX5Zr3 qP6a8jtyf WFit5nbQX Gmb3QmQ6 1C1TmWUk1B
18BrcrmtbB 11vekJ8KSz qLJZCG0u5 WQO5p7GHj IgL9AQ9y 19KKALPHxt 11hyeO3Q1d qG9MLAadb
WbMYKnQJv ZNhXirwP 14E0LoL1kp qTjQ9KOOR X1p275kLh 11tCqY7dR vOJab67mx Y4u6MUojT
2njqYU0en h6Ua3baXZ 54RuDOjx3 LNMpoobcn 1WZ0CAQbOC 1X0j7i0vP0 1XVmTMiNoS 1XQrdM8Rqa
1XzIawgKzy 1YW6Tpy23g 1XpEjRzRCU 1YQjhRDbHO 1Z0BG1AHjG 1ZVdJmJxYc 1YBgB8fUI4 1YpRSkFAt8
1ZQD1CjJVq 1ZunZXaPkY 1aFX4OKo8Q 1YVq5jJvBI 1ZAMkkhVXO 1ZkDdbKz8w 1aAO1LEsuk 1aLHLcT16e
1a9K888byu 1YmyGVS53M 1ZPk7rCfbM 1ZvAAVq2d8 1aBYCm6nIk 1a4gT3Mk6A 1ZPpieolui 1XyUSnIr30
1YzlpTJ0Ry 1ZWnCjVQkg 1ZsVbYZRCc 1ZrQip8o78 1ZHfilQ3Pc 1Xtr2A1OsY 1VP1EUnkYY 1Z68RjEcUU
1ZRIHCAcMm 1ZVduRYPhM 1Z2S6rugns 1Xl8ZVCtLa 1VHzCydUg0 1Z2vHAYXCk 1Z3ABI3PdC 1YfDWqk7f2
1XUzj5RlBK 1VDO7qB8W8 1YlidBdR92 1YE8ReYOxy 1X8xOQNcR8 1UvUOWEu1w 1YAdfomkSE 1WnCtKP8yC
1UiFLvo4f4 1X8Vr2k9vc 1UUk2pYPLG 1VYc8BAsk6
80000 40000 40000 12 9
AaLyT7Q8LIZc 5aXpkDc1cBuV 5aaBYjiY1Tfx 2vDjqDpfprZa 2vIngnV9TGye 2v2PUYhFeMIm 2veLEH35adDM 1OjInjNWbKMp
1OmDgojBWWVB 1OlGMHU2oOip 1OqfTWc2hLyn 1OluJtiMSgfT 1OwYnjeioykf e4PQWVIhlDi e6jMT6rpImi e8BhkX3fqGQ
e8Va6BQX9EK e98gYC6jAaU eBs5IxNu62k e9o6DYEg2f8 e74nNk0pvKs eDEGSVvEdni GlATCJ6rONv GmNDUFZ0ToR
GnMW88uTjmj GnB2e3BMQj7 Gnx9H2rYu49 GogXaGKOLbX Gnc7r0d4h2X GnpuZ55l1b9 Goi3OUEckP1 Go3VcJQ1t2h
Gn44j4orHrN GpAllX6d2ZJ 6bCEKjGTzfu 6bt9POqwSC0 6cUJo5XHxJa 6cMaFFx38IK 6csQV2GSPoU 6dDw9BKgDGg
6cdsCBLGVI6 6d2N49UsqBw 6dLZPVXhoKM 6dCvaciS1Zm 6cmPy8N90US 6czGZxN7DQW 6dUe3xybgTA 6crbo1hHNaW
6cW0TQfOjNQ 6dGrLvUy2nm 2I2MKfTFVoj 2IKqhJCJmvH 2IbMre8OXzV 2IY0Xns2G43 2ImesZxRBV9 2IwNADOb6P3
2IgJQhUQcZH 2It01Bebnll 2J1FErFz031 2J3ETW73kRd 2IkLXksQQcd 2IukkWNKOCV 2J39fNzjJpd 2J2QPDc63Sp
2IksOf77FFX 2IqlWto1enZ 2J2J9rQGn6P 2IkWDm1YPB1 2Ied2tOSomj 2Iqhc5D1rRH itbNd3q3rq j1e9NSxKHa
j8pK4seKtG j7a16TnGNk jDzgtEdO6E jITKzQ7yB2 jBcf9CDLEk jHKvzVBHbO jLBkJH9RNe jND9M19JzK
jDxWtZ3KG0 jJ0I55oxAi jMP4DsARwM jNmwC8jweq jOpfEbpMBs jEm1dsK21k jJ0uLCdxoI jMEb04ImFI
jLzYpx9nc8 jEO4QASJyA jHHhl1nk98 jLqBAVWPEG jDUMq0vUD4 jCVsbx865Y jEgX2CqY8U BnWsU0IIN1
Bq8Kh3Lx6d BsUNdC0HnR Bs6Y6QLglb BuEodtXyfn BvmaMTtRDp BtVV33E8pp BvRJYIQKrj BwnV2rBhPj
BxdO9HJ3Ov BuOPArSKrf Bw8icNR3Wf BxKcSQ4F9p By0MNYBTMn ByJ0wvljeP BuoCBZN9Sx BwNCS2aqIl
BxQMZTvWjN Bxruxh3t0L By718reTJL Buo5on2URv BwAP3Y0mQH BxBqgEwXeP BxH0PUbx3h BuSZ2TQRnh
BvSXlNnWtb BwnzfxPjJV Btxq2tZmxD BtxqMN9IED Btyl227V3n 2fBcRK6Oko 2fzK0DRRy2 2ghganccJo
2gbWNlyhv6 2hFVLxX8bA 2hjVu2Ss5q 2h3fKh9Nuo 2hdw4YAv3y 2i4bR2Z2ec 2iMhTn1XHS 2hMtNCOXro
2htuVghs6K 2iHbSIbhd4 2iX0VxNKd2 2if7C4ilrq 2hY8NqdXcg 2i2DJ85Ko6 2iNEnURfZw 2iZz9hMk7q
2ig8baCupE 2ibz7b4nVS 2hcCbeY6Hs 2i3VVk0XI4 2iMMeviBNi 2iWJMUohhq 2ieGJt9Qx4 2hZt2V7HUM
2hy9fhoAXu 2iFvmzudoC 2iJ8NUS99O 2hSI5fJWH4 2hlwVnvh6W 2i8dv01Uuc 2hHghCu4N0 2hNsgS6fpE
2hDGvngVuK QBE6ytMjV QKpAWURpT QTRdvLlMN QSJACOcHt Qa8N6d17h Qg8MEtNNL QXwbyKHH9
Qf6P0FbX1 QkV6wHURv QoKfZfEov Qbx6WNvCj QiWqHGMGD QnOPdp8Dh QqkAvn5IR Qsj8lYieB
QeVdRD8h1 QkZ20Sc7b QowaTKaKx Qrr658wWB QtSCb9i3Z QthnHt0Vd QflIw5dgP QlKuYVH4z
QpH9kNGV1 QrmKddxar QtAiBsEhT Qt0W7RKeD Qfq3AUzJ5 Qkx9qjrDj QoVAHJKSJ QqU8QRGRj
QryAIWMUd Qerd2YHn7 QjVAJXMg3 QmroJNt2v QnqdN4LqH QczPcaDr3 QgutXKzW3 Qkyl97jmf
QaZ1zJtgr QcUy0xBRJ QYvXYc54D 332cgzkMa 34gMauw34 365tgQEVU 35xJiNRQu 37CioApgw
38BWUoNni 36vN7rh96 3839zc9uE 38vW4doEu 39a6LScyS 37daKnGFC 38fKeBznw 39SN3w9aM
3A2N7NzI6 3AQhJV2qM 388IBlkIc 39506baZA 39nVGdj2S 3AJXUl86y 3AeRR0UwI 3ApCtDikM
38RIYYav8 39Jcw7Vg6 39y8BsHHM 3AQdGwFhg 3AiXGZS8G 3AqlsRuYk 3Awx1qa6A 38a1DCCdE
39OQ48Frm 39zL1Zlzs 3AOZsiMxw 3AdmEqclA 3AdGBfFXA 38ZZmBVHk 39KKG4PMW 39s62WIMc
3AEMXS9Fy 3AXht37IS 38QxkimE2 39838veGQ 39dB1RZHc 39qNV2XBk 38BHoXru6 38oEB8vrY
39Nilq4fI 37pv4WCsS 38HA8JNzq 37Wvear66
10000 7000 3000 11 7
CcPtqSQ0535fsfvi 1SqbmckC7nodYmdW 2hsaIBJppu0u8lD6 1kUKBYzGhebv4cL7 A70B9XTeqW5ONAa InWSc6uQNLZT0Gs YZU6qSmyPrdm8oS C0DMgBXu1zTH90P
MAeb4AyWSx2VQ01 ER6ICgrYLca3c6s 14UKtGp7kawMWww 20KR5aVCGgUZGFU 3i8M1yfUoO4gSPG 6n671SKwJVCnOxe 1GhAkFvbUi43sPP 2LkFyvF9df2hQwP
4Jrc4vfs1KIZaWp 1Ue3VzIJHtKxMNk 2n0Gl8rv4qyIB4A 1tErLJoowt3ZsX1 6g7ityaW11afYG CXZsIeqrU19n9i NLtDsioPX2hzW6 h1rwCyqlP9gHG8
1GJSAsN1Cuki9fk 7qqlvKpnZ2EkQJ EdVAIzQxW8HX6Z R0HA4kSD8AzuBl nNU09Cql2fCW4N 9CSuKiF3HhAlao H2MV8VuAWGYXVw VcvOnbcPZvhY98
AwOIoLrSy57t23 LDqqk16rnTEqYV FqRkSKWsr7jNI8 dCDvnYLQhM6eu 1Be1oLXH07PxUW 2Dck4IsXwkwu46 474i0yRWYOcHtG 7XgU0nacD8vIgM
DeHWp5WcMHIvAG jH9rnbRNuR8BL 1N4BXu5a1t2fad 2Y4o2bWhakMJBN 4gVijipy8mKADt 8WShoBV4Y9bDzp rEB85ZScNbr16 1ad5RVY0uBBfLw
2vsFD5qZ4cT8EG 5PcPaXmR3YLJnI zPY1OiGm4qzDx 1rnGSH3E4W4Zr5 3ay83bMK0cjAub 1Gt35MFeYs4J2w 2edzD4LsRptkSo 2GwGxotwle5Okt
3TJn9ZbW0YCMI 6Um6VQHLs4FjS C8KNFVuZTxoDS MYNskHolFGKOU faOVHuht4aaGU 1Dq1sM62yAT04o 2CNRzolX2QOCdm 3s8z6fhCz3s4N
7KS9j5f4Th9Zv DjLdLNTc05K4R PQvuSdSWgeYZH kYb2C8PK3ZvtF 1MFGD4gqaB24aH 4Z3q4fDA5Zy6w 8W2l2BkwrAGPm FjrMJDeCXIloQ
SuNA3VflYDrIS r2H8DPzEXGQ0k 5EhyRPrf6XvZN 9jO6fPAAWLWh9 IFXNUznuG7SmX YsemtSVtMjoSn 6B3tEFidsH7em CIHd2XTIyFTcc
PRuaoUjOWvQkE 9UeNh0hsKEseB LYnp6BI1xTyBR Kc4G5Be9yzPPk HgKQyWT94j54 WiyuinygGUbO ykwbszprr0Sq 1oj3xO0WURanK
3MFeLuh5DnwSk 69kXuQAZMkILc BA0Xgc3JOJT8C Jvw669oObpvv6 IbKlwUo6yPYJ ZM3sIPTHyEYl 14g7tOX61Tnz5 20VfwAQoDdRrt
3hqCnHDah26Hn 6l1FYkkBRaLZf CA7fcBwqjVknT LmBsa8DzNY9W f2CHrfeJFFze 1EQlUe38BwJoe 2GuzdDukoif3w 49sXiFUYG6iHm
7aRNOtCYDTAgO PCNrSBGPEH2l ki5gyyRy1GGl 1OXMdOJleZQFp 2bT84u5ZdDb5T 4wJ2rmGhKRtM7 SQPy29ZE5FO4 sSlGDkvHJVsk
1jZBC38ZWE3LA 3Ycou0o1LLhey bi6WeUEemIh7 1JueE9gjoMGsZ 2yWPacDjuBtWz 1B6DadMV0ebJk 2oqa7oWOj0b98 2o0mf1ahHU0Jp
1JxEgcOflvAU 2P2zHPh7EvgA 4PDR7v6WHFRY 86totTVVpP0w Evt1gdfp9UUG ROVh8azcoBzI nsvjYBeeJysE 1Rp2bHDMrJhMY
2ZDAcCCgz9LS4 1H9IYNtcXCRd 2QHinWic3uBj 4aHVdrikKjS7 8bzJ7s93Glfr G1TY9ERu2BAN TTAN5GnOLpGD rUxSUmfjduUz
1Xkbrh93O7wmR 1SHgS8n9HXju 2lzhMPJhA8wQ 5DkrRDArIggu 9iEGnYyh14G2 Hs7H14KAP5cI WbE0jnHJsUne x9c2QNKwGAYO
1hpNjaca7SgJ 3BQ7Beyewq3T 5tev5jY6LFyF AttwmVRcCDpp KFXk2oxa9cNP c8PvnNnC3bOB 1u7dyVpn5mMW 3ZK5d5Hd9gKe
6o3oneyTaZLy DLKZtvJ1WHAy R5odFuh0ERO4 2Fr3kbIALaZJ 4eS7DzJJRnZl A0HkXu0pRRpR MIrXOuPOGFO3 3k2Zubq1RZ4K
8motXalXwVHK KrMpDv7X1thU 8XzqjRGeYiG1 Ka4AuseNDR5n K4WslHNK9T18 5NKu5yqum40 9Y4SXtGy7pa HAEUHqSjJ8K
V7nA1rjJBAe ujCU2v7OLlS 1fVt8dIKHZpg 32Lj2IkAZ7rG 5UMNeTuLfq94 9o9n9JnYQSkq HEmFNQSrpE8s 4djrEmcT4kn
8jSYjVIj3yT GSo6eT9YrNJ Uxm2EoDkTxn vsZd9xoNCQl 1jE4dAtCeJdv 3AOnuXzqu5c3 5iwPnWYOEWU9 ABcPoWvsJRLj
50RrU4P3fSa 9cjz5iSUoYm IJCV44I5AgE YQduH6tG9LE 11yRRG7cnbq6 1tWmPSOlr3lk 3RmTKlnXD4O2 6E2cp746Tdbm
5tuwvdmyic5 B8yGeGYGscx KoOkgb76smf cYhLpImEXrJ 19BfVGZb4fhF 27lsD0cAv1ZX 3ySIlW0rPN01 6fldqACDh4U
CPs9XYnks6c NF3lGRtPNIM i9ncMkYlHTU 1NvW0m0jMFTe 2mZRPFAQlnOw 7OScfPfDvGn EZBkeHTRfcT Tmlv8RwiQ1b
11JaUsKADBTr 2FKDTlVlULDp AN3pY8WNrNG NUHGB66bZHE sTopg56hT6u 23vG7KoRxmuw LXWHoXMDJhP q49TKav20HJ
20SBf54UybER p1UDY55f432 1wByYN5TC51i 1n3mEAgvGfHf HiBAadA4fK UZfAdUdHCM rYDk6gF59y 1WyroRHROkc
2k5u9MqZ90c 4wT6WkKaZ28 8vNUWD5mHKW G5H42fg6im0 Snz673QOacu p0yveCmDwCE 1QlxZbiu9Isc DLi31KQ3N9
Oe1Ga5mteT jtcONiay5H 1NmaP7qRDGx 2aB8fkDUNtv 4ne1vFzihaR 8qbI3BZg2JN G891tysOwFJ T0hnYqPpqK1
pJaT6h8nzNB D6nOY4QwQG PH8ogaqsnO mQRYdLuiZ6 1TwDnBEqGci 2mfjmtmYTUI 5AYss7pHxSG 9UEYYB53sl4
HDmRgE6YaoY UyCvr4AygrK FCKr88ytSR T7W9YI8FbN t6ua0rlY15 1f9Z0ZuRGzR 35QZNNs71pd 5hVkSsAv69l
AWv49Fk0xsx JZzmYltslX3 HZrFaJX9mq WtxkgWGZrq zPepX3aPZa 1r4rEUxYYzQ 3W8kTt1YFQw 6nhJcMQ1GW4
DVBs3loya5I J86MFHwVbJ aYKBfGpCyR 19hgOYETMZd 2LIvapjhDcj 4ukKT8WSevl AdmnfVzoNrx NCrvfKV7ik
o6if4iqFHk 1no571rWe0M 47EmiFLSVGu 9W9G01cgwSU fetW56toQL 1bkByfNOc17 3pn8plQNePX 93sCGoGJzTL
1Xd0vL4JKok 3gCc2OxMweS 8biIsmZNx2m 3Rv4Z9uGBXT 7rRA877RhwL 6lvY85tTPiU c32SVUnOS 11gr6bNpAg
1k9iPiUK3Q 30LvGhRwxA 5FK6QMbkNo 9Fw1cbAoeK GRmd0z8XNA TJxQkToEIK qE0oSsbB0k 1UW2OEFxNgc
2c7SZ4MIUVA 4Uoe3MvumZ2 OpineEENj iErzrV6iz 1IEwUvA9IL 2NI6sH6zYv 4O58VE3mHP 87Efy3ps4B
Extmuy8bi5 RPLjjAglNh ngxVaH2aDj 1QtxoePNj21 2WH4ZKYwSXb KqJBEGrxS dxSK2wKqm 1EZXNYfUWa
2M5ypXJCFG 4SgA5esUbW 8N09Za3SPY FX2zz3yEzE SUhdT6CRp8 pfxjZ0EB5m 1Ug09m3JqRQ N5dylyB8N
idOjEibAL 1NWP2cmd6L 2cDfsbgH45 4ufQinCTlL 99MrhiKKax GwIOrYHaSH VHyKzSkDW7 vw7QPmWPG1
Ql4Ry7gcQ ouRBrNmrU 1Y4PvBL8A0 2uayGOe5fg 5TyaJe9kDy AOr9n5r4DQ K0DrnvxDue dFJOsYwlqE
To2AQ7O6T uLiz4AtKn 1jzvcQRTLD 3PKe2oREvH 6qK8isEo2H E84QQiqpkF TxcocOfWtZ X0agXt8RU
15up2WlLQY 2KVWbNkOAA 56E5PTHLHE BO6v7wnEIe Pkdl8ZDysE nTJnCteeN 1rWDoZPIWv 4MfExESLQf
ACNzIT6kHT NfZCoi0kz7 1gQD0qKrRE 41yevDVoBm 9TAZsrObma LrlxSLDlWk 3js8keIJCl 8dgsHa1x33
JXlFyI70cZ 7YE7GN66nU GbDZ2kcQNU DDSZO1InaH
35000 25000 10000 9 8
CSqUdQTcxXhq 1c27vDliEZfq 33DlbRZm4Azu 17Yl4wrIpuln D0dw73q1Jlc NPN3AJ4UfhG i0e17PnRcaI 65u5ZgytzR9
F9NgbQIaWSf Aqu5zxmt0be 1fokAIiT43E 2tEMiyltjVw 59tXfR9Z71q 9d9jjeoqR9Y R4ZVK8Cjyz 1BsMWaFBZBz
34ANPPueQqp v9PpsTcvqq 2DksME3xE9e 1f2A8Ku5eKd CUCrGHbJBo LQ56JYgcLk axIwDctAoc 13VqpX1VTUi
1xMWp7YRrcM 1cz7nj8VZZ 4iqKEeQC9n DFxFVHKLWL ZKCrbRA95r 3T0kBqMhA6 9vQRDrvNuw PQaMf9AckC
9j4UWj3P2X KYuVnMAuIb BpWejPIdpc 1BLcilIo1I 2EIQMIEa78 3wrGySnDMY 6sqJo8plgI CBSYS9oiUE
MQvXZddwvc DqfP3U0Nd LWSGaeATV oU7T9nymt 2CMLJO8Vy1 5xYA7z7Gq1 4niPpKVyB LJUzPd5Pe
1PHWEt3krU 43xUemZJM2 z69EpPO3D 1nz3xd6jfP 3is7SKk3V7 krbd1o7sa 23GxBSR0di 1bD2DMFqtn
24lTWnRUy 95WT5RsM6 KMdjwX3dA cgolGJh10 17QAq9qWsE 1zkXQ5MDHc 3f97HVoU6c 4aH5tWUyL
4WyVdFVrF 5LApzg6PP 94DMg3tkX L76aqzpr9 tlUZnUIc9 4vlQzjPJV 3z0l69liZ hnFvN9XR
8PPEP2xXc WdgocAJN2 7B2mN1Flz AsnIQtZjH Ig6JTB2M1 atfWgmdtl 1nopCpF8U 6BDPcTCCA
IMPJl1asI 64smrECsz GZFdFco9T BRMhoK5cw 1ZegjQYkD 10ctlCc9J 2Fw4o5R1 1ZKucTvFO
4C225HQ0m 8YAMGKYY0 G6en3CcD0 UEn89ar0w 1WY1jq6Yx 1YhIPraLH 1aWJO6ONl 1hJD5ZjK5
28NiqnOWD 3ZyRqRYS3 7uyVwtpKf 1L4T6sfsh 1S967HGjF 1SqpE6QX7 1DBOE8BUD GQN5txI7
2aVgnQsak 13LxlfFfb 1OTxabT23 1vafPGls9 2wipV5OqV 5H9exLAjF 7eNciTmN 2wZetCXV
OEfriJLi 1nrRII6PE GQj6jefb qyEBEdg9 2ILlFHRlJ i3t2PTre 1lP9Anf1k mHCruLaz
OIObB50L N0jkBEB9 JXWG68Vv Cp6bRfBb 1GdNYZ67 HiiYQSXM mhKNifnC 1ceIsAVsI
38UEy1bMK H77WBdhD IdthZ98D JnYwoLOH KdVNOn8D LZlWQwnl NzUKKddV VstZzXo1
uyh9E3BH C7QZX83L EXkwXWFh Gp1PlbrJ Iab8aO3t Ixr5a6OZ FU3qyP1r mjaBRbh
6KdAIX5f 8zk8KtK9 CHfByOrP GglJQVy5 NkWOTzUR cQMK6ebn HkPgiOi aj0iFJV
1B4xlCKL BTgtDh7 68Kw9mc0 1b1nNuPy WJbmxSS 2vKSbytJ Ba8cPhnN 3MygUMts
6p5pwI5K ECZx3kdk 1jY56drR 5c4dUUvn 1O04sBQi 61hHKUZ9 6gTTxqPt 7HvSId0L
7mmEJdcL 85yMvzIt 86BPyFgn 7cQjjO1r 6NOUd4Th 3sAweZqL 13wMwDyy 3aFsvIaX
4Aa2Amfj 4nW1hx2B 5SnCRWYl 6AMGOQb5 6vSPratv 7olzrMNr 94T1KEQl BOYKXx6f
23OKDysT 2VPYXQP9 31tqFb43 3caMLx6l 4GXez1Hb 4vCuovk5 5SlhlRwp 5TWCnxid
ynJsLVj 1FUQdgmn 1bJZzQ2J 2336zl97 2cDGpiHj 3NihaFon 4cjlW0GT K6iAV5r
Np7sdrl UKCmTtl d6IlxID l0hvvA3 fWvNvCd BMazoS1 8yr1z1b 9eJUdHJ
Hdg4nxp hZqreNJ CzLBuNl 5whTenF 8hvvkIG bNVMBQU NVKNp6D UyMmAJn
lNeab9B Fqnd4MX 8oRXdoF CMNh6KP
122000 90000 32000 7 9
1vfVljsgdPl WoNwW3bIFx hUGPLWaXwP 3nVlzljAEv 4jz4vtVEg5 6UuKP93azD 8rByD2suwv 2elwmWPiT
6y9n35KmR 5vAKr2wJq 1he39sAQSn 2DONcHFUGn 2spyYEboQl 3kcfDwxzLV KdS2BXSLh QBKviEvtX
XUczFPvIX 5Ztc1F1c5 6zg5fIyYj 19lmC44N1 6sOCojTHh 9mpGcAzHj DponJ5V4N JPMps12EL
QxdNCFwZD lzxo0PQS qRH3tdhO sUr7btEe niNbKAyC bYsE6uVq jbsaLiSw vZa5FISW
HL7JeKWQ JXU0Itv8 7WT7VP0I 4rvWJB0g9 6C4C8ByZd 7t6QpLH3H A3X5hv9Jb CpVB5zN4p
GMhblV5ex 1ID9mcdp3 1dZypRTz7 24XvLlTRH 2cfYCHV0h 3KKGGEMyl L7nxqEcD RPNxWzmV
ZTy3t03z jTqZ6UGl 3YSJMPbX 4mBem8Eh 6onrlqGF 6aDjLAj MbP35jO uEdK61p
OokWPEM zl567uD 3Ja8nDtJ 6weqZxZZ COjvr7zb KKaU0SUf VVlWiDor 4151nAVk
4p6LY09O 5jWlOHkA 6k02hIzA 7pGVB4nk 8tuCF0Zo 1trnfyl2 2NcqM0EQ 2y6AKg8s
3gZIxgjo 4bAtsrJg aAVqfUq lAzqtyw 107EBagC 1HfIWqiI 4K0qXc8 3x0TAZI
70TtfIQ 4MHqdVK 2BoKho7 KIIUBQ4 8i7vYLYV AvXL5Dgj Di725Xij HDLiESu7
LdCxHf0j RCdCWiQf YE4Fzj5P h3a6O2sL 2bpDhXuD 3Iqe8EQd 4B0lxSEd 5HK4T9CX
6fbTRoR1 8Qgj2JOj AerdBiCD g6eU7C1 sRS4xGT 18IWdyrV 1SgHFRXJ 1stNZFyN
2QP1vcK7 7K2eIVb 9kvnrXp D7ildKz HiaUSWF O6PsGsD 24q9iE JqLF9O
R5kfXa R3zDuQ FTCF0t bEDOUY 1NV3E4C 2GxXSHb 1Li4sM1 4dFhGsP
1400 940 460 11 6
3UuqRgJ4g51miubGHPoW9 9cpGLn2B3IRENoWK1s4 MIo2vvpJbsAHKlNtsTNh kFyNlpVpq4Syrqc4SHb2 QIDAgU3tRsgfCttdmt 7DgITHMG7QshE2lV1FU 2c4vROS3eGV95PKnkVIh FEu4w2TbWhmJAez3XQR
5g9KI8Vm9WkS5cA3H68W CHfoNW6GEd5ThRLvUzgv 1GM3dU0W6tE7TjsFEw 6ODbF1IYk67VghQT2m JPgUOozuytC8BLUknG FzxivyQLJP62GE2qkKh 7AJYyMp2VCiWSZcvGh LyTCCMFfbTXVd8Zs9J
Xclpr8bVABNGxicXsR2 WOajyotUPfuTTKuphu 17pFvy2LbhMcRATRLRZb 2Km1lpc4J5Lo2C5Mu0je 8trlkKvRit3kdmN5C D9gF0psIIHluJCK3a VjUNm6njDs8KV9wX1 3jYnoMcUXJ3Sb51H84
1XCCfJpqrVpHk8DURPl 4y7lyCjKsxhggI9Dq 1bFik8qaXGiGg7F8DG 95QMXUY8sr7tAIgqnr 3JYejtSwRTI2aNeaGAc 2ckrL94uk98Y2FUhuB MyxcFNd5CdQGQJ2kKa 7ClXGyijfc5sfktXhKh
qtixVjxqPrDIjfhcHb FnmLlG1awhL4PpNj3q4 YhDY3k0994DnZ5ZfSrX WicXUftvA05jeKkI IDfOPEFgmnpFTe6q yLoBMjHWPTjUeoAv gZg78o0E5oXClz8s JLRQpQQXXv3DElHF8
8DyWc79FeLxDZfQqzZ 19UkA6Xp29EOFcjdC 2fSKrvkEpx6IUMLVa 49yh1QgoGXEk1dXn5 bPbGx7PKABdQZp3aL HjEva10oQfvx1OxVTs 155z5KUU0gxklQmNh FbstnBaPjyyn3T4iu
12GzKN3cq10vt04OQC c0Yj1Cw4SzasiXvtDT UiE1KzvVQU4O5oVbp 1PZa3QlUmfjoHaZUpb 1IjNhmTLYRZnnqQ5BBC 1hSXHkUBIE38kIJ90I 2jFYz07AsKUqZzNriip 5ft5CT05bM7y3NH5LEO
1RppjWPKhAcJDXdI 6gvw6uDG4UrLViw 1kDKux740Z0i9uot 2s700lyOHMZXv31u 6gj5XJqST64W3CrD 1se0dvWRpk2NU3Eo4 dnE6lULVuNaLcMAKp 4OtqmGrprNtItCFA
3TFZABiSFjjDALyO Ae4d4UKASJyDBMPT Lrdl0r29DZT0BGku 49LWRLhDmVNBCMSHj 1OsaM4eOxkYJwhOqQs 7nkPqKHXG4eFbXXQ U1n5Bq40fCt85iko 1CUXlgmz3uE5xTPeF
9UBPpUH5G12uOC1sQ 33n1bDJRrrO55nspAX SdvTRcnfbbxfw6FX 3jyuzXOeHInajUR2g Mn3CEnok1nnAhQVHL 6hm899gkZcy5Hc4mxi 8GQvRaVSreWxd2781 uwAiMjoZmBe7BvGjk
EmUEpH2wwUIJyXHnGl 2DG9HxL9OWI0g9UGbN WsOAi2OKYwSSGgmCDQ 1BUA4U1YycKHK9Ai0Wx 38V4MsCIJdXRZoq l33yKjGhsLwiUJ 2STR6NGgUYFcWAb 5rsGEPEgxsD5AHI
75XcB0Xe73aVwCD IWEw4X3hFAJpSTf 9LouT3ayyoXnLIre 2iz9oP8hq6oNiY5dB BHAzqZAJ7QSO5FW 25CepAyZwfd0sew IMd47kjI91wJ3Ah V7mY2VJMOLQF65k
GiLoDDaRTC4o8A6 JvYJ3mU3yDDqxyvd 60yLaLrV8yLpcwjFW VyzfvYqScXBhg50 dkUGK5PwETLJPn2 1puPNgxKK56CfC2f uVB7datr89k9J1E fMuFlJ9YmVGcDAFo
DExkpE4T1kAfbSfbp UIbTGGIxPaeEWeC 5KmlZx3Is3jry9jS 74w5oZQ4c55movYr 1JYxVnqi9vcM2vgSF T1Mdn4yXh3HpnnQgq 80YXBm6kVImChM2F Sw3PmyqIZtwaFPE2
2LfYbqNhQsPs6E35e 11AHVnpbBj5trXd217 1E1p8qDl7VS5VJbtp 3TM63H4iJ4obw9JDx 2BxXYEZhCRcZk327Zo 3sSqSIM2P5WfemQFc 4e6QjpKRlyrp3Cindh 9hImxVm1dFiKgxaN9u
5RzLjRtCGQKqC6 2VY3a4zIl3e58R 1o7fS3CK4fN4YR 8bExiMrQw3BC1U D6oWsYtZ4jU1C7 EnFExujw3QRvvY 27oklT58ktYgHlX e7NMSUK1RPGBEiE
9kSXGKIkpjWVZYRF Li8u7W2SSkXU7E 4SH9kKryL5AS3B LOv8KLMJRI3GeV oaqCkScnWQJmdQ 15k7uytHu7d4Zo9 50O9dp9MNjobihy 1Q0FRwjeWVtDspAP
LpxMF9THu3reau3k 1EWgQk2zxLRJuqK P3BUQX444k0LL6 2YpEa17qSeDPvwj 4X1slh6Vq4iHeqa DJqyNOnrkE8wEWb 37yt5kXpL1acGa9A mopGDtxzIlZNPQ0V
3B4EXrkON18USyI 5tz9tD6vmnfwYZC GFQuoMNDpoAIZmz e2VUClmZQMbcRnS 705va2KO8Gb9qPnP 1kzKj8kBjOzL62mOq UgJYm14Ix2IuDF lwQwOCa5uXaaQmm
235WIN2bFBbvdmhx G8YyXzl9qGuGFjka 3vJrbV4AZTvA2yiOF 1PVk5JzpaHB7GFSz 6GGUJhe95kNpKmNE clH0N4SajAUwpmyh 8mZzfo6dQD1HHE95c FzPVyGFF3QqyNxF9
1Yaydw7ULaZAJtSoU Jm7ohSgbvXVv69dNB 3rfiOuB2Pwaicq4Wj ivmOk7kJmV2nLLupa 1erTDKDVE9ihvm20BN 7yDLYGmTlrAuG 3rGQJbcslJQbV 1D9uuf6wcvgeK
9PIWShf8NMG0w MlGlGLfKnIlAB YpF66gzhDE2u2 8KXQ12zMQKYtl 9hzo9VMYLsgyzT 2JrS2a4EIrQCpZm RuL1gcP5KEgr9NB WBvQzlqnCRuL6
Dvp1oWo8fNopp DtuvrEhPPTVY5 19QAuoHA3cv6x0 2Anw2Lb91gdYfF 1u3l5HfLCnOH52 JGjQJXTVqZ3zgG 5Biaf7BwcyIEzWJ 11u7y0lCwEv4i8rk
22ToP6KXQGrWMi H1iOezXSwxcy1 2pTqupSBRcyzDN 7aoEdI1rxKbNfm A71fedriP4rI7P XOpTyhZmdyVjj7 BToja2R8cqTuQmk 2LvhS01TyPjT9F4B
6uGsgFnTRzwIuS 4MBCh0q9tm7G6E MoKQLwJE34xsGN g22MZEjWnVk3NQ bz1h8ERfQCPuBA OwdzRr0XGPtsmAH 5M3j3ku3MHFCRDDa DqdL71kM05D3iO
tS84BvwXnRzHEg 2OBUyuFA1ZLKQgv j2ap30ShAoO8cO qWZufyegGINXTB2 C7rdZOnCDedlzFIN utW8DckyQ7y3ev 7AsIjSUzGWW5wCs 8ICKJsmysBW6iFB
1gdmhJ3uYEhcIUfB RG5nMbhR0KML81Gg FvqmLR1giMe1j6f aiIqxn0Cd8aLABw 32fWV7zxrjRll7xE yc4D13FVNTqBOYLr 1rEyjxKuCCQSR2sr 4V13PWRUlPnrwwTn
28eSljavd04iaPS7Q 434xd8FnBPhZivKy 4ZzBQ0FiegKrFjHx3 9YHitTG9eAPqBLceu B2Ootpds4QdC 1q4JryRSnYrb 59VqYWKq5mk8 4XDWAaP5S0nu
KbxoPdH1888v aPSmsgH06Ob6 RD3h7qsWE9fN 1GCIHYBYh2KMw UGuNVS9aauAcb 5rlowIz0R1QDMS uaPR22ECi5uHWX ckiJnCB4ySXk
EfOA1Bui4GGr 6sKoWVMsF40K qxAQWixDoHCw 26wdvpkEt2dAr 2Zr96dgCYsr3m 3p770lPIfbUjn 134EBoq6myivSC DOaNKjDmk8o2d5
292MVPMa1UktakI 2PEyDOIhkC5aW u8GCROGeqbS9 1GspAeKlohXT5 6YsoCF36PGom2 BCa0f5PRk62n1 FC1bpN3wj7ykU 2J0kCKnqRDouoh
UNTgT1zWLkdpS6 51WIOKMcDHhv123 9C1Th56amEFjm Mhmit02QXsNB G7ft6f2nu91AN erB9r9PVGC6lK 10r6SUzMf82HpP 5Ns0wQPvukgvzs
16dJio0LJ5cSjdR BiJesuXbSje9Koy TPqweL8qlqc8m Sg8hOhAmF1Lly 216j9CcoTwLVC9 3ufIrxRu0r7s9s DptewesZQOFct3 2VTy8fRIIFo8k6e
RCPJfQkbI2xlwY3 e73exsppDthU8 58PzpJzG782Fpo DTTd171E4tyTUb dEVZqB4Fz10IKS 5kmftK1K2VrLg2j 10wqjsWAIDunr4nI 7GT9bAz7NCNkvr
eiTHE6CBrZZrTk 1tSWyMIv1JNls3j DXiHPYe5D4mu3Hi 2LU354Q6qX54chrr 1YmJCsuz22aZQxx 5dlco2vaK1AAZXC Wzgb63QoveAqQWT 5Qo4qGghSiC9RVdG
FRGAHdz97EBRTxj 1L4tgJu8vb3c5BiE Ce4qIbWwLc1PNOXr 3PRqkXFNXXGfqEjn Tht6wyK1lxkD6aCU 18QsHjoF0JeXMsHdR EiNqKWNnohi 3QPusSyn6rQ
55aMhNQAnQA 1Zu5Le1jgwN 9QUSjzgEych dC4xTljVSbe 1ZbSTcQTytJ9 1unQohkj3Gje 7h37smjkAMRm 1M2Puru4ASxSl
9VDwC7Tvs7pRg 120gWiJJhAe905 gAnbFdbGVzo 1tqnbOGcYrA ICiWzDrWFBm EGQ0WsY18lC 1gbiJGczIxwT 4uhWVswvBO4e
8JCmDdZfoVyF A1DiKgcSplLR 37FKhWaoKUkZm NNZUQrp1PgHuZ 2Z2dsQAWvYgXUK 28ZENaVLLHha PUunkjLfzSB Q4ugodzHX2a
3yLYBOqzTxzI EUkX9Oe11vOF UWcfeOUjdVKk 3hHoFcw57lcF 6nCBY2WB6BNpv upC2rzhHODiRs 6MKFmYHazx0quZ 7WtAgB0CQmZe
1sLvjpASZA8r 6PGKT13gM0Uj dj7IcIMmg3LI 1dl0QWauiIPmJ 1WwGI7KzczokG DZsovcx0CzLpi 2BeyzcybYLSjuH FhpWlzzqEsQG5a
Qv36a3ILJW2e 6vUIsMisltE6 1X48R9F1rSkip 53cWGjOnIDXbE 7l3QWPDlANwlj MyvP4VJfDOdxv 55gZ56OSAQZDsK cXeiNZ0I0BrE2t
17yZwViKyspNM 3FYPZM4ibYlPW EF0iICHXPAUWR TtQnyqEgx3VZi NqdqhhJJyQ3OK BQF0VoWLByN4wV 1VgYLPJnEdM2HLk 2apl37cr4Kjcr
amuMkUW65FpKc 1biU4ekxznC4mZ cJc1il7NOj0SG OHCaj1NQQlsODE 3chSO4HLLrEF41h 1EgkvVJ0RkRuY5 4qLpBRj2jYfd4m 5r0OOByGVHTtdf
lJb0L5u9pvGTpT 8X9rnXR76Z3NdRm CsjOV5yellwbQZ PV7SbFNFn5eN9I 1GY15Dnibbndu4O Jbek0vgv2OD5hTH 1Owrn2vwIwVdXeh 1MfUSvVIT2aY8vt
hYiK6VtCNUYFALm 1GRLgOta9RHxHMz 1UPYLD0zgIG8QY0V 2xk7MSg9GiLZusLU
3600 2700 900 9 7
1U7wIgCD9g6B3z 1DrhZMDQJUVZR CvRiufMl1jBY9 UmP1WJrLREYTk QV64HOBIRJBe H2EUNyd6lX2K 1EsbhAFPn8Cwx dBufSd16CcoG
4FS2atgKIdHXe 9ICqf28KGW4zB odkzsZuH7is 3LFp8HJw0MOO 4ifm88vxjIzi 40QxqPIyto4p 7LbYccloMbhv 365LIT1bxw6j
OyrMhizXa3sk FOHPvrduMNdr 1FKVvW9vvdDJt 2UxBrVM1dxAl0 7qF6MOnSzXv 4EJI9xyKscn BwJd9jMHuSk XMN9lQtvMeA
R54Tp7vJkR Kad1fpozVkr xTEZhyU8luF 18m5fyWYpnhT 1Nxk4KieJPcs 1jGeDKGMNY28 FjFldMGvJ5C 77czHqBYCw21
4tMzRYDvbaOw Jt1OQP4FThZY aPJ8SYXoqZKt 3iPLfXF88G WFJVBLkYlP wOiRSGEMC5 QUyB5TOCzh 1GTpiMhkHrC
hWJbr5bSc3 2B3lK5AWq6C lMrFg8mjkq 3E3irc9sN3d 7UWJMTvq0fB 2F0FwHujfNS 6uavPEpRZEM El9n1SQAokc
EV1tq2LANY4 OSojp8GPlO1 K1uZ4KyaP7t 5GAOR7TL8LY 1k8xkTZ9e3W8 1Fzu6watFhQH 4MHf468gLa8F 7Hq02ZMNt3eA
73AYJJI8O F7GQqdsCc 1rRDzE07At 6vMjLVs8jd CPnOirG71r G9IZCl5qup bcpTY81K5x 2vpC5aFdU2
9wmwOlq2wG F6lNekATDS 8yKFoYptvY 6r7UWH9enJ WvX5dcXLKq Qz2BICeO5b 3Vjo9FIHFz kiA16P6sEw
1PXEKc37paE t0xHzmUeHX 1mxroA35RbH 2zXl2oBtrhD 2K8gZ9MJ6Jd 5jOUkk6OCdw 2c7CtZWjKJs 2rz5OF6NARN
LwjywDGeQdl FimJHFkCjT0 mUv7V6kouHG 1CS3K8J5zdRT pfHhC0RWW nsByp2r92 15SETA38u4 1CBw5X4dvC
140oUmLG9q gv6vAhcze 4bQODL0wS 1sJnIJH7VR nkukXttq0 aBoar1oJ8 16jSZs68au 28zXQpVJ4W
3IE6k1okRu 4WlO7WSFtA 9cahTjf592 MTOioOfB1 1ZEyu5Epxj 2AaZuUIQ4d zvBx6rJ23 tL61K3g9U
7dgSZ2vlWv 43LADmdldo dEhMiHGcf 8RrSK3Ak5V Caqp6zCYvB DlYmFuu8FS LNgdPwvbEa SlgTduxzG6
G1FSuwgsEW 133xl7IOLC1 9UTkUdiZkd jZtc4Ub0OQ 3TjnBUp9lBC 2KYQpUNuJ4J 6gaS5H20RrP 9b0hdxrIxtm
8utXT0RAa 6NAxMSKE2 A6hPn6mGG FGobALwoo Kw5poQHVA R8zTdnMnI Xw6P0R9Oo fOgZz6M9E
ldyGnhwj0 R7oQpheD 2LfUeKsN9 2PwZIXIfL sTTdEtgM 888rt0uiA KXTMUGtsk f8brd8qEA
1M6Ls61BB0 A2VlnjDD1 9M4a4uwrh Eeg3jfAdt NnQJcTQjJ Z8Xod4eMx qLxEpu6vJ 1lPrT75P2V
TMpVTD1h 8lw0J5yo0 C0O9953iI 4miIDmikW 1OHZQFfXA 1Oov4W7wgg T5aMEOA2h 9Vc12MMfk
xGVvYumbw 14DRped6p4 2RCFGNI4uF 2pPO1aI3C9 33tbGck6Un uuGqHo7tJ 8NWr1xEiYy 13jx3oU3QP
71iuiMvnT1 O28ojuevpd DlDtv7mHXG d2vtcmm1h4 stbxBgGdIx 1CMzGc9Aw hftg7knk sxJZULaA
1WQascGVq 2fHqXnCRu 4bEeBipmW 7rd1wTJxc DQFZRJqNe N2a2aKM0q dv8MBslRq drpssIbJ
qDt8OvAX 1J4s2hDdh 1syEVjmDj 2dOMywgFd 3iVAJVrTV 5RUI11WsR 8NZwaMhRX DPJIvrQih
5iIiWqth 5O0kEgee 6MOluK1k 2cVdOsMt JC1MqiuZ fBhaQoyf 19vLcc6kt 2WNaLtmWl
XhjIR3RM SLrxxHig glXgPySI 16B2Mun6s 1ddxDSFdw 2k0NcM1XY 6trrNNmcm DsnbbImC
MEskpk8B WCknuIN5 HRGQAwVF 11VLOLzVL 8VcWmaDj7 1jXEdzfsm tiYZRmoB 3K5xrPz2V
1rBeDJP3T ELFlRd2RQ C2G7gQYjQ A77HnYrxw 110mR3Vp5 bKVoq2Lrp DIKTZC08I Xk2U2BD8u
1S0L4U8TFQ bAqSZaGG5 1u4WixNrsl 2tgpi9ooWk
1400 700 700 10 6
3Hxk7EMQWDZ5vFU7MSezs Y1ZEjrH0IjmpDMj1Cdj WyFhcRY322UvGPnqLJD 4EqQwyDF5Xe37yOTZU 3aNp4HxvRJxhQa2y4S 6mduE47MEC8sazy7r1Pz 6mkJO4waSNvmRMaDR3V4 nChiK2xbgwUGH6Ue
13DB914DvQxjpnrzK 10NCLSQmHYNiEiCLBKA 10KbKGJX5JSurazmMiP yVN1R2m7R5X1lEACOo 2vQ5KGrZEe6V3rMfI0l 1U3cLTbYiMu7znXR 1R806llgbv0DK8Dt 6YaHagUrcE5PnyLt1
6VeKjZfvLWtyAEoqW 5PVyeo3By3V8Uu811 BoxImkehsAVrWD2kC6c G8NzuLa3a8oCH0CKm Bp6uFRmw9pibIxm7Gnv BpZVe9gG9gXggX4xytQ 1E4DBgJeL4VDne0 wlfNSNwjk6wTTC
1J9PGITePgehdlXJ 1KgtsFnNXZKwYTWy 1l7ChhROiPreA0A1 1T02KaT4H1ZHtCOBVN 5K0kfyYP4lTc7CHw 1SvhH5bXoLVL22cewC 1QNevC5EhJiJPDZ6y9 1SibFNFDrMqRMjykir
4Gyy8p2E4sTxUGUUo8 7766J10V7204zGjQN1 jecD3cQEqoAMB TYdSLKto0h8wJ 21paas2FfGBhZ2w 22MRSsfjBvcJ8p1 21H4lqb6qJdr4DQ 78ZC22HvfA3Y1Fj4
64FkIVX1enM1Qdv 74LZ6n0oZEclg5WZ 5aDNgFxW5N9SADZk GMWybUokZNvqkkxxPT 6rglD7xrV2aJ2Les GbdrUqkgbMEcOzDN GMgjiE9WSV3w6ritOy RC544IIr3404M4Us
GN9hqxo7qR5ch5bMY5 GNuxYgWCWb2hvQeYLI 6WNmnwxe41Sz 580zzLdnOL0x 1T0UgDQ9hz6ntt 1Skuy0RmH1ouos 16jPILi2ZaLLCB 1a3KecYk2dwAJJS
3JTTPOMVKqZkLG 1bpLo3WSpBJ0jU1 290vohkAAKyePS8 1WEIjDgDMVSzLSZA4 1h7YmbUAWg6Qp22 6U5ko1iPsJVqUyF 1W92atNXaQPH89ss9 1TeDMYVDIZqSsNqqK
AyF44c5YYez0OxI 1VtAdk0JDObA6Jshs 4Qkci9A8YXHDAd4vr 1VSQNDXmR0wz2YwWj 7NGnQR4smnXExNd8w AIo17XTTWCvU7kfE1 r0FtHsS383E aap4cpaF0IU
qimdWF7JKYE0 pm4N8KAKBySH VmMUzmNZfdkC 1mmyUchPEB61bV 1VfQjXsXWotid 1nHuPFXgUVBIQ2 1sMVSzzessuvIf 3y9esLSI4SQM2Fx
1ojbQDuehsPUKJ 5dK09Z0hNcZ64G 3u5GUN42PyKRw28 2Y6qWtIpoduKHep G2iwiYN271Lp2U4L0 9OsziY3BWLQunx 3hsjlYnZrdbYOPH 7VQF3LeHMgh79Pc
G2n6H3NzflWAtvr0F 3NaDWPbbzuiAQwW C23k4hnSGqCuzKH G2zFfmFCYsw5vTHLE FqP7czSB6cf7YhA G3ITF2jI9MoZCHgLz G3hDKxAAtVxzr5gSW g7ytuew97N
RETMasFu6D 6W6Byh0avhi 79GexuP2lMt 4kRVKjs9nWy vWqIQMfqKnb6 FC6UBxyRShz vJhGDPLUnBUB g3K8cQ0iXSaY
13Yxw4AT7HwrAr uelmRpBFRQTY 21ZgyOMTH87OF 14co9bNCOlHYWq 1R9C5ucJ3JMUSt q80bvwZVWjqybbp 3LIqmvsHd0RYa 17mrokvPJXgP87
4LFSjtTTjkHnDu q4WEyvU1zTWb9YM ommdwf7pIzculaJ 1CygGPclAIuu9S 7KhuvfBergka3t ptzqzRKQWr3vh53 2SETQdiHdC66uqK8 ASuQsSmRgKDNvs
pcHkLGgCVFZUt6k 45IQVg1z5n4OuQSN pD8ARMlmeDwhMgX 5hiUNeYCzWHdiW98 7JE1xFaUbmX6LmXN gxVrXpqrk KJ28dLJIC eKzqtr1n2n
eeH2zOjSaa QpfPiZgO3f Vc26JRnSfOr 1Ian8UzOtE4 Uwm4PvKMYDg GyZqipc3Z5n eiSE2rCeGQxM SxRd8CodwzT
nncdFmESSIS evFfeOuV0Eyp nCAddwDXzID4 MmlNIQbS0fOmF 1HGFaqz5aIo9 fVcOIJ83iVbe 2NWXCZNbm8hsl OeJI8zhxWXlH2
zhyzGYKnukRyn 8Ny050DYOPvlam8h gNZApvirUeEv 3xbCdDDMQBKqS UE824Cr14Kxml 33OypDBlDQPAWy 8NvrgvYaleeax1Cy 5X3QVbkBUlEAD
dTdTYi79bTity 5JsMOVXv5QHncd 8NpJ1YT5OQ4nlyDp qK9i2r2etfC0h 7vV8GJQlZMITbO 8NdrgVimF7GWPqE4 B0PgKZ24yhrTsD 8NMmjpUqH6t21mb5
8Mz1JRSLkzaNwVVC
929 920 9 5 4
5BGYDdND6E 242GVzYxL 1HYwtBVnT 1CUpC4E6Nj 1MZA1O7p 1ZlFu4lb 22thLKsd EYUlMiH4
5zDiKkz6 D7xTpBbAM 1A9U6C2 11y9TfE aLjRY8 66Gut BtJY4UW D1TKYEm
GNEsZWQ sShvJ4H CrFlU9I 1eGq2Cg8l 1GFUGK 143uVo 1ItqTs 17NfNo
lOHeM 6xa20b 6BpRFz 3STPXr 2C2SG 18NMX9X 1B782FD 1R5YEUf
1C1Ge9z 6Yx5gVR 81GTniXO Ik6g CCqm Ewgo IkC6 DPGm
6PcO 4GICF 3PwQj 4MmVD 3i59V 2S0I5 LJlSi J1dQu
ATQH8 AR4x 3Plls4 3MzzmU 3yx3Qy LOIiow XUidzE HRnMP3N
1400 12700 12700 9 7
1Wpo3S2HCX vPq5FZh5u BK0GuF9l1 TO8qMDMPt 6SXCWmiT2 og86K6Np vfWIo3P1 DVVAOCqxe
3Bjh3QVTv vtEW4BkO zEAdHYnI EtRvY9yP EkRd5yHJ 5MQfulpgV 1HWOF1QVa PsSFiZ0V
RFhoQT0Z CZZDrbki Geqb9RE CU0s5PHC HUlCMh6 O2jVuRq 1phlIYZVi TAxuL8QR
BCO6aGDo BfekAMdE 6nmVpStB 3el3wsDs 6kpa4Yz1 3eSibAHw HDGiq1e 3bcRRbt4
INdCZDW MGqGBJw VhizFy59 8e14Rc8y 3bCSZN6r 3jDuKMA5 28zOTeQw 1GiT3s35
27mcW1UQ 1GcOpYIv SxwO9BA QUZz4nI 1FY1tgAV SSFLw82 QeZJQ5A QlvQrk8
RFD4WQ8 SZ9AwUi 6xrWqG6C 29MHWRPR 13bdiFtC 15E1Fyxc gKG6j9F SeOn4Ie
fvl7753 SbijGHg I9Jvx9l 9aZNYn4 SEkH39U HxY0lE1 9XgLLdA 9k3nrRG
HM9fra3 9MSpkws 9jLC77W 8vsvz8e 9jVDBFe 9p6Jgwi 13fdp0qL MoDulIA
CPYxcXT Cca6QWb 7yOzsus 5INrwMb 7ssPEEW 5Hb0qQT 38i5Ivy 2F1sY85
5C2VH0R 35ipgT0 2ENNzlp b9RwYA 20Gj0Nu 2wXqn9S 2BnDM6n asx7HQ
20fwIdi 25X6lLP a2LkIs 21z4PdE XTxAOc 24NMzFu 28YSe5s 5o3cU9U
2bXGA7n 1lP2SXm 1m6mDbk 1J7vL5r 12IoSC8 1IJyMZt 127MkH4 mub8U9
h7SNlI 11BsDqO mQBPYN h0VpXy XOhapF 47JBHY l0x7B9 gZXCMu
XMk26n 48176k 1BD3W60 fVwUPI XDmDBH 47lMSc 1AplvL4 Whz57j
40EHrY 1A9QFsO 3WcAX2 19Jbmue 18a4Cvy
1400 45700 45700 7 7
FHGPiP8 1dGT7d0 6QsSYxc 4k6iY6 NnDeIc 2QRxsVk 2Njw0l2 KIvMp2
ClGO7y 9iJsR6 BMuJU0 v38dJ2 udN3gc 7lkU6l dQlCM 4V4iPY
3ai4IU 30BQWU GT8YWO 2ypgiI GOaBDG GKqiui 3Oi3dW Gh21o
3omku RCSNQ 1cSy18 25STzc 1fQr3M 26crKw 75hOMq 23xPrQ
6z6aB8 6lFdow dPG0F 528xC 4nyJI 1d1ID 5bqGb 8W2o0
71Wjl 88AE0 DGoQa vCcla 9LFda DlYJ2 v4gGM FLJZW
v5oeK vCTYS 79VGC 2UTdm 2n0oi 3fAym 3o7hM 3RqQA
44WOO 3VoDs 6iYxM EJPQM 3GpaO 6eJ74 EP68y hLkeW
6MWsO EVajg gOnAs EbNlU eZbRI bt9e6
4000 10000 10000 9 8
7J0tbwwH9R23k 21QAQegld3Fqn 1GPskRSNyAq7A VzdMLDjZoJcA KDwa5MPy9zQt Ci3G5LXyCXUa CgzY7crJQLAq 7Pb1NgOjoudp
4k7VNqclXJje 31284OmRHbn1 30jWdoTS3PAX 1ttfNHCin1e0 1tXhfu0ehtzU 1WuCBnsIa9wK zZsbpRSsXGN dgCUp1YJ3XG
dbRYGsvc5KE PJqZ8krHPv9 G0k7ZIGyBMQ PEB8buphryv Fz3nq1RW4EK Fu0Ldqm4UXq H11y3YwLaWN BDIvOdfUUOO
7KpC3RWQsDN 7JkfVQlULY9 4kFU9i6XqWY 32SaS1XlS0r 4ixQ6i7iEw8 324Z12rnCgz 1v3Fjn4Dwhg 30uO0R7ckWB
1uaVcw7oZha 1tesZIsUocA 2Y5aZGRERHQ 1i3xhY84h5f 18aACu9fioa 18NNtUmK92E kO1IYSk8ID U8oX17Xau2
k8TEpfzXT7 U45oczUoGY JH9AgHPyS9 C81b7ch5sg TpujojvqOM JBQc6cqnSN C6J78JEWHM IzxHMp2EiZ
C19KiuBeTI BsW3sn9ScC IcYAFQuKzH CkufOx6jg0 8eylmEqqop 8d05gLcs9L 5nNTA7EIbs 3pRYkQdcC7
5kwRgcK2Pq 3oh6CPLNED 2Txb195Ixm 1Zw3FOh05t 3mRix4TGOh 2T2YtjnS1Y 1Zefym8yvZ yaiqeZdte
2RC2pD3pXU 1YoRL8NwaB yFpG6PnCs 1XOsjIsn9X xZui2zGPi wYgleeiWA 1XTaujrP6y 1544MAdrgD
kdMnEiDxs kPZfU5IMm VtBje7YHx LU3rxVuES Vbztu7yWX LOhRIkWFG E9XOPqn9z 96dSDnLFe
L8eNkhjbe E2r1h9zIp 94ZDTBs4q 5evwGuZHT 3MPwcPVPS DpQAQEse5 8yL1VOE60 5cOy0DMzz
3LfTgy9CO 8nsVSJios 5XJgHDNHj 3JPmVO6iS 5PcoSft37 3FeOYsqQS 3AKUhuiCG 4B6XCLUNx
32ERK9fBK 2AxDSbdVh 2A4jz0EjD 1WqcPV260 13Syf4Q53 1VjjEHCmY 137F7RGvx hvXs76zQ
SbZFIXgx 124VTtFR7 hTytTWjq SSs8KDot HjZP6FMm AI7uTn5X gaVC51Ge S2c5PL2P
HYiyMNRq AEsmJPiB 59U6QFc0 RKOCAsO9 HCtmIN3w A58VYq53 55p9cP92 GfjdmbjW
9ooU2b3z 4yZ2C9oO 9RaWOOOL 4nei9qqY 4Z04xxCW
2800 151400 151400 5 8
BtEpg 31ZqO 49fpC 1Q60g 11wnA 1J2gC 1KhyO 2JgI
R4KM MiDs Jaqe OBo2 Mm1M 4G3G 1he 5EAO
6hps 548C 4dTM 5meG 58Hk 5iTg 12qw 1P7y
zN0 LvE 1hri 26AK zF6 1jCe 1LqM yXO
18Xq nyk
800 20400 20400 4 7
wQ8YPNiH 85re0jfi 6m8i3Jx1 rZB7YI3 jo3rCec fQ7ss2d fL7CdIX 3ugGVyO
3Q0chkJ 3CE5NJe 3BzVhuw 30mz7ZV 2zl9Lkj 97D7bJ 85mhY2 7wPoq7
7wsNn1 7Tb0vu A0fNn1 7RaBE8 A0KNev 9vIxUB
6000 35000 35000 8 8
EICEx0an 9bdwaNU6 1jhaEkXs 63XeF811 1K9S7ayv 5hrqiyn Lwev0K 3HaYsLPI
mH1K8dO 2ThLDUq 1ewaCax 2Z7SQth 2caXsmh 1XwR9yux Q1eh1Pj 2iwWSLf
L8JDyZ xWmXRW fS9W8q sydi9s l1eVSw ydVz3U bCX1Kbk BHpO43G
1MxMMtQ FXSerc oPVa5P Z9VBYp jpinW7 dGliaZ 1hFi6A nUn99N
MpXIe 3Esx1V BR1cRk5 3xPCyjt cCl9o9 CtjPyB KCZCiM AmF6ou
H8wa1E Ct0bIa 439yBL 1qgAoO I1kN1S 3inNgP 1iXL1W 2X40qZ
1M3X5G qjGdQ 2WCbsiu yfyMYq 9sn5XK 3WWBOU 7TXg4N 3tSZfD
6IaTc3 4dvHz3 BAN7c 1B6nEb 6ST8ep 3ZZAG 1CAEI9 aNSv8
MQuVV 1EwVTt Yt6lm 1Lc5Op QtI0O 8jnKq Jpjoh7 8DtO71
188Iwz DaR5R 1P2NUG XHkIw 19hfFk hBu78 DWbQL 6SsXI
14j2r8 CrG9x 6vxEo Np1LV DHokg 8Cu05 7Gnxu OHUXr
BdpVE 6ofY0 NMXiB 6ja1u JF6Xt 1JppJ DDDQF
170000 85000 85000 9 9
AQcyEdLvJWhF 2rrq4CG0GaYV 2rphrmOe13Sh ksbRjLD562P ksQApFwaVKz krxEYFb8Z0l krWsToNLK55 BlEo9XA826l
BlItMtbtIG1 BlIAUFwqR2n BlBIvqCptR1 Bl5WODLVas1 BkrKRhD5JGP 2mABWX6STkh 2mD43TWDo6d 2mEjkIapVzb
2mD0h9EgMfd 2mDPnSVu7O7 2mAkDvDinwz 2m9oBBM55UN 2m8tw6bL2jJ 2m3Drn1dCZR bwwHe5oyzt by4rgyU9ZZ
byvDzMJNPT byWrHHZbTp bz40SuJAkb bysw9powEZ byEra69pFL byRWS7gwdh bxvixhI4Np bx9d3KLDMR
bwzkjYVkot bvEnSR50q5 7XLnE1wZWV 7Xh3i3oTst 7XyXFxI1iB 7XtK04QmPR 7Y6m18szfj 7YAmMy5n3v
7XvnFcSUvX 7Y4yyJ9W2F 7Y4WWfmbtF 7XtmBzAjP3 7Xnh4TBTwJ 7XsNtqCk8L 7XmzlmVQVV 7XUAvpKTGz
7XULWXmKLD 7Wy7KNvxkV 1MsTNm6Xkn 1My5P2TdHL 1N2s2A3VNx 1N1yeWxxB7 1N5rsWWuxR 1N7vpkeTWd
1N3wpqKeYz 1N6sf1UvVt 1N7xlT3kN7 1N6xWXssc1 1N3o9b9nCp 1N5iYaypHH 1N5mVDdGHJ 1N3foIHPPD
1N1N3NCNRF 1N2AgR6JIN 1N1DnUcJ5N 1MwSHqT0Tz 1Mvvk5hl8z 1Mp1lsWMsL BeU5XBEbp BfUPI2iGp
BgO747mSV BgF3x6Od1 Bh1deeNdZ BhXWkmip9 BgiH8CXIR BhNFVCAaB Bhl3PlEAB Bhq5UyBjd
BgsLIqmrf BhPE4PbFZ BheRrHUPX BhaSTu6Th BhAPcp9Fp BghVMNQNP Bh5norscD BhBoMev35
Bgz8ZlrpJ Bg9yKNw95 BgPGKjPtX BgKNZMWsv BfDhfgwnR BfKkjtEDb BdpBCu4cz 1a3pYDVCf
1aGYhkhhZ 1aRzFljRx 1aRI86RAR 1ab9K7OIr 1aib14nTP 1aZU1Dm9J 1ahZDqLzR 1anAo3603
1appQKD8h 1aecO6S2B 1akm9FR5x 1aoSzy21X 1ap9IBpQR 1amTGUi1N 1agEPVPSn 1akJ2x0gJ
1am0onzsx 1akeSMS59 1aftddnjJ 1adtar9R7 1afhVJWRX 1afLAjIS3 1abaF9HFB 1aXDkgzUv
1aWTuDlKn 1aUCgO5ZN 1aLnNkv4x 1aHh8XQn3 1a5qTr6Kt
480000 240000 240000 8 10
2RvkGnZDT ooNhVUYF p1qeLBQh HbcEENnn HYnz5uh5 HGaIpbTp HlJFiViX 5HEfqaWj
5InWiZfb 5PWvTogx 5Eo74p1v 5PNcugOb 594NPALp 1fxKDwHt 1fsKTMq5 1dxq2TAH
1hTjfZXd 1e7T5Li1 1e41zxbd 1jjvabOZ 1eLZ87qp 1mqEPOHT PoA5Z4x PudDrPF
QTczhvl PZQWDIl QUz6vMH QWUTs5r P0TUcrD QV4TGSz QY7JYcf O8WepBP
QPd2RlV MxDx0Mf 7aIORBp 7cAvoUD 7WKkzqT 7jTAVRD 7X40epl 7WUGZAD
7uZQLkV 7YMLyyx 7Vz45YX 7UKCGb3 8B0sW5R 7bE6hn1 7WEF889 8XhHGC3
7gfSuyH 907gcqb 19Y4fmx 19ZFNsB 1Al1jLR 18rtzYX 1B3MCdl 1BSF4uB
17JagmX 1B5P3FZ 1BhupSz 1CDpqWP 14fu7wL 1AibsDj 1Be04St 1CLhbhp
10lH7aF 19v6SWt 1BFtYUZ vSf8kT 18X86u5 ozd3CV MHFEhz MWe5R1
MYtk5R MnaiUb Mch5wJ MZv07f NDHylP Mkzs3r MZUQm1 MPmOKh
NmsZG9 MybkWX Me8rxx ML04mL M4oIZT OYhOal NHfmul MnaYdt
MPi44r PYap25 NgzfUx N0Usmx Qo5HS7 OGA4l7 SGuhP9
1520000 760000 760000 6 11
GoSrc2 5goNgo 5lut1U 2O1bEG 2QYKNe 2T8WVs 2Sbs3I XiCeG
YWqlQ Z317A ZJeT0 ZeI8c ZvQxm Id4Wk J7uGY JsLQ4
JGgIS KKZS8 L42HQ J8fcA KLC2K Iy6B2 1IVIq 1KTW8
1KOD2 1Pylo 1Ml5g 1MbEW 1Uytu 1OMHk 1O21E 1Zb2w
1QiHO 1bFoK 1X7kS 1d4VS 1jMSE 1dm9q 1nqEa 1uxug
1bF0q 1nfLW 1xtai 24dQs 1X6di 1kcxE 1wRF8 1SmVA
1eZrY 1QxV2
205000 160000 45000 6 9
AkLgR8C0lv 1yPmAb5IRh 1xr8TlQ13L 1wRr0M7y47 KXpICcjJF KEulC4nmX JpvBSnjdB Ku8PAx6SR
Kt2PsO1FJ KPcdFAlMj 349zs0XIB 2yptdu90p 2sWn9jEUz 2krPyCfCj 3FJv5FgFx 3DQPuNGxp
3AvjE03mJ 3FCVm04lX 3G8GfOXkx 341lJGX2B ODJS0mz3 N79kAnQX Ls1I2HH5 KS7ZJOmJ
ImSIP295 Qv4lAzDV QNBcn5ep PiWkVcHF OxaDNJPH RidCvcC5 Rbw5sD9b RPkDvGCp
QuXfUB0F R17q7S7F Pdzog4b3 2QIt65VH 2Fsyxmkn 24TqQKIl 1rrVVAOv 1dl7GUsH
1NKNbhKz 2rYeK4UV 2lYshfnZ 2eixY69j 2WrfH8gX 2O4SSytR 33IHAc8v 30u73J0J
2xq8VdLZ 2tiT0xZH 32Ru5wU7 32Q1JALZ 31u9wSFH 2uxxeN6j 2xDU4zzn 2fSbK0kz
A8YNL21 96Ni1wp 7zOdmr5 6nhwEU1 5VY1Pot 44kSlsz 2OOogZl CqnE36N
CCZPOeP BTi5421 Ag4oKLh 9lqchxv 8kKjtHJ EFP0nZ1 DuHlwLt DVcN42n
D2tj6Lp CShifRp Eb3DwXp ES8z9hZ EHK8Gkn E4albWr EJDXA0P EHqlJB3
EGigKxB DYPfn5n DWk7U69 Cpr12cd
1700 3900 3800 8 7
ueMNW6gv2iVL 2NiGy32HQDQ4 16tbTEMx76Kle3EgQCPJ 18i0vjkONGhhls2kaemO CYLJbG1VoIL XsLXenZzZSdiwmBYS 1mJZ4CJW5ymZf0Hu1Q9 YlcQNuHqtD1iyQEeB
1oPSVNRcAtthr7r0sik 1qXS8vuYgQ0IRRZG5Jr 3WqZ2Rrziix 2D8rLJ48b8ddE6GT qqao0dutKDxqrBRm 1yRwRfhiMYoibqGDjl 2GkcQiEQMNeTGCaM tGsj7ggOQoQoBF0v
20LoXwshOMHXhTS3cw vmoNdXoIgS5oWkrA 22IyH5rTv6ZwtrVBrT 24JZ6Iollr9wd0VRYm 82kcpdweNP 3KU1fkhpoBsRB8 3RXFF47UrbnhvLj u4l74yn51ucRzlQ
1lGMNpROqmA0gQn15 3Puw7xXZz7ijw5 3bl5SCpHoGrTVqm x2kBL3yHyaCQN0h 1mf2HJl4y2pKkwFz8 3mN7YZIlsdirs8v 10HbRg7PPdmdVzGk 1o74xFNVCeF64AZTn
13oLizBvUZbHXNTN 1pcvNjWWb9cacZ5ry 1rD2gwUtOw0XYmIQb 5fWsRWh0ol TGboG5UsG8pd 4WK6Kl72Be2D8 3ZI7e4Jx6uoynT kPZNC19UJcQ3Xg
1HxImkbP4Ti4xgDb U2MsYy3QaLmK 5QtYSbxwUxa8b 3lAI42h3aK8nsG n2WGS85URVYqiV 1IlMQnUu5tXjqjP0 6OFMqrxn7q3fy 3yoRDN62PZeQ1P
pz8FAQKCgpTBwG 1Jc4snkWP9OvaxqH 4ELy6hmHKUDI4q tIuVKc6gu0heJ1 1KVx0G9gPy5uhP2M x3eknCuuamoOXg 1LTZwkuZRIe2SY6J 1MVfnBav0fzoheY4
X4AJSV2RT 7D15lCOiY7o Z9wIeD07CUB 3mSFmzhoNhco 2lnsvd6JvuikH TuPmf22DQJp6a kUDKNcDE9IkVKZ 7PhZbdvsXST
llFSWqe2amM 4qne33J06zep 2v7CukILZvIKw VfJe9hRjpGFxn kohEFZ4PMCIldA yyyVXQ9RsaV 6GynS6CNvzmw 36PcT8aEFTphP
XfbMW1LUQl1No lAniwRsFSYA8Nd 84baCXQq6N4v 3KIs41bEjo7LY Zz7IKm0OlfLAN lYuSQ3DDDCAvwi 3bS8qHOl7SJeH cgoQfgaY1zqmQ
lzVrMNGsX3rqR5 fsqe9seO53Uv3 mTEyTKLaP3df96 n0tebck2YVntov 5jD1BVjex 2fSeEIa0m7 7Wm5sq9S2a LWrxcmOTK7
25gCTfwtpfW 1XFeThq8zLi5 DoxWgDKaAwQo JYDINsZMSqgWD 2fmf9t0GJM BkiUBmvlyD Z39JOwvOHq 2knIpMcJPhN
1cAdm4kNFwX8 Ee4ow2m61Hwn JcVeju8pL0zP8 G5vixci5yO sqkGexS2i1 3nLkkM1ouw2 1iIqIEydUt3b FbIQEU1kTqmS
JhWA898nuOPfn 1JmJxRxoizw 5NJV5gFo1e3 1qJ9071aqVKm GiyJZJOXDD7j JnQjKTErC0lZi 7faCrudM8DG 214vSvY2KgTN
I4h4vYDzAtZE JuVhxXjvVE1QL 2Fn1aDqF3kBY JjXSFKknROQT K37Lww1nTtwli Lodr3bNSd5B6 KDkspqS11PvbX KR7KEJgv5bm9A
fTQol27r 2049i2LtY 1awazmFqH 24cSvFKj0 6MelNyULR ccmiAiM9i Tb5IiNZaK9 3Ww6SqgpIG2
4YmLrJ5Gui6l 2NpSmCR15 4vLMzTwNY 55yOk2B51 AiATzR6BQ pIPDfSRmd UzhXUDblxA 3jsXs5T0Bh3
4YVs0OKLDxwK 7OwSLATsF D2p52OpbA JcafpZiwJ 18vc7Kw3TM WkBUjHfxr9 3zBngf4SWei 4YQe5TTL8Evf
N1hxukje1 fwW309soi 1jJOY0cZPl Z4NN1GIzNW 4HQGjnUodIJ 4YZB7sIuRowY 1DpsoNq1eP 2tvzQHZTxO
cQg70uYwp7 4dr6zs9nLjq 4Z0ceMCl58Zn 4stUaBo9iV hnH488nB8Q 56HyCVpfSdX 4Zqk03zscpEk qJeLf6rF8p
5iRE97XNtd6 4bFwMEWKwIjH 6ZTgwGuRBkt 4dTKMlM1qPe0 4gtongDJrwWj
1100 2900 2200 7 7
7sVBJDtuZ4CT 25lWMl2BU96G 22XKsUiT95BB 19rx1linQXjd TfqdmKzBcER Q8pcAgOBLKo Dq3F4OcEBsu DzoGBNHejGu
KFfOif6GWFq LEFqqTZyTII 5dUNqIEM086 4lHunixKNj7 2VcY70elpMv 3lhf8KO4gBv 2T9xo7dIS37 3cGUmUWAz29
4MikmKIhIG7 3nH66dhc0EN 5AIhqaSSPuV 5cieMVI6GCf rm44A2qy23 idNavqu1d8 NkP2f5111y aFXPlqwUPs
cQT6e9NPFQ MZBqmKmUQ8 XcpxdIqhXG fk9lC2Zuji nCw1JLMqJK Z5h6x5PMK4 mNBVX2oqCC yMByAgKk5y
qCm1YoVdQI 1AH7gJGwNyY 1JI0h0r1Cxm 6ATKkSQW7u 5QOLEO1hjP 37hwPfRqJf 4l1q2MCKs7 5HQbWpojwP
5h3vdbgceZ 2oe8STCppX 4Gr1PsHszj 5RLEuD1unx 6aGswteiC7 7GX9fxkv0r 4ShTwVfyCX 6DbrHUsemd
80lq8aHyQ1 9J1O0rSpq3 6iFUJ1gytF 9TlLWPMAkL BccJBB6c3h AcvRQdec91 ECzubrRPoH GeR0yhZ8xJ
TKWL96w37 SXiKylIVQ I8zUah56O RHQvYAX5G VccqtgT16 YvLhnBriK c54uXe1hi FMEkHvvjy
NkRpvShQe UrE9fh7Bk cZOGwKNFy i73DIcx3Y nCaRSw3CW Ol4ZMakyC YmG59SJTo kGzB674iO
tLi18iMee 10xaYYh76C bAuGcVEK8 rvr4uDCBw 16K53UOE5o 1Ijapy1rlo yAawrUlDK 1KZ0TiF8cY
1dprtXnuDa 1Xg9s4bNNc 22BvaQcx12 2SABU5k7tm 10BqbcRYu 1Rj1VEJOV 1B0GIKioB 1j0Wz76lD
29Hpck1Cj 2VUzFzhKn 2rxHp9Mg7 32mtuYA37 u9HGR2ab 1RLL0AN3h 1wwjZ8Usn 2ZEkiqs5F
36HK6yC07 3bOWbRcmH 3tCmIz1qP 1WvkQkehf 2C3vMPSAp 32tTZPf5L 3pBdZFihD 4YAry4sXR
53PAvSnWp 2NicRZMbv 3Y8dVvcUL 4gMhdZOoh 5kE6UAOIh 6XRL8i90Z 40vXPh2ED 5dJkqlCFN
7BfcLPeLf 8SK1KB0yf 6cDR74dnT 8trltfHbT AqL06VdvP Al14xuvrh DiuNL52Cd HAZ8IqJGR
4000000 2000000 2000000 5 11
SjMeh 9IQo7 9Cf2n 2lxYf 2jv7z 2mmIJ 2ftqD kGXL
jTkF kjLv i7H7 kS8N fZ1l AGu9 A4UT ATv9
9hfB AG1V AivJ 9JJZ AYot 8Yn5 27lx 1rhL
27ZF 1heh 1oYZ 2PYr 1aSn 1yZb 2c3B 15sT
1X0H KKl
750000 530000 220000 5 10
2OG2syQS FExijwc aqdGluc BvD3Hj3 qyluC6 3FKoDe4 8GfXEj8 1DPTC8p
2YpmES1 17vPWJu 4QFh9N 7I66tu b6QAdA 1cYfMhk 76GY8z E62LV1
T4t47J 2Fuhrs AL1Eu6 EPWddX 1wPSeH 1gGysJ 5FRvu 51IT2S
FeHa2A 15qCKd 1eyIhj 2gvFW5 4ndgVf dqTcL Ry5Sj RbaEk
vb2j9 28lKSP 1m2aQ6 BTYmh G4N7L IoT4P CBDq7 Jetc2
1WJvsU 1oRz9 50awv AwIRP J8pSd WtAo9 35VpC 1iQYS
lKh2 2ap2I 8FEgM 6HvOI X4iw Eexfk K9rJy 4RYZQ
2200 2200 2200 9 7
LfRQGnmxpevM6UF 5qxZ9If0X4rmdBS 18xadHQyZcSkrM3 1SCwY1mKMRH3GL1 HxcI7vEGoS8MWe 1w8jSCWV323owJ 54GptFNcqWOtkv KMNhCJUmGBf9WS
48FQNY19m5WGCx ReVDBmmVki5VO 1C2FbvQGD1Kigi 5gXvvKktDMi9X Nf0IBMtr8Jcsl 46KoI7PIGe9JDb qfwacOp9Xw06a 5ddYpg9XeclJz
FblOd3pBCE1up 1A7JTd1WHCASS 7OYri7DLr7CH 56LzzVbocFgMi P2A9yo8SVaHH 1dqKVyrYpo4Yd ifeEmUSGDj6zA 9S3P0pPzspRN9
zvhaxcjcjpzg 2smGqHXxkPm3k D1KZ2ROU4nht 1VR2n3rNf14S yBLXWlDQ7pxD 4pzh8TpsOUsc k2nYbxt8ccP K3f7L7bOSvE6
25YyCHfvcNjp 6jM7HQUptkCz 6bVDmSfFTzTSl 1Qdsl50PwCZkK 99SwD0n7WmIv Rv8knIcuyyBf 1vdrtSVd3iu0 BrIbKDFvopL
9gJcsfNYiYFY iq1SPBNwRPJ 4FHB2Jh8HfK Sez62cKZER 3IRMKxAhtCg3 HkDxRuZH7U6 1bgmiiNQ4CF 15xofLVjTW4s
6YG2JAhS6bt MWSlHg1ZAdf mECVj9BqNsRo AhUSdFNZgTIV 14DgiFC1O7yO 3Uxf3r6TFZps E9PuykyAte9 1Wp7rYHvspw
1G4MVMjWEcWX 5jpRGWJMTyW vksY7PshoJ ilhUpa859u RgdhCS22Uro 2g0dJhm6rML rp9AQjvndu qx6MgkwO1X
9rH4OJE4c4N 1XW95IDe20W wj8z9BMz0v 3va3GKXgEt2 1DhFm9zAWPN 24oJSLsFHRh 44e5Kc9d6Lm9 vaiYw2zJ1zk
5SBSdjjU0AJ JecYb0k5Trd 19ueIMaI8VA 68ZItFJlAl 7MEqjUBXddY U4umvQHMpV 36OYZbPnEG VUov7xW7p
2h71OSQYOwp D7ZYr2riPe 1J0EffaH1z c9icPSBkT 1Iwu7Vt8Mk xuopfShjTK 5MdkDPLkPf 3XOierekd
1D4uxnUOxM LbkHrvhGv5 1faM1HVYPQ ssvOGGui6 7hXkeVGmfm 1kYEnol1g 2fkTSafb4r BvlD66GO8pg
2oHuW4XoFTF F4IApfWvWs 114hbPoXk3y 3E5trNlaKp Kv8ULpzUY P1WvzuzUDX 1YphYwl4P6 NKp04oOeB
Q9NR7zSwa 9mqm4O6tme tOTQerqXf Sbgdopahe blP4yiLAB rTct1kmRS 3uXaaDrKZh h8zCQoFim
e6WTejuuZ s3C0uH5Ke 11WbJhBuqZ 1q9pqxiG6U lTb6E2bvL txwrUD5SQ 12CbbbdPrz 1Esnrwq5x7
ykEVVKRgy 13nvnO396Z 1EARqo9gCy 17UQlZhw9V 1GBV2v3Q71
960 1470 890 8 6
2t6qfdDUaWLHXZ JnbPRxGhr4YKp HOvZqIH01nJUn Wh0AMjqWyVg1Y 1yhjE5MWu9d6P 1rORu4OOXHYNN 1aRor45Nni6Ah 3FG79Qo0Ix6ri
30p5W6NTTnQrY 5HwVuiQv7VMrB ComHZVOZy3Rz AhOMFQbmC1Et A68bExDCPirh 8OT3yLRA9dwD KfyEX1bYzrjS H7jbE06SewAM
FzgzMLpLgeYQ XL6ABNEqINOr R9Bx5wimjtUj rfKCPzSHFKGA 16293BGJmHpn 14F0RakdJkZV qpRPlSqbZOd oGmZZ5u2W9f
f6zKRdQBKQn 1lqsvhDnhx6c 1gJUo7fuHt3m 1JV2RZzPSu76 1G6oBtc7ASKc 2oojHaZfq5Cv 2f0nf6Pwb6HJ 1zrN2UeZHo7n
4QOkN4T7E0iK 4CjpXsHC2cQY 6uizTXuSfBFL 6Xchz2dvnkd 50fBsuLuliv 4vihSJBn3xp 3nV1XEZ5DDd 3YtW2lHa5nV
39v6uRadXVp AAzAI4Z3QF2 7rN4g9N7pFy 7XnJ183F6qw 5a59UW5MVFe 5QEV5vJYQ8w Ft02jWy6jrJ C3i1FSxcdf9
BehrXnXOoKv 7vWo9k1Tt2R OxfIJ6D4P0i I9hv2uBiyuI IB97sTOAaSm dLrWPPQTPnH QtHAJda8lBn 102nq8FHf78C
QIfymibawX RLPBpQ6079 JhrNMZiUI5 JRTrE7YUnh ExB82P71T5 DfguZCiKkf CxsXwr5MaP g1a394oLX2
fAWVI3vP5m TaoMO3IAco T5Gvfj0hfq JhOtEAP3qa M75g9NYWWM 13dCmKobPSR 10ha9E9c2oB gRchu3yf7D
jWD4p2oKOf NKp6amPz29 1bPj01FVHyw 1ZGuOMUNGSI ukkQpBCh1S 1A4a5UzzjA2 2LlP8jMeUHp 2VGl01rIylj
1C8k3cPw5C7 3JWtqiwk7Ne 3v8kBKHo5dM 4nqBoExejJD 24Zy253rzb 1P6D7s6Cvf 1S75ckfjVr 10wzUU343J
yDPVQIvgD swq20yfuv XxPigJafj 1Al5qTalsb 331sYA5FKu 2A2stFriaq 269v22w5YK 1Q9O4YXjNs
1Mhcwu2Fda 17o5McTb3c oJSk4rkvM 4Uh6VlcU49 3D6ewthR6x 35GHMFjGwl 1qrD5xRgol 242O7N5n1F
1Cyfgfax6N 6k3SutCgSi 4bIcpzcApO 4hpyrcF7nw 29Q9WTZKkO 3Q1t3ztLuo AH5YDDbffB 6Dyrk3bvzr
7QaWERa1A7 1nyGMhTUWt G0yuG95PIk 7zgLuiyVo8 CLzOqwGZr2 PBGnlR9uvb 92uHPXG2BF ePCtW3UF8U
4fkDfnVPb 58DjlZkHL 3LYI5E9Bh 3HvoWguez 2SBMtsQ7t 26tnG2qfn 2DLwRmRB9 1b9HZCXkr
E3Eb5jLZ 7QM23JXUE 7E0q8JLLu 4nrJcCVxE 4SDIN9uCg 30brEclrg 3cQC9LDSC 1FxhKwnsK
6DMgrZK2C BQiaBIrxr ANWL6XSHv 6cMNOgICV 6PcMoZfD5 1qtgkS3pX 89IOTwVGR 3msEiZKly
GVeZTYipk F6Y4bFCzQ 83oeyUIss Bed2jdko8 4XEMN9g7Z HvHKmIPXU MOIAa9Gvr NPIYfRk0h
5ppTuZnWn Q1sEhsn0h HE5Kgc6es Qn9ZQMLwc f5jRyvEDu 8B83XqZy9 lqdp49MBU M9kMCYDir
1J8LMiwMsH PyCHvB2ae 6E7NVnv7h 20lAAKl9UM 8H184DkY0
7000 6000 6000 9 8
EUp2neQjAuwJllDu 1LKSeG4y998trobP 2A7kAuA456jhpOGy 7ZBOJAApJx2jYZK BsbXtrihbjc70F1 Iwz1iRVoLh1wPik Ivy8LhAnAVxoIk2 fa9qL0hAj3lTUl
11RaMQl1LGA58ne 1aap1ML2LKyCe8H 1aVGKFgr1RjKv5v 2VaZAe02kH80Vh6 2VIAjZppT7y4V1s 3Z4wgmFKpU1kci 5HHBS6B6SPE8hv 7xUm7a9vNlbck6
7x1dc9wXIiz6l0 CDeA7MkuD1c8J7 J4hRmG8dtYe3pA CC7STwjslv7X09 J3RqnKekWYmj9I Izh54UG6sMX6JG I5SvNGWPghkur Pzth264B4ZHBM
byB8gWeSVLQ19 bvqon1cCUzRst uSTNnjyYqif9M 1Nb7Ne6zOymjVf uL3hzcPTumfWy 1NV9sqiyZi8GNv 27qNNR8hmIkOMy 1NDHNXl4Pkszkb
27X2aOZ4zrDdMS 26uMsHcOJdWjCW 1N7uhTKktGFFy 1v9AV2gJQ3lUb 2iigtbYz9BprI 2iY3HWV6ajlyi 3uZEoRDw9EsSd 5jVsJNFbV3QfW
3u23JmdpvmhDz 5j5mSHvUbLYSC 8Yr6QZAVfmuzT D0O1AOGxLj5AI 5hpUDie7hoSBo 8XW94KmgBaQEN CzJTWb98osFcW 8UqC7VBUhU3I7
Cw5qomXerg1XK CqjFM5dxhdD2I 5nkmAVo9PRmp 7wQVBTUqeWgg AwDhzylt3Vk7 AvW8jHR8OySd FDgiAu5BwORs LW2pi1uBZBSz
FBXYkwaFlglK LUOaCeE5WzZb UxtYWVXkrhGE jSTT24xxxvLn LPRlyfKdpo2P UsmOPcSUTsjm jOSlEn9AqU0R 15nNNPdfodVrC
UiXoXpZ3hkga jCQYRxcl1tUZ 15afgk3uLWBBW isMxdANKzClH 15BFoVDT4auWS 14Z6zpajhRH0w Jnbp2nSlTk4 Qdl6UorPe89
ZsIP2sUMDNu ZpxlyV2RIzu mWnptj0GwKt 14L2kZKKWLgO mPnCFY074Xb 14FmK2IkxAvQ 1TxTFVUNfjfv 25sTO1xyEePq
13zyoBsh5eyC 1ThXxUyQmyJZ 25gJGmoZ4IqK 30nVzgCzIiLL 4PIWkGsjma4Q 1TBgQugHz1kX 255oN2XZIFnY 30BtGqF5e0CT
4Op8BPMc4PKa 246x5XCJTOyK 2yyaKvx1Fb9d 4NOvlWEqU3yM 2x9Y7RrYBA8J 4L1xxcmeaFk8 4HiYEqaN9P9S ovktOHIuWh
15mByh06pGA 1Ro1tiL8Unh 1Ri7CammVHp 1umS7KmUH18 2Xb91iQz1Xp 1uUzAJtpR38 2XOLcnsXq6F 3ONnCpEaNQs
4a9dJue5UPx 2WlwVUR8PPD 3NmEkfdvQRo 4Zhta1Eykid 6H64aYnRpNg 8jvmOo0yNwF 3MZ4xq5dHmU 4YMf5Lv9bYn
6FlKwZPE72k 8ivBQl39D8L CLE6OlW8zLy 4W7qV7wV1lB 6D5aRfCKvV2 8ftLVqNx1EX CI9C4iBrnqk 694cuHXIEmm
8aqJ5Guak3H CBzP2meax6K 8Tn5i9Zhudb C2jcUYXOymm BqLbRftNLss
2000 2600 1000 7 7
6rF9Z8rxHfZQ 1So9PVTAIROB gLhmvx4pzKg 1IQzdkqXHoXL ICK5xksQmuy 7erqCQPSSwz 3oGVj3q3Nao E5Tf4kfVPcM
6GCn7ctrrWn 9aWelqEaaVe 3T5TrGGIoZd 1BvJf0p3o4i amue8aIJ6H KSbE2lz68W 2DIbAXooY5D qsUSbuPQeI
a6xUIZrqWr sUid6EWbw7 vmw7f4I9MU 23kNCp34o0X c84VOQoiyA 9XWqclqSoX 4gGubpaY26 2n90X3Ge2Z
1P1bOOzm6U K6ZnOtoQU6 5YIYT5oa03 4Q7fKr3iBg 2pT2wTha49 bZHJr7MMT 6EkW4R2TqT 4P87m1XFU4
DgzgOct2Rc 7sewiARJXh JfhXMn7Nzo 5ziDHvymCn uE5VI8nwq SP84JmYRL IeRfDcKhw 9CVTK6kP1
4wuRLNARm 2lbOHRCzm5 PCc68UHLe Ouko1YEy1 J4KMzz8Dk 92wmqQu2h 1GePu6t3fQ UH6EyJ2oU
N06EZjUq5 HtQK22ja0 pFAZCpDlP n9cJdIys8 OFZ4BDhhD 1mJsTNHHHN jD0IU4h4m 2Mcq5D0883
iYHD32bDM 339sD1HI1 1rIlSEOvk 1OerF5e9Z gd7AWGTi NTDdicgN DIxYL4W0 KlvYrz1ge
102IoCbwp 1TqEBXG34 1VU86yz93 g2tJd0bW Kvo1HUY5 ES1mgSjEf 1KafFoZ4Z 16KTE1O5s
1FFomjC13 aLVowjO0 ZmuqVQVF 49LsrlX9p 19GZ2YSry 1U9skM9oV 5ZQHtlJIW 36bY6jZoh
1NfCNSjWE 9xIPMGrBM 2JhQUirOX FLXppRtra 3OHlM9gzb 8FBkkDTP 4Ct9hbzR 3l8UcXhg
nt4NhAJ 1HVO1DBk JJtzje1 n9zZHg0 1ZBIWOA4b 2OXJUTUG 2gSKKrZ1 4Aen6VB6
28BHtfHz zK98uws 1ti14gL 14AuShVlc tKojImv IyeP0In 3W7Nc6Nq KS8wxfM
26TPzILQ W0VDfKTo KZFKpBEE 4KeAmqDE 7fHwsT34 1PDQgy5o 5RYopNSU JXRYtbaw
5g8RJgWy 8fIHwWdw 1nelzhye DK9eFmsu 4WLZAq8q YwdexoET 9o3YMlOe iKYPaENr
20000 34000 34000 7 9
41PL1Cv2C28 rd0cojRIhP b7C074suZ4 AI38XS6gJs 7SBqb5lC69 4wT5pjVZ1W 4y4MQ0fcDC 1hMRGc99XT
1JdQu7VDQg twhSa52QJ uJiVpZbRT ZlqMl2ufu aCJo1rruW E7FerbgJw C9IUjDoDN 8jbnzq5AG
8oMNLPwCa 5iKO19Ihf 3UnBnfQrM 5neC8wvlj 3WKN2Tyic 3b0h67qOg 1N2t2oHkH 1Q1iCNFPc
160osYg5l 16qvFp1Q7 k3tHag7u SRYfhvQ3 kxHXf1DE ShTEds8H GjI7eege TU3e3cfd
H1dg9Kb4 HdipgPIm 4UhgMdOk 74DZRakZ 67rGtmyu 6F27COuo 4N6Yt61T 2k67d9VQ
4UAKQunR 2m6AdR5u 1bIHrY7b tSbBtW2 2sCrUfPk 1dcDmJqR u50LkZu 1iT9gRiT
w1LGNpa zVgzagM 2B3pTJq GrVrmRI IOrayer J2h7CE1 ENcMvqu 9FRvpKB
Eut7tm0 9Ot4x4N 5LyEfgy 2rX6GVf 9rTjtbl 5WX0FBq 2uPgKbT 1YIfHbY
5sw0fR8 33ZRE3b 1afF62W 3KPU7pP 1gHrP5g 1qO5iuS
8000 11000 5000 7 8
RSIrD5SQaZd C3YCMEYTcl 6JwWUskBcVb AYHCHjjz1HM dY5vKyVCBT 4YfbjSArlD 1GC6HqIetVj Trd6fJpWqy
1j8pxdW46Iw TVx8vY9zA3 86gLmzp5rE 4qkKyHDd7h 10BikWFaXR DWUOZ31Z4b 6BTpv34Ydh 4WESEmg98c
G4h0La0wgK 3zN3SK3Qz 8A0HhU9ZTh Ga8aRu2yFs 1ANs33vWw7 rjcOkqY0e VyWKHuG8l AJPDffa9h
1z6TH1hJCN 1CJbZxGoNO fEeqzEkdF bC9GMQ7mi 28033Jcp5o zXwU5goSH 1AumglKnR 1ZYlrEMKjr
SvYnLTrHI 21o9RY6mHS 10plRqnFN0 ADlnXgwNM 62wKXZUiL 4oB5sWRDk 2p0G8Kjld 1MvzKHsez
EhP1XlMPr AtkEjmK2V 6YI6k2qq8 3hDmNZZsL 44Q72DgIE ESneuOmlW AnBevvWVI 5gQaGsPwN
4eTnzn7z E8izK9g2f 8FbHd2BdR 3g5X4t3ke DAky9fhKa BpS4mgm7 2pE6ddmGU HqCeCTdrW
rBB11lNz hmMD3iYu KdF0UXvR LuVoyB6W AK9dugan 7zeeRb9z 1IeQLU1ZZ 11v2rxZV4
jKKqYLgT QjgzzE0e Eg2SRe3D L3xPcLqq 1AY3LZ0bO 1AEULM99j jWYXoa22 OfsjJ4C7
UuOYwlk 1SEfUW7BN 16wx0dSMS cqfU24wP L72jF540 12ucsMLDy qqelOTQ9 3k2JG9VW
AAdSwvxp 1t5DLWto 16eaYHkUI 2eAn6dtJe 3uASAGHs 2NqlmKAd 1g87xPbi fdsZjE7
10bwh1tG E9Rj4OP NeBzwuT 49QTMngT 5I7yO52D 2Zfq1tVQ 24eQ84Ib twGNscu
dP1xozB ziD7A6C 3AAPCfF4 61mlVQqw 3Hx6RxZp 1vfrFfAQ 1AOdkAcP 4ZqEj76
5K8NOWj5 6XKEqyZ9 3IkEmsEY 1zK7ccMz 1AZ1Jizw 2nPpTkua 6I9AJjuy 2fYvkN03
i5cuM94 1kFHutVL 3ubqQbA7 Y2n0p2k 2wRWUIg2 29EYuKG3 9WzPX1lE JSh1D6io
30000 23000 23000 7 9
B0eelynJv8hR 6fDt3EaJtNb 2EqKXRL6lzob pmts5KKJvK GMAVg71v6V R7DBavRAXl9 R474T7CsVDV 4DjvqOooiL
Chy6bgMv26 45ENdBvFy 5ebpgQVam 4g9Ww0lReLX 4er8S9puRSb BILY3m6Dj Bn2h69cBl 1P9oDppP5k
1POYK5IKNA 2Q6STBeoo0 kuXAVvA6W9 2QbRtjC8zw knzYXduUFF kUAMvjs6qD 6HiC6Hfcj XEVYYL7x
C41lc7H4n C0dRxlp3t J4rT33vXw NPgAMNgKY JQy6qze6U NS31wrVQK 6EZniEFGqP NXN75FSIq
6CDFdkgyYP 67QGqqOo8N PEqXnuSW IVsK6r9K SpZbD9Hr TzK4NgID hVjoimBr fOYpjb9Y
ivewI59n fWqeY2KS 5e2Fdr7pM gu0Trk3e3 g7FWyF2k 5f2gy4qzi gm5xaclfN 5gnP9RUls
gNqiqhqjx fio5Z5RIN 4UzzPpyP 5KBynL3 42apsUbZ 3tw59Yrf 3f8kuus4 FUdCFOGb
3uijuP5q FV5ox203 7HGayuvm TVbeRDwO FXc2fyxJ 7bUTv7Y4 TSG9pylS 3SBDRukyf
8HUdSPoM TFjR6eCO 3Q0FOCCax Sr1VkRGA 3LZjMmSaV 3EpeFpNzv
400 4200 4200 7 6
hrXsSXb6 ILvukwnt 7Wr7xJow 6aPIotjY 2rixR2kB 17N8M2tw 1FPeJgns 1yHCjuCl
uQAnXe6 NaGU80N QGYyIEr AiyhhFE BSMyu9y TJk5GFY EMUCJop 6PU6j48
771sX6M 3CATxEp 1Hf2wXQ 3M1ezEh 16M4Xze 14IrJKM 5H7zIr3 2kZQCfc
1JIx0aL 1RdgW3b hxekXG KSbr41 izjWYu HGWKCz BL4LlM GfBHZj
7uGPuM 5rW4lM dG8yco LrbafN B9tKnc CBFtMG 6UuiAl 3SHnIs
6Pznur 2plnpO 2JY7gH G254H 2gxX3y 1erkRR TIQWj 1JqaJP
16uKJR 1ioHD7 2M2YuV 1PECro ltesj pWFCx TyJ2w I227x
SCV1U EBb6R E3gcW jvUC D6H7Z 9v4kC 2EBM6 1ooon
7sjnQ 6V3UY 3L5M9 ALUT8 80mGz DIMel
400 290 290 6 5
12nYwVASZ KJwm2JDs 4X1Xjp89 5Txh0BIl 1FYk8fQI 6635dS8E 2QBvVeZx 1DNmxjdE
GSKXl4J 1I0iNFjV UXpMRBa LRBj7Zl 1Z5X8b6 CnlnkcT 2WmB7Xc CvD5Ptc
4w2h6YF 38qnwrO 81ZWNhb p1mlmA 92HnvKc 34DhH1z 1TEFjmS FUo2vT
1PnDczz Ytv6sE J7AEw3 vTRDsK BbMAx5 zXqMR5 N5lpaK Ci8FCO
wgGeGf dhXWm4 5I6L7j jbRF2 4tfHAk 260cEV vqTdw 3OEG37
vixou 3UFlDS 1F2a09 PJELv RZfMb 2ykPvk 12ipa7 1GB3rT
3TErhK 4JdfaH
907 1050 157 7 5
37PPh9jrK5SgkfzsIW EBRqYJC3eBEjaGECl 5QCmPZX0brxJz0KHG NJVKkbiJozfTU9hOB uphO3BcmQDieDsAW LlpXfn2Zr7eywC7n 84qn2WI3nOHq3Y0S 1VRr3k16EBiJIcaLe
avy5lsM5tOWvkmwX 2QH5A4eu1NlioyMSe 39ACoYazKfQPDiJf 1Cq6RPs8rMDxAXs2 RdFv8QYOJnZZn5T 9vKWb0Q4UM091Mg 5BH1xPJrphFQnnoR 23aamTWicAyBcF3m
mv5OoAwizEDINIj 8JidSgdapREgbAkf 3PlaCfDVwkGCl3B2 D1GIC8R54bPQSlA3 8teVbJua1LIBZoG 3PTjZBQ2ZlyM4aJ 1FR4OS3DRyU0ZFQ RNfFBpAlvegcrt
9IthM2wqBkOMdE Eg7Qf36UR9eahWq 5r2XyxGpMSW281H 2EtfdqfPcW1gbyW pnN7bQddeCpeKz NWlIIrpPnSo0C84 9k4Hk7rqpb0uUgL 3sHC7Beuwp2qIzW
ae5TJsfF268X0DE FkLhLy55XrLbdfR tJSp5QBj4ZIsgNu JPm9oJwAex5YNL 7QZYJL7da194dg 2gQOKgQngmUpVl vPTgYufyv7Gru IheBOQgfD424D
5Xpg2OIczkSkS W8nY4M6VOMsLdJ CsHWJRUSKgUVBs 4u1iOJ7X6MTqfx 1o2KMvwtuHUtXo do5YYxeuCHhHj pRpHGXGlY9Ilf5 LV1Z09CXyNujUK
8ZTxE4k8HlTfM3 3L4iLwEh4fMeea 1HhM3YM4BEnjjkZ YgPr6bZomCdxdC EOuUm1XBYFhhcx 1vCqUIg5TDNPqf7 s87MT0Zcg1al0g 2kfRQ4NyJ1qHxoz
T59K6HA1PeRNQ B57vTY6oEXUJx 3vOVxf3dVPKnC 1IfUGuwVghmr9 OOD1hQk0l9Qe 6BySQWHj2Cgt nZ0X8KHSe7y mNhw4FfodZ3g2
JSLnbV2QXl9yp 7MJ0NL0JtlHjQ 2ezzjxcnw3dFp uLzu7rIVQv10 Hv06XqLrPZEx 1FMesucdHiSi10 Wd5WmvaW6SJAB D2p8LVQGGvNYS
54Tl4YNvkL3GL 1saZwYYFDnvzQ 1vDjJ6A3KwroCi qUZEM54J9IfUx Lxk5A1KODjNKA 99LtwUdkvmdbx 2qt8PcgjOh0hoW 1JMqCWPZvQhjxZ
Z4D4iXFzHThIY 424gtIfSeAcDCg 1ymqQABAMkqZfZ 5BzHwTVyjsn4uU MQth5MxMuS1h 8UVsllwktqEG 2v6gC2SqolnR uHHGa2E5yls
EbKTvXB7dIH 2MD3gqNWyFW hgxJUf5DSE 12yDvmTleLp bZYE28WCxkC3 FAA4WFe3nm4q 5g0D8FWzlUDF 208gZAwZQTL6
dNTpFSM0F7J Ax0ypeRiJWi 211dWKVJc6r y2rskG9t1GHF PZHeSrgDysvS ADwimUxer7nf 3zXBKGOQdiV2 1QZMzuWOKgGx
TOSyCcM1B02 1U3A4oM1f829H f4NnhuuXDrI4 HASk0Z6PfrgR 7MtmqwsbYo0y 2ut3mevWdLmJ 2BFu6qEHfGl4J 11dJq3ONvm7hc
Qq4O4WMd7qGH CbxpwzXz0zPE 30Vr1V9PsKCab 1ZSYaXh6Brhiu d51rGtql6rdT 3WCV3O6uKLjon 2TNSPXbfEUU2C 1gM5lqnT7bQ3X
1120 870 110 8 5
DcNjTMqXvJyhn6mIrptWP YfmmqgcHfi34YKEtCBrB A9fa9X50Q5qt1ZPeyatC VnXrqPoYeZE6rzE2JSDp 1JNiiQlLIdOBYCTaK9U3 NjLe8fqfnFCBiz0aT1S 6yBOp7stvXk28YeoXZZ 1CwkWV6CCP6ebi8gi4rr
LfSNzSDjFo5Dw1kopPm 1794zLA7w88t3Bvre80V 2n3qwVvTsnURMcCr7Qr oDNK6YScnvokMwXAZw Eh0Wrak22sIr5XfgMf 4ItpG0SWJxNJUz0ODG 2a87bsO2DJQ8zGUnoBj k0xLQb4kPpOtAi8eTQ
DPwwJYWVkq6dkNpNHj 2OTc6p6ZbpujUyiSCzz g7ySqHPFbiOsu9xGuy 2E41pSWzgjiv5OaH045 5FPCjYEavLuC10WJtP 1VtFVkEgMSeo07i5FM RMJs15D6GWS7vV7gv 7yqeuEyp8k0sbTKIg
2JPrKzhpH2yA5cVxv 4siMmeiy8YlXl0TALB 1ONTp0oWrDIAg0vfk6 P5A1PvX5jk29wfjq3 7M4mAPEsqtMNFFoZW 4YIw7Wb33b5iNpGa1t 1HN3N2yu1aLDNh0kyk Mr1h4GF8JdB5a8T2v
4GAEgijvdIo1XBClmj 1AxouNfqoqL4Yb1C9m 403E5JpwM16u1Ogc43 8Pg4fkP3cA77ZHlO5 2PYJ51OQKY8whKAuG hNt02pG5ndVd8K1D Cb2eoSh6Lxj8QlYA 3crbrW7sj0S1PA45
11oQiK1rVa6hgna6 7sKOdRtCtwGfeo9DN 2EBuc0bnkAMiKA5Fu dwoGRnbVMhzjqHUp BgTQUF2rc19cRTZu 3QR4RnnW6EoSP8Gf 7OTXxsEdcTJ57mL1l 23UGgeFy0mgw9k79C
aUpgVx1PJltNeWNv AgOQZwlKts9gQabI 6yDZ0ZjXdRTBvqjmN 1tfKllYhiRGtQtPQO X9fr5YRpNizxbngP 6b9rlVwAu41YXlAjb 1kljhHyj1qC0v2nFQ 6Ggxmj8B4ENwdp5Pr
Aq3dvwuZBbKUKAGH 35CpW3Wc9no1uaaE tCXB1zJFAp2K9L1 FwnwKzZYJ6qJXwm 4YVC2KsWrMqbCiD 1HG9jTT7QPJEAPM LpbFLl7jhWAS5X ADijPxNrXdZhYgtp
2rXi80k09y8kPEjw p4lXEuXfjrwm8O7 EuHAOeuf1VfTIqw 4MQ8zIiZT8pZ5FL 1GkgbaWWiRsxfd6 9fmCk2pOusHEgplb 2eUxoA0aSM5NchCG kmPz4FKBUjSVVTb
Dg9wtGIHLCTEviM 442Q67IciCjTO81 9CX9nIPjG9p9pUrl 2SUCj39efglB3syW gWUuvhtTjTNnYwj CLY02fqwyrZaCoM 8nRPwD6ZB35tPEvF 2HbwG02zRNUpSDRK
cQWYQZMC8oYospl 8RaShwLugCQBBLxL 27mIHIeKfe9wkYhM 887jeFas0UCGTJlt A2SnClnbeuzrsdv 2pTFWKUQNdOyAdo oOodiB9GctgsUz EU4ZPrlyRbVrcu
46IsfvM9evoTct 18MOe5nY6zvN7s J30vE3rFYjZfH 57jcJqzDYEy5Y 9YB4PdY2KygEmvr 2doN04wmaaudYNq ksmXqgssNumVMn DfM54yxMqgAFii
3zZuxgvMCDCoOB 19sGR0hRhKi7S2 KlydEYau4UTPF 981udHtxYfAtLP7 2STcvQomV1mj7YA h1OeadOtlKxSSL CaLQQjeZnlud9M 3kpgY0eVJoCPUR
183wInX7tgDQ4A 8mWapIckGQVgc1h 2I03UHp6dFK6qqc d4JD8BFJ4VwR7r BKkUMcBANX0pic 3Pp9cnayYRGRU7 8V5f8pQDvEKbv7N 28X2Chfkuv2ycQU
ZAn3JUbBHFvryX 9z7Zjxy4mZKeBU 8Gkwp1dMGlITZbl 1zymy91fcB4Eb1I VNy2YERNCJnw6P 84k28zcmTRnefMf 1sCgmnraLxej6W2 7uYJOIVk79b562t
53TnIlhGcnOG1r 1PKNWS65gTMhBg Owrt7cOsCMQnT 78LssNfWf6Orw 1zyrbWzCX8R03 XiTjPPSUFyFU 8wJ9x84YLbbz 2NDshy46IVGu
fTtROxPbYxh 4rZmT3bjOdvAK3 1K0Cq0OIKfd8VE NKtYRlkEbQatP 6o9GNMTjoDy1W 1zPCaVROXkjKX ZkcGzsZ3u4T2 AJi2JddDJ8cd
321D0X2WEGmu 4hyQkY8wDcXaMX 1EgnDUoaUYqiBK LPuOt3LZ3zEPF 6Hm0mKePdYIme 1tGeQ7Xc1ySoh ZbYdRTAwcwdw AuXNcG5aR67j
4b4Ve5WPt1vYPt 19l7yGq4r9uRFq JLyAcUqBEi7yh 5ccws7RbKk3ug 1iSYc4i5oHuAN XRoRKZDlN9ZQ 4WVgPmWysdL62X 15K2Crdcw4YoXw
HEr5b7ioRVG8r 4rYNzswH0R522 1TzRFJ7zgY5iB 4TceKW43wiKRSX 11KWr0BKfRQ3oQ F5qSbd3yxTykZ 428Vsgguy86FC 4ReLrnHzNJImSr
xiYMS8P9zxo8i CtkWPw64q19QD 4P9Lwz90Cfh5N7 uPjzZDr3iM8dk 4I8nQZOOrKeZLZ
800 1200 1200 7 6
2unjoMV9Eukh6C CkDRhif1xzOHj 1rwXaMdiq4vtw mRbJfbKgxF96 7VOjMx1Em0Xd 2DFgBp7R3vdpv 2GSUXncsIFizu 2TncTdGdjdef
PLRCkRuojUg 7lCzljvvnene 7y1uRnjRYjt7 1FCePQbX21X5 3uvKZjOQmpvW 6CAfJvTfDPO 15nKl9mFG95 M0DroQqbb1T
MhB6mtDcfj6 3mVDO8mKpvu 17nV6YIMTpL6 C1ozpFpKoSx 19W0tPflakXp 1ExEzqOJaViY B8B2Am8xu7 27ZIGpFJxs
kDPQtgSMAi m25FtVNxwd 8bjciZxO3p 2jjJhmAMOe5 RgVbhjBPJk 2olqAlx7VJC VCVE9wimhm 33zckI6Eg9L
1dHylCDC0RB 32C1gp2PS5e CmZqY5KT0 2iUwvHLSn ymkJfmJ6b 124LRrrKfs CNB486Jto 4TYfwogA7i
dloouQNXT 4ePr3HiQq5 twAlEDIHn GfzGeg6Art 57iYtvnJvW 31r0lsclK2 H4Oo7eXXIq 5oCdjpQcyF
IW0MwnuIX3 LTMIeJkeim 91gCKgDJ 2QJTQApG WJD5wUUK ZF5pbHEl 79vya0Uv 3XmFxekDB
KUuQ5E9s 3lkMeb4k6 mrPg6aRA H87Sikwoc 4DNOQ9KOz 2x3FBEwU3 HNoC9PpMv 4nPK8xCYh
5sopRuIN8 JXT3QpMKU E14p4uuVI NEU8cKfzB T2f62AAhj jXWAQFb1e
"""

RESIDUAL_CORRECTION = """
40000 340000 340000 13 9
MGhMwOJdT 3QiIKo5ZU GmkmIv8BP 5LYa0hNgG 97UgyK1sM NeIriWPzw QKWuqVGBL 7w4Gh6ufT
4ejmnHIVR Cq7zSmX67 EhekRuTZO 15JazrRjO 38unjTCJJ 7Dzp1LCpA 2DQ0WUbro 6Ud893dgQ
7iquZnhr1 XDBwQfLN 2QW1ua9WX 1WiT9fD8O 2XizFySSe 308zamSn1 5Hy1DNVkX y2bwEr2f
30vUeDwtz 3mQ3YM57Q F16ZQIOU 1DGft6i6q fr8ZVt3j 1HWZt1jTR 3syQaBIn 1YvMhhtia
CH20avRk JgigDhXf 3IMvJzIVA Nl4g177y 1GCtLdZpY 1hgoMoEKZ 64YvvWVH YgGOCx17
GM8A9g6e b0nfUSbq 1jqL4Z2g 8yK6xCr0 ksSKH5VL 5UC77KQT 98ewtWPL 8bHBvX7o
AXrTmoT8 Cm9Xjx6V 1mI6FfDWR 8Hg71zpj Sg8vgzab hG4bbzDs 27JJsy8e ETt5Y2E8
5NVQ1b0z FekRevsx hzy6DNH 3rb8o3gV Kl7SRt70 2DKwUQgi 3tWnNaLq 56Xeqo0
3LHjHtCb 4fk0IvMJ gseKVeT 5qwJQoge 14A3F8OA 1YnyVqw9 pFvAwmqo 2SyRx8f0
8qR0wfYg FlLgS2GB aqVi0gj 5MVOReoD 1LBcOiI6 5tfpBN50 GC9f89Y 1TxX4E8Q
8FvX7GzR mqyVLeV 1TTKGkNt Gwha8Z DXSD9m7 17R1zMOY 1qtn2j8S HUZC4Fo
M6lB0yI 2PqR0sJb P1RsYR3 IOfMnAD b3n0AuG QjVFNhg WhhUgUD KDcqYdRZ
ZkxQljP 27SIT3jd 4z9Za4IA 6zbyrKS 1hxN37mU AR4YVCN 1vKUEULZ 5IIKWtR
UchQdCH 2s8jzXee Ept7EIY ToGS8xw YoJ6M5 3Oj3RGi IzUlL9N dhVClcx
6BIQ2bh 7tA621X 1gghc9l sBCV6im 8HTJziU 5Y71Hnc BVaTfq C3y7B4z
9gnIy2t 3EY3Udj Bx3fGyg 3krHW92 5HdgB5h 6Y47HPgU 5QihDBk K9SqXVy
1JjGZA7H BU5lOJ RpMq3al 2hKZjYz WPxCxWO 1VlbvqC 8TFRcF2 qBKqMbZ
3fA8iKn 81HCGO7 QBcaGQ cHZOrx 3qyYAZM BSBhLWW 1s8tKPC 2Gvdu3Y
kj3f3o Ehsswa GUhcDYN 2FZT3qZ 1OgRMB9 Da8quy C1faZc 3E9Oisk
2qYdZy2 18YaJNq Ec09G0 3lkWgoV wmxvCd 3buWyP 1hLwFAi IWR7Ds
mpe3NP 1eogjOH7 7r5GGi 7gd4ZP H4I0R4O QieyTV 5cMdJYU 23Ts624
6tXmlnx Mg9C4B 1pQDV5X C7cKwYS gAVmES 1enTCJq A1R6aD 1fGUr4
R9uLwz 2aZ7df9 RYZfNl WSZfTj C4DjfF 7EX9Nv 3xiozjs TfIXNW
F0vrv2 50PwiV B8a2gh 2NQ6ve dl3SIp f3qhiV G3OiTP 6dExNr
ir2Kq uvMoEm DmnIAI 6SWCSR 5BUeno MSPFbH 8GRvyr 63lLd
62Cf9A Bwh2z0 1ZVp2I IH3o978 Ie3HOl m4v4lv 2We7UfD 9nOJAg
li8sD9 aPpDaz 11emJfQ 4FZuOi GwgFjc 1ztV5Rn 51j5Ph ET2sxF
2XdYts hFzgg vHxAX PC7FjK 4mfGHG 4qkfo0 2hsafQ a98ve
fX6frv 48IVrL 1mQiMZ 1kjVgu 2GZH0W 1EDmBi oA2vF 57qReI
6D7N4W 32BgYk Onrb8 1Fl9Oc 2o0Plr 9vebLH 1flhVr 1HTJcS
g0GpM LQOZ7 3fXUce lBVWa 1PoHuq 2kDb7V 1N4x7F BYcsF
11z7BB 1iyLim 2pdK3z 3UlNVD 1omgo2f 4u4aFo 9s3s2a CwNuQg
1SBKJ7 3BsFYE 4v5K4g 55ldvP V4Zjv 1KzgKb BABaro Elb7Q
10LuRU JKSQz CNwmB jfR5K 23yn7H RDlWn PWuQv BRvtL
ApTgv 3jugFo HiVTM 1VSqQ 8JEm5 Tz5pJ 6NKnM PvgAp
EGSl1 VXCcp 9bSoF A9Cux 9on0a 4fjHt R7okk pB8Nm
BlCEu PF6fb 9HpWY SUXXl N5vVW 7qTd3 C4loh ClTIQ
4L5jD PQ0j8 9bn31 CCDEW UoRbF QCgAY EhaGE 8Ma2N
kZlZc T4SmB dQpzG 1MY6MM
11000 300000 300000 8 9
1yfJnmgI 1CeB0fOv Xqzo1W9 ewBF4nU JwYd7hq tguqug 2sBtAas JliwZ7b
AHikQ0r ZEG1Y3 1WnCdPX ZdJKni Y0SIQZ 8GG7tei 4XUDEZK JE6GGY
h0R3Qw H7hggV 5cxURt GOOdx8 27N7Db Q2scw 2rsjnZv 1e9PPuT
8a9nEX FyAPn1 6iNONa 2Bcss4 6T86yv oEDIg S9Gpg 6scRH
JC1Fs 1IYnO n2T3de SuOvsI 2zK0LY 4ahR9g 21Rae1 eBhEv
1yJbAI ESUeB 8qG9r t1PD kIo6 6YUaL uEVd ezHA
RkYR 1zUCx 9ZPxhZ 5hdbMP iWOBh uZqGj PxMrE 86CAM
PmKhD 2mDr2 1uhuW 7tsM Bwvk 1XyiU 7UmU 7kaq
N7XN 7jkk 7uO2 Lbp8 4NDP JoDs 14tHnQ cdke8
5ymaO 66ikW 2p4AL qwJn 2uA0c Gfsh DKQJ KOf
3hqL Bwsd 987 rNR f1Q 4126 tiP 1HnF
Kl4 1Y0R 6Kb 1b18 2bAB 1woC 12o6
135000 1000000 1000000 10 10
1M57KPjA XpyFs08 Zw3mive EoemS94 FyE1UWy GudouWi HCVB4Pk 4zDNK0w
5JCctp6 5W84EDm 5bpVoP2 5hoIpBw 5tCuxEE 2WfKpRK 2meZy4A 30FHq0U
33wAvru 3FdFCLo 3TKgOiQ 3Nff6Ow 3XhSx2S 3kngrfY UnVJeG WDbkPe
Wex8Wo X7l8ia WQtEH8 UxKkgU XAEAYO VDCRFY SLv2ri W0blBu
SdUX4o TAjj5m QYOnEw UJanWm XJGLKu Y4KdEi ai0jBe djuL52
cVHnE4 el9gNw hUm6Pc l51RT6 hnq5FW jmmsbC mN2t70 oLmKHo
qDz2tI wej0Lw MGXqA 8o34V PP5J9 RIz8z qyl5l 1Nwlgd
12Q0xv 1WJ6nB 28gPj9 31Fkd3 1vJ5Wz 2V5K1x 3FOR0r 4J8HVv
3DnUmj 3wyCSB 4tQoUf 56fo5d 63TyqR 7ogFcJ 3jzWXW 4ZP8AS
530wMe 59bgr0 5cwvtU 65xVQ0 5vanT8 6H3zm6 6chlv6 74ijgI
6oYOEc 72OcW2 7JCjsk 7gn9lo 8G1GyW 7s37Qe 81PtSS 8DxPU2
8YaW4A 9Cf5Io 9IY8og 9T60ku Atmx8q AybLlk D5uO4G FWhk7
PTGDT Rm2Zb Ry9nF X0zMl bJyZZ Z7awj cpCT1 foS6H
jowpT hVQ4z jhE3J mA6p1 ppaS7 vV8XZ rktDX tSlGD
vWhmT ywcAt 14pbQb 15YFst 1792mJ 195aX7 1CdkoT 1OQRlz
1Q8bIr 1Sa8M5 1njAJP 1qCLuR 2M1Rfv G3hcI L9jvU NWvKw
NtsFE Qq8Pq TDDV0 S7acC U1IDW VJniC WkDg6 WVbKI
XFXNk Xqelu YQjHG ZXef6 bDHGS bEKgE awaJC axs0I
bSQsg cn11A grOuI g1YMg fA0Kc eZQ3i eXCA8 nbQx0
mDe1u knLY6 jctKC w2BQS u6cuw sFz7q 16R3Bm 14CycQ
1Jcq4U
30000 1700000 1700000 6 9
4YPLh8 2S0RWJ 12yYjk 1QosDE Oxq0V ENj1C ELv8k bhoe5
Dwruw 2Kprd 2GKKT 3Wkb4 3b1iu C4TM6 4k3h3 1U2La
1Qikm 6v6q 10aC0 6OSQ 12DLA 153XM 2UwWJ 1A1ro
GeGl FLej 9QvO 64T8 937A 5Tru EQCA 4iqG
EwUk GjZC F3iq 91ND 1qz6 1dU6 F0n 1tPS
5Rv 21Hi 3UK0 5AFA 2BDM 3L5u 5NUo 2rg2
5gxc 61gI
400000 3500000 3500000 7 11
5vP1qD 29enYL 2PG7RT jK5oJ oZ63t uF0wh usdbD G2V3p
HduGH JMRur Jh36V LVRIX MFTNf 49yvF 4gOq1 5CgML
5FcTv 5qLLV 6YAYD 5ws03 6bqAz 6mu9R 1ofef 1tlXJ
21UhX 25EWB 2AvYP 2JcXB 2JZVT 2OQsT 2WWUD 2csK1
2hLtL 32vNV 9XLR CE1V Dbjn DPPj GGkj JPBp
FfJH J7h1 MbFR QeTj IFLV Lw4r QGyN Kaob
P4Ex N8vN AD0V AHuV Aatx Azu1 Aq3B Aufx
Bocp BQyz BOO1 BZEv D24J CcVF CFbz CC59
F3qv ELHp DlAd Hq3r GuAx LZhF
1400000 12000000 12000000 5 11
eTAN FZ8j F4yZ 5Z05 5NI7 5439 5JX5 1xX5
1keF 1Pzb 1n9f 1OhN 1vUD NqR U51 Zol
SsL Skt TNX PDp REp OQ1 CAV 7JH
Jr 85j 2AJ 1LK Bhx 3FL 2Xg GUF
56P IMr
140000 160000 160000 10 10
2Jc1QQ5gA OCg0f6Zw BWiVYtWq OToSby34 7ERO486x 4yXIV4CK Hl9ExVZQ zzJ1wXB
2oAoXd1E 1isJxSib 2eyToy78 1qX9YRzd Hzdlh3A 4m5MpYSE 2Rd2sktH 1Vim8EAw
2wYkcmBO 27sqgWZn 2UzsGyH6 1QqgRESX 1nkutDAe 2lNvzYhc uuWa129 oTJH05Q
XH7q2Ml 5Lfl7n7 6OKtrKf QhvdBLa 7XPP3qs CxgV1vu UdJooln Wo30iIw
ZPxenw3 HKKwBWX nTMU8U8 W1I2Keb MUCsejc UpprXQk ORnny9P MZSjOFG
K8vXSgh IZ2o2RK KC6tJbv LpuZMrO OM4jhW0 LOFmflF MukWsSo GY7cyGz
J9HVd6c NJafp0a AQ8oQJT 8zsJEtG 6MbOI7n 43ClChV 1c7nHpG kfsUP0
2pJaKtm IvPyK9 2T3IQkN 43BsjKI 1JJgODa 2nh8bD1 4Nr8848 5FbttNT
1QTO3iP 3FX1BmM 4kb4Wj9 4jZ3xI6 4u8ocHn 33Dq6mD 54ElM1G 3tmkVhH
3BY7OlC 3oCBQvi 3DlEnff 2nneMM8 2sHNMr1 2XRhNZm 2WMQWkx 2JTJcLK
2xRGhaQ 2brPO9L 2NukfAs 2GU3ylJ 2IrUZ1E 2FbO94H 25oSUeG 2A67yW7
2EKYHw6 2TCETka 29qMl4V 2A0jYCS 1mcqAEX 1qkPhis 23LbQXA g4FPol
gLWV0Y YE9CUd QwsSuV GyXVJ0 6pEeZB KzsZTa 9v5Ng3 2aXck1
9WBoH4 4hyE6B 3oVy7T A9cbUs GHPA3L KdNKb0 YA2po 6pT27Q
FDY6Eh JSS26y Lu2VW7 BuA75a F1oxdx JCDd7A KpfNgf AXSFuR
EoOslW HwT7qn J0Ab88 I0Kfrt BHwWnp CLNCzu B0yogH BCCtgY
DMZ1yQ CmEHHt Bpc3h0 BOD3Nn B6MlKu Aw2DrR 9b5CzW CQKijk
BHMZEp 9ctDn2 8npSRj 7VCoyE A7bf8z 8xcWX6 8YJ7ox 7OpyAS
6ZybF9 5talIA AEvNka 8hhQKT 7Lk3jm 6KN1e1 5iF5Be 7cSKHb
6RI31G 5yMVPp 5YDlmW 7c4pn0 63uvQD 5EBZhA 4g7HQ1 4RQ994
5RIbEa
32000 850000 55000 7 8
27AzSln 1NEFBv4 zn27bA LOwyGz rRyL7h lE89d1 DkiiHw Nl6WQy
756buu CMFs0Y VHHh9C SY0u2C AynyCD 1IqyUd E9hUcL 22rP2a
9N2bEy 9I9muT 94KHgr 5ETBB7 FiIS2f D6nHRB 6VmBrI 9s9GD
1c28Xp 5o1S6G 2lgtHF 2aYtUh 42UQ0i 4BEnaW 2srZwc 4askeH
39jo64 32ww8s 250gX6 5y39Xm 48J4RK 2j2jNv OwXX2 VPHXO
aKFnh 1Y7FKx 1X1cnC P4Sp2 18B3yD 17HARe 1IbIq7 m5u1f
1QGOgU 1Bcu69 14tIpf q5LNt 19TiCC y9J9r VMJjp Y4ZCJ
1QsMRb moooL gmQoS Bxmud 5b5Az Adf96 6XpGV CLBk2
R89Qd 2Erlu CmKeq F84Md Dof4a H8D1O 5BjUu JItRX
H1UUW BlwQB CQQBy DUfGE GsheD C7IZA FeBlq 487f2
9yyXH A7C1o 1ldQC 4MFzy 9uhkI 4CMg6 4xtu3 20Msu
GCCw 1Yyg9 uk0s Jqxx CNAh 3PPVu ysY9 quuJ
1jTzi 1s2rZ 1wI8K 1RFGn 2yZm 1jfCw 27fMP 1WWPo
xXOX 1U2Kr 1D5Lr 2IKv4 1WBhR sD96 1CWQr 11jWt
1FY8G yVAl 1rfDv OIBA WGlK JV3x Szs CirZ
100000 480000 100000 8 9
F8kOTGa9D 2nhtL1han 2q0DniB4H 3O3xWBC8Y H6f9BkdV LpDHKgI9 NrlPYo7t UCysQPSk
Bxsl0zN6 1j0O9JrYn 2eY0D3cj 4MvWgPKb 7bDwncVL CFkIApeF 22YmE0sx 4QEMkwpx
9hRm1Ujf G5mGCZi5 CeJMUWxB XFVRWUtA Ne48AkP w7Xueun 1OQ108kh 29AtwKPj
2tGFLCaN WOskdDH gi4pCvB joAUSVf esubijl 5ykieoG IJhX2X8 1OCZArJw
4fYFx0Xq 3UKTsMPQ 9pGmk1Ih 5tuk9Cz 7Zqwvvf G8TqH27 LoxL5Ez Z94cSM7
nWx41z5 6NXTfuz 4LmwWzZ 88ZOpj1 ECgAYkH OELxeST 24SzUuw h6o6Hj
8ia3vZV MgAyZtd CJ5vgRR GfNLDAJ fl6JLDD 1L4hAr2R 184s1wXX 2B6aj4qC
LJiFdX 1elsPp3 1pvDDL7 3w9UtJ7 5MWrjT3 8ZRvhId BatDwJ5 1BMR4c
15wlNYP pgBQIB 2KrTRBV 38gNicb 4i3KpIT h6BgWO iggzRR w5xdnp
sDxcF1 pgvGIx 1CbOSbd zSEd6H kMhoZ4 3CcUdwQ 3XfpWD0 3i6QwG6
9HFwY70 HhC7Wje Fr44CDK MKrYDM9 9McEE5 461WSp K15iCf LlUkhR
lpxQG7 12tEkL1 1eiJC8B 2CmCMrd 45CFVz 5KQYls BMzrHt 9wV2xR
PIuKpx chCgSx teV5mB 7VmN11 2YUkIs 9w4TJ1 5dmKDH F5YK6P
PAnynX FEb3Ph EPnzJ 2SKjNF EvSjfJ Pdxbmv 5DyZmY 2sEFWi
PZYMdN xexbmb sV3uHB rXOOUL 1tOx8ZB 2qaPDxv 2pAiEDn 24YiBUA
IKCH4 LgR49 CBiP0 3DcNrj 3RnFez 9I4wIj CTaX6l K7FUH9
P5mFqF 1bYI0G 114WfP ZSY38 29lMoL 1bqpCd 4lRzIN 6ChgPZ
9xO5Fp efdCV 1wbCuF A5yXk 1zSqPV 1BM6Ct 2M7MBh 48v3Bv
pWRem 1Q1BGD 4e2Sl 1T8u6X n8kpp 1wnHGn t4yVU 16O95D
U8Uk3 TwXli ao4ng HBJDl oly9Z 2tAoSO 5QKEdC 65Suds
5oHxNa CBFZhQ GBF5vq Hf9EZo tIftD
160000 2450000 170000 6 9
1Jp5KM K4Uzn a5cF2 2xksw 1nkat 8YpVV EdajQ 3vYXl
1KdPA 93LUW 2yftf n73b 3lb1N 5Yr3I Ze6j 2ojLJ
xSCM 1mixP 3p250 2Kpzx d8BU 1FKYX Sggh 1gz0z
1omMY e6KC 2PC3 18JvB ObcS 2qXo IZoe 15SA0
a6QA 1DBGF 46B8 AkYN JS9M EZkD 6sUH abXd
aFVW BBXV Nh9M AMVM F94d BsVc DkpK NgR
3RRO JMJE 82mb TtxP F51x r5Gv JSGG J5TC
2TjR 60OF 8ER 45od 1rq7 EeyJ 4TMo 5jKF
8aqD Dks 25E6 5INB 2SJi 5gU7 2a53 1u2T
4qFx 1xx2 6Nn5 1Mwf 7YoP 3KfV 4cc O4Y
1yA4 9yVK 2j0R 6oIX
350000 70000 70000 10 9
6oLg77ELv M7wUr8bs 2ylzUPqQ8 1Shp5WpvP ECSCkdD9 1CLomuSiL 1CJVJr9xt P6xqJgra
ZQUQWFSo 7RNWYOiG 7XQ8SXsI R7XVQgnI R7Qm16OQ IUx34FeH 9BIWUyb1 CNygUktV
COm8UKFN 3KL1M3WZ 8ptGhDL1 3OvhiPVv 8pU3EXk9 8qrSFj9B 5xTLVMuW 5oqvDULw
2wcWizSo 2xmz9Wu6 3nQxv1Fi 1FZnLdOm 3oElH4Ra 1GSxOBwO 2WQtyFuM 1IhrhDj4
2W7N14XG 2XSWPnJc 2VSI2hF5 1aShaHRh 1YpFO0gf 1Z0zWjlz oGApwGP zPQhUMn
oyjZoFX zV0uek7 OLAMd2r cMZIxHZ 1018AH7j OsroQNd cC9UGY1 PipCMCf
c2EAkDx cq6YaO7 ch9OXT6 YLYAByC LSNIjAO LZC1lq4 LJhZoCk BKSBAsE
LQPO68K BPX0TQK D5pyI2c 64WmAsY Bgaxsim D8co5hG 69Dipl6 7pD90X8
DNNu3mc 6LvWhP4 7hp5EJA 6aqO0eA 7eBR8Fm 7z6aKae 9EfzX2j 6NOMVll
5qszLZ7 5qcuFBV 3bBJBjV 3bfsR6r 3doknaL 3buuwTz 1yfL7QL 28iRP4J
3eFh205 20S0CST 28YivwN 194KPw3 1HXF2if 251qoxR 29QRzO1 1AuYnH3
1GK087J 2EI7CKb 1EDEkVb 1DTV0KJ 1HPorQt 1CZ2WVh 1IlU3Vt 18Zomc4
14I2bri ibf2Uu iT4qFO gdaHge PZnI7i gWJS4S PfOWzw PyFMbQ
EiGPhi QFvgi0 Pxfyvm Eo02Um Ep4IkO 8tG2uK QWNOLM F5HEt6
EhUzxG 94HZuU 9Tyftw Fvnh6q Esro4I 9NwKhI 943YNQ FwHoVg
9yVx18 8QSTHw AQbNgW 8IloWK 9U72vw 4jAwPJ 3cSNSf 42ZasZ
3u7K0F 2Z8QAt 2crXBn 2WBH1B 2boiMv 1WAsNB 1Z8AxT 2Zf3f3
1WPsG9 1Yu6U3 vTIuB rR8pz 1a26Dn 1Xnu55 vkmQJ qoEHT
Z6Mh3 eQMXV 1c9CfD wTd2J pAmTT ak7wP cvggL 11sMDr
qTSUV bWgcJ ZxYzj xgkvf fTbSh VagD7 hCim1 VWJN9
cHh9V
450000 450000 32000 7 9
O1q5nu 6FwJFw 8XGaK8 2b6L9n 1Rf50g 1xBgmC 2ux4My S0LdV
m2hjV MfRrt IUtL4 MNTYa bCQSm yKK9M 7ADc7 3uekz
AmY6x HqjW5 6KgHf LvaUe 1ThlZ 1c8wA 5w7t8 BmSF0
Igcx0 4L7oF LyXl PKZC 3VaZx 41auF 6Apgt 4w2hT
Az1Ky 3V7Xm 8dq7v q252 1Rs5X DK9N 1RYys 2iW6e
4RmqM liXU 2l40 52g2 KsX3 1xeUh f7zU 1JJFJ
2UkBL 1OmPt 1xZss 2Mcq6 2G8BI 3tZwL VEhf 2B4Wg
dbSp 7VEd FMUD 2j4L GkAy fYKS rbfy ZLO3
KgLw 9pGw 1Fq 9ljp LiRp UsRN G4wT PYcl
QPlh Dtbs EWsb IRPW ko6m awXW V3Hp TJ9t
V1wj tfRs 3rvN JLUr 3Pqb 9aOX 2VPw 9lg
9ilJ 2Cuj 3xbp 241Y 2nYs 37yf 2Mu1 2hoJ
3CAT 3Xc9 3mVh 3ud4 6283 4gAf 45Aj 20j7
1VVO 5D0Y 2Yfu 4PdG 5HXa 2UiB 3Isi 19Dd
5uLR 6DWL 4PZI 2yZC 2whM 65Wn 1UH0 16Pm
180000 200000 5000 4 8
719QZ 2NfGP 1NURB 3o72e jz4d OHgf MYvd 13ftW
bK1g 1ae2f Dxf9 5Gwb 3sVf 4Sar FvtO 7IBO
84mc KkFT BAwj SFzU 3ZER 23op 10YH 1CmH
1KCF 3Sfu 1AKE YTq sji 3Tun 1RCD 1p3B
3bM4 1iZE 4P0l
900000 150000 150000 7 10
EkQZ0Klq 7PGwfZQM 6IHoD9o0 1O72SMpQ 1Cg2BQQA 12fZrSlA 12iilngS 16Sk4VgA
vmwPFmk ml6Afpw mq34cgQ fBnp1Y2 fJtH7OM 2XuU4oy 2Pq0ulY 2GBDLaq
2FsO8sW 25Q8ziM 1uN4s8K 2537n7w 1uKE8D8 1txEuQ4 8g2RD50 7HaqztU
66sB0yy 67iZSMO 58Q7gX4 4JVBT6k 59oHa6u 4K1lKze 3d6PJrm 4LhcQxQ
3dsJEme 3fgaVbm Q9LipD KebQ0D GFjoU5 GLkLJ3 CoQkxt A3pykp
CxtkRX A75K9D 7uSXh3 6D8tlD AIXW1N 7zAOjN 6EAmIB 8AsQgt
6I4N6D 6TdxpZ bkATiq Vd8d34 QUbRnW QZ1ER2 MEnJ86 IenNb0
MM6BLe IhacEm FgUAA8 DBNnnM Iqewks Fksh5w DCqUGa B6NSKa
FuuQUk DI0Zte B8NBng DSHhOq BDPwxo BNbiLq
2000000 300000 300000 6 10
25eFP4X4 Z8dhQhW VYzzgeQ 8niYsPc 7tdAg8G 74raYXS 75pzMQy 1zJKyD2
1mQXDc6 1ajrEyw 1b0UXz4 1QX5ymI 1R3a0a2 O9jDLo LZupgK JFMMs2
JJqzSQ HExb30 FPkuvw HNnJv8 FTWSXs FflO9q 3nMof6 3NT6na
30ADy4 30xbjk 2g0dmK 2NKkoC 2haQUq 2OAgim 27Qcwo 2QPZDm
28xRdO 2C0eWw Ol7uU Ls55c JG4v0 JO1iY GyTTQ EwAO6
HM8YM F4rLM DKpuI BzR7K Fj5gK DZnWM Bzmac EWHn8
CO5Cm DX4uc
2400000 2200000 190000 6 10
jE7m 7de2 Fu6y aJf7 7CA7 5q8a 5ylU 1QfQ
7WdX YwIG 1pid 2OHf 34Ge 5bV 4t0M Eqy
lH r7F 8GtY KW49 OIc 1CHL 6Xr 4K3k
3mtE UOu 1R7k va8 3Td8 1Y5B 76q 1DE8
1Pqs 3nd3 9Ame 24x 1eS0 IZM 295v qPr
26g5 A15 16M 9Dj yvn jFn Sjq Jf6
IEr 1Mvr 12IO QiU 4mR FzN 1bIG 2Af9
bGX 1APL HIh ewm mdW 1zRW 1ypU AUZ
823 GIu 1NoG pbu 14kI ASk NRA UOC
YN8 h42 2qx 1wk LnK iLk Aov 2lw
DVM 4Ik 9Ql H6C
66000 220000 78000 7 9
92ZJOyl33 48wbc1mGM 4Y0tN7zUj 4EjOvE3hk 1SwXHe4Yt 13GFGyuyA qe0Iwx1s 1PUZtbWRF
pB9VcGSK 1LWIyayRr Q85sFVxq EESKSNr3 5Zh8xqQV QH6m1qH3 OGwGl4LA BnqZwuIN
1FrmrL7X MjP4Hxr2 ARMqaJ5F LYoYqTao 63Bhlugx 2mRHhWnM PnNZUQ 3SP1KD5Q
7nlUIEYK 5Ti1ZDJX 2OYL049A SwBXhHF 1xftrlhI 52HftlLH 2AET59yq ZPik7DR
4j6DWr0l 1z8Zargk 4W8yE51T 14gtzNJ6 RuXSElH 8oCCwaM L8VM4mP qARDmKd
1ylNvwyZ xFN3r0c OSP6MY7 AWhstX4 Bs3l26t OAf96Df r6pAVH0 MIJ2H4X
B4m71kG 8lwWEgl nRDG42S KG7dC0N A6YnsNm kcHHEga IvRbtbV j4B9wsY
8C2BG6B 3Gmy1cO 1pJ4bVd 1FhOCDW 3Y2hCFq 9an76W8 MoFzE14 79Q9lcP
2oql7yW 1qxBT4X cbEp5E 1dJun8s 40fexOg 6FLCjC5 2cJ2mY0 1hD9lCF
VxWjtw 1JCCVLK 5evunnH 2LFqZai 1lMhVU1 NBWgww 5NROsg1 24YGWTs
1ZUquqB 52PLmiB 24W8rCC 4yhYndX WUGRFQ CsuaKn 9KOgR4 1CUgQd
7WUqRb ODSR9b 1HHX21p 2W4ArDf SR0Q04 A0i3bh 9YBXNE CYLqU
3CEOx1 858jTv FNQqcF NhNwVI 9jsIdZ 8NWXau eroEg 1cUBuN
5XEnrj L1GZDA 8fIyup 7hY38c LrKL5 4ccH81 JHkYGe 7HK00n
91g7dO 1nr3vs IiszRQ 6QLdS7 6xazuQ HA4r8g 7TuvnX HYnv4s
20000 55000 55000 8 9
82Qx0gFr Jo9YhGI 1ndvUdVt 1ndr22v 4PA6W4a NL0DcBL NPxEi0r 3LkxrC
O06ON9 vUQ8zS vRZeLA 4RMIgoZ 4TxRXFD 1VnYJd ce9PF 5xNBdL
5vKQyd ACGtj2 kYsRJ3 AEN92c kLBIXH ktKwCf Nq6Y4 DWFFM
FRhfa BWkgm 12bW8H 1dHIOE 14vD6T 1T5i7C 5q7VBZ 1P2d52
6H5F6l 6dcW9D 3wGvN 3ZTSR 5h5uj 3lQYn HSpe AW7L7
tOZK 8M6rB 2pDCE jpoMp 8gDEF 7Niue hJAZX 7lruU
ch13n biZMJ Nubt 67i6 126Gu X0ew 40aC 8TdT
7kEz NiWh iap zZ4M KViL gYOd mq5i 2DrG4
jiiL aJM9 1NhMG 19cGZ mU0h 2Nxl3 2CNi DQc
89It 4TMt ukR XBM Q2Y jvK 2B4U 6hk
DOI 4WlQ 1cXV 8oFl 2MBL 3kGG 5YS8 9XhH
UhDl 6S0k 7Tug 4S4C 4rPq 3NdH ROxg
4000 290000 290000 5 8
16PadVx Q8S79s 5pduEj 7PZEwB 28cAaQ FsjGd 9ziJM 1i0gAw
PV6gr BqCOQ 4rtbY 8ip7o 3JHHq GO4I9 3QRce 2GH5R
yyvN vzlt kRFi 6Tii e11m samK 1eKCy 4BZY
PzwM JGzW CsXm 1DME 82B2 2YFw 4UT2 31is
7Ery 82kE
35000 11000 11000 7 8
Gn38y7dnP 31SYXGxE1 sMz4jAGO VLO3d30t 92jDLjCY 2KaFTMxP 2owF6RcZ 4kL6z4WV
1MG46hFq KvhzuEP QS4aaFz 5xPUzYM 9CD7IYe civCwu9 AxMnnAc 2ZRyTLd
3S6KK7V hzYD1e C7D9L9 1EGgabK G1frdB UVGnVR 44S8VF3 18H7Pi0
F22GJ5 MIwNBd 3rVTmE yHlhh 7sHeFW 1TcKLb Uvx7M 3UzJuL
ihgc4 1Pyfma HHMnVX 4YWAXM q9903 1WjpIR AOZyy 2csan
VyHQC 4GwjD u2AY 2Dn7V DdSg3 2zAqW vsVR 7fGeO
1S15Z 1uFJl 40W 3b4a 2FIQ 1nQg 3zs oHR
83u NJN sKF u8p 4b2 B3d jEf 7Ii
EbS D99 631 83x BRt 5Nv
200000 40000 11000 6 8
4l21WU 1bc2GI 2Korv 29owip Ti2Xo WMIwR 1ULFxL oKifX
BElbl ksbeO 4MWL4 9HYND 4OzDv ziGlE EsKNb GOcjM
jeV6w KD20Q 5t3vS BEPi7 26fGK uxMI 3fSsq 4r8Z8
OzO3B 2QdkL 3EUqU 28QCO O5OMj 5PmJw 7pr41 ENxZb
67Fhb 25ykb 1bXF6 EQqZ iiHV zqOD 1olFX 1MTqT
4IrNU t9dN UG4V 163j3 27T6l 83Oyy mFsW 119jn
B5PX 4zltO 1Hjv1 2RFiU 36jr6 1NiEw SGc8 3Fdj
49y6 27yI BQzK AGdW QSky HaZX 2vdx 15kX
3L72 DK2o K8Qw dfjW qCBN BxZc 33Gk FQKG
F9Zg yhZP 6rCx AnTs 2coS P7wv BJl8 NsAB
Moct AmIL 1PPL 1KIp
40000 160000 18000 6 8
1Rc9fxlwv RUqvJy3h 9CLgVXNW 1ws3J4TP 8A5Vnr1F 2g75bjWG pfWqwFx gA9C8zR
A1j5awi CD8F5qe 29ZLwiQl ifFLmza E2Pv1MF 46adYAs C2Id8ah 39LUpoC
nIb2qh 3KPt0UE jszpMz sDJmAh d7k5HkJ C7yELqM 3V0hr77 uuVLBW
CTlnYN 4k91L1P 16SzX1m E0VAnh 1J7kYi Wc5Xfw 7w5PWl 1R5k7m
DYiJRP 2Z7tWs 76nQxQ 5vpsuhV 25P8dZa g7W4H5 Ck5TNc 3SH4Ad
dN3hO X5aZSb 9wWneu 39GZcR oj2eO bts3 DNBN8e 2OSZVl
C223M 4mZZO 1MXi6X AcUKM 6OJKQ 1NKZSk MxyXV 1792uV
2PLR37d gozTAC AsbJEZ 2CZfuE AFNHL BVrl7 8O1Qe PvEuZ9
6EKZXW 1IeK1F 4luQi 7pIFk 5VR3X 1LVAZZ PCzmo 6o5D7
Vh0K xjbj gXPG1 4gxNg 5DqT 3KtG C0fX0 1Mmkl
vkBh 8O9IF 2elWg 7i14o
80000 80000 80000 7 9
1o63VRqlZ 11GtSEjRy ah3HXwsy NE53gZIB JJYMJJkJ 9eL3QVHZ 9yZq4aM9 6gHM7ZNa
6OINLgke 4u8SmlKG 4xgMdqzA 2GRXqOsS 2LEDbgTa 1Tgs1naN 1ZS6Hmpd 1OhlPfwJ
1OmAmCtr 10sY50Zp Qdrkj8d 12fp6A23 OVdW9AL QauwuFj FY6COLI HR267DG
GyJuxgU HJNI6Dy EtVT07u A5DFXIA ElcU3rI ASBcLza 46E4CFu B0fUHvM
3MvaLS8 3z6fYzI 1oytMrx 26MAhxf 2DkGh4h 2E76zK7 238MoQz 1ndeCdn
28cxPHF 1lge6Z1 13rFuD1 Nh7uQV 1k4hTHL 1BfofuB MUdQGv 1G4ho61
AxALLj LerVdf 8jt8cI 7kEo1i 9EcvLw 9kvsuQ 9JvxZO 8FN6si
90Bbu8 8U0JxO 7l2ev0 4M4cLW 9UOly8 7UHEtE 4esSYU 2rOjfY
6upf9q 5a5c8w 2TvADE 6BQwE2 1D0mtM 2MUvR8
80000 480000 210000 6 9
T7IJIi206 8vC1QrXnw JSenVIdyr 1fi7HHJx3w 2CiN1ZYbq 3MG5rhHn5 4sTCtHtD7 Jg3U3XsBY
IXrjmk9nW enJlFvdtR dOotdHJU IkaQquPb dsYNWhyB dLspAFDh 3WCQOOJTS 331YC9NEI
2QKQSHAg6 7YuzBz5yh 5nQNut1nF BIiAqTJ2i J2J6eHR 3uuWhRuJ 66LTR3SR 5f7rGdrp
4CjBRFIv eYLXvORG V9XdnrQg NlaJ4HDQ GYfM6BpS 1EuEYNGn1 vL4E5T1P fMbcYS3l
1ioKxWJBq 1K7hj0st0 232CXUSRh brYJTIK 1MzWf4d OKCHXSd RpD5eGZ NGojxFZ
GZaO8Qd 4aP15wVi 3OFzjagO 2XWYqlBM 1mPGwVKO 18mNwaOi 9IDHOUet 6UOpuirv
4aS5Y3Tz 35bFTe1h DLjroioG 9MjMsHNm 6boKljGU GVSOau3b BytIl7eL IEQWhMhQ
MpYBI03 7MaNnot 56M5xAx 3aIPpO5 27HmoPV 1FG13jZ ingi7r qh9vIyQ
Qu3ryFc HbSgZGQ BGuYeRk 6S6KQtO 3CUPPB0 1EwHTvZL hkNYubL SwZ4EpT
INV9huD AYFMi7P 1Vb2jzqw wZKIHJi dy04ve6 PPqe8na 1bbeSHzj 1967znYr
oLh5pJJ 1RlyROGS 1HWXZQwu xF2YbQH
1200 950 250 8 6
14UJm5yG5M A5bNv82fH 1ZZoOmLHg ivcHTyPgJ 6tARIwdW QSEpb9a 3jiPbQYJ 2AMcdML8E
MtQsqolP EaF0xc52K 5jPiHREP 1g1UEriO TWOST69 BeP5RCS Ib3sQQcp 3t4tQUBW
b4Uc8aj 1L4ZHYkRf CmwvYegQ 6oX0EKNid Qi6hXBX 7tn3FYU 4QCPJob 1thHEDI
Vlv0oF Fi7CdD3 Nm7fMr 7YykXrR 3EUcsnE 2BYj0XPo t7qQCBp Gm7io9Z
J9mIlnPg 55lGtzIl 1yqcQFSH0 4EhlzrP 1fFnh4c Y4X8F3 CfwU2w 4iFtUL
21VerY 7fm533r 307TmQa las6cd Gemz58 6jORaX KnH8obZ 7DGeCXc
vul1T3 KdNAYm 1QVAjDJb NqR4TZM 9oAeFc 7YpXibH7 1YH5PJps g1CqraiX
YZaYNN B1be6y 3yye71 1mNWva S6IyL FSHQa 2ZVhH sb6mrH
CsnpLI 5qYTAz 31lMQy V0kuD SmCw8 1O1fqIZ 22WsYs 9xLhPl
5fCO0o 1rHql 1RpMOrn 1FvxA25 PFSOuf C0c88a 5rvJGCo 7lh4ekX
1TpTdxN 19cxnEAa ZxxFMwb 8VAJTis0 2z66bh 1846BK OOBX1 89O9i
2zGqd qmi4 Kz8t 2yp4 49BECh 1iZLho YYUvx AazAK
4BoDf 1H8di 98CJ 5lSzlt 30Fq6Y n9sLl B9lck 7T7uD
1pfrc 9HDyO5 74vD0c yh9St 49JQk FSLUd S4leJl NOfWoq
2NJi IZmct 2eFlQLf 1VoNnpO 9zSWu2 Hdhi4SL 6MuTxrO 1nsQIHH1
M3BXB 6eaaM 1hDrz m95o 5XcB 8lbm 3PGk 3rhs
2dvY ZpQk3 A7ObG 2QYgZ 1Fo2i 5BDR 7eXi 1CVs
3T7f 1048o9 EVq90 3SsAv 2w1js 5jhA aB2g 4o9e
1zaGZz D8CN4 5R1g1 6iabI wGUW 1ZkTe 4k8HQj UdWbT
DvgA5 FB01w 4j5Sm CPreah 4f6ZJ9 13Iwd5 ZMdyq Sma0KL
OVDQOd 4xrssn NJ44TB 1ft6oVB 6JWfTSw
4000 2000 2000 8 7
22NOl568E 1sEGi4jf Riaa2UW5 CcPtwmL8 7HTj6KUg 9J9tu8kg 8xBVpLtq fzBmyMT
2f9DDFsL 2nZI3yFR 2kMpBqJ5 36mJcOEl 33wqMaNv rNvTt22 ZLgcwWk jnHZs0i
i44iY0Q prlFQuE veN3lUY lgLNL3M udnoO2m o4JRwwg 1g0zy3z 8i6Yqh9
9raOImF 9P790Vd BNKVJUf D17FIpt AexMPuv ChEKA6p EG35SD3 BW3AFw3
DglpCSJ C3AfDQN 1s5i4va 18e6Kok 1dWbS6W 1XSi0ho 1yCzmnA 2ILApNe
1j31Xm4 2EX2ike 2ZVodQs 2oCGLIc 1pM6Woq 2RXqWpq 2nCty4e 1lttahg
2ZHJplK 1UeEk8c 3z5YjC 9iPTNT BoVJvR AmzcXb ENAEW5 Hak9df
CacKGL GsKOr9 K6J9DN MSwbkv DUawuF IpLDEz MDYQjV OF37gp
DJQYL3 K0ffUD Nou5pB BVIs9j K4ck4l 7OkbFF 103doc ATLRE
f4BqQ ZJFk8 viZNE 19yNbK hqxlQ 16P4Co 1NN0yc 1a3xME
h8tsO 1G95HG 1YRPz0 1jGija 1qfOrC Q1Uae 1MXFmM 1jBrjQ
1qb5EE EXO21 1IrEjE 1s57DA 1O2gmZ yMWns 3L42S3
1000 900 100 8 5
2FYTw1tpkt 2NLRI2lYJ 2S6eqLu8m Z088VCjlu 8SHu3icsp Fwn0s6R0D 68EcvWdrK 5amzoby0U
1UvYJRBPR ZSVvbOh2 1dvRd0Nik 2WUprtz5K 1M06rP51n vibfVvQ2 CVfw3vG8 pS16xXkw
n8RfztwM 2NyraMJNJ 2UGpboZds 1vOY8Byj6 E7vTK6MR FoIs70TB 9764b8Uq 5ded8HUZ
3bOVXLoS 3ahC9OCZ 9FOZ3GHB 4uVzd6c VnvfGVa 3EsGZQOK AS6VPoyv 3k5oZ4q7
215TKGq6 F4jBo5vb UA9eOrux 1Q7hLMiq 1K9zwUCy pPrKNo9 VyBv9xM KLADWVx
CCF0Kfa gstgrx8 jTFLaaQ 1cBQXNT 4h7rS5D 26WRO2C IUiq8p7 1NgTpeYW
DJzKUWx 61ygBT 209ZYgL0 Lz9Xzbw Np1KLAY 23xaMUwx 1XmkzBVn WkOUyGPN
6mHuRgh 5XZWfYZ 3haG6tO 2KqPgQn 1Tsvwt0 soDoOL U3WVL2 4B4DlzH
31bVyAJ QNg4rG 1dZaSW 5xx8rG BEPkob VW3oF3 527025x 8wldBo
qNYkeo kvhqbX 6zkJTwJ 7QcDTeb 2rne7dS 1ak1eRX Uur9yOL FB8RK5w
5r2CEDb 1GqJar5u 1H0TedF8 5M4lMd34 M6XPl4 HxMK5o CpCBQF 8PTlUA
5SrRRT 3JqSgE 1qOUuR wYJu0 IdQRUg 788VDE TtniJ aL1Hf
Kfjc OGfBy PoE3B 1VlBo4 HC4kJW 2IiVQL 17D0Oj 1636uw
N1G45 VFajIY JjIcjq 2K5f7R 1a6rVT 3FuVXI 1fkZNFE ChMGaq
Cmdz8d FPLlMw 1sIz2Ug 3ObNAO5 ynirFQ RbwLn0L HAelboL 1miQGWIR
VpQRH e5Sej VAwMc MOSN3 FlhcQ AOmjz 6LKlM 3bHf9
1w1ig kK1Dv 5fizd 2TqPd 2gr6U VjIB pGyR 13vxU
s1W1 BjTWh N7VGR 1FdYB 6XrOm 5CPA5 2byIK yMop
WvevF t19D1 Hzhcy 63KhN fRhb 1H3ms 4RVKr1 4oqS
B6UpH 4BGt1 60fQn 62Ei4P 1e5nRI 5c46T 16aDQl 6Q8DOa
UpbuIm 4mB5c5 1c590IA 3dp8NmG O7hX2AV
8000 4000 4000 8 7
HmMYE9AYO 2wXNxYYzv 30NOzxyLh GiJwYlDG Hz60MhCM f1NhjZzx 1GkJeQiIQ 4UYR5RzV
4WJo3JYl 2kx7jKlW Bkjw2zVv 3ImTRn5Q RWBV807r 5pDhoyh 2fMziP9 pLt5cqx
qJTzg3s qI6sSdD 8SKG0Fd 2jTsumaa 1XUCb0dP 7HXC4BoA 9R06wyF 96JK4tR
3HmpquX EHpU3U5 2VN7Zw7 4nfLZx3 Q8cfkCf 1NP9CDo 60bNZQB sWiVRip
D3kiT5q 211OrvVd 1QgkKSD 1L6FKet 1j4qrPd epULyN 1ahk3cT 1FGbr69
iwHHOM 1dRkoNN yVrijF f4zfb0 3iN5Zaa 29f6Qk1 1vYpnEt APl413K
2YCmQtn OXcsoq6 KX0u5J IY1Z2d EhpDUl JYXgoL DUeztn DGDp3X
O6OR8B BVjyqt COMCKn IF2ifX ap4xxT 8NYEet 5UiAzd ELisvL
14Z3IFR 6mDFNZ 2ANSNx 25Ipdiz 3FT7yn 4BY2RTh 3uRRXb 43a2VV
43GbJr 3l6aWr 3gOuER 38DW7p 33C3md 39yxy3 2UuOmv 1cks0Z
1fHvN3 2WJEGT 1whqEZ rCzn3 2SndQj tbw34 1hW8q5 1eE5JJ
1hxr68 5RdjSs Nsi5P 2U1w1j DFQkyc 2MdLpq QHKwHE
940 900 40 8 5
KOdwNGoDm hNu6C0vj EkURhC9z APHJPwneX 1GEVu3Mc Jx5t3iW POSP6J KVummqNY
7a4MrCXc 4gjGTEfUy 21xDsJn D5rS6x 6YLoT0 yu5cK XVttvTT 91jBYUR
DCiy2S 8aVYh2xx 3QU2In1J 1rjT1WuW3 4qVaMM pZbJL tVra CHM8U
2tvMx m2Gs3s 4qErAQ 2uCGaZ O2PdN CTUTIwg 3c10uJk 64P5bV
35nUEbBw 1N1g8Aga cQhYQvTu CgwCV 4xNjQ 1bpez 1ZVU 4nry
EeG3 1eVRBB JWCB8 Fctf 5DGGr 15RFy FGFZD3 1T5EaP
14Cc78 7mehY 3rowscV 1CTQJcx 2Fn3Ew vOpRMTr SFyge8p AQKGJ0HP
E8Oa 93kj 2kcs dC9 21K VmD VZW 3Ypvu
1Rjpt TQAg 18Eq 1Whf 4zPI RmTxa 5gPen era
1jA9K JCAz 3sbVl0 N1kpi JNSQh 20nmd x9kbC2 KDnCYk
gWMIt DPCQPc2 7g8UXJC 21FEELBW 11oI RGl Lcq OKd
Pyw BXF BRA 5Cq 2yU7 1yDK Xct 62o
1Og 4Vk AEj hTSB I8Oy 5xkh fI7 IKw
19Nd 5IfMR 19IoY xsi OfU1 3hiS hLjw3 46njt
3zMgs MiGm AL8vCF 3sghQ1 8vgse 2CY3DGv 1TSvDl1 FUE7KLL
2Cd 1eq ea ep wh 1cc 1Tl 7N
V7 7QZ 324 2yr 3pg 47t 1q4 1cx
d1 NRu Ed9 3Va Ev Ez 1Y 1jG
4lFo 1xRN cnk 98I 1J1 8Xs ZlnE 7grp
OxV 380a Kup 4d7qg WTjq TnXR 2crd 133PH8
TCFDw 1Daz3 Bwi62M B97CBc 8vIqUq
7450 7000 450 8 6
SptMe8s AaOtW7o Bcne6KU 9EZFKR3 3b6WjwA 3wlQGoY 4JSLcI8 3FNeOn9
3WFIZvR 2VTZxHS 1HFVkFS 1PTr3Cu 1YCoA1S 1hLvQgY 10H6qdt 15SWEE5
1AgO4lH qNjffS th7rzq Xie1x1 NOja3a PXMXyc RlLlvo U2akMg
WLN2Zy LUtMYb NTVX5N PUSS7r RWUrgh EANY1k F3sDOi FtdBnm
B372ml BNxeDl 56kwMe 7bAXow 8TN954 9RWiVC AU9KhW Badm9y
CkEyFA 579LiB 5WZow7 5w3pg1 6KMIFR 6hWej5 4lRvv6 58UGkI
5U4NQG 5oLmXW 2QP8cL 2UstwT 2Xrei3 1lDqC0 1hfJi8 I3sA1
29vMNi 2KIQxG 2UNaB4 2eLr74 2oVFAg 2xp6Mc 368Y7u 1k0x0p
1uhy8b 26LXBN 2IPwTL 2UmjeX 2gy8AN qH25i tUvzC wanMG
ywR8q 10qS1K oRw5X ra7pF tvyFX vmFkB GI9Ry FYaCe
Ea1j8 Bd4gB 9P77n 5Gnap NZ4h4 QehcK UOzMm Yjj2W
dJipe iAb6Y nMNzM svJsK HMLVn IibQx Jwccx L1mdF
M55X1 MpP3v NSw23 GdFrY I5tN4 JZnfs KzyGo MO0Ok
Nb7dm 5P39V 5Yojx 5hYBB 5dLTl 5UwPz 5ukMC 6BnqC
6GnCc 6G0PE WADP EuSN 1wEy cB56 6XcQ 1VYd8
A72pA ApL6C BYzXw CJrNo D9oNa E1f0y EtoCO Fe4iY
GDhKI 4uSKX 5IXXz 5lsWp 6KQDn 6teuz 7TDCZ 81H9T
8Wvo7 1u0sW 20qSw 27UoE 2D1GG 2Hpt6 2IcLS 2Ir7A
1Wnmv 1dmsT 1juUz 1ony5 1ssXB 1v3e7 EVzG Dh08
Cpi4 ABRQ 7LXK NP7v OGyD NiRN Mfkx 5SEv
7Glt 8go1 UYF 2msQ 8mAx
23100 22000 1100 5 7
56zsVbefn 5Ezm5ELaL ic6lRGwv uZSNcZlq 1PURAtAxg 10ZJ2R4qA MgOclDj4 gxKSva5H
IbGSkgnD EqM6c94c EDQkelg1 CgSsVSQn 9oriqmvb 576pkEOp 8dvHRVMk 6r826y5I
3tACeJhS 4naZgiUr 2xFSnzgJ 2Ee0JwjS 1Xy40Xo0 1VqyHbIA 1OLXejSo 19CTLd3g
jRMtW9I 13hx95Kf yyP4vxr p8CSPf7 YBWjBhP gyMlN0Y ahFmvbK PiJh2j6
QFuZnFz JFuNBlL EIKpWb4 61aK9ex 6D9xNOf 6CYkuO5 5tyhAnJ 5BdnyJn
3tDzt1z 4fkMPPs 4gnf2iG 4V35dyc 40uYm34 36yOYte 3YgHWfl 3Rj4UuR
37kKqN1 2VRnBkZ 2eMDbEs 2RXs2kq 21pbzgC 1v0R1eP 1eAgMmB 1L5g2W2
917 900 17 5 4
g25jdl5m tL9Vzu3 dPgAPiD CQLoNEHZ WTMw5k FgocAk 22lyKC G5LnCQo
CK9PgLa 2pqax6hA F71hd 1iMpM 3an8S 1Mky2 7nPCz1 48CueF
lqoIJ 3dY790H 32pcngH OyOaK6t EABL 1V8s 42cb 6wwt
1L8Z 2jGEM W9gL khdV HfzT 1JjU1Y kgQuy 9Wnqi
aDKcwi Xe6jzC zo4nQI 95Y 2NA 2rx o7 3g7
48R 2FRe 6xx c8i 174q LHm IoiL 61aG
7Dcq 4U10 8IMK5 5gqpb 1xest 34UpEt 3PR01H Ra4BHE
24000 12000 12000 5 8
Gn1ogsNkk 3HlrfC3Rx avCnvXTa Yl9JgnNe 6E6qgYhf sYtNRyQ 1I0NQ5Uc 4t47GZuZ
rF4XJgm 6dj8LKN BbZgxXB u40XVo 2kVDyOs VcMi5ui 5N5JSSl WYIU1k
1H6eeQO 24p8az x1qnv I55p2D 12xPdP 2ElFKq 1sujJqd IEqRQq
nynmF 5ETOyR SGwQP pask vXv0M ANng8 4GjBU Fqr3x
8z6OU fjnhU
80000 40000 40000 5 9
dzUsVh5 6LtwXbb AC5Typw 1Br9wxr 1ydvh84 1cAEVjd 2YKdD1R 1UyIec
Hwh2nw Wqnsdb PABH5r FftuKi TKmZEw 1Ia2J9 8HjbN 2utAIl
3XzkPJ 53pO9Y 2RZM6P 41ExOK HxILB 4Db8lV 3qJKO Bbc6k
iyMj vfpS KRRcs LmGVr MwXgY WynXB 5vUXU IhNW1
DkQxj TFjzC
10000 7000 3000 5 7
IfBmTt7Lx 1cUmrl66T 3uJ4vKlZD 3sEzJw4wy 84WcS9GJ JPvSCLQH jsWmEZzz ItaK2pus
jkKxr0IW hM70w5Lj bRu092n 1R58zUJL 3Mn4E9ch 7wE8LjCD 1KZQBiUA 3FtpNVZO
7fWUQzmS 2y64Rh9f 7FzBKvDP 6enTmFFE 2Jd9miz 5MNngTD CPZ47lV T2aJwfT
1574Py3v 4em48PK BcwaAVa ReSF9ZY 12wrfqyW A0lfBF5 PFOA6Rh xreB0YJ
MJ48nPU suYBKgG n38mJtZ 8I1DkJ JSTy7J imkXSL 1emtfc9 3k2WDn1
8Qb8mJV DmjMRS aCU0Qc 1P6YvgU 3Fr9HaU 7JjobLi QjWqKV 18ebQAT
2jWCZzj 6J3SJKf trW1pC 2HaUwNa 5LEXNPM 1ssa3NH 4YTRmq9 3p4o90M
35000 25000 10000 5 8
1AhLXHC SsPV34 EV2Dz4 YdVqiX 4QzqJ2 6r8xPI 2FuMiQ 9DUxQb
9QaWNX 4S3tqE 1aaQB2 WODnW 10QLcy lkCOl 1HljlT 2GcpOj
2KVHDl 1AYxw6 15XrCk VpYcf eFTyY YxyJE 90p1I FDFoQ
1TWM2 EFJZd FFDTl TFmft PMa7H 5jOgU Atkeg 8hDwQ
64byf 9OEGv 1PkiS 2Z3Fn 58VfA 3mVqG 4maAB 5ByEh
E0GX9 2X2n1 5Wbft 538hD 6nJiJ 7bOlp 84IB grdi
2Zvha fLbC DKNJ Fm8M 8rJB SrJG 1316m IvX6
122000 90000 32000 5 9
11Ctdrps Fovo1Bt Friym7x DuRvXaj 5yJa0Q0 4gGH7Sq 6G5HEry 34eQR02
32lso5S 36fLtsG 1g8mq9H sL2ID5 15CjGRj 1DXtEDD 17Vl0BR YmZfpp
vkS8nJ XS5JMx VCo8nv gRGLC1 OoCbfG 91eD9g FmNd1s FSRB0W
I7591C Fno1Xe 5QDULy 8SD0nC A1rvHs A3quYw 1qIWa8 7ccMJQ
4Ige7a 3UBRsQ 7YiJ9K 571RT7 GaKgW 1Yp0pP 1FYgm7 mkCYB
l69ax 3UtxBf 7xkx3 1HYg3l 1IQTkl 1G4uer 2Cxr8T 8e35N
WT4Er 16LRK3 1LEU9h 94xQ0 cH0DN YPtFn IkrRP wtg49
1400 940 460 5 6
1OPmdkTppR 6BuWmJVpn 61mn5cm7 IFPSTiymD OTivnyoz NekJtia 14G0frgy 1BF2o2tZd
wycXNL7 3UA4U6dj3 1Keok5xj 4gcKSui 3ZCJLKO VUSyPx 43FdhLSb 5jee3kA
CAqyh6K CAK4HQRb 69unG1L ZzPAsJDh 3VzSR8J ORupwY 9IyWEK 47VT03
2l8mVR AxinCqz mr6Hfk YBNQBm 4HXSrF XWMTAyT 15flI58 1qQdc7e
1cwMf6Z7 K7oBsp 4pcAgYOP 5msDo7 1J2c4w 6k7fG Na8gt 1rTb9
NrkFe IrZAMf 3FixPa n5dxS sdg7l kkXeJ z0qWQ1 7CGlzy
3dG8yC WBH0V 34FMQj3 BsniWU DDF4UQ 9Phm1Sb C3HwAK SKsOtzH
3600 2700 900 5 7
2h2bUh5A FeHREQk bgykZQq uL7w8E3 14Dai8S 2E36pSE 6nwTrUg 3rM024l
B6VfAAf GJmwtlc 9CLrM6 FINFvI kDhayy 1pzQSEE JUPHEF zlLU8N
2QT2ySd 1JXVDr0 3EB6njg 4B1OXad mKYsG vWy9d HGy9S 2hFLT2
9GzDj0 12R5oW 1ozSpr 6XB1Hx HI00PT 3ZINj4 AmtoVS Pss6mW
FD21oV ZIfjZz iNmmCo 9yRyk 5NsRB AJgdG jjNFc 1tXnVo
4KWI9g 238la ItLXv zP3A7 2GaKNL 4s3xon Jbgfu 178bnK
2TAvPq 5AjfLu 1DaWAV 2dKnm3 5P2IDv 2kYNCY 5d5NnQ 5m0lqN
929 920 9 5 4
35AybkF 8M4iid 947L61 a6PNiz 58X75 5PXaz 7D1wn 1P6zPy
1OcHUs P6BxjG 6Pa8 1niK 3a2w 3Knu 19Ul0 15zko
1LHvE 7XrjX 6EwMH 6Glj63 41e A4Y 5BO 6Bs
C9o zkl Bqd WTr XRP AzP7 9XD5 AiS9
Okhz ZndZ lDlCI D5 S 7C T 1
Bs BZ yt Ph RR 18X 4ww Xu
2RG 2nw rb0 gtK iBc 8Od0 8Qas 1gl6V
1400 12700 12700 5 7
5MUN5h 6nBV4s 2dw0e3 2Ob9OT WqKFy 4dtJU 4ZYO2 1GTHUC
ULlpp ANtSk AWFmq 4M2n3 57Fyf IeHyJ 6ND2o xfHP
10SC5 U6j3 XOa8 FMKZ Um0Q UpYm 4VjvQ 2CI7F
qE82 rd70 H5bX 782m LEgZ 8C4Q 6fh1 9yIU
7Ht3 9fMx
1400 45700 45700 5 7
WhGJ9 T2JMj o5T33 1jC7j 2CKqC 7gSPE 7oNas 1wSfF
4QxRL 7Pz5R 7SYmj CG7hv CTUyf BTIn GIje fQeu
gJbg 1J9z0 2S4iI 1LIZc 2WFTo 2dpNU 5HJ5 D8up
LEhD LYTJ WfDF nudf XGaN onLx 1Gwez pn4j
1IUbJ 1LX35
4000 10000 10000 5 8
8CzZOA 2LDeGT 1ugjkA uKwsK oGgrx PH9r2 KMuHy O2y3
FJsik AQ90t 8KWpr 1Piav 4Hslw 15129 3kZCP 2r4sy
2Bv6A 4rrE TGi7 1IScb hNra 1n3zy 1xeO6 PuYa
dv1p Uq25 6MzS 2eAM LH18 8gNF H7np O5ZD
CT6N 1FyV
2800 151400 151400 5 8
3RDuEr kLdhE 1C0Cmg C593l ECqFX McjLp NBX75 2GgYI
2hAWY 2adVw 2YVPI 4TKUW 4q9LK IwuT QT7B Rz5z
Q5ZX Jy6B czDR IsCD fyKv o4lz Ng4 rdO
ky8 PEo Ymb 4mwb 13p3 4svH 4n3p 5JF7
3vhZ 2Ro9
800 20400 20400 4 7
2oNvHR PKYnW 197wQ1 292iH BOH2m 1wFZt 1tKu3 cl2
1GBG5 1PBD 1xaF 2nLx1 2qWj3 t4W 4hj6 1fr0
1kVG Dh9E 8Uc DsCw K0Q 11Iy
6000 35000 35000 5 8
2AsZLA 1HIGBv jqw7x ZHFgW Kradc 4Zr5X 3LTwl BUAE9
7Udv5 2hw78 xFwS LqK 25xqV 2Mlso 1saKI qI4R
bMUl CqYN ToHJ THNk 13SPJ LFND 9KKf HItB
DRzu APXU voA 9qs 61Xj G8Ks YhMP 4cDI
EBvg B93v
170000 85000 85000 5 9
AO7Gz6uN 3TNQsAch 18R5YmUs R2KSIkX 2wu5rGz IZY9b91 IDtxOtH LHkzuZz
1WbGPdy JgaNbC UOhyuh 44ZDFfe 3jQRUGY T5xxu9 JQ6OwV 1A0QuP
21luGA 9yGCnn h13sxX 8JRQEr fd3fXJ coRVwt 1KQRO7p 8GKDf0
4NtSEd 2DBMnf 4Ju0i gaWLG 2Kdzh 4VcLXs 54E35g 13WSp0
49oSaQ 3P7QYo
1520000 760000 760000 5 11
19mnO 1IByK c96y ZmaH O0Py JTXM Fq36 CFLA
Bs3D 75oG ABxW 74G2 8QXm 2sBn 3YHw 2fUx
39R3 1pD6 1kR2 19QS 2PVw 1W28 hnW 19xv
10Hy z9I sUF 1Bps pU1 LQ2 177g 11Ii
1NB2 1Un6
205000 160000 45000 5 9
jUoWgXL 5ME2vuz 9tDNnPZ 7yjnTHJ uxQ46F 134fosR 2A7ETlD 2mPKy7r
1jrmshp 10XBZQH 2Qv9CX 27lRYY 3HqROy AWooyr c3izU1 dLZVfj
QA5qSJ 9NoYYK C273f9 39pjfR 2cB8eD 18CwwD jp5Yx 1GME5t
4BAW5J 5C38XL 69b08H 6A18GN 3HnSVD 2fieBe 1S0mGS 1zFSnB
3X0wtj GeoRh 1ONaDd DeHmW YlFCo 19kp3G 1dJ2dy 1utXFS
1h9mLe hb8kv 16B9Fj 1MphHL 1T9F4X 19CYRV ZEfgi aTs3O
S6P3E 2uoYn YoAMt QcfG9 53SiH EJuME 8JHTT AFqSi
1100 2900 2200 5 7
iZxzFR9 DzJUI2e 57odWBt 5M9smx 3hVuEzP 1IUOvXE VqTeCf B1eTgu
1yLcA6 6NpKJT m6MKj4 I1VnZz 5f3924 2mLaeh 2qdFWf 1CWokQ
MwaF4 lusEl 1MuYUx 11fhig 7AyQh1 2oC2DI zs2ZN Eo2lk
Bw7KP cE2yQ BD66p 7vQnI 37cw8 Q3ez 4COYZ BXNCl
4dM2M 5zI2I 928DN apyQa FNlRl 5ecjo 26sKJ NQIf
1N6Sp 4xvZl 1eV2A s6rX H8Ti Z8eh F2yy gNJ3
dgU7 1y1Pj ASVW HhCI VXg9 1iEOh 1xUBr 7tA0
2200 2200 2200 5 7
180AdIgp1 LRkdVJXG 3f52RSXx 5SYY37gn y3dWGkG 6XELS0b 9XUHbKR 1ETANhAW
EOB6CGz 1OC4kVQ 2obPgHa 403Sab FLQb2L C3M8eJP 2LzGzdE EA4M2T
Tv4bsH laKKW edidQ 2C4MAc dhn32 2blIQi 1TP0qfy J5ifh7
171uZq 5KkGnG 2iNna AWxX5 zMAAJ 6SvFN 29XP0 6A3Ph
B0Zu4 IKqPC
960 1470 890 5 6
1mRsTPi AvP0kd CO10KO BZRRxa QOeeQ 9w49er 7anncQ AydAGN
FykZxS 9V7z7q EuofM 1qhjGC 1Ldl3V TunOT 2Vgl5C FDwXq
2RYhb8 bzY0t 7BSuTx 886X8h 3jSo5 FFiQJ 8bViG 7UaSP
J8fbS Lx8az 5ozob TcQ6r XxXwg 84rHi 9HwSz ev8eo
6lCNJ 2COaZg 1HecXy J5he 11oGE vWWb Eufj 6QwW7
b8mW 1ne0i uGO4 3buao c2S ECsHO 16UiH wJma
3uzYv 4QD8p xDXU b3HV 94Czv 7dan4 gIEIJ 14WZxj
2000 2600 1000 5 7
8CLAx4z 1ibZovQ 7P8Mg6 t3RTMR JPhzC9 7pTGbN 5Tr54V hPLcA4
I01V32 Wg1hYt 3fHtdY 2tza8w 11Dxws 5Egrj FgoIFJ 36Yatx
1FQaX0 2hPeri 3WYy1D 5eWbBk mvYlf TwZsL 69biT 1bCyk
1oWzg 3mW3w8 XQ2x8 3CBJz 5BsCI 6law1 IP9yS Fq5Qn
EOUP7 UE9SY sV43t BtyUy 52ukm 24ATw 11jDi VlvA
sOxC WVAhF 68ASD 1A7rJ aqFH 25WA 6JLJz 33DJf
CO39 ieiR kvzw neyD 1cbpg 7b3d 2t7yh 5P7j8
20000 34000 34000 5 9
82CInPp2 JdN8txh 233ClLTv 1gDXvgY 4xMerHE RvMS2nu S7HsF4o U6XAg
O9ppWF 11k71nV 11V3KRp 51YzCy3 56amKdp 5hMUJ 4viBv 45Zzis
48fXWM 9kBfHE etvHBY 9fT4kW fGdLQi gRoPv4 2x8v0 fAaz
2v3HQ 2gIwi Rcslr qlWAh Sz8hF qQFB9 32xTXH pebFv
36s4F1 3Gbv2V
8000 11000 5000 5 8
K3lo0Tn 2HfSUhq 4ZI1RZf 4LbBu97 GwbahT SJWOOM xytNZB X5Hl5S
pp4ceN tNAhH5 20xzXi 2qZNSp 56MvyU Bq3w57 3G0bTt 5bRCzy
9g90JD 5iOKla AnJP7L CjmRsX KsjZh GmMgA Gbhjr pqFyy
24KEKL PdJwM JLkV5 rrqbA 1SO8lP WTgy9 qxcu4 1TFj9J
1A1586 1NH51x 1Lbrjh 1Q6AS 2yKuB oLJG 1Hcnn 9FzaW
EqgkF 1rUSF 2jmyW 2CV3f 7Aj9I 8tUiL 2o5CM 4vigZ
66G3K B94Pt 6TQjl 82KjE CHaOB 9l6j8 IVjjH VYpjV
400 4200 4200 5 6
1bC0K3 daBPo Icry1 CmtEN 6Mepw 2Ws6F 3tsLR 38H0u
1dXq9 eew2 14wWS K2nl oMu7 W4Hd HQfA 7DSL
Crrh 4x44 2qLp CBXS 5353 ASo3 2fkk 1UjF
fE6 1Is4 b9d 9hC 1VCf TMc LME 1CCK
Cu2 nS3
400 290 290 5 5
SozSL CpAEM 70ttk 4cFjD 2ZY4R 1BRx 2V6Ur 1FYOC
ioH8 4J2S dd2g 4kDz ligW Dw0d 8UYX 1i4x
6pIT UpQ 22YC 7nOV pug Ajdf 1EYG o1C
FGW bNe p8 9IR bRa 6T9 EIh xR2
6TI wva
907 1050 157 5 5
47f1I4XIl2 GgnHveF2B Dyn5J241c 3yhf0OKBZ 18gFKdP6w dXFe2J7j lWP4LU0I 1X8zgIHdI
diLnSzTc 7MtGytH52 4EPaIJ0B 1mNcLppq 1Tk3BMe1 2SAKom22 8EUBIzH9 yL1Jb5S
3my2fRCq NvdrmqAd GoKuiWDI KWQrynGv BAqpdHK 3nUN179 2JgRfvi 3DBFwoF
6bPRfdW PzqIwBw 6ONQjhj 2gliafB CW4Njb4 12NTHXi0 VH77Vd5 ZNJK8r2
1kDzTHpW HDjdapk 6i2BCk0W FN3SlZ 3ZoesE 1aHyNr 2Qu2TQ 518njr
BklQnk gp8Np9 AyztRU G2w1Q 84a7YR Nys9Ek 1iN8YiV c8V7Xk
S7dPbT tPHQEQ 3qrJ87p Vop8bs 1P46FQk BZMLBDz 5xnL1U2 K0JGSrz
1120 870 110 5 5
10gzckwNzQ 3lZ2GdMLH 56GlQMO7s WZfLTzknV 4xHtcMlJy GK1IrwJ68 7rLK2JwwZ 4xeS3clCR
15xkCLOjM 3BqBILS2B chHhdMpe 19wz7uWJS f1Wd8nJp BAmPCv8x BybtP9dr gMXVV0Gu
1GY63pzGb CMYxFCZF 1h0pzGyND 6IiYYmZiV 2OBvofuM 2uxv1LkY 1pgUJ39L 6ma98fL
eHiMb0o IA8ggAX 2GmDAoDm 3CSZiKmd 1AbJmoFs 1Esdj0Ib 2L0Ab7al 2GLjIIf1
EuHs65ZD 4XEMZlMn bbUcaCoF 4UcHhdG 3oA72Ri 2gaH2Hv 6u78ig dY9vZs
X0xCzT 7Mm2Fd 3NcRrJO 4YS6iy5 1eRMDti B9Bjtl 1tURu5J 1iDDTiP
3qjPegj 22kYGXK E1adoD1 3lRYoa9 3ekY2V3 Ebv1YmP 2Qmu2Qn 1BjGblIO
3000 130000 3000 7 7
17ppjC B2AXny 6zqvjp AbO16 7QMFSF 3xSq7k 7Y4WA 5JXCer
1WCI1y nm7ui 3GlrQW 23fUo3 1PGkAm 2tDkLB 3Caovu 1llw3L
1F5L1C 2C7kbq hIrT7 ZN77d 12XAvD jhDUG WmnLh QA0F4
Zlrca 19zC3f kCO0m UqzPN MO61w 173eKF bOyBQ K5tMN
iiqy7 9aNwy HjKIg ESG8w BXoSd 8nvxK 86cT7 AC9om
gEICt HRB5u Cak6r 9k0YI AloiB GxkSK JJvYS Cdu6b
9vRly DkPxv I83UE A5MAx 7fPSk B9m3M 1tdBL 5n3gl
22Ue9 1tqyQ 1X5DB 1VkGa 1cRp7 1JKUs 83qfG 2bq45
27qr6 1kb4T 1naA6 1dhOb RQES 3CKUx 2I5Ai 1uUKH
23amC 1Olwb 3RHoZ 2GxaG 1uGvX 2FLh4 3CTN3 1oVTy
1UYf7 1qX89 BlQY 1AG3g 8KHQ 9hPt 8Jng 8xzD
BLmI LvcJ zem4 3qyol BC5W AkzX 9AiI Arn7
IHKs mFgv 29ENE FNpE BmVd BITa GOLL VbRe
1PzWx I13G CiIp D1Ww Kxt7 gL4E Iob0 CxM3
Dibe Nnhz I5Bm Awmf C1wC 96o0 eSt 6ULT
3000 400000 3000 6 6
Z48fPr Fw92X DWPpGl 1sdNEP 1VDhS 4jxDb 4vA367 NC9St
ge7AL 11Okl1 h0I5 gZFw 17CeN 1erQUF 1vYI5 8NEgx
ET6sr 3cDhr Mmofn 462Zt TnFe 9RLB E7Pq FYFz
VVZ7d tNPC ZFlV 2s2aD 4hFGv Gkna 1Ll4p 7jd7T
TEev 1rcOn a9SH 7ul1 5u0k ORn 5Sfy 4DUq
7tYm7 EGNx AMHe 7x1B mbRv 19LbR KgnB 1AHD
Lrp1 2BNjv Guib 5tMX SIND 62z 6N0g 8DQ2
cfC 18St Ljg 4YU 6Hd 2JZb 1nLxz 1v5e
wKZ 1ZF8 2imX G7SJ USBX 3AqO 29bP 2o9l
879r bAi1 2QsW 2sL3 3z8R 8F4d xQm 2UwT
28Wn 2qtN 4kx5 5Iu7
6000 65000 8000 6 7
P5FV2 4vtkwz GoUf16 1B3ZvR 1sL4eL 2M8xdR 7clpVx S6X42
2bKbyh 3pyBue 2IMZFL 4tUFh8 i9vZj 4LLhHy 2LS1jH 3PvS4E
ASiTP 1rLZzP 2suDmK 1bZDpP FES67 8nLuL 1IhaZX UeBUJ
1DRikx DBOaD Tc28M yVLOx JVzFp Cae0n BnTry ndL3h
8gbeg efbiJ 1IUUGY DbUqJ Qijns ACxFd Z9O1W N1ee
JvBfu CijGz B0J9o AulS5 POzDY 6vxqo 672OB 7dZnC
A1f0V HD1Lk 48str DEcK2 fGQZ 6UEc5 Mal0q NMmmP
5c0kF 5KBim 71IFd 1kUMg 3wtQ7 30YKZ T4kj 6oiiJ
9tSHC 8Q91R 4AYsu 3PflN 2FMN1 8uW7j Br7Ge 8rmZN
337jS 3EwbL 9ldZ1 BHtXw 7Ufaj 1hOS0 7bY2V 75ixM
5bV5x 2AXRT pgYP AlQrc
300000 300000 900 6 7
g1ug7 9kM5V 9hqNH 1QGvB Dw3Ub Djf3j DUEnv 1DDCj
1C3vx 7y26 13nlY 10vf6 xFjK sJ6E 8MMb 6r8x
68R5 1X6E 1Vu8 2hc9 4LaG1 4HXJV 4CddJ 46dUz
3zTMf Onp3 OKqB O36r NfKL 2cLa 1lpO 1TZc
Sgn ga9 WUs oEMs nM34 mFMy klHI ipMo
gRwU 2iWU 2pag 30AU 3BtK 3LDC 3Wb Afl
CUx FKr kd9 W0v X8d 7KU EeU 6o6
ey3N ePsD dloj cx2x bxJv alnF ZQvX 4m5J
4iEf 4eyH 4cCj 4Ygd 4SRP LuS Hkq Cb8
6hO Es 1AC 32K 3we 5E4 At2 80Q
8HM zM Tj 1mh
900000 900000 900 5 7
7NbcO 2Yw3s 2c28O MMC9 oTQE phuk qkV8 7l2F
7j2P mKh E7Nc Ea0M ExKy FGAe 2QVH 2Q6H
2PJB E9Z HF7 8uC 3EVS 3Nv4 3VcK 3bcm
3gWW e0Z doH dPh dBh 2dp 3Yz 4g3
2zI 39o Ol UEm XYC aA2 bwW cnu
dGs 7gx 851 8I7 8M3 8XB D O1
m9 13v Oo LS OU OT T7 Lf
70000 70000 900 6 7
Fu97uzc 5O1iTLM 5MiK9xY S0Txcw 1kRJTFe 1kDyR4G 1k3UlNS 94oRwY
8k52KS Cf2Ru VhvpKM VhGcNG VhFzLi VhNY4O 2izdU4 2cxeJM
2YAYFS AcLAi 6dnIY Fdmtn 9T4bms 9Vo1Oa 9YR37C 9aklxI
9cdoRw fm7qC drls8 cNOJY bCcsa 4GC1m 2rD68 1fQnG
3kMlF 46UfB 3NqXt 1nZ6QA 1nuh00 1oI1UA 1oeKiW 1ozOz4
1pGGWk 9yOkW 9iMPo 9WBlU 9Nq8k 9I4qC 1VvQw 1De0C
xmN8 k0iU Wztl brZr fM5t k5E9 m8Z7 TYxl
b9hk4 buEy0 cajgI dC8He dhU4C e6R7Y ePRPy 15yIK
wsuw qKFm lVTy hNdI dajO KN60 BU7y 4AbS
22QT 7LSb BFar E7MV GE5v Ho7j Eewv FpyP
Gjnd 8HvN 8fEP 3ehH
30000 30000 900 6 7
56Xo8RANW 5DBnRS0bO 1tH563eIO 2FPOO9CPB 1Ht04QTy2 wExNt7EQ ReprYaHy lBcApB7r
RiBGnxuR O2tPmvys EGXuhHQ6 CKBveyse 9P6CUvWQ 5EusWYCo 93WTZ7Kj 7H9f5OVT
4hUhFI11 5OaAyICW 3oE7AkT2 2t55oLpT 20GWwOC8 1rsRdfT0 1dfimIAQ 1I0GuHyK
mqW5OvY 1Idx1rEJ 1AYkJHSp xssgeyX fMFhjmh o0rFsW0 gci3Y5y Ve6zvo2
TEhqAUf MkC68mv FbRZPru DltUFQg DQrx7Nw CdvRCaS BGgfDlC 98o7vIg
63YATMe 8hiU8OV 8J1620B 7Z74Stn 6NsQKct 4dl7qYJ 5M3CAjk 4xWNgIQ
4J5CbbE 3KIhjUO 3ABJWdp 2nr5HMh 2FjOBC7 1lXl24W 1SMACW2 uBfiUP
yikqE6 yf7lBw x4OE5M tS60by nCPo6a dYZE86 Paz0MC bMUjaz
arTxyb ZIXNxn WLUibV RbRHOF KZhLih M3n6Dc LNzTzo JykkqO
HcmooC E3je6U CVHTip BpExeR Ae39fJ 8oyT03 6mZhBQ 6BDnfs
5EcHB2 3Tqykl 2z4m3t 1dzino
450000 4300 4300 6 7
1JIJj Y9DT 1AUEe E15p TBSi pH2B kS09 5MOH
AQZy MrjD HxJn Pz4a MJIC 2Aep 33ig 7LMZ
5UAr BOZY Ar6t 8BwW 4tEv 6cad ia3 lrY
1oth zVP 2kza 479x 1vws 3LhN 2jmY 2Srt
1PvR yUa fbh LDk F9t C6d RbG UJz
7ni UCR pHy IU3 Ogp UXE 1sy NrM
1606 1XR
300000 3000 1000 5 6
F2l 3J06 LhqL F2G 21dU 8qIi 79Hh 3LbJ
EJHM Bij 1jcz 3Onh 3z2B 77h2 11Ch 44Kf
4pIu 25vO 7Icb rK qBi bHm 1T42 vFO
1Hu9 WtY 1HX8 1GK2 3UND EwK 1LTo 1h9B
sQx 2jEK 3iN G5j A36 ONF 6uE 7EV
MSR Cnd 1mJ Wm1 3Qt iHu 7GR 763
LMz d2M 2if 9bR 8Xq 9xU T9B 1lQ
20000 190000 20000 7 8
1RcJO80Tq YVedkqjN 6PHz7Szs Ai9J2iWE Bjb6xfTU 2D5TedRR NlOzwd0 40Vx7C9F
nJnEARY 15lfhayO 3PuTz0lj edRGRs0 6wZObD3 137yFhY 1Ic77JTA GWkRCb9
3BnJSWE NggM0V9 4pVZbAq 6HIblns ob7esOy 9uptSyJ 1eDWjls DwNeiZ
GRVJK LjMUw0t 4dmMICc v7bgYD 9enAn8 6vin1Q6 1SeKvFX HR6naa
1z6zuh5 QrhR8o ff0Gw0 9FKTkXv 1rtNwlk I7DU9F 2517cs RhZ2g
LbMx 4YfsX6K 11QZAsz D96Esw 28rIQV icHVo 1aRe39N LkpUvg
44mX6N 1Xiwqe Uy3eRG 76UYBX 200iw4 BrNoLh 2ZdETI 14lxjw
18t9BVG F2Lw7J 23W73S 8qWan BGVDt 12QG2 zCvB ewV8Sb
9lyJaI 28NxJX KI1Sy 9jT27 52lnr Fg4tJE 3g6TjV dngbM
Juu3d 2G6nv 5SeNI3 1LuCnW RjnpV 7U9jv 2MYec8 aKQr7
3sSQT E4Z93 3wAW6 gK2GM 4NC6CF 12VP8A 5COIl Moro
21TMI Q7NY BNV2 Ryeg 35FlXO m4iJR CFfv0 1Fhdv
1txqa TAr4 FqL0 1HSizV LN4pQ 2elml 2w996 Bai8
2HNyQ W9dde 81KJp 4Q8lw 1NMgg 2Cv8q Ems1T 5cOQw
1EEro 3AYcg 3epba HQN4 3RYTE 5Fifr 34lKO lPZh
"""

ENERGY_CORRECTION = """
912 911 1 4 2
4UqoOayK 4r6pxr 1pw2Ro 19NKsVgT HTej xIHF zNbx wxOF4
NGAqr DyV0wJM 2XiK 2Tam 1owO 1whY 2CSI 92rK
9ZRi 7pNl7 3E4DM 1r2raLv 2ei 4JA 3qM 4Wa
3NQ Iip Ik7 EDH EsN 5f9 fNp jGd
WgE2 E6LZ 7kFpEw
913 911 2 5 3
15G1fEqtl 3CmExXs tkHgzR N52h7ADq j1xl1 u87dB tG1bN udDP87
JHgD8m 6Z4D7Yq3 qlGp iDwh Yzxf edSx Bo16W FuhSM
FoCve BSfOiq 5MwGiN 1K4l2uVg chm 1IrQ 17e2 1E4k
i9W D8xO BGSm 8iJk A1Ku 2Aq9b 39Y15 3AA43
1XzDL7 12xsjw B1iHVkh tJ Xr Yz jJ iL
od 6ov DDT BMT Cft 7q1 1syt 1efN
1Fav 1Qft DLQE M0Qi MU50 2GTlE 7eSKl ElANyG
916 911 5 6 3
SRtVf7Fpbv 2WZN3udPE b7F51vGP 1ZovqLS63M 7kPR1oJS 9DXjeT2C 86rdiOIg 92LXGKBm
IXsuWsXu 1tDFdQYPzk 5xsyO1l 45oH7ip 3zLqgrB 3bIGbiL 1tDpKQ9j 2CBLTJfb
1v174Xlp Ff2hWonF 6F7JXWbL 138Ol7o62n 34ftGu 2QHIz 5lUGM oBCVi
1cFHje 18AAe2A lMeHgi jZFHIw fQVMnO Mi5T4DA PiiMcMA MLTTr8k
5m3UxrEw 1W7cIGLm KBCkjrkVS w7kD 1PVho 1OyRY nwHQ H27e
AiVf PkfIT 2uNzy 1ZxO2 4e8CH DAGuj 9TQ9Dt 6KEU2T
5wlIE3 5RKLKp 38AjJlh 3RwZEnJ 2yxLWxt 1CDfpZdJ FSVk3wF 3u4c5llpp
1kH3 2WmP 2XYb 2MRr 2DsP 2CPT 2KOZ 56Ly
6p6x 6WJz 3Qlz o33 1ike 1p6K4 T3Vv MQLr
4Peu qScY hdqU8 TAgMW QLn8S ODSvi EooSWw Fi5wRE
DWn5wo 87EnbvO 1OBVmf0 PSajY1bm
923 911 12 7 4
FavUVSStS3 9Uc4c0Dlk abZgYnTa AAM8lh2kQ0 fSdWsQV 1DAYdJOC 1fBOHXk2 3HWRyWJlD
3ummi7b3 3dRtMfjuMV BVAERCtz 5z5mJHuu 4JpJBui5 9ntTzJTT 1zzCNsZK FcXB37U
1tAuDCci 1YMFp8HFm NKcM2noL 39E5SqOe66 3sELSFB 6GP94ft 6gpkMi1 71ogNK1
8j8Ghov wROpHdi 111FgEmW rwmHLMy w2HZjpo 4DCRhva7 1XQcrvSP 2fjtAGpX
L7kQdgKD OugqSgvQ 1404qDQH27 RNbTVH H82KT7 AstYAH F6B84Z XJB2jD
pmHeYt 4PQ62Mu iGM3F0 7DTdOt 30moeIA 5OUf0EY Lawg9ZN M4x8YwU
6JTspD7 JzT1hC5 2ni5l2oW 2F0aSYpk 2YK09xVC a8qHVDQq 8EdASRnS mILdX1Bhs
3K3mN 3seoJ 4BgGX 4pmjp 6uMdB BUCLF HURqv 1NHgV2
1FPMBO 18R1ue 1MaPMy 2E8sZa 3DmScq GqHvIH Ar2IuJ 9GWiQh
HOhtZD OZWlnx 2J2kKUU zwkJBS 1scD4N4 2S7r4Yq V1I3rAx JZLsudn
O5DLST9 7CIfhhqd 1B9e8JXz 9Nj4k3ryZ Dy5D DI9P Capf Cxnf
GDbt ObZZ dUeB vdy1 3iPa0 2zefm 2NZra 2OTHQ
3fo9U 6WWmm 9fqYM kxIUZ P7C5d BYBOR Hqhsl moVZH
1FE1nP 5XoP6Y xuXD5 2IxjUD 2z65h4 6RcV0W Miq2P7 cnnqso
CGgYdH Y2BtMR AnFmllM 8YqCM5S 8oDgHsS 3BgTSk0w 13B2CQkm 3Usp0FroS
939 911 28 6 4
KTGPaKAOiC 92cHTVmbg dO8lXPK 4brjYBTUg8 F3fUBlFW 6fzDgiTW GhLKSVrI 5dlNAniJ4
O4GRajHF 4YN00lvYGg 18jVvoAFZ vCKzAv9f oojh9Ujz 1kC3rpqZj 1pgbK2mp6 2p5Y2vVCe
25iioYhDW qhI3qFGi 8WDK4LcZ 3AKyjVmCQI 10mjAONu JNuns5G 1AEcXRV FqLINR7
1h9Ko8DF DEfvey3y BNIaY7Ua BW67jz0a JiKAe2Nc TPtXTUJJ jrwePI0d bSycwys3
2VVYMVyj6 1YLiWrWWS 3JBg3nMS2 AqN3ZR ATexMM CPQLsK CJ0i32 9X0zUw
hXBsQf 9u2j3q3 3WsSpdf HAMB85 2aiYbhY CtlyI8Y 20o2XrBP 1lLjzmRb
1r32D6tv 2kAe9frx 3mDroCXE 6AbvRyow 64xM0Xsc XFaVUgd9 e48cr96N CYCmAukNm
CTHJJ BEDyZ 7G3bh 3m5NP JNZ2 3YzUu 9cWBd SF7Az
2BLu7p 2NwBux 2E6wLV 1ewJSJ 20BCMI oz1vKq GFGX4K 4UFAwt
MoQO1t 15roeE9 CCVoY5K Aaooy02 AdrpxWw EQpaegy Efl83M2 DxdqO2P
ZKYmgxv ME3r9dx6 C9OdthXQ 6ojEN8kwG
979 911 68 6 5
GOpqCXwh1 GMyQkOxF 3XN1vbqT 2Rxbk4mgT 1BxjAaI1 3f9hP7C2 wD4MwrF 9KnhIgUv
CdibGeRt 3h8wzgLhA 4Kt3Qhhy 6Njwn6hc 1RfLCj2U 4oCRB3di QcKP1xX dTk1fnA
dHuwFx7 6TQOw641 D4v1aUWf 8uTXUUrUW JgN10Yq CpyzysI El0XwUG 3ehPTCq
6MKoTfu Y0yAT7g 1aLewJU 7vvNUoI 1TRl4GBH efe8cK2 4rLNBbZC ifSwHv2
3dB01qYk 5AJCKMrQ NkzZYuex BEROe0 TlEatN 98aLn3 5rXq0W 4HwM68
5Aj56u HBW9p6 2oqusIh 2IJYd0L Vl0sMz 1MjNLgJ 3JTjMjQ 5UsH4dV
2s8glVT D89EJ3c bKezdQ chzjEmP 2x3bu8w 15JmQmat 3SMtBbnB oXx14LXu
2wcFLi awVFk DS1aj 70BjP 5UBu 1MhqS 2R2E4 FvOPHy
5JU1J4 3JgP6 13DKtb TxJ5J i8D6Z 175Ga6U hOIxWO EmKhqm
1xS68f 7GRLps 2qTHY7o 4A9focG 1Au1ha6 2CV6Ndd 2hzSwQu LE1Xd38
1KqXPar 1GfJCEfW Us2N3Q6 N1Cw2ssg
1076 911 165 5 5
2tQVg3tmU 7F0K0xGi WLic3Fx8 1BPJD1Kql 5odMCL7m d2dSb5U8 B4vGWg9S KGwUNNIp
LXDP4urd 3HbLhZQg5 9uDU6D8k 87zVoA7E 8kNYAMph 8UxLLkZ5 4yCSlkdS N2mOuZVY
IVMEscUv SD36zbyh LMCZPyor 3lUDqRGLU 6etuuyC FZGptKc t7jph4e cwnjPqO
AMDFBWU IOp2kEj pygjDUv 1suour6O 12JpRkh0 175PdAaJ 3rsMiVmZ 3lyQAo0g
1i3NQ9ID 6UrJsQna 1tQCX37PH 7guslBe 5wQ8OQ4 8GgC4h 20apCtF 1lIbnTp
qJ7Js3 J6ngOei JNwBEDM P7Nn9w 6u3oiD3 5lrs2Bf Tglu2RY poagXvW
403rpiD QER2oNx 3Eqycj1 1M9mMKgM 15OT5Yct 5NCV0fn 2GU5gtWD ecaydA6u
1311 911 400 4 6
IpuG3bXl TggJuSN ATLXKEcF 43TUDh9N oF9zctZ M8aeHvyH QTUedefF 4YOmIYR2
15Ae9FXz KBBe86AN fCs1HF3 TsAKtMR JiCQyvF 2PQKkVb0 2Usc6R87 duwW7WZ
6BAHr8qD 9U5m8YjL 922G122M dGzvOvtn 1rV6hK0 3kcHIpD 3SwOdGw 5ROshV
8jOSlkr 7SGGQK4 Fo0vZ1n 99RjBeQ K8neC8e U2YXvfy uuLwrql J11fEID
1pRe8hOk 1oSEI3H1 5ADsYsQC
1886 911 975 3 6
phQ4pHHy 6BXcKqrq 1NuU33Svy 166XMPI9V Y3uGXPm KvdpHhr 5uV3pFPP 1OVunBke
4suNzBXK 1qXzOoTj 3P1dui4 9l7pBvG PyRorDA 16HYlJ1Q 2L4QShN 534UIGt
CzGyU3F F8fYc0 2TA624I 1ochBK7
40000 340000 340000 13 9
2aGxt2o2W 1ASovQiSg 2NFePqOaV 1BUo6S1mH 6rpKINhS 1uXaTBafd 10NfkBbBR B2NHQCWA
bOCNz2FK rW9vL2XA xKzUPxcW OrygZ1Kj HxDOlmbt SkfsMTse cwIICYCz PldEwWeZ
g91zqUtN Pu8OHZJw 17tYiCWRo 9g49RXiH SfUdIZDT 64PQ6KDm fkmt5lAj PkuTeXuu
EFhwFUHQ PNIrauLW KVyzpJAz cnjpwtF7 Fmk45kvm CrfmJJXs 5qApS9BF PQifetr
6Gq0YhCP 528H8kLr YemyWami Cn9LUuKj 8oneqdhV DUAdJVSh DfWg6d6y KBfyM1fU
D7lK0DXJ 5JSEfy2n 36JJJWVi 5Rpug8T3 1HrrLWyT 4vC9M6i4 9YQNBfiS dkixG5c
2mKD5Tjx 3EOKQyL2 MNBHya31 4NebR7uW 5ZTOciSi 6PadHPG6 7q3BJYDX 9euHyfPN
8Pbk92nm 204MbuYA 1VZh0CFD 2SKiluPM 1MGOSfLK 34Nzmhdt 4a5JSgX3 yeOW7Xr
e1pVVOM 17KeRHea iMN7Ntp 1CeSBdfh elKv2Sz nW02hhl BWeRpmxK aTcwcyZ
3FJadBJL 2j11jII1 3rXAVfno 49XF9nfI 4SDGkL6r gG1TR4F erCPPPY 113KCkc1
vQQR9Uh 1agK31eU 1xIJojd2 TlaDhwm sZGnBzy gefxuMD PqOFY8D GzFPWxy
PvmfzrJ LB95Nj4 NI4tgbQ iz0CaYM C8Wcxsa KpRwW4N MgNI1go 4xAuJA49
U6mdQj7 1e8ZxbVM 11HXADZY 1bUC9hgJ 1Yl5GGeb 1y6EqCzI CsrJ3GQ Fci8kgZ
NM0pOQK UQORfF8 gSMPviF ilCzGup CO1o52T LECQu4h PfSd19Q 8p9zYqO
5RYtM2j 9vEg63c 1lPTTyR 394sAHb AWkrRCd Gy7ywyp 2qPLHMD kJNntL
8IVCLnC GeKsO7 77E0BZv BsazvO KQwGhh 1iCcwSF8 QsGL3BY gZt4NZd
KB92Okt XeRcyTm UXD7WI2 i216HFH 3RBpzfL 55IjONO 7Tzz5VH Ch8dAEd
EnYwxaY DdvjZoy 4IKSVcU 6m3opnW B7831hB 2ins7Fp 1SglgFY 3Lr7L4z
ivs40O 2hBl6VJ lrEozX 3px9kIw 5DYFdJ2 1Ej2rQ6 1PW2c3M zYnlNb
2xfStdP 38ozdV 2ZCsNix 1dU2Diu AoqZrY 18zl6We HuWdDp 2ZJPUdt
D4I8bU TsaBYAn CAxb0SL DqbRwvu 5AAePnE 8iCUaTp 7dAuFT5 CMvkJ2e
l75qjM 1Lo0z5f 1wHFnWE 43ADJy6 3xsooo7 3DUbhh7 19wElin 1gL8rAz
3Vyjoiq iFcSTs JOpsAF tv69cc C7T0nv fMq1u2 gyFWzI 14FRo7l
1FMa4cr MzRaLR SjnDSd LQk9BY Yu48Nk qEGjUm 5D3jB8 eUBcD0
OtCWPC FWL0Hz 4N0dSR NPpWxl EoIPoG EGZCKe febjWk R3GSOc
8lSFCb EikQym cTLHIA 613cfcC 3HE6nXm 37zCoYx we0tsB 1XieaDo
1Lr3rRE 2QsLxg3 7camhl GbYAAE MVSINr tGddLv jegnd4 W7hV1o
DuGs1W HBvRu6 k8gSKD 8qpLnT 3VFQDW BFm9nz 33EUDi 8TCiHd
DpKwDr D2c7BS C7MGec 5WhIiu 5MBSao 226MYr 4Nc0eD 98yLOt
B2MWn5 13msxh 8SFkLh 3HKu8l A86ySj N6yOk 1ns3Le 4K5gwC
sPxGN 33n9Et 3khk8n 92LnxT 4EnD7T 914cyZ 1fb6PA DANiJ
2Kwlr7 687SmV 8fSMzX 5FcsY5 oxgRUz TjnxHX Oi8A6K 5yIFEo
8fFGpl 89adL7 GSStps egozo 1xIHyp 2Fzgec 6ljQNE 4VTCQ3
2enuXX 1STAQH 1QpIZN 5C0nDc zyGhS Pkh9b 1CYAte Izohx
n1KGC 22aX0k 1Lt4Lj ytgyZ adJT3 hjhZt Fuwws 6TXTC
1AZHyE 1Dni0c FH8Qk mN9DI TCNww mrHRY fOYrE 5oBBY
DSdtV hIBqP 8QWFq 1R2zn VVLgg loRlK vfAFm lpEso
kisZm cJY6m h0BaX 3uUHd LhRRB L33yQ 1LKUE6 mTWCK
1CQrxw hZECn E0Q3e 2cpG6e
11000 300000 300000 8 9
6xt6fVLA 4RwPodVZ 9oc1kM7 2XqR4rec 6oqc5Bu A1e916V 41qqu89 1GxzSqIX
44PBbVd 59uFq0o 26SNNLA 1xIvvei OFQQQD XqSAI5C 23baqfM 2EuSDWz
w4tbNz vEcVth 8HQgCd CWfdJQ 5ojReh 10T8Ka BvnmHEN qIQZ7r
msi3fO LDbbI2 M7PIYy 37LN8u 5H0iVh 25x91G BGUsI 962hN
ga9yI ivmSh 3I64zAY Gaj5hI D5Qsv5 614Gpr 6bKq4p tywYT
1i7cJs Zf85R 25fvt 1weY9 38ynN CHfgr 13Rf1 Edary
6xk5F 3jWS6 dMKbt5 3ct2lx 2NOPv2 1BcQ2a 1MMAZ0 B6alQ
NnVFv 6dUIK F5de 3o0M 29CNw 2Sdfk 3Buf iJ7w
3Fzd7 1NfC8 TfN8 kfX5 jlEs HhLf 4GUZhq RNLIU
DkfR9 7uS4r 9HIz3 1A7wZ 2qmEa dmAf ylv 1fv6
QZlT GTW9 25VW 2kEf 5qTF N5Lq 8z6X 2XyF
62YP 4c1w 3XE9 1tSf 1sak 5umf wea
135000 1000000 1000000 10 10
9lIeu5O5 401xOzyT 3wiz1XLN 1szTeEIV 1tojzGqp 1vWf92h7 1uYfpA0X cHWruzB
b6cUKcz ZwKs6Hp ZgBy0Cn YTYKme1 XyG9M3h MaBqcVT NEgNcr7 OAXmsyr
NwCvAy3 PB7ZEJt QVwPVPN OgMPNyN QFjDkMH PSUofph 3eJcZRj 3E2drFT
2jzm2Gv 2jnjsef 2AMV5Qv 1UUhqQd 2At8r6h 1VDT88x iR24VL 1XTUBVp
kpFn4V pu3ejL 4RNdmj5 4ewr0GJ 4xYICCx 4u0WnZz 5IK7Aov 5jNFIW5
5AGYPuv 5ewDPTb 6CrTrL7 6n2hunL 5RUtG4z 638g5Ov 6hn7QXT 5jV3V99
6S7umtv 61WnZoF 8kMmGO EaW3zA LzdoPq LPfg52 UU5ogm ezWU2g
SuPeqI e2082c qzwCPU 15ZF0Ho b58WwM ogrK3i 14FGYkC 1L9jr9I
jyKdlI 10Dhx6g 1IBczim tMf8Ca 1CBcSKC 12t50zQ jtknfP m0io3d
pAS2rn oYxFiH sa4Iq9 x9exFV r655Lp wJTYkJ 12JNz8H 18p10yD
tjMBd3 10OypId 17mMQsN 1FgAlwV 1NeqHMV wVgdnJ 14c0m6r 1DPvJEZ
1MUBzMh zDuWa5 18owQCN 1IrSuEP 11nD0j7 1Cljtz3 13ziGzV 4iXxv2
5ECeHW 5zhena 5ug1NC 6mpSRm 7olo7q 6XpRZc 7fjppA 928BRs
AZcZCK 7D6oue 8g5Jhs AMztba CFX8cA EFD0By 7wTetm 9kLLe8
Bn8cZK DzbuNU GChPJu 8g25Gm Ar0fg2 DEdy34 FfqT1E 9OyteQ
BwSJMk EawHmS A4tkw2 CwOCjc Ae5lqa 3rkoMp 3xaNCT 48N6mn
45yH9h 4IJpfX 4X5Ivd 4Br9ZB 4TLE9Z 4ooGFH 5C1u97 4HZP27
4g0gIL 57ASuR 5bVWD5 666ogB 4NwvLV 4sLHsH 5QnlIJ 60R1PV
6a6vzN 77M6HR 4Szmid 54yT3d 5jDtM1 6O3OFb 70mo8r 4XQcOh
5G1oxl 5zq3L9 6iYp6h 4ZtN0N 5Od3P7 6CyyVF 4Zqvlf 5UCuQl
4WZKcr
30000 1700000 1700000 6 9
81PMlO 57evel 1QHYEA 3C6FXA fIfQj 9b5u6 A907o 1W8laR
ObJrW 1K7U2 17g5o 1M3UK 1fpGC XZrmI 9lbST 9SpJ
8ion 1ODuU T6qG 1K0ZG f0zu xXlS 7iP0V 2oJP0
Ib0o Jw6I DZhJ NYNy Ec47 HidW 86yE 8LvC
Dco6 LhBs oQ7S QBvl 48Rf 4SYh 3leE 1747
4FAC Qfc 6MEq 5E6s 2xGu 4daU 5oL2 2TDE
6lpA 6kWe
400000 3500000 3500000 7 11
138ucg4 NN5SKq QrPsJo 7pJmCC 90HVYc APCpAY ALwvUK 2drg1Y
33TDrW 3Xx104 3WHMhW 46q09Y 42qLCc iLdWY olupC wdvCW
wNG4c 15oyF2 1GohTo 15ISgS 1GXoWe 1FkaVy FFyTw I9LSg
LP5jM LAJKm P3EuU TZktY OOqGu TACY6 YnsTC RuT8K
XnSPs VjoJy 2GZS2 2QAeI 2iVB0 2hkXW 35UUY 3WuC2
363ns 3Y1Za 43FPK 4d8tC 3bqEo 47dUA 4gAj4 4HAt6
4pVYc 56m88 yiwc 1EnEs 1VSFO 1UP5Q 1nSoG 29Rok
1k5Ga 278xk 2YrDe 36PkU 200PA 2Setc 32aOu 3k2Fy
2G3jE 2qmsS 3affa 2WhNc 3HkEc 2oHy2
1400000 12000000 12000000 5 11
6Xr8q 2jjKA 2J94w 14DvI tu62 kpce jUPM PfGW
L8uy IXam FsNk Duum AutK 6jzm 5eom 45Zs
540W 3eaY 3Hru 4ZZ8 38j4 39sG 3R4Y 2ftS
2bhI 1gxO 1xaU 1UWm a2A 15P2 Zxq FvH
D0W mKp
140000 160000 160000 10 10
127XNfiTK w2ZRxzmC ER88kTbB 5CLY51O7 5ZBnGJyi 1gliDFDx 8fTs3SKO EnmGLaIc
5unBEmo1 2nigm2dQ 6Qz506CK 6AwOGk6V 3UFM3ATL 5GoaPFeF 2rWBsbKw 1Gd3CPMR
5fg5EFV 1Ghbpc4N 28fda0f0 PE11Klf 1rsuGENI 2TsAoNAy 3u6iMD7s 1oTYmmcH
sqisD9U 1G7Lkvz4 11quCoun xdGCrCm jk2bGD9 rFzKH7G 1EUQv3pJ 16RzK5xk
1JptpSjZ y1OYb83 1bO1ZYmD rokc7au PqLm5EX IzIS1tj MwfJ5V A7Ozu2O
5M1TRZa 8R5UxtA LkOLqNT VvmURnK CRTgqvO Ml7oiK9 TtDrqaU IET0jCh
S9KJcNy TeyVWtG j5qHfYU N20OZZb BqvnJmu DrcjACk 9IRg3uN 6xL3jYa
7i3fTov 6XVMZAK 7zagD7N 9T0jFeC 7ktwyF2 8NCkyol 96xqHpQ BhaUKsD
6mxH1k5 8GW8sPO AymMHil 9yh0D5C B6QkqZt 8XHruPL EtPP9ip 8jJ2ViA
4YdZdyX 457mpkv 1JAlV8S 80l9p2 1p4Ggei 18i5vW 1SueuuV 2GjgerC
JYSoXa 1Yz8ESp 29ZJ8GY 2ztjvHj 3X1KBKs 1BXcRjV 1zZ5Ivc 2vBj1PL
3a03A82 2I3fUSG 2mpVQJT 3F2sB4c 2j2frGJ 36AzYDK 2pKekye 3pE2hAq
29w5fnn 1Bp73WC 1IwbraO oC7Omr WrPVSs j2iYD9 Vvj4hQ VCqH3p
WWGZ5S a7yPUi WpVAK7 UovVH4 bfFgGb fBUtvi SCcY3z T2BDbm
aifXuF fDnaqc lBGYzp Yk4wna aGSqIf dUHWMK jKahE1 ViWwcp
YR4Qzo ed26uV haLpg2 fglrON RwmfAj hNLG11 UL5EJU HeuT1P
GDc3yz 6kdtE2 1J410p 99WTRS 1oPeUT 3O3oJH 5d0SYM 13Oye1
3jHzCf 5A0uL6 7TTiUh 7YExyA 2Dsg6N 4pJ8U4 7JY8gl 7nMybG
8Fjdc3 8Hgcbi 66yAgc 7NDu1B 7NfRge 7lNqtJ 81v7xm 6syEm1
6tGdBm 7otW7d 7vXOHo 7kS4ZS 7LcoVj 6ott9i 7plAwB 6rSPi4
5WrkGe
32000 850000 55000 7 8
ADv11dO 5MwElaR 5Tp1GtC 8qHwI2f 2VA0FC8 3BmXMxT 10XMtbg 4ClpxKy
21cH3KD 47CjFrG y6mdtt 1eG0l7C XVlum5 Yw09T 1hPHWzx wLuSHQ
AzAeUn 1TwUSfN cQ2zIg 1dEmmON G3bt6m hEOwYv GQ0LfM VD1ju
4LMW9V aYoApa NVR4h5 49WWCC 2h7LUG PBPd5g AUGRbF 1pjUTW
Sr9Ge2 BQ8LGF YIltbm 1xeUZb DD1iu0 6JEwNb CCFhk 1sI3ji
1YJOnP 9gIMjD 7xl1WK 1URl3r 119jWn 1OggOA 5luqr3 25ElJe
ON1mC QHgjn 591nP5 1mIJSW NBb83 801vBZ 3Emmmk 8ndgTJ
BVYjf 2WMoax 1XkAhw CQR3v TARWH WPV5a ISigH 1cwjYE
1pId7n TpADE EInCm MPwcN KuiAC yxyPG RaUvX FlEz1
EVB0w 4HoUF doZkM 1EC BMCch BMPA wRLoO OB3OB
68xrA 1YX23q gXhvR 1QXvqm 3y2E2 DaTUG B6CHd 2MzrS
3JHQ0 4zeFl 3UQSE Y4VX 7nKCJ Cj5Li 4SapP tTfr
33gQg 3Aotp 3je5w 50vY1 3d3Tg 1bZdu 2qH4r 18jlQ
7Drb 3AgMp WS6F 3C9q4 wvwR tBrN 38kYD Megt
yLYc Ou86 65ZdD 3eJXa yRaF 8x2ef 4RbCq 6SkbL
100000 480000 100000 8 9
D3Qb5B0ER 51kYyqdif 70YqHQjMv 2806ClGB5 iUONxatL yCorjjAH zE6r4Ven TCs1WRE6
WuicBIg0 7XCteDE1 81rVG55T BWtTEJR5 I9LafQmD TGHOIJel 41OTchJ7 8tE0n0X3
N95zR2yF OerO7CH3 XPQWvv2r 7eK4eL8p 158sdtnX 2W23G1aj 3b8bKqQJ 5Vc6cLyr
7YtGn7yB 159nklOl 1iBGdzJF 2MTat6oN 2FFXYXxn U4T3Utf 8BK9EJr 2tVaxJJ2
74nAbcog 9DoCQC8W 2UFyE04Y J3hXfxF KhAbAD1 hrxCcB7 wuhSmLt 1RqrJCMz
22Eycd8n GNXssav CiQ0KwH M9QmKUN aplFlDR vGcKWor b5xRnM 3vVuVfT
ERWX3kR nxtqwE1 Dq1n4l1 RHD7fpN 1ZRikTQR 2DGLc9lr 2xRJSxM9 18yBMiIr
WXnhqT 5IciH5F 583xhgN AnSiC99 Edfo22r MWszlWP V6fqC8T SjTJmv
2wEqNa7 2bqoQWP 62ksQnH 9I8U6NL DayjDKh 1IGqRgE 1ezgiQd 2oNque9
3GjzoZB 5cjLhWh 231hg0T 23OdlJd b3fRWF 4kwLySw 4YghFQM 6BUFX0S
LLJZCPe UvZcyAo fJwq5Ga KuJlTLa fJpzoz BNpGyn 13m1Zw5 zSqR1r
28HBB5X 2uj7Qj7 4LtPUkL 5vlim4V OJ1zTj 87a5zo XEeLwf ZSDEqp
19q7B6l 1rQD4C3 2WV8ejB 771fF5 126zYb N7Z7ph OSq4Mz bhxtoh
1Bq7HZx VYG9L3 q2RrY WMSDk QSgjJb VPbr6j Brp0Oe 74UipE
VDZUUb 1gHX9yh 1M6ULoJ 1ZtBONd 4Gkzw3J 5FV0myH 7Awocv5 4boRIdX
1JWCgz 3vcMth vCghz B5eKA1 BL1KQP RWkKw3 cJoDTX x1lWhv
1FmUOCf 5Znt4G 3HuKv9 jcgku 6gYjXT 67ISXl E7THrt LtFfb7
XDL3oT z1Zwn 3jgek1 HWmVv 3WnKl5 41Nj0F 7BKFfd GD9fzp
ysePq 1d50tN Avk8U 27av1r 3ZAFur 6RzVIR 2cBkAi 27N8er
1ftgfx 19e8k 3Zkb4n kMDrN 1My8Ad 3cpPhY 7bJZSW AakGgK
AoZjte PMJ4Yg UuRppc gAXlmA ZTRIrM
160000 2450000 170000 6 9
9XIuoW QuU6F 4hvPX4 10bb8Y C0IJJ EwYuT 26gvGw XJnbR
5DvRo ZuEF5 4WtQH 55MQt 8wzmf rRGAK 3Jz4 GGTRD
1NN9x eEv0 3IjLK bBLRU hpXH 1uPH9 1ntm3 4RxjZ
Jenps 2cmBW Nuso 5on4P mphT BdCk 29n1C 3TCWm
qVzb 1VQmu M2uoz NVlq 1vgl sunB 13O5R 1wIjT
6TQqc 9t4C qkFK Amky 1vpy1 4Yf5 77Dq 5yMO
E22u 10StG 5jli 1r7lx 15z8d 1XM85 1bhZx 7WGoC
5d07 3p4K 8myE x4j A9av 143jN 1iMr4 7KZ6
85hu MyxE MiIu Rm6x CI65 6Ily 7Cd2 73Su
5U0J 253w 4cVU 4e0O HQV7 FsVT 3ujE FtiA
Af9I Xi64 VX5s xltb
350000 70000 70000 10 9
4CRNHneY3 7cXpUWUug 1eGwvR8H4 33G5eeU59 3Qy9EFHiD ZgVU237r ZsITrAep 1zCNdacAc
1AWFWhsZG 1PDciemn0 1PRqaWef8 AoVYISR8 AxGviVKq qq0zPfJv iNhmyaez OhRfDEwP
OomUIKaP VzhvHN01 2ifScjMV WBqj3A8f 2ieI7L3f 2mpTQb77 N2Wdk90S GEHe28mW
E18lQL2i E4yBgKoM 7LDF2opc AFpLFqj2 7Qbk3zww AIKvNGUA WotVDaq APBkQrN0
VyXYzTM XSPxWbe 7rrKkDVl 693EUNVR 4Di7putZ 4FNEjefn 3moCrRpn 1psMMt7J
3pAtDsph 1qajY60D 2nU4NGuz 4PeAl0v 1t9tXxTh 2p9UzoMb 408ysPV 2s5bQjlf
3Dr9sQV 3cAA4vZ 2GoS3rXS 1hM1fITc 1L42w6Uc 1Lez6C4m tYvFnqa ppiJZfi
uQuO1Ac q7UEtIk N3Z4qIA cQR4zMY r1etXJu NO2YXTG cf2Pp6c GLfx3m
OIZQH90 dL6coRK 2yGSJb eJMOqFO RUTs9P MoW15Z UAmrnFX NUwUI9X
HMLJaf3 HVafgCz DxgYyWP 8wrZwU3 EC9SePz 91RnmAb 8oJNczJ 3VJXkZN
9I3t4Wh 8uwxp2x 3WSAMpJ 6UkT6nt 1JvEe3 99k04hj 3bvBLH7 6aoOkCB
1bYgPI 3qomfLf 6mUAni1 94Aqmo 71HxEX3 H6jWXU GRKXyW 4I2m8lc
3Rg7fY0 2fwbZvQ 2hcUdSM 1xSQxkW 1bBVqKY 1zzvBL6 1by0wy2 ycKODG
11HdzEO 1f06mEm zju5Aq 11dEzLU M0ig74 jejiqM 12zlGrm 12saEFI
M8n4RC k9713C foh3E 15Qekic N3Qj82 lMidfw J2YOx PjBXws
nU8NEa 1voSMd pu2Ftk 3ZuLEr 3UMSil H9Q3Sl F7ueU7 CYgptv
Cb4wQv 9lSDlx 714bKz 9zAqIR 75LZwL 5sQnNn 3LLVM7 7LcK1b
5y8mdp 3NP1qf 3mOUXd 16JLkF 6H09et 3TEqul 3oL2QZ 1653rd
2c1QmH AHGod 3nmOZP 3upu6F 15Eatp 2gVm6V 771w1 48viQZ
1AE8Cr 2mY8DZ ESCb 1PtNkh 2zEQkz ADUo6 3BFy3L KEeoe
Je5Mm
450000 450000 32000 7 9
3CYSLe 1MnJhg 5tqLK 1CNmUj X92HM eMXz LRcAr OJay3
80hu9 D6amq PEgbw WE23 8rtw9 1cxDZ 9kwCD 1E2Oy
Lzjh8 PezF 8xxw4 4JZig 3WT9E 2LZr4 1S5Hf 1H7mu
Ra9q BxujB vLYP 8XK2I 5CA5Y QVWW 5RUr EFCIL
4oRDe 7h6H1 4XgQh 6I86m EoQ8 QOFJ wSql 2BFHP
sm5e AMc7 1GQBt 1P0rC puGk 107r 4Mi3m zSQk
4a4KT 4ABxd 13uro cWdJ 5x1dC 2yBuh 4DSAy 1uu9u
8PC5 1DuMS 12UOi uwIk Alh wn8O 1OmZs 22ROb
Bxvf HuGm Tasc lFtW Nfh5 MriJ GgSw ifeL
j1FD 7hQN 1Bldz Xc2r 1OK5i 1hXCE X0Jh LZcO
1Wv6d yWDu 1LCNB SfT1 CKto 8eit NPLK Di1o
NpFd IBiT 8kRT HCx2 2n0q FwZD Lrap I0FX
1Spp BKKR QiTL LLQk 3Ydw 2yxX 6pB5 ALOb
7XHm 6TqS 271h 8TbC AIfq CBz BhzO 7Ssc
Cek3 JR8z 6rj6 3ozn BDlS 8h1p BVdY 3Bju
180000 200000 5000 4 8
95uj I3K3 9ouI 73Fl 9XgZ FNh 2yZv 5Bz4
73G5 7EGC 2Ywj 1OsX 23U9 ep7 2Xrc G29
mTA oAb 2q3Y 30dH 1Ajl Gxf 16D5 W8F
DNa eOE LZi Wmk 2Tg QcL yi 5kN
25o Vn3 X4u
900000 150000 150000 7 10
n7GNOdc8 RKJmu6pm NI5JuGr6 4832J0G2 3eJFLl42 3DRxDD1C 3DZBL9ZK 4GsVwg6c
3cAh2zrQ 33TPuTNK 33nptQoE 2aCLhzjC 2am47L6U bwGqrR m5f6zE 1l40a9S
1j129Jq 2Op7FrA 2nxCaLu 2LPancu 2mgIPIU 2iJqJlA YWY6kvO T6UUrJQ
OUgLXY8 OXv3Uak KcbL6Po HKPkCRC KiJDGzq HMqKrp8 EYzjjY4 HUNaPVM
Ed9VbpY Em40m5m 2Q0AY93 1wyTUnl 1Z4UAJ1 1ZTibvZ 1FlnczL zvMcrf
1GUIJ37 10Dmz91 nBuO9D cljdgD 11Au7gH nhWGDt cxpEs3 op1L5l
dbGO4h erOqCn 2Noi9rq 20su3C4 1hJ0ZVi 1hXweHM 1QoclrI 1CjzzoU
1RFDl9k 1CvVGVI 10u7wp0 qo2n8S 1DVEeME 11EItt2 qwTsvK iJgoYI
11v45Ou rN5xTs iY3pwg s92oBS j2wqEG jsyCrG
2000000 300000 300000 6 10
9dXuqcbU 2dGljfBY 2MpGiEsk fFoEjMG b5agaJ4 XHelsEC XMXiegs 9PUz0A2
8SUWDMe 7aL4DEY 7blAKJm 6o7GHBI 6qbCkQC 1rVmw2U 1fpnica 1V0uk5y
1VQkSMI 1LQaDam 1CcuwkY 1M9BTNo 1Cun5dw 1Dqtt56 ILjibQ GUyLme
EldrA2 EqmV5m DEiRF2 Boev3y DNdeuY BsyNuo AZVjNq C4F4Ro
AgP7qY AtKlqk 1x8Dq0 1lO0Yu 1ZVdME 1aynkq 1PK5Ts 1Fhoaq
1Rr5yM 1GTNSo 17QFBQ znwbQ 1JqpZO 18f6zi 1092vS 1CkdDc
11qw9O 16NtpS
2400000 2200000 190000 6 10
fqVH nooO P51z LX2E FUQv U4Y8 99xN 9ooD
Fa8a 7UEY B4Yc 7Yqt DUei Dtap 7jB2 4JXB
2JWO 9Fu4 2Zdm 7gpz 2iWB 1zwa 3koB Efmk
6bXs 8bTz 2y74 4vZW EAAq 3aR7 2x70 7pdg
8RTd 4FI9 3x2y M5S 1s90 2XRo 36kn CaR
9LsV 3V1o 1vvh 2PQj 2qY1 2j3T 4Aja QAP
4M1V 77zF 33vA 1E5V 54rB 63se 3hA8 veo
Yve 15rR 1FPt 1clM 2AWJ 6w3O 49MG 1DXr
6NF 82C 2DWy 1ZS0 3K36 VGZ 1OvC 24mK
18O6 2Ela aQ1 Tay 24dC 33OG jHB tZI
2Fm8 1TnF Rp7 dTl
66000 220000 78000 7 9
1QxBcLZov 2pzNxjPz4 8WZ8LgENR 3Z30goOR2 1GG2vbU8R 1iq0qWluy 2BdPHC7uS 1KEJ3hReR
1HRLwybqC 1Hs6KkOd7 O2wGfauE KMo1VPjh F8RvAc7Z vnnCvLAZ Nb0bYdKK GQ6qAoR9
5zioXbNd MD65etRE EfrkuFvP KapHLDJE 5caZ5yFj 3Xog9aSU YHI3xn8 6nyemThW
HNAYg3uI 5KYcEkhT 35jFcdwG UmpYexH 3tHwmpW8 4tksPD9v 2wd4JmqY fZ5vpGD
4U2ZdvrN 2oHgJ4dK 45NnPniN yqMXwgo WNHmSJD CuTtjfs YLPnut3 1fX3YHid
4FpE0w9N udIweGi UDjJvBf HVnCTHK GyIKRI9 t34D6EH ok2gP4e UAJqvFT
HVKHYtm D60TpOt jqCJW1C TSS2Z83 EcJYF6A ep3zO1G SoaZxQX ahL5DoM
7G5VtVN 3SRHzvu 35ZeehL 16EcVwi 6DFpEXs I0we8hy lvCUG9c 6d3rZ6R
3OQBr5I 3EyzLkD i4Rnd 2h5L2Gu 94giqCK 5nFvWut 3ZZDybg 2oYn6J3
BvG7Cc 2PcAmKA 55G1gPh 3XnsOi6 2jxp8Oh E9RrFG 4TnGIHR 3PjysH4
2AmvCkL 3lClBDP 3WyUSyu 3Nz3crF S9gqwE BXYcpX GXSFrU 5E10xC
A9k5uX asVD91 2BJwabl 4xKoGN3 Pn5ToO BRebE9 Gqr6H6 752LUe
1YF5nt AdCpTF t6787V KyN7cM DMdgZ5 DpIr6g 5HeVUe qg1Zn
A69J4L ICX6b4 DgEysH C0mRG8 1rKWdu 7PsOml EzopkC DD2G8z
DCWIPS 4ByMV2 CK78sS D28Gvp 8KsQ6A 9515Ie EUi2gF 8WRuJM
20000 55000 55000 8 9
LH6JTT EP7NnY 4PbrTE 8hM2yZ 2JcD0r HmvUu 2LGCWt 4VbzYw
14FULu 2MRs0 xxTBQ 2ssTn 19Qs6K 1y2nDB LwaXH CTXzf
LxIPl hin Rg19Z PRrkp Dhi5Q NhJDx hcpVo 4OuyQ
7hONM 4K5l0 4fkOq 6XJZk 9GNde 74uqz DbImk 7QEik
CVaED 3ICC2 BzCxn Mrl9 2X6ft MQKw 2PBqN 2tCt5
1zeNf Piji qxYx 7BrTn 2usXv 5Adse 4jIhR 12RBL
51nFU 2EO7S 2DyZY 1R6v WLj4 MPcT UKK4 qaIi
4K50 K9Fm B5QK 7AqG erlA kIM7 cqD 26fQI
VHyW 1X0W3 1Iix2 FZZ1 1IqTb 16siB CoLR NRu
3isj 3AlY 21BV 6Amp 27Fk 3kth 2wsZ 1sKw
31Ft 1hGQ 1pw6 1DYt FuVT 5a6N 85VQ 1rfP
PbRT Y9O F002 38Jj Ti4 otV LHxw
4000 290000 290000 5 8
3J9CkA1 18wlHry 3KqPIH Jlw3H3 13L8g6 PXXTQ oOafU 49WMQq
FKxYF 6Yz6Z DMasz 7MzeY 5ckdB a9JmV 2MdEU 1A3Ik
2N990 1RD7X O2mB 12KAk JJVP ZdHE 2XGXE B3rB
6YT9 D51N 8QbI 2xdw 5eoD 23rY YFB 3orD
1qtm 2Jw3
35000 11000 11000 7 8
1AVJ0 rTSE 1P5xL YzJl 6SKx 1LBIO 11NOE 19NZU
C7Xj DlaZ 3aRH p7kT X9Kf rajH GiiJ NqXC
GLVQ 8HsU PZVA 1g7c MlbU BaCa RWXm Dtk6
34O9 hET BLTf 3dAB 78pn 27pP 8caj OxO
70Ab 2XT9 5uI1 81pv u2g 6j6 1OTk 3POm
fUG 2tEk hmu 1w3g 1Wuq 1RN 1jhY K5l
1TCe GeI GkN 1r2a Ejk 8po PQl 9UD
3rN 52p SIN 3Jz 9vV Lut 2Lj C05
4Cr 6XU 9sz M6 BrB 1Ke
200000 40000 11000 6 8
X0Gj 8Ox64 1RIjg BGzX 1bfXe 7iO35 4wmpL 6SyJR
1f7y0 W7mC 1isLi 1jbqM 1my0P 5QksU 1Jltn 76oiW
1S6fe 3vDt8 2Clcp 4tsR 9XjN 2QYt0 b5ya 3BV6i
3Cymr 19HZ9 1TGzt AtyL 1MIR1 13j52 4BSYL B2th
1aI21 1Ek2W 9dJZ AZTD eUGT 151kx eXa7 1Cz9J
1Wgbm 71mQ hMYn CBVW mI1J R4g8 Wk1K WjD8
QxLG 9g5M T7p5 1PdAU 4Kdm PV3A PXSb 7piC
1V37 FNXI 5T8e Bqec JUFg 58to Ggaz 4pJS
63YG EFeO 2K9x FJmW BRKv 1uO9 4z7o 1lud
1zJw 3WUO 63jV 5YEp 5Fjj 2u5P 665W Dtnb
NTX 3G4R 3kXM 214D
40000 160000 18000 6 8
5wRBLw 3cJuGo 3aS0tX 5iO9Ul 6zUrq Jq7Yz XhqzM 2wzpR5
1jf5vQ 4AF0Yk p0gK FtAFH BVeVD gfpG5 FULSR ADnmy
QtUkz 1ngYFQ gop2T 2KllHj 6njaY AJ9zQ f9fu 6aIdq
9fsE6 6vlVP 37In6 1WM4G D4Fig DXeEi 4eHOJ DlnI6
ozcZf DR7FY ykS5i 3cD79 s6o3 7iqG KPJb 2kpA7
4jLr3 vOux 4745X 1TKEj 2WX8n 3Y2C7 3YYRw hWtW
10Eq6 1u5ff 6ONup 1KUhM 4i4c9 FvXf8 36Zvb HOeph
KmMG 9OWj KtMZ 2RHe anQz 9mHF 10FBH O01u
5VDO 51yK 11cx dIWS 17Ale 3dDu uChA OF90
Ujpq QJkS mB7D aiyB RS29 3Frz 1RtQ8 gYs
sOKw 2fvLD JrMy 2fkD2
80000 80000 80000 7 9
1Q73RnR7W KDpbh76U WEAA8RsP FBZwUAit 5qzfyG7X AEfN3OXk AOs7VbII 5HsWTF5q
4255bcF2 1YBPQeFy 1RUBJgR4 2mOjaAVV 2vW3k2yT 1FWVjQBf 1AMeSf31 vxqN3wT
tD8fXcz KLI2Cqz aOsk41o Hn6JVaZ deI8aXg gO2kx00 DUqXram DASKGVK
CwSLTyk CobTHgG AMH93GS 3JtNmWw 9GC7c6m 3OO30Fc 60QicI5 2jqnQNY
7GenCZt 7dPDnS7 1dNT8vr 1TNN8mF 1idz5JV 1ekaTzv 1ZEYXjd 1NVGyMh
1Xp91Yf 1I2DIwz MAVS6L ayNAyY 142h38f PZbkOR gQcREK HW5d7h
weCwJo vTtdeS 9BNwYM 4EOFBs 6e8vOI 6sGMws 6sPMsA 6HjoII
60abJ2 6BvyeQ 65bVTw w2CN0 6VYJqk 5E28Y4 1BWc6m 1ba64B
3dev9E 1oiaoU 2ODoW3 yGzGI 48Pe8f 3NhJ2V
80000 480000 210000 6 9
3hNAP2x3b rYfaV7Bo AVoGJqRa 8Be2jFmxM 25LXIkkrX QSmNkw5B mLwjsbbL 3hDOL1TFM
6xUM7ALuq 4VZJmMGAV 3Hy2lmpD ISM43Qp0 AbM2bYro 3ac8gwbi az0yW25O tmtsD8gI
10HKA0V5U 18xygXFE5 2EHF7hOc7 1XKLptqRE DYHFudCT 9FjYHAp ihQvN8E hjBWZRW
ddMtioO LZHNiXD2 EADNrO3C CM7V4sfC 8go8SeN2 Rt2ijTa1 SmhQdndt R2aG0VqD
TFhpXiAS iziW9CNI NWnpF9jz WbHxiJb bk3uipI YBep3lu NskjP0m DRbXIwy
4qvBclO 1rIIeC56 1C5aHI8A 12WXB0LI m7BUMLI TOieGb6 36NRhe6x 2tMWrNzN
2et8S5h7 22UM8G73 3viaA6mY 4f2ODCSk 4btPVaI2 4NvjyQ1d 6oUwJwRz 4D9KE8Le
bQ8oO6T 5H1IXV5 18FrgFn Ephsu2 15vpuFo R95Axk Uc9vYN qtXP6Eq
JXZCVSc ChHqmKC 7L6B3Hs 306SVRq pSmssi 13Urb51J WhKHoDB O7o4R6t
F84d6Qp 7QrgYKd 1AeKVya0 jpzCHJy bu1pWVQ PDWXG4Y 1B1Rdh5t zH2gEnb
tbkHmEH yuyRzTE 1H8cIvOS SzsWbF1
1200 950 250 7 6
4QMZNlGf 1sOCm2MY 8wzvQUyu RJ7cv46E 16kkjSYg DQLc4gme 96b0A1Mm XbGmWQs
6u51vzde FZSULoWY 19E6sJPj 2VOLDp2V novH0GW 1Qixevb4 2FL3DhYt 88B363UP
2cxHwawN 2m71r28J 6ARf0pqx JBlOk5wj 23st88x 2hM43BA cSCowT mUfOWs
3h5fx0y 4StVK7M JPcZLvQ 2wXXxSD G4uo1Hj mYkYZ96 1bG5JyKS nOKd2ii
3eluqwIE 46GuK9WI DWzjrjtm 1QRqpRP 1BwkYzp oiErTo dfaypm EZDkN4
8pAj9W 3cx4UEd 4hiyeWR 2IOFOl2 24lJAfk Hn17ZU 8iV4SPh GTSgaEt
5snPDoM 8IFpVBg NS6ssjH lVnMMSf 788e8GE 1ZMS8rL1 107aO8PZ 9qiCBGCl
2pDbDh 1aqJuJ SMbLD 1IFH3M 1LgCEq gGXHO JrGvI 3oO8Mx
2WpzWx 3y2WK5 1dgVzg 3NwOZA 1W0rlS 6H6L4W 6V66xa GJuFZd
3nBGsp 8NhDom 1ITG4UM 1IpYbEq dMAuxP ldX9cp 77GGviK 6tJFkhw
rNWALE VP2yXpu LXEiMVw 24GpgptS bHxkL I9X8t BrZVA ADX2C
5Gm6m 2JqGk 121Pa S1E8 1c8at3 17Y3vv aTF3a WWOqm
FWybY 6QdVS 2gGeG 40TtK3 40Z5fh 1u9Kdi 1k7yIi jG31C
GRmvy 9X7TQB DRdhyL 6U14Vg 6ACsBa 28whoW PpbeEp ffH5qj
MUERpS NHs3ms 1gskuzH 1nAUi7v 1DGaGGY 9dYHH0d 2sKlQj1 wevU0k5
4000 2000 2000 7 7
vWHhQpF TFIVQmc O65HtrS BVR42Nn 9TrWqC5 7gAVMJF 7DKtFHd 4doYpTc
3v5MI4e 3Ii5oro 35eA35a 2ZAw9sW 2AX0tcg 1Q7jGNV 1ClDVfb 11WNQ6v
xCyI3Z nwgchd cHuiTr flv0P5 YE7SVl MuHcjL PYCFec MBzmiA
JWLrFY I7xhUW G7850i DLyNGe DRSii6 C0zdoe 9qxTu6 8Fo7Sq
7JGKUo 2ihgTi 4jzmWJ 48p2P1 3gDeXd 3OvLnn 34Viu7 2b1Oxb
2XBoWJ 2KGN15 1yT9XX 1TMoMJ 1Z7m93 1SQiih 1DLbhn WXgnn
USil7 YKiZ6 jssK8 fOrFi cQ4Kg ZOOrM XsVrQ UnzkK
RyDGo Roi9Y QAdzA MxA3o JJNDO KMqcO K1dCI I964G
9fq0g BiM2i CUVOU duTZ 26pLM BIPQ1
1000 900 100 7 5
1FRpMKD8i 6EV6NTgu 6GCDxrEm 2k6JFFVRq 4TWQvk1 AAOFI1ka cIhKJT1 I42hsS52
4xtUO3UX 1rt4dGALs 9X5rIcR5 F2VHx60x 2ZHq7gJB 5ALFpHWh 190Fw44b EX4CXq3
1gAberlX AWURSDNK AyDzyLM5 28lv7vh2x wIlJPtO VKSAtqW 32VgjQR d8OOuL
5we07rG 25NZuc3e 11zIBgYG blSMVp2 1yoot5cr yiTjZzJ 5DwYRifA 7bPhZcy
BbSflxjl 2KZlRAsI 1NcaU6Iy2 7F7WGGV 5ntYJYz VFMNB3 jMzieH a40PKY
bQBt0p ODr8HOP NqMfuU3 8mtDtBj QRfMSF S26YFx ca80Mxj 1RKD76EX
QSQlBaF 3rHPGuA 1OZpn0VK 1lJnucqb vJ004uI kcMAvJv 1uKTdpYs 2coapQAmB
JECVUo AwjmHe jXIXt 3NnbXC 1ZbTk3 1AEuO8 GEwdr 1FbY9iM
S7dO6G Hg1sty XPZfV 6AITRg Iu4WG 36LAWxa 2E4I30q nWIpnK
CXLc1z Ye7h9E 2Dke2IC 9D9heWK 19qZZge 3EVjTrJ J4ZRdaf Okc1rPa
77Q6U2x 8FQNJEI Tw1P745 TqBwcMOO jSU57 TGuoR 4T0DG 7TH7l
3pjqg 3WPUD 1ISEW 1H1wd 3UNtOb 1ofXIB WSAVf 3dftM
5Q0SR 52XLH gGH3 CcPc9X BacQHh 2yRqcD BAeu8 YbD7f
FDCQ9 VFXTaL 14BtsU7 GLf9ab 1jXEZn 6hlk2v MT3oW5 4Iwp9Wl
wfusVj DrjDMS 2d9DxMQ 6b2NRQN 3b8aqS2 tYX61Vb Exx2vG0 K1zMKNOd
8000 4000 4000 7 7
3olybWpU 7axkuxv 55UAeIu 6d3dYZI 6cgxhow 2UfGZHa ACUEvNS jfjjUU
yrhdpO 1ZDpSA2 txytIm 1CiUj2Y 2VSit9y B7HSVm F5CWUA JfSzLw
Ilf8Q6 QLtrHq nFDfAG DbPryy HM0SMw 3Df3EZ 2CfzuG 35fsug
3hSByc 49vwXs 4Qm9l8 53QoFk 5ijqW8 5PIbqG 77OqjS 86x0pk
2XmcTs KCzBAQ 8we6y JAdpm YW6xy PaQfy idVwC oJFw2
TTGPo w9cva qMYYy 1KgdyL TK4no 1YtzAy 38blDW Gtlsp
u9uYo 1uM6OH geAT 2lmmq 5mnn6 6ElIi 9A1sY DJJrM
9A8pQ BpMIW HHlaC Q1cb0 BI1DU BzXz4 GGweA V8bAu
Eb8r2 Bjubk 66ZzW Lo8N2 L9zVQ SzUKG
940 900 40 7 5
1WBjDNEhk 8qFzoxH4 chzKjt4 cCRwdHKT 5zRUYNJV 8uPwwGzh 5RXGsYjr DKHAzK3W
4GHPz13C 1xgwL0D0T 4oA9gbsC 6HeMOuwe 5dEmI5I8 C8DbIUDQ ADRRh5ED HMQarslx
9n6prs0d 45p7kFN2 30ULC4mb 2HBhjvASW 4Z6c3ae 6NjH9WH 8fOgA3Z AwYQlex
OQMJ2Xp 1swl3Iqc 10Tgt1y4 vvA7LJW 1zMxBNdG 2fSqOATp 1xQmZk73 3OIQ97pT
CIVcGLcT 9HIIQ3pr 3OMqk4D3v KsotKF 10lXUp 3RwpDI 8LmR3A CSQCRc
TnMFCg 3XHTQ6r 1IfJH2P 1Gxz8Tv 1Fo4geR 3npt1SX 4REopNz 5l2CORs
BiM95Ry V6lOAhK 1ND0xYhj 2wU5yrlH 1IracxUL 18lBWNai 3nAlUMPU 2mLcTYj9X
MOPF6 6u9ew 2i6Ru 1UDyZ 5is6X A9j83 OSFkB 3R1SDI
u2QGm mFVSo qemFI 1CWsZO 3dJVdW KX1T6A 5vNBjx By8W7p
IJ9y9n djMLHT 3vucY3g 2FJjtTY 1mrApMG 33TPyJq 8UCwMRl 2ws3Swq
7oWWn7h 1RyitFOR 1aYu9o1t 6MrZ4X5S Ckq5 6Ms5 4TkT 1iCX
e8w 30BE 5itW G8pG 2TWzH ZGCr Oyrp Gw5V
R1t7 m0Fd 2otYn Vyf45 1GcAP 4zyou BFaw2 EcjSu
cGoZA 6qyJRf 2IKy9v 1RTqDf 14ZWZj 5NHYgL VZChyx B1QfpT
DTNJoK qMVqRA 4gK2IQZ 9ANm3wh 3sVXOVb OoMJTmr MvRJnOU Ta2pL5hZ
23100 22000 1100 5 7
TxgaDZwL SFwO466 50JnTgIK 1kP6ofuh Ue7nbla I6lCJy jNCB2a1 CvYQNmx
DhzNJOS DbOKGf 7TXne05 4vP9ROp pE8UOv 5OOJ4Xg 4xySY7S 2ZfGbvs
19mlW3d 2rZnxOd cvGBZB 1DDj4p4 zsba6A r9j9Wa bAKHSq B3IFEW
SxiCvD lpDTUt ciBA0T MwZo8h 21uCzo YBBnP2 OgcSzC 96aErI
Lujb25 CCV8Rh BXNJdw 4ex8yZ 4Vp9el 42tbhl 37bzYn 1YVrUf
tb2Ma 4Dw7Qo 40mlDo 3TlSZw 2UV4HY rpXFC 3eXlvd 3M9smV
2ja4JT 1eZRbf 30kuPC 2cV5Bu 1tYoba 2LGNW3 1qpIrl 1fhRMG
917 900 17 5 4
4JVcy27CW 1IsUz7c6w oWj0SHkC wjcJ0RW1l 52tFmqVs 2gbyKkui 1LYcHKwL 1eaZJkWku
1IhWZnAZU 1hyozI10Cj 7eLjYFli Jc6mLKa 4fuwryIi 7WM2bRlw 97wLcEvr 4egltEpx
3Xfpx4fX rF1fa2Fy HM5wxXoy 1dwtJMWxrU 1k9yxBM alSAUE 11WeD5c NwN86y
L3NCHn 10uQNgEg A87fYMe Z01pQ0i t44yuBO 1o8f8AyQ 2SMvbMuI 1UOV1CeY
UlMWQUBJ 4lcVrkQP jARpDHtQj gygwt zImUJ v4Kvr 1JVXY9 2e66qj
3uIVJn W73ZyW 9pXZwo 9dbdDS Am5W14 hSwvR 9bhFPh8 3UHiNB0
6OKdYLg Ac2X8Fe JIAxk22 CwhznHw 6Cjn5fm RtMAiLT0 MFyXDUU4 8hyUOC1rE
24000 12000 12000 5 8
9SUQ4 3hQPE 2yYYO 1LkFw 14rXg 12nKY yzMY SlH2
MkMe Mpt4 L1tQ CpUY DRUs 7lHE 635s 6FzC
5mpQ 3OSu 4OSK 3z5O 5DTA 3s82 2cmS 1yNG
1yBi 1rgE 1Ipa 1Lni 1HYK 1OoY VRE rSa
h0 7ly
10000 7000 3000 5 7
2px9WbUX GKMqAA9 owlKiF3 bOWPw2G 13RNc9N 4Jpr2x3 CvytOAR 2q8nNH0
9y9iKF4 Ajbvh2B 1vh2Dl J9ZLT7 16VoH6t 37NeDMv 92bIrg nSjMqe
2RINPwg pxoC15 2PupD21 2gxL9eq WSJJU EkkIF 36NTCp BLQ9lV
WIQFDl QAcQV 222SgM 9Al1ao QjmqBy 2PDuXp 9Vuf5F PznCCT
B3szGI RNO7VM S8DIHL 9BXFc 4vGa8 BJaW1 ulyKP 2iOAaV
6sHsUD 5qtBz 6i050 h5ykK 28CjxI 5LxLYI 6Ysgb c9AEn
1pJPud 4S5hTV btVY4 1g5o7i 3uJ8BK 1Ykbhp 3SBOqN 2vV0yO
1400 940 460 5 6
KCNflmrX WwkMAHu D6IhPoVh EQ2wCRow 562tMDUb 3dlU9nZI BQXzI9gQ DMtG9BjB
6eAbis0l FsV64dKJ F3I9Eos gIHqkj 1PV45a62 1BWYyttb 1DU8YOUg 1p5PN3hH
5SuqkxwQ 6X8FCgcC BOyu6aR7 UeAeyY4q ZEzXR1 aPYZ6j 3dqJ96m 1cbPTC
33peJ4b sSQIFi 6R1aRFf AIU2Lty 3eHe6vq ECn2loC UuPNDUN PJK1598
1JiWGiJ6 1sagJxFL 5bdDmjPE OWkfg4 1r5Xen 86MgeG 19iR19 3C2MTe
8ErH9V 1IDupZk Fj32vv OB33TC 8JK0Zx KP6kk0 4Jtn6Zw 1AirnHf
1Gdq5Pw qz9eLp EL9JKEY 4ePAl33 4jeQG68 kdsxAe4 IBRdMBb 2Q5WcUKw
1400 700 700 5 6
LvCEyhFR 5EExqLLK 6qR85Qiy uLZYHTE Y0wzWFK 49oQZkWw 3eOgM9of 92mJ10
1Vm4QkY GV2xuJP Kk4JSX8 FbYCZ59 suCrO4G 60t5lu 6wzHu6 tfZRmr
18XPibm PRu8nd 84WRCWX 1ilrIwW 828HwVY 6wuVgkJ Di9CD BaHjP
fVeAv MCgik 32nn2b LqlzBC 8aD2HK U64rvJ ExVRlO rmFiJY
z9RPCb 2TxwydM
929 920 9 5 4
BtbHNavS7 UQa91vj6 Apu00hRA 6vOGR54Sw 1iHWE1Ws EHUOGJS jnMQeds 4a10aFWZ
Dxgxk0x1 9GNMrlis2 4KBiNbZI 5nSUJx3R HiDI9R2 38RndShy 1r9OhxBW 1QEX46uR
1fJ4z9ed OYzqIU01 QkGbo53p XVgsIp8lj 2huTj8h 4CJGW09 4a2b4gJ 3JLCqHD
2eiF8EN fW1rr3h EOTDuYI II7kUI1 YuyFezj 2w5pIVHn 2EsOliox 2EaQFen5
BQunTr8z E0EdHbSl DxrbFdUTM 1E45vv 1MjJ7V 1VlwNL 1dBUQX 1jLoD3
1v2QXp 6qxisc 9RYreC A1r53i 6KfVls 3zcixi 3BB58R8 2KGx8y
1Z4rfCW 2PJE0QG bfh7VDa ToQpJeK RWMb0rI 8x1zBTWG 8SwZGUFS Eylfu0t2
1400 12700 12700 5 7
37DBz guyM 2BJ9L BxKz JIaM AHEH AmAP 3u8U
6bTH 3ZVi 3eQw WBp5 UNSF r1p 1cES Vt4
Yjg AtB 3Kjg jBh 3zxS 3du0 5CI CKr
5yz 6zX 5I5 wGy Wl uRC 5X8Z vmW
5kb3 5UZ5
1400 45700 45700 5 7
UZVf 1KxB BiuZ 9ok 1azL 3yqT 6lBD d5V
PTo tKf HhQ 2KhN 2ClV J3I Gs5 65k
HRv 10b 12yf 4No Ok7 mID 3Td 3ni
167 2rI 48T 4Vw 4gl 6mX OdL 6TP
FIp Ijl
4000 10000 10000 5 8
UKldC BFoCU BcIDQ 2xPhW 3WT04 3aUOc 3bNI8 1150Y
1BJJk 1OVMS 1MjuQ 1VrzS 1SAas 9tS2 AYsy BhPy
C6ik DUyo DksO ER6u DdfO EYHm 46kC 5EW6
62SK 5ftK 7jXS 8h2o 77v2 8kZI 9dSE 8Fua
9Mwe 8evg
1700 3900 3800 5 7
5aJ1DHM 1InrZtC 1FqMLLE 1cnuZJ6 Ell5HE 5AvB93iF 1sXuiTKB 5JuAIyP8
Hnd4jq 1zNBZD46 3th47U PK3Pj7b 1EPfbO5H 17oOYuYJ Q8H1WRa 8WnebZE
6WDkl6L 11In49UA A0yUrKQ 13wJ1rso JexAu 9Nzcb0 XoFw3l 2lMbsoZ
3XP3FPh 8tGWcX fpsHA6 znjySA VU4VPE mYJXJj plsbo8 R2X6tK
2fcWS6r dMT3LU 3Ug1otv 9RVzy BoNgY SOYsY 4RRTh 2mZN3J
4ugWvT 9noQe 2faZF fjpcK 1cacCu 1R7ZXm PG0IA QLZYr
Hk7Zk O6ZGK 12IZAu 1FwtKj NTxwA 3IRB2e 1Rs8ub 54ztJK
1100 2900 2200 5 7
5bkQ08B 1AFmTBM N1GhBi 1PQdD6y CF8E31 33ulLr UBkCg EUK3WR
2iq4PX HEPMwd 1nLsjM YZY8Y HoE6E nwPDa 22l82w PdHvc
3YYwz 2LrjCk FbEXC 2lNhNs BChWL 3aWrf 2d1ir 6wBF9
F5HXn BsJLF 1du9z Eb9U 4z07j Cb4Nd 10mHy 4kpZY
DMVnJ 4S754 Ewzqf sY0C ffoY z3e6 1pmTO 3IrRm
5XKT2 uXk8 bH0O wgLk 1x9oq 3g33k vFY2 StIE
p9Ia 23vP6 ujru H0jO bM0k sdgy KSj vE0I
907 1050 157 5 5
50gqgYeW 3PIB7ne7 1oJAAc9a qKRGhSXR jxDuJio dbGpSEj 3YWBHDO 4RJLSKQG
3BvfoHa9 B5LrT2zk 37fcNXb 5JPCEZA 2mZBkRL K8qA27 BSJyvP1 EFCJYPg
9Hd4zxZ Jy2lBvt hvs1vSw 1jTDsSFw 3S8gcK JHg0xN Hn082q 7tKWZX
2wAmkl Be7PjK RIBbFH Ugk9JM IdLE9t i53ogU 17LYeut 28UxEJi
221j2Oz 5JH6Wug DaOXbFa AvVts TDUlm cBepN WNls6 C5qJj
8uDUT AKGQQ HbiUA P4zjB YBy9Q EPg0x 1SBplT 1d0ws4
26qSCt 44znq2 U37ny 4NWp5F A35FgE HWaE3F Kp6OMq 30IXUw
1120 870 110 5 5
xYsomT0A 5pknZcUq AuKUirm8 18CDm7AXc 2swQSqE2 NfLMfyMr EmC8WQIK 8KUnCsDe
DcRffQsP 1fPFomc0a t8VHmn 1rbKPhqf 1XfCUBcU JmkB52e 1kaEdU77 6sor1qK
5wbFTPtu CA7R717h HbRBJ914 1cdET0uwj 1GtFYKt 4igM3D9 4hPfele aIbsqZ
1huBeVf 9sAT85D 4HgWCno APo536o AOPaesl c2EjB5f lxBvSKM K0ZFwBj
1ENLtsbn 1PCH9IX2 Bri9KTlm 43wpNd 5Hznej 73Msok 1z1YBf 19BAUR
1ybvyA HEmbiD BpfkyU 9gB4dc AlAOVV 6u7T4W XixzDn xxjfVo
OjDKTn Aycfg8 12QpqdW TsyfsW 9yOJHb EsVd4Rk 62qm7Pr OoQeSoS
800 1200 1200 5 6
aHZwgP 2XTKrK E4OxBO 5m3BH jpbHD 4KTZ1n 4pW1pX UmD
167T4 8tmsq AR9pQ 19NAnc 1RU6kY Hqd 2lKt 2BoZ
2ROX 19rNx CinrL 1sQXj EYIxj Jf4Rr 3V0 WLs
IIC DXZ 17iF dj4 4jA 2Xuo 1XrsA 6iEe
2432A 2xbgw
3000 130000 3000 5 7
lEmDf Kz2HK dtp4b jBGEI 4Iugz 2MuNE BiJgs 9DgjV
7J4hY KKtLl k3Rm CkS1 10GE6 A0NVj 1X9TE 1InKH
2PXpk 3NiJ2 3Vr99 7LwKu 5kMB 619x 2aFm 6wGV
373FW Au9L tts 1oyw 8o8r LjYd EZQa DPKD
nYcH qgys 1kcUH UAE 1D58 BKG 3NLp DjWq
17JrF lmo iQ0 5VA 6K6z L6yG 1JXC vF
1ZTm 8VyB 2IxU 1gNF 2exa 62K2 6m3T CcF2
3000 400000 3000 5 6
4blfpj 6vyV5 1u57dh BqRax Owfb 2dqZn jpCGt 2quDt
4YNeP 3uZhD BBpz 7riL w22T GVgeL 2nZQ 1A62F
1eLV5 Cn8n 1bMC7 CemY qCt 4yUd 2QYr GNi1
4u3qB 2ajT lok PK1X TXkv 4eWx 5I9X bRvn
1oFU 6h5w 4klE Wog NJY 1Kgt hr1 6aPr
1bAkh Mq6 UUb 2xh 9ejX FlIR frk mIT
1c5N AgK1 1HgA wam 45uA M7z kUg upF
6000 65000 8000 6 7
1FcUXe SPRjm elqhZ TLare 8rxma DajhN P1y6O 9L30K
H5Wux Cu4gq 40c0w 55rkn 7Nh42 CXQjR 5SBG0 5oi1x
8bIry 5OLP4 58Y95 4DSyG 11VNg mNcp 1cqv4 3M6wt
66poY AWus Ikzn 1z5I0 5L84J 1z8 kNuD 3PgSS
A7lA 1dmjJ g2vQ E8vi YbtR XFYa icCb 1Dxq2
1tBy7 fTpk wOBt mouU wXlV 1p1ZO ux0k 14kpl
qn9u 11skx 13XCC 10VpJ iOk4 10iLm r23b 13amq
CKV6 3hXl 4HnY 2L2n 4Mgw HWJn YfeC 5YAm
5NDk ga2 3BAZ CU8g j6lv 1w94 6Mmu 1isa
EEGB fVXU 504r DcTM 3CIU a2PZ 5j6D BYww
FgHY 9ib1 DJAc GGql
300000 300000 900 5 7
6XG8c 70NsO 6rOsW YvJz 5G8y 6Haa 9H5s 2GZC
2APW 4dQN 2OCLu 2LzDw 2HuXM 2CGuS FRW1 F3mH
EmsX 2VF3 2RED 1JL0 NmLl NjzJ MpI5 LKex
J8wv 4C1O 3y3a 3tpm 3nGM qLX ol9 m4L
CLU API 8TX RVdy RFzq QkRA PwRc OxXM
NZY8 3aO9 3Sqv 3QAV 3MVN 3GCf euv cxD
c1p b2h ON8 MZo L8I 3Ij 2RL 1I4
900000 900000 900 4 7
2d0v0 vNjC x0A4 Ddiy IEAg IzWe JS5U 4jEE
4mtq Edn 4sMo 55Vi 5IsA 5Pm2 1ULm 1X2G
1aEE 15D lc DxR 14ke 1JfA 1R7w 1TxO
1QYy NTY NnM NhW QGO 53B 5KT 6Ar
6dH 7ZX 1Mf
70000 70000 900 5 7
mmFY8Q GcriBG H8qo8w 1SvhRe 53I3iS 5Dqkc2 5MvNki R1MOk
TT2Go 1Ami2 1gb6na 1kVfJ8 1nnhGg 1qYFHy 85TR8 8uMmU
9aWrg 9RTT 2dB6 2zbM J2vEe JlWJo KOiek KwdmE
LPXlc 1dx0M 1qSsE 215kk 29lAc 3Dcd DiU 37ig
sOv Mm8 1Jiw 8VXSy 8wook 9Ijjm 9aH6U 9oG3k
9z7hw aCDc fIMC jFYk mFUY obz2 6msj 5ejr
4rJ5 4JTR 27fd 1lLR 1ahX 1Py 63M MRw
30000 30000 900 5 7
TwZsSMyC 6XlrGnpE 4K2oJpgK 4W2KvSKz 17n2T4AQ tKbNdkq Yq91Y1m lII4pPB
aHXqD9L WtfE64g A483sG2 8kcnAGg 6oIYeKS 45KD5QG 6UdYK9R 5VkrXbh
45TONG3 4IcvS7I 3baakRy 2xHMPLD 16X4w6G 10lviOG ri0tCW eUFNic
M4OwqG gq5Ajl cXUPfZ W0W4lb MgIQcz QgrGdk Njvpl0 JLEr4K
H4LA8n FDkJwT BRDWVk 6CUo7s 5tBsVY 5MOwNW 4YeH08 3PjCfq
1qbeTY 3C1mqZ 2ygoFX 2dNQm7 285s8l 1QRkgF 1ilMTE 1aMpCM
1NMTdk 14dKpc yRsQn tf65r mJS13 aHGgu XwSTg NKPMz
"""


if __name__ == "__main__":
    main()
