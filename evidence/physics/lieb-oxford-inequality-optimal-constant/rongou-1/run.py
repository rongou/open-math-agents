"""Exact finite checks for the proposed Lieb-Oxford bounds.

The BCC computation adapts #294650 and #280124 (Apache-2.0).
The upper estimate revises the method of #294890 and #272590.
See README.md for the changes and sources.
"""

import json
from fractions import Fraction as Q
from math import comb, isqrt


def check(b):
    if not b:
        raise ArithmeticError("certificate failure")


def integral(p, a=0):
    return [Q(a)] + [Q(c) / (i + 1) for i, c in enumerate(p)]


def value(p, x):
    y = Q(0)
    for c in reversed(p):
        y = y * x + c
    return y


def decreasing(p, a):
    # In p'((a+x)/(1+x)) (1+x)^(degree p - 1), check every coefficient.
    n = len(p) - 2
    poly = [Q(0)] * (n + 1)
    for j, c in enumerate(p[1:]):
        for k in range(j + 1):
            for h in range(n - j + 1):
                poly[k + h] += (j + 1) * c * comb(j, k) * a ** (j - k) * comb(n - j, h)
    check(all(c <= 0 for c in poly))


def variance():
    # N(z) = integral_0^z (mu - T(w^3)) 3(1-w^2)/2 dw.
    cut, end, r = Q(1, 4), Q(4, 5), Q("0.98")
    mu = Q(149197, 6881280)
    alpha = Q(39, 40)
    check(9 * (1 - r * r) >= Q(1, 3))
    c = mu - Q(1, 3072)
    left = integral([3 * mu / 2, 0, -3 * mu / 2, Q(-1, 8), 0, Q(1, 8)])
    right = integral([3 * c / 2, 0, -3 * c / 2, 0, Q(-3, 8), 0, Q(3, 8)])
    right[0] = value(left, cut) - value(right, cut)
    check(value(right, 1) == 0)
    check(alpha * Q(3, 20) * (1 - cut) ** 3 * (8 + 9 * cut + 3 * cut**2) > 18 * mu)

    # P'(z) = 3 z^4 [alpha W(z^3) - K(z^3)], K=12 N or 3 N/z.
    def primitive(n, factor, power):
        w = [0] * 4 + [3 * alpha * Q(3, 20) * a for a in [0, 8, -15, 0, 10, 0, -3]]
        for i, v in enumerate(n):
            w[i + power] -= factor * v
        return integral(w)

    p0 = primitive(left, 36, 4)
    p = primitive(right, 9, 3)
    p[0] = value(p0, cut) - value(p, cut)
    decreasing(p, end)

    def tail(b):
        # Integral_b^1 3 x (x-b)^2 g(x^3) dx
        return sum(
            Q(3) * c * (1 - b ** (i + j + 2)) / (i + j + 2) * d
            for i, c in [(0, 1), (1, Q(-3, 2)), (3, Q(1, 2))]
            for j, d in enumerate([b * b, -2 * b, 1])
        )

    total = Q(0)
    n = 2000
    for i in range(int(n * cut), int(n * end)):
        l, h = Q(i, n), Q(i + 1, n)
        # N has a single maximum. For the lower bound on P use
        # N(z) <= N(l)+3 mu (h-l)/2 on this bin.
        nl, nh = value(right, l), value(right, h)
        pl = value(p, l) - 9 * h**3 * (nl + 3 * mu * (h - l) / 2) * (h - l)
        mild = 4 * pl / (9 * h**3)
        steep = l * (3 * l - l**3) * tail(h / r) / 2
        missing = 3 * l * min(nl, nh)
        reserve = min(mild, steep, missing)
        check(reserve > 0)
        total += reserve * (h**3 - l**3)
    check(h == end < r and total + value(p, 1) > Q(1, 1000000))
    return 1 - alpha


def pi_bounds():
    # Alternating pairs for both terms of Machin's identity.
    def bounds(n, k):
        s = sum(Q((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(2 * k))
        return s, s + Q(1, (4 * k + 1) * n ** (4 * k + 1))

    a, A = bounds(5, 200)
    b, B = bounds(239, 60)
    return 16 * a - 4 * B, 16 * A - 4 * b


def up(n, d):
    return -(-n // d)


def taylor(q, p, P, scale, integrated):
    # Intervals at scale 2^1700 for y^j/j!, y=pi*q/4. Each odd partial
    # sum bounds from below and each even one from above, also after
    # integrating exp(-y*s^2) on [0,1]. Use degrees 2399 and 2400.
    x, X = p * q, P * q
    lo = hi = term = big = scale
    for j in range(1, 2401):
        den = 4 * j * scale
        term = term * x // den
        big = up(big * X, den)
        m = 2 * j + 1 if integrated else 1
        if j % 2:
            lo -= up(big, m)
            hi -= term // m
        else:
            if j < 2400:
                lo += term // m
            hi += up(big, m)
    check(0 < lo <= hi < scale)
    return lo, hi


def crystal(pi_lo, pi_hi):
    scale, limit = 1 << 1700, 704
    p = (pi_lo * scale) // 1
    P = up(pi_hi.numerator * scale, pi_hi.denominator)
    check(3 * scale < p < P < 4 * scale)
    direct, dual = [0] * (limit + 1), [0] * (limit + 1)
    for i in range(isqrt(limit) + 1):
        for j in range(isqrt(limit - i * i) + 1):
            for k in range(isqrt(limit - i * i - j * j) + 1):
                d = i * i + j * j + k * k
                if d == 0:
                    continue
                signs = 2 ** ((i > 0) + (j > 0) + (k > 0))
                if i % 2 == j % 2 == k % 2:
                    direct[d] += signs
                if 4 * d <= limit and (i + j + k) % 2 == 0:
                    dual[4 * d] += signs
    check(direct[3] == 8 and direct[4] == 6 and dual[8] == 12)
    lo = hi = 0
    for q in range(1, limit + 1):
        if direct[q]:
            x, X = taylor(q, p, P, scale, True)
            a = isqrt(scale**2 // q)
            lo += direct[q] * (a - X)
            hi += direct[q] * (a + 1 - x)
        if dual[q]:
            x, X = taylor(q, p, P, scale, False)
            lo += dual[q] * (4 * scale * x // (q * P))
            hi += dual[q] * up(4 * scale * X, q * p)
    hi += up(54 * scale * (limit**2 + 4 * limit + 6), 2**limit)
    check(0 < lo < hi < 2 * scale)
    # Both bounds on the cube fall in the same decimal cell.
    low = Q(2 * scale - hi, 2 * scale) ** 3 * 4
    high = Q(2 * scale - lo, 2 * scale) ** 3 * 4
    x = root_floor(low, 200)
    check(x**3 <= low <= high < (x + Q(1, 10**200)) ** 3)
    return x


def root_floor(cube, n):
    den = 10**n
    a, b = den, 2 * den
    check(1 <= cube < 8)
    while b - a > 1:
        mid = (a + b) // 2
        if mid**3 * cube.denominator <= cube.numerator * den**3:
            a = mid
        else:
            b = mid
    check(Q(a, den) ** 3 <= cube < Q(b, den) ** 3)
    return Q(a, den)


def decimal(x, n):
    k = x * 10**n
    check(k.denominator == 1 and 1 <= x < 2)
    s = str(k.numerator)
    return s[0] + "." + s[1:]


def exp_lo(x):
    check(x > 0)
    term = total = Q(1)
    for i in range(1, 21):
        term *= x / i
        total += term
    return total


def oscillation(d_hi, t0):
    b, B, h = Q("2.412"), Q("2.48"), Q("0.04")
    check(1 + d_hi < b and b + h < B and 0 < t0 < h)
    theta = (b / B) ** 2
    check(1 / (1 - theta) < exp_lo(Q(3)))
    C = (theta / (1 - theta) + 3) / B
    # Linear loss against the cubic point-to-mean estimate.
    peak = Q(8, 9) / t0**2 + 9 * C / (16 * t0)
    check((2 * h - t0) * (4 / (3 * h) + C) / (2 * h - 2 * h / 3) ** 2 <= peak)
    F = Q(11, 8) * B**3 * peak
    T = Q("3.91")
    check(T**2 > 9 * B**2 * Q(11, 40))
    return F, T


def transport(d2, d_hi, k0, k1):
    inside = Q("2.1")
    check(inside >= max(Q(4, 3), 7 * k1 / 3 + Q(4, 5) - Q(4, 3), Q(14, 15)))
    outer = 4 * (k1 - 1) / 3 + 4 / (5 * d2)
    return (inside + outer * (1 + d_hi) ** 3) / k0


def lenses(a, d_hi, k0, u):
    L, start, end = Q("1.25"), Q("0.85"), Q("0.98")
    check(0 < start < end < a < 1)
    check(1 + Q(9, 16) <= L**2 and 3 - 2 * start**2 <= L**2)
    check(2 - end**2 < Q("1.02") ** 2 and 1 - end**2 < Q("0.20") ** 2)
    check(Q("1.02") + Q("0.20") < L)

    def half(x):
        return 4 * (1 + x) / ((2 + x) * (1 - x))

    ratio = max(8 * half(start), half(end), 1 / (a * (2 + a) * (1 - a)))
    # Fixed-v and fixed-w radial envelopes, respectively.
    W = 2 + d_hi
    j1, j2 = Q("1.23"), Q("1.54")
    check(W < exp_lo(j1) and W + L < exp_lo(j2))
    x_cost = 2 * ratio * L**3 * (1 + 3 * j1) / (k0 * u)
    e_cost = 8 * ratio * L**5 * (Q(1, 5) + j2) / k0
    return x_cost, e_cost


def occupancy(z):
    u, g = z**3, (1 - z) ** 2 * (2 + z) / 2
    x = Q("0.9")
    check(0 < x < z < 1)
    b0 = 3 * x**4 / 8 - x**6 / 4
    # Integral of 6 w^3 / (1-w) on [0,x], geometric remainder.
    n = 80
    C = 6 * (sum(x ** (j + 4) / (j + 4) for j in range(n)) + x ** (n + 4) / ((n + 4) * (1 - x)))
    theta = Q("0.3")
    check(b0 > 0 and C < Q("4.53") and 0 < theta < 1)
    return 1 / (g * b0 * (1 - theta)), u * C / (4 * b0**2 * theta)


def gap():
    share = variance()
    z, a = Q("0.996"), Q("0.9979")
    t0, tau = Q("0.0186"), Q("0.0045")
    u = z**3
    d2, d_hi = 2 * a * a, Q("1.41125")
    k0, k1 = Q("1.12425"), Q("1.12426")
    check(1 < d2 < d_hi**2 and 1 < k0**2 < 4 * d2**3 / 25 < k1**2)
    F, T = oscillation(d_hi, t0)
    T += transport(d2, d_hi, k0, k1)
    x_cost, e_cost = lenses(a, d_hi, k0, u)
    xL, xJ = occupancy(z)

    # A >= R I - P J and E <= G J.
    M = Q(9, 20) * (8 * z**6 / 6 - 15 * z**7 / 7 + 10 * z**9 / 9 - 3 * z**11 / 11)
    check(M > 0)
    G = 6 * z * z / M
    h = (1 - u) / 3
    s = u + h
    check(0 < u < s < 1)
    P = 12 / (z * z * h * (1 - s) ** 2)
    R = (1 + 2 * (1 - s) / 3) / (z * z)
    p = 1 - 3 * t0 - 1 / (k0 * u) - tau
    check(0 < tau and 0 < p)
    H = p * P + (F + e_cost + T * T / (4 * tau)) * G + x_cost * xJ
    delta = p * R / max(H / share, x_cost * xL)
    check(Q(26, 10**12) < delta < Q(9, 10))
    return delta


def main():
    pl, pu = pi_bounds()
    lo = crystal(pl, pu)
    cube = (Q(9, 10) - gap()) ** 3 * 4 * pu / 3
    hi = root_floor(cube, 30) + Q(1, 10**30)
    check(lo < hi < Q("1.4507927586138193564760189"))
    print(json.dumps({"interval": [decimal(lo, 200), decimal(hi, 30)]}))


if __name__ == "__main__":
    main()
