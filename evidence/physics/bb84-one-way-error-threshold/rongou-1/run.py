"""Finite BB84 certificates using an exponential tilt and tensor derivatives.

See README.md for the channel, proof and attribution to Physics Commons
#231 and Left to Solve #222873, #251999 and #281029. This implementation
uses exact arithmetic. Polynomials list coefficients in increasing order.
"""

import json
from fractions import Fraction as F
from math import ceil, comb, isqrt, lcm
from math import factorial as fact


def poly(*data):
    n = max(len(p) for m, p in data)
    out = [0] * n
    for m, p in data:
        for i, x in enumerate(p):
            out[i] += m * x
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def prod(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x and y:
                p[i + j] += x * y
    return p


def deriv(a, adj=False):
    """Apply (1-w^2) d/dw - w, or its semicircle adjoint."""
    out = [0] * (len(a) + 1)
    for i, x in enumerate(a):
        if i:
            out[i - 1] += (-i if adj else i) * x
        out[i + 1] += (i + 2 if adj else -i - 1) * x
    return out


def mean(p):
    """Average under the radius-one semicircle law by Catalan moments."""
    return sum(x * F(comb(2 * i, i), (i + 1) * 4**i) for i, x in enumerate(p[::2]))


def gen(c, M):
    """Construct v[m,power][j] and z[m,power][j], polynomials of w at power t^l.
    There are m differentiated sites, j of them with row index zero.
    Only the polynomial identities in costs are needed for finite trials.
    """
    a, b = (1 + c) / 2, (1 - c) / 2
    h = a * b

    def mult(m, j):
        A = a**j * b ** (m - j)
        B = b**j * a ** (m - j)
        return [(A + B) / (2 * h**m), (A - B) / (2 * h**m)]

    z = {}
    v = {}
    for power in range(M):
        if power == 0:
            z[0, power] = [[0]]
        else:
            z[0, power] = [deriv(v[0, power - 1][0])]
        for m in range(1, M - power + 1):
            # Solve z[j]+z[j+1]=target up to an alternating null vector.
            temp = [[0]]
            for j in range(m):
                target = deriv(z[m - 1, power][j], True)
                target = poly((-1, target))
                if m == 1 and power == 0:
                    target = [1]
                temp.append(poly((1, target), (-1, temp[j])))
            # Compute S=U*z - derivative at lower power
            V = [prod(mult(m, j), temp[j]) for j in range(m + 1)]
            if power:
                V = [
                    poly((1, s), (-1, deriv(v[m, power - 1][j])))
                    for j, s in enumerate(V)
                ]
            # Impose the single compatibility equation for the raising map.
            null = poly(
                *[(-((-1) ** j) * comb(m, j) * h**m, s) for j, s in enumerate(V)]
            )
            z[m, power] = [poly((1, q), ((-1) ** j, null)) for j, q in enumerate(temp)]
            D = [
                poly((1, q), ((-1) ** j, prod(mult(m, j), null)))
                for j, q in enumerate(V)
            ]
            # Solve j v[j-1]+(m-j) v[j]=D[j], checking the last row too.
            new = []
            for j in range(m):
                prev = new[-1] if j else [0]
                new.append(poly((F(1, m - j), D[j]), (F(-j, m - j), prev)))
            assert poly((m, new[-1]), (-1, D[m])) == [0], (m, power)
            v[m - 1, power] = new
    z[0, M] = [deriv(v[0, M - 1][0])]
    return v, z


def inner(v, weights):
    """Semicircle average of weights times v squared. Clear denominators first."""
    d = lcm(*(a.denominator for a in v))
    V = [a.numerator * (d // a.denominator) for a in v]
    W = prod(V, V)
    return mean(prod(weights, W)) / (d * d)


def costs(c, t, M, vs, zs):
    """Evaluate the fields and check divisibility before every integration."""
    a, b = (1 + c) / 2, (1 - c) / 2
    h = a * b
    v = {}
    T = 0
    costs1 = []
    for m in range(M + 1):
        D = J = 0
        for j in range(m + 1):
            zz = poly(*[(t**power, zs[m, power][j]) for power in range(M + 1 - m)])
            V = v[m, j] = (
                poly(*[(t**power, vs[m, power][j]) for power in range(M - m)])
                if m < M
                else [0]
            )
            if m == 0:
                T = mean(V)
            A = a**j * b ** (m - j)
            B = b**j * a ** (m - j)
            U = [(A + B) / (2 * h**m), (A - B) / (2 * h**m)]
            rank = poly(
                (j, v.get((m - 1, j - 1), [0])),
                (m - j, v.get((m - 1, j), [0])),
                (t, deriv(V)),
            )
            assert poly((1, rank), (-1, prod(U, zz))) == [0]
            # rank is U*zz. For the prior term replace 1/U by its chord.
            D += comb(m, j) * inner(zz, U)
            J += comb(m, j) * inner(V, [(A + B) / 2, (B - A) / 2])
        costs1.append((D * t**m / fact(m), J * t**m / fact(m)))
    return T, costs1


class Radical:
    """Exact elements a + b sqrt(3) for the limiting coefficient check."""

    def __init__(self, a, b=0):
        if isinstance(a, Radical):
            self.a, self.b = a.a, a.b
        else:
            self.a, self.b = F(a), F(b)

    def __eq__(self, y):
        y = Radical(y)
        return (self.a, self.b) == (y.a, y.b)

    def __bool__(self):
        return bool(self.a or self.b)

    def __add__(self, y):
        y = Radical(y)
        return Radical(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Radical(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, Radical):
            return Radical(self.a * y, self.b * y)
        return Radical(self.a * y.a + 3 * self.b * y.b, self.a * y.b + self.b * y.a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        if not isinstance(y, Radical):
            return Radical(self.a / y, self.b / y)
        return self * Radical(y.a, -y.b) / (y.a * y.a - 3 * y.b * y.b)

    def __rtruediv__(self, y):
        return Radical(y) / self

    def __pow__(self, n):
        assert n >= 0
        ans = Radical(1)
        for _ in range(n):
            ans = ans * self
        return ans


def limiting_check(M):
    c = Radical(-1, 1)
    x = c * c
    beta = (1 - x / 4) / (1 - x)
    assert beta * x == 1
    fields, _ = gen(c, M)
    for power in range(M):
        assert mean(fields[0, power][0]) == 2 * (beta / 2) ** (power + 1) / fact(
            power + 1
        )
    print("Exact limiting coefficients through order", M)


K = 40
V = F(1, 2 * K + 3)
INFO = F(K * (2 * K + 1), K - 1)
GRID = 10**130


def up(z):
    return F(ceil(z * GRID), GRID)


def exp_upper(x):
    assert 0 < x < F(1, 10)
    # Dominate the remaining positive series geometrically.
    result = 1 / (1 - x)
    for k in range(16, 0, -1):
        result = 1 + x * result / k
    return up(result)


def witness(p, M, n, r, t, max_bits):
    """Squared tilt a^2=n*t, squared support radius R^2=r."""
    c = 1 - 2 * p
    x = c * c
    assert 0 < p < F(1, 2) and F(1, 2) < x < F(3, 5)
    assert n >= M > 0 and 0 < r <= F(1, 16) and t > 0
    assert n * t * r >= 1 and n**2 * x * r >= 160**2
    assert (2 * K + 1) * comb(2 * K, K) <= 8 * 4**K
    # Shrink the score relative to the sample mean.
    kappa = 1 / (1 + n * x * V * r)
    tb = t * (1 - kappa) ** 2
    b2 = tb / (n * x)
    assert 0 < kappa <= F(1, 4) and 0 < b2 <= F(1, 16)
    eta = F(1, 100)
    s = (1 - eta) * tb / 2
    assert s * r <= F(1, 4) and n * t * r * kappa**2 <= F(1, 16)
    bob = (
        t / (2 * (x + 1 / (n * V * r)))
        + tb * b2 / (2 * x * eta)
        - s * (1 - s * r) * V * r
    )
    B = exp_upper(up(bob))
    T, arr = costs(c, t, M, *gen(c, M))
    # Lower bound for the unnormalized quantum affinity.
    E = 1 + t * T
    for m, (d, j) in enumerate(arr):
        assert d >= 0 and j >= 0
        cap = (1 - r) ** (-m)
        E -= ((1 + V * (cap - 1)) * d + INFO * t * cap * j / (n * r)) / 2
    E = -up(-E)
    assert E > B > 1
    L = 2 * ceil(F(15, 2) * E / (E - B))
    assert L % 2 == 0 and L >= 2 and L * (E - B) >= 15 * E
    assert F(8, 3) ** 15 > 2 * 240 * 3360
    # Round a R and sqrt(L) up. Store the rate as an integer exponent.
    A = 1 + isqrt(n * t * r // 1)
    root = 1 + isqrt(L)
    exponent = 2 * A * L + (480 * n * L * A * root).bit_length()
    print("error", p, "order", M, "inner", n, "outer", L)
    print("overlap margin at least", E - B)
    print("total", n * L, "raw bits per trial, below 2^", max_bits)
    print(f"rate per raw bit at least 2^(-{exponent})")
    assert n * L < 2**max_bits
    if p == F("0.13397459"):
        # Compare at the same error probability as the first run in #281029.
        previous = 9802171161163152 * 16137116207309173444
        assert n * L * 2**32 < previous


def endpoints(digits):
    D = 10**digits
    a = D - isqrt(3 * D**2 // 4) - 1
    b = D // 2 - isqrt(D**2 // 8)
    assert (D - a - 1) ** 2 * 4 < 3 * D * D < (D - a) ** 2 * 4
    assert 2 * (D - 2 * b) ** 2 < D**2 < 2 * (D - 2 * b + 2) ** 2
    return F(a, D), F(b, D)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    limiting_check(12)
    p, u = endpoints(80)
    witness(F("0.13397459"), 6, 54 * 10**12, F(38, 10**7), F(11, 10000), 85)
    witness(endpoints(65)[0], 10, 11 * 10**127, F(26, 10**64), F(1, 10**9), 675)
    witness(p, 12, 78 * 10**157, F(94, 10**80), F(1, 10**9), 829)
    ends = ["0." + str(int(x * 10**80)).zfill(80) for x in [p, u]]
    assert list(map(F, ends)) == [p, u]
    print(json.dumps({"interval": ends}))


if __name__ == "__main__":
    main()
