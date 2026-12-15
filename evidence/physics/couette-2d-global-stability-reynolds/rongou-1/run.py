"""Global 2D Couette stability on 0 < Re <= 522, streamwise period 1659/1000.

Modified from CharlyCst's Apache-2.0 PR #287355 at cdb52b0ae831f335973c4e399a9e12fe6e688bbe.
That verifier builds on jaykobdetar (8e9fbddb3ca4b096f2fc4450deed8573bf20eb8d)
and moussan (#271386). See README.md for provenance and the proof.

Changes by rongou: a new six-stage certificate with variable multipliers,
direct entry into the invariant set, harmonic allocation of the inner
dissipation, revised tail checks and a new table of witnesses.
"""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import base64
import itertools
import json
import lzma
import sys
import time
from fractions import Fraction as F
from math import isqrt

import numpy as np


def check(ok, msg="certificate mismatch"):
    if not ok:
        raise ArithmeticError(msg)


def mag(x):
    return np.abs(x.real) + np.abs(x.imag) if np.iscomplexobj(x) else np.abs(x)


EPS = 2.0**-47
PAD = 1.0e-220
ID_SCALE = 2**30
Y_SCALE = 2**28
PHASE = 15000


class B:
    """Complex disks in the l1 norm on real and imaginary parts."""

    __array_priority__ = 10000

    def __init__(self, c, r=0.0):
        self.c = np.asarray(c, dtype=complex if np.iscomplexobj(c) else float)
        self.r = np.broadcast_to(np.asarray(r, dtype=float), self.c.shape)

    def __getitem__(self, key):
        return B(self.c[key], self.r[key])

    def __neg__(self):
        return B(-self.c, self.r)

    @property
    def H(self):
        return B(self.c.conj().T, self.r.T)

    @property
    def conj(self):
        return B(self.c.conj(), self.r)

    @property
    def re(self):
        return B(self.c.real, self.r)

    @property
    def im(self):
        return B(self.c.imag, self.r)

    def __add__(self, Y):
        y = ball(Y)
        c = self.c + y.c
        r = (self.r + y.r + EPS * mag(c)) * (1 + EPS) + PAD
        return B(c, r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-ball(y))

    def __rsub__(self, y):
        return ball(y) + (-self)

    def __mul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        r = (a * (y.r + EPS * b) + self.r * (b + y.r)) * (1 + 4 * EPS) + PAD
        return B(self.c * y.c, r)

    __rmul__ = __mul__

    def __matmul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        q = EPS * (self.c.shape[-1] + 1)
        r = (a @ (y.r + q * b) + self.r @ (b + y.r)) * (1 + 4 * q) + PAD
        return B(self.c @ y.c, r)

    def reciprocal(self):
        x = self.c
        check(x.ndim == 0 and not np.iscomplexobj(x) and x > self.r, "reciprocal not positive")
        d = 1.0 / x
        return B(d, (d * self.r / (x - self.r) + EPS * d) * (1 + 4 * EPS) + PAD)

    def upper(self):
        return float(np.nextafter(self.c + self.r, np.inf))

    def lower(self):
        return float(np.nextafter(self.c - self.r, -np.inf))

    def sym(self):
        return (self + self.H) * 0.5


def ball(x):
    return x if isinstance(x, B) else B(x)


def vec(x, scale_exp=35):
    a = np.asarray(x, dtype=object)
    check(all(type(v) is int and abs(v) < 2**53 for v in a.flat), "vec int range")
    return B(np.asarray(x, dtype=float) * (2.0**-scale_exp))


def scalar(x, scale_exp=35):
    return vec([x], scale_exp=scale_exp)[0]


def rational(x):
    u = float(x)
    check(np.isfinite(u) and (x == 0 or abs(u) > 1.0e-140), "rational range")
    return B(u, abs(u) * EPS + PAD)


def exactroot(x):
    q = 1 << 52
    a = isqrt(x.numerator * q * q // x.denominator)
    check(0 <= a < 2**53)
    return B(a / q, 2.0**-52)


def atan_rat(q):
    return sum(F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(19))


def wave():
    w = (16 * atan_rat(5) - 4 * atan_rat(239)) * F(2000, 1659)
    return B(float(w), 2.0**-48)


def outer(a, b):
    a = ball(a)
    b = ball(b)
    return a[:, None] * b[None, :]


def zero(n):
    return B(np.zeros((n, n)))


def blank(n):
    t = zero(n)
    t.r = t.r.copy()
    return t


def hcat(a, b):
    return B(np.hstack((a.c, b.c)), np.hstack((a.r, b.r)))


def patch(A, rows, cols, T):
    key = np.ix_(rows, cols)
    v = A[key] + T
    A.c[key] = v.c
    A.r[key] = v.r


def sparse(dim, indices, value):
    ve = np.zeros(dim)
    ve[indices] = value.c
    check(np.all(value.r == 0))
    return B(ve)


def scatter(t, a, i):
    x = B(np.zeros(a))
    x.r = x.r.copy()
    x.c[i] = t.c
    x.r[i] = t.r
    return x


def asrat(matrix):
    c = np.array(matrix, dtype=float)
    return B(c, EPS * np.abs(c) + PAD)


def gaunt(d, n):
    out = np.zeros((n * n, d))
    for i in range(n):
        v = [F(int(i == j), 2 * i + 1) for j in range(n + d)]
        last = [F(0)] * len(v)
        for k in range(d):
            out[i * n : i * n + n, k] = list(map(float, v[:n]))
            if k == d - 1:
                break
            t = []
            for j in range(len(v) - 1):
                z = ((j + 1) * v[j + 1] + j * v[j - 1]) / (2 * j + 1)
                t.append(((2 * k + 1) * z - k * last[j]) / (k + 1))
            last, v = v, t
    return B(out, EPS * np.abs(out) + PAD)


def bernstein_poly(d):
    M = []

    def raise1(row, a=F(1), b=F(1)):
        n = len(row)
        return [
            ((n - k) * a * x + k * b * y) / n for k, (x, y) in enumerate(zip(row + [F(0)], [F(0)] + row))
        ]

    for i in range(32):
        a = F(i - 16, 16)
        b = a + F(1, 16)
        p = [[F(1)], [a, b]]
        for k in range(1, d - 1):
            t = raise1(p[-1], a, b)
            u = raise1(raise1(p[-2]))
            p.append([((2 * k + 1) * x - k * y) / (k + 1) for x, y in zip(t, u)])
        for r in range(d):
            while len(p[r]) < d:
                p[r] = raise1(p[r])
        M.extend(zip(*p))
    return asrat(M)


class Forms:
    """Exact-polynomial Fourier--Legendre operators with outward ball bounds."""

    def __init__(self, N=41, K=8, d=17):
        self.N = N
        self.K = K
        self.d = d
        self.tail_shift = (
            d + 2
        )  # exact max vertical index shift for deg(f)<=d-2, deg(g)<=d-1, deg(Wp)<=d-1
        self.alpha = wave()
        self.n = N + 3
        self.dim = N + 2 * K * (N - 1)
        n = self.n
        J = np.arange(n)
        u = np.sqrt(2 * J + 1.0)
        self.root = B(u, u * EPS)
        P = np.zeros((n, n))
        for i in range(1, n - 1):
            x = F(1, 2 * (2 * i + 1))
            P[i + 1, i] = float(x)
            P[i - 1, i] = -float(x)
        self.P = B(P, np.abs(P) * EPS + PAD)
        self.inj = B(np.eye(n)) * self.root[None, :]
        self.I = self.P @ self.inj
        self.II = self.P @ self.I
        self.gaunt = gaunt(d, n)
        self.bern = bernstein_poly(d)
        self.measure = B(1 / (2 * J + 1.0), EPS / (2 * J + 1.0))
        self.mass = B(np.diag(self.measure.c), np.diag(self.measure.r))
        self.coord = self.mult(B(np.eye(d)[:, 1] * 0.5))

        self.ids = {0: np.arange(N)}
        self.fields = {0: (self.I[:, 1 : N + 1], B(np.zeros((n, N))))}
        self.l = [B(np.zeros((N, N)))]
        self.g = [self.gram(self.fields[0][0])]
        self.diff = [B(np.eye(N))]
        self.proj = [B(np.eye(N))]
        self.zeta = B(np.array([1j**i for i in range(N - 1)])) * exactroot(F(1, 2))
        for k in range(1, K + 1):
            a = self.alpha * k
            ids = N + np.arange((2 * k - 2) * (N - 1), 2 * k * (N - 1))
            self.ids[k] = self.ids[-k] = ids
            X = self.extend(self.I)
            Y = self.extend(self.II) * (-1j) * a
            self.fields[k] = (X, Y)
            self.fields[-k] = (X.conj, Y.conj)
            xg = self.gram(X) * 2
            yg = self.gram(Y) * 2
            self.g.append(xg + yg)
            L = (X.H @ (self.coord @ X) + Y.H @ (self.coord @ Y)) * (1j) * a + X.H @ (self.mass @ Y)
            self.l.append(2 * L.re)
            E = B(np.eye(len(ids)))
            self.diff.append(E + a * a * (2 * xg + yg))
            self.proj.append(E + a * a * (4 * self.gram(X, N) + 2 * self.gram(Y, N - 1)))

    def extend(self, H):
        u = H[:, 2 : self.N + 1] * self.zeta[None, :]
        return hcat(u, 1j * u)

    def mult(self, c):
        a = self.gaunt @ c[: self.d]
        return B(a.c.reshape(self.n, self.n), a.r.reshape(self.n, self.n))

    def gram(self, X, j=None):
        Y = X[:j, :]
        return (Y.H @ (Y * self.measure[:j, None])).re

    def coeffs(self, k, c):
        t = c * self.zeta[: len(c.c)]
        a = self.alpha * k
        ids = np.arange(2, 2 + len(c.c))
        H = self.inj[:, ids] @ t
        X = self.I[:, ids] @ t
        Y = self.II[:, ids] @ t
        return 1j * a * X, 0.5 * (H + a * a * Y)

    def mono(self, x):
        check(np.max(mag(x.c[self.d :]), initial=0.0) == 0.0, "polynomial degree exceeds H.d")
        return self.bern @ x[: self.d]

    def sup(self, x):
        y = self.mono(x)
        return B(float(np.max(np.sqrt(y.c.real**2 + y.c.imag**2) + y.r)) * (1 + 1.0e-10) + 1.0e-12)

    def stress(self, k, c):
        """Two real Reynolds-stress forms for harmonic k >= 1 and Bernstein supremum."""
        f, g = self.coeffs(k, c)
        bound = max(self.sup(f + 1j * g).c, self.sup(f - 1j * g).c)
        u = self.mult(f)
        v = self.mult(g)
        Re = blank(self.dim + 1)
        Im = blank(self.dim + 1)
        for i in range(-self.K, self.K - k + 1):
            j = i + k
            x, y = self.fields[i]
            X, Y = self.fields[j]
            h = X.H @ (u @ x + v @ y) + Y.H @ (v @ x - u @ y)
            patch(Re, self.ids[j], self.ids[i], 2 * h.re)
            patch(Im, self.ids[j], self.ids[i], -2 * h.im)
        return Re.sym(), Im.sym(), B(bound)

    def stress_k0(self, v0_full):
        """Exact k=0 Reynolds-stress matrix S_0 satisfying u^T S_0 u = -<(u.grad)u, v_0> = <u_1, v_0' u_2>
        and Bernstein supremum bound 0.5 * sup |v_0'(y)| (so |u^T S_0 u| <= bound * ||u||^2)."""
        Vp = self.inj[:, 1 : self.N + 1] @ v0_full
        bound = self.sup(Vp) * 0.5
        T = self.mult(Vp)
        S0 = blank(self.dim)
        for k in range(1, self.K + 1):
            X, Y = self.fields[k]
            blk = (2 * (X.H @ (T @ Y)).re).sym()
            patch(S0, self.ids[k], self.ids[k], blk)
        return S0.sym(), bound


def loss(H, j):
    return (1 + (H.alpha * H.alpha) * (H.K**2) * rational(F(1, (2 * j - 3) * (2 * j + 1)))) * rational(
        F(1, (2 * j - 1) * (2 * j + 3))
    )


def pd_factor_rowsum(X, r_rowsum, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    """Residual-verified Cholesky certification using symmetric ball radius row-sums r_rowsum.
    Exact Gershgorin identity: for symmetric r >= 0, sum_j max(r_ij + |res_ij|, r_ji + |res_ji|)
    == r_rowsum[i] + sum_j max(|res_ij|, |res_ji|).
    """
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    check(np.all(np.isfinite(r_rowsum)) and np.all(r_rowsum >= 0))
    # Cover rounding of all prior nonnegative row reductions, even in serial order.
    r_rowsum = r_rowsum * (1.0 + 1.0e-9) + 1.0e-100
    for margin in margins:
        try:
            L = np.linalg.cholesky(X - margin * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        res = X - L @ L.T
        res.flat[:: n + 1] -= margin
        ares = np.abs(res)
        err = float(np.max(r_rowsum + np.sum(np.maximum(ares, ares.T), axis=1)))
        err += (4 * EPS * n) * float(np.sum(L**2)) + EPS * float(np.max(np.sum(np.abs(X), axis=1)))
        err_u = err * 1.000001 + 1.0e-100
        if err_u < margin:
            return L, float(np.nextafter(margin - err_u, -np.inf))
    raise ArithmeticError("pd certification failed")


def pd_factor(A, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    """Residual-verified Cholesky certification of strict positive definiteness of ball matrix A.
    Returns (L, gamma) proving v^T A_true v >= ||L^T v||^2 + gamma * ||v||^2 for all A_true in A.
    """
    X = A.c
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    r_sym = np.maximum(A.r, A.r.T)
    return pd_factor_rowsum(X, np.sum(r_sym, axis=1), margins=margins)


def pd(A):
    _, gamma = pd_factor(A)
    return gamma


def component(H, p, im):
    n = H.N
    if p == 0:
        return H.ids[0]
    return H.ids[p][(n - 1) * im : (n - 1) * (im + 1)]


class Stage:
    """Outer absorbing stage at Reynolds number R (with r=0 form E and r=R pencil A)."""

    def __init__(self, H, R_val, prev, row):
        self.H = H
        self.R = R_val
        d = H.dim
        N = H.N
        b, s, w, u, v, j, l, Fij = row
        max_w = (H.d - 1) // 2  # 7 for d=15, 8 for d=17
        max_uv = H.d - 4  # 11 for d=15, 13 for d=17
        check(len(w) <= max_w and len(u) <= max_uv and len(v) <= max_uv and N >= 20, "Stage deg")
        check(b > 2**14 and s > 0, "Stage b,s")
        self.b = b = scalar(b)
        self.s = s = scalar(s)
        self.delta = B(0.0)
        self.w = w = sparse(N, np.arange(1, 2 * len(w), 2), vec(w))
        self.m = {1: scalar(j), 2: scalar(l)}
        self.v = {}
        self.norm = {}
        self.Wp = H.inj[:, 1 : N + 1] @ w
        self.bound = {0: H.sup(B(np.eye(H.n)[:, 0]) - self.Wp), 1: B(0.0), 2: B(0.0)}
        T = H.mult(self.Wp)
        z = B(np.eye(d + 1)[d])
        ell = {5: z}
        self.A = {k: blank(d + 1) for k in (1, 3, 4, 5)}
        self.E = blank(d + 1)
        self.S = blank(d + 1)
        for k, ix in H.ids.items():
            if k < 0:
                continue
            G = H.g[k]
            D = H.proj[k]
            L = H.l[k]
            A = D - (s * 0.5) * G
            C = L.sym()
            if k:
                X, Y = H.fields[k]
                C = C - (2 * (X.H @ (T @ Y)).re).sym()
            P = G
            if k in (1, 2):
                i = 2 * k - 1
                co = vec(u if k == 1 else v)
                m = self.m[k]
                active = bool(np.any(co.c))
                check((active and prev is not None and m.c > 0) or (not active and m.c == 0), "active/m")
                if active:
                    rt, it, self.bound[k] = H.stress(k, co)
                    self.A[i] = rt * (R_val * m)
                    if k == 2:
                        self.A[i + 1] = it * (R_val * m)
                for ii in (0, 1):
                    a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                    self.v[i + ii] = a
                    h = G @ a
                    self.norm[i + ii] = a @ h
                    check(self.norm[i + ii].upper() < 1.0, "mode norm < 1")
                    if active:
                        ap = prev.v[i + ii]
                        cross = h @ ap
                        e = a @ h + cross * cross * (1 - prev.norm[i + ii]).reciprocal()
                        check((m * m - prev.b * prev.b * e).lower() > 0.0, "moment cap")
                        if i + ii != 2:
                            ell[i + ii] = scatter(h * m.reciprocal(), d + 1, ix)
                    A = A - outer(h, H.diff[k] @ a - s * 0.5 * h).sym()
                    C = C - outer(h, L.H @ a).sym()
                    if i + ii == 2:
                        A = A + PHASE * outer(h, h)
                    P = P - outer(h, h)
            patch(self.E, ix, ix, A)
            patch(self.A[5], ix, ix, A + R_val * C)
            patch(self.S, ix, ix, P * 0.5)
        gw = H.g[0] @ w
        ww = w @ gw
        hz = scatter(w - s * gw, d + 1, H.ids[0])
        goal = b - 2.0**-23
        shift = outer(z, hz).sym() + outer(z, z) * (s * 0.5 * (goal * goal - ww))
        self.E = self.E + shift
        self.A[5] = self.A[5] + shift
        self.S = (
            self.S + outer(z, scatter(gw, d + 1, H.ids[0])).sym() + outer(z, z) * (0.5 * (ww - b * b))
        )
        # Target Q - goal^2/2, with a slightly smaller radius than the absorbing set.
        self.target = self.S + outer(z, z) * (0.5 * (b * b - goal * goal))
        self.prev = prev.S if prev is not None else None
        self.ell = ell
        for ij, terms in Fij.items():
            i, j_idx = map(int, ij)
            check(i in ell and j_idx in ell, "Fij keys")
            arr = np.zeros(d + 1)
            for k_code, t_vals in terms:
                if k_code == 99:
                    check(len(t_vals) == 1)
                    arr[d] = scalar(t_vals[0], scale_exp=30).c
                else:
                    ix = component(H, abs(k_code), int(k_code < 0))
                    check(len(t_vals) <= min(len(ix), 10) and abs(k_code) <= 4)
                    arr[ix[: len(t_vals)]] = vec(t_vals, scale_exp=30).c
            f = B(arr)
            self.A[i] = self.A[i] + outer(f, ell[j_idx]).sym()
            self.A[j_idx] = self.A[j_idx] - outer(f, ell[i]).sym()


def direct_entry(stage, H_in, radius):
    # Change only the dissipation target. The storage functional stays Q_6.
    d = stage.H.dim
    target = blank(d + 1)
    block = H_in * 0.5
    target.c[:d, :d], target.r[:d, :d] = block.c, block.r
    value = rational(-radius * radius / 2)
    target.c[d, d], target.r[d, d] = value.c, value.r
    change = (stage.target - target) * stage.s
    stage.E = stage.E + change
    stage.A[5] = stage.A[5] + change
    stage.target = target


def reduce_form(Q, M, r, rho, c1, c2):
    """Exact horizontal and vertical tail deduction for an outer stage form."""
    H = Q.H
    n = H.N
    k = H.K
    c0 = (Q.s + rho + r * Q.bound[0]) * 0.5 + Q.delta
    c = c1 + c2
    check((H.alpha * H.alpha * (k + 1) ** 2 - c0 - 2 * c).lower() > 0, "horiz tail")
    a = M.sym()
    a.r = a.r.copy()
    for i, t in [(k, c), (k - 1, c2)]:
        patch(a, H.ids[i], H.ids[i], -t * H.g[i])
    C = c0 + 3 * c
    j = n + 1 - H.tail_shift
    tail = loss(H, n + 1)
    p = C * C * tail * loss(H, j) * (1 - C * tail).reciprocal()
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k)] >= j)[0]
    minus = a[shell, shell] - p
    a.c[shell, shell] = minus.c
    a.r[shell, shell] = minus.r
    g = np.ones(H.dim + 1)
    g[-1] = 5.0
    return a * B(g[:, None] * g[None, :])


# Exact cubic Bernstein cover (exact integer arithmetic)
CORNERS = tuple(itertools.product((0, 1), repeat=3))
CUBIC_GRID = tuple(itertools.product(range(4), repeat=3))
TO_BERNSTEIN = np.array([[6, 0, 0, 0], [-5, 18, -9, 2], [2, -9, 18, -5], [0, 0, 0, 6]], dtype=object)
WEIGHTS = [
    [(i if a else 3 - i) * (j if b else 3 - j) * (k if c else 3 - k) for i, j, k in CUBIC_GRID]
    for a, b, c in CORNERS
]


def check_moment_cover(lower_bounds):
    """Prove positivity of t^T Y(t) t on {x^2+y^2+w^2 <= 1, x>=0, w>=0} in exact integer arithmetic."""

    def visit(lo, hi, depth):
        div = 2**depth
        if sum(max(0, l, -h) ** 2 for l, h in zip(lo, hi)) > div**2:
            return 1
        corners = [tuple(F(h if b else l, div) for b, l, h in zip(bits, lo, hi)) for bits in CORNERS]
        if all(v in lower_bounds for v in corners):
            sites = np.array(
                [
                    [3 * l + i * (h - l) for l, h, i in zip(lo, hi, ijk)] + [3 * div]
                    for ijk in CUBIC_GRID
                ],
                dtype=object,
            )
            samples = np.zeros(64, dtype=object)
            for v, weights in zip(corners, WEIGHTS):
                values = np.sum((sites @ lower_bounds[v]) * sites, axis=1)
                samples += np.array(weights, dtype=object) * values
            check(all(type(v) is int for v in samples))
            coefficients = samples.reshape(4, 4, 4)
            for axis in range(3):
                coefficients = np.moveaxis(
                    np.tensordot(TO_BERNSTEIN, coefficients, axes=(1, axis)), 0, axis
                )
            if min(coefficients.flat) > 0:
                return 1
        check(depth < 12, "bernstein depth exceeded")
        mid = [l + h for l, h in zip(lo, hi)]
        return sum(
            visit(
                [m if b else 2 * l for b, m, l in zip(bits, mid, lo)],
                [2 * h if b else m for b, m, h in zip(bits, mid, hi)],
                depth + 1,
            )
            for bits in CORNERS
        )

    return visit([0, -1, 0], [1, 1, 1], 0)


def solve_lower_blocked(L, RHS, bs=64):
    """Blocked forward substitution L Z = RHS using small diagonal solves + BLAS gemm (pure NumPy)."""
    n = L.shape[0]
    Z = RHS.copy()
    for i in range(0, n, bs):
        i2 = min(n, i + bs)
        Z[i:i2] = np.linalg.solve(L[i:i2, i:i2], Z[i:i2])
        if i2 < n:
            Z[i2:] -= L[i2:, i:i2] @ Z[i:i2]
    return Z


def verify_stage_bern3d(stage, prev, nodes_data, mu=200.0):
    """Lift the point, previous multiplier and rate adjustment at each vertex to a matrix bound."""
    H = stage.H
    d = H.dim
    n = H.N
    k_max = H.K
    T4_rows = [stage.ell[1], stage.ell[3], stage.ell[4], stage.ell[5]]
    T4 = B(np.stack([v.c for v in T4_rows]), np.stack([v.r for v in T4_rows]))
    scale = np.ones(d + 1)
    scale[-1] = 5.0
    T4 = T4 * B(scale)
    T4H = T4.H
    mu_I4 = B(mu * np.eye(4))
    mu_TtT = (T4H @ T4) * B(mu)

    # Symmetrize and scale by g = diag(1,...,1,5).
    g2 = B(scale[:, None] * scale[None, :])
    A5_s = (stage.A[5].sym() * g2 + mu_TtT).sym()
    A1_s = (stage.A[1].sym() * g2).sym()
    A3_s = (stage.A[3].sym() * g2).sym()
    A4_s = (stage.A[4].sym() * g2).sym()
    Sp_s = (prev.S.sym() * g2).sym()
    G_s = (stage.target.sym() * g2).sym()

    # Bound row sums of each fixed matrix in the pencil.
    def rowsums(M):
        r_sym = np.maximum(M.r, M.r.T)
        a_sym = np.abs(M.c)
        return M.c, np.sum(r_sym, axis=1), np.sum(a_sym, axis=1), np.sum(a_sym + r_sym, axis=1)

    A5_c, A5_rs, A5_as, _ = rowsums(A5_s)
    A1_c, A1_rs, A1_as, A1_ars = rowsums(A1_s)
    A3_c, A3_rs, A3_as, A3_ars = rowsums(A3_s)
    A4_c, A4_rs, A4_as, A4_ars = rowsums(A4_s)
    Sp_c, Sp_rs, Sp_as, Sp_ars = rowsums(Sp_s)
    G_c, G_rs, G_as, G_ars = rowsums(G_s)

    # Precompute tail reduction constants (shell indices and loss factors)
    j_sh = n + 1 - H.tail_shift
    tail_val = loss(H, n + 1)
    loss_j = loss(H, j_sh)
    tail_prod = tail_val * loss_j
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k_max)] >= j_sh)[0]
    ix_K = H.ids[k_max]
    ix_Km1 = H.ids[k_max - 1]
    gK_c, gK_rs, gK_as, gK_ars = rowsums(H.g[k_max].sym())
    gKm1_c, gKm1_rs, gKm1_as, gKm1_ars = rowsums(H.g[k_max - 1].sym())
    h_cap = H.alpha * H.alpha * (k_max + 1) ** 2
    base_c0 = (stage.s + B(stage.R) * stage.bound[0]) * 0.5 + stage.delta
    R_m1_b1 = stage.R * stage.m[1] * stage.bound[1]
    R_m2_b2 = stage.R * stage.m[2] * stage.bound[2]

    eps_cs = 2.0**-32  # exact power-of-2 Cauchy-Schwarz split (~2.33e-10)
    eps_cs_b = B(1.0 + eps_cs)
    inv_eps_fac = 1.0 + 1.0 / eps_cs
    pad_row = (d + 1) * 16.0 * PAD
    K_c = np.empty_like(A5_c)

    bounds = {}
    for pt_str, rho_str, shift_str in nodes_data:
        t = tuple(F(s) for s in pt_str)
        rho = F(rho_str)
        check(len(t) == 3 and t[0] >= 0 and rho >= 0 and t not in bounds, "node spec")
        x, y, w = map(rational, t)
        r_b = rational(rho)
        extra = -rational(F(shift_str))
        check((stage.s - extra).lower() > 0, "positive rate")

        # Exact horizontal & vertical tail deductions (identical to reduce_form)
        c0 = base_c0 + (r_b - extra) * 0.5
        c1 = R_m1_b1 * x
        c2 = R_m2_b2 * exactroot(t[1] ** 2 + t[2] ** 2)
        c_tot = c1 + c2
        check((h_cap - c0 - 2 * c_tot).lower() > 0, "horiz tail")
        C_val = c0 + 3 * c_tot
        p_val = C_val * C_val * tail_prod * (1 - C_val * tail_val).reciprocal()

        # Assemble the center and bound the row sums of its error.
        xc, yc, wc, rc = float(x.c), float(y.c), float(w.c), float(r_b.c)
        ax, ay, aw, ar = abs(xc), abs(yc), abs(wc), abs(rc)
        np.copyto(K_c, A5_c)
        if xc != 0.0:
            K_c += xc * A1_c
        if yc != 0.0:
            K_c += yc * A3_c
        if wc != 0.0:
            K_c += wc * A4_c
        if rc != 0.0:
            K_c += rc * Sp_c
        ec = float(extra.c)
        if ec != 0.0:
            K_c += ec * G_c
        K_rs = (
            A5_rs
            + ax * A1_rs
            + float(x.r) * A1_ars
            + ay * A3_rs
            + float(y.r) * A3_ars
            + aw * A4_rs
            + float(w.r) * A4_ars
            + ar * Sp_rs
            + float(r_b.r) * Sp_ars
            + abs(ec) * G_rs
            + float(extra.r) * G_ars
            + (12.0 * EPS) * (A5_as + ax * A1_as + ay * A3_as + aw * A4_as + ar * Sp_as + abs(ec) * G_as)
        ) * (1.0 + 16.0 * EPS) + pad_row

        # Deduct horizontal tail blocks on K and K-1
        ct_c, ct_r = float(c_tot.c), float(c_tot.r)
        c2_c, c2_r = float(c2.c), float(c2.r)
        K_c[np.ix_(ix_K, ix_K)] -= ct_c * gK_c
        K_rs[ix_K] += (ct_c * gK_rs + ct_r * gK_ars + (3.0 * EPS) * ct_c * gK_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_K]), axis=1)
        K_c[np.ix_(ix_Km1, ix_Km1)] -= c2_c * gKm1_c
        K_rs[ix_Km1] += (c2_c * gKm1_rs + c2_r * gKm1_ars + (3.0 * EPS) * c2_c * gKm1_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_Km1]), axis=1)

        # Deduct vertical tail diagonal on shell
        p_c, p_r = float(p_val.c), float(p_val.r)
        K_c[shell, shell] -= p_c
        K_rs[shell] += (p_r + EPS * (np.abs(K_c[shell, shell]) + abs(p_c))) * (1.0 + 4.0 * EPS) + PAD

        # Step 1. Residual-verified Cholesky, K_true >= L L^T + gamma * I
        L, gamma = pd_factor_rowsum(K_c, K_rs, margins=(2.0**-16, 2.0**-18, 2.0**-20))

        # Step 2. Propose Z and enclose the residual E = T4^T - L Z
        Z = solve_lower_blocked(L, T4H.c, bs=64)
        E_ball = T4H - B(L) @ B(Z)
        E_abs = np.abs(E_ball.c) + E_ball.r
        e_E_sq = float(np.sum(E_abs * E_abs)) * (1.0 + 1.0e-10) + 1.0e-100

        # Step 3. Enclose Z^T Z and form the integer proposal Y_int (scaled by 2**-28)
        S_ball = B(Z).H @ B(Z)
        S_c = 0.5 * (S_ball.c + S_ball.c.T)
        W_cand = np.linalg.inv(S_c) * (1.0 / (1.0 + 4.0 * eps_cs))
        Y_cand = 0.5 * (W_cand + W_cand.T) - mu * np.eye(4)
        Y_int = np.array([[round(float(val) * Y_SCALE) for val in row] for row in Y_cand], dtype=object)
        for i in range(4):
            for j_i in range(i + 1, 4):
                Y_int[j_i, i] = Y_int[i, j_i]
        check(all(abs(v) < 2**53 for row in Y_int for v in row), "Y_int float64 exactness")

        # Step 4. Certify W > 0, W - (1+eps_cs) W S W > 0 (4x4), and (1+1/eps_cs)*||E||_F^2*||W||_F < gamma.
        W_ball = B(np.array(Y_int, dtype=float) * (2.0**-28)) + mu_I4
        pd_factor(W_ball, margins=(2.0**-10, 2.0**-15, 2.0**-20, 2.0**-25))
        pd_factor(
            W_ball - eps_cs_b * (W_ball @ S_ball @ W_ball),
            margins=(2.0**-24, 2.0**-28, 2.0**-32, 2.0**-36, 2.0**-40),
        )
        W_abs = np.abs(W_ball.c) + W_ball.r
        W_fro_u = float(np.sqrt(np.sum(W_abs * W_abs))) * (1.0 + 1.0e-10)
        check(inv_eps_fac * e_E_sq * W_fro_u < gamma, "Schur residual check failed")

        bounds[t] = Y_int
    leaves = check_moment_cover(bounds)
    return len(bounds), leaves


def close_tails_basin(H, R_val, matrix, harmonic, charge, delta_eff, factors=None):
    """Exact horizontal and vertical tail deduction for an inner-basin cell LMI."""
    if factors is None:
        factors = [F(1)] * 5
    # The tail norm is weighted by d_k = factors[min(k,4)].
    dmin, dh = min(factors), factors[-1]
    c0 = B(R_val * 0.5) + rational(delta_eff)
    global_charge = charge * rational(1 / dmin)
    tail_charge = charge * rational(1 / dh)
    if harmonic == 0:
        # k=0 stress acts diagonally in harmonic k (zero cross-harmonic coupling to k > K)
        # Horizontal tail k > K needs alpha^2 (K+1)^2 - c0 - tail_charge > 0
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - tail_charge).lower() > 0, "basin k=0 horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        C = c0 + global_charge
    else:
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - 2 * tail_charge).lower() > 0, "basin horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        for k in range(H.K - harmonic + 1, H.K + 1):
            patch(lowered, H.ids[k], H.ids[k], -charge * H.g[k])
        C = c0 + 3 * global_charge
    first = H.N + 1 - H.tail_shift
    tail = loss(H, H.N + 1)
    cost = C * C * tail * loss(H, first) * (1 - C * tail).reciprocal()
    degrees = np.r_[np.arange(1, H.N + 1), np.tile(np.arange(2, H.N + 1), 2 * H.K)]
    shell = np.where(degrees >= first)[0]
    weights = np.concatenate([np.full(len(H.ids[k]), float(factors[min(k, 4)])) for k in range(H.K + 1)])
    diagonals = lowered[shell, shell] - cost * asrat(weights[shell])
    lowered.c[shell, shell] = diagonals.c
    lowered.r[shell, shell] = diagonals.r
    return lowered


def basin_identities_spec(modes, K, N, id_deg):
    """Equivariant stress corrections whose weighted cubic contraction vanishes.
    Each identity is a list of tuples (target_mode_idx, scale_rat, mom_mode_idx, mom_phase, free_k, free_phase, free_j).
    """
    m = len(modes)
    check(id_deg == 13 and 2 * id_deg <= N and K >= 6)
    n0 = 2 * id_deg
    nk = min(id_deg, N - 1)
    specs = []
    # 1. Self-mode mean flow (p_a >= 1): R-even iff j even (0, 2, 4, ...)
    for a in range(m):
        pa = modes[a]["k"]
        if pa >= 1:
            for j in range(0, n0, 2):
                specs.append([(a, F(1), a, 1, 0, 0, j)])
    # 2. Pairwise (a < b)
    for a in range(m):
        pa = modes[a]["k"]
        ea = F(modes[a]["eta"])
        for b in range(a + 1, m):
            pb = modes[b]["k"]
            eb = F(modes[b]["eta"])
            if pa == 0 and pb == 0:
                for j in range(1, n0, 2):
                    specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
            elif pa == 0 and pb >= 1:
                for j in range(nk):
                    specs.append(
                        [
                            (b, F(1) / eb, a, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 1, pb, 1, j),
                        ]
                    )
            else:
                r = pb - pa
                if r == 0:
                    for j in range(1, n0, 2):
                        specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
                    for j in range(0, n0, 2):
                        specs.append([(a, F(1) / ea, b, 1, 0, 0, j), (b, F(1) / eb, a, 1, 0, 0, j)])
                elif r <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, r, 0, j),
                                (a, F(1) / ea, b, 1, r, 1, j),
                                (b, F(-1) / eb, a, 0, r, 0, j),
                                (b, F(1) / eb, a, 1, r, 1, j),
                            ]
                        )
                rs = pa + pb
                if rs <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, rs, 0, j),
                                (a, F(1) / ea, b, 1, rs, 1, j),
                                (b, F(-1) / eb, a, 0, rs, 0, j),
                                (b, F(-1) / eb, a, 1, rs, 1, j),
                            ]
                        )
    return specs


def verify_basin(H, R_val, data):
    """Prove local decay at both endpoints and return the inner quadratic form."""
    modes = data["modes"]
    delta = F(data["delta"])
    radius = F(data["radius"])
    id_deg = int(data["id_deg"])
    check(
        radius > 0 and delta > 0 and [md["k"] for md in modes] == [0, 1, 1, 2, 2, 3, 3], "basin header"
    )
    mode_ks = [int(md["k"]) for md in modes]
    check(
        mode_ks == sorted(mode_ks) and all(0 <= k_m <= min(H.K, 3) for k_m in mode_ks),
        "mode k order/range",
    )
    m = len(modes)

    # 1. Build H_in, P_occ, B(R), B(0), raw stresses, sups, and moments
    H_in = blank(H.dim)
    P_occ = blank(H.dim)
    B_Re = blank(H.dim)
    B_0 = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
        patch(B_Re, ix, ix, H.proj[k] + R_val * H.l[k].sym() - rational(delta) * H.g[k])
        patch(B_0, ix, ix, H.proj[k] - rational(delta) * H.g[k])

    moms = {}
    stress = []
    sups = []
    etas = []
    ws = []
    for a, md in enumerate(modes):
        p = int(md["k"])
        eta = F(md["eta"])
        w_occ = F(md["w_occ"])
        check(-1 < eta < 0 and w_occ > 0, "mode eta/w_occ")
        etas.append(eta)
        ws.append(w_occ)
        ix = H.ids[p]
        G = H.g[p]
        if p == 0:
            co = vec(md["coeff"])
            check(len(co.c) <= (H.d - 1) // 2, "k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            moms[(a, 0)] = (ix, mom)
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
            patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
            t0 = H.diff[0] @ v
            dB = rational(eta) * outer(mom, t0).sym()
            patch(B_Re, ix, ix, dB)
            patch(B_0, ix, ix, dB)
            S0, sup0 = H.stress_k0(v)
            stress.append(S0)
            sups.append(sup0)
        else:
            co = vec(md["coeff"])
            check(len(co.c) <= H.d - 4 and p <= H.K, "kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                moms[(a, ph)] = (ix, mom)
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
                patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
                tRe = H.diff[p] @ v + R_val * (H.l[p].H @ v)
                t0 = H.diff[p] @ v
                patch(B_Re, ix, ix, rational(eta) * outer(mom, tRe).sym())
                patch(B_0, ix, ix, rational(eta) * outer(mom, t0).sym())
            re_m, _, sup_p = H.stress(p, co)
            stress.append(re_m[:-1, :-1])
            sups.append(sup_p)

    # 2. Certify 0 <= P_occ < H_in (so 0 <= P_occ(u) / H_in(u) < 1 everywhere in L^2)
    for k in range(min(H.K, 3) + 1):
        ix = H.ids[k]
        pd(H_in[np.ix_(ix, ix)] - P_occ[np.ix_(ix, ix)])
        # Also certify H_in > 0 (implied by H_in - P_occ > 0 and P_occ >= 0)

    # 3. Certify the two linear forms, including the decay floor.
    pd(close_tails_basin(H, 0, B_0, 1, B(0.0), delta))
    pd(close_tails_basin(H, R_val, B_Re, 1, B(0.0), delta))

    # 4. Correct the component stresses without changing the cubic contraction.
    specs = basin_identities_spec(modes, H.K, H.N, id_deg)
    theta_ints = data["theta"]
    check(len(theta_ints) == len(specs), f"theta len {len(theta_ints)} != {len(specs)}")
    corr = [blank(H.dim) for _ in range(m)]
    for coeff_int, terms in zip(theta_ints, specs):
        if coeff_int == 0:
            continue
        for target, sc_rat, mom_a, mom_ph, fk, fph, fj in terms:
            ix_m, mom_v = moms[(mom_a, mom_ph)]
            col_idx = H.ids[fk][fph * (H.N - 1) + fj] if fk >= 1 else H.ids[0][fj]
            val = mom_v * rational(sc_rat * F(coeff_int, ID_SCALE))
            patch(corr[target], ix_m, np.array([col_idx]), B(val.c[:, None], val.r[:, None]))
    for a in range(m):
        stress[a] = (stress[a] + corr[a].sym()).sym()

    # 5. Cover the full range of the occupation fraction.
    low = F(0)
    n_checks = 0
    for cell in data["cells"]:
        high = F(cell["high"])
        alphas = [F(x) for x in cell["alpha"]]
        sigmas = [F(x) for x in cell["sigma"]]
        check(len(alphas) == m and len(sigmas) == m and low < high <= 1, "cell dims")
        check(all(a >= 0 for a in alphas) and all(s > 0 for s in sigmas), "cell signs")
        # Allocate the common budget B_Re by Fourier harmonic. The norm of a
        # convex combination of the five column vectors cannot exceed their
        # maximum norm. This check uses rational arithmetic.
        shares = [[F(d) for d in row] for row in cell["share"]]
        check(len(shares) == m and all(len(v) == 5 and min(v) > 0 for v in shares))
        for j in range(5):
            lhs = (
                (R_val * radius) ** 2
                * high
                * sum((etas[a] * sigmas[a] * shares[a][j]) ** 2 / ws[a] for a in range(m))
            )
            check(lhs < 1, "harmonic budget")
        occupation = rational(low) * H_in - P_occ
        for a in range(m):
            p = mode_ks[a]
            al = alphas[a]
            inv = rational(1 / sigmas[a])
            factors = shares[a]
            base = rational(al) * occupation
            base.r = base.r.copy()
            for k in range(H.K + 1):
                ix = H.ids[k]
                patch(base, ix, ix, rational(factors[min(k, 4)]) * B_Re[np.ix_(ix, ix)])
            for sign in (1, -1) if p == 0 else (1,):
                test = base + sign * inv * stress[a]
                pd(
                    close_tails_basin(
                        H, R_val, test, p, inv * sups[a], delta + al * low / min(factors), factors
                    )
                )
                n_checks += 1
        low = high
    check(low == 1, "occupation cover")
    return n_checks, H_in


def verify_all(data):
    t0 = time.time()
    check(np.finfo(np.float64).eps == 2.0**-52)
    R = 522
    H = Forms(41, 9, 17)
    basin = data["basin"]
    n, H_in = verify_basin(H, R, basin)
    print(
        "Local region",
        basin["radius"],
        n,
        "stress inequalities",
        time.time() - t0,
        file=sys.stderr,
        flush=True,
    )
    previous = None
    count = 0
    check(len(data["chain"]) == 6)
    for i, spec in enumerate(data["chain"], 1):
        stage = Stage(H, R, previous, spec["row"])
        if i == 6:
            direct_entry(stage, H_in, F(basin["radius"]))
        zero = B(0.0)
        pd(reduce_form(stage, stage.E, zero, zero, zero, zero))
        print("Diffusion", i, "OK", file=sys.stderr, flush=True)
        if i == 1:
            check(spec["row"][5:7] == [0, 0])
            pd(reduce_form(stage, stage.A[5], B(R), zero, zero, zero))
        elif i == 2:
            check(spec["row"][6] == 0 and len(spec["rhos"]) == 2)
            for x, rho in zip((0, 1), spec["rhos"]):
                check(F(rho) >= 0)
                rb = rational(F(rho))
                mat = stage.A[5] + stage.A[1] * x + previous.S * rb
                charge = R * stage.m[1] * stage.bound[1] * x
                pd(reduce_form(stage, mat, B(R), rb, charge, zero))
        else:
            nodes, leaves = verify_stage_bern3d(stage, previous, spec["nodes"])
            print("Cover", i, nodes, "nodes", leaves, "leaves", file=sys.stderr, flush=True)
            count += nodes
        previous = stage
        print("Stage", i, "verified", time.time() - t0, file=sys.stderr, flush=True)
    print(count, "moment nodes verified", file=sys.stderr, flush=True)
    return R


# Only JSON data. See the README for the coefficient layout and scales.
PAYLOAD = """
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
"""

if __name__ == "__main__":
    data = json.loads(lzma.decompress(base64.b64decode(PAYLOAD)))
    result = verify_all(data)
    print(json.dumps({"interval": ["0", str(F(1, result))]}))
