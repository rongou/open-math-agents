#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Two-sided physical Lorenz exponent via signed inverse interpolation.

Modified by rongou from 7fff-zip, lefttosolve2/open-math-agents PR 295020,
Git blob 043608ce89589aafc637f259ab76df86f03291fe, under Apache-2.0.
Changes include arrival slopes, transverse Taylor bounds, a collar overlap,
signed and convex inverse estimates, a mesh of direct return times and
local log primitives on two scales. See README.md for the derivation.

Prior modification notices follow.

Modified from jaykobdetar, lefttosolve2/open-math-agents PR 266324,
Git blob f310323d52195f444855e1b13b2b5bd744847289, under Apache-2.0.
New contributions include tapered inverse tests for return images,
piecewise signed variation charges for h'-c h, dyadic area bounds,
and localized two-sided transit estimates. Original provenance follows.

Adapted from the flow verifier by skippyssk in lefttosolve2/open-math-agents
PR 239302, Git blob e6757618e46ae52a707bf95eae8d08655d756dec.
Changes include crossing guards, fixed ribbon data, interval and derivative
checks, time gradients, and replacement of the original Ulam calculation
with a mass potential, a variation weight and an integrated log estimate.
See README.md for the mathematical argument and provenance.
"""

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

from fractions import Fraction
import json
import math
import sys
import time
import numpy as np

# Self-module aliases so Parts 1-4 share one flat namespace without dynamic code execution.
iv = sys.modules[__name__]
iv2 = iv
oc = iv

# ===========================================================================
# PART 1: CERTIFIED INTERVAL ARITHMETIC & C^1 LOHNER-QR INTEGRATOR
# ===========================================================================
# ---------------------------------------------------------------------------
# 1. Sound Outward-Rounded IEEE-754 Float64 Interval Arithmetic
# ---------------------------------------------------------------------------
# Proof of soundness for finite |z| <= 1e300:
# For any IEEE-754 binary64 round-to-nearest operation z = fl(r),
#   |z - r| <= 0.5 * ulp(z) <= 2^-53 * |z| + 2^-1075.
# With ETA = 2^-51 (exact power of 2) and TINY = 2^-1000:
#   d = fl(abs(z) * ETA + TINY) >= 3.99 * 2^-53 * |z| + 0.99 * 2^-1000,
# so fl(z - d) < r < fl(z + d) strictly for all finite |z| <= 1e300.
_ETA = 2.0 ** (-51)
_TINY = 2.0 ** (-1000)
_MAX_SAFE = 1e290


def down(x):
    """Rigorous lower bound on exact value represented by float64 array/scalar x."""
    d = np.abs(x) * _ETA + _TINY
    return x - d


def up(x):
    """Rigorous upper bound on exact value represented by float64 array/scalar x."""
    d = np.abs(x) * _ETA + _TINY
    return x + d


def exact_rational_interval(num, den):
    """Return tightest verified float64 interval [lo, hi] containing num/den."""
    q = Fraction(num, den)
    val = num / den
    lo = val
    hi = val
    while Fraction(lo) > q:
        lo = float(np.nextafter(lo, -np.inf))
    while Fraction(hi) < q:
        hi = float(np.nextafter(hi, np.inf))
    assert Fraction(lo) <= q <= Fraction(hi)
    return lo, hi


# Exact Lorenz parameters: sigma = 10, rho = 28, beta = 8/3, z_sec = 27
SIGMA = 10.0
RHO = 28.0
BETA_LO, BETA_HI = exact_rational_interval(8, 3)
Z_SEC = 27.0

# Precompute verified intervals for 1/k (k = 1..24)
_INV_LO = np.zeros(25, dtype=np.float64)
_INV_HI = np.zeros(25, dtype=np.float64)
for _k in range(1, 25):
    _INV_LO[_k], _INV_HI[_k] = exact_rational_interval(1, _k)


def iv_add(a_lo, a_hi, b_lo, b_hi):
    return down(a_lo + b_lo), up(a_hi + b_hi)


def iv_sub(a_lo, a_hi, b_lo, b_hi):
    return down(a_lo - b_hi), up(a_hi - b_lo)


def iv_scale_pos(c, a_lo, a_hi):
    """Multiply interval by exact non-negative float64 scalar c."""
    return down(c * a_lo), up(c * a_hi)


def iv_mul(a_lo, a_hi, b_lo, b_hi):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return down(lo), up(hi)


def iv_div(a_lo, a_hi, b_lo, b_hi):
    """Interval division assuming 0 not in [b_lo, b_hi] (sets NaN if 0 in denom)."""
    # Reciprocal of [b_lo, b_hi]: [down(1/b_hi), up(1/b_lo)] when b_lo > 0 or b_hi < 0
    zero_in = (b_lo <= 0.0) & (b_hi >= 0.0)
    safe_lo = np.where(zero_in, np.nan, b_lo)
    safe_hi = np.where(zero_in, np.nan, b_hi)
    inv_lo = down(1.0 / safe_hi)
    inv_hi = up(1.0 / safe_lo)
    return iv_mul(a_lo, a_hi, inv_lo, inv_hi)


def iv_hull(a_lo, a_hi, b_lo, b_hi):
    return np.minimum(a_lo, b_lo), np.maximum(a_hi, b_hi)


def iv_intersect(a_lo, a_hi, b_lo, b_hi):
    return np.maximum(a_lo, b_lo), np.minimum(a_hi, b_hi)


def iv_abs_max(a_lo, a_hi):
    return np.maximum(np.abs(a_lo), np.abs(a_hi))


# ---------------------------------------------------------------------------
# 1b. Platform-Independent Certified Elementary Functions (power series!)
# ---------------------------------------------------------------------------
def _cert_ln2():
    """Exact certified float64 enclosure [lo, hi] of ln(2) via 2*sum 1/((2k+1)*3^(2k+1))."""
    s_l, s_h = 0.0, 0.0
    p_l, p_h = exact_rational_interval(1, 3)
    inv9_l, inv9_h = exact_rational_interval(1, 9)
    for k in range(24):
        inv_odd_l, inv_odd_h = exact_rational_interval(1, 2 * k + 1)
        tl, th = iv_mul(p_l, p_h, inv_odd_l, inv_odd_h)
        s_l, s_h = iv_add(s_l, s_h, tl, th)
        p_l, p_h = iv_mul(p_l, p_h, inv9_l, inv9_h)
    # Tail <= (1/49) * 3^-49 / (1 - 1/9) < 1e-24 -> add 1e-17 conservatively
    s_l, s_h = iv_scale_pos(2.0, s_l, up(s_h + 1e-17))
    return s_l, s_h


def _cert_sqrt2():
    lo = math.sqrt(2.0)
    hi = lo
    while Fraction(lo) * Fraction(lo) > 2:
        lo = float(np.nextafter(lo, -np.inf))
    while Fraction(hi) * Fraction(hi) < 2:
        hi = float(np.nextafter(hi, np.inf))
    assert Fraction(lo) * Fraction(lo) <= 2 <= Fraction(hi) * Fraction(hi)
    return lo, hi


def _cert_pi():
    """Exact certified float64 enclosure of pi via Machin's formula 16*atan(1/5) - 4*atan(1/239)."""

    def _atan_inv(m, n_terms):
        s_l, s_h = 0.0, 0.0
        p_l, p_h = exact_rational_interval(1, m)
        im2_l, im2_h = exact_rational_interval(1, m * m)
        for k in range(n_terms):
            io_l, io_h = exact_rational_interval(1, 2 * k + 1)
            tl, th = iv_mul(p_l, p_h, io_l, io_h)
            if k % 2 == 0:
                s_l, s_h = iv_add(s_l, s_h, tl, th)
            else:
                s_l, s_h = iv_sub(s_l, s_h, tl, th)
            p_l, p_h = iv_mul(p_l, p_h, im2_l, im2_h)
        # Alternating series: |tail| <= next term p_h / (2*n_terms + 1)
        rem = up(p_h / float(2 * n_terms + 1))
        return down(s_l - rem), up(s_h + rem)

    a5_l, a5_h = _atan_inv(5, 16)
    a239_l, a239_h = _atan_inv(239, 6)
    return iv_sub(*iv_scale_pos(16.0, a5_l, a5_h), *iv_scale_pos(4.0, a239_l, a239_h))


LN2_LO, LN2_HI = _cert_ln2()
SQRT2_LO, SQRT2_HI = _cert_sqrt2()
PI_LO, PI_HI = _cert_pi()

_INV_FACT_LO = np.zeros(17, dtype=np.float64)
_INV_FACT_HI = np.zeros(17, dtype=np.float64)
_f_acc = 1
for _k in range(17):
    if _k > 0:
        _f_acc *= _k
    _INV_FACT_LO[_k], _INV_FACT_HI[_k] = exact_rational_interval(1, _f_acc)


def _iv_exp_point(x):
    """Certified enclosure of exp(x) for exact float64 array/scalar x via range reduction + Taylor-14."""
    x = np.asarray(x, dtype=np.float64)
    k = np.rint(x / 0.6931471805599453)
    # r = x - k * ln(2) in interval arithmetic
    kln_l, kln_h = iv_mul(k, k, LN2_LO, LN2_HI)
    rl, rh = iv_sub(x, x, kln_l, kln_h)
    # Horner evaluation of sum_{j=0}^{14} r^j / j!
    sl = np.full_like(x, _INV_FACT_LO[14])
    sh = np.full_like(x, _INV_FACT_HI[14])
    for j in range(13, -1, -1):
        pl, ph = iv_mul(sl, sh, rl, rh)
        sl, sh = iv_add(pl, ph, _INV_FACT_LO[j], _INV_FACT_HI[j])
    # Exact Lagrange remainder on |r| <= r_max (|r| <= 0.36 => exp(|r|) <= 1.5):
    r_max = iv_abs_max(rl, rh)
    r15_hi = r_max
    for _ in range(14):
        r15_hi = up(r15_hi * r_max)
    # exp(r_max) <= 3.0 whenever r_max <= 1.0 (always true since |r| <= 0.35!)
    rem = up(3.0 * up(_INV_FACT_HI[15] * r15_hi))
    sl = np.where(r_max <= 1.0, down(sl - rem), np.nan)
    sh = np.where(r_max <= 1.0, up(sh + rem), np.nan)
    ki = k.astype(np.int32)
    # Multiplication by exact 2^ki via ldexp is EXACT for normal float64 (and check subnormal via down/up)
    return np.maximum(0.0, down(np.ldexp(sl, ki))), up(np.ldexp(sh, ki))


def iv_exp(x_lo, x_hi):
    """Certified monotonic outward-rounded exp([x_lo, x_hi]) using a series and an explicit tail."""
    scalar = np.ndim(x_lo) == 0 and np.ndim(x_hi) == 0
    lo, _ = _iv_exp_point(x_lo)
    _, hi = _iv_exp_point(x_hi)
    if scalar:
        return float(lo), float(hi)
    return lo, hi


def _iv_log_point(x):
    """Certified enclosure of ln(x) for x > 0 via frexp + exact series 2*u*sum u^(2j)/(2j+1)."""
    x = np.asarray(x, dtype=np.float64)
    pos = x > 0.0
    xs = np.where(pos, x, 1.0)
    m, e = np.frexp(xs)  # EXACT: xs == m * 2^e, m in [0.5, 1.0)
    # Shift m by sqrt(2) so y = m * sqrt(2) in [1/sqrt(2), sqrt(2)] => |u| <= 0.1716
    yl, yh = iv_mul(m, m, SQRT2_LO, SQRT2_HI)
    num_l, num_h = iv_sub(yl, yh, 1.0, 1.0)
    den_l, den_h = iv_add(yl, yh, 1.0, 1.0)
    ul, uh = iv_div(num_l, num_h, den_l, den_h)
    u2_l, u2_h = iv_mul(ul, uh, ul, uh)
    # Horner for sum_{j=0}^{8} u^(2j) / (2j+1)
    sl = np.full_like(xs, _INV_LO[17])
    sh = np.full_like(xs, _INV_HI[17])
    for j in range(7, -1, -1):
        pl, ph = iv_mul(sl, sh, u2_l, u2_h)
        sl, sh = iv_add(pl, ph, _INV_LO[2 * j + 1], _INV_HI[2 * j + 1])
    sl, sh = iv_scale_pos(2.0, *iv_mul(ul, uh, sl, sh))
    # Geometric remainder: |rem| <= 2 * |u|^19 / (19 * (1 - u^2))
    um = iv_abs_max(ul, uh)
    u2m = up(um * um)
    upow = um
    for _ in range(18):
        upow = up(upow * um)
    rem = up(up(2.0 * upow) / down(19.0 * down(1.0 - u2m)))
    lny_l, lny_h = down(sl - rem), up(sh + rem)
    # ln(x) = ln(y) + (e - 0.5) * ln(2)
    ef = e.astype(np.float64) - 0.5
    eln_l, eln_h = iv_mul(ef, ef, LN2_LO, LN2_HI)
    out_l, out_h = iv_add(lny_l, lny_h, eln_l, eln_h)
    return np.where(pos, out_l, np.nan), np.where(pos, out_h, np.nan)


def iv_log(x_lo, x_hi):
    """Certified monotonic outward-rounded ln([x_lo, x_hi]) using a series and an explicit tail."""
    scalar = np.ndim(x_lo) == 0 and np.ndim(x_hi) == 0
    lo, _ = _iv_log_point(x_lo)
    _, hi = _iv_log_point(x_hi)
    if scalar:
        return float(lo), float(hi)
    return lo, hi


def iv_tan_deg(deg):
    """Certified float64 enclosure [lo, hi] of tan(deg * pi / 180) for |deg| < 45 using power series."""
    # rad = deg * pi / 180
    num_l, num_h = iv_mul(float(deg), float(deg), PI_LO, PI_HI)
    rl, rh = iv_div(num_l, num_h, 180.0, 180.0)
    r2_l, r2_h = iv_mul(rl, rh, rl, rh)
    # Use sin and cos through degrees 13 and 12 respectively,
    # bounded by the first omitted terms of the alternating series.
    sin_l, sin_h = _INV_FACT_LO[13], _INV_FACT_HI[13]
    for k in range(5, -1, -1):
        pl, ph = iv_mul(sin_l, sin_h, r2_l, r2_h)
        sin_l, sin_h = iv_sub(_INV_FACT_LO[2 * k + 1], _INV_FACT_HI[2 * k + 1], pl, ph)
    sin_l, sin_h = iv_mul(rl, rh, sin_l, sin_h)
    cos_l, cos_h = _INV_FACT_LO[12], _INV_FACT_HI[12]
    for k in range(5, -1, -1):
        pl, ph = iv_mul(cos_l, cos_h, r2_l, r2_h)
        cos_l, cos_h = iv_sub(_INV_FACT_LO[2 * k], _INV_FACT_HI[2 * k], pl, ph)
    rm = iv_abs_max(rl, rh)
    r14 = rm
    for _ in range(13):
        r14 = up(r14 * rm)
    r15 = up(r14 * rm)
    rem_s = up(_INV_FACT_HI[15] * r15)
    rem_c = up(_INV_FACT_HI[14] * r14)
    return iv_div(down(sin_l - rem_s), up(sin_h + rem_s), down(cos_l - rem_c), up(cos_h + rem_c))


def iv_matvec_3(M_lo, M_hi, v_lo, v_hi):
    """
    Rigorous matrix-vector product for batch of 3x3 interval matrices
    M: (B, 3, 3) and interval vectors v: (B, 3).
    """
    # Broadcast multiply (B, 3, 3) * (B, 1, 3) -> (B, 3, 3), then sum over axis=2 with outward rounding
    p_lo, p_hi = iv_mul(M_lo, M_hi, v_lo[:, None, :], v_hi[:, None, :])
    s01_lo, s01_hi = iv_add(p_lo[:, :, 0], p_hi[:, :, 0], p_lo[:, :, 1], p_hi[:, :, 1])
    return iv_add(s01_lo, s01_hi, p_lo[:, :, 2], p_hi[:, :, 2])


def iv_matvec_point_M_3(M, v_lo, v_hi):
    """Rigorous product of exact float64 batch matrix M: (B, 3, 3) by interval vector v: (B, 3)."""
    p1 = M * v_lo[:, None, :]
    p2 = M * v_hi[:, None, :]
    p_lo = down(np.minimum(p1, p2))
    p_hi = up(np.maximum(p1, p2))
    s01_lo, s01_hi = iv_add(p_lo[:, :, 0], p_hi[:, :, 0], p_lo[:, :, 1], p_hi[:, :, 1])
    return iv_add(s01_lo, s01_hi, p_lo[:, :, 2], p_hi[:, :, 2])


def iv_matmul_3(A_lo, A_hi, B_lo, B_hi):
    """
    Rigorous matrix-matrix product for batch of 3x3 (or 3xK) interval matrices
    A: (B, 3, 3), B: (B, 3, K) -> (B, 3, K).
    """
    # A[:, :, :, None] * B[:, None, :, :] -> (B, 3, 3, K), sum over axis=2
    p_lo, p_hi = iv_mul(A_lo[:, :, :, None], A_hi[:, :, :, None], B_lo[:, None, :, :], B_hi[:, None, :, :])
    s01_lo, s01_hi = iv_add(p_lo[:, :, 0, :], p_hi[:, :, 0, :], p_lo[:, :, 1, :], p_hi[:, :, 1, :])
    return iv_add(s01_lo, s01_hi, p_lo[:, :, 2, :], p_hi[:, :, 2, :])


def iv_matmul_point_right_3(A_lo, A_hi, B):
    """Rigorous A @ B where A is interval (B, 3, 3) and B is exact float64 (B, 3, 3)."""
    p1 = A_lo[:, :, :, None] * B[:, None, :, :]
    p2 = A_hi[:, :, :, None] * B[:, None, :, :]
    p_lo = down(np.minimum(p1, p2))
    p_hi = up(np.maximum(p1, p2))
    s01_lo, s01_hi = iv_add(p_lo[:, :, 0, :], p_hi[:, :, 0, :], p_lo[:, :, 1, :], p_hi[:, :, 1, :])
    return iv_add(s01_lo, s01_hi, p_lo[:, :, 2, :], p_hi[:, :, 2, :])


def iv_matmul_point_left_3(A, B_lo, B_hi):
    """Rigorous A @ B where A is exact float64 (B, 3, 3) and B is interval (B, 3, K)."""
    p1 = A[:, :, :, None] * B_lo[:, None, :, :]
    p2 = A[:, :, :, None] * B_hi[:, None, :, :]
    p_lo = down(np.minimum(p1, p2))
    p_hi = up(np.maximum(p1, p2))
    s01_lo, s01_hi = iv_add(p_lo[:, :, 0, :], p_hi[:, :, 0, :], p_lo[:, :, 1, :], p_hi[:, :, 1, :])
    return iv_add(s01_lo, s01_hi, p_lo[:, :, 2, :], p_hi[:, :, 2, :])


# ---------------------------------------------------------------------------
# 2. Lorenz Vector Field, Jacobian, and Taylor-AD Recurrences
# ---------------------------------------------------------------------------
def lorenz_F_iv(X_lo, X_hi):
    """Evaluate Lorenz vector field F(X) on batch X: (B, 3)."""
    x_lo, x_hi = X_lo[:, 0], X_hi[:, 0]
    y_lo, y_hi = X_lo[:, 1], X_hi[:, 1]
    z_lo, z_hi = X_lo[:, 2], X_hi[:, 2]

    # dx = 10*(y - x)
    ymx_lo, ymx_hi = iv_sub(y_lo, y_hi, x_lo, x_hi)
    fx_lo, fx_hi = iv_scale_pos(SIGMA, ymx_lo, ymx_hi)

    # dy = 28*x - y - x*z
    rx_lo, rx_hi = iv_scale_pos(RHO, x_lo, x_hi)
    xz_lo, xz_hi = iv_mul(x_lo, x_hi, z_lo, z_hi)
    t1_lo, t1_hi = iv_sub(rx_lo, rx_hi, y_lo, y_hi)
    fy_lo, fy_hi = iv_sub(t1_lo, t1_hi, xz_lo, xz_hi)

    # dz = x*y - beta*z
    xy_lo, xy_hi = iv_mul(x_lo, x_hi, y_lo, y_hi)
    bz_lo, bz_hi = iv_mul(BETA_LO, BETA_HI, z_lo, z_hi)
    fz_lo, fz_hi = iv_sub(xy_lo, xy_hi, bz_lo, bz_hi)

    return (np.stack([fx_lo, fy_lo, fz_lo], axis=1), np.stack([fx_hi, fy_hi, fz_hi], axis=1))


def lorenz_DF_iv(X_lo, X_hi):
    """Evaluate Lorenz Jacobian matrix DF(X) on batch X: (B, 3) -> (B, 3, 3)."""
    B = X_lo.shape[0]
    J_lo = np.zeros((B, 3, 3), dtype=np.float64)
    J_hi = np.zeros((B, 3, 3), dtype=np.float64)
    # Row 0: [-10, 10, 0] (exact!)
    J_lo[:, 0, 0] = -SIGMA
    J_hi[:, 0, 0] = -SIGMA
    J_lo[:, 0, 1] = SIGMA
    J_hi[:, 0, 1] = SIGMA
    # Row 1: [28 - z, -1, -x]
    J_lo[:, 1, 0], J_hi[:, 1, 0] = iv_sub(RHO, RHO, X_lo[:, 2], X_hi[:, 2])
    J_lo[:, 1, 1] = -1.0
    J_hi[:, 1, 1] = -1.0
    J_lo[:, 1, 2] = -X_hi[:, 0]
    J_hi[:, 1, 2] = -X_lo[:, 0]
    # Row 2: [y, x, -beta]
    J_lo[:, 2, 0] = X_lo[:, 1]
    J_hi[:, 2, 0] = X_hi[:, 1]
    J_lo[:, 2, 1] = X_lo[:, 0]
    J_hi[:, 2, 1] = X_hi[:, 0]
    J_lo[:, 2, 2] = -BETA_HI
    J_hi[:, 2, 2] = -BETA_LO
    return J_lo, J_hi


def taylor_coeffs_state(X_lo, X_hi, order):
    """
    Compute Lorenz state Taylor coefficients X^[0..order] for batch (B, 3).
    Returns (C_lo, C_hi) of shape (order+1, B, 3).
    """
    B = X_lo.shape[0]
    C_lo = np.empty((order + 1, B, 3), dtype=np.float64)
    C_hi = np.empty((order + 1, B, 3), dtype=np.float64)
    C_lo[0] = X_lo
    C_hi[0] = X_hi

    for k in range(order):
        inv_lo = _INV_LO[k + 1]
        inv_hi = _INV_HI[k + 1]
        xk_lo, xk_hi = C_lo[k, :, 0], C_hi[k, :, 0]
        yk_lo, yk_hi = C_lo[k, :, 1], C_hi[k, :, 1]
        zk_lo, zk_hi = C_lo[k, :, 2], C_hi[k, :, 2]

        # dx = sigma*(y_k - x_k)/(k+1)
        ymx_lo, ymx_hi = iv_sub(yk_lo, yk_hi, xk_lo, xk_hi)
        sx_lo, sx_hi = iv_scale_pos(SIGMA, ymx_lo, ymx_hi)
        C_lo[k + 1, :, 0], C_hi[k + 1, :, 0] = iv_mul(sx_lo, sx_hi, inv_lo, inv_hi)

        # Cauchy sums: (x*z)_k and (x*y)_k
        xz_lo = np.zeros(B, dtype=np.float64)
        xz_hi = np.zeros(B, dtype=np.float64)
        xy_lo = np.zeros(B, dtype=np.float64)
        xy_hi = np.zeros(B, dtype=np.float64)
        for j in range(k + 1):
            p_lo, p_hi = iv_mul(C_lo[j, :, 0], C_hi[j, :, 0], C_lo[k - j, :, 2], C_hi[k - j, :, 2])
            xz_lo, xz_hi = iv_add(xz_lo, xz_hi, p_lo, p_hi)
            q_lo, q_hi = iv_mul(C_lo[j, :, 0], C_hi[j, :, 0], C_lo[k - j, :, 1], C_hi[k - j, :, 1])
            xy_lo, xy_hi = iv_add(xy_lo, xy_hi, q_lo, q_hi)

        # dy = (rho*x_k - y_k - (x*z)_k)/(k+1)
        rx_lo, rx_hi = iv_scale_pos(RHO, xk_lo, xk_hi)
        t1_lo, t1_hi = iv_sub(rx_lo, rx_hi, yk_lo, yk_hi)
        t2_lo, t2_hi = iv_sub(t1_lo, t1_hi, xz_lo, xz_hi)
        C_lo[k + 1, :, 1], C_hi[k + 1, :, 1] = iv_mul(t2_lo, t2_hi, inv_lo, inv_hi)

        # dz = ((x*y)_k - beta*z_k)/(k+1)
        bz_lo, bz_hi = iv_mul(BETA_LO, BETA_HI, zk_lo, zk_hi)
        t3_lo, t3_hi = iv_sub(xy_lo, xy_hi, bz_lo, bz_hi)
        C_lo[k + 1, :, 2], C_hi[k + 1, :, 2] = iv_mul(t3_lo, t3_hi, inv_lo, inv_hi)

    return C_lo, C_hi


def taylor_coeffs_state_and_jac(X_lo, X_hi, order, M0_lo=None, M0_hi=None):
    """
    Compute Lorenz state Taylor coefficients C^[0..order] (order+1, B, 3) AND
    3x3 variational Taylor coefficients M^[0..order] (order+1, B, 3, 3)
    starting from M^[0] = M0 (defaults to exact I_3).
    """
    B = X_lo.shape[0]
    C_lo, C_hi = taylor_coeffs_state(X_lo, X_hi, order)
    M_lo = np.zeros((order + 1, B, 3, 3), dtype=np.float64)
    M_hi = np.zeros((order + 1, B, 3, 3), dtype=np.float64)
    if M0_lo is None:
        eye = np.eye(3, dtype=np.float64)[None, :, :]
        M_lo[0] = eye
        M_hi[0] = eye
    else:
        M_lo[0] = M0_lo
        M_hi[0] = M0_hi

    for k in range(order):
        inv_lo = _INV_LO[k + 1]
        inv_hi = _INV_HI[k + 1]
        m0_lo, m0_hi = M_lo[k, :, 0, :], M_hi[k, :, 0, :]  # (B, 3)
        m1_lo, m1_hi = M_lo[k, :, 1, :], M_hi[k, :, 1, :]
        m2_lo, m2_hi = M_lo[k, :, 2, :], M_hi[k, :, 2, :]

        # dM0 = sigma*(M1 - M0)/(k+1)
        d0_lo, d0_hi = iv_sub(m1_lo, m1_hi, m0_lo, m0_hi)
        s0_lo, s0_hi = iv_scale_pos(SIGMA, d0_lo, d0_hi)
        M_lo[k + 1, :, 0, :], M_hi[k + 1, :, 0, :] = iv_mul(s0_lo, s0_hi, inv_lo, inv_hi)

        # Cauchy sums for dM1 and dM2:
        # s_xm2_zm0 = sum_j (x_j * M2_{k-j} + z_j * M0_{k-j})
        # s_xm1_ym0 = sum_j (x_j * M1_{k-j} + y_j * M0_{k-j})
        c1_lo = np.zeros((B, 3), dtype=np.float64)
        c1_hi = np.zeros((B, 3), dtype=np.float64)
        c2_lo = np.zeros((B, 3), dtype=np.float64)
        c2_hi = np.zeros((B, 3), dtype=np.float64)
        for j in range(k + 1):
            xj_lo = C_lo[j, :, 0:1]
            xj_hi = C_hi[j, :, 0:1]
            yj_lo = C_lo[j, :, 1:2]
            yj_hi = C_hi[j, :, 1:2]
            zj_lo = C_lo[j, :, 2:3]
            zj_hi = C_hi[j, :, 2:3]

            p_lo, p_hi = iv_mul(xj_lo, xj_hi, M_lo[k - j, :, 2, :], M_hi[k - j, :, 2, :])
            c1_lo, c1_hi = iv_add(c1_lo, c1_hi, p_lo, p_hi)
            p_lo, p_hi = iv_mul(zj_lo, zj_hi, M_lo[k - j, :, 0, :], M_hi[k - j, :, 0, :])
            c1_lo, c1_hi = iv_add(c1_lo, c1_hi, p_lo, p_hi)

            q_lo, q_hi = iv_mul(xj_lo, xj_hi, M_lo[k - j, :, 1, :], M_hi[k - j, :, 1, :])
            c2_lo, c2_hi = iv_add(c2_lo, c2_hi, q_lo, q_hi)
            q_lo, q_hi = iv_mul(yj_lo, yj_hi, M_lo[k - j, :, 0, :], M_hi[k - j, :, 0, :])
            c2_lo, c2_hi = iv_add(c2_lo, c2_hi, q_lo, q_hi)

        # dM1 = (rho*M0 - M1 - c1)/(k+1)
        rm0_lo, rm0_hi = iv_scale_pos(RHO, m0_lo, m0_hi)
        t1_lo, t1_hi = iv_sub(rm0_lo, rm0_hi, m1_lo, m1_hi)
        t2_lo, t2_hi = iv_sub(t1_lo, t1_hi, c1_lo, c1_hi)
        M_lo[k + 1, :, 1, :], M_hi[k + 1, :, 1, :] = iv_mul(t2_lo, t2_hi, inv_lo, inv_hi)

        # dM2 = (c2 - beta*M2)/(k+1)
        bm2_lo, bm2_hi = iv_mul(BETA_LO, BETA_HI, m2_lo, m2_hi)
        t3_lo, t3_hi = iv_sub(c2_lo, c2_hi, bm2_lo, bm2_hi)
        M_lo[k + 1, :, 2, :], M_hi[k + 1, :, 2, :] = iv_mul(t3_lo, t3_hi, inv_lo, inv_hi)

    return C_lo, C_hi, M_lo, M_hi


def horner_eval(C_lo, C_hi, h_lo, h_hi, order):
    """Evaluate sum_{k=0}^{order} C[k] * h^k via interval Horner's rule."""
    # h_lo, h_hi can be scalar or broadcastable to C_lo[0]
    s_lo = C_lo[order].copy()
    s_hi = C_hi[order].copy()
    for k in range(order - 1, -1, -1):
        p_lo, p_hi = iv_mul(s_lo, s_hi, h_lo, h_hi)
        s_lo, s_hi = iv_add(C_lo[k], C_hi[k], p_lo, p_hi)
    return s_lo, s_hi


def iv_pow_pos(h, p):
    """Rigorous interval enclosure of h^p for exact float64 h >= 0 and integer p >= 1."""
    lo, hi = h, h
    for _ in range(p - 1):
        lo, hi = iv_mul(lo, hi, h, h)
    return lo, hi


# ---------------------------------------------------------------------------
# 3. Picard-Lindelof A Priori Enclosures & Lohner-QR Rigorous ODE Step
# ---------------------------------------------------------------------------
def apriori_state(X_lo, X_hi, h):
    """
    Certify an a priori enclosure Y = [Y_lo, Y_hi] on [0, h] satisfying
      X + [0, h] * F(Y) subset Y  (componentwise strict inclusion).
    h can be float scalar or (B, 1) array (>= 0).
    Returns (Y_lo, Y_hi, ok_mask) where ok_mask has shape (B,).
    """
    B = X_lo.shape[0]
    h_arr = np.broadcast_to(np.asarray(h, dtype=np.float64), (B,))[:, None]
    # Initial guess from 1st-order Euler hull inflated by 1.5x + tiny margin
    F0_lo, F0_hi = lorenz_F_iv(X_lo, X_hi)
    step_lo, step_hi = iv_mul(0.0, h_arr, F0_lo, F0_hi)
    cand_lo, cand_hi = iv_add(X_lo, X_hi, step_lo, step_hi)
    rad = np.maximum(0.5 * (cand_hi - cand_lo), 1e-9)
    Y_lo = down(cand_lo - 0.5 * rad)
    Y_hi = up(cand_hi + 0.5 * rad)

    ok = np.zeros(B, dtype=bool)
    for _ in range(8):
        FY_lo, FY_hi = lorenz_F_iv(Y_lo, Y_hi)
        dY_lo, dY_hi = iv_mul(0.0, h_arr, FY_lo, FY_hi)
        Z_lo, Z_hi = iv_add(X_lo, X_hi, dY_lo, dY_hi)
        # Check Z subset Y (and finite)
        finite = np.all(
            np.isfinite(Z_lo) & np.isfinite(Z_hi) & (np.abs(Z_lo) < _MAX_SAFE) & (np.abs(Z_hi) < _MAX_SAFE),
            axis=1,
        )
        inside = finite & np.all((Z_lo >= Y_lo) & (Z_hi <= Y_hi), axis=1)
        # Tighten Y to Z where already verified (still valid because Z subset Y => F(Z) subset F(Y) => X+[0,h]F(Z) subset Z!)
        Y_lo = np.where(
            inside[:, None], Z_lo, down(np.minimum(Y_lo, Z_lo) - 0.35 * np.maximum(Z_hi - Z_lo, 1e-10))
        )
        Y_hi = np.where(
            inside[:, None], Z_hi, up(np.maximum(Y_hi, Z_hi) + 0.35 * np.maximum(Z_hi - Z_lo, 1e-10))
        )
        ok = inside
        if np.all(ok):
            break
    return Y_lo, Y_hi, ok


def apriori_var(Y_lo, Y_hi, h):
    """
    Certify an a priori enclosure M_tilde on [0, h] for dM/dt = DF(x(t)) M, M(0) = I_3,
    satisfying  I_3 + [0, h] * DF(Y) @ M_tilde subset M_tilde.
    Returns (M_lo, M_hi, ok_mask).
    """
    B = Y_lo.shape[0]
    h_arr = np.broadcast_to(np.asarray(h, dtype=np.float64), (B,))[:, None, None]
    J_lo, J_hi = lorenz_DF_iv(Y_lo, Y_hi)
    eye = np.broadcast_to(np.eye(3, dtype=np.float64)[None, :, :], (B, 3, 3)).copy()

    # Initial guess: I_3 + [0, h] * J expanded slightly
    d0_lo, d0_hi = iv_mul(0.0, h_arr, J_lo, J_hi)
    M_lo, M_hi = iv_add(eye, eye, d0_lo, d0_hi)
    rad = np.maximum(0.5 * (M_hi - M_lo), 1e-6)
    M_lo = down(M_lo - rad)
    M_hi = up(M_hi + rad)

    ok = np.zeros(B, dtype=bool)
    for _ in range(10):
        JM_lo, JM_hi = iv_matmul_3(J_lo, J_hi, M_lo, M_hi)
        dM_lo, dM_hi = iv_mul(0.0, h_arr, JM_lo, JM_hi)
        Z_lo, Z_hi = iv_add(eye, eye, dM_lo, dM_hi)
        finite = np.all(np.isfinite(Z_lo) & np.isfinite(Z_hi), axis=(1, 2))
        inside = finite & np.all((Z_lo >= M_lo) & (Z_hi <= M_hi), axis=(1, 2))
        M_lo = np.where(
            inside[:, None, None], Z_lo, down(np.minimum(M_lo, Z_lo) - 0.5 * np.maximum(Z_hi - Z_lo, 1e-8))
        )
        M_hi = np.where(
            inside[:, None, None], Z_hi, up(np.maximum(M_hi, Z_hi) + 0.5 * np.maximum(Z_hi - Z_lo, 1e-8))
        )
        ok = inside
        if np.all(ok):
            break
    return M_lo, M_hi, ok


def qr_frame_and_inv(A_mid, r_rad):
    """
    Build well-conditioned approximate orthogonal frame Q (B, 3, 3) aligned with
    the columns of A_mid ordered by descending ||A_mid[:, j]|| * r_rad[j],
    and compute a interval Neumann-series interval enclosure of Q^{-1}.
    Returns (Q, Qinv_lo, Qinv_hi, ok_mask).
    """
    B = A_mid.shape[0]
    # Scale column norms by r_rad to prioritize the widest stretching direction first
    col_norms = np.linalg.norm(A_mid, axis=1) * np.maximum(r_rad, 1e-15)  # (B, 3)
    order = np.argsort(-col_norms, axis=1)  # descending

    Q = np.empty((B, 3, 3), dtype=np.float64)
    # Vectorized Gram-Schmidt in 3D with fallback to canonical basis if degenerate
    # Gather ordered columns
    idx_b = np.arange(B)[:, None]
    v0 = A_mid[idx_b, :, order[:, 0:1]][:, 0, :]  # (B, 3)
    v1 = A_mid[idx_b, :, order[:, 1:2]][:, 0, :]
    v2 = A_mid[idx_b, :, order[:, 2:3]][:, 0, :]

    # Normalize v0
    n0 = np.linalg.norm(v0, axis=1, keepdims=True)
    e0 = np.where(n0 > 1e-14, v0 / np.maximum(n0, 1e-30), np.array([1.0, 0.0, 0.0]))

    # Orthogonalize v1 against e0
    u1 = v1 - np.sum(v1 * e0, axis=1, keepdims=True) * e0
    n1 = np.linalg.norm(u1, axis=1, keepdims=True)
    # Fallback vector orthogonal to e0 if u1 is degenerate
    fb1 = np.where(np.abs(e0[:, 0:1]) < 0.8, np.array([1.0, 0.0, 0.0]), np.array([0.0, 1.0, 0.0]))
    fb1 = fb1 - np.sum(fb1 * e0, axis=1, keepdims=True) * e0
    fb1 = fb1 / np.linalg.norm(fb1, axis=1, keepdims=True)
    e1 = np.where(n1 > 1e-14, u1 / np.maximum(n1, 1e-30), fb1)

    # e2 = e0 x e1 (guaranteed orthogonal to both!)
    e2 = np.cross(e0, e1)
    n2 = np.linalg.norm(e2, axis=1, keepdims=True)
    e2 = e2 / np.maximum(n2, 1e-30)

    Q[:, :, 0] = e0
    Q[:, :, 1] = e1
    Q[:, :, 2] = e2

    # Rigorous enclosure of Q^{-1} via Neumann series on Delta = Q^T Q - I:
    # Since Q^{-1} = (I + Delta)^{-1} Q^T = Q^T + ( (I+Delta)^{-1} - I ) Q^T,
    # and ||(I+Delta)^{-1} - I||_inf <= eps / (1 - eps) where eps = ||Delta||_inf < 1,
    # we have | (Q^{-1} - Q^T)_{ij} | <= (eps/(1-eps)) * ||Q^T||_inf
    # Wait: even simpler, Q^{-1} = Q^T (I + Delta_R)^{-1} or (I + Delta)^{-1} Q^T:
    # Let D_lo, D_hi = Q^T @ Q - I in outward-rounded interval arithmetic
    QT = np.swapaxes(Q, 1, 2)
    QTQ_lo, QTQ_hi = iv_matmul_point_left_3(QT, Q, Q)
    eye = np.eye(3, dtype=np.float64)[None, :, :]
    D_lo, D_hi = iv_sub(QTQ_lo, QTQ_hi, eye, eye)
    # Infinity norm bound ||Delta||_inf = max_i sum_j |Delta_{ij}| (rounded UP!)
    abs_D = iv_abs_max(D_lo, D_hi)  # (B, 3, 3)
    row_s01 = up(abs_D[:, :, 0] + abs_D[:, :, 1])
    row_s = up(row_s01 + abs_D[:, :, 2])
    eps = np.max(row_s, axis=1)  # (B,)

    ok = np.isfinite(eps) & (eps < 0.01)
    # err_mat_norm = eps / (1 - eps) rounded UP
    denom_lo = down(1.0 - np.where(ok, eps, 0.0))
    fac = up(np.where(ok, eps, np.nan) / denom_lo)  # (B,)
    # ||Q^T||_inf <= 3 (or exact row sum of |Q^T|)
    abs_QT = np.abs(QT)
    qt_norm = np.max(up(up(abs_QT[:, :, 0] + abs_QT[:, :, 1]) + abs_QT[:, :, 2]), axis=1)
    # Actually row-wise bound: |( (I+D)^{-1} - I ) Q^T|_{ij} <= fac * max_k |Q^T_{kj}| <= fac * 1.01
    col_max_QT = np.max(abs_QT, axis=1)  # (B, 3)
    delta_ij = up(fac[:, None, None] * col_max_QT[:, None, :])  # (B, 1, 3) -> broadcasts to (B, 3, 3)

    Qinv_lo = down(QT - delta_ij)
    Qinv_hi = up(QT + delta_ij)
    return Q, Qinv_lo, Qinv_hi, ok


def lohner_hull(x_hat, Q, r_lo, r_hi):
    """Axis-aligned interval hull of Lohner box x_hat + Q * r."""
    Qr_lo, Qr_hi = iv_matvec_point_M_3(Q, r_lo, r_hi)
    return iv_add(x_hat, x_hat, Qr_lo, Qr_hi)


def lohner_step(x_hat, Q, r_lo, r_hi, h, order=14, compute_var=True):
    """
    Perform ONE validated Lohner-QR Taylor step of order `order` and step size `h`
    (scalar or (B,) array >= 0) for a batch of B boxes.

    Returns dict with:
      ok: (B,) bool mask
      x_hat, Q, r_lo, r_hi: updated Lohner state
      Y_lo, Y_hi: a priori state enclosure on [0, h]
      DPhi_lo, DPhi_hi: (B, 3, 3) step Jacobian enclosure DPhi_h(X) (if compute_var)
      M_tilde_lo, M_tilde_hi: a priori variational enclosure on [0, h] (if compute_var)
    """
    B = x_hat.shape[0]
    h_vec = np.broadcast_to(np.asarray(h, dtype=np.float64), (B,))
    h_col = h_vec[:, None]
    h_mat = h_vec[:, None, None]

    # 1. Axis-aligned hull of current box X (hulled with center 0 so x_hat in X is ALWAYS guaranteed for MVT!)
    X_lo, X_hi = lohner_hull(x_hat, Q, np.minimum(r_lo, 0.0), np.maximum(r_hi, 0.0))

    # 2. Certify a priori state enclosure Y on [0, h]
    Y_lo, Y_hi, ok = apriori_state(X_lo, X_hi, h_vec)
    if not np.any(ok):
        return {"ok": ok}

    # 3. Point-interval evaluation T_p(x_hat)
    Cx_lo, Cx_hi = taylor_coeffs_state(x_hat, x_hat, order)
    Tx_lo, Tx_hi = horner_eval(Cx_lo, Cx_hi, h_col, h_col, order)
    x_hat_new = 0.5 * (Tx_lo + Tx_hi)
    # Absorb center rounding error into remainder c_err = Tx - x_hat_new
    c_err_lo, c_err_hi = iv_sub(Tx_lo, Tx_hi, x_hat_new, x_hat_new)

    # 4. Jacobian of order-p Taylor map DT_p(X)
    _, _, MX_lo, MX_hi = taylor_coeffs_state_and_jac(X_lo, X_hi, order)
    J_lo, J_hi = horner_eval(MX_lo, MX_hi, h_mat, h_mat, order)

    # 5. Taylor remainders E = h^{order+1} F^[order+1](Y) (and EJ for DPhi_h if compute_var)
    hp1_lo, hp1_hi = iv_pow_pos(h_vec, order + 1)
    DPhi_lo = DPhi_hi = M_tilde_lo = M_tilde_hi = None
    if compute_var:
        M_tilde_lo, M_tilde_hi, ok_v = apriori_var(Y_lo, Y_hi, h_vec)
        ok = ok & ok_v
        CY_lo, CY_hi, MY_lo, MY_hi = taylor_coeffs_state_and_jac(
            Y_lo, Y_hi, order + 1, M_tilde_lo, M_tilde_hi
        )
        EJ_lo, EJ_hi = iv_mul(
            hp1_lo[:, None, None], hp1_hi[:, None, None], MY_lo[order + 1], MY_hi[order + 1]
        )
        DPhi_lo, DPhi_hi = iv_add(J_lo, J_hi, EJ_lo, EJ_hi)
    else:
        CY_lo, CY_hi = taylor_coeffs_state(Y_lo, Y_hi, order + 1)

    E_lo, E_hi = iv_mul(hp1_lo[:, None], hp1_hi[:, None], CY_lo[order + 1], CY_hi[order + 1])
    Etot_lo, Etot_hi = iv_add(c_err_lo, c_err_hi, E_lo, E_hi)

    # 6. Lohner QR update:
    #   X_new subset x_hat_new + (J @ Q) * r + Etot
    #                = x_hat_new + Q_new * [ (Q_new^{-1} (J @ Q)) * r + Q_new^{-1} Etot ]
    JQ_lo, JQ_hi = iv_matmul_point_right_3(J_lo, J_hi, Q)
    A_mid = 0.5 * (JQ_lo + JQ_hi)
    r_rad = 0.5 * (r_hi - r_lo)
    Q_new, Qinv_lo, Qinv_hi, ok_q = qr_frame_and_inv(A_mid, r_rad)
    ok = ok & ok_q

    Rmat_lo, Rmat_hi = iv_matmul_3(Qinv_lo, Qinv_hi, JQ_lo, JQ_hi)
    term1_lo, term1_hi = iv_matvec_3(Rmat_lo, Rmat_hi, r_lo, r_hi)
    term2_lo, term2_hi = iv_matvec_3(Qinv_lo, Qinv_hi, Etot_lo, Etot_hi)
    r_lo_new, r_hi_new = iv_add(term1_lo, term1_hi, term2_lo, term2_hi)

    # Center r_new around 0 by shifting x_hat_new if center drifted (keeps r tight around 0!)
    # Wait: x_hat_new + Q_new * (r_mid + (r - r_mid)) = (x_hat_new + Q_new*r_mid) + Q_new*(r - r_mid),
    # which would require rigorous error absorption for Q_new*r_mid. Skipping shift is 100% exact
    # because r_mid is already ~1e-16 when starting centered Still check finiteness:
    finite = np.all(np.isfinite(r_lo_new) & np.isfinite(r_hi_new), axis=1) & np.all(
        np.isfinite(x_hat_new), axis=1
    )
    if compute_var:
        finite = finite & np.all(np.isfinite(DPhi_lo) & np.isfinite(DPhi_hi), axis=(1, 2))
    ok = ok & finite

    return {
        "ok": ok,
        "x_hat": x_hat_new,
        "Q": Q_new,
        "Qinv_lo": Qinv_lo,
        "Qinv_hi": Qinv_hi,
        "r_lo": r_lo_new,
        "r_hi": r_hi_new,
        "Y_lo": Y_lo,
        "Y_hi": Y_hi,
        "DPhi_lo": DPhi_lo,
        "DPhi_hi": DPhi_hi,
        "M_tilde_lo": M_tilde_lo,
        "M_tilde_hi": M_tilde_hi,
    }


def lohner_mat_hull(M_hat, Q, S_lo, S_hi):
    """Axis-aligned interval hull of Lohner matrix M_hat + Q @ S (B, 3, 2)."""
    QS_lo, QS_hi = iv_matmul_point_left_3(Q, S_lo, S_hi)
    return iv_add(M_hat, M_hat, QS_lo, QS_hi)


def lohner_mat_update(M_hat, Q_old, S_lo, S_hi, DP_lo, DP_hi, Q_new, Qinv_lo, Qinv_hi):
    """
    Propagate Lohner-represented 3x2 tangent matrix M = M_hat + Q_old @ S through
    step Jacobian DPhi in [DP_lo, DP_hi], re-expressing in frame Q_new:
      DPhi @ M subset M_hat_new + Q_new @ S_new
    ZERO wrapping effect because Q_new^{-1} (DPhi @ Q_old) is upper triangular
    """
    # 1. Center image: DM = DPhi @ M_hat (exact float64 right factor!)
    p1 = DP_lo[:, :, :, None] * M_hat[:, None, :, :]
    p2 = DP_hi[:, :, :, None] * M_hat[:, None, :, :]
    p_lo = down(np.minimum(p1, p2))
    p_hi = up(np.maximum(p1, p2))
    s01_lo, s01_hi = iv_add(p_lo[:, :, 0, :], p_hi[:, :, 0, :], p_lo[:, :, 1, :], p_hi[:, :, 1, :])
    DM_lo, DM_hi = iv_add(s01_lo, s01_hi, p_lo[:, :, 2, :], p_hi[:, :, 2, :])

    M_hat_new = 0.5 * (DM_lo + DM_hi)
    dC_lo, dC_hi = iv_sub(DM_lo, DM_hi, M_hat_new, M_hat_new)

    # 2. Propagate S in the rotated upper-triangular basis: R_D = Q_new^{-1} @ (DPhi @ Q_old)
    DQ_lo, DQ_hi = iv_matmul_point_right_3(DP_lo, DP_hi, Q_old)
    RD_lo, RD_hi = iv_matmul_3(Qinv_lo, Qinv_hi, DQ_lo, DQ_hi)
    t1_lo, t1_hi = iv_matmul_3(RD_lo, RD_hi, S_lo, S_hi)
    t2_lo, t2_hi = iv_matmul_3(Qinv_lo, Qinv_hi, dC_lo, dC_hi)
    S_lo_new, S_hi_new = iv_add(t1_lo, t1_hi, t2_lo, t2_hi)
    return M_hat_new, S_lo_new, S_hi_new


# ---------------------------------------------------------------------------
# 4. Validated Poincare Return Map on Sigma = {z = 27} (dz/dt < 0)
# ---------------------------------------------------------------------------
def _project_section_crossing(
    x_hat, Q, r_lo, r_hi, M_hat, S_lo, S_hi, t_pre_lo, t_pre_hi, h_bracket, order=14
):
    """
    Given boxes strictly ABOVE z = 27 at t_pre (z_lo > 27) that cross strictly
    BELOW z = 27 within step h_bracket, compute narrow certified enclosures of:
      - tau in [tau_lo, tau_hi] via Interval Newton on z(t) = 27
      - R(X) in [x1_lo, x1_hi] x [y1_lo, y1_hi] via Mean-Value section projection
      - DR(X) in [DR_lo, DR_hi] (2x2) via exact tangent projection Pi_{R(x)}(DPhi_tau)
    """
    B = x_hat.shape[0]
    # 1. Verify full crossing bracket [0, h_bracket]
    st_br = lohner_step(x_hat, Q, r_lo, r_hi, h_bracket, order=order, compute_var=True)
    ok = st_br["ok"].copy()
    if not np.any(ok):
        return {"ok": ok}
    Y_lo, Y_hi = st_br["Y_lo"], st_br["Y_hi"]

    # Check pre-box strictly above 27 and post-box strictly below 27
    Xpre_lo, Xpre_hi = lohner_hull(x_hat, Q, r_lo, r_hi)
    Xpost_lo, Xpost_hi = lohner_hull(st_br["x_hat"], st_br["Q"], st_br["r_lo"], st_br["r_hi"])
    ok = ok & (Xpre_lo[:, 2] > Z_SEC) & (Xpost_hi[:, 2] < Z_SEC)

    # Verify strict downward transversality F_z(Y) < 0 on entire crossing bracket
    FY_lo, FY_hi = lorenz_F_iv(Y_lo, Y_hi)
    Fz_lo, Fz_hi = FY_lo[:, 2], FY_hi[:, 2]
    ok = ok & (Fz_hi < 0.0)

    # 2. Interval Newton polish for crossing time h in [dt_lo, dt_hi] subset [0, h_bracket]
    # First find sharp center crossing time h_mid using point-Taylor Newton (non-rigorous guess, clamped to [0, h_bracket])
    dt_lo = np.zeros(B, dtype=np.float64)
    dt_hi = np.broadcast_to(np.asarray(h_bracket, dtype=np.float64), (B,)).copy()

    for _it in range(6):
        h_mid = 0.5 * (dt_lo + dt_hi)
        # Rigorous evaluation of z(h_mid) via Lohner step from pre-box
        st_m = lohner_step(x_hat, Q, r_lo, r_hi, np.where(ok, h_mid, 0.0), order=order, compute_var=False)
        ok = ok & st_m["ok"]
        if not np.any(ok):
            return {"ok": ok}
        Xm_lo, Xm_hi = lohner_hull(st_m["x_hat"], st_m["Q"], st_m["r_lo"], st_m["r_hi"])
        zm_lo, zm_hi = iv_sub(Xm_lo[:, 2], Xm_hi[:, 2], Z_SEC, Z_SEC)
        # Newton step: h_new = h_mid - (z(h_mid) - 27) / F_z(Y)
        q_lo, q_hi = iv_div(zm_lo, zm_hi, Fz_lo, Fz_hi)
        hn_lo, hn_hi = iv_sub(h_mid, h_mid, q_lo, q_hi)
        dt_lo, dt_hi = iv_intersect(dt_lo, dt_hi, hn_lo, hn_hi)
        ok = ok & (dt_lo <= dt_hi)
        if not np.any(ok):
            return {"ok": ok}

    # 3. Evaluate Lohner state + variational matrix at EXACT center time h_star = mid(dt_lo, dt_hi)
    h_star = np.where(ok, 0.5 * (dt_lo + dt_hi), 0.0)
    st_s = lohner_step(x_hat, Q, r_lo, r_hi, h_star, order=order, compute_var=True)
    ok = ok & st_s["ok"]
    if not np.any(ok):
        return {"ok": ok}
    xh_s, Q_s, r_s_lo, r_s_hi = st_s["x_hat"], st_s["Q"], st_s["r_lo"], st_s["r_hi"]

    # Tighter a priori enclosure Y_tight around the actual crossing interval [dt_lo, dt_hi]
    st_lo = lohner_step(x_hat, Q, r_lo, r_hi, np.where(ok, dt_lo, 0.0), order=order, compute_var=False)
    ok = ok & st_lo["ok"]
    if not np.any(ok):
        return {"ok": ok}
    Xatlo_lo, Xatlo_hi = lohner_hull(st_lo["x_hat"], st_lo["Q"], st_lo["r_lo"], st_lo["r_hi"])
    delta_h = np.where(ok, up(dt_hi - dt_lo), 0.0)
    Yt_lo, Yt_hi, ok_yt = apriori_state(Xatlo_lo, Xatlo_hi, delta_h)
    ok = ok & ok_yt
    Ft_lo, Ft_hi = lorenz_F_iv(Yt_lo, Yt_hi)
    ok = ok & (Ft_hi[:, 2] < 0.0)

    # 4. Mean-Value Section Projection for narrow R(X) on Sigma = {z = 27}
    # For any x_s = xh_s + Q_s * r_s at time h_star, exact crossing occurs at h_star + d_tau
    # with d_tau = -(z_s - 27) / F_z(xi_z) and xy(tau) = xy_s + d_tau * F_xy(xi_xy),
    # where xi_z, xi_xy lie in Y_tight
    # Therefore:
    #   R_xy(x) = xh_s_xy - (xh_s_z - 27) * (F_xy / F_z)
    #             + (Q_s_xy - (F_xy / F_z) * Q_s_z) * r_s  !
    ratio_x_lo, ratio_x_hi = iv_div(Ft_lo[:, 0], Ft_hi[:, 0], Ft_lo[:, 2], Ft_hi[:, 2])
    ratio_y_lo, ratio_y_hi = iv_div(Ft_lo[:, 1], Ft_hi[:, 1], Ft_lo[:, 2], Ft_hi[:, 2])

    dz0_lo, dz0_hi = iv_sub(xh_s[:, 2], xh_s[:, 2], Z_SEC, Z_SEC)
    # Center shift
    sx_lo, sx_hi = iv_mul(dz0_lo, dz0_hi, ratio_x_lo, ratio_x_hi)
    sy_lo, sy_hi = iv_mul(dz0_lo, dz0_hi, ratio_y_lo, ratio_y_hi)
    c1x_lo, c1x_hi = iv_sub(xh_s[:, 0], xh_s[:, 0], sx_lo, sx_hi)
    c1y_lo, c1y_hi = iv_sub(xh_s[:, 1], xh_s[:, 1], sy_lo, sy_hi)

    # Projected matrix rows P_x = Q_s[0,:] - ratio_x * Q_s[2,:], P_y = Q_s[1,:] - ratio_y * Q_s[2,:]
    rqx_lo, rqx_hi = iv_mul(ratio_x_lo[:, None], ratio_x_hi[:, None], Q_s[:, 2, :], Q_s[:, 2, :])
    Px_lo, Px_hi = iv_sub(Q_s[:, 0, :], Q_s[:, 0, :], rqx_lo, rqx_hi)
    rqy_lo, rqy_hi = iv_mul(ratio_y_lo[:, None], ratio_y_hi[:, None], Q_s[:, 2, :], Q_s[:, 2, :])
    Py_lo, Py_hi = iv_sub(Q_s[:, 1, :], Q_s[:, 1, :], rqy_lo, rqy_hi)

    # Dot P_x . r_s and P_y . r_s
    def _dot3(a_lo, a_hi, b_lo, b_hi):
        p_lo, p_hi = iv_mul(a_lo, a_hi, b_lo, b_hi)
        s01_lo, s01_hi = iv_add(p_lo[:, 0], p_hi[:, 0], p_lo[:, 1], p_hi[:, 1])
        return iv_add(s01_lo, s01_hi, p_lo[:, 2], p_hi[:, 2])

    dxr_lo, dxr_hi = _dot3(Px_lo, Px_hi, r_s_lo, r_s_hi)
    dyr_lo, dyr_hi = _dot3(Py_lo, Py_hi, r_s_lo, r_s_hi)
    x1_lo, x1_hi = iv_add(c1x_lo, c1x_hi, dxr_lo, dxr_hi)
    y1_lo, y1_hi = iv_add(c1y_lo, c1y_hi, dyr_lo, dyr_hi)

    # 5. Certified Poincare Jacobian DR (B, 2, 2) using Lohner-projected M_acc
    # Apply the 2x3 section projection Pi = [I_2, -F_xy/F_z] DIRECTLY to Q_s and Mhat_s
    # BEFORE taking the hull — this cancels the huge flow-direction component of S_s
    Mhat_s, Ss_lo, Ss_hi = lohner_mat_update(
        M_hat, Q, S_lo, S_hi, st_s["DPhi_lo"], st_s["DPhi_hi"], st_s["Q"], st_s["Qinv_lo"], st_s["Qinv_hi"]
    )
    Q_s_mat = st_s["Q"]

    # Section projection Pi at R(x) in [x1_lo, x1_hi] x [y1_lo, y1_hi] x {27}
    X1_lo = np.stack([x1_lo, y1_lo, np.full(B, Z_SEC)], axis=1)
    X1_hi = np.stack([x1_hi, y1_hi, np.full(B, Z_SEC)], axis=1)
    F1_lo, F1_hi = lorenz_F_iv(X1_lo, X1_hi)
    ok = ok & (F1_hi[:, 2] < 0.0)
    rx1_lo, rx1_hi = iv_div(F1_lo[:, 0], F1_hi[:, 0], F1_lo[:, 2], F1_hi[:, 2])
    ry1_lo, ry1_hi = iv_div(F1_lo[:, 1], F1_hi[:, 1], F1_lo[:, 2], F1_hi[:, 2])

    # Project center matrix: Pi @ Mhat_s (B, 2, 2)
    p0_lo, p0_hi = iv_mul(rx1_lo[:, None], rx1_hi[:, None], Mhat_s[:, 2, :], Mhat_s[:, 2, :])
    pm0_lo, pm0_hi = iv_sub(Mhat_s[:, 0, :], Mhat_s[:, 0, :], p0_lo, p0_hi)
    p1_lo, p1_hi = iv_mul(ry1_lo[:, None], ry1_hi[:, None], Mhat_s[:, 2, :], Mhat_s[:, 2, :])
    pm1_lo, pm1_hi = iv_sub(Mhat_s[:, 1, :], Mhat_s[:, 1, :], p1_lo, p1_hi)

    # Project frame matrix: Pi @ Q_s (B, 2, 3), then multiply by Ss (B, 3, 2)
    pq0_lo, pq0_hi = iv_sub(
        Q_s_mat[:, 0, :],
        Q_s_mat[:, 0, :],
        *iv_mul(rx1_lo[:, None], rx1_hi[:, None], Q_s_mat[:, 2, :], Q_s_mat[:, 2, :]),
    )
    pq1_lo, pq1_hi = iv_sub(
        Q_s_mat[:, 1, :],
        Q_s_mat[:, 1, :],
        *iv_mul(ry1_lo[:, None], ry1_hi[:, None], Q_s_mat[:, 2, :], Q_s_mat[:, 2, :]),
    )

    def _mat23_32(A_lo, A_hi, B_lo, B_hi):
        # A: (B, 3), B: (B, 3, 2) -> (B, 2)
        pr_lo, pr_hi = iv_mul(A_lo[:, :, None], A_hi[:, :, None], B_lo, B_hi)
        s01_lo, s01_hi = iv_add(pr_lo[:, 0, :], pr_hi[:, 0, :], pr_lo[:, 1, :], pr_hi[:, 1, :])
        return iv_add(s01_lo, s01_hi, pr_lo[:, 2, :], pr_hi[:, 2, :])

    ps0_lo, ps0_hi = _mat23_32(pq0_lo, pq0_hi, Ss_lo, Ss_hi)
    ps1_lo, ps1_hi = _mat23_32(pq1_lo, pq1_hi, Ss_lo, Ss_hi)
    dr_base0_lo, dr_base0_hi = iv_add(pm0_lo, pm0_hi, ps0_lo, ps0_hi)
    dr_base1_lo, dr_base1_hi = iv_add(pm1_lo, pm1_hi, ps1_lo, ps1_hi)

    # Bound time-variation term Pi @ (M(tau) - M(h_star)) over t in [dt_lo, dt_hi]:
    # M(tau) - M(h_star) in [-half_dt, half_dt] * DF(Y_tight) @ M_env.
    # Project Pi @ (DF(Y_tight) @ M_env) = (Pi @ DF(Y_tight)) @ M_env FIRST to cancel flow component
    half_dt = up(np.maximum(h_star - dt_lo, dt_hi - h_star))
    J_t_lo, J_t_hi = lorenz_DF_iv(Yt_lo, Yt_hi)
    abs_Jt = iv_abs_max(J_t_lo, J_t_hi)
    L_Jt = np.max(up(up(abs_Jt[:, :, 0] + abs_Jt[:, :, 1]) + abs_Jt[:, :, 2]), axis=1)
    alpha_t = up(half_dt * L_Jt)
    too_wide = alpha_t >= 0.5
    ok = ok & (~too_wide)

    Mstar_lo, Mstar_hi = lohner_mat_hull(Mhat_s, Q_s_mat, Ss_lo, Ss_hi)
    M_col_max = np.max(iv_abs_max(Mstar_lo, Mstar_hi), axis=1, keepdims=True)
    err_fac = up(np.where(ok, alpha_t, np.nan) / down(1.0 - np.where(ok, alpha_t, 0.0)))
    M_rad = up(err_fac[:, None, None] * M_col_max)
    Menv_lo = down(Mstar_lo - M_rad)
    Menv_hi = up(Mstar_hi + M_rad)

    # Compute Pi @ DF(Y_tight) (2x3) first
    pJ0_lo, pJ0_hi = iv_sub(
        J_t_lo[:, 0, :],
        J_t_hi[:, 0, :],
        *iv_mul(rx1_lo[:, None], rx1_hi[:, None], J_t_lo[:, 2, :], J_t_hi[:, 2, :]),
    )
    pJ1_lo, pJ1_hi = iv_sub(
        J_t_lo[:, 1, :],
        J_t_hi[:, 1, :],
        *iv_mul(ry1_lo[:, None], ry1_hi[:, None], J_t_lo[:, 2, :], J_t_hi[:, 2, :]),
    )
    # Apply (Pi @ DF) to Mhat_s + (Menv - Mhat_s) -> even tighter: apply directly to Menv
    dJM0_lo, dJM0_hi = _mat23_32(pJ0_lo, pJ0_hi, Menv_lo, Menv_hi)
    dJM1_lo, dJM1_hi = _mat23_32(pJ1_lo, pJ1_hi, Menv_lo, Menv_hi)
    dR0_lo, dR0_hi = iv_mul(-half_dt[:, None], half_dt[:, None], dJM0_lo, dJM0_hi)
    dR1_lo, dR1_hi = iv_mul(-half_dt[:, None], half_dt[:, None], dJM1_lo, dJM1_hi)

    dr0_lo, dr0_hi = iv_add(dr_base0_lo, dr_base0_hi, dR0_lo, dR0_hi)
    dr1_lo, dr1_hi = iv_add(dr_base1_lo, dr_base1_hi, dR1_lo, dR1_hi)

    DR_lo = np.stack([dr0_lo, dr1_lo], axis=1)  # (B, 2, 2)
    DR_hi = np.stack([dr0_hi, dr1_hi], axis=1)

    tau_lo, tau_hi = iv_add(t_pre_lo, t_pre_hi, dt_lo, dt_hi)
    ok = (
        ok
        & np.all(np.isfinite(DR_lo) & np.isfinite(DR_hi), axis=(1, 2))
        & np.isfinite(tau_lo)
        & np.isfinite(tau_hi)
    )
    return {
        "ok": ok,
        "too_wide": too_wide,
        "x1_lo": x1_lo,
        "x1_hi": x1_hi,
        "y1_lo": y1_lo,
        "y1_hi": y1_hi,
        "tau_lo": tau_lo,
        "tau_hi": tau_hi,
        "DR_lo": DR_lo,
        "DR_hi": DR_hi,
    }


def no_return(a, b, oldhi, depart=False):
    # A downward section crossing requires z=27 and xy <= 72.
    xy, XY = iv_mul(a[:, 0], b[:, 0], a[:, 1], b[:, 1])
    ok = (b[:, 2] < 27.0) | ((oldhi <= 27.0) & (XY < 72.0))
    if not depart:
        ok |= (a[:, 2] > 27.0) | (xy > 72.0)
    return ok


def poincare_return_rigorous(
    x_lo=None,
    x_hi=None,
    y_lo=None,
    y_hi=None,
    h_init=0.015625,
    order=14,
    max_steps=350,
    max_t=4.0,
    init_lohner=None,
    init_M0=None,
):
    """
    Rigorous vectorized Poincare first-return map on Sigma = {z = 27} (dz/dt < 0)
    for a batch of B initial boxes on Sigma.

    Either pass axis-aligned (x_lo, x_hi, y_lo, y_hi), OR pass
    init_lohner=(x_hat, Q, r_lo, r_hi) for tilted parallelograms on Sigma
    (with x_hat[:,2] == 27 and Q[:,2,:] == [0,0,1], r[:,2] == 0).

    Returns dict with:
      ok: (B,) bool — True iff return crossing and Jacobian are 100% certified
      x1_lo, x1_hi, y1_lo, y1_hi: (B,) certified return box on Sigma
      tau_lo, tau_hi: (B,) certified return time
      DR_lo, DR_hi: (B, 2, 2) certified Poincare Jacobian DR
      wing_sign: (B,) +1 if x_lo > 0 at min(z), -1 if x_hi < 0, 0 if undetermined
      steps_used: (B,) int
    """
    if init_lohner is not None:
        x_hat, Q, r_lo, r_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_lohner]
        B = x_hat.shape[0]
    else:
        x_lo = np.asarray(x_lo, dtype=np.float64)
        x_hi = np.asarray(x_hi, dtype=np.float64)
        y_lo = np.asarray(y_lo, dtype=np.float64)
        y_hi = np.asarray(y_hi, dtype=np.float64)
        B = x_lo.shape[0]
        xm = 0.5 * (x_lo + x_hi)
        ym = 0.5 * (y_lo + y_hi)
        x_hat = np.stack([xm, ym, np.full(B, Z_SEC)], axis=1)
        Q = np.broadcast_to(np.eye(3, dtype=np.float64)[None, :, :], (B, 3, 3)).copy()
        r_lo = np.stack([down(x_lo - xm), down(y_lo - ym), np.zeros(B)], axis=1)
        r_hi = np.stack([up(x_hi - xm), up(y_hi - ym), np.zeros(B)], axis=1)

    # Verify initial box has strictly negative dz/dt on Sigma so it leaves immediately downward
    X0_lo, X0_hi = lohner_hull(x_hat, Q, r_lo, r_hi)
    F0_lo, F0_hi = lorenz_F_iv(X0_lo, X0_hi)
    alive = F0_hi[:, 2] < 0.0

    # Accumulated 3x2 variational matrix M_acc = M_hat + Q @ S (Lohner form: ZERO wrapping!)
    if init_M0 is not None:
        M_hat, S_lo, S_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_M0]
    else:
        M_hat = np.zeros((B, 3, 2), dtype=np.float64)
        M_hat[:, 0, 0] = 1.0
        M_hat[:, 1, 1] = 1.0
        S_lo = np.zeros((B, 3, 2), dtype=np.float64)
        S_hi = np.zeros((B, 3, 2), dtype=np.float64)

    # Outputs
    clean = np.ones(B, dtype=bool)
    oldhi = np.full(B, 27.0)
    ok_out = np.zeros(B, dtype=bool)
    x1_lo = np.full(B, np.nan)
    x1_hi = np.full(B, np.nan)
    y1_lo = np.full(B, np.nan)
    y1_hi = np.full(B, np.nan)
    tau_lo = np.full(B, np.nan)
    tau_hi = np.full(B, np.nan)
    DR_lo = np.full((B, 2, 2), np.nan)
    DR_hi = np.full((B, 2, 2), np.nan)
    wing_sign = np.zeros(B, dtype=np.int8)
    steps_used = np.zeros(B, dtype=np.int32)

    phase = np.zeros(B, dtype=np.int8)
    t_lo = np.zeros(B, dtype=np.float64)
    t_hi = np.zeros(B, dtype=np.float64)
    h_cur = np.full(B, h_init, dtype=np.float64)
    min_z_seen = np.full(B, Z_SEC, dtype=np.float64)

    for step in range(max_steps):
        active = np.where(alive & (~ok_out) & (t_hi < max_t))[0]
        if len(active) == 0:
            break

        st = lohner_step(
            x_hat[active],
            Q[active],
            r_lo[active],
            r_hi[active],
            h_cur[active],
            order=order,
            compute_var=True,
        )
        ok_s = st["ok"]

        fail_local = ~ok_s
        if np.any(fail_local):
            idx_fail = active[fail_local]
            h_cur[idx_fail] *= 0.5
            alive[idx_fail] &= h_cur[idx_fail] >= 1e-5

        good_local = ok_s
        if not np.any(good_local):
            continue

        idx_g = active[good_local]
        xh_n = st["x_hat"][good_local]
        Q_n = st["Q"][good_local]
        rl_n = st["r_lo"][good_local]
        rh_n = st["r_hi"][good_local]
        DP_lo = st["DPhi_lo"][good_local]
        DP_hi = st["DPhi_hi"][good_local]
        Qi_lo = st["Qinv_lo"][good_local]
        Qi_hi = st["Qinv_hi"][good_local]

        Xn_lo, Xn_hi = lohner_hull(xh_n, Q_n, rl_n, rh_n)
        zn_lo, zn_hi = Xn_lo[:, 2], Xn_hi[:, 2]

        is_p2 = phase[idx_g] == 2
        crossed = is_p2 & (zn_hi < Z_SEC)
        straddle = is_p2 & (zn_lo <= Z_SEC) & (zn_hi >= Z_SEC)

        if np.any(crossed):
            ic = idx_g[crossed]
            res = _project_section_crossing(
                x_hat[ic],
                Q[ic],
                r_lo[ic],
                r_hi[ic],
                M_hat[ic],
                S_lo[ic],
                S_hi[ic],
                t_lo[ic],
                t_hi[ic],
                h_cur[ic],
                order=order,
            )
            ok_c = res["ok"]
            if np.any(ok_c):
                ic_ok = ic[ok_c]
                ok_out[ic_ok] = True
                x1_lo[ic_ok] = res["x1_lo"][ok_c]
                x1_hi[ic_ok] = res["x1_hi"][ok_c]
                y1_lo[ic_ok] = res["y1_lo"][ok_c]
                y1_hi[ic_ok] = res["y1_hi"][ok_c]
                tau_lo[ic_ok] = res["tau_lo"][ok_c]
                tau_hi[ic_ok] = res["tau_hi"][ok_c]
                DR_lo[ic_ok] = res["DR_lo"][ok_c]
                DR_hi[ic_ok] = res["DR_hi"][ok_c]
                steps_used[ic_ok] = step + 1
            ic_bad = ic[~ok_c]
            if len(ic_bad) > 0:
                tw = res.get("too_wide", np.zeros(len(ic), dtype=bool))[~ok_c]
                alive[ic_bad[tw]] = False
                ic_retry = ic_bad[~tw]
                if len(ic_retry) > 0:
                    h_cur[ic_retry] *= 0.5
                    alive[ic_retry] &= h_cur[ic_retry] >= 1e-4

        if np.any(straddle):
            ist = idx_g[straddle]
            h_try = np.minimum(h_cur[ist] * 2.0, 0.03125)
            res = _project_section_crossing(
                x_hat[ist],
                Q[ist],
                r_lo[ist],
                r_hi[ist],
                M_hat[ist],
                S_lo[ist],
                S_hi[ist],
                t_lo[ist],
                t_hi[ist],
                h_try,
                order=order,
            )
            ok_st = res["ok"]
            if np.any(ok_st):
                ist_ok = ist[ok_st]
                ok_out[ist_ok] = True
                x1_lo[ist_ok] = res["x1_lo"][ok_st]
                x1_hi[ist_ok] = res["x1_hi"][ok_st]
                y1_lo[ist_ok] = res["y1_lo"][ok_st]
                y1_hi[ist_ok] = res["y1_hi"][ok_st]
                tau_lo[ist_ok] = res["tau_lo"][ok_st]
                tau_hi[ist_ok] = res["tau_hi"][ok_st]
                DR_lo[ist_ok] = res["DR_lo"][ok_st]
                DR_hi[ist_ok] = res["DR_hi"][ok_st]
                steps_used[ist_ok] = step + 1
            ist_bad = ist[~ok_st]
            if len(ist_bad) > 0:
                tw = res.get("too_wide", np.zeros(len(ist), dtype=bool))[~ok_st]
                alive[ist_bad[tw]] = False
                ist_retry = ist_bad[~tw]
                if len(ist_retry) > 0:
                    h_cur[ist_retry] *= 0.5
                    alive[ist_retry] &= h_cur[ist_retry] >= 1e-4

        adv_mask = (~crossed) & (~straddle)
        if np.any(adv_mask):
            # Strict first-return check: in phase 2, an advancing step must keep Y strictly above z = 27
            ia_pre = idx_g[adv_mask]
            Y_adv_lo = st["Y_lo"][good_local][adv_mask, 2]
            bad_p2 = (phase[ia_pre] == 2) & (Y_adv_lo <= Z_SEC)
            if np.any(bad_p2):
                ib = ia_pre[bad_p2]
                h_cur[ib] *= 0.5
                alive[ib] &= h_cur[ib] >= 1e-4
                adv_mask = adv_mask.copy()
                adv_idx = np.where(adv_mask)[0]
                adv_mask[adv_idx[bad_p2]] = False
        if np.any(adv_mask):
            ia = idx_g[adv_mask]
            aa = st["Y_lo"][good_local][adv_mask]
            bb = st["Y_hi"][good_local][adv_mask]
            clean[ia] &= no_return(aa, bb, oldhi[ia], False)
            oldhi[ia] = Xn_hi[adv_mask, 2]
            # Update Lohner variational matrix BEFORE overwriting Q[ia]
            Mh_n, Sl_n, Sh_n = lohner_mat_update(
                M_hat[ia],
                Q[ia],
                S_lo[ia],
                S_hi[ia],
                DP_lo[adv_mask],
                DP_hi[adv_mask],
                Q_n[adv_mask],
                Qi_lo[adv_mask],
                Qi_hi[adv_mask],
            )
            M_hat[ia] = Mh_n
            S_lo[ia] = Sl_n
            S_hi[ia] = Sh_n
            x_hat[ia] = xh_n[adv_mask]
            Q[ia] = Q_n[adv_mask]
            r_lo[ia] = rl_n[adv_mask]
            r_hi[ia] = rh_n[adv_mask]
            t_lo[ia], t_hi[ia] = iv_add(t_lo[ia], t_hi[ia], h_cur[ia], h_cur[ia])

            za_hi = zn_hi[adv_mask]
            za_lo = zn_lo[adv_mask]
            xa_lo = Xn_lo[adv_mask, 0]
            xa_hi = Xn_hi[adv_mask, 0]
            lower = za_hi < min_z_seen[ia]
            if np.any(lower):
                il = ia[lower]
                min_z_seen[il] = za_hi[lower]
                ws = np.where(xa_lo[lower] > 0.0, 1, np.where(xa_hi[lower] < 0.0, -1, 0))
                wing_sign[il] = ws

            p_ia = phase[ia]
            p_ia = np.where((p_ia == 0) & (za_hi < Z_SEC - 0.5), 1, p_ia)
            p_ia = np.where((p_ia == 1) & (za_lo > Z_SEC), 2, p_ia)
            phase[ia] = p_ia

    ok_out &= clean
    return {
        "ok": ok_out,
        "x1_lo": x1_lo,
        "x1_hi": x1_hi,
        "y1_lo": y1_lo,
        "y1_hi": y1_hi,
        "tau_lo": tau_lo,
        "tau_hi": tau_hi,
        "DR_lo": DR_lo,
        "DR_hi": DR_hi,
        "wing_sign": wing_sign,
        "steps_used": steps_used,
    }


# ===========================================================================
# PART 2: C^2 LOHNER-QR INTEGRATOR WITH MVT TIGHTENING & BASIS PROPAGATION
# ===========================================================================
# Symmetric pair index mapping: p=0 -> (0,0), p=1 -> (0,1), p=2 -> (1,1)
_PAIR_A = (0, 0, 1)
_PAIR_B = (0, 1, 1)


def _iv_matvec_3_k(M_lo, M_hi, V_lo, V_hi):
    """Rigorous (B, 3, 3) @ (B, 3, K) -> (B, 3, K)."""
    return iv.iv_matmul_3(M_lo, M_hi, V_lo, V_hi)


def taylor_coeffs_c2(X_lo, X_hi, order, M0_lo, M0_hi, H0_lo=None, H0_hi=None, C_pre=None):
    """
    Compute Lorenz C^2 Taylor coefficients up to `order`:
      C: (order+1, B, 3)     state (reuses C_pre if provided!)
      M: (order+1, B, 3, 2)  1st variational (columns for e_x, e_y on Sigma)
      H: (order+1, B, 3, 3)  2nd variational (columns for pairs xx, xy, yy)
    """
    B = X_lo.shape[0]
    if C_pre is not None:
        C_lo, C_hi = C_pre
    else:
        C_lo, C_hi = iv.taylor_coeffs_state(X_lo, X_hi, order)

    M_lo = np.zeros((order + 1, B, 3, 2), dtype=np.float64)
    M_hi = np.zeros((order + 1, B, 3, 2), dtype=np.float64)
    M_lo[0] = M0_lo
    M_hi[0] = M0_hi

    H_lo = np.zeros((order + 1, B, 3, 3), dtype=np.float64)
    H_hi = np.zeros((order + 1, B, 3, 3), dtype=np.float64)
    if H0_lo is not None:
        H_lo[0] = H0_lo
        H_hi[0] = H0_hi

    a_idx = np.array(_PAIR_A, dtype=np.int32)
    b_idx = np.array(_PAIR_B, dtype=np.int32)

    for k in range(order):
        inv_lo = iv._INV_LO[k + 1]
        inv_hi = iv._INV_HI[k + 1]

        # --- 1st variational M^[k+1] (shape (B, 3, 2)) ---
        m0_lo, m0_hi = M_lo[k, :, 0, :], M_hi[k, :, 0, :]
        m1_lo, m1_hi = M_lo[k, :, 1, :], M_hi[k, :, 1, :]
        m2_lo, m2_hi = M_lo[k, :, 2, :], M_hi[k, :, 2, :]

        d0_lo, d0_hi = iv.iv_sub(m1_lo, m1_hi, m0_lo, m0_hi)
        s0_lo, s0_hi = iv.iv_scale_pos(iv.SIGMA, d0_lo, d0_hi)
        M_lo[k + 1, :, 0, :], M_hi[k + 1, :, 0, :] = iv.iv_mul(s0_lo, s0_hi, inv_lo, inv_hi)

        c1_lo = np.zeros((B, 2), dtype=np.float64)
        c1_hi = np.zeros((B, 2), dtype=np.float64)
        c2_lo = np.zeros((B, 2), dtype=np.float64)
        c2_hi = np.zeros((B, 2), dtype=np.float64)
        for j in range(k + 1):
            xj_lo = C_lo[j, :, 0:1]
            xj_hi = C_hi[j, :, 0:1]
            yj_lo = C_lo[j, :, 1:2]
            yj_hi = C_hi[j, :, 1:2]
            zj_lo = C_lo[j, :, 2:3]
            zj_hi = C_hi[j, :, 2:3]

            p_lo, p_hi = iv.iv_mul(xj_lo, xj_hi, M_lo[k - j, :, 2, :], M_hi[k - j, :, 2, :])
            c1_lo, c1_hi = iv.iv_add(c1_lo, c1_hi, p_lo, p_hi)
            p_lo, p_hi = iv.iv_mul(zj_lo, zj_hi, M_lo[k - j, :, 0, :], M_hi[k - j, :, 0, :])
            c1_lo, c1_hi = iv.iv_add(c1_lo, c1_hi, p_lo, p_hi)

            q_lo, q_hi = iv.iv_mul(xj_lo, xj_hi, M_lo[k - j, :, 1, :], M_hi[k - j, :, 1, :])
            c2_lo, c2_hi = iv.iv_add(c2_lo, c2_hi, q_lo, q_hi)
            q_lo, q_hi = iv.iv_mul(yj_lo, yj_hi, M_lo[k - j, :, 0, :], M_hi[k - j, :, 0, :])
            c2_lo, c2_hi = iv.iv_add(c2_lo, c2_hi, q_lo, q_hi)

        rm0_lo, rm0_hi = iv.iv_scale_pos(iv.RHO, m0_lo, m0_hi)
        t1_lo, t1_hi = iv.iv_sub(rm0_lo, rm0_hi, m1_lo, m1_hi)
        t2_lo, t2_hi = iv.iv_sub(t1_lo, t1_hi, c1_lo, c1_hi)
        M_lo[k + 1, :, 1, :], M_hi[k + 1, :, 1, :] = iv.iv_mul(t2_lo, t2_hi, inv_lo, inv_hi)

        bm2_lo, bm2_hi = iv.iv_mul(iv.BETA_LO, iv.BETA_HI, m2_lo, m2_hi)
        t3_lo, t3_hi = iv.iv_sub(c2_lo, c2_hi, bm2_lo, bm2_hi)
        M_lo[k + 1, :, 2, :], M_hi[k + 1, :, 2, :] = iv.iv_mul(t3_lo, t3_hi, inv_lo, inv_hi)

        # --- 2nd variational H^[k+1] (shape (B, 3, 3)) ---
        # dH0 = sigma*(H1 - H0)/(k+1)
        h0_lo, h0_hi = H_lo[k, :, 0, :], H_hi[k, :, 0, :]
        h1_lo, h1_hi = H_lo[k, :, 1, :], H_hi[k, :, 1, :]
        h2_lo, h2_hi = H_lo[k, :, 2, :], H_hi[k, :, 2, :]

        dh0_lo, dh0_hi = iv.iv_sub(h1_lo, h1_hi, h0_lo, h0_hi)
        sh0_lo, sh0_hi = iv.iv_scale_pos(iv.SIGMA, dh0_lo, dh0_hi)
        H_lo[k + 1, :, 0, :], H_hi[k + 1, :, 0, :] = iv.iv_mul(sh0_lo, sh0_hi, inv_lo, inv_hi)

        # Cauchy sums for dH1 and dH2:
        # s1 = sum_j (x_j H2_{k-j} + z_j H0_{k-j} + M0_a_j M2_b_{k-j} + M2_a_j M0_b_{k-j})
        # s2 = sum_j (x_j H1_{k-j} + y_j H0_{k-j} + M0_a_j M1_b_{k-j} + M1_a_j M0_b_{k-j})
        s1_lo = np.zeros((B, 3), dtype=np.float64)
        s1_hi = np.zeros((B, 3), dtype=np.float64)
        s2_lo = np.zeros((B, 3), dtype=np.float64)
        s2_hi = np.zeros((B, 3), dtype=np.float64)
        for j in range(k + 1):
            xj_lo = C_lo[j, :, 0:1]
            xj_hi = C_hi[j, :, 0:1]
            yj_lo = C_lo[j, :, 1:2]
            yj_hi = C_hi[j, :, 1:2]
            zj_lo = C_lo[j, :, 2:3]
            zj_hi = C_hi[j, :, 2:3]

            # Linear homogeneous part DF(x) H
            p_lo, p_hi = iv.iv_mul(xj_lo, xj_hi, H_lo[k - j, :, 2, :], H_hi[k - j, :, 2, :])
            s1_lo, s1_hi = iv.iv_add(s1_lo, s1_hi, p_lo, p_hi)
            p_lo, p_hi = iv.iv_mul(zj_lo, zj_hi, H_lo[k - j, :, 0, :], H_hi[k - j, :, 0, :])
            s1_lo, s1_hi = iv.iv_add(s1_lo, s1_hi, p_lo, p_hi)

            q_lo, q_hi = iv.iv_mul(xj_lo, xj_hi, H_lo[k - j, :, 1, :], H_hi[k - j, :, 1, :])
            s2_lo, s2_hi = iv.iv_add(s2_lo, s2_hi, q_lo, q_hi)
            q_lo, q_hi = iv.iv_mul(yj_lo, yj_hi, H_lo[k - j, :, 0, :], H_hi[k - j, :, 0, :])
            s2_lo, s2_hi = iv.iv_add(s2_lo, s2_hi, q_lo, q_hi)

            # Quadratic forcing D^2 F(M_a, M_b)
            m0a_lo = M_lo[j, :, 0, :][:, a_idx]
            m0a_hi = M_hi[j, :, 0, :][:, a_idx]
            m1a_lo = M_lo[j, :, 1, :][:, a_idx]
            m1a_hi = M_hi[j, :, 1, :][:, a_idx]
            m2a_lo = M_lo[j, :, 2, :][:, a_idx]
            m2a_hi = M_hi[j, :, 2, :][:, a_idx]

            m0b_lo = M_lo[k - j, :, 0, :][:, b_idx]
            m0b_hi = M_hi[k - j, :, 0, :][:, b_idx]
            m1b_lo = M_lo[k - j, :, 1, :][:, b_idx]
            m1b_hi = M_hi[k - j, :, 1, :][:, b_idx]
            m2b_lo = M_lo[k - j, :, 2, :][:, b_idx]
            m2b_hi = M_hi[k - j, :, 2, :][:, b_idx]

            p_lo, p_hi = iv.iv_mul(m0a_lo, m0a_hi, m2b_lo, m2b_hi)
            s1_lo, s1_hi = iv.iv_add(s1_lo, s1_hi, p_lo, p_hi)
            p_lo, p_hi = iv.iv_mul(m2a_lo, m2a_hi, m0b_lo, m0b_hi)
            s1_lo, s1_hi = iv.iv_add(s1_lo, s1_hi, p_lo, p_hi)

            q_lo, q_hi = iv.iv_mul(m0a_lo, m0a_hi, m1b_lo, m1b_hi)
            s2_lo, s2_hi = iv.iv_add(s2_lo, s2_hi, q_lo, q_hi)
            q_lo, q_hi = iv.iv_mul(m1a_lo, m1a_hi, m0b_lo, m0b_hi)
            s2_lo, s2_hi = iv.iv_add(s2_lo, s2_hi, q_lo, q_hi)

        rh0_lo, rh0_hi = iv.iv_scale_pos(iv.RHO, h0_lo, h0_hi)
        t1_lo, t1_hi = iv.iv_sub(rh0_lo, rh0_hi, h1_lo, h1_hi)
        t2_lo, t2_hi = iv.iv_sub(t1_lo, t1_hi, s1_lo, s1_hi)
        H_lo[k + 1, :, 1, :], H_hi[k + 1, :, 1, :] = iv.iv_mul(t2_lo, t2_hi, inv_lo, inv_hi)

        bh2_lo, bh2_hi = iv.iv_mul(iv.BETA_LO, iv.BETA_HI, h2_lo, h2_hi)
        t3_lo, t3_hi = iv.iv_sub(s2_lo, s2_hi, bh2_lo, bh2_hi)
        H_lo[k + 1, :, 2, :], H_hi[k + 1, :, 2, :] = iv.iv_mul(t3_lo, t3_hi, inv_lo, inv_hi)

    return C_lo, C_hi, M_lo, M_hi, H_lo, H_hi


def _d2F_forcing(M_lo, M_hi):
    """Evaluate D^2 F(M_a, M_b) (shape (B, 3, 3)) for Lorenz quadratic terms."""
    B = M_lo.shape[0]
    a_idx = np.array(_PAIR_A, dtype=np.int32)
    b_idx = np.array(_PAIR_B, dtype=np.int32)
    out_lo = np.zeros((B, 3, 3), dtype=np.float64)
    out_hi = np.zeros((B, 3, 3), dtype=np.float64)

    m0a_lo = M_lo[:, 0, :][:, a_idx]
    m0a_hi = M_hi[:, 0, :][:, a_idx]
    m1a_lo = M_lo[:, 1, :][:, a_idx]
    m1a_hi = M_hi[:, 1, :][:, a_idx]
    m2a_lo = M_lo[:, 2, :][:, a_idx]
    m2a_hi = M_hi[:, 2, :][:, a_idx]

    m0b_lo = M_lo[:, 0, :][:, b_idx]
    m0b_hi = M_hi[:, 0, :][:, b_idx]
    m1b_lo = M_lo[:, 1, :][:, b_idx]
    m1b_hi = M_hi[:, 1, :][:, b_idx]
    m2b_lo = M_lo[:, 2, :][:, b_idx]
    m2b_hi = M_hi[:, 2, :][:, b_idx]

    # Row 1: -(M0_a M2_b + M2_a M0_b)
    p1_lo, p1_hi = iv.iv_mul(m0a_lo, m0a_hi, m2b_lo, m2b_hi)
    p2_lo, p2_hi = iv.iv_mul(m2a_lo, m2a_hi, m0b_lo, m0b_hi)
    s1_lo, s1_hi = iv.iv_add(p1_lo, p1_hi, p2_lo, p2_hi)
    out_lo[:, 1, :] = -s1_hi
    out_hi[:, 1, :] = -s1_lo

    # Row 2: +(M0_a M1_b + M1_a M0_b)
    q1_lo, q1_hi = iv.iv_mul(m0a_lo, m0a_hi, m1b_lo, m1b_hi)
    q2_lo, q2_hi = iv.iv_mul(m1a_lo, m1a_hi, m0b_lo, m0b_hi)
    out_lo[:, 2, :], out_hi[:, 2, :] = iv.iv_add(q1_lo, q1_hi, q2_lo, q2_hi)
    return out_lo, out_hi


def apriori_h_step(Y_lo, Y_hi, M_tilde_acc_lo, M_tilde_acc_hi, h):
    """
    Certify a priori enclosure H_step_tilde on [0, h] for
      dH/dt = DF(x(t)) H + D^2 F(M(t), M(t)),   H(0) = 0,
    where x(t) in Y and M(t) in M_tilde_acc on [0, h].
    Condition: [0, h] * (DF(Y) @ H_tilde + D^2 F(M_tilde_acc)) subset H_tilde.
    """
    B = Y_lo.shape[0]
    h_arr = np.broadcast_to(np.asarray(h, dtype=np.float64), (B,))[:, None, None]
    J_lo, J_hi = iv.lorenz_DF_iv(Y_lo, Y_hi)
    F2_lo, F2_hi = _d2F_forcing(M_tilde_acc_lo, M_tilde_acc_hi)

    # Initial guess: [0, h] * F2 inflated
    H_lo, H_hi = iv.iv_mul(0.0, h_arr, F2_lo, F2_hi)
    rad = np.maximum(0.5 * (H_hi - H_lo), 1e-8)
    H_lo = iv.down(H_lo - rad)
    H_hi = iv.up(H_hi + rad)

    ok = np.zeros(B, dtype=bool)
    for _ in range(10):
        JH_lo, JH_hi = iv.iv_matmul_3(J_lo, J_hi, H_lo, H_hi)
        rhs_lo, rhs_hi = iv.iv_add(JH_lo, JH_hi, F2_lo, F2_hi)
        Z_lo, Z_hi = iv.iv_mul(0.0, h_arr, rhs_lo, rhs_hi)
        finite = np.all(np.isfinite(Z_lo) & np.isfinite(Z_hi), axis=(1, 2))
        inside = finite & np.all((Z_lo >= H_lo) & (Z_hi <= H_hi), axis=(1, 2))
        H_lo = np.where(
            inside[:, None, None],
            Z_lo,
            iv.down(np.minimum(H_lo, Z_lo) - 0.5 * np.maximum(Z_hi - Z_lo, 1e-8)),
        )
        H_hi = np.where(
            inside[:, None, None], Z_hi, iv.up(np.maximum(H_hi, Z_hi) + 0.5 * np.maximum(Z_hi - Z_lo, 1e-8))
        )
        ok = inside
        if np.all(ok):
            break
    return H_lo, H_hi, ok


def lohner_h_update(H_hat, Q_old, T_lo, T_hi, DP_lo, DP_hi, G_lo, G_hi, Q_new, Qinv_lo, Qinv_hi):
    """
    Propagate Lohner-represented 2nd variational H = H_hat + Q_old @ T (B, 3, 3):
      H_new = DPhi_h @ H + G  subset  H_hat_new + Q_new @ T_new
    where G = D^2 Phi_h(X)[M_a, M_b] is the step's inhomogeneous 2nd-order forcing.
    """
    # Center part: DPhi @ H_hat + G
    p1 = DP_lo[:, :, :, None] * H_hat[:, None, :, :]
    p2 = DP_hi[:, :, :, None] * H_hat[:, None, :, :]
    p_lo = iv.down(np.minimum(p1, p2))
    p_hi = iv.up(np.maximum(p1, p2))
    s01_lo, s01_hi = iv.iv_add(p_lo[:, :, 0, :], p_hi[:, :, 0, :], p_lo[:, :, 1, :], p_hi[:, :, 1, :])
    DH_lo, DH_hi = iv.iv_add(s01_lo, s01_hi, p_lo[:, :, 2, :], p_hi[:, :, 2, :])

    C_lo, C_hi = iv.iv_add(DH_lo, DH_hi, G_lo, G_hi)
    H_hat_new = 0.5 * (C_lo + C_hi)
    dC_lo, dC_hi = iv.iv_sub(C_lo, C_hi, H_hat_new, H_hat_new)

    # Upper-triangular frame propagation: (Q_new^{-1} DPhi Q_old) @ T + Q_new^{-1} dC
    DQ_lo, DQ_hi = iv.iv_matmul_point_right_3(DP_lo, DP_hi, Q_old)
    RD_lo, RD_hi = iv.iv_matmul_3(Qinv_lo, Qinv_hi, DQ_lo, DQ_hi)
    t1_lo, t1_hi = iv.iv_matmul_3(RD_lo, RD_hi, T_lo, T_hi)
    t2_lo, t2_hi = iv.iv_matmul_3(Qinv_lo, Qinv_hi, dC_lo, dC_hi)
    T_lo_new, T_hi_new = iv.iv_add(t1_lo, t1_hi, t2_lo, t2_hi)
    return H_hat_new, T_lo_new, T_hi_new


def lohner_step_c2(x_hat, Q, r_lo, r_hi, M_hat, S_lo, S_hi, H_hat, T_lo, T_hi, h, order=10):
    """
    Perform ONE validated C^2 Lohner-QR Taylor step of order `order` and step `h`.
    Updates (x_hat, Q, r), (M_hat, S), and (H_hat, T) simultaneously
    """
    st = iv.lohner_step(x_hat, Q, r_lo, r_hi, h, order=order, compute_var=True)
    ok = st["ok"].copy()
    if not np.any(ok):
        return {"ok": ok}

    B = x_hat.shape[0]
    h_vec = np.broadcast_to(np.asarray(h, dtype=np.float64), (B,))
    h_mat = h_vec[:, None, None]

    # Current hulls of X (hulled with 0 so x_hat in X) and M_acc
    X_lo, X_hi = iv.lohner_hull(x_hat, Q, np.minimum(r_lo, 0.0), np.maximum(r_hi, 0.0))
    M_lo, M_hi = iv.lohner_mat_hull(M_hat, Q, S_lo, S_hi)

    # A priori enclosure of M_acc(t) = M_trans(t) @ M_0 on [0, h]:
    M_tilde_acc_lo, M_tilde_acc_hi = iv.iv_matmul_3(st["M_tilde_lo"], st["M_tilde_hi"], M_lo, M_hi)

    # A priori enclosure of H_step(t) (starting from H_step(0)=0) on [0, h]:
    H_st_tilde_lo, H_st_tilde_hi, ok_h = apriori_h_step(
        st["Y_lo"], st["Y_hi"], M_tilde_acc_lo, M_tilde_acc_hi, h_vec
    )
    ok = ok & ok_h

    # Evaluate Taylor polynomial of G = D^2 Phi_h(X)[M_a, M_b] starting from H0 = 0
    _, _, _, _, HX_lo, HX_hi = taylor_coeffs_c2(X_lo, X_hi, order, M_lo, M_hi, None, None)
    G_poly_lo, G_poly_hi = iv.horner_eval(HX_lo, HX_hi, h_mat, h_mat, order)

    # Lagrange remainder of order+1 for H_step on (Y, M_tilde_acc, H_st_tilde):
    hp1_lo, hp1_hi = iv.iv_pow_pos(h_vec, order + 1)
    _, _, _, _, HY_lo, HY_hi = taylor_coeffs_c2(
        st["Y_lo"], st["Y_hi"], order + 1, M_tilde_acc_lo, M_tilde_acc_hi, H_st_tilde_lo, H_st_tilde_hi
    )
    EH_lo, EH_hi = iv.iv_mul(
        hp1_lo[:, None, None], hp1_hi[:, None, None], HY_lo[order + 1], HY_hi[order + 1]
    )
    G_lo, G_hi = iv.iv_add(G_poly_lo, G_poly_hi, EH_lo, EH_hi)

    # Propagate M_acc and H_acc into the new Lohner frame Q_new
    M_hat_n, S_lo_n, S_hi_n = iv.lohner_mat_update(
        M_hat, Q, S_lo, S_hi, st["DPhi_lo"], st["DPhi_hi"], st["Q"], st["Qinv_lo"], st["Qinv_hi"]
    )
    H_hat_n, T_lo_n, T_hi_n = lohner_h_update(
        H_hat,
        Q,
        T_lo,
        T_hi,
        st["DPhi_lo"],
        st["DPhi_hi"],
        G_lo,
        G_hi,
        st["Q"],
        st["Qinv_lo"],
        st["Qinv_hi"],
    )

    finite = np.all(np.isfinite(T_lo_n) & np.isfinite(T_hi_n) & np.isfinite(H_hat_n), axis=(1, 2))
    ok = ok & finite

    st["ok"] = ok
    st["M_hat"] = M_hat_n
    st["S_lo"] = S_lo_n
    st["S_hi"] = S_hi_n
    st["H_hat"] = H_hat_n
    st["T_lo"] = T_lo_n
    st["T_hi"] = T_hi_n
    return st


def _project_section_crossing_c2(
    x_hat,
    Q,
    r_lo,
    r_hi,
    M_hat,
    S_lo,
    S_hi,
    H_hat,
    T_lo,
    T_hi,
    t_pre_lo,
    t_pre_hi,
    h_bracket,
    order=10,
    z_sec=None,
):
    """
    Rigorous C^2 Poincare section crossing on Sigma = {z = z_sec} (dz/dt < 0).
    Returns certified enclosures of (x1, y1, tau, grad_tau, DR, D2R).
    """
    if z_sec is None:
        z_sec = iv.Z_SEC
    B = x_hat.shape[0]
    # 1. Run standard C^1 section crossing first (gets verified dt_lo, dt_hi, x1, y1, tau, DR)
    # We need h_star, dt_lo, dt_hi, Yt_lo, Yt_hi, etc., so do the clean crossing inline:
    st_br = iv.lohner_step(x_hat, Q, r_lo, r_hi, h_bracket, order=order, compute_var=True)
    ok = st_br["ok"].copy()
    if not np.any(ok):
        return {"ok": ok}
    Y_lo, Y_hi = st_br["Y_lo"], st_br["Y_hi"]
    Xpre_lo, Xpre_hi = iv.lohner_hull(x_hat, Q, r_lo, r_hi)
    Xpost_lo, Xpost_hi = iv.lohner_hull(st_br["x_hat"], st_br["Q"], st_br["r_lo"], st_br["r_hi"])
    ok = ok & (Xpre_lo[:, 2] > z_sec) & (Xpost_hi[:, 2] < z_sec)
    FY_lo, FY_hi = iv.lorenz_F_iv(Y_lo, Y_hi)
    Fz_lo, Fz_hi = FY_lo[:, 2], FY_hi[:, 2]
    ok = ok & (Fz_hi < 0.0)
    if not np.any(ok):
        return {"ok": ok}

    # 2. Interval Newton polish for crossing time dt in [dt_lo, dt_hi]
    dt_lo = np.zeros(B, dtype=np.float64)
    dt_hi = np.broadcast_to(np.asarray(h_bracket, dtype=np.float64), (B,)).copy()
    for _it in range(6):
        h_mid = 0.5 * (dt_lo + dt_hi)
        st_m = iv.lohner_step(
            x_hat, Q, r_lo, r_hi, np.where(ok, h_mid, 0.0), order=order, compute_var=False
        )
        ok = ok & st_m["ok"]
        if not np.any(ok):
            return {"ok": ok}
        Xm_lo, Xm_hi = iv.lohner_hull(st_m["x_hat"], st_m["Q"], st_m["r_lo"], st_m["r_hi"])
        zm_lo, zm_hi = iv.iv_sub(Xm_lo[:, 2], Xm_hi[:, 2], z_sec, z_sec)
        q_lo, q_hi = iv.iv_div(zm_lo, zm_hi, Fz_lo, Fz_hi)
        hn_lo, hn_hi = iv.iv_sub(h_mid, h_mid, q_lo, q_hi)
        dt_lo, dt_hi = iv.iv_intersect(dt_lo, dt_hi, hn_lo, hn_hi)
        ok = ok & (dt_lo <= dt_hi)
        if not np.any(ok):
            return {"ok": ok}

    # 3. Evaluate C^2 step at exact center crossing time h_star = mid(dt_lo, dt_hi)
    h_star = np.where(ok, 0.5 * (dt_lo + dt_hi), 0.0)
    st_s = lohner_step_c2(x_hat, Q, r_lo, r_hi, M_hat, S_lo, S_hi, H_hat, T_lo, T_hi, h_star, order=order)
    ok = ok & st_s["ok"]
    if not np.any(ok):
        return {"ok": ok}
    xh_s, Q_s, r_s_lo, r_s_hi = st_s["x_hat"], st_s["Q"], st_s["r_lo"], st_s["r_hi"]

    # Tight a priori state enclosure Y_tight over [dt_lo, dt_hi]
    st_lo = iv.lohner_step(x_hat, Q, r_lo, r_hi, np.where(ok, dt_lo, 0.0), order=order, compute_var=False)
    ok = ok & st_lo["ok"]
    if not np.any(ok):
        return {"ok": ok}
    Xatlo_lo, Xatlo_hi = iv.lohner_hull(st_lo["x_hat"], st_lo["Q"], st_lo["r_lo"], st_lo["r_hi"])
    delta_h = np.where(ok, iv.up(dt_hi - dt_lo), 0.0)
    Yt_lo, Yt_hi, ok_yt = iv.apriori_state(Xatlo_lo, Xatlo_hi, delta_h)
    ok = ok & ok_yt
    Ft_lo, Ft_hi = iv.lorenz_F_iv(Yt_lo, Yt_hi)
    ok = ok & (Ft_hi[:, 2] < 0.0)

    # 4. Mean-Value Section Projection for R(X)
    ratio_x_lo, ratio_x_hi = iv.iv_div(Ft_lo[:, 0], Ft_hi[:, 0], Ft_lo[:, 2], Ft_hi[:, 2])
    ratio_y_lo, ratio_y_hi = iv.iv_div(Ft_lo[:, 1], Ft_hi[:, 1], Ft_lo[:, 2], Ft_hi[:, 2])
    dz0_lo, dz0_hi = iv.iv_sub(xh_s[:, 2], xh_s[:, 2], z_sec, z_sec)
    c1x_lo, c1x_hi = iv.iv_sub(xh_s[:, 0], xh_s[:, 0], *iv.iv_mul(dz0_lo, dz0_hi, ratio_x_lo, ratio_x_hi))
    c1y_lo, c1y_hi = iv.iv_sub(xh_s[:, 1], xh_s[:, 1], *iv.iv_mul(dz0_lo, dz0_hi, ratio_y_lo, ratio_y_hi))

    Px_lo, Px_hi = iv.iv_sub(
        Q_s[:, 0, :],
        Q_s[:, 0, :],
        *iv.iv_mul(ratio_x_lo[:, None], ratio_x_hi[:, None], Q_s[:, 2, :], Q_s[:, 2, :]),
    )
    Py_lo, Py_hi = iv.iv_sub(
        Q_s[:, 1, :],
        Q_s[:, 1, :],
        *iv.iv_mul(ratio_y_lo[:, None], ratio_y_hi[:, None], Q_s[:, 2, :], Q_s[:, 2, :]),
    )

    def _dot3(a_lo, a_hi, b_lo, b_hi):
        p_lo, p_hi = iv.iv_mul(a_lo, a_hi, b_lo, b_hi)
        s01_lo, s01_hi = iv.iv_add(p_lo[:, 0], p_hi[:, 0], p_lo[:, 1], p_hi[:, 1])
        return iv.iv_add(s01_lo, s01_hi, p_lo[:, 2], p_hi[:, 2])

    x1_lo, x1_hi = iv.iv_add(c1x_lo, c1x_hi, *_dot3(Px_lo, Px_hi, r_s_lo, r_s_hi))
    y1_lo, y1_hi = iv.iv_add(c1y_lo, c1y_hi, *_dot3(Py_lo, Py_hi, r_s_lo, r_s_hi))

    # Exact section vector field F1 and Jacobian DF1 at R(X) in [x1_lo, x1_hi] x [y1_lo, y1_hi] x {z_sec}
    X1_lo = np.stack([x1_lo, y1_lo, np.full(B, z_sec)], axis=1)
    X1_hi = np.stack([x1_hi, y1_hi, np.full(B, z_sec)], axis=1)
    F1_lo, F1_hi = iv.lorenz_F_iv(X1_lo, X1_hi)
    DF1_lo, DF1_hi = iv.lorenz_DF_iv(X1_lo, X1_hi)
    ok = ok & (F1_hi[:, 2] < 0.0)
    rx1_lo, rx1_hi = iv.iv_div(F1_lo[:, 0], F1_hi[:, 0], F1_lo[:, 2], F1_hi[:, 2])
    ry1_lo, ry1_hi = iv.iv_div(F1_lo[:, 1], F1_hi[:, 1], F1_lo[:, 2], F1_hi[:, 2])

    # 5. Enclose M(tau) and H(tau) over t in [dt_lo, dt_hi] around h_star
    half_dt = iv.up(np.maximum(h_star - dt_lo, dt_hi - h_star))
    J_t_lo, J_t_hi = iv.lorenz_DF_iv(Yt_lo, Yt_hi)
    abs_Jt = iv.iv_abs_max(J_t_lo, J_t_hi)
    L_Jt = np.max(iv.up(iv.up(abs_Jt[:, :, 0] + abs_Jt[:, :, 1]) + abs_Jt[:, :, 2]), axis=1)
    alpha_t = iv.up(half_dt * L_Jt)
    too_wide = alpha_t >= 0.5
    ok = ok & (~too_wide)

    Mhat_s, Ss_lo, Ss_hi = st_s["M_hat"], st_s["S_lo"], st_s["S_hi"]
    Hhat_s, Ts_lo, Ts_hi = st_s["H_hat"], st_s["T_lo"], st_s["T_hi"]
    Mstar_lo, Mstar_hi = iv.lohner_mat_hull(Mhat_s, Q_s, Ss_lo, Ss_hi)
    Hstar_lo, Hstar_hi = iv.lohner_mat_hull(Hhat_s, Q_s, Ts_lo, Ts_hi)

    err_fac = iv.up(np.where(ok, alpha_t, np.nan) / iv.down(1.0 - np.where(ok, alpha_t, 0.0)))
    M_col_max = np.max(iv.iv_abs_max(Mstar_lo, Mstar_hi), axis=1, keepdims=True)
    M_rad = iv.up(err_fac[:, None, None] * M_col_max)
    Menv_lo = iv.down(Mstar_lo - M_rad)
    Menv_hi = iv.up(Mstar_hi + M_rad)
    JM_lo, JM_hi = iv.iv_matmul_3(J_t_lo, J_t_hi, Menv_lo, Menv_hi)
    dM_lo, dM_hi = iv.iv_mul(-half_dt[:, None, None], half_dt[:, None, None], JM_lo, JM_hi)
    Mtau_lo, Mtau_hi = iv.iv_add(Mstar_lo, Mstar_hi, dM_lo, dM_hi)

    # Bound H(tau) over [dt_lo, dt_hi] using dH/dt = DF(Yt) H + D^2 F(Menv, Menv):
    # ||H(t) - Hstar||_inf <= (half_dt / (1 - alpha_t)) * (L_Jt * ||Hstar||_inf + ||D^2 F(Menv)||_inf)
    F2env_lo, F2env_hi = _d2F_forcing(Menv_lo, Menv_hi)
    H_col_max = np.max(iv.iv_abs_max(Hstar_lo, Hstar_hi), axis=1, keepdims=True)
    F2_col_max = np.max(iv.iv_abs_max(F2env_lo, F2env_hi), axis=1, keepdims=True)
    rhs_bound = iv.up(iv.up(L_Jt[:, None, None] * H_col_max) + F2_col_max)
    H_rad = iv.up(
        iv.up(half_dt[:, None, None] * rhs_bound) / iv.down(1.0 - np.where(ok, alpha_t, 0.0))[:, None, None]
    )
    Henv_lo = iv.down(Hstar_lo - H_rad)
    Henv_hi = iv.up(Hstar_hi + H_rad)
    JH_lo, JH_hi = iv.iv_matmul_3(J_t_lo, J_t_hi, Henv_lo, Henv_hi)
    Hrhs_lo, Hrhs_hi = iv.iv_add(JH_lo, JH_hi, F2env_lo, F2env_hi)
    dH_lo, dH_hi = iv.iv_mul(-half_dt[:, None, None], half_dt[:, None, None], Hrhs_lo, Hrhs_hi)
    Htau_lo, Htau_hi = iv.iv_add(Hstar_lo, Hstar_hi, dH_lo, dH_hi)

    # 6. Exact Lohner-projected DR (same narrow projection as iv_lorenz.py!)
    def _mat_row_dot(A_lo, A_hi, B_lo, B_hi):
        pr_lo, pr_hi = iv.iv_mul(A_lo[:, :, None], A_hi[:, :, None], B_lo, B_hi)
        s01_lo, s01_hi = iv.iv_add(pr_lo[:, 0, :], pr_hi[:, 0, :], pr_lo[:, 1, :], pr_hi[:, 1, :])
        return iv.iv_add(s01_lo, s01_hi, pr_lo[:, 2, :], pr_hi[:, 2, :])

    pm0_lo, pm0_hi = iv.iv_sub(
        Mhat_s[:, 0, :],
        Mhat_s[:, 0, :],
        *iv.iv_mul(rx1_lo[:, None], rx1_hi[:, None], Mhat_s[:, 2, :], Mhat_s[:, 2, :]),
    )
    pm1_lo, pm1_hi = iv.iv_sub(
        Mhat_s[:, 1, :],
        Mhat_s[:, 1, :],
        *iv.iv_mul(ry1_lo[:, None], ry1_hi[:, None], Mhat_s[:, 2, :], Mhat_s[:, 2, :]),
    )
    pq0_lo, pq0_hi = iv.iv_sub(
        Q_s[:, 0, :], Q_s[:, 0, :], *iv.iv_mul(rx1_lo[:, None], rx1_hi[:, None], Q_s[:, 2, :], Q_s[:, 2, :])
    )
    pq1_lo, pq1_hi = iv.iv_sub(
        Q_s[:, 1, :], Q_s[:, 1, :], *iv.iv_mul(ry1_lo[:, None], ry1_hi[:, None], Q_s[:, 2, :], Q_s[:, 2, :])
    )
    dr_base0_lo, dr_base0_hi = iv.iv_add(pm0_lo, pm0_hi, *_mat_row_dot(pq0_lo, pq0_hi, Ss_lo, Ss_hi))
    dr_base1_lo, dr_base1_hi = iv.iv_add(pm1_lo, pm1_hi, *_mat_row_dot(pq1_lo, pq1_hi, Ss_lo, Ss_hi))

    pJ0_lo, pJ0_hi = iv.iv_sub(
        J_t_lo[:, 0, :],
        J_t_hi[:, 0, :],
        *iv.iv_mul(rx1_lo[:, None], rx1_hi[:, None], J_t_lo[:, 2, :], J_t_hi[:, 2, :]),
    )
    pJ1_lo, pJ1_hi = iv.iv_sub(
        J_t_lo[:, 1, :],
        J_t_hi[:, 1, :],
        *iv.iv_mul(ry1_lo[:, None], ry1_hi[:, None], J_t_lo[:, 2, :], J_t_hi[:, 2, :]),
    )
    dR0_lo, dR0_hi = iv.iv_mul(
        -half_dt[:, None], half_dt[:, None], *_mat_row_dot(pJ0_lo, pJ0_hi, Menv_lo, Menv_hi)
    )
    dR1_lo, dR1_hi = iv.iv_mul(
        -half_dt[:, None], half_dt[:, None], *_mat_row_dot(pJ1_lo, pJ1_hi, Menv_lo, Menv_hi)
    )
    DR_lo = np.stack(
        [
            iv.iv_add(dr_base0_lo, dr_base0_hi, dR0_lo, dR0_hi)[0],
            iv.iv_add(dr_base1_lo, dr_base1_hi, dR1_lo, dR1_hi)[0],
        ],
        axis=1,
    )
    DR_hi = np.stack(
        [
            iv.iv_add(dr_base0_lo, dr_base0_hi, dR0_lo, dR0_hi)[1],
            iv.iv_add(dr_base1_lo, dr_base1_hi, dR1_lo, dR1_hi)[1],
        ],
        axis=1,
    )

    # 7. Exact C^2 Poincare Projection for D^2 R (B, 2, 3)
    # Recall:
    #   tau_a = -Mtau[2, a] / F1[2]   (a in {0, 1})
    #   W_{ab} = Htau_{ab} + tau_b*(DF1 @ Mtau_a) + tau_a*(DF1 @ Mtau_b) + tau_a*tau_b*(DF1 @ F1)
    #   D^2 R_{i, ab} = W_{i, ab} - (F1_i / F1_2) * W_{2, ab}   (i in {0, 1})
    # Project Hhat_s + Q_s @ Ts directly with Pi first for tighter H contribution
    ph0_lo, ph0_hi = iv.iv_sub(
        Hhat_s[:, 0, :],
        Hhat_s[:, 0, :],
        *iv.iv_mul(rx1_lo[:, None], rx1_hi[:, None], Hhat_s[:, 2, :], Hhat_s[:, 2, :]),
    )
    ph1_lo, ph1_hi = iv.iv_sub(
        Hhat_s[:, 1, :],
        Hhat_s[:, 1, :],
        *iv.iv_mul(ry1_lo[:, None], ry1_hi[:, None], Hhat_s[:, 2, :], Hhat_s[:, 2, :]),
    )
    ph_base0_lo, ph_base0_hi = iv.iv_add(ph0_lo, ph0_hi, *_mat_row_dot(pq0_lo, pq0_hi, Ts_lo, Ts_hi))
    ph_base1_lo, ph_base1_hi = iv.iv_add(ph1_lo, ph1_hi, *_mat_row_dot(pq1_lo, pq1_hi, Ts_lo, Ts_hi))

    # Time variation of Pi @ H(tau) over [dt_lo, dt_hi]:
    # Pi @ dH = [-half_dt, half_dt] * (Pi @ DF(Yt) @ Henv + Pi @ F2env)
    pF2_0_lo, pF2_0_hi = iv.iv_sub(
        F2env_lo[:, 0, :],
        F2env_hi[:, 0, :],
        *iv.iv_mul(rx1_lo[:, None], rx1_hi[:, None], F2env_lo[:, 2, :], F2env_hi[:, 2, :]),
    )
    pF2_1_lo, pF2_1_hi = iv.iv_sub(
        F2env_lo[:, 1, :],
        F2env_hi[:, 1, :],
        *iv.iv_mul(ry1_lo[:, None], ry1_hi[:, None], F2env_lo[:, 2, :], F2env_hi[:, 2, :]),
    )
    pJH0_lo, pJH0_hi = iv.iv_add(*_mat_row_dot(pJ0_lo, pJ0_hi, Henv_lo, Henv_hi), pF2_0_lo, pF2_0_hi)
    pJH1_lo, pJH1_hi = iv.iv_add(*_mat_row_dot(pJ1_lo, pJ1_hi, Henv_lo, Henv_hi), pF2_1_lo, pF2_1_hi)
    pdH0_lo, pdH0_hi = iv.iv_mul(-half_dt[:, None], half_dt[:, None], pJH0_lo, pJH0_hi)
    pdH1_lo, pdH1_hi = iv.iv_mul(-half_dt[:, None], half_dt[:, None], pJH1_lo, pJH1_hi)
    PiH0_lo, PiH0_hi = iv.iv_add(ph_base0_lo, ph_base0_hi, pdH0_lo, pdH0_hi)
    PiH1_lo, PiH1_hi = iv.iv_add(ph_base1_lo, ph_base1_hi, pdH1_lo, pdH1_hi)

    # Now add the tau-derivative terms projected by Pi1 = [I_2, -F1_xy/F1_z]:
    #   tau_a = -Mtau[:, 2, :] / F1[:, 2:3]   (shape (B, 2))
    gtau_lo, gtau_hi = iv.iv_div(-Mtau_hi[:, 2, :], -Mtau_lo[:, 2, :], F1_lo[:, 2:3], F1_hi[:, 2:3])

    # Compute Pi1 @ DF1 (shape 2x3: pDF1_0, pDF1_1)
    pDF1_0_lo, pDF1_0_hi = iv.iv_sub(
        DF1_lo[:, 0, :],
        DF1_hi[:, 0, :],
        *iv.iv_mul(rx1_lo[:, None], rx1_hi[:, None], DF1_lo[:, 2, :], DF1_hi[:, 2, :]),
    )
    pDF1_1_lo, pDF1_1_hi = iv.iv_sub(
        DF1_lo[:, 1, :],
        DF1_hi[:, 1, :],
        *iv.iv_mul(ry1_lo[:, None], ry1_hi[:, None], DF1_lo[:, 2, :], DF1_hi[:, 2, :]),
    )

    # U_a = (Pi1 @ DF1) @ Mtau_a (shape (B, 2) for each row 0, 1)
    U0_lo, U0_hi = _mat_row_dot(pDF1_0_lo, pDF1_0_hi, Mtau_lo, Mtau_hi)  # (B, 2)
    U1_lo, U1_hi = _mat_row_dot(pDF1_1_lo, pDF1_1_hi, Mtau_lo, Mtau_hi)  # (B, 2)
    # V_F = (Pi1 @ DF1) @ F1 (shape (B,) for each row 0, 1)
    VF0_lo, VF0_hi = _dot3(pDF1_0_lo, pDF1_0_hi, F1_lo, F1_hi)  # (B,)
    VF1_lo, VF1_hi = _dot3(pDF1_1_lo, pDF1_1_hi, F1_lo, F1_hi)  # (B,)

    a_idx = np.array(_PAIR_A, dtype=np.int32)
    b_idx = np.array(_PAIR_B, dtype=np.int32)
    ta_lo, ta_hi = gtau_lo[:, a_idx], gtau_hi[:, a_idx]
    tb_lo, tb_hi = gtau_lo[:, b_idx], gtau_hi[:, b_idx]
    tatb_lo, tatb_hi = iv.iv_mul(ta_lo, ta_hi, tb_lo, tb_hi)

    # Row 0: PiH0 + tb*U0_a + ta*U0_b + ta*tb*VF0
    s0_lo, s0_hi = iv.iv_add(PiH0_lo, PiH0_hi, *iv.iv_mul(tb_lo, tb_hi, U0_lo[:, a_idx], U0_hi[:, a_idx]))
    s0_lo, s0_hi = iv.iv_add(s0_lo, s0_hi, *iv.iv_mul(ta_lo, ta_hi, U0_lo[:, b_idx], U0_hi[:, b_idx]))
    d2r0_lo, d2r0_hi = iv.iv_add(
        s0_lo, s0_hi, *iv.iv_mul(tatb_lo, tatb_hi, VF0_lo[:, None], VF0_hi[:, None])
    )

    # Row 1: PiH1 + tb*U1_a + ta*U1_b + ta*tb*VF1
    s1_lo, s1_hi = iv.iv_add(PiH1_lo, PiH1_hi, *iv.iv_mul(tb_lo, tb_hi, U1_lo[:, a_idx], U1_hi[:, a_idx]))
    s1_lo, s1_hi = iv.iv_add(s1_lo, s1_hi, *iv.iv_mul(ta_lo, ta_hi, U1_lo[:, b_idx], U1_hi[:, b_idx]))
    d2r1_lo, d2r1_hi = iv.iv_add(
        s1_lo, s1_hi, *iv.iv_mul(tatb_lo, tatb_hi, VF1_lo[:, None], VF1_hi[:, None])
    )

    D2R_lo = np.stack([d2r0_lo, d2r1_lo], axis=1)  # (B, 2, 3)
    D2R_hi = np.stack([d2r0_hi, d2r1_hi], axis=1)

    tau_lo, tau_hi = iv.iv_add(t_pre_lo, t_pre_hi, dt_lo, dt_hi)
    ok = (
        ok
        & np.all(np.isfinite(DR_lo) & np.isfinite(DR_hi), axis=(1, 2))
        & np.all(np.isfinite(D2R_lo) & np.isfinite(D2R_hi), axis=(1, 2))
        & np.isfinite(tau_lo)
        & np.isfinite(tau_hi)
    )
    return {
        "ok": ok,
        "too_wide": too_wide,
        "x1_lo": x1_lo,
        "x1_hi": x1_hi,
        "y1_lo": y1_lo,
        "y1_hi": y1_hi,
        "tau_lo": tau_lo,
        "tau_hi": tau_hi,
        "gtau_lo": gtau_lo,
        "gtau_hi": gtau_hi,
        "DR_lo": DR_lo,
        "DR_hi": DR_hi,
        "D2R_lo": D2R_lo,
        "D2R_hi": D2R_hi,
    }


def _rk4_estimate_gtau(x0, y0, dt=0.005, max_t=3.5):
    """
    Fast non-rigorous float64 RK4 variational estimate of grad tau(x0, y0) on Sigma = {z = 27}.
    Used ONLY to pick the constant flow-direction pre-subtraction vector c = (c0, c1) for each box
    Soundness of poincare_return_c2 holds for ANY constant float64 vector c in R^2.
    """
    x0 = np.asarray(x0, dtype=np.float64)
    y0 = np.asarray(y0, dtype=np.float64)
    B = len(x0)
    x = x0.copy()
    y = y0.copy()
    z = np.full(B, iv.Z_SEC, dtype=np.float64)
    # Propagate 2 tangent columns (m0, m1) of shape (B, 3)
    m0 = np.zeros((B, 3), dtype=np.float64)
    m0[:, 0] = 1.0
    m1 = np.zeros((B, 3), dtype=np.float64)
    m1[:, 1] = 1.0
    beta = 8.0 / 3.0
    done = np.zeros(B, dtype=bool)
    phase = np.zeros(B, dtype=np.int8)
    c_out = np.zeros((B, 2), dtype=np.float64)

    def rhs(xx, yy, zz, u0, u1):
        fx = 10.0 * (yy - xx)
        fy = 28.0 * xx - yy - xx * zz
        fz = xx * yy - beta * zz

        def df(u):
            return np.stack(
                [
                    10.0 * (u[:, 1] - u[:, 0]),
                    (28.0 - zz) * u[:, 0] - u[:, 1] - xx * u[:, 2],
                    yy * u[:, 0] + xx * u[:, 1] - beta * u[:, 2],
                ],
                axis=1,
            )

        return fx, fy, fz, df(u0), df(u1)

    for step in range(int(max_t / dt)):
        act = ~done
        if not np.any(act):
            break
        xa, ya, za = x[act], y[act], z[act]
        u0a, u1a = m0[act], m1[act]
        k1x, k1y, k1z, k10, k11 = rhs(xa, ya, za, u0a, u1a)
        k2x, k2y, k2z, k20, k21 = rhs(
            xa + 0.5 * dt * k1x,
            ya + 0.5 * dt * k1y,
            za + 0.5 * dt * k1z,
            u0a + 0.5 * dt * k10,
            u1a + 0.5 * dt * k11,
        )
        k3x, k3y, k3z, k30, k31 = rhs(
            xa + 0.5 * dt * k2x,
            ya + 0.5 * dt * k2y,
            za + 0.5 * dt * k2z,
            u0a + 0.5 * dt * k20,
            u1a + 0.5 * dt * k21,
        )
        k4x, k4y, k4z, k40, k41 = rhs(
            xa + dt * k3x, ya + dt * k3y, za + dt * k3z, u0a + dt * k30, u1a + dt * k31
        )
        xn = xa + (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
        yn = ya + (dt / 6.0) * (k1y + 2 * k2y + 2 * k3y + k4y)
        zn = za + (dt / 6.0) * (k1z + 2 * k2z + 2 * k3z + k4z)
        u0n = u0a + (dt / 6.0) * (k10 + 2 * k20 + 2 * k30 + k40)
        u1n = u1a + (dt / 6.0) * (k11 + 2 * k21 + 2 * k31 + k41)
        idx = np.where(act)[0]
        cr = (phase[idx] == 1) & (za >= iv.Z_SEC) & (zn < iv.Z_SEC)
        if np.any(cr):
            ic = idx[cr]
            fr = (iv.Z_SEC - za[cr]) / (zn[cr] - za[cr])
            xe = xa[cr] + fr * (xn[cr] - xa[cr])
            ye = ya[cr] + fr * (yn[cr] - ya[cr])
            fz = xe * ye - beta * iv.Z_SEC
            u0z = u0a[cr, 2] + fr * (u0n[cr, 2] - u0a[cr, 2])
            u1z = u1a[cr, 2] + fr * (u1n[cr, 2] - u1a[cr, 2])
            ok_fz = np.abs(fz) > 1e-3
            c_out[ic[ok_fz], 0] = np.clip(-u0z[ok_fz] / fz[ok_fz], -20.0, 20.0)
            c_out[ic[ok_fz], 1] = np.clip(-u1z[ok_fz] / fz[ok_fz], -20.0, 20.0)
            done[ic] = True
        st = ~cr
        ia = idx[st]
        x[ia] = xn[st]
        y[ia] = yn[st]
        z[ia] = zn[st]
        m0[ia] = u0n[st]
        m1[ia] = u1n[st]
        if step > 5:
            phase[ia] = np.where((phase[ia] == 0) & (zn[st] > iv.Z_SEC), 1, phase[ia])
    return c_out


def poincare_return_c2(
    x_lo=None,
    x_hi=None,
    y_lo=None,
    y_hi=None,
    h_init=0.015625,
    order=10,
    max_steps=260,
    max_t=3.5,
    init_lohner=None,
    apply_mvt_dr=True,
    flow_presub=True,
    mvt_m_tighten=True,
    basis_B0=None,
):
    """
    Rigorous vectorized C^2 Poincare return map on Sigma = {z = 27} (dz/dt < 0).
    If `basis_B0` (shape (B, 2, 2), float64 columns b_0, b_1 in T Sigma) is provided,
    all variational derivatives (gtau, DR, D2R) are computed DIRECTLY in the tangent basis
    (b_0, b_1) — i.e., DR[:, :, a] = DR_xy @ b_a and D2R[:, :, (a,b)] = D^2 R_xy[b_a, b_b]
    Aligning (b_0, b_1) with (v_u, v_s) eliminates massive cross-term correlation wrapping
    when evaluating directional second derivatives along the unstable cone
    """
    if init_lohner is not None:
        x_hat0, Q0, r0_lo, r0_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_lohner]
        B = x_hat0.shape[0]
    else:
        x_lo = np.asarray(x_lo, dtype=np.float64)
        x_hi = np.asarray(x_hi, dtype=np.float64)
        y_lo = np.asarray(y_lo, dtype=np.float64)
        y_hi = np.asarray(y_hi, dtype=np.float64)
        B = x_lo.shape[0]
        xm = 0.5 * (x_lo + x_hi)
        ym = 0.5 * (y_lo + y_hi)
        x_hat0 = np.stack([xm, ym, np.full(B, iv.Z_SEC)], axis=1)
        Q0 = np.broadcast_to(np.eye(3, dtype=np.float64)[None, :, :], (B, 3, 3)).copy()
        r0_lo = np.stack([iv.down(x_lo - xm), iv.down(y_lo - ym), np.zeros(B)], axis=1)
        r0_hi = np.stack([iv.up(x_hi - xm), iv.up(y_hi - ym), np.zeros(B)], axis=1)

    x_hat = x_hat0.copy()
    Q = Q0.copy()
    r_lo = r0_lo.copy()
    r_hi = r0_hi.copy()
    X0_lo, X0_hi = iv.lohner_hull(x_hat, Q, np.minimum(r_lo, 0.0), np.maximum(r_hi, 0.0))
    F0_lo, F0_hi = iv.lorenz_F_iv(X0_lo, X0_hi)
    alive = F0_hi[:, 2] < 0.0

    # Tangent basis B0 (B, 2, 2) and rigorous coordinate map C_xi = B0^{-1} @ Q0[:2, :2]
    if basis_B0 is not None:
        B0 = np.asarray(basis_B0, dtype=np.float64)
        b00, b01 = B0[:, 0, 0], B0[:, 0, 1]
        b10, b11 = B0[:, 1, 0], B0[:, 1, 1]
        det_l, det_h = iv.iv_sub(*iv.iv_mul(b00, b00, b11, b11), *iv.iv_mul(b01, b01, b10, b10))
        ok_b0 = (det_l > 0.0) | (det_h < 0.0)
        alive = alive & ok_b0
        dl_s = np.where(ok_b0, det_l, 1.0)
        dh_s = np.where(ok_b0, det_h, 1.0)
        i00_l, i00_h = iv.iv_div(b11, b11, dl_s, dh_s)
        i01_l, i01_h = iv.iv_div(-b01, -b01, dl_s, dh_s)
        i10_l, i10_h = iv.iv_div(-b10, -b10, dl_s, dh_s)
        i11_l, i11_h = iv.iv_div(b00, b00, dl_s, dh_s)
        Cxi_lo = np.empty((B, 2, 2), dtype=np.float64)
        Cxi_hi = np.empty((B, 2, 2), dtype=np.float64)
        for j in range(2):
            qx = Q0[:, 0, j]
            qy = Q0[:, 1, j]
            Cxi_lo[:, 0, j], Cxi_hi[:, 0, j] = iv.iv_add(
                *iv.iv_mul(i00_l, i00_h, qx, qx), *iv.iv_mul(i01_l, i01_h, qy, qy)
            )
            Cxi_lo[:, 1, j], Cxi_hi[:, 1, j] = iv.iv_add(
                *iv.iv_mul(i10_l, i10_h, qx, qx), *iv.iv_mul(i11_l, i11_h, qy, qy)
            )
    else:
        B0 = np.broadcast_to(np.eye(2, dtype=np.float64)[None, :, :], (B, 2, 2)).copy()
        Cxi_lo = Q0[:, :2, :2].copy()
        Cxi_hi = Q0[:, :2, :2].copy()

    # Enable step-by-step MVT tightening of M only on boxes that have nonzero width and satisfy x_hat0 in X_0 on Sigma
    has_width = np.any((r0_hi[:, :2] - r0_lo[:, :2]) > 0.0, axis=1)
    can_mvt_m = (
        mvt_m_tighten
        and np.any(has_width)
        and bool(
            np.all((r0_lo[:, :2] <= 0.0) & (r0_hi[:, :2] >= 0.0))
            and np.all((r0_lo[:, 2] == 0.0) & (r0_hi[:, 2] == 0.0))
        )
    )

    if flow_presub:
        c_xy = _rk4_estimate_gtau(x_hat0[:, 0], x_hat0[:, 1], dt=0.005, max_t=max_t)
        c_ps = np.stack(
            [
                c_xy[:, 0] * B0[:, 0, 0] + c_xy[:, 1] * B0[:, 1, 0],
                c_xy[:, 0] * B0[:, 0, 1] + c_xy[:, 1] * B0[:, 1, 1],
            ],
            axis=1,
        )
        # Rigorous Neumann-series interval inverse of orthonormal Q0:
        QT = np.swapaxes(Q0, 1, 2)
        QTQ_lo, QTQ_hi = iv.iv_matmul_point_left_3(QT, Q0, Q0)
        eye3 = np.eye(3, dtype=np.float64)[None, :, :]
        D_lo, D_hi = iv.iv_sub(QTQ_lo, QTQ_hi, eye3, eye3)
        abs_D = iv.iv_abs_max(D_lo, D_hi)
        eps_q = np.max(iv.up(iv.up(abs_D[:, :, 0] + abs_D[:, :, 1]) + abs_D[:, :, 2]), axis=1)
        ok_q0 = np.isfinite(eps_q) & (eps_q < 0.01)
        fac_q = iv.up(np.where(ok_q0, eps_q, np.nan) / iv.down(1.0 - np.where(ok_q0, eps_q, 0.0)))
        col_max_QT = np.max(np.abs(QT), axis=1)
        dq = iv.up(fac_q[:, None, None] * col_max_QT[:, None, :])
        Qi0_lo = iv.down(QT - dq)
        Qi0_hi = iv.up(QT + dq)
        alive = alive & ok_q0
        # M0[:, :, a] = [b_{0,a}, b_{1,a}, 0] + c_a * F(X0)
        M0_lo = np.zeros((B, 3, 2), dtype=np.float64)
        M0_hi = np.zeros((B, 3, 2), dtype=np.float64)
        M0_lo[:, :2, :] = B0
        M0_hi[:, :2, :] = B0
        for a in range(2):
            ca = c_ps[:, a : a + 1]
            tl, th = iv.iv_mul(ca, ca, F0_lo, F0_hi)
            M0_lo[:, :, a], M0_hi[:, :, a] = iv.iv_add(M0_lo[:, :, a], M0_hi[:, :, a], tl, th)
        M_hat = 0.5 * (M0_lo + M0_hi)
        dMl, dMh = iv.iv_sub(M0_lo, M0_hi, M_hat, M_hat)
        S_lo, S_hi = iv.iv_matmul_3(Qi0_lo, Qi0_hi, dMl, dMh)

        # H0[:, :, k] = c_b*(DF(X0) @ b_a) + c_a*(DF(X0) @ b_b) + c_a*c_b*(DF(X0) @ F(X0))
        DF0_lo, DF0_hi = iv.lorenz_DF_iv(X0_lo, X0_hi)
        DFb_lo = np.empty((B, 3, 2), dtype=np.float64)
        DFb_hi = np.empty((B, 3, 2), dtype=np.float64)
        for a in range(2):
            bx = B0[:, 0:1, a]
            by = B0[:, 1:2, a]
            DFb_lo[:, :, a], DFb_hi[:, :, a] = iv.iv_add(
                *iv.iv_mul(bx, bx, DF0_lo[:, :, 0], DF0_hi[:, :, 0]),
                *iv.iv_mul(by, by, DF0_lo[:, :, 1], DF0_hi[:, :, 1]),
            )
        DFF_lo, DFF_hi = _iv_matvec_3_k(DF0_lo, DF0_hi, F0_lo[:, :, None], F0_hi[:, :, None])
        DFF_lo = DFF_lo[:, :, 0]
        DFF_hi = DFF_hi[:, :, 0]
        H0_lo = np.zeros((B, 3, 3), dtype=np.float64)
        H0_hi = np.zeros((B, 3, 3), dtype=np.float64)
        for k, (a, b) in enumerate(((0, 0), (0, 1), (1, 1))):
            ca = c_ps[:, a : a + 1]
            cb = c_ps[:, b : b + 1]
            cab_l, cab_h = iv.iv_mul(ca, ca, cb, cb)
            t1l, t1h = iv.iv_mul(cb, cb, DFb_lo[:, :, a], DFb_hi[:, :, a])
            t2l, t2h = iv.iv_mul(ca, ca, DFb_lo[:, :, b], DFb_hi[:, :, b])
            t3l, t3h = iv.iv_mul(cab_l, cab_h, DFF_lo, DFF_hi)
            s12l, s12h = iv.iv_add(t1l, t1h, t2l, t2h)
            H0_lo[:, :, k], H0_hi[:, :, k] = iv.iv_add(s12l, s12h, t3l, t3h)
        H_hat = 0.5 * (H0_lo + H0_hi)
        dHl, dHh = iv.iv_sub(H0_lo, H0_hi, H_hat, H_hat)
        T_lo, T_hi = iv.iv_matmul_3(Qi0_lo, Qi0_hi, dHl, dHh)
    else:
        c_ps = np.zeros((B, 2), dtype=np.float64)
        M_hat = np.zeros((B, 3, 2), dtype=np.float64)
        M_hat[:, :2, :] = B0
        S_lo = np.zeros((B, 3, 2), dtype=np.float64)
        S_hi = np.zeros((B, 3, 2), dtype=np.float64)
        H_hat = np.zeros((B, 3, 3), dtype=np.float64)
        T_lo = np.zeros((B, 3, 3), dtype=np.float64)
        T_hi = np.zeros((B, 3, 3), dtype=np.float64)

    if can_mvt_m:
        xc_hat = x_hat0.copy()
        Qc = np.broadcast_to(np.eye(3, dtype=np.float64)[None, :, :], (B, 3, 3)).copy()
        rc_lo = np.zeros((B, 3), dtype=np.float64)
        rc_hi = np.zeros((B, 3), dtype=np.float64)
        Fc0_lo, Fc0_hi = iv.lorenz_F_iv(x_hat0, x_hat0)
        Mc0_lo = np.zeros((B, 3, 2), dtype=np.float64)
        Mc0_hi = np.zeros((B, 3, 2), dtype=np.float64)
        Mc0_lo[:, :2, :] = B0
        Mc0_hi[:, :2, :] = B0
        if flow_presub:
            for a in range(2):
                ca = c_ps[:, a : a + 1]
                tl, th = iv.iv_mul(ca, ca, Fc0_lo, Fc0_hi)
                Mc0_lo[:, :, a], Mc0_hi[:, :, a] = iv.iv_add(Mc0_lo[:, :, a], Mc0_hi[:, :, a], tl, th)
        Mc_hat = 0.5 * (Mc0_lo + Mc0_hi)
        Sc_lo, Sc_hi = iv.iv_sub(Mc0_lo, Mc0_hi, Mc_hat, Mc_hat)

    clean = np.ones(B, dtype=bool)
    oldhi = np.full(B, 27.0)
    ok_out = np.zeros(B, dtype=bool)
    x1_lo = np.full(B, np.nan)
    x1_hi = np.full(B, np.nan)
    y1_lo = np.full(B, np.nan)
    y1_hi = np.full(B, np.nan)
    tau_lo = np.full(B, np.nan)
    tau_hi = np.full(B, np.nan)
    gtau_lo = np.full((B, 2), np.nan)
    gtau_hi = np.full((B, 2), np.nan)
    DR_lo = np.full((B, 2, 2), np.nan)
    DR_hi = np.full((B, 2, 2), np.nan)
    D2R_lo = np.full((B, 2, 3), np.nan)
    D2R_hi = np.full((B, 2, 3), np.nan)
    wing_sign = np.zeros(B, dtype=np.int8)
    steps_used = np.zeros(B, dtype=np.int32)

    phase = np.zeros(B, dtype=np.int8)
    t_lo = np.zeros(B, dtype=np.float64)
    t_hi = np.zeros(B, dtype=np.float64)
    h_cur = np.full(B, h_init, dtype=np.float64)
    min_z_seen = np.full(B, iv.Z_SEC, dtype=np.float64)
    _pair_map = ((0, 1), (1, 2))

    for step in range(max_steps):
        active = np.where(alive & (~ok_out) & (t_hi < max_t))[0]
        if len(active) == 0:
            break

        st = lohner_step_c2(
            x_hat[active],
            Q[active],
            r_lo[active],
            r_hi[active],
            M_hat[active],
            S_lo[active],
            S_hi[active],
            H_hat[active],
            T_lo[active],
            T_hi[active],
            h_cur[active],
            order=order,
        )
        ok_s = st["ok"].copy()
        if can_mvt_m:
            stc = iv.lohner_step(
                xc_hat[active],
                Qc[active],
                rc_lo[active],
                rc_hi[active],
                h_cur[active],
                order=order,
                compute_var=True,
            )
            ok_s = ok_s & stc["ok"]
        if np.any(~ok_s):
            idx_f = active[~ok_s]
            h_cur[idx_f] *= 0.5
            alive[idx_f] &= h_cur[idx_f] >= 1e-4
        if not np.any(ok_s):
            continue

        idx_g = active[ok_s]
        xh_n = st["x_hat"][ok_s]
        Q_n = st["Q"][ok_s]
        Qinv_l_n = st["Qinv_lo"][ok_s]
        Qinv_h_n = st["Qinv_hi"][ok_s]
        rl_n = st["r_lo"][ok_s]
        rh_n = st["r_hi"][ok_s]
        Mh_n = st["M_hat"][ok_s]
        Sl_n = st["S_lo"][ok_s]
        Sh_n = st["S_hi"][ok_s]
        Hh_n = st["H_hat"][ok_s]
        Tl_n = st["T_lo"][ok_s]
        Th_n = st["T_hi"][ok_s]

        if can_mvt_m:
            xhc_n = stc["x_hat"][ok_s]
            Qc_n = stc["Q"][ok_s]
            rlc_n = stc["r_lo"][ok_s]
            rhc_n = stc["r_hi"][ok_s]
            Mhc_n, Slc_n, Shc_n = iv.lohner_mat_update(
                Mc_hat[idx_g],
                Qc[idx_g],
                Sc_lo[idx_g],
                Sc_hi[idx_g],
                stc["DPhi_lo"][ok_s],
                stc["DPhi_hi"][ok_s],
                Qc_n,
                stc["Qinv_lo"][ok_s],
                stc["Qinv_hi"][ok_s],
            )
            # Rigorous step-by-step MVT tightening of M using exact dM_a/dxi_b = H_{ab} - c_b DF(X) M_a
            Mc_l, Mc_h = iv.lohner_mat_hull(Mhc_n, Qc_n, Slc_n, Shc_n)
            Xn_hul_l, Xn_hul_h = iv.lohner_hull(xh_n, Q_n, np.minimum(rl_n, 0.0), np.maximum(rh_n, 0.0))
            Ml_cur, Mh_cur = iv.lohner_mat_hull(Mh_n, Q_n, Sl_n, Sh_n)
            Hl_cur, Hh_cur = iv.lohner_mat_hull(Hh_n, Q_n, Tl_n, Th_n)
            DFl_n, DFh_n = iv.lorenz_DF_iv(Xn_hul_l, Xn_hul_h)
            DFMl_n, DFMh_n = iv.iv_matmul_3(DFl_n, DFh_n, Ml_cur, Mh_cur)
            Cxl = Cxi_lo[idx_g]
            Cxh = Cxi_hi[idx_g]
            r0lg = r0_lo[idx_g, :2]
            r0hg = r0_hi[idx_g, :2]
            c_g = c_ps[idx_g]
            Mm_l = np.empty_like(Ml_cur)
            Mm_h = np.empty_like(Mh_cur)
            for a in range(2):
                acc_l = Mc_l[:, :, a]
                acc_h = Mc_h[:, :, a]
                w0l, w0h = iv.iv_sub(
                    Hl_cur[:, :, _pair_map[a][0]],
                    Hh_cur[:, :, _pair_map[a][0]],
                    *iv.iv_mul(c_g[:, 0:1], c_g[:, 0:1], DFMl_n[:, :, a], DFMh_n[:, :, a]),
                )
                w1l, w1h = iv.iv_sub(
                    Hl_cur[:, :, _pair_map[a][1]],
                    Hh_cur[:, :, _pair_map[a][1]],
                    *iv.iv_mul(c_g[:, 1:2], c_g[:, 1:2], DFMl_n[:, :, a], DFMh_n[:, :, a]),
                )
                for j in range(2):
                    c0l = Cxl[:, 0, j : j + 1]
                    c0h = Cxh[:, 0, j : j + 1]
                    c1l = Cxl[:, 1, j : j + 1]
                    c1h = Cxh[:, 1, j : j + 1]
                    djl, djh = iv.iv_add(*iv.iv_mul(c0l, c0h, w0l, w0h), *iv.iv_mul(c1l, c1h, w1l, w1h))
                    acc_l, acc_h = iv.iv_add(
                        acc_l, acc_h, *iv.iv_mul(djl, djh, r0lg[:, j : j + 1], r0hg[:, j : j + 1])
                    )
                Mm_l[:, :, a] = acc_l
                Mm_h[:, :, a] = acc_h
            nl, nh = iv.iv_intersect(Ml_cur, Mh_cur, Mm_l, Mm_h)
            w_old = np.max(Mh_cur - Ml_cur, axis=(1, 2))
            w_new = np.max(nh - nl, axis=(1, 2))
            use_mvt = np.all(nl <= nh, axis=(1, 2)) & (w_new < 0.90 * w_old)
            if np.any(use_mvt):
                iu = np.where(use_mvt)[0]
                Mh_u = 0.5 * (nl[iu] + nh[iu])
                dM_ul, dM_uh = iv.iv_sub(nl[iu], nh[iu], Mh_u, Mh_u)
                Su_l, Su_h = iv.iv_matmul_3(Qinv_l_n[iu], Qinv_h_n[iu], dM_ul, dM_uh)
                Mh_n[iu] = Mh_u
                Sl_n[iu] = Su_l
                Sh_n[iu] = Su_h

        Xn_lo, Xn_hi = iv.lohner_hull(xh_n, Q_n, rl_n, rh_n)
        zn_lo, zn_hi = Xn_lo[:, 2], Xn_hi[:, 2]

        is_p2 = phase[idx_g] == 2
        crossed = is_p2 & (zn_hi < iv.Z_SEC)
        straddle = is_p2 & (zn_lo <= iv.Z_SEC) & (zn_hi >= iv.Z_SEC)

        def _store_crossing(ic, res, ok_c):
            if np.any(ok_c):
                ic_ok = ic[ok_c]
                ok_out[ic_ok] = True
                x1_lo[ic_ok] = res["x1_lo"][ok_c]
                x1_hi[ic_ok] = res["x1_hi"][ok_c]
                y1_lo[ic_ok] = res["y1_lo"][ok_c]
                y1_hi[ic_ok] = res["y1_hi"][ok_c]
                tau_lo[ic_ok] = res["tau_lo"][ok_c]
                tau_hi[ic_ok] = res["tau_hi"][ok_c]
                # Recover true grad_tau = grad_tau_tilde + c_ps
                gtl, gth = iv.iv_add(res["gtau_lo"][ok_c], res["gtau_hi"][ok_c], c_ps[ic_ok], c_ps[ic_ok])
                gtau_lo[ic_ok] = gtl
                gtau_hi[ic_ok] = gth
                DR_lo[ic_ok] = res["DR_lo"][ok_c]
                DR_hi[ic_ok] = res["DR_hi"][ok_c]
                D2R_lo[ic_ok] = res["D2R_lo"][ok_c]
                D2R_hi[ic_ok] = res["D2R_hi"][ok_c]
                steps_used[ic_ok] = step + 1
            ic_bad = ic[~ok_c]
            if len(ic_bad) > 0:
                tw = res.get("too_wide", np.zeros(len(ic), dtype=bool))[~ok_c]
                alive[ic_bad[tw]] = False
                ic_retry = ic_bad[~tw]
                if len(ic_retry) > 0:
                    h_cur[ic_retry] *= 0.5
                    alive[ic_retry] &= h_cur[ic_retry] >= 1e-4

        if np.any(crossed):
            ic = idx_g[crossed]
            res = _project_section_crossing_c2(
                x_hat[ic],
                Q[ic],
                r_lo[ic],
                r_hi[ic],
                M_hat[ic],
                S_lo[ic],
                S_hi[ic],
                H_hat[ic],
                T_lo[ic],
                T_hi[ic],
                t_lo[ic],
                t_hi[ic],
                h_cur[ic],
                order=order,
            )
            _store_crossing(ic, res, res["ok"])

        if np.any(straddle):
            ist = idx_g[straddle]
            h_try = np.minimum(h_cur[ist] * 2.0, 0.03125)
            res = _project_section_crossing_c2(
                x_hat[ist],
                Q[ist],
                r_lo[ist],
                r_hi[ist],
                M_hat[ist],
                S_lo[ist],
                S_hi[ist],
                H_hat[ist],
                T_lo[ist],
                T_hi[ist],
                t_lo[ist],
                t_hi[ist],
                h_try,
                order=order,
            )
            _store_crossing(ist, res, res["ok"])

        adv_mask = (~crossed) & (~straddle)
        if np.any(adv_mask):
            ia_pre = idx_g[adv_mask]
            Y_adv_lo = st["Y_lo"][ok_s][adv_mask, 2]
            bad_p2 = (phase[ia_pre] == 2) & (Y_adv_lo <= iv.Z_SEC)
            if np.any(bad_p2):
                ib = ia_pre[bad_p2]
                h_cur[ib] *= 0.5
                alive[ib] &= h_cur[ib] >= 1e-4
                adv_mask = adv_mask.copy()
                adv_idx = np.where(adv_mask)[0]
                adv_mask[adv_idx[bad_p2]] = False
        if np.any(adv_mask):
            ia = idx_g[adv_mask]
            aa = st["Y_lo"][ok_s][adv_mask]
            bb = st["Y_hi"][ok_s][adv_mask]
            clean[ia] &= no_return(aa, bb, oldhi[ia], False)
            oldhi[ia] = Xn_hi[adv_mask, 2]
            x_hat[ia] = xh_n[adv_mask]
            Q[ia] = Q_n[adv_mask]
            r_lo[ia] = rl_n[adv_mask]
            r_hi[ia] = rh_n[adv_mask]
            M_hat[ia] = Mh_n[adv_mask]
            S_lo[ia] = Sl_n[adv_mask]
            S_hi[ia] = Sh_n[adv_mask]
            H_hat[ia] = Hh_n[adv_mask]
            T_lo[ia] = Tl_n[adv_mask]
            T_hi[ia] = Th_n[adv_mask]
            if can_mvt_m:
                xc_hat[ia] = xhc_n[adv_mask]
                Qc[ia] = Qc_n[adv_mask]
                rc_lo[ia] = rlc_n[adv_mask]
                rc_hi[ia] = rhc_n[adv_mask]
                Mc_hat[ia] = Mhc_n[adv_mask]
                Sc_lo[ia] = Slc_n[adv_mask]
                Sc_hi[ia] = Shc_n[adv_mask]
            t_lo[ia], t_hi[ia] = iv.iv_add(t_lo[ia], t_hi[ia], h_cur[ia], h_cur[ia])

            za_hi = zn_hi[adv_mask]
            za_lo = zn_lo[adv_mask]
            xa_lo = Xn_lo[adv_mask, 0]
            xa_hi = Xn_hi[adv_mask, 0]
            lower = za_hi < min_z_seen[ia]
            if np.any(lower):
                il = ia[lower]
                min_z_seen[il] = za_hi[lower]
                wing_sign[il] = np.where(xa_lo[lower] > 0.0, 1, np.where(xa_hi[lower] < 0.0, -1, 0))

            p_ia = phase[ia]
            p_ia = np.where((p_ia == 0) & (za_hi < iv.Z_SEC - 0.5), 1, p_ia)
            p_ia = np.where((p_ia == 1) & (za_lo > iv.Z_SEC), 2, p_ia)
            phase[ia] = p_ia

    x1_c_lo = np.full(B, np.nan)
    x1_c_hi = np.full(B, np.nan)
    y1_c_lo = np.full(B, np.nan)
    y1_c_hi = np.full(B, np.nan)
    # Optional Mean-Value Theorem tightening of DR (and tau!) using exact point-center evaluation
    if apply_mvt_dr and np.any(ok_out):
        idx_ok = np.where(ok_out)[0]
        # Verify x_hat0 lies inside the initial box (true whenever r0_lo <= 0 <= r0_hi!)
        center_in = np.all((r0_lo[idx_ok, :2] <= 0.0) & (r0_hi[idx_ok, :2] >= 0.0), axis=1)
        idx_mvt = idx_ok[center_in]
        if len(idx_mvt) > 0:
            res_c = iv.poincare_return_rigorous(
                x_hat0[idx_mvt, 0],
                x_hat0[idx_mvt, 0],
                x_hat0[idx_mvt, 1],
                x_hat0[idx_mvt, 1],
                h_init=h_init,
                order=order,
                max_steps=max_steps,
                max_t=max_t,
            )
            ok_c = res_c["ok"]
            im = idx_mvt[ok_c]
            if len(im) > 0:
                x1_c_lo[im] = res_c["x1_lo"][ok_c]
                x1_c_hi[im] = res_c["x1_hi"][ok_c]
                y1_c_lo[im] = res_c["y1_lo"][ok_c]
                y1_c_hi[im] = res_c["y1_hi"][ok_c]
                # For any x = x_hat0 + Q0[:, :2] * r[:2] in X_0:
                #   delta_xi = B0^{-1} (x - x_hat0) = sum_j Cxi[:, j] * r0[j]
                #   DR_xi(x) in DRc_xi + sum_{j=0,1} (Cxi[0,j]*D2R[pair(c,0)] + Cxi[1,j]*D2R[pair(c,1)]) * r0[j] !
                Cxl = Cxi_lo[im]
                Cxh = Cxi_hi[im]  # (K, 2, 2)
                r0l = r0_lo[im, :2]
                r0h = r0_hi[im, :2]  # (K, 2)
                D2l = D2R_lo[im]
                D2h = D2R_hi[im]  # (K, 2, 3) -> pairs (0:00, 1:01, 2:11)
                DRc_xy_l = res_c["DR_lo"][ok_c]
                DRc_xy_h = res_c["DR_hi"][ok_c]
                if basis_B0 is not None:
                    B0m = B0[im]
                    DRc_l = np.empty_like(DRc_xy_l)
                    DRc_h = np.empty_like(DRc_xy_h)
                    for i in range(2):
                        for c in range(2):
                            DRc_l[:, i, c], DRc_h[:, i, c] = iv.iv_add(
                                *iv.iv_mul(
                                    DRc_xy_l[:, i, 0], DRc_xy_h[:, i, 0], B0m[:, 0, c], B0m[:, 0, c]
                                ),
                                *iv.iv_mul(
                                    DRc_xy_l[:, i, 1], DRc_xy_h[:, i, 1], B0m[:, 1, c], B0m[:, 1, c]
                                ),
                            )
                else:
                    DRc_l, DRc_h = DRc_xy_l, DRc_xy_h

                # Map (c, d) -> symmetric pair index: (0,0)->0, (0,1)->1, (1,0)->1, (1,1)->2
                pair_map = ((0, 1), (1, 2))
                DRm_l = np.empty_like(DRc_l)
                DRm_h = np.empty_like(DRc_h)
                for i in range(2):
                    for c in range(2):
                        px_l, px_h = D2l[:, i, pair_map[c][0]], D2h[:, i, pair_map[c][0]]
                        py_l, py_h = D2l[:, i, pair_map[c][1]], D2h[:, i, pair_map[c][1]]
                        acc_l, acc_h = DRc_l[:, i, c], DRc_h[:, i, c]
                        for j in range(2):
                            c0l, c0h = Cxl[:, 0, j], Cxh[:, 0, j]
                            c1l, c1h = Cxl[:, 1, j], Cxh[:, 1, j]
                            dj_l, dj_h = iv.iv_add(
                                *iv.iv_mul(c0l, c0h, px_l, px_h), *iv.iv_mul(c1l, c1h, py_l, py_h)
                            )
                            term_l, term_h = iv.iv_mul(dj_l, dj_h, r0l[:, j], r0h[:, j])
                            acc_l, acc_h = iv.iv_add(acc_l, acc_h, term_l, term_h)
                        DRm_l[:, i, c] = acc_l
                        DRm_h[:, i, c] = acc_h

                # Sound intersection: DR_tight = DR_direct cap DR_mvt
                new_l, new_h = iv.iv_intersect(DR_lo[im], DR_hi[im], DRm_l, DRm_h)
                valid = np.all(new_l <= new_h, axis=(1, 2))
                im_v = im[valid]
                DR_lo[im_v] = new_l[valid]
                DR_hi[im_v] = new_h[valid]

                # Also MVT-tighten tau: tau(x) in tau_c + sum_j (Cxi[0,j]*gtau_0 + Cxi[1,j]*gtau_1)*r0[j]
                tc_l = res_c["tau_lo"][ok_c]
                tc_h = res_c["tau_hi"][ok_c]
                gt_l = gtau_lo[im]
                gt_h = gtau_hi[im]
                tm_l, tm_h = tc_l, tc_h
                for j in range(2):
                    c0l, c0h = Cxl[:, 0, j], Cxh[:, 0, j]
                    c1l, c1h = Cxl[:, 1, j], Cxh[:, 1, j]
                    dj_l, dj_h = iv.iv_add(
                        *iv.iv_mul(c0l, c0h, gt_l[:, 0], gt_h[:, 0]),
                        *iv.iv_mul(c1l, c1h, gt_l[:, 1], gt_h[:, 1]),
                    )
                    tm_l, tm_h = iv.iv_add(tm_l, tm_h, *iv.iv_mul(dj_l, dj_h, r0l[:, j], r0h[:, j]))
                nt_l, nt_h = iv.iv_intersect(tau_lo[im], tau_hi[im], tm_l, tm_h)
                vt = nt_l <= nt_h
                tau_lo[im[vt]] = nt_l[vt]
                tau_hi[im[vt]] = nt_h[vt]

    ok_out &= clean
    return {
        "ok": ok_out,
        "x1_lo": x1_lo,
        "x1_hi": x1_hi,
        "y1_lo": y1_lo,
        "y1_hi": y1_hi,
        "x1_c_lo": x1_c_lo,
        "x1_c_hi": x1_c_hi,
        "y1_c_lo": y1_c_lo,
        "y1_c_hi": y1_c_hi,
        "tau_lo": tau_lo,
        "tau_hi": tau_hi,
        "gtau_lo": gtau_lo,
        "gtau_hi": gtau_hi,
        "DR_lo": DR_lo,
        "DR_hi": DR_hi,
        "D2R_lo": D2R_lo,
        "D2R_hi": D2R_hi,
        "wing_sign": wing_sign,
        "steps_used": steps_used,
    }


# ===========================================================================
# PART 3: ORIGIN SADDLE CYLINDER C_sad & EXIT-WALL C^2 COLLAR INTEGRATORS
# ===========================================================================
# ---------------------------------------------------------------------------
# 1. Exact Verified Intervals for Origin Eigenbasis Constants
# ---------------------------------------------------------------------------
def _verified_sqrt_int(n):
    """Return tightest verified float64 interval [lo, hi] containing sqrt(n) for integer n > 0."""
    val = math.sqrt(n)
    lo = val
    hi = val
    while Fraction(lo) * Fraction(lo) > n:
        lo = float(np.nextafter(lo, -np.inf))
    while Fraction(hi) * Fraction(hi) < n:
        hi = float(np.nextafter(hi, np.inf))
    assert Fraction(lo) * Fraction(lo) <= n <= Fraction(hi) * Fraction(hi)
    return lo, hi


SQRT1201_LO, SQRT1201_HI = _verified_sqrt_int(1201)
# lam1 = (-11 + sqrt(1201)) / 2, lam2 = (-11 - sqrt(1201)) / 2
LAM1_LO, LAM1_HI = iv.iv_scale_pos(0.5, *iv.iv_sub(SQRT1201_LO, SQRT1201_HI, 11.0, 11.0))
LAM2_LO, LAM2_HI = iv.iv_scale_pos(0.5, iv.down(-11.0 - SQRT1201_HI), iv.up(-11.0 - SQRT1201_LO))
# c1 = 1 + lam1 / 10, c2 = 1 + lam2 / 10
C1_LO, C1_HI = iv.iv_add(1.0, 1.0, *iv.iv_div(LAM1_LO, LAM1_HI, 10.0, 10.0))
C2_LO, C2_HI = iv.iv_add(1.0, 1.0, *iv.iv_div(LAM2_LO, LAM2_HI, 10.0, 10.0))
# c1 - c2 = sqrt(1201) / 10, gamma = 1 / (c1 - c2) = 10 / sqrt(1201)
C1MC2_LO, C1MC2_HI = iv.iv_div(SQRT1201_LO, SQRT1201_HI, 10.0, 10.0)
GAMMA_LO, GAMMA_HI = iv.iv_div(10.0, 10.0, SQRT1201_LO, SQRT1201_HI)
# u = (y - c2*x) / (c1 - c2) = a_ux * x + a_uy * y
# v = (c1*x - y) / (c1 - c2) = a_vx * x + a_vy * y
AUX_LO, AUX_HI = iv.iv_div(-C2_HI, -C2_LO, C1MC2_LO, C1MC2_HI)
AUY_LO, AUY_HI = iv.iv_div(1.0, 1.0, C1MC2_LO, C1MC2_HI)
AVX_LO, AVX_HI = iv.iv_div(C1_LO, C1_HI, C1MC2_LO, C1MC2_HI)
AVY_LO, AVY_HI = iv.iv_div(-1.0, -1.0, C1MC2_LO, C1MC2_HI)

# Float midpoints (for non-rigorous frame construction only; all enclosures use intervals above!)
C1_MID = 0.5 * (C1_LO + C1_HI)
C2_MID = 0.5 * (C2_LO + C2_HI)
LAM1_MID = 0.5 * (LAM1_LO + LAM1_HI)
LAM2_MID = 0.5 * (LAM2_LO + LAM2_HI)
GAMMA_MID = 0.5 * (GAMMA_LO + GAMMA_HI)


def xy_to_uv_iv(x_lo, x_hi, y_lo, y_hi):
    """Rigorous eigenbasis transform (x, y) -> (u, v)."""
    u_lo, u_hi = iv.iv_add(*iv.iv_mul(AUX_LO, AUX_HI, x_lo, x_hi), *iv.iv_mul(AUY_LO, AUY_HI, y_lo, y_hi))
    v_lo, v_hi = iv.iv_add(*iv.iv_mul(AVX_LO, AVX_HI, x_lo, x_hi), *iv.iv_mul(AVY_LO, AVY_HI, y_lo, y_hi))
    return u_lo, u_hi, v_lo, v_hi


def uv_to_xy_iv(u_lo, u_hi, v_lo, v_hi):
    """Rigorous inverse eigenbasis transform (u, v) -> (x, y): x = u + v, y = c1*u + c2*v."""
    x_lo, x_hi = iv.iv_add(u_lo, u_hi, v_lo, v_hi)
    y_lo, y_hi = iv.iv_add(*iv.iv_mul(C1_LO, C1_HI, u_lo, u_hi), *iv.iv_mul(C2_LO, C2_HI, v_lo, v_hi))
    return x_lo, x_hi, y_lo, y_hi


def u_dot_iv(X_lo, X_hi):
    """Rigorous du/dt = a_ux * F_x + a_uy * F_y."""
    F_lo, F_hi = iv.lorenz_F_iv(X_lo, X_hi)
    return iv.iv_add(
        *iv.iv_mul(AUX_LO, AUX_HI, F_lo[:, 0], F_hi[:, 0]),
        *iv.iv_mul(AUY_LO, AUY_HI, F_lo[:, 1], F_hi[:, 1]),
    )


# ---------------------------------------------------------------------------
# 2. Exact Analytic Comparison Theorem on Tall Saddle Cylinder C_sad
# ---------------------------------------------------------------------------
def certify_saddle_cylinder(r_u=0.5, r_v=0.04, r_z=5.0):
    """
    Certify exact analytic bounds inside C_sad = {|u| <= r_u, |v| <= r_v, 0 < z <= r_z}
    using outward-rounded interval arithmetic:
      1. Strong-stable inward trapping: |v(t)| <= r_v is forward-invariant.
      2. Local stable manifold W^s_loc(0) = {u = psi^s(v, z)} satisfies:
           |psi^s(v, z) - eta(z) * v| <= eps_s * |v|
         where eta(z) = a1*z + a2*z^2 + a3*z^3 (degree-3 Riccati polynomial).
      3. Factorized unstable growth: d/dt(u - psi^s(v, z)) = mu_eff * (u - psi^s(v, z))
         with mu_eff in [mu_lo, mu_hi] strictly positive
      4. Exact transit time bounds T(du0) in [log((r_u - psi_max)/|du0|)/mu_hi,
                                              log((r_u + psi_max)/|du0|)/mu_lo].
      5. Exact z-decay bounds & exit-wall derivative scaling exponent
    """
    # Step 1: Check strong-stable trapping at |v| = r_v:
    # Exact ODE: du/dt = (lam1 - gamma*z)*u - gamma*z*v,  dv/dt = (lam2 + gamma*z)*v + gamma*z*u.
    # At v = +r_v: dv/dt <= (lam2 + gamma*r_z)*r_v + gamma*r_z*r_u < 0
    gz_max_l, gz_max_h = iv.iv_mul(GAMMA_LO, GAMMA_HI, r_z, r_z)
    l2_gz_l, l2_gz_h = iv.iv_add(LAM2_LO, LAM2_HI, gz_max_l, gz_max_h)
    tr_lo, tr_hi = iv.iv_add(
        *iv.iv_mul(l2_gz_l, l2_gz_h, r_v, r_v), *iv.iv_mul(gz_max_l, gz_max_h, r_u, r_u)
    )
    assert tr_hi < 0.0, f"Strong-stable trapping failed: tr_hi={tr_hi}"

    # Step 2: Degree-3 Riccati polynomial eta(z) = a1*z + a2*z^2 + a3*z^3
    # For tilde_u = u - eta(z)*v:
    #   d(tilde_u)/dt = (lam1 - gamma*z - gamma*z*eta)*tilde_u + Res_v(z, u, v) * v
    # where Res_v = -gamma*z + (lam1 - lam2 - 2*gamma*z)*eta - gamma*z*eta^2 + beta*z*eta' - eta'*q(u,v)
    l1m2 = LAM1_MID - LAM2_MID
    a1 = GAMMA_MID / (l1m2 + 8.0 / 3.0)
    a2 = (2.0 * GAMMA_MID * a1) / (l1m2 + 16.0 / 3.0)
    a3 = (2.0 * GAMMA_MID * a2 + GAMMA_MID * a1 * a1) / (l1m2 + 8.0)

    nz = 50
    z_edges = np.linspace(0.0, r_z, nz + 1)
    zl, zh = z_edges[:-1], z_edges[1:]
    e1_l, e1_h = iv.iv_add(a2, a2, *iv.iv_mul(a3, a3, zl, zh))
    e2_l, e2_h = iv.iv_add(a1, a1, *iv.iv_mul(e1_l, e1_h, zl, zh))
    eta_l, eta_h = iv.iv_mul(zl, zh, e2_l, e2_h)
    ep1_l, ep1_h = iv.iv_add(2.0 * a2, 2.0 * a2, *iv.iv_mul(down(3.0 * a3), up(3.0 * a3), zl, zh))
    etap_l, etap_h = iv.iv_add(a1, a1, *iv.iv_mul(ep1_l, ep1_h, zl, zh))

    ru2_l, ru2_h = 0.0, iv.up(r_u * r_u)
    rv2_l, rv2_h = 0.0, iv.up(r_v * r_v)
    uv_max = iv.up(r_u * r_v)
    c1pc2_l, c1pc2_h = iv.iv_add(C1_LO, C1_HI, C2_LO, C2_HI)
    q1_l, q1_h = iv.iv_mul(C1_LO, C1_HI, ru2_l, ru2_h)
    q2_l, q2_h = iv.iv_mul(c1pc2_l, c1pc2_h, -uv_max, uv_max)
    q3_l, q3_h = iv.iv_mul(C2_LO, C2_HI, rv2_l, rv2_h)
    q_lo, q_hi = iv.iv_add(*iv.iv_add(q1_l, q1_h, q2_l, q2_h), q3_l, q3_h)

    eta_max = float(np.max(iv.iv_abs_max(eta_l, eta_h)))
    etap_max = float(np.max(iv.iv_abs_max(etap_l, etap_h)))
    eps_s = 0.005
    u_cone_max = iv.up(iv.up(eta_max + eps_s) * r_v)
    qc_lo, qc_hi = iv.iv_add(
        *iv.iv_add(
            *iv.iv_mul(C1_LO, C1_HI, 0.0, iv.up(u_cone_max * u_cone_max)),
            *iv.iv_mul(c1pc2_l, c1pc2_h, -iv.up(u_cone_max * r_v), iv.up(u_cone_max * r_v)),
        ),
        *iv.iv_mul(C2_LO, C2_HI, 0.0, rv2_h),
    )

    # Exact Res_v = -gamma*z + (lam1 - lam2 - 2*gamma*z)*eta - gamma*z*eta^2 + beta*z*eta' - eta'*q
    gz_l, gz_h = iv.iv_mul(GAMMA_LO, GAMMA_HI, zl, zh)
    l1m2_l, l1m2_h = iv.iv_sub(LAM1_LO, LAM1_HI, LAM2_LO, LAM2_HI)
    t_lin_l, t_lin_h = iv.iv_sub(l1m2_l, l1m2_h, *iv.iv_scale_pos(2.0, gz_l, gz_h))
    eta2_l, eta2_h = iv.iv_mul(eta_l, eta_h, eta_l, eta_h)
    bz_l, bz_h = iv.iv_mul(iv.BETA_LO, iv.BETA_HI, zl, zh)

    res_l, res_h = iv.iv_sub(*iv.iv_mul(t_lin_l, t_lin_h, eta_l, eta_h), gz_l, gz_h)
    res_l, res_h = iv.iv_sub(res_l, res_h, *iv.iv_mul(gz_l, gz_h, eta2_l, eta2_h))
    res_l, res_h = iv.iv_add(res_l, res_h, *iv.iv_mul(bz_l, bz_h, etap_l, etap_h))
    res_l, res_h = iv.iv_sub(res_l, res_h, *iv.iv_mul(etap_l, etap_h, qc_lo, qc_hi))
    res_max = float(np.max(iv.iv_abs_max(res_l, res_h)))

    # Wazewski outward-flow condition on |tilde_u / v| = eps_s:
    # d/dt(tilde_u / v) = [lam1 - lam2 - 2*gamma*z - 2*gamma*z*eta - gamma*z*(tilde_u/v)]*(tilde_u/v) + Res_v
    rate_cone_lo = iv.down(l1m2_l - iv.up(2.0 * GAMMA_HI * r_z * iv.up(1.0 + eta_max + eps_s)))
    waz_margin = iv.down(iv.down(rate_cone_lo * eps_s) - res_max)
    assert waz_margin > 0.0, f"Wazewski W^s_loc cone failed: margin={waz_margin}, res_max={res_max}"

    psi_max = iv.up(iv.up(eta_max + eps_s) * r_v)

    # Step 3: Rigorous tangent bounds |psi^s_v| <= S_v and |psi^s_z| <= S_z on W^s_loc(0)
    # Exact coupled Riccati covector ODE on W^s_loc(0):
    #   dp_v/dt = (J_uu - J_vv)*p_v + J_uv - J_vu*p_v^2 - J_zv*p_z - J_zu*p_v*p_z
    #   dp_z/dt = (J_uu - J_zz)*p_z + J_uz - J_vz*p_v - J_vu*p_v*p_z - J_zu*p_z^2
    S_v = 0.08
    S_z = 0.006
    abs_c1pc2_ws = max(abs(c1pc2_l), abs(c1pc2_h))
    abs_c2_ws = max(abs(C2_LO), abs(C2_HI))
    abs_Jzu_ws = iv.up(iv.up(2.0 * C1_HI * psi_max) + iv.up(abs_c1pc2_ws * r_v))
    abs_Jzv_ws = iv.up(iv.up(abs_c1pc2_ws * psi_max) + iv.up(2.0 * abs_c2_ws * r_v))
    sv_coupling = iv.up(iv.up(abs_Jzv_ws * S_z) + iv.up(abs_Jzu_ws * iv.up(S_v * S_z)))
    sv_check = iv.down(
        iv.down(iv.down(l1m2_l - iv.up(2.0 * GAMMA_HI * r_z)) * S_v)
        - iv.up(iv.up(GAMMA_HI * r_z * iv.up(1.0 + S_v * S_v)) + sv_coupling)
    )
    assert sv_check > 0.0, f"psi^s_v cone failed: {sv_check}"

    u_plus_v_ws = iv.up(iv.up(1.0 + eta_max + eps_s) * r_v)
    sz_forcing = iv.up(iv.up(GAMMA_HI * u_plus_v_ws * iv.up(1.0 + S_v)) + iv.up(GAMMA_HI * r_z * S_v * S_z))
    sz_nl = iv.up(iv.up(S_z * S_z) * abs_Jzu_ws)
    sz_check = iv.down(
        iv.down(iv.down(LAM1_LO + iv.BETA_LO - iv.up(GAMMA_HI * r_z)) * S_z) - iv.up(sz_forcing + sz_nl)
    )
    assert sz_check > 0.0, f"psi^s_z cone failed: {sz_check}"

    # Step 4: Exact factorized growth rate mu_eff in [mu_lo, mu_hi] for d/dt(u - psi^s(v, z))
    # mu_eff = lam1 - gamma*z - gamma*z*psi^s_v - psi^s_z*(c1*(u + psi^s) + (c1+c2)*v)
    term_gv_max = iv.up(GAMMA_HI * r_z * S_v)
    term_z_max = iv.up(
        S_z * iv.up(iv.up(C1_HI * iv.up(r_u + psi_max)) + iv.up(max(abs(c1pc2_l), abs(c1pc2_h)) * r_v))
    )
    mu_lo = iv.down(iv.down(LAM1_LO - iv.up(GAMMA_HI * r_z)) - iv.up(term_gv_max + term_z_max))
    mu_hi = iv.up(LAM1_HI + iv.up(term_gv_max + term_z_max))
    assert mu_lo > 9.0, f"mu_lo unexpectedly low: {mu_lo}"

    # Step 5: Exact transit time formula constants:
    # For du0 = u0 - psi^s(v0, r_z) != 0, exiting at |u| = r_u means |du(T)| in [r_u - psi_max, r_u + psi_max], so:
    #   T in [ log((r_u - psi_max)/|du0|) / mu_hi,  log((r_u + psi_max)/|du0|) / mu_lo ]
    du_exit_lo = iv.down(r_u - psi_max)
    du_exit_hi = iv.up(r_u + psi_max)

    # Step 6: Exact 2nd Exterior Power (Lambda^2 J) Variational Comparison Inside C_sad
    # For Omega_z = u_dot*dz - z_dot*du, Omega_v = u_dot*dv - v_dot*du, Omega_vz = v_dot*dz - z_dot*dv:
    #   dOmega_z /dt = (J_uu + J_zz)*Omega_z + J_zv*Omega_v + J_uv*Omega_vz
    #   dOmega_v /dt = J_vz*Omega_z + (J_uu + J_vv)*Omega_v - J_uz*Omega_vz
    #   dOmega_vz/dt = J_vu*Omega_z - J_zu*Omega_v + (J_vv + J_zz)*Omega_vz
    # Exact upper bounds on off-diagonal Jacobian entries across C_sad:
    abs_Juv = iv.up(GAMMA_HI * r_z)
    abs_Jvu = abs_Juv
    abs_Juz = iv.up(GAMMA_HI * iv.up(r_u + r_v))
    abs_Jvz = abs_Juz
    abs_c1pc2 = max(abs(c1pc2_l), abs(c1pc2_h))
    abs_c2 = max(abs(C2_LO), abs(C2_HI))
    abs_Jzu = iv.up(iv.up(2.0 * C1_HI * r_u) + iv.up(abs_c1pc2 * r_v))
    abs_Jzv = iv.up(iv.up(abs_c1pc2 * r_u) + iv.up(2.0 * abs_c2 * r_v))

    # Diagonal bounds:
    # D_z = J_uu + J_zz = lam1 - beta - gamma*z in [Dz_lo, Dz_hi]
    Dz_lo = iv.down(iv.down(LAM1_LO - iv.BETA_HI) - abs_Juv)
    Dz_hi = iv.up(LAM1_HI - iv.BETA_LO)
    # D_v = J_uu + J_vv = lam1 + lam2 = -11 (EXACT!)
    Dv_hi = iv.up(LAM1_HI + LAM2_HI)
    # D_vz = J_vv + J_zz = lam2 - beta + gamma*z <= Dvz_hi
    Dvz_hi = iv.up(iv.up(LAM2_HI - iv.BETA_LO) + abs_Juv)

    # Certify forward-invariant 2-form cone {|Omega_v| <= kap1*|Omega_z|, |Omega_vz| <= kap2*|Omega_z|}
    # Check d/dt(|Omega_v|/|Omega_z|) < 0 at |Omega_v| = kap1*|Omega_z| and d/dt(|Omega_vz|/|Omega_z|) < 0 at |Omega_vz| = kap2*|Omega_z|.
    # Note: d/dt(log|Omega_z|) >= Dz_lo - abs_Jzv*kap1 - abs_Juv*kap2.
    kap1 = 0.35
    kap2 = 0.25
    omega_lo = iv.down(Dz_lo - iv.up(iv.up(abs_Jzv * kap1) + iv.up(abs_Juv * kap2)))
    omega_hi = iv.up(Dz_hi + iv.up(iv.up(abs_Jzv * kap1) + iv.up(abs_Juv * kap2)))
    cone_v_margin = iv.down(
        iv.down(iv.down(omega_lo - Dv_hi) * kap1) - iv.up(abs_Jvz + iv.up(abs_Juz * kap2))
    )
    cone_vz_margin = iv.down(
        iv.down(iv.down(omega_lo - Dvz_hi) * kap2) - iv.up(abs_Jvu + iv.up(abs_Jzu * kap1))
    )
    assert omega_lo > 6.5, f"omega_lo too small: {omega_lo}"
    assert cone_v_margin > 0.0, f"Lambda^2 Omega_v cone failed: {cone_v_margin}"
    assert cone_vz_margin > 0.0, f"Lambda^2 Omega_vz cone failed: {cone_vz_margin}"

    # Bounds on u_dot at exit wall {u = +r_u, |v| <= r_v, 0 <= z <= r_z}:
    # u_dot = (lam1 - gamma*z)*r_u - gamma*z*v
    udot_w_lo = iv.down(iv.down(iv.down(LAM1_LO - abs_Juv) * r_u) - iv.up(abs_Juv * r_v))
    udot_w_hi = iv.up(iv.up(LAM1_HI * r_u) + iv.up(abs_Juv * r_v))
    assert udot_w_lo > 4.0, f"u_dot at exit wall not strictly positive: {udot_w_lo}"

    # Bounds on (-z_dot) = beta*r_z - q(u,v) on the lid {z = r_z, |u| <= r_u, |v| <= r_v}:
    neg_zdot_lid_lo = iv.down(iv.down(iv.BETA_LO * r_z) - q_hi)
    neg_zdot_lid_hi = iv.up(iv.up(iv.BETA_HI * r_z) - q_lo)
    assert neg_zdot_lid_lo > 6.0, f"lid -z_dot too small: {neg_zdot_lid_lo}"

    # Step 7: Certified C^2 Monotonicity of g(s) = 1/|f'(s)| inside C_sad via Gronwall on d(Lambda^2 J)
    # Tangent cone {|dv| <= cv*|du|, |dz| <= cz*|du|} forward-invariant in C_sad:
    cv = 0.12
    cz = 0.28
    nu_lo = iv.down(iv.down(LAM1_LO - abs_Juv) - iv.up(iv.up(abs_Juv * cv) + iv.up(abs_Juz * cz)))
    nu_hi = iv.up(LAM1_HI + iv.up(iv.up(abs_Juv * cv) + iv.up(abs_Juz * cz)))
    mv_margin = iv.down(
        iv.down(iv.down(nu_lo - iv.up(LAM2_HI + abs_Juv)) * cv) - iv.up(abs_Juv + iv.up(abs_Juz * cz))
    )
    mz_margin = iv.down(iv.down(iv.down(nu_lo + iv.BETA_LO) * cz) - iv.up(abs_Jzu + iv.up(abs_Jzv * cv)))
    assert mv_margin > 0.0 and mz_margin > 0.0, f"Tangent cone failed: mv={mv_margin}, mz={mz_margin}"
    # Forcing ||dA*Om||_inf / (|du|*|Om_z|):
    f1 = iv.up(
        iv.up(GAMMA_HI * cz)
        + iv.up(iv.up(abs_c1pc2 + iv.up(2.0 * abs_c2 * cv)) * kap1)
        + iv.up(GAMMA_HI * cz * kap2)
    )
    f2 = iv.up(iv.up(GAMMA_HI * iv.up(1.0 + cv)) * iv.up(1.0 + kap2))
    f3 = iv.up(
        iv.up(iv.up(GAMMA_HI * cz) * iv.up(1.0 + kap2))
        + iv.up(iv.up(iv.up(2.0 * C1_HI) + iv.up(abs_c1pc2 * cv)) * kap1)
    )
    fmax = max(f1, f2, f3)
    # Max logarithmic norm mu_inf(A) across rows of A = Lambda^2 J:
    # row 1: Dz_hi + abs_Jzv + abs_Juv; row 2: Dv_hi + abs_Jvz + abs_Juz (< 0); row 3: Dvz_hi + abs_Jvu + abs_Jzu (< 0)
    muA_row1 = iv.up(Dz_hi + iv.up(abs_Jzv + abs_Juv))
    muA_row2 = iv.up(Dv_hi + iv.up(abs_Jvz + abs_Juz))
    muA_row3 = iv.up(Dvz_hi + iv.up(abs_Jvu + abs_Jzu))
    muA_inf = max(muA_row1, muA_row2, muA_row3)
    gronwall_drift = iv.down(iv.down(nu_lo + omega_lo) - muA_inf)
    assert gronwall_drift > 3.0, f"Gronwall drift too small: {gronwall_drift}"
    Z_eq = iv.up(fmax / gronwall_drift)
    bnd_term_lo = iv.down(omega_lo / udot_w_hi)
    # Also bound |d(log u_dot(T))/du_0| / |du(T)/du_0| <= (|gamma*(r_u+r_v)| + |gamma*r_z|*kap1)/udot_w_lo * (|Om_z(T)|/(udot_w_lo*|du(T)|))
    # Note: d/ds(log|dz_w/ds|) has dominant negative boundary term -(omega_lo/udot_w_hi)*|du(T)/du0|
    mono_margin = iv.down(bnd_term_lo - Z_eq)
    assert mono_margin > 0.5, f"Core monotonicity margin failed: bnd={bnd_term_lo}, Z_eq={Z_eq}"

    # Step 8: Exact Invariant Hessian Box {|V_zz| <= Ka, |V_uz| <= Kb, |V_uu| <= Kc}
    # for the 2D flow-invariant surface v = V(u, z) swept by any unstable curve inside C_sad
    # Diagonal decay rates (all strongly negative!):
    da_hi = iv.up(
        iv.up(iv.up(LAM2_HI + abs_Juv) + iv.up(2.0 * iv.BETA_HI))
        + iv.up(iv.up(3.0 * abs_Jzv * kap1) + iv.up(2.0 * abs_Juv * kap2))
    )
    db_hi = iv.up(
        iv.up(iv.up(LAM2_HI + abs_Juv) + iv.BETA_HI)
        - iv.down(LAM1_LO - abs_Juv)
        + iv.up(iv.up(2.0 * abs_Jzv * kap1) + iv.up(2.0 * abs_Juv * kap2))
    )
    dc_hi = iv.up(
        iv.up(LAM2_HI + abs_Juv)
        - iv.down(2.0 * iv.down(LAM1_LO - abs_Juv))
        + iv.up(iv.up(abs_Jzv * kap1) + iv.up(3.0 * abs_Juv * kap2))
    )
    assert da_hi < -5.0 and db_hi < -15.0 and dc_hi < -25.0, (
        f"Hessian diag not contracting: {da_hi}, {db_hi}, {dc_hi}"
    )

    ab_hi = iv.up(iv.up(2.0 * abs_Juz) + iv.up(2.0 * abs_Juv * kap1))
    fa_hi = iv.up(
        iv.up(2.0 * GAMMA_HI * kap1 * iv.up(1.0 + kap2))
        + iv.up(2.0 * abs_c2 * iv.up(kap1 * iv.up(kap1 * kap1)))
    )
    ba_hi = iv.up(abs_Jzu + iv.up(abs_Jzv * kap2))
    bc_hi = iv.up(abs_Juz + iv.up(abs_Juv * kap1))
    fb_hi = iv.up(
        iv.up(GAMMA_HI * iv.up(iv.up(1.0 + kap2) * iv.up(1.0 + kap2)))
        + iv.up(iv.up(abs_c1pc2 + iv.up(2.0 * abs_c2 * kap2)) * iv.up(kap1 * kap1))
    )
    cb_hi = iv.up(iv.up(2.0 * abs_Jzu) + iv.up(2.0 * abs_Jzv * kap2))
    fc_hi = iv.up(
        iv.up(iv.up(iv.up(2.0 * C1_HI) + iv.up(abs_c1pc2 * kap2)) * kap1)
        + iv.up(iv.up(abs_c1pc2 + iv.up(2.0 * abs_c2 * kap2)) * iv.up(kap1 * kap2))
    )
    Ka, Kb, Kc = 2.5, 2.0, 1.5
    ma_hess = iv.down(iv.down(-da_hi * Ka) - iv.up(iv.up(ab_hi * Kb) + fa_hi))
    mb_hess = iv.down(iv.down(-db_hi * Kb) - iv.up(iv.up(ba_hi * Ka) + iv.up(bc_hi * Kc) + fb_hi))
    mc_hess = iv.down(iv.down(-dc_hi * Kc) - iv.up(iv.up(cb_hi * Kb) + fc_hi))
    assert ma_hess > 0.0 and mb_hess > 0.0 and mc_hess > 0.0, (
        f"Hessian cone failed: {ma_hess}, {mb_hess}, {mc_hess}"
    )

    # Exact J_uu-cancelled upper bound on (omega(t) - nu(t)):
    #   omega(t) - nu(t) = -beta + J_zv*(Om_v/Om_z) + J_uv*(Om_vz/Om_z - xi_v/xi_u) - J_uz*(xi_z/xi_u)
    wn_hi = up(up(up(-iv.BETA_LO + up(abs_Jzv * kap1)) + up(abs_Juv * up(kap2 + cv))) + up(abs_Juz * cz))
    # Exact decay constants for |V_z(T)| <= k1_eq + exp(-k1_rate * T) * kap1 and |V_zz(T)| <= Ka_eq + exp(da_hi * T) * Ka:
    k1_rate = iv.down(omega_lo - Dv_hi)
    k1_eq = iv.up(iv.up(abs_Jvz + iv.up(abs_Juz * kap2)) / k1_rate)
    Ka_eq = iv.up(iv.up(iv.up(ab_hi * Kb) + fa_hi) / iv.down(-da_hi))

    return {
        "r_u": r_u,
        "r_v": r_v,
        "r_z": r_z,
        "a1": a1,
        "a2": a2,
        "a3": a3,
        "eta_max": eta_max,
        "eps_s": eps_s,
        "psi_max": psi_max,
        "S_v": S_v,
        "S_z": S_z,
        "mu_lo": mu_lo,
        "mu_hi": mu_hi,
        "du_exit_lo": du_exit_lo,
        "du_exit_hi": du_exit_hi,
        "q_lo": q_lo,
        "q_hi": q_hi,
        "waz_margin": waz_margin,
        "tr_hi": tr_hi,
        "kap1": kap1,
        "kap2": kap2,
        "omega_lo": omega_lo,
        "omega_hi": omega_hi,
        "cone_v_margin": cone_v_margin,
        "cone_vz_margin": cone_vz_margin,
        "udot_w_lo": udot_w_lo,
        "udot_w_hi": udot_w_hi,
        "neg_zdot_lid_lo": neg_zdot_lid_lo,
        "neg_zdot_lid_hi": neg_zdot_lid_hi,
        "cv": cv,
        "cz": cz,
        "nu_lo": nu_lo,
        "nu_hi": nu_hi,
        "wn_hi": wn_hi,
        "k1_rate": k1_rate,
        "k1_eq": k1_eq,
        "da_hi": da_hi,
        "Ka_eq": Ka_eq,
        "gronwall_drift": gronwall_drift,
        "Z_eq": Z_eq,
        "bnd_term_lo": bnd_term_lo,
        "mono_margin": mono_margin,
        "Ka": Ka,
        "Kb": Kb,
        "Kc": Kc,
        "hess_margins": (ma_hess, mb_hess, mc_hess),
        "abs_Juv": abs_Juv,
        "abs_Juz": abs_Juz,
        "abs_Jzu": abs_Jzu,
        "abs_Jzv": abs_Jzv,
    }


# ---------------------------------------------------------------------------
# 3. Rigorous Exit-Wall ({u = +r_u} -> Sigma = {z = 27}) & Entry-Lid ({z = 27} -> {z = r_z})
# ---------------------------------------------------------------------------
def uvz_box_to_lohner(u_lo, u_hi, v_lo, v_hi, z_lo, z_hi):
    """
    Rigorous tilted Lohner initialization on [u_lo, u_hi] x [v_lo, v_hi] x [z_lo, z_hi]
    aligned with the exit wall {u = const} (column 0 along v-direction (1, c2, 0)/norm,
    column 1 orthogonal in xy, column 2 along z).
    """
    u_lo = np.asarray(u_lo, dtype=np.float64)
    u_hi = np.asarray(u_hi, dtype=np.float64)
    v_lo = np.asarray(v_lo, dtype=np.float64)
    v_hi = np.asarray(v_hi, dtype=np.float64)
    z_lo = np.asarray(z_lo, dtype=np.float64)
    z_hi = np.asarray(z_hi, dtype=np.float64)
    B = len(u_lo)
    um = 0.5 * (u_lo + u_hi)
    vm = 0.5 * (v_lo + v_hi)
    zm = 0.5 * (z_lo + z_hi)
    du_l, du_h = iv.iv_sub(u_lo, u_hi, um, um)
    dv_l, dv_h = iv.iv_sub(v_lo, v_hi, vm, vm)
    dz_l, dz_h = iv.iv_sub(z_lo, z_hi, zm, zm)

    # Exact float64 orthonormal frame: e0 || (1, C2_MID, 0) (v-axis!), e1 perp to e0 in xy, e2 = (0,0,1)
    nv = math.hypot(1.0, C2_MID)
    e0x, e0y = 1.0 / nv, C2_MID / nv
    e1x, e1y = -e0y, e0x
    Q0 = np.array([[e0x, e1x, 0.0], [e0y, e1y, 0.0], [0.0, 0.0, 1.0]], dtype=np.float64)
    Q = np.broadcast_to(Q0[None, :, :], (B, 3, 3)).copy()

    # Exact center in Cartesian (x, y, z)
    xm_l, xm_h, ym_l, ym_h = uv_to_xy_iv(um, um, vm, vm)
    xh_x = 0.5 * (xm_l + xm_h)
    xh_y = 0.5 * (ym_l + ym_h)
    x_hat = np.stack([xh_x, xh_y, zm], axis=1)

    # Rigorous deviation dx = (x - xh_x) = (xm - xh_x) + du + dv, dy = (ym - xh_y) + c1*du + c2*dv
    ex_l, ex_h = iv.iv_sub(xm_l, xm_h, xh_x, xh_x)
    ey_l, ey_h = iv.iv_sub(ym_l, ym_h, xh_y, xh_y)

    # Project (dx, dy) onto orthonormal (e0, e1):
    # r0 = e0x*dx + e0y*dy = (e0x*ex + e0y*ey) + (e0x + e0y*c1)*du + (e0x + e0y*c2)*dv
    # r1 = e1x*dx + e1y*dy = (e1x*ex + e1y*ey) + (e1x + e1y*c1)*du + (e1x + e1y*c2)*dv  (note e1x + e1y*c2 ~ 0!!)
    def _proj(ax, ay):
        c_e_l, c_e_h = iv.iv_add(*iv.iv_mul(ax, ax, ex_l, ex_h), *iv.iv_mul(ay, ay, ey_l, ey_h))
        ku_l, ku_h = iv.iv_add(ax, ax, *iv.iv_mul(ay, ay, C1_LO, C1_HI))
        kv_l, kv_h = iv.iv_add(ax, ax, *iv.iv_mul(ay, ay, C2_LO, C2_HI))
        t1_l, t1_h = iv.iv_mul(ku_l, ku_h, du_l, du_h)
        t2_l, t2_h = iv.iv_mul(kv_l, kv_h, dv_l, dv_h)
        return iv.iv_add(c_e_l, c_e_h, *iv.iv_add(t1_l, t1_h, t2_l, t2_h))

    r0_l, r0_h = _proj(e0x, e0y)
    r1_l, r1_h = _proj(e1x, e1y)
    # Rigorous Neumann-series verification of Q0^{-1} - Q0^T
    QT0 = Q0.T[None, :, :]
    QTQ_l, QTQ_h = iv.iv_matmul_point_left_3(QT0, Q0[None, :, :], Q0[None, :, :])
    D_l, D_h = iv.iv_sub(QTQ_l, QTQ_h, np.eye(3)[None, :, :], np.eye(3)[None, :, :])
    abs_D = iv.iv_abs_max(D_l, D_h)
    eps_q = float(np.max(iv.up(iv.up(abs_D[:, :, 0] + abs_D[:, :, 1]) + abs_D[:, :, 2])))
    assert eps_q < 1e-13, f"uvz Q0 not orthonormal: eps_q={eps_q}"
    fac_q = iv.up(eps_q / iv.down(1.0 - eps_q))
    col_max_q = float(np.max(np.abs(Q0)))
    # Bound |(Q0^{-1} - Q0^T) dx| <= 2 * fac_q * col_max_q * (|r0| + |r1|)
    pad_scale = iv.up(3.0 * iv.up(fac_q * col_max_q))
    pad = iv.up(pad_scale * iv.up(iv.iv_abs_max(r0_l, r0_h) + iv.iv_abs_max(r1_l, r1_h) + 1e-15))
    r_lo = np.stack([iv.down(r0_l - pad), iv.down(r1_l - pad), dz_l], axis=1)
    r_hi = np.stack([iv.up(r0_h + pad), iv.up(r1_h + pad), dz_h], axis=1)
    return x_hat, Q, r_lo, r_hi


def _exit_wall_init_M0(Q):
    """Exact rigorous initial variational matrix M0 = [d/dz, d/dv] = [[0,1],[0,c2],[1,0]] in frame Q."""
    B = Q.shape[0]
    M_lo = np.zeros((B, 3, 2), dtype=np.float64)
    M_hi = np.zeros((B, 3, 2), dtype=np.float64)
    M_lo[:, 2, 0] = 1.0
    M_hi[:, 2, 0] = 1.0
    M_lo[:, 0, 1] = 1.0
    M_hi[:, 0, 1] = 1.0
    M_lo[:, 1, 1] = C2_LO
    M_hi[:, 1, 1] = C2_HI
    M_hat = 0.5 * (M_lo + M_hi)
    dMl, dMh = iv.iv_sub(M_lo, M_hi, M_hat, M_hat)
    QT = np.swapaxes(Q, 1, 2)
    QTQ_l, QTQ_h = iv.iv_matmul_point_left_3(QT, Q, Q)
    D_l, D_h = iv.iv_sub(QTQ_l, QTQ_h, np.eye(3)[None, :, :], np.eye(3)[None, :, :])
    abs_D = iv.iv_abs_max(D_l, D_h)
    eps_q = np.max(iv.up(iv.up(abs_D[:, :, 0] + abs_D[:, :, 1]) + abs_D[:, :, 2]), axis=1)
    assert np.all(eps_q < 1e-10)
    fac_q = iv.up(eps_q / iv.down(1.0 - eps_q))
    dq = iv.up(fac_q[:, None, None] * np.max(np.abs(QT), axis=1)[:, None, :])
    S_lo, S_hi = iv.iv_matmul_3(iv.down(QT - dq), iv.up(QT + dq), dMl, dMh)
    return M_hat, S_lo, S_hi


def exit_wall_to_sigma_rigorous(z_lo, z_hi, v_lo, v_hi, r_u=0.5, h_init=0.015625, order=10):
    """
    Rigorous Lohner-QR integration from the exit wall {u = +r_u, z in [z_lo, z_hi], v in [v_lo, v_hi]}
    up around the right wing back to Sigma = {z = 27} (dz/dt < 0).
    Returns certified (ok, x1_lo, x1_hi, y1_lo, y1_hi, tau_lo, tau_hi).
    """
    z_lo = np.asarray(z_lo, dtype=np.float64)
    z_hi = np.asarray(z_hi, dtype=np.float64)
    v_lo = np.asarray(v_lo, dtype=np.float64)
    v_hi = np.asarray(v_hi, dtype=np.float64)
    B = len(z_lo)
    u_arr = np.full(B, r_u, dtype=np.float64)
    x_hat, Q, r_lo, r_hi = uvz_box_to_lohner(u_arr, u_arr, v_lo, v_hi, z_lo, z_hi)

    # Rigorous initial variational matrix M0 = [d/dz, d/dv] with exact C2_LO..C2_HI enclosure
    M_hat, S_lo, S_hi = _exit_wall_init_M0(Q)

    clean = np.ones(B, dtype=bool)
    oldhi = np.full(B, 27.0)
    ok_out = np.zeros(B, dtype=bool)
    x1_lo = np.full(B, np.nan)
    x1_hi = np.full(B, np.nan)
    y1_lo = np.full(B, np.nan)
    y1_hi = np.full(B, np.nan)
    tau_lo = np.full(B, np.nan)
    tau_hi = np.full(B, np.nan)
    DR_lo = np.full((B, 2, 2), np.nan)
    DR_hi = np.full((B, 2, 2), np.nan)

    # Phase 0: below z = 27 (wait until z_lo > 27.0); Phase 1: above z = 27 (watch for downward crossing!)
    phase = np.zeros(B, dtype=np.int8)
    alive = np.ones(B, dtype=bool)
    t_lo = np.zeros(B, dtype=np.float64)
    t_hi = np.zeros(B, dtype=np.float64)
    h_cur = np.full(B, h_init, dtype=np.float64)

    for _step in range(200):
        active = np.where(alive & (~ok_out) & (t_hi < 2.0))[0]
        if len(active) == 0:
            break
        st = iv.lohner_step(
            x_hat[active],
            Q[active],
            r_lo[active],
            r_hi[active],
            h_cur[active],
            order=order,
            compute_var=True,
        )
        ok_s = st["ok"]
        if np.any(~ok_s):
            h_cur[active[~ok_s]] *= 0.5
            alive[active[~ok_s]] &= h_cur[active[~ok_s]] >= 1e-4
        if not np.any(ok_s):
            continue
        idx_g = active[ok_s]
        xh_n = st["x_hat"][ok_s]
        Q_n = st["Q"][ok_s]
        rl_n = st["r_lo"][ok_s]
        rh_n = st["r_hi"][ok_s]
        DP_lo = st["DPhi_lo"][ok_s]
        DP_hi = st["DPhi_hi"][ok_s]
        Qi_lo = st["Qinv_lo"][ok_s]
        Qi_hi = st["Qinv_hi"][ok_s]

        Xn_lo, Xn_hi = iv.lohner_hull(xh_n, Q_n, rl_n, rh_n)
        zn_lo, zn_hi = Xn_lo[:, 2], Xn_hi[:, 2]

        is_p1 = phase[idx_g] == 1
        crossed = is_p1 & (zn_hi < iv.Z_SEC)
        straddle = is_p1 & (zn_lo <= iv.Z_SEC) & (zn_hi >= iv.Z_SEC)

        for mask, mult in [(crossed, 1.0), (straddle, 2.0)]:
            if np.any(mask):
                ic = idx_g[mask]
                ht = np.minimum(h_cur[ic] * mult, 0.03125)
                res = iv._project_section_crossing(
                    x_hat[ic],
                    Q[ic],
                    r_lo[ic],
                    r_hi[ic],
                    M_hat[ic],
                    S_lo[ic],
                    S_hi[ic],
                    t_lo[ic],
                    t_hi[ic],
                    ht,
                    order=order,
                )
                ok_c = res["ok"]
                if np.any(ok_c):
                    ic_ok = ic[ok_c]
                    ok_out[ic_ok] = True
                    x1_lo[ic_ok] = res["x1_lo"][ok_c]
                    x1_hi[ic_ok] = res["x1_hi"][ok_c]
                    y1_lo[ic_ok] = res["y1_lo"][ok_c]
                    y1_hi[ic_ok] = res["y1_hi"][ok_c]
                    tau_lo[ic_ok] = res["tau_lo"][ok_c]
                    tau_hi[ic_ok] = res["tau_hi"][ok_c]
                    DR_lo[ic_ok] = res["DR_lo"][ok_c]
                    DR_hi[ic_ok] = res["DR_hi"][ok_c]
                ic_bad = ic[~ok_c]
                if len(ic_bad) > 0:
                    tw = res.get("too_wide", np.zeros(len(ic), dtype=bool))[~ok_c]
                    alive[ic_bad[tw]] = False
                    ir = ic_bad[~tw]
                    if len(ir) > 0:
                        h_cur[ir] *= 0.5
                        alive[ir] &= h_cur[ir] >= 1e-4

        adv = (~crossed) & (~straddle)
        if np.any(adv):
            ia = idx_g[adv]
            aa = st["Y_lo"][ok_s][adv]
            bb = st["Y_hi"][ok_s][adv]
            # Also safe when ending strictly above the section with
            # negative normal velocity throughout its level inside the box.
            clean[ia] &= no_return(aa, bb, oldhi[ia], False) | (
                (Xn_lo[adv, 2] > 27) & (iv_mul(aa[:, 0], bb[:, 0], aa[:, 1], bb[:, 1])[1] < 72.0)
            )
            oldhi[ia] = Xn_hi[adv, 2]
            Mh_n, Sl_n, Sh_n = iv.lohner_mat_update(
                M_hat[ia],
                Q[ia],
                S_lo[ia],
                S_hi[ia],
                DP_lo[adv],
                DP_hi[adv],
                Q_n[adv],
                Qi_lo[adv],
                Qi_hi[adv],
            )
            M_hat[ia] = Mh_n
            S_lo[ia] = Sl_n
            S_hi[ia] = Sh_n
            x_hat[ia] = xh_n[adv]
            Q[ia] = Q_n[adv]
            r_lo[ia] = rl_n[adv]
            r_hi[ia] = rh_n[adv]
            t_lo[ia], t_hi[ia] = iv.iv_add(t_lo[ia], t_hi[ia], h_cur[ia], h_cur[ia])
            phase[ia] = np.where((phase[ia] == 0) & (zn_lo[adv] > iv.Z_SEC), 1, phase[ia])

    ok_out &= clean
    return {
        "ok": ok_out,
        "x1_lo": x1_lo,
        "x1_hi": x1_hi,
        "y1_lo": y1_lo,
        "y1_hi": y1_hi,
        "tau_lo": tau_lo,
        "tau_hi": tau_hi,
        "DR_lo": DR_lo,
        "DR_hi": DR_hi,
    }


def exit_wall_to_sigma_c2(z_lo, z_hi, v_lo, v_hi, r_u=0.5, h_init=0.015625, order=8):
    """
    Rigorous C^2 Lohner-QR integration from exit wall {u = +r_u, z in [z_lo, z_hi], v in [v_lo, v_hi]}
    up around the right wing back to Sigma = {z = 27} (dz/dt < 0).
    Returns certified (ok, x1, y1, tau, DR, D2R) with columns (d/dz_w, d/dv_w) and pairs (zz, zv, vv).
    """
    z_lo = np.asarray(z_lo, dtype=np.float64)
    z_hi = np.asarray(z_hi, dtype=np.float64)
    v_lo = np.asarray(v_lo, dtype=np.float64)
    v_hi = np.asarray(v_hi, dtype=np.float64)
    B = len(z_lo)
    u_arr = np.full(B, r_u, dtype=np.float64)
    x_hat, Q, r_lo, r_hi = uvz_box_to_lohner(u_arr, u_arr, v_lo, v_hi, z_lo, z_hi)
    M_hat, S_lo, S_hi = _exit_wall_init_M0(Q)
    H_hat = np.zeros((B, 3, 3), dtype=np.float64)
    T_lo = np.zeros((B, 3, 3), dtype=np.float64)
    T_hi = np.zeros((B, 3, 3), dtype=np.float64)

    g1 = np.full((B, 2), np.nan)
    g2 = g1.copy()
    clean = np.ones(B, dtype=bool)
    oldhi = np.full(B, 27.0)
    ok_out = np.zeros(B, dtype=bool)
    x1_lo = np.full(B, np.nan)
    x1_hi = np.full(B, np.nan)
    y1_lo = np.full(B, np.nan)
    y1_hi = np.full(B, np.nan)
    tau_lo = np.full(B, np.nan)
    tau_hi = np.full(B, np.nan)
    DR_lo = np.full((B, 2, 2), np.nan)
    DR_hi = np.full((B, 2, 2), np.nan)
    D2R_lo = np.full((B, 2, 3), np.nan)
    D2R_hi = np.full((B, 2, 3), np.nan)

    phase = np.zeros(B, dtype=np.int8)
    alive = np.ones(B, dtype=bool)
    t_lo = np.zeros(B, dtype=np.float64)
    t_hi = np.zeros(B, dtype=np.float64)
    h_cur = np.full(B, h_init, dtype=np.float64)

    for _step in range(220):
        active = np.where(alive & (~ok_out) & (t_hi < 2.0))[0]
        if len(active) == 0:
            break
        st = iv2.lohner_step_c2(
            x_hat[active],
            Q[active],
            r_lo[active],
            r_hi[active],
            M_hat[active],
            S_lo[active],
            S_hi[active],
            H_hat[active],
            T_lo[active],
            T_hi[active],
            h_cur[active],
            order=order,
        )
        ok_s = st["ok"]
        if np.any(~ok_s):
            h_cur[active[~ok_s]] *= 0.5
            alive[active[~ok_s]] &= h_cur[active[~ok_s]] >= 1e-4
        if not np.any(ok_s):
            continue
        idx_g = active[ok_s]
        xh_n = st["x_hat"][ok_s]
        Q_n = st["Q"][ok_s]
        rl_n = st["r_lo"][ok_s]
        rh_n = st["r_hi"][ok_s]
        Mh_n = st["M_hat"][ok_s]
        Sl_n = st["S_lo"][ok_s]
        Sh_n = st["S_hi"][ok_s]
        Hh_n = st["H_hat"][ok_s]
        Tl_n = st["T_lo"][ok_s]
        Th_n = st["T_hi"][ok_s]

        Xn_lo, Xn_hi = iv.lohner_hull(xh_n, Q_n, rl_n, rh_n)
        zn_lo, zn_hi = Xn_lo[:, 2], Xn_hi[:, 2]

        is_p1 = phase[idx_g] == 1
        crossed = is_p1 & (zn_hi < iv.Z_SEC)
        straddle = is_p1 & (zn_lo <= iv.Z_SEC) & (zn_hi >= iv.Z_SEC)

        for mask, mult in [(crossed, 1.0), (straddle, 2.0)]:
            if np.any(mask):
                ic = idx_g[mask]
                ht = np.minimum(h_cur[ic] * mult, 0.03125)
                res = iv2._project_section_crossing_c2(
                    x_hat[ic],
                    Q[ic],
                    r_lo[ic],
                    r_hi[ic],
                    M_hat[ic],
                    S_lo[ic],
                    S_hi[ic],
                    H_hat[ic],
                    T_lo[ic],
                    T_hi[ic],
                    t_lo[ic],
                    t_hi[ic],
                    ht,
                    order=order,
                    z_sec=iv.Z_SEC,
                )
                ok_c = res["ok"]
                if np.any(ok_c):
                    ic_ok = ic[ok_c]
                    g1[ic_ok], g2[ic_ok] = res["gtau_lo"][ok_c], res["gtau_hi"][ok_c]
                    ok_out[ic_ok] = True
                    x1_lo[ic_ok] = res["x1_lo"][ok_c]
                    x1_hi[ic_ok] = res["x1_hi"][ok_c]
                    y1_lo[ic_ok] = res["y1_lo"][ok_c]
                    y1_hi[ic_ok] = res["y1_hi"][ok_c]
                    tau_lo[ic_ok] = res["tau_lo"][ok_c]
                    tau_hi[ic_ok] = res["tau_hi"][ok_c]
                    DR_lo[ic_ok] = res["DR_lo"][ok_c]
                    DR_hi[ic_ok] = res["DR_hi"][ok_c]
                    D2R_lo[ic_ok] = res["D2R_lo"][ok_c]
                    D2R_hi[ic_ok] = res["D2R_hi"][ok_c]
                ic_bad = ic[~ok_c]
                if len(ic_bad) > 0:
                    tw = res.get("too_wide", np.zeros(len(ic), dtype=bool))[~ok_c]
                    alive[ic_bad[tw]] = False
                    ir = ic_bad[~tw]
                    if len(ir) > 0:
                        h_cur[ir] *= 0.5
                        alive[ir] &= h_cur[ir] >= 1e-4

        adv = (~crossed) & (~straddle)
        if np.any(adv):
            ia_pre = idx_g[adv]
            Y_adv_lo = st["Y_lo"][ok_s][adv, 2]
            bad_p1 = (phase[ia_pre] == 1) & (Y_adv_lo <= iv.Z_SEC)
            if np.any(bad_p1):
                ib = ia_pre[bad_p1]
                h_cur[ib] *= 0.5
                alive[ib] &= h_cur[ib] >= 1e-4
                adv = adv.copy()
                adv[np.where(adv)[0][bad_p1]] = False
        if np.any(adv):
            ia = idx_g[adv]
            aa = st["Y_lo"][ok_s][adv]
            bb = st["Y_hi"][ok_s][adv]
            clean[ia] &= no_return(aa, bb, oldhi[ia], False)
            oldhi[ia] = Xn_hi[adv, 2]
            x_hat[ia] = xh_n[adv]
            Q[ia] = Q_n[adv]
            r_lo[ia] = rl_n[adv]
            r_hi[ia] = rh_n[adv]
            M_hat[ia] = Mh_n[adv]
            S_lo[ia] = Sl_n[adv]
            S_hi[ia] = Sh_n[adv]
            H_hat[ia] = Hh_n[adv]
            T_lo[ia] = Tl_n[adv]
            T_hi[ia] = Th_n[adv]
            t_lo[ia], t_hi[ia] = iv.iv_add(t_lo[ia], t_hi[ia], h_cur[ia], h_cur[ia])
            phase[ia] = np.where((phase[ia] == 0) & (zn_lo[adv] > iv.Z_SEC), 1, phase[ia])

    # MVT tightening of DR_out on exit wall: DR(z, v) in DR(zm, vm) + D2R(Z, V) . (z - zm, v - vm)
    # (Collapses L3 wrapping by ~25x with negligible cost!)
    if np.any(ok_out):
        io = np.where(ok_out)[0]
        zm = 0.5 * (z_lo[io] + z_hi[io])
        vm = 0.5 * (v_lo[io] + v_hi[io])
        rc_w = exit_wall_to_sigma_rigorous(zm, zm, vm, vm, r_u=r_u, h_init=h_init, order=order)
        ok_c = rc_w["ok"]
        if np.any(ok_c):
            im = io[ok_c]
            dz_l, dz_h = iv.iv_sub(z_lo[im], z_hi[im], zm[ok_c], zm[ok_c])
            dv_l, dv_h = iv.iv_sub(v_lo[im], v_hi[im], vm[ok_c], vm[ok_c])
            DRc_l = rc_w["DR_lo"][ok_c]
            DRc_h = rc_w["DR_hi"][ok_c]
            D2l = D2R_lo[im]
            D2h = D2R_hi[im]
            pmap = ((0, 1), (1, 2))
            DRm_l = np.empty_like(DRc_l)
            DRm_h = np.empty_like(DRc_h)
            for i in range(2):
                for c in range(2):
                    tz_l, tz_h = iv.iv_mul(D2l[:, i, pmap[c][0]], D2h[:, i, pmap[c][0]], dz_l, dz_h)
                    tv_l, tv_h = iv.iv_mul(D2l[:, i, pmap[c][1]], D2h[:, i, pmap[c][1]], dv_l, dv_h)
                    DRm_l[:, i, c], DRm_h[:, i, c] = iv.iv_add(
                        DRc_l[:, i, c], DRc_h[:, i, c], *iv.iv_add(tz_l, tz_h, tv_l, tv_h)
                    )
            nl, nh = iv.iv_intersect(DR_lo[im], DR_hi[im], DRm_l, DRm_h)
            valid = np.all(nl <= nh, axis=(1, 2))
            im_v = im[valid]
            DR_lo[im_v] = nl[valid]
            DR_hi[im_v] = nh[valid]

    ok_out &= clean
    return {
        "ok": ok_out,
        "g1": g1,
        "g2": g2,
        "x1_lo": x1_lo,
        "x1_hi": x1_hi,
        "y1_lo": y1_lo,
        "y1_hi": y1_hi,
        "tau_lo": tau_lo,
        "tau_hi": tau_hi,
        "DR_lo": DR_lo,
        "DR_hi": DR_hi,
        "D2R_lo": D2R_lo,
        "D2R_hi": D2R_hi,
    }


def sigma_to_lid_c2(init_lohner, r_z=5.0, h_init=0.015625, order=8, init_M0=None):
    """
    Rigorous C^2 Lohner-QR integration from Sigma = {z = 27} downward to lid {z = r_z}.
    Returns certified u, v, tin, Du, Dv, D2u, D2v (in coordinates of init_M0, or (x0, y0) if None).
    """
    x_hat, Q, r_lo, r_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_lohner]
    B = x_hat.shape[0]
    if init_M0 is not None:
        M_hat, S_lo, S_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_M0]
    else:
        M_hat = np.zeros((B, 3, 2), dtype=np.float64)
        M_hat[:, 0, 0] = 1.0
        M_hat[:, 1, 1] = 1.0
        S_lo = np.zeros((B, 3, 2), dtype=np.float64)
        S_hi = np.zeros((B, 3, 2), dtype=np.float64)
    H_hat = np.zeros((B, 3, 3), dtype=np.float64)
    T_lo = np.zeros((B, 3, 3), dtype=np.float64)
    T_hi = np.zeros((B, 3, 3), dtype=np.float64)

    clean = np.ones(B, dtype=bool)
    oldhi = np.full(B, 27.0)
    ok_out = np.zeros(B, dtype=bool)
    u_lo = np.full(B, np.nan)
    u_hi = np.full(B, np.nan)
    v_lo = np.full(B, np.nan)
    v_hi = np.full(B, np.nan)
    tin_lo = np.full(B, np.nan)
    tin_hi = np.full(B, np.nan)
    Du_lo = np.full((B, 2), np.nan)
    Du_hi = np.full((B, 2), np.nan)
    Dv_lo = np.full((B, 2), np.nan)
    Dv_hi = np.full((B, 2), np.nan)
    D2u_lo = np.full((B, 3), np.nan)
    D2u_hi = np.full((B, 3), np.nan)
    D2v_lo = np.full((B, 3), np.nan)
    D2v_hi = np.full((B, 3), np.nan)

    alive = np.ones(B, dtype=bool)
    t_lo = np.zeros(B, dtype=np.float64)
    t_hi = np.zeros(B, dtype=np.float64)
    h_cur = np.full(B, h_init, dtype=np.float64)

    for _step in range(150):
        active = np.where(alive & (~ok_out) & (t_hi < 1.5))[0]
        if len(active) == 0:
            break
        st = iv2.lohner_step_c2(
            x_hat[active],
            Q[active],
            r_lo[active],
            r_hi[active],
            M_hat[active],
            S_lo[active],
            S_hi[active],
            H_hat[active],
            T_lo[active],
            T_hi[active],
            h_cur[active],
            order=order,
        )
        ok_s = st["ok"]
        if np.any(~ok_s):
            h_cur[active[~ok_s]] *= 0.5
            alive[active[~ok_s]] &= h_cur[active[~ok_s]] >= 1e-4
        if not np.any(ok_s):
            continue
        idx_g = active[ok_s]
        xh_n = st["x_hat"][ok_s]
        Q_n = st["Q"][ok_s]
        rl_n = st["r_lo"][ok_s]
        rh_n = st["r_hi"][ok_s]
        Mh_n = st["M_hat"][ok_s]
        Sl_n = st["S_lo"][ok_s]
        Sh_n = st["S_hi"][ok_s]
        Hh_n = st["H_hat"][ok_s]
        Tl_n = st["T_lo"][ok_s]
        Th_n = st["T_hi"][ok_s]
        Xn_lo, Xn_hi = iv.lohner_hull(xh_n, Q_n, rl_n, rh_n)
        zn_lo, zn_hi = Xn_lo[:, 2], Xn_hi[:, 2]

        crossed = zn_hi < r_z
        straddle = (zn_lo <= r_z) & (zn_hi >= r_z)
        for mask, mult in [(crossed, 1.0), (straddle, 2.0)]:
            if np.any(mask):
                ic = idx_g[mask]
                ht = np.minimum(h_cur[ic] * mult, 0.03125)
                res = iv2._project_section_crossing_c2(
                    x_hat[ic],
                    Q[ic],
                    r_lo[ic],
                    r_hi[ic],
                    M_hat[ic],
                    S_lo[ic],
                    S_hi[ic],
                    H_hat[ic],
                    T_lo[ic],
                    T_hi[ic],
                    t_lo[ic],
                    t_hi[ic],
                    ht,
                    order=order,
                    z_sec=r_z,
                )
                ok_c = res["ok"]
                if np.any(ok_c):
                    ul, uh, vl, vh = xy_to_uv_iv(
                        res["x1_lo"][ok_c], res["x1_hi"][ok_c], res["y1_lo"][ok_c], res["y1_hi"][ok_c]
                    )
                    dul, duh = iv.iv_add(
                        *iv.iv_mul(AUX_LO, AUX_HI, res["DR_lo"][ok_c, 0, :], res["DR_hi"][ok_c, 0, :]),
                        *iv.iv_mul(AUY_LO, AUY_HI, res["DR_lo"][ok_c, 1, :], res["DR_hi"][ok_c, 1, :]),
                    )
                    dvl, dvh = iv.iv_add(
                        *iv.iv_mul(AVX_LO, AVX_HI, res["DR_lo"][ok_c, 0, :], res["DR_hi"][ok_c, 0, :]),
                        *iv.iv_mul(AVY_LO, AVY_HI, res["DR_lo"][ok_c, 1, :], res["DR_hi"][ok_c, 1, :]),
                    )
                    d2ul, d2uh = iv.iv_add(
                        *iv.iv_mul(AUX_LO, AUX_HI, res["D2R_lo"][ok_c, 0, :], res["D2R_hi"][ok_c, 0, :]),
                        *iv.iv_mul(AUY_LO, AUY_HI, res["D2R_lo"][ok_c, 1, :], res["D2R_hi"][ok_c, 1, :]),
                    )
                    d2vl, d2vh = iv.iv_add(
                        *iv.iv_mul(AVX_LO, AVX_HI, res["D2R_lo"][ok_c, 0, :], res["D2R_hi"][ok_c, 0, :]),
                        *iv.iv_mul(AVY_LO, AVY_HI, res["D2R_lo"][ok_c, 1, :], res["D2R_hi"][ok_c, 1, :]),
                    )
                    ic_ok = ic[ok_c]
                    ok_out[ic_ok] = True
                    u_lo[ic_ok] = ul
                    u_hi[ic_ok] = uh
                    v_lo[ic_ok] = vl
                    v_hi[ic_ok] = vh
                    tin_lo[ic_ok] = res["tau_lo"][ok_c]
                    tin_hi[ic_ok] = res["tau_hi"][ok_c]
                    Du_lo[ic_ok] = dul
                    Du_hi[ic_ok] = duh
                    Dv_lo[ic_ok] = dvl
                    Dv_hi[ic_ok] = dvh
                    D2u_lo[ic_ok] = d2ul
                    D2u_hi[ic_ok] = d2uh
                    D2v_lo[ic_ok] = d2vl
                    D2v_hi[ic_ok] = d2vh
                ic_bad = ic[~ok_c]
                if len(ic_bad) > 0:
                    h_cur[ic_bad] *= 0.5
                    alive[ic_bad] &= h_cur[ic_bad] >= 1e-4

        adv = (~crossed) & (~straddle)
        if np.any(adv):
            ia = idx_g[adv]
            aa = st["Y_lo"][ok_s][adv]
            bb = st["Y_hi"][ok_s][adv]
            clean[ia] &= no_return(aa, bb, oldhi[ia], True)
            oldhi[ia] = Xn_hi[adv, 2]
            x_hat[ia] = xh_n[adv]
            Q[ia] = Q_n[adv]
            r_lo[ia] = rl_n[adv]
            r_hi[ia] = rh_n[adv]
            M_hat[ia] = Mh_n[adv]
            S_lo[ia] = Sl_n[adv]
            S_hi[ia] = Sh_n[adv]
            H_hat[ia] = Hh_n[adv]
            T_lo[ia] = Tl_n[adv]
            T_hi[ia] = Th_n[adv]
            t_lo[ia], t_hi[ia] = iv.iv_add(t_lo[ia], t_hi[ia], h_cur[ia], h_cur[ia])

    ok_out &= clean
    return {
        "ok": ok_out,
        "u_lo": u_lo,
        "u_hi": u_hi,
        "v_lo": v_lo,
        "v_hi": v_hi,
        "tin_lo": tin_lo,
        "tin_hi": tin_hi,
        "Du_lo": Du_lo,
        "Du_hi": Du_hi,
        "Dv_lo": Dv_lo,
        "Dv_hi": Dv_hi,
        "D2u_lo": D2u_lo,
        "D2u_hi": D2u_hi,
        "D2v_lo": D2v_lo,
        "D2v_hi": D2v_hi,
    }


def _rk4_estimate_gtau_wall(x0, y0, u_target=0.5, dt=0.005, max_t=2.5):
    """
    Fast non-rigorous float64 RK4 variational estimate of grad(t_wall)(x0, y0) from Sigma={z=27}
    to exit wall {u = u_target}. Used ONLY to pick the constant flow-direction pre-subtraction
    vector c = (c0, c1) per box Soundness of sigma_to_wall_c2 holds for ANY constant c in R^2.
    """
    x0 = np.asarray(x0, dtype=np.float64)
    y0 = np.asarray(y0, dtype=np.float64)
    B = len(x0)
    sgn = 1.0 if u_target > 0.0 else -1.0
    x = x0.copy()
    y = y0.copy()
    z = np.full(B, iv.Z_SEC, dtype=np.float64)
    m0 = np.zeros((B, 3), dtype=np.float64)
    m0[:, 0] = 1.0
    m1 = np.zeros((B, 3), dtype=np.float64)
    m1[:, 1] = 1.0
    beta = 8.0 / 3.0
    aux = 0.5 * (AUX_LO + AUX_HI)
    auy = 0.5 * (AUY_LO + AUY_HI)
    done = np.zeros(B, dtype=bool)
    phase = np.zeros(B, dtype=np.int8)
    c_out = np.zeros((B, 2), dtype=np.float64)

    def rhs(xx, yy, zz, u0, u1):
        fx = 10.0 * (yy - xx)
        fy = 28.0 * xx - yy - xx * zz
        fz = xx * yy - beta * zz

        def df(u):
            return np.stack(
                [
                    10.0 * (u[:, 1] - u[:, 0]),
                    (28.0 - zz) * u[:, 0] - u[:, 1] - xx * u[:, 2],
                    yy * u[:, 0] + xx * u[:, 1] - beta * u[:, 2],
                ],
                axis=1,
            )

        return fx, fy, fz, df(u0), df(u1)

    for _ in range(int(max_t / dt)):
        act = ~done
        if not np.any(act):
            break
        xa, ya, za = x[act], y[act], z[act]
        u0a, u1a = m0[act], m1[act]
        k1x, k1y, k1z, k10, k11 = rhs(xa, ya, za, u0a, u1a)
        k2x, k2y, k2z, k20, k21 = rhs(
            xa + 0.5 * dt * k1x,
            ya + 0.5 * dt * k1y,
            za + 0.5 * dt * k1z,
            u0a + 0.5 * dt * k10,
            u1a + 0.5 * dt * k11,
        )
        k3x, k3y, k3z, k30, k31 = rhs(
            xa + 0.5 * dt * k2x,
            ya + 0.5 * dt * k2y,
            za + 0.5 * dt * k2z,
            u0a + 0.5 * dt * k20,
            u1a + 0.5 * dt * k21,
        )
        k4x, k4y, k4z, k40, k41 = rhs(
            xa + dt * k3x, ya + dt * k3y, za + dt * k3z, u0a + dt * k30, u1a + dt * k31
        )
        xn = xa + (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
        yn = ya + (dt / 6.0) * (k1y + 2 * k2y + 2 * k3y + k4y)
        zn = za + (dt / 6.0) * (k1z + 2 * k2z + 2 * k3z + k4z)
        u0n = u0a + (dt / 6.0) * (k10 + 2 * k20 + 2 * k30 + k40)
        u1n = u1a + (dt / 6.0) * (k11 + 2 * k21 + 2 * k31 + k41)
        ua = aux * xa + auy * ya
        un = aux * xn + auy * yn
        idx = np.where(act)[0]
        cr = (phase[idx] == 1) & ((un > u_target) if sgn > 0.0 else (un < u_target))
        if np.any(cr):
            ic = idx[cr]
            fr = np.clip(
                (u_target - ua[cr]) / np.where(np.abs(un[cr] - ua[cr]) > 1e-15, un[cr] - ua[cr], 1.0),
                0.0,
                1.0,
            )
            xe = xa[cr] + fr * (xn[cr] - xa[cr])
            ye = ya[cr] + fr * (yn[cr] - ya[cr])
            ze = za[cr] + fr * (zn[cr] - za[cr])
            fx = 10.0 * (ye - xe)
            fy = 28.0 * xe - ye - xe * ze
            fu = aux * fx + auy * fy
            m0e = u0a[cr] + fr[:, None] * (u0n[cr] - u0a[cr])
            m1e = u1a[cr] + fr[:, None] * (u1n[cr] - u1a[cr])
            m0u = aux * m0e[:, 0] + auy * m0e[:, 1]
            m1u = aux * m1e[:, 0] + auy * m1e[:, 1]
            ok_fu = np.abs(fu) > 1e-3
            c_out[ic[ok_fu], 0] = np.clip(-m0u[ok_fu] / fu[ok_fu], -2000.0, 2000.0)
            c_out[ic[ok_fu], 1] = np.clip(-m1u[ok_fu] / fu[ok_fu], -2000.0, 2000.0)
            done[ic] = True
        st = ~cr
        ia = idx[st]
        x[ia] = xn[st]
        y[ia] = yn[st]
        z[ia] = zn[st]
        m0[ia] = u0n[st]
        m1[ia] = u1n[st]
        in_c = (zn[st] < 15.0) & ((un[st] < u_target) if sgn > 0.0 else (un[st] > u_target))
        phase[ia] = np.where((phase[ia] == 0) & in_c, 1, phase[ia])
    return c_out


def sigma_to_wall_c2(
    init_lohner,
    u_target=0.5,
    h_init=0.015625,
    order=8,
    init_M0=None,
    basis_B0=None,
    flow_presub=False,
    mvt_m_tighten=False,
):
    """
    Rigorous C^2 Stage-I Lohner-QR integration from Sigma = {z = 27} to exit wall {u = u_target}.
    Returns certified (ok, z_lo, z_hi, v_lo, v_hi, t1_lo, t1_hi, Dzv_lo, Dzv_hi, D2zv_lo, D2zv_hi)
    where Dzv is (B, 2, 2) = d(z_w, v_w)/d(basis) and D2zv is (B, 2, 3) = D^2(z_w, v_w)/d(basis)^2.
    Supports optional tangent basis `basis_B0` (B, 2, 2), exact flow-direction pre-subtraction
    `flow_presub=True`, and step-by-step MVT tightening of M (`mvt_m_tighten=True`)
    """
    x_hat0, Q0, r0_lo, r0_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_lohner]
    x_hat = x_hat0.copy()
    Q = Q0.copy()
    r_lo = r0_lo.copy()
    r_hi = r0_hi.copy()
    B = x_hat.shape[0]
    sgn = 1.0 if u_target > 0.0 else -1.0
    alive = np.ones(B, dtype=bool)

    if basis_B0 is not None:
        B0 = np.asarray(basis_B0, dtype=np.float64)
        b00, b01, b10, b11 = B0[:, 0, 0], B0[:, 0, 1], B0[:, 1, 0], B0[:, 1, 1]
        det_l, det_h = iv.iv_sub(*iv.iv_mul(b00, b00, b11, b11), *iv.iv_mul(b01, b01, b10, b10))
        ok_b0 = (det_l > 0.0) | (det_h < 0.0)
        alive = alive & ok_b0
        dl_s = np.where(ok_b0, det_l, 1.0)
        dh_s = np.where(ok_b0, det_h, 1.0)
        i00_l, i00_h = iv.iv_div(b11, b11, dl_s, dh_s)
        i01_l, i01_h = iv.iv_div(-b01, -b01, dl_s, dh_s)
        i10_l, i10_h = iv.iv_div(-b10, -b10, dl_s, dh_s)
        i11_l, i11_h = iv.iv_div(b00, b00, dl_s, dh_s)
        Cxi_lo = np.empty((B, 2, 2), dtype=np.float64)
        Cxi_hi = np.empty((B, 2, 2), dtype=np.float64)
        for j in range(2):
            qx = Q0[:, 0, j]
            qy = Q0[:, 1, j]
            Cxi_lo[:, 0, j], Cxi_hi[:, 0, j] = iv.iv_add(
                *iv.iv_mul(i00_l, i00_h, qx, qx), *iv.iv_mul(i01_l, i01_h, qy, qy)
            )
            Cxi_lo[:, 1, j], Cxi_hi[:, 1, j] = iv.iv_add(
                *iv.iv_mul(i10_l, i10_h, qx, qx), *iv.iv_mul(i11_l, i11_h, qy, qy)
            )
    else:
        B0 = np.broadcast_to(np.eye(2, dtype=np.float64)[None, :, :], (B, 2, 2)).copy()
        Cxi_lo = Q0[:, :2, :2].copy()
        Cxi_hi = Q0[:, :2, :2].copy()

    has_width = np.any((r0_hi[:, :2] - r0_lo[:, :2]) > 0.0, axis=1)
    can_mvt_m = (
        mvt_m_tighten
        and (init_M0 is None)
        and np.any(has_width)
        and bool(
            np.all((r0_lo[:, :2] <= 0.0) & (r0_hi[:, :2] >= 0.0))
            and np.all((r0_lo[:, 2] == 0.0) & (r0_hi[:, 2] == 0.0))
        )
    )

    if flow_presub and init_M0 is None:
        X0_lo, X0_hi = iv.lohner_hull(x_hat0, Q0, np.minimum(r0_lo, 0.0), np.maximum(r0_hi, 0.0))
        F0_lo, F0_hi = iv.lorenz_F_iv(X0_lo, X0_hi)
        c_xy = _rk4_estimate_gtau_wall(x_hat0[:, 0], x_hat0[:, 1], u_target=u_target, dt=0.005, max_t=2.5)
        c_ps = np.stack(
            [
                c_xy[:, 0] * B0[:, 0, 0] + c_xy[:, 1] * B0[:, 1, 0],
                c_xy[:, 0] * B0[:, 0, 1] + c_xy[:, 1] * B0[:, 1, 1],
            ],
            axis=1,
        )
        QT = np.swapaxes(Q0, 1, 2)
        QTQ_lo, QTQ_hi = iv.iv_matmul_point_left_3(QT, Q0, Q0)
        eye3 = np.eye(3, dtype=np.float64)[None, :, :]
        D_lo, D_hi = iv.iv_sub(QTQ_lo, QTQ_hi, eye3, eye3)
        abs_D = iv.iv_abs_max(D_lo, D_hi)
        eps_q = np.max(iv.up(iv.up(abs_D[:, :, 0] + abs_D[:, :, 1]) + abs_D[:, :, 2]), axis=1)
        ok_q0 = np.isfinite(eps_q) & (eps_q < 0.01)
        fac_q = iv.up(np.where(ok_q0, eps_q, np.nan) / iv.down(1.0 - np.where(ok_q0, eps_q, 0.0)))
        col_max_QT = np.max(np.abs(QT), axis=1)
        dq = iv.up(fac_q[:, None, None] * col_max_QT[:, None, :])
        Qi0_lo = iv.down(QT - dq)
        Qi0_hi = iv.up(QT + dq)
        alive = alive & ok_q0
        M0_lo = np.zeros((B, 3, 2), dtype=np.float64)
        M0_hi = np.zeros((B, 3, 2), dtype=np.float64)
        M0_lo[:, :2, :] = B0
        M0_hi[:, :2, :] = B0
        for a in range(2):
            ca = c_ps[:, a : a + 1]
            tl, th = iv.iv_mul(ca, ca, F0_lo, F0_hi)
            M0_lo[:, :, a], M0_hi[:, :, a] = iv.iv_add(M0_lo[:, :, a], M0_hi[:, :, a], tl, th)
        M_hat = 0.5 * (M0_lo + M0_hi)
        dMl, dMh = iv.iv_sub(M0_lo, M0_hi, M_hat, M_hat)
        S_lo, S_hi = iv.iv_matmul_3(Qi0_lo, Qi0_hi, dMl, dMh)

        DF0_lo, DF0_hi = iv.lorenz_DF_iv(X0_lo, X0_hi)
        DFb_lo = np.empty((B, 3, 2), dtype=np.float64)
        DFb_hi = np.empty((B, 3, 2), dtype=np.float64)
        for a in range(2):
            bx = B0[:, 0:1, a]
            by = B0[:, 1:2, a]
            DFb_lo[:, :, a], DFb_hi[:, :, a] = iv.iv_add(
                *iv.iv_mul(bx, bx, DF0_lo[:, :, 0], DF0_hi[:, :, 0]),
                *iv.iv_mul(by, by, DF0_lo[:, :, 1], DF0_hi[:, :, 1]),
            )
        DFF_lo, DFF_hi = iv.iv_matmul_3(DF0_lo, DF0_hi, F0_lo[:, :, None], F0_hi[:, :, None])
        DFF_lo = DFF_lo[:, :, 0]
        DFF_hi = DFF_hi[:, :, 0]
        H0_lo = np.zeros((B, 3, 3), dtype=np.float64)
        H0_hi = np.zeros((B, 3, 3), dtype=np.float64)
        for k, (a, b) in enumerate(((0, 0), (0, 1), (1, 1))):
            ca = c_ps[:, a : a + 1]
            cb = c_ps[:, b : b + 1]
            cab_l, cab_h = iv.iv_mul(ca, ca, cb, cb)
            t1l, t1h = iv.iv_mul(cb, cb, DFb_lo[:, :, a], DFb_hi[:, :, a])
            t2l, t2h = iv.iv_mul(ca, ca, DFb_lo[:, :, b], DFb_hi[:, :, b])
            t3l, t3h = iv.iv_mul(cab_l, cab_h, DFF_lo, DFF_hi)
            s12l, s12h = iv.iv_add(t1l, t1h, t2l, t2h)
            H0_lo[:, :, k], H0_hi[:, :, k] = iv.iv_add(s12l, s12h, t3l, t3h)
        H_hat = 0.5 * (H0_lo + H0_hi)
        dHl, dHh = iv.iv_sub(H0_lo, H0_hi, H_hat, H_hat)
        T_lo, T_hi = iv.iv_matmul_3(Qi0_lo, Qi0_hi, dHl, dHh)
    elif init_M0 is not None:
        c_ps = np.zeros((B, 2), dtype=np.float64)
        M_hat, S_lo, S_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_M0]
        H_hat = np.zeros((B, 3, 3), dtype=np.float64)
        T_lo = np.zeros((B, 3, 3), dtype=np.float64)
        T_hi = np.zeros((B, 3, 3), dtype=np.float64)
    else:
        c_ps = np.zeros((B, 2), dtype=np.float64)
        M_hat = np.zeros((B, 3, 2), dtype=np.float64)
        M_hat[:, :2, :] = B0
        S_lo = np.zeros((B, 3, 2), dtype=np.float64)
        S_hi = np.zeros((B, 3, 2), dtype=np.float64)
        H_hat = np.zeros((B, 3, 3), dtype=np.float64)
        T_lo = np.zeros((B, 3, 3), dtype=np.float64)
        T_hi = np.zeros((B, 3, 3), dtype=np.float64)

    if can_mvt_m:
        xc_hat = x_hat0.copy()
        Qc = np.broadcast_to(np.eye(3, dtype=np.float64)[None, :, :], (B, 3, 3)).copy()
        rc_lo = np.zeros((B, 3), dtype=np.float64)
        rc_hi = np.zeros((B, 3), dtype=np.float64)
        Fc0_lo, Fc0_hi = iv.lorenz_F_iv(x_hat0, x_hat0)
        Mc0_lo = np.zeros((B, 3, 2), dtype=np.float64)
        Mc0_hi = np.zeros((B, 3, 2), dtype=np.float64)
        Mc0_lo[:, :2, :] = B0
        Mc0_hi[:, :2, :] = B0
        if flow_presub:
            for a in range(2):
                ca = c_ps[:, a : a + 1]
                tl, th = iv.iv_mul(ca, ca, Fc0_lo, Fc0_hi)
                Mc0_lo[:, :, a], Mc0_hi[:, :, a] = iv.iv_add(Mc0_lo[:, :, a], Mc0_hi[:, :, a], tl, th)
        Mc_hat = 0.5 * (Mc0_lo + Mc0_hi)
        Sc_lo, Sc_hi = iv.iv_sub(Mc0_lo, Mc0_hi, Mc_hat, Mc_hat)

    g1 = np.full((B, 2), np.nan)
    g2 = g1.copy()
    clean = np.ones(B, dtype=bool)
    oldhi = np.full(B, 27.0)
    ok_out = np.zeros(B, dtype=bool)
    zw_lo = np.full(B, np.nan)
    zw_hi = np.full(B, np.nan)
    vw_lo = np.full(B, np.nan)
    vw_hi = np.full(B, np.nan)
    t1_lo = np.full(B, np.nan)
    t1_hi = np.full(B, np.nan)
    Dzv_lo = np.full((B, 2, 2), np.nan)
    Dzv_hi = np.full((B, 2, 2), np.nan)
    D2zv_lo = np.full((B, 2, 3), np.nan)
    D2zv_hi = np.full((B, 2, 3), np.nan)

    phase = np.zeros(B, dtype=np.int8)
    t_lo = np.zeros(B, dtype=np.float64)
    t_hi = np.zeros(B, dtype=np.float64)
    h_cur = np.full(B, h_init, dtype=np.float64)
    a_idx = np.array(iv2._PAIR_A, dtype=np.int32)
    b_idx = np.array(iv2._PAIR_B, dtype=np.int32)
    _pair_map = ((0, 1), (1, 2))

    def _d3(al, ah, bl, bh):
        pl, ph = iv.iv_mul(al, ah, bl, bh)
        s01l, s01h = iv.iv_add(pl[:, 0], ph[:, 0], pl[:, 1], ph[:, 1])
        return iv.iv_add(s01l, s01h, pl[:, 2], ph[:, 2])

    def _mrd(al, ah, bl, bh):
        pl, ph = iv.iv_mul(al[:, :, None], ah[:, :, None], bl, bh)
        s01l, s01h = iv.iv_add(pl[:, 0, :], ph[:, 0, :], pl[:, 1, :], ph[:, 1, :])
        return iv.iv_add(s01l, s01h, pl[:, 2, :], ph[:, 2, :])

    for _step in range(250):
        active = np.where(alive & (~ok_out) & (t_hi < 2.5))[0]
        if len(active) == 0:
            break
        st = iv2.lohner_step_c2(
            x_hat[active],
            Q[active],
            r_lo[active],
            r_hi[active],
            M_hat[active],
            S_lo[active],
            S_hi[active],
            H_hat[active],
            T_lo[active],
            T_hi[active],
            h_cur[active],
            order=order,
        )
        ok_s = st["ok"].copy()
        if can_mvt_m:
            stc = iv.lohner_step(
                xc_hat[active],
                Qc[active],
                rc_lo[active],
                rc_hi[active],
                h_cur[active],
                order=order,
                compute_var=True,
            )
            ok_s = ok_s & stc["ok"]
        if np.any(~ok_s):
            h_cur[active[~ok_s]] *= 0.5
            alive[active[~ok_s]] &= h_cur[active[~ok_s]] >= 1e-4
        if not np.any(ok_s):
            continue
        idx_g = active[ok_s]
        xh_n = st["x_hat"][ok_s]
        Q_n = st["Q"][ok_s]
        Qinv_l_n = st["Qinv_lo"][ok_s]
        Qinv_h_n = st["Qinv_hi"][ok_s]
        rl_n = st["r_lo"][ok_s]
        rh_n = st["r_hi"][ok_s]
        Mh_n = st["M_hat"][ok_s]
        Sl_n = st["S_lo"][ok_s]
        Sh_n = st["S_hi"][ok_s]
        Hh_n = st["H_hat"][ok_s]
        Tl_n = st["T_lo"][ok_s]
        Th_n = st["T_hi"][ok_s]

        if can_mvt_m:
            xhc_n = stc["x_hat"][ok_s]
            Qc_n = stc["Q"][ok_s]
            rlc_n = stc["r_lo"][ok_s]
            rhc_n = stc["r_hi"][ok_s]
            Mhc_n, Slc_n, Shc_n = iv.lohner_mat_update(
                Mc_hat[idx_g],
                Qc[idx_g],
                Sc_lo[idx_g],
                Sc_hi[idx_g],
                stc["DPhi_lo"][ok_s],
                stc["DPhi_hi"][ok_s],
                Qc_n,
                stc["Qinv_lo"][ok_s],
                stc["Qinv_hi"][ok_s],
            )
            Mc_l, Mc_h = iv.lohner_mat_hull(Mhc_n, Qc_n, Slc_n, Shc_n)
            Xn_hul_l, Xn_hul_h = iv.lohner_hull(xh_n, Q_n, np.minimum(rl_n, 0.0), np.maximum(rh_n, 0.0))
            Ml_cur, Mh_cur = iv.lohner_mat_hull(Mh_n, Q_n, Sl_n, Sh_n)
            Hl_cur, Hh_cur = iv.lohner_mat_hull(Hh_n, Q_n, Tl_n, Th_n)
            DFl_n, DFh_n = iv.lorenz_DF_iv(Xn_hul_l, Xn_hul_h)
            DFMl_n, DFMh_n = iv.iv_matmul_3(DFl_n, DFh_n, Ml_cur, Mh_cur)
            Cxl = Cxi_lo[idx_g]
            Cxh = Cxi_hi[idx_g]
            r0lg = r0_lo[idx_g, :2]
            r0hg = r0_hi[idx_g, :2]
            c_g = c_ps[idx_g]
            Mm_l = np.empty_like(Ml_cur)
            Mm_h = np.empty_like(Mh_cur)
            for a in range(2):
                acc_l = Mc_l[:, :, a]
                acc_h = Mc_h[:, :, a]
                w0l, w0h = iv.iv_sub(
                    Hl_cur[:, :, _pair_map[a][0]],
                    Hh_cur[:, :, _pair_map[a][0]],
                    *iv.iv_mul(c_g[:, 0:1], c_g[:, 0:1], DFMl_n[:, :, a], DFMh_n[:, :, a]),
                )
                w1l, w1h = iv.iv_sub(
                    Hl_cur[:, :, _pair_map[a][1]],
                    Hh_cur[:, :, _pair_map[a][1]],
                    *iv.iv_mul(c_g[:, 1:2], c_g[:, 1:2], DFMl_n[:, :, a], DFMh_n[:, :, a]),
                )
                for j in range(2):
                    c0l = Cxl[:, 0, j : j + 1]
                    c0h = Cxh[:, 0, j : j + 1]
                    c1l = Cxl[:, 1, j : j + 1]
                    c1h = Cxh[:, 1, j : j + 1]
                    djl, djh = iv.iv_add(*iv.iv_mul(c0l, c0h, w0l, w0h), *iv.iv_mul(c1l, c1h, w1l, w1h))
                    acc_l, acc_h = iv.iv_add(
                        acc_l, acc_h, *iv.iv_mul(djl, djh, r0lg[:, j : j + 1], r0hg[:, j : j + 1])
                    )
                Mm_l[:, :, a] = acc_l
                Mm_h[:, :, a] = acc_h
            nl, nh = iv.iv_intersect(Ml_cur, Mh_cur, Mm_l, Mm_h)
            w_old = np.max(Mh_cur - Ml_cur, axis=(1, 2))
            w_new = np.max(nh - nl, axis=(1, 2))
            use_mvt = np.all(nl <= nh, axis=(1, 2)) & (w_new < 0.90 * w_old)
            if np.any(use_mvt):
                iu = np.where(use_mvt)[0]
                Mh_u = 0.5 * (nl[iu] + nh[iu])
                dM_ul, dM_uh = iv.iv_sub(nl[iu], nh[iu], Mh_u, Mh_u)
                Su_l, Su_h = iv.iv_matmul_3(Qinv_l_n[iu], Qinv_h_n[iu], dM_ul, dM_uh)
                Mh_n[iu] = Mh_u
                Sl_n[iu] = Su_l
                Sh_n[iu] = Su_h

        Xn_lo, Xn_hi = iv.lohner_hull(xh_n, Q_n, rl_n, rh_n)
        un_lo, un_hi, _, _ = xy_to_uv_iv(Xn_lo[:, 0], Xn_hi[:, 0], Xn_lo[:, 1], Xn_hi[:, 1])

        is_p1 = phase[idx_g] == 1
        if sgn > 0.0:
            crossed = is_p1 & (un_lo > u_target)
            straddle = is_p1 & (un_lo <= u_target) & (un_hi >= u_target)
        else:
            crossed = is_p1 & (un_hi < u_target)
            straddle = is_p1 & (un_lo <= u_target) & (un_hi >= u_target)

        for mask, mult in [(crossed, 1.0), (straddle, 2.0)]:
            if np.any(mask):
                ic = idx_g[mask]
                ht = np.minimum(h_cur[ic] * mult, 0.03125)
                st_br = iv.lohner_step(
                    x_hat[ic], Q[ic], r_lo[ic], r_hi[ic], ht, order=order, compute_var=False
                )
                ok_c = st_br["ok"].copy()
                if np.any(ok_c):
                    Xp_l, Xp_h = iv.lohner_hull(x_hat[ic], Q[ic], r_lo[ic], r_hi[ic])
                    Xq_l, Xq_h = iv.lohner_hull(st_br["x_hat"], st_br["Q"], st_br["r_lo"], st_br["r_hi"])
                    up_l, up_h, _, _ = xy_to_uv_iv(Xp_l[:, 0], Xp_h[:, 0], Xp_l[:, 1], Xp_h[:, 1])
                    uq_l, uq_h, _, _ = xy_to_uv_iv(Xq_l[:, 0], Xq_h[:, 0], Xq_l[:, 1], Xq_h[:, 1])
                    ok_c &= st_br["Y_hi"][:, 2] < 27.0
                    Fu_l, Fu_h = u_dot_iv(st_br["Y_lo"], st_br["Y_hi"])
                    ok_c = ok_c & (
                        ((up_h < u_target) & (uq_l > u_target) & (Fu_l > 0.0))
                        if sgn > 0.0
                        else ((up_l > u_target) & (uq_h < u_target) & (Fu_h < 0.0))
                    )
                if np.any(ok_c):
                    dt_l = np.zeros(len(ic))
                    dt_h = ht.copy()
                    for _it in range(6):
                        hm = np.where(ok_c, 0.5 * (dt_l + dt_h), 0.0)
                        stm = iv.lohner_step(
                            x_hat[ic], Q[ic], r_lo[ic], r_hi[ic], hm, order=order, compute_var=False
                        )
                        ok_c = ok_c & stm["ok"]
                        if not np.any(ok_c):
                            break
                        Xml, Xmh = iv.lohner_hull(stm["x_hat"], stm["Q"], stm["r_lo"], stm["r_hi"])
                        uml, umh, _, _ = xy_to_uv_iv(Xml[:, 0], Xmh[:, 0], Xml[:, 1], Xmh[:, 1])
                        gml, gmh = iv.iv_sub(uml, umh, u_target, u_target)
                        ql, qh = iv.iv_div(gml, gmh, Fu_l, Fu_h)
                        dt_l, dt_h = iv.iv_intersect(dt_l, dt_h, *iv.iv_sub(hm, hm, ql, qh))
                        ok_c = ok_c & (dt_l <= dt_h)
                if np.any(ok_c):
                    hs = np.where(ok_c, 0.5 * (dt_l + dt_h), 0.0)
                    sts = iv2.lohner_step_c2(
                        x_hat[ic],
                        Q[ic],
                        r_lo[ic],
                        r_hi[ic],
                        M_hat[ic],
                        S_lo[ic],
                        S_hi[ic],
                        H_hat[ic],
                        T_lo[ic],
                        T_hi[ic],
                        hs,
                        order=order,
                    )
                    stlo = iv.lohner_step(
                        x_hat[ic],
                        Q[ic],
                        r_lo[ic],
                        r_hi[ic],
                        np.where(ok_c, dt_l, 0.0),
                        order=order,
                        compute_var=False,
                    )
                    ok_c = ok_c & sts["ok"] & stlo["ok"]
                if np.any(ok_c):
                    Xlo_l, Xlo_h = iv.lohner_hull(stlo["x_hat"], stlo["Q"], stlo["r_lo"], stlo["r_hi"])
                    Yt_l, Yt_h, ok_yt = iv.apriori_state(
                        Xlo_l, Xlo_h, np.where(ok_c, iv.up(dt_h - dt_l), 0.0)
                    )
                    Ft_l, Ft_h = iv.lorenz_F_iv(Yt_l, Yt_h)
                    Fut_l, Fut_h = iv.iv_add(
                        *iv.iv_mul(AUX_LO, AUX_HI, Ft_l[:, 0], Ft_h[:, 0]),
                        *iv.iv_mul(AUY_LO, AUY_HI, Ft_l[:, 1], Ft_h[:, 1]),
                    )
                    Fvt_l, Fvt_h = iv.iv_add(
                        *iv.iv_mul(AVX_LO, AVX_HI, Ft_l[:, 0], Ft_h[:, 0]),
                        *iv.iv_mul(AVY_LO, AVY_HI, Ft_l[:, 1], Ft_h[:, 1]),
                    )
                    Fzt_l, Fzt_h = Ft_l[:, 2], Ft_h[:, 2]
                    ok_c = ok_c & ok_yt & ((Fut_l > 0.0) if sgn > 0.0 else (Fut_h < 0.0))
                if np.any(ok_c):
                    rz_l, rz_h = iv.iv_div(Fzt_l, Fzt_h, Fut_l, Fut_h)
                    rv_l, rv_h = iv.iv_div(Fvt_l, Fvt_h, Fut_l, Fut_h)
                    xhs, Qs, rsl, rsh = sts["x_hat"], sts["Q"], sts["r_lo"], sts["r_hi"]
                    uh0_l, uh0_h, vh0_l, vh0_h = xy_to_uv_iv(xhs[:, 0], xhs[:, 0], xhs[:, 1], xhs[:, 1])
                    du0_l, du0_h = iv.iv_sub(uh0_l, uh0_h, u_target, u_target)
                    cz_l, cz_h = iv.iv_sub(xhs[:, 2], xhs[:, 2], *iv.iv_mul(du0_l, du0_h, rz_l, rz_h))
                    cv_l, cv_h = iv.iv_sub(vh0_l, vh0_h, *iv.iv_mul(du0_l, du0_h, rv_l, rv_h))
                    Qu_l, Qu_h = iv.iv_add(
                        *iv.iv_mul(AUX_LO, AUX_HI, Qs[:, 0, :], Qs[:, 0, :]),
                        *iv.iv_mul(AUY_LO, AUY_HI, Qs[:, 1, :], Qs[:, 1, :]),
                    )
                    Qv_l, Qv_h = iv.iv_add(
                        *iv.iv_mul(AVX_LO, AVX_HI, Qs[:, 0, :], Qs[:, 0, :]),
                        *iv.iv_mul(AVY_LO, AVY_HI, Qs[:, 1, :], Qs[:, 1, :]),
                    )
                    Pz_l, Pz_h = iv.iv_sub(
                        Qs[:, 2, :], Qs[:, 2, :], *iv.iv_mul(rz_l[:, None], rz_h[:, None], Qu_l, Qu_h)
                    )
                    Pv_l, Pv_h = iv.iv_sub(Qv_l, Qv_h, *iv.iv_mul(rv_l[:, None], rv_h[:, None], Qu_l, Qu_h))
                    zw_out_l, zw_out_h = iv.iv_add(cz_l, cz_h, *_d3(Pz_l, Pz_h, rsl, rsh))
                    vw_out_l, vw_out_h = iv.iv_add(cv_l, cv_h, *_d3(Pv_l, Pv_h, rsl, rsh))
                    tl_out, th_out = iv.iv_add(t_lo[ic], t_hi[ic], dt_l, dt_h)

                    # Exact wall state box X1 on {u = u_target} -> F1, DF1, projection ratios
                    xw_l, xw_h, yw_l, yw_h = uv_to_xy_iv(
                        np.full(len(ic), u_target), np.full(len(ic), u_target), vw_out_l, vw_out_h
                    )
                    X1_l = np.stack([xw_l, yw_l, zw_out_l], axis=1)
                    X1_h = np.stack([xw_h, yw_h, zw_out_h], axis=1)
                    F1_l, F1_h = iv.lorenz_F_iv(X1_l, X1_h)
                    DF1_l, DF1_h = iv.lorenz_DF_iv(X1_l, X1_h)
                    Fu1_l, Fu1_h = iv.iv_add(
                        *iv.iv_mul(AUX_LO, AUX_HI, F1_l[:, 0], F1_h[:, 0]),
                        *iv.iv_mul(AUY_LO, AUY_HI, F1_l[:, 1], F1_h[:, 1]),
                    )
                    Fv1_l, Fv1_h = iv.iv_add(
                        *iv.iv_mul(AVX_LO, AVX_HI, F1_l[:, 0], F1_h[:, 0]),
                        *iv.iv_mul(AVY_LO, AVY_HI, F1_l[:, 1], F1_h[:, 1]),
                    )
                    ok_c = ok_c & ((Fu1_l > 0.0) if sgn > 0.0 else (Fu1_h < 0.0))
                    rz1_l, rz1_h = iv.iv_div(F1_l[:, 2], F1_h[:, 2], Fu1_l, Fu1_h)
                    rv1_l, rv1_h = iv.iv_div(Fv1_l, Fv1_h, Fu1_l, Fu1_h)

                    # Enclose M(tau) and H(tau) over [dt_l, dt_h]
                    half_dt = iv.up(np.maximum(hs - dt_l, dt_h - hs))
                    Jt_l, Jt_h = iv.lorenz_DF_iv(Yt_l, Yt_h)
                    abs_Jt = iv.iv_abs_max(Jt_l, Jt_h)
                    L_Jt = np.max(iv.up(iv.up(abs_Jt[:, :, 0] + abs_Jt[:, :, 1]) + abs_Jt[:, :, 2]), axis=1)
                    at = iv.up(half_dt * L_Jt)
                    ok_c = ok_c & (at < 0.5)
                    if np.any(ok_c):
                        Mhs, Ssl, Ssh = sts["M_hat"], sts["S_lo"], sts["S_hi"]
                        Hhs, Tsl, Tsh = sts["H_hat"], sts["T_lo"], sts["T_hi"]
                        Msl, Msh = iv.lohner_mat_hull(Mhs, Qs, Ssl, Ssh)
                        Hsl, Hsh = iv.lohner_mat_hull(Hhs, Qs, Tsl, Tsh)
                        ef = iv.up(np.where(ok_c, at, np.nan) / iv.down(1.0 - np.where(ok_c, at, 0.0)))
                        Mr = iv.up(
                            ef[:, None, None] * np.max(iv.iv_abs_max(Msl, Msh), axis=1, keepdims=True)
                        )
                        Menv_l = iv.down(Msl - Mr)
                        Menv_h = iv.up(Msh + Mr)
                        JM_l, JM_h = iv.iv_matmul_3(Jt_l, Jt_h, Menv_l, Menv_h)
                        Mtl, Mth = iv.iv_add(
                            Msl,
                            Msh,
                            *iv.iv_mul(-half_dt[:, None, None], half_dt[:, None, None], JM_l, JM_h),
                        )

                        F2e_l, F2e_h = iv2._d2F_forcing(Menv_l, Menv_h)
                        Hcm = np.max(iv.iv_abs_max(Hsl, Hsh), axis=1, keepdims=True)
                        F2cm = np.max(iv.iv_abs_max(F2e_l, F2e_h), axis=1, keepdims=True)
                        Hr = iv.up(
                            iv.up(half_dt[:, None, None] * iv.up(iv.up(L_Jt[:, None, None] * Hcm) + F2cm))
                            / iv.down(1.0 - np.where(ok_c, at, 0.0))[:, None, None]
                        )
                        Henv_l = iv.down(Hsl - Hr)
                        Henv_h = iv.up(Hsh + Hr)

                        # Project rows: Pi_z = e_2 - rz1 * e_u, Pi_v = e_v - rv1 * e_u (each is a 3-row vector!)
                        # e_u = [AUX, AUY, 0], e_v = [AVX, AVY, 0], e_2 = [0, 0, 1]
                        def _proj_vec_rows(rl_v, rh_v, is_z):
                            # Returns 3-vector row (B, 3): e_2 - r*e_u (if is_z) or e_v - r*e_u (if not is_z)
                            r0l, r0h = iv.iv_mul(rl_v, rh_v, AUX_LO, AUX_HI)
                            r1l, r1h = iv.iv_mul(rl_v, rh_v, AUY_LO, AUY_HI)
                            if is_z:
                                c0l, c0h = -r0h, -r0l
                                c1l, c1h = -r1h, -r1l
                                c2l = np.ones(len(ic))
                                c2h = np.ones(len(ic))
                            else:
                                c0l, c0h = iv.iv_sub(AVX_LO, AVX_HI, r0l, r0h)
                                c1l, c1h = iv.iv_sub(AVY_LO, AVY_HI, r1l, r1h)
                                c2l = np.zeros(len(ic))
                                c2h = np.zeros(len(ic))
                            return np.stack([c0l, c1l, c2l], axis=1), np.stack([c0h, c1h, c2h], axis=1)

                        Piz_l, Piz_h = _proj_vec_rows(rz1_l, rz1_h, is_z=True)
                        Piv_l, Piv_h = _proj_vec_rows(rv1_l, rv1_h, is_z=False)

                        # 1st derivative Dzv via Lohner-projected Mhs + Qs @ Ss + time var
                        # Pi @ Qs (B, 3) for each of z, v
                        def _pi_mat3(Pil, Pih, Al, Ah):
                            # (B, 3) @ (B, 3, K) -> (B, K)
                            return _mrd(Pil, Pih, Al, Ah)

                        pQz_l, pQz_h = _pi_mat3(Piz_l, Piz_h, Qs, Qs)
                        pQv_l, pQv_h = _pi_mat3(Piv_l, Piv_h, Qs, Qs)
                        pJz_l, pJz_h = _pi_mat3(Piz_l, Piz_h, Jt_l, Jt_h)
                        pJv_l, pJv_h = _pi_mat3(Piv_l, Piv_h, Jt_l, Jt_h)

                        dz_b_l, dz_b_h = iv.iv_add(
                            *_pi_mat3(Piz_l, Piz_h, Mhs, Mhs), *_mrd(pQz_l, pQz_h, Ssl, Ssh)
                        )
                        dv_b_l, dv_b_h = iv.iv_add(
                            *_pi_mat3(Piv_l, Piv_h, Mhs, Mhs), *_mrd(pQv_l, pQv_h, Ssl, Ssh)
                        )
                        dzwl, dzwh = iv.iv_add(
                            dz_b_l,
                            dz_b_h,
                            *iv.iv_mul(
                                -half_dt[:, None], half_dt[:, None], *_mrd(pJz_l, pJz_h, Menv_l, Menv_h)
                            ),
                        )
                        dvwl, dvwh = iv.iv_add(
                            dv_b_l,
                            dv_b_h,
                            *iv.iv_mul(
                                -half_dt[:, None], half_dt[:, None], *_mrd(pJv_l, pJv_h, Menv_l, Menv_h)
                            ),
                        )

                        # 2nd derivative D2zv:
                        # Pi @ H(tau) = Pi @ Hhs + (Pi @ Qs) @ Ts + [-half_dt, half_dt] * (Pi @ DF(Yt) @ Henv + Pi @ F2env)
                        phz_l, phz_h = iv.iv_add(
                            *_pi_mat3(Piz_l, Piz_h, Hhs, Hhs), *_mrd(pQz_l, pQz_h, Tsl, Tsh)
                        )
                        phv_l, phv_h = iv.iv_add(
                            *_pi_mat3(Piv_l, Piv_h, Hhs, Hhs), *_mrd(pQv_l, pQv_h, Tsl, Tsh)
                        )
                        pJH_z_l, pJH_z_h = iv.iv_add(
                            *_mrd(pJz_l, pJz_h, Henv_l, Henv_h), *_pi_mat3(Piz_l, Piz_h, F2e_l, F2e_h)
                        )
                        pJH_v_l, pJH_v_h = iv.iv_add(
                            *_mrd(pJv_l, pJv_h, Henv_l, Henv_h), *_pi_mat3(Piv_l, Piv_h, F2e_l, F2e_h)
                        )
                        PiHz_l, PiHz_h = iv.iv_add(
                            phz_l, phz_h, *iv.iv_mul(-half_dt[:, None], half_dt[:, None], pJH_z_l, pJH_z_h)
                        )
                        PiHv_l, PiHv_h = iv.iv_add(
                            phv_l, phv_h, *iv.iv_mul(-half_dt[:, None], half_dt[:, None], pJH_v_l, pJH_v_h)
                        )

                        # tau_a = -Mtau_u / Fu1
                        Mu_l, Mu_h = iv.iv_add(
                            *iv.iv_mul(AUX_LO, AUX_HI, Mtl[:, 0, :], Mth[:, 0, :]),
                            *iv.iv_mul(AUY_LO, AUY_HI, Mtl[:, 1, :], Mth[:, 1, :]),
                        )
                        gtau_l, gtau_h = iv.iv_div(-Mu_h, -Mu_l, Fu1_l[:, None], Fu1_h[:, None])
                        pDF1z_l, pDF1z_h = _pi_mat3(Piz_l, Piz_h, DF1_l, DF1_h)
                        pDF1v_l, pDF1v_h = _pi_mat3(Piv_l, Piv_h, DF1_l, DF1_h)
                        Uz_l, Uz_h = _mrd(pDF1z_l, pDF1z_h, Mtl, Mth)
                        Uv_l, Uv_h = _mrd(pDF1v_l, pDF1v_h, Mtl, Mth)
                        VFz_l, VFz_h = _d3(pDF1z_l, pDF1z_h, F1_l, F1_h)
                        VFv_l, VFv_h = _d3(pDF1v_l, pDF1v_h, F1_l, F1_h)

                        ta_l, ta_h = gtau_l[:, a_idx], gtau_h[:, a_idx]
                        tb_l, tb_h = gtau_l[:, b_idx], gtau_h[:, b_idx]
                        tatb_l, tatb_h = iv.iv_mul(ta_l, ta_h, tb_l, tb_h)

                        sz_l, sz_h = iv.iv_add(
                            PiHz_l, PiHz_h, *iv.iv_mul(tb_l, tb_h, Uz_l[:, a_idx], Uz_h[:, a_idx])
                        )
                        sz_l, sz_h = iv.iv_add(
                            sz_l, sz_h, *iv.iv_mul(ta_l, ta_h, Uz_l[:, b_idx], Uz_h[:, b_idx])
                        )
                        d2zw_l, d2zw_h = iv.iv_add(
                            sz_l, sz_h, *iv.iv_mul(tatb_l, tatb_h, VFz_l[:, None], VFz_h[:, None])
                        )

                        sv_l, sv_h = iv.iv_add(
                            PiHv_l, PiHv_h, *iv.iv_mul(tb_l, tb_h, Uv_l[:, a_idx], Uv_h[:, a_idx])
                        )
                        sv_l, sv_h = iv.iv_add(
                            sv_l, sv_h, *iv.iv_mul(ta_l, ta_h, Uv_l[:, b_idx], Uv_h[:, b_idx])
                        )
                        d2vw_l, d2vw_h = iv.iv_add(
                            sv_l, sv_h, *iv.iv_mul(tatb_l, tatb_h, VFv_l[:, None], VFv_h[:, None])
                        )

                        ok_c = (
                            ok_c
                            & np.all(np.isfinite(d2zw_l) & np.isfinite(d2zw_h), axis=1)
                            & np.all(np.isfinite(d2vw_l) & np.isfinite(d2vw_h), axis=1)
                        )
                        if np.any(ok_c):
                            ic_ok = ic[ok_c]
                            g1[ic_ok], g2[ic_ok] = iv_add(
                                gtau_l[ok_c], gtau_h[ok_c], c_ps[ic_ok], c_ps[ic_ok]
                            )
                            ok_out[ic_ok] = True
                            zw_lo[ic_ok] = zw_out_l[ok_c]
                            zw_hi[ic_ok] = zw_out_h[ok_c]
                            vw_lo[ic_ok] = vw_out_l[ok_c]
                            vw_hi[ic_ok] = vw_out_h[ok_c]
                            t1_lo[ic_ok] = tl_out[ok_c]
                            t1_hi[ic_ok] = th_out[ok_c]
                            Dzv_lo[ic_ok, 0, :] = dzwl[ok_c]
                            Dzv_hi[ic_ok, 0, :] = dzwh[ok_c]
                            Dzv_lo[ic_ok, 1, :] = dvwl[ok_c]
                            Dzv_hi[ic_ok, 1, :] = dvwh[ok_c]
                            D2zv_lo[ic_ok, 0, :] = d2zw_l[ok_c]
                            D2zv_hi[ic_ok, 0, :] = d2zw_h[ok_c]
                            D2zv_lo[ic_ok, 1, :] = d2vw_l[ok_c]
                            D2zv_hi[ic_ok, 1, :] = d2vw_h[ok_c]
                ic_bad = ic[~ok_c]
                if len(ic_bad) > 0:
                    h_cur[ic_bad] *= 0.5
                    alive[ic_bad] &= h_cur[ic_bad] >= 1e-4

        adv = (~crossed) & (~straddle)
        if np.any(adv):
            ia = idx_g[adv]
            aa = st["Y_lo"][ok_s][adv]
            bb = st["Y_hi"][ok_s][adv]
            clean[ia] &= no_return(aa, bb, oldhi[ia], True)
            oldhi[ia] = Xn_hi[adv, 2]
            x_hat[ia] = xh_n[adv]
            Q[ia] = Q_n[adv]
            r_lo[ia] = rl_n[adv]
            r_hi[ia] = rh_n[adv]
            M_hat[ia] = Mh_n[adv]
            S_lo[ia] = Sl_n[adv]
            S_hi[ia] = Sh_n[adv]
            H_hat[ia] = Hh_n[adv]
            T_lo[ia] = Tl_n[adv]
            T_hi[ia] = Th_n[adv]
            if can_mvt_m:
                xc_hat[ia] = xhc_n[adv]
                Qc[ia] = Qc_n[adv]
                rc_lo[ia] = rlc_n[adv]
                rc_hi[ia] = rhc_n[adv]
                Mc_hat[ia] = Mhc_n[adv]
                Sc_lo[ia] = Slc_n[adv]
                Sc_hi[ia] = Shc_n[adv]
            t_lo[ia], t_hi[ia] = iv.iv_add(t_lo[ia], t_hi[ia], h_cur[ia], h_cur[ia])
            in_cyl = (Xn_hi[adv, 2] < 15.0) & (
                (un_hi[adv] < u_target) if sgn > 0.0 else (un_lo[adv] > u_target)
            )
            phase[ia] = np.where((phase[ia] == 0) & in_cyl, 1, phase[ia])

    ok_out &= clean
    return {
        "ok": ok_out,
        "g1": g1,
        "g2": g2,
        "z_lo": zw_lo,
        "z_hi": zw_hi,
        "v_lo": vw_lo,
        "v_hi": vw_hi,
        "t1_lo": t1_lo,
        "t1_hi": t1_hi,
        "Dzv_lo": Dzv_lo,
        "Dzv_hi": Dzv_hi,
        "D2zv_lo": D2zv_lo,
        "D2zv_hi": D2zv_hi,
    }


# ===========================================================================
# PART 4: GLOBAL CERTIFICATION, LASOTA-YORKE, FIBER ULAM & ADJOINT BOOTSTRAP
# ===========================================================================
# ---------------------------------------------------------------------------
# 0. Exact Pythagorean Frame (44^2 + 117^2 = 125^2) & Certified Helpers
# ---------------------------------------------------------------------------
def _frac_to_iv(num, den):
    f = Fraction(num, den)
    v = float(f)
    lo = v
    hi = v
    while Fraction(lo) > f:
        lo = float(np.nextafter(lo, -np.inf))
    while Fraction(hi) < f:
        hi = float(np.nextafter(hi, np.inf))
    assert Fraction(lo) <= f <= Fraction(hi)
    return lo, hi


ES_X_LO, ES_X_HI = _frac_to_iv(117, 125)
ES_Y_LO, ES_Y_HI = _frac_to_iv(-44, 125)
SP_X_LO, SP_X_HI = _frac_to_iv(44, 125)
SP_Y_LO, SP_Y_HI = _frac_to_iv(117, 125)
ES_MID = np.array([117.0 / 125.0, -44.0 / 125.0], dtype=np.float64)
SP_MID = np.array([44.0 / 125.0, 117.0 / 125.0], dtype=np.float64)


def xy_to_st_iv(x_lo, x_hi, y_lo, y_hi):
    s_lo, s_hi = iv.iv_add(
        *iv.iv_mul(SP_X_LO, SP_X_HI, x_lo, x_hi), *iv.iv_mul(SP_Y_LO, SP_Y_HI, y_lo, y_hi)
    )
    t_lo, t_hi = iv.iv_add(
        *iv.iv_mul(ES_X_LO, ES_X_HI, x_lo, x_hi), *iv.iv_mul(ES_Y_LO, ES_Y_HI, y_lo, y_hi)
    )
    return s_lo, s_hi, t_lo, t_hi


def poly_iv(coeffs, x_lo, x_hi):
    """Rigorous Horner evaluation of polynomial with exact float64 coefficients."""
    res_l = np.full_like(x_lo, float(coeffs[0]), dtype=np.float64)
    res_h = np.full_like(x_hi, float(coeffs[0]), dtype=np.float64)
    for c in coeffs[1:]:
        pl, ph = iv.iv_mul(res_l, res_h, x_lo, x_hi)
        res_l, res_h = iv.iv_add(pl, ph, float(c), float(c))
    return res_l, res_h


def _check_orth_pad(Q, r0_l, r0_h, r1_l, r1_h):
    """Rigorous Neumann-series bound on |(Q^{-1} - Q^T) v| for float64 frame Q (B, 3, 3)."""
    QT = np.swapaxes(Q, 1, 2)
    QTQ_l, QTQ_h = iv.iv_matmul_point_left_3(QT, Q, Q)
    D_l, D_h = iv.iv_sub(QTQ_l, QTQ_h, np.eye(3)[None, :, :], np.eye(3)[None, :, :])
    abs_D = iv.iv_abs_max(D_l, D_h)
    eps_q = np.max(iv.up(iv.up(abs_D[:, :, 0] + abs_D[:, :, 1]) + abs_D[:, :, 2]), axis=1)
    assert np.all(eps_q < 1e-12), f"Frame Q not orthonormal: max eps_q={np.max(eps_q)}"
    fac_q = iv.up(eps_q / iv.down(1.0 - eps_q))
    cmax = np.max(np.abs(Q), axis=(1, 2))
    scale = iv.up(3.0 * iv.up(fac_q * cmax))
    return iv.up(scale * iv.up(iv.iv_abs_max(r0_l, r0_h) + iv.iv_abs_max(r1_l, r1_h) + 1e-15))


def st_box_to_lohner(s_lo, s_hi, t_lo, t_hi):
    """Exact zero-wrapping Lohner initialization aligned with (s_perp, e_s, e_z) on Sigma = {z = 27}."""
    s_lo = np.asarray(s_lo, dtype=np.float64)
    s_hi = np.asarray(s_hi, dtype=np.float64)
    t_lo = np.asarray(t_lo, dtype=np.float64)
    t_hi = np.asarray(t_hi, dtype=np.float64)
    B = len(s_lo)
    sm = 0.5 * (s_lo + s_hi)
    tm = 0.5 * (t_lo + t_hi)
    ds_l, ds_h = iv.iv_sub(s_lo, s_hi, sm, sm)
    dt_l, dt_h = iv.iv_sub(t_lo, t_hi, tm, tm)
    xm_l, xm_h = iv.iv_add(*iv.iv_mul(SP_X_LO, SP_X_HI, sm, sm), *iv.iv_mul(ES_X_LO, ES_X_HI, tm, tm))
    ym_l, ym_h = iv.iv_add(*iv.iv_mul(SP_Y_LO, SP_Y_HI, sm, sm), *iv.iv_mul(ES_Y_LO, ES_Y_HI, tm, tm))
    xh = 0.5 * (xm_l + xm_h)
    yh = 0.5 * (ym_l + ym_h)
    ex_l, ex_h = iv.iv_sub(xm_l, xm_h, xh, xh)
    ey_l, ey_h = iv.iv_sub(ym_l, ym_h, yh, yh)
    x_hat = np.stack([xh, yh, np.full(B, iv.Z_SEC, dtype=np.float64)], axis=1)
    Q0 = np.array(
        [[SP_MID[0], ES_MID[0], 0.0], [SP_MID[1], ES_MID[1], 0.0], [0.0, 0.0, 1.0]], dtype=np.float64
    )
    Q = np.broadcast_to(Q0[None, :, :], (B, 3, 3)).copy()

    # Enclose Q^T(X-Xhat) for the actual binary64 Q, including the
    # difference between its columns and the exact rational section axes.
    def projection(k):
        def dot(x, y):
            return iv_add(*iv_mul(Q0[0, k], Q0[0, k], *x), *iv_mul(Q0[1, k], Q0[1, k], *y))

        p = dot((SP_X_LO, SP_X_HI), (SP_Y_LO, SP_Y_HI))
        e = dot((ES_X_LO, ES_X_HI), (ES_Y_LO, ES_Y_HI))
        return iv_add(
            *dot((ex_l, ex_h), (ey_l, ey_h)), *iv_add(*iv_mul(*p, ds_l, ds_h), *iv_mul(*e, dt_l, dt_h))
        )

    (rs_l, rs_h), (rt_l, rt_h) = projection(0), projection(1)
    pad = _check_orth_pad(Q, rs_l, rs_h, rt_l, rt_h)
    r_lo = np.stack([iv.down(rs_l - pad), iv.down(rt_l - pad), np.zeros(B, dtype=np.float64)], axis=1)
    r_hi = np.stack([iv.up(rs_h + pad), iv.up(rt_h + pad), np.zeros(B, dtype=np.float64)], axis=1)
    return x_hat, Q, r_lo, r_hi


def ribbon_box_to_lohner(sl, sh, rib, dt_lo=None, dt_hi=None):
    """Rigorous curve-aligned parallelogram Lohner box covering {(s, t): s in [sl, sh], t - t_0(s) in [dt_lo, dt_hi]}."""
    sl = np.asarray(sl, dtype=np.float64)
    sh = np.asarray(sh, dtype=np.float64)
    B = len(sl)
    if dt_lo is None:
        dt_lo = np.full(B, -rib["t_pad"], dtype=np.float64)
        dt_hi = np.full(B, +rib["t_pad"], dtype=np.float64)
    else:
        dt_lo = np.asarray(dt_lo, dtype=np.float64)
        dt_hi = np.asarray(dt_hi, dtype=np.float64)
    sm = 0.5 * (sl + sh)
    dtm = 0.5 * (dt_lo + dt_hi)
    ds_l, ds_h = iv.iv_sub(sl, sh, sm, sm)
    t0m_l, t0m_h = poly_iv(rib["poly_t"], sm, sm)
    tm_l, tm_h = iv.iv_add(t0m_l, t0m_h, dtm, dtm)
    tm = 0.5 * (tm_l + tm_h)
    mu_m = np.polyval(rib["dpoly_t"], sm)
    mtlo, mthi = poly_iv(rib["dpoly_t"], sm, sm)
    nrm = np.hypot(1.0, mu_m)
    c_th = 1.0 / nrm
    s_th = mu_m / nrm
    E0x = c_th * SP_MID[0] + s_th * ES_MID[0]
    E0y = c_th * SP_MID[1] + s_th * ES_MID[1]
    E1x = -s_th * SP_MID[0] + c_th * ES_MID[0]
    E1y = -s_th * SP_MID[1] + c_th * ES_MID[1]
    Q = np.zeros((B, 3, 3), dtype=np.float64)
    Q[:, 0, 0] = E0x
    Q[:, 1, 0] = E0y
    Q[:, 0, 1] = E1x
    Q[:, 1, 1] = E1y
    Q[:, 2, 2] = 1.0

    xm_l, xm_h = iv.iv_add(*iv.iv_mul(SP_X_LO, SP_X_HI, sm, sm), *iv.iv_mul(ES_X_LO, ES_X_HI, tm, tm))
    ym_l, ym_h = iv.iv_add(*iv.iv_mul(SP_Y_LO, SP_Y_HI, sm, sm), *iv.iv_mul(ES_Y_LO, ES_Y_HI, tm, tm))
    xh = 0.5 * (xm_l + xm_h)
    yh = 0.5 * (ym_l + ym_h)

    dd_l, dd_h = poly_iv(rib["ddpoly_t"], sl, sh)
    ds_max = iv.iv_abs_max(ds_l, ds_h)
    q_curv = iv.up(0.5 * iv.iv_abs_max(dd_l, dd_h) * iv.up(ds_max * ds_max))
    em_l, em_h = iv.iv_sub(tm_l, tm_h, tm, tm)
    dt_rel_l, dt_rel_h = iv.iv_sub(dt_lo, dt_hi, dtm, dtm)
    rem_l = iv.down(iv.down(em_l + dt_rel_l) - q_curv)
    rem_h = iv.up(iv.up(em_h + dt_rel_h) + q_curv)

    ex_l, ex_h = iv.iv_sub(xm_l, xm_h, xh, xh)
    ey_l, ey_h = iv.iv_sub(ym_l, ym_h, yh, yh)
    ax_l, ax_h = iv.iv_add(SP_X_LO, SP_X_HI, *iv.iv_mul(ES_X_LO, ES_X_HI, mtlo, mthi))
    ay_l, ay_h = iv.iv_add(SP_Y_LO, SP_Y_HI, *iv.iv_mul(ES_Y_LO, ES_Y_HI, mtlo, mthi))

    def _proj(vx, vy):
        ce_l, ce_h = iv.iv_add(*iv.iv_mul(vx, vx, ex_l, ex_h), *iv.iv_mul(vy, vy, ey_l, ey_h))
        kd_l, kd_h = iv.iv_add(*iv.iv_mul(vx, vx, ax_l, ax_h), *iv.iv_mul(vy, vy, ay_l, ay_h))
        kr_l, kr_h = iv.iv_add(*iv.iv_mul(vx, vx, ES_X_LO, ES_X_HI), *iv.iv_mul(vy, vy, ES_Y_LO, ES_Y_HI))
        return iv.iv_add(
            ce_l, ce_h, *iv.iv_add(*iv.iv_mul(kd_l, kd_h, ds_l, ds_h), *iv.iv_mul(kr_l, kr_h, rem_l, rem_h))
        )

    r0_l, r0_h = _proj(E0x, E0y)
    r1_l, r1_h = _proj(E1x, E1y)
    pad = _check_orth_pad(Q, r0_l, r0_h, r1_l, r1_h)
    x_hat = np.stack([xh, yh, np.full(B, iv.Z_SEC, dtype=np.float64)], axis=1)
    r_lo = np.stack([iv.down(r0_l - pad), iv.down(r1_l - pad), np.zeros(B, dtype=np.float64)], axis=1)
    r_hi = np.stack([iv.up(r0_h + pad), iv.up(r1_h + pad), np.zeros(B, dtype=np.float64)], axis=1)
    return x_hat, Q, r_lo, r_hi


def dr_xy_to_st_iv(DR_lo, DR_hi):
    """Convert 2x2 Jacobian in (x, y) to 2x2 Jacobian in (s, t): J_st = P^T @ DR_xy @ P, P = [s_perp, e_s]."""
    P_l = [[SP_X_LO, ES_X_LO], [SP_Y_LO, ES_Y_LO]]
    P_h = [[SP_X_HI, ES_X_HI], [SP_Y_HI, ES_Y_HI]]
    B = DR_lo.shape[0]
    Tl = np.zeros((B, 2, 2))
    Th = np.zeros((B, 2, 2))
    for i in range(2):
        for j in range(2):
            p0l, p0h = iv.iv_mul(DR_lo[:, i, 0], DR_hi[:, i, 0], P_l[0][j], P_h[0][j])
            p1l, p1h = iv.iv_mul(DR_lo[:, i, 1], DR_hi[:, i, 1], P_l[1][j], P_h[1][j])
            Tl[:, i, j], Th[:, i, j] = iv.iv_add(p0l, p0h, p1l, p1h)
    Jl = np.zeros((B, 2, 2))
    Jh = np.zeros((B, 2, 2))
    for i in range(2):
        for j in range(2):
            p0l, p0h = iv.iv_mul(P_l[0][i], P_h[0][i], Tl[:, 0, j], Th[:, 0, j])
            p1l, p1h = iv.iv_mul(P_l[1][i], P_h[1][i], Tl[:, 1, j], Th[:, 1, j])
            Jl[:, i, j], Jh[:, i, j] = iv.iv_add(p0l, p0h, p1l, p1h)
    return Jl, Jh


def _make_st_M0(loh):
    """Exact rigorous initial variational matrix M0 = [s_perp, e_s] in Lohner frame Q0."""
    x_hat0, Q0, _, _ = loh
    B = x_hat0.shape[0]
    M_lo = np.zeros((B, 3, 2), dtype=np.float64)
    M_hi = np.zeros((B, 3, 2), dtype=np.float64)
    M_lo[:, 0, 0] = SP_X_LO
    M_hi[:, 0, 0] = SP_X_HI
    M_lo[:, 1, 0] = SP_Y_LO
    M_hi[:, 1, 0] = SP_Y_HI
    M_lo[:, 0, 1] = ES_X_LO
    M_hi[:, 0, 1] = ES_X_HI
    M_lo[:, 1, 1] = ES_Y_LO
    M_hi[:, 1, 1] = ES_Y_HI
    M_hat = 0.5 * (M_lo + M_hi)
    dMl, dMh = iv.iv_sub(M_lo, M_hi, M_hat, M_hat)
    QT = np.swapaxes(Q0, 1, 2)
    QTQ_l, QTQ_h = iv.iv_matmul_point_left_3(QT, Q0, Q0)
    D_l, D_h = iv.iv_sub(QTQ_l, QTQ_h, np.eye(3)[None, :, :], np.eye(3)[None, :, :])
    abs_D = iv.iv_abs_max(D_l, D_h)
    eps_q = np.max(iv.up(iv.up(abs_D[:, :, 0] + abs_D[:, :, 1]) + abs_D[:, :, 2]), axis=1)
    assert np.all(eps_q < 1e-10)
    fac_q = iv.up(eps_q / iv.down(1.0 - eps_q))
    dq = iv.up(fac_q[:, None, None] * np.max(np.abs(QT), axis=1)[:, None, :])
    S_lo, S_hi = iv.iv_matmul_3(iv.down(QT - dq), iv.up(QT + dq), dMl, dMh)
    return M_hat, S_lo, S_hi


def _left_xy_to_st_iv(DR_l, DR_h):
    """Left-multiply only: Q_st^T @ DR (when DR columns are already d/ds, d/dt or d/dz, d/dv)."""
    B = DR_l.shape[0]
    Jl = np.empty((B, 2, 2), dtype=np.float64)
    Jh = np.empty((B, 2, 2), dtype=np.float64)
    for col in range(2):
        Jl[:, 0, col], Jh[:, 0, col] = iv.iv_add(
            *iv.iv_mul(SP_X_LO, SP_X_HI, DR_l[:, 0, col], DR_h[:, 0, col]),
            *iv.iv_mul(SP_Y_LO, SP_Y_HI, DR_l[:, 1, col], DR_h[:, 1, col]),
        )
        Jl[:, 1, col], Jh[:, 1, col] = iv.iv_add(
            *iv.iv_mul(ES_X_LO, ES_X_HI, DR_l[:, 0, col], DR_h[:, 0, col]),
            *iv.iv_mul(ES_Y_LO, ES_Y_HI, DR_l[:, 1, col], DR_h[:, 1, col]),
        )
    return Jl, Jh


def _left_d2_xy_to_st_iv(D2_l, D2_h):
    """Left-multiply 2x3 D2R outputs from (x, y) to (s, t)."""
    B = D2_l.shape[0]
    Ol = np.empty((B, 2, 3), dtype=np.float64)
    Oh = np.empty((B, 2, 3), dtype=np.float64)
    for k in range(3):
        Ol[:, 0, k], Oh[:, 0, k] = iv.iv_add(
            *iv.iv_mul(SP_X_LO, SP_X_HI, D2_l[:, 0, k], D2_h[:, 0, k]),
            *iv.iv_mul(SP_Y_LO, SP_Y_HI, D2_l[:, 1, k], D2_h[:, 1, k]),
        )
        Ol[:, 1, k], Oh[:, 1, k] = iv.iv_add(
            *iv.iv_mul(ES_X_LO, ES_X_HI, D2_l[:, 0, k], D2_h[:, 0, k]),
            *iv.iv_mul(ES_Y_LO, ES_Y_HI, D2_l[:, 1, k], D2_h[:, 1, k]),
        )
    return Ol, Oh


def s_hat_iv(s_lo, s_hi, t_lo, t_hi, rib):
    """Rigorous enclosure of explicit polynomial coordinate s_hat(s, t) = s - p(s)*(t - t_0(s))."""
    p_l, p_h = poly_iv(rib["poly_p"], s_lo, s_hi)
    t0_l, t0_h = poly_iv(rib["poly_t"], s_lo, s_hi)
    dt_l, dt_h = iv.iv_sub(t_lo, t_hi, t0_l, t0_h)
    return iv.iv_sub(s_lo, s_hi, *iv.iv_mul(p_l, p_h, dt_l, dt_h))


# ---------------------------------------------------------------------------
# 1. Stage 0: Pure-NumPy Fast RK4 Explorer (Non-Rigorous Candidate Design ONLY!)
# ---------------------------------------------------------------------------
def _rk4_lorenz_batch(x0, y0, dt=0.004, max_t=10.0):
    B = len(x0)
    x = np.asarray(x0, dtype=np.float64).copy()
    y = np.asarray(y0, dtype=np.float64).copy()
    z = np.full(B, 27.0, dtype=np.float64)
    beta = 8.0 / 3.0
    t_cur = np.zeros(B, dtype=np.float64)
    done = np.zeros(B, dtype=bool)
    min_z = np.full(B, 27.0, dtype=np.float64)
    x_at_minz = x.copy()
    x1 = np.full(B, np.nan)
    y1 = np.full(B, np.nan)
    tau = np.full(B, np.nan)
    phase = np.zeros(B, dtype=np.int8)

    def f(xx, yy, zz):
        return 10.0 * (yy - xx), 28.0 * xx - yy - xx * zz, xx * yy - beta * zz

    for step in range(int(max_t / dt)):
        act = ~done
        if not np.any(act):
            break
        xa, ya, za = x[act], y[act], z[act]
        k1x, k1y, k1z = f(xa, ya, za)
        k2x, k2y, k2z = f(xa + 0.5 * dt * k1x, ya + 0.5 * dt * k1y, za + 0.5 * dt * k1z)
        k3x, k3y, k3z = f(xa + 0.5 * dt * k2x, ya + 0.5 * dt * k2y, za + 0.5 * dt * k2z)
        k4x, k4y, k4z = f(xa + dt * k3x, ya + dt * k3y, za + dt * k3z)
        xn = xa + (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
        yn = ya + (dt / 6.0) * (k1y + 2 * k2y + 2 * k3y + k4y)
        zn = za + (dt / 6.0) * (k1z + 2 * k2z + 2 * k3z + k4z)
        idx = np.where(act)[0]
        upd_min = zn < min_z[idx]
        min_z[idx[upd_min]] = zn[upd_min]
        x_at_minz[idx[upd_min]] = xn[upd_min]
        crossed = (phase[idx] == 1) & (za >= 27.0) & (zn < 27.0)
        if np.any(crossed):
            ic = idx[crossed]
            xc, yc, zc = xa[crossed], ya[crossed], za[crossed]
            h_est = ((27.0 - zc) / (zn[crossed] - zc)) * dt
            for _ in range(3):
                m1x, m1y, m1z = f(xc, yc, zc)
                m2x, m2y, m2z = f(xc + 0.5 * h_est * m1x, yc + 0.5 * h_est * m1y, zc + 0.5 * h_est * m1z)
                m3x, m3y, m3z = f(xc + 0.5 * h_est * m2x, yc + 0.5 * h_est * m2y, zc + 0.5 * h_est * m2z)
                m4x, m4y, m4z = f(xc + h_est * m3x, yc + h_est * m3y, zc + h_est * m3z)
                xe = xc + (h_est / 6.0) * (m1x + 2 * m2x + 2 * m3x + m4x)
                ye = yc + (h_est / 6.0) * (m1y + 2 * m2y + 2 * m3y + m4y)
                ze = zc + (h_est / 6.0) * (m1z + 2 * m2z + 2 * m3z + m4z)
                _, _, fze = f(xe, ye, ze)
                h_est = h_est - (ze - 27.0) / fze
            x1[ic] = xe
            y1[ic] = ye
            tau[ic] = t_cur[ic] + h_est
            done[ic] = True
        still = ~crossed
        ia = idx[still]
        x[ia] = xn[still]
        y[ia] = yn[still]
        z[ia] = zn[still]
        t_cur[ia] += dt
        if step > 5:
            phase[ia] = np.where((phase[ia] == 0) & (zn[still] > 27.0), 1, phase[ia])
    wing = np.where(x_at_minz >= 0.0, 1.0, -1.0)
    return x1, y1, tau, wing


def design_candidate_ribbon():
    poly_t = np.array(
        [
            7.277836659452493e-14,
            -6.209990948479493e-13,
            -1.5578487810532076e-11,
            1.0635090663043704e-10,
            1.531288729204207e-09,
            -8.700986741110202e-09,
            -5.654427954138663e-08,
            1.08314886631709e-07,
            3.5900824206817547e-06,
            -3.822955195269262e-05,
            0.0005937049980031528,
            -0.01159958439677311,
            0.25520718269433473,
            3.062406321713752,
        ]
    )
    poly_p = np.array(
        [
            1.6357770829023925e-17,
            -1.05272342456489e-15,
            -1.1149390357199832e-14,
            4.2231140348431097e-13,
            1.947771363435363e-12,
            -6.410188990783818e-11,
            -1.5773222463557392e-10,
            4.96920015973266e-09,
            7.93760039546738e-09,
            -2.3612334879187643e-07,
            -1.4508845448658013e-07,
            5.5556821961892655e-06,
            4.588219907494806e-05,
            -0.0009906778752482026,
            0.00717404373626529,
            0.011975987095322438,
        ]
    )
    poly_ms = np.array(
        [
            1.009484598411163e-10,
            -8.015693419632227e-10,
            -9.960894195889635e-09,
            4.152704449900807e-08,
            6.191759845523316e-07,
            -2.255245240803845e-06,
            3.892129966759361e-05,
            -0.0009269316222670909,
            0.007178952331328148,
            0.011834334933723767,
        ]
    )
    s_gam = 0.05698579882486854
    dpoly_t = np.polyder(poly_t)
    ddpoly_t = np.polyder(poly_t, 2)
    dpoly_p = np.polyder(poly_p)
    ddpoly_p = np.polyder(poly_p, 2)
    for p in (poly_t, poly_p):
        for a, b, k in zip(p, np.polyder(p), range(len(p) - 1, 0, -1)):
            assert Fraction(a) * k == Fraction(b)
        for a, b, k in zip(p, np.polyder(p, 2), range(len(p) - 1, 1, -1)):
            assert Fraction(a) * k * (k - 1) == Fraction(b)
    s_min, s_max, t_pad = -9.75, 9.45, 0.0030
    # Certified exact domain bounds [sh_min, sh_max] for s_hat on R = [s_min, s_max] x [-t_pad, +t_pad]:
    se_chk = np.linspace(s_min, s_max, 2001)
    pl_chk, ph_chk = poly_iv(poly_p, se_chk[:-1], se_chk[1:])
    p_abs_max = float(np.max(iv.iv_abs_max(pl_chk, ph_chk)))
    sh_pad = iv.up(p_abs_max * t_pad)
    assert sh_pad < 0.001
    assert np.max(iv_abs_max(*poly_iv(dpoly_p, se_chk[:-1], se_chk[1:]))) < 1
    a = poly_iv(poly_t, se_chk[:-1], se_chk[1:])[0]
    b = poly_iv(poly_t, -se_chk[1:], -se_chk[:-1])[0]
    assert np.all(down(a + b) > 2.0)
    domain = se_chk[:-1], se_chk[1:]
    heights = iv_add(*poly_iv(poly_t, *domain), -t_pad, t_pad)
    x = iv_add(*iv_mul(SP_X_LO, SP_X_HI, *domain), *iv_mul(ES_X_LO, ES_X_HI, *heights))
    y = iv_add(*iv_mul(SP_Y_LO, SP_Y_HI, *domain), *iv_mul(ES_Y_LO, ES_Y_HI, *heights))
    assert np.max(iv_mul(*x, *y)[1]) < 72.0
    assert np.max(iv_abs_max(*poly_iv(dpoly_t, *domain))) < 5.0
    assert iv_tan_deg(ALPHA_U_DEG)[0] > 0.03
    sh_min = iv.down(s_min - sh_pad)
    sh_max = iv.up(s_max + sh_pad)

    return {
        "s_min": s_min,
        "s_max": s_max,
        "t_pad": t_pad,
        "sh_min": sh_min,
        "sh_max": sh_max,
        "p_abs_max": p_abs_max,
        "poly_t": poly_t,
        "dpoly_t": dpoly_t,
        "ddpoly_t": ddpoly_t,
        "poly_ms": poly_ms,
        "poly_p": poly_p,
        "dpoly_p": dpoly_p,
        "ddpoly_p": ddpoly_p,
        "s_gam": s_gam,
    }


# ---------------------------------------------------------------------------
# 2. Fast 3D State-Only Point / Fiber-Box Lohner Integrator
# ---------------------------------------------------------------------------
def poincare_return_state_rigorous(
    x0=None, y0=None, init_lohner=None, h_init=0.015625, order=12, max_t=4.0, rib=None
):
    """
    Fast state-only validated Lohner integrator to first downward crossing of Sigma = {z = 27}.
    Supports both point inputs (x0, y0) and thin fiber Lohner boxes `init_lohner`.
    If `rib` is given, also computes narrow Lohner-projected s_hat1 (cancelling (s1, t1) correlation!).
    """
    if init_lohner is not None:
        x_hat, Q, r_lo, r_hi = [np.array(a, dtype=np.float64, copy=True) for a in init_lohner]
        B = x_hat.shape[0]
    else:
        x0 = np.asarray(x0, dtype=np.float64)
        y0 = np.asarray(y0, dtype=np.float64)
        B = len(x0)
        x_hat = np.stack([x0, y0, np.full(B, iv.Z_SEC, dtype=np.float64)], axis=1)
        Q = np.broadcast_to(np.eye(3, dtype=np.float64)[None, :, :], (B, 3, 3)).copy()
        r_lo = np.zeros((B, 3), dtype=np.float64)
        r_hi = np.zeros((B, 3), dtype=np.float64)

    X0_l, X0_h = iv.lohner_hull(x_hat, Q, np.minimum(r_lo, 0.0), np.maximum(r_hi, 0.0))
    F0_l, F0_h = iv.lorenz_F_iv(X0_l, X0_h)
    alive = F0_h[:, 2] < 0.0

    clean = np.ones(B, dtype=bool)
    oldhi = np.full(B, 27.0)
    ok_out = np.zeros(B, dtype=bool)
    x1_lo = np.full(B, np.nan)
    x1_hi = np.full(B, np.nan)
    y1_lo = np.full(B, np.nan)
    y1_hi = np.full(B, np.nan)
    sh1_lo = np.full(B, np.nan)
    sh1_hi = np.full(B, np.nan)
    tau_lo = np.full(B, np.nan)
    tau_hi = np.full(B, np.nan)
    wing_sgn = np.zeros(B, dtype=np.int8)

    phase = np.zeros(B, dtype=np.int8)
    t_lo = np.zeros(B, dtype=np.float64)
    t_hi = np.zeros(B, dtype=np.float64)
    h_cur = np.full(B, h_init, dtype=np.float64)
    min_z_seen = np.full(B, iv.Z_SEC, dtype=np.float64)

    def _d3(al, ah, bl, bh):
        pl, ph = iv.iv_mul(al, ah, bl, bh)
        s01l, s01h = iv.iv_add(pl[:, 0], ph[:, 0], pl[:, 1], ph[:, 1])
        return iv.iv_add(s01l, s01h, pl[:, 2], ph[:, 2])

    for step in range(400):
        active = np.where(alive & (~ok_out) & (t_hi < max_t))[0]
        if len(active) == 0:
            break
        st = iv.lohner_step(
            x_hat[active],
            Q[active],
            r_lo[active],
            r_hi[active],
            h_cur[active],
            order=order,
            compute_var=False,
        )
        ok_s = st["ok"]
        if np.any(~ok_s):
            h_cur[active[~ok_s]] *= 0.5
            alive[active[~ok_s]] &= h_cur[active[~ok_s]] >= 1e-4
        if not np.any(ok_s):
            continue
        idx_g = active[ok_s]
        xh_n = st["x_hat"][ok_s]
        Q_n = st["Q"][ok_s]
        rl_n = st["r_lo"][ok_s]
        rh_n = st["r_hi"][ok_s]
        Xn_lo, Xn_hi = iv.lohner_hull(xh_n, Q_n, rl_n, rh_n)
        zn_lo, zn_hi = Xn_lo[:, 2], Xn_hi[:, 2]

        is_p2 = phase[idx_g] == 2
        crossed = is_p2 & (zn_hi < iv.Z_SEC)
        straddle = is_p2 & (zn_lo <= iv.Z_SEC) & (zn_hi >= iv.Z_SEC)

        for mask, mult in [(crossed, 1.0), (straddle, 2.0)]:
            if np.any(mask):
                ic = idx_g[mask]
                ht = np.minimum(h_cur[ic] * mult, 0.03125)
                st_br = iv.lohner_step(
                    x_hat[ic], Q[ic], r_lo[ic], r_hi[ic], ht, order=order, compute_var=False
                )
                ok_c = st_br["ok"].copy()
                if np.any(ok_c):
                    Xp_l, _ = iv.lohner_hull(x_hat[ic], Q[ic], r_lo[ic], r_hi[ic])
                    _, Xq_h = iv.lohner_hull(st_br["x_hat"], st_br["Q"], st_br["r_lo"], st_br["r_hi"])
                    FY_l, FY_h = iv.lorenz_F_iv(st_br["Y_lo"], st_br["Y_hi"])
                    Fz_l, Fz_h = FY_l[:, 2], FY_h[:, 2]
                    ok_c = ok_c & (Xp_l[:, 2] > iv.Z_SEC) & (Xq_h[:, 2] < iv.Z_SEC) & (Fz_h < 0.0)
                if np.any(ok_c):
                    dt_l = np.zeros(len(ic))
                    dt_h = ht.copy()
                    for _it in range(6):
                        hm = np.where(ok_c, 0.5 * (dt_l + dt_h), 0.0)
                        stm = iv.lohner_step(
                            x_hat[ic], Q[ic], r_lo[ic], r_hi[ic], hm, order=order, compute_var=False
                        )
                        ok_c = ok_c & stm["ok"]
                        if not np.any(ok_c):
                            break
                        Xml, Xmh = iv.lohner_hull(stm["x_hat"], stm["Q"], stm["r_lo"], stm["r_hi"])
                        zml, zmh = iv.iv_sub(Xml[:, 2], Xmh[:, 2], iv.Z_SEC, iv.Z_SEC)
                        ql, qh = iv.iv_div(zml, zmh, Fz_l, Fz_h)
                        dt_l, dt_h = iv.iv_intersect(dt_l, dt_h, *iv.iv_sub(hm, hm, ql, qh))
                        ok_c = ok_c & (dt_l <= dt_h)
                if np.any(ok_c):
                    hs = np.where(ok_c, 0.5 * (dt_l + dt_h), 0.0)
                    sts = iv.lohner_step(
                        x_hat[ic], Q[ic], r_lo[ic], r_hi[ic], hs, order=order, compute_var=False
                    )
                    stlo = iv.lohner_step(
                        x_hat[ic],
                        Q[ic],
                        r_lo[ic],
                        r_hi[ic],
                        np.where(ok_c, dt_l, 0.0),
                        order=order,
                        compute_var=False,
                    )
                    ok_c = ok_c & sts["ok"] & stlo["ok"]
                if np.any(ok_c):
                    Xlo_l, Xlo_h = iv.lohner_hull(stlo["x_hat"], stlo["Q"], stlo["r_lo"], stlo["r_hi"])
                    Yt_l, Yt_h, ok_yt = iv.apriori_state(
                        Xlo_l, Xlo_h, np.where(ok_c, iv.up(dt_h - dt_l), 0.0)
                    )
                    Ft_l, Ft_h = iv.lorenz_F_iv(Yt_l, Yt_h)
                    ok_c = ok_c & ok_yt & (Ft_h[:, 2] < 0.0) & (wing_sgn[ic] != 0)
                if np.any(ok_c):
                    rx_l, rx_h = iv.iv_div(Ft_l[:, 0], Ft_h[:, 0], Ft_l[:, 2], Ft_h[:, 2])
                    ry_l, ry_h = iv.iv_div(Ft_l[:, 1], Ft_h[:, 1], Ft_l[:, 2], Ft_h[:, 2])
                    xhs, Qs, rsl, rsh = sts["x_hat"], sts["Q"], sts["r_lo"], sts["r_hi"]
                    dz0_l, dz0_h = iv.iv_sub(xhs[:, 2], xhs[:, 2], iv.Z_SEC, iv.Z_SEC)
                    c1x_l, c1x_h = iv.iv_sub(xhs[:, 0], xhs[:, 0], *iv.iv_mul(dz0_l, dz0_h, rx_l, rx_h))
                    c1y_l, c1y_h = iv.iv_sub(xhs[:, 1], xhs[:, 1], *iv.iv_mul(dz0_l, dz0_h, ry_l, ry_h))
                    Px_l, Px_h = iv.iv_sub(
                        Qs[:, 0, :],
                        Qs[:, 0, :],
                        *iv.iv_mul(rx_l[:, None], rx_h[:, None], Qs[:, 2, :], Qs[:, 2, :]),
                    )
                    Py_l, Py_h = iv.iv_sub(
                        Qs[:, 1, :],
                        Qs[:, 1, :],
                        *iv.iv_mul(ry_l[:, None], ry_h[:, None], Qs[:, 2, :], Qs[:, 2, :]),
                    )
                    xl_o, xh_o = iv.iv_add(c1x_l, c1x_h, *_d3(Px_l, Px_h, rsl, rsh))
                    yl_o, yh_o = iv.iv_add(c1y_l, c1y_h, *_d3(Py_l, Py_h, rsl, rsh))
                    tl_o, th_o = iv.iv_add(t_lo[ic], t_hi[ic], dt_l, dt_h)
                    ic_ok = ic[ok_c]
                    ok_out[ic_ok] = True
                    x1_lo[ic_ok] = xl_o[ok_c]
                    x1_hi[ic_ok] = xh_o[ok_c]
                    y1_lo[ic_ok] = yl_o[ok_c]
                    y1_hi[ic_ok] = yh_o[ok_c]
                    tau_lo[ic_ok] = tl_o[ok_c]
                    tau_hi[ic_ok] = th_o[ok_c]
                    if rib is not None:
                        # Lohner-projected MVT enclosure of s_hat(s1, t1) = s1 - p(s1)*(t1 - t_0(s1))
                        # Accounts for correlation in (s1, t1)
                        wg_ok = wing_sgn[ic_ok]
                        xfl = np.where(wg_ok < 0, -xh_o[ok_c], xl_o[ok_c])
                        xfh = np.where(wg_ok < 0, -xl_o[ok_c], xh_o[ok_c])
                        yfl = np.where(wg_ok < 0, -yh_o[ok_c], yl_o[ok_c])
                        yfh = np.where(wg_ok < 0, -yl_o[ok_c], yh_o[ok_c])
                        s1l, s1h, t1l, t1h = xy_to_st_iv(xfl, xfh, yfl, yfh)
                        rr = iv_sub(t1l, t1h, *poly_iv(rib["poly_t"], s1l, s1h))
                        orientation = (
                            (rr[0] > -1.0) & (rr[1] < 1.0) & (s1l >= rib["s_min"]) & (s1h <= rib["s_max"])
                        )
                        ok_out[ic_ok] &= orientation
                        # Center point (c1x, c1y) folded by wing_sgn:
                        cxf_l = np.where(wg_ok < 0, -c1x_h[ok_c], c1x_l[ok_c])
                        cxf_h = np.where(wg_ok < 0, -c1x_l[ok_c], c1x_h[ok_c])
                        cyf_l = np.where(wg_ok < 0, -c1y_h[ok_c], c1y_l[ok_c])
                        cyf_h = np.where(wg_ok < 0, -c1y_l[ok_c], c1y_h[ok_c])
                        cs_l, cs_h, ct_l, ct_h = xy_to_st_iv(cxf_l, cxf_h, cyf_l, cyf_h)
                        # Direct value at center:
                        shc_l, shc_h = s_hat_iv(cs_l, cs_h, ct_l, ct_h, rib)
                        s1l, s1h = iv_hull(s1l, s1h, cs_l, cs_h)
                        t1l, t1h = iv_hull(t1l, t1h, ct_l, ct_h)
                        # Gradient of s_hat on box [s1l, s1h] x [t1l, t1h]:
                        # d(s_hat)/ds = 1 - p'(s)*(t - t_0(s)) + p(s)*t_0'(s),  d(s_hat)/dt = -p(s)
                        p1l, p1h = poly_iv(rib["poly_p"], s1l, s1h)
                        dp1l, dp1h = poly_iv(rib["dpoly_p"], s1l, s1h)
                        t01l, t01h = poly_iv(rib["poly_t"], s1l, s1h)
                        dt01l, dt01h = poly_iv(rib["dpoly_t"], s1l, s1h)
                        dt1l, dt1h = iv.iv_sub(t1l, t1h, t01l, t01h)
                        As_l, As_h = iv.iv_add(
                            iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp1l, dp1h, dt1l, dt1h))[0],
                            iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp1l, dp1h, dt1l, dt1h))[1],
                            *iv.iv_mul(p1l, p1h, dt01l, dt01h),
                        )
                        Bt_l, Bt_h = -p1h, -p1l
                        # Convert gradient (As, Bt) from (s, t) to (x_folded, y_folded), then sign-flip by wg_ok:
                        gx_l, gx_h = iv.iv_add(
                            *iv.iv_mul(As_l, As_h, SP_X_LO, SP_X_HI),
                            *iv.iv_mul(Bt_l, Bt_h, ES_X_LO, ES_X_HI),
                        )
                        gy_l, gy_h = iv.iv_add(
                            *iv.iv_mul(As_l, As_h, SP_Y_LO, SP_Y_HI),
                            *iv.iv_mul(Bt_l, Bt_h, ES_Y_LO, ES_Y_HI),
                        )
                        gx_f_l = np.where(wg_ok < 0, -gx_h, gx_l)
                        gx_f_h = np.where(wg_ok < 0, -gx_l, gx_h)
                        gy_f_l = np.where(wg_ok < 0, -gy_h, gy_l)
                        gy_f_h = np.where(wg_ok < 0, -gy_l, gy_h)
                        # Dot (gx_f * Px + gy_f * Py) with r_s
                        Psh_l, Psh_h = iv.iv_add(
                            *iv.iv_mul(gx_f_l[:, None], gx_f_h[:, None], Px_l[ok_c], Px_h[ok_c]),
                            *iv.iv_mul(gy_f_l[:, None], gy_f_h[:, None], Py_l[ok_c], Py_h[ok_c]),
                        )
                        shm_l, shm_h = iv.iv_add(shc_l, shc_h, *_d3(Psh_l, Psh_h, rsl[ok_c], rsh[ok_c]))
                        # Intersect with direct s_hat(s1, t1) (sound!)
                        shd_l, shd_h = s_hat_iv(s1l, s1h, t1l, t1h, rib)
                        shf_l, shf_h = iv.iv_intersect(shm_l, shm_h, shd_l, shd_h)
                        use_mvt = shf_l <= shf_h
                        sh1_lo[ic_ok] = np.where(use_mvt, shf_l, shd_l)
                        sh1_hi[ic_ok] = np.where(use_mvt, shf_h, shd_h)
                ic_bad = ic[~ok_c]
                if len(ic_bad) > 0:
                    h_cur[ic_bad] *= 0.5
                    alive[ic_bad] &= h_cur[ic_bad] >= 1e-4

        adv = (~crossed) & (~straddle)
        if np.any(adv):
            ia_pre = idx_g[adv]
            Y_adv_lo = st["Y_lo"][ok_s][adv, 2]
            bad_p2 = (phase[ia_pre] == 2) & (Y_adv_lo <= iv.Z_SEC)
            if np.any(bad_p2):
                ib = ia_pre[bad_p2]
                h_cur[ib] *= 0.5
                alive[ib] &= h_cur[ib] >= 1e-4
                adv = adv.copy()
                adv[np.where(adv)[0][bad_p2]] = False
        if np.any(adv):
            ia = idx_g[adv]
            aa = st["Y_lo"][ok_s][adv]
            bb = st["Y_hi"][ok_s][adv]
            clean[ia] &= no_return(aa, bb, oldhi[ia], False)
            oldhi[ia] = Xn_hi[adv, 2]
            x_hat[ia] = xh_n[adv]
            Q[ia] = Q_n[adv]
            r_lo[ia] = rl_n[adv]
            r_hi[ia] = rh_n[adv]
            t_lo[ia], t_hi[ia] = iv.iv_add(t_lo[ia], t_hi[ia], h_cur[ia], h_cur[ia])
            za_hi = zn_hi[adv]
            za_lo = zn_lo[adv]
            xa_lo = Xn_lo[adv, 0]
            xa_hi = Xn_hi[adv, 0]
            lower = za_hi < min_z_seen[ia]
            if np.any(lower):
                il = ia[lower]
                min_z_seen[il] = za_hi[lower]
                wing_sgn[il] = np.where(xa_lo[lower] > 0.0, 1, np.where(xa_hi[lower] < 0.0, -1, 0))
            p_ia = phase[ia]
            p_ia = np.where((p_ia == 0) & (za_hi < iv.Z_SEC - 0.5), 1, p_ia)
            p_ia = np.where((p_ia == 1) & (za_lo > iv.Z_SEC), 2, p_ia)
            phase[ia] = p_ia

    ok_out &= clean
    return {
        "ok": ok_out,
        "x1_lo": x1_lo,
        "x1_hi": x1_hi,
        "y1_lo": y1_lo,
        "y1_hi": y1_hi,
        "sh1_lo": sh1_lo,
        "sh1_hi": sh1_hi,
        "tau_lo": tau_lo,
        "tau_hi": tau_hi,
        "wing_sgn": wing_sgn,
    }


# ---------------------------------------------------------------------------
# 3. Stage 1 Helpers: Trapping, Cones, Exact s_hat Derivative & Unstable Curvature
# ---------------------------------------------------------------------------
def _cone_slope_bounds(m0_l, m0_h, tb_l, tb_h):
    prod_l, prod_h = iv.iv_mul(m0_l, m0_h, tb_l, tb_h)
    lo_l, _ = iv.iv_div(*iv.iv_sub(m0_l, m0_h, tb_l, tb_h), *iv.iv_add(1.0, 1.0, prod_l, prod_h))
    _, hi_h = iv.iv_div(*iv.iv_add(m0_l, m0_h, tb_l, tb_h), *iv.iv_sub(1.0, 1.0, prod_l, prod_h))
    return lo_l, hi_h


def _verify_rect_covered(za, zb, va, vb, z_lo, z_hi, v_lo, v_hi):
    """Exact 2D coverage verifier: returns True iff union of [z_lo[i], z_hi[i]] x [v_lo[i], v_hi[i]] covers [za, zb] x [va, vb]."""
    if len(z_lo) == 0:
        return False
    zs = [za, zb]
    for k in range(len(z_lo)):
        if za < z_lo[k] < zb:
            zs.append(float(z_lo[k]))
        if za < z_hi[k] < zb:
            zs.append(float(z_hi[k]))
    zs = sorted(set(zs))
    for p in range(len(zs) - 1):
        z0, z1 = zs[p], zs[p + 1]
        if z1 <= z0:
            continue
        segs = []
        for k in range(len(z_lo)):
            if z_lo[k] <= z0 and z_hi[k] >= z1 and v_hi[k] >= va and v_lo[k] <= vb:
                segs.append((float(v_lo[k]), float(v_hi[k])))
        if not segs:
            return False
        segs.sort()
        cur = va
        for a, b in segs:
            if a > cur:
                return False
            if b > cur:
                cur = b
            if cur >= vb:
                break
        if cur < vb:
            return False
    return True


def _check_boxes_trapping_and_cones(
    s_lo,
    s_hi,
    dt_rel_lo,
    dt_rel_hi,
    s1_lo,
    s1_hi,
    t1_lo,
    t1_hi,
    Jst_lo,
    Jst_hi,
    rib,
    alpha_u_deg=8.0,
    alpha_s_deg=6.0,
    s1_c_lo=None,
    s1_c_hi=None,
    t1_c_lo=None,
    t1_c_hi=None,
    xh_c=None,
):
    """
    Rigorous verification of trapping in R, forward C^u, backward C^s, coboundary-invariant phi_w,
    and EXACT 1D explicit-foliation derivative Phi'(s_hat) along any curve in C^u
    """
    B = len(s_lo)
    in_s = (s1_lo >= rib["s_min"] + 0.02) & (s1_hi <= rib["s_max"] - 0.02)
    if s1_c_lo is not None and xh_c is not None:
        # Exact MVT enclosure of r(s, t) = t_1(s, t) - t_0(s_1(s, t)) around the ACTUAL integrated center xh_c
        s_c_l, s_c_h, t_c_l, t_c_h = xy_to_st_iv(xh_c[:, 0], xh_c[:, 0], xh_c[:, 1], xh_c[:, 1])
        t0c_in_l, t0c_in_h = poly_iv(rib["poly_t"], s_c_l, s_c_h)
        dtc_in_l, dtc_in_h = iv.iv_sub(t_c_l, t_c_h, t0c_in_l, t0c_in_h)
        t0c_l, t0c_h = poly_iv(rib["poly_t"], s1_c_lo, s1_c_hi)
        res_c_l, res_c_h = iv.iv_sub(t1_c_lo, t1_c_hi, t0c_l, t0c_h)
        dt0c_l, dt0c_h = poly_iv(rib["dpoly_t"], s1_c_lo, s1_c_hi)
        ddt0_l, ddt0_h = poly_iv(rib["ddpoly_t"], s1_lo, s1_hi)
        a0l, a0h = iv.iv_sub(
            Jst_lo[:, 1, 0], Jst_hi[:, 1, 0], *iv.iv_mul(dt0c_l, dt0c_h, Jst_lo[:, 0, 0], Jst_hi[:, 0, 0])
        )
        a1l, a1h = iv.iv_sub(
            Jst_lo[:, 1, 1], Jst_hi[:, 1, 1], *iv.iv_mul(dt0c_l, dt0c_h, Jst_lo[:, 0, 1], Jst_hi[:, 0, 1])
        )
        mu_c_l, mu_c_h = poly_iv(rib["dpoly_t"], s_c_l, s_c_h)
        dsl, dsh = iv.iv_sub(s_lo, s_hi, s_c_l, s_c_h)
        dd0_l, dd0_h = poly_iv(rib["ddpoly_t"], np.minimum(s_lo, s_c_l), np.maximum(s_hi, s_c_h))
        ds_max = iv.iv_abs_max(dsl, dsh)
        q0 = iv.up(0.5 * iv.iv_abs_max(dd0_l, dd0_h) * iv.up(ds_max * ds_max))
        reml, remh = iv.iv_sub(dt_rel_lo, dt_rel_hi, dtc_in_l, dtc_in_h)
        reml = iv.down(reml - q0)
        remh = iv.up(remh + q0)
        c_ds_l, c_ds_h = iv.iv_add(a0l, a0h, *iv.iv_mul(mu_c_l, mu_c_h, a1l, a1h))
        lin_l, lin_h = iv.iv_add(*iv.iv_mul(c_ds_l, c_ds_h, dsl, dsh), *iv.iv_mul(a1l, a1h, reml, remh))
        ds1_max = np.maximum(iv.up(s1_hi - s1_c_lo), iv.up(s1_c_hi - s1_lo))
        quad_max = iv.up(0.5 * iv.iv_abs_max(ddt0_l, ddt0_h) * iv.up(ds1_max * ds1_max))
        res_l = iv.down(iv.down(res_c_l + lin_l) - quad_max)
        res_h = iv.up(iv.up(res_c_h + lin_h) + quad_max)
        t0d_l, t0d_h = poly_iv(rib["poly_t"], s1_lo, s1_hi)
        rd_l, rd_h = iv.iv_sub(t1_lo, t1_hi, t0d_l, t0d_h)
        res_l, res_h = iv.iv_intersect(res_l, res_h, rd_l, rd_h)
    else:
        t0d_l, t0d_h = poly_iv(rib["poly_t"], s1_lo, s1_hi)
        res_l, res_h = iv.iv_sub(t1_lo, t1_hi, t0d_l, t0d_h)
    in_t = (res_l >= -rib["t_pad"]) & (res_h <= rib["t_pad"]) & (res_l <= res_h)
    trapped = in_s & in_t

    tan_au_l, tan_au_h = iv.iv_tan_deg(alpha_u_deg)
    mu0_l, mu0_h = poly_iv(rib["dpoly_t"], s_lo, s_hi)
    cu_in_l, cu_in_h = _cone_slope_bounds(mu0_l, mu0_h, tan_au_l, tan_au_h)
    vs_l, vs_h = iv.iv_add(
        Jst_lo[:, 0, 0], Jst_hi[:, 0, 0], *iv.iv_mul(Jst_lo[:, 0, 1], Jst_hi[:, 0, 1], cu_in_l, cu_in_h)
    )
    vt_l, vt_h = iv.iv_add(
        Jst_lo[:, 1, 0], Jst_hi[:, 1, 0], *iv.iv_mul(Jst_lo[:, 1, 1], Jst_hi[:, 1, 1], cu_in_l, cu_in_h)
    )
    ok_vs = (vs_l > 0.0) | (vs_h < 0.0)
    mu1_l = np.full(B, np.nan)
    mu1_h = np.full(B, np.nan)
    if np.any(ok_vs):
        mu1_l[ok_vs], mu1_h[ok_vs] = iv.iv_div(vt_l[ok_vs], vt_h[ok_vs], vs_l[ok_vs], vs_h[ok_vs])
    mu1_0_l, mu1_0_h = poly_iv(rib["dpoly_t"], s1_lo, s1_hi)
    _, tgt_u_lo_max = iv.iv_div(
        *iv.iv_sub(mu1_0_h, mu1_0_h, tan_au_l, tan_au_h),
        *iv.iv_add(1.0, 1.0, *iv.iv_mul(mu1_0_h, mu1_0_h, tan_au_l, tan_au_h)),
    )
    tgt_u_hi_min, _ = iv.iv_div(
        *iv.iv_add(mu1_0_l, mu1_0_l, tan_au_l, tan_au_h),
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(mu1_0_l, mu1_0_l, tan_au_l, tan_au_h)),
    )
    cu_ok = ok_vs & (mu1_l >= tgt_u_lo_max) & (mu1_h <= tgt_u_hi_min)

    tan_as_l, tan_as_h = iv.iv_tan_deg(alpha_s_deg)
    ms1_0_l, ms1_0_h = poly_iv(rib["poly_ms"], s1_lo, s1_hi)
    cs1_l, cs1_h = _cone_slope_bounds(ms1_0_l, ms1_0_h, tan_as_l, tan_as_h)
    num_l, num_h = iv.iv_sub(
        *iv.iv_mul(cs1_l, cs1_h, Jst_lo[:, 1, 1], Jst_hi[:, 1, 1]), Jst_lo[:, 0, 1], Jst_hi[:, 0, 1]
    )
    den_l, den_h = iv.iv_sub(
        Jst_lo[:, 0, 0], Jst_hi[:, 0, 0], *iv.iv_mul(cs1_l, cs1_h, Jst_lo[:, 1, 0], Jst_hi[:, 1, 0])
    )
    ok_den = (den_l > 0.0) | (den_h < 0.0)
    ms_ref_l = np.full(B, np.nan)
    ms_ref_h = np.full(B, np.nan)
    if np.any(ok_den):
        ms_ref_l[ok_den], ms_ref_h[ok_den] = iv.iv_div(
            num_l[ok_den], num_h[ok_den], den_l[ok_den], den_h[ok_den]
        )
    ms0_l, ms0_h = poly_iv(rib["poly_ms"], s_lo, s_hi)
    _, tgt_s_lo_max = iv.iv_div(
        *iv.iv_sub(ms0_h, ms0_h, tan_as_l, tan_as_h),
        *iv.iv_add(1.0, 1.0, *iv.iv_mul(ms0_h, ms0_h, tan_as_l, tan_as_h)),
    )
    tgt_s_hi_min, _ = iv.iv_div(
        *iv.iv_add(ms0_l, ms0_l, tan_as_l, tan_as_h),
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(ms0_l, ms0_l, tan_as_l, tan_as_h)),
    )
    cs_ok = ok_den & (ms_ref_l >= tgt_s_lo_max) & (ms_ref_h <= tgt_s_hi_min)

    # Exact orthogonal (w, e_s) cancellation for 2D coboundary-invariant expansion phi_w
    c0_l, c0_h = iv.iv_sub(
        Jst_lo[:, 0, 0], Jst_hi[:, 0, 0], *iv.iv_mul(ms1_0_l, ms1_0_h, Jst_lo[:, 1, 0], Jst_hi[:, 1, 0])
    )
    c1_l, c1_h = iv.iv_sub(
        Jst_lo[:, 0, 1], Jst_hi[:, 0, 1], *iv.iv_mul(ms1_0_l, ms1_0_h, Jst_lo[:, 1, 1], Jst_hi[:, 1, 1])
    )
    Aw_l, Aw_h = iv.iv_sub(c0_l, c0_h, *iv.iv_mul(ms0_l, ms0_h, c1_l, c1_h))
    Bw_l, Bw_h = iv.iv_add(*iv.iv_mul(ms0_l, ms0_h, c0_l, c0_h), c1_l, c1_h)
    n2_l, n2_h = iv.iv_add(1.0, 1.0, *iv.iv_mul(ms0_l, ms0_h, ms0_l, ms0_h))
    den_w_l, den_w_h = iv.iv_sub(1.0, 1.0, *iv.iv_mul(ms0_l, ms0_h, cu_in_l, cu_in_h))
    num_r_l, num_r_h = iv.iv_add(ms0_l, ms0_h, cu_in_l, cu_in_h)
    ok_den_w = ok_vs & (den_w_l > 0.1)
    phi_l = np.full(B, np.nan)
    phi_h = np.full(B, np.nan)
    ok_w = np.zeros(B, dtype=bool)
    if np.any(ok_den_w):
        rl, rh = iv.iv_div(num_r_l[ok_den_w], num_r_h[ok_den_w], den_w_l[ok_den_w], den_w_h[ok_den_w])
        num_e_l, num_e_h = iv.iv_add(
            Aw_l[ok_den_w], Aw_h[ok_den_w], *iv.iv_mul(rl, rh, Bw_l[ok_den_w], Bw_h[ok_den_w])
        )
        ex_l, ex_h = iv.iv_div(num_e_l, num_e_h, n2_l[ok_den_w], n2_h[ok_den_w])
        pos_e = (ex_l > 0.0) | (ex_h < 0.0)
        idx_ow = np.where(ok_den_w)[0][pos_e]
        ok_w[idx_ow] = True
        aex_l = np.where(ex_l[pos_e] > 0.0, ex_l[pos_e], -ex_h[pos_e])
        aex_h = np.where(ex_l[pos_e] > 0.0, ex_h[pos_e], -ex_l[pos_e])
        phi_l[idx_ow], phi_h[idx_ow] = iv.iv_log(aex_l, aex_h)

    # Projected 1D derivative |Phi_alpha'(s_hat)| = |(A1*s1' + B1*t1') / (A0 + B0*t')|
    # over ALL unstable slopes t' in [cu_in_l, cu_in_h] and ALL |dt| <= t_pad
    p0_l, p0_h = poly_iv(rib["poly_p"], s_lo, s_hi)
    dp0_l, dp0_h = poly_iv(rib["dpoly_p"], s_lo, s_hi)
    p1_l, p1_h = poly_iv(rib["poly_p"], s1_lo, s1_hi)
    dp1_l, dp1_h = poly_iv(rib["dpoly_p"], s1_lo, s1_hi)
    # A0 = 1 - p0' * dt_rel + p0 * mu0, B0 = -p0
    A0_l, A0_h = iv.iv_add(
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp0_l, dp0_h, dt_rel_lo, dt_rel_hi)),
        *iv.iv_mul(p0_l, p0_h, mu0_l, mu0_h),
    )
    B0_l, B0_h = -p0_h, -p0_l
    # A1 = 1 - p1' * res + p1 * mu1_0, B1 = -p1 (on trapped boxes res in [-t_pad, +t_pad])
    res_use_l = np.where(trapped, res_l, -rib["t_pad"])
    res_use_h = np.where(trapped, res_h, +rib["t_pad"])
    A1_l, A1_h = iv.iv_add(
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp1_l, dp1_h, res_use_l, res_use_h)),
        *iv.iv_mul(p1_l, p1_h, mu1_0_l, mu1_0_h),
    )
    B1_l, B1_h = -p1_h, -p1_l
    # Numerator: (A1*J00 + B1*J10) + (A1*J01 + B1*J11) * t' = k0 + k1 * t'
    k0_l, k0_h = iv.iv_add(
        *iv.iv_mul(A1_l, A1_h, Jst_lo[:, 0, 0], Jst_hi[:, 0, 0]),
        *iv.iv_mul(B1_l, B1_h, Jst_lo[:, 1, 0], Jst_hi[:, 1, 0]),
    )
    k1_l, k1_h = iv.iv_add(
        *iv.iv_mul(A1_l, A1_h, Jst_lo[:, 0, 1], Jst_hi[:, 0, 1]),
        *iv.iv_mul(B1_l, B1_h, Jst_lo[:, 1, 1], Jst_hi[:, 1, 1]),
    )
    # Exact Mobius decomposition of (k0 + k1*mu) / (A0 + B0*mu) = (k0*A0 + k1*B0)/(A0^2+B0^2) + ((k1*A0 - k0*B0)/(A0^2+B0^2)) * ...
    # Even simpler & exact: for any fixed (k0, k1, A0, B0) with A0 + B0*mu > 0, (k0 + k1*mu)/(A0 + B0*mu) is monotone in mu,
    # so its range over mu in [cu_in_l, cu_in_h] is enclosed by hull of evaluations at mu = cu_in_l and mu = cu_in_h
    # Check denominator A0 + B0*mu > 0.2 across all [cu_in_l, cu_in_h]
    sh0p_l, sh0p_h = iv.iv_add(A0_l, A0_h, *iv.iv_mul(B0_l, B0_h, cu_in_l, cu_in_h))
    ok_d0 = sh0p_l > 0.2
    df1_l = np.full(B, np.nan)
    df1_h = np.full(B, np.nan)
    ok_1d = np.zeros(B, dtype=bool)
    if np.any(ok_d0):
        # Evaluate Mobius function at both endpoints mu = cu_in_l and mu = cu_in_h
        nA_l, nA_h = iv.iv_add(
            k0_l[ok_d0], k0_h[ok_d0], *iv.iv_mul(k1_l[ok_d0], k1_h[ok_d0], cu_in_l[ok_d0], cu_in_l[ok_d0])
        )
        dA_l, dA_h = iv.iv_add(
            A0_l[ok_d0], A0_h[ok_d0], *iv.iv_mul(B0_l[ok_d0], B0_h[ok_d0], cu_in_l[ok_d0], cu_in_l[ok_d0])
        )
        qA_l, qA_h = iv.iv_div(nA_l, nA_h, dA_l, dA_h)
        nB_l, nB_h = iv.iv_add(
            k0_l[ok_d0], k0_h[ok_d0], *iv.iv_mul(k1_l[ok_d0], k1_h[ok_d0], cu_in_h[ok_d0], cu_in_h[ok_d0])
        )
        dB_l, dB_h = iv.iv_add(
            A0_l[ok_d0], A0_h[ok_d0], *iv.iv_mul(B0_l[ok_d0], B0_h[ok_d0], cu_in_h[ok_d0], cu_in_h[ok_d0])
        )
        qB_l, qB_h = iv.iv_div(nB_l, nB_h, dB_l, dB_h)
        q_l, q_h = iv.iv_hull(qA_l, qA_h, qB_l, qB_h)
        pos_q = ((q_l > 0.0) | (q_h < 0.0)) & ok_w[ok_d0]
        idx_o1 = np.where(ok_d0)[0][pos_q]
        ok_1d[idx_o1] = True
        df1_l[idx_o1] = np.where(q_l[pos_q] > 0.0, q_l[pos_q], -q_h[pos_q])
        df1_h[idx_o1] = np.where(q_l[pos_q] > 0.0, q_h[pos_q], -q_l[pos_q])

    return {
        "trapped": trapped,
        "cu_ok": cu_ok,
        "cs_ok": cs_ok,
        "ok_w": ok_w,
        "ok_1d": ok_1d,
        "res_l": res_l,
        "res_h": res_h,
        "ms_ref_l": ms_ref_l,
        "ms_ref_h": ms_ref_h,
        "phi_l": phi_l,
        "phi_h": phi_h,
        "df1_l": df1_l,
        "df1_h": df1_h,
    }


ALPHA_U_DEG = 4.5


def _make_us_basis_B0(sm, rib):
    """Build exact float64 (v_u, v_s) tangent basis B0 (B, 2, 2) in (x, y) coordinates at centers sm."""
    sm = np.asarray(sm, dtype=np.float64)
    mu_m = np.polyval(rib["dpoly_t"], sm)
    ms_m = np.polyval(rib["poly_ms"], sm)
    B0 = np.empty((len(sm), 2, 2), dtype=np.float64)
    B0[:, 0, 0] = SP_MID[0] + mu_m * ES_MID[0]
    B0[:, 1, 0] = SP_MID[1] + mu_m * ES_MID[1]
    B0[:, 0, 1] = ms_m * SP_MID[0] + ES_MID[0]
    B0[:, 1, 1] = ms_m * SP_MID[1] + ES_MID[1]
    return B0


def _j_st_xi_to_jst_iv(J_xi_lo, J_xi_hi, B0):
    """Exact interval conversion J_st = J_st_xi @ (B0^{-1} @ [SP, ES]) from (v_u, v_s) basis to (s, t)."""
    b00, b01 = B0[:, 0, 0], B0[:, 0, 1]
    b10, b11 = B0[:, 1, 0], B0[:, 1, 1]
    det_l, det_h = iv.iv_sub(*iv.iv_mul(b00, b00, b11, b11), *iv.iv_mul(b01, b01, b10, b10))
    # T = B0^{-1} @ [SP, ES] (shape (B, 2, 2))
    # col 0 = B0^{-1} @ SP, col 1 = B0^{-1} @ ES
    t00_l, t00_h = iv.iv_div(
        *iv.iv_sub(*iv.iv_mul(b11, b11, SP_X_LO, SP_X_HI), *iv.iv_mul(b01, b01, SP_Y_LO, SP_Y_HI)),
        det_l,
        det_h,
    )
    t10_l, t10_h = iv.iv_div(
        *iv.iv_sub(*iv.iv_mul(b00, b00, SP_Y_LO, SP_Y_HI), *iv.iv_mul(b10, b10, SP_X_LO, SP_X_HI)),
        det_l,
        det_h,
    )
    t01_l, t01_h = iv.iv_div(
        *iv.iv_sub(*iv.iv_mul(b11, b11, ES_X_LO, ES_X_HI), *iv.iv_mul(b01, b01, ES_Y_LO, ES_Y_HI)),
        det_l,
        det_h,
    )
    t11_l, t11_h = iv.iv_div(
        *iv.iv_sub(*iv.iv_mul(b00, b00, ES_Y_LO, ES_Y_HI), *iv.iv_mul(b10, b10, ES_X_LO, ES_X_HI)),
        det_l,
        det_h,
    )
    Jst_l = np.empty_like(J_xi_lo)
    Jst_h = np.empty_like(J_xi_hi)
    for a in range(2):
        Jst_l[:, a, 0], Jst_h[:, a, 0] = iv.iv_add(
            *iv.iv_mul(J_xi_lo[:, a, 0], J_xi_hi[:, a, 0], t00_l, t00_h),
            *iv.iv_mul(J_xi_lo[:, a, 1], J_xi_hi[:, a, 1], t10_l, t10_h),
        )
        Jst_l[:, a, 1], Jst_h[:, a, 1] = iv.iv_add(
            *iv.iv_mul(J_xi_lo[:, a, 0], J_xi_hi[:, a, 0], t01_l, t01_h),
            *iv.iv_mul(J_xi_lo[:, a, 1], J_xi_hi[:, a, 1], t11_l, t11_h),
        )
    return Jst_l, Jst_h


def _d2_us_along_cone_iv(B0, D2_us_lo, D2_us_hi, cu_l, cu_h):
    """
    Exact directional 2nd derivative D^2 R_st[(1, t'), (1, t')] for all t' in [cu_l, cu_h]
    directly from D2_us = D^2 R_st[B0, B0] without rotating through (s, t) cross-terms
    """
    vx_l, vx_h = iv.iv_add(SP_X_LO, SP_X_HI, *iv.iv_mul(cu_l, cu_h, ES_X_LO, ES_X_HI))
    vy_l, vy_h = iv.iv_add(SP_Y_LO, SP_Y_HI, *iv.iv_mul(cu_l, cu_h, ES_Y_LO, ES_Y_HI))
    b00, b01 = B0[:, 0, 0], B0[:, 0, 1]
    b10, b11 = B0[:, 1, 0], B0[:, 1, 1]
    det_l, det_h = iv.iv_sub(*iv.iv_mul(b00, b00, b11, b11), *iv.iv_mul(b01, b01, b10, b10))
    al_l, al_h = iv.iv_div(
        *iv.iv_sub(*iv.iv_mul(b11, b11, vx_l, vx_h), *iv.iv_mul(b01, b01, vy_l, vy_h)), det_l, det_h
    )
    be_l, be_h = iv.iv_div(
        *iv.iv_sub(*iv.iv_mul(b00, b00, vy_l, vy_h), *iv.iv_mul(b10, b10, vx_l, vx_h)), det_l, det_h
    )
    a2_l, a2_h = iv.iv_mul(al_l, al_h, al_l, al_h)
    b2_l, b2_h = iv.iv_mul(be_l, be_h, be_l, be_h)
    ab2_l, ab2_h = iv.iv_scale_pos(2.0, *iv.iv_mul(al_l, al_h, be_l, be_h))
    d2s_l, d2s_h = iv.iv_add(
        *iv.iv_add(
            *iv.iv_mul(a2_l, a2_h, D2_us_lo[:, 0, 0], D2_us_hi[:, 0, 0]),
            *iv.iv_mul(ab2_l, ab2_h, D2_us_lo[:, 0, 1], D2_us_hi[:, 0, 1]),
        ),
        *iv.iv_mul(b2_l, b2_h, D2_us_lo[:, 0, 2], D2_us_hi[:, 0, 2]),
    )
    d2t_l, d2t_h = iv.iv_add(
        *iv.iv_add(
            *iv.iv_mul(a2_l, a2_h, D2_us_lo[:, 1, 0], D2_us_hi[:, 1, 0]),
            *iv.iv_mul(ab2_l, ab2_h, D2_us_lo[:, 1, 1], D2_us_hi[:, 1, 1]),
        ),
        *iv.iv_mul(b2_l, b2_h, D2_us_lo[:, 1, 2], D2_us_hi[:, 1, 2]),
    )
    return d2s_l, d2s_h, d2t_l, d2t_h


def _compute_ku_rhs_and_d2_on_boxes(
    s_lo, s_hi, s1_lo, s1_hi, B0, Jst_lo, Jst_hi, D2_us_lo, D2_us_hi, det_hi, rib, alpha_u_deg=ALPHA_U_DEG
):
    """
    Compute exact unstable-curve curvature map parameters on 2D C^2 boxes:
      |t1''(s1)| <= contr_u * |t''(s)| + Ku_rhs,
    AND exact directional D^2 R_s[v, v], D^2 R_t[v, v] for all v = (1, t') in C^u directly in (v_u, v_s) basis
    """
    tan_au_l, tan_au_h = iv.iv_tan_deg(alpha_u_deg)
    mu0_l, mu0_h = poly_iv(rib["dpoly_t"], s_lo, s_hi)
    cu_l, cu_h = _cone_slope_bounds(mu0_l, mu0_h, tan_au_l, tan_au_h)
    s1p_l, s1p_h = iv.iv_add(
        Jst_lo[:, 0, 0], Jst_hi[:, 0, 0], *iv.iv_mul(Jst_lo[:, 0, 1], Jst_hi[:, 0, 1], cu_l, cu_h)
    )
    t1p_l, t1p_h = iv.iv_add(
        Jst_lo[:, 1, 0], Jst_hi[:, 1, 0], *iv.iv_mul(Jst_lo[:, 1, 1], Jst_hi[:, 1, 1], cu_l, cu_h)
    )
    s1p_lo = np.minimum(np.abs(s1p_l), np.abs(s1p_h))
    assert np.all((s1p_l > 0.0) | (s1p_h < 0.0)) and np.all(s1p_lo > 0.5), (
        f"s1p_lo too small: {np.min(s1p_lo)}"
    )

    d2s_l, d2s_h, d2t_l, d2t_h = _d2_us_along_cone_iv(B0, D2_us_lo, D2_us_hi, cu_l, cu_h)

    # |s1' * d2t - t1' * d2s| / |s1'|^3
    num_l, num_h = iv.iv_sub(*iv.iv_mul(s1p_l, s1p_h, d2t_l, d2t_h), *iv.iv_mul(t1p_l, t1p_h, d2s_l, d2s_h))
    s1p3_lo = iv.down(s1p_lo * iv.down(s1p_lo * s1p_lo))
    Ku_rhs = iv.up(iv.iv_abs_max(num_l, num_h) / s1p3_lo)
    contr_u = iv.up(det_hi / s1p3_lo)
    return Ku_rhs, contr_u, d2s_l, d2s_h, d2t_l, d2t_h


# ---------------------------------------------------------------------------
# 4. Stage 1A + 1C Shared Exit-Wall C^2 Table & Core / Bulk / Collar Certification
# ---------------------------------------------------------------------------
def _build_exit_wall_table_c2(
    z_max_core, v_max_core, z_col_lo, z_col_hi, v_col_lo, v_col_hi, rib, sad, k1_core=None
):
    """
    Build ONE certified C^2 exit-wall table covering:
      - Core region:   z in [0, z_max_core], |v| <= v_max_core
      - Collar region: exact (z, v) envelope of all Stage-1C collar wall arrivals
    Returns sorted table + core-subset mask.
    """
    t0 = time.time()
    z_top = iv.up(max(z_max_core, float(np.max(z_col_hi))) + 0.05)
    nz_core = 160
    nz_col = 480
    ze_core = np.linspace(0.0, z_max_core, nz_core + 1)
    ze_col = np.linspace(z_max_core, z_top, nz_col + 1)
    ze = np.concatenate([ze_core[:-1], ze_col])
    nz_tot = len(ze) - 1

    zl_list, zh_list, vl_list, vh_list = [], [], [], []
    for k in range(nz_tot):
        za, zb = ze[k], ze[k + 1]
        # Find exact v envelope needed for this z-bin (union of core and overlapping collar boxes!)
        vlo = np.inf
        vhi = -np.inf
        if za < z_max_core:
            vlo = min(vlo, -v_max_core)
            vhi = max(vhi, +v_max_core)
        ov = (z_col_hi >= za - 1e-9) & (z_col_lo <= zb + 1e-9)
        if np.any(ov):
            vlo = min(vlo, float(np.min(v_col_lo[ov])) - 0.001)
            vhi = max(vhi, float(np.max(v_col_hi[ov])) + 0.001)
        if not np.isfinite(vlo):
            continue
        nv = 2 if (vhi - vlo) > 0.018 else 1
        ve = np.linspace(vlo, vhi, nv + 1)
        for j in range(nv):
            zl_list.append(za)
            zh_list.append(zb)
            vl_list.append(ve[j])
            vh_list.append(ve[j + 1])

    pw_zl = np.array(zl_list, dtype=np.float64)
    pw_zh = np.array(zh_list, dtype=np.float64)
    pw_vl = np.array(vl_list, dtype=np.float64)
    pw_vh = np.array(vh_list, dtype=np.float64)
    tan_au_l, tan_au_h = iv.iv_tan_deg(ALPHA_U_DEG)
    k1_use = sad["kap1"] if k1_core is None else k1_core

    tiles = []
    for depth in range(5):
        if len(pw_zl) == 0:
            break
        t_d = time.time()
        n_tot = len(pw_zl)
        n_good = 0
        nzl, nzh, nvl, nvh = [], [], [], []
        for i0 in range(0, n_tot, 450):
            i1 = min(n_tot, i0 + 450)
            zl_b, zh_b = pw_zl[i0:i1], pw_zh[i0:i1]
            vl_b, vh_b = pw_vl[i0:i1], pw_vh[i0:i1]
            rw = oc.exit_wall_to_sigma_c2(zl_b, zh_b, vl_b, vh_b, r_u=0.5, order=8)
            ok = rw["ok"].copy()
            s1l, s1h, t1l, t1h = xy_to_st_iv(rw["x1_lo"], rw["x1_hi"], rw["y1_lo"], rw["y1_hi"])
            t0l, t0h = poly_iv(rib["poly_t"], s1l, s1h)
            rtl, rth = iv.iv_sub(t1l, t1h, t0l, t0h)
            L3_l, L3_h = _left_xy_to_st_iv(rw["DR_lo"], rw["DR_hi"])
            D2w_l, D2w_h = _left_d2_xy_to_st_iv(rw["D2R_lo"], rw["D2R_hi"])
            # Only core tiles need direct exit-wall trapping & core cone check (collar checks trapping AFTER composing st1 o wtab!)
            is_core = zl_b < z_max_core
            tr_ok = ok & (s1l >= rib["s_min"] + 0.02) & (s1h <= rib["s_max"] - 0.02)
            if np.any(is_core & tr_ok):
                ic_m = np.where(is_core & tr_ok)[0]
                zm_c = 0.5 * (zl_b[ic_m] + zh_b[ic_m])
                vm_c = 0.5 * (vl_b[ic_m] + vh_b[ic_m])
                rwm = oc.exit_wall_to_sigma_rigorous(zm_c, zm_c, vm_c, vm_c, r_u=0.5, order=8)
                ok_m = rwm["ok"]
                s1cl, s1ch, t1cl, t1ch = xy_to_st_iv(rwm["x1_lo"], rwm["x1_hi"], rwm["y1_lo"], rwm["y1_hi"])
                t0cl, t0ch = poly_iv(rib["poly_t"], s1cl, s1ch)
                res_cl, res_ch = iv.iv_sub(t1cl, t1ch, t0cl, t0ch)
                dt0cl, dt0ch = poly_iv(rib["dpoly_t"], s1cl, s1ch)
                ddt0l, ddt0h = poly_iv(rib["ddpoly_t"], s1l[ic_m], s1h[ic_m])
                a0l, a0h = iv.iv_sub(
                    L3_l[ic_m, 1, 0],
                    L3_h[ic_m, 1, 0],
                    *iv.iv_mul(dt0cl, dt0ch, L3_l[ic_m, 0, 0], L3_h[ic_m, 0, 0]),
                )
                a1l, a1h = iv.iv_sub(
                    L3_l[ic_m, 1, 1],
                    L3_h[ic_m, 1, 1],
                    *iv.iv_mul(dt0cl, dt0ch, L3_l[ic_m, 0, 1], L3_h[ic_m, 0, 1]),
                )
                dzl, dzh = iv.iv_sub(zl_b[ic_m], zh_b[ic_m], zm_c, zm_c)
                dvl, dvh = iv.iv_sub(vl_b[ic_m], vh_b[ic_m], vm_c, vm_c)
                linl, linh = iv.iv_add(*iv.iv_mul(a0l, a0h, dzl, dzh), *iv.iv_mul(a1l, a1h, dvl, dvh))
                ds1_max = np.maximum(iv.up(s1h[ic_m] - s1cl), iv.up(s1ch - s1l[ic_m]))
                qmax = iv.up(0.5 * iv.iv_abs_max(ddt0l, ddt0h) * iv.up(ds1_max * ds1_max))
                mvt_l = iv.down(iv.down(res_cl + linl) - qmax)
                mvt_h = iv.up(iv.up(res_ch + linh) + qmax)
                ml, mh = iv.iv_intersect(mvt_l, mvt_h, rtl[ic_m], rth[ic_m])
                core_in_t = ok_m & (ml >= -rib["t_pad"]) & (mh <= rib["t_pad"]) & (ml <= mh)
                tr_ok[ic_m] &= core_in_t

            # Core unstable cone push |dv/dz| <= k1_use -> C^u(Sigma)
            vs_l, vs_h = iv.iv_add(
                L3_l[:, 0, 0], L3_h[:, 0, 0], *iv.iv_mul(-k1_use, k1_use, L3_l[:, 0, 1], L3_h[:, 0, 1])
            )
            vt_l, vt_h = iv.iv_add(
                L3_l[:, 1, 0], L3_h[:, 1, 0], *iv.iv_mul(-k1_use, k1_use, L3_l[:, 1, 1], L3_h[:, 1, 1])
            )
            ok_v = tr_ok & ((vs_l > 0.0) | (vs_h < 0.0))
            mu_l = np.full(len(zl_b), np.nan)
            mu_h = np.full(len(zl_b), np.nan)
            if np.any(ok_v):
                mu_l[ok_v], mu_h[ok_v] = iv.iv_div(vt_l[ok_v], vt_h[ok_v], vs_l[ok_v], vs_h[ok_v])
            mu0_l, mu0_h = poly_iv(rib["dpoly_t"], s1l, s1h)
            _, tw_lo = iv.iv_div(
                *iv.iv_sub(mu0_h, mu0_h, tan_au_l, tan_au_h),
                *iv.iv_add(1.0, 1.0, *iv.iv_mul(mu0_h, mu0_h, tan_au_l, tan_au_h)),
            )
            tw_hi, _ = iv.iv_div(
                *iv.iv_add(mu0_l, mu0_l, tan_au_l, tan_au_h),
                *iv.iv_sub(1.0, 1.0, *iv.iv_mul(mu0_l, mu0_l, tan_au_l, tan_au_h)),
            )
            core_cone_ok = (~is_core) | (ok_v & (mu_l >= tw_lo) & (mu_h <= tw_hi))
            sharp = (s1h - s1l) <= 0.16
            good = tr_ok & core_cone_ok & sharp
            if np.any(good):
                g = good
                n_good += int(np.sum(g))
                tiles.append(
                    {
                        "z_lo": zl_b[g],
                        "z_hi": zh_b[g],
                        "v_lo": vl_b[g],
                        "v_hi": vh_b[g],
                        "x1_lo": rw["x1_lo"][g],
                        "x1_hi": rw["x1_hi"][g],
                        "y1_lo": rw["y1_lo"][g],
                        "y1_hi": rw["y1_hi"][g],
                        "s1_lo": s1l[g],
                        "s1_hi": s1h[g],
                        "t1_lo": t1l[g],
                        "t1_hi": t1h[g],
                        "g1": rw["g1"][g],
                        "g2": rw["g2"][g],
                        "tau_lo": rw["tau_lo"][g],
                        "tau_hi": rw["tau_hi"][g],
                        "L3_lo": L3_l[g],
                        "L3_hi": L3_h[g],
                        "D2w_lo": D2w_l[g],
                        "D2w_hi": D2w_h[g],
                    }
                )
            bad = ~good
            if np.any(bad):
                dz_b = zh_b[bad] - zl_b[bad]
                dv_b = vh_b[bad] - vl_b[bad]
                sp_z = dz_b >= dv_b
                if np.any(sp_z):
                    ib = np.where(bad)[0][sp_z]
                    zm = 0.5 * (zl_b[ib] + zh_b[ib])
                    nzl.append(zl_b[ib])
                    nzh.append(zm)
                    nvl.append(vl_b[ib])
                    nvh.append(vh_b[ib])
                    nzl.append(zm)
                    nzh.append(zh_b[ib])
                    nvl.append(vl_b[ib])
                    nvh.append(vh_b[ib])
                if np.any(~sp_z):
                    ib = np.where(bad)[0][~sp_z]
                    vm = 0.5 * (vl_b[ib] + vh_b[ib])
                    nzl.append(zl_b[ib])
                    nzh.append(zh_b[ib])
                    nvl.append(vl_b[ib])
                    nvh.append(vm)
                    nzl.append(zl_b[ib])
                    nzh.append(zh_b[ib])
                    nvl.append(vm)
                    nvh.append(vh_b[ib])
        print(
            f"      shared exit-wall C^2 depth={depth}: {n_good}/{n_tot} passed ({time.time() - t_d:.1f}s)",
            file=sys.stderr,
            flush=True,
        )
        if len(nzl) > 0:
            pw_zl = np.concatenate(nzl)
            pw_zh = np.concatenate(nzh)
            pw_vl = np.concatenate(nvl)
            pw_vh = np.concatenate(nvh)
        else:
            pw_zl = np.array([])
    assert len(pw_zl) == 0, f"Shared exit-wall C^2 left {len(pw_zl)} uncertified tiles"
    out = {k: np.concatenate([c[k] for c in tiles], axis=0) for k in tiles[0].keys()}
    ord_z = np.argsort(out["z_lo"])
    out = {k: out[k][ord_z] for k in out.keys()}
    out["t_build"] = time.time() - t0
    return out


def certify_core_and_collar(rib, delta_core=0.001, delta_mid=0.30):
    """
    Jointly certify:
      1. Stage 1A (Core |s - s_gam| <= delta_core): C_sad + sigma_to_lid_c2 + shared exit-wall C^2 slice
         + exact lid Hessian (V_uu, V_uz, V_zz) + exact full-term core monotonicity + core exit curvature
      2. Stage 1C (Collar 0.000425 <= |s - s_gam| <= delta_mid): 2D C^2 via sigma_to_wall_c2
         composed with the shared exit-wall C^2 table
    """
    s_gam = rib["s_gam"]
    tp = rib["t_pad"]
    sad = oc.certify_saddle_cylinder(r_u=0.5, r_v=0.08, r_z=5.0)
    tan_au_l, tan_au_h = iv.iv_tan_deg(ALPHA_U_DEG)

    # --- 1. Core sigma -> lid C^2 (in exact (s_perp, e_s) basis!) ---
    se_c = np.linspace(s_gam - delta_core, s_gam + delta_core, 9)
    sl_c, sh_c = se_c[:-1], se_c[1:]
    t0c_l, t0c_h = poly_iv(rib["poly_t"], sl_c, sh_c)
    tl_c = iv.down(t0c_l - tp)
    th_c = iv.up(t0c_h + tp)
    loh_c = st_box_to_lohner(sl_c, sh_c, tl_c, th_c)
    M0_c = _make_st_M0(loh_c)
    res_l = oc.sigma_to_lid_c2(loh_c, r_z=5.0, order=10, init_M0=M0_c)
    assert np.all(res_l["ok"]), "Core entry lid C^2 failed"
    u_lid_max = float(np.max(iv.iv_abs_max(res_l["u_lo"], res_l["u_hi"])))
    v_lid_max = float(np.max(iv.iv_abs_max(res_l["v_lo"], res_l["v_hi"])))
    assert u_lid_max <= sad["r_u"] and v_lid_max <= sad["r_v"], (
        f"Core exceeded C_sad: u={u_lid_max}, v={v_lid_max}"
    )
    assert res_l["u_hi"][0] < -sad["psi_max"] and res_l["u_lo"][-1] > sad["psi_max"], (
        "Core not separated from W^s(0)"
    )

    du0_lid_hi = iv.up(u_lid_max + sad["psi_max"])
    T_min_core = max(
        0.0, iv.down(iv.iv_log(iv.down(sad["du_exit_lo"] / du0_lid_hi), 1.0)[0] / sad["mu_hi"])
    )
    ebT_hi = iv.iv_exp(0.0, iv.up(-iv.down(iv.BETA_LO * T_min_core)))[1]
    z_out_hi = min(5.0, iv.up(iv.up(sad["r_z"] * ebT_hi) + iv.up(max(0.0, sad["q_hi"]) / iv.BETA_LO)))
    lam_v_lo = iv.down(-iv.up(oc.LAM2_HI + iv.up(oc.GAMMA_HI * sad["r_z"])))
    v_eq_hi = iv.up(iv.up(oc.GAMMA_HI * sad["r_z"] * sad["r_u"]) / lam_v_lo)
    evT_hi = iv.iv_exp(0.0, iv.up(-iv.down(lam_v_lo * T_min_core)))[1]
    v_lid_max = max(v_lid_max, v_eq_hi)
    v_out_hi = min(
        sad["r_v"],
        iv.up(
            iv.up(v_lid_max * evT_hi)
            + iv.up(v_eq_hi * iv.up(1.0 - iv.iv_exp(iv.down(-iv.up(lam_v_lo * T_min_core)), 0.0)[0]))
        ),
    )

    # --- 2. Collar Stage I: sigma_to_wall_c2 on [0.000425, delta_mid] in exact (v_u, v_s) basis ---
    t_c1 = time.time()
    q_sl_l, q_sh_l, q_dtl_l, q_dth_l, q_wg_l = [], [], [], [], []

    def _add_col_zone(r0, r1, n_r, nt_z):
        re = np.geomspace(r0, r1, n_r + 1)
        re[0] = r0
        re[-1] = r1
        te = np.linspace(-tp, +tp, nt_z + 1)
        te[0] = -tp
        te[-1] = +tp
        cL = (s_gam - re)[::-1]
        cR = s_gam + re
        q_sl_l.append(np.repeat(cL[:-1], nt_z))
        q_sh_l.append(np.repeat(cL[1:], nt_z))
        q_dtl_l.append(np.tile(te[:-1], n_r))
        q_dth_l.append(np.tile(te[1:], n_r))
        q_wg_l.append(np.full(n_r * nt_z, -1, dtype=np.int8))
        q_sl_l.append(np.repeat(cR[:-1], nt_z))
        q_sh_l.append(np.repeat(cR[1:], nt_z))
        q_dtl_l.append(np.tile(te[:-1], n_r))
        q_dth_l.append(np.tile(te[1:], n_r))
        q_wg_l.append(np.full(n_r * nt_z, +1, dtype=np.int8))

    # Overlap the core to allow secants and the wall method to meet.
    assert delta_core == .0005
    _add_col_zone(0.000425, 0.005, 60, 4)
    _add_col_zone(0.005, 0.05, 65, 2)
    _add_col_zone(0.05, delta_mid, 70, 1)
    q_sl = np.concatenate(q_sl_l)
    q_sh = np.concatenate(q_sh_l)
    q_dtl = np.concatenate(q_dtl_l)
    q_dth = np.concatenate(q_dth_l)
    q_wg = np.concatenate(q_wg_l)

    st1_done = []
    for depth in range(5):
        if len(q_sl) == 0:
            break
        t_d = time.time()
        n_tot = len(q_sl)
        n_good = 0
        nsl, nsh, ndtl, ndth, nwg = [], [], [], [], []
        for sgn in [-1, +1]:
            m_all = np.where(q_wg == sgn)[0]
            if len(m_all) == 0:
                continue
            for b0 in range(0, len(m_all), 250):
                mb = m_all[b0 : b0 + 250]
                sl = q_sl[mb]
                sh = q_sh[mb]
                dtl = q_dtl[mb]
                dth = q_dth[mb]
                sm_c = 0.5 * (sl + sh)
                t0c_l, t0c_h = poly_iv(rib["poly_t"], sl, sh)
                loh = st_box_to_lohner(sl, sh, iv.down(t0c_l + dtl), iv.up(t0c_h + dth))
                B0_c = _make_us_basis_B0(sm_c, rib)
                st1 = oc.sigma_to_wall_c2(
                    loh, u_target=0.5 * sgn, order=8, basis_B0=B0_c, flow_presub=False, mvt_m_tighten=False
                )
                zw = st1["z_hi"] - st1["z_lo"]
                vw = st1["v_hi"] - st1["v_lo"]
                # Require strict negative D2z_uu < 0 on collar boxes (at depth < 3) for 100% monotone collar
                d2z_mono = (st1["D2zv_hi"][:, 0, 0] < 0.0) if depth < 3 else np.ones(len(sl), dtype=bool)
                good = st1["ok"] & (zw <= 0.11) & (vw <= 0.03) & d2z_mono
                if np.any(good):
                    g = good
                    n_good += int(np.sum(g))
                    vw_l = st1["v_lo"][g] if sgn > 0 else -st1["v_hi"][g]
                    vw_h = st1["v_hi"][g] if sgn > 0 else -st1["v_lo"][g]
                    Dzv_l = st1["Dzv_lo"][g].copy()
                    Dzv_h = st1["Dzv_hi"][g].copy()
                    D2zv_l = st1["D2zv_lo"][g].copy()
                    D2zv_h = st1["D2zv_hi"][g].copy()
                    if sgn < 0:
                        Dzv_l[:, 1, :], Dzv_h[:, 1, :] = -st1["Dzv_hi"][g, 1, :], -st1["Dzv_lo"][g, 1, :]
                        D2zv_l[:, 1, :], D2zv_h[:, 1, :] = (
                            -st1["D2zv_hi"][g, 1, :],
                            -st1["D2zv_lo"][g, 1, :],
                        )
                    X0_l, X0_h = iv.lohner_hull(loh[0][g], loh[1][g], loh[2][g], loh[3][g])
                    Fz0_l, Fz0_h = iv.iv_sub(
                        *iv.iv_mul(X0_l[:, 0], X0_h[:, 0], X0_l[:, 1], X0_h[:, 1]),
                        *iv.iv_mul(iv.BETA_LO, iv.BETA_HI, iv.Z_SEC, iv.Z_SEC),
                    )
                    st1_done.append(
                        {
                            "s_lo": sl[g],
                            "s_hi": sh[g],
                            "dt_lo": dtl[g],
                            "dt_hi": dth[g],
                            "wing": np.full(np.sum(g), sgn, dtype=np.int8),
                            "B0": B0_c[g],
                            "xh": loh[0][g],
                            "z_lo": st1["z_lo"][g],
                            "z_hi": st1["z_hi"][g],
                            "v_lo": vw_l,
                            "v_hi": vw_h,
                            "g1": st1["g1"][g],
                            "g2": st1["g2"][g],
                            "t1_lo": st1["t1_lo"][g],
                            "t1_hi": st1["t1_hi"][g],
                            "Dzv_lo": Dzv_l,
                            "Dzv_hi": Dzv_h,
                            "D2zv_lo": D2zv_l,
                            "D2zv_hi": D2zv_h,
                            "abs_Fz0_hi": iv.iv_abs_max(Fz0_l, Fz0_h),
                        }
                    )
                bad = ~good
                if np.any(bad):
                    ds_b = sh[bad] - sl[bad]
                    dt_b = dth[bad] - dtl[bad]
                    sp_s = ds_b >= 0.35 * dt_b
                    if np.any(sp_s):
                        ib = np.where(bad)[0][sp_s]
                        sm = 0.5 * (sl[ib] + sh[ib])
                        nsl.append(sl[ib])
                        nsh.append(sm)
                        ndtl.append(dtl[ib])
                        ndth.append(dth[ib])
                        nwg.append(np.full(len(ib), sgn, dtype=np.int8))
                        nsl.append(sm)
                        nsh.append(sh[ib])
                        ndtl.append(dtl[ib])
                        ndth.append(dth[ib])
                        nwg.append(np.full(len(ib), sgn, dtype=np.int8))
                    if np.any(~sp_s):
                        ib = np.where(bad)[0][~sp_s]
                        dtm = 0.5 * (dtl[ib] + dth[ib])
                        nsl.append(sl[ib])
                        nsh.append(sh[ib])
                        ndtl.append(dtl[ib])
                        ndth.append(dtm)
                        nwg.append(np.full(len(ib), sgn, dtype=np.int8))
                        nsl.append(sl[ib])
                        nsh.append(sh[ib])
                        ndtl.append(dtm)
                        ndth.append(dth[ib])
                        nwg.append(np.full(len(ib), sgn, dtype=np.int8))
        print(
            f"      collar sigma_to_wall C^2 depth={depth}: {n_good}/{n_tot} passed ({time.time() - t_d:.1f}s)",
            file=sys.stderr,
            flush=True,
        )
        if len(nsl) > 0:
            q_sl = np.concatenate(nsl)
            q_sh = np.concatenate(nsh)
            q_dtl = np.concatenate(ndtl)
            q_dth = np.concatenate(ndth)
            q_wg = np.concatenate(nwg)
        else:
            q_sl = np.array([])
    assert len(q_sl) == 0, f"Collar sigma_to_wall C^2 left {len(q_sl)} uncertified boxes"
    st1_all = {k: np.concatenate([c[k] for c in st1_done], axis=0) for k in st1_done[0].keys()}

    # --- 3. Build ONE Shared Precomputed Exit-Wall C^2 Table covering Core + Collar ---
    k1_core_w = min(
        sad["kap1"],
        iv.up(
            sad["k1_eq"]
            + iv.up(iv.iv_exp(0.0, iv.up(-iv.down(sad["k1_rate"] * T_min_core)))[1] * sad["kap1"])
        ),
    )
    wtab = _build_exit_wall_table_c2(
        z_out_hi,
        v_out_hi,
        st1_all["z_lo"],
        st1_all["z_hi"],
        st1_all["v_lo"],
        st1_all["v_hi"],
        rib,
        sad,
        k1_core=k1_core_w,
    )

    # --- 4. Finish Stage 1A Core Certification using Core Slice of wtab ---
    cmask = wtab["z_lo"] < z_out_hi
    assert np.any(cmask), "Empty core exit-wall slice"
    # Verify COMPLETE 2D rectangle coverage of [0, z_out_hi] x [-v_out_hi, +v_out_hi] by cmask tiles
    assert _verify_rect_covered(
        0.0,
        z_out_hi,
        -v_out_hi,
        +v_out_hi,
        wtab["z_lo"][cmask],
        wtab["z_hi"][cmask],
        wtab["v_lo"][cmask],
        wtab["v_hi"][cmask],
    ), "Core exit-wall 2D rectangle coverage check failed"
    s1w_l, s1w_h = wtab["s1_lo"][cmask], wtab["s1_hi"][cmask]
    L3c_l, L3c_h = wtab["L3_lo"][cmask], wtab["L3_hi"][cmask]
    D2wc_l, D2wc_h = wtab["D2w_lo"][cmask], wtab["D2w_hi"][cmask]
    ds_dz_l, ds_dz_h = L3c_l[:, 0, 0], L3c_h[:, 0, 0]
    dt_dz_l, dt_dz_h = L3c_l[:, 1, 0], L3c_h[:, 1, 0]
    ds_dv_l, ds_dv_h = L3c_l[:, 0, 1], L3c_h[:, 0, 1]
    dt_dv_l, dt_dv_h = L3c_l[:, 1, 1], L3c_h[:, 1, 1]
    mu0_w_l, mu0_w_h = poly_iv(rib["dpoly_t"], s1w_l, s1w_h)

    # Core lid derivatives (ALREADY in (s_perp, e_s) basis because init_M0 = M0_c!)
    duds_l, duds_h = res_l["Du_lo"][:, 0], res_l["Du_hi"][:, 0]
    dudt_l, dudt_h = res_l["Du_lo"][:, 1], res_l["Du_hi"][:, 1]
    dvds_l, dvds_h = res_l["Dv_lo"][:, 0], res_l["Dv_hi"][:, 0]
    dvdt_l, dvdt_h = res_l["Dv_lo"][:, 1], res_l["Dv_hi"][:, 1]
    mu0c_l, mu0c_h = poly_iv(rib["dpoly_t"], sl_c, sh_c)
    cu_c_l, cu_c_h = _cone_slope_bounds(mu0c_l, mu0c_h, tan_au_l, tan_au_h)
    du_u_l, du_u_h = iv.iv_add(duds_l, duds_h, *iv.iv_mul(cu_c_l, cu_c_h, dudt_l, dudt_h))
    dv_u_l, dv_u_h = iv.iv_add(dvds_l, dvds_h, *iv.iv_mul(cu_c_l, cu_c_h, dvdt_l, dvdt_h))
    min_du_u = float(np.min(du_u_l))
    max_du_u = float(np.max(du_u_h))
    max_dv_u = float(np.max(iv.iv_abs_max(dv_u_l, dv_u_h)))
    assert min_du_u > 35.0
    udot_lid_max = iv.up(iv.up(oc.LAM1_HI * sad["r_u"]) + iv.up(oc.GAMMA_HI * sad["r_z"] * sad["r_v"]))
    vdot_lid_max = iv.up(iv.up(abs(oc.LAM2_LO) * sad["r_v"]) + iv.up(oc.GAMMA_HI * sad["r_z"] * sad["r_u"]))
    dv_over_du = iv.up(max_dv_u / min_du_u)
    assert iv.up((iv.up(udot_lid_max * dv_over_du) + vdot_lid_max) / sad["neg_zdot_lid_lo"]) <= sad["kap1"]
    assert dv_over_du <= min(sad["kap2"], sad["cv"])

    # Core backward C^s check
    pv_l, pv_h = -sad["S_v"], sad["S_v"]
    ns_l, ns_h = iv.iv_sub(*iv.iv_mul(pv_l, pv_h, dvdt_l, dvdt_h), dudt_l, dudt_h)
    ds_l, ds_h = iv.iv_sub(duds_l, duds_h, *iv.iv_mul(pv_l, pv_h, dvds_l, dvds_h))
    ms_core_l, ms_core_h = iv.iv_div(ns_l, ns_h, ds_l, ds_h)
    ms0_c_l, ms0_c_h = poly_iv(rib["poly_ms"], sl_c, sh_c)
    tan_as_l, tan_as_h = iv.iv_tan_deg(6.0)
    _, ts_c_lo = iv.iv_div(
        *iv.iv_sub(ms0_c_h, ms0_c_h, tan_as_l, tan_as_h),
        *iv.iv_add(1.0, 1.0, *iv.iv_mul(ms0_c_h, ms0_c_h, tan_as_l, tan_as_h)),
    )
    ts_c_hi, _ = iv.iv_div(
        *iv.iv_add(ms0_c_l, ms0_c_l, tan_as_l, tan_as_h),
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(ms0_c_l, ms0_c_l, tan_as_l, tan_as_h)),
    )
    assert np.all((ms_core_l >= ts_c_lo) & (ms_core_h <= ts_c_hi)), "Core backward C^s failed"

    # Exact core dw/ds = du_lid/ds - psi^s_v * dv_lid/ds (accounting for |psi^s_v| <= S_v!)
    dw_ds_l, dw_ds_h = iv.iv_sub(duds_l, duds_h, *iv.iv_mul(-sad["S_v"], sad["S_v"], dvds_l, dvds_h))
    dw_ds_lo = float(np.min(dw_ds_l))
    dw_ds_hi = float(np.max(dw_ds_h))
    assert dw_ds_lo > 30.0

    # Core phi_w prefactors (exact w_0(s1) = (1, -poly_ms(s1))!)
    ms1w_l, ms1w_h = poly_iv(rib["poly_ms"], s1w_l, s1w_h)
    w_dz_l, w_dz_h = iv.iv_sub(ds_dz_l, ds_dz_h, *iv.iv_mul(ms1w_l, ms1w_h, dt_dz_l, dt_dz_h))
    w_dv_l, w_dv_h = iv.iv_sub(ds_dv_l, ds_dv_h, *iv.iv_mul(ms1w_l, ms1w_h, dt_dv_l, dt_dv_h))
    assert np.all((w_dz_l > 0) | (w_dz_h < 0))
    kw_lo = iv.down(
        float(np.min(np.minimum(np.abs(w_dz_l), np.abs(w_dz_h))))
        - iv.up(sad["kap1"] * float(np.max(iv.iv_abs_max(w_dv_l, w_dv_h))))
    )
    kw_hi = iv.up(
        float(np.max(iv.iv_abs_max(w_dz_l, w_dz_h)))
        + iv.up(sad["kap1"] * float(np.max(iv.iv_abs_max(w_dv_l, w_dv_h))))
    )
    den_wc_l, den_wc_h = iv.iv_sub(1.0, 1.0, *iv.iv_mul(ms0_c_l, ms0_c_h, cu_c_l, cu_c_h))
    assert np.min(den_wc_l) > 0.1 and kw_lo > 0
    pref_w_lo = iv.down(
        iv.down(iv.down(kw_lo * iv.down(sad["neg_zdot_lid_lo"] * min_du_u)) / sad["udot_w_hi"])
        / float(np.max(den_wc_h))
    )
    pref_w_hi = iv.up(
        iv.up(iv.up(kw_hi * iv.up(sad["neg_zdot_lid_hi"] * max_du_u)) / sad["udot_w_lo"])
        / float(np.min(den_wc_l))
    )

    # Core explicit-foliation derivative |Phi_alpha'(s_hat)| lower bound & exit-wall C^2 curvature Ku_core
    # At exit wall (t = T >= T_min_core), exact exponential decay inside C_sad gives:
    #   |V_z(T)| <= k1_wall = k1_eq + exp(-k1_rate * T_min) * kap1,
    #   |V_zz(T)| <= Ka_wall = Ka_eq + exp(da_hi * T_min) * Ka
    k1 = min(
        sad["kap1"],
        iv.up(
            sad["k1_eq"]
            + iv.up(iv.iv_exp(0.0, iv.up(-iv.down(sad["k1_rate"] * T_min_core)))[1] * sad["kap1"])
        ),
    )
    Ka = min(
        sad["Ka"],
        iv.up(sad["Ka_eq"] + iv.up(iv.iv_exp(0.0, iv.up(sad["da_hi"] * T_min_core))[1] * sad["Ka"])),
    )
    s1z_l, s1z_h = iv.iv_add(ds_dz_l, ds_dz_h, *iv.iv_mul(-k1, k1, ds_dv_l, ds_dv_h))
    t1z_l, t1z_h = iv.iv_add(dt_dz_l, dt_dz_h, *iv.iv_mul(-k1, k1, dt_dv_l, dt_dv_h))
    s1z_lo = np.minimum(np.abs(s1z_l), np.abs(s1z_h))
    assert np.all((s1z_l > 0.0) | (s1z_h < 0.0)) and np.all(s1z_lo > 0.2), (
        f"s1z_lo too small: {np.min(s1z_lo)}"
    )
    k1_2 = iv.up(k1 * k1)
    two_k1 = iv.up(2.0 * k1)
    d2sz_l, d2sz_h = iv.iv_add(
        *iv.iv_add(
            *iv.iv_add(
                D2wc_l[:, 0, 0],
                D2wc_h[:, 0, 0],
                *iv.iv_mul(-two_k1, two_k1, D2wc_l[:, 0, 1], D2wc_h[:, 0, 1]),
            ),
            *iv.iv_mul(0.0, k1_2, D2wc_l[:, 0, 2], D2wc_h[:, 0, 2]),
        ),
        *iv.iv_mul(-Ka, Ka, ds_dv_l, ds_dv_h),
    )
    d2tz_l, d2tz_h = iv.iv_add(
        *iv.iv_add(
            *iv.iv_add(
                D2wc_l[:, 1, 0],
                D2wc_h[:, 1, 0],
                *iv.iv_mul(-two_k1, two_k1, D2wc_l[:, 1, 1], D2wc_h[:, 1, 1]),
            ),
            *iv.iv_mul(0.0, k1_2, D2wc_l[:, 1, 2], D2wc_h[:, 1, 2]),
        ),
        *iv.iv_mul(-Ka, Ka, dt_dv_l, dt_dv_h),
    )
    num_kw_l, num_kw_h = iv.iv_sub(
        *iv.iv_mul(s1z_l, s1z_h, d2tz_l, d2tz_h), *iv.iv_mul(t1z_l, t1z_h, d2sz_l, d2sz_h)
    )
    Ku_core_arr = iv.up(iv.iv_abs_max(num_kw_l, num_kw_h) / iv.down(s1z_lo * iv.down(s1z_lo * s1z_lo)))
    Ku_core = float(np.max(Ku_core_arr))

    # Core explicit-foliation k_shat(z_w, v_w, V_z) = A1*s1'(z) + B1*t1'(z) and its z-derivative |dk_shat/dz / k_shat|
    p1w_l, p1w_h = poly_iv(rib["poly_p"], s1w_l, s1w_h)
    dp1w_l, dp1w_h = poly_iv(rib["dpoly_p"], s1w_l, s1w_h)
    ddp1w_l, ddp1w_h = poly_iv(rib["ddpoly_p"], s1w_l, s1w_h)
    ddt0w_l, ddt0w_h = poly_iv(rib["ddpoly_t"], s1w_l, s1w_h)
    A1w_l, A1w_h = iv.iv_add(
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp1w_l, dp1w_h, -tp, tp)),
        *iv.iv_mul(p1w_l, p1w_h, mu0_w_l, mu0_w_h),
    )
    B1w_l, B1w_h = -p1w_h, -p1w_l
    ksh_l, ksh_h = iv.iv_add(*iv.iv_mul(A1w_l, A1w_h, s1z_l, s1z_h), *iv.iv_mul(B1w_l, B1w_h, t1z_l, t1z_h))
    assert np.all(ksh_l > 0)
    ksh_lo = float(np.min(np.minimum(np.abs(ksh_l), np.abs(ksh_h))))
    assert np.all((ksh_l > 0.0) | (ksh_h < 0.0)) and ksh_lo > 0.2, f"ksh_lo too small: {ksh_lo}"
    # d(k_shat)/dz = A1*s1'' + B1*t1'' + (dA1/dz)*s1' + (dB1/dz)*t1'
    dA1z_l, dA1z_h = iv.iv_sub(
        *iv.iv_mul(
            *iv.iv_add(
                *iv.iv_add(
                    *iv.iv_mul(-ddp1w_h, -ddp1w_l, -tp, tp),
                    *iv.iv_scale_pos(2.0, *iv.iv_mul(dp1w_l, dp1w_h, mu0_w_l, mu0_w_h)),
                ),
                *iv.iv_mul(p1w_l, p1w_h, ddt0w_l, ddt0w_h),
            ),
            s1z_l,
            s1z_h,
        ),
        *iv.iv_mul(dp1w_l, dp1w_h, t1z_l, t1z_h),
    )
    dB1z_l, dB1z_h = iv.iv_mul(-dp1w_h, -dp1w_l, s1z_l, s1z_h)
    dksh_l, dksh_h = iv.iv_add(
        *iv.iv_add(*iv.iv_mul(A1w_l, A1w_h, d2sz_l, d2sz_h), *iv.iv_mul(B1w_l, B1w_h, d2tz_l, d2tz_h)),
        *iv.iv_add(*iv.iv_mul(dA1z_l, dA1z_h, s1z_l, s1z_h), *iv.iv_mul(dB1z_l, dB1z_h, t1z_l, t1z_h)),
    )
    # Signed d(log |k_shat|)/dz_w: since dz_w/ds > 0 on s > s_gam, only positive part hurts monotonicity
    dl_l, dl_h = iv.iv_div(dksh_l, dksh_h, ksh_l, ksh_h)
    # Note: ksh can be positive or negative; d(log |ksh|)/dz = dksh / ksh ALWAYS
    dlog_ksh_pos = max(0.0, float(np.max(dl_h)))
    # |d(log udot_w)/dz| <= (|J_uz| + k1*|J_uv|) / udot_w_lo
    dlog_udw_hi = iv.up(iv.up(sad["abs_Juz"] + iv.up(k1 * sad["abs_Juv"])) / sad["udot_w_lo"])
    C_wall_hi = iv.up(dlog_ksh_pos + dlog_udw_hi)

    # Core initial s_hat'(s) bounds on core (needed for pref_1d_lo & singular tail dw/ds_hat!)
    p0c_l, p0c_h = poly_iv(rib["poly_p"], sl_c, sh_c)
    dp0c_l, dp0c_h = poly_iv(rib["dpoly_p"], sl_c, sh_c)
    ddp0c_l, ddp0c_h = poly_iv(rib["ddpoly_p"], sl_c, sh_c)
    ddt0c_l, ddt0c_h = poly_iv(rib["ddpoly_t"], sl_c, sh_c)
    A0c_l, A0c_h = iv.iv_add(
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp0c_l, dp0c_h, -tp, tp)), *iv.iv_mul(p0c_l, p0c_h, mu0c_l, mu0c_h)
    )
    sh0p_c_l, sh0p_c_h = iv.iv_sub(A0c_l, A0c_h, *iv.iv_mul(p0c_l, p0c_h, cu_c_l, cu_c_h))
    sh0p_c_lo = float(np.min(sh0p_c_l))
    sh0p_c_hi = float(np.max(sh0p_c_h))
    assert sh0p_c_lo > 0.5
    ksh_hi = float(np.max(iv_abs_max(ksh_l, ksh_h)))
    pref_1d_hi = up(up(up(ksh_hi * up(sad["neg_zdot_lid_hi"] * max_du_u)) / sad["udot_w_lo"]) / sh0p_c_lo)
    assert 0 < pref_1d_hi < 200.0
    pref_1d_lo = iv.down(
        iv.down(iv.down(ksh_lo * iv.down(sad["neg_zdot_lid_lo"] * min_du_u)) / sad["udot_w_hi"]) / sh0p_c_hi
    )
    # Exact dw/ds_hat along constant Delta_t = t - t_0(s) in core: dw/ds_hat = (du/ds + mu0*du/dt - psi_v*(dv/ds + mu0*dv/dt)) / sh0p
    dw_g0_l, dw_g0_h = iv.iv_sub(du_u_l, du_u_h, *iv.iv_mul(-sad["S_v"], sad["S_v"], dv_u_l, dv_u_h))
    dw_dshat_lo = iv.down(float(np.min(dw_g0_l)) / sh0p_c_hi)
    assert dw_dshat_lo > 25.0

    # --- 5. Finish Stage 1C Collar 2D C^2 by Composing st1_all with wtab ---
    # Exact C^2 chain rule + exact 2-step cone push across all overlapping wtab tiles
    t_c2 = time.time()
    N_st1 = len(st1_all["s_lo"])
    # Check that every st1_all box is covered by wtab, compose C^1 & C^2, and check trapping/cones
    wz_lo, wz_hi = wtab["z_lo"], wtab["z_hi"]
    wv_lo, wv_hi = wtab["v_lo"], wtab["v_hi"]
    # Evaluate center points of st1_all in one fast batch
    rc_all = poincare_return_state_rigorous(st1_all["xh"][:, 0], st1_all["xh"][:, 1], order=10, max_t=4.0)

    col_list = []

    # Adaptive refinement queue for any collar box whose composed phi_w, cone, or near-core D2s needs tighter ds/dt
    def _compose_batch(st_b, rc_b, require_mono=True):
        Nb = len(st_b["s_lo"])
        s1l = np.empty(Nb)
        s1h = np.empty(Nb)
        t1l = np.empty(Nb)
        t1h = np.empty(Nb)
        x1l = np.empty(Nb)
        x1h = np.empty(Nb)
        y1l = np.empty(Nb)
        y1h = np.empty(Nb)
        t3l = np.empty(Nb)
        t3h = np.empty(Nb)
        L3l = np.empty((Nb, 2, 2))
        L3h = np.empty((Nb, 2, 2))
        D2wl = np.empty((Nb, 2, 3))
        D2wh = np.empty((Nb, 2, 3))
        cu2_ok = np.zeros(Nb, dtype=bool)
        gl = np.zeros((Nb, 2))
        gh = gl.copy()
        ok_cov = np.ones(Nb, dtype=bool)

        mu0_l, mu0_h = poly_iv(rib["dpoly_t"], st_b["s_lo"], st_b["s_hi"])
        cu_l, cu_h = _cone_slope_bounds(mu0_l, mu0_h, tan_au_l, tan_au_h)
        # Convert Dzv_xi -> Dzv_st for 2-step cone push
        Dzv_xi_l, Dzv_xi_h = st_b["Dzv_lo"], st_b["Dzv_hi"]
        Dzv_l, Dzv_h = _j_st_xi_to_jst_iv(Dzv_xi_l, Dzv_xi_h, st_b["B0"])
        dz_l, dz_h = iv.iv_add(
            Dzv_l[:, 0, 0], Dzv_h[:, 0, 0], *iv.iv_mul(Dzv_l[:, 0, 1], Dzv_h[:, 0, 1], cu_l, cu_h)
        )
        dv_l, dv_h = iv.iv_add(
            Dzv_l[:, 1, 0], Dzv_h[:, 1, 0], *iv.iv_mul(Dzv_l[:, 1, 1], Dzv_h[:, 1, 1], cu_l, cu_h)
        )
        ok_dz = (dz_l > 0.0) | (dz_h < 0.0)
        kv_l = np.zeros(Nb)
        kv_h = np.zeros(Nb)
        if np.any(ok_dz):
            kv_l[ok_dz], kv_h[ok_dz] = iv.iv_div(dv_l[ok_dz], dv_h[ok_dz], dz_l[ok_dz], dz_h[ok_dz])

        for k in range(Nb):
            za, zb = st_b["z_lo"][k], st_b["z_hi"][k]
            va, vb = st_b["v_lo"][k], st_b["v_hi"][k]
            ov = np.where((wz_hi >= za) & (wz_lo <= zb) & (wv_hi >= va) & (wv_lo <= vb))[0]
            if len(ov) == 0:
                ok_cov[k] = False
                continue
            # Verify FULL 2D rectangle [za, zb] x [va, vb] is covered by overlapping tiles
            if not _verify_rect_covered(za, zb, va, vb, wz_lo[ov], wz_hi[ov], wv_lo[ov], wv_hi[ov]):
                ok_cov[k] = False
                continue
            s1l[k] = float(np.min(wtab["s1_lo"][ov]))
            s1h[k] = float(np.max(wtab["s1_hi"][ov]))
            t1l[k] = float(np.min(wtab["t1_lo"][ov]))
            t1h[k] = float(np.max(wtab["t1_hi"][ov]))
            x1l[k] = float(np.min(wtab["x1_lo"][ov]))
            x1h[k] = float(np.max(wtab["x1_hi"][ov]))
            y1l[k] = float(np.min(wtab["y1_lo"][ov]))
            y1h[k] = float(np.max(wtab["y1_hi"][ov]))
            gl[k] = np.min(wtab["g1"][ov], axis=0)
            gh[k] = np.max(wtab["g2"][ov], axis=0)
            t3l[k] = float(np.min(wtab["tau_lo"][ov]))
            t3h[k] = float(np.max(wtab["tau_hi"][ov]))
            L3l[k] = np.min(wtab["L3_lo"][ov], axis=0)
            L3h[k] = np.max(wtab["L3_hi"][ov], axis=0)
            D2wl[k] = np.min(wtab["D2w_lo"][ov], axis=0)
            D2wh[k] = np.max(wtab["D2w_hi"][ov], axis=0)
            # 2-step cone push across each overlapping tile individually
            if ok_dz[k]:
                lt_l = wtab["L3_lo"][ov]
                lt_h = wtab["L3_hi"][ov]
                vsl, vsh = iv.iv_add(
                    lt_l[:, 0, 0], lt_h[:, 0, 0], *iv.iv_mul(lt_l[:, 0, 1], lt_h[:, 0, 1], kv_l[k], kv_h[k])
                )
                vtl, vth = iv.iv_add(
                    lt_l[:, 1, 0], lt_h[:, 1, 0], *iv.iv_mul(lt_l[:, 1, 1], lt_h[:, 1, 1], kv_l[k], kv_h[k])
                )
                ok_vs = (vsl > 0.0) | (vsh < 0.0)
                if np.all(ok_vs):
                    m1l, m1h = iv.iv_div(vtl, vth, vsl, vsh)
                    m10l, m10h = poly_iv(rib["dpoly_t"], wtab["s1_lo"][ov], wtab["s1_hi"][ov])
                    _, tw_lo = iv.iv_div(
                        *iv.iv_sub(m10h, m10h, tan_au_l, tan_au_h),
                        *iv.iv_add(1.0, 1.0, *iv.iv_mul(m10h, m10h, tan_au_l, tan_au_h)),
                    )
                    tw_hi, _ = iv.iv_div(
                        *iv.iv_add(m10l, m10l, tan_au_l, tan_au_h),
                        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(m10l, m10l, tan_au_l, tan_au_h)),
                    )
                    cu2_ok[k] = bool(np.all((m1l >= tw_lo) & (m1h <= tw_hi)))

        g1 = st_b["g1"].copy()
        g2 = st_b["g2"].copy()
        for a in (0, 1):
            g1, g2 = iv_add(
                g1, g2, *iv_mul(gl[:, a, None], gh[:, a, None], Dzv_xi_l[:, a, :], Dzv_xi_h[:, a, :])
            )
        tau_l, tau_h = iv.iv_add(st_b["t1_lo"], st_b["t1_hi"], t3l, t3h)
        # Exact C^1 composition in (v_u, v_s) basis: J_xi = L3 @ Dzv_xi, then Jst = J_xi @ (B0^{-1}[SP,ES])
        Jxi_l = np.zeros((Nb, 2, 2))
        Jxi_h = np.zeros((Nb, 2, 2))
        for a in range(2):
            for b in range(2):
                p0l, p0h = iv.iv_mul(L3l[:, a, 0], L3h[:, a, 0], Dzv_xi_l[:, 0, b], Dzv_xi_h[:, 0, b])
                p1l, p1h = iv.iv_mul(L3l[:, a, 1], L3h[:, a, 1], Dzv_xi_l[:, 1, b], Dzv_xi_h[:, 1, b])
                Jxi_l[:, a, b], Jxi_h[:, a, b] = iv.iv_add(p0l, p0h, p1l, p1h)
        Jst_l, Jst_h = _j_st_xi_to_jst_iv(Jxi_l, Jxi_h, st_b["B0"])

        # Exact C^2 chain rule composition DIRECTLY in (v_u, v_s) basis: D2_us = D2w[Dzv_xi, Dzv_xi] + L3 @ D2zv_xi
        D2g_l, D2g_h = st_b["D2zv_lo"], st_b["D2zv_hi"]
        D2us_l = np.zeros((Nb, 2, 3))
        D2us_h = np.zeros((Nb, 2, 3))
        for i in range(2):
            for k, (a, b) in enumerate(((0, 0), (0, 1), (1, 1))):
                q0l, q0h = iv.iv_mul(
                    D2wl[:, i, 0],
                    D2wh[:, i, 0],
                    *iv.iv_mul(Dzv_xi_l[:, 0, a], Dzv_xi_h[:, 0, a], Dzv_xi_l[:, 0, b], Dzv_xi_h[:, 0, b]),
                )
                cr_l, cr_h = iv.iv_add(
                    *iv.iv_mul(Dzv_xi_l[:, 0, a], Dzv_xi_h[:, 0, a], Dzv_xi_l[:, 1, b], Dzv_xi_h[:, 1, b]),
                    *iv.iv_mul(Dzv_xi_l[:, 1, a], Dzv_xi_h[:, 1, a], Dzv_xi_l[:, 0, b], Dzv_xi_h[:, 0, b]),
                )
                q1l, q1h = iv.iv_mul(D2wl[:, i, 1], D2wh[:, i, 1], cr_l, cr_h)
                q2l, q2h = iv.iv_mul(
                    D2wl[:, i, 2],
                    D2wh[:, i, 2],
                    *iv.iv_mul(Dzv_xi_l[:, 1, a], Dzv_xi_h[:, 1, a], Dzv_xi_l[:, 1, b], Dzv_xi_h[:, 1, b]),
                )
                ql, qh = iv.iv_add(*iv.iv_add(q0l, q0h, q1l, q1h), q2l, q2h)
                ll, lh = iv.iv_add(
                    *iv.iv_mul(L3l[:, i, 0], L3h[:, i, 0], D2g_l[:, 0, k], D2g_h[:, 0, k]),
                    *iv.iv_mul(L3l[:, i, 1], L3h[:, i, 1], D2g_l[:, 1, k], D2g_h[:, 1, k]),
                )
                D2us_l[:, i, k], D2us_h[:, i, k] = iv.iv_add(ql, qh, ll, lh)

        wg = st_b["wing"]
        ok_rc = rc_b["ok"] & (rc_b["wing_sgn"] == wg)
        x1cl = np.where(wg < 0, -rc_b["x1_hi"], rc_b["x1_lo"])
        x1ch = np.where(wg < 0, -rc_b["x1_lo"], rc_b["x1_hi"])
        y1cl = np.where(wg < 0, -rc_b["y1_hi"], rc_b["y1_lo"])
        y1ch = np.where(wg < 0, -rc_b["y1_lo"], rc_b["y1_hi"])
        s1cl, s1ch, t1cl, t1ch = xy_to_st_iv(x1cl, x1ch, y1cl, y1ch)
        chk = _check_boxes_trapping_and_cones(
            st_b["s_lo"],
            st_b["s_hi"],
            st_b["dt_lo"],
            st_b["dt_hi"],
            s1l,
            s1h,
            t1l,
            t1h,
            Jst_l,
            Jst_h,
            rib,
            alpha_u_deg=ALPHA_U_DEG,
            alpha_s_deg=6.0,
            s1_c_lo=s1cl,
            s1_c_hi=s1ch,
            t1_c_lo=t1cl,
            t1_c_hi=t1ch,
            xh_c=st_b["xh"],
        )
        # Liouville det_hi bound:
        Fz1_l, Fz1_h = iv.iv_sub(
            *iv.iv_mul(x1l, x1h, y1l, y1h), *iv.iv_mul(iv.BETA_LO, iv.BETA_HI, iv.Z_SEC, iv.Z_SEC)
        )
        abs_Fz1_lo = np.minimum(np.abs(Fz1_l), np.abs(Fz1_h))
        div_rate_lo = iv.down(11.0 + iv.BETA_LO)
        exp_div_hi = iv.iv_exp(np.zeros(Nb), iv.up(-iv.down(div_rate_lo * tau_l)))[1]
        det_hi = iv.up(iv.up(st_b["abs_Fz0_hi"] / abs_Fz1_lo) * exp_div_hi)
        near_core_m = np.abs(0.5 * (st_b["s_lo"] + st_b["s_hi"]) - s_gam) < 0.0018
        mono_ok_c = (
            ((~near_core_m) | (D2us_h[:, 0, 0] < -0.025 * np.abs(D2us_l[:, 0, 0])))
            if require_mono
            else np.ones(Nb, dtype=bool)
        )
        phi_lim = 0.25 if require_mono else 0.35
        good = (
            ok_cov
            & ok_rc
            & (Fz1_h < 0.0)
            & chk["trapped"]
            & (cu2_ok | chk["cu_ok"])
            & chk["cs_ok"]
            & chk["ok_1d"]
            & ((chk["phi_h"] - chk["phi_l"]) <= phi_lim)
            & mono_ok_c
        )
        return good, {
            "s_lo": st_b["s_lo"],
            "s_hi": st_b["s_hi"],
            "dt_lo": st_b["dt_lo"],
            "dt_hi": st_b["dt_hi"],
            "wing": wg,
            "B0": st_b["B0"],
            "s1_lo": s1l,
            "s1_hi": s1h,
            "t1_lo": t1l,
            "t1_hi": t1h,
            "res_l": chk["res_l"],
            "res_h": chk["res_h"],
            "tau_lo": tau_l,
            "tau_hi": tau_h,
            "gt_lo": g1,
            "gt_hi": g2,
            "phi_lo": chk["phi_l"],
            "phi_hi": chk["phi_h"],
            "df1_lo": chk["df1_l"],
            "df1_hi": chk["df1_h"],
            "ms_ref_lo": chk["ms_ref_l"],
            "ms_ref_hi": chk["ms_ref_h"],
            "Jst_lo": Jst_l,
            "Jst_hi": Jst_h,
            "D2_us_lo": D2us_l,
            "D2_us_hi": D2us_h,
            "det_hi": det_hi,
        }

    good0, res0 = _compose_batch(st1_all, rc_all)
    print(
        f"      collar 2-stage C^2 compose depth=0: {int(np.sum(good0))}/{N_st1} passed ({time.time() - t_c2:.2f}s)",
        file=sys.stderr,
        flush=True,
    )
    if np.any(good0):
        col_list.append({k: v[good0] for k, v in res0.items()})

    # Refine any failing collar boxes adaptively (re-running sigma_to_wall_c2 on sub-boxes & looking up wtab!)
    bad_idx = np.where(~good0)[0]
    if len(bad_idx) > 0:
        r_sl, r_sh, r_dtl, r_dth, r_wg = [], [], [], [], []
        for idx in bad_idx:
            sl0, sh0 = st1_all["s_lo"][idx], st1_all["s_hi"][idx]
            dtl0, dth0 = st1_all["dt_lo"][idx], st1_all["dt_hi"][idx]
            wg0 = st1_all["wing"][idx]
            if (sh0 - sl0) >= 0.35 * (dth0 - dtl0):
                sm = 0.5 * (sl0 + sh0)
                r_sl.extend([sl0, sm])
                r_sh.extend([sm, sh0])
                r_dtl.extend([dtl0, dtl0])
                r_dth.extend([dth0, dth0])
                r_wg.extend([wg0, wg0])
            else:
                dtm = 0.5 * (dtl0 + dth0)
                r_sl.extend([sl0, sl0])
                r_sh.extend([sh0, sh0])
                r_dtl.extend([dtl0, dtm])
                r_dth.extend([dtm, dth0])
                r_wg.extend([wg0, wg0])
        r_sl = np.array(r_sl)
        r_sh = np.array(r_sh)
        r_dtl = np.array(r_dtl)
        r_dth = np.array(r_dth)
        r_wg = np.array(r_wg, dtype=np.int8)
        for depth in range(1, 5):
            if len(r_sl) == 0:
                break
            t_d = time.time()
            n_tot = len(r_sl)
            n_good = 0
            nsl, nsh, ndtl, ndth, nwg = [], [], [], [], []
            for sgn in [-1, +1]:
                m = np.where(r_wg == sgn)[0]
                if len(m) == 0:
                    continue
                sl = r_sl[m]
                sh = r_sh[m]
                dtl = r_dtl[m]
                dth = r_dth[m]
                sm_r = 0.5 * (sl + sh)
                t0c_l, t0c_h = poly_iv(rib["poly_t"], sl, sh)
                loh = st_box_to_lohner(sl, sh, iv.down(t0c_l + dtl), iv.up(t0c_h + dth))
                B0_r = _make_us_basis_B0(sm_r, rib)
                st1 = oc.sigma_to_wall_c2(
                    loh, u_target=0.5 * sgn, order=8, basis_B0=B0_r, flow_presub=False, mvt_m_tighten=False
                )
                ok1 = st1["ok"]
                gd = np.zeros(len(sl), dtype=bool)
                if np.any(ok1):
                    io = np.where(ok1)[0]
                    vw_l = st1["v_lo"][io] if sgn > 0 else -st1["v_hi"][io]
                    vw_h = st1["v_hi"][io] if sgn > 0 else -st1["v_lo"][io]
                    Dzv_l = st1["Dzv_lo"][io].copy()
                    Dzv_h = st1["Dzv_hi"][io].copy()
                    D2zv_l = st1["D2zv_lo"][io].copy()
                    D2zv_h = st1["D2zv_hi"][io].copy()
                    if sgn < 0:
                        Dzv_l[:, 1, :], Dzv_h[:, 1, :] = -st1["Dzv_hi"][io, 1, :], -st1["Dzv_lo"][io, 1, :]
                        D2zv_l[:, 1, :], D2zv_h[:, 1, :] = (
                            -st1["D2zv_hi"][io, 1, :],
                            -st1["D2zv_lo"][io, 1, :],
                        )
                    X0_l, X0_h = iv.lohner_hull(loh[0][io], loh[1][io], loh[2][io], loh[3][io])
                    Fz0_l, Fz0_h = iv.iv_sub(
                        *iv.iv_mul(X0_l[:, 0], X0_h[:, 0], X0_l[:, 1], X0_h[:, 1]),
                        *iv.iv_mul(iv.BETA_LO, iv.BETA_HI, iv.Z_SEC, iv.Z_SEC),
                    )
                    stb = {
                        "s_lo": sl[io],
                        "s_hi": sh[io],
                        "dt_lo": dtl[io],
                        "dt_hi": dth[io],
                        "wing": np.full(len(io), sgn, dtype=np.int8),
                        "B0": B0_r[io],
                        "xh": loh[0][io],
                        "z_lo": st1["z_lo"][io],
                        "z_hi": st1["z_hi"][io],
                        "v_lo": vw_l,
                        "v_hi": vw_h,
                        "g1": st1["g1"][io],
                        "g2": st1["g2"][io],
                        "t1_lo": st1["t1_lo"][io],
                        "t1_hi": st1["t1_hi"][io],
                        "Dzv_lo": Dzv_l,
                        "Dzv_hi": Dzv_h,
                        "D2zv_lo": D2zv_l,
                        "D2zv_hi": D2zv_h,
                        "abs_Fz0_hi": iv.iv_abs_max(Fz0_l, Fz0_h),
                    }
                    rcb = poincare_return_state_rigorous(loh[0][io, 0], loh[0][io, 1], order=10, max_t=4.0)
                    gb, rb = _compose_batch(stb, rcb, require_mono=(depth < 3))
                    gd[io[gb]] = True
                    if np.any(gb):
                        n_good += int(np.sum(gb))
                        col_list.append({k: v[gb] for k, v in rb.items()})
                bad = ~gd
                if np.any(bad):
                    ib = np.where(bad)[0]
                    for j in ib:
                        if (sh[j] - sl[j]) >= 0.35 * (dth[j] - dtl[j]):
                            sm = 0.5 * (sl[j] + sh[j])
                            nsl.extend([sl[j], sm])
                            nsh.extend([sm, sh[j]])
                            ndtl.extend([dtl[j], dtl[j]])
                            ndth.extend([dth[j], dth[j]])
                            nwg.extend([sgn, sgn])
                        else:
                            dtm = 0.5 * (dtl[j] + dth[j])
                            nsl.extend([sl[j], sl[j]])
                            nsh.extend([sh[j], sh[j]])
                            ndtl.extend([dtl[j], dtm])
                            ndth.extend([dtm, dth[j]])
                            nwg.extend([sgn, sgn])
            print(
                f"      collar 2-stage C^2 compose depth={depth}: {n_good}/{n_tot} passed ({time.time() - t_d:.1f}s)",
                file=sys.stderr,
                flush=True,
            )
            r_sl = np.array(nsl)
            r_sh = np.array(nsh)
            r_dtl = np.array(ndtl)
            r_dth = np.array(ndth)
            r_wg = np.array(nwg, dtype=np.int8)
        assert len(r_sl) == 0, f"Collar 2-stage C^2 left {len(r_sl)} uncertified boxes"

    col = {k: np.concatenate([c[k] for c in col_list], axis=0) for k in col_list[0].keys()}
    ord_c = np.argsort(col["s_lo"])
    col = {k: col[k][ord_c] for k in col.keys()}

    core = {
        "delta_core": delta_core,
        "sad": sad,
        "res_lid": res_l,
        "sl_c": sl_c,
        "sh_c": sh_c,
        "cu_c_l": cu_c_l,
        "cu_c_h": cu_c_h,
        "du_u_l": du_u_l,
        "du_u_h": du_u_h,
        "dv_u_l": dv_u_l,
        "dv_u_h": dv_u_h,
        "min_du_u": min_du_u,
        "max_du_u": max_du_u,
        "max_dv_u": max_dv_u,
        "du0_lid_hi": du0_lid_hi,
        "T_min_core": T_min_core,
        "z_out_hi": z_out_hi,
        "v_out_hi": v_out_hi,
        "tin_lo": float(np.min(res_l["tin_lo"])),
        "tin_hi": float(np.max(res_l["tin_hi"])),
        "tout_lo": float(np.min(wtab["tau_lo"][cmask])),
        "tout_hi": float(np.max(wtab["tau_hi"][cmask])),
        "s1_lo": float(np.min(s1w_l)),
        "s1_hi": float(np.max(s1w_h)),
        "t1_lo": float(np.min(wtab["t1_lo"][cmask])),
        "t1_hi": float(np.max(wtab["t1_hi"][cmask])),
        "dw_ds_lo": dw_ds_lo,
        "dw_ds_hi": dw_ds_hi,
        "dw_dshat_lo": dw_dshat_lo,
        "dw_dshat_hi": iv.up(float(np.max(dw_g0_h)) / sh0p_c_lo),
        "pref_w_lo": pref_w_lo,
        "pref_w_hi": pref_w_hi,
        "pref_1d_lo": pref_1d_lo,
        "pref_1d_hi": pref_1d_hi,
        "ms_core_lo": float(np.min(ms_core_l)),
        "ms_core_hi": float(np.max(ms_core_h)),
        "Ku_core": Ku_core,
        "C_wall_hi": C_wall_hi,
        "sh0p_c_lo": sh0p_c_lo,
        "sh0p_c_hi": sh0p_c_hi,
        "p0c_max": float(np.max(iv.iv_abs_max(p0c_l, p0c_h))),
        "dp0c_max": float(np.max(iv.iv_abs_max(dp0c_l, dp0c_h))),
        "ddp0c_max": float(np.max(iv.iv_abs_max(ddp0c_l, ddp0c_h))),
        "ddt0c_max": float(np.max(iv.iv_abs_max(ddt0c_l, ddt0c_h))),
        "wtab_n": len(wtab["z_lo"]),
        "wtab_t": wtab["t_build"],
    }
    return core, col


def certify_core_lid_hessian_and_monotonicity(core, Ku_at_core, rib):
    """
    Certify BOTH:
      1. Initial lid Hessian (V_uu, V_uz, V_zz) for ANY unstable curve with |t''(s)| <= Ku_at_core
         lies strictly inside the invariant C_sad Hessian box (Kc, Kb, Ka)
      2. Exact FULL-TERM core monotonicity (ALL 4 terms: boundary term, Gronwall Z(T),
         exit-wall + udot_w derivative C_wall, and initial s_hat''/s_hat'!) > 0
    """
    sad = core["sad"]
    res_l = core["res_lid"]
    tp = rib["t_pad"]
    cu_l, cu_h = core["cu_c_l"], core["cu_c_h"]
    cu2_l, cu2_h = iv.iv_mul(cu_l, cu_h, cu_l, cu_h)
    c2u_l, c2u_h = iv.iv_scale_pos(2.0, cu_l, cu_h)

    # D^2 u_lid[(1, t'), (1, t')] and D^2 v_lid[(1, t'), (1, t')]
    d2u_l, d2u_h = iv.iv_add(
        *iv.iv_add(
            res_l["D2u_lo"][:, 0],
            res_l["D2u_hi"][:, 0],
            *iv.iv_mul(res_l["D2u_lo"][:, 1], res_l["D2u_hi"][:, 1], c2u_l, c2u_h),
        ),
        *iv.iv_mul(res_l["D2u_lo"][:, 2], res_l["D2u_hi"][:, 2], cu2_l, cu2_h),
    )
    d2v_l, d2v_h = iv.iv_add(
        *iv.iv_add(
            res_l["D2v_lo"][:, 0],
            res_l["D2v_hi"][:, 0],
            *iv.iv_mul(res_l["D2v_lo"][:, 1], res_l["D2v_hi"][:, 1], c2u_l, c2u_h),
        ),
        *iv.iv_mul(res_l["D2v_lo"][:, 2], res_l["D2v_hi"][:, 2], cu2_l, cu2_h),
    )
    # u'' = d2u + u_t * t'', v'' = d2v + v_t * t'' with |t''| <= Ku_at_core
    ut_abs = float(np.max(iv.iv_abs_max(res_l["Du_lo"][:, 1], res_l["Du_hi"][:, 1])))
    vt_abs = float(np.max(iv.iv_abs_max(res_l["Dv_lo"][:, 1], res_l["Dv_hi"][:, 1])))
    upp_max = iv.up(float(np.max(iv.iv_abs_max(d2u_l, d2u_h))) + iv.up(ut_abs * Ku_at_core))
    vpp_max = iv.up(float(np.max(iv.iv_abs_max(d2v_l, d2v_h))) + iv.up(vt_abs * Ku_at_core))
    # Determinant of lid map (u_s*v_t - v_s*u_t) cancels t' in u'*v'' - v'*u''
    det_lid_l, det_lid_h = iv.iv_sub(
        *iv.iv_mul(res_l["Du_lo"][:, 0], res_l["Du_hi"][:, 0], res_l["Dv_lo"][:, 1], res_l["Dv_hi"][:, 1]),
        *iv.iv_mul(res_l["Dv_lo"][:, 0], res_l["Dv_hi"][:, 0], res_l["Du_lo"][:, 1], res_l["Du_hi"][:, 1]),
    )
    num_vuu_l, num_vuu_h = iv.iv_sub(
        *iv.iv_mul(core["du_u_l"], core["du_u_h"], d2v_l, d2v_h),
        *iv.iv_mul(core["dv_u_l"], core["dv_u_h"], d2u_l, d2u_h),
    )
    num_vuu_max = iv.up(
        float(np.max(iv.iv_abs_max(num_vuu_l, num_vuu_h)))
        + iv.up(float(np.max(iv.iv_abs_max(det_lid_l, det_lid_h))) * Ku_at_core)
    )
    u1_lo = core["min_du_u"]
    Vuu_0 = iv.up(num_vuu_max / iv.down(u1_lo * iv.down(u1_lo * u1_lo)))

    # Algebraic PDE lift on lid {z = r_z} for |V_uz(u, r_z)| and |V_zz(u, r_z)|:
    Vu0 = iv.up(core["max_dv_u"] / u1_lo)
    Fu0 = iv.up(iv.up(oc.LAM1_HI * sad["r_u"]) + iv.up(oc.GAMMA_HI * sad["r_z"] * sad["r_v"]))
    Fv0 = iv.up(iv.up(abs(oc.LAM2_LO) * sad["r_v"]) + iv.up(oc.GAMMA_HI * sad["r_z"] * sad["r_u"]))
    Vz0 = iv.up(iv.up(Fv0 + iv.up(Fu0 * Vu0)) / sad["neg_zdot_lid_lo"])
    Juu_m = oc.LAM1_HI
    Jvv_m = abs(oc.LAM2_LO)
    Jzz_m = iv.BETA_HI
    Juv_m = sad["abs_Juv"]
    Juz_m = sad["abs_Juz"]
    Jzu_m = sad["abs_Jzu"]
    Jzv_m = sad["abs_Jzv"]
    Vuz_0 = iv.up(
        iv.up(
            iv.up(Juv_m + iv.up(Jvv_m * Vu0))
            + iv.up(iv.up(Juu_m + iv.up(Juv_m * Vu0)) * Vu0)
            + iv.up(iv.up(Jzu_m + iv.up(Jzv_m * Vu0)) * Vz0)
            + iv.up(Fu0 * Vuu_0)
        )
        / sad["neg_zdot_lid_lo"]
    )
    Vzz_0 = iv.up(
        iv.up(
            iv.up(Juz_m + iv.up(Jvv_m * Vz0))
            + iv.up(iv.up(Juz_m + iv.up(Juv_m * Vz0)) * Vu0)
            + iv.up(iv.up(Jzz_m + iv.up(Jzv_m * Vz0)) * Vz0)
            + iv.up(Fu0 * Vuz_0)
        )
        / sad["neg_zdot_lid_lo"]
    )
    assert Vuu_0 <= sad["Kc"] and Vuz_0 <= sad["Kb"] and Vzz_0 <= sad["Ka"], (
        f"Lid Hessian exceeds C_sad invariant box: Vuu={Vuu_0}({sad['Kc']}), Vuz={Vuz_0}({sad['Kb']}), Vzz={Vzz_0}({sad['Ka']})"
    )

    # Exact initial Z_0 = ||d_s Omega(0)||_inf / (|u'| * |Omega_z(0)|)
    nz_lo = sad["neg_zdot_lid_lo"]
    nz_hi = sad["neg_zdot_lid_hi"]
    # Term 1: |d_s Omega_z(0)| / (nz * u'^2) <= (|Jzu| + |Jzv|*Vu0)/nz_lo + upp_max / u1_lo^2
    z0_1 = iv.up(iv.up(iv.up(Jzu_m + iv.up(Jzv_m * Vu0)) / nz_lo) + iv.up(upp_max / iv.down(u1_lo * u1_lo)))
    # Term 2: |d_s Omega_v(0)| / (nz * u'^2) <= ((|Juu|+|Juv|*Vu0)*Vu0 + (|Jvu|+|Jvv|*Vu0))/nz_lo + (Fu0*vpp_max + Fv0*upp_max)/(nz_lo * u1_lo^2)
    z0_2 = iv.up(
        iv.up(iv.up(iv.up(Juu_m + iv.up(Juv_m * Vu0)) * Vu0) + iv.up(Juv_m + iv.up(Jvv_m * Vu0))) / nz_lo
        + iv.up(
            iv.up(iv.up(Fu0 * vpp_max) + iv.up(Fv0 * upp_max)) / iv.down(nz_lo * iv.down(u1_lo * u1_lo))
        )
    )
    # Term 3: |d_s Omega_vz(0)| / (nz * u'^2) <= (|Jzu| + |Jzv|*Vu0)*Vu0/nz_lo + vpp_max / u1_lo^2
    z0_3 = iv.up(
        iv.up(iv.up(iv.up(Jzu_m + iv.up(Jzv_m * Vu0)) * Vu0) / nz_lo)
        + iv.up(vpp_max / iv.down(u1_lo * u1_lo))
    )
    Z_0 = up(1.0e-12 + max(z0_1, z0_2, z0_3))

    T_min = core["T_min_core"]
    exp_drift = iv.iv_exp(0.0, iv.up(-iv.down(sad["gronwall_drift"] * T_min)))[1]
    Z_T = iv.up(sad["Z_eq"] + iv.up(exp_drift * max(0.0, iv.up(Z_0 - sad["Z_eq"]))))

    # Exit-wall + udot_w term using exact J_uu-cancelled (omega - nu)_hi
    exp_wn = iv.iv_exp(0.0, iv.up(sad["wn_hi"] * T_min))[1]
    wall_term = iv.up(iv.up(core["C_wall_hi"] * iv.up(nz_hi / sad["udot_w_lo"])) * exp_wn)

    # Initial s_hat''/s_hat' term: (|s_hat''| / |s_hat'|) * exp(-nu_lo * T_min) / u1_lo
    dmu_max = iv.up(
        float(
            np.max(
                iv.iv_abs_max(*iv.iv_sub(cu_l, cu_h, *poly_iv(rib["dpoly_t"], core["sl_c"], core["sh_c"])))
            )
        )
    )
    shpp_max = iv.up(
        iv.up(core["ddp0c_max"] * tp)
        + iv.up(2.0 * core["dp0c_max"] * dmu_max)
        + iv.up(core["p0c_max"] * iv.up(core["ddt0c_max"] + Ku_at_core))
    )
    exp_nu = iv.iv_exp(0.0, iv.up(-iv.down(sad["nu_lo"] * T_min)))[1]
    shat_term = iv.up(iv.up(iv.up(shpp_max / core["sh0p_c_lo"]) / u1_lo) * exp_nu)

    mono_margin_full = iv.down(sad["bnd_term_lo"] - iv.up(iv.up(Z_T + wall_term) + shat_term))
    assert mono_margin_full > 0.0, (
        f"Full-term core monotonicity failed: bnd={sad['bnd_term_lo']:.4f}, Z_T={Z_T:.4f}, wall={wall_term:.4f}, shat={shat_term:.4f}"
    )
    return {
        "Vuu_0": Vuu_0,
        "Vuz_0": Vuz_0,
        "Vzz_0": Vzz_0,
        "Z_0": Z_0,
        "Z_T": Z_T,
        "wall_term": wall_term,
        "shat_term": shat_term,
        "mono_margin_full": mono_margin_full,
    }


def certify_bulk_c2(rib, delta_mid=0.30, order=8):
    """Stage 1B: Flow-presubtracted 2D C^2 + MVT certification on outer bulk |s - s_gam| >= delta_mid"""
    s_gam = rib["s_gam"]
    tp = rib["t_pad"]
    sl_list, sh_list, dtl_list, dth_list, w_list = [], [], [], [], []

    def _add_zone(a, b, n_s, n_t, wg):
        n_s = int(np.ceil(n_s*2.5))
        se = np.linspace(a, b, n_s + 1)
        te = np.linspace(-tp, +tp, n_t + 1)
        sl_list.append(np.repeat(se[:-1], n_t))
        sh_list.append(np.repeat(se[1:], n_t))
        dtl_list.append(np.tile(te[:-1], n_s))
        dth_list.append(np.tile(te[1:], n_s))
        w_list.append(np.full(n_s * n_t, wg, dtype=np.int8))

    # Left wing (wg = -1) — finely resolved in (v_u, v_s) basis for >90% strict monotonicity
    _add_zone(rib["s_min"], s_gam - 7.0, 145, 1, -1)
    _add_zone(s_gam - 7.0, s_gam - 4.0, 145, 1, -1)
    _add_zone(s_gam - 4.0, s_gam - 2.0, 150, 1, -1)
    _add_zone(s_gam - 2.0, s_gam - 1.0, 125, 1, -1)
    _add_zone(s_gam - 1.0, s_gam - 0.55, 95, 1, -1)
    _add_zone(s_gam - 0.55, s_gam - delta_mid, 75, 2, -1)
    # Right wing (wg = +1)
    _add_zone(s_gam + delta_mid, s_gam + 0.55, 75, 2, +1)
    _add_zone(s_gam + 0.55, s_gam + 1.0, 95, 1, +1)
    _add_zone(s_gam + 1.0, s_gam + 2.0, 125, 1, +1)
    _add_zone(s_gam + 2.0, s_gam + 4.0, 150, 1, +1)
    _add_zone(s_gam + 4.0, rib["s_max"], 230, 1, +1)

    p_sl = np.concatenate(sl_list)
    p_sh = np.concatenate(sh_list)
    p_dtl = np.concatenate(dtl_list)
    p_dth = np.concatenate(dth_list)
    p_wg = np.concatenate(w_list)

    certs = []
    batch_sz = 650
    for depth in range(5):
        if len(p_sl) == 0:
            break
        t_d = time.time()
        n_tot = len(p_sl)
        n_good_d = 0
        nsl, nsh, ndtl, ndth, nwg = [], [], [], [], []
        for i0 in range(0, n_tot, batch_sz):
            i1 = min(n_tot, i0 + batch_sz)
            sl = p_sl[i0:i1]
            sh = p_sh[i0:i1]
            dtl = p_dtl[i0:i1]
            dth = p_dth[i0:i1]
            wg = p_wg[i0:i1]
            sm_b = 0.5 * (sl + sh)
            outer = np.abs(sm_b - s_gam) >= 1.5
            xh_b = np.empty((len(sl), 3))
            Q_b = np.empty((len(sl), 3, 3))
            rl_b = np.empty((len(sl), 3))
            rh_b = np.empty((len(sl), 3))
            if np.any(outer):
                lo_o = ribbon_box_to_lohner(sl[outer], sh[outer], rib, dt_lo=dtl[outer], dt_hi=dth[outer])
                xh_b[outer], Q_b[outer], rl_b[outer], rh_b[outer] = lo_o
            if np.any(~outer):
                inn = ~outer
                t0i_l, t0i_h = poly_iv(rib["poly_t"], sl[inn], sh[inn])
                lo_i = st_box_to_lohner(
                    sl[inn], sh[inn], iv.down(t0i_l + dtl[inn]), iv.up(t0i_h + dth[inn])
                )
                xh_b[inn], Q_b[inn], rl_b[inn], rh_b[inn] = lo_i
            loh = (xh_b, Q_b, rl_b, rh_b)
            B0_b = _make_us_basis_B0(sm_b, rib)
            res = iv2.poincare_return_c2(
                init_lohner=loh,
                h_init=0.015625,
                order=order,
                max_t=3.5,
                apply_mvt_dr=True,
                flow_presub=True,
                mvt_m_tighten=True,
                basis_B0=B0_b,
            )

            ok = res["ok"].copy() & (res["wing_sign"] == wg) & np.isfinite(res["x1_c_lo"])
            x1l = np.where(wg < 0, -res["x1_hi"], res["x1_lo"])
            x1h = np.where(wg < 0, -res["x1_lo"], res["x1_hi"])
            y1l = np.where(wg < 0, -res["y1_hi"], res["y1_lo"])
            y1h = np.where(wg < 0, -res["y1_lo"], res["y1_hi"])
            s1l, s1h, t1l, t1h = xy_to_st_iv(x1l, x1h, y1l, y1h)
            x1cl = np.where(wg < 0, -res["x1_c_hi"], res["x1_c_lo"])
            x1ch = np.where(wg < 0, -res["x1_c_lo"], res["x1_c_hi"])
            y1cl = np.where(wg < 0, -res["y1_c_hi"], res["y1_c_lo"])
            y1ch = np.where(wg < 0, -res["y1_c_lo"], res["y1_c_hi"])
            s1cl, s1ch, t1cl, t1ch = xy_to_st_iv(x1cl, x1ch, y1cl, y1ch)
            DRl = np.where(wg[:, None, None] < 0, -res["DR_hi"], res["DR_lo"])
            DRh = np.where(wg[:, None, None] < 0, -res["DR_lo"], res["DR_hi"])
            Jxi_l, Jxi_h = _left_xy_to_st_iv(DRl, DRh)
            Jst_l, Jst_h = _j_st_xi_to_jst_iv(Jxi_l, Jxi_h, B0_b)

            chk = _check_boxes_trapping_and_cones(
                sl,
                sh,
                dtl,
                dth,
                s1l,
                s1h,
                t1l,
                t1h,
                Jst_l,
                Jst_h,
                rib,
                alpha_u_deg=ALPHA_U_DEG,
                alpha_s_deg=6.0,
                s1_c_lo=s1cl,
                s1_c_hi=s1ch,
                t1_c_lo=t1cl,
                t1_c_hi=t1ch,
                xh_c=loh[0],
            )
            phi_w = chk["phi_h"] - chk["phi_l"]
            phi_lim = np.where(np.abs(sm_b - s_gam) >= 1.2, 0.14, 0.25)
            good = ok & chk["trapped"] & chk["cu_ok"] & chk["cs_ok"] & chk["ok_1d"] & (phi_w <= phi_lim)
            if np.any(good):
                ig_all = np.where(good)[0]
                D2l_t = np.where(wg[ig_all, None, None] < 0, -res["D2R_hi"][ig_all], res["D2R_lo"][ig_all])
                D2h_t = np.where(wg[ig_all, None, None] < 0, -res["D2R_lo"][ig_all], res["D2R_hi"][ig_all])
                D2us_tl, D2us_th = _left_d2_xy_to_st_iv(D2l_t, D2h_t)
                d2_uu_abs = iv.iv_abs_max(D2us_tl[:, 0, 0], D2us_th[:, 0, 0])
                dg_est = 19.2 * d2_uu_abs / np.maximum(chk["df1_l"][ig_all] ** 2, 0.25)
                d2_lim = np.where(np.abs(sm_b[ig_all] - s_gam) >= 1.2, 35.0, 55.0)
                # At depth == 0, also split any outer box where D2_uu still straddles zero so FTC fires
                need_mono_split = (
                    (depth == 0) & (np.abs(sm_b[ig_all] - s_gam) >= 1.0) & (D2us_th[:, 0, 0] >= -0.002)
                )
                if depth < 4:
                    good[ig_all[(dg_est > d2_lim) | need_mono_split]] = False
            if np.any(good):
                g = good
                n_good_d += int(np.sum(g))
                D2l_f = np.where(wg[g, None, None] < 0, -res["D2R_hi"][g], res["D2R_lo"][g])
                D2h_f = np.where(wg[g, None, None] < 0, -res["D2R_lo"][g], res["D2R_hi"][g])
                D2us_l, D2us_h = _left_d2_xy_to_st_iv(D2l_f, D2h_f)
                X0_l, X0_h = iv.lohner_hull(loh[0][g], loh[1][g], loh[2][g], loh[3][g])
                Fz0_l, Fz0_h = iv.iv_sub(
                    *iv.iv_mul(X0_l[:, 0], X0_h[:, 0], X0_l[:, 1], X0_h[:, 1]),
                    *iv.iv_mul(iv.BETA_LO, iv.BETA_HI, iv.Z_SEC, iv.Z_SEC),
                )
                Fz1_l, Fz1_h = iv.iv_sub(
                    *iv.iv_mul(res["x1_lo"][g], res["x1_hi"][g], res["y1_lo"][g], res["y1_hi"][g]),
                    *iv.iv_mul(iv.BETA_LO, iv.BETA_HI, iv.Z_SEC, iv.Z_SEC),
                )
                assert np.all(Fz1_h < 0.0)
                abs_Fz0_hi = iv.iv_abs_max(Fz0_l, Fz0_h)
                abs_Fz1_lo = np.minimum(np.abs(Fz1_l), np.abs(Fz1_h))
                div_rate_lo = iv.down(11.0 + iv.BETA_LO)
                exp_div_hi = iv.iv_exp(
                    np.zeros(np.sum(g)), iv.up(-iv.down(div_rate_lo * res["tau_lo"][g]))
                )[1]
                det_hi = iv.up(iv.up(abs_Fz0_hi / abs_Fz1_lo) * exp_div_hi)
                certs.append(
                    {
                        "s_lo": sl[g],
                        "s_hi": sh[g],
                        "dt_lo": dtl[g],
                        "dt_hi": dth[g],
                        "wing": wg[g],
                        "B0": B0_b[g],
                        "s1_lo": s1l[g],
                        "s1_hi": s1h[g],
                        "t1_lo": t1l[g],
                        "t1_hi": t1h[g],
                        "res_l": chk["res_l"][g],
                        "res_h": chk["res_h"][g],
                        "gt_lo": res["gtau_lo"][g],
                        "gt_hi": res["gtau_hi"][g],
                        "tau_lo": res["tau_lo"][g],
                        "tau_hi": res["tau_hi"][g],
                        "phi_lo": chk["phi_l"][g],
                        "phi_hi": chk["phi_h"][g],
                        "df1_lo": chk["df1_l"][g],
                        "df1_hi": chk["df1_h"][g],
                        "ms_ref_lo": chk["ms_ref_l"][g],
                        "ms_ref_hi": chk["ms_ref_h"][g],
                        "Jst_lo": Jst_l[g],
                        "Jst_hi": Jst_h[g],
                        "D2_us_lo": D2us_l,
                        "D2_us_hi": D2us_h,
                        "det_hi": det_hi,
                    }
                )
            bad = ~good
            if np.any(bad):
                ds_b = sh[bad] - sl[bad]
                dt_b = dth[bad] - dtl[bad]
                sp_s = ds_b >= 0.7 * dt_b
                if np.any(sp_s):
                    ib = np.where(bad)[0][sp_s]
                    sm = 0.5 * (sl[ib] + sh[ib])
                    nsl.append(sl[ib])
                    nsh.append(sm)
                    ndtl.append(dtl[ib])
                    ndth.append(dth[ib])
                    nwg.append(wg[ib])
                    nsl.append(sm)
                    nsh.append(sh[ib])
                    ndtl.append(dtl[ib])
                    ndth.append(dth[ib])
                    nwg.append(wg[ib])
                if np.any(~sp_s):
                    ib = np.where(bad)[0][~sp_s]
                    dtm = 0.5 * (dtl[ib] + dth[ib])
                    nsl.append(sl[ib])
                    nsh.append(sh[ib])
                    ndtl.append(dtl[ib])
                    ndth.append(dtm)
                    nwg.append(wg[ib])
                    nsl.append(sl[ib])
                    nsh.append(sh[ib])
                    ndtl.append(dtm)
                    ndth.append(dth[ib])
                    nwg.append(wg[ib])
        print(
            f"      bulk C^2 depth={depth}: {n_good_d}/{n_tot} passed ({time.time() - t_d:.1f}s)",
            file=sys.stderr,
            flush=True,
        )
        if len(nsl) > 0:
            p_sl = np.concatenate(nsl)
            p_sh = np.concatenate(nsh)
            p_dtl = np.concatenate(ndtl)
            p_dth = np.concatenate(ndth)
            p_wg = np.concatenate(nwg)
        else:
            p_sl = np.array([])
    assert len(p_sl) == 0, f"Bulk C^2 left {len(p_sl)} uncertified boxes"
    out = {k: np.concatenate([c[k] for c in certs], axis=0) for k in certs[0].keys()}
    ord_i = np.argsort(out["s_lo"])
    return {k: out[k][ord_i] for k in out.keys()}


# ---------------------------------------------------------------------------
# 5. Stage 2: Airtight Unstable-Curve Curvature K_u(s) + Explicit s_hat Lasota-Yorke
# ---------------------------------------------------------------------------

def arrival_slopes(rib, core, table, original):
    """Ranges of slopes on the second and all later generations and flat-a comparisons."""
    a, b = original
    J, H = table["Jst_lo"], table["Jst_hi"]

    # At any fixed matrix the slope transform is fractional linear.
    # The denominator has constant nonzero sign over the full input cone.
    def coord(k, m):
        return iv_add(J[:, k, 0], H[:, k, 0], *iv_mul(J[:, k, 1], H[:, k, 1], *m))

    vs = coord(0, original)
    assert np.all((vs[0] > 0) | (vs[1] < 0))
    ends = [iv_div(*coord(1, (z, z)), *coord(0, (z, z))) for z in (a, b)]
    ul, uh = iv_hull(*ends[0], *ends[1])
    low, high = poly_iv(rib["dpoly_t"], table["s_lo"], table["s_hi"])
    for i, (x, y) in enumerate(zip(table["s_lo"], table["s_hi"])):
        if x <= core["s1_hi"] and y >= core["s1_lo"]:
            low[i], high[i] = a[i], b[i]
        else:
            mask = (table["s1_lo"] <= y) & (table["s1_hi"] >= x)
            if np.any(mask):
                low[i] = min(low[i], np.min(ul[mask]))
                high[i] = max(high[i], np.max(uh[mask]))
    l, h = iv_intersect(low, high, a, b)
    assert np.all(l <= h)
    return l, h


def distortion_bounds(rib, bulk, col, core, N=8000, M_phi=5.6, M_tau=1.5):
    """
    100% Airtight Stage 2 (ZERO D^3 R, ZERO K_s, ZERO holonomy gap, ZERO heuristics!):
      1. Merge bulk + collar (both FULL 2D C^2!) and compute exact localized unstable curvature K_u(s)
         fixed point over all of R (including core exit-wall curvature Ku_core!).
      2. Verify core lid Hessian & full-term core monotonicity using the proved K_u(core)
      3. Compute exact distortion |g_alpha'(u)| for explicit foliation s_hat(s, t) = s - p(s)*(t - t_0(s))
         with exact algebraic t''(s) cancellation
      4. Prove exact 2-step Cesaro bootstrap unsigned m-step Lasota-Yorke bound Var(h_SRB) <= Var_cert
    """
    sh_min, sh_max = rib["sh_min"], rib["sh_max"]
    L_sh_l, L_sh_h = iv.iv_sub(sh_max, sh_max, sh_min, sh_min)
    L_sh = sh_max - sh_min
    s_min, s_max = rib["s_min"], rib["s_max"]
    L_s = s_max - s_min
    s_gam = rib["s_gam"]
    dc = core["delta_core"]
    tp = rib["t_pad"]

    all2d = {}
    for k in bulk.keys():
        all2d[k] = np.concatenate([bulk[k], col[k]], axis=0)
    ord_a = np.argsort(all2d["s_lo"])
    all2d = {k: all2d[k][ord_a] for k in all2d.keys()}
    Na = len(all2d["s_lo"])
    assert _verify_rect_covered(
        s_min,
        s_max,
        -tp,
        tp,
        np.r_[all2d["s_lo"], core["sl_c"][0]],
        np.r_[all2d["s_hi"], core["sh_c"][-1]],
        np.r_[all2d["dt_lo"], -tp],
        np.r_[all2d["dt_hi"], tp],
    )

    # --- 1. Certified Forward-Invariant Localized Unstable Curvature K_u(s) ---
    Ku_rhs, contr_u, d2s_l, d2s_h, d2t_l, d2t_h = _compute_ku_rhs_and_d2_on_boxes(
        all2d["s_lo"],
        all2d["s_hi"],
        all2d["s1_lo"],
        all2d["s1_hi"],
        all2d["B0"],
        all2d["Jst_lo"],
        all2d["Jst_hi"],
        all2d["D2_us_lo"],
        all2d["D2_us_hi"],
        all2d["det_hi"],
        rib,
        alpha_u_deg=ALPHA_U_DEG,
    )
    contr_u_max = float(np.max(contr_u))
    assert contr_u_max < 0.05, f"Unstable curvature contraction failed: {contr_u_max}"
    Ku_global_rhs = max(float(np.max(Ku_rhs)), core["Ku_core"])
    Ku_global = iv.up(Ku_global_rhs / iv.down(1.0 - contr_u_max))

    # Build localized K_u(s) lookup grid on M_ku = 2000 bins over s in [s_min, s_max] by pushing forward from all2d + core
    # Invariant test: if K_u_box(s1) >= max_{R(p) in s1} (Ku_rhs(p) + contr_u(p) * K_u(p)), then U(K_u) is forward-invariant
    M_ku = 2000
    Ku_grid = np.full(M_ku, Ku_global, dtype=np.float64)
    # Initial curve gamma_0 has curvature |t_0''(s)|:
    se_ku = np.linspace(s_min, s_max, M_ku + 1)
    ddt0_gl, ddt0_gh = poly_iv(rib["ddpoly_t"], se_ku[:-1], se_ku[1:])
    Ku_init = iv.iv_abs_max(ddt0_gl, ddt0_gh)
    src_i0 = np.clip(np.floor((all2d["s_lo"] - s_min) / L_s * M_ku).astype(int) - 1, 0, M_ku - 1)
    src_i1 = np.clip(np.ceil((all2d["s_hi"] - s_min) / L_s * M_ku).astype(int) + 1, 0, M_ku - 1)
    dst_i0 = np.clip(np.floor((all2d["s1_lo"] - s_min) / L_s * M_ku).astype(int) - 1, 0, M_ku - 1)
    dst_i1 = np.clip(np.ceil((all2d["s1_hi"] - s_min) / L_s * M_ku).astype(int) + 1, 0, M_ku - 1)
    cdst_0 = max(0, int(math.floor((core["s1_lo"] - s_min) / L_s * M_ku)) - 1)
    cdst_1 = min(M_ku - 1, int(math.ceil((core["s1_hi"] - s_min) / L_s * M_ku)) + 1)
    # Iterate monotone operator F(K) = max(Ku_init, pushforward(K)) starting from Ku_global -> guaranteed upper fixed point
    for _it in range(4):
        Ku_next = Ku_init.copy()
        Ku_next[cdst_0 : cdst_1 + 1] = np.maximum(Ku_next[cdst_0 : cdst_1 + 1], core["Ku_core"])
        for k in range(Na):
            ku_in = float(np.max(Ku_grid[src_i0[k] : src_i1[k] + 1]))
            ku_out = iv.up(Ku_rhs[k] + iv.up(contr_u[k] * ku_in))
            sl_d = Ku_next[dst_i0[k] : dst_i1[k] + 1]
            np.maximum(sl_d, ku_out, out=sl_d)
        # Ensure monotone contraction: Ku_next <= Ku_grid (always true if Ku_global >= Ku_init!)
        Ku_grid = np.minimum(Ku_grid, Ku_next)
    # Explicit certification pass: verify F(Ku_grid) <= Ku_grid EVERYWHERE
    Ku_chk = Ku_init.copy()
    Ku_chk[cdst_0 : cdst_1 + 1] = np.maximum(Ku_chk[cdst_0 : cdst_1 + 1], core["Ku_core"])
    for k in range(Na):
        ku_in = float(np.max(Ku_grid[src_i0[k] : src_i1[k] + 1]))
        ku_out = iv.up(Ku_rhs[k] + iv.up(contr_u[k] * ku_in))
        sl_d = Ku_chk[dst_i0[k] : dst_i1[k] + 1]
        np.maximum(sl_d, ku_out, out=sl_d)
    for lower, upper, i, j in [
        (all2d["s_lo"], all2d["s_hi"], src_i0, src_i1),
        (all2d["s1_lo"], all2d["s1_hi"], dst_i0, dst_i1),
    ]:
        assert np.all(se_ku[i] <= lower) and np.all(se_ku[j + 1] >= upper)
    assert se_ku[cdst_0] <= core["s1_lo"] and se_ku[cdst_1 + 1] >= core["s1_hi"]
    assert np.all(Ku_chk <= Ku_grid), (
        f"Localized K_u invariance check failed max excess={np.max(Ku_chk - Ku_grid)}"
    )

    # Look up proved K_u at core and certify core lid Hessian + full-term core monotonicity
    c_k0 = max(0, int(math.floor((s_gam - dc - s_min) / L_s * M_ku)) - 1)
    c_k1 = min(M_ku - 1, int(math.ceil((s_gam + dc - s_min) / L_s * M_ku)) + 1)
    assert se_ku[c_k0] <= down(s_gam - dc) and se_ku[c_k1 + 1] >= up(s_gam + dc)
    Ku_at_core = float(np.max(Ku_grid[c_k0 : c_k1 + 1]))
    core_mono = certify_core_lid_hessian_and_monotonicity(core, Ku_at_core, rib)

    # --- 2. Exact Distortion |g_alpha'(u)| on Every 2D Box (with Exact t'' Cancellation!) ---
    tan_au_l, tan_au_h = iv.iv_tan_deg(ALPHA_U_DEG)
    mu0_l, mu0_h = poly_iv(rib["dpoly_t"], all2d["s_lo"], all2d["s_hi"])
    ddt0_l, ddt0_h = poly_iv(rib["ddpoly_t"], all2d["s_lo"], all2d["s_hi"])
    cu_l, cu_h = _cone_slope_bounds(mu0_l, mu0_h, tan_au_l, tan_au_h)
    cu_l, cu_h = arrival_slopes(rib, core, all2d, (cu_l,cu_h))
    all2d['arr_l'], all2d['arr_h'] = cu_l,cu_h
    d2s_l,d2s_h,d2t_l,d2t_h = _d2_us_along_cone_iv(all2d["B0"], all2d["D2_us_lo"], all2d["D2_us_hi"], cu_l, cu_h)
    dmu0_l, dmu0_h = iv.iv_sub(cu_l, cu_h, mu0_l, mu0_h)
    p0_l, p0_h = poly_iv(rib["poly_p"], all2d["s_lo"], all2d["s_hi"])
    dp0_l, dp0_h = poly_iv(rib["dpoly_p"], all2d["s_lo"], all2d["s_hi"])
    ddp0_l, ddp0_h = poly_iv(rib["ddpoly_p"], all2d["s_lo"], all2d["s_hi"])
    A0_l, A0_h = iv.iv_add(
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp0_l, dp0_h, all2d["dt_lo"], all2d["dt_hi"])),
        *iv.iv_mul(p0_l, p0_h, mu0_l, mu0_h),
    )
    B0_l, B0_h = -p0_h, -p0_l
    sh0p_l, sh0p_h = iv.iv_add(A0_l, A0_h, *iv.iv_mul(B0_l, B0_h, cu_l, cu_h))
    # E0 = -p0'' * dt - 2 * p0' * (t' - t_0') + p0 * t_0''
    E0_l, E0_h = iv.iv_add(
        *iv.iv_sub(
            *iv.iv_mul(-ddp0_h, -ddp0_l, all2d["dt_lo"], all2d["dt_hi"]),
            *iv.iv_scale_pos(2.0, *iv.iv_mul(dp0_l, dp0_h, dmu0_l, dmu0_h)),
        ),
        *iv.iv_mul(p0_l, p0_h, ddt0_l, ddt0_h),
    )

    mu1_0_l, mu1_0_h = poly_iv(rib["dpoly_t"], all2d["s1_lo"], all2d["s1_hi"])
    ddt1_l, ddt1_h = poly_iv(rib["ddpoly_t"], all2d["s1_lo"], all2d["s1_hi"])
    p1_l, p1_h = poly_iv(rib["poly_p"], all2d["s1_lo"], all2d["s1_hi"])
    dp1_l, dp1_h = poly_iv(rib["dpoly_p"], all2d["s1_lo"], all2d["s1_hi"])
    ddp1_l, ddp1_h = poly_iv(rib["ddpoly_p"], all2d["s1_lo"], all2d["s1_hi"])
    A1_l, A1_h = iv.iv_add(
        *iv.iv_sub(1.0, 1.0, *iv.iv_mul(dp1_l, dp1_h, all2d["res_l"], all2d["res_h"])),
        *iv.iv_mul(p1_l, p1_h, mu1_0_l, mu1_0_h),
    )
    B1_l, B1_h = -p1_h, -p1_l

    Jst_l, Jst_h = all2d["Jst_lo"], all2d["Jst_hi"]
    s1p_l, s1p_h = iv.iv_add(
        Jst_l[:, 0, 0], Jst_h[:, 0, 0], *iv.iv_mul(Jst_l[:, 0, 1], Jst_h[:, 0, 1], cu_l, cu_h)
    )
    t1p_l, t1p_h = iv.iv_add(
        Jst_l[:, 1, 0], Jst_h[:, 1, 0], *iv.iv_mul(Jst_l[:, 1, 1], Jst_h[:, 1, 1], cu_l, cu_h)
    )
    k0_l, k0_h = iv.iv_add(
        *iv.iv_mul(A1_l, A1_h, Jst_l[:, 0, 0], Jst_h[:, 0, 0]),
        *iv.iv_mul(B1_l, B1_h, Jst_l[:, 1, 0], Jst_h[:, 1, 0]),
    )
    k1_l, k1_h = iv.iv_add(
        *iv.iv_mul(A1_l, A1_h, Jst_l[:, 0, 1], Jst_h[:, 0, 1]),
        *iv.iv_mul(B1_l, B1_h, Jst_l[:, 1, 1], Jst_h[:, 1, 1]),
    )
    sh1p_l, sh1p_h = iv.iv_add(k0_l, k0_h, *iv.iv_mul(k1_l, k1_h, cu_l, cu_h))
    # dA1/ds = (-p1''*res + 2*p1'*mu1_0 + p1*ddt1)*s1' - p1'*t1',  dB1/ds = -p1'*s1'
    dA1_l, dA1_h = iv.iv_sub(
        *iv.iv_mul(
            *iv.iv_add(
                *iv.iv_add(
                    *iv.iv_mul(-ddp1_h, -ddp1_l, all2d["res_l"], all2d["res_h"]),
                    *iv.iv_scale_pos(2.0, *iv.iv_mul(dp1_l, dp1_h, mu1_0_l, mu1_0_h)),
                ),
                *iv.iv_mul(p1_l, p1_h, ddt1_l, ddt1_h),
            ),
            s1p_l,
            s1p_h,
        ),
        *iv.iv_mul(dp1_l, dp1_h, t1p_l, t1p_h),
    )
    dB1_l, dB1_h = iv.iv_mul(-dp1_h, -dp1_l, s1p_l, s1p_h)
    # E1 = A1*d2s + B1*d2t + dA1*s1' + dB1*t1'
    E1_l, E1_h = iv.iv_add(
        *iv.iv_add(*iv.iv_mul(A1_l, A1_h, d2s_l, d2s_h), *iv.iv_mul(B1_l, B1_h, d2t_l, d2t_h)),
        *iv.iv_add(*iv.iv_mul(dA1_l, dA1_h, s1p_l, s1p_h), *iv.iv_mul(dB1_l, dB1_h, t1p_l, t1p_h)),
    )
    # Exact signed numerator of Phi''(s_hat): main +- |tpp_c| * Ku_box
    tpp_c_l, tpp_c_h = iv.iv_sub(*iv.iv_mul(k1_l, k1_h, A0_l, A0_h), *iv.iv_mul(k0_l, k0_h, B0_l, B0_h))
    Ku_box = np.array(
        [float(np.max(Ku_grid[src_i0[k] : src_i1[k] + 1])) for k in range(Na)], dtype=np.float64
    )
    main_l, main_h = iv.iv_sub(
        *iv.iv_mul(E1_l, E1_h, sh0p_l, sh0p_h), *iv.iv_mul(E0_l, E0_h, sh1p_l, sh1p_h)
    )
    tpp_rad = iv.up(iv.iv_abs_max(tpp_c_l, tpp_c_h) * Ku_box)
    num_s_l = iv.down(main_l - tpp_rad)
    num_s_h = iv.up(main_h + tpp_rad)
    num_abs = iv.iv_abs_max(num_s_l, num_s_h)
    # Denominator: |sh1p|^2 * |sh0p| >= (df1_lo * sh0p_lo)^2 * sh0p_lo
    assert np.all(sh0p_l > 0) and np.all(np.isfinite(num_abs))
    assert np.all(np.where(all2d["wing"] > 0, sh1p_l > 0, sh1p_h < 0))
    sh1p_lo = iv.down(all2d["df1_lo"] * sh0p_l)
    sh1p_lo = np.maximum(sh1p_lo, np.minimum(np.abs(sh1p_l), np.abs(sh1p_h)))
    den_lo = iv.down(iv.down(sh1p_lo * sh1p_lo) * sh0p_l)
    dg_u_hi = iv.up(iv.up(L_sh_h * num_abs) / den_lo)
    # Strict sign of Phi''(s_hat) on each box:
    #   Left wing (wg=-1): Phi' < 0, g = -1/Phi', g' = +Phi''/(Phi')^2 < 0 iff num_s_h < 0
    #   Right wing (wg=+1): Phi' > 0, g = +1/Phi', g' = -Phi''/(Phi')^2 > 0 iff num_s_h < 0
    box_mono_sign = num_s_h < 0.0

    # --- 3. Populate Exact N-Bin Arrays (in EXACT s_hat coordinate!) & Pure Cesaro Initial V_0 ---
    u_edges = np.linspace(0.0, 1.0, N + 1)
    h_u_lo, h_u_hi = iv.exact_rational_interval(1, N)
    ul_lo = iv.down(np.arange(N, dtype=np.float64) * h_u_lo)
    uh_hi = np.minimum(1.0, iv.up(np.arange(1, N + 1, dtype=np.float64) * h_u_hi))
    shl_n = iv.down(sh_min + iv.down(L_sh_l * ul_lo))
    shh_n = iv.up(sh_min + iv.up(L_sh_h * uh_hi))

    f_lo_n = np.full(N, np.inf)
    f_hi_n = np.full(N, -np.inf)
    g_lo_n = np.full(N, np.inf)
    g_hi_n = np.zeros(N)
    dg_hi_n = np.zeros(N)
    # Enclose the signed distortion sigma*g' as well.
    yp_max = iv.iv_abs_max(sh1p_l,sh1p_h)
    den_hi = iv.up(iv.up(yp_max * yp_max) * sh0p_h)
    sd_l,sd_h = iv.iv_div(*iv.iv_mul(L_sh_l,L_sh_h,-num_s_h,-num_s_l),den_lo,den_hi)
    signed_lo = np.full(N,np.inf)
    signed_hi = np.full(N,-np.inf)
    df_lo_n = np.full(N, np.inf)
    bin_mono_ok = np.ones(N, dtype=bool)
    bin_wing_mask = np.zeros(N, dtype=np.int8)
    is_core_n = np.zeros(N, dtype=bool)
    phi_lo_b = np.full(N, np.inf)
    phi_hi_b = np.full(N, -np.inf)
    tau_lo_b = np.full(N, np.inf)
    tau_hi_b = np.full(N, -np.inf)
    phi_raw_hi_b = np.full(N, -np.inf)
    tau_raw_hi_b = np.full(N, -np.inf)

    # Exact s_hat range of each 2D box (using exact dt_lo..dt_hi and trapped res_l..res_h — zero t_0(s) wrapping!):
    # Intersect with exact proved domain [sh_min, sh_max] (every (s, t) in R satisfies s_hat in [sh_min, sh_max]!).
    p0b_l, p0b_h = poly_iv(rib["poly_p"], all2d["s_lo"], all2d["s_hi"])
    sh0_l, sh0_h = iv.iv_sub(
        all2d["s_lo"], all2d["s_hi"], *iv.iv_mul(p0b_l, p0b_h, all2d["dt_lo"], all2d["dt_hi"])
    )
    sh0_l = np.maximum(sh0_l, sh_min)
    sh0_h = np.minimum(sh0_h, sh_max)
    assert np.all(sh0_l <= sh0_h), "Empty sh0 after domain intersection"
    p1b_l, p1b_h = poly_iv(rib["poly_p"], all2d["s1_lo"], all2d["s1_hi"])
    sh1_l, sh1_h = iv.iv_sub(
        all2d["s1_lo"], all2d["s1_hi"], *iv.iv_mul(p1b_l, p1b_h, all2d["res_l"], all2d["res_h"])
    )
    fl_a = iv.down(iv.down(sh1_l - sh_min) / L_sh_h)
    fh_a = iv.up(iv.up(sh1_h - sh_min) / L_sh_l)
    gl_a = iv.down(1.0 / all2d["df1_hi"])
    gh_a = iv.up(1.0 / all2d["df1_lo"])
    wg_a = all2d["wing"]

    bi0 = np.clip(np.floor((sh0_l - sh_min) / L_sh * N).astype(int) - 2, 0, N - 1)
    bi1 = np.clip(np.ceil((sh0_h - sh_min) / L_sh * N).astype(int) + 2, 0, N - 1)
    assert np.all((bi0 == 0) | (shh_n[bi0 - 1] < sh0_l))
    assert np.all((bi1 == N - 1) | (shl_n[np.minimum(bi1 + 1, N - 1)] > sh0_h))
    assert np.all(shl_n[bi0] <= sh0_l) and np.all(shh_n[bi1] >= sh0_h), "Box bin-index margin insufficient"
    for k in range(Na):
        wbit = 1 if wg_a[k] < 0 else 2
        plk = min(M_phi, all2d["phi_lo"][k])
        phk = min(M_phi, all2d["phi_hi"][k])
        tlk = min(M_tau, all2d["tau_lo"][k])
        thk = min(M_tau, all2d["tau_hi"][k])
        for j in range(bi0[k], bi1[k] + 1):
            if shh_n[j] >= sh0_l[k] and shl_n[j] <= sh0_h[k]:
                if fl_a[k] < f_lo_n[j]:
                    f_lo_n[j] = fl_a[k]
                if fh_a[k] > f_hi_n[j]:
                    f_hi_n[j] = fh_a[k]
                if gl_a[k] < g_lo_n[j]:
                    g_lo_n[j] = gl_a[k]
                if gh_a[k] > g_hi_n[j]:
                    g_hi_n[j] = gh_a[k]
                if all2d["df1_lo"][k] < df_lo_n[j]:
                    df_lo_n[j] = all2d["df1_lo"][k]
                if dg_u_hi[k] > dg_hi_n[j]:
                    dg_hi_n[j] = dg_u_hi[k]
                signed_lo[j] = min(signed_lo[j],sd_l[k])
                signed_hi[j] = max(signed_hi[j],sd_h[k])
                if not box_mono_sign[k]:
                    bin_mono_ok[j] = False
                bin_wing_mask[j] |= wbit
                if plk < phi_lo_b[j]:
                    phi_lo_b[j] = plk
                if phk > phi_hi_b[j]:
                    phi_hi_b[j] = phk
                if tlk < tau_lo_b[j]:
                    tau_lo_b[j] = tlk
                if thk > tau_hi_b[j]:
                    tau_hi_b[j] = thk
                if all2d["phi_hi"][k] > phi_raw_hi_b[j]:
                    phi_raw_hi_b[j] = all2d["phi_hi"][k]
                if all2d["tau_hi"][k] > tau_raw_hi_b[j]:
                    tau_raw_hi_b[j] = all2d["tau_hi"][k]

    # Exact core s_hat domain & image using LOCAL poly_p bounds on core & core exit slice
    pc_l, pc_h = poly_iv(rib["poly_p"], np.array([iv.down(s_gam - dc)]), np.array([iv.up(s_gam + dc)]))
    p_core_abs = float(iv.iv_abs_max(pc_l, pc_h)[0])
    sh_core_lo = iv.down(iv.down(s_gam - dc) - iv.up(p_core_abs * tp))
    sh_core_hi = iv.up(iv.up(s_gam + dc) + iv.up(p_core_abs * tp))
    pc1_l, pc1_h = poly_iv(rib["poly_p"], np.array([core["s1_lo"]]), np.array([core["s1_hi"]]))
    p_c1_abs = float(iv.iv_abs_max(pc1_l, pc1_h)[0])
    sh1c_lo = iv.down(core["s1_lo"] - iv.up(p_c1_abs * tp))
    sh1c_hi = iv.up(core["s1_hi"] + iv.up(p_c1_abs * tp))
    fcore_lo = iv.down(iv.down(sh1c_lo - sh_min) / L_sh_h)
    fcore_hi = iv.up(iv.up(sh1c_hi - sh_min) / L_sh_l)
    df_core_lo = iv.down(
        core["pref_1d_lo"] * iv.iv_exp(iv.down(core["sad"]["omega_lo"] * core["T_min_core"]), 0.0)[0]
    )
    g_core_hi = iv.up(1.0 / df_core_lo)

    Tsad_min = core["T_min_core"]
    tau_core_lo = min(M_tau, iv.down(iv.down(core["tin_lo"] + core["tout_lo"]) + Tsad_min))
    phi_core_lo = min(
        M_phi, iv.down(iv.iv_log(core["pref_1d_lo"], 1.0)[0] + iv.down(core["sad"]["omega_lo"] * Tsad_min))
    )

    for j in range(N):
        if shh_n[j] >= sh_core_lo and shl_n[j] <= sh_core_hi:
            if fcore_lo < f_lo_n[j]:
                f_lo_n[j] = fcore_lo
            if fcore_hi > f_hi_n[j]:
                f_hi_n[j] = fcore_hi
            if g_core_hi > g_hi_n[j]:
                g_hi_n[j] = g_core_hi
            if df_core_lo < df_lo_n[j]:
                df_lo_n[j] = df_core_lo
            g_lo_n[j] = 0.0
            is_core_n[j] = True
            bin_wing_mask[j] |= 3
            signed_lo[j] = min(signed_lo[j],0.0)
            signed_hi[j] = max(signed_hi[j],0.0)
            phi_lo_b[j] = min(phi_lo_b[j], phi_core_lo)
            phi_hi_b[j] = M_phi
            tau_lo_b[j] = min(tau_lo_b[j], tau_core_lo)
            tau_hi_b[j] = M_tau

    assert np.all(np.isfinite(dg_hi_n))
    assert np.all(np.isfinite(f_lo_n) & (f_lo_n <= f_hi_n) & np.isfinite(g_lo_n) & np.isfinite(df_lo_n)), (
        "Uncovered bin in N"
    )
    assert np.all(
        np.isfinite(phi_lo_b) & (phi_lo_b <= phi_hi_b) & np.isfinite(tau_lo_b) & (tau_lo_b <= tau_hi_b)
    ), "Uncovered observable bin"
    f_lo_glob = float(np.min(f_lo_n))
    f_hi_glob = float(np.max(f_hi_n))
    assert f_lo_glob > 0.0 and f_hi_glob < 1.0, (
        f"u(R(R)) not strictly inside (0, 1): [{f_lo_glob:.5f}, {f_hi_glob:.5f}]"
    )
    j_lo_idx = np.maximum(0, np.floor(iv.down(f_lo_n * N)).astype(int))
    j_hi_idx = np.minimum(N - 1, np.floor(iv.up(f_hi_n * N)).astype(int))
    assert np.all(ul_lo[j_lo_idx] <= f_lo_n) and np.all(uh_hi[j_hi_idx] >= f_hi_n), (
        "DP image index containment failed"
    )
    return {
        "all2d": all2d,
        "N": N,
        "tau_lo_b": tau_lo_b,
        "ghi": g_hi_n,
        "dghi": dg_hi_n,
        "glo": g_lo_n,
        "sd_l": signed_lo,
        "sd_h": signed_hi,
        "wings": bin_wing_mask,
        "jlo": j_lo_idx,
        "jhi": j_hi_idx,
        "g_core_hi": g_core_hi,
        "df_core_lo": df_core_lo,
        "df_lo_n": df_lo_n,
        "sh_core_lo": sh_core_lo,
        "sh_core_hi": sh_core_hi,
        "is_core_n": is_core_n,
    }


# ---------------------------------------------------------------------------
# 6. Stage 3 & 4: Fiber-Box Preimage Ulam + Joint (V, eps_P) Adjoint Bootstrap
# ---------------------------------------------------------------------------
def _rk4_find_preimages_shat(rib, N):
    sh_min, sh_max = rib["sh_min"], rib["sh_max"]
    L_sh = sh_max - sh_min
    s_gam = rib["s_gam"]
    M_s = 1400
    u_g = np.linspace(0.0, 1.0, M_s)
    sL = s_gam - 4.5e-7 - (s_gam - 4.5e-7 - rib["s_min"]) * ((1.0 - u_g) ** 2.2)
    sR = s_gam + 4.5e-7 + (rib["s_max"] - s_gam - 4.5e-7) * (u_g**2.2)
    s_all = np.concatenate([sL, sR])
    t_all = np.polyval(rib["poly_t"], s_all)
    x0 = s_all * SP_MID[0] + t_all * ES_MID[0]
    y0 = s_all * SP_MID[1] + t_all * ES_MID[1]
    x1, y1, _, wing = _rk4_lorenz_batch(x0, y0, dt=0.0025, max_t=10.0)
    x1f = np.where(wing < 0, -x1, x1)
    y1f = np.where(wing < 0, -y1, y1)
    s1f = x1f * SP_MID[0] + y1f * SP_MID[1]
    t1f = x1f * ES_MID[0] + y1f * ES_MID[1]
    sh1 = s1f - np.polyval(rib["poly_p"], s1f) * (t1f - np.polyval(rib["poly_t"], s1f))
    u1_all = (sh1 - sh_min) / L_sh
    u_all = (s_all - sh_min) / L_sh

    uL, fL = u_all[:M_s], u1_all[:M_s]
    uR, fR = u_all[M_s:], u1_all[M_s:]
    oL = np.argsort(fL)
    oR = np.argsort(fR)
    fL_s, uL_s = fL[oL], uL[oL]
    fR_s, uR_s = fR[oR], uR[oR]
    y_edges = np.linspace(0.0, 1.0, N + 1)
    mL = (y_edges >= fL_s[0] + 1e-6) & (y_edges <= fL_s[-1] - 1e-6)
    mR = (y_edges >= fR_s[0] + 1e-6) & (y_edges <= fR_s[-1] - 1e-6)
    cand_L = np.full(N + 1, np.nan)
    cand_R = np.full(N + 1, np.nan)
    cand_L[mL] = np.interp(y_edges[mL], fL_s, uL_s)
    cand_R[mR] = np.interp(y_edges[mR], fR_s, uR_s)

    def _eval_u(uv, dt_rk):
        sv = sh_min + L_sh * uv
        tv = np.polyval(rib["poly_t"], sv)
        xv = sv * SP_MID[0] + tv * ES_MID[0]
        yv = sv * SP_MID[1] + tv * ES_MID[1]
        x1v, y1v, _, wv = _rk4_lorenz_batch(xv, yv, dt=dt_rk, max_t=9.0)
        x1v = np.where(wv < 0, -x1v, x1v)
        y1v = np.where(wv < 0, -y1v, y1v)
        s1v = x1v * SP_MID[0] + y1v * SP_MID[1]
        t1v = x1v * ES_MID[0] + y1v * ES_MID[1]
        sh1v = s1v - np.polyval(rib["poly_p"], s1v) * (t1v - np.polyval(rib["poly_t"], s1v))
        return (sh1v - sh_min) / L_sh

    for cand, mask in [(cand_L, mL), (cand_R, mR)]:
        idx = np.where(mask)[0]
        uc = cand[idx].copy()
        yt = y_edges[idx]
        for dt_rk, eps in [(0.0025, 1e-6), (0.0015, 1e-7), (0.0015, 1e-7)]:
            f0 = _eval_u(uc, dt_rk)
            fp = (_eval_u(uc + eps, dt_rk) - f0) / eps
            ok_n = np.isfinite(f0) & np.isfinite(fp) & (np.abs(fp) > 0.5)
            uc[ok_n] -= np.clip((f0[ok_n] - yt[ok_n]) / fp[ok_n], -5e-4, 5e-4)
        cand[idx] = uc
    return cand_L, cand_R


def _fiber_to_lohner(sh0_arr, rib, dt_lo=None, dt_hi=None, rad=0.0):
    """
    Build exact certified thin Lohner parallelogram covering the fiber (or sub-fiber):
      F([sh0-rad,sh0+rad]; [dt_lo, dt_hi]) = {(s, t) in R : |s_hat(s, t) - sh0| <= rad, t - t_0(s) in [dt_lo, dt_hi]}
    for each exact float64 scalar sh0 in sh0_arr
    """
    sh0 = np.asarray(sh0_arr, dtype=np.float64)
    B = len(sh0)
    tp = rib["t_pad"]
    if dt_lo is None:
        dt_lo_a = np.full(B, -tp, dtype=np.float64)
        dt_hi_a = np.full(B, +tp, dtype=np.float64)
    else:
        dt_lo_a = np.broadcast_to(np.asarray(dt_lo, dtype=np.float64), (B,)).copy()
        dt_hi_a = np.broadcast_to(np.asarray(dt_hi, dtype=np.float64), (B,)).copy()
    dtm = 0.5 * (dt_lo_a + dt_hi_a)

    # Approximate center s_c on sub-fiber (pure float64 hint; rigorously enclosed below!)
    sc = sh0.copy()
    if np.any(dtm != 0.0):
        for _ in range(3):
            pv = np.polyval(rib["poly_p"], sc)
            dpv = np.polyval(rib["dpoly_p"], sc)
            sc = sc - (sc - pv * dtm - sh0) / (1.0 - dpv * dtm)

    # Self-consistent a priori s-bracket along the entire fiber: |s - sh0| <= rad + p_abs_max * tp
    # Use 3.0x factor so [sc - s_rad, sc + s_rad] is strictly inside [sl, sh] even at ribbon ends where den_l*fac_l ~ 0.43
    ds_max = iv.up(iv.up(3.0 * iv.up(rib["p_abs_max"] * tp)) + 1e-6)
    ds_max = iv.up(ds_max + rad)
    sl = iv.down(sh0 - ds_max)
    sh = iv.up(sh0 + ds_max)
    p_l, p_h = poly_iv(rib["poly_p"], sl, sh)
    ds_max2 = iv.up(iv.up(3.0 * iv.up(iv.iv_abs_max(p_l, p_h) * tp)) + 1e-6)
    ds_max2 = iv.up(ds_max2 + rad)
    assert np.all(ds_max2 <= ds_max), "Fiber ds_max bracket violated"
    sl = iv.down(sh0 - ds_max2)
    sh = iv.up(sh0 + ds_max2)
    p_l, p_h = poly_iv(rib["poly_p"], sl, sh)
    dp_l, dp_h = poly_iv(rib["dpoly_p"], sl, sh)
    dt0_l, dt0_h = poly_iv(rib["dpoly_t"], sl, sh)

    t0c_l, t0c_h = poly_iv(rib["poly_t"], sc, sc)
    tc_l, tc_h = iv.iv_add(t0c_l, t0c_h, dtm, dtm)
    tc = 0.5 * (tc_l + tc_h)
    etc_l, etc_h = iv.iv_sub(tc_l, tc_h, tc, tc)
    shc_l, shc_h = s_hat_iv(sc, sc, tc, tc, rib)
    rsh_l, rsh_h = iv.iv_sub(down(sh0-rad), up(sh0+rad), shc_l, shc_h)

    den_l, den_h = iv.iv_sub(
        *iv.iv_add(1.0, 1.0, *iv.iv_mul(p_l, p_h, dt0_l, dt0_h)), *iv.iv_mul(dp_l, dp_h, -tp, tp)
    )
    assert np.all(den_l > 0.5), f"Fiber denominator too small: {np.min(den_l)}"
    assert np.all((sc >= sl) & (sc <= sh))
    assert np.all(sl > rib["s_min"]) and np.all(sh < rib["s_max"])
    ds_center = iv.up(iv.iv_abs_max(rsh_l, rsh_h) / den_l)
    m_l, m_h = iv.iv_div(p_l, p_h, den_l, den_h)
    m0 = 0.5 * (m_l + m_h)
    dm_max = iv.iv_abs_max(*iv.iv_sub(m_l, m_h, m0, m0))

    dt_hw = iv_abs_max(*iv_sub(dt_lo_a, dt_hi_a, dtm, dtm))
    dt0_abs = iv.iv_abs_max(dt0_l, dt0_h)
    m_abs = iv.iv_abs_max(m_l, m_h)
    fac_l = iv.down(1.0 - iv.up(dt0_abs * m_abs))
    assert np.all(fac_l > 0.5), f"Fiber contraction factor too small: {np.min(fac_l)}"
    y_max = iv.up(iv.up(iv.up(dt_hw + iv.iv_abs_max(etc_l, etc_h)) + iv.up(dt0_abs * ds_center)) / fac_l)
    s_rad = iv.up(ds_center + iv.up(m_abs * y_max))
    assert np.all(iv.down(sc - s_rad) >= sl) and np.all(iv.up(sc + s_rad) <= sh), (
        "Sub-fiber s-bracket violated"
    )
    eps_s = iv.up(ds_center + iv.up(dm_max * y_max))

    nrm = np.hypot(m0, 1.0)
    c0 = m0 / nrm
    s0n = 1.0 / nrm
    E0x = c0 * SP_MID[0] + s0n * ES_MID[0]
    E0y = c0 * SP_MID[1] + s0n * ES_MID[1]
    E1x = s0n * SP_MID[0] - c0 * ES_MID[0]
    E1y = s0n * SP_MID[1] - c0 * ES_MID[1]
    Q = np.zeros((B, 3, 3), dtype=np.float64)
    Q[:, 0, 0] = E0x
    Q[:, 1, 0] = E0y
    Q[:, 0, 1] = E1x
    Q[:, 1, 1] = E1y
    Q[:, 2, 2] = 1.0

    xm_l, xm_h = iv.iv_add(*iv.iv_mul(SP_X_LO, SP_X_HI, sc, sc), *iv.iv_mul(ES_X_LO, ES_X_HI, tc, tc))
    ym_l, ym_h = iv.iv_add(*iv.iv_mul(SP_Y_LO, SP_Y_HI, sc, sc), *iv.iv_mul(ES_Y_LO, ES_Y_HI, tc, tc))
    xh = 0.5 * (xm_l + xm_h)
    yh = 0.5 * (ym_l + ym_h)
    ex_l, ex_h = iv.iv_sub(xm_l, xm_h, xh, xh)
    ey_l, ey_h = iv.iv_sub(ym_l, ym_h, yh, yh)

    ax_l, ax_h = iv.iv_add(*iv.iv_mul(SP_X_LO, SP_X_HI, m0, m0), ES_X_LO, ES_X_HI)
    ay_l, ay_h = iv.iv_add(*iv.iv_mul(SP_Y_LO, SP_Y_HI, m0, m0), ES_Y_LO, ES_Y_HI)

    def _proj(vx, vy):
        ce_l, ce_h = iv.iv_add(*iv.iv_mul(vx, vx, ex_l, ex_h), *iv.iv_mul(vy, vy, ey_l, ey_h))
        ky_l, ky_h = iv.iv_add(*iv.iv_mul(vx, vx, ax_l, ax_h), *iv.iv_mul(vy, vy, ay_l, ay_h))
        kr_l, kr_h = iv.iv_add(*iv.iv_mul(vx, vx, SP_X_LO, SP_X_HI), *iv.iv_mul(vy, vy, SP_Y_LO, SP_Y_HI))
        return iv.iv_add(
            ce_l,
            ce_h,
            *iv.iv_add(*iv.iv_mul(ky_l, ky_h, -y_max, y_max), *iv.iv_mul(kr_l, kr_h, -eps_s, eps_s)),
        )

    r0_l, r0_h = _proj(E0x, E0y)
    r1_l, r1_h = _proj(E1x, E1y)
    pad = _check_orth_pad(Q, r0_l, r0_h, r1_l, r1_h)
    x_hat = np.stack([xh, yh, np.full(B, iv.Z_SEC, dtype=np.float64)], axis=1)
    r_lo = np.stack([iv.down(r0_l - pad), iv.down(r1_l - pad), np.zeros(B, dtype=np.float64)], axis=1)
    r_hi = np.stack([iv.up(r0_h + pad), iv.up(r1_h + pad), np.zeros(B, dtype=np.float64)], axis=1)
    return x_hat, Q, r_lo, r_hi



def saddle_times(rib):
    """Enclose return times on adjacent tilted strips around the cut."""
    z = rib["s_gam"]
    d = np.geomspace(3.1e-7, 5.5e-4, 410)
    a = np.r_[z - d[:0:-1], z + d[:-1]]
    b = np.r_[z - d[-2::-1], z + d[1:]]
    assert np.all(a < b)
    m = 0.5 * (a + b)
    rad = up(np.maximum(m - a, b - m))
    assert np.all(rad < 1.0e-5)
    init = _fiber_to_lohner(m, rib, -0.00011, 0.00011, rad=rad)
    out = poincare_return_state_rigorous(init_lohner=init, order=12, max_t=5.5)
    return a, b, out["tau_lo"], out["tau_hi"], out["ok"]


def constrain_times(grid, x, y, lo, hi):
    a, b, tl, th, ok = grid
    assert np.all(b[:-1] <= a[1:])
    # Contiguous successful intervals must cover the whole test strip.
    first = np.searchsorted(a, x, side="right") - 1
    last = np.searchsorted(b, y, side="left")
    valid = (first >= 0) & (last < len(b)) & (first <= last)
    for k in np.flatnonzero(valid):
        i, j = first[k], last[k]
        if np.all(ok[i : j + 1]) and np.all(b[i:j] == a[i + 1 : j + 1]):
            lo[k] = max(lo[k], np.min(tl[i : j + 1]))
            hi[k] = min(hi[k], np.max(th[i : j + 1]))
    assert np.all(lo <= hi)
    return lo, hi


def cover_preimages(rib, core, ly):
    t0 = time.time()
    N = ly["N"]
    sh_min, sh_max = rib["sh_min"], rib["sh_max"]
    L_sh_l, L_sh_h = iv.iv_sub(sh_max, sh_max, sh_min, sh_min)
    L_sh = sh_max - sh_min
    s_gam = rib["s_gam"]
    tp = rib["t_pad"]
    h_u_lo, h_u_hi = iv.exact_rational_interval(1, N)
    df_lo_n = ly["df_lo_n"]
    y_edges = np.linspace(0.0, 1.0, N + 1)

    # After one return, anchor a constant residual at every possible image
    # point. It stays constant for |s-s_anchor| <= .016, and then tapers
    # towards zero with slope of magnitude 1/16. Every such extension stays
    # in the expanding cone, including the two extra central tangent tests.
    assert N >= 8000 and L_sh_h < 20.0 and ALPHA_U_DEG == 4.5
    assert tp == 0.003 and iv.up(rib["p_abs_max"] * tp) < 0.001
    q = ly["all2d"]
    def band(x):
        lo = np.zeros_like(x)
        hi = np.zeros_like(x)
        # Work with sorted candidate positions. Enlarge image intervals
        # by .067 to cover both the flat part and the taper in s.
        ind = np.argsort(x)
        ordered = x[ind]
        l = np.r_[q["s1_lo"], core["s1_lo"], iv.down(s_gam - .004)]
        h = np.r_[q["s1_hi"], core["s1_hi"], iv.up(s_gam + .004)]
        a = np.r_[q["res_l"], -tp, -.0002]
        b = np.r_[q["res_h"], tp, .0002]
        first = np.searchsorted(ordered, iv.down(l-.067), side="left")
        last = np.searchsorted(ordered, iv.up(h+.067), side="right")
        for i,j,z,w in zip(first,last,a,b):
            lo[i:j] = np.minimum(lo[i:j],z)
            hi[i:j] = np.maximum(hi[i:j],w)
        rev = np.argsort(ind)
        return np.maximum(lo[rev],-tp),np.minimum(hi[rev],tp)



    cand_L, cand_R = _rk4_find_preimages_shat(rib, N)

    def _eval_fibers(sh0_arr, n_split=1, order=10, max_t=5.5):
        B = len(sh0_arr)
        if B == 0:
            return np.zeros(0, dtype=bool), np.zeros(0), np.zeros(0), np.zeros(0, dtype=np.int8)
        low, high = band(sh0_arr)
        assert np.all(low <= high)
        if n_split == 1:
            loh = _fiber_to_lohner(sh0_arr, rib, dt_lo=low, dt_hi=high)
            ok = np.zeros(B, dtype=bool)
            sl = np.full(B, np.nan)
            sh = np.full(B, np.nan)
            wg = np.zeros(B, dtype=np.int8)
            for i0 in range(0, B, 1800):
                i1 = min(B, i0 + 1800)
                res = poincare_return_state_rigorous(
                    init_lohner=tuple(a[i0:i1] for a in loh), order=order, max_t=max_t, rib=rib
                )
                ok[i0:i1] = res["ok"]
                sl[i0:i1] = res["sh1_lo"]
                sh[i0:i1] = res["sh1_hi"]
                wg[i0:i1] = res["wing_sgn"]
            return ok, sl, sh, wg
        cuts = np.linspace(low,high,n_split+1,axis=1)
        cuts[:,0],cuts[:,-1] = low,high
        assert np.all(cuts[:,1:]>=cuts[:,:-1])
        sh_rep = np.repeat(sh0_arr,n_split)
        dtl,dth = cuts[:,:-1].ravel(),cuts[:,1:].ravel()
        loh = _fiber_to_lohner(sh_rep, rib, dt_lo=dtl, dt_hi=dth)
        Bt = len(sh_rep)
        ok_r = np.zeros(Bt, dtype=bool)
        sl_r = np.full(Bt, np.nan)
        sh_r = np.full(Bt, np.nan)
        wg_r = np.zeros(Bt, dtype=np.int8)
        for i0 in range(0, Bt, 1800):
            i1 = min(Bt, i0 + 1800)
            res = poincare_return_state_rigorous(
                init_lohner=tuple(a[i0:i1] for a in loh), order=order, max_t=max_t, rib=rib
            )
            ok_r[i0:i1] = res["ok"]
            sl_r[i0:i1] = res["sh1_lo"]
            sh_r[i0:i1] = res["sh1_hi"]
            wg_r[i0:i1] = res["wing_sgn"]
        ok_r = ok_r.reshape(B, n_split)
        sl_r = sl_r.reshape(B, n_split)
        sh_r = sh_r.reshape(B, n_split)
        wg_r = wg_r.reshape(B, n_split)
        same_w = np.all(wg_r == wg_r[:, :1], axis=1) & (wg_r[:, 0] != 0)
        ok = np.all(ok_r, axis=1) & same_w
        sl = np.where(ok, np.min(sl_r, axis=1), np.nan)
        sh = np.where(ok, np.max(sh_r, axis=1), np.nan)
        wg = np.where(ok, wg_r[:, 0], 0).astype(np.int8)
        return ok, sl, sh, wg

    # Certify narrow discontinuity bracket Gamma in (u_gam_L, u_gam_R)
    sh_gam_L = sh_gam_R = None
    for dg_try in [3e-07]:
        ok_g, _, _, wg_g = _eval_fibers(
            np.array([s_gam - dg_try, s_gam + dg_try]), n_split=4, order=10, max_t=7.0
        )
        if ok_g[0] and wg_g[0] == -1 and ok_g[1] and wg_g[1] == +1:
            sh_gam_L = s_gam - dg_try
            sh_gam_R = s_gam + dg_try
            break
    assert sh_gam_L is not None, "Failed to certify Gamma bracket"
    assert sh_gam_L > up(s_gam - 3.06e-07) and sh_gam_R < down(s_gam + 3.06e-07)
    u_gam_L = iv.down(iv.down(sh_gam_L - sh_min) / L_sh_h)
    u_gam_R = iv.up(iv.up(sh_gam_R - sh_min) / L_sh_l)

    def _certify_branch_preimages(cand, is_left):
        a_lo = np.full(N + 1, np.nan)
        a_hi = np.full(N + 1, np.nan)
        valid = np.where(np.isfinite(cand))[0]
        sh_cand = sh_min + L_sh * cand[valid]
        idx_v = valid[
            (sh_cand > rib["s_min"] + 0.002)
            & (sh_cand < rib["s_max"] - 0.002)
            & ((sh_cand < sh_gam_L) if is_left else (sh_cand > sh_gam_R))
        ]
        if len(idx_v) == 0:
            return a_lo, a_hi

        sh0 = sh_min + L_sh * cand[idx_v]
        u0_l = iv.down(iv.down(sh0 - sh_min) / L_sh_h)
        u0_h = iv.up(iv.up(sh0 - sh_min) / L_sh_l)
        dist_g = np.abs(sh0 - s_gam)
        m_vnear = dist_g < 0.0006
        m_near = (dist_g >= 0.0006) & (dist_g < 0.0035)
        m_bulk = dist_g >= 0.0035

        ok_all = np.zeros(len(idx_v), dtype=bool)
        sh1_l = np.full(len(idx_v), np.nan)
        sh1_h = np.full(len(idx_v), np.nan)
        wg = np.zeros(len(idx_v), dtype=np.int8)

        for mask, nsp, mt in [(m_bulk, 1, 5.0), (m_near, 1, 5.5), (m_vnear, 2, 6.5)]:
            if np.any(mask):
                ok_s, sl_s, sh_s, wg_s = _eval_fibers(sh0[mask], n_split=nsp, order=12, max_t=mt)
                ok_all[mask] = ok_s
                sh1_l[mask] = sl_s
                sh1_h[mask] = sh_s
                wg[mask] = wg_s

        # Adaptive 2-split refinement ONLY on bulk fibers whose image width is noticeably wide
        req_w = -1 if is_left else +1
        f_l_tmp = iv.down(iv.down(sh1_l - sh_min) / L_sh_h)
        f_h_tmp = iv.up(iv.up(sh1_h - sh_min) / L_sh_l)
        j_pt = np.clip(np.floor((sh0 - sh_min) / L_sh * N).astype(int), 0, N - 1)
        df_pt = df_lo_n[j_pt]
        wide_bulk = (u0_l > .10) & (u0_h < .90) & m_bulk & ((~ok_all) | (wg != req_w) | (((f_h_tmp - f_l_tmp) / df_pt * N) > 0.0007))
        if np.any(wide_bulk):
            ok_r, sl_r, sh_r, wg_r = _eval_fibers(sh0[wide_bulk], n_split=2, order=12, max_t=5.5)
            ok_all[wide_bulk] = ok_r
            sh1_l[wide_bulk] = sl_r
            sh1_h[wide_bulk] = sh_r
            wg[wide_bulk] = wg_r

        ok_all &= (wg == req_w) & np.isfinite(sh1_l) & np.isfinite(sh1_h)
        if np.any(ok_all):
            io = np.where(ok_all)[0]
            f_l = iv.down(iv.down(sh1_l[io] - sh_min) / L_sh_h)
            f_h = iv.up(iv.up(sh1_h[io] - sh_min) / L_sh_l)
            yt = y_edges[idx_v[io]]
            yt_lo = iv.down(idx_v[io] * h_u_lo)
            yt_hi = iv.up(idx_v[io] * h_u_hi)
            # Adaptive tight radius rad_k for m_df with outward-rounded bin containment
            ul_n = iv.down(np.arange(N, dtype=np.float64) * h_u_lo)
            uh_n = np.minimum(1.0, iv.up(np.arange(1, N + 1, dtype=np.float64) * h_u_hi))
            gap_u = np.maximum(np.maximum(0.0, yt - f_l), np.maximum(0.0, f_h - yt))
            j_c = np.clip(np.floor((sh0[io] - sh_min) / L_sh * N).astype(int), 0, N - 1)
            rad_sh = np.clip(2.5 * gap_u * L_sh / np.maximum(df_lo_n[j_c], 1.0), 3e-5, 0.0006)
            u_rad_lo = iv.down(iv.down(iv.down(sh0[io] - rad_sh) - sh_min) / L_sh_h)
            u_rad_hi = iv.up(iv.up(iv.up(sh0[io] + rad_sh) - sh_min) / L_sh_l)
            j_m = np.clip(np.floor(iv.down(u_rad_lo * N)).astype(int), 0, N - 1)
            j_p = np.clip(np.floor(iv.up(u_rad_hi * N)).astype(int), 0, N - 1)
            m_df = np.array([float(np.min(df_lo_n[j_m[k] : j_p[k] + 1])) for k in range(len(io))])

            if is_left:
                d_lo = np.maximum(0.0, iv.up(iv.up(yt_hi - f_l) / m_df))
                d_hi = np.maximum(0.0, iv.up(iv.up(f_h - yt_lo) / m_df))
            else:
                d_lo = np.maximum(0.0, iv.up(iv.up(f_h - yt_lo) / m_df))
                d_hi = np.maximum(0.0, iv.up(iv.up(yt_hi - f_l) / m_df))
            al = iv.down(u0_l[io] - d_lo)
            ah = iv.up(u0_h[io] + d_hi)
            if is_left:
                ah = np.minimum(ah, u_gam_R)
            else:
                al = np.maximum(al, u_gam_L)
            # Directly verify BOTH u0 AND [al, ah] stay strictly inside the union of bins [j_m..j_p] where m_df holds
            valid_disp = (
                (al >= iv.up(j_m * h_u_hi))
                & (ah <= iv.down((j_p + 1) * h_u_lo))
                & (u0_l[io] >= iv.up(j_m * h_u_hi))
                & (u0_h[io] <= iv.down((j_p + 1) * h_u_lo))
                & (al >= 0.0)
                & (ah <= 1.0)
                & (al <= ah)
            )
            j_ok = idx_v[io[valid_disp]]
            a_lo[j_ok] = al[valid_disp]
            a_hi[j_ok] = ah[valid_disp]
        return a_lo, a_hi

    aL_lo, aL_hi = _certify_branch_preimages(cand_L, is_left=True)
    aR_lo, aR_hi = _certify_branch_preimages(cand_R, is_left=False)
    t_pts = time.time() - t0

    def _complete_monotone(a_lo, a_hi, is_left):
        valid = np.where(np.isfinite(a_lo))[0]
        assert len(valid) > N // 2, f"Too few certified preimages: {len(valid)}/{N}"
        j0, j1 = int(valid[0]), int(valid[-1])
        ol = a_lo.copy()
        oh = a_hi.copy()
        if is_left:
            ol[:j0] = ol[j0]
            oh[:j0] = u_gam_R
            ol[j1 + 1 :] = 0.0
            oh[j1 + 1 :] = oh[j1]
            for j in range(j0, j1 + 1):
                if not np.isfinite(ol[j]):
                    p = j - 1
                    while not np.isfinite(oh[p]):
                        p -= 1
                    q_i = j + 1
                    while not np.isfinite(ol[q_i]):
                        q_i += 1
                    ol[j] = ol[q_i]
                    oh[j] = oh[p]
            for j in range(1, N + 1):
                oh[j] = min(oh[j], oh[j - 1])
            for j in range(N - 1, -1, -1):
                ol[j] = max(ol[j], ol[j + 1])
        else:
            ol[:j0] = u_gam_L
            oh[:j0] = oh[j0]
            ol[j1 + 1 :] = ol[j1]
            oh[j1 + 1 :] = 1.0
            for j in range(j0, j1 + 1):
                if not np.isfinite(ol[j]):
                    p = j - 1
                    while not np.isfinite(ol[p]):
                        p -= 1
                    q_i = j + 1
                    while not np.isfinite(oh[q_i]):
                        q_i += 1
                    ol[j] = ol[p]
                    oh[j] = oh[q_i]
            for j in range(1, N + 1):
                ol[j] = max(ol[j], ol[j - 1])
            for j in range(N - 1, -1, -1):
                oh[j] = min(oh[j], oh[j + 1])
        assert np.all(ol <= oh), "Preimage monotonicity failed"
        return ol, oh, j0, j1

    aL_lo, aL_hi, jL0, jL1 = _complete_monotone(aL_lo, aL_hi, is_left=True)
    aR_lo, aR_hi, jR0, jR1 = _complete_monotone(aR_lo, aR_hi, is_left=False)
    med_pre_w = float(
        np.median(
            np.concatenate(
                [aL_hi[jL0 : jL1 + 1] - aL_lo[jL0 : jL1 + 1], aR_hi[jR0 : jR1 + 1] - aR_lo[jR0 : jR1 + 1]]
            )
        )
    )

    return (aL_lo, aL_hi, aR_lo, aR_hi)


def centers(rib, table):
    sm = 0.5 * (table["s_lo"] + table["s_hi"])
    dm = 0.5 * (table["dt_lo"] + table["dt_hi"])
    assert np.all(table["s_lo"] <= sm) and np.all(sm <= table["s_hi"])
    assert np.all(table["dt_lo"] <= dm) and np.all(dm <= table["dt_hi"])
    t = iv_add(*poly_iv(rib["poly_t"], sm, sm), dm, dm)
    x = iv_add(*iv_mul(SP_X_LO, SP_X_HI, sm, sm), *iv_mul(ES_X_LO, ES_X_HI, *t))
    y = iv_add(*iv_mul(SP_Y_LO, SP_Y_HI, sm, sm), *iv_mul(ES_Y_LO, ES_Y_HI, *t))
    parts = []
    for i in range(0, len(sm), 1000):
        out = poincare_return_rigorous(*[a[i : i + 1000] for a in x + y], order=11, max_t=4.5)
        parts.append(out)
    result = {k: np.concatenate([d[k] for d in parts]) for k in parts[0]}
    return result


def refine(rib, core, ly, cen, sub=8):
    """Enclose the two observables on fine strips within existing boxes."""
    q = ly["all2d"]
    n = len(q["s_lo"])
    N = ly["N"] * sub
    shmin = rib["sh_min"]
    length = iv_sub(rib["sh_max"], rib["sh_max"], shmin, shmin)
    h = exact_rational_interval(1, N)

    def mul(a, b):
        return iv_mul(*a, *b)

    def add(a, b):
        return iv_add(*a, *b)

    def diff(a, b):
        return iv_sub(*a, *b)

    def point(x):
        return (x, x)

    def data(k):
        return (q[k + "_lo"], q[k + "_hi"])

    def get(a, k):
        return a[0][k], a[1][k]

    def pol(k, a):
        return poly_iv(rib[k], *a)

    assert np.all(q["tau_lo"] > 0.1)
    assert np.all(cen["ok"]) and np.all(cen["wing_sign"] == q["wing"])
    sig = q["wing"]
    J = dr_xy_to_st_iv(*mul(point(sig[:, None, None]), (cen["DR_lo"], cen["DR_hi"])))
    first = xy_to_st_iv(cen["x1_lo"], cen["x1_hi"], cen["y1_lo"], cen["y1_hi"])
    s1c = mul(point(sig), first[:2])
    sm = 0.5 * sum(data("s"))
    dm = 0.5 * sum(data("dt"))
    zc = diff(point(sm), mul(pol("poly_p", point(sm)), point(dm)))
    sh = diff(data("s"), mul(pol("poly_p", data("s")), data("dt")))
    u = iv_div(*diff(sh, point(shmin)), *length)
    lo = np.maximum(0, np.floor(down(u[0] * N)).astype(int))
    hi = np.minimum(N - 1, np.floor(up(u[1] * N)).astype(int))
    assert np.all(lo <= hi)
    reps = hi - lo + 1
    ix = np.repeat(np.arange(n), reps)
    j = np.arange(len(ix)) + np.repeat(lo - np.r_[0, np.cumsum(reps)[:-1]], reps)
    # Incoming transverse intervals by coarse bin. Use the full image
    # of every contributing box, and full width for the core image.
    tp = rib["t_pad"]
    baseN = ly["N"]
    dl0 = np.full(baseN, np.inf)
    dh0 = -dl0.copy()

    def transfer(a, b, l, r):
        xl, xh = diff((a, b), mul(pol("poly_p", (a, b)), (l, r)))
        ul, uh = iv_div(*diff((xl, xh), point(shmin)), *length)
        start = np.maximum(0, np.floor(down(ul * baseN)).astype(int))
        stop = np.minimum(baseN - 1, np.floor(up(uh * baseN)).astype(int))
        for k in range(len(start)):
            h = slice(start[k], stop[k] + 1)
            dl0[h] = np.minimum(dl0[h], l[k])
            dh0[h] = np.maximum(dh0[h], r[k])

    transfer(*data("s1"), q["res_l"], q["res_h"])
    transfer(np.array([core["s1_lo"]]), np.array([core["s1_hi"]]), np.array([-tp]), np.array([tp]))
    al = np.maximum(dl0[j // sub], q["dt_lo"][ix])
    ah = np.minimum(dh0[j // sub], q["dt_hi"][ix])
    valid = al <= ah
    j = j[valid]
    ix = ix[valid]
    al = al[valid]
    ah = ah[valid]
    zl, zh = add(point(shmin), mul(length, mul(h, (j, j + 1))))
    eye = np.broadcast_to(np.eye(2), (n, 2, 2))
    C = _j_st_xi_to_jst_iv(eye, eye, q["B0"])
    t0 = pol("dpoly_t", data("s"))
    p = pol("poly_p", data("s"))
    dp = pol("dpoly_p", data("s"))

    pl = np.full(N, np.inf)
    ph = np.full(N, -np.inf)
    tl = np.full(N, np.inf)
    th = np.full(N, -np.inf)
    for start in range(0, len(ix), 40000):
        r = slice(start, start + 40000)
        z = (zl[r], zh[r])
        i = ix[r]
        da = diff((al[r], ah[r]), point(dm[i]))
        shs = add(z, mul(get(p, i), (al[r], ah[r])))
        s = iv_intersect(*get(data("s"), i), *shs)
        # If a narrowed strip misses this box, restore its full width.
        valid = s[0] <= s[1]
        s = tuple(np.where(valid, x, f) for x, f in zip(s, get(data("s"), i)))
        da = tuple(np.where(valid, x, f) for x, f in zip(da, diff(get(data("dt"), i), point(dm[i]))))
        ds = diff(s, point(sm[i]))
        delta = add(diff(z, get(zc, i)), mul(point(dm[i]), mul(get(dp, i), ds)))
        dz = []
        for k in range(2):
            ky = get(C, (i, k, 1))
            ks = add(get(C, (i, k, 0)), mul(ky, get(t0, i)))
            dz.append(add(mul(ks, delta), mul(add(ky, mul(ks, get(p, i))), da)))
        m = len(i)
        hx = data("D2_us")
        dl = np.zeros((m, 2, 2))
        dh = np.zeros_like(dl)
        for k in (0, 1):
            for a in (0, 1):
                dl[:, k, a], dh[:, k, a] = add(
                    mul(get(hx, (i, k, a)), dz[0]), mul(get(hx, (i, k, a + 1)), dz[1])
                )
        inc = _j_st_xi_to_jst_iv(dl, dh, q["B0"][i])
        JJ = iv_intersect(*add(get(J, i), inc), *get(data("Jst"), i))
        assert np.all(JJ[0] <= JJ[1])
        # The first derivative on the whole rectangle also controls s1.
        js = get(data("Jst"), (i, 0, 0))
        jt = get(data("Jst"), (i, 0, 1))
        z0 = add(js, mul(jt, get(t0, i)))
        ds1 = add(mul(z0, delta), mul(add(jt, mul(z0, get(p, i))), da))
        s1 = iv_intersect(*add(get(s1c, i), ds1), *get(data("s1"), i))
        assert np.all(s1[0] <= s1[1])
        slopes = iv_intersect(*_cone_slope_bounds(*pol("dpoly_t", s), *iv_tan_deg(ALPHA_U_DEG)),
                              q["arr_l"][i], q["arr_h"][i])
        assert np.all(slopes[0]<=slopes[1])

        def components(x, trans):
            p = pol("poly_p", x)
            a = add(diff(point(1.0), mul(pol("dpoly_p", x), trans)), mul(p, pol("dpoly_t", x)))
            return a, p

        a0, b0 = components(s, get(data("dt"), i))
        a1, b1 = components(s1, (q["res_l"][i], q["res_h"][i]))
        a, b = [
            diff(mul(a1, get(JJ, (slice(None), 0, k))), mul(b1, get(JJ, (slice(None), 1, k))))
            for k in (0, 1)
        ]
        values = []
        for v in slopes:
            denom = diff(a0, mul(b0, point(v)))
            assert np.all(denom[0] > 0)
            values.append(iv_div(*add(a, mul(b, point(v))), *denom))
        x, y = iv_hull(*values[0], *values[1])
        l, hp = get(data("df1"), i)
        pos = (x > 0) | (y < 0)
        l[pos] = np.maximum(l[pos], np.minimum(np.abs(x[pos]), np.abs(y[pos])))
        hp[pos] = np.minimum(hp[pos], iv_abs_max(x[pos], y[pos]))
        assert np.all(l <= hp)
        np.minimum.at(pl, j[r], l)
        np.maximum.at(ph, j[r], hp)
        t = (cen["tau_lo"][i], cen["tau_hi"][i])
        for a in (0, 1):
            t = add(t, mul(get(data("gt"), (i, a)), dz[a]))
        t = iv_intersect(*t, *get(data("tau"), i))
        assert np.all(t[0] <= t[1])
        np.minimum.at(tl, j[r], t[0])
        np.maximum.at(th, j[r], t[1])
    jl = np.arange(N)
    zl, zh = add(point(shmin), mul(length, mul(h, (jl, jl + 1))))
    mask = (zl <= ly["sh_core_hi"]) & (zh >= ly["sh_core_lo"])
    # Outside the possible physical support the observables can be arbitrary.
    outside = ~mask & ~np.isfinite(pl)
    pl[outside] = ph[outside] = 1.0
    tl[outside] = th[outside] = 0.0
    return pl, ph, tl, th, mask


class Envelope:
    """Upper step envelope on possible return images after one generation."""

    unit = 1 << 26
    scale = 1 << 25

    def __init__(self, ly, A, B, C, D):
        N = self.N = ly["N"]
        self.ly = ly
        unit = self.unit
        boxes = [[] for _ in range(N)]
        for x, y in ((A[1:], B[:-1]), (C[:-1], D[1:])):
            left = np.maximum(0, np.floor(down(x * N) * unit).astype(np.int64))
            right = np.minimum(N * unit, np.ceil(up(y * N) * unit).astype(np.int64))
            for j, (a, b) in enumerate(zip(left.tolist(), right.tolist())):
                for i in range(a // unit, (b - 1) // unit + 1):
                    l = max(0, a - i * unit)
                    r = min(unit, b - i * unit)
                    if l < r and ly["jlo"][i] <= j <= ly["jhi"][i]:
                        boxes[i].append((l, r, j))
        positions = []
        lengths = []
        choices = []
        offsets = []
        origins = []
        for i, col in enumerate(boxes):
            positions.append(len(lengths))
            cuts = sorted({0, unit}.union(a for a, b, j in col).union(b for a, b, j in col))
            events = []
            for key, (l, r, j) in enumerate(col):
                events.append((l, 1, (j, key)))
                events.append((r, -1, (j, key)))
            events.sort(reverse=True)
            active = set()
            for l, r in zip(cuts, cuts[1:]):
                while events and events[-1][0] == l:
                    _, d, j = events.pop()
                    if d > 0:
                        active.add(j)
                    else:
                        active.remove(j)
                lengths.append(r - l)
                offsets.append(len(choices))
                origins.append(i)
                if active:
                    choices.extend(j for j, k in sorted(active))
                else:
                    # A gap in the enclosure implies no projected points there.
                    # Safe to include every target from the coarse image bound.
                    choices.extend(range(ly["jlo"][i], ly["jhi"][i] + 1))
        self.ix = np.array(positions)
        self.cells = np.array(origins)
        self.options = np.array(choices)
        self.offset = np.array(offsets)
        self.lengths = np.array(lengths, dtype=np.int64)
        assert np.all(np.add.reduceat(self.lengths, self.ix) == unit)
        self.pieces = self.lengths / unit
        lo = ly["jlo"]
        hi = ly["jhi"]
        # All targets on the actual leaf are among these (coarser) image bins.
        self.index = self.offset[self.ix]
        self.targets = self.options
        self.gamma = ly["g_core_hi"]
        self.g = ly["ghi"]
        self.dg = ly["dghi"]
        self.core = ly["is_core_n"]
        self.rate = up(np.max(self.g) + self.gamma)
        assert self.rate < 1.0 and np.all(self.g > 0) and np.all(self.dg >= 0)

    def image(self, v):
        return np.maximum.reduceat(v[self.options], self.offset)

    def average(self, v):
        return np.add.reduceat(self.pieces * v, self.ix)

    def initialize_signs(self):
        # The two entries at i price the positive and negative variation
        # of the input density in cell i, respectively.
        self.origin = np.repeat(self.cells, np.diff(np.r_[self.offset, len(self.options)]))
        self.wings = self.ly["wings"][self.cells]
        self.gpiece = self.g[self.cells]
        assert np.all((self.wings > 0) & (self.wings <= 3))
        # On cell i use r=h'-C[i]h, with an arbitrary bounded shift C.
        # This iteration only proposes a trial C from a discrete average.
        h = self.ly
        left = h["wings"] == 1
        right = h["wings"] == 2
        lower = np.where(right, h["glo"], -self.g)
        upper = np.where(left, -h["glo"], self.g)
        cs = np.arange(len(self.cells))
        jx = np.repeat(cs, np.diff(np.r_[self.offset, len(self.options)]))
        prob = self.pieces[jx] / np.diff(np.r_[self.offset, len(self.options)])[jx]
        def transfer(t):
            return np.bincount(self.options,weights=prob*t[self.origin],minlength=self.N)
        mass = np.ones(self.N)
        for k in range(60):
            mass = transfer(mass)
        target = np.clip((h["sd_l"]+h["sd_h"])/2,-50.,50.)
        c = np.zeros(self.N)
        for k in range(36):
            c = 1.0 * transfer(mass*(target+0.5*(lower+upper)*c))/np.maximum(.00001,mass)
        self.c = np.clip(c,-80.0,80.0)
        assert np.all(np.isfinite(self.c)) and np.max(np.abs(self.c)) <= 100.
        assert np.all((0 <= h["glo"]) & (h["glo"] <= self.g))
        assert np.all(h["sd_l"] <= h["sd_h"])
        z0,z1 = iv_mul(lower,upper,self.c,self.c)
        x0 = down(h["sd_l"] + z0)
        x1 = up(h["sd_h"] + z1)
        self.dg_plus = np.maximum(0.,up(x1[self.origin] - self.c[self.options]))
        self.dg_minus = np.maximum(0.,up(self.c[self.options] - x0[self.origin]))


    def drift(self, b, exact):
        x = self.dg_plus * b[0][self.options]
        y = self.dg_minus * b[1][self.options]
        z = np.maximum(x, y)
        if exact:
            z = up(z)
            assert np.all((z >= 0) & (z < 128.0))
            return np.ceil(z * self.scale).astype(np.int64)
        return z

    def variation(self, b, primitive, extra, tail, exact):
        # For a fixed sign of h', use only the prices at possible images
        # on this piece, with the sign transported by branch orientation.
        p = self.image(b[0])
        m = self.image(b[1])
        both = np.maximum(p, m)
        a = np.where(self.wings == 1, m, np.where(self.wings == 2, p, both))
        c = np.where(self.wings == 1, p, np.where(self.wings == 2, m, both))
        core = self.gamma * np.max(np.maximum.reduceat(both, self.ix)[self.core])
        r = (a * self.gpiece, c * self.gpiece)
        if exact:
            return np.stack([
                up(up(extra + up(tail + up(core))) +
                   np.maximum.reduceat(up(up(j) + k), self.ix))
                for j, k in zip(r, primitive)
            ])
        return np.stack([extra + (tail + core) + np.maximum.reduceat(j + k, self.ix)
                         for j, k in zip(r, primitive)])

    def metrics(self, v, b, exact):
        if exact:
            assert np.all(np.abs(v) < 256.0) and np.all((b >= 0) & np.isfinite(b))
            v = np.rint(v * self.scale).astype(np.int64)
        z = np.maximum.reduceat(v[self.options] + self.drift(b, exact), self.offset)
        if exact:
            assert np.max(abs(z)) < 2**33
            total = np.add.reduceat(z * self.lengths, self.ix)
            mean = total // self.unit
            pre = np.cumsum((z - mean[self.cells]) * self.lengths)
            avg = up(total.astype(float) / (self.unit * self.scale))
            v = v / self.scale
        else:
            avg = self.average(z)
            pre = np.cumsum((z - avg[self.cells]) * self.pieces)
        right = pre - np.r_[0, pre[self.ix[1:] - 1]][self.cells]
        left = np.r_[0, right[:-1]]
        left[self.ix] = 0
        if exact:
            assert left.dtype == right.dtype == np.int64
        # Integration by parts gives minus the primitive against h'.
        numerators = (-np.minimum(left, right), np.maximum(left, right))
        if exact:
            prim = tuple(up(up((x + self.unit).astype(float) / (self.unit * self.scale)) / self.N)
                         for x in numerators)
        else:
            prim = tuple(x / self.N for x in numerators)
        # Mean of the centered primitive. A second integration by parts
        # removes its linear contribution from the shifted variation.
        if exact:
            t = (left // self.unit + right // self.unit) * self.lengths
            area = np.add.reduceat(t, self.ix)
            assert area.dtype == np.int64
            y = area.astype(float) / (2 * self.unit)
            low = down(down(down(y) - 1.0) / self.scale / self.N)
            high = up(up(up(y) + 1.0) / self.scale / self.N)
            gain = iv_mul(-self.c,-self.c,low,high)[1]
            peak = np.maximum.reduceat(np.maximum(*prim),self.ix)
            charge = up(up(abs(self.c) * peak) / self.N)
            assert np.all(charge >= 0)
        else:
            gain = -self.c*self.average(0.5*(left+right))/self.N
            peak = np.maximum.reduceat(np.maximum(*prim),self.ix)
            charge = abs(self.c)*peak/self.N
        return v, avg, prim, gain, charge

    def change(self, b, extra, tail, gain, charge, exact):
        p = self.image(np.maximum(b[0], b[1]))
        core = self.gamma * np.max(np.maximum.reduceat(p,self.ix)[self.core])
        if exact:
            scalar = up(up(extra + charge) + up(tail + up(core)))
            return up(gain + up(abs(self.c)*scalar))
        return gain + abs(self.c)*(extra + charge + tail + core)



    def bound(self, w, tail, verbose=False, extra=0.0):
        self.initialize_signs()
        b = np.zeros((2, self.N))
        v = np.zeros(self.N)
        correction = np.zeros(self.N)
        for outer in range(10):
            dx = self.drift(b, False)
            for k in range(70):
                nxt = w + correction + self.average(np.maximum.reduceat(v[self.options] + dx, self.offset))
                nxt -= nxt[self.N // 3]
                change = np.max(abs(nxt - v))
                v = nxt
                if change < 1.e-10:
                    break
            v, avg, prim, gain, charge = self.metrics(v, b, False)
            last = b.copy()
            for k in range(100):
                nb = np.maximum(0., self.variation(b, prim, extra + charge, tail, False))
                if np.max(abs(nb - b)) < 1.e-13:
                    break
                b = nb
            correction = self.change(b, extra, tail, gain, charge, False)
            if verbose:
                print(outer, "price change", np.max(abs(b - last)), "residual", np.max(w + avg - v))
            if np.max(abs(b - last)) < 1.e-12:
                break

        # No convergence hypothesis. Recheck all prices using the rounded
        # potential, integer integration and outward floating-point bounds.
        for _ in range(6):
            v, avg, prim, gain, charge = self.metrics(v, b, True)
            required = self.variation(b, prim, up(extra + charge), tail, True)
            if np.all(b >= required):
                break
            b += 1.e-10 + 1.02 * np.max(up(required - b)) / (1.0 - self.rate)
        else:
            raise AssertionError("price inequalities not certified")
        assert np.all((b >= 0) & np.isfinite(b))
        correction = self.change(b, extra, tail, gain, charge, True)
        return float(np.max(up(up(up(w + correction) + avg) - v)))



def strip_prices(rib, core, ly, cap, obs, offset=0, grid_size=None):
    # Signed rate defect on a return and its upper tail per unit variation.
    # The common expansion of log and time near the saddle cancels here.
    eta = 0.90566
    sad = core["sad"]
    lo, hi = iv_sub(rib["sh_max"], rib["sh_max"], rib["sh_min"], rib["sh_min"])
    ratio = up(sad["du_exit_hi"] / core["dw_dshat_lo"])
    inv = up(up(sad["omega_hi"] - eta) / sad["mu_lo"])
    assert inv > 0 and sad["omega_lo"] > eta and core["T_min_core"] > 0 and ratio > 0.0
    tin = down(core["tin_lo"] + core["tout_lo"])
    tout = up(core["tin_hi"] + core["tout_hi"])
    a0 = up(iv_log(core["pref_1d_hi"], core["pref_1d_hi"])[1] - down(eta * tin))
    b0 = up(up(eta * tout) - iv_log(core["pref_1d_lo"], core["pref_1d_lo"])[0])
    negative = up(b0 - down(down(sad["omega_lo"] - eta) * core["T_min_core"]))
    # exp((a0-cap)/inv) times inv * ratio / length
    assert cap > a0
    x = up(up(a0 - cap) / inv)
    price = up(up(up(iv_exp(x, x)[1] * inv) * ratio) / lo)

    pl, ph, tl, th, mask = obs
    present = np.isfinite(ph)
    a = np.full_like(ph, -np.inf)
    b = a.copy()
    a[present] = up(ph[present] - down(eta * tl[present]))
    b[present] = up(up(eta * th[present]) - pl[present])
    # Resolve the saddle cap strip by strip. For either sign, use the
    # displacement inequalities from the cut to bracket the transit time.
    j = np.flatnonzero(mask)
    d0, d1 = exact_rational_interval(1, len(mask) if grid_size is None else grid_size)
    ji = offset + j
    sl = down(rib["sh_min"] + down(lo * down(ji * d0)))
    su = up(rib["sh_min"] + up(hi * up((ji+1) * d1)))
    mid = rib["s_gam"]
    far = up(np.maximum(up(su-mid), up(mid-sl)) + 3.06e-07)
    close = down(np.maximum(down(sl-mid), down(mid-su)) - 3.06e-07)
    q = down(sad["du_exit_lo"] / up(core["dw_dshat_hi"] * far))
    y = np.maximum(core["T_min_core"], down(iv_log(q,q)[0] / sad["mu_hi"]))
    neg = up(b0 - down(down(sad["omega_lo"] - eta) * y))
    b[j] = np.maximum(b[j], np.minimum(negative,neg))
    used = close > 0.
    pos = np.full(len(j),cap)
    q = up(sad["du_exit_hi"] / down(core["dw_dshat_lo"] * close[used]))
    tmax = up(iv_log(q,q)[1] / sad["mu_lo"])
    assert np.all(tmax >= 0)
    pos[used] = np.minimum(cap,up(a0 + up(up(sad["omega_hi"] - eta) * tmax)))
    a[j] = np.maximum(a[j],pos)
    return a, b, price



def coarse(w, n):
    # A step function on subcells. Return a binwise upper mean
    # and a price per unit variation in the same bin.
    u = w.reshape(n, -1)
    l = np.zeros(n)
    h = np.zeros(n)
    for x in u.T:
        l = down(l + x)
        h = up(h + x)
    m = u.shape[1]
    l = down(l / m)
    h = up(h / m)
    err = np.zeros(n)
    for x in u.T:
        err = up(err + np.maximum(up(h - x), up(x - l)))
    return h, up(err / (2 * m * n))


def global_refine(rib, ly, cen, sub=8):
    """Enclose the two observables on fine strips within existing boxes."""
    q = ly["all2d"]
    n = len(q["s_lo"])
    N = ly["N"] * sub
    shmin = rib["sh_min"]
    length = iv_sub(rib["sh_max"], rib["sh_max"], shmin, shmin)
    h = exact_rational_interval(1, N)

    def mul(a, b):
        return iv_mul(*a, *b)

    def add(a, b):
        return iv_add(*a, *b)

    def diff(a, b):
        return iv_sub(*a, *b)

    def point(x):
        return (x, x)

    def data(k):
        return (q[k + "_lo"], q[k + "_hi"])

    def get(a, k):
        return a[0][k], a[1][k]

    def pol(k, a):
        return poly_iv(rib[k], *a)

    assert np.all(q["tau_lo"] > 0.1)
    assert np.all(cen["ok"]) and np.all(cen["wing_sign"] == q["wing"])
    sig = q["wing"]
    J = dr_xy_to_st_iv(*mul(point(sig[:, None, None]), (cen["DR_lo"], cen["DR_hi"])))
    first = xy_to_st_iv(cen["x1_lo"], cen["x1_hi"], cen["y1_lo"], cen["y1_hi"])
    s1c = mul(point(sig), first[:2])
    sm = 0.5 * sum(data("s"))
    dm = 0.5 * sum(data("dt"))
    zc = diff(point(sm), mul(pol("poly_p", point(sm)), point(dm)))
    sh = diff(data("s"), mul(pol("poly_p", data("s")), data("dt")))
    u = iv_div(*diff(sh, point(shmin)), *length)
    lo = np.maximum(0, np.floor(down(u[0] * N)).astype(int))
    hi = np.minimum(N - 1, np.floor(up(u[1] * N)).astype(int))
    assert np.all(lo <= hi)
    reps = hi - lo + 1
    ix = np.repeat(np.arange(n), reps)
    j = np.arange(len(ix)) + np.repeat(lo - np.r_[0, np.cumsum(reps)[:-1]], reps)
    zl, zh = add(point(shmin), mul(length, mul(h, (j, j + 1))))
    eye = np.broadcast_to(np.eye(2), (n, 2, 2))
    C = _j_st_xi_to_jst_iv(eye, eye, q["B0"])
    t0 = pol("dpoly_t", data("s"))
    p = pol("poly_p", data("s"))
    dp = pol("dpoly_p", data("s"))

    pl = np.full(N, np.inf)
    ph = np.full(N, -np.inf)
    tl = np.full(N, np.inf)
    th = np.full(N, -np.inf)
    for start in range(0, len(ix), 40000):
        r = slice(start, start + 40000)
        z = (zl[r], zh[r])
        i = ix[r]
        da = diff(get(data("dt"), i), point(dm[i]))
        shs = add(z, mul(get(p, i), get(data("dt"), i)))
        s = iv_intersect(*get(data("s"), i), *shs)
        assert np.all(s[0] <= s[1])
        ds = diff(s, point(sm[i]))
        delta = add(diff(z, get(zc, i)), mul(point(dm[i]), mul(get(dp, i), ds)))
        dz = []
        for k in range(2):
            ky = get(C, (i, k, 1))
            ks = add(get(C, (i, k, 0)), mul(ky, get(t0, i)))
            dz.append(add(mul(ks, delta), mul(add(ky, mul(ks, get(p, i))), da)))
        m = len(i)
        hx = data("D2_us")
        dl = np.zeros((m, 2, 2))
        dh = np.zeros_like(dl)
        for k in (0, 1):
            for a in (0, 1):
                dl[:, k, a], dh[:, k, a] = add(
                    mul(get(hx, (i, k, a)), dz[0]), mul(get(hx, (i, k, a + 1)), dz[1])
                )
        inc = _j_st_xi_to_jst_iv(dl, dh, q["B0"][i])
        JJ = iv_intersect(*add(get(J, i), inc), *get(data("Jst"), i))
        assert np.all(JJ[0] <= JJ[1])
        # The first derivative on the whole rectangle also controls s1.
        js = get(data("Jst"), (i, 0, 0))
        jt = get(data("Jst"), (i, 0, 1))
        z0 = add(js, mul(jt, get(t0, i)))
        ds1 = add(mul(z0, delta), mul(add(jt, mul(z0, get(p, i))), da))
        s1 = iv_intersect(*add(get(s1c, i), ds1), *get(data("s1"), i))
        assert np.all(s1[0] <= s1[1])
        slopes = iv_intersect(*_cone_slope_bounds(*pol("dpoly_t", s), *iv_tan_deg(ALPHA_U_DEG)),
                              q["arr_l"][i], q["arr_h"][i])
        assert np.all(slopes[0]<=slopes[1])

        def components(x, trans):
            p = pol("poly_p", x)
            a = add(diff(point(1.0), mul(pol("dpoly_p", x), trans)), mul(p, pol("dpoly_t", x)))
            return a, p

        a0, b0 = components(s, get(data("dt"), i))
        a1, b1 = components(s1, (q["res_l"][i], q["res_h"][i]))
        a, b = [
            diff(mul(a1, get(JJ, (slice(None), 0, k))), mul(b1, get(JJ, (slice(None), 1, k))))
            for k in (0, 1)
        ]
        values = []
        for v in slopes:
            denom = diff(a0, mul(b0, point(v)))
            assert np.all(denom[0] > 0)
            values.append(iv_div(*add(a, mul(b, point(v))), *denom))
        x, y = iv_hull(*values[0], *values[1])
        l, hp = get(data("df1"), i)
        pos = (x > 0) | (y < 0)
        l[pos] = np.maximum(l[pos], np.minimum(np.abs(x[pos]), np.abs(y[pos])))
        hp[pos] = np.minimum(hp[pos], iv_abs_max(x[pos], y[pos]))
        assert np.all(l <= hp)
        np.minimum.at(pl, j[r], l)
        np.maximum.at(ph, j[r], hp)
        t = (cen["tau_lo"][i], cen["tau_hi"][i])
        for a in (0, 1):
            t = add(t, mul(get(data("gt"), (i, a)), dz[a]))
        t = iv_intersect(*t, *get(data("tau"), i))
        assert np.all(t[0] <= t[1])
        np.minimum.at(tl, j[r], t[0])
        np.maximum.at(th, j[r], t[1])
    jl = np.arange(N)
    zl, zh = add(point(shmin), mul(length, mul(h, (jl, jl + 1))))
    mask = (zl <= ly["sh_core_hi"]) & (zh >= ly["sh_core_lo"])
    # Outside the possible physical support the observables can be arbitrary.
    outside = ~mask & ~np.isfinite(pl)
    pl[outside] = ph[outside] = 1.0
    tl[outside] = th[outside] = 0.0
    return pl, ph, tl, th, mask


def log_grid(rib, ly, pre, obs, factor, fine):
    A, B, C, D = pre
    n = ly["N"] * factor
    h0, h1 = exact_rational_interval(1, n)
    lo, hi, _, _, mask = obs
    lo = lo.reshape(n, -1).min(axis=1)
    hi = hi.reshape(n, -1).max(axis=1)
    use = ~mask.reshape(n, -1).any(axis=1)
    lo = np.where(use, lo, 0.0)
    hi = np.where(use, hi, 1.0e8)
    # For each noncentral source interval deduce values of f at its
    # endpoints by comparison along curves of constant transverse residual.
    u = np.arange(n + 1)
    xl = down(u * h0)
    xh = up(u * h1)
    mapped_lo = np.zeros(n + 1)
    mapped_hi = np.ones(n + 1)
    sign = np.where(xh[1:] < A[0], -1, 1)
    num, den = iv_sub(rib["sh_max"], rib["sh_max"], rib["sh_min"], rib["sh_min"])
    assert num > 0
    # Common range of the source extensions.
    zl = down(rib["sh_min"] + down(num * xl))
    zh = up(rib["sh_min"] + up(den * xh))
    common = (zl > up(rib["s_min"] + 0.001)) & (zh < down(rib["s_max"] - 0.001))
    use &= common[:-1] & common[1:]
    on_branch = np.where(sign < 0, zh[1:] < ly["sh_core_lo"], zl[:-1] > ly["sh_core_hi"])
    assert np.all(on_branch[use])
    # Only use brackets strictly inside a common-domain cell.
    for a, b, sg in ((A, B, -1), (C, D, 1)):
        i = np.floor(down(a * n)).astype(int)
        i = np.clip(i, 0, n - 1)
        j = np.where(use[i] & (sign[i] == sg) & (b < xl[i + 1]) & (a > xh[i]))[0]
        z = i[j]
        for k in (0, 1):
            t = z + k
            if k:
                dl, dh = down(xl[t] - b[j]), up(xh[t] - a[j])
            else:
                dl, dh = down(a[j] - xh[t]), up(b[j] - xl[t])
            gl = down(dl * lo[z])
            gh = up(dh * hi[z])
            fl, fh = (
                iv_add(xl[j * factor], xh[j * factor], gl, gh)
                if (k == 1) == (sg > 0)
                else iv_sub(xl[j * factor], xh[j * factor], gl, gh)
            )
            np.maximum.at(mapped_lo, t, fl)
            np.minimum.at(mapped_hi, t, fh)
    assert np.all(mapped_lo <= mapped_hi)
    y = 0.5 * (mapped_lo + mapped_hi)
    err = up(np.maximum(y - mapped_lo, mapped_hi - y))
    dl, dh = iv_mul(n, n, down(y[1:] - y[:-1]), up(y[1:] - y[:-1]))
    w0 = np.where(sign > 0, dl, -dh)
    w1 = np.where(sign > 0, dh, -dl)
    use &= (w0 > 0.5) & (np.maximum(err[1:], err[:-1]) < 1.0e-6)
    w0 = np.where(use, w0, 1.0)
    w1 = np.where(use, w1, 1.0)
    low = down(lo / w1)
    high = up(hi / w0)
    rel = up(np.maximum(1.0 - low, high - 1.0))
    use &= rel < 0.14
    logl, logh = iv_log(w0, w1)
    rlo = up(up(low - 1) - iv_log(np.maximum(low, 0.01), np.maximum(low, 0.01))[0])
    rhi = up(up(high - 1) - iv_log(high, high)[0])
    rem = np.maximum(np.maximum(0.0, rlo), rhi)
    # Decide whether the integrated bound is economical on this cell.
    use &= rem < 0.004
    use &= low > 0.1
    use &= np.repeat(fine, factor)
    b = up(1.0 / w0)
    P = up(up(b * np.maximum(err[1:], err[:-1])) + up(rel / (2 * n)))
    P = np.where(use, P, 0.0)
    vmin = np.where(use, np.where(sign > 0, down(1.0 / w1), -b), 0.0)
    vmax = np.where(use, np.where(sign > 0, b, -down(1.0 / w1)), 0.0)
    jump = up(
        np.maximum(up(np.r_[0.0, vmax] - np.r_[vmin, 0.0]), up(np.r_[vmax, 0.0] - np.r_[0.0, vmin]))
    )
    assert not use[0] and not use[-1]
    assert jump[0] <= 1.0e-12 and jump[-1] <= 1.0e-12
    E = up(jump[:-1] * err[:-1])
    print("use", use.sum(), "mean", rem[use].mean(), "max P", P.max(), "E", np.sum(E))
    return use, logl, logh, rem, P, E, w0, w1


def primitives(rib, ly, pre, obs, factor=16, radius=0.05):
    """Use smaller log primitives near the cut while keeping the dual grid fixed."""
    n = ly["N"]
    sh = rib["sh_min"] + (rib["sh_max"] - rib["sh_min"]) * (np.arange(n) + 0.5) / n
    fine = np.abs(sh - rib["s_gam"]) < radius
    coarse_info = log_grid(rib, ly, pre, obs, 1, ~fine)
    fine_info = log_grid(rib, ly, pre, obs, factor, fine)
    a, b = coarse_info, fine_info
    assert not np.any(np.repeat(a[0], factor) & b[0])
    indices = [1, 2, 3, 6, 7]
    merged = [np.where(b[0], b[k], np.repeat(a[k], factor)) for k in indices]
    use = np.repeat(a[0], factor) | b[0]
    P = np.maximum(a[4], b[4].reshape(n, factor).max(axis=1))
    E = a[5].copy()
    for column in b[5].reshape(n, factor).T:
        E = up(E + column)
    return use, *merged[:3], P, E, *merged[3:]


def secants(r, core, ly, pre, obs, grid, cap=12.0, factor=24):
    # For an actual leaf after one return all central tangents extend
    # as straight lines in (s,t), across the whole certified core.
    q = ly["all2d"]
    mid = r["s_gam"]
    centlo = down(mid - 0.003)
    centhi = up(mid + 0.003)
    x = (q["s1_lo"] <= centhi) & (q["s1_hi"] >= centlo)
    assert core["s1_hi"] < centlo
    assert np.max(abs(q["res_l"][x])) < 0.00011 and np.max(abs(q["res_h"][x])) < 0.00011
    J = q["Jst_lo"][x], q["Jst_hi"][x]
    cu = _cone_slope_bounds(*poly_iv(r["dpoly_t"], q["s_lo"][x], q["s_hi"][x]), *iv_tan_deg(ALPHA_U_DEG))
    dz = [
        iv_add(J[0][:, k, 0], J[1][:, k, 0], *iv_mul(J[0][:, k, 1], J[1][:, k, 1], *cu)) for k in (0, 1)
    ]
    a, b = iv_div(*dz[1], *dz[0])
    assert np.min(a) > 0.24 and np.max(b) < 0.27
    ta, tb = poly_iv(r["dpoly_t"], centlo, centhi)
    assert ta > 0.24 and tb < 0.27
    assert core["p0c_max"] < 0.013
    pmax = iv_abs_max(*poly_iv(r["poly_p"], centlo, centhi))
    assert pmax < 0.014
    assert ALPHA_U_DEG == 4.5
    n = ly["N"]
    # Only subdivide the fine strips meeting the projected core.
    size = len(obs[-1])
    ix = np.flatnonzero(obs[-1])
    assert len(ix) > 0 and np.all(np.diff(ix) == 1)
    pl, ph, tl, th, mask = [np.repeat(a[ix], factor) for a in obs]
    sh = r["sh_min"]
    L0, L1 = iv_sub(r["sh_max"], r["sh_max"], sh, sh)
    c = np.where(mask)[0]
    step = exact_rational_interval(1, size * factor)
    ci = c + ix[0] * factor
    ul = down(ci * step[0])
    uh = up((ci + 1) * step[1])
    sl = down(sh + down(ul * L0))
    su = up(sh + up(uh * L1))
    assert np.all(sl > up(mid - 0.001)) and np.all(su < down(mid + 0.001))
    dc = core["delta_core"]
    assert 0.00004 < dc <= 0.0005 and r["t_pad"] == 0.003
    assert dc == 0.0005
    # The independently covered collar begins at distance .000425.
    mask[c[(sl > up(mid + 0.000430)) | (su < down(mid - 0.000430))]] = False
    # Candidate thresholds. Distances below are normalized by the
    # section length in the difference quotients.
    for sgn, (left, right) in zip((-1, 1), ((pre[0], pre[1]), (pre[2], pre[3]))):
        ll = down(sh + down(left * L0))
        rr = up(sh + up(right * L1))
        if sgn == 1:
            good = (ll > up(mid + 3.06e-07)) & (rr < down(down(mid + dc) - 0.00001))
            l0, h0 = left, right
            u0, u1 = ul, uh
            distance = down(sl - mid)
            usable = su < down(down(mid + dc) - 0.00001)
        else:
            good = (rr < down(mid - 3.06e-07)) & (ll > up(up(mid - dc) + 0.00001))
            l0, h0 = -right, -left
            u0, u1 = -uh, -ul
            distance = down(mid - su)
            usable = sl > up(up(mid - dc) + 0.00001)
        sub = np.where(usable & (distance > 3.15e-07))[0]
        if not len(sub):
            continue
        lo = np.zeros(len(sub))
        hi = np.full(len(sub), np.inf)
        for m in (1, 2, 4, 8, 16, 32, 64):
            j = np.flatnonzero(good[m:] & good[:-m])
            k = j + m
            width = exact_rational_interval(m, n)
            dl = down(l0[k] - h0[j])
            dh = up(h0[k] - l0[j])
            assert np.all(dh > 0)
            L = down(width[0] / dh)
            H = np.where(dl > 0, up(width[1] / np.where(dl > 0, dl, 1.0)), np.inf)
            # Sorted by increasing distance on each branch.
            assert np.all(np.diff(l0[j]) >= 0) and np.all(np.diff(h0[k]) >= 0)
            p = np.searchsorted(l0[j], u1[sub], side="right")
            q0 = np.searchsorted(h0[k], u0[sub], side="left")
            lo = np.maximum(lo, np.r_[np.maximum.accumulate(L[::-1])[::-1], 0.0][p])
            hi = np.minimum(hi, np.r_[np.inf, np.minimum.accumulate(H)][q0])
        yes = (lo > 0.0) & np.isfinite(hi)
        assert np.all(lo[yes] <= hi[yes])
        iy = c[sub[yes]]
        if not len(iy):
            continue
        # These subcells are wholly in the physical core.
        mask[iy] = False
        pl[iy] = lo[yes]
        ph[iy] = hi[yes]
        td = down(distance[sub[yes]] - 3.06e-07)
        sad = core["sad"]
        rat = up(sad["du_exit_hi"] / down(core["dw_dshat_lo"] * td))
        ts = up(iv_log(rat, rat)[1] / sad["mu_lo"])
        rr = up(np.maximum(up(su[sub[yes]] - mid), up(mid - sl[sub[yes]])) + 3.06e-07)
        ll = down(sad["du_exit_lo"] / up(core["dw_dshat_hi"] * rr))
        lb = np.maximum(core["T_min_core"], down(iv_log(ll, ll)[0] / sad["mu_hi"]))
        tl[iy] = down(down(core["tin_lo"] + core["tout_lo"]) + lb)
        th[iy] = up(up(core["tin_hi"] + core["tout_hi"]) + ts)
        tl[iy], th[iy] = constrain_times(grid, sl[iy], su[iy], tl[iy], th[iy])
    assert np.all(mask | (np.isfinite(pl) & np.isfinite(ph)))
    assert np.all(pl[np.isfinite(ph)] > 0.0)
    assert np.all(tl[np.isfinite(ph)] <= th[np.isfinite(ph)])
    valid = np.isfinite(ph)
    pl[valid], ph[valid] = iv_log(pl[valid], ph[valid])
    a, b, _ = strip_prices(r, core, ly, cap, (pl, ph, tl, th, mask), ix[0] * factor, size * factor)
    assert np.all(np.isfinite(a + b))
    aa, da = coarse(a, len(ix))
    bb, db = coarse(b, len(ix))
    return ix, aa, bb, up(up(da * len(ix)) / size), up(up(db * len(ix)) / size)


def interpolate_thresholds(r, ly, pre, factor=2):
    """Enclose intermediate inverse levels using signed inverse curvature."""
    n = ly["N"]
    L0, L1 = iv_sub(r["sh_max"], r["sh_max"], r["sh_min"], r["sh_min"])
    assert 0 < L0 and L1 < 20 and n >= 24000
    m = factor * n
    assert 2 * m * m < 2**52 and factor == 2
    grid = np.arange(m + 1)
    out = []
    for a, b, sg in ((pre[0], pre[1], -1), (pre[2], pre[3], 1)):
        coarse = grid // factor
        end = (grid + factor - 1) // factor
        # Hull for a clipped level is always available.
        left = np.minimum(a[coarse], a[end])
        right = np.maximum(b[coarse], b[end])
        # Second derivative of inverse is g' g. sd encloses sign(f') g'.
        dl, dh = iv_mul(ly["glo"], ly["ghi"], ly["sd_l"], ly["sd_h"])
        if sg < 0:
            dl, dh = -dh, -dl
        idx = np.flatnonzero(coarse < end)
        i, j = coarse[idx], end[idx]
        x, y = np.minimum(a[i], a[j]), np.maximum(b[i], b[j])
        xl = down(r["sh_min"] + down(L0 * x))
        yh = up(r["sh_min"] + up(L1 * y))
        ok = (xl > up(r["s_min"] + 0.001)) & (yh < down(r["s_max"] - 0.001))
        ok &= up(y - x) <= down(12.0 / n)
        ok &= yh < ly["sh_core_lo"] if sg < 0 else xl > ly["sh_core_hi"]
        k = idx[ok]
        i, j = i[ok], j[ok]
        start = np.maximum(0, np.floor(down(x[ok] * n)).astype(int))
        stop = np.minimum(n - 1, np.floor(up(y[ok] * n)).astype(int))
        assert np.all(start <= stop) and np.all(stop - start <= 14)
        L, R = dl[start], dh[start]
        for step in range(1, 15):
            q = np.minimum(stop, start + step)
            L = np.minimum(L, dl[q])
            R = np.maximum(R, dh[q])
        u = k - i * factor
        v = j * factor - k
        lower = down(down(down(v * a[i]) + down(u * a[j])) / (u + v))
        upper = up(up(up(v * b[i]) + up(u * b[j])) / (u + v))
        coeff = u * v / (2 * m * m)
        e, f = iv_mul(down(coeff), up(coeff), L, R)
        left[k] = np.maximum(left[k], down(lower - f))
        right[k] = np.minimum(right[k], up(upper - e))
        # On the true core the inverse distance is convex. Use the
        # chord on top and neighboring secant lines underneath.
        axis_l, axis_h = (a, b) if sg > 0 else (-b, -a)
        xl = down(r["sh_min"] + down(L0 * a))
        xh = up(r["sh_min"] + up(L1 * b))
        mid = r["s_gam"]
        if sg > 0:
            inner = (xl > up(mid + 3.06e-7)) & (xh < down(mid + 0.00045))
        else:
            inner = (xh < down(mid - 3.06e-7)) & (xl > up(mid - 0.00045))
        idx = np.flatnonzero((coarse < end) & inner[coarse] & inner[end])
        i, j = coarse[idx], end[idx]
        v = idx - i * factor
        w = factor - v
        hi = up(up(up(w * axis_h[i]) + up(v * axis_h[j])) / factor)
        lo = axis_l[i].copy()
        for m0 in (1, 2, 4, 8, 16, 32, 64):
            for t, x, y in ((i - m0, i, v), (j + m0, j, w)):
                good = (t >= 0) & (t <= n)
                tc = t.clip(0, n)
                good &= inner[tc]
                # y/(factor*m0) of the extrapolation away from tc.
                bound = down(axis_l[x] + down(down(y * down(axis_l[x] - axis_h[tc])) / (factor * m0)))
                lo[good] = np.maximum(lo[good], bound[good])
        x, y = (lo, hi) if sg > 0 else (-hi, -lo)
        left[idx] = np.maximum(left[idx], x)
        right[idx] = np.minimum(right[idx], y)

        assert np.all(left <= right)
        out.extend([left, right])
    return out


def multiply_arrays(ly, factor):
    h = ly.copy()
    h["N"] *= factor
    for key in ("glo", "sd_l", "sd_h", "wings", "dghi", "ghi", "jlo", "jhi", "is_core_n", "tau_lo_b"):
        h[key] = np.repeat(h[key], factor)
    h["jlo"] *= factor
    h["jhi"] = factor * h["jhi"] + (factor - 1)
    return h


def image_residual(rib, ly, cen):
    """Second order Taylor bounds on the returned transverse coordinate."""
    q = ly["all2d"]
    assert np.all(cen["ok"]) and np.all(cen["wing_sign"] == q["wing"])

    def pt(x):
        return x, x

    def mul(x, y):
        return iv_mul(*x, *y)

    def add(x, y):
        return iv_add(*x, *y)

    def sub(x, y):
        return iv_sub(*x, *y)

    def get(z, i, j):
        return z[0][:, i, j], z[1][:, i, j]

    def pol(k, z):
        return poly_iv(rib[k], *z)

    def data(k):
        return q[k + "_lo"], q[k + "_hi"]

    def center(z):
        m = 0.5 * (z[0] + z[1])
        assert np.all((z[0] <= m) & (m <= z[1]))
        return pt(m)

    w = q["wing"]
    xy = xy_to_st_iv(cen["x1_lo"], cen["x1_hi"], cen["y1_lo"], cen["y1_hi"])
    S, T = (mul(pt(w), z) for z in (xy[:2], xy[2:]))
    J = dr_xy_to_st_iv(*mul(pt(w[:, None, None]), (cen["DR_lo"], cen["DR_hi"])))
    z = sub(T, pol("poly_t", S))
    ds = sub(data("s"), center(data("s")))
    da = sub(data("dt"), center(data("dt")))
    m = pol("dpoly_t", center(data("s")))
    u = pol("dpoly_t", S)
    a, b = [sub(get(J, 1, i), mul(u, get(J, 0, i))) for i in (0, 1)]
    z = add(z, add(mul(add(a, mul(m, b)), ds), mul(b, da)))
    # (s,a) input coordinates, (S,T) output coordinates.
    m = pol("dpoly_t", data("s"))
    u = pol("dpoly_t", data("s1"))
    jj = data("Jst")
    n = len(w)
    eye = np.broadcast_to(np.eye(2), (n, 2, 2))
    C = _j_st_xi_to_jst_iv(eye, eye, q["B0"])
    # Coefficients of the physical increments in the B0 basis.
    dz = [add(mul(add(get(C, i, 0), mul(m, get(C, i, 1))), ds), mul(get(C, i, 1), da)) for i in (0, 1)]
    H = data("D2_us")
    h = [sub(get(H, 1, i), mul(u, get(H, 0, i))) for i in (0, 1, 2)]
    err = add(
        mul(dz[0], add(mul(h[0], dz[0]), mul(h[1], dz[1]))),
        mul(dz[1], add(mul(h[1], dz[0]), mul(h[2], dz[1]))),
    )
    e = sub(get(jj, 1, 1), mul(u, get(jj, 0, 1)))
    err = add(err, mul(mul(e, pol("ddpoly_t", data("s"))), mul(ds, ds)))
    dS = add(mul(add(get(jj, 0, 0), mul(m, get(jj, 0, 1))), ds), mul(get(jj, 0, 1), da))
    err = sub(err, mul(pol("ddpoly_t", data("s1")), mul(dS, dS)))
    z = add(z, mul(pt(0.5), err))
    q["res_l"], q["res_h"] = iv_intersect(*z, q["res_l"], q["res_h"])
    assert np.all(q["res_l"] <= q["res_h"])


def joint(rib, core, ly, pre, obs, info, central_data, cap=12.0, verbose=False):
    n = ly["N"]
    eta = 0.90566
    proof = Envelope(ly, *pre)
    tau = -proof.bound(-ly["tau_lo_b"], 0.0)
    assert tau > 0.5
    u, logl, logh, rem, P, E, w0, w1 = info
    pl, ph, tl, th, mask = obs
    pl, ph = pl.copy(), ph.copy()
    sub = len(pl) // n
    # Intersect the convex remainder with a Taylor bound from each
    # individual fine strip. Only the actual points need this bound.
    size = len(u)
    assert len(pl) % size == 0
    assert not mask.reshape(size, -1).any(axis=1)[u].any()
    for j in range(0, len(pl), 65536):
        cells = np.arange(j, min(j + 65536, len(pl)))
        groups = cells // (len(pl) // size)
        z = u[groups]
        ix = cells[(~z) & np.isfinite(ph[cells])]
        if len(ix):
            pl[ix], ph[ix] = iv_log(pl[ix], ph[ix])
        ix, g = cells[z], groups[z]
        low = down(pl[ix] / w1[g])
        high = up(ph[ix] / w0[g])
        assert np.all(low > 0)
        span = up(np.maximum(1.0 - low, high - 1.0))
        cost = up(span / np.minimum(1.0, low))
        cost = np.minimum(rem[g], up(up(cost * cost) * 0.5))
        gap = np.maximum(0.0, down(np.maximum(low - 1.0, 1.0 - high)))
        benefit = down(gap / np.maximum(1.0, high))
        benefit = np.maximum(0.0, down(down(np.maximum(0.0, benefit) ** 2) * 0.5))
        # Empty incoming intervals are encoded with zero flight time.
        # There use the original global convexity bounds unchanged.
        empty = tl[ix] == 0
        benefit[empty] = 0.0
        cost[empty] = rem[g[empty]]
        assert np.all(benefit <= cost)
        pl[ix], ph[ix] = down(logl[g] - cost), up(logh[g] - benefit)
    a, b, price = strip_prices(rib, core, ly, cap, (pl, ph, tl, th, mask))
    ix, aa, bb, da, db = central_data
    assert np.array_equal(ix, np.flatnonzero(mask))
    a[ix], b[ix] = aa, bb
    ah, ca = coarse(a, n)
    bh, cb = coarse(b, n)
    # Within a fine strip use only its own variation, then take the
    # largest coefficient over all fine strips belonging to the same cell.
    for vals, cost in ((da, ca), (db, cb)):
        local = np.zeros(n)
        np.maximum.at(local, ix // sub, vals)
        cost[:] = up(cost + local)
    assert np.all(np.isfinite(ah + bh))
    adjust = up(n * E)
    var = up(P + E)
    h = proof.bound(up(ah + adjust), price, verbose, up(ca + var))
    l = proof.bound(up(bh + adjust), 0.0, verbose, up(cb + var))
    print("components", h, l, price)
    print("return-time lower bound", tau)
    return down(eta - up(max(0.0, l) / tau)), up(eta + up(max(0.0, h) / tau))


def _format_outward_decimal(lo, hi, digits=9):
    """Exact Fraction-verified outward decimal rounding of [lo, hi] to `digits` decimal places."""
    scale = 10**digits
    f_lo = Fraction(float(lo))
    f_hi = Fraction(float(hi))
    n_lo = math.floor(f_lo * scale)
    n_hi = math.ceil(f_hi * scale)
    assert Fraction(n_lo, scale) <= f_lo <= f_hi <= Fraction(n_hi, scale)

    def _fmt(n):
        sgn = "-" if n < 0 else ""
        a = abs(n)
        return f"{sgn}{a // scale}.{a % scale:0{digits}d}"

    return _fmt(n_lo), _fmt(n_hi)


def main():
    if not __debug__:
        raise RuntimeError("requires checking assertions")
    np.seterr(over="raise")
    rib = design_candidate_ribbon()
    t = time.time()
    core, col = certify_core_and_collar(rib, delta_core=0.0005, delta_mid=0.3)
    print("collar", time.time() - t, flush=True)
    bulk = certify_bulk_c2(rib, delta_mid=0.3, order=8)
    ly = distortion_bounds(rib, bulk, col, core, N=24000, M_phi=6.0, M_tau=1.5)
    print("boxes", time.time() - t, flush=True)
    cen = centers(rib, ly["all2d"])
    print("centers", time.time() - t, flush=True)

    image_residual(rib, ly, cen)
    obs = refine(rib, core, ly, cen, sub=192)
    pre = cover_preimages(rib, core, ly)
    print("preimages", time.time() - t, flush=True)
    extra = secants(rib, core, ly, pre, obs, saddle_times(rib))
    p2 = interpolate_thresholds(rib, ly, pre)
    l2 = multiply_arrays(ly, 2)
    info = primitives(rib, l2, p2, global_refine(rib, l2, cen, 16))
    lo, hi = joint(rib, core, l2, p2, obs, info, extra, 12.0)
    print("elapsed", time.time() - t, flush=True)
    assert 0.0 < lo < hi < 1.0
    print(json.dumps({"interval": list(_format_outward_decimal(lo, hi))}))


if __name__ == "__main__":
    main()
