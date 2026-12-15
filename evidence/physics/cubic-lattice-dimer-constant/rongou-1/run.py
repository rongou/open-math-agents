# SPDX-License-Identifier: Apache-2.0
"""Ten-layer lower bound for the cubic dimer constant.

Changes by rongou. Ten-layer corner search, Gram orthogonalization,
single exact subset contraction via Frobenius bounds, three trace
digits and an eight-power slab comparison.
Adapted from 7fff-zip #294371, commit bc43cd20c18725d586bf5ade89dfe57cbd272f05
and mikkolaaks0 #293779, commit b9cb46ffbb610119c32af9001a817d9b549ee73c.
Adapted from Ajaypal260 #284763, commit f24174d3d20d80fbd008f8c3cc0c7a1423fca18e,
and the earlier helical comparisons credited in README.md (Apache-2.0).
Based also on Qwert-ly #286769, 0abeb83e2c760a98cae95491364671d2efcbc1a3.
The proof and error bounds are in README.md.
"""

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as F

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

start = time.monotonic()


def log(*items):
    print(round(time.monotonic() - start, 2), *items, file=sys.stderr, flush=True)


MONO = F(95, 512)
PLANAR = F(593, 512)
HEIGHT = 10
N = 1 << HEIGHT
FULL = N - 1
ENDS = (1 << (HEIGHT - 1)) + 1


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def filling(mask):
    """Exact weights of coverings internal to one z column."""
    if not mask:
        return F(1)
    first = mask & -mask
    rest = mask ^ first
    result = MONO * filling(rest) if first & ENDS else F(0)
    if rest & (2 * first):
        result += filling(rest ^ (2 * first))
    return result


FILL = [filling(i) for i in range(N)]
DEG = [(i & ENDS).bit_count() for i in range(N)]
SUBSETS = [np.array([i for i in range(N) if i & s == i]) for s in range(N)]


def union_product(a, b):
    """Disjoint subset convolution with matrix multiplication."""
    d = a.shape[1]
    c = b.shape[2]
    result = np.empty((N, d, c), dtype=a.dtype)
    at = np.ascontiguousarray(a.transpose(0, 2, 1))
    for s, parts in enumerate(SUBSETS):
        left = at[parts[::-1]].reshape(-1, d)
        right = b[parts].reshape(-1, c)
        np.matmul(left.T, right, out=result[s])
        del left, right
    return result


# Numerical proposal only. The entire section can be replaced with any
# search giving symmetric integer arrays and a positive matrix witness.
ROOT = float(PLANAR) ** (np.array(DEG)[:, None, None] / 2)
MIX = np.array(
    [[0.0 if i & j else float(FILL[FULL ^ i ^ j]) for j in range(N)] for i in range(N)]
)


MIX = MIX.astype("f")
ROOT = ROOT.astype("f")


def act(g, x):
    return union_product(g[::-1], x)[::-1]


def joint(a, b):
    blocks = union_product(a, b)
    return (MIX @ blocks.reshape(N, -1)).reshape(blocks.shape)


def orth(y):
    """Use a small double-precision Gram matrix during the trial search."""
    wide = y.astype("d")
    gram = wide.T @ wide
    left = np.linalg.cholesky(gram)
    return y @ np.linalg.inv(left.T).astype("f")


def grow(u, v, rank, rng, extra):
    """Enlarge the corner and keep the dominant projected directions."""
    h = ROOT * u
    corner = joint(h * v, h)
    d = len(v)
    width = min(rank + 20, 2 * rank, N * d)
    z = rng.standard_normal((N, d, width), dtype=np.float32)
    for _ in range(extra + 1):
        y = (ROOT * act(corner, ROOT * z)).reshape(N * d, width)
        q = orth(y)
        del y
        z = q.reshape(N, d, width)
    reduced = q.T @ (ROOT * act(corner, ROOT * z)).reshape(N * d, width)
    eigen, vectors = np.linalg.eigh((reduced + reduced.T) / 2)
    keep = np.argsort(abs(eigen))[::-1][:rank]
    v = eigen[keep] / max(abs(eigen))
    w = (q @ vectors[:, keep]).reshape(N, d, -1) * ROOT
    del corner, z, q
    t = act(joint(w.transpose(0, 2, 1), h), w) * ROOT
    u = t + t.transpose(0, 2, 1)
    return u / np.linalg.norm(u), v


def search():
    rng = np.random.default_rng(44)
    a = np.ones((N, 1, 1), "f")
    v = np.ones(1, "f")
    for d, steps, extra in ((12, 7, 1), (24, 4, 1), (40, 3, 1), (64, 3, 1)):
        for i in range(steps):
            a, v = grow(a, v, d, rng, extra)
            log("step", d, i)
    rng = np.random.default_rng(71602)
    for d, k in ((88, 2), (112, 2), (120, 3), (144, 3)):
        a, v = grow(a, v, d, rng, k)
        log("step", d)
    return a, v


def finish(a, v):
    h = a * ROOT
    b = a * v[:, None] * v
    for i in range(3):
        image = ROOT * act(joint(h, ROOT * b), h)
        b = image / np.linalg.norm(image)
        log("second trial", i)
    # Treat every search array, including both binary32 trials,
    # as a proposal. Enforce symmetry before conversion.
    scale = 1 << 24
    ai = np.rint((h + h.transpose(0, 2, 1)) * (scale // 2)).astype(np.int64)
    bi = np.rint((b + b.transpose(0, 2, 1)) * ROOT * (scale // 2)).astype(np.int64)
    del image, h, b, a
    true_root = float(PLANAR) ** (np.array(DEG)[:, None, None] * 0.5)
    z = ai.astype(float) / scale / true_root
    r = np.diag(v.astype("d") ** 2)
    for _ in range(55):
        t = np.sum(z @ r @ z, axis=0)
        q = np.linalg.norm(t)
        r = (t + t.T) * (0.5 / q)
    ri = np.rint(r * 2**53).astype(np.int64)
    limit = F(math.ceil((q + 2.0e-10) * scale**2 * 10**6), 10**6)
    return ai, bi, ri, limit


def positive(g):
    """Prove positivity using integer lower bounds on Schur complements."""
    require(g.dtype == object and np.array_equal(g, g.T))
    # Multiplying by a positive scalar reduces the relative rounding cost.
    g = g * (1 << 48)
    while len(g):
        pivot = g[0, 0]
        require(isinstance(pivot, int) and pivot > 0)
        if len(g) == 1:
            return
        v = g[1:, 0]
        # S = trailing block - v v^T / pivot. Floor entrywise, then pay
        # a diagonal correction for the norm of the symmetric rounding error.
        g = g[1:, 1:] + ((-v[:, None]) * v[None, :]) // pivot
        ix = np.arange(len(g))
        g[ix, ix] -= len(g)


def small_parts(m, bits, count):
    """Signed expansion, including a signed most significant digit."""
    radix = 1 << bits
    rest = m
    parts = []
    for _ in range(count - 1):
        limb = ((rest + radix // 2) % radix) - radix // 2
        parts.append(limb.astype(np.float64))
        rest = (rest - limb) // radix
    require(rest.min() >= -(radix // 2) and rest.max() <= radix // 2)
    parts.append(rest.astype(np.float64))
    return parts


def norm_certificate(a, r, limit):
    d = a.shape[1]
    require(d <= 144 and r.shape == (d, d) and r.dtype == np.int64)
    require(limit > 0 and r.min() >= -(1 << 54) and r.max() <= 1 << 54)
    require(a.min() >= -(1 << 24) and a.max() <= 1 << 24)
    planes = small_parts(r, 11, 5)
    r = r.astype(object)
    positive(r)
    log("norm test")
    parts = small_parts(a, 13, 2)
    u, v = parts
    # For each array of up to 1024 mask products, sum only after
    # conversion to integers. A single entry is at most 2^50.
    terms = np.zeros((3, d, d), dtype=object)
    labels = np.array(DEG)
    for k, limb in enumerate(planes):
        l = u @ limb
        h = v @ limb
        for powers, left, right in ((0, l, u), (1, l, v), (2, h, v)):
            val = (left @ right).astype(np.int64)
            for i in range(3):
                w = val[labels == i].sum(axis=0)
                if powers == 1:
                    w = w + w.T
                terms[i] += w.astype(object) * (1 << (11 * k + 13 * powers))
            del val
        del l, h
    p, q = PLANAR.numerator, PLANAR.denominator
    e = p * p * terms[0] + p * q * terms[1] + q * q * terms[2]
    positive(r * (limit.numerator * p**2) - e * limit.denominator)
    log("norm certified")


def squared(a):
    # The caller has checked the dimensions and the entrywise limit.
    # Each matrix row has squared norm <= 144 * 2^48, which fits int64.
    return sum(int(v) for v in np.sum(a * a, axis=2).flat)


def checked_union(a, b):
    """Compute all Y_S exactly in one contraction for each output mask."""
    # In a single output entry the indices on each side are distinct.
    # Bound even the absolute dot product by Cauchy-Schwarz.
    aa, bb = squared(a), squared(b)
    log("squared norms", aa, bb)
    require(0 < aa < 1 << 52 and 0 < bb < 1 << 52)
    return union_product(a.astype("d"), b.astype("d")).astype(np.int64)


def rayleigh(a, b):
    d = a.shape[1]
    require(0 < d <= 144 and a.shape == b.shape == (N, d, d))
    for t in (a, b):
        require(t.dtype == np.int64 and np.array_equal(t, t.transpose(0, 2, 1)))
        require(t.min() >= -(1 << 24) and t.max() <= (1 << 24))
    x = checked_union(a, b)
    log("checked convolution", int(np.abs(x).max()))
    norm = sum(
        F(sum(map(int, np.sum(z * z, axis=1)))) / PLANAR**deg for z, deg in zip(b, DEG)
    )
    # Decompose Y into digit planes. Form simultaneous trace inner
    # products by one Gram-style product with transposed right masks.
    shifts = small_parts(x, 18, 3)
    del x
    weights = [
        (i, j, FILL[FULL ^ i ^ j])
        for i in range(N)
        for j in range(N)
        if i & j == 0 and FILL[FULL ^ i ^ j]
    ]
    value = F(0)
    for k, g in enumerate(shifts):
        gt = g.transpose(0, 2, 1).reshape(N, -1).T
        for l in range(k + 1):
            gram = (shifts[l].reshape(N, -1) @ gt).astype(np.int64)
            part = sum(w * int(gram[i, j]) for i, j, w in weights)
            value += part * (1 if k == l else 2) * (1 << (18 * (l + k)))
    require(norm > 0 and value > 0)
    return value / norm


def slab():
    a, b, r, limit = finish(*search())
    score = rayleigh(a, b)
    log("checking norm", float(score / limit))
    norm_certificate(a, r, limit)
    return score / limit


# Two-layer helical quotient. The new state is (swap(p), j union q, h).
def swap(x):
    return ((x & 1) << 1) | (x >> 1)


def gate():
    mat = np.zeros((4, 4, 4, 4), dtype=np.int64)
    for j, i, p, q in itertools.product(range(4), repeat=4):
        if (i & p) or ((i | p) & q) or (q & j):
            continue
        rest = 3 ^ i ^ p ^ q
        f = PLANAR ** (p | q).bit_count() * (MONO ** rest.bit_count() + (rest == 3))
        n = f * (1 << 30)
        require(n.denominator == 1 and 0 <= n.numerator < 1 << 33)
        mat[j, i, swap(p), j | q] += n.numerator
    return mat.reshape(16, 16)


def turn(mat, source, out, *, certify=False):
    n = len(source) // 16
    src = source.reshape(16, n)
    dst = out.reshape(4, n, 4)
    batch = 1 << 15
    for start in range(0, n, batch):
        tile = src[:, start : start + batch]
        if certify:
            block = np.zeros_like(tile)
            for row, values in enumerate(mat):
                for col, value in enumerate(values):
                    if value:
                        block[row] += value * tile[col]
        else:
            block = mat @ tile
        dst[:, start : start + batch, :] = block.reshape(4, 4, -1).transpose(0, 2, 1)


def helical():
    mat = gate()
    q = np.ones(4**12, dtype=np.float32)
    image = np.empty_like(q)
    for i in range(330):
        if i == 185:
            q = q.astype(np.float64)
            image = np.empty_like(q)
        turn(mat.astype(q.dtype), q, image)
        image /= image[0]
        q, image = image, q
    del image
    x = np.rint(q * ((1 << 52) / q.max())).astype(np.int64)
    del q
    # Exact base-2^26 comparison, with the low digit carried by floor.
    base = 1 << 26
    require(x.min() > 0 and x.max() <= 1 << 52)
    require(mat.min() >= 0 and int(mat.sum(axis=1).max()) < 1 << 33)
    hi, lo = x // base, x % base
    yh, yl = np.empty_like(x), np.empty_like(x)
    turn(mat, hi, yh, certify=True)
    turn(mat, lo, yl, certify=True)
    mu = 0
    step = 1 << 17
    for i in range(0, len(x), step):
        s = slice(i, i + step)
        values = (yh[s].astype(float) * base + yl[s]) / x[s]
        mu = max(mu, int(np.ceil(np.max(values))) + 1)
    require(0 < mu < 1 << 33)
    for i in range(0, len(x), step):
        s = slice(i, i + step)
        require(np.all(yh[s] - hi[s] * mu <= (lo[s] * mu - yl[s]) // base))
    return F(mu, 1 << 30)


def exp_upper(x):
    require(0 < x < 4)
    term = total = F(1)
    for i in range(1, 61):
        term *= x / i
        total += term
    return total + term * x / 61 / (1 - x / 62)


def main():
    p = slab()
    log("Ten-layer base >=", p)
    c = helical()
    log("Two-layer base <=", c)
    # Strict proof using rational Taylor majorants only.
    grid = 10**14
    low, high = 44000000000000, 46000000000000
    while high - low > 1:
        mid = (high + low) // 2
        if exp_upper(F(8 * mid, grid)) <= p / c:
            low = mid
        else:
            high = mid
    require(exp_upper(F(8 * low, grid)) <= p / c)
    print(json.dumps({"interval": [str(F(low, grid)), "0.4576"]}))


if __name__ == "__main__":
    main()
