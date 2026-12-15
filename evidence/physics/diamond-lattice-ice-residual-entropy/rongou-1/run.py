# SPDX-License-Identifier: Apache-2.0
"""Cubic ice upper bound by comparing two powers of a helical transfer.

Adapted from TheBeems, PR #270725 at 75caac428c85cd1df0f0c1b6605ee341db31240b,
and jaykobdetar, PR #268281 at 8e8c1b7ea630325322eae292280931e5ad7f9f8c.
Changes by rongou include a different sweep layout and precision policy,
a streamed integer comparison of 18 and 9 steps and a bound on products
of ratios along compatible sequences of word populations.
"""

import hashlib
import json
import os
import sys
import time
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb

for var in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[var] = "1"
import numpy as np

start = time.monotonic()


def check(x):
    if not x:
        raise ArithmeticError("failed ice certificate")


B = 9
A = 4
K = (3 * B + A + 2) // 2
N = 1 << A
NB = 1 << B
C = [comb(B, p) for p in range(B + 1)]


@lru_cache(None)
def short(s):
    return [(i, z) for i in range(N) for z in range(3) if i.bit_count() + z == s]


@lru_cache(None)
def words(p):
    return [j for j in range(NB) if j.bit_count() == p]


def adj(i, z, j):
    x = i >> (A - 1)
    y = j >> (B - 1)
    for e in (0, 1):
        for Y in (0, 1):
            X = y + z - e - Y
            if 0 <= X <= 1 and 0 <= z - Y <= 1:
                yield (2 * i + X) % N, x + e, (2 * j + Y) % NB


class Local:
    def __init__(self, r):
        base = []
        self.sl = {}
        for p in range(B + 1):
            t = len(base)
            base.extend((i, z, j) for i, z in short(r - p) for j in words(p))
            if len(base) > t:
                self.sl[p] = slice(t, len(base))
        self.n = len(base)
        # Group by out-degree. Column 1 occurs on every row.
        # Columns 2 and 3 each occur on a suffix in this order.
        starts = [list(adj(*s)) for s in base]
        self.order = np.argsort([len(t) for t in starts], kind="stable")
        index = {base[i]: k for k, i in enumerate(self.order)}
        self.back = np.argsort(self.order)
        check(len(index) == self.n)
        check(all(1 <= len(row) <= 3 for row in starts))
        self.cols = [
            np.array(
                [index[starts[i][j]] for i in self.order if j < len(starts[i])], np.intp
            )
            for j in range(3)
        ]
        check(len(self.cols[0]) == self.n and max(map(len, starts), default=0) <= 3)

    def multiply(self, u):
        x = u.take(self.order, axis=0, mode="clip")
        y = np.empty_like(x)
        c0, c1, c2 = self.cols
        for _ in range(B):
            np.take(x, c0, axis=0, out=y, mode="clip")
            if len(c1):
                y[-len(c1) :] += x.take(c1, axis=0, mode="clip")
            if len(c2):
                y[-len(c2) :] += x.take(c2, axis=0, mode="clip")
            x, y = y, x
        np.take(x, self.back, axis=0, out=u, mode="clip")


@lru_cache(None)
def loc(r):
    return Local(r)


# A heuristic table of trial values. Only the positive checked
# integers INT will be used in the proof.
ZERO = 109
LUT = np.geomspace(2.0**-18, 2.0**3, 65536, dtype=np.float32)
INT = (LUT.astype(np.float64) * 2**36).astype(np.uint64)
check(INT.dtype == np.uint64 and int(INT.min()) >= 1024 and int(INT.max()) < (1 << 43))


def map_codes():
    v = np.arange((109 << 14), (130 << 14) + 1, dtype=np.uint32)
    floats = (v << 9).view(np.float32)
    return np.searchsorted((LUT[:-1] + LUT[1:]) * 0.5, floats).astype(np.uint16)


MAP = map_codes()


def pack(v):
    ids = ((v.view(np.int32) + 256) >> 9) - (ZERO << 14)
    return MAP.take(ids, mode="clip")


def allocate():
    n = 0
    grid = {}
    for i, j, k in product(range(B + 1), repeat=3):
        l = len(short(K - i - j - k))
        if l:
            grid[i, j, k] = np.full(
                (l, C[i], C[j], C[k]), int(np.searchsorted(LUT, 1.0)), np.uint16
            )
            n += grid[i, j, k].size
    check(n == sum(comb(A + 3 * B, K - z) for z in range(3)))
    check(n == 866262915)
    return grid, n


def batches(f, grid, size):
    # Keep the two spectator words in physical storage order. These
    # floating sweeps only propose the codes for the exact verifier.
    for i in range(B + 1):
        for j in range(B + 1):
            r = K - i - j
            if r < 0 or r > A + 2 + B:
                continue
            l = loc(r)
            step = max(1, size // C[j])
            tiles = {}
            for p in l.sl:
                b = [i, j]
                b.insert(f, p)
                v = grid[tuple(b)].transpose(
                    0, f + 1, *[v for v in range(1, 4) if v != f + 1]
                )
                check(v.shape[1:] == (C[p], C[i], C[j]))
                tiles[p] = v
            for lo in range(0, C[i], step):
                hi = min(C[i], lo + step)
                yield l, i, j, lo, hi, tiles


def gather(l, j, lo, hi, tiles):
    data = np.empty((l.n, (hi - lo) * C[j]), np.uint16)
    for p, sl in l.sl.items():
        src = tiles[p][:, :, lo:hi, :]
        data[sl].reshape(src.shape)[:] = src
    return data


def say(*x):
    print(round(time.monotonic() - start, 2), *x, file=sys.stderr, flush=True)


def propose(grid, laps):
    scale = np.float32(1 / 1.510214**18)
    for lap in range(1, laps + 1):
        for f in (2, 1, 0):
            for l, i, j, lo, hi, tiles in batches(f, grid, 134):
                data = gather(l, j, lo, hi, tiles)
                u = LUT.take(data, mode="clip")
                l.multiply(u)
                u *= scale
                b = pack(u)
                for p, sl in l.sl.items():
                    dst = tiles[p][:, :, lo:hi, :]
                    dst[:] = b[sl].reshape(dst.shape)
        say("proposal pass", lap)


MASK = (1 << 64) - 1


def fixed_word(grid, j, rank):
    """Compute exact S^2 v and S v with one fixed spectator word V."""
    # The shape depends on popcounts p of W and i of U.
    # First evaluate S v(short,U,V,W') for all U,W'.
    temp = {}
    for p in range(B + 1):
        r = K - j - p
        if not 0 <= r <= A + B + 2:
            continue
        l = loc(r)
        u = np.empty((l.n, C[p]), np.uint64)
        for i, sl in l.sl.items():
            # physical input (short,V,W',U')
            view = grid[j, p, i][:, rank, :, :].transpose(0, 2, 1)
            u[sl].reshape(view.shape)[:] = INT.take(view, mode="clip")
        l.multiply(u)
        check(int(u.max()) <= MASK // (3**B))
        for i, sl in l.sl.items():
            # expose (short,W',U) for the second local multiply
            temp[p, i] = u[sl].reshape(-1, C[i], C[p]).transpose(0, 2, 1)
    for i in range(B + 1):
        r = K - j - i
        if not 0 <= r <= A + B + 2:
            continue
        l = loc(r)
        u = np.empty((l.n, C[i]), np.uint64)
        t = np.empty_like(u)
        for p, sl in l.sl.items():
            view = grid[i, j, p][:, :, rank, :].transpose(0, 2, 1)
            t[sl].reshape(view.shape)[:] = INT.take(view, mode="clip")
            u[sl].reshape(view.shape)[:] = temp[p, i]
        l.multiply(t)
        l.multiply(u)
        yield i, l, u, t


SCALE = 16384
LAPS = 256


def rates(grid, n):
    """Compute upward rounded ratios (T^18 x)/(T^9 x), grouped by populations."""
    total = 0
    blocks = {}
    for j in range(B + 1):
        for pos in range(C[j]):
            for i, l, u, t in fixed_word(grid, j, pos):
                check(0 < int(t.min()) <= int(t.max()) <= MASK // (3**B))
                check(int(u.min()) > 0)
                base, rem = np.divmod(u, t)
                check(int(base.max()) < MASK // SCALE)
                level = base * SCALE + (rem * SCALE + t - 1) // t
                for p, sl in l.sl.items():
                    key = p, i, j
                    blocks[key] = max(blocks.get(key, 0), int(level[sl].max()))
                total += t.size
        say("verified last word population", j, total)
    expected = {
        (p, i, j)
        for p, i, j in product(range(B + 1), repeat=3)
        if 0 <= K - p - i - j <= A + 2
    }
    check(total == n and set(blocks) == expected and min(blocks.values()) > 0)
    say("block count and largest coefficient", len(blocks), max(blocks.values()))
    payload = b"".join(
        blocks.get(k, 0).to_bytes(8, "little") for k in product(range(B + 1), repeat=3)
    )
    say("coefficient table SHA-256", hashlib.sha256(payload).hexdigest())
    return blocks


def bound(blocks):
    """After one block the last two word populations move to the front."""
    weights = {k: 1 for k in blocks}
    for _ in range(LAPS):
        tails = {}
        for (p, i, j), value in weights.items():
            tails[p, i] = max(tails.get((p, i), 0), value)
        weights = {(p, i, j): c * tails[i, j] for (p, i, j), c in blocks.items()}
    numerator = max(weights.values())
    root = 2 * B * LAPS
    target = numerator * 10 ** (10 * root)
    den = SCALE**LAPS
    lo, hi = 0, 2 * 10**10
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**root * den >= target:
            hi = m
        else:
            lo = m
    check(hi**root * den >= target)
    return Fraction(hi, 10**10)


def main():
    grid, n = allocate()
    propose(grid, 12)
    blocks = rates(grid, n)
    upper = bound(blocks)
    print(json.dumps({"interval": ["3/2", str(upper)]}))


if __name__ == "__main__":
    main()
