"""Bound cubic SAW growth by remembering all 20-edge loops with a thin axis.

Modified for the (2,8,10) class, weight search, compressed updates and
streaming exact check by rongou. Based on wtho704 (76b6d44b) and futurum-dev
(6b257e85), Apache-2.0. See README.md for full sources and proof.
"""

import os

for _key in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[_key] = "1"
import itertools
import json
import mmap
import resource
import sys
import time
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache

import numpy as np

# Sizes are allocation hints. Every generated layer must fill the allocation exactly.
FULL = [
    1,
    1,
    2,
    6,
    22,
    92,
    402,
    1832,
    8453,
    39640,
    179471,
    744564,
    2698799,
    8452060,
    22447530,
    50170157,
    87261943,
    108896421,
    43844639,
    43138165,
]
CAP_NUM, CAP_DEN = 472662064, 100_000_000
OUTPUT_SCALE = 100_000_000
CHUNK = 65536
pop = np.array([i.bit_count() for i in range(256)], np.uint8)
directions = np.arange(6, dtype=np.uint8)
bits = (1 << directions).astype(np.uint8)
delta = np.array(
    [[int(d == 2 * k) - int(d == 2 * k + 1) for k in range(3)] for d in range(6)],
    np.int32,
)
clock = time.monotonic
start_time = clock()


def report(*args):
    print(round(clock() - start_time, 2), *args, flush=True)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def frames():
    perms = []
    for order in itertools.permutations(range(3)):
        for signs in itertools.product(range(2), repeat=3):
            perms.append(
                tuple(2 * order[d // 2] + ((d & 1) ^ signs[d // 2]) for d in range(6))
            )
    mapped = np.empty((4, 48, 6), np.uint8)
    frame = np.empty_like(mapped)
    for axes in range(4):
        for j, p in enumerate(perms):
            for e, d in enumerate(p):
                q = list(range(6))
                if d // 2 >= axes:
                    for sign in range(2):
                        q[2 * axes + sign] = 2 * (d // 2) + sign
                        q[2 * (d // 2) + sign] = 2 * axes + (sign ^ (d & 1))
                mapped[axes, j, e] = q[d]
                frame[axes, j, e] = perms.index(tuple(q[t] for t in p))
    return mapped, frame


MAPPED, FRAME = frames()


def pack(x, y, z, nx, ny, frame):
    return (
        (x + 16)
        | ((y + 16) << 5)
        | ((z + 16) << 10)
        | (nx << 15)
        | (ny << 20)
        | (frame.astype(np.int32) << 25)
    ).astype(np.uint32)


def array(length, dtype):
    """Release large transient buffers to the OS when their last view disappears."""
    size = length * np.dtype(dtype).itemsize
    if size < 8 * 1024 * 1024:
        return np.empty(length, dtype)
    return np.ndarray(length, dtype=dtype, buffer=mmap.mmap(-1, size))


class Offsets:
    """First-child indices, sampled every 32 rows. A row has at most six children."""

    def __init__(self, n):
        self.low = array(n + 1, np.uint8)
        self.high = array(n // 32 + 1, np.uint32)

    def write(self, lo, values):
        hi = lo + len(values)
        first = (-lo) % 32
        self.high[(lo + first) // 32 : (hi + 31) // 32] = values[first::32]
        small = values - self.high[np.arange(lo, hi, dtype=np.uint32) >> 5]
        require(not len(small) or int(small.max()) <= 186, "bad directory offset")
        self.low[lo:hi] = small

    def get(self, ids):
        return self.high[ids >> 5] + self.low[ids]

    def span(self, lo, hi):
        return (
            self.low[lo : hi + 1]
            + self.high[np.arange(lo, hi + 1, dtype=np.uint32) >> 5]
        )


class FourBitCodes:
    """Losslessly pack a layer whose codes fall in 16 consecutive values."""

    def __init__(self, codes, bias):
        self.bias = bias
        self.pairs = array((len(codes) + 1) // 2, np.uint8)
        for lo in range(0, len(codes), CHUNK):
            block = codes[lo : lo + CHUNK]
            require(
                block.min() >= bias and block.max() < bias + 16,
                "four-bit code overflow",
            )
            digits = block - bias
            pairs = digits[::2].copy()
            pairs[: len(digits) // 2] |= digits[1::2] << 4
            self.pairs[lo // 2 : lo // 2 + len(pairs)] = pairs

    def __getitem__(self, selection):
        lo, hi = selection.start, selection.stop
        out = np.empty(hi - lo, np.uint8)
        even = lo + (lo % 2)
        odd = lo + 1 - (lo % 2)
        out[even - lo :: 2] = self.pairs[even // 2 : (hi + 1) // 2] & 15
        out[odd - lo :: 2] = self.pairs[odd // 2 : hi // 2] >> 4
        return out + self.bias if self.bias else out


class LastOffsets:
    """One byte per pair of offsets: six bits for the even row, two for its degree."""

    def __init__(self, directory):
        self.high = directory.high
        old = directory.low
        self.pairs = array((len(old) + 1) // 2, np.uint8)
        for lo in range(0, len(old), CHUNK):
            block = old[lo : lo + CHUNK]
            evens = block[::2].copy()
            require(evens.max() <= 63, "terminal pair offset overflow")
            degree = block[1::2].astype(np.int16) - evens[: len(block) // 2]
            require(
                not len(degree) or (degree.min() >= 0 and degree.max() <= 2),
                "terminal parent degree overflow",
            )
            evens[: len(degree)] |= degree.astype(np.uint8) << 6
            self.pairs[lo // 2 : lo // 2 + len(evens)] = evens

    def get(self, ids):
        pair = self.pairs[ids >> 1]
        return self.high[ids >> 5] + (pair & 63) + (ids & 1) * (pair >> 6)

    def span(self, lo, hi):
        return self.get(np.arange(lo, hi + 1, dtype=np.uint32))


class Graph:
    """The chronological trie, with links F deleting the oldest step."""

    def __init__(self, sizes, anchor=13, anchor_batch=8192):
        self.sizes = sizes
        self.planar_terminal = 0
        self.thin_added = 0
        self.anchor = min(anchor, len(sizes) - 1)
        self.anchor_batch = anchor_batch
        self.code = [np.zeros(1, np.uint8), np.zeros(1, np.uint8)]
        self.fail = [None, np.zeros(1, np.uint32)]
        self.offset = [Offsets(1)]
        self.offset[0].write(0, np.array([0, 1], np.uint32))
        self.extra = [None]
        prev_mask = np.array([1], np.uint8)
        geom = pack(1, 0, 0, 1, 0, np.array([0], np.uint32))
        K = len(sizes)
        for a in range(1, K):
            n = sizes[a]
            terminal = a == K - 1
            nxt = 0 if terminal else sizes[a + 1]
            mask = None if terminal else array(n, np.uint8)
            if not terminal:
                self.offset.append(Offsets(n))
                self.code.append(array(nxt, np.uint8))
                if a + 1 <= self.anchor:
                    self.fail.append(array(nxt, np.uint32))
            # At the last level all endpoints are neighbours of the origin.
            gnext = array(nxt, np.uint16 if a == K - 2 else np.uint32)
            extras, factors = [], []
            offset = 0
            for lo, hi, suffix in self.chunks(a):
                old_mask = prev_mask[suffix]
                if terminal:
                    compact = geom[lo:hi]
                    e = compact & 7
                    sd = MAPPED[compact >> 9, (compact >> 3) & 63, e]
                    bit = bits[sd]
                    require(np.all(old_mask & bit), "terminal rotation missing")
                    rank = pop[old_mask & (bit - 1)]
                    self.code[a][lo:hi] |= (rank + 1) << 3
                    continue
                old_base = self.offset[a - 1].get(suffix)
                g = geom[lo:hi].astype(np.int32)
                x, y, z = [(g >> k & 31) - 16 for k in (0, 5, 10)]
                nx, ny = [(g >> k & 31) for k in (15, 20)]
                nz = a - nx - ny
                fr = g >> 25
                used = (nx > 0).astype(np.uint8) + (ny > 0) + (nz > 0)
                suffix_used = used - (nx == 1)
                valid = np.empty((hi - lo, 6), bool)
                ranks = np.empty((hi - lo, 6), np.uint8)
                gs = np.empty((hi - lo, 6), gnext.dtype)
                hit_code = np.zeros(hi - lo, np.uint8)
                for e, (dx, dy, dz) in enumerate(delta):
                    sd = MAPPED[suffix_used, fr, e]
                    sb = bits[sd]
                    rank = pop[old_mask & (sb - 1)]
                    ranks[:, e] = rank
                    xx, yy, zz = x + dx, y + dy, z + dz
                    ax, ay, az = abs(xx), abs(yy), abs(zz)
                    dist = ax + ay + az
                    eligible = (e <= 2 * used) & ((old_mask & sb) != 0)
                    hit = dist == 0
                    if np.any(hit):
                        require(
                            np.all(eligible[hit]), "closing edge missing from suffix"
                        )
                        hit_code[hit] = (rank[hit] + 1) << 3
                    cx, cy, cz = (
                        nx + (e // 2 == 0),
                        ny + (e // 2 == 1),
                        nz + (e // 2 == 2),
                    )
                    budget = a + 1 + dist
                    hx, hy, hz = cx + ax, cy + ay, cz + az
                    smallest = np.minimum(np.minimum(hx, hy), hz)
                    selected = smallest <= 2
                    ok = (budget <= K - 2) | ((budget == K) & selected)
                    valid[:, e] = eligible & ~hit & ok
                    new_frame = FRAME[suffix_used, fr, e]
                    if a == K - 2:
                        # Axes are named by first use, so cz==0 identifies a planar child.
                        self.planar_terminal += int(
                            np.count_nonzero(valid[:, e] & (cz == 0))
                        )
                        # Count the additional sorted (2,8,10) class directly.
                        largest = np.maximum(np.maximum(hx, hy), hz)
                        self.thin_added += int(
                            np.count_nonzero(
                                valid[:, e] & (smallest == 2) & (largest == 10)
                            )
                        )
                        # The direction from a unit endpoint back to the oldest site.
                        close_dir = (
                            (xx == 1)
                            + 2 * (yy == -1)
                            + 3 * (yy == 1)
                            + 4 * (zz == -1)
                            + 5 * (zz == 1)
                        )
                        next_axes = (cx > 1).astype(np.uint16) + (cy > 0) + (cz > 0)
                        gs[:, e] = (
                            close_dir
                            + (new_frame.astype(np.uint16) << 3)
                            + (next_axes << 9)
                        )
                    else:
                        gs[:, e] = pack(xx, yy, zz, cx, cy, new_frame)
                self.code[a][lo:hi] |= hit_code
                m = (valid * bits).sum(axis=1, dtype=np.uint8)
                mask[lo:hi] = m
                count = np.cumsum(pop[m], dtype=np.uint32)
                width = int(count[-1])
                require(offset + width <= nxt, "layer exceeds allocation")
                base = count - pop[m] + offset
                self.offset[a].write(lo, base)
                stop = offset + width
                self.code[a + 1][offset:stop] = ranks[valid]
                gnext[offset:stop] = gs[valid]
                if a + 1 <= self.anchor:
                    self.fail[a + 1][offset:stop] = (
                        np.repeat(old_base, pop[m]) + ranks[valid]
                    )
                rows, es = np.nonzero(valid & (directions == 2 * used[:, None]))
                if len(rows):
                    extras.append(base[rows] + pop[m[rows] & (bits[es] - 1)])
                    factors.append((2 * (3 - used[rows])).astype(np.int32))
                offset = stop
            require(offset == nxt, "layer size mismatch")
            if not terminal:
                self.offset[a].write(n, np.array([nxt], np.uint32))
            if extras:
                self.extra.append((np.concatenate(extras), np.concatenate(factors)))
            else:
                self.extra.append(None)
            prev_mask, geom = mask, gnext
            if n > 100000:
                report("generated layer", a, n)

        # Even ages have even displacement parity, so no closing direction.
        for age in range(2, K - 1, 2):
            self.code[age] = FourBitCodes(self.code[age], 0)
        self.code[-1] = FourBitCodes(self.code[-1], 8)
        self.offset[-1] = LastOffsets(self.offset[-1])

    def chunks(self, a):
        if a <= self.anchor:
            for lo in range(0, self.sizes[a], CHUNK):
                hi = min(lo + CHUNK, self.sizes[a])
                yield lo, hi, self.fail[a][lo:hi]
            return
        # Each fixed range at the anchor has consecutive descendants on every level.
        for start in range(0, self.sizes[self.anchor], self.anchor_batch):
            lo, hi = start, min(start + self.anchor_batch, self.sizes[self.anchor])
            f = self.fail[self.anchor][lo:hi]
            for k in range(self.anchor, a):
                b = self.offset[k].span(lo, hi)
                lo, hi = int(b[0]), int(b[-1])
                if hi == lo:
                    break
                f = np.repeat(self.offset[k - 1].get(f), np.diff(b)) + (
                    self.code[k + 1][lo:hi] & 7
                )
            if hi != lo:
                yield lo, hi, f

    def corrections(self, a, lo, hi, f, weights):
        """Tx(s)-Tx(Fs), using only old weights at levels a and a+1."""
        current = weights[a]
        base = self.offset[a - 1].get(f)
        if a + 1 == len(self.sizes):
            hits = self.code[a][lo:hi] >> 3
            return -current[base + (hits - 1)].astype(np.int32)
        corr = np.zeros(hi - lo, np.int32)
        if a % 2:
            hits = self.code[a][lo:hi] >> 3
            hit = hits != 0
            corr[hit] = -current[base[hit] + (hits[hit] - 1)].astype(np.int32)
        child = self.offset[a].span(lo, hi)
        first, stop = int(child[0]), int(child[-1])
        if a + 1 <= self.anchor:
            shorter = self.fail[a + 1][first:stop]
        else:
            shorter = np.repeat(base, np.diff(child)) + (
                self.code[a + 1][first:stop] & 7
            )
        dif = weights[a + 1][first:stop].astype(np.int32) - current[shorter].astype(
            np.int32
        )
        if self.extra[a] is not None:
            ids, fac = self.extra[a]
            left, right = np.searchsorted(ids, [first, stop])
            dif[ids[left:right] - first] *= fac[left:right]
        prefix_sum = np.empty(stop - first + 1, np.int64)
        prefix_sum[0] = 0
        np.cumsum(dif, dtype=np.int64, out=prefix_sum[1:])
        corr += np.diff(prefix_sum[child - first]).astype(np.int32)
        return corr


# A slow oracle. Physical steps, coordinates, symmetry and suffix trimming here
# are independent of the frame table, trie and row-difference implementation.
ORACLE_STEPS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
KNOWN = (6, 30, 150, 726, 3534, 16926, 81390, 387966, 1853886, 8809878)


def canonical(word):
    names = {}
    result = []
    for d in word:
        axis, sign = divmod(d, 2)
        if axis not in names:
            names[axis] = 2 * len(names) + sign
        result.append(names[axis] ^ sign)
    return tuple(result)


def oracle(word, k):
    points = [(0, 0, 0)]
    x = y = z = 0
    for d in word:
        dx, dy, dz = ORACLE_STEPS[d]
        x, y, z = x + dx, y + dy, z + dz
        points.append((x, y, z))
    for direction, (dx, dy, dz) in enumerate(ORACLE_STEPS):
        nx, ny, nz = x + dx, y + dy, z + dz
        if (nx, ny, nz) in points:
            continue
        extended = word + (direction,)
        axis_steps = [
            extended.count(2 * i) + extended.count(2 * i + 1) for i in range(3)
        ]
        for j, (ox, oy, oz) in enumerate(points):
            signature = sorted(
                (
                    axis_steps[0] + abs(nx - ox),
                    axis_steps[1] + abs(ny - oy),
                    axis_steps[2] + abs(nz - oz),
                )
            )
            budget = sum(signature)
            selected = signature[0] <= 2
            if budget <= k - 2 or (budget == k and selected):
                successor = canonical(extended[j:])
                yield direction, successor, j == 0 and successor == extended
                break
            axis_steps[extended[j] // 2] -= 1
        else:
            raise RuntimeError("oracle lost one-step suffix")


def small_audit(k):
    from random import Random

    random = Random(9231)
    current = [()]
    known = {(): random.randrange(2000, 12000)}
    sizes, values, expected = [], [], []
    oracle_worst = None
    oracle_upper = 0
    for age in range(k):
        sizes.append(len(current))
        values.append(np.fromiter((known[w] for w in current), np.uint16, len(current)))
        sums = np.empty(len(current), np.int32)
        children = []
        for i, word in enumerate(current):
            total = tiny_total = 0
            for _, successor, is_child in oracle(word, k):
                if successor not in known:
                    require(
                        is_child, "oracle row has an undiscovered shorter successor"
                    )
                    children.append(successor)
                    known[successor] = random.randrange(2000, 12000)
                total += known[successor]
                tiny_total += 1 + known[successor] % 32
            tiny_weight = 1 + known[word] % 32
            residual = CAP_DEN * tiny_total - CAP_NUM * tiny_weight
            oracle_upper = max(
                oracle_upper,
                (OUTPUT_SCALE * tiny_total + tiny_weight - 1) // tiny_weight,
            )
            oracle_worst = (
                residual if oracle_worst is None else max(oracle_worst, residual)
            )
            sums[i] = total
        expected.append(sums)
        current = children
    require(not current, "oracle produced an extra layer")
    del known
    g = Graph(sizes, anchor=6, anchor_batch=17) if k == 12 else Graph(sizes)

    def product(v):
        output = [np.array([6 * int(v[1][0])], np.int32)]
        for a in range(1, k):
            new = np.empty(sizes[a], np.int32)
            for lo, hi, f in g.chunks(a):
                new[lo:hi] = output[-1][f] + g.corrections(a, lo, hi, f, v)
            output.append(new)
        return output

    y = product(values)
    for actual, target in zip(y, expected):
        require(np.array_equal(actual, target), "small weighted row mismatch")
    tiny = [1 + v % 32 for v in values]
    worst, checked, upper = maximum_row_residual(g, tiny, CAP_NUM, CAP_DEN)
    require(
        worst == oracle_worst and checked == sum(sizes) and upper == oracle_upper,
        "final row evaluator disagrees with oracle",
    )
    ones = [np.ones(n, np.int32) for n in sizes]
    counts = []
    for _ in range(10):
        ones = product(ones)
        counts.append(int(ones[0][0]))
    target = KNOWN if k >= 10 else KNOWN[:9] + (8858118,)
    require(tuple(counts) == target, "walk count mismatch")
    report("audited all rows", k, sum(sizes), "counts", counts)


class TestWeights:
    def __init__(self, a):
        self.salt = 65537 * a

    def __getitem__(self, indices):
        if isinstance(indices, slice):
            indices = np.arange(indices.start, indices.stop, dtype=np.uint64)
        mixed = np.asarray(indices, np.uint64) * 2654435761 + self.salt
        return (1 + mixed % 60000).astype(np.uint16)


def deep_audit(g):
    @lru_cache(maxsize=50000)
    def children(w):
        return tuple(d for d, _, keep in oracle(w, len(g.sizes)) if keep)

    @lru_cache(maxsize=50000)
    def decode(a, i):
        if not a:
            return ()
        directory = g.offset[a - 1]
        block = bisect_right(directory.high, i) - 1
        start = 32 * block
        relative = i - int(directory.high[block])
        stop = min(start + 32, g.sizes[a - 1])
        parent = (
            start
            + bisect_right(
                directory.span(start, stop - 1) - directory.high[block], relative
            )
            - 1
        )
        base = int(directory.get(parent))
        word = decode(a - 1, parent)
        choices = children(word)
        require(
            int(directory.get(parent + 1)) - base == len(choices),
            "deep child count mismatch",
        )
        return word + (choices[i - base],)

    @lru_cache(maxsize=100000)
    def rank(w):
        if not w:
            return 0
        parent = w[:-1]
        return int(g.offset[len(parent)].get(rank(parent))) + children(parent).index(
            w[-1]
        )

    rng = np.random.default_rng(20261207)
    levels = len(g.sizes)
    sampled = [set() for _ in range(levels)]
    needed = [set() for _ in range(levels)]
    for a in range(1, levels):
        n = g.sizes[a]
        ids = {j for j in (0, 1, 31, 32, 8191, 8192, n - 2, n - 1) if 0 <= j < n}
        ids.update(map(int, rng.integers(0, n, 80 if a >= 13 else 8)))
        sampled[a] = ids
        for i in ids:
            word = decode(a, i)
            require(rank(word) == i, "deep index mismatch")
            while word:
                needed[len(word)].add(rank(word))
                word = canonical(word[1:])
    weights = [TestWeights(a) for a in range(levels)]
    prev = {0: 6 * int(weights[1][0])}
    for a in range(1, levels):
        indices = np.array(sorted(needed[a]), np.int64)
        output = {}
        for lo, hi, f in g.chunks(a):
            left, right = np.searchsorted(indices, [lo, hi])
            for number in indices[left:right]:
                i = int(number)
                w = decode(a, i)
                sf = f[i - lo : i - lo + 1]
                require(
                    int(sf[0]) == rank(canonical(w[1:])), "deep suffix link mismatch"
                )
                output[i] = prev[int(sf[0])] + int(
                    g.corrections(a, i, i + 1, sf, weights)[0]
                )
                if i in sampled[a]:
                    expect = sum(
                        int(weights[len(t)][rank(t)])
                        for _, t, _ in oracle(w, len(g.sizes))
                    )
                    require(output[i] == expect, "deep weighted row mismatch")
        require(len(output) == len(indices), "missing deep rows")
        prev = output
    children.cache_clear()
    decode.cache_clear()
    rank.cache_clear()
    report(
        "sampled full graph", sum(map(len, sampled[1:13])), sum(map(len, sampled[13:]))
    )


def closing_weights(g, a, lo, hi, f, weights):
    """Contribution lost by a move onto the oldest vertex."""
    if a % 2 == 0:
        return np.zeros(hi - lo, np.int32)
    rank = g.code[a][lo:hi] >> 3
    if a == len(g.sizes) - 1:
        return weights[a][g.offset[a - 1].get(f) + (rank - 1)].astype(np.int32)
    out = np.zeros(hi - lo, np.int32)
    hit = rank != 0
    out[hit] = weights[a][g.offset[a - 1].get(f[hit]) + (rank[hit] - 1)]
    return out


def warm_start(g, weights, last, rounds):
    """Approximate v(Fs)-v(s) from the leaves up; integrate from the root down."""
    p, q = 47272, 10000
    sizes = g.sizes[: last + 1]
    # Before the leaf update, earlier difference layers become available as scratch.
    # At full depth the allocation for age 17 doubles as its gap layer.
    # Form its gaps in the start of the buffer before overwriting those
    # weights. Later, integrate them without relaxation for this age.
    require(last != 18, "age 17 must be interior or final")
    first = sum(n for j, n in enumerate(sizes[: last - 1]) if j != 17)
    last_parent = max(first, sizes[last])
    if last > 17:
        require(last_parent >= sizes[17], "age 17 scratch overflow")
    buffer = array(last_parent + sizes[last - 1], np.uint16)
    gap = []
    start = 0
    for a, n in enumerate(sizes[:-1]):
        if a == last - 1:
            start = last_parent
        if a == 17:
            gap.append(weights[a])
            continue
        gap.append(buffer[start : start + n])
        start += n

    # Even levels have no closing move. After age 17 is initialized the
    # age-16 estimates have no effect on any later odd-level update.
    # We can park a table of deepest suffix links in the space freed
    # by dropping them. At the end, alpha=10 recovers the last age-16
    # proposal regardless of the prior value.
    cached = 0
    if last >= 17:
        weights[16] = None
        cached = min(last, 18)
        links = array(sizes[cached], np.uint32)
        for lo, hi, f in g.chunks(cached):
            links[lo:hi] = f

    def up_chunks(a):
        if not cached or a < cached:
            yield from g.chunks(a)
            return
        for lo in range(0, sizes[cached], CHUNK):
            hi = min(lo + CHUNK, sizes[cached])
            f = links[lo:hi]
            if a == cached:
                yield lo, hi, f
            else:
                b = g.offset[cached].span(lo, hi)
                first, end = int(b[0]), int(b[-1])
                if first < end:
                    yield (
                        first,
                        end,
                        np.repeat(g.offset[cached - 1].get(f), np.diff(b))
                        + (g.code[a][first:end] & 7),
                    )

    def down_chunks(a):
        # At an even age there is no closing move. Internal gap sums then
        # use only the child directory, so omit the suffix reconstruction.
        if a % 2 == 0 and (a + 1 < last or cached == last):
            for lo in range(0, sizes[a], CHUNK):
                yield lo, min(lo + CHUNK, sizes[a]), None
        else:
            yield from up_chunks(a)

    for it in range(rounds):
        for a in range(last - 1, 0, -1):
            for lo, hi, f in down_chunks(a):
                total = closing_weights(g, a, lo, hi, f, weights)
                b = g.offset[a].span(lo, hi)
                begin, end = int(b[0]), int(b[-1])
                if a + 1 == last:
                    if last == cached:
                        cf = links[begin:end]
                    elif last <= g.anchor:
                        cf = g.fail[last][begin:end]
                    else:
                        cf = np.repeat(g.offset[a - 1].get(f), np.diff(b)) + (
                            g.code[last][begin:end] & 7
                        )
                    contributions = (
                        closing_weights(g, last, begin, end, cf, weights) * q + p // 2
                    ) // p
                else:
                    contributions = gap[a + 1][begin:end].astype(np.int32)
                if g.extra[a] is not None:
                    ids, factors = g.extra[a]
                    left, right = np.searchsorted(ids, [begin, end])
                    contributions[ids[left:right] - begin] *= factors[left:right]
                prefix = np.empty(end - begin + 1, np.int64)
                prefix[0] = 0
                np.cumsum(contributions, dtype=np.int64, out=prefix[1:])
                total += np.diff(prefix[b - begin]).astype(np.int32)
                target = buffer if a == 17 else gap[a]
                target[lo:hi] = np.minimum(
                    65535, (total.astype(np.int64) * q + p // 2) // p
                )
            if a == 17:
                gap[a][:] = buffer[: sizes[a]]
        gap[0][0] = weights[0][0] = 54000
        for a in range(1, last + 1):
            for lo, hi, f in up_chunks(a):
                if a == last:
                    difference = (
                        closing_weights(g, a, lo, hi, f, weights) * q + p // 2
                    ) // p
                else:
                    difference = gap[a][lo:hi].astype(np.int32)
                proposal = np.maximum(1, gap[a - 1][f].astype(np.int32) - difference)
                if (a == 17 and a < last) or (a == 16 and cached):
                    gap[a][lo:hi] = proposal
                    continue
                old = weights[a][lo:hi].astype(np.int32)
                alpha = (6, 10, 7, 12)[it % 4]
                new = np.clip(old + (alpha * (proposal - old) + 5) // 10, 1, 65000)
                if a == last:
                    buffer[lo:hi] = new
                else:
                    gap[a][lo:hi] = proposal
                    weights[a][lo:hi] = new
        weights[last][:] = buffer[: sizes[last]]
    if last == 19:
        require(
            rounds % 4 == 2
            and sizes[16] <= 2 * len(links)
            and sum(sizes[:16]) >= sizes[19],
            "age 16 cache range",
        )
        weights[16] = links.view(np.uint16)[: sizes[16]]
        weights[16][:] = gap[16]
    report("warm start through age", last, "sweeps", rounds)


def smoothing_pass(g, w):
    """One rounded power step. The tables implement exact integer quotient and remainder."""
    p, q = 47266, 10000
    scratch = array(max(g.sizes), np.uint16)
    rem = [array(max(g.sizes[k:-1:2]), np.int8) for k in (0, 1)]
    base = (p * np.arange(65536, dtype=np.int64) // q).astype(np.int32)
    grid = np.arange(6 * 65535 + 1, dtype=np.int64)
    new = (grid * q + p // 2) // p + 1
    error = grid - p * new // q
    require(error.min() >= -128 and error.max() <= 127, "smoothing remainder overflow")
    error = error.astype(np.int8)
    table = new.astype(np.uint32)
    root = 6 * int(w[1][0])
    require(int(table[root]) <= 65535, "root overflow")
    w[0][0] = table[root]
    rem[0][0] = error[root]
    for a in range(1, len(w)):
        for lo, hi, f in g.chunks(a):
            y = base[w[a - 1][f]] + rem[(a - 1) % 2][f] + g.corrections(a, lo, hi, f, w)
            require(y.min() >= 0 and y.max() <= 6 * 65535, "invalid smoothing sum")
            out = table[y]
            require(out.max() <= 65535, "smoothing weight overflow")
            scratch[lo:hi] = out
            if a + 1 < len(w):
                rem[a % 2][lo:hi] = error[y]
        w[a][:] = scratch[: len(w[a])]


class FineLevel:
    """Exact integer weight = table[coarse index] + signed adjustment."""

    def __init__(self, coarse, adjustment, table):
        self.coarse = coarse
        self.adjustment = adjustment
        self.table = table

    def __getitem__(self, idx):
        return self.table[self.coarse[idx]] + self.adjustment[idx]


def exact_powers(g, w, repetitions):
    grid = np.arange(65536, dtype=np.int64)
    table = grid.astype(np.int32)
    scale = 100000
    rest = [array(n, np.int8) for n in g.sizes]
    for part in rest:
        part.fill(0)
    tails = array(max(g.sizes), np.int8)
    for it in range(repetitions):
        old = [FineLevel(co, r, table) for co, r in zip(w, rest)]
        scale = (scale * 472665 + 50000) // 100000
        new_table = (grid * scale // 100000).astype(np.int32)
        root = 6 * int(old[1][0]) + 1
        ix = (root * 100000 + scale // 2) // scale
        require(
            0 <= ix <= 65535 and -128 <= root - int(new_table[ix]) <= 127,
            "root packing overflow",
        )
        rest[0][0] = root - int(new_table[ix])
        w[0][0] = ix
        for a in range(1, len(w)):
            exceptions = []
            for lo, hi, f in g.chunks(a):
                # v_new = T v_old + 1; the additive ones cancel in the row difference.
                value = (
                    new_table[w[a - 1][f]]
                    + rest[a - 1][f]
                    + g.corrections(a, lo, hi, f, old)
                )
                require(value.min() >= 1, "nonpositive refined weight")
                offset = value - new_table[w[a][lo:hi]]
                outside = (offset < -128) | (offset > 127)
                # A bit per position and only the changed 16-bit indices.
                # Commit the index changes after the last old-age read.
                if np.any(outside):
                    bigger = value[outside].astype(np.int64)
                    coarse = (bigger * 100000 + scale // 2) // scale
                    require(coarse.max() <= 65535, "fine coarse index overflow")
                    replacement = bigger - new_table[coarse]
                    require(
                        replacement.min() >= -128 and replacement.max() <= 127,
                        "fine offset overflow",
                    )
                    offset[outside] = replacement
                    exceptions.append(
                        (lo, hi, np.packbits(outside), coarse.astype(np.uint16))
                    )
                tails[lo:hi] = offset
            for lo, hi, mask, coarse in exceptions:
                changed = np.unpackbits(mask, count=hi - lo).view(np.bool_)
                w[a][lo:hi][changed] = coarse
            rest[a][:] = tails[: len(w[a])]
        table = new_table
        report("exact power", it + 1)
    return [FineLevel(co, r, table) for co, r in zip(w, rest)]


class RowRemainders:
    """Store the exact difference from a fixed rational reference slope."""

    def __init__(self, n):
        self.data = array(n, np.int16)

    def put(self, lo, x):
        require(x.min() >= -32768 and x.max() <= 32767, "row remainder overflow")
        self.data[lo : lo + len(x)] = x

    def get(self, idx):
        return self.data[idx].astype(np.int32)


def maximum_row_residual(g, weights, p, q):
    """Return the maximum residual, audited row count and outward-rounded row quotient.

    Consume the list of read-only weight layers. No weight ever changes.
    Each stored remainder is exact. The reference rate only saves RAM.
    """
    current = RowRemainders(1)
    ref_num, ref_den = 472665, 100000
    root_weight = int(weights[0][0])
    root_sum = 6 * int(weights[1][0])
    require(root_weight > 0, "nonpositive start weight")
    worst = q * root_sum - p * root_weight
    upper = (OUTPUT_SCALE * root_sum + root_weight - 1) // root_weight
    root_remainder = root_sum - ref_num * root_weight // ref_den
    current.put(0, np.array([root_remainder], np.int64))
    checked = 1
    for age in range(1, len(weights)):
        # The correction reads ages a and a+1. Only age a-1 is needed
        # to recover a suffix sum from its exact remainder.
        if age >= 2:
            weights[age - 2] = None
        previous = current
        current = RowRemainders(g.sizes[age] if age + 1 < len(weights) else 0)
        stop = 0
        for lo, hi, suffix in g.chunks(age):
            require(lo == stop and hi > lo, "gap or overlap in verifier coverage")
            stop = hi
            suffix_weights = weights[age - 1][suffix].astype(np.int64)
            suffix_sums = (ref_num * suffix_weights) // ref_den + previous.get(suffix)
            row_sums = suffix_sums + g.corrections(age, lo, hi, suffix, weights)
            row_weights = weights[age][lo:hi].astype(np.int64)
            require(
                row_weights.min() > 0 and row_sums.min() >= 0,
                "invalid weight or row sum",
            )
            residual = q * row_sums - p * row_weights
            worst = max(worst, int(residual.max()))
            upper = max(
                upper,
                int(((OUTPUT_SCALE * row_sums + row_weights - 1) // row_weights).max()),
            )
            if age + 1 < len(weights):
                current.put(lo, row_sums - (ref_num * row_weights) // ref_den)
        require(stop == g.sizes[age], "incomplete verification layer")
        checked += stop
    return worst, checked, upper


def audit_polygons():
    # Compare three simple 20-edge loops in different signature classes.
    # Include (2,6,12) and the new (2,8,10), omit (6,6,8). Track the directions
    # directly to avoid relying on the canonical frame used by the trie.
    def accepted(steps):
        points = [(0, 0, 0)]
        history = []
        for direction in steps:
            pos = tuple(a + b for a, b in zip(points[-1], ORACLE_STEPS[direction]))
            if pos in points:
                return False
            history.append(direction)
            points.append(pos)
            while True:
                axes = [sum(d // 2 == i for d in history) for i in range(3)]
                signature = sorted(
                    n + abs(a - b) for n, a, b in zip(axes, points[0], pos)
                )
                if sum(signature) <= 18 or (
                    sum(signature) == 20 and (signature[0] <= 2)
                ):
                    break
                history.pop(0)
                points.pop(0)
        return True

    def box(x, y, z):
        return [0] * x + [2] * y + [4] * z + [1] * x + [3] * y + [5] * z

    omitted = box(4, 3, 3)
    for selected in (box(6, 3, 1), box(5, 4, 1)):
        for j in range(20):
            rotated = selected[j:] + selected[:j]
            require(
                accepted(rotated[:-1]) and not accepted(rotated),
                "selected polygon audit",
            )
    require(accepted(omitted), "unselected polygon audit")


def main():
    audit_polygons()
    for k in (8, 10, 12):
        small_audit(k)
    g = Graph(FULL)
    # Each oriented orbit has 24 physical representatives in a plane and 48
    # when all axes are used. These words have a unique closing 20th step.
    spatial = FULL[-1] - g.planar_terminal
    require(
        (g.planar_terminal, spatial) == (409130, 42729035), "polygon signature census"
    )
    require(g.thin_added == 33_814_570, "new polygon class count")
    report(
        "oriented returns excluded beyond memory 18",
        24 * g.planar_terminal + 48 * spatial,
    )
    report("oriented returns in the (2,8,10) class", 48 * g.thin_added)

    deep_audit(g)
    w = [array(n, np.uint16) for n in FULL[:13]]
    for level in w:
        level.fill(54000)
    previous = 12
    for last, rounds in ((12, 12), (14, 4), (16, 2), (17, 4), (19, 6)):
        for a in range(previous + 1, last + 1):
            w.append(array(FULL[a], np.uint16))
            for lo, hi, f in g.chunks(a):
                values = w[a - 1][f].astype(np.int32)
                closing = (g.code[a][lo:hi] >> 3) != 0
                w[a][lo:hi] = np.maximum(
                    1, values - closing * ((211 * values + 500) // 1000)
                )
        warm_start(g, w, last, rounds)
        previous = last
    for _ in range(2):
        smoothing_pass(g, w)
    witness = exact_powers(g, w, 2)
    del w
    for layer in witness:
        # An int8 adjustment changes a table entry by at most 128. This bound
        # covers every reconstructed weight before any int32 row arithmetic.
        require(
            int(layer.table.min()) >= 0 and int(layer.table.max()) + 128 <= 10_000_000,
            "witness representation exceeds the verified integer range",
        )
        for part in (layer.coarse, layer.adjustment, layer.table):
            part.flags.writeable = False
    # Reconstruct one more level of suffix links on demand, leaving
    # room for the largest adjacent pair of exact remainder layers.
    g.fail.pop()
    g.anchor -= 1
    g.anchor_batch = 2000
    worst, checked, upper = maximum_row_residual(g, witness, CAP_NUM, CAP_DEN)
    require(checked == sum(FULL), "incomplete certificate")
    require(
        worst <= 0 and upper * CAP_DEN <= CAP_NUM * OUTPUT_SCALE, "supersolution failed"
    )
    report(
        "verified rows",
        checked,
        "maximum integer residual",
        worst,
        "upper numerator",
        upper,
    )
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    report(
        "peak RSS bytes",
        rss if sys.platform == "darwin" else 1024 * rss,
        "CPU seconds",
        round(time.process_time(), 2),
    )
    print(json.dumps({"interval": ["3", str(Fraction(upper, OUTPUT_SCALE))]}))


if __name__ == "__main__":
    main()
