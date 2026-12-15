"""A perimeter code and strip bound for fixed square-lattice animals.

SPDX-License-Identifier: Apache-2.0
This version adapts green87945, physics #295757 (38f8e3e).
New here are a second gap-two restriction, monotone iteration after
verification, a two-site exclusion test and a third pass on returns.
The earlier verifier contains the following modifications.

Modified from the upper-bound verifier in Left to Solve Biology #649
(mrcoven94, after TheBeems #400). See README.md for the derivation.
Changes include a FIFO perimeter code with prepaid queries, forced
attachments and excluded leaf sums, a split endpoint factor, larger
clipped sums and later merging of the suffix bounds. No input data.
"""

import json
from fractions import Fraction as F
from math import prod
from collections import Counter
import sys
import resource
import time
import os

if not __debug__:
    raise SystemExit(1)

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"

start_ns = time.monotonic_ns()
import numpy as np


def log(*args):
    print(
        (time.monotonic_ns() - start_ns) // 10**6,
        "ms",
        resource.getrusage(0).ru_maxrss,
        "KiB peak",
        *args,
        file=sys.stderr,
        flush=True,
    )


# Packed geometry adapted from TheBeems (#400) and mrcoven94-2 (#478).
_U = np.uint64
_LOW = _U(0x1111111111111111)
_REJECT = _U(2**64 - 1)
_END = _U(2**64 - 2)
_CHUNK = 131072
_FIRST = np.zeros(67, dtype=np.uint64)
_residues = [pow(16, row, 67) for row in range(16)]
if len(set(_residues)) != 16 or 0 in _residues:
    raise ArithmeticError("ambiguous first-row lookup")
_FIRST[_residues] = np.arange(16, dtype=np.uint64)


def _same(words, label):
    """Mark the low bit of each nibble with the given label."""
    difference = words ^ (_LOW * label)
    pairs = difference | (difference >> _U(1))
    return _LOW & ~(pairs | (pairs >> _U(2)))


def _forget(rest, label, continued=False):
    """Repair the label after deleting frontier sites, or record closure."""
    matches = _same(rest, label)
    first = np.maximum(_U(1), _FIRST[(matches & (_U(0) - matches)) % _U(67)])
    relabeled = rest ^ (matches * (label ^ first))
    closed = np.where((rest != 0) | continued, _REJECT, _END)
    return np.where(label == 0, rest, np.where(matches == 0, closed, relabeled))


def _cell(words, row, occupied):
    shift = _U(4 * row)
    field = _U(15) << shift
    left = (words >> shift) & _U(15)
    if not occupied:
        return _forget(words & ~field, left)
    below = (words >> _U(4 * (row - 1))) & _U(15)
    small = np.minimum(left, below)
    large = np.maximum(left, below)
    merged = words ^ (_same(words, large) * (large ^ small))
    joined = np.where(small != 0, merged, words)
    label = np.where(small != 0, small, np.where(large != 0, large, _U(row)))
    return (joined & ~field) | (label << shift)


def _update(words, width, layer, choice):
    if layer == 0:
        pair = _U((choice & 1) | ((choice & 2) << 3))
        old_pair = words & _U(255)
        removed = (old_pair != 0) & ((old_pair & pair) == 0)
        result = _forget(words & ~_U(255), removed.astype(np.uint64), pair != 0)
        return np.where(result < _END, result | pair, result)
    if layer < width - 3:
        return _cell(words, layer + 1, choice != 0)

    middle = _cell(words, width - 2, (choice & 2) != 0)
    result = _cell(middle, width - 1, (choice & 1) != 0)
    result[middle == _REJECT] = _REJECT
    result[middle == _END] = _REJECT if choice & 1 else _END
    if choice == 0:
        result[words == 0] = _REJECT
    return result


def _partitions(run_count):
    """Enumerate noncrossing partitions as indices of first runs."""

    def visit(prefix, exposed):
        if len(prefix) == run_count:
            yield prefix
            return
        fresh = len(prefix)
        yield from visit(prefix + (fresh,), exposed + (fresh,))
        for i, first_run in enumerate(exposed):
            yield from visit(prefix + (first_run,), exposed[: i + 1])

    return np.array(list(visit((), ())), dtype=np.intp)


def _initial(width):
    # Consecutive occupied sites form a run. At the column boundary, all
    # runs in one component constitute one block of a noncrossing partition.
    groups = [[] for _ in range((width + 1) // 2 + 1)]
    for occupancy in range(1, 1 << width):
        starts = []
        fields = []
        while occupancy:
            row = (occupancy & -occupancy).bit_length() - 1
            tail = occupancy >> row
            length = ((tail + 1) & ~tail).bit_length() - 1
            starts.append(max(1, row))
            fields.append(((1 << (4 * length)) - 1) // 15 << (4 * row))
            occupancy ^= ((1 << length) - 1) << row
        groups[len(starts)].append((starts, fields))

    sections = [np.zeros(1, dtype=np.uint64)]
    for run_count, group in enumerate(groups[1:], 1):
        packed = np.asarray(group, dtype=np.uint64)
        starts, fields = packed[:, 0], packed[:, 1]
        blocks = _partitions(run_count)
        words = np.zeros((len(group), len(blocks)), dtype=np.uint64)
        for run in range(run_count):
            words |= starts[:, blocks[:, run]] * fields[:, run, None]
        sections.append(words.ravel())
    initial = np.concatenate(sections)
    initial.sort()
    return initial


def _image_set(images):
    words = images.flatten()
    words.sort()
    words = words[: np.searchsorted(words, _END)]
    distinct = np.ones(len(words), dtype=np.bool_)
    distinct[1:] = words[1:] != words[:-1]
    return words[distinct]


def _indices(images, new):
    indices = np.full(len(images), -2, dtype=np.int32)
    for start in range(0, len(images), _CHUNK):
        words = images[start : start + _CHUNK]
        active = words < _END
        keys = words[active]
        targets = np.searchsorted(new, keys)
        if np.any(targets >= len(new)) or np.any(new[targets] != keys):
            raise ValueError(f"unlisted frontier in source chunk starting at {start}")
        chunk = indices[start : start + _CHUNK]
        chunk[active] = targets
        chunk[words == _END] = -1
    return indices


def geometry(W):
    """Yield (old, new, arcs) at each layer in one width-W cycle.

    The word arrays are sorted uint64. For each occupancy option, its int32
    array gives the destination index at each source, or -1 / -2 for
    termination / rejection. On either seam pair the option is s + 2*p.
    """
    if not 4 <= W <= 16:
        raise ValueError("the packed strip width must be between 4 and 16")
    initial = old = _initial(W)
    for layer in range(W - 2):
        pair = layer in (0, W - 3)
        images = np.empty((4 if pair else 2, len(old)), dtype=np.uint64)
        for choice, image in enumerate(images):
            for start in range(0, len(old), _CHUNK):
                stop = start + _CHUNK
                image[start:stop] = _update(old[start:stop], W, layer, choice)
        new = initial if layer == W - 3 else _image_set(images)
        if len(new) > np.iinfo(np.int32).max:
            raise OverflowError("frontier count exceeds signed index range")
        arcs = [_indices(image, new) for image in images]
        del images, image
        yield old, new, arcs
        old = new


W = 16
D = W - 1


# The baseline arrays use units of 10^-7. Further factors are exact fractions.
def units(*values):
    return [F(k, 10**7) for k in values]


a, g, e, b = units(13000243, 3491063, 4111809, 2911540)
pr = units(10000000, 7720000, 7820000, 8860000, 9509493, 8554179, 7790000, 4740000, 7930000)
# Rebalance the two gap-two prices without changing their product.
pr[8] *= F(7820, 7833)
pr[2] = F(7833, 10000)
pr.append(F(58, 100))
c9 = pr[9] / pr[2]
discount = F(9296457, 10**7)
t = F(782, 1000)
zhalf = units(2672568, 2427533, 2374036, 2345332, 2329495, 2320700, 2319210)
hhalf = units(8930000, 9690000, 10040000, 10220000, 10310000, 10360000, 10380000)
vhalf = units(9490000, 10050000, 10360000, 10520000, 10610000, 10650000, 10670000)
z = [F(1), *zhalf, *reversed(zhalf)]
h = [F(1), *hhalf, *reversed(hhalf)]
v = [F(1), t, *vhalf, *reversed(vhalf[:-1]), t]
c1, c2 = pr[7] / pr[1], pr[7] / pr[2]


def allows(i, u):
    if i >= 6:
        return u not in (1, 2)
    if i in (1, 2):
        return u == 0 or (u > 2 and not (i & (u - 2)))
    return i == 0 or u not in (1, 2) or not ((i - 2) & u)


def partitions(n, prefix=(), exposed=()):
    if len(prefix) == n:
        yield prefix
        return
    fresh = len(prefix)
    yield from partitions(n, prefix + (fresh,), exposed + (fresh,))
    for i, r in enumerate(exposed):
        yield from partitions(n, prefix + (r,), exposed[: i + 1])


def initial(width):
    yield 0
    for mask in range(1, 1 << width):
        runs = []
        while mask:
            r = (mask & -mask).bit_length() - 1
            m = mask >> r
            size = ((m + 1) & ~m).bit_length() - 1
            runs.append((max(1, r), ((16**size - 1) // 15) << (4 * r)))
            mask ^= (2**size - 1) << r
        for part in partitions(len(runs)):
            yield sum(runs[k][0] * field for k, (_, field) in zip(part, runs))


def groups(words, j):
    assert len(words) < 2**26

    def occ(r):
        return ((words >> (4 * r) & 15) != 0).astype(np.int8)

    status = 2 * occ(0) + occ(D)
    if j == 0:
        sub = occ(1)
    elif j == D - 2:
        sub = 2 * occ(D - 2) + occ(D - 1)
    else:
        sub = 2 * occ(j) + occ(j + 1)
    key = 4 * status + sub
    order = key.argsort(kind="stable").astype(np.int32)
    edges = np.r_[0, np.bincount(key, minlength=16).cumsum()]
    rank = np.empty(len(words), np.int32)
    sizes = []
    for k in range(4):
        n = int(edges[4 * k + 4] - edges[4 * k])
        rank[order[edges[4 * k] : edges[4 * k + 4]]] = np.arange(n, dtype=np.int32)
        sizes.append(n)
    assert rank[0] == 0 and words[0] == 0 and len(words) < 2**26
    return sizes, rank, order, edges, status


def flags(occupied):
    return (3, 4) if occupied else (0, 1, 2)


def sizes_of(counts):
    return {(u, w): n for s, n in enumerate(counts) for u in flags(s // 2) for w in flags(s % 2)}


def graph():
    layers = []
    src = initial = None
    for j, (old, new, arcs) in enumerate(geometry(W)):
        if not j:
            initial = src = groups(old, 0)
        dst = initial if j == D - 2 else groups(new, j + 1)
        n, _, order, edges, _ = src
        m, rank, _, _, status = dst
        pieces = []
        for s in range(4):
            for r in range(4):
                i = 4 * s + r
                if edges[i] == edges[i + 1]:
                    continue
                offset = edges[4 * s]
                sl = slice(int(edges[i] - offset), int(edges[i + 1] - offset))
                ix = order[edges[i] : edges[i + 1]]
                for o, arc in enumerate(arcs):
                    dest = 2 * (o % 2) + s % 2 if not j else s // 2 * 2 + o % 2 if j == D - 2 else s
                    raw = arc[ix]
                    assert np.all((raw < 0) | (status[raw] == dest))
                    links = rank[raw]
                    links[raw < 0] = m[dest] - 1 - raw[raw < 0]
                    assert links.min() >= 0 and links.max() <= m[dest] + 1
                    pieces.append((s, r, sl, o, links))
        layers.append((j, sizes_of(n), sizes_of(m), pieces))
        src = dst
    log("graph", [sum(p[1].values()) for p in layers])
    return layers


def common(o, r):
    return z[o // 2] * (h[1] if (o // 2 and r % 2) else 1) * (t if o == 3 else 1)


def ordinary(old, o, r):
    # 3 contributes only to a singleton. 4 admits every length.
    # The two paths share an occupied geometry but have different prices.
    if not o % 2:
        mask = r % 2 + 2 * (o // 2)
        yield ((0, pr[mask + 2] ** 2 if mask else 1) if old == 2 else ((0, 2, 0, 1, 1)[old], 1))
    elif old == 4:
        yield 4, e
    elif old < 3:
        fee = a * (pr[old] * pr[4 + 2 * old] if old else 1)
        yield 3, fee * ((discount**2 if old else 1) - g / e)
        yield 4, fee * g / e


def weights(j, r, o, u, w):
    if j == 0:
        for k, f in ordinary(u, o, r):
            yield (k, w), common(o, r) * f
    elif j == D - 2:
        for k, f in ordinary(w, o, r):
            yield (u, k), common(o, r) * (v[D - 1] if o // 2 and r // 2 else 1) * f
    else:
        yield (
            (u, w),
            z[j + 1] * (h[j + 1] if r % 2 else 1) * (v[j + 1] if r // 2 else 1) if o else F(1),
        )


BITS = 24
ONE = 1 << BITS


def ceilrat(r):
    return -(-r.numerator // r.denominator)


def coef(r):
    assert isinstance(r, F) and 0 <= r <= 2
    return ceilrat(ONE * r)


def times(x, k, temporary=False):
    assert 0 <= k <= 2 * ONE
    if k == ONE:
        return x
    if int(x.max(initial=0)) * k < 2**64 - ONE:
        # The unsigned product including the ceiling offset fits.
        val = x.view(np.uint64)
        if temporary:
            val *= k
        else:
            val = val * k
        val += ONE - 1
        val >>= BITS
        return val.view(np.int64)
    return (x >> BITS) * k + (((x & (ONE - 1)) * k + (ONE - 1)) >> BITS)


def prepare(layer, only=None):
    j, n, m, pieces = layer
    entries = []
    for s, r, sl, o, links in pieces:
        for u in flags(s // 2):
            if only is not None and u != only:
                continue
            for w in flags(s % 2):
                for key, price in weights(j, r, o, u, w):
                    entries.append(((u, w), sl, key, links, coef(price)))
    if only is not None:
        n = {k: i for k, i in n.items() if k[0] == only}
        m = {k: i for k, i in m.items() if k[0] == only}
    return n, m, entries


def blank(n):
    return {k: np.zeros(size + 2, np.int64) for k, size in n.items()}


def safe(x, forward=False):
    assert all(len(a) < 2**27 for a in x.values())
    assert all(a.dtype == np.int64 for a in x.values())
    mx = max(int(a.view(np.uint64).max()) for a in x.values())
    assert mx < 2**58
    if forward:
        scale_sum = sum(len(a) + int((a >> 24).sum()) for a in x.values())
        assert scale_sum < 2**35
        return scale_sum << 24
    return mx


def apply(op, x, forward, unit, consume=False, budget=None):
    n, m, entries = op
    assert unit in (FUNIT, GUNIT)
    if budget is None:
        safe(x if forward else {k: x[k] for k in {e[2] for e in entries}}, forward)
    else:
        # Propagate a bound on total mass (forward) or a single entry (backward).
        cap = 2**59 if forward else 2**58
        if not budget or budget[0] >= cap:
            budget[:] = [safe(x, forward)]
        # For each source history the rank ranges are identical or disjoint.
        by_source = Counter()
        for key, sl, dest, links, k in entries:
            by_source[key, sl.start, sl.stop] += k
        bound = max(by_source.values())
        assert budget[0] < cap
        # Up to six ceil offsets per source, including pair starts.
        if forward:
            budget[0] = (budget[0] * bound // ONE) + 6 * sum(map(len, x.values()))
        else:
            budget[0] = (max(unit, budget[0]) * bound // ONE) + 6
        assert budget[0] < 2**63
    if not forward:
        for a0 in x.values():
            a0[-2:] = (unit, 0)
    y = {} if consume else blank(m if forward else n)
    if consume:
        assert not forward
        remaining = Counter(entry[2] for entry in entries)
    for key, sl, dest, links, k in entries:
        assert 0 <= k <= 2 * ONE
        if forward:
            val = x[key][sl]
            if k != ONE:
                val = times(val, k)
            np.add.at(y[dest], links, val)
        else:
            val = np.take(x[dest], links, mode="clip")
            if k != ONE:
                val = times(val, k, temporary=True)
            if consume:
                if key not in y:
                    y[key] = np.zeros(n[key] + 2, np.int64)
                remaining[dest] -= 1
                if not remaining[dest]:
                    del x[dest]
            y[key][sl] += val
    if consume:
        assert y.keys() == n.keys()
    for a0 in y.values():
        a0[-2:] = 0
    return y


FUNIT = 1 << 45
GUNIT = 1 << 34


def dominate(path, forward, iterations=19):
    unit = FUNIT if forward else GUNIT
    route = path if forward else [path[0]] + path[:0:-1]
    sizes = route[0][0 if forward else 1]
    x = blank(sizes)
    coefs = (
        [-1146729380, 5308589430, -8069121339, 4007261289]
        if forward
        else [-1136621226, 5256899037, -7992978774, 3972700963]
    )
    acc = blank(sizes)
    for step in range(iterations):
        budget = []
        for op in route:
            x = apply(op, x, forward, unit, consume=not forward, budget=budget)
        for key, arr in x.items():
            assert 0 <= arr.min() and arr.max() < 2**51
            arr[:-2] += (arr[:-2] * 7 + 199999) // 200000 + (10556 if forward else 688)
        if forward:
            x[0, 0][0] += unit
        if step >= iterations - 4:
            for key in sizes:
                # Floor the signed product divided by 10**8 without forming it.
                k = coefs[step - iterations + 4]
                assert abs(k) < 81 * 10**8 and x[key].max() < 2**52
                acc[key] += (x[key] // 100000000) * k + (x[key] % 100000000) * k // 100000000
        if step % 5 == 4:
            log("iterate", forward, step + 1)
    del x, arr
    guess = acc
    safe(guess, forward)
    y = guess
    for op in route:
        y = apply(op, y, forward, unit, consume=not forward and y is not guess)
    if forward:
        y[0, 0][0] += unit
    slack = min(int((guess[k][:-2] - y[k][:-2]).min()) for k in sizes)
    log("checked", forward, slack, max(int(arr.max()) for arr in guess.values()))
    assert slack >= 0
    # Iterate the verified affine upper map without the proposal's
    # perturbations. Monotonicity preserves the supersolution property.
    del guess, acc
    for _ in range(6):
        budget = []
        for op in route:
            y = apply(op, y, forward, unit, consume=not forward, budget=budget)
        if forward:
            y[0, 0][0] += unit
    safe(y, forward)
    log("polished", forward, max(int(arr.max()) for arr in y.values()))
    return y


def restrict(n, u):
    return {key: m for key, m in n.items() if key[0] == u}


def bottom(layer, kind, i=0, j=0):
    # i is the gap history before a start, or the number of vacancies
    # already processed after the mark. j is the test on this end.
    _, n, m, pieces = layer
    entries = []
    if kind == "start":
        m = restrict(m, 3)
    if kind == "more":
        n, m = restrict(n, 3), restrict(m, 3)
    if kind == "end":
        n = restrict(n, i or 3)
    for s, r, sl, o, links in pieces:
        for u in flags(s // 2):
            if kind == "start":
                if u != i or not o % 2:
                    continue
                if j in (7, 9) and o // 2:
                    continue
                adjustment = c2 if j == 3 else 1
                moves = [(3, pr[i] * adjustment)]
            if kind == "more":
                if u != 3 or not o % 2:
                    continue
                moves = [(3, b / e)]
            if kind == "end":
                if u != (i or 3):
                    continue
                if o % 2:
                    if not i or not allows(j, i):
                        continue
                    moves = [
                        (3, a * (pr[7] if j == 3 else pr[i]) * (discount**2 - g / e)),
                        (4, a * (pr[7] if j == 3 else pr[i]) * g / e),
                    ]
                else:
                    mask = r + 2 * (o // 2)
                    if i == 2 and not allows(j, 2 + mask if mask else 0):
                        continue
                    if ((j == 7 and i < 2) or (j == 9 and i != 1)) and o // 2:
                        continue
                    factor = (
                        (c1 if o // 2 or r else 1) * (t if o // 2 else 1)
                        if j == 6 and i == 1
                        else t * (1 if r else c9)
                        if j == 8 and i == 2 and o // 2
                        else c2
                        if j == 8 and i == 1 and o // 2
                        else 1
                    )
                    moves = [((i + 1) % 3, factor)]
            for w in flags(s % 2):
                for d0, f in moves:
                    entries.append(((u, w), sl, (d0, w), links, coef(f * common(o, r))))
    return n, m, entries


def compact(x):
    return np.concatenate([x[k][:-2] for k in sorted(x)])


def starts(layer, path, x):
    def start(y, i=0, j=0):
        return compact(apply(bottom(layer, "start", i, j), y, True, FUNIT))

    wide, one, two = (start(x, i) for i in range(3))
    ans = np.empty((10, len(wide)), np.uint32)
    extra = [{} for _ in range((len(wide) + BLOCK - 1) // BLOCK)]

    def save(i, values):
        assert values.min() >= 0 and values.max() < 2**48
        ans[i] = values & (2**32 - 1)
        for b0, block in enumerate(extra):
            a0 = values[b0 * BLOCK : (b0 + 1) * BLOCK]
            idx = np.flatnonzero(a0 >= 2**32)
            if idx.size:
                block[i] = idx, a0[idx]

    save(0, wide + one + two)
    save(3, wide + start(x, 2, 3))
    save(4, wide + one)
    save(5, wide)

    del wide, one, two
    _, n, m, pieces = layer

    def vac(y, bits, rebate=None):
        # One column with a seam vacancy. Optionally discount an adjacent one.
        filtered = [p for p in pieces if p[3] in bits]
        n0, m0, ops = prepare((0, n, m, filtered))
        if rebate:
            ops = []
            for piece in filtered:
                if rebate == "edge":
                    factor = t if piece[3] == 2 else 1
                elif rebate == "either":
                    factor = c1 if piece[1] or piece[3] else 1
                else:
                    assert rebate == "second"
                    factor = c2 if piece[3] == 2 else (c9 if piece[1] else 1)
                for key, sl, dst, links, k in prepare((0, n, m, [piece]))[2]:
                    ops.append((key, sl, dst, links, ceilrat(k * factor)))
        for n1, m1, moves in [(n0, m0, ops), *path[1:]]:
            # A history without an incoming move has exactly zero mass.
            live = [move for move in moves if move[0] in y]
            targets = {move[2]: m1[move[2]] for move in live}
            y = apply((n1, targets, live), y, True, FUNIT)
        y[0, 0][0] += FUNIT
        return y

    both = (0, 2)
    tmp = vac(x, both)
    save(6, start(vac(vac(tmp, both, "edge"), both, "either")))
    tmp = vac(x, (0,))
    save(1, start(vac(tmp, both)))
    save(7, start(vac(tmp, (0,)), 0, 7))
    # No seam occupation four steps back.
    del tmp
    x = {k: y for k, y in x.items() if k[0] < 3}
    tmp = vac(x, (0,))
    tmp = vac(tmp, both)
    save(2, start(vac(tmp, both)))
    save(9, start(vac(tmp, (0,)), 0, 9))
    del tmp
    tmp = vac(x, both, "edge")
    save(8, start(vac(vac(tmp, both, "second"), both)))
    log("starts", ans.shape)
    return ans, extra


def ending(layers, rev, right, j):
    layer = layers[0]
    x = right
    if j in (2, 8, 9):
        _, n, m, pieces = layer
        filtered = [p for p in pieces if not p[0] // 2 and not p[3] % 2]
        y = apply(prepare((0, n, m, filtered)), right, False, GUNIT)
        y = {k: v0 for k, v0 in y.items() if k[0] == 0}
        for op in rev[0]:
            y = apply(op, y, False, GUNIT)
        x = {**right, **y}
    for i in (2, 1, 0):
        x = apply(bottom(layer, "end", i, j), x, False, GUNIT)
        for op in rev[i or 3]:
            x = apply(op, x, False, GUNIT)
        x = {**right, **x}
    y = {k: a0 for k, a0 in x.items() if k[0] == 3}
    if j in (7, 9):
        # Layer 1 has row one as its lower neighbour.
        for s, r, sl, o, _ in layers[1][3]:
            if s // 2 and r // 2:
                for w in flags(s % 2):
                    y[3, w][sl] = 0
    return y


BLOCK = 16384


def dots(packed, x):
    A, extra = packed
    y = compact(x)
    assert y.min() >= 0 and y.max() < 2**59 and y.size < 2**23
    assert A.shape == (10, len(y))
    sums = [0] * len(A)
    # Pair each 32-bit start digit with a 16-bit suffix digit.
    # The sparse high digits of starts contribute separate dot products.
    shifts = (0, 16, 32) if y.max() < 2**48 else (0, 16, 32, 48)
    for offset in range(0, len(y), BLOCK):
        sl = slice(offset, offset + BLOCK)
        data = A[:, sl].astype(np.int64)
        high = [(i, idx, values >> 32) for i, (idx, values) in extra[offset // BLOCK].items()]
        for shift in shifts:
            digit = (y[sl] >> shift) & 65535
            for r, total in enumerate(data @ digit):
                sums[r] += int(total) << shift
            for r, idx, val in high:
                sums[r] += int(val @ digit[idx]) << (shift + 32)
    return sums


def compute(layers):
    path = [prepare(layer) for layer in layers]
    A = starts(layers[0], path, dominate(path, True))
    right = dominate(path, False)
    rev = {u: [prepare(layer, u) for layer in layers[:0:-1]] for u in (0, 1, 2, 3)}
    more = [bottom(layers[0], "more")] + rev[3]
    records = []
    envelope = None
    for j in range(10):
        x = ending(layers, rev, right, j)
        row = []
        for length in range(1, 9):
            row.append(dots(A, x))
            budget = []
            for op in more:
                x = apply(op, x, False, GUNIT, budget=budget)
        safe(x)
        if envelope is None:
            envelope = x
        else:
            scale = 2 if j == 7 else 1
            price = coef(1 / (scale * pr[j]))
            for k in x:
                candidate = times(x[k], price) * scale
                np.maximum(envelope[k], candidate, out=envelope[k])
        records.append(row)
        log("marked", j)
    x = envelope
    for length in range(9, 32):
        totals = dots(A, x)
        for j, row in enumerate(records):
            row.append([pr[j] * q for q in totals])
        y = x
        budget = []
        for op in more:
            y = apply(op, y, False, GUNIT, budget=budget)
        if all((y[k][:-2] <= x[k][:-2]).all() for k in x):
            log("tail", length)
            return records
        x = y
    raise ArithmeticError("no tail")


def exact_dot(x, y):
    """Nonnegative scalar product using three base-2**21 digits per input."""
    assert x.shape == y.shape and x.ndim == 1 and len(x) < 2**20
    assert x.dtype == y.dtype == np.int64 and x.min() >= 0 and y.min() >= 0
    mask = (1 << 21) - 1
    xs = [(x >> k) & mask for k in (0, 21, 42)]
    ys = [(y >> k) & mask for k in (0, 21, 42)]
    return sum(int(u @ v) << (21 * (i + j)) for i, u in enumerate(xs) for j, v in enumerate(ys))


# Quantify the loss in the directional AM-GM step on a finite subfamily.
def reflection_gain(H, span, rebate, raw, singleton, revised=None):
    scale = 1 << 36
    layers = []
    for j, (old, new, arcs) in enumerate(geometry(H)):
        if j == 0:
            first = old
        rows = [0, 1] if j == 0 else [H - 2, H - 1] if j == H - 3 else [j + 1]
        parts = []
        for o, arc in enumerate(arcs):
            factor = np.full(len(old), ONE, np.int64)
            below = ((old >> (4 * max(0, rows[0] - 1))) & 15 != 0) if j else False
            for r0 in rows:
                bit = o & (2 if r0 in (1, H - 2) else 1)
                if bit and r0:
                    factor = factor * int(ONE * z[r0]) >> BITS
                    left0 = ((old >> (4 * r0)) & 15) != 0
                    factor[left0] = factor[left0] * int(ONE * h[r0]) >> BITS
                    if isinstance(below, np.ndarray):
                        factor[below] = factor[below] * int(ONE * v[r0]) >> BITS
                    elif below:
                        factor = factor * int(ONE * v[r0]) >> BITS
                below = bit
            assert 0 <= factor.min() and factor.max() <= ONE
            parts.append((o, arc, factor))
        layers.append((len(old), len(new), parts))

    def step(vec, seam, bit=None, forward=False, finish=False):
        for j in range(H - 2) if forward else reversed(range(H - 2)):
            n, m, links = layers[j]
            out = np.zeros((m if forward else n) + 2, np.int64)
            assert 0 <= vec.min() and vec.max() < 2**47
            if forward:
                assert len(vec) < 2**21 and int((vec >> 16).sum()) + len(vec) < 2**44
            else:
                vec[-2:] = 0, scale if finish else 0
            for o, arc, k in links:
                if j == 0 and (o % 2 != seam or (bit is not None and o // 2 != bit)):
                    continue
                x = vec[:-2] if forward else vec[arc]
                y = (x >> BITS) * k + (((x & (ONE - 1)) * k) >> BITS)
                if forward:
                    np.add.at(out, arc, y)
                else:
                    out[:-2] += y
            out[-2:] = 0
            vec = out
        return vec

    right = np.zeros(len(first) + 2, np.int64)
    left = right.copy()
    left[0] = scale
    for _ in range(span):
        right = step(right, 0, finish=True)
        left = step(left, 0, forward=True)
        left[0] += scale
    zero = np.zeros_like(left)

    def add(x, y, f=1):
        k = int(ONE * f)
        assert 0 <= k <= 2 * ONE and 0 <= x.min() and x.max() < 2**52
        assert 0 <= y.min() and y.max() < 2**52
        return x + (y >> BITS) * k + (((y & (ONE - 1)) * k) >> BITS)

    def vacant(j, r0):
        return (
            (j == 10 and r0 <= 2)
            or (j == 11 and r0 == 3)
            or (j == 1 and r0 == 2)
            or (j == 2 and r0 == 3)
            or (j == 7 and r0 <= 2)
        )

    def fee(j, r0):
        # Auxiliary 10 has both bits vacant. Auxiliary 11 has bit three vacant.
        # The split for 6 is exact. The split for 8 undercounts the saving.
        if j == 6 and r0 == 2 or j == 8 and r0 == 3:
            return t
        if j in (8, 11) and r0 == 2:
            return c2
        return 1

    def gap_step(x, j, r0, forward=False, bit=None):
        f = fee(j, r0)
        if vacant(j, r0):
            return zero if bit else step(x, 0, 0, forward)
        if f == 1 or bit == 0:
            return step(x, 0, bit, forward)
        return add(zero if bit else step(x, 0, 0, forward), step(x, 0, 1, forward), f)

    # The previous piece meets a singleton seam run from its interior.
    # In a returning piece at distance d = k+1, detect illegal leaf
    # pieces that use either horizontal neighbour of that interior
    # site or its neighbour in row two. The code k already excludes
    # the site itself. Blank seam outside the mark permits every wide
    # code 0,3,4,5 on the opposite end.
    # For a longer supplying run, even without a known attachment
    # either the near endpoint is supported, or a third interior
    # position is unavailable. Use the lesser of these deductions.
    banned = {}
    if not revised:
        for k, wide_mark in ((1, False), (2, False), (1, True), (2, True)):
            clean, hit = left, zero
            for r in range(k + 2 + int(wide_mark), 0, -1):
                middle = r == k + 1
                clean = step(clean, 0, 0 if middle else None, True)
                clean[0] += scale
                hit = step(hit, 0, 0 if middle else None, True)
                if r >= k + 2 or (r >= k and not wide_mark):
                    mask = (first & (3840 if middle else 240)) != 0
                    assert clean.max() < 2**52 and hit.max() < 2**52
                    hit[:-2][mask] += clean[:-2][mask]
                    clean[:-2][mask] = 0
            for m in range(1, 9):
                hit = step(hit, 1, forward=True)
                banned[m, k, wide_mark] = F(
                    exact_dot(hit[:-2], right[:-2]),
                    scale**2,
                )

    marks = {}
    for i in (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11):
        x = left
        for r0 in (3, 2, 1):
            x = gap_step(x, i, r0, True)
            x[0] += scale
        for l in range(1, 9):
            x = step(x, 1, 0 if i == 7 and l == 1 else None, True)
            marks[l, i] = x

    def price(mask):
        return pr[2 + mask] if mask else F(1)

    # The inward code of a short-side child may be 7 instead of 2.
    short = {k: zero for k in (1, 2, 7)}
    wide = [[zero] * 4 for _ in range(4)]
    blocked = zero
    long = {k: zero for k in (1, 2)}
    # Incoming information at a return across an actual short gap.
    # Shorter uses a supported singleton. Longer uses a second
    # visited site. Dual uses both for one side of a pair.
    single = dict(long)
    dual = dict(long)
    # Extra savings under a known outward adjacent bit or a longer neighbour.
    trigger = zero
    impossible = [zero] * 4
    for side in range(8 if revised else 4):
        mask = side % 4
        adjacent = side // 4 if revised else None
        x = step(right, 0, mask // 2, finish=True)
        x = step(x, 0, mask % 2, finish=not mask)
        x = step(x, 0, adjacent, finish=not mask)
        out = price(mask)
        j0 = 2 + mask if mask else 0
        for m in range(1, 9):
            x = step(x, 1)
            fee0 = a if m == 1 else a * g * e ** (m - 2)
            for k in (1, 2, 7):
                u = discount * out if m == 1 else out
                rem = 1 - (revised[m, k, j0, adjacent, 0] if revised else rebate[m, k, j0])
                loss = (1 - u) ** 2 / 2 + u * (1 - rem)
                if revised and k != 7:
                    rem1 = 1 - revised[m, k, j0, adjacent, 2]
                    single[k] = add(single[k], x, fee0 * ((1 - u) ** 2 / 2 + u * (1 - rem1)))
                    dual[k] = add(
                        dual[k],
                        x,
                        fee0 * ((1 - u) ** 2 / 2 + u * revised[m, k, j0, adjacent, 3]),
                    )
                    rem2 = 1 - revised[m, k, j0, adjacent, 1]
                    long[k] = add(long[k], x, fee0 * ((1 - u) ** 2 / 2 + u * (1 - rem2)))
                short[k] = add(short[k], x, fee0 * loss)
                if k == 1:
                    # Compute a lower bound on the extra loss if the
                    # adjacent bit will force code 7. For an unknown mark
                    # use the smallest price among the three support cases.
                    if revised:
                        least = min(1 - revised[m, k, j0, adjacent, r] for r in (1, 2, 3))
                        alternate = 1 - revised[m, 7, j0, adjacent, 0]
                    else:
                        least, alternate = rem, 1 - rebate[m, 7, j0]
                    saved = max(0, least - c1 * alternate)
                    trigger = add(trigger, x, fee0 * pr[1] * u * saved)
                    cap = singleton / (pr[1] * fee0) if m == 1 else F(0)
                    blocked = add(blocked, x, fee0 * max(loss, (1 + u * u) / 2 - cap))
            for inward in range(4):
                i0 = 2 + inward if inward else 0
                u = price(inward)
                base = (
                    u
                    * out
                    * (1 - (revised[m, i0, j0, adjacent, 0] if revised else rebate[m, i0, j0]))
                )
                for code in range(4):
                    pay = base
                    if code in (1, 2):
                        pay = min(
                            pay,
                            pr[code] * out * (discount if m == 1 else 1) * raw[m, code, j0],
                        )
                    if code == 3 and m == 1:
                        pay = min(pay, singleton / fee0)
                    if code == 1:
                        impossible[inward] = add(impossible[inward], x, fee0 * pay)
                    loss = (u * u + out * out) / 2 - pay
                    assert loss >= 0
                    wide[code][inward] = add(wide[code][inward], x, fee0 * loss)

    # d >= 7 has disjoint observation windows.
    merged = zero
    for mask, x in enumerate(wide[0]):
        x = step(step(step(x, 0), 0, mask % 2), 0, mask // 2)
        merged = add(merged, x)
    far = zero
    for _ in range(span):
        far = add(merged, step(far, 0))

    gain = {}
    for j in (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11):
        total = zero
        longer = zero
        shorter = zero
        supported = zero
        extra = zero
        for d in range(2, 8):
            special = other = third = optional = None
            if d <= 3:
                if not allows(j, d - 1):
                    continue
                k = 7 if j == 3 else d - 1
                x = add(zero, blocked if j == 4 and d == 2 else short[k], pr[k])
                if revised and j == 0:
                    special = add(zero, long[k], pr[k])
                    other = add(zero, single[k], pr[k])
                    third = add(zero, dual[k], pr[k])
                if j == 0 and d == 2:
                    optional = trigger
                rmax = d - 1
            elif d == 7:
                x, rmax = far, 3
            else:
                if d == 4 and j in (2, 8, 11):
                    continue
                x = zero
                offset = {1: 2, 6: 2, 10: 2, 2: 3, 8: 3, 11: 3}.get(j)
                code = 0
                if offset and d - offset in (2, 3):
                    code = d - offset - 1
                if j in (4, 5) and d == 4:
                    code = 3
                if j in (1, 2) and code == 1:
                    optional = zero
                    for mask, y in enumerate(impossible):
                        y = step(y, 0)
                        y = gap_step(y, j, d - 2, bit=mask % 2)
                        y = gap_step(y, j, d - 3, bit=mask // 2)
                        optional = add(optional, y)
                for mask, y in enumerate(wide[code]):
                    y = step(y, 0)
                    y = gap_step(y, j, d - 2, bit=mask % 2)
                    y = gap_step(y, j, d - 3, bit=mask // 2)
                    x = add(x, y)
                rmax = d - 4
            for r0 in range(rmax, 0, -1):
                x = gap_step(x, j, r0)
                if optional is not None:
                    optional = gap_step(optional, j, r0)
                if special is not None:
                    special = gap_step(special, j, r0)
                if other is not None:
                    other = gap_step(other, j, r0)
                    third = gap_step(third, j, r0)
            total = add(total, x)
            if optional is not None:
                extra = add(extra, optional)
            if revised and j == 0:
                shorter = add(shorter, x if other is None else other)
                supported = add(supported, x if third is None else third)
            if special is not None:
                longer = add(longer, special)
            elif revised:
                longer = add(longer, x)
        if j == 7:
            total[:-2][(first & 240) != 0] = 0
        for (l, i), x in marks.items():
            # For index 8 undercount the savings by omitting the
            # residual correction when bits 2 and 3 are both present.
            pay = c1 ** ((i == 6) + (j == 6)) * (1 - c1) ** ((i == 10) + (j == 10))
            pay *= c9 ** ((i == 8) + (j == 8)) * (1 - c9) ** ((i == 11) + (j == 11))

            def dot(y):
                return pay * F(exact_dot(x[:-2], y[:-2]), scale**2)

            gain[l, i, j] = dot((longer if l >= 2 else shorter) if revised and j == 0 else total)
            if revised and (l, i, j) == (2, 0, 0):
                # One of the two endpoints was supported. Reflection
                # exchanges them, so credit this saving on one side.
                gain[l, i, j] = (dot(longer) + dot(supported)) / 2
            gain[l, i, j, 1] = dot(extra) if j in (0, 1, 2) else F(0)
    for key, val in list(gain.items()):
        l, i, j, *extra = key
        if i >= 10 or j >= 10:

            def primary(k):
                return 6 if k == 10 else 8 if k == 11 else k

            gain[l, primary(i), primary(j), *extra] += val
    if not revised:
        for (m, k, wide_mark), val in banned.items():
            if wide_mark:
                val = min(val, banned[m, k, False])
            gain[m, k, "long" if wide_mark else "forbidden"] = val
    return gain


upper = F("4.15667")


def upper_bound():
    assert all(r > 0 for r in [a, g, e, b, discount, *pr, *z, *v, *h])
    assert z[1:] == z[:0:-1] and h[1:] == h[:0:-1] and v[1:] == v[:0:-1]
    assert t <= 1 and 0 < c1 <= 1 and 0 < c2 <= 1 and g / e < discount**2 <= 1
    records = compute(graph())
    stop = len(records[0])
    assert 0 < c9 <= 1
    assert len(records) == 10 and all(len(row) == stop for row in records)
    assert stop == 12
    left = (0, 1, 2, 3, 4, 5, 7, 9)
    right = (0, 3, 4, 5, 6, 8)
    beta = F("0.29112")

    def ratio(l, i, j, gain, adj=0, extended=0):
        u, w = records[i][l - 1][j], records[j][l - 1][i]
        X = (a if l == 1 else a * g * e ** (l - 2)) * pr[i] * pr[j]
        if l == 1:
            X *= discount ** (int(i in (1, 2, 7, 9)) + int(j in (6, 8)))
        avg = F(u + w, 2 * FUNIT * GUNIT) * (e / b) ** (l - 1)
        if i in (7, 9) and l == 1:
            assert avg >= 1
            avg = F(1)
        elif gain and l <= 8 and i != 9:
            avg -= gain[l, i, j] + gain[l, j, i]
            if adj and j == 0:
                avg -= gain[l, i, j, 1]
            if extended & 2 and i in (1, 2):
                avg -= gain[l, i, "forbidden"]
            elif extended == 1 and i in (1, 2):
                avg -= gain[l, i, "long"]
            if extended & 1 and i in (1, 2):
                avg -= gain[l, j, i, 1]
        assert avg > 0
        return beta**l * avg / X

    Q = F("1.13292")
    rebate = {
        (l, i, j): max(F(0), 1 - ratio(l, i, j, None) / Q)
        for l in range(1, 9)
        for i in left
        for j in right
    }
    # For an alternative first code only the local tests are known.
    # Use the one-step estimate even if it exceeds its X price.
    raw = {
        (l, i, j): ratio(l, i, j, None) / Q
        for l in range(1, 9)
        for i in (1, 2)
        for j in (0, 3, 4, 5)
    }
    coarse = reflection_gain(13, 50, rebate, raw, beta / Q)
    # extended is a bit mask: 1 = length >= 2, 2 = supported
    # endpoint. Each leaf exclusion is applied at most once.
    # An older run can intervene between a mark and a wide restart.
    # Separation two forces a singleton. Separation three allows
    # either a singleton or a pair. Bound each case before taking max.
    for m in range(1, 9):
        for o in (0, 3, 4, 5):
            Xout = (a if m == 1 else a * g * e ** (m - 2)) * pr[o] * (discount if m == 1 else 1)
            p1, p2 = [
                pr[k] * raw[m, k, o] - beta**m * coarse[m, k, "forbidden"] / (Q * Xout)
                for k in (1, 2)
            ]
            assert p1 > 0 and p2 > 0
            raw[m, 2, o] = min(
                raw[m, 2, o],
                max(
                    p2,
                    pr[1] * raw[m, 1, o] - beta**m * coarse[m, 1, "long"] / (Q * Xout),
                )
                / pr[2],
            )
            raw[m, 1, o] = p1 / pr[1]
    gain = coarse
    for height, span in [(13, 54), (14, 60)]:
        revised = {
            (l, i, j, adj, extended): max(F(0), 1 - ratio(l, i, j, gain, adj, extended) / Q)
            for l in range(1, 9)
            for i in left
            if i != 9
            for j in (0, 3, 4, 5)
            for adj in range(2)
            for extended in range(4)
        }
        gain = reflection_gain(height, span, rebate, raw, beta / Q, revised)
        for k, value in coarse.items():
            if isinstance(k[2], str):
                gain[k] = value
        log("refined returns", height, span)
    prices = []
    for l in range(1, stop + 1):
        candidates = [(ratio(l, i, j, gain), i, j) for i in left for j in right]
        worst, i, j = max(candidates)
        log(
            "length",
            l,
            "maximizer",
            i,
            j,
            "required Q in 1e-10 units (ceil)",
            ceilrat(worst * 10**10),
        )
        prices.extend(x[0] for x in candidates)
    assert len(prices) == 48 * stop and all(r <= Q for r in prices)

    assert 0 < beta <= b
    B = prod(h) * prod(v)
    J = beta * B * prod(z)
    K = Q * B
    assert 0 < K < 1
    p, q = 803, 500
    coding_bound(upper, p, q)
    assert upper ** (4 * D * q) * J ** (4 * q) > K**p
    assert upper < F("4.15695")
    log("certified", len(prices), "inequalities and common tail, Q =", Q)


def strip_polynomial(width, limit):
    # Unweighted geometry, with a monomial per transition.
    layers = []
    for j, (old, _, arcs) in enumerate(geometry(width)):
        rows = [0, 1] if j == 0 else [width - 2, width - 1] if j == width - 3 else [j + 1]
        table = []
        for k, word in enumerate(old.tolist()):
            opts = []
            for choice, arc in enumerate(arcs):
                dest = int(arc[k])
                if dest == -2:
                    continue
                below = bool(rows[0] and (word >> (4 * (rows[0] - 1))) & 15)
                area = perim = 0
                for row in rows:
                    bit = bool(choice & (2 if row in (1, width - 2) else 1))
                    if bit:
                        area += 1
                        perim += 4 - 2 * below - 2 * bool((word >> (4 * row)) & 15)
                    below = bit
                opts.append((dest, area, perim))
            table.append(opts)
        layers.append(table)
    live = Counter({(0, 0, 0): 1})
    finished = Counter()
    for _ in range(limit + 1):
        for table in layers:
            nxt = Counter()
            for (k, n, p), num in live.items():
                for dest, dn, dp in table[k]:
                    if n + dn > limit:
                        continue
                    if dest == -1:
                        finished[n + dn, p + dp] += num
                    else:
                        nxt[dest, n + dn, p + dp] += num
            live = nxt
    assert not live
    return finished


def coding_bound(upper, p, q):
    s = F(6180339, 10**7)
    t = 2 * s
    a = s**4 + s * t**2
    b = s**3 + s**2 * t
    assert 1 < t and a > 1 and b < 1
    for k in range(1, 5):
        for ell in range(5 - k):
            if k == 4:  # always prepaid
                continue
            for r in range(5 - k - ell):
                total = s**k * b**r + s ** (1 + ell) * t ** max(0, k - 2) * a**r
                assert total <= (t if (k, ell) == (1, 0) else 1)
    assert upper ** (2 * q) * s ** (2 * (p + q)) > t**p


def transcript(cells, n, p):
    direction = (1, -1, 32, -32)
    known, queue, booked = {0}, [0], {}
    fair = extra = exponent = four = 0
    for u in queue:
        for d in direction:
            x = u + d
            if x in known:
                continue
            occupied = x in cells
            adj = [x + e for e in direction if x + e in known]
            k = sum(y in cells for y in adj)
            ell = len(adj) - k
            assert k >= 1
            four += k == 4
            if x in booked:
                assert k == 3 + booked.pop(x) and k + ell == 4
            else:
                assert k <= 3
                for e in direction:
                    w = x + e
                    if w not in known and all(
                        w + f in known and w + f in cells for f in direction if f != -e
                    ):
                        assert w not in booked
                        booked[w] = occupied
            known.add(x)
            fair += (k, ell) == (1, 0)
            if occupied:
                exponent += 1 + ell
                extra += max(0, k - 2)
                queue.append(x)
            else:
                exponent += k
    assert not booked and set(queue) == cells
    assert exponent == n + p - 1 and 2 * (fair - extra) <= p + 4
    return four


def self_test():
    # A stride of 32 separates rows for all animals of area <=10.
    directions = (1, -1, 32, -32)
    shapes = {frozenset([0])}
    ref = {w: Counter() for w in range(4, 9)}
    counts = []
    for n, expected in enumerate((1, 2, 6, 19, 63, 216, 760, 2725, 9910, 36446), 1):
        assert len(shapes) == expected
        counts.append(len(shapes))
        children = set()
        for cells in shapes:
            boundary = [x + d for x in cells for d in directions if x + d not in cells]
            p = len(boundary)
            transcript(cells, n, p)
            height = 1 + (max(cells) + 16) // 32
            for w, poly in ref.items():
                if height <= w:
                    poly[n, p] += w - height + 1
            if n < 10:
                for x in set(boundary):
                    shifted = cells | {x}
                    children.add(shifted if x >= 0 else frozenset(k - x for k in shifted))
        shapes = children
    log("fixed counts", counts, sum(counts))
    for w, poly in ref.items():
        assert strip_polynomial(w, 10) == poly
        log("strip", w, len(poly), sum(poly.values()))

    # Two outcomes of an exceptional query with four known neighbours.
    corners = {0, 1, 2, 3, 4, 32, 36, 64, 67, 68, 96, 98, 99, 100, 128, 129, 130, 131}
    for cells in (corners, corners - {99}):
        p = sum(x + d not in cells for x in cells for d in directions)
        assert transcript(cells, len(cells), p) == 1


if __name__ == "__main__":
    log("NumPy", np.__version__)
    self_test()
    upper_bound()
    print(json.dumps({"interval": ["4.00253", str(upper)]}))
