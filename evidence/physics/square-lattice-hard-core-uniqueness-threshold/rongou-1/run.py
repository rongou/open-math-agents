"""Uniqueness of the hard-core model by a finite contraction certificate.

Adapted under Apache-2.0 from 7fff-zip #294339 at
30cb18af3a17a1a09e7bd77e0bfde7d2760f7e63, TataSatyaPratheek #292843,
Ajaypal260 #284547 and mrcoven94 #283247. Changes by rongou include
quotienting the wall automata, checking transition coverage, a radius-nine
comparison, nonuniform slopes, sharper curvature bounds and new bands.
See README.md for the proof and attribution.
"""

import json
from fractions import Fraction as Q

import numpy as np

Z = 10**6
BLOCK = 1024


def check(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def automaton(radius, budget, last):
    """Each state knows the first shell and both rear diagonals exactly."""
    pitch = 2 * radius + 3

    def bit(x, y):
        return 1 << (x + radius + 1 + (y + radius + 1) * pitch)

    def bits(a):
        while a:
            one = a & -a
            yield one
            a ^= one

    def expand(a):
        return (a << 1) | (a >> 1) | (a << pitch) | (a >> pitch)

    origin = bit(0, 0)
    points = [
        (x, y)
        for x in range(-radius, radius + 1)
        for y in range(-radius, radius + 1)
        if abs(x) + abs(y) <= radius
    ]
    mirror = {bit(x, y): bit(x, -y) for x, y in points}
    rear = bit(-1, 1) | bit(-1, -1)
    moves = []
    for u, v in ((1, 0), (0, 1), (0, -1)):
        table = {}
        for x, y in points:
            a = x * u + y * v - 1
            b = y * u - x * v
            if abs(a) + abs(b) <= radius:
                table[bit(x, y)] = bit(a, b)
        moves.append((bit(u, v), table))

    def crop(wall):
        region = origin
        visible = 0
        for k in range(radius):
            region |= expand(region)
            visible |= region & wall
            region &= ~wall
            if visible.bit_count() >= (budget if k < 6 else last):
                break
        visible |= wall & rear
        return min(visible, sum(mirror[t] for t in bits(visible)))

    ids, keys = {}, []
    cache, actions, scenarios = {}, [], {}
    cases, offsets = [], [0]

    def state(wall):
        key = crop(wall)
        if key not in ids:
            ids[key] = len(keys)
            keys.append(key)
        return ids[key]

    def scenario(wall):
        if wall in cache:
            return cache[wall]
        removed = wall | origin
        row = []
        for v, change in moves:
            if not removed & v:
                row.append(state(sum(change.get(t, 0) for t in bits(removed))))
                removed |= v
        # Only sort the completed sum. The order of actual queries matters.
        code = tuple(sorted(row) + [-1] * (3 - len(row)))
        if code not in scenarios:
            scenarios[code] = len(actions)
            actions.append(code)
        cache[wall] = scenarios[code]
        return cache[wall]

    # Root children, ignoring the opposite site behind the parent.
    for x in (0, 1):
        for y in (0, 1):
            state(bit(-1, 0) | x * bit(-1, 1) | y * bit(-1, -1))

    shell = [bit(x, y) for x, y in points if abs(x) + abs(y) == 2 and x >= 0]
    check(len(shell) == 5 and min(radius, budget, last) >= 4)
    for wall in keys:  # breadth first, including states appended during the loop
        options = [wall]
        for t in shell:
            if not wall & t:
                options += [w | t for w in options]
        required = [expand(v) for v, _ in moves if wall & v]
        # A removed neighbor other than the parent must have a removed
        # neighbor of its own. All four possibilities are now resolved.
        found = {scenario(crop(w)) for w in options if all(w & adj for adj in required)}
        check(found)
        cases.extend(sorted(found))
        offsets.append(len(cases))

    return tuple(np.array(a, dtype=np.int32) for a in (actions, cases, offsets))


def unique(a):
    a = np.ascontiguousarray(a)
    code = a.view(np.dtype((np.void, a.dtype.itemsize * a.shape[1]))).ravel()
    _, first, grp = np.unique(code, return_index=True, return_inverse=True)
    return first, grp.astype(np.int32)


def collapse(data):
    """Refine signatures and certify coverage of every original transition."""
    r, c, f = data
    n = len(f) - 1
    color = np.zeros(n + 1, dtype=np.int32)
    color[-1] = -1
    check(0 < n < 1000000 and 0 < len(c) < 32000000 and 0 < len(r) < 3000000)
    check(r.min() >= -1 and r.max() < n and c.min() >= 0 and c.max() < len(r))
    widths = np.diff(f)
    check(widths.max() <= 32)
    ix = np.arange(len(c)) - np.repeat(f[:-1], widths)
    row = np.repeat(np.arange(n), widths)
    old = 1
    while True:
        triples = np.sort(color[r], axis=1)
        choose, tr = unique(triples)
        a = np.full((n, widths.max()), -1, dtype=np.int32)
        a[row, ix] = tr[c]
        a.sort(axis=1)
        duplicates = a[:, 1:] == a[:, :-1]
        a[:, 1:][duplicates] = -1
        a.sort(axis=1)
        # Retain old colors in the signatures, so each partition refines the last.
        representatives, group = unique(np.column_stack((color[:-1], a)))
        if old == len(representatives):
            result = a[representatives]
            sub = color[r[choose]]
            # Translate from the old labels to the final group indices.
            mapping = np.empty(old + 1, dtype=np.int32)
            mapping[color[representatives]] = np.arange(old)
            mapping[-1] = -1
            counts = np.count_nonzero(result >= 0, axis=1)
            children = np.sort(mapping[sub], axis=1)
            check(np.array_equal(mapping[color[:-1]], group))
            check(np.array_equal(np.sort(mapping[color[r]], axis=1), children[tr]))
            reduced = result[result >= 0]
            ranges = np.r_[0, np.cumsum(counts)].astype(np.int32)
            # The sorted lists of action numbers must cover every edge of
            # the original relation, even if the partition was suboptimal.
            keys = (
                np.repeat(np.arange(old, dtype=np.int64), counts) * len(children)
                + reduced
            )
            check(np.all(keys[1:] > keys[:-1]))
            for start in range(0, len(c), 1 << 18):
                part = slice(start, start + (1 << 18))
                want = group[row[part]].astype(np.int64) * len(children) + tr[c[part]]
                found = np.searchsorted(keys, want)
                check(np.max(found) < len(keys) and np.array_equal(keys[found], want))
            print(
                "Wall counts",
                n,
                len(c),
                len(r),
                "reduced",
                old,
                len(reduced),
                len(children),
                flush=True,
            )
            return children, reduced, ranges
        color[:-1] = group
        old = len(representatives)


def group(data):
    rows, cases, offsets = data
    at = offsets[:-1]
    d = (rows >= 0).sum(1)[cases]
    degree = d[at]
    check(np.all(np.minimum.reduceat(d, at) == np.maximum.reduceat(d, at)))
    # Batch states by their number of scenarios. In every batch we take
    # a maximum over exactly the original segment associated to each state.
    widths = np.diff(offsets)
    by_width = []
    for w in np.unique(widths):
        which = np.flatnonzero(widths == w)
        indices = at[which, None] + np.arange(w)
        by_width.append((which, cases[indices]))
    return rows, by_width, degree


def log_down(x):
    """The returned integer is below Z log(x) by less than 2."""

    def small(y):
        z = (y - 1) / (y + 1)
        return 2 * sum(z**k / k for k in range(1, 32, 2))

    check(x >= 1)
    n = 0
    while x >= 2:
        n += 1
        x /= 2
    check(n <= 16)
    return int((small(x) + n * small(Q(2))) * Z)


def mesh(A, n, slopes):
    cutoff = [A / (1 + A) ** d for d in range(4)]
    odds = sorted(
        {
            A * k * k / (n * n)
            for k in range(1, n + 1)
            if A * k * k / (n * n) > cutoff[-1]
        }
        | set(cutoff)
    )
    starts = np.array([odds.index(y) for y in cutoff])
    h = np.array([log_down(1 + x) for x in odds], dtype=np.int64)
    p = np.array([int(Z * x / (1 + x)) for x in odds], dtype=np.int64)
    s = np.array([log_down(A / x) for x in odds], dtype=np.int64)
    check(p.min() >= 35000 and h[-1] < 1500000 and s.max() < 4500000)
    check(np.all(np.diff(h) > 0))
    width = np.diff(h) + 2
    check(width.max() < 100000 and p.max() < Z)
    w2 = width**2 * 8 // Z + 1
    v = slopes.astype(np.int64)[:, None]
    beta = v * s + 2 * np.abs(v)
    curv = (
        np.maximum(beta[:, :-1], beta[:, 1:])
        + np.maximum(v, 0) * Z**2 // p[:-1]
        + np.minimum(v, 0) * Z**2 // (p[1:] + 1)
        + 1
    )
    return starts, h, p, s, w2, beta, curv


def warm_start(old, m, slopes, F, h, cut, prev):
    if F is None:
        return (
            np.maximum(-h[-1] * slopes, -h[cut, None] * slopes).astype(np.int32) + Z * m
        )
    right = np.searchsorted(prev * m, slopes * old, side="left").clip(1, len(prev) - 1)
    left = right - 1
    w = (slopes * old - prev[left] * m).astype(np.int64)
    div = ((prev[right] - prev[left]) * m).astype(np.int64)
    W = np.empty((len(F), len(slopes)), dtype=np.int32)
    for j in range(0, len(F), BLOCK):
        sub = slice(j, j + BLOCK)
        t = F[sub].astype(np.int64)
        W[sub] = (t[:, left] * (div - w) + t[:, right] * w) * m // (div * old)
    return W


def child_sums(rows, by_width, F):
    # Slot -1 denotes zero contribution to the sum.
    X = np.vstack((F, np.zeros(F.shape[1], dtype=np.int32)))
    R = np.empty((len(rows), F.shape[1]), dtype=np.int32)
    for j in range(0, len(rows), 16384):
        sub = slice(j, j + 16384)
        a, b, c = rows[sub].T
        R[sub] = X[a] + X[b] + X[c]
    del X
    B = np.empty_like(F)
    for which, indices in by_width:
        for j in range(0, len(which), BLOCK):
            sub = slice(j, j + BLOCK)
            B[which[sub]] = R[indices[sub]].max(axis=1)
    return B


def choose(B, mid, slopes):
    """Suggest a child slope for each cell. No optimality is required."""
    length = len(mid) + 1
    change = np.searchsorted(-mid, np.diff(B, axis=1) // np.diff(slopes))
    flat = change + (length * np.arange(len(B)))[:, None]
    counts = np.bincount(flat.ravel(), minlength=len(B) * length)
    return np.cumsum(counts.reshape(len(B), length)[:, :-1], axis=1, dtype=np.int32)


def bound(B, lo, denominator, mid, slopes, curv, cells, p, w2, beta, h, lines):
    # Round the signed intercept correction up.
    B += (np.maximum(-B, 0) + denominator - 1) // denominator
    k = choose(B, mid, slopes)
    b = B[np.arange(len(B))[:, None], k].astype(np.int64)
    remainder = (
        (np.maximum(0, b + curv[k, cells]) * (Z - p[:-1]) // Z + 1) * w2 // (64 * Z)
    ) + 2

    def end(side):
        j = cells + side
        val = b + beta[k, j]
        return (val * p[j] + np.maximum(0, val)) // Z + remainder

    G = np.zeros((len(B), len(h)), dtype=np.int64)
    G[:, :-1] = end(0)
    np.maximum(G[:, 1:], end(1), out=G[:, 1:])
    np.maximum(G, 0, out=G)
    check(G.max() < 1100000000)
    G[np.arange(len(h)) < lo[:, None]] = -1100000000
    V = G.astype(np.int32)
    buf = np.empty_like(V)
    result = np.empty_like(B)
    for j, line in enumerate(lines):
        np.subtract(V, line, out=buf)
        result[:, j] = buf.max(axis=1)
    return result + (2 * np.abs(slopes) + 12)


def certify(data, A, denominator, levels):
    rows, by_width, degree = group(data)
    N = len(degree)
    old, F, prev = 0, None, None
    for n, m, rounds, freeze in levels:
        check(1 <= m <= 30 and 1 <= denominator <= 1024)
        slopes = np.arange(-2 * m, 4 * m + 1, dtype=np.int32)
        if m > 8:
            slopes = slopes[
                ((slopes >= -m // 2) & (slopes <= 2 * m))
                | (slopes % 3 == 0)
                | (slopes == -2 * m)
                | (slopes == 4 * m)
            ]
        starts, h, p, s, w2, beta, curv = mesh(A, n, slopes)
        cut = starts[degree]
        F = warm_start(old, m, slopes, F, h, cut, prev)
        prev = slopes
        old = m
        mid = ((s[1:] + s[:-1]) // 2).astype(np.int32)
        lines = (slopes[:, None] * h).astype(np.int32)
        cells = np.arange(len(h) - 1)

        for r in range(rounds):
            check(F.min() > -310000000 and F.max() < 310000000)
            B = child_sums(rows, by_width, F)
            T = np.empty_like(F)
            for j in range(0, N, BLOCK):
                sub = slice(j, j + BLOCK)
                T[sub] = bound(
                    B[sub],
                    cut[sub],
                    denominator,
                    mid,
                    slopes,
                    curv,
                    cells,
                    p,
                    w2,
                    beta,
                    h,
                    lines,
                )
            del B
            if np.all(T <= F):
                print(
                    "Contraction through",
                    str(A),
                    "slope denominator",
                    m,
                    "round",
                    r + 1,
                    "least slack",
                    int((F - T).min()),
                    flush=True,
                )
                return
            F = T if r < freeze else np.maximum(F, T + 10)
            del T
    raise ArithmeticError("no contraction")


def main():
    low = Q(0)
    bands = [
        (Q(13, 5), 1, (5, 6, 6), [(46, 7, 38, 19)]),
        (Q(14, 5), 16, (6, 7, 7), [(46, 6, 17, 17), (96, 14, 28, 9)]),
        (Q(2841, 1000), 120, (7, 7, 7), [(46, 6, 18, 18), (101, 14, 28, 13)]),
        (
            Q(358, 125),
            200,
            (9, 7, 7),
            [(49, 7, 19, 19), (110, 15, 14, 14), (218, 26, 32, 14)],
        ),
    ]
    for top, den, shape, levels in bands:
        check(top > low and (1 + low) ** den >= (1 + top) ** (den - 1))
        certify(collapse(automaton(*shape)), top, den, levels)
        low = top
    print(json.dumps({"interval": [str(low), "5.3506"]}))


if __name__ == "__main__":
    main()
