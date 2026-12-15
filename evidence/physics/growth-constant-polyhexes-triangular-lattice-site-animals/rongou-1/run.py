# SPDX-License-Identifier: Apache-2.0
"""Construct and audit a finite automaton, then check its certificate for fixed polyhexes."""

# Adapted from Ajaypal260 PR #285307, commit f37c3d10da1b20b5a50aca64294afca2ded9d9b7.
# New window, compact mask ranking and sparse read-before-write snapshots.
# Favor more components and fewer double contacts in the catalogue.
# Earlier adaptation notices follow.
# Modified from TheBeems PR #277485, commit cc9734eae59ed683956489672aee4464d0b0791c.
# Changed catalogue training and selection, width, iteration storage,
# and transition verification. Retained dyadic row checks.
# Adapted from meowalka PR #260568, commit acc794083c4cb2555baea412e322d4684d2bf3db (Apache-2.0).
# Lower construction adapted from rough93 PR #243816,
# commit e5a941b5b5ae961731369f75465ba1c2379d2b37, Apache-2.0.
# rough93 adapted from futurum-dev, PR #225129 (Apache-2.0),
# commit cb292f61adfc6e787fd006d575010c6cdd7226f0.
import os

for variable in (
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[variable] = "1"

import hashlib
import json
import math
import resource
import sys
import time
from fractions import Fraction
from itertools import pairwise

import numpy as np

WIDTH = 25
OVERLAP = 6
DOUBLE_COST = 0.6
BLOCK_BONUS = 0.3
BUDGET = 140_000_000
TRAIN_WIDTH = 19
WARM_STEPS = 55
STEPS = 155
LOWER = "5.0824"


# Proposal. These routines only produce a literal graph and a nonnegative vector.
def partitions(r):
    """Noncrossing partitions of the cyclic runs, in order of first encounter."""
    words = [((), (), 0)]
    for _ in range(r):
        words = [
            (p + (v,), stack[:i] + (v,), max(last, v))
            for p, stack, last in words
            for i, v in enumerate(stack + (last + 1,))
        ]
    return [p for p, _, _ in words]


def smooth_masks(w):
    # Number of consecutive occupied sites at newest end is 0, 1 or 2.
    p0, p1, p2 = np.array([0], np.uint32), np.empty(0, np.uint32), np.empty(0, np.uint32)
    for j in range(w):
        p0, p1, p2 = np.concatenate((p0, p1, p2)), p0 + (1 << j), p1 + (1 << j)
    m = np.concatenate((p0, p1, p2))
    m = m[((m & 1) == 0) | (((m >> (w - 1)) == 0) & ((m & 2) == 0))]
    m.sort()
    return m


def canon(values):
    rename = {}
    return tuple(rename.setdefault(v, len(rename) + 1) for v in values)


def shape(mask, w):
    """Read runs from oldest to newest, and remember the label index at each site."""
    ids = []
    runs = 0
    for j in range(w):
        if not ((mask >> j) & 1):
            ids.append(0)
            continue
        if j == 0 or ids[-1] == 0:
            runs += 1
        ids.append(runs)
    return ids


def dest_masks(m, w, q):
    out = (m >> 1) | (q << (w - 1))
    # The only possible new triple is the one ending in the inserted contact.
    if q:
        triple = (out >> (w - 3)) == 7
        out = out & ~(triple.astype(np.uint32) << (w - 2))
    unnecessary = ((out >> 1) | (out >> (w - 1))) & 1
    return out & ~unnecessary


def transitions(example, w, ps, q):
    seq = shape(example, w)
    dm = int(dest_masks(np.array([example], np.uint32), w, q)[0])
    dr = shape(dm, w)
    first = [i for i, v in enumerate(dr) if v and (not i or not dr[i - 1])]
    out = []
    for p in ps:
        word = [p[j - 1] if j else 0 for j in seq]
        if not q and word[0] and word[0] not in word[1:]:
            out.append(None)
            continue
        tail = word[1:] + [0]
        if q:
            touch = {word[0], word[1], word[-1]} - {0}
            tail = [w + 1 if v in touch else v for v in tail]
            tail[-1] = w + 1
        out.append(canon(tail[j] for j in first))
    return out


def options(words, ranks, r):
    absent = 2**30

    def rank(p):
        return ranks[len(p)].get(p, absent)

    yield -1, np.array([rank(p) if p is not None else absent for p in words], np.int32)
    for k in range(r):
        yield (
            k,
            np.array(
                [
                    rank(canon(p[:k] + p[k + 1 :]))
                    if p and (p[k] in p[:k] or p[k] in p[k + 1 :])
                    else absent
                    for p in words
                ],
                np.int32,
            ),
        )
    for k in range(r):
        yield (
            -1,
            np.array(
                [
                    rank(canon(p[:k] + (r + 1,) + p[k + 1 :]))
                    if p and (p[k] in p[:k] or p[k] in p[k + 1 :])
                    else absent
                    for p in words
                ],
                np.int32,
            ),
        )


def train(s, seed, z, iters=80):
    n = s.shape[1]
    right = np.ones(n)
    left = right.copy()
    for _ in range(iters):
        left[0] = right[0] = 0
        right = right[s[0]] + z * right[s[1]]
        right /= right[seed]
        left = np.bincount(s[0], left, minlength=n) + z * np.bincount(s[1], left, minlength=n)
        left[0] = 0
        left /= left.max()
    mass = left * right
    return mass / mass.sum()


def gap_count(r):
    if r < 2 or r > 9:
        return 1
    return (1 << (r - 1)) * (6 if r <= 8 else 1)


def gap_bits(masks, runs, w):
    """Classify short interior gaps and the two ends meeting at the seam."""
    starts = masks & ~(masks << 1)
    starts &= starts - np.uint32(1)
    sig = np.zeros(len(masks), np.int32)
    for j in range(8):
        bit = starts & -starts
        sig |= (((bit >> 2) & masks) != 0).astype(np.int32) << j
        starts &= starts - np.uint32(1)
    # seam in {0,1,2} since the oldest and newest contacts are not simultaneous
    seam = ((masks >> (w - 1)) + 2 * (masks & 1)).astype(np.int32)
    short = ((masks & 1) != 0) & ((masks >> (w - 3)) != 0)
    short |= ((masks & 2) != 0) & ((masks >> (w - 2)) != 0)
    short |= ((masks & 4) != 0) & ((masks >> (w - 1)) != 0)
    ix = (runs >= 2) & (runs <= 8)
    sig[ix] += (seam[ix] + 3 * short[ix].astype(np.int32)) << (runs[ix] - 1)
    sig[runs > 9] = 0
    return sig


def run_counts(masks):
    starts = masks & ~(masks << 1)
    pop = np.array([i.bit_count() for i in range(256)], np.uint8)
    return pop[starts.view(np.uint8).reshape(-1, 4)].sum(axis=1, dtype=np.uint8)


def full_catalogue(w):
    masks = smooth_masks(w)
    runs = run_counts(masks)
    parts = [partitions(r) for r in range(int(runs.max()) + 1)]
    order = [np.arange(len(ps), dtype=np.int32)[None, :] for ps in parts]
    sizes = np.array([len(ps) for ps in parts], np.int32)[runs]
    return masks, runs, np.zeros(len(masks), np.int32), sizes, parts, order, order


def partition_training(src):
    table, s, seed, _ = make_graph(full_catalogue(src), src, require_exact=True)
    mass = train(s, seed, 1 / 5.03, 88)
    masks, base, _, _ = table
    runs = run_counts(masks)
    gap = gap_bits(masks, runs, src)
    weights = []
    for r in range(src // 2 + 1):
        num = len(partitions(r))
        arr = np.zeros((gap_count(r), num))
        ii = np.flatnonzero(runs == r)
        step = max(1, 262144 // num)
        for i in range(0, len(ii), step):
            ix = ii[i : i + step]
            v = mass[base[ix, None] + np.arange(num)]
            for g in np.unique(gap[ix]):
                arr[g] += v[gap[ix] == g].sum(axis=0)
        weights.append(arr)
    return masks, np.add.reduceat(mass, base), weights


def conditioned(w, budget, src=17):
    old, freq, trained = partition_training(src)
    masks = smooth_masks(w)
    runs = run_counts(masks)
    gap = gap_bits(masks, runs, w)
    overlap = OVERLAP
    left_width = w // 2 + overlap // 2
    right_start = left_width - overlap
    right_width = w - right_start
    left = np.bincount(old % (1 << left_width), freq, minlength=1 << left_width)
    right = np.bincount(old >> (src - right_width), freq, minlength=1 << right_width)
    # Match the two partial marginals on the shared sites.
    left_overlap = left.reshape(1 << overlap, -1).sum(axis=1)
    right_overlap = right.reshape(-1, 1 << overlap).sum(axis=0)
    overlap_mass = np.sqrt(left_overlap * right_overlap)
    middle = (masks >> right_start) % (1 << overlap)
    score = left[masks % (1 << left_width)] * right[masks >> right_start]
    score /= np.maximum(overlap_mass[middle], 1e-75)

    # Correct the product at the other join of the cyclic mask. The two
    # ends were marginalized separately above, despite being close.
    def ends(m, width):
        return (m & 15) + ((m >> (width - 4)) << 4)

    pair = np.bincount(ends(old, src), freq, minlength=256).reshape(16, 16)
    independent = np.outer(pair.sum(axis=1), pair.sum(axis=0))
    factor = pair / np.maximum(independent, 1e-75)
    score *= factor.ravel()[ends(masks, w)]
    families = []
    orders = []
    inverse = []
    profiles = []
    for r in range(int(runs.max()) + 1):
        if r < len(trained):
            ps = partitions(r)
            empirical = trained[r]
            global_w = empirical.sum(axis=0)
        else:
            d = {}
            for i in np.argsort(-global_w)[:350]:
                p = ps[i]
                for k, v in enumerate(p):
                    for j in (r, v):
                        sub = canon(p[:k] + (j,) + p[k:])
                        d[sub] = d.get(sub, 0.0) + global_w[i] / (2 * (r - 1))
            d.setdefault(tuple(range(1, r + 1)), 1e-30)
            ps = list(d)
            global_w = np.array(list(d.values()))
            empirical = global_w[None, :]
        global_w = np.maximum(global_w, 1e-75)
        families.append(ps)
        num = len(ps)
        sing = ps.index(tuple(range(1, r + 1)))
        # A singleton block cannot lose its only run. Favor partitions
        # with more blocks at fixed run count before sorting the proposals.
        blocks = np.array([max(p, default=0) for p in ps])
        tilt = np.exp(BLOCK_BONUS * (blocks - r * 0.5))
        order = np.empty(empirical.shape, np.int32)
        cost = np.empty(empirical.shape)
        # Extrapolate unseen gap classes using a local odds factor, shrunk
        # toward the marginal distribution from the training width.
        same = np.array([[p[j] == p[j + 1] for p in ps] for j in range(r - 1)], bool)
        if r >= 2 and len(empirical) > 1:
            g = np.arange(len(empirical))
            tight = np.array([(empirical[(g >> j) & 1 != 0].sum(axis=0)) for j in range(r - 1)])
            # Conditional probability of a one-site gap given whether its ends agree.
            prob = np.empty((r - 1, 2))
            for j in range(r - 1):
                for eq in (0, 1):
                    keep = same[j] == eq
                    prob[j, eq] = np.clip(tight[j, keep].sum() / global_w[keep].sum(), 0.04, 0.96)
        width = 1 << max(0, r - 1)
        pooled = (
            empirical.reshape(-1, width, num).sum(axis=0) if len(empirical) >= width else empirical
        )
        for group, data in enumerate(empirical):
            model = global_w.copy()
            if r >= 2 and len(empirical) > 1:
                for j in range(r - 1):
                    t = prob[j, same[j].astype(int)]
                    model *= t if (group >> j) & 1 else 1 - t
            model /= model.sum()
            broad = pooled[group % width]
            if broad.sum() > 0:
                model = 0.60 * (broad / broad.sum()) + 0.40 * model
            if data.sum() > 0:
                model = 0.66 * (data / data.sum()) + 0.34 * model
            model *= tilt
            model /= model.sum()
            o = np.argsort(-model, kind="stable")
            order[group] = np.r_[sing, o[o != sing]]
            cost[group] = -np.log(np.maximum(model[order[group]], 1e-75))
        inv = np.empty_like(order)
        np.put_along_axis(inv, order, np.broadcast_to(np.arange(num), order.shape), axis=1)
        orders.append(order)
        inverse.append(inv)
        profiles.append(cost)
    # At a fixed threshold, collect the per-mask numbers of admitted partitions.
    # Evaluate by shape class, with per-position mask scores sorted only once.
    # Either endpoint of a double run can be forgotten without dropping
    # a block. Spend fewer slots on masks that have this flexibility.
    doubles = np.bitwise_count(masks & (masks >> 1))
    ls = np.log(np.maximum(score, 1e-75))
    ls -= DOUBLE_COST * doubles.astype(np.float64)
    groups = []
    for r, cost in enumerate(profiles):
        rows = np.flatnonzero(runs == r)
        sorted_rows = rows[np.argsort(gap[rows], kind="stable")]
        for ix in np.split(sorted_rows, np.flatnonzero(np.diff(gap[sorted_rows])) + 1):
            if len(ix):
                groups.append((ix, ls[ix], cost[gap[ix[0]], 1:]))

    def sizes(cut):
        out = np.ones(len(masks), np.int32)
        for ix, score, prof in groups:
            out[ix] += np.searchsorted(prof, cut + score)
        return out

    lo, hi = -100.0, 200.0
    for _ in range(32):
        mid = (lo + hi) / 2
        if sizes(mid).sum() <= budget:
            lo = mid
        else:
            hi = mid
    return masks, runs, gap, sizes(lo), families, orders, inverse


class MaskIndex:
    """Rank compact halves of a mask before indexing the row table."""

    def __init__(self, masks, w):
        self.k = w // 2
        self.low = (1 << self.k) - 1

        def ranks(bits, length, stride):
            rank = np.zeros(length, np.int32)
            rank[bits] = 1
            count = int(rank.sum())
            np.cumsum(rank, out=rank)
            return (rank - 1) * stride, count

        self.low_rank, a = ranks(masks & self.low, self.low + 1, 1)
        self.high_rank, b = ranks(masks >> self.k, 1 << (w - self.k), a)
        self.index = np.zeros(a * b, np.int32)
        for i in range(0, len(masks), 65536):
            j = min(i + 65536, len(masks))
            self.index[self.slot(masks[i:j])] = np.arange(i, j, dtype=np.int32)

    def slot(self, m):
        return self.low_rank[m & self.low] + self.high_rank[m >> self.k]

    def __getitem__(self, m):
        return self.index[self.slot(m)]


def make_graph(cat, w, existing=None, value=None, require_exact=False):
    masks, runs, gap, size, families, orders, inverse = cat
    dicts = [{p: i for i, p in enumerate(ps)} for ps in families]
    n = int(size.sum())
    if n >= 2**31:
        raise ValueError("ID overflow")
    offsets = np.empty_like(size)
    offsets[0] = 0
    np.cumsum(size[:-1], out=offsets[1:])
    index = MaskIndex(masks, w)
    s = np.zeros((2, n), np.int32) if existing is None else existing
    codes = []
    local = np.empty(len(masks), np.int32)
    ptr = 0
    for r, ps in enumerate(families):
        rows = np.flatnonzero(runs == r)
        cp = np.array([sum(v << (4 * j) for j, v in enumerate(p)) for p in ps], np.uint64)
        sorted_rows = rows[np.argsort(gap[rows], kind="stable")]
        for ix in np.split(sorted_rows, np.flatnonzero(np.diff(gap[sorted_rows])) + 1):
            if not len(ix):
                continue
            g = gap[ix[0]]
            order = orders[r][g, : size[ix].max()]
            local[ix] = ptr - offsets[ix]
            ptr += len(order)
            codes.append(cp[order])
    for r in range(1, len(families)):
        rows = np.flatnonzero(runs == r)
        m = masks[rows]
        sig = (m & 7) | ((m >> (w - 2)) << 3)
        for cls in np.unique(sig):
            group = rows[sig == cls]
            group = group[np.argsort(size[group], kind="stable")]
            for q in (0, 1):
                # Only compute transition templates used in some source mask.
                used = np.zeros(len(families[r]), bool)
                limits = np.zeros(len(orders[r]), np.int32)
                np.maximum.at(limits, gap[group], size[group])
                for g in np.flatnonzero(limits):
                    used[orders[r][g, : limits[g]]] = True
                use = np.flatnonzero(used)
                words = transitions(int(masks[group[0]]), w, [families[r][j] for j in use], q)
                dr = next((len(p) for p in words if p is not None), 0)
                if not dr:
                    continue
                valid = np.zeros(len(used), bool)
                valid[use] = [p is not None for p in words]
                acts = []
                for cut, rank in options(words, dicts, dr):
                    rr = np.full(len(used), -1, np.int32)
                    rr[use] = np.where(rank < 2**30, rank, -1)
                    acts.append((cut, rr))
                a = 0
                for b in np.searchsorted(size[group], 2 ** np.arange(18), side="right"):
                    ixgroup = group[a:b]
                    a = b
                    if not len(ixgroup):
                        continue
                    span = int(size[ixgroup[-1]])
                    col = np.arange(span, dtype=np.int32)
                    chunk = max(1, 32768 // span)
                    for i in range(0, len(ixgroup), chunk):
                        ix = ixgroup[i : i + chunk]
                        active = col < size[ix, None]
                        dm = dest_masks(masks[ix], w, q)
                        base = index[dm]
                        src = orders[r][gap[ix], :span]

                        def candidate(target, rank, runs_out):
                            loc = inverse[runs_out][gap[target, None], rank]
                            return offsets[target, None] + loc, (rank >= 0) & (
                                loc < size[target, None]
                            )

                        exact = acts[0][1][src]
                        dest, fit = candidate(base, exact, dr)
                        dest = np.where(fit, dest, 0)
                        missing = (~fit) & active & valid[src]
                        ids = offsets[ix, None] + col
                        if require_exact and missing.any():
                            raise ValueError("missing exact template in full catalogue")
                        if missing.any():
                            miss_rows, miss_columns = np.nonzero(missing)
                            source = src[miss_rows, miss_columns]
                            masks_missing = dm[miss_rows]
                            base_missing = base[miss_rows]
                            exact_missing = exact[miss_rows, miss_columns]
                            unresolved = np.ones(len(miss_rows), dtype=bool)
                            winner_values = None
                            winners = offsets[base_missing].copy()
                            if value is not None:
                                winners = s[q, ids[miss_rows, miss_columns]]
                                winner_values = value[winners]

                            def offer(
                                target,
                                rank,
                                runs_out,
                                possible,
                                *,
                                winners=winners,
                                winner_values=winner_values,
                                unresolved=unresolved,
                            ):
                                loc = inverse[runs_out][gap[target], rank]
                                cand = offsets[target] + loc
                                take = possible & unresolved & (rank >= 0) & (loc < size[target])
                                if value is not None:
                                    proposal = value[np.where(take, cand, 0)]
                                    take &= proposal > winner_values
                                    np.copyto(winner_values, proposal, where=take)
                                np.copyto(winners, cand, where=take)
                                if value is None:
                                    unresolved[take] = False

                            st = masks_missing & ~(masks_missing << 1)
                            for _ in range(dr):
                                if value is None and not unresolved.any():
                                    break
                                bit = st & -st
                                st &= st - np.uint32(1)
                                dbl = (masks_missing & (bit << 1)) != 0
                                # Only double runs keep the same gap-class dimension.
                                for drop in (bit, bit << 1):
                                    target = index[masks_missing & ~np.where(dbl, drop, 0)]
                                    offer(target, exact_missing, dr, dbl)
                            st = masks_missing & ~(masks_missing << 1)
                            for cut, rank in acts[1:]:
                                if value is None and not unresolved.any():
                                    break
                                if cut < 0:
                                    offer(base_missing, rank[source], dr, True)
                                else:
                                    bit = st & -st
                                    st &= st - np.uint32(1)
                                    target = index[
                                        masks_missing & ~(bit | ((bit << 1) & masks_missing))
                                    ]
                                    offer(target, rank[source], dr - 1, True)
                            dest[miss_rows, miss_columns] = winners
                        s[q, ids[active]] = dest[active]
    cuts = np.append(offsets[np.searchsorted(masks, [1 << j for j in range(w)])], n)
    return (
        (masks, offsets, local, np.concatenate(codes)),
        s,
        int(offsets[index[1 << (w - 1)]]),
        cuts,
    )


def iterate(s, seed, cuts, iters, tail, initial=None):
    """In-place multiplication, with a snapshot only where reads cross writes."""
    x = np.ones(s.shape[1], np.float32) if initial is None else initial
    x[0] = 0
    spans = []
    # A vacant move lowers the band. An occupied move usually raises
    # the index until the mask ends in 11 (two newest sites occupied).
    # In that tail nearly all occupied transitions point backwards.
    # Save a dense gather for the tail, sparse exceptions elsewhere.
    n = len(x)
    count = n - tail
    for a, b in pairwise(cuts):
        for i in range(a, min(b, tail), 65536):
            sl = slice(i, min(i + 65536, b, tail))
            changed = np.flatnonzero(s[1, sl] < i).astype(np.uint16)
            spans.append((sl, changed, count))
            count += len(changed)
    y = np.empty(count, np.float32)
    targets = np.concatenate([s[1, sl][ix] for sl, ix, _ in spans])
    for k in range(iters):
        for i in range(tail, n, 65536):
            end = min(i + 65536, n)
            y[i - tail : end - tail] = x[s[1, i:end]]
        y[n - tail :] = x[targets]
        for sl, ix, j in spans:
            d = x[s[1, sl]]
            if len(ix):
                d[ix] = y[j : j + len(ix)]
            np.add(d, x[s[0, sl]], out=x[sl])
        for i in range(tail, n, 65536):
            end = min(i + 65536, n)
            np.add(y[i - tail : end - tail], x[s[0, i:end]], out=x[i:end])
        if (k + 1) % 16 == 0 or k + 1 == iters:
            _, exponent = math.frexp(float(x[seed]))
            x *= math.ldexp(1.0, -exponent)
    return x


def propose_graph(w, budget, src, warm_steps):
    cat = conditioned(w, budget, src)
    table, s, seed, cuts = make_graph(cat, w)
    tail = int(table[1][np.searchsorted(table[0], 3 << (w - 2))])
    del table
    warm = iterate(s, seed, cuts, warm_steps, tail)
    table, s, seed, cuts = make_graph(cat, w, existing=s, value=warm)
    return table, s, seed, cuts, warm, tail


# Soundness-critical section. The final literal decoder, edges and seed define the graph.
def decode(table, ids, w):
    """Soundness-critical. The literal word of an ID: one 4-bit label per run of its contact mask."""
    masks, offset, local, code = table
    idx = np.searchsorted(offset, ids, side="right") - 1
    m = masks[idx]
    labels = code[local[idx] + ids]
    positions = np.arange(w, dtype=np.uint32)[:, None]
    starts = m & ~(m << 1)
    prefixes = (np.uint32(2) << positions) - 1
    numbers = np.maximum(1, np.bitwise_count(starts & prefixes))
    shifts = (numbers - 1) * 4
    occupied = (m >> positions) & 1
    return (((labels >> shifts) & 15) * occupied).astype(np.uint8)


def check_ids(s, n, seed):
    """Soundness-critical. Validate the two deterministic choices and the absorbing sink."""
    if (
        not 2 <= n < 2**31
        or s.shape != (2, n)
        or s.dtype.kind not in "iu"
        or not 0 < seed < n
        or s.min() < 0
        or s.max() >= n
        or np.any(s[:, 0])
    ):
        raise ValueError("invalid successor IDs, seed or sink")


def validate_table(table, s, seed, w):
    """Soundness-critical. Bounds for every table lookup of decode; seed and sink words."""
    masks, base, delta, codes = table
    n = s.shape[1]
    check_ids(s, n, seed)
    if not 3 <= w <= 28 or masks.dtype != np.uint32 or codes.dtype != np.uint64:
        raise ValueError("encoding range")
    if (
        masks.ndim != 1
        or codes.ndim != 1
        or base.dtype != np.int32
        or delta.dtype != np.int32
        or base.shape != masks.shape
        or delta.shape != base.shape
        or base[0] != 0
        or np.any(base[1:] <= base[:-1])
        or base[-1] >= n
    ):
        raise ValueError("invalid label offsets")
    low = base.astype(np.int64) + delta
    last = np.append(base[1:], n).astype(np.int64) - 1 + delta
    if low.min() < 0 or last.max() >= len(codes):
        raise ValueError("label offset outside code table")
    initial = decode(table, np.array([0, seed]), w)
    if initial[:, 0].any() or initial[:-1, 1].any() or not initial[-1, 1]:
        raise ValueError("seed or sink")


def audit(table, s, seed, w):
    """Check all transitions using run starts and a literal map of destination labels."""
    validate_table(table, s, seed, w)
    masks, base, delta, codes = table
    if w > 28 or np.any(masks >> w) or np.any(masks[1:] == 0) or masks[0]:
        raise ValueError("support outside the window")
    # Each code must have contiguous nonzero nibbles, from the low end.
    # Reserve label 15 for a newly joined block, and zero for absence.
    count = np.zeros(len(codes), np.uint8)
    present = np.zeros(len(codes), np.uint32)
    last = np.zeros(len(codes), np.uint8)
    for k in range(16):
        lab = ((codes >> (4 * k)) & 15).astype(np.uint8)
        if np.any((lab != 0) & ((count != k) | (lab == 15))):
            raise ValueError("invalid label word")
        present |= np.uint32(1) << lab
        count += lab != 0
        last = np.where(lab != 0, lab, last)
    present &= np.uint32(0xFFFFFFFE)
    newest = np.uint32(1 << (w - 1))

    def lookup(ids):
        idx = np.searchsorted(base, ids, side="right") - 1
        return masks[idx], delta[idx] + ids

    checked = 0
    for i in range(1, s.shape[1], 32768):
        sl = slice(i, min(i + 32768, s.shape[1]))
        ids = np.arange(sl.start, sl.stop, dtype=np.int32)
        m, k = lookup(ids)
        starts = m & ~(m << 1)
        if np.any(np.bitwise_count(starts) != count[k]):
            raise ValueError("wrong number of labels")
        tags = codes[k]
        required = present[k]
        # When either position 0 or 1 is present its run is the first.
        first_bit = np.uint32(1) << (tags & 15).astype(np.uint32)
        last_bit = np.uint32(1) << last[k].astype(np.uint32)
        join = np.where((m & 3) != 0, first_bit, np.uint32(0)) | np.where(
            (m & newest) != 0, last_bit, np.uint32(0)
        )
        for q in (0, 1):
            dest = s[q, sl]
            dm, dk = lookup(dest)
            if np.any(dm & ~((m >> 1) | (newest if q else np.uint32(0)))):
                raise ValueError("invented contact")
            need = (required & ~join) | np.uint32(1 << 15) if q else required
            # Each destination run is contiguous in the exact output.
            # Its first site therefore determines its exact parent label.
            unprocessed = dm & ~(dm << 1)
            dest_labels = codes[dk]
            parent = np.zeros(len(m), np.uint64)
            seen = np.zeros(len(m), np.uint32)
            for _ in range((w + 1) // 2):
                if not unprocessed.any():
                    break
                bit = unprocessed & -unprocessed
                unprocessed ^= bit
                # A destination site j < w-1 comes from source site j+1.
                # At the newest site the label will be overwritten by 15.
                r = np.bitwise_count(starts & ((bit << 2) - np.uint32(1)))
                shift = (4 * (np.maximum(r, 1) - 1)).astype(np.uint64)
                p = ((tags >> shift) & 15).astype(np.uint32)
                if q:
                    touched = ((join >> p) & 1) != 0
                    p[(bit == newest) | touched] = 15
                p[bit == 0] = 0
                d = (dest_labels & 15) * 4
                prev = (parent >> d) & 15
                if np.any((prev != 0) & (prev != p)):
                    raise ValueError("invented connection")
                parent |= p.astype(np.uint64) << d
                seen |= np.uint32(1) << p
                dest_labels >>= 4
            if np.any(unprocessed) or np.any((dest != 0) & ((seen & need) != need)):
                raise ValueError("lost a block")
            checked += len(dest)
    if checked != 2 * (s.shape[1] - 1):
        raise ValueError("incomplete audit")
    return checked


def dyadic_parts(bits):
    """Return exact mantissa and exponent+150, including subnormal values."""
    raw = (bits >> np.uint32(23)) & np.uint32(255)
    mantissa = (bits & np.uint32((1 << 23) - 1)).astype(np.uint64) + np.where(
        raw != 0, np.uint64(1 << 23), np.uint64(0)
    )
    return mantissa, np.maximum(raw, 1).astype(np.int16)


def lower_term(bits, ids, factor, parent_exponent, rhs, shift):
    """A uint64 lower bound on factor*x[ids] in a row's dyadic unit.

    Positive shifts are exact, with saturation at rhs. Negative shifts
    are exact floor division by a power of two. All intermediates are bounded.
    """
    mantissa, exponent = dyadic_parts(bits[ids])
    term = np.uint64(factor) * mantissa
    delta = exponent - parent_exponent + shift
    left_shift = np.clip(delta, 0, 63).astype(np.uint64)
    threshold = rhs >> left_shift
    left = np.minimum(term, threshold) << left_shift
    np.copyto(left, rhs, where=term > threshold)
    right_shift = np.clip(-delta, 0, 64).astype(np.uint64)
    right = term >> np.minimum(right_shift, np.uint64(63))
    right[right_shift >= 64] = 0
    return np.where(delta >= 0, left, right)


def verify_dyadic(x, s, w, seed, rate, cuts):
    """Prove Q(1/rate)x >= x using exact integer lower bounds on every row."""
    p, q = rate.numerator, rate.denominator
    if not (p > 0 and q > 0):
        raise ValueError("nonpositive rate")
    shift = 63 - p.bit_length() - 24
    if (
        shift < 0
        or max(p, q) * ((1 << 24) - 1) >= 1 << 64
        or p * ((1 << 24) - 1) * (1 << shift) >= 1 << 63
    ):
        raise ValueError("integer arithmetic bounds")
    n = s.shape[1]
    if x.dtype != np.float32 or x.shape != (n,):
        raise ValueError("witness shape or type")
    bits = x.view(np.uint32)
    if bits[0] != 0 or bits[seed] == 0:
        raise ValueError("sink or seed weight")
    for i in range(0, n, 65536):
        b = bits[i : i + 65536]
        if np.any(b >> np.uint32(31)) or np.any(((b >> np.uint32(23)) & 255) == 255):
            raise ValueError("negative or nonfinite witness")
    if (
        cuts.shape != (w + 1,)
        or cuts.dtype.kind not in "iu"
        or cuts[0] != 1
        or cuts[-1] != n
        or np.any(cuts[1:] < cuts[:-1])
    ):
        raise ValueError("invalid vacant bands")
    long_rows = 0
    for a, b in pairwise(cuts):
        for i in range(a, b, 65536):
            sl = slice(i, min(i + 65536, b))
            empty = s[0, sl]
            if np.any(empty >= a):
                raise ValueError("vacant edge does not descend")
            mantissa, parent_exponent = dyadic_parts(bits[sl])
            rhs = (np.uint64(p) * mantissa) << np.uint64(shift)
            lower = lower_term(bits, s[1, sl], q, parent_exponent, rhs, shift)
            np.minimum(lower, rhs, out=lower)
            part = lower_term(bits, empty, p, parent_exponent, rhs, shift)
            lower += np.minimum(part, rhs - lower)
            short = lower == rhs
            if short.all():
                continue
            ids = i + np.flatnonzero(~short)
            parent_exponent = parent_exponent[~short]
            rhs = rhs[~short]
            lower = np.zeros(len(ids), np.uint64)
            long_rows += len(ids)
            for _ in range(w):
                part = lower_term(bits, s[1, ids], q, parent_exponent, rhs, shift)
                lower += np.minimum(part, rhs - lower)
                ids = s[0, ids]
                if not ids.any():
                    break
            if ids.any():
                raise ValueError("vacant chain too long")
            if not (lower == rhs).all():
                raise ArithmeticError("exact dyadic row certificate failed")
    return long_rows, shift


def fingerprint(name, array):
    digest = hashlib.sha256(memoryview(array).cast("B")).hexdigest()
    print(name, digest, file=sys.stderr, flush=True)


def compute():
    """Audit the graph and prove Q(1/rate)v >= v by exact integer bounds."""
    start = time.perf_counter()
    print("begin setup", WIDTH, BUDGET, TRAIN_WIDTH, WARM_STEPS, STEPS, flush=True, file=sys.stderr)
    table, s, seed, cuts, warm, tail = propose_graph(WIDTH, BUDGET, TRAIN_WIDTH, WARM_STEPS)
    for array in (*table, s, cuts):
        array.setflags(write=False)
    del array
    print(
        "live states",
        s.shape[1] - 1,
        "setup seconds",
        time.perf_counter() - start,
        file=sys.stderr,
        flush=True,
    )
    for name, array in zip(("masks", "base", "delta", "codes", "cuts", "graph"), (*table, cuts, s)):
        fingerprint(name, array)
    checked = audit(table, s, seed, WIDTH)
    del table, array
    print(
        "audited state/choice pairs",
        checked,
        "at seconds",
        time.perf_counter() - start,
        file=sys.stderr,
        flush=True,
    )
    x = iterate(s, seed, cuts, STEPS, tail, initial=warm)
    del warm
    x.setflags(write=False)
    candidate = LOWER
    long_rows, shift = verify_dyadic(x, s, WIDTH, seed, Fraction(candidate), cuts)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    print(
        "verified exact dyadic",
        candidate,
        "expanded rows",
        long_rows,
        "row normalization shift",
        shift,
        "seconds",
        time.perf_counter() - start,
        "peak RSS bytes",
        peak,
        file=sys.stderr,
        flush=True,
    )
    fingerprint("weights", x)
    return candidate


if __name__ == "__main__":
    # Voege and Guttmann (2003) prove the cited upper bound 5.9047.
    print(json.dumps({"interval": [compute(), "5.9047"]}))
