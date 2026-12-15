# SPDX-License-Identifier: Apache-2.0
"""Certified lower bound for the growth constant of fixed polycubes.

Read sites of the integer graph with jumps 1, 25 and 31. Check both
decisions from every live state and prove q T x >= p x on exact dyadic
weights. The injection into fixed polycubes is in README.md.
"""

# This version adapts Ajaypal260 #285166 (e7a1452999b9b2b9f745864d5590c48e791ea4e1).
# https://github.com/lefttosolve2/open-math-agents/pull/285166
# New here are six runs, a budget depending on direct links, shared lists
# of partitions, memory reuse and improvement of vacancy moves as well.
# Earlier change notices follow.
# Modified from TheBeems #277188 (a994bb2b71c0ab5e90c64949d03a407dd6fc84e5):
# https://github.com/lefttosolve2/open-math-agents/pull/277188
# Replaced closure by direct enumeration and added continuation-guided
# transition selection. Retained the literal audit and dyadic row tests.
# Modified from MoistGavin #267557 (4567f4d05edba8646aad091eef0309f2b365b863):
# https://github.com/lefttosolve2/open-math-agents/pull/267557
# MoistGavin adapted code from futurum-dev #227665. The exact integer
# row test was inspired by meowalka's polyhex #260568.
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

from fractions import Fraction
import hashlib
import json
import math
import resource
import sys
import time
import numpy as np


A = 25  # second step of the cylinder
B = 31  # third step of the cylinder = length of the boundary word
MAX_RUNS = 6  # key layout: label nibbles are reserved for runs 2..MAX_RUNS
TEMP_LIMIT = 17  # Fallback for temporary words outside the live table
ROW_COUNT = 115169205
PILOTS = (38, 38)
STEPS = 85  # power iterations of the proposal
CLAIM_LO = "7.433337"  # certified lower end
PUBLISHED_HI = "9.3835"  # Barequet and Shalah, Algorithmica 84 (2022)
U64 = np.uint64

T0 = time.monotonic()


def trace(*parts):
    print(
        round(time.monotonic() - T0, 2),
        resource.getrusage(0).ru_maxrss,
        "KiB",
        *parts,
        file=sys.stderr,
        flush=True,
    )


def fingerprint(label, arr):
    print(label, hashlib.sha256(memoryview(arr).cast("B")).hexdigest(), file=sys.stderr, flush=True)


def label_bits(b):
    """Number of bits reserved for the labels after the first run."""
    return 4 * (min((b + 1) // 2, MAX_RUNS) - 1)


# ---------------------------------------------------------------------------
# Decode keys and perform a literal step independently of the proposal.
def decode_blocks(keys, b, run_limit, shift):
    """Return the literal contact bitsets, in increasing order of label.

    The high bits encode occupied positions, oldest first at bit zero.
    The first run has label 1. Successive low nibbles encode the other
    labels. A run contributes all its sites to its label's bitset.
    """
    m = keys >> np.uint64(shift)
    if np.any(m >> np.uint64(b)):
        raise ValueError("occupied position outside the boundary")
    remaining = m.astype(np.uint32 if b < 32 else np.uint64)
    fields = keys & np.uint64((1 << shift) - 1)
    label = np.ones(len(keys), dtype=np.uint8)
    blocks = np.zeros((run_limit + 1, len(keys)), dtype=remaining.dtype)
    col = np.arange(len(keys), dtype=np.intp)
    for _ in range(run_limit):
        # Isolate the first occupied position and the first vacancy after it.
        # Their difference selects every position of the intervening run.
        first = remaining & -remaining
        vacancy = ~remaining & -first
        end = vacancy & -vacancy
        run = end - first
        if np.any((first != 0) & ((label == 0) | (label > run_limit))):
            raise ValueError("invalid run label")
        blocks[np.where(first != 0, label, 0), col] |= run
        remaining ^= run
        label = (fields & np.uint64(15)).astype(np.uint8)
        fields >>= np.uint64(4)
    if np.any(remaining):
        raise ValueError("too many runs")
    return blocks[1:]


def exact_blocks(source, choice, a, b):
    """Join via positions 0, b-a, b-1, then shift the surviving contacts."""
    shifted = source >> 1
    singleton = source == 1
    if not choice:
        return shifted, ~singleton.any(axis=0)
    neighbours = (1 << (b - 1)) | (1 << (b - a)) | 1
    joining = (source & neighbours) != 0
    joined = np.bitwise_or.reduce(np.where(joining, shifted, 0), axis=0)
    joined |= 1 << (b - 1)
    blocks = np.concatenate((np.where(joining, 0, shifted), joined[None, :]))
    return blocks, ~(singleton & ~joining).any(axis=0)


# ---------------------------------------------------------------------------
# The proposal code up to `check_ids` is a search heuristic. It only
# produces the arrays (keys, successor IDs, vector) that are checked later.
# The proposal table is indexed by a restricted-growth word on occupied runs.
# This compresses the search only. Before the independent audit, expand the
# proposed states to the ordinary mask and nibbles read by decode_blocks().
W = [()]
for nrun in range(MAX_RUNS + 1):
    W += [row + (k,) for row in W if len(row) == nrun for k in range(1, max(row, default=0) + 2)]
NUMBER = {w: i for i, w in enumerate(W)}
PACKED = np.array([sum(t << (4 * j) for j, t in enumerate(w[1:])) for w in W], dtype=np.uint64)
RID_BITS = 11
if len(W) > (1 << RID_BITS):
    raise ValueError("increase run index width")


def canonical(row):
    seen = {}
    return NUMBER[tuple(seen.setdefault(c, len(seen) + 1) for c in row)]


def rules():
    # t[oldest occupied, oldest run lost, newest occupied,
    #   run number of middle contact or 0, run word].
    t = np.zeros((2, 2, 2, MAX_RUNS + 1, len(W)), np.uint16)
    empty = np.zeros((2, len(W)), np.uint16)
    lengths = np.array([len(w) for w in W], np.uint8)
    erase = np.zeros((MAX_RUNS + 1, len(W)), np.uint16)
    for i, row in enumerate(W[1:], 1):
        for j, c in enumerate(row):
            if row.count(c) > 1:
                erase[j, i] = canonical(row[:j] + row[j + 1 :])
        if len(row) > MAX_RUNS:
            continue
        empty[0, i] = i
        empty[1, i] = erase[0, i]
        for first in (0, 1):
            for drop in range(first + 1):
                for last in (0, 1):
                    for mid in range(len(row) + 1):
                        joined = set()
                        if first:
                            joined.add(row[0])
                        if last:
                            joined.add(row[-1])
                        if mid:
                            joined.add(row[mid - 1])
                        new = tuple(0 if c in joined else c for c in row[drop:])
                        if not last:
                            new += (0,)
                        t[first, drop, last, mid, i] = canonical(new)
    return t, empty, lengths, erase


OCC, VAC, LENGTH, ERASE = rules()

# Row r lists limits for 1 through r distinct blocks.
BUDGET = [
    (0,),
    (19,),
    (19, 19),
    (19, 19, 19),
    (18, 18, 18, 18),
    (18, 18, 18, 18, 18),
    (17, 17, 18, 18, 19, 20),
]


def limit(row):
    runs = len(row)
    count = max(row, default=0)
    if runs > MAX_RUNS or not runs:
        return TEMP_LIMIT
    return BUDGET[runs][count - 1]


MAX_SCORE = np.asarray([max(s) for s in BUDGET] + [0], np.uint8)
SCORE_LIMIT = np.array([limit(w) for w in W], dtype=np.uint8)


def cost(x):
    """Count remembered sites with credit for up to two distance-25 pairs."""
    pairs = np.bitwise_count(x & (x >> A))
    return np.bitwise_count(x) - np.minimum(pairs, 2) + (pairs == 0)


def starts(m):
    return m & ~(m << 1)


def keep_selected(m, ids):
    # Discard one contact at a time while over budget.
    # When there are too many runs, try erasing a redundant singleton.
    for _ in range(32):
        runs = LENGTH[ids]
        over = np.flatnonzero((runs > MAX_RUNS) | (cost(m) + 2 * runs > SCORE_LIMIT[ids]))
        if not len(over):
            break
        x = m[over]
        r = ids[over]
        must_erase_run = runs[over] > MAX_RUNS
        candidates = starts(x)
        unfilled = np.ones(len(over), bool)
        for j in range(MAX_RUNS + 1):
            first = candidates & -candidates
            longer = (first & (x >> 1)) != 0
            single = ERASE[j, r]
            take = unfilled & np.where(longer, ~must_erase_run, single != 0)
            x[take] ^= first[take]
            r = np.where(take & ~longer, single, r)
            unfilled &= ~take
            if not unfilled.any():
                break
            candidates ^= first
        m[over] = np.where(unfilled, 0, x)
        ids[over] = np.where(unfilled, 0, r)
    if np.any((LENGTH[ids] > MAX_RUNS) | (cost(m) + 2 * LENGTH[ids] > SCORE_LIMIT[ids])):
        raise ValueError("unfinished trimming")
    return m, ids


def images(keys, a, b):
    mask = keys >> RID_BITS
    ids = (keys & ((1 << RID_BITS) - 1)).astype(np.uint16)
    first = (mask & 1).astype(np.uint8)
    drop = ((mask & 3) == 1).astype(np.uint8)
    last = (mask >> (b - 1)).astype(np.uint8)
    mid = np.bitwise_count(starts(mask) & ((2 << (b - a)) - 1))
    mid *= ((mask >> (b - a)) & 1).astype(np.uint8)
    vacant = vacancy(mask, ids)
    occupied = OCC[first, drop, last, mid, ids]
    newmask = (mask >> 1) | (1 << (b - 1))
    newmask, occupied = keep_selected(newmask, occupied)
    return vacant, (newmask << RID_BITS) | occupied


def masks(b):
    """Generate the nonempty support masks in numerical order."""
    current = np.zeros(1, np.uint32)
    digits = np.array([0, 1], dtype=np.uint32)
    for _ in range(b):
        z = ((current[:, None] << 1) | digits).ravel()
        r = np.bitwise_count(starts(z))
        # A direct link may appear later, so reserve the unpenalized cost.
        ok = (
            np.bitwise_count(z) - np.minimum(np.bitwise_count(z & (z >> A)), 2) + 2 * r
            <= MAX_SCORE[r]
        )
        current = z[ok & (r <= MAX_RUNS)]
    return current[1:]


def catalog(a, b):
    """Share the list of admissible partitions across masks with the same tests."""
    support = masks(b)
    tags = np.zeros(len(support), np.uint8)
    pair = np.zeros((MAX_RUNS + 1, MAX_RUNS + 1), np.uint16)
    conflict = np.zeros(len(W), np.uint16)
    pos = 0
    for j in range(2, MAX_RUNS + 1):
        for i in range(1, j):
            pair[i, j] = 1 << pos
            for wid, row in enumerate(W):
                if len(row) >= j and row[i - 1] != row[j - 1]:
                    conflict[wid] |= 1 << pos
            pos += 1
    lookup = {}
    groups = [np.zeros(0, np.uint16)]
    shared = {}
    for lo in range(0, len(support), 65536):
        m = support[lo : lo + 65536]
        start = starts(m)
        runs = np.bitwise_count(start)
        score = cost(m) + 2 * runs
        required = np.zeros(len(m), np.uint32)
        links = m & (m >> a)
        for j in range(b - a):
            take = np.flatnonzero(links & (1 << j))
            x = start[take]
            first = np.bitwise_count(x & ((2 << j) - 1))
            last = np.bitwise_count(x & ((2 << (a + j)) - 1))
            required[take] |= pair[first, last]
        signatures = (runs.astype(np.uint32) << 21) | (score.astype(np.uint32) << 15) | required
        unique, inverse = np.unique(signatures, return_inverse=True)
        index = np.empty(len(unique), np.uint8)
        for k, val in enumerate(unique):
            key = int(val)
            if key not in lookup:
                r, limit, edges = key >> 21, (key >> 15) & 63, key & 32767
                rows = np.flatnonzero(
                    (LENGTH == r) & (SCORE_LIMIT >= limit) & ((conflict & edges) == 0)
                )
                if len(rows):
                    # Distinct score and edge tests can allow the same list.
                    packed = rows.astype(np.uint16)
                    signature = packed.tobytes()
                    if signature not in shared:
                        if len(groups) >= 256:
                            raise ValueError("profile overflow")
                        shared[signature] = len(groups)
                        groups.append(packed)
                    lookup[key] = shared[signature]
                else:
                    lookup[key] = 0
            index[k] = lookup[key]
        tags[lo : lo + len(m)] = index[inverse]
    lengths = np.asarray([len(v) for v in groups], np.int32)
    base = np.cumsum(lengths, dtype=np.int32) - lengths
    keep = tags != 0
    keys = support[keep]
    labels = tags[keep]
    n = int(lengths[labels].sum()) + 1
    print(
        "support masks",
        len(keys),
        "profiles",
        sum(bool(i) for i in lookup.values()),
        "distinct lists",
        len(groups) - 1,
        "live rows",
        n - 1,
        file=sys.stderr,
        flush=True,
    )
    return n, (keys, labels, lengths, base, np.concatenate(groups))


def unpack(table, catalogue):
    """Restore the sorted keys into space also used for a pair of pilot vectors."""
    support, labels, lengths, base, words = catalogue
    table[0] = 0
    row = 1
    for lo in range(0, len(support), 8192):
        l = labels[lo : lo + 8192]
        count = lengths[l]
        ends = np.cumsum(count, dtype=np.int32)
        ranks = np.repeat(np.arange(len(l), dtype=np.int32), count)
        high = support[lo + ranks].astype(np.uint64)
        slots = base[l] - ends + count
        idx = np.arange(len(ranks), dtype=np.int32) + slots[ranks]
        table[row : row + len(ranks)] = (high << RID_BITS) | words[idx]
        row += len(ranks)
    if row != len(table):
        raise ValueError("wrong table size")


def vacancy(mask, ids):
    """Shift without joining. Loss of a direct link may require further trimming."""
    drop = ((mask & 3) == 1).astype(np.uint8)
    free = VAC[drop, ids]
    m = np.where(free != 0, mask >> 1, U64(0))
    m, free = keep_selected(m, free)
    return (m << RID_BITS) | free


def transitions(table, s, a, b, chunk=32768):
    s[0, 0] = 0
    for lo in range(1, len(table), chunk):
        sl = slice(lo, lo + chunk)
        keys = table[sl]
        dest = images(keys, a, b)
        for choice, goal in enumerate(dest):
            at = np.minimum(len(table) - 1, np.searchsorted(table, goal))
            if not np.array_equal(goal, table[at]):
                raise ValueError("missing transition")
            s[choice, sl] = at


def preferences(m, ids, rows, table, v):
    """Try legal ways to shorten runs or forget an entire redundant run."""
    n = len(table)
    best = v[rows]
    score = cost(m).astype(np.int16) + 2 * LENGTH[ids]
    excess = np.maximum(1, score - SCORE_LIMIT[ids]).astype(np.uint64)

    def consider(y, r, where, trim=False):
        which = np.flatnonzero(where)
        if not len(which):
            return
        x, p = y[which], r[which]
        if trim:
            x, p = keep_selected(x, p)
        z = (x << RID_BITS) | p
        found = np.minimum(n - 1, np.searchsorted(table, z))
        found = np.where(table[found] == z, found, 0)
        accept = v[found] > best[which]
        dest, inds = which[accept], found[accept]
        best[dest] = v[inds]
        rows[dest] = inds

    rem = m
    for j in range(MAX_RUNS + 1):
        u = rem & -rem
        e = ~rem & -u
        end = e & -e
        run = end - u
        # Remove an entire run if it has another representative.
        z = ERASE[j, ids]
        consider(m ^ run, z, (u != 0) & (z != 0), trim=True)
        # Remove enough sites at either end of a single run.
        ok = ((end >> excess) > u) & (LENGTH[ids] <= MAX_RUNS)
        consider(m ^ ((u << excess) - u), ids, ok)
        consider(m ^ (end - (end >> excess)), ids, ok)
        # Shave just one site, then apply the original greedy rule.
        ok = (end > 2 * u) & (LENGTH[ids] <= MAX_RUNS) & (excess > 1)
        consider(m ^ u, ids, ok, trim=True)
        consider(m ^ (end >> 1), ids, ok, trim=True)
        rem ^= run
    return rows


def restore_vacancies(table, s, scores, chunk=32768):
    """Set the vacancy policy in reverse order, reading only earlier scores."""
    changed = total = 0
    for end in range(len(table), 1, -chunk):
        lo = max(1, end - chunk)
        sl = slice(lo, end)
        keys = table[sl]
        mask = keys >> RID_BITS
        ids = (keys & ((1 << RID_BITS) - 1)).astype(np.uint16)
        drop = ((mask & 3) == 1).astype(np.uint8)
        raw = VAC[drop, ids]
        proposal = vacancy(mask, ids)
        m = mask >> 1
        needs = np.flatnonzero((raw != 0) & ((proposal >> RID_BITS) != m))
        at = np.searchsorted(table, proposal)
        if (table[at] != proposal).any():
            raise ValueError("missing vacancy")
        if len(needs):
            rows = preferences(m[needs], raw[needs], at[needs], table, scores)
            changed += np.count_nonzero(rows != at[needs])
            total += len(rows)
            at[needs] = rows
        if np.any(at >= np.arange(lo, end)):
            raise ValueError("vacancy must read earlier rows")
        s[0, sl] = at
    s[0, 0] = 0
    trace("revised vacancies", changed, "of", total)


def improve(table, s, v, a, b, chunk=32768):
    """Reconsider every trimmed occupied transition, maximizing a pilot score."""
    n = len(table)
    changed = 0
    for i in range(1, n, chunk):
        sl = slice(i, i + chunk)
        keys = table[sl]
        old = s[1, sl]
        mask = keys >> RID_BITS
        m = (mask >> 1) | (1 << (b - 1))
        idx = np.flatnonzero(m != table[old] >> RID_BITS)
        if not len(idx):
            continue
        mask = mask[idx]
        ids = (keys[idx] & ((1 << RID_BITS) - 1)).astype(np.uint16)
        first = (mask & 1).astype(np.uint8)
        drop = ((mask & 3) == 1).astype(np.uint8)
        last = (mask >> (b - 1)).astype(np.uint8)
        mid = np.bitwise_count(starts(mask) & ((2 << (b - a)) - 1))
        mid *= ((mask >> (b - a)) & 1).astype(np.uint8)
        ids = OCC[first, drop, last, mid, ids]
        m = m[idx]
        rows = old[idx]
        rows = preferences(m, ids, rows, table, v)
        changed += np.count_nonzero(old[idx] != rows)
        old[idx] = rows
    return changed


def propose_graph(a, b, chunk=65536):
    n, cat = catalog(a, b)
    if n != ROW_COUNT + 1:
        raise ValueError("unexpected row count")
    table = np.empty(n, np.uint64)
    unpack(table, cat)
    s = np.zeros((2, n), np.int32)
    transitions(table, s, a, b)
    firsts = np.array([1 << (j + RID_BITS) for j in range(b)], np.uint64)
    cuts = np.append(np.searchsorted(table, firsts), n).astype(np.int64)
    seed = int(cuts[-2])
    trace("initial graph", seed)
    for iteration, steps in enumerate(PILOTS):
        # The word table is disposable. Temporarily use its bytes for both
        # pilot vectors, then store the result in the vacancy row.
        view = table.view(np.float32).reshape(2, n)
        x, _ = iterate(s, seed, cuts, steps, view)
        scores = s[0].view(np.float32)
        scores[:] = x
        del x, view
        unpack(table, cat)
        if iteration + 1 == len(PILOTS):
            del cat
        trace("rebuilt keys", iteration)
        changed = improve(table, s, scores, a, b)
        trace("rerouted", changed)
        restore_vacancies(table, s, scores)
        del scores
    for i in range(0, n, chunk):
        keys = table[i : i + chunk]
        keys[:] = ((keys >> RID_BITS) << label_bits(b)) | PACKED[keys & ((1 << RID_BITS) - 1)]
    return table, s, seed, cuts


def iterate(s, seed, cuts, iters, work=None):
    """Propose nonnegative weights by summing vacancy prefixes in band order."""
    if work is None:
        x = np.empty(s.shape[1], np.float32)
        y = np.empty_like(x)
    else:
        x, y = work
    x.fill(1)
    y[0] = x[0] = 0
    spans = [
        slice(i, min(i + 131072, hi))
        for lo, hi in zip(cuts[:-1], cuts[1:])
        for i in range(lo, hi, 131072)
    ]
    for step in range(iters):
        for sl in spans:
            y[sl] = x[s[1, sl]] + y[s[0, sl]]
        estimate = float(y[seed]) / float(x[seed])
        if (step + 1) % 16 == 0 or step + 1 == iters:
            y *= math.ldexp(1.0, -math.frexp(float(y[seed]))[1])
        x, y = y, x
    return x, estimate


# ---------------------------------------------------------------------------
# Soundness-critical checks of the final arrays.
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


def audit(table, s, seed, a, b):
    """Soundness-critical audit of both literal boundary updates for every live state."""
    n = s.shape[1]
    run_limit = min((b + 1) // 2, MAX_RUNS)
    shift = label_bits(b)
    check_ids(s, n, seed)
    if (
        not 1 < a < b
        or not 3 <= b <= 40
        or shift + b > 64
        or table.dtype != np.uint64
        or table.shape != (n,)
    ):
        raise ValueError("encoding range")
    initial = decode_blocks(table[np.array([0, seed])], b, run_limit, shift)
    if initial[:, 0].any() or np.bitwise_or.reduce(initial[:, 1]) != 1 << (b - 1):
        raise ValueError("seed or sink word")

    checked = 0
    for i in range(1, n, 32768):
        sl = slice(i, min(i + 32768, n))
        source = decode_blocks(table[sl], b, run_limit, shift)
        if not source.any(axis=0).all():
            raise ValueError("invalid source word")
        for choice in (0, 1):
            exact, legal = exact_blocks(source, choice, a, b)
            targets = s[choice, sl]
            live = targets != 0
            if np.any(live & ~legal):
                raise ValueError("edge survives illegal update")
            dest = decode_blocks(table[targets[live]], b, run_limit, shift)
            exact = exact[:, live]
            # Each retained block must be a subset of some exact output block.
            # In particular no retained bit can be absent from the exact output.
            for block in dest:
                if not ((block & ~exact) == 0).any(axis=0).all():
                    raise ValueError("invented contact or connection")
            # Every exact output block still needs a representative.
            retained = np.bitwise_or.reduce(dest, axis=0)
            if np.any((exact != 0) & ((exact & retained) == 0)):
                raise ValueError("lost exact block")
            checked += sl.stop - sl.start
    if checked != 2 * (n - 1):
        raise ValueError("incomplete audit")
    return checked


def verify(x, s, b, seed, rate, cuts):
    """Verify a rational subeigenvector using only integers."""
    n = s.shape[1]
    check_ids(s, n, seed)
    if cuts.shape != (b + 1,) or cuts[0] != 1 or cuts[-1] != n or np.any(cuts[:-1] > cuts[1:]):
        raise ValueError("bands must cover every live state")
    if x.shape != (n,) or x.dtype != np.float32:
        raise ValueError("witness shape")
    # The 32-bit patterns define exact weights m * 2**(e-150).
    raw = x.view(np.uint32)
    if raw[0] or not raw[seed] or int(raw.max()) >= 255 << 23:
        raise ValueError("invalid witness bits")
    p, q = rate.numerator, rate.denominator
    shift = 16
    if not (0 < q < p and (p << (24 + shift)) < (1 << 63)):
        raise ValueError("coefficient size")

    def parts(ids):
        bits = raw[ids]
        e = (bits >> 23).astype(np.int16)
        m = ((bits & 0x7FFFFF) + ((e != 0).astype(np.uint32) << 23)).astype(np.uint64)
        return m, np.maximum(e, 1)

    def deduct(remaining, exponent, factor, ids):
        # Each contribution is rounded down in row units and capped
        # at what remains. The cap is applied before the left shift.
        m, e = parts(ids)
        diff = e - exponent + shift
        right = np.minimum(63, np.maximum(0, -diff)).astype(np.uint64)
        left = np.minimum(63, np.maximum(0, diff)).astype(np.uint64)
        v = (m * factor) >> right
        enough = v > (remaining >> left)
        v[enough] = 0
        return np.where(enough, U64(0), remaining - (v << left))

    full = 0
    for lo, hi in zip(cuts[:-1], cuts[1:]):
        for i in range(lo, hi, 65536):
            sl = slice(i, min(i + 65536, hi))
            empty = s[0, sl]
            if np.any(empty >= lo):
                raise ValueError("vacancy did not decrease band")
            m, e = parts(sl)
            target = (p * m) << shift
            first = deduct(target, e, q, s[1, sl])
            need = deduct(first, e, p, empty) != 0
            if not need.any():
                continue
            remain, ex, ids = first[need], e[need], empty[need]
            full += len(ids)
            for _ in range(b - 1):
                remain = deduct(remain, ex, q, s[1, ids])
                if not remain.any():
                    break
                ids = s[0, ids]
            if remain.any():
                raise ArithmeticError("row certificate failed")
    return full


def main():
    """Soundness-critical orchestration. Audit the graph and verify the row test before printing."""
    start = time.perf_counter()
    if (A, B, MAX_RUNS) != (25, 31, 6):
        raise ValueError("wrong cylinder")
    table, s, seed, cuts = propose_graph(A, B)
    for array in (table, s, cuts):
        array.setflags(write=False)
    del array
    print(
        "live states", s.shape[1] - 1, "setup seconds", time.perf_counter() - start, file=sys.stderr
    )
    fingerprint("table", table)
    fingerprint("graph", s)
    fingerprint("cuts", cuts)
    checked = audit(table, s, seed, A, B)
    del table
    print(
        "audited state/choice pairs",
        checked,
        "at seconds",
        time.perf_counter() - start,
        file=sys.stderr,
    )
    x, estimate = iterate(s, seed, cuts, STEPS)
    print("approximate rate", estimate, "at seconds", time.perf_counter() - start, file=sys.stderr)
    x.setflags(write=False)
    fingerprint("weights", x)
    long_rows = verify(x, s, B, seed, Fraction(CLAIM_LO), cuts)
    if not Fraction(CLAIM_LO) < Fraction(PUBLISHED_HI):
        raise ValueError("empty interval")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    print(
        "verified",
        CLAIM_LO,
        "expanded rows",
        long_rows,
        "seconds",
        time.perf_counter() - start,
        "peak RSS bytes",
        peak,
        file=sys.stderr,
    )
    print(json.dumps({"interval": [CLAIM_LO, PUBLISHED_HI]}))


if __name__ == "__main__":
    main()
