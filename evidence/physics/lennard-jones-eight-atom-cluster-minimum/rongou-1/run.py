#!/usr/bin/env python3
"""Lennard-Jones octamer in R^3. SPDX-License-Identifier: Apache-2.0.

Modified from #257145 and #244105. Their weighted Gram proof and most of
the exact checking and proposal machinery are retained. Changes include
a larger sublevel for the entire reserved tree, new stored witnesses, a
different Gram shift, signed one-bond estimates on a large ball, a sharper
inner convexity bound and a 240-place enclosure. See README.md for details.

Execute with python3 -I run.py. Only the Python standard library and NumPy
are used. The checker unpacks the source strings and data to a temporary
directory and checks a manifest. Approximate iterations propose integer
multipliers. Every split, exclusion, localization and energy inequality is
checked with integers and fractions. No floating point margin establishes
a result. Diagnostics go to stderr and the last line on stdout is JSON.
"""

import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'   # one core: no BLAS threads
import base64, contextlib, gzip, hashlib, json, lzma, runpy, sys, tempfile, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

T0 = F('19.82148')               # domain level of the global tree
T = F('19.821486')       # target level (reserved class, localisation)
C = F('3.6839041681')            # incident budget checked using T and the seven-body bound
Q, S, H = F('.699'), F('1.94'), F('7.6')
RESERVED = '008030508cc4a872'    # the graph class of the minimiser's marked pairs
MARGIN = 1e-6                    # float margin required of a proposal
LADDERS = {   # (iterations, start) tried in order; a leaf starts at the entry recorded for it in DATA
    'g': ((60, 'typ'), (120, 'typ'), (230, 'typ'), (460, 'def'), (460, 'typ'), (900, 'typ'), (900, 'def'),
          (1800, 'typ'), (1800, 'def')),
    'n': ((60, 'typ'), (120, 'typ'), (230, 'typ'), (230, 'protofix'), (460, 'proto'), (460, 'def'),
          (900, 'proto'), (900, 'typ'), (900, 'def'), (1800, 'proto'), (1800, 'typ'))}
EXACT_BELOW = 1e-4               # float margins below this are also checked exactly before acceptance
RETRIES = 3                      # perturbed restarts at a leaf's own ladder entry
MAX_SPLITS = 14
START = time.monotonic()


def log(*a):
    print('[%5.1fs]' % (time.monotonic() - START), *a, file=sys.stderr, flush=True)


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def blob(name):
    return lzma.decompress(base64.b85decode(DATA[name]))


def restore(path, text):
    """The file's bytes. Python source cannot hold CR characters, so CRLF records which lines of the
    package's files end in CR LF: all of them, or a list of line numbers."""
    which, lines = CRLF.get(path, ()), text.split('\n')
    return ''.join(line + ('\r\n' if which == 'all' or n in which else '\n')
                   for n, line in enumerate(lines[:-1], 1)).encode('utf-8') + lines[-1].encode('utf-8')


def unpack(root):
    """Write the checker package. Each file must match its SHA-256 in PINS (the proof package's files)."""
    files = {path: restore(path, text) for path, text in SOURCES.items()}
    files['path/rays.json'] = blob('rays')
    need(set(files) == set(PINS), 'file list')
    for path, raw in files.items():
        need(hashlib.sha256(raw).hexdigest() == PINS[path], 'pinned file ' + path)
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_bytes(raw)
    # The seven-atom tree is pinned by the SHA-256 of its JSON (gzip headers carry no information).
    seven = blob('seven')
    need(hashlib.sha256(seven).hexdigest() == SEVEN_JSON_SHA256, 'pinned seven-atom tree')
    (root / 'seven').mkdir(exist_ok=True)
    (root / 'seven/seven.json.gz').write_bytes(gzip.compress(seven, mtime=0))


# ---------------------------------------------------------------- trees (exact boxes)

def varints(raw):
    out, v, shift = [], 0, 0
    for b in raw:
        v |= (b & 127) << shift
        shift += 7
        if b < 128:
            out.append((v >> 1) ^ -(v & 1))
            v, shift = 0, 0
    need(shift == 0, 'truncated varint')
    return out


def decode_tree(name, keys, orbit, caps):
    """Rebuild the tree shape and every leaf box exactly, as frontier/audit7.py will.

    Returns (data, leaves): data[key][word] = [pair, cut] for each split; leaves is a list of
    [key, word, box, group, marked, kind] in preorder. kind is a ladder index, or -1 for a
    leaf whose original integers are stored."""
    pivots = blob(name + '.pivots')
    cuts = iter(varints(blob(name + '.cuts')))
    kinds = blob(name + '.kinds')
    edges = tuple((i, j) for i in range(8) for j in range(i + 1, 8))
    data, leaves, p = {}, [], 0
    for key in keys:
        rows = bytes.fromhex(key)
        marked = tuple((rows[i] >> j) & 1 for i, j in edges)
        root = tuple((S, min(H, F(caps['table'][caps['edgekey'](rows, i, j)] + 1, 100))) if m else (Q, S)
                     for (i, j), m in zip(edges, marked))
        tree = data[key] = {}
        stack = [('', root, orbit['group'](key))]
        while stack:
            word, box, gr = stack.pop()
            k = pivots[p]
            p += 1
            if k == 28:
                leaves.append([key, word, box, gr, marked, None])
                continue
            need(k < 28, 'pivot')
            lo, hi = box[k]
            x = int((lo + hi) * 500000 + F(1, 2)) + next(cuts)
            tree[word] = [k, x]
            a, b, ga, gb = orbit['split'](box, k, F(x, 10**6), gr, not marked[k])
            stack.append((word + 'b', b, gb))
            stack.append((word + 'a', a, ga))
    need(p == len(pivots) and next(cuts, None) is None and len(kinds) == len(leaves), 'tree stream ' + name)
    for leaf, kind in zip(leaves, kinds):
        leaf[5] = -1 if kind == 255 else kind
    return data, leaves


def stored_records(name, count):
    values = varints(blob(name + '.records'))
    need(len(values) == 55 * count, 'record stream ' + name)
    return [[values[f * count + j] for f in range(55)] for j in range(count)]   # stored column by column


# ---------------------------------------------------------------- proposals (floating point)
# Parameter rows v = [M (28 centres), u (8), tau, K, beta, r (8), d (8)].
# Certificate record = [20d (8), 1e5 M (28), 1e5 u (8), 1e5 tau, 1e5 K, 1e5 beta, 1e5 r (8)].

II, JJ = np.triu_indices(8, 1)
EI = np.eye(8)[II] + np.eye(8)[JJ]
I8 = np.eye(8)
CAPF = float(C)
DTAB = np.array([1.35, 1.2, 0.9, 0.5, 0.4])


# Typical multipliers near the minimiser (means over hard leaves of the reserved class; a start only).
PROTO_M = [0.93210, 1.03242, 1.02505, 1.40689, 1.23956, 1.24291, 1.46888, 1.21021, 1.17499, 1.74326,
           1.28738, 1.28726, 2.27256, 0.93344, 2.13627, 2.37682, 1.03004, 1.65026, 2.20798, 1.03187,
           2.41686, 1.55471, 0.21443, 0.21467, 3.40795, 2.06097, 1.86301, 1.85034]
PROTO_REL = [0.63841, 1.08507, 1.09192, 1.43101, 1.5, 1.5, 1.5, 1.43888, 1.43840, 1.38748, 1.16544, 1.25710,
             -0.5, 0.53736, -0.5, -0.5, 0.57873, 1.07293, -0.5, 0.60386, -0.5, 1.04839, -0.44313, -0.41890,
             -0.5, -0.5, -0.5, -0.5]
PROTO_REST = [-0.14131, -0.27643, -0.10496, -0.06114, -0.45818, -0.21719, -0.21564, -1.05444,
              -0.18697, 0.60566, 1.99787, 0, 0, 0, 0, 0, 0, 0, 0.00800]
PROTO_D = [1.75, 1.2, 0.95, 1.0, 0.5, 0.7, 0.7, 0.45]


def seed(lo, hi, kind):
    L, mk = len(lo), lo >= 1.94
    if kind in ('proto', 'protofix'):
        M = np.where(hi - lo > 0.05, lo + np.array(PROTO_REL) * (hi - lo), np.array(PROTO_M))
        return np.c_[M, np.tile(PROTO_REST, (L, 1)), np.tile(PROTO_D, (L, 1))]
    if kind == 'def':
        return np.c_[np.where(mk, (lo + hi) / 2, 1.35), -0.4 + 0.18 * (mk @ EI - mk.sum(1)[:, None] / 4),
                     np.full(L, -0.4), np.full(L, 2.5), np.full(L, 1.8), np.zeros((L, 8)), np.ones((L, 8))]
    d = DTAB[np.minimum(mk @ EI, 4).astype(int)]
    d = d / np.sqrt((d ** 2).mean(1, keepdims=True))
    M = np.where(mk, lo + 0.334 * (hi - lo), np.where(hi - lo > 1.2, 1.15, lo + 0.396 * (hi - lo)))
    return np.c_[M, np.full((L, 8), -0.22), np.full(L, -0.2), np.full(L, 1.0), np.full(L, 2.0),
                 np.zeros((L, 8)), d]


def ascent(lo, hi, level, n, vv, free=True):
    """Preconditioned subgradient ascent of the float leaf score (momentum, RMS scaling)."""
    L, mask = len(lo), lo >= 1.94
    # Step sizes per row (each leaf's computation is independent of the other rows in its batch).
    stepv = np.c_[np.where(mask, 0.041, 0.029),
                  np.tile(np.r_[np.full(8, 0.026), 0.016, 0.064, 0.018, np.full(8, 0.04),
                                np.full(8, 0.022 if free else 0)], (L, 1))]
    best, bestv, mom, mom2 = np.full(L, -1e6), vv.copy(), 0, 0
    z = np.full((L, 28), 0.8)
    G, direct, Rm = np.zeros((L, 8, 8)), np.zeros((L, 8, 8)), np.zeros((L, 8, 8))
    for it in range(n):
        center, vs, ta, K, be, r, d = (vv[:, :28], vv[:, 28:36], vv[:, 36], vv[:, 37:38], vv[:, 38:39],
                                       vv[:, 39:47], vv[:, 47:55])
        a = d * d
        s = a.sum(1, keepdims=True)
        dd = d[:, II] * d[:, JJ]
        weights = dd * dd
        P = I8 - d[:, :, None] * d[:, None, :] / s[:, :, None]
        eta = r[:, II] + r[:, JJ]
        G[:, II, JJ] = center * dd
        G[:, JJ, II] = G[:, II, JJ]
        G0 = P @ G @ P * -0.5
        W = P @ ((vs + ta[:, None])[:, :, None] * P)
        vals, vec = np.linalg.eigh(G0 - W / 2)
        vals = np.maximum(vals[:, -3:], 0)
        X = vec[:, :, -3:] * np.sqrt(vals)[:, None, :]
        Ghat = X @ X.transpose(0, 2, 1)
        dx = np.diagonal(Ghat, axis1=1, axis2=2) / a
        Qhat = dx[:, II] + dx[:, JJ] - 2 * Ghat[:, II, JJ] / dd
        dist = 2 * (G0 * (G0 - W)).sum((1, 2)) - 2 * (vals ** 2).sum(1) - ta * ta - (vs ** 2 * a).sum(1) / s[:, 0]
        A, B, Kw = 1 + eta, be + 2 * eta, K * weights
        z = np.clip(z, 2 / 3, 1.42)
        for _ in range(2 if it else 6):          # Newton steps toward the scalar minimiser
            z3 = z * z * z
            z7 = z3 * z3 * z
            z = np.clip(z - z * (-6 * A + 3 * B * z3 - 2 * Kw * z7 * (z - center))
                        / np.maximum(42 * A - 12 * B * z3 - 2 * Kw * z7 * z, 0.01), 2 / 3, 1.42)
        zc = np.clip(z, lo, hi)

        def w(x):
            x3 = 1 / (x * x * x)
            return x3 * (A * x3 - B) + eta - Kw * (x - center) ** 2
        f, g, h = w(zc), w(hi), w(lo)
        q = np.where(f < g, zc, hi)
        q = np.where(h < np.minimum(f, g), lo, q)
        score = (np.minimum(np.minimum(f, g), h).sum(1) + K[:, 0] * dist + (be[:, 0] - 1) * level
                 - r.sum(1) * CAPF)
        better = score > best
        bestv[better] = vv[better]
        best = np.maximum(score, best)
        err = Ghat - G0
        de = np.diagonal(err, axis1=1, axis2=2)
        y = de * s / a
        b = de.sum(1)[:, None]
        g_ = y - vs
        gbar = (g_ * a).sum(1, keepdims=True) / s
        M1, M2 = Qhat - center, q - center
        direct[:, II, JJ] = M1 * M1 - M2 * M2
        direct[:, JJ, II] = direct[:, II, JJ]
        Rm[:, II, JJ] = M1
        Rm[:, JJ, II] = M1
        ag = a * g_
        da = ((direct @ a[:, :, None])[:, :, 0] - g_ * g_ / s
              - 2 * ((Rm @ ag[:, :, None])[:, :, 0] - gbar * y) / s
              + (ag * g_).sum(1, keepdims=True) / s ** 2 - 2 * (b - ta[:, None]) * y / s)
        da -= (da * a).sum(1, keepdims=True) / s
        q3 = q ** -3
        grad = np.c_[q - Qhat + (g_[:, II] + g_[:, JJ] - gbar + b - ta[:, None]) / s,
                     de - vs * a / s, b[:, 0] - ta, dist - (weights * M2 * M2).sum(1),
                     level - q3.sum(1), (1 - q3) ** 2 @ EI - CAPF, da * d]
        mom = 0.85 * mom + 0.15 * grad
        mom2 = 0.96 * mom2 + 0.04 * grad * grad
        vv = vv + stepv * mom / (np.sqrt(mom2) + 1e-8) * (1 - it / n) ** 1.5
        vv[:, 37] = np.clip(vv[:, 37], 0.04, 25)
        vv[:, 38] = np.clip(vv[:, 38], 1, 3)
        vv[:, 39:47] = np.maximum(vv[:, 39:47], 0)
        if free:
            vv[:, 47:] = np.clip(vv[:, 47:], 0.4, 1.9)
            vv[:, 47:] /= np.sqrt((vv[:, 47:] ** 2).mean(1, keepdims=True))
    return bestv


def to_grid(v):
    g = v.copy()
    g[:, 47:] = np.maximum(np.rint(20 * g[:, 47:]), 1) / 20
    g[:, :47] = np.rint(1e5 * g[:, :47]) / 1e5
    g[:, 37] = np.maximum(g[:, 37], 1e-5)
    g[:, 38] = np.maximum(g[:, 38], 1)
    g[:, 39:47] = np.maximum(g[:, 39:47], 0)
    return g


def propose(lo, hi, level, n, kind, attempt=0, chunk=1024):
    out = np.zeros((len(lo), 55))
    for i in range(0, len(lo), chunk):
        l, h = lo[i:i + chunk], hi[i:i + chunk]
        v = seed(l, h, kind)
        if attempt:      # a retry: the same start, perturbed (relative 1e-9) into another trajectory
            v *= 1 + 1e-9 * np.sin(attempt * np.arange(1, 56))
        v = ascent(l, h, level, n, v, free=kind != 'protofix')
        v[:, 47:] = np.maximum(np.rint(20 * v[:, 47:]), 1) / 20      # fix D on its grid, then refit
        out[i:i + chunk] = to_grid(ascent(l, h, level, n // 2, v, free=False))
    return out


def float_score(lo, hi, v, level, chunk=2048):
    """Float value of the leaf bound of bound/glob6.py: every scalar minimum by scan and bisection."""
    out = np.empty(len(lo))
    ts = np.linspace(0, 1, 33)

    def f(q, A, B, eta, kap, M):
        q3 = q ** -3
        return q3 * (A * q3 - B) + eta - kap * (q - M) ** 2

    def p(q, A, B, kap, M):            # q^7 f'(q)
        q3 = q * q * q
        return -6 * A + 3 * B * q3 - 2 * kap * q3 * q3 * q * (q - M)
    for c0 in range(0, len(lo), chunk):
        l, h, vv = lo[c0:c0 + chunk], hi[c0:c0 + chunk], v[c0:c0 + chunk]
        M, u, ta, K, be, r, d = (vv[:, :28], vv[:, 28:36], vv[:, 36], vv[:, 37:38], vv[:, 38:39],
                                 vv[:, 39:47], vv[:, 47:55])
        a = d * d
        s = a.sum(1, keepdims=True)
        J = I8 - d[:, :, None] * d[:, None, :] / s[:, :, None]
        Mm = np.zeros((len(l), 8, 8))
        Mm[:, II, JJ] = M * d[:, II] * d[:, JJ]
        Mm[:, JJ, II] = Mm[:, II, JJ]
        G0 = J @ Mm @ J * -0.5
        W = J @ ((u + ta[:, None])[:, :, None] * J)
        vals = np.linalg.eigvalsh(G0 - W / 2)
        F3 = (np.maximum(vals[:, -3:], 0) ** 2).sum(1)
        R0 = 2 * (G0 * (G0 - W)).sum((1, 2)) - ta * ta - (u ** 2 * a).sum(1) / s[:, 0]
        eta = r[:, II] + r[:, JJ]
        A, B, kap = 1 + eta, be + 2 * eta, K * a[:, II] * a[:, JJ]
        best = np.minimum(f(l, A, B, eta, kap, M), f(h, A, B, eta, kap, M))
        grid = l[:, :, None] + (h - l)[:, :, None] * ts
        pg = p(grid, A[:, :, None], B[:, :, None], kap[:, :, None], M[:, :, None])
        R, E, Tt = np.nonzero((pg[:, :, :-1] < 0) & (pg[:, :, 1:] >= 0))
        if len(R):
            x0, x1 = grid[R, E, Tt], grid[R, E, Tt + 1]
            Af, Bf, kf, Mf, ef = A[R, E], B[R, E], kap[R, E], M[R, E], eta[R, E]
            for _ in range(45):
                c = (x0 + x1) / 2
                neg = p(c, Af, Bf, kf, Mf) < 0
                x0, x1 = np.where(neg, c, x0), np.where(neg, x1, c)
            np.minimum.at(best, (R, E), f((x0 + x1) / 2, Af, Bf, ef, kf, Mf))
        out[c0:c0 + chunk] = best.sum(1) + K[:, 0] * (R0 - 2 * F3) + (be[:, 0] - 1) * level - r.sum(1) * CAPF
    return out


def record(v):
    d = [int(x) for x in np.rint(20 * v[47:])]
    rest = [int(x) for x in np.rint(1e5 * v[:47])]
    return d + rest[:28] + rest[28:36] + rest[36:39] + [max(0, x) for x in np.rint(1e5 * v[39:47]).astype(int).tolist()]


def serve(boxes, starts, level, ladder, exact, retries=0):
    """Propose a record for each box, starting at its ladder entry. A box that falls short at its
    own entry is retried there with perturbed starts, then moves on along the ladder.
    Returns (entry, record) per box, or None. Acceptance: float margin > MARGIN and, when the float
    margin is below EXACT_BELOW, an exact score > 0 (the function the checker uses)."""
    result, carry = [None] * len(boxes), []
    for c, (n, kind) in enumerate(ladder):
        batch, carry = [i for i, s in enumerate(starts) if s == c] + carry, []
        for attempt in range(1 + retries):
            if not batch:
                break
            lo = np.array([[float(a) for a, b in boxes[i]] for i in batch])
            hi = np.array([[float(b) for a, b in boxes[i]] for i in batch])
            v = propose(lo, hi, level, n, kind, attempt)
            failed = []
            for i, row, m in zip(batch, v, float_score(lo, hi, v, level)):
                rec = record(row)
                if m > MARGIN and (m >= EXACT_BELOW or exact(rec, boxes[i]) > 0):
                    result[i] = (c, rec)
                else:
                    failed.append(i)
            log('  ladder entry', c, (n, kind), 'attempt', attempt, 'tried', len(batch),
                'accepted', len(batch) - len(failed))
            if attempt == 0:      # only boxes that start here are retried here
                carry = [i for i in failed if starts[i] != c]
                failed = [i for i in failed if starts[i] == c]
            batch = failed
        carry += batch
    return result


def fill(name, data, leaves, level, orbit, exact):
    """Give every leaf of one tree an integer record: stored, or proposed and screened.
    A leaf that no ladder entry serves is split (orbit rule of frontier/orbit7.py) and redone."""
    stored = [x for x in leaves if x[5] == -1]
    for leaf, rec in zip(stored, stored_records(name, len(stored))):
        data[leaf[0]][leaf[1]] = rec
    todo, rounds, splits = [x for x in leaves if x[5] != -1], 0, 0
    while todo:
        res = serve([x[2] for x in todo], [x[5] for x in todo], level, LADDERS[name], exact, RETRIES)
        failed = [leaf for leaf, r in zip(todo, res) if r is None]
        for leaf, r in zip(todo, res):
            if r is not None:
                data[leaf[0]][leaf[1]] = r[1]
        todo = []
        if failed:
            rounds += 1
            need(rounds <= MAX_SPLITS, ('no proposal found', name, [x[:2] for x in failed][:5]))
        for key, word, box, gr, marked, _ in failed:
            # Split the widest interval whose orbit shares that interval, at its midpoint.
            options = []
            for k in range(28):
                lo, hi = box[k]
                x = int((lo + hi) * 500000 + F(1, 2))
                if all(box[i] == box[k] for i in {g[k] for g in gr}) and lo < F(x, 10**6) < hi:
                    options.append((hi - lo, -k, x))
            need(options, ('no admissible split', name, key, word))
            _, k, x = max(options)
            a, b, ga, gb = orbit['split'](box, -k, F(x, 10**6), gr, not marked[-k])
            data[key][word] = [-k, x]
            todo += [[key, word + 'a', a, ga, marked, 0], [key, word + 'b', b, gb, marked, 0]]
            splits += 1
        if failed:
            log(name, ': split', len(failed), 'leaves (round %d)' % rounds)
    return splits


def exact_scorer(root, level):
    """The exact leaf score of bound/glob6.py, set up exactly as frontier/audit7.py sets it up."""
    lib = runpy.run_path(str(root / 'bound/glob6.py'))
    g = lib['score'].__globals__
    g.update(T=level, Q=Q, H=H, S=S, C=C)
    g['support'] = runpy.run_path(str(root / 'frontier/endpoints.py'))['improve'](g['support'])
    return lib['score']


# ---------------------------------------------------------------- exact verification

def verify(root):
    """The driver of the proof package (run.py, engine A), for the trees written in root/frontier."""
    load = lambda path: runpy.run_path(str(root / path))
    sl = load('closure/slice.py')
    need(sl['T'] == T and sl['R'] == F(1, 800) and sl['MU'] == F(35, 2) and sl['G'] == F(1, 10**120), 'slice parameters')
    P, s = sl['reference']()
    interval = sl['check'](P, s)
    log('local test at the reference passed')
    load('seven/check7.py')['main']()
    log('seven-atom bound passed')
    need(7 + F('16.50539') - T < C == 7 + F('16.5053841681') - T0 and T > T0, 'loss budgets')
    lib = load('closure/shift.py')
    need(lib['T'] == T and lib['C'] == C and lib['DELTA'] == F(1, 25) and lib['ALPHA'] == F(1, 50), 'shift parameters')
    near = lib['Localizer']('A', P)
    audit = load('frontier/audit7.py')
    need(audit['RESERVED'] == RESERVED, 'partition')
    total = 0
    for name, part, handler, graphs in (('n', 'inside', near, 1), ('g', 'outside', None, 1133)):
        count, leaves, depth = audit['main']('A', root / 'frontier' / (name + '.json.gz'), T0, S, H, Q, part,
                                             localize=handler, standalone=True)
        need(count == graphs, 'graph count')
        total += leaves
        log('tree', name, 'passed:', leaves, 'leaves, depth', depth)
    localized = near.report()
    need(total >= 62300, 'leaf count')
    print('PASS 1134 graph classes,', total - localized, 'direct and', localized, 'localized, 0 unresolved.')
    return interval


def main():
    log('Python', sys.version.split()[0], 'NumPy', np.__version__)
    with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(sys.stderr):
        root = Path(tmp)
        unpack(root)
        orbit = runpy.run_path(str(root / 'frontier/orbit7.py'))
        edge = runpy.run_path(str(root / 'frontier/edge_caps.py'))
        caps = {'table': edge['table'](T0, S, root / 'bound/diameter6.py'), 'edgekey': edge['edgekey']}
        keys = json.loads(blob('keys'))
        need(len(keys) == 1133 and RESERVED not in keys and keys == sorted(set(keys)), 'graph keys')
        splits = 0
        for name, level, names in (('n', T, [RESERVED]), ('g', T0, keys)):
            data, leaves = decode_tree(name, names, orbit, caps)
            log('tree', name, 'decoded:', len(leaves), 'leaves,', sum(x[5] == -1 for x in leaves), 'with stored records')
            splits += fill(name, data, leaves, float(level), orbit, exact_scorer(root, level))
            (root / 'frontier' / (name + '.json.gz')).write_bytes(
                gzip.compress(json.dumps(data, separators=(',', ':')).encode(), mtime=0))
        log('all proposals made;', splits, 'extra splits; exact check starts')
        interval = verify(root)
    log('done')
    print(json.dumps({'interval': interval}))


# ---------------------------------------------------------------- embedded files
# SHA-256 of unpacked checker sources and data.
PINS = {
    'closure/slice.py': 'f90920110fa87ef1d8e5a344fda006284e4eb9de8e9e854df5f2f64f73524d05',
    'closure/shift.py': '626a8f2877c66cdd9c614095135fbd716948497c5e08920e3f3dc9813a73ef4f',
    'seven/check7.py': 'ebdf6ea1a948878a7ce19368fa776e73b7cb87c9da228c14454abf8cc2c6e043',
    'frontier/audit7.py': 'f517251f408466a0d99f06222c49ed1dffc83c9ebc3567008153944537487e02',
    'frontier/orbit7.py': '96508e3847cc10cf83d3643ec7e06974b217621bd31f16915ae3920fa8df749e',
    'frontier/edge_caps.py': '0aa84f9418351b668455dcf52ace1a562214f8da0e00038cb76e0386a78d84cf',
    'frontier/endpoints.py': '9987d983084d3acfbf226fe2870c7d8e7aef517ab9bf0b5464f7b4da45da8301',
    'bound/glob6.py': 'b6342738d505aeab9419513f9c1434b91f3fc298e54c77c1a163e460ed134639',
    'bound/diameter6.py': '2a15cda5d02ffe12ea2927ef22d1644531eb7a700935d97ef54d4eb9c6d513b8',
    'bound/matching.py': '5ddc37ec52792f6304d503fc8520c0daae147e8c6380735cf674417ea4b565a0',
    'path/path_certificate.py': '9aa417e50d95f2510600f2968966cb4a49cba45eb22f432d0e72ba68f76c3371',
    'path/row_filter.py': 'bda596275a676ca76713ae0854cccc9f55a654c5225b9ea55c6adf9ef52aad21',
    'path/rays.json': '8b2d0bf387d5e3e7a0af9ce41bcff84197434fd904d34419462e72e4acc42b39',
}
SEVEN_JSON_SHA256 = 'f0f2e41792ec1e584de6ebee15cfac4d6eac03912c5d8057afd328c283a5b7bd'
CRLF = {'seven/check7.py': 'all', 'frontier/orbit7.py': [96]}
SOURCES = {}

# ============================== closure/slice.py
SOURCES['closure/slice.py'] = r'''"""Uniform projected Hessian and local energy test. Python 3.10+, standard library.
Coordinates from #257145, in the frame used in #244105.
Run directly for a local test only. The global driver is run.py.
"""
from fractions import Fraction as F
from itertools import combinations, permutations

I=range(8)
K=range(3)
N=range(24)
R=F(1,800)
G=F(1,10**120)
MU=F(35,2)
T=F('19.821486')

def require(x,msg):
    if not x:
        raise ArithmeticError(msg)

def reference():
    rows = [[0, 0, 0], [197077124690318966930204287374858869557290632003662474197756566646754494592789569763578636970362049403668205301680386752729037, 0, 0], [140823026247280128997488840192342235421715477244844709125307556114219258104836178550063099335572107112206113581393806636590887, 81777989494397035805083284751424785026663376953437606075001734114275796905083990120359239036637086587408462742927033963951114, 0], [98529864106206958078786682343795300461020930604639160143890071444939037114470095800978487524527556824540733601548672823979475, -11036867414421452664536641592364210642049492557853588445735945769582642518549312877016662675811278567137191245918244009040417, 0], [57059187304261388819051460559866509453927076533610313562777955594707857366350640545146809342720440161707556915885149486659269, 64488501766852133724023468175955838020894889810711414354300918108921125624004856287272099392315831121244954695292205915014013, -50118249628374829838152183364853639388962051491253465600678626636315596298440639002195872833901411464227433035048195346794688], [57059187304261388819051460559866509453927076533610313562777955594707857366350640545146809342720440161707556915885149486659269, 64488501766852133724023468175955838020894889810711414354300918108921125624004856287272099392315831121244954695292205915014013, 50118249628374829838152183364853639388962051491253465600678626636315596298440639002195872833901411464227433035048195346794688], [143199772048070168599286150178437526525961086479692600343100162315844238611328471395380511535124891237694717411307195682281677, 24259446969113924864909531439614457694099514398180170048786498447731345838621968258987644581441684242222078629041664838935983, -81027914817811627828328820457062606984904288053110265455291439854102864805556758600195895019148122975441461231731266830473063], [143199772048070168599286150178437526525961086479692600343100162315844238611328471395380511535124891237694717411307195682281677, 24259446969113924864909531439614457694099514398180170048786498447731345838621968258987644581441684242222078629041664838935983, 81027914817811627828328820457062606984904288053110265455291439854102864805556758600195895019148122975441461231731266830473063]]
    scale = 11224620483093729814335330496791795162324111106139867534404095458829040055658612470879232271125090807143055531250165319573538567333
    require(scale**6 <= 2*10**780 < (scale+1)**6, 'scale')
    return [[F(x,10**125) for x in row] for row in rows], F(scale,10**130)

def positive(M):
    # Floor and subtract 24 grid units on the diagonal. For a symmetric
    # matrix all entry errors <1 imply operator norm of error <=24.
    require(M==list(map(list,zip(*M))) and len(M)==24,'matrix symmetry')
    H=[[x*10**10//1-24*(i==j) for j,x in enumerate(row)] for i,row in enumerate(M)]
    prev=1
    for k in N:
        pivot=H[k][k]
        require(pivot>0,('nonpositive leading minor',k+1))
        for i in range(k+1,24):
            for j in range(k+1,24):
                x,r=divmod(pivot*H[i][j]-H[i][k]*H[k][j],prev)
                require(r==0,'nonexact fraction-free division')
                H[i][j]=x
        prev=pivot

def f(q):
    return 12*(q**-4-q**-7)

def g(q):
    return 24*(7*q**-8-4*q**-5)

def secants(q):
    # Use the exact second-order remainder in the squared distance.
    # Interpolate its numerator and positive denominator on each half-interval.
    from math import isqrt, comb
    w=10**10
    u=2*OUTER**2
    t=4*q*u
    width=F(1+isqrt(t.numerator*w*w//t.denominator),w)
    require(width**2>t and q>width,'pair range')
    energy=q**-6-2*q**-3
    slope=f(q)/2
    def coef(m,k):
        return comb(m,k)*q**(m-k) if 0<=k<=m else F(0)
    num=[int(k==0)-2*coef(3,k)-energy*coef(6,k)-slope*coef(6,k-1) for k in range(8)]
    require(num[:2]==[0,0],'double zero')
    def lower(h):
        # t = h*x/(1+x), x>=0. Coefficients after clearing (1+x)^6.
        ans=[]
        for i in range(7):
            a=sum(c*h**j*comb(6-j,i-j) for j,c in enumerate(num[2:]) if j<=i)
            b=comb(6,i)*q**(6-i)*(q+h)**i
            require(b>0,'secant denominator')
            ans.append(a*w//b)
        return F(min(ans),w)
    left,right=lower(-width),lower(width+u)
    a=min(left,right)-F(1,w)
    b=left if a>=0 else right
    k=a*b/(b-a)
    require(a<min(left,right) and k>=0 and k>=a,'secant penalty')
    return F(slope*w//1,w),a,F(-(-k*w//1),w)

OUTER=F(11,100)
GAIN=F(54,25)

def barrier(P,Z):
    # On the slice the remainder is bounded by the convex combination
    # of eight quadratic forms indexed by a distinguished atom.
    mats=[[[100*sum(z[i]*z[j] for z in Z)-GAIN*(i==j) for j in N] for i in N] for t in I]
    for i,j in combinations(I,2):
        v=[x-y for x,y in zip(P[i],P[j])]
        slope,a,k=secants(sum(x*x for x in v))
        for t,M in enumerate(mats):
            c=slope-2*OUTER**2*k*(t in (i,j))
            for x in K:
                for y in K:
                    term=c*(x==y)+4*a*v[x]*v[y]
                    for l,r,sgn in ((i,i,1),(j,j,1),(i,j,-1),(j,i,-1)):
                        M[3*l+x][3*r+y]+=sgn*term
    for M in mats:
        positive(M)
    gap=F(32,10**7)
    require(GAIN*OUTER**2-G*OUTER>F(26,1000),'escape estimate')
    require(GAIN*R**2-G*R>gap and R<OUTER,'entry to convex ball')
    require(OUTER*2*GAIN>R*2*GAIN>G,'growth')
    require(T>19 and gap*2000**2<T,'scale normalization')
    require(28*F(38,5)/8 < 6**2 and F(2,25)+F(6,1999)<OUTER,'scaling room')
    print('PASS signed pair remainders and eight positive matrices on radius',OUTER,'gain',GAIN)

def check(P,scale):
    d=F(18,10000)
    require(2*R**2<d*d and R==F(1,800) and MU>0,'radius')
    E=U=F(0)
    grad=[F(0)]*24
    H=[[F(0)]*24 for _ in N]
    marked=set()
    positive_terms=0
    for i,j in combinations(I,2):
        v=[P[i][k]-P[j][k] for k in K]
        q=sum(x*x for x in v)
        gap=d*(1+q)+d*d
        a,b=q-gap,q+gap
        require(a>0 and b<5 and abs(q-F('1.94'))>gap,'pair interval')
        if q>F('1.94'):
            marked.add((i,j))
        # Signs of the derivatives are the signs of 7-4h^3 and 20h^3-56.
        require((7-4*a**3)*(7-4*b**3)>0 and (20*a**3-56)*(20*b**3-56)>0,
                'monotonicity')
        lower=min(f(a),f(b))
        c=min(g(a),g(b))
        if c>=0:
            # (x+y)^2 >= (249/250)x^2 -249 y^2, |y|<=d*||u||.
            lower-=249*c*d*d
            along=F(249,250)*c
            positive_terms+=1
        else:
            # ||ww^T-vv^T|| <= gap, where w is the displaced pair vector.
            lower+=c*gap
            along=c
        for k in K:
            for l in K:
                h=lower*(k==l)+along*v[k]*v[l]
                for x,y,t in ((i,i,1),(i,j,-1),(j,i,-1),(j,j,1)):
                    H[3*x+k][3*y+l]+=t*h
            grad[3*i+k]+=f(q)*v[k]
            grad[3*j+k]-=f(q)*v[k]
        E+=q**-6-2*q**-3
        r2=q*scale**2
        U+=4*(r2**-6-r2**-3)
    require(positive_terms==19 and len(marked)==9,'pair classes')
    Z=[[] for _ in range(6)]
    for x,y,z in P:
        for row,block in zip(Z,((1,0,0),(0,1,0),(0,0,1),(0,-z,y),(z,0,-x),(-y,x,0)),strict=True):
            row.extend(block)
    barrier(P,Z)
    positive([[H[i][j]+100*sum(z[i]*z[j] for z in Z)-MU*(i==j) for j in N] for i in N])
    require(sum(x*x for x in grad)<G*G and G<MU*R/2,'ambient gradient')
    # The three anchor vectors retain independent directions throughout the ball.
    require(P[0]==[0,0,0] and P[1][1:]==[0,0] and P[2][2]==0 and
            min(P[1][0],P[2][1],P[7][2])>F(4,5),'reference rank')
    require(max(sum(u*u for u in P[i]) for i in (1,2,7))<4 and
            (2+d)**3-8<F(4,5)**3,'affine span')
    flip=(0,1,2,3,5,4,7,6)
    require(all([x,y,-z]==P[flip[i]] for i,(x,y,z) in enumerate(P)),'reflection')
    autos=[p for p in permutations(I) if all(tuple(sorted((p[i],p[j]))) in marked for i,j in marked)]
    require(autos==[tuple(I),flip],'marked automorphisms')
    lower=E-G*G/(2*MU)
    power=10**240
    L=lower*power//1
    B=U*power//1+1
    require(F(L,power)<lower<=min(E,U) and max(E,U)<F(B,power)<-T and B-L==1,'endpoint rounding')
    require(lower > -T-F(32,10**7),'energy slack')
    def render(v):
        return '-'+str(-v//power)+'.'+str(-v%power).zfill(240)
    pair=[render(L),render(B)]
    require([F(x) for x in pair]==[F(L,power),F(B,power)],'conversion')
    print('PASS uniform slice curvature > 17.5 on radius 1/800, gradient < 1e-120.')
    print('PASS reference, rational witness, full affine span and marked symmetry tests.')
    return pair

if __name__=='__main__':
    check(*reference())
    print('Local test only. A global conclusion requires coverage and alignment.')
'''

# ============================== closure/shift.py
SOURCES['closure/shift.py'] = r'''"""Localize an unresolved LJ8 cell by a second rank-three inequality.
The caller supplies the ACTUAL cell after all symmetry reductions.
No paths or floating margins from a previous calculation are inputs.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import lcm
import hashlib, runpy

ROOT = Path(__file__).resolve().parents[1]
V = range(8)
EDGES = tuple(combinations(V,2))
P = (3,2,4,5,1,7,6,0)  # graph index -> reference index
T = F('19.821486')
C = F('3.6839041681')
ALPHA, DELTA = F(1,50), F(1,25)
S = 100000

def need(ok,why):
    if not ok:
        raise ArithmeticError(why)

def transpose(X):
    return list(map(list,zip(*X,strict=True)))

def mul(X,Y):
    cols = transpose(Y)
    return [[sum(x*y for x,y in zip(r,c,strict=True)) for c in cols] for r in X]

def norm2(X):
    return sum(q*q for row in X for q in row)

def gram(X,d,J):
    Y = mul(J,[[d[i]*x for x in X[i]] for i in V])
    A = mul(transpose(Y),Y)
    for i in range(3):
        A[i][i] -= F(9,10)
    # All three pivots must be strictly positive.
    for k in range(3):
        need(A[k][k]>0,'reference singular value')
        for i in range(k+1,3):
            for j in range(k+1,3):
                A[i][j] -= A[i][k]*A[k][j]/A[k][k]
    return mul(Y,transpose(Y))

class Localizer:
    def __init__(self,engine,ref):
        need(engine in ('A','F') and tuple(sorted(P))==tuple(V),'engine or permutation')
        self.X=[ref[i] for i in P]
        self.engine=engine
        self.records={}
        if engine=='A':
            lib=runpy.run_path(str(ROOT/'bound'/'glob6.py'))
            better=runpy.run_path(str(ROOT/'frontier'/'endpoints.py'))['improve']
            self.scalar=better(lib['support'])
            self.eigen=lib['base']['top_square_upper']
        else:
            lib=runpy.run_path(str(ROOT/'bound'/'second6.py'))
            better=runpy.run_path(str(ROOT/'frontier'/'fast7.py'))['make_scalar']
            self.scalar=better(lib['scalar'])
            self.eigen=lib['top_squares']

    def spectral(self,M,d):
        need(M==transpose(M) and all(sum(a*b for a,b in zip(row,d))==0 for row in M),
             'symmetry or kernel')
        if self.engine=='A':
            # Each floor error is below 1, so 8I covers the operator norm.
            h=10**12
            A=[[v*h//1+8*int(i==j) for j,v in enumerate(row)] for i,row in enumerate(M)]
            return F(self.eigen(A),h*h)
        den=lcm(*(v.denominator for row in M for v in row))
        return self.eigen([[int(v*den) for v in row] for row in M],den)

    def __call__(self,key,word,row,box,unit):
        need(key=='008030508cc4a872' and word not in self.records,'leaf identity')
        need(len(row)==55 and len(box)==28 and unit==(1 if self.engine=='A' else 3000000),
             'leaf format')
        b,m,u0 = row[:8],row[8:36],row[36:44]
        tau0,k,beta = row[44:47]
        r = row[47:]
        d = [F(v,20) for v in b]
        u = [F(v,S) for v in u0]
        tau = F(tau0,S)
        need(min(d)>=F(2,5) and min(r)>=0 and k>0 and beta>=S,'far signs')
        need(0<DELTA<1 and DELTA**2<2*(F(9,10)-DELTA)*min(d)**2*F(2,25)**2,'alignment')
        z=sum(v*v for v in d)
        J=[[int(i==j)-d[i]*d[j]/z for j in V] for i in V]
        Z=gram(self.X,d,J)
        A=[[F(0)]*8 for i in V]
        D=[[int(i==j)*(u[i]+tau) for j in V] for i in V]
        costs=0
        for (i,j),(lo,hi),x in zip(EDGES,box,m,strict=True):
            A[i][j]=A[j][i]=-d[i]*d[j]*F(x,2*S)
            factor=b[i]*b[j]
            costs+=self.scalar(lo,hi,k,x,beta,r[i]+r[j],factor if unit==1 else factor**2)
        G0=mul(mul(J,A),J)
        W=mul(mul(J,D),J)
        shifted=[[G0[i][j]-W[i][j]/2-ALPHA*Z[i][j] for j in V] for i in V]
        trace=sum(G0[i][j]*(G0[i][j]-W[i][j]) for i in V for j in V)
        pen=tau**2+sum((x*y)**2 for x,y in zip(d,u))/z
        rank=(2*trace-pen+2*ALPHA*(DELTA**2-norm2(Z))
              -2*self.spectral(shifted,d)/(1-ALPHA))
        margin=F(beta-S,S)*T-C*F(sum(r),S)+F(costs,10**9)+F(k,S)*rank
        need(margin>0,('unresolved far region',word,margin*10**9//1))
        self.records[word]=margin
        return margin

    def report(self):
        need(self.records,'no local leaf for the witness')
        h=hashlib.sha256(''.join(w+'\n' for w in sorted(self.records)).encode()).hexdigest()
        print('Localized leaves',len(self.records),'minimum far margin in billionths',
              min(self.records.values())*10**9//1,'path digest',h,flush=True)
        print('Weighted Gram distance < 1/25 implies ordinary alignment error < 2/25.')
        return len(self.records)
'''

# ============================== seven/check7.py
SOURCES['seven/check7.py'] = r'''"""Check E7* > -16.50539 in three dimensions. Standard library, Python 3.10+.
Arithmetic adapted from the project's previous rank-three and orbit checkers.
No external cluster bound is used.
"""
from math import comb,hypot,copysign
from heapq import heappop,heappush
from itertools import combinations_with_replacement
from pathlib import Path
import gzip,json
from functools import lru_cache
from itertools import combinations,permutations,product

V=range(7)
pairs=tuple(combinations(V,2))
number={(i,j):n for n,(i,j) in enumerate(pairs)}
number.update({(j,i):n for n,(i,j) in enumerate(pairs)})


def need(ok):
    if not ok:
        raise ArithmeticError("symmetry subdivision failed")


def group(mask):
    """Use bytes, an iterable of seven integer bitmasks or a hex mask."""
    return _group(bytes.fromhex(mask) if isinstance(mask,str) else bytes(map(int,mask)))


@lru_cache(maxsize=2048)
def _group(rows):
    need(len(rows)==7 and all(not rows[i]>>i&1 for i in V))
    need(all((rows[i]>>j&1)==(rows[j]>>i&1) for i,j in pairs))
    nbr=[{j for j in V if rows[i]>>j&1} for i in V]
    classes={}
    for i in V:
        sig=tuple(sorted((len(nbr[j]),len(nbr[i]&nbr[j])) for j in nbr[i]))
        classes.setdefault(sig,[]).append(i)
    flat=sum(classes.values(),[])
    edges=[(i,j) for i,j in pairs if j in nbr[i]]
    maps=[]
    for block in product(*(permutations(g) for g in classes.values())):
        p=dict(zip(flat,sum(block,())))
        # A bijection that takes every edge to an edge preserves all pairs' colors.
        if all(p[j] in nbr[p[i]] for i,j in edges):
            maps.append(bytes(number[p[i],p[j]] for i,j in pairs))
    need(maps and bytes(range(21)) in maps)
    return tuple(maps)


def orbit(gr,k):
    need(0<=k<21)
    positions={p[k] for p in gr}
    need(k in positions)
    fixed=gr if len(positions)==1 else tuple(p for p in gr if p[k]==k)
    return sorted(positions),fixed


def split(box,k,m,gr,short):
    """Exact checker helper. Return left, right, left_group, right_group."""
    positions,fixed=orbit(gr,k)
    lo,hi=box[k]
    need(lo<m<hi and all(box[i]==box[k] for i in positions))
    left,right=list(box),list(box)
    for i in ([k] if short else positions):
        left[i]=(lo,m)
    for i in (positions if short else [k]):
        right[i]=(m,hi)
    kind=type(box)
    return kind(left),kind(right),(fixed if short else gr),(gr if short else fixed)


def canonical(graph):
    """Canonical relabeling by degree, neighbor colors and within-color search."""
    n = len(graph)
    colors = [row.bit_count() for row in graph]
    for _ in range(n):
        labels = []
        for i, row in enumerate(graph):
            neighbors = sorted(colors[j] for j in range(n) if (row >> j) & 1)
            labels.append((colors[i], tuple(neighbors)))
        ids = {label: i for i, label in enumerate(sorted(set(labels)))}
        old = len(set(colors))
        colors = [ids[label] for label in labels]
        if len(ids) == old:
            break
    choices = []
    for color in sorted(set(colors)):
        group = tuple(i for i in range(n) if colors[i] == color)
        # Transposing vertices with identical external neighborhoods changes nothing.
        twins = all((graph[i] | (1 << i) | (1 << j)) ==
                    (graph[j] | (1 << i) | (1 << j)) for i, j in combinations(group, 2))
        choices.append((group,) if twins else permutations(group))
    least = None
    for parts in product(*choices):
        order = sum(parts, ())
        rows = tuple(sum(1 << b for b, j in enumerate(order) if (graph[i] >> j) & 1)
                     for i in order)
        if least is None or rows < least:
            least = rows
    return least


def all_graphs():
    """Augment by a vertex of minimum degree. Every graph has such a vertex."""
    graphs = {(0,)}
    for n in range(1, 7):
        new = set()
        for graph in graphs:
            degrees = [row.bit_count() for row in graph]
            for row in range(1 << n):
                d = row.bit_count()
                if d > min(degrees)+1:
                    continue
                if any(deg + ((row >> j) & 1) < d for j, deg in enumerate(degrees)):
                    continue
                extension = tuple(v | (((row >> j) & 1) << n) for j, v in enumerate(graph))
                new.add(canonical(extension + (row,)))
        graphs = new
    return sorted(graphs)



from fractions import Fraction as F
T,S,H,Q=map(F,('16.50539','1.97','4.23','.68'))

vertices=range(7)
EDGES=edges=pairs
scale,grid=10**5,10**9
C=21-T

def require(ok,message='bound'):
    if not ok: raise ArithmeticError(message)

def loss(q):
    return (1 - q**-3)**2


def unique(pairs):
    out=dict(pairs)
    require(len(out)==len(pairs),"duplicate JSON key")
    return out


@lru_cache(None)
def profile():
    # Lower polyline in the sum of two squared separations. Each
    # segment is encoded by its slope, then its intercept.
    knots = [(F(a),F(b)) for a,b in (("2.83",".693"),("3.15",".806"),("3.80",".910"))]
    start=F(".91")
    for j,(m,b) in enumerate(knots):
        require((m/2)**3>F(7,4))
        for i in range(1000):
            x,y=1+(m/2-1)*i/1000,1+(m/2-1)*(i+1)/1000
            require(loss(x)+loss(m-y)>=b)
            if j==0:
                require(2*(loss(x)-start*y)>=b-start*m)
    lines=[(start, knots[0][1]-start*knots[0][0])]
    for (x,y),(a,b) in zip(knots,knots[1:]):
        slope=(b-y)/(a-x)
        lines.append((slope,y-slope*x))
    lines.append((F(0),knots[-1][1]))
    require(all(t[0]>=u[0] for t,u in zip(lines,lines[1:])))
    return lines

@lru_cache(None)
def cost(w,r):
    # Minimize w*q+r*loss(q), q>0. The derivative increases up to
    # 1 and is nonnegative thereafter. Round both terms downward.
    require(w>=0 and 0<r<=1)
    if w==0:
        return F(0)
    a,b=F(0),F(1)
    for _ in range(18):
        z=(a+b)/2
        if w*z**7+6*r*(z**3-1)<0:
            a=z
        else:
            b=z
    return w*a+r*loss(b)

@lru_cache(None)
def total(slopes,r):
    W=sum(slopes)
    if not W:
        return F(0)
    return sum(cost(2*x*y/W,r) for x,y in combinations(slopes,2))

def bernstein(coeff, a, b):
    """Degree eight coefficients in the Bernstein basis on [a,b]."""
    power = [sum(coeff[j] * comb(j, i) * a**(j-i) for j in range(i, 9))
             * (b-a)**i for i in range(9)]
    return tuple(sum(power[i] * F(comb(k, i), comb(8, i)) for i in range(k+1))
                 for k in range(9))


def halves(row):
    """de Casteljau subdivision at the midpoint."""
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = tuple((a+b)/2 for a, b in zip(row, row[1:]))
        left.append(row[0])
        right.append(row[-1])
    return tuple(left), tuple(reversed(right))


def ratio_floor(coeff, a, b):
    """Lower bound for P(q)/q^6, within 10^-10 of an attained upper bound."""
    num = bernstein(coeff, a, b)
    den = bernstein([0]*6 + [1, 0, 0], a, b)
    heap = []

    def insert(p, d):
        require(min(d) > 0, "denominator sign")
        ratios = [x/y for x, y in zip(p, d)]
        heappush(heap, (min(ratios), p, d))
        return min(ratios[0], ratios[-1])

    upper = insert(num, den)
    while upper - heap[0][0] > F(1, 10**10):
        _, p, d = heappop(heap)
        for num_part, den_part in zip(halves(p), halves(d)):
            upper = min(upper, insert(num_part, den_part))
    return heap[0][0]


def jacobi_proposals(matrix):
    """Approximate the largest three eigenvalues. Accuracy is checked separately."""
    a = [list(map(float, row)) for row in matrix]
    for _ in range(12):
        changed = False
        for i, j in EDGES:
            u = a[i][j]
            if abs(u) < .01:
                continue
            changed = True
            z = (a[j][j]-a[i][i])/(2*u)
            t = copysign(1, z)/(abs(z)+hypot(1, z))
            c = 1/hypot(1, t)
            s = c*t
            a[i][i] -= t*u
            a[j][j] += t*u
            a[i][j] = a[j][i] = 0.
            for h in range(7):
                if h != i and h != j:
                    x, y = a[h][i], a[h][j]
                    a[i][h] = a[h][i] = c*x-s*y
                    a[j][h] = a[h][j] = s*x+c*y
        if not changed:
            break
    return sorted((max(0, int(a[i][i])) for i in range(7)), reverse=True)[:3]


def larger_count(matrix, limit):
    """Inertia of limit*I - matrix via leading principal minors. Retry zero pivots."""
    rows = [[(limit if i == j else 0)-matrix[i][j] for j in range(7)] for i in range(7)]
    previous = 1
    count = 0
    for k in range(7):
        pivot = rows[k][k]
        if pivot == 0:
            return None
        count += (pivot < 0) != (previous < 0)
        for i in range(k+1, 7):
            for j in range(i, 7):
                # Fraction-free elimination. The symmetric upper triangle suffices.
                numerator = pivot*rows[i][j] - rows[k][i]*rows[k][j]
                rows[i][j], remainder = divmod(numerator, previous)
                require(remainder == 0, "nonintegral Bareiss step")
        previous = pivot
    return count


def top_square_upper(matrix):
    total = 0
    for index, hint in enumerate(jacobi_proposals(matrix)):
        for slack in (4, 9, 21, 43, 81, 163, 327, 655, 1311):
            bound = hint + slack
            count = larger_count(matrix, bound)
            if count is not None and count <= index:
                total += bound**2
                break
        else:
            raise ArithmeticError("No verified eigenvalue enclosure")
    return total


@lru_cache(120000)
def support(lo, hi, k, center, beta, eta, product):
    """Integer lower bound for grid*min(F), exact at every decision.

    With Z = scale*20^4 and m = center/scale, the function is
    Z*F(q) = A*q^-6 - B*q^-3 + E - K*(q-m)^2.
    A Newton iterate proposes a tangent point. Every bound is then
    evaluated with integers, falling back to rational Bernstein bounds.
    """
    s, w = scale, 20**4
    Z, A, B, E, K = s*w, (s+eta)*w, (beta+2*eta)*w, eta*w, k*product**2
    left, ld = lo.numerator, lo.denominator
    right, rd = hi.numerator, hi.denominator

    def value(x, d):
        # Exact floor of grid*F(x/d), after clearing denominators.
        x3, d3 = x**3, d**3
        x6 = x3*x3
        num = (A*d3*d3-B*d3*x3+E*x6)*(d*s)**2-K*(s*x-center*d)**2*x6
        return (grid*num)//(Z*x6*(d*s)**2)

    def convex(x, d):
        return 42*A*d**8 > 12*B*x**3*d**5 + 2*K*x**8

    bound = min(value(left, ld), value(right, rd))
    if not convex(left, ld):
        return bound
    z, bf, kf, mf = .78, B/A, K/A, center/s
    for _ in range(12):
        z3 = z*z*z
        z7 = z3*z3*z
        h = 42-12*bf*z3-2*kf*z7*z
        if h <= 0:
            break
        z = min(1.55, max(.65, z-z*(-6+3*bf*z3-2*kf*(z-mf)*z7)/h))
    d = 10**10
    x = round(z*d)
    if x > 0 and convex(x, d):
        # slope = F'(x/d) = num/den. Minimize its tangent on [lo,hi].
        num = (-6*A*d**7+3*B*d**4*x**3)*d*s-2*K*(x*s-center*d)*x**7
        den = Z*x**7*d*s
        if abs(num)*10**5 <= den:
            p, t = (left, ld) if num >= 0 else (right, rd)
            change = (grid*num*(p*d-t*x))//(den*t*d)
            return min(bound, value(x, d)+change)
    a, b, e, c, m = F(A,Z), F(B,Z), F(E,Z), F(K,Z), F(center,s)
    fallback = ratio_floor([a,0,0,-b,0,0,e-c*m*m,2*c*m,-c], lo, hi)
    return (grid*fallback)//1



def rank_bound(d, centers, u, tau):
    # d stores 20 times the diagonal of D. R = s J with s = sum(d_i^2).
    s = sum(x*x for x in d)
    R = [[(s if i == j else 0)-d[i]*d[j] for j in vertices] for i in vertices]
    M = [[0]*7 for _ in vertices]
    for z, (i, j) in zip(centers, edges, strict=True):
        M[i][j] = M[j][i] = -d[i]*z*d[j]

    def mul(A, B):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)] for row in A]

    unit = 2*400*s*s*scale
    ref = mul(mul(R, M), R)
    shift = mul([[400*R[i][j]*(u[j]+tau) for j in vertices] for i in vertices], R)
    shifted = [[ref[i][j]-shift[i][j] for j in vertices] for i in vertices]
    trace = sum(ref[i][j]*(ref[i][j]-2*shift[i][j]) for i, j in
                ((i, j) for i in vertices for j in vertices))
    penalty = s*tau*tau + sum((x*y)**2 for x, y in zip(d, u))
    return (F(2*(trace-top_square_upper(shifted)), unit**2)
            - F(penalty, s*scale**2))


def score(line, box):
    require(len(line) == 45, "leaf length")
    d, centers, u = line[:7], line[7:28], line[28:35]
    tau, k, beta, r = line[35], line[36], line[37], line[38:]
    require(min(d) > 0 and min(r) >= 0 and k > 0 and beta >= scale, "sign")
    costs = sum(support(lo, hi, k, z, beta, r[i]+r[j], d[i]*d[j])
                for (lo, hi), z, (i, j) in zip(box, centers, edges, strict=True))
    return ((F(beta, scale)-1)*T-C*F(sum(r), scale)+F(costs, grid)
            + F(k, scale)*rank_bound(d, centers, u, tau))



def improve(old):
    @lru_cache(120000)
    def lower(lo,hi,k,center,beta,eta,product):
        s,w=100000,20**4
        A,B,E,K=(s+eta)*w,(beta+2*eta)*w,eta*w,k*product**2
        def nonneg(q):
            x,y=q.numerator,q.denominator
            return (-6*A*y**7+3*B*x**3*y**4)*y*s >= 2*K*(x*s-center*y)*x**7
        def convex(q):
            x,y=q.numerator,q.denominator
            return 42*A*y**8 >= 12*B*x**3*y**5+2*K*x**8
        def value(q):
            x,y=q.numerator,q.denominator
            return ((A*y**6-B*y**3*x**3+E*x**6)*(y*s)**2-K*(s*x-center*y)**2*x**6)*10**9//(s*w*x**6*(y*s)**2)
        # q^8 f'' decreases strictly. If f'(lo)>=0 there is no
        # interior minimum. If convex to hi with f'(hi)<0, f decreases.
        if nonneg(lo):
            return min(value(lo),value(hi))
        if convex(hi) and not nonneg(hi):
            return value(hi)
        return old(lo,hi,k,center,beta,eta,product)
    return lower

support=improve(support)

def main():
    require(0<Q<1<S<H and min(loss(Q),6*loss(S))>C+F(1,10**6),'thresholds')
    margins=[]
    for lines in combinations_with_replacement(profile(),5):
        slopes,intercepts=zip(*lines)
        margins.append(loss(H)+sum(slopes)*H/2+sum(intercepts)+total(slopes,F(1))-C)
    require(len(margins)==56 and min(margins)>F(1,10**6),'diameter')
    print('Diameter bound',H,'margin in billionths',min(margins)*grid//1)
    masks={bytes(g).hex():g for g in all_graphs() if sum(x.bit_count() for x in g)<=10}
    data=json.loads(gzip.decompress(Path(__file__).with_name('seven.json.gz').read_bytes()),object_pairs_hook=unique)
    require(len(masks)==40 and data.keys()==masks.keys(),'inventory')
    n=0
    worst=None
    maxdepth=0
    for key,g in masks.items():
        tree=data[key]
        marked=tuple(g[i]>>j&1 for i,j in pairs)
        initial=tuple((S,H) if yes else (Q,S) for yes in marked)
        stack=[('',initial,group(key))]
        while stack:
            w,box,gr=stack.pop()
            row=tree.pop(w)
            require(type(row) is list and all(type(x) is int for x in row),'record')
            if len(row)==2:
                k,x=row
                require(0<=k<21,'pivot')
                left,right,lg,rg=split(box,k,F(x,10**6),gr,not marked[k])
                stack.extend(((w+'a',left,lg),(w+'b',right,rg)))
            else:
                margin=score(row,box)
                require(margin>0,('failed leaf',key,w,margin*grid//1))
                n+=1
                maxdepth=max(maxdepth,len(w))
                if worst is None or margin<worst[0]:
                    worst=margin,key,w
        require(not tree,'unreachable records')
    print('PASS E7* >',-T,'graphs',len(masks),'leaves',n,'depth',maxdepth,
          'least margin in billionths',worst[0]*grid//1,'at',worst[1:])

if __name__=='__main__': main()
'''

# ============================== frontier/audit7.py
SOURCES['frontier/audit7.py'] = r'''"""Exact checks of a global LJ8 exclusion certificate. Python 3.10+.
Usage: python -I -O audit7.py A|B|F file.gz T S H Q plain|caps|orbit|outside|inside
The rule and all four parameters are part of the certificate.
"""
import sys, runpy, gzip, json, hashlib
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent if (HERE.parent/'bound'/'glob6.py').is_file() else HERE.parents[1]/'LJ8'
BOUND=ROOT/'bound'
EDGES=tuple(combinations(range(8),2))
RESERVED='008030508cc4a872'

def require(test,msg):
    if not test:
        raise ArithmeticError(msg)

def decode(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),'repeated key')
    return d

def loss(x):
    return (1-x**-3)**2

def main(engine,path,T,S,H,Q,rule,watch=None,*,localize=None,standalone=False):
    require(engine in ('A','B','F') and rule in ('plain','caps','orbit','outside','inside'),'mode')
    require(all(type(x) is F for x in (T,S,H,Q)),'exactness')
    # In standalone mode T is the common *domain* parameter. The independently
    # verified 7-particle bound at the tighter test level implies BOTH
    # the incident budget below and the total budget 28-T (see closure/proof.md).
    CAP=7+F('16.5053841681')-T
    level=T
    if standalone:
        require(T==F('19.82148') and rule in ('outside','inside'),'domain level')
        target=F('19.821486')
        require(7+F('16.50539')-target<CAP and target>T,'budget transfer')
        require((localize is not None)==(rule=='inside'),'mode mismatch')
        if rule=='inside':
            level=target
    require(0<Q<1<S<H and 0<T<28 and 0<CAP<7 and loss(Q)>CAP,'separation')
    degree=int(CAP//loss(S))
    require(0<=degree<=7 and (degree+1)*loss(S)>CAP,'degree')
    raw=Path(path).read_bytes()
    data=json.loads(gzip.decompress(raw),object_pairs_hook=decode)
    print(engine,rule,T,S,H,Q,degree,'sha256',hashlib.sha256(raw).hexdigest(),flush=True)
    part=rule if rule in ('outside','inside') else None
    if localize is not None:
        require(standalone and part=='inside' and level==F('19.821486') and watch is None,
                'localization is reserved for the target-level inside calculation')
    inventory=data
    if part:
        require((S,H,Q)==(F('1.94'),F('7.6'),F('.699')),'partial cutoff')
        require(F('19.82148')<=T<=F('19.83'),'partial range')
        if part=='outside':
            require(T==F('19.82148') and RESERVED not in data and len(data)==1133,'outside set')
            inventory={**data,RESERVED:None}
        else:
            require(set(data)=={RESERVED},'inside set')
        rule='orbit'
    if engine=='A':
        lib=runpy.run_path(str(BOUND/'glob6.py'))
        g=lib['score'].__globals__
        g.update(T=T,Q=Q,H=H,S=S,C=CAP)
        g['support']=runpy.run_path(str(HERE/'endpoints.py'))['improve'](g['support'])
        margin=runpy.run_path(str(BOUND/'diameter6.py'))['cap'](T,H)
        graphs=lib['graphs']()
        g['T']=level
        if part=='inside':
            require(RESERVED in graphs,'reserved graph A')
        else:
            require(graphs.keys()==inventory.keys(),'graph inventory A')
        flags={key:tuple((r[i]>>j)&1 for i,j in EDGES) for key,r in graphs.items()}
        def score(row,box):
            return lib['score'](row,box)
        unit=1
    else:
        lib=runpy.run_path(str(BOUND/'second6.py'))
        if engine=='F':
            # Use a separate derivative-root proof, falling back to Bernstein.
            factory=runpy.run_path(str(HERE/'fast7.py'))['make_scalar']
            lib['certify'].__globals__['scalar']=factory(lib['scalar'])
        unit=lib['Q']
        require(all((unit*x).denominator==1 for x in (Q,S,H)),'grid')
        margin=lib['endpoint'](T,CAP,H)
        if part=='inside':
            flags={RESERVED:lib['classify'](RESERVED,degree)[2]}
        else:
            flags=lib['verify_inventory'](inventory,degree,T,int(unit*S))
        def score(row,box):
            return lib['certify'](row,box,level,CAP)
    require(margin>0,'diameter')
    print('Graphs',len(data),'diameter margin in billionths',margin*10**9//1,flush=True)
    if rule=='orbit':
        sym=runpy.run_path(str(HERE/('orbit7.py' if engine=='A' else 'orbitB.py')))
    if rule!='plain':
        caplib=runpy.run_path(str(HERE/'edge_caps.py'))
        capT=F('19.821499') if part=='inside' and T>=F('19.821499') else T
        table=caplib['table'](capT,S,BOUND/'diameter6.py')
        if engine!='A':
            runpy.run_path(str(HERE/'verify_edges.py'))['verify'](capT,S,table,BOUND/'second6.py')
        print('Confirmed edge caps',len(table),min(table.values()),max(table.values()),flush=True)
    def initial(key,mask):
        if rule=='plain':
            return tuple((cut,end) if yes else (low,cut) for yes in mask)
        rows=bytes.fromhex(key)
        edges={pair for pair,yes in zip(EDGES,mask,strict=True) if yes}
        box=[]
        for i,j in EDGES:
            if (i,j) not in edges:
                box.append((low,cut))
                continue
            if engine=='A':
                ix=caplib['edgekey'](rows,i,j)
            else:
                inner=set(range(8))-{i,j}
                spoke=[sum(tuple(sorted((v,x))) in edges for x in (i,j)) for v in inner]
                ix=spoke.count(1),spoke.count(2),sum(u in inner and v in inner for u,v in edges)
            # Enlarge the proved cap by 0.01 before using it in either replay.
            h=min(H,F(table[ix]+1,100))
            require(S<h and (unit==1 or (h*unit).denominator==1),'cap grid')
            box.append((cut,h if unit==1 else int(h*unit)))
        return tuple(box)
    low,cut,end=(v if unit==1 else int(v*unit) for v in (Q,S,H))
    n=0
    worst=None
    depth=0
    for key,tree in data.items():
        mask=flags[key]
        root=initial(key,mask)
        group=sym['group'](key) if rule=='orbit' else None
        stack=[('',root,group)]
        while stack:
            word,box,gr=stack.pop()
            r=tree.pop(word)
            require(type(r) is list and all(type(x) is int for x in r),'record')
            if len(r)==2:
                k,x=r
                m=F(x,10**6) if unit==1 else 3*x
                require(0<=k<28 and box[k][0]<m<box[k][1],'invalid split')
                if rule=='orbit':
                    a,b,ga,gb=sym['split'](box,k,m,gr,not mask[k])
                else:
                    a=box[:k]+((box[k][0],m),)+box[k+1:]
                    b=box[:k]+((m,box[k][1]),)+box[k+1:]
                    ga=gb=None
                stack.extend(((word+'a',a,ga),(word+'b',b,gb)))
            else:
                gap=score(r,box)
                if gap<=0 and localize is not None:
                    # Recompute the full alternative bound directly on this box.
                    # A positive result excludes the portion outside the local basin.
                    gap=localize(key,word,tuple(r),box,unit)
                    require(type(gap) is F,'localization requires a rational bound')
                require(gap>0,('failed leaf',key,word,gap*10**9//1))
                if watch is not None:
                    watch(key,word,tuple(r),gap)
                n+=1
                depth=max(depth,len(word))
                if worst is None or gap<worst[0]:
                    worst=(gap,key,word)
                if n%10000==0:print('Verified',n,flush=True)
        require(not tree,'orphan')
    require(n>0,'no leaves')
    if engine=='F':
        print('Bernstein fallback cache',lib['scalar'].cache_info())
    print('PASS','exclusion or localization' if localize else 'exclusion',part or 'global','graphs',len(data),'incident budget',CAP,'test level',-level,'leaves',n,'depth',depth,
          'minimum margin floored in 1e-15 units',worst[0]*10**15//1,'at',worst[1:],flush=True)
    return len(data),n,depth

if __name__=='__main__':
    main(sys.argv[1],Path(sys.argv[2]),*map(F,sys.argv[3:7]),sys.argv[7])
'''

# ============================== frontier/orbit7.py
SOURCES['frontier/orbit7.py'] = r'''"""LJ8 symmetry subdivision for 8-vertex distance graphs. Standard library.

The certificate has binary records [pair_index, split_in_millionths]. Choose the
minimum member on a short pair orbit and the maximum on a long pair orbit.
Both closed children suffice up to relabeling. This is a different convention
from checkpoint 6. Never use these semantics implicitly for historical files.
"""
from functools import lru_cache
from itertools import combinations,permutations,product

V=range(8)
pairs=tuple(combinations(V,2))
number={(i,j):n for n,(i,j) in enumerate(pairs)}
number.update({(j,i):n for n,(i,j) in enumerate(pairs)})


def need(ok):
    if not ok:
        raise ArithmeticError("symmetry subdivision failed")


def group(mask):
    """Use bytes, an iterable of eight integer bitmasks or a hex mask."""
    return _group(bytes.fromhex(mask) if isinstance(mask,str) else bytes(map(int,mask)))


@lru_cache(maxsize=2048)
def _group(rows):
    need(len(rows)==8 and all(not rows[i]>>i&1 for i in V))
    need(all((rows[i]>>j&1)==(rows[j]>>i&1) for i,j in pairs))
    nbr=[{j for j in V if rows[i]>>j&1} for i in V]
    classes={}
    for i in V:
        sig=tuple(sorted((len(nbr[j]),len(nbr[i]&nbr[j])) for j in nbr[i]))
        classes.setdefault(sig,[]).append(i)
    flat=sum(classes.values(),[])
    edges=[(i,j) for i,j in pairs if j in nbr[i]]
    maps=[]
    for block in product(*(permutations(g) for g in classes.values())):
        p=dict(zip(flat,sum(block,())))
        # A bijection that takes every edge to an edge preserves all pairs' colors.
        if all(p[j] in nbr[p[i]] for i,j in edges):
            maps.append(bytes(number[p[i],p[j]] for i,j in pairs))
    need(maps and bytes(range(28)) in maps)
    return tuple(maps)


def orbit(gr,k):
    need(0<=k<28)
    positions={p[k] for p in gr}
    need(k in positions)
    fixed=gr if len(positions)==1 else tuple(p for p in gr if p[k]==k)
    return sorted(positions),fixed


def split(box,k,m,gr,short):
    """Exact checker helper. Return left, right, left_group, right_group."""
    positions,fixed=orbit(gr,k)
    lo,hi=box[k]
    need(lo<m<hi and all(box[i]==box[k] for i in positions))
    left,right=list(box),list(box)
    for i in ([k] if short else positions):
        left[i]=(lo,m)
    for i in (positions if short else [k]):
        right[i]=(m,hi)
    kind=type(box)
    return kind(left),kind(right),(fixed if short else gr),(gr if short else fixed)


def divide(lo,hi,pick,mid,groups,S):
    """Fast generator. Use only proper splits with a common short/long cutoff S.
    First filter lo, hi, pick, mid and groups to the rows to be split.
    Return a,b,child_groups. New lows are vstack([lo,a]), highs vstack([b,hi]).
    Child group order is all left children then all right children.
    """
    need(len(lo)==len(hi)==len(pick)==len(mid)==len(groups))
    a,b=lo.copy(),hi.copy()
    lg,rg=[],[]
    for i,gr in enumerate(groups):
        k,m=int(pick[i]),mid[i]
        positions,fixed=orbit(gr,k)
        l,h=lo[i,k],hi[i,k]
        need(l<m<h and (h<=S or l>=S))
        need(all(lo[i,j]==l and hi[i,j]==h for j in positions))
        short=h<=S
        if short:
            b[i,k]=m
            a[i,positions]=m
            lg.append(fixed)
            rg.append(gr)
        else:
            b[i,positions]=m
            a[i,k]=m
            lg.append(gr)
            rg.append(fixed)
    return a,b,lg+rg
'''

# ============================== frontier/edge_caps.py
SOURCES['frontier/edge_caps.py'] = r'''"""Exact graph-dependent squared-distance caps for the eight-particle LJ proof.
Run python -I -O edge_caps.py T S [diameter6.py].  Parameters are decimal strings.
Call table(T, S, source) once per parameter pair. The returned dict maps
(singles, doubles, inner edges) to a cap in HUNDREDTHS of squared distance.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import runpy,sys

def require(ok):
    if not ok:
        raise ArithmeticError("edge cap verification failed")

@cache
def loss(x):
    return (1-x**-3)**2

@cache
def short_profile(lines):
    S=F("2.121")
    @cache
    def p(m):
        return min(a*m+b for a,b in lines[:2])
    stack=[(F(1),F(1),S-1,0)]
    while stack:
        x,y,h,k=stack.pop()
        if loss(x)+loss(y)>=p(x+y+2*h):
            continue
        require(k<20)
        for a,b in product((0,h/2),repeat=2):
            stack.append((x+a,y+b,h/2,k+1))
    return True

R=(1,3,5,7,10,14,20,29,41,55,75,100)
scale=10**9
@cache
def budget_terms(x):
    # Lower bound scaled (2-r)*loss(x/100) for r=j/100.
    y=loss(F(x,100))
    return tuple((200-j)*y*scale//100 for j in R)

@cache
def source_data(source):
    module=runpy.run_path(str(source))
    lines=tuple(module["profile"]())
    require(short_profile(lines))
    require(lines[0][0]>lines[1][0] and
            lines[0][0]*F("2.83")+lines[0][1]==lines[1][0]*F("2.83")+lines[1][1])
    return lines,module["cost"]

@cache
def table(T,S,source):
    T,S=F(T),F(S)
    require(F("1.83")<=S<=F("2.121") and 0<T<28)
    lines0,cost=source_data(source)
    C=7+F("16.5053841681")-T
    ell=loss(S)
    lines=lines0+((F(0),2*ell),)
    degree=min(7,C//ell)
    maxedges=min(28,(28-T)//ell)
    @cache
    def terms(slopes):
        # Sorted weights allow the weakest assignment of m inner edges.
        W=sum(slopes)
        ws=sorted(2*x*y/W if W else F(0) for x,y in combinations(slopes,2))
        values=[]
        for j in R:
            r=F(j,100)
            v=[cost(w,r) for w in ws]
            z=[sum(v)-2*C-r*(28-T-2*C)]
            for w,p in zip(ws,v):
                z.append(z[-1]+w*S+r*ell-p)
            values.append(tuple(t*scale//1 for t in z))
        return list(zip(*values))
    out={}
    for k in range(7):
        for d in range(7-k):
            if k+2*d>2*(degree-1):
                continue
            groups=[((0,1),6-k-d),((1,2,3),k),((4,),d)]
            tests=[]
            for a,b,c in product(*(combinations_with_replacement(i,n) for i,n in groups)):
                t=a+b+c
                s=tuple(sorted(lines[i][0] for i in t))
                tests.append((sum(s)*scale//200,sum(lines[i][1] for i in t)*scale//1,terms(s)))
            for m in range(1+min(15,maxedges-1-k-2*d)):
                def works(x):
                    adjust=budget_terms(x)
                    for f,b,v in tests:
                        if f*x+b+max(c+a for c,a in zip(v[m],adjust))<=0:
                            return False
                    return True
                low,high=int(100*S),800
                require(works(high))
                while high>low+1:
                    mid=(high+low)//2
                    if works(mid):
                        high=mid
                    else:
                        low=mid
                out[k,d,m]=high
    return out

def edgekey(rows,i,j):
    require((rows[i]>>j)&1==1)
    a=rows[i]&~(1<<j)
    b=rows[j]&~(1<<i)
    k=(a^b).bit_count()
    d=(a&b).bit_count()
    m=sum(v.bit_count() for v in rows)//2-1-k-2*d
    return k,d,m

if __name__=="__main__":
    source=Path(sys.argv[3]) if len(sys.argv)>3 else Path("LJ8/bound/diameter6.py")
    data=table(sys.argv[1],sys.argv[2],source)
    for k,d in sorted({(k,d) for k,d,m in data}):
        print(k,d,[v for (a,b,c),v in data.items() if (a,b)==(k,d)])
'''

# ============================== frontier/endpoints.py
SOURCES['frontier/endpoints.py'] = r'''"""Additional exact endpoint test for the tangent checker."""
from functools import lru_cache
def improve(old):
    @lru_cache(120000)
    def lower(lo,hi,k,center,beta,eta,product):
        s,w=100000,20**4
        A,B,E,K=(s+eta)*w,(beta+2*eta)*w,eta*w,k*product**2
        def nonneg(q):
            x,y=q.numerator,q.denominator
            return (-6*A*y**7+3*B*x**3*y**4)*y*s >= 2*K*(x*s-center*y)*x**7
        def convex(q):
            x,y=q.numerator,q.denominator
            return 42*A*y**8 >= 12*B*x**3*y**5+2*K*x**8
        def value(q):
            x,y=q.numerator,q.denominator
            return ((A*y**6-B*y**3*x**3+E*x**6)*(y*s)**2-K*(s*x-center*y)**2*x**6)*10**9//(s*w*x**6*(y*s)**2)
        # q^8 f'' decreases strictly. If f'(lo)>=0 there is no
        # interior minimum. If convex to hi with f'(hi)<0, f decreases.
        if nonneg(lo):
            return min(value(lo),value(hi))
        if convex(hi) and not nonneg(hi):
            return value(hi)
        return old(lo,hi,k,center,beta,eta,product)
    return lower
'''

# ============================== bound/glob6.py
SOURCES['bound/glob6.py'] = r'''"""Replay the conditional eight-particle E* > -20.40 certificate.

Python 3.10+, standard library. Every decision uses exact arithmetic.
See glob6.md for proof and encoding. Approximate Newton and Jacobi steps
only propose rational tangent points and integer eigenvalue bounds.
"""
from fractions import Fraction as F
from functools import lru_cache
import gzip
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
base = runpy.run_path(str(ROOT / "path" / "path_certificate.py"))
require, edges = base["require"], base["EDGES"]
scale, grid = 100000, 10**9
T, S, H, Q = map(F, ("20.40", "2.034", "4.34", ".71"))
C=7+F("16.5053841681")-T
vertices = range(8)


def loss(q):
    return (1 - q**-3)**2


def unique(pairs):
    out=dict(pairs)
    require(len(out)==len(pairs),"duplicate JSON key")
    return out


def preliminaries():
    require(0<Q<1<S<H and loss(Q)>C,'invalid cutoffs')
    delta=runpy.run_path(str(HERE/'diameter6.py'))['cap'](T,H)
    require(4*loss(S)>C and 10*loss(S)>28-T,"degree or count cutoff")
    require(delta>0,'diameter failure')
    return delta


def graphs():
    all_types=base["all_graphs"]()
    require(len(all_types)==12346,"graph census")
    def allowed(g):
        deg=[x.bit_count() for x in g]
        return max(deg)*loss(S)<=C and sum(deg)*loss(S)<=2*(28-T)
    return {bytes(g).hex():g for g in all_types if allowed(g)}


@lru_cache(120000)
def support(lo, hi, k, center, beta, eta, product):
    """Integer lower bound for grid*min(F), exact at every decision.

    With Z = scale*20^4 and m = center/scale, the function is
    Z*F(q) = A*q^-6 - B*q^-3 + E - K*(q-m)^2.
    A Newton iterate proposes a tangent point. Every bound is then
    evaluated with integers, falling back to rational Bernstein bounds.
    """
    s, w = scale, 20**4
    Z, A, B, E, K = s*w, (s+eta)*w, (beta+2*eta)*w, eta*w, k*product**2
    left, ld = lo.numerator, lo.denominator
    right, rd = hi.numerator, hi.denominator

    def value(x, d):
        # Exact floor of grid*F(x/d), after clearing denominators.
        x3, d3 = x**3, d**3
        x6 = x3*x3
        num = (A*d3*d3-B*d3*x3+E*x6)*(d*s)**2-K*(s*x-center*d)**2*x6
        return (grid*num)//(Z*x6*(d*s)**2)

    def convex(x, d):
        return 42*A*d**8 > 12*B*x**3*d**5 + 2*K*x**8

    bound = min(value(left, ld), value(right, rd))
    if not convex(left, ld):
        return bound
    z, bf, kf, mf = .78, B/A, K/A, center/s
    for _ in range(12):
        z3 = z*z*z
        z7 = z3*z3*z
        h = 42-12*bf*z3-2*kf*z7*z
        if h <= 0:
            break
        z = min(1.55, max(.65, z-z*(-6+3*bf*z3-2*kf*(z-mf)*z7)/h))
    d = 10**10
    x = round(z*d)
    if x > 0 and convex(x, d):
        # slope = F'(x/d) = num/den. Minimize its tangent on [lo,hi].
        num = (-6*A*d**7+3*B*d**4*x**3)*d*s-2*K*(x*s-center*d)*x**7
        den = Z*x**7*d*s
        if abs(num)*10**5 <= den:
            p, t = (left, ld) if num >= 0 else (right, rd)
            change = (grid*num*(p*d-t*x))//(den*t*d)
            return min(bound, value(x, d)+change)
    a, b, e, c, m = F(A,Z), F(B,Z), F(E,Z), F(K,Z), F(center,s)
    fallback = base["ratio_floor"]([a,0,0,-b,0,0,e-c*m*m,2*c*m,-c], lo, hi)
    return (grid*fallback)//1



def rank_bound(d, centers, u, tau):
    # d stores 20 times the diagonal of D. R = s J with s = sum(d_i^2).
    s = sum(x*x for x in d)
    R = [[(s if i == j else 0)-d[i]*d[j] for j in vertices] for i in vertices]
    M = [[0]*8 for _ in vertices]
    for z, (i, j) in zip(centers, edges, strict=True):
        M[i][j] = M[j][i] = -d[i]*z*d[j]

    def mul(A, B):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)] for row in A]

    unit = 2*400*s*s*scale
    ref = mul(mul(R, M), R)
    shift = mul([[400*R[i][j]*(u[j]+tau) for j in vertices] for i in vertices], R)
    shifted = [[ref[i][j]-shift[i][j] for j in vertices] for i in vertices]
    trace = sum(ref[i][j]*(ref[i][j]-2*shift[i][j]) for i, j in
                ((i, j) for i in vertices for j in vertices))
    penalty = s*tau*tau + sum((x*y)**2 for x, y in zip(d, u))
    return (F(2*(trace-base["top_square_upper"](shifted)), unit**2)
            - F(penalty, s*scale**2))


def score(line, box):
    require(len(line) == 55, "leaf length")
    d, centers, u = line[:8], line[8:36], line[36:44]
    tau, k, beta, r = line[44], line[45], line[46], line[47:]
    require(min(d) > 0 and min(r) >= 0 and k > 0 and beta >= scale, "sign")
    costs = sum(support(lo, hi, k, z, beta, r[i]+r[j], d[i]*d[j])
                for (lo, hi), z, (i, j) in zip(box, centers, edges, strict=True))
    return ((F(beta, scale)-1)*T-C*F(sum(r), scale)+F(costs, grid)
            + F(k, scale)*rank_bound(d, centers, u, tau))


def check_tree(tree, graph):
    def walk(key, box):
        line = tree.pop(key)
        require(type(line) is list and all(type(value) is int for value in line), "expected integers")
        if len(line) == 2:
            edge, split = line
            require(0 <= edge < 28, "edge index")
            lo, hi = box[edge]
            mid = F(split, 10**6)
            require(lo < mid < hi, "split outside interval")
            for suffix, bounds in zip("ab", ((lo, mid), (mid, hi))):
                child = box.copy()
                child[edge] = bounds
                yield from walk(key+suffix, child)
        else:
            margin = score(line, box)
            require(margin > 0, f"failed leaf {graph} {key}, score {float(margin)}")
            yield margin, bytes(graph).hex(), key

    initial = [(S, H) if (graph[i] >> j) & 1 else (Q, S) for i, j in edges]
    yield from walk("", initial)
    require(not tree, "unreachable certificate nodes")


def main(filename=HERE/"glob6.json.gz"):
    delta = preliminaries()
    families = graphs()
    trees = json.loads(gzip.decompress(Path(filename).read_bytes()),object_pairs_hook=unique)
    require(families.keys() == trees.keys(), "graph coverage")
    leaves = [row for name, graph in families.items() for row in check_tree(trees[name], graph)]
    require(len(families)==330,"graph count")
    margin, name, suffix = min(leaves)

    print(f"Conditional E8* > -{float(T):.2f} given E7* >= -16.5053841681")
    print(f"{len(families)} graphs, {len(leaves)} leaves, diameter margin {float(delta):.9f}")
    print(f"Smallest certified margin {float(margin):.10g} at {name} / {suffix!r}")


if __name__ == "__main__":
    main(*sys.argv[1:])
'''

# ============================== bound/diameter6.py
SOURCES['bound/diameter6.py'] = r'''"""Diameter bounds from endpoint and total losses. Requires Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from functools import lru_cache

def require(condition):
    if not condition:
        raise ArithmeticError("failed diameter test")

def loss(x):
    return (1-x**-3)**2

@lru_cache(None)
def profile():
    # Lower polyline in the sum of two squared separations. Each
    # segment is encoded by its slope, then its intercept.
    knots = [(F(a),F(b)) for a,b in (("2.83",".693"),("3.15",".806"),("3.80",".910"))]
    start=F(".91")
    for j,(m,b) in enumerate(knots):
        require((m/2)**3>F(7,4))
        for i in range(1000):
            x,y=1+(m/2-1)*i/1000,1+(m/2-1)*(i+1)/1000
            require(loss(x)+loss(m-y)>=b)
            if j==0:
                require(2*(loss(x)-start*y)>=b-start*m)
    lines=[(start, knots[0][1]-start*knots[0][0])]
    for (x,y),(a,b) in zip(knots,knots[1:]):
        slope=(b-y)/(a-x)
        lines.append((slope,y-slope*x))
    lines.append((F(0),knots[-1][1]))
    require(all(t[0]>=u[0] for t,u in zip(lines,lines[1:])))
    return lines

@lru_cache(None)
def cost(w,r):
    # Minimize w*q+r*loss(q), q>0. The derivative increases up to
    # 1 and is nonnegative thereafter. Round both terms downward.
    require(w>=0 and 0<r<=1)
    if w==0:
        return F(0)
    a,b=F(0),F(1)
    for _ in range(18):
        z=(a+b)/2
        if w*z**7+6*r*(z**3-1)<0:
            a=z
        else:
            b=z
    return w*a+r*loss(b)

@lru_cache(None)
def total(slopes,r):
    W=sum(slopes)
    if not W:
        return F(0)
    return sum(cost(2*x*y/W,r) for x,y in combinations(slopes,2))

def cap(T,H):
    require(H>1)
    C=7+F("16.5053841681")-T
    A=2*(C-loss(H))
    L=28-T-loss(H)-A
    margins=[]
    for lines in combinations_with_replacement(profile(),6):
        slopes,intercepts=zip(*lines)
        affine=sum(intercepts)+sum(slopes)*H/2
        margins.append(max(affine+total(slopes,r)-r*L-A for r in map(F,(".03",".05",".07"))))
    require(len(margins)==84)
    return min(margins)

CASES=[("21","3.80"),("20.95","3.83"),("20.90","3.87"),("20.85","3.90"),
       ("20.80","3.94"),("20.75","3.97"),("20.70","4.01"),("20.65","4.06"),
       ("20.60","4.10"),("20.55","4.15"),("20.50","4.21"),("20.45","4.27"),
       ("20.40","4.33"),("20.35","4.41"),("20.30","4.49"),("20.25","4.59"),
       ("20.20","4.70"),("20.15","4.81"),("20.10","4.93"),("20","5.34")]
if __name__=="__main__":
    for T,H in CASES:
        margin=cap(F(T),F(H))
        print(T,H,margin*10**6//1,flush=True)
        require(margin>0)
'''

# ============================== bound/matching.py
SOURCES['bound/matching.py'] = r'''"""Independent replay of the matching bound, using only rational arithmetic.

Run with Python 3.10+ from any directory. See matching.md for analytic steps.
Uses the rational seven-particle energy bound in Li, arXiv:2611.37098v1.
"""
from fractions import Fraction as F
from heapq import heappop, heappush
import json
from math import comb
from pathlib import Path


U = F("-21.93")
CAP = 7 + U + F("16.5053841681")
Q_MIN = F(2, 3)
T = F("2.28")
SLABS = tuple(map(F, ("2.28", "2.5", "2.75", "2.95", "3.1", "3.3", "3.5")))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def loss(q):
    return (1 - q**-3)**2


def cutoff(budget):
    """Round up the upper solution of loss(q) <= budget on the q >= 1 side."""
    low, high = 10**7, 3 * 10**7
    require(0 <= budget < loss(F(3)), "invalid loss budget")
    while high - low > 1:
        mid = (low + high) // 2
        if loss(F(mid, 10**7)) > budget:
            high = mid
        else:
            low = mid
    return F(high, 10**7)


def bernstein(coeff, a, b):
    """Degree eight coefficients in the Bernstein basis on [a,b]."""
    power = [sum(coeff[j] * comb(j, i) * a**(j-i) for j in range(i, 9))
             * (b-a)**i for i in range(9)]
    return tuple(sum(power[i] * F(comb(k, i), comb(8, i)) for i in range(k+1))
                 for k in range(9))


def halves(row):
    """de Casteljau subdivision at the midpoint."""
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = tuple((a+b)/2 for a, b in zip(row, row[1:]))
        left.append(row[0])
        right.append(row[-1])
    return tuple(left), tuple(reversed(right))


def ratio_floor(coeff, a, b):
    """Lower bound for P(q)/q^6, within 1/100000 of an attained upper bound."""
    num = bernstein(coeff, a, b)
    den = bernstein([0]*6 + [1, 0, 0], a, b)
    heap = []

    def insert(p, d):
        require(min(d) > 0, "denominator sign")
        ratios = [x/y for x, y in zip(p, d)]
        heappush(heap, (min(ratios), p, d))
        return min(ratios[0], ratios[-1])

    upper = insert(num, den)
    while upper - heap[0][0] > F(1, 100000):
        _, p, d = heappop(heap)
        for num_part, den_part in zip(halves(p), halves(d)):
            upper = min(upper, insert(num_part, den_part))
    return heap[0][0]


def preliminary_checks():
    require(loss(Q_MIN) > CAP, "coarse separation")
    # At most four pairs exceed q0, since those edges form a matching.
    q0 = cutoff(CAP/2)
    require(q0 < T, "matching threshold")
    K, t = F("3.0943"), F("1.55037")
    coeff = [1, 0, 0, -1, 0, 0, -K*t*t, 2*K*t, -K]
    c = ratio_floor(coeff, Q_MIN, q0)
    d = ratio_floor(coeff, Q_MIN, T)
    require(4*K*t*t + 24*c + 4*d > 0, "small diameter")
    # Exclude max(q) >= 3.5 using the other six points and both endpoint rows.
    qmax = SLABS[-1]
    budget = CAP - loss(qmax)
    require(budget < loss(F("1.7")), "large diameter row cap")
    A, B = F("1.055"), F("1.05")
    line = ratio_floor([B, 0, 0, -2*B, 0, 0, A+B, -1, 0], Q_MIN, F("1.7"))
    require(line > 0, "linear majorant")
    require((28+U) < 15*F(".64")**2 and F(".84")**3 * F("1.64") < 1,
            "Jensen estimate")
    require(3*qmax+5*F(".84") > 12*A+2*B*budget, "large diameter")


def spectral(k, x, y, z, m, v, w, tau):
    """Eigenvalues of the reference Gram matrix and the dual shift by class."""
    p, s = 2*k, 8-2*k
    a, b = 8*v+tau, 8*w+tau
    modes = [(m/2, a)]*k + [(x-m/2, a)]*(k-1)
    if s:
        modes.extend([(z/2, b)]*(s-1))
        h = (2*p*s*y - s*(m+(p-2)*x) - p*(s-1)*z)/16
        modes.append((h, (s*a+p*b)/8))
    require(len(modes) == 7, "mode count")
    top = sorted((max(0, g-shift/2) for g, shift in modes), reverse=True)[:3]
    return (2*sum(g*g-g*shift for g, shift in modes) - 2*sum(u*u for u in top)
            - 8*(p*v*v+s*w*w) - tau*tau)


def certificate(k, lo, hi, parameters):
    K, x, y, z, m, v, w, tau, lam, mu, nu = map(F, parameters)
    require(K > 0 and min(mu, nu) >= 0, "multiplier sign")
    s = 8 - 2*k
    value = K*spectral(k, x, y, z, m, v, w, tau) - CAP*(2*k*mu+s*nu)
    q0 = cutoff(CAP/2)
    q1 = cutoff(CAP-loss(T))
    q2 = cutoff(CAP-loss(lo))
    require(1 < q2 <= q1 <= q0 < T, "threshold ordering")
    # (multiplicity, target, sum of row multipliers, lower q, upper q)
    groups = [
        (1, m, 2*mu, lo, hi),
        (k-1, m, 2*mu, T, hi),
        (4*(k-1), x, 2*mu, Q_MIN, q2),
        (2*(k-1)*(k-2), x, 2*mu, Q_MIN, q1),
        (2*s, y, mu+nu, Q_MIN, q2),
        (2*(k-1)*s, y, mu+nu, Q_MIN, q1),
        (s//2, z, 2*nu, Q_MIN, T),
        (s*(s-2)//2, z, 2*nu, Q_MIN, q0),
    ]
    require(sum(g[0] for g in groups) == 28, "pair count")
    for count, center, mass, a, b in groups:
        if count:
            poly = [1+lam+mass, 0, 0, -2-lam-2*mass, 0, 0,
                    mass-K*center**2, 2*K*center, -K]
            value += count * ratio_floor(poly, a, b)
    return value


def main():
    preliminary_checks()
    rows = json.loads(Path(__file__).with_name("multipliers.json").read_text())
    results = []
    for k in range(1, 5):
        for index, (lo, hi) in enumerate(zip(SLABS, SLABS[1:])):
            row = rows[str(k)][index]
            require(all(isinstance(t, str) for t in row), "expected exact strings")
            bound = certificate(k, lo, hi, row)
            results.append(bound)
            print(f"k={k}, slab {index+1}: floor(10^6 * lower) = {bound*10**6//1}")
    require(min(results) > U, "unresolved slab")
    print(f"Verified {len(results)} cases. Conditional conclusion E8* > {U}.")


if __name__ == "__main__":
    main()
'''

# ============================== path/path_certificate.py
SOURCES['path/path_certificate.py'] = r'''"""Exact three-edge path exclusion at diameter <= 1.60, Python 3.10+.

The floating-point rotations only propose upper eigenvalue enclosures.
Every proof decision is replayed with integers or rational arithmetic.
See path_certificate.md. The support data are in rays.json.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import hypot, copysign
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
FILTER = runpy.run_path(str(HERE / "row_filter.py"))
ratio_floor = runpy.run_path(str(HERE.parent / "bound" / "matching.py"))["ratio_floor"]
RAYS = json.loads((HERE / "rays.json").read_text(encoding="utf8"))
EDGES = list(combinations(range(8), 2))
SCALE = 100000
DUAL = 4*SCALE
MATRIX = 128*DUAL
LIMITS = (F(2, 3), F("1.55"), F("2.1316"), F("2.56"))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def canonical(graph):
    """Canonical relabeling by degree, neighbor colors and within-color search."""
    n = len(graph)
    colors = [row.bit_count() for row in graph]
    for _ in range(n):
        labels = []
        for i, row in enumerate(graph):
            neighbors = sorted(colors[j] for j in range(n) if (row >> j) & 1)
            labels.append((colors[i], tuple(neighbors)))
        ids = {label: i for i, label in enumerate(sorted(set(labels)))}
        old = len(set(colors))
        colors = [ids[label] for label in labels]
        if len(ids) == old:
            break
    choices = []
    for color in sorted(set(colors)):
        group = tuple(i for i in range(n) if colors[i] == color)
        # Transposing vertices with identical external neighborhoods changes nothing.
        twins = all((graph[i] | (1 << i) | (1 << j)) ==
                    (graph[j] | (1 << i) | (1 << j)) for i, j in combinations(group, 2))
        choices.append((group,) if twins else permutations(group))
    least = None
    for parts in product(*choices):
        order = sum(parts, ())
        rows = tuple(sum(1 << b for b, j in enumerate(order) if (graph[i] >> j) & 1)
                     for i in order)
        if least is None or rows < least:
            least = rows
    return least


def all_graphs():
    """Augment by a vertex of minimum degree. Every graph has such a vertex."""
    graphs = {(0,)}
    for n in range(1, 8):
        new = set()
        for graph in graphs:
            degrees = [row.bit_count() for row in graph]
            for row in range(1 << n):
                d = row.bit_count()
                if d > min(degrees)+1:
                    continue
                if any(deg + ((row >> j) & 1) < d for j, deg in enumerate(degrees)):
                    continue
                extension = tuple(v | (((row >> j) & 1) << n) for j, v in enumerate(graph))
                new.add(canonical(extension + (row,)))
        graphs = new
    return sorted(graphs)


def paths(graph):
    """All simple paths of length three, counted once up to reversal."""
    neighbors = [[j for j in range(8) if (row >> j) & 1] for row in graph]
    for b, c in EDGES:
        if c not in neighbors[b]:
            continue
        for a in neighbors[b]:
            for d in neighbors[c]:
                if a == c or d == b or a == d:
                    continue
                rows = [0]*8
                for i, j in ((a, b), (b, c), (c, d)):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
                yield tuple(rows)


@lru_cache(None)
def support(k, center, kind):
    """Lower bound for w(q) - K(q - center)^2 over a complete distance class."""
    K, a = F(k, SCALE), F(center, SCALE)
    require(K > 0, "curvature sign")
    lo, hi = LIMITS[kind:kind+2]
    if kind:
        # On q >= 1.55, w'' <= 0, so the minimum is at an endpoint.
        require(2*lo**3 > 7, "concavity")
        return min(q**-6 - q**-3 - K*(q-a)**2 for q in (lo, hi))
    poly = [1, 0, 0, -1, 0, 0, -K*a*a, 2*K*a, -K]
    return ratio_floor(poly, lo, hi)


def jacobi_proposals(matrix):
    """Approximate the largest three eigenvalues. Accuracy is checked separately."""
    a = [list(map(float, row)) for row in matrix]
    for _ in range(12):
        changed = False
        for i, j in EDGES:
            u = a[i][j]
            if abs(u) < .01:
                continue
            changed = True
            z = (a[j][j]-a[i][i])/(2*u)
            t = copysign(1, z)/(abs(z)+hypot(1, z))
            c = 1/hypot(1, t)
            s = c*t
            a[i][i] -= t*u
            a[j][j] += t*u
            a[i][j] = a[j][i] = 0.
            for h in range(8):
                if h != i and h != j:
                    x, y = a[h][i], a[h][j]
                    a[i][h] = a[h][i] = c*x-s*y
                    a[j][h] = a[h][j] = s*x+c*y
        if not changed:
            break
    return sorted((max(0, int(a[i][i])) for i in range(8)), reverse=True)[:3]


def larger_count(matrix, limit):
    """Inertia of limit*I - matrix via leading principal minors. Retry zero pivots."""
    rows = [[(limit if i == j else 0)-matrix[i][j] for j in range(8)] for i in range(8)]
    previous = 1
    count = 0
    for k in range(8):
        pivot = rows[k][k]
        if pivot == 0:
            return None
        count += (pivot < 0) != (previous < 0)
        for i in range(k+1, 8):
            for j in range(i, 8):
                # Fraction-free elimination. The symmetric upper triangle suffices.
                numerator = pivot*rows[i][j] - rows[k][i]*rows[k][j]
                rows[i][j], remainder = divmod(numerator, previous)
                require(remainder == 0, "nonintegral Bareiss step")
        previous = pivot
    return count


def top_square_upper(matrix):
    total = 0
    for index, hint in enumerate(jacobi_proposals(matrix)):
        for slack in (4, 9, 21, 43, 81, 163, 327, 655, 1311):
            bound = hint + slack
            count = larger_count(matrix, bound)
            if count is not None and count <= index:
                total += bound**2
                break
        else:
            raise ArithmeticError("No verified eigenvalue enclosure")
    return total


def rank_floor(centers, v, tau):
    """Return a lower bound on squared edge residuals via the rank-three dual."""
    matrix = [[0]*8 for _ in range(8)]
    for (i, j), center in zip(EDGES, centers, strict=True):
        matrix[i][j] = matrix[j][i] = 4*center
    rows = list(map(sum, matrix))
    total = sum(rows)
    ref = [[8*(rows[i]+rows[j]) - total - 64*matrix[i][j] for j in range(8)]
           for i in range(8)]
    diag = [val+tau for val in v]
    diag_sum = sum(diag)
    shifted = [[ref[i][j] + 8*(diag[i]+diag[j]) - diag_sum
                - (64*diag[i] if i == j else 0) for j in range(8)] for i in range(8)]
    trace = sum(x*x for row in ref for x in row)
    cross = 128*sum(ref[i][i]*diag[i] for i in range(8))
    penalty = 128**2*(8*tau*tau + sum(x*x for x in v))
    return F(16*(trace-cross-top_square_upper(shifted))-penalty, 8*MATRIX**2)


def lower(graph, degrees, n, long=None, custom=None):
    """Test a common reference, a path-colored reference, or supplied edgewise data."""
    if custom is not None:
        require(len(custom) == 38, "ray length")
        k, centers, v, tau = custom[0], custom[1:29], custom[29:37], custom[37]
        v = [4*x for x in v]
        tau *= 4
    else:
        if long is None:
            k, a, b, t, r = RAYS["graph"][str(n)]
            c, s = b, 0
            ld = [0]*8
        else:
            k, a, b, c, t, r, s = RAYS["path"][str(n)]
            ld = [row.bit_count() for row in long]
        v = [-4*t+r*(4*d-n)+s*(4*l-3) for d, l in zip(degrees, ld)]
        tau = -4*t
        centers = []
        for i, j in EDGES:
            center = b if graph[i] & (1 << j) else a
            if long is not None and long[i] & (1 << j):
                center = c
            centers.append(center)
    if custom is None:
        cost = (28-n)*support(k, a, 0)+(n-3)*support(k, b, 1)+3*support(k, c, 2)
    else:
        cost = sum(support(k, center, ((graph[i] >> j) & 1) + ((long[i] >> j) & 1))
                   for (i, j), center in zip(EDGES, centers, strict=True))
    return cost + F(k, SCALE)*rank_floor(centers, v, tau)


def main():
    for table in RAYS.values():
        require(all(type(x) is int for row in table.values() for x in row), "integer data")
    graphs = all_graphs()
    require(len(graphs) == 12346, "unexpected graph census")
    counts = Counter()
    worst = F(100000)
    for graph in graphs:
        degrees = tuple(row.bit_count() for row in graph)
        n = sum(degrees)//2
        if FILTER["excluded_unmarked"](degrees):
            counts["degree"] += 1
            continue
        placements = list(paths(graph))
        if not placements:
            counts["no path"] += 1
            continue
        first = lower(graph, degrees, n)
        if first > 0:
            counts["graph"] += 1
            worst = min(worst, first)
            continue
        counts["expanded"] += 1
        for long in placements:
            if FILTER["excluded"](degrees, [row.bit_count() for row in long]):
                counts["row"] += 1
                continue
            value = lower(graph, degrees, n, long)
            if value > 0:
                counts["colored"] += 1
            else:
                key = bytes(graph).hex() + "-" + bytes(long).hex()
                value = lower(graph, degrees, n, long, RAYS["final"][key])
                require(value > 0, f"unresolved case {key}")
                counts["edgewise"] += 1
            worst = min(value, worst)
    require(sum(counts[k] for k in ("degree", "no path", "graph", "expanded")) == len(graphs),
            "graph coverage")
    print("Auxiliary graphs:", len(graphs), dict(counts))
    print("Smallest spectral margin, millionths rounded down:", (10**6*worst)//1)
    print("Every stationary LJ8 configuration with long-edge graph P4 has diameter > 1.60.")


if __name__ == "__main__":
    main()
'''

# ============================== path/row_filter.py
SOURCES['path/row_filter.py'] = r'''"""Energy-free virial prefilter for LJ8 with three long edges forming a path.

Arguments are auxiliary degrees (q > 1.55), including long edges (q > 1.46²).
The squared diameter must be at most 2.56. True means rigorously excluded.
The full argument is in row_filter.md. Python 3.10+, standard library only.
"""
from fractions import Fraction as F
from functools import lru_cache


SPLIT = F("1.55")
LONG = F("1.46")**2
LIMIT = F("2.56")
SCALE = 100000
# Tangency points in millionths, indexed by long degree and then medium degree.
GRIDS = {
    F(11, 4): [
        [1073037, 1042062, 1000325, 968825, 954650, 954650, 954388, 954388],
        [1024212, 987462, 959112, 954650, 954388, 945725, 933912],
        [976175, 954650, 949662, 938112, 927088, 917112],
    ],
    F(2): [
        [1114775, 1071725, 1032612, 1002425, 993237, 993237, 992975, 991400],
        [1054925, 1020275, 993237, 993237, 992975, 981687, 970400],
        [1008987, 992975, 984050, 973025, 962787, 953075],
    ],
    F(13, 4): [
        [1050988, 1025787, 983000, 950975, 934437, 934175, 934175, 934175],
        [1007937, 970137, 941000, 934437, 934175, 926825, 915012],
        [958850, 934437, 931550, 919475, 908450, 898212],
    ],
}


def _entry(K, d, l, a_int, limit=LIMIT):
    a = F(a_int, 10**6)
    if not (0 < a < SPLIT < LONG < limit and SPLIT**3 > F(7, 2)
            and 42*a**-8 - 12*a**-5 > 2*K):
        raise ArithmeticError("Invalid tangent")
    b = -6*a**-7 + 3*a**-4 - 2*K*a

    def residual(q):
        return q**-6 - q**-3 - K*q*q - b*q

    short = min(residual(a), residual(SPLIT))
    medium = min(residual(SPLIT), residual(LONG))
    far = min(residual(LONG), residual(limit))
    c = (7-d)*short + (d-l)*medium + l*far
    plain = (c-3*b*b/(2*K))*SCALE**2
    shifted = (16*K*c-16*b*b)*SCALE**2
    return plain//1, shifted//1, -((-abs(b)*SCALE)//1)


def make_tables(limit):
    return [
        {(d, l): _entry(K, d, l, row[d-l], limit)
         for l, row in enumerate(grid) for d in range(l, 8)}
        for K, grid in GRIDS.items()
    ]


TABLES = make_tables(LIMIT)


@lru_cache(None)
def _minimum(table, degrees, ones, twos):
    """Least sum of row costs over remaining assignments of long degrees."""
    if not degrees:
        return 0
    d = degrees[-1]
    choices = []
    if len(degrees) > ones+twos:
        choices.append(0)
    if ones and d >= 1:
        choices.append(1)
    if twos and d >= 2:
        choices.append(2)
    candidates = []
    for l in choices:
        tail = _minimum(table, degrees[:-1], ones-(l == 1), twos-(l == 2))
        if tail is not None:
            candidates.append(TABLES[table][d, l][0] + tail)
    return min(candidates, default=None)


def excluded_unmarked(degrees):
    """True if every placement of the path on these degrees is impossible."""
    degrees = tuple(sorted(map(int, degrees)))
    if len(degrees) != 8 or degrees[0] < 0 or degrees[-1] > 7:
        raise ValueError("Expected eight degrees between zero and seven")
    for index in range(len(TABLES)):
        least = _minimum(index, degrees, 2, 2)
        if least is None or least > 0:
            return True
    return False


@lru_cache(None)
def _known(pairs):
    for table in TABLES:
        total = shift = 0
        for key in pairs:
            _, c, b = table[key]
            total += c
            shift += b
        if total > shift*shift:
            return True
    return False


def excluded(degrees, long_degrees):
    """True if the assigned path degrees and auxiliary degrees are impossible."""
    pairs = tuple(sorted(zip(map(int, degrees), map(int, long_degrees), strict=True)))
    if len(pairs) != 8 or sorted(l for d, l in pairs) != [0, 0, 0, 0, 1, 1, 2, 2]:
        raise ValueError("Expected the eight long degrees of a four-vertex path")
    if any(d < l for d, l in pairs):
        return True
    return _known(pairs)


if __name__ == "__main__":
    from itertools import combinations_with_replacement
    profiles = [d for d in combinations_with_replacement(range(8), 8) if sum(d)%2 == 0]
    print("Sorted even-sum degree lists before graphicality or path checks:", len(profiles))
    print("Excluded lists:", sum(map(excluded_unmarked, profiles)))
'''

# Compressed certificate (LZMA, base85).
DATA = {}
DATA['n.pivots'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;CnPLuU!BD196q<oQUF1)$ccmO1f45k%VNG2AN%*Kuj8mGL%NMgJ@NT_FITL`%iLe2f{^<^22LU%QcbIiHkzXN@1s;9HN~)M{I*I)1'
    '&miOYB7$h>)i6TNTxiSXgjt|C{jXZWh|BxnrcGgGyrL1Es)W61{e;h>oSZdX}5Vgj5^rg-V#4iM{%z+hVi7&r`tb^NZ)-5Y=d_BNpbROf<dI15Y*E=~LU$1hr4SVj|^eDw{)'
    '!+?%g!-mqM=HR5e0L&noglWDwk&Cer^osZRRXeTg{r)J5jqM5m|{}JsTm&afSixuA$Iy#XqgW;4x8ecsrlk0JDwoy(<@V?@~C%k5a2g?%P$;U`NYw|XN!E%#)#9>>M%Y;EZW'
    'iK6HWfhTV(sop<`^2b!Jg{77o@+T~JnHr^L@{nDL&nv5U@dq1f(mb?MNE0Mt4_N(^z!J9@Y7eint01v>qt-ldAetfGm`riD7st;a@2%FODJah#7=C#RkHVeI*gGQE3dcyb9h'
    'u8XIIz5c7UV5*w#m)*=+f>oG9d!1;CMy_6Cw_hi$AecxO1bcU4Tv=fZ(TY2r>iB~o=^E22Mpq!vVrRP0sRt_U7-zqnBjY6E%1!BU!wl;UI%*?H~~8Kh@ahuc_LPaLR3#0|D{'
    'nd69f+o#TQT}8#56TeNPHq|YNxwpQ}p7I#UdHIb1jUBj>uK#|v@w<IEl^?rk{dA&fd1o`s4VceSl}I(cHgOn;@DuPcmYH?3q1S&&0b{gp6G@uY(5x$OFesG|%<Orek=ED^H)'
    '&bgP5Tb9>o*?-gk*jr-0_=o0K;fIB29}fGaFPgUh5|JP;8rXp{V>fQMwv24DhOJ!Crg;xgO!Zzr8wg!Ds~?F{gL~z)Po=kMFOrPAYFF`cx$C&jOE1=SLUQ>o!gfEP_GOV_}|'
    'l3bypa;NW}{aF&_SOw1Jr5|~p<t4w6+mJ1uQb&`h;`lrHWL|m$%%$?%3@F}o=Gm&4|HTmPx@WB)GOb1x<SoUTzS{O22ayi2njk&>9&|K~y#pvuSvln2z4v1`?Lui<r!H$l4I'
    '&#3c=81Hm%pkG|Q<AqwJR9QEXvGc`8yEVs83<e-anHChwZQ@N9%>P~I*->>l#%!5%O4xTB0ugak_TAUMJqOM-jPP<ps&$mYQ?j10YHcmE22-FF~~I6>T#rP&&UveiYEOe*71'
    '1P+E8(5b>L-D$N{(6K5^iDe8c&EEVRrs5Eu7Swrh?iGeLq_gxa~CB|c7dRgpYS0b@VCcO`sU%eISwkF&(a0yC^Od|IKDwXenWPZgPh3Td2$nxtwy{feOUH6TWvNlYE3K&DD}'
    'j-YhZ^5Gpsgb<bAA<$=B@h!6gN|6{X%)+;=VdGa|Y;JXJ)56OTEW}^0EWRDYI9-(5;TY=>Lz^I0hH}E#Xp*$F)%xQ(wL1gbZz=BZR!M4UKxH970zmuC#bcT%R}tgen)yJkCh'
    'u2Zml<CM9;Y%bpnvgHS%ZH7l!(|;Y;pbeQ>Ed*W_c2;LU>{hI8KXiE&jsGVE&O4un>m2kDTX`>io3tt;Q3N%y`GD!|E~AG1k|3lZy^DItGeEq3gLdt_TTDOOUN}>}|tyh^@l'
    'praOT&My;-w&(%v}DIheeVfB+Y4;7|HG-LLo=_T_p-A~q)XWHX2NwvoqYBzSyVw_+dkm!S>ci|fH<#g%ZV(wGpYc?NrkmkkyVfjA`uK!|$B<*-%d7DB9pb6K}X1JMwgpLd)!'
    'sDi13R^qS)!<R+W03G#9Aik_3QmYesf~qQLk2Mp7&CkF)*)bDdm4yaUn<AJGHc0v&o~y<F>r97c?#KN>ZfhpY1VjC&h9r;BQjEOdM68#DW6R{hipBL9C$)`KkT3bYxbeDoK6'
    '|g`_rP3rMpkb(erd0?65!7ASpRqZdm!u7)X=KdKf^@LpA)WH4>{%?Jv=Mff#VzddgH}*ubR9Kd%n+5jJo*GJ)mDXfhj_s3JsU((aY?%m#O#Q|O~wR_Dwrb7A6;vkOmZ#JvUe'
    'zsc&4e*SXK90}?tC9|8Z`EO!yU%&+9y(j2Zkj46~4rfviPQZkmSJcCnUz@Zu_1ZEP@3Ifzrwhx7UezunQXXUnHRDEq^9}>;)EK@{0mnj)l)c!A_RbiPZs5l>KWIZ=tt9Z)96'
    'dXunZebe@mF`P&S~@B7fcdo)QZDbMfu%c44nHjry3P4BF{}Jit!UoQ>uEp>_wgaCIC<32P5FRx`=)j)?)eiKpr%eSOO~wL}=|T^4g{N|95h!P~kPo&yA9i$hFnkaxpM1&d-T'
    'SsH6r^AUz(cSE=(^a?VyL`f#vlD<CV`5-DvjceDtpJDFhJPo5GL^#{&>V5{nBT|Nv7<%^_U;v%#<9i;iSq-IJ7*NaKdp*eXzNb{4~z?NFg-gJRi!pp=I^S%*C6G?RiNZ({<#'
    'xn+<@xoA#!?uX6=vU$7>~Gou#WS6-ckCeLXgI|TXuf+CG1u8%20v=>l|-zNe(EfwaN3;0-i_&l?>6mb;to#?xAW&lP7#%RC<P<LC5ZNd>IPGGSLFZ1g_$Gby=-hifx}tZxI<'
    'JM3oxC(LS&{q!WuHUcrN5{Iv{2Ml<%29P1WlQ^r&t~lwQ=|5{zV1P4O#An4j~lt&|F>;`kLFBbQ}qO7vkyOvMvHoMJ#3yv#?8FQ{AQN#)P!0%!mV&m|{cZt~oMV3KP4isTM1'
    'BPf1f@MA$~$>?V61Aim9e%NGazUD1I*KW?6V5;BpBTDE=Q`_Fo2VYeWAN}+b56@pX&<sj?a}Bp2@H7#S0x&Q%vgC!aIRqnDFHxwEszNDcou2^Vw6XaY#+iAPvv!KYD2pqn)='
    'hsp<3~l`mN{_AVy->N=BHZB(;Pz=CK*+LE35NDVX|MWf!fW%I^3k@E_((JImxUBHR%6_5y=xYkID+f15@r4;#G_T-EBBaA}zn3M++wb^}KKNyNJ!Hnlo>n%Bbk<h_=vzQp#C'
    '08V{^bQ#@?A|C1hME0)?#hq2@wxF4nDh(h*93Qt*=x(tNp)x0+(%As%yDk+9UYCrBj2W=OfIrkQeSPW98keOmN%WNtC_0$CX!^xY8%sF-a^x|PQq0Ry>W&LAM0!BfV?*CFpt'
    'C<y~RxOCE8UwiE^4{QCJ_=);$234q($kyIzl^2jbWZd<{*~g(+pKKCfD}P)CD^~jmi*&6UgNL8OZ#;yZQqQUx^biTG$~jG=o3s)*bSk;5oB9-Am<EFqd5W@DbzuOvG|b)L>f'
    '>8)NGwEh6=}CeMEM`+m%<OCzTqYX#Adc0A5&qilVPY(Fy3LAEv8=$kd*=LBGJKoRhAqsL#_zIm>M}7>`Z53GMhE3Mx;7h_QL^?q^im;c8M(=U_~s1@@y;+oXJ)<~6A{y87b4'
    'u0nH5DQ=H`VLl<>&c*C~8`2p|)ZLVPjcIeUc~AWrVQL3}Ufds(VtKN*&8*s{Q_%D`F2J~me=wZ*SqN-ehxmSbQT;xcLaLi7guwRli5g0l39rylkX_XMkKHh_Svo_l1G^iIid'
    'dP!|9@L3bE8|!CYg$+KfguUT)GomJCjuY9F1Bf?-!>eSk~(t-ifnyz-;q4OljxZcHF6;^ueF#h|JsNIOEpDA(&aB%R`2gO^9+l>5iL}=@F%9?B6e28yRgH?Neio_M#BHUwpd'
    'NJtA}54MWTkl;U`VKtn{>kbw}AIPkIH-cjGV9~zbb#wF%*eaMlTzL{hFMJ#3vY~49|yEwuB?9F+!lMsIvw6wQf{t01HJu(4W3@vOtBI=hMi<K2ihIeSvZMPVy$1RuKCjHr~Q'
    'b*5cCB2~#^8Qlk<MP&JOyv%~?-FXypP0g1((1iDYK|H%4I7adVFA?W3gw+smC<g_STJz@bY1Wwu!XyC^ZHdN0^12LvG%x%6L`XheW)7%#2#XQy&dY~vg^g?=@8OTz)6+0rq*'
    '=D_#qoR#(PCdHXM2My;C$!{J>8?1MbWn%2CwaY~&~ss~OR;2Bk${+jT!2A^JS#d`gMHX!${OR0;ReM!)+eqqHQER;|G!hZ3yc+HVa%q{k@E4t6MXw{s!x#d0wpu_EwUyOK8U'
    'FGo5u0!@zCRxZP>4R^@LrC>4`5+35A_H8Gua$g~=&t?0s`)d6+ww(zLJ;#bMW_~Sy69AYt21b9Qo2g6ms2OH}P4IQA=qG!`DVWUgJ0c)n?Cc%nrm2rrGl5}s&$w^^R8_;{b~'
    'qFguNGcLiIOWcpNYDuA~zkkU7viXb<8I>v9#9iIuzOvK=YlB9Y+g!$}21D)$6|;tF`ljjF=LD>zty<RmWi%{DiJIhi~THa5TCs>F@QYg7YV{ILc7P1#2{5W+F$H*JJQ3(c@C'
    'CNU(DMS{IjU#ab$lJ1edQ+9oic2rWzHbg;`k;Dp|hvwKKrE+N*~U7yb#^7n7U3(=}^V!e}Z()247&ph*!xH)WkJJuVz-nY^ela_tzC{_CW6qOSNZg7xH_DD9u*L>LcE2i9k)'
    '!31RCU++AKF1-$Irs(>+Z*aIuxV>(8Q)gaRU8?+q*i+qnrawub9cE=Yo(2<7;}w}@AjapwVk%o<Nv)7HZreD7Iux7pYTY8xw-`sVTxaIE>Q#5(M`T0`EcOFc@tDPJ`Yxs+O)'
    'Ut-1xk#I9j4kXx8ZWwGRr`#5;0i9_P`?r*9Fejs<1+HD}zbabEePeX^{ry9P%u4!;iVMBK5y;*Kmb&5%CdnU;vAJH;s2?>2Y+VQ<e#cH6>31N-1m#(x`KSPo&&$Dd9vI4O<!'
    'Hs;l{-7(&r^Vc)9PMbOBYZb@a3@I-#B`@EMO!IwKtN<<U`n{ugcX*sgS3yH6Kynd5|4X)$#B^$}zC?|=8|oXURT7eS-vsD;MCH-qt22naQt^?NV;-ak3pRm{@JrJn_D>jM#@'
    'q8(`N!Q))JAEc8d0M%Z-()INm)7)E}nPCFB$ToDdlRT!+Yn6Zp;FrN4!rM@8^21-C$>lm*j2I&t!enzLtEV7?cYqWI$eTf5jar6p8>6-@%OD^@A+&k00)D5aFdl5zOU@rr4y'
    'C(C+Oh2O}Vm2R$33#k$EU9<z#m$m>lBqWaG;Y~!{uP4Wi4LDb*O{VMt#9i?5i+a>K?mG5W$4J=3}<Y@a9Rx|LEvTm}}fF_c-A<)a5stDGeOO<Xy*Pmj6|C&D+vAF#2z(qOI+'
    'pdZUSPXt7!-%e#?N`?L>|!=_G;(+aK5XIG#B6Uhh!|FRbkVPJLfUrXj7gT<+rq|^(e<=%pRpV+!il$yCBn%(&FZ1;&F)kQ5$;qOdzYXXKt?Qxm6GQ~<(;hgA1Fl4CZE-DVK|'
    'UxRY8@Fsviiwm(@}~2Ob4T;>R0o1}jlXa;1qB5t_#Z=<9nkNI=F1jR7Q|m+|rPb_dLhK?O-Ud$ORTC$0lgry|S<uDet{>;_U<h_tkEc?G#IA+Ya)?>y&}EJEabI#FA62CU=o'
    'UO>jUyVweRY9M`#;X1dLq)Dg82|v*ZXLV{mvsn~Db)P7l8U?zXVEA>HzG1VuspkCH4C1S@D*w?JPv-z6GSUZb6^wGz7-hvv;iOD_j!@>$ro=@e*|oYI(hhCTM&Eab21Rdq$z'
    '5iKbs({7h0`xAQ(ITCJ5(LETK3~jp{~0^d>+mVB4c5OBCCPJY4CJ=Cn+`gwICz^dq8t~cPN3%dM|&P%^XFuwC1Vd65rpfaK(_S&N&oxrI_`rKwUSkm{5X!naMG?Q}hMO8Hmw'
    'v`1bnm=4dtIP?^j)b8iNAi65^F>XCQ|OH$QFJK`k88oWNOxcjhYxk~x)HoM%oCNvgt;bYi~A!w$gK(13cB&gUV)tUpfS!~l5Q~R)E>Iv|O!IWx1zwK^U`mAgBGSF6#GKVmm-'
    'fgI(p2gZgHGX^Y98a93qfX+TIK@KZ5orycOYDCd=`oY)r82b=QzSBaf}#R1?vx~BpL!xv;_T>k;=V_t^CM5aTBgAg@asz}x8XH;h@CJC%mNWfpDpT(?7Fja8%lBX%d$vr8<i'
    '71kn+2z(n_vUw2lcZU~4yF;vhnCrU$K*Aa;C91D7C1mjNC#2B4)hya^mr*xhX^K8oX=s=40-G@?Boiq35ziX7D~|9eN`7?o5AC*lsk+W4h3f^;LB+|+4n7_S6&-c#-ykrW&z'
    'Slnf~Jio8dXvZym1$>gdP(+R&?{kFf&t56MYMebK46Otl^*5=jR;@0q;HfNvjqmvy0=Vbr2T|B5bM@&R-DO-DrWI$RWFI>EJ-oFJ(R)Efwp6rwFKhJ%h|2J3y7cH|>u;1AMj'
    'tgh>uLXFJobHZmU!(pTq>B?#_}pQ=rVc79aJmFR~SlBi{XR*i;0CbIDvP3HL#>xh(goT8+utFKD~>&OTr=QU)&X{U1-tx>51sy<hS2Nnh~rN7;*gc2rl{M+a96v>^zF6V)LF'
    'mcCwxPa5$)`x?~q4CV{G5E3?q8Fvs{bDJ;pntYl8oxz!bZH;GF&kmOcHTw0Jpn|h<r*y}NFH&@fxW0zmv!%ezO)s_B#O_SoSvG=P7yCrS^{1OV%_hw+{@%>_<5M+3#tkoR|m'
    '$YRDsEn{0#Qew|i+H+AT047rMDGm(ATIWI#@$wM^#L!uA;PT_`guFpC2Q?T9NoV6>NIbd#RgHIhmi4sK1(YNL3rDB$9A6=o+U{foEhxj#mhz%y}O7*d{Y3voJeIoV`S~83cn'
    'HNx6tig&jz9AFD>DVE4Q*hYL5Z^uKgLxjiPuyJ~7t=X0R{*$bruL0$X|Vl^t8LfEH&`m~Vjl^4pg=ad80(H@kO_$MQ*gY%TCJCQhgCaCyCjl%me>Z|%n)_Q`6>Ve!}s>KE4b'
    'avpi^do#G>%XQVnP&IMYp0Ovt^~KAbggP#vP;k!)yb|_?g&bSez&AFbEYlJ0wY0i__LUht^UjG<(+FBwat@{JLdc^NIVwcLpRXiBa{|rTkSxrx%iBXlCf^B9qAqSYXJtV8US'
    'x{u!4)I;I<F+6?C~1cU=riCzhDM(&iy8(G|Iqhvo)s{3|p7Ch9qufw%L{#D`PHnyPWLnp9D3GJjAe@$dz-!F*>a2i0$g4Y}gW;-h-3ILi;m`U1=16vk{r7`0dLyXE*=Tj8I3'
    'M)YZRCp{b><R*9lEi5jg13irkj3r$|N#x|66xac@NhnV-RWFW!{MyO^d!Xro2h^~Fv0vaZj=QfhW+;diX(EN-BHS<vX(`TCVvq?83L>y%Sl4T`nhfBUp-hdTD=`9Jq?S&u6P'
    'pS>{HSmN_GWkUuS|SZtND<LT&PA*|eZSE$5?TFq>@2)}>oB1JJ<J!sMT)0F7f{~x7v(LRNl5p*!Gf+7<PHPNxpV#6owNw~4FrSgoT_2IO$-g&C-64ai$n%$B&K*eS^WNa&yx'
    '+EMJfq<=E46Y|GhAe;{x4hZyO(9fO#RMYlbUZ67y9BysESdEQf+FVmqA=#G=rk&WI%|HoaIC0*boTS`iDuwC+DT+jgh91$LXhZRvw&Pww25-};uJ^u{K?AOe{AIsEf%3u1zj'
    'j&nIP&3XxA3ye=DS}_J&Kl_vPg7@K`2n`uvNKw$$$55O)!XDZnli9xWX1^ZARPUc#+&U-SXX0Aaluuw+zh`d+QX9KwB?@cVF=BD0U}}Q6p2qrsur9P)hjq)PG-O0>UNWhHl;'
    '4*^QX(q1V7*-id*gP;#-4u1SHSEn34`jse4}8VQQvWMrwBPZ#<865u4uTwp7gxYo9Ckyq2G}-jN3U^TpomHa~^mle#Op{8aaM~h?S-Fyp=BK{c0hDrpA8_vEKb<4fVe=Qx8l'
    '31srb!XoB59tJ_YQGE|x{*+I0ALkFpzXr38Tv}*Ddqwb=F#&~kA<v3<5V0<&wXOY{xMgCMBX$c$qZ}tt+q2J^lP)QB8ba_8b&PkvQ&wtjVn^St%g-sO_cSH1jy^g*+Y~|3W;'
    's%|c80Q|Ofsb*}n2mP^EA0!?U1NM~37m7v{lsa9nq|Zz<vn=&*pp+7Ly2o<ioc@7+p0+EPFu~UYo&hoSIQ6PWIXvqEfXg8AoxO2q<i)#KPMNo!8~wQy;#f>m4Y0ow4ZVnXc{'
    'W8Mt4BykIra1sJ-5qvQ>y7=oP#=GW)k_0|Qxk?+M~Qr$?LC{ogNydJBzvvD*3J{cQ^GS|8Uhkxt#b&1WuwCa!gNgAqY}m38WYKBJ$U_XX`ab5IrcyQJDPG5n=^<_Zy?Z7-6R'
    '<dTSFbZibQWS?=Bbo0P9@GWx2!@r@$&y@f_IrD^Zsa%o{C(x*{MhaPpR~U+nnAcXzG_V5WmC?N%yIGEWwMfN-TY>3VbONs40c;&P7Y!aq4d6fG$r1&ft5!_T&3fLEcRS{->~'
    'mwGcd6PU4c^>3-aK@rqgB+)f?nka!lpG8BE_ug7t@ZHC4TZka3Kvlru==AxmVS(&gQ)22a)yMFxL)mbM;RyB72WQ@tD3wO$kdapaN}gzfiz)WH^HZZn9N`t$r6(!<2}-##HL'
    'a6J^<dN1eFOYIO9syqpAHmI1H6&Rlqix~huJT(j>HtpN<|sdRSdB3!tT8Rfy?#YyZbe>S}v4FtUzy+FaFZgED#f0Z9VdIj3S!?G|+xYlA_!2rO?l38H|M0_f|^j!mHGzd#sj'
    '2qZk0Rgn`%fCO*G>uKSrvI8<xVTK99$#@ro<ZNyHwEoAwa0vIe<Ah~G>O2J&pcX$x=!fvgzf2Q-;A+5)`s-#2`9qf6oA#{Nk;0MRvY`hfaTBEynutKWMON-k#MMxPpqHNAC?'
    'Nhu|)P3LH`;uzRx<$p&yWO>VPYm-7#c8l&i9*A0X28XKP`qTO7q*_moy6dge$P0N9vq<$i@g_{R9EfImiTaHf54%U)c3I{lqUteIX$17eGaDbvK{-W0Ffs9$I(%U3S8cOvZE'
    'PB;c8gW>!}wE7Y8+LdAMgKa!lJd@~^>0CNHls+73a{vb$fDFj(n|=Q|oFHe9uo6^olHqj4h0NR3>ZqNsaT+EVjAM6gYL`f*!JMHEV7IFF?k%WKtNH7W>8~?j)LAcPuU-1aUF'
    '{gZUPPsNuy$rKAH+0ems#?M39@K7e7Drxko^dq)-HZWzr!TmbZS4~iAu|%SAM5=AIx9?Yu66~&`@D5E<MrA9tI}%4El)l2fDLvC6+C{WWe(7y+#wz%7@F}jVLeeHW@wMSDKR'
    'F;3=^#DV#RQk%NQfA_2$%#IAA3Mp)U0m^p!_){1VAOV1>l*)dTAP@?PwovgF%x6hUe8#X+T)`#dxA3=h&Xq&0xJFvqY{4cnbeV1$Fb2PNE&0&_!&Nq?xLx(Rn;Uu0kRNfzpj'
    'D$;$nA<c=lch%bBS2Ch%0H`MOGoa<wMglH(@%Z5VN(Dt<~OyC74a$f<xaSAJo$P=G~0Tqbo7S=k;e%WnNnq*YHqec1ssg63B`aUHO>`hp+b{zkkERc&pYA)@;uJSvDUn=$*S'
    't5xv3pK9^iQPm+2lLUs*O&OF|#{2ADk6`q6p~i}mUEt_>^Qa!?tzSI)2963!80aDtisFV^-$bUSIC#-Gp5>F1On3ZHg(K;rRcx^lg(@qtX4CeUQMISl2Np*$uE#bHU-nj0}*'
    'NZE7#0glvCsez|urTw!DdY1rN?(keD62A5B2zhIvKk?g|GDD|@-rEK0?peJc++;|2NALVTf(!}7vz{j`Dzy+VhRA#I$r0;iIrZ-%rj`EG*tY@y>>G9fY;<rz_cY|auWz?H*L'
    '8w=!YJvfo{S-(6Q2(1!yuzBixKSl)07ZEQK^vZa55l4$qUXk0fIYOzC}D2UA>j_Ats?bCG*Z$&Pwr)#C#CM=~6GhX2-r{McVn-%B|tDXt+5*zq=`j13+`M4p{hBz#tv9qPwI'
    'G)p==Ho-Juzy2<1x|4&D2tumVrgX2xn)!aY$=L(t+4^D-r|2WQhDutp(qd%Oek0t9gf)%^W8hV%5dJWN#c-!EMI;N{km_B523ew(3><{q;NCLi;s#uu0%7o0K{$=*K3kR?Kd'
    'n5;CJS0w~hzdE_*`ng~Q0bnWB+XqW+2Jw<cxLy_eimc{2g2S09CDtAAB8J)IwJ(P=aEZT73m3yy<tKko_%(o`S=8RuKhJNKDC(8|Dl9nCp<%RSX!@h@-0X!tdrtE?*>$k23g'
    '%7wnKirUsd@!t&}CzG9x%VuJ${iiA;V?(PIBZ1RERZ%bc*COoa7kF2nS1(1!tnu$S#J*Qa-3-5|Ji{)^z{ZI|{;<eI$A)E(4*R|bS@N=$I#VP~4&Y2x;ZE1`Lo#WsrrDyjf>'
    '0nG6~73mMW0GT^pHE+T!>c_|EZ$efDpsz4+O(!mM^s*k`Y*#+p-KcnrZd0Fs{{lMup1e!lwPq`<zP&iwrg3afU9J;c&bxExh9ww;5RvBRyPlO^TyaQubc~c5pyShJ2b0i1Oz'
    'QnW%fTdHQzm1uZA0k#Kr3h7M;Y`*GC<?UM<{CkRRo(<jyk^xM3lX0eTB~?kW%`?NvDb-Ja=?+TeS#$-`sZ<2h(O&^e&^r=>>Lru?_CSYIy*MQU1`>FZtquSb$+hb51IP5RS+'
    '?a;|Ale^RJPVo8e(iOF3N15J$4OOGxdxG{2cDDs4$Uy4Q`J<~q_k}9E!D^*?M0#rSMmOWTLzc&;v7tv}LoxOlKBF+^V#LcidY@xeXMgIuWApExM6ayRkU^JgzPfvDwhibmVZ'
    'n~B=Nt{5PekxL14$Am$sQHdoL%^*u&vuY9=bW)sB(d%FU=Ia5G@7N0=u2%VZ=H0iE9;gBM67C$(8XGo$#sV&PO|k;Q1TFC_yV|ySeS|MB)~As{(^B;PN59d1Q3AqtPb|L$pw'
    'dTjeg>K)lwTfENc92u_~sPtZn<Bb6WvL>_ar_qA^}}{6Dt`ka_15h=6hf3_*gq+-Bfc{SMYYG}ibe*-w1;@upBYTEo4AE+G|U^;zm=gt5PK_@ZGISWJF9FvIt*r3+~vp#KUb'
    '#&@v^7S5$sep^_ZCtuSprW6ax{ibhK7A~>#ca%hq)1MrO)$t*PH<v_q8d9L%WuKgl{AcKKvgLHdBQ&+Cz$iFx0wJD;gjq#8H;T2^K;StCqF#O*y-b}QIc2Kuxbh{4?J<GZK>'
    'R$yZFlIb-XCo>Wu07a0u!cF8!=nqR1>Y(X>MaDUd}-pJNUdrx);cBk?eEq+Lk^hYGdXy@+m{jf_VRr3DVVF{7$f35X+>+_h~&gX$kAjiaePV9Qr5I(RrH7BWgYn_>oD>g&3q'
    '#QE@C1aFn3v_X!<AI&Y174r1RxNN)0>JPL}yrt7<`Wu1rkpb;k*ZTQmtD&<s`bP_&38UifeEKtoDM*o9=X(~cA^tN;3eZSAL0LnROwZ^y^cl(c!R<5ljlg&Y)D4?W8pfE%h7'
    '0!eNEB}}Tw6Xjh9}onF1vccJLds!z%E9%~<c1=8@+wXgiDunxx+cfi3kbOz<b6z$bV61{$uEYJbq6>_41D2+Hi*6S#{xMZgiYKaq}ee1<8%3ob6y^hq4nNFaT!Ul^IZ9FACc'
    'iIw17>KN}_Up+#eMayTm&<hf`+?l6lpen*i}er{sE5T#;2Z?732+s~P++^2!Dvs1N%qOoGG66)!-#!tH2A)*}kVcV|w$Y$WG#Io12}cg`x}UXIj+IGx~~8C1IRVk_M3Fab`+'
    '!GUNKJ6kR!`<mJ6Wl>|B!5(CZoAqDmOhtSscHh}_CJ^hY2|&rnDkjFEo3Qz-9}`WC1}Yzd*JyEkZ~?`IO?6PGhrGC$<Z}py+x2eUyJ!CWq`~+t8R{0huF!4obIB+EXB5vfXw'
    'K#>i+9Y=i1H#h<d&eS1~`KT!SqS?Kqa*va~Y{hB+K{MEDlO#DDtFLl64#a8pLS_1`W<Ua?O)#hWT&u!KfKzE;0RiC#1F3Xu{@m_2SZm!UiXV>Gxp;PnoyC4bY06R127d%%&I'
    'd8s)3o46%m|jGo3q3zkg2=2lL9a7+n1fmlFiH42FLGPp(u{}0Ry5l6u5wW>_ynfraj<388mNu$8mdBj2FM`3)_ZK;9GSwe{DSbXR0$G+<SmR{*LK(Rkl^<AmWd_QZYdY+)W8'
    '!yJ?&XCZKR0xt1t0jR_5rX#(mC_ec6Pq0Tec*~k<X~N7N#6h=hA@DCjXL*HC^`Ax+%dX^H5-hbwM8ED_t#}#5_$Fn!=ga3AurD;|NN4yEkV`C;L_UjOKDou>JNuDQnH*62D*'
    'ei5amL@I<WVkBE;dbfUgmZ=pTPeXyZz@v1&~3-7SIL$%+x<AEjkdnf)d}>3wOrWuF4I?s)N=JIfE=;>E`JIDMrr=$Pypkfo4xd>kedYHC`^+O*xe8$PuGmVw|Y5vigZbN<UI'
    'Afi>L@$?1PfPq7))8wCju?N;v{D6|jg}JT`$zHuS6^Qu1KkTwJulK?M(<Jqzzyr!&#9Uw#zXUckC8VfS6FmA(L@xM3(H~4hBiV4}alFv!TZ7}2p=d6BB8RXp9@;aeIz|wLG`'
    '>GX9?e3b;VZ-JU`k%}$Kham{nfh1KB8NL*Le(XM`K$29wd|N2;o?TP-{srQetcf8P*rqAZZ!+6JgUs^U%o(2_15Sd<IyO)n$K=CWWYusCrqK`m*meFN3_Bk;y_vC#t8IG``A'
    '<sizBLN7HrjTIvufYJ|!gC)!h$8mnpIdVPR`d67H0sB*TJul}^ZI{iv8Gcq#uL77-xQrh2)1zV!lj!M7(4FFGnJet3$DHro*2kerA{Vg3+<rjUum&&$xR^~L27Lzn!9<KWV>'
    '8q|lzdK3j|CE8Tm+#4!a_+Zz^71Ce8Ks1)WJ{~TZigb*$0kF$DOY|;-fmf@V(?2=e8h4q`;F@yiLXpa9=TLiIkFh6lBIWqq6`2a8cDIzGZU&L1=4j?!y$jk{j{&-)Yq3)Ym}'
    '>`uBN!G0cq*X-TA!ziwez~*Lcf>Rez+d57FMJik*7md^w1BM$2~0nlKkIXeN%z9YxI<3OalBaMAbwhMq5XOe}D}Y^%gODo?(B#vh->HBfSx+yaoi=m}AwD4nk&&t2?L|9J}1'
    'Hu@N0#*++z3u}qQ9CW3V?|^TiA=QWThL4Z`ls23!I(1d--9%iMPc)oiMBZ?HGo{@hJJh*^p2n51HRTba&Xdz7RbBj#(Cmx3Xr;G8#{;KQ7pZ0C0~P={Mke_z9s>C+6S~P(Q4'
    'q%T!U?h+^hbPlrpI@YbQ5pMd04gsa+!!M&;V)&loyU542aSAlVYsbf<)KT@QBEy+og63Y-p%~K_p-64Y<{O5}ub$7FkfnEOLrOAs@>qAh1eZKsPMo5@9q?TL=3LJey9pTUF?'
    'V`CEY}sgLZ|Xhedo1AY_eFtc4FH;+w^7=mi5+w$Oy@M4>pSloiWp<Rn(t~(`r5i^3BAiI=(c>S<xvU~AhF@m1tM@WXtiqBb-`UKffO=Hh~3TmkX43T9)an5)My0rfwn?H;A2'
    'hg~Y*TRA78fzI!%Pgn9lkZR{gv5;i{|L2}+<zOFC%Zzu6_cXsg+UvW#OcF{&_iOlF-e@uG@Xa^mTHym5ZAk422kTC8^%2biRpw4DL4;gpdEwj93yu+J~V%&R>}M@d!WCgSB4'
    'm<`i>?<u7i{BpzrLyArAFGSJ~Z*sJc*+^|AZO-oa*YP)PbH6x!SWHL^JB?w(<Ja$#0us1^v{A}zM8_G0K$NSBR7R@1AaVuPFN;O~rwbFa*>%v}|vY2{5FL42v?)MMYoW21|M'
    'HUYsdiB=yHF|~Yc{RS8T7YjC0`s%VczHq!&(Vp}T-H|cFlxU3oy0qyPXquEN?h|?X?e79P!D-oXM@>of^2<D3d&%SK_wmiXf<KWh_FP0c3Cz4neA~y!JiJDbu2#`WF-m<a(~'
    '5H13{M!oGIJub-FcQni)X+mSxUx(iA`-#NdpsLXPy&snWBv-IMn@X150h?<{x&be-Zn;sZOXkdp9tT&ToQCTKGEVjg?zZvGhq}tPAOl8-H_w$_<Hgo0YbaPMcA(2k4NL6uXf'
    'N6WXTfk3+<u*kc>PA<DJgzgX}sRvyfb4fbt4YWDk%(&3pmo7o&t&uA=Sk>_^vUG!H4b!2sJ+lgT17GCBMt!<4%2I9G>XEcqkx4_Ixbq#F2sQ?A8GkK5LEEQGRpT*4yw&@>4t'
    '$!%z7PWuz>gW--6`bh=x(sBbnB&dYK1_CCRSYAl;DLg4xHGy3jqhAjjlV0b4DKOF<vwlhg&Hhy4SeS3`@HxqX_iAOVh@Nm3F8AK(WYkD+g97yv8{@6==q5U7o(}vB>Y2Tw~#'
    '3)19HB=<|#*jv&lLc=S|w{LEH|w{V%kEEn7!b2nUVJxW?7LBO2)88Q(Xooq8^x^YdC`$L4(-lsm^0bHV|SPI8FOk30e&^4EfZ@;)#Q1t*(qC_Qz$J>J;*5iD5vS@AuOS?!rQ'
    'P02!^IA=6j%YcaPqaF=_42o;vTDqSaGDJt%=SoW*StVw<eST+jlMq<f>_UDp(Yez(h7}}@3in4i_~as|8R!^qhCb_JvNj7lSXCD%$x@njeol$nFGbN4Bm5u672DU{6Pw~6rD'
    'x1sgBpqEfn~uKE?>OZjBP9h>eucE)GvCt>kp37NN)W0O4|+TCp^;Z;V-e5G6L=q>OIfK&eMhr9$dz$JU(wT=^$>IJ=zOvs5~wV0JvH$Ia&q()P5?xg2r$oZok3Y*In?=FwE4'
    'Nfsp2<*N%C?bG4eYMaI2tH;Vfz9hxR~p}X6?tl;<~Y@~E-u6jQc<dNA^r0;uoB62LYQ+g{>`z&oCGlEx37gO&K<FEvhJl+pKb4FY@*NV_-0oD1N+ipP+;43~sd59J|unDSm!'
    '|GFD$dyu~AyRE*LrQr2UWLv%6%9_f#gMEvI@E@}D_B#*mG)W7Ow}MFiFG$U^P|LWKQof-qI>_J-iD2@;&q;TOC)Ca441-z!A(tLsdPK+HRd3+&;?u|a{H=<;Yu*}z8%RE46S'
    'f-NVAA@a}>6;u2%^874BN{J3jV>Db3fSPS%;3Gb(4p`HC|egkpc^1KX9k^}h!eogR&RgamtJ;Km;XDL2#UI8eA-43EaL_Li{@kXU-au*vLhaAHWY?)Nassb=g*)acky)WOV;'
    '^AZ32dQHh+oQgl3(Ht(!X2Yu7A@U4J(ylao!VW)}ik>ig00xbkAM}u%!SliW8KJVbvw8}1(&qq4xPMU7kpKbzFaTWz-)VyF3IbbvFO*`X0b#<}fHz4%jG#B-OrKaPb@T+HTi'
    'oNP(O<(DQ!cs^jbKQDMq1M^Yw^Sli(8UIM5Pt1vC7Wju#QhN7<##fd;;xIL1L+`L8`G^HL*}#XPBr1@Tj+6Ckp+lp20*^j6AKTB{m959sWCWq|8^s6>_2+cvh9J!W|WlK+Ue'
    'j>{OkGOR~x9BSVrSa_v*TkRPW%xsBCwV<<LQwTuF5FGc87#XfR<BVw5A)CC(dR;ZQ|&crmOIgNUF)^t=?JifnKa}L9v>G{q^sy0K@n;_spJZPe$!w(97+gdtG3J;SPk;86zc'
    'BZ;c0J7Bi#uQ~_yKhitl4#SA);sj>?R930iX(FJ@p3Mj;7|pEEh}SBFJz0po3Gd1pQUp%Juzv-o3#@Y;hZ;P5Aa*7XU3-h+3jFY3H~X%SItkocIN0~Bo2VE<`}|B0pD|(%Jg'
    'b+zOCb(1hsI$+~=&Xz3Ui~f6FBave(wr(Nr;=6A7{VJbYBP7IOp8>%1{#e_*^@pCvc!=WxkVQ6^@0r}kmzFaI`Qof}ymUI@7OC`Gv$Ey|5Xbm=WU4fjg`vM->0Q)(-X#+@`2'
    'kVs#+6@vH!5Af%;`J-0KXAfk$J9#Ag8FW~Jy7~J0Cxjt!8Alg_LA(nowK3oBbA<!>m^z&1Y*s)@@`>*1cUXZwR7VT<)dOjD9@=F*mZFB`6-mTJoJnv5xBvhE*LE}<>W`(c00'
    'GNiwe|r3JL1QHvBYQl0ssI200dcD'
)
DATA['n.cuts'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;EF(BL0te>D84s%Jl14FvtFCrR_eseM5AUMZjf#M)MvW5wc2$I;C)nOWFcuJ4yFJFeK;0C*El_HlJO_C$tBlngIv1a7^9p~tcFTmc`'
    'VuZ@_rj7RDJ^fg|77APZz39;P1lA9JTW;KP(h&N&Ln*ulEo1uB7uJ@F`NQgb~+HmeTaC)>r+2v=@!hFMW0Z#-`-Umw<}AqXE!5K$dwwALvi$lF&v9Px4k3H}e<yg~Go)+Z7G'
    '3TlYPnS_T)f*!Kxq1M-Pl4*1ShEQq795uf~ym&kt3(M#N6k%zo{L(%@{$9}S`B&+**xOT#qp^s}$7@Qa)acd{U0+x?b7f+3*myl1$)iY*G(GvhRxuRq?LcY|6Qp|p#<%rXQT'
    'ia9DdNpNqCUQF18z-v!&tX;wDduI<@M!b`fh^u?W&^BjLho$-DI$nR5*`HF%wPiyQ!N^QEYN0|X_+!^bLL{Uf6_<b9V&*GFW7V5elk7TWXEP^`_8wjs;@bzhB<WY$t@1Z^cb'
    'e6ecqRuZn4I=+d@ho$+XKe3;YHFw+P*Dr<XJ2x)7BauUWHs$6aCbaU<n-YyC!rrcV#qL7Ea9!Dq@R^tpWT>{C+9wU#~Xu9<vEE5oXev&kpzU19X+bSNez?$w{Hnv}o3bL`PJ'
    'GPD>d3(%y3EvOA0Rbm$r;&QB_j|?<fZ<B;ASj6y{Onhmaj}LV|u^v)6A}v@RV#t7s>+Lf@3ryq&xr}2U31>i~ohgLiDaNdo-pn3kT$L|%SzgW}6HXe}0Onl~Goqlj=r%#(AK'
    'X(BZPs_Hgw;8r>`;+@kym|7p<sFF9?|FtgCf@ukiSYq&bN%~q}O4y@X(OfMqvzcD`9??5R2=(<A9jO1n}5VAa)#CnQ|$aLGw#z7qs?(Xwmc2TIh)vC2HRC8ry;S;<&CRoxkT'
    'H&d|w0zM@W~8{v{qW#o4C|No%MdZn<BnR!V(+-U-}pGFNZDK5v**I`WS&BUi|UTFvd2BS+#f31i1Qw3_Rhdb!zk}**@RB+B4`jos*dIBT~Sk{2`9h>{zpnzv1Wr26tZ8okBP'
    'v5Rav<oIp&Xf}4xJ{Gq8%yAA^S9pqIZX~%?1f19Y|WQT>M;TY9quX2qB{I6u?CY}^wO{oWpVNtP8ru~Z-rF&*+fXZPIDwH_ygI!FIPpggeJwW@0@VMaqI5UV3C@8X(Q0kvNB'
    'Ro4G00@?Bg5OpR}$a!iU7M8NB9umKy`S{B5)oYF1<_bFi}~o+YeaVX^GJ=R~-?d=`?1r|&})P_@Vp2I9KclYR;)1n3JV+Mo^tz{#CC7!(l2y)!BnYw)-bCvR(2I1tWE`%0kr'
    '+%Go#u}D03?C5??=y&~Oj4{;4LQyNQRRzudnp-f1ilqg?Pq_(rC*j>XWHEO5-+?jv6VDTj^{~Ic5A2-eHYjfvV9zxz-8m02O*}0Xb1)A5uEo&AS7Y8}H;ysOIZn{j{tf##2F'
    '@sjr;T!Ki1^SzkxJJtKSZ?iFyAE^JF^>N{(BSY>EQPK;X}#Y$B2$Cr+ZqUJivF@xGD)SP#2n@DhAN6gqd&?5HzCb)P@UzqHkS@3A7MJ)h6jwYahkU1&!gWXmFeP5B5Gh!)N='
    '8+^tGa7q5|<k>)%l^!Kum4=VAf4hBCGgmmX)(&!OZEdAa>b8pF{2map@nZ!JOZiJUkSnSVh0U(C@&j(AIQVx2rEkY^DDS_HKA2HRe+*Vo{EC^s6V*#NOt*bf@KAJdAj+XYsa'
    'bj)O&d3M;>L*@g_e%Z81m~?gY|aOPEw8K%6SD(=Q5_8)$wmWeKi@yRzOw>_23wR-M}fla=^+5KVc@ZhFc2%y9OyInyXJO@hSsG+I90vI7K5YjZq7$g4^=@+5Y>{UN&mJqMl8'
    '%oi$8s-L8o;!qjH960M1O~G233^F9W~afNwrEBr_<=IB)qd_hNGAo%Pt7x>FQ8B{JD|ANYz}FYV`CnV&izvaZ(DHqp$yYzVn*I9)}fG2??fb=g5!hW1YyDdu{&6|X^y+@@sm'
    'Nqm^0EwZ>gSG_zR+tP~R=^}6=0#-mD?Jk?A`OMliGp5$`78rMM;rj7@QiE3O)fH@FGB7EwU^>$N36GNy>?Hm5NU>%uy9wZyXSCj2d6{cBUnKHRpCp)&x_HJWSKuj7`RpUB+!'
    'IIP?vREO?m+0;$EkS9Tytn;akI>p#f*87EkfDIb6UZJl@KrT9BL&KXOt-r)bkx%!OpAdad<mv+CirL=asKMJ~<cHWQXRQ$p=x2QSqM68&hZw#+sSk%pJSJPU~I~MK=c7(6oA'
    '+-o)#2n*GEb@16NwCX^xc>%gjM=ELY(OiCa{WQ7rJ;s+h^I4ZXc8Vc2V8-a$0kc+2A_id2|Qt8ZSt9Irhr`Y7JbEyz1aRXVCMQK)=suqsde)&~p-@%&zb?-DI_VzcpNl-(vu'
    'p>Z@8lpzb<$NU-DV{%ba?{LP73Iroi5JX^@TGbSSt^sjgsq1rs{T)~;XeT&<;u5Qr2LYuW3}UX;@>k?v9YBNv^8Dq9l|pi3Gb=35mwPm7?Sl$<K{G#LSK>5Z21$y??`I;5M&'
    '1x=JpoB<sQV`vsY2*quW>0?;6nNb7&Bz?iRx{?%?_^9bFEZuHCn^;4LaCxv~O+D!OmGAT4R@ajgGh^DBpXF-09VFD<p&s%dXYb&zr%XHZ}hx07DgJB?sDnzb#>F32T|IR?do'
    'exph+hFJPgEXm{wI>X@*&A}ZpW?fG<4yvWF2!zZA!@}j~FgK-eAUIvLf7JtB-f1^#BI6rC?rGS(WqkQ<5Wu!jaH`f|m(j7uoP)A`(x0z`h2LS_k4}@t`hYao4xmkoK9<uG0E'
    '2iC&F8ejM=|79=$A-!{7IH$tJW>OUitGBhEwf*hbFKFONB6~;SG*JpKUHIe`O5Hq3>}sc;15GKNSp;t7BN%qt~bA=3eGmhq9QsXP(kPdT{p>m}MNmmSo5yLrIOCRaxBnxtcr'
    'kCA$OHdAI+Rq~u2Zi`K3k@yNH$2mOjqh=D?^-VXglqA$xNbK}e}+FVkoyjyQ4!aD(VpL#E&LN?M|(XzI&fW9p`-AEQkvHJwedok1A@rHJGG1eG6NBGlI6wr>JfVZB}Z2WpFM'
    '5}hcWy{~Ym2$TLJPsjcT5)Uk1%44CNeUn5WiEm0f9!;IHSOOrVNp;ZwiTiMkQeI60DD_^V*k?*hC^qg>HQ}+^S`~7(KGKQr#W)`dLBm5@S1OD=99l204_6gs8L-?836ZNth&'
    '$I`k%uht9ARrk{A6c`FgXitO2qE@k%d7gW{NtruE8~-RLrz29ZCVp2$FR%kLON`WZHH9AsvLDfP;;BTO2|com0d%^WotHah}%`+boiB8-57h!+7%JI2$=orw`6I83x6k21gS'
    '07TR+LWxceOEh!QVOmR-CEyQCx5ms+4*R;CW8^f1(J$kdiBthRMe0~ka6_k)a6ULmx-HIy4>txTw%wp7{CuyexLkGiQPG=XoxJNi{jiwk>2P*Fvia(c)qli#zYt3fJn;j4u^'
    'qyWSRzT`X}W%-zY|VJ#rTqgYw5Ou7xFh6&%V=#4Q)tQ-3C<zxMT5gSxUlyzG&p&`7}v~aeO0#XISh?>nSFa0rLRMxx9e0rH*_Yn?Q*Z)33Z|_vZgdqRCq=wm{IdB_JCvARHc'
    '!0|5NWm^Xg=<7q~F{)ta8!sX>sQ%QVj<?u2R=g|y;%O$y5=x}_Ys!bcNrCGoJ0JDcC$}h9#kDjT3V$#e|;IQDGqSWGx@<Be#t8S0+0AXxnaHf3sio6Cl^^)C(PYnc(7gw=c*'
    '|5E3tIp+#Aba$y5(uUP5G>CR8VZShkH+Od`d%;Yt2LCzMofbZ>;5u~z&Pc4EPXEuj-9D$V!fv9xnV{(UgDPk(nc?v6`l=S4YJZijfk&RDjiFPX~IpAJYN3#a3#LgAtA%CuF_'
    'W>JP2`~nm=dL-roZxK>U*=ZFc()W6~S;`j@|)msEBC>*{-ftrfe0M61**houR*v~+RgP(4PTTPPh#vZWb^q=THbX6M9^n!*VO#IgiabtOxw^+rEys|_v8G4Mrdke#`YlFd%*'
    ')?O0XoOTtSz|V#hWBBzylS6B6nCz;J%ZgG~QcfvnL*u0g3HPw9n0zLRWQ@Em1X#ymB{o(9+f-P5me>qg3l#;GTB6^6Jh%qOkMn?PlYugi#)`6SU#}E`iI4(8Rnt;t!ethIvb'
    'J@ZVtVG<i;~Vov_A<JHis9>+?aMU24#DkvXk52%bmqJm&p=mAp{Nse^ugVQX|>iPOmigdCNGo1df6M)i8u|fRgC($pLmT|7C`)UpLjxdaS!(?DEk-R+u_otdO8C+(@xB9o4D'
    'OEj+x~Pg|Q;hqdYD_L+Vrr2!TT#A!2`oduzi5D7f6D*{H!V2N)_;~?1eMpiJ2B4G8K%HALdJB<KLp&(_pZwYx%#a{C=6_NsxXb7008i0$1AoyrO4+#QntFbs~>d2%UgbYcHZ'
    'j_h>1{kU@aliO+NRr+5<m+6?BMrqQ(+i<DGf7*N3}y3i;23&#G2ay`f;<2)n>z4AuI{&$x;pQTbuAMAhDi0C397%v{icWKjos5v(2{`fvJKB!-+C0%<#K|I!NlfsmQ(4ptoD'
    'R<Zy<VCS=GvL-#%#SQhgcLzBCTVsrlqyj&5K}q&3<4K%9>yoo$JPlQ5MxS8F?UE^B`DZ6NkHs^7?xkhJ@AE@B-;RT~l)0EuFOp|rdNv8Mn+5UKvo7D~r|Lrw{ENMq8-gnBl#'
    'qgpzzr3yp-rE-F%WEg&BtIdnoHW^cM9~MCm<z2PKtG7u6K4FI$NCwb<S4Zra-u|P4t$}7aSF(TK+JFfW%$C*r;b~r*i{0GPOG_`jf`jZ%C`h_?;;=PoW>iXQrYjytemu^&67'
    '85Z7{1TN-KIAiUy=_xi;9J2a1sT(A1YaTDjT`;>61UWg*C!NQLET_CS;ec88G~FCIjEVQ+51SpvnA?tfl>d#k&X}Dr_XzVCk2^Gai3bIGV&6`kg;f<r^@9Mb+ce=4u7Bd{^{'
    'Z+o8$4D7<`va4CJWz?~IrZmcKaIyb!G!xNqR6N&P~{4k_ftDOa@+5o%pp{-EZR!yKhucX%W_)+q|k)Ac?7Rf{YTmO2JJ<+Zs3#H-nGWsRK@s(A4gzgfrqmaTwzOovhHLrAx='
    'd1Z>3y*z_LI^PNo(~3pbP@=pHk2$<GrQ?#uVn5|ok8RMSPpPh@HoK}d>5|&i(KL?_e*s>4Q@YBN>3XvYY8RXU~SVK0JOFq!>v^=5eAGLVnjv=gnF96KZn_8g@xNVb>yQ16B4'
    'Q%m1I>kyfx2mHvADUTukVP5Z1}c(uD%9etGGfm(KQfd3Rn(tiv@5(e1Kwh`n^J3J7d#)aSmAU}b_Qx#K1d`~+>Uz*P(bVla-uaN)IXdo`Bg{0lF@FfMSuJiCq#Xj4#rWQm4X'
    'zPqsqIBXE&lC|wCTXO9eoSjl#9>g#-?73345CQ{_^6ZtBXq1oBgjR<us=*MhRM<?IUm^A-Dc*Ft8c#G1OkD*E5OlqLRC4<$&bHCFkNjd_bBJ@Bbt(kpLyQU(e}v%KQfd2wBP'
    'KVT`5+xsUAG~mn5$!t@?Y7=jpsqKK>oj(C+6^f)m}#MWXz?rNLxyO1nXD0$Lh#Ttbk+-O!An_Iu0}3J-D#eZb!<2zgkkO;OC*V)cArK$bOfYC1VPZi^A#m9+R=lJaWiy>A1U'
    '~OORRJBbSsJym|1B&H3`LwE7y*LOz77QA0~4**a{@4dnIvJxj=H_0d9cr3NC*=S$$Rn1=~p=;e^9Kj*Lvy`ZOP;~QJ8cw7a~1mW0WHtfvA{ouqfM+*-#FHo}!IvU!PP(4eK&'
    'L`@jRCKOF^$~Y<zFB4^qWWokd8l<&U{dUXhJxSr75O=~dX8td`rn5E0K+tXr9UUD?vhoQLbOlXwZ4{oa|hi0?K}h*A1*yv*!h<;>JjyV)tX4@1VYyWQcwz133oTrc0D^^*^P'
    '@BpKcH7jzIwvvh?+baem&<{d@lkXu3vGnC75^c|A@o;B41^t#BaDS;28b(kwqWW8QdWN!tt?w{QJcreiTPE_r-ZTZZe62|z5F@RGnRU#nj!EK$Ku7EfrYvR9*4%4MVK$6BFb'
    'I0@q8<&`W!PdlkU;l#L8GRrz<2<doClRjdxe59PGiJV{33yb+oXVW%S2innm=*YD1F~S3YYteFzLcaB2SFYqIFXeaPm-zH#-SDm!<_7ODR|M6~!F7IaMSY4tgwGm5q+q>J3k'
    'qL&WjJ5D4#M*>tiu2iQZ4CRGw|N)9&j*-*vZXrAxyRDyB6r0TS;c50!uzG!4o{Z*n=6+J*^3g5_78*R$rkkIYV>8{A3>r?hJ#dG4ES@3OSf|PBn1@7eU`*C|8Tl%4{WL9L++'
    'pPypIDxVJbhu$hS-$Wcl=G4Tr!#-eP^3qQhjF07<z7j*+cB55M5qorA>{Wv>gwjg<r7dT`nb5BMz1~qw5jQ-FHu1VA*Gb>BVHE)w%l_%~k#OCnBYm~QNDlby~xr7<PZ=P7Pz'
    '!0k{@I>V-9=vtNe`m<fPB3WUPXd&oRwc!kuq+z1COz|&$X_rQOM+8c8~x-rXyR83z#+cn-WR>~d+(;_*@3m&v<|4OyLu3ef#0nSCH*-tS(fb)aQu)_aNyGH;I<(hh6k(9<Fh'
    'e0Xrg;Ri06;KmxgJri?`>WDJVB<eeIZQtb;$GP$p0@Ped;@bMP}oeen72Eot7`krCH*+QztDh?4M1LW3{xPA?JDa(`p1?9pn_d$G3rX)t#yhx;h+dr|yd0Twsg2R{4@!V>Kx'
    'Zyv?w_cRduxG#5tdEI}<y824RFol*FJ67)jR#qKcYU$Q?CYvt!ZrRuKssybd@#cPKPisPZ;tuJV(UWsIN@n{&LdKlsVgV9zWJ_9?gFa>)$F?;dPQ;j}y~n6LjE{Y=j%eUSN='
    'w_X6$qMtm~nZ;X+c6tzy4`TREO|x*$!CZeSxQur40Kp?~qe<#ZQ^8p<s<L3s)Sl*j`Q^hbvFQC2xizw~7Vu^Eb7+h!T;tlTCUCB+%LXQuvy%T9CB~@$~A7!#>RQ!D(2AE^<c'
    '*-1we^^+<8-^((h<xO&qQg4jO&Q^e(Hh9|)8Fv8v%Q6S$XR-s%t(mYl!S=!q(Fysu{fLzU-KwzZ1OdaPD8oqM%(3TzPuH4LE4Kyt|N!4)bFNTReZHl?KXW^A^F+eVi-gH+7E'
    'DZ<*bzfBiCX{3gF<GCfC+jksUCoi#Nc2JI(3FhOM|gfjm7tHMztOJ1Y5@D8&dgnlr`se^cjvBXE!`^Y<pC&`uV5kM+o6V<eioaCTntdk`vQ9-177~|zFd%M#44B2j_W{^1c-'
    'PC4_6y_z(s#EMS5ji${2GKW#9isNG_acor;2SeoJRfC5yfmmto|VKa5fPij2(Ww=$>4Mvqzwc@C1Hfnz!g8}9(`bSlkRdQw<O{(Hyz=VMubMRq?|K~xs--U`~=5J0evb^W)i'
    '98Njcy%XDO2c?hEIA3i-QUNB|_liX6{~A9$+bDS*_+9u<b@DkYj%jE8%tn4>Wl+L1k&Ga#6B!fw;H9P{ZLd^1k%+<-u!yq_VFpYRIpd{cCxYPBfc|UG0!%e#1gQ9;c9pQQ<8'
    'BDNQir=k?|^KeTs@euif}nQi+75tBQle{r3g}1!@PbrYHbZ;D*Uh$5+=~EARt(M*TL6183sW_j?`!W-L0$A7s8Q?p+ZI_iQ-}f;ID?W;xh6GVf7ZkhqOi1&{%sh!O>-8tOg0'
    '2Sray%ro+~`uUdB}cdL+YB{X{mrb@2J@wh6?-Mi#JVQsT;7v1H25lqr%tjpLgqX@F0>UU_Wd@=Qs08Ld5onN{vBRWyx3hv(FRR#oHw))E3(Ywe&Gc?wRfE<)o&ZzVbfK5`Rh'
    '`aJ~Mn>%`ijwkgfw5e^iVb^Y;?xd<lzR~717laQmW?sOn59Uhr#jNP541VPUS^Y!z=0Wj%p53ES_fZD>1mqhv~v8M7i%+fN;u_w#J;OvWkXRyMv`?>J)q%fv><{;t4hT)g*-'
    'a}8bDW+osSNF#3f}U{T1?Q`t$=+32t<R_vQ)ZG@MGC3SVrl;K{m=-L<9RhbYmCV{t6;{KvK|ZH9VKi(xhN$qfA{FIz7Fdvn3sr6YpJ3Q*dp+2^>CZKSHwFUMgyJrAT%9=%sM'
    'D#?GP&)4a{|9>Ba4x4xIbWWPeL8qVr*DER?%<U&1(F5YJyc6Uy1Qh@&sCfgI%~U%fcHNJrJ@9}2JJ4Y8)P-b+Mu@+XoYxjc8XVYIh{N~05g{YeIhano5FMXLOfWPgjit-QZq'
    'uC6qb~@K$RY}H2{`SirBfwfJ&5P<|EVJ)H;CFii?;`G7K;o?&|S0K(mzto1AJf-kzNd4RdXC`&AT@hZ<bWsp)xSY({i71OC|#-#=AHerHU_*fk|qB50U)~gKyV3uz=HiIWVV'
    '=E)I;8o)DJ1Um?ol2Y$CzT#G%)jE@KG>s`ZixJB=FkgS~P&R|ZRV3786o&-Z6ZU2EG5+zyHfX9ep(*J!<Vc1F<5%SG#cy`97j8N~*Ex!pJj}3U_E>G&=I(EvHA4p2=u41EFt'
    'Le<G<$s5wV=IaeaX}j#wu60`Vp;4hik`~zU@xOfUk@aXU8WJtBGd~mL3=Iz=L=|ISx_p}E^bS!&#(@mB0y?54_5$F7(_;p9dJ?#8h9F{9MPuw(xf=I5Tluv$Rb_kNj0pMFX0'
    '|^z{bkBEWS2a?GY35Axdq1-W;2wAIZvBNP3Px+_Hkiw)RJ{X*M%t_=mYK@5iP%$NZRJ=C`mOx(J86;1jP~)>MtT?(aP~Ptob;xunCvP$?8OJ<Q^RtY+V}y9{T0{xoT!=r1`e'
    '*F4h_>J97sQinF%Afpd89<H6T1=v7?wj?0%`{cIKxjwRTPV0Wt6d<-56JMl6nQa;ojMVUknk1{43KL2P(^Ux^2K0}xS-4sJI{auiliQ02uF-rX>hTxws_u9KZEax+2y{(aGd'
    'y_A6#M()Y7g0__>S(J7%(ZudSbsA$tvm@P25<B!<A)Ch;C1=shs8*5#6d|xv&`_w=@XvaKr3Bvw<`S0~1g36||p4K$MsuVthAhQ#7e;1xReoEJ~A~qtMURtJlrzc%rS$%bk)'
    '6`&vZB2`{s#a58$tCr~r|)=(Zzh%%3~7;Bn-Acf?@c+H|L9Z>#G*<vQ13N7|jRqu9SaU=W4d5;ro?=qTbLXvw?H)5@k?Oe1i;uNxT|FN1&OH#6<nv6p-Jlj>95?rpBeE(g$q'
    'sQGA+QgdLNT%@ocnHj<GDCRmju<xqUZ7!A@qn5<zZ1;ofYoC3y7s-rk(^~;Te#JpIvKjE$9T>vVJTxyLILD=Zu<9Z6geiw9#SXyfh?$o&BT&+Rf%D|ERKjOg(2lU5N2^SYZf'
    '`Ob_FIH7xB8BwtNQ=uQ1|nY>X59tf372<4qqJ`BDQ^d9BlpfMl`B{Zh00e>%sdo4lwJf7b05SouDGWcX}$g!0gT>(@q-h7$MK8Y9H8D1^aj-NYeafd)4Lr$}1kqFHrA<U=Hz'
    '&aC<NnyP248+~r~p;r>mJN!PT>^!(5VqK}EpPNzUsRBtGO2CnJY%{FYa*zF>(TBz`-XW~ov^}XdxNNh_N{Nqx8X_emf_BFyKmrD&qrPG@k4jQktDF;o7lJQY4DH=2MFeDeDZ'
    'RH}^%p4>8Xv`NKHKSub+>|OUiKLr$F2xn0%r2(hVT?9-L?%4)ZV-o+&NX~|LHFf9+AU;7`|d^;sooIjTt)kVifQk4b4;vf-yVp8Cg-QoBryp=W|+Gjk-Fzbf3_bfv;X08{>k'
    'dGP8-i^Y{3RjZ^;WcmMTn`;z)Twv(}0jkG~ElxK^?-77nu!Q}h|fmS?$@D77!@S1N`nUy1Ctj*`*b$4LA>ZC21&JqU&<}q;-TyuSh`=z}>UrtRBpEa0!YE&}7*Chg++=M+1;'
    '?^pxZKVqNuK$iTPUBj)`{xk=;Q6ptmsqm)3Cfh@pApRhq*INJCuw<^6~K%Kcq@uuRS`4{`j{?1izXF<D7Mt0=c<i%FG<$!*U$yBK*<OW8dZ#I0tQ%rf(hZ0hKV}PG-Go#$_<'
    'Hv?~AS@iuKUXbGWPYJ$6HW;{qouQL0IH*D7&}slhcx7@Gf1+Q6fs{uXDwshRnHoyz8i%;^_<ik%eqP<Y#38RGZ93jQSSUKF-*1?bZ4jqMo6C(4!Nje=A)#wx8A1FBB^QVul<'
    'Xlo$mh`18yv5wu6-sHgDg*5X03>>U1&;nOPiJ6Px>dE12wEqzfb|p2b)+Umyr@L)BGXq_oev3%UkejsLd{>4{$wY1a<BXyJr;oxSE<R&QP+4)hoq1WpOS029&R`RUIpye{jB'
    'd!z#VUq?2B8kAG5q?vbr>RI#SQxkJH0iYD@~zER<(~)%zA;%4&6QKM%5-li4F|g$#VQhw3D5NaOTv5;RTDzUHWG&G0E#mrc)?RI${_<ui}kIQ;IKu{7y-JhMCe^3n^KxO7B-'
    'Yb*_#xf}g>+Q^y?`*Owk5BUoh+XhzTC#iJmJk#U`Et}8*GvgoTeD<IB~HKuwz?D^hfg>g4z-rPcL)8Cl7NdnDL2D3c&EKa?)_HzU-$!KoE@=XAl07IU`H#Kb`RY@|V*xNCmH'
    '}u6$UIB2S7ht{9yYsCG-EG9cxsTvpE!zrHoz@KA+%h<TDaY%=r0FC)>S{S?MnYK($57+O3avzQi))M1AgV=SFe+q$cs$LlLDndo9#a}^m{Js{Tz+1AohGcteXyJ<-<ByXvCd'
    'hfDjt**RxUAkY5-{8XrDnncsGSZhijxtqPrnLtA!CAhZ9K%WxNUKkKHS})N`qq-;#jWY_Ocyl=mhJpGBB|7`|ys*U`V{aS(28pf^Vb%fPAQ_QUoq(It91M?1tiD7;f)u=r~O'
    '8!(Jcr`oWjeKCyIA{{}jZj(%PqQntCxc+B7EH@AT%O(H3uVUENSy++z2D0oh%ujjoF%-o~7ip_vyWAjbX<V2ltgDNSCn%1LWAsCe$x_Fmuoy-?;!v4!kU!~&k_5|7G|_9;G^'
    'BJS3Rvwuzp{M?@ksE*jmDSjT2-X$L8%&sjzr;0<L?WeG9v6$)>yjIJvYEZGpp4zOsDCwX(C32UKh@c9rS5}9BU;ZIZ;7{&GxLxfS3THpX%9b;Kyb>F4UjC&7shAYu4K%W8k?'
    'q!&Qe3@K~I&Kx0Dt6T&%6ku8q^P!opFD4y|?wrxh|(4H~O3)f1qu!RNFnArs#D0$qmsVwHJcy;zOP6HyjEeP%#cX+;lSMOjgFs2h)w{uxN@KTASeg&D=MuMl<kQkqL3BUJ^E'
    'C6fs#fBkuacg=2<!wM16ez#urwD8P_lQn1&6f9@bDS1k%>IX=cRh+!H#dL!LWlh3b9N^RsLl|^C?$$UvH=Kz>3ww~C7!1&d?iC0_#qc+;Rr1qX1^I|CV9_kvW1)GUV;#hdSF'
    '0*<$eIkEo7z)I9V#i$x4DCBR9X*YWvFiT&K_F2Uxr6#$UTeEpT-1(!=MC;;Gf4HCy`=+UedU3E$t_KJB<ov4Jg!YY}&>nKY20tg9E+hJt&3GeU4Uz_{CuK>ZP?$c21_F0_w#'
    '9i1MIySPvCpLHf{=6**9J){w3r96=_(=YYgPJ7l-A0fzQefKtR*m@r_xfE}6I3l~)A$DrSY+>9(0khxgGy@VomBjs;`;edkgZ-1Jkb6lD8un8qDwRFExr@-1?Q}DIEI3pPyC'
    '7YuV3W!$OPFke8<pf#$oa&Z2(4^Q6OFwt%d?YsKAp9I*OX;{cCT#Pb`*jYU-+GJf43qT$*7{O7HG;ftU?Et$!t)W@}n8rG^Z<%*DD%=fF%qp;lEA09nqmot-%p$wGcHuUq_W'
    'S`UP&PYe(MS+!^Lv)H(01PLV+a6vu*W*TP{y3t$hgOvhlQu29>;&21sUlcg=vra+;(uZ3b5*1hy4@{z9O1V^OHeAR>~a<vS4&r$~A1SaCC**a*spi)>BMi0*zk#dl^m@pW&N'
    'S|2K1>e$^h7R0q-TMW%N;9ygVNk|LSzv@%2l7uCMA=qdx*l1+3p#CqSVsAxG%`x<z#h~AO$WC#vhE$5*0FrBfc=J{q85IvI$-7=$S$ke@x>nS{2it~*9jMs9;Wda!PFJX;nB'
    'OTz%X@YzWrl+S@4}aUj_LW{u!McD5nj}7{^eliemc+Y20yL)U&GT4353_l}8fJ%KgwQb_uAg_C<iYBWDr`NCm7=evYfdb7#i&ebT-InSi(*3<^s}A_c_c%E-qV^^mP2uqV><'
    '@MlSOCrTW@y<Q?kix9Z-`u^hOafH(IHPDwE5vZ-j@;&DApJ59joS-ckqT8OFz%mdmavXGR9GrYCEs?7Q$^-JJaipBoNwQe6S8`mToQh*=6J+qO0PC5Py9}U}3=A8`&fRGisG'
    'L4qbc1wa`Vub5ga?Kls^B-=Q`e64RVF`~W{+qr3e#kq?k01-WwH$9yytj`h{2sn5d^m!4KrK8L*Ho94O};4q|2au!UE!kk^bY*m(Qf##PecWC&kD^C=Jb?x81;jIsi{0iF4P'
    'P&M&2zan!W4CBm=}zNkpMV;t+9Prv>#x5VW%EmEHZn@b$lxF@WE5q|IQrsen3(LmOKDSLHTgdZznZIo420r<x94J-$4($F0pw<7|ZS^U>(9<H%lO!c0Msa}PU)6fVk6nnJ`D'
    'BrD{^=e7Lu3iXZD_*1_Fu*fY;w5pBe02j>Q)hnJz~Ij+kg;H2fD@+&yrzNpVYWDqf|IZXZaMtFfTN&6S^oqIt-ZPE%*n|ucU3OxuEex?YKutU2R9`c7>I^_bZ9zs`aqpzPp}'
    'W_;j8H*3bJ+I1<|zR%OAk14W@drNAD?~vHO}jmj%!vYRBHmUWwiYLa1zo4?0W!Au#yZ2;xTj$ORG3eC8r#0SX3IQ=?4OmB$-AM(=KEPUm+Pn!^2z?z^WgC0MxBGTV!oI6-rJ'
    '``i!WvK^Z^%sj|zboJT@IZ{i|WKkugX@8z~Sg$_$BSnM&eq=$$U<Z^<AbVcV4CmM!-?>hHV21GJHk*QevEhjas&w;Hw)j%OEzi7%XB(-}3AcfzstIrqY;@qV+$?eh_efyQ?i'
    '%s@jB%YZ_lYF8lZ!$4Uf?W(qUbZJ<Gl~KU96PeqOk&PPbpn2RHMERyO)8O!+att-PrK7uCuTr=I_%4MPLRT2bWg*C)m~#Wav29>i}{_N{YDS#GahqqCr<!76P@0x4)Ij<3Hf'
    '7-4hFYZ&$RcJqnV5L@#RQI@Hefi=TBi{HGJLt%vxE>?7{u3fTl&A9SVjN^w$o!F#Pokj8|tzD?JN{?1pG<e?uY&ZY;bk;mKB30PrGc&Ck=wv-o_kd^)ApNGTG=K?s4wcL$6p'
    'hEH15D3)NQQ4Z{|K*!^s3o~vuR5L17*`P+OSWNv-v*(Q4t#}n@<Pr0$4Y}|<1YBH<zy_y0ujmAqS@DbCuewta)&5#Wzy#Rrf(HzW@-Bazx0eVy;J?5up_aRtAszCQkiarr$n'
    '6|#r!zxZYk`5xL?n=KQEm8BSUPR^FKJhWi}W*n_prvK>fO8h3&IG2509rpla7tMA!UMrRqgR>@(1s>AV|=7@3eHIOr(PoCZJ}nh-XUtKTZ=Dr(e1_R0?3Ol0p7g}`ZZKY@LQ'
    'iFnfMC@3!?@L~h-;VMxF@(UN~$O`83zq`N3ri?QAzBHT8q<&*tDRE=SzH=20Lpuv9wt91~81s}t8Nse{|CALwYT3B-=gO%}tF+ax>52=Z(%A{h=UuX{h^#Zg1WTeryty$w|M'
    '~dqX?mm%XDLQ_Jf#%>lNsUq%9uc<Ipa8ZrWHM0-79h5!+*MTc&H%|R*K>>g+T0VVbNCzw(0|2TpVKpDT)=G4e(JD-bw}RaPM3R66(_RqUxJ2t&Nko18B`?Lw@YCw@t)IXO<N'
    '{7IK}QRyFJ0psfhqCpe1P1^_I$E?sWY&&#bJ$`&Kmr~&UNaTkQ<(`bG@@Ly$NaJVw1eEC5JUzI&cFCdui?`2DWFXV316-+@=LU1{Q=I0$Ti<*p6hSqv&ZpnhN;N9&Y+AHYj('
    'UFSdwb}=)gW{r5$H1CW@PIgIRnCl^wHUT#DtlJ}@4**sl1gWR{0I|s)8GGWWmkQ!q!K?|ZNm~!<$|06ZcVzBb2N%5)mUcDgEs!&=uEBJYaVXc`@IM$#Eb=OlMC_bseEw>e9-'
    '<`kn~`>-<&`f%*4lbl7MHYi}4FdX8Yk5aAY-*+&<kJvRV6jj*tQlV3VOahBB!R(M<0_3`gu^L>9+gHFT@wS0~1aZat&ThggByfl<G5lRutTC5_UBR+JI3M)amyuc02xJ^GEK'
    'weN(SXd77%;I?Z$r*dMU?eF6WK_e>V9>yUu7P;M_VcX}@f($($PUQAnFh@lO-*d+_6<;lEyCZc?+cUj;8jT}^A2g8tpL=R5KLW&1KY;Z2g(esm%Gorc<&*;Q@|+5TJR*J>gw'
    'wo2KIo$CV$vTqvD>S`HPv?G8CVxM1b$$ML&ry(vKF7-h(^y+`oG?h7EEvLV%nJjWv0J`hvM=7FCe+uK_#|B0lJ@k5H^O+`_N?pn6cx0KXGi4-kgO(C8J!K*<S;TPGYDIr(kj'
    'KXZzsr0X#yXP|>$`YqEl;NA0q*FLiL|)mV)h1XN&4=)Atk{3lzLovr@D_x#)!xR0J$KagQ0k(-<YI7SM6PXTXoQyM*|-#{(Lq*a~J<_KS!B8@YPEm~)Q&Rjpt!fHU7mgTw_#'
    '~&h*daf<2bekDgFEb|*9TgF<NjU}5?v?)Hyc}3SLf}RVvDua_=FMxO+=~_fM+1uCqg|j1A<#0-rq5g1N=e1f9B3_RLez@2FKshTBm@_w`QVOG?-Ko3a`Bo(1YQaUA|oVJG+B'
    'e8%5{4`rf-VW4>L?}(d20NB-0)kL2uj_VJ#Y}5(vq5PeGz6Ij*lU@;#&dkzrcf>Vih(iyPiK(75QtbFv*am)>7BYH==o9ZB{Q4NT2~O8W|c+wCil_L{wK-Q3W7x_)V##**GF'
    'VVK7KAN?eMjQLq^Fp!8n9_|d&otT0+!o)OJ$HKXx29^#PdBqee=hd(EEVjZc>=}z8YA%oR{SZn4kjdB<U%icCxJhD{hpfC3vr9_^Za3I{^2hU$?p;0wH0}VP+x4y#dy=MP$0'
    ')_+5An&t9~O0GR$#I>f`7wE5x%CzDIvoFTS}8E8Dpe{6@23-nf-QIN}^VPE_;`wN_p4<v(k*+RY478K=rKY0fMTQO5$ZtzcBdF>nQcJOF$I{n$ZOtT+t*;3a4A3W2xqw%LNE'
    '?AIjt}T^a2Rk2x0gjm@%mkSa7D|DA5<=ygtkB#Bd%MageF4yr;OOT{`imp9ay6_Ebm#@I#Q4q&;W(B$fDVKLAgRISDKM+RrYf5#!v2tWPt%Qlaq-hDE+theyh{YF!XNX>s@^'
    '5d*h5v}1cq)jkHCFHxU)c?c_>t|Eq=E!3=k*qz&@3<yHrovt7?LW_Vb22ygx*VX@TVG*tat{$;f>i9(@WWw+F}qdk{GQ_Mh3BB?SW8nVSB)I-#ae|0pb!6a2jYxbqY;$5Wha'
    'Pze{YF&Eek+<xl$Tp-3kmr<}{Y&G|)))16b%DE(6DQ(r0bpUztqgO`b$6-N_#fH#1Rk)F?(lc{<0V1L6^ScT65TxUx~|F|+kQ66PGiqIL9^Tsqp%o4nrpU>)})rtjilu^NO<'
    'eSCk~dtLpvtVoIOACJQwmgtQz_kY~HW!V*mtOrm<!=OvuJ}CR(CT!J1fCwkOaX8opD0svcGFx;Rd6!j>_-zS2;r$Aht|+-CUstria-$TEs<z4=;?yd)UEBVFZ_u%3DpbPU1@'
    '2+6k?X^K7|?H^dZf0}OE8^LTEdqLD|Pi_Rs1XdAhG6r0mzZpHtQs?{-Iz6oyABja}w@_S}l7Cbe$M7u80B<9mh%Y94xv|-uP4R;X};Hl9*3(I1|K@?1~oj?GZUg-g6YGYD4F'
    'lx5Og{HhnJWdFQH$F}<xW%kMmjVqqZ+z@gt`XHBMuDVuoE-4VEA?K|kKE|Ju`2zsP*KnyMM;PAnQ0Y};3Ij^lp0DgO?0lW?}tGg~i2<pI2GdFR>eFb$Obp410oE)J1tL+@VY'
    'awl~3XBvAJ;yd%G6s|#BRmX*GWyfU0xYJ0fwq_bKv+%=h{boIKgkco>%!606g{S@9o{J2Xjir9&Hy73x+B)b1U)-8huTHn84y=t2Z+mCS=nEI=CtF5w7r7SiIyA5oyeQ`2+X'
    '=uKWAM`G6mblLLG|t%H~K9AE|@Aem|z5o-|zWCWDk!k&wRhi;Rt7P$_)v;_@MhQe)<n!;$=eE7(ppTs^5iEAb{Ph<ZAA2ChZIGfA6|5zWhK(nmm7D0M1Rnrv&}Rf>_d!Q`G|'
    'KObY(^nHy1+<_{R2{?=<A!$D!Fw!iZW>NWM7*?b0-gR9lQRv2LqpLMVDLOAk#@|bzipw&h+V4tIdp{4229jtJFS;vhIQgHB#DC1O1ZtP$*fD`C6)I@YCb&)4Wq@<6ks^e)Ia'
    'gJ`OV|@LbC6hu>ZlReg9OfXcXu^^z2YrV19c!WLU8md{nbjbD&5cR3u6ERz0D5EVq|<-?nV@<K-uJs0g?GwbJuZMxH2^}^<E5~O;9D0so+~*LICaLa4+1*1B{IE>U)!ftJb{'
    '$s<Dg;h+}-Z)#hx<l<Uth-S~ZrIWGs95Nu%O@9ExQ7bPo3uyeX}$u7muTNe^6_h2w7Cx)y$FilG*oNw?g%2zEzpfq%ATPu7<^NfSOE`6+|Ks-D-yHe47b^W0)cA<W@aZm}6F'
    '`DX<mJGXv?@>N-9qw|evR%5rrJSK&y&w-QX8*pmAq*Ttf4NP=>;CN>X$xw?5TIQqx<^|2PE+l>T{tjw=@*8jS!b=sOCl)`gp?1XHHzIA_DY(F=e_|k?fWKrZgFw^%VK2t!x1'
    '=IOA&exGszi_rlA9uuc9T9B^2}FR50@@ya|LQhdg4AGj>F=?Frc{)7dAL!TIK&@1_#yQe4Tae>N(Lz}6&&8>yx-zZlffIs3loSQcuT)KhB=$y9SV<)awpL=$k<fkL4*fQ+}~'
    'w7)qs-6&t8=(oTz#|rdXP>~!sHS7D6pK7gq|7h{|hh4W31I`sYCvyEA^#*a9l!eygQj4|z1dLHLnj4{ua<hYCsp!1V3Wr|<Y#b)|sHrj(6Kg+g&#dtv3!{7IfGCFR$CLDY8j'
    'hrlmsd)*Ossl3QL*ty?QAjBIfU?PDU;az+xl~f;qmUhL&_RzEeqf1q*Po1QJ@g9scHYN5!dX6`vaqSCv<o<L8?@(9g*fZvisriv~J`a4QH~PM0FfAhr!)g(dRQHCgyN=$s1u'
    'SHw@wD>DYB%@J4$@{ps7;j^Rzp_PzR*kAFESX~GNjcEYa5ciDEr8sPX+`&$(P+S5&s-=(ZsCEa|9-uHwsaSA64UmybyjUf#$0Zt9LeuZAFz}&Lr#FZ%bm(_aDIlzzxFc9Ny4'
    'YDZ0ZhqvKLc^`vogQzHIWm;rb8qKuT-)VRl#&b5ippKwTf|W<F}BW540tjVM%tRbia9g(`CLAIfQCPlta}XpM;23*w2%J-z3XO!7j~_YP@Djk2Vm*kA6Jm6(i4p?@kfN$nv;'
    'nkyx8D>m<*579Y+Dvhu^o9nbNIrh~9wZ)8X;3ztWZ0jsZ9VVf+={d<}(QJZ5W9RX|39NC_Rx+*--~w6l0_?5d#MHii0vP5Lhb6MVkPcV>j{Mn-73OdhA8&2dY6%bf5_UBwZg'
    'MyRVeNd~svgBQVMC?Qq!lo4I;VP@dtgm?$_e-z9w%KVSY_b-9--={V-iux4+r@zw?o{hK%Db$|4gp5=}=%C#F1*!k<>xM79CdNDpm>U{zP;>-?7{;B^3gyASx~bK0{1fb(Z$'
    '~t4i3A|usuB}&!Ln#$b<e)db#f!fgFv6d#~P3#SfyA8_(JG+{#6^A0vh|m$-1$*;)2k(I^fBc;&ArJ(wqfQJ~?dB|F4P)qN_SY*@0x`7{~=r?C)UR7i!=mYc3^Mh$_6(<psg'
    'wv6vQ*Wq8zN!cb0Pns}$2boh7-zcO`W>85N*$#he%0E+epfJ~I^&xb@e9R7c+Mw-ZPwU~RB;Y*p(Pn-+C^9gXYweNif9Q|*JYEXRcqrL}7Q;?v+{U{%XHYs%s9t{m5Sb>x%r'
    'k+xbFK)@*M0+PSj|{7v8eD*r%*{}nZB?m(<u%DCaOYmi-;8|%qI%e?xvP(fcKsVz@Go5Z0E9Uj>%tUrQa(*JHKr;Ce<6A2?YoK-I8<~dw{cTaK6I_v=_Ebw8wTvLQh7pUV!C'
    '#J&15sSaFMb}U%=0O2_VWf4IjkDxtDDy1e5cgM=mI=R-)n^8lM;jbkZk@T57&|(^Mdlv<+yI%<v}b59;v7OP_&iUq$|HSNAQs$9eAoM>gA)P6IhrYZ4Nj%^oE*(&Zf!HUiRu'
    '*`PZ8oTe^8t)gGP01|OrK*-n%JS{h9^Jfs&*_eICM3GzM)Xl6Yq7;Jp1#`dJE!(K2P+SE%MY8)-B%vVZd8OD;iQl6%47I@ky>zHa@Xql>xxfZh6cVqyz;o(}(85h^_i#ahHB'
    'jV7+}b`4ob<yd4s{TD`(;w8!T}%~Rf?*_xJ6b5V%xO<2xYhMo~j9}WbS2zF}lQ#WEd!CJETvnc1REoTQC#rws=`n_`FY{`-yXAfj6fZ&f-0EnN3#&xaQ(V*PR+iF(g+bu)bA'
    ')_giyvkq&#l1t&-SG<D7DMbeQ9rTe#g-0_+!>%TpE9k%Qx{sP_MUF=e+%h%Ura~WvE{@#gG`LYH67tnRN-#tBZd4zY|GQ2+6Y=Bu(93^Ju6A{lqyB}(E%onBP_E6h8R6I$Qq'
    '?sX6h{1%N_h>D5qd+j^n8JRl08rHf*c8uOD6S7&dSZ1;_C)}y8`sD{!IP}M2s7z5vdi?6Zi0!bE5Nrtczh*f+u3eczd)vR_2O~cP9?S7Ng)q3k<NX;gA=rt#1(jaY2W$|4UL'
    '@(hLx1U_dz9FNlm4nKtF~M47^S@9c0rJvukh?&x+<U&<914M-=EOLeefaKFuJ%NZPq=8`1H!8X{Ud2;9D@rGy-Hz2~5hpZObs<LPYTJh;X`2_<R`EfdKCexydFk>>Ba@$g^b'
    '{AO+IBuM-0;hTP-pnGfRV60wGD0cm+$SLFK)-L{{3N_defs#NAjk26{TfwNZWyu5njg&acLXep7RWa=$#m#FCu{ju&xa}8dCsAH_Yv`l+sol~1e`3@%kyqL0670r~<x9apcz'
    't(tOn(NX?2%ZiXEWr5>5$U>ZO(fnKI-TpWV$Wnw)(RJ_CE7N{j28mJ)Ce>^VLn_RO7#E>r<8sZ2F7|p}_CWcSggnxgqVck|Bj=aAyg*dQzFj%UG}l?dudNHY17Nn+K)N-iz{'
    's6bnVFE{SZ?rvY`M+jE$aYojzs6Xsat=dkNcxX0F76ul-wxn@HBc<p*ihE3?>MUf&X7Q@^l9O_dRCBLfN%;pfNQ-l`RRMLLPd9B3R3;;Tc7q?+>q7t4TjojsT+VG*6M>7+4H'
    'bX(SHpoyF*^n=QnEwI)okhLBU_r=~hUn!UC`zAXI1t$<LUXk8BCbKM>syUy@fXPjPJGeDHj8IRMs10{U1l06E`Ih-a)W-CEiD<)m?<`t;Y;W&bc9Y!JLq@iY<E54G_ver?;2'
    '{vyV<=Jzjl9HXa98fzw>zQZagX}|4+QNh9~jdZbcSL%lpG6g$3IJwKZ!>Kq`(9iWh}_o&>sm582`ZPuhNXW(K(mW0DxU6-s*H32g4X{pnGN4;AE@$ihtWYlNh>e_w9GR>c6)'
    '6yVjaN9(DULinz1mgV3RzyJg8t{x?(`TfDU9>*_v!K^Y?r4qNNM=fyJ@N`!~OdS`w{T05r5b#EaD`RhNN16`0w5^RO?n;y|%}B_rA&6J}iDOW2m+$DPV`+vSD~J<uBiAz5<~'
    't@zDhYEE^Aq;?cTHF6a$EXBBkO%O@p6qtk?LB-iwBq{a9N5(SzGt2Jj_q(^eAdRQREV&muJ}1{Uv5dHaHw+u{y&(xg803J2H$oTb9Jhe7Lvw*FB@?%|wK&{Fjn%_3fY14t$|'
    'h%~cyJ>fqP4W)Z+4<(YpB!*ktyF%<}Z!8~Jo{qOkca|Q1-7ROD0c#nt|ckEX$1ItDX7?k<{Zv518QB@7ZZ?M};bX&y2MW8z~n7?CrBI2Kerla|jefmirhg&|*RJgKx_#B<Je'
    '^qJENz3Z?$M?^z-U63E=F^K_0HLcdDyIRYuhOFOexrW1qV&XwAc?(_Vc`Ro59TWFB=@2_@mN#Dtqp~}F|$K#%Rsr%``_UHsda_zb*exs=v|8A$v;$CxTpSi{aU=iyO;XHu)L'
    '0p&+8+|+2xY=xe4rqECbsZ9IWI?fd@4Z)?{+!vzTMqp-13P!ZMgemPbvY>GF8p)N~WG8{&kK9hT5xKnn1wnM?N*4g;xEajk+9y103TcJ7R|z=HhFjKbhr95jEluoe71#tkC#'
    '+q6|Vsv**WBrgqc_`C6cvI+8S0>?tOLb5h#jAW)WQN*{-8}ysBTkYEJ)jkzLD{ByCDd*~H$&*;pq<M=2vWhY>?VgR*mB7|czTM&iVg==ycWtn^Aa{y3df;F-@f{;7E#@!lQI'
    '7km6~v2l1NxIl%!bARZSZV}2zg{P5doTorto)Jsy(XX`tHKlD!ykji&+{<Ns(6>BROYX6DSHWuZ<qTSAEt=6j56~jCH8rbt<0>Vc=9P=YUUSlq~Q6IjH?qyRTl%?_1zJsVHI'
    'Nux$dLG|T~pnkPU(-@CcjxLqf}=yd$%gzb)`vWTh#jn@2Pv622K+3_zU6@`4%zKxBAvR-4rlLxmuLYnq<;H{US2jbh~RbqeQ9_e=pUVX80Eg}eyk{|IlGTTw6!qi8x_3L{43'
    'y4RqZ_M1+2iemPpR!i}*wq~wU~fMTj3J{rWkE!_VPbv|MVdM^%Esa1q)F)mtK}X+MTOAXzaxu#V}KFySbz#Zb^*_ZI3H>w1+L%<WEF=Y&Hila2X%L{qAuzj+Jb}K1gAoYmcL'
    'wQeNa%&C|(}RmSGx#t+^K+j(Nh>YyQ3x$%{34)pS-U`J|}43h6`N{*njFwjJVu8XuoJ*ZGe&oi>)ycgSxVF#H41HQ|!kZ~jKIs$f&a7Vmd1>yW8^Hv<f1tJLktf~tIMEJLXM'
    'b0bDR)OWf+_T1U9f8TlzjX>F}gwHQPz1ir1P)bo+8Y?Y)yppq1n!g~RM=f+cs@Th!rnH>kE!%y5EPSz8Y&i5@`w}9zPHA*qRZFEyplI<GAe1!EP5WY+BSX}0#S1DHlqrIFmc'
    'r0Ug|><rJl9$hNJ4n7NNpV1M-Lq#9qtfC${W@Jx7@FPPw#FAUv+${voU7?g@z$1iC__DPoN$GXZU?n4->8nI7zz^iw!sHNY?v=KXr9>+GCK*@$jOGPl9~X(Hl{SAdUP$_|nV'
    'cbPH95=9>nGbx9Mn+vG+Yf8Y!Alj3}QeHqbRJr(uAW6{jVmh{`^fh2bAlhGeV2@$`i-6^slIn52G4@r%Nb<HxhzXgeGu?no%H;8_}Ijp5Km&#}0?H8afCI-zjdtVwU@gc=v1'
    'q@}mO$x7|?8kJNQ6X<~Qznxl6s@BBjO|d!B;Xs?W%r3Y=2g;$N;X&ImHO&PQ2=OmkMwH1RfDt6QjKL{-oC55f+)Y@jPNlgpJQcdBVUsl7y{qPFBkQY<1r(ENgvyTzWY0z@68'
    '-%-zX?fMWW(j6zh%g-q_HGI$7GNbFFqcxjZs6uA7YXi?rLNSLGKCje?uq0*wC*-j}ylK`hJq=VpVs0Q&s=pYg&H-SDyUN}QO$J%w2mk}yyn9q-Q3%cZ+W&t|sk5jY%(pH(56'
    'tBJFdYPRh0vG;V%Mb0%F-Gnoq#vPz$^``MGlDElM@F!^rxjlOymY`$j;F;APju=j@|0Au$YlLdBv{z`JnO8<6b&NN!)f%M?ON25fcmGoc7dQKP9u*MOKtb_A*&Tr*glSFULS'
    'sr^SuX(+4EG$LZGH0lei%yYf0dGYKRK202=mDF_dMQIyIicjQ0)Z=Y~3?*_^x5S*A2k7*VK-}c)<em?@%?BtsE+-Sbogpe_}@>Xb8A3n!#di+NNb--R(te3s(8f73o4IdQsb'
    'XgvvTu&A^Vn?{mLxy6irpl9*#kea728CBw3HTULrGdYt0C4|^{VZsHOZ&jE7otpA2#Idnt!A}@Y$mNdcZ(P~2uF<X+!7ELt`K0kFoeR-x+%jLXB`xtUf6&RJBBv?>b0Qf`lC'
    'ye8y7lq>!xY(sB%m~u^YAYC`u15=Nhhz$LwFn{IDx@1x^(<~>MQ2|RA5QUwlnhGcY@=o7E<PoG;LG+}L=A`pWCBuWH%Z}3SEmNnE@lvPW2<N*-p)K&&wDhfwy#R_fBYg+DHy'
    ';OEVnF(2CIHNqfR6N^3&U-=d#$}&-NeRj030Hg`r-H0o29~8OV2Z8l-&YZWCdu@J_f|ojKZ@&_`EVO{Zh}oCV~K<wXbVd<vLpUDMROhl{}DA355sv@^mrg7`dBz_xub+L`_^'
    'wJ5UWbz!f7@-R!xia^0Z&Tjk3mLf)kv4@GMP&e~`yYk-U@QrK^_;Fy?>HVU;o5mtvfLj;D&?q~*Kc4PY2581<VbTU^HJ7kYbjcY<is)|G=R^9sV6P?x6g)WzEAJLcG%#yP?n'
    'TZ{6Y6VY54_xjqj?ThcN%7Pe8?L%6j*qO4-V&S_JJZe4WIL{bU!pK6EL^gfg8kv_fQxpYR5((*r-i?cn?P<?qX}C>Y6A}w~<T=E2*}|V%B=0L~;>+dBS8E07f<cck>jfJ$!+'
    'MA5o@F8|K#gR&({hl%20Chz36{BQvYcDDnxxAJqK9eKqo7H9;r2l4ZxlSjFmdv4@^4;<J2(7%cW0o7;iEv|UawyOMZ{RfBNRVZZZEGZU+O33ktc!Gc;djD51ZF}EhxJ%KF8l'
    '1%B$Y;4<N2h)Q0h~@Z`{0j6v+UyK?-M1!d+X)Q-)^)2cMa2Q4aPZZbSn7RJSb%jK`qHp2jS#m0Ez~LDYeE2#>Oe%wL-B^S#uKQb!j~T)TB%B6N`&-u5T3!mLnKZr8Bh!lNzX'
    '}d+$*CXhS9^bu?>JcBsec7NUV?7f2NZ2a8KwzMpFOrvh(%^B;PXRz(7dW?DV{D_Fi6tEIkbU<q;iCg6VDVeSBLZqmcWa^_iY60JfS={x{`3<n-VJyN6yLR0sai0TKMDI6e1O'
    '&RDS`x=Gz=bS+A_?#jyI$85?}F^Gqe6$lxbm3-1;H|R)&!$gWbC0~bs%;jsK4op?8S1-BSb)MiQ4zxTydt^-879K>IY>@34#Jb?o`Ny19VlPG-e!a+n=V&Sp4p#@Z<F8Do4~'
    'm++2|gf9dk(XPIkL2{$AnRU2b+|?*3(2})<kB8om}D<lrpmp{CS+Am(xR50I{o|oRszav(8nXWVZ@EM9u<EuMqtyTTII@I0d+;HwtmSZUUnqnz%_0smz12&hE>e*<Mi$rq^C'
    '@!lUvdiUK~M;Z&sQv=ru+&EI$zxNx9<N6KcK6)~_x&@zCOkOR~d#e=~(4)c4AR*E27{f(PL5dV}&KDoj^IU36>J!_}?_7#^{hUbS=l*h#=;u$m@n6bkyg2G?kaV@ER6g<5wF'
    'y4H9Pjm9|HhxooQ%sYMt}Oo(MTRTJbVqpB`?h%84_D4Qwb724K7d>i5jRn{ook?M^46stGvHCU%(G~+XSA6aBxi1%o?;RDvnK9!RNvNVVf%MS&CokA;&J|N)-4rvsuDxfZAv'
    'bS_kG`JXXz*B^4AyCC2@_#POqD`ZwJb#&BPtJ9K*8AxqV{ISK`xW9p8?Nq_h!0&zW&qf2FYeS+=_@uOT~-GZJ&>Lj^3Ru^){K-=6b_lcHZSUmNtjNz6ElS|VP%r*_`K*<>B^'
    'gZM$M&q}HR=%{MdPK%M|MnGgAp^~1O*n*Kdt)je-J9~~5zCmR%Y<J7GOcojj9+fr01Qt_Fh!m-NgiL}R(gwq7Vj<#O3X07+F_QJSP(rk2<j^`BJ2z>3D2ftantPgZ81fa|1T'
    'Q@tFe-0Hs`4f?RnAFx1L4EnuG#T8uuvs0${M89ImR+^q@RE$NO9)0&GM&PwNE&($s`Vu2P^*KbxJ99Cct;V0pdg8O^*PAZ1|v2GWUg{PGQ6rwa!|hb8xD}e~k~!>7Y?=m17S'
    'N+3>pW++yye{kc8EAMTM4|L4fBb~(o@B77e)KEaonSL!a!-dj;xZ1|lJL4>M+<X|RebgW>%d_6dn$4FpD0)<b5HuP2f`~2(l*5n`Z&2TWn2{SmjQ7PrcDdhiT3S6q`ui*+a8'
    'll1-Gm1jLM6PdZtv(7ku4J>d)}j)5T8?(2=yD|CtKnS{;0ZemH&gm}xQ!P8H1-<mOxYu3c-AC*jx5$)>p4zWgVFW{z8d(pg>oC8`1CClf0o_-qvdUuZ|Vr1gl<Rt<zV9fx1_'
    'KXT}Pf^zs;(HkLt~*vh_Jl!hCuACx)#!#9L|iJH*4A1TD+@45od$z-TzPl&9S6xx*x2hxSzfdnjxeeO7Prn~Nv|lTM(~_yf=yE%64ykMt)MVsl-Iz$yI>hbs;+4%s2t=E3qP'
    'u41(*{l}-to@~=oVEhK*qBQS)e5A5m9}ucf>Fk@y=>;`govMkf*zKOZLNoHojms&$p&}U0QJ&2mT;GSIEt&a~P<mlXuFGUA3P*6IlIviAeG|A*d+tjy8F4pSk&|Z0g(geN6n'
    'DL+>hLTp;_&;s5GU?Dt5r8UB;*-W<mUq`)sRyAUOho6vdqwFL@Fa0g8QlZpcYC~X_yk1_l&l0_R}l2TW^!{^IG+>NeK3Bf&-N$H%!-!?jVhb3=)Mp@{2bhBrzvlnsg>Jd(9L'
    '{(QmZtlT!UkCWO8>HQwNE%#XY<@ce|T`cj)p!n?Am@4#Z<4|Cmrg+2@DFb^#?Hg&i{EB7xTc{|xwoilyNp|`fNu^sVf?p|GZzX>;!R$ZZ>!L-Rdg**e@sM8BNRrYU!d1<N~F'
    'iNRQ`77PNXE0huV}^n^V@olNTrP#DTm=UWg$_iT)^11uhgfxo1wIH-YIt;>^;<e3pU<RmmLFhm%;gEAOD900(u|Nr71Dm&BqNiwHZ26zzn7eKpkhazVUGG;0IBPK(t2_ETke'
    'WeuDR(Yl@JW=rU&@TTeaM3L%PcDzExXWW8>`3idAMY=m9gOz5K5cNB9$mtFVphlj&H6BdAUMsF7S{>IuI@X8|&#VPMg)?R_H$S5<n_D@!Yib4aG8_&fpI#`tjR)Y$jP?uXQV'
    'gsyzhU|3(rTMXmS&oGKLxwnXziRm#p7efDTO>yW)I`7v~c2qTpoy7OXJbYm2Jx)(*=uTgZDNYC)>0Mnn=@rV^sNc?zErtoQ*d<@S%OJC(ef*BSTs{bS7?q3(W59~Mm9WFkuR'
    ')2Z#$^ipJ`HV5=Uze>kO;lCoS(w7>NI%hyNkXPZj40E9Z9Ad2B<(|MBW~4N?leBya@3M^Da(<a3S9|2r$csQlK|^SCB4DoXf~ow$2*SX}FD6t(>!F!aROVa-F@^SUK@Cz2>Y'
    '?k*99uM4@YQGJ+KPq&I~_Ypgwu^o)6@u-jfsL(Y?}$?{p$c6X6VOUFr8qyH+0O}B)$>8hI=Ge)q2%68y?f-zpj=Mq7Rvk$l`WHYC1<7^%$jGSW12i-8o325b6`PuC^e8ToQ!'
    '3pK)2hZFDKYkfY%8qUG_jE5nS^og+92|!60c79f`z28@{_-E!A)};d{e}#3+ly?6kg5*G0v5V$V<n-Ay=!{YUQ?SmsTb@lFYwj}(8eSw!=wq}J8=^pZ@#QkX-uv?)_n-5Qi4'
    'A}2o;eXZio@&v099BMB#)YQrq!^ntGDG#^NFc*xJc&#*wi7>jE>-qfwVcdZSPZPO&K&t!6DbCcJuAo#8)kf-*WcmK}pGEH4cl>rVsn^9K$cI;6AQkJ0NHUIMZ2FRS>!jS2Ut'
    'OZ0`DY?81iQ%G3!N&XlIM6n}T2Ewe+CGx8Q>9z&4kew!uqWiNzu8lpi$+>Qe5aoY$ASphpLko0m#HAt29MP}gdy|pY34Gb3f3fcNhbHgJO^uV)Q4B5P7vj4?sYiJ((Yh~G{_'
    'm+HPfvuKLmPEd{+M%7SKw5t0`;$;yf(4C5wYk~2OKqT63%ph1sOT4Hk~U_qFZ!Fqq^@2r|U(kNOXf$LKaQ6eL~a7G!xA_hdcHKuI~H0++jwCY=N$R@oUSJ(PJD{U1BAUDF3_'
    ';j=M{pD1N`>sNv+S_V~3<+k&6;*H}Sr2%1Cbx}uBA7v(>&i8Z(~KA<RGoB<}ttElHon2wNj5LrVbdl&@uLmxB3y8jgWLI2{;$yUjX&J33cCmv0)gGy+Qh)c5X4XnH@d$RugI'
    'aba_nBF&?0kK!wYkA{e6{5OZPYI03ThY?)U#M^a++t<IzO*g?39qB%&E4zi7$eo(<0+;z7>F;wCT4DK{2tzQpXfaSubs{%$u#}_$d#$p!ALv8TW^5%FoMYffa^;R1;>o0$3h'
    'nC2YNE7U0Ltr382a7e_k|OoZDhMON}<uXEr&Jfg}&+(HWMDMCS*3J+Td}%X%MdR3PPjc~IUl|8nilEf%Mg0UCi$8gn^4%dEn(B1U}njFDp%Kxb<nvYY)?-s<6p27$av56l7M'
    '*h&Tu;KpsEZv&081$R=svm~($)gNL=TVz(^PXj#TTDgUx7>7ou4FcxO93FCt$(aLj0%^NT?xF5tkaX+~GkO7GIEtW~7q60L3oD13hs9q;q(+W<AtY(cj0ns@BiJo$^N1tTPO'
    '<%5-jIU<WC8lK{YdXRcoORXr@|o3buoOdS3X&_Ktki-L4flBS@&niq3=)IZj&gQ=hXMFE$g5jI%!Z3K3)`3^G(~ITzd<RE8EkNQ??}tHMF#kom##)JsVbL5bp_7BW{SgAq#f'
    'c<U+x!B6URWuZUK!$kj^mRB@_U%tWbnz*LJeHZIDxwHA5n4#*y+;T*LHYC7vp+Fx@1ANF~<yCV8;&iT9=#TncAOaVQdcxbS|6?<nU1UJr;dUToF-Squ-+}^qD_jq6Dd;giTg'
    '%&q@Q|oPDfYrq<^v&A@4FvgR)Q;oww?d9@l?}d`9z%#d`U6Z??nmUf=)>oL>((cu6u1{YmfJ1IUzDPcwGs(qjfvAts#vp{82g5tiGg2hszqQ%LQL}-%-&GuNrIB^pi{6<`FT'
    '(=_hw09mwj6}ZkV*7nCJvI@1+^B?dj^%3ee~FG>ON6LJJJ}#)@A30{ZD_*Lj&s$7Qq%weFfsXI&B)=x>q$i{7hcJb6o-yb6j#(!%|+53ywh5)<{2eph>@x1Gb~Bq6QEwi^kG'
    'qE7B{mXtZ+-E&pv?vUxZv~ivYKv9dVLCob{1SdkhsMI%+s||`49h?eA!4&JxXVQ4|VHcvTGBHZ8p$cD%r78&5RT$i6=cYzK?XPhdt4VSN2=cD2r!`iC^qO!GC4u&&?UGo#J#'
    '=>?ZR?z#+0%f#h;UbiQ)(<Z(v@F=tXgC620euwr^khA5terI*{^vk6$?k-bmx%p_E=4f@Da-OsO1hk5%&`MCkJ-qN;_f$wO4Gpmf2-ych)V`0(gA><&PMG=Tca=0o?tU9D9{'
    '3=obB8iiT9G;t$gpkW*9zyQjm*jQ~NS*iRAG5A-KW6s$E9^|9GI*#3Cji>uRtGXNwH-N71WPHG9OxeM7MTC%xt%eQJhi8!j;wIv+ovFIh=Typor2qszgwxJ-Y#I7at3-<f*C'
    'nC_3!LEZ?R6E#|SMp`vVlHeAj^@Oi=lISo2`@C?Yo}sKM)C^{98EE>g96&mrf_&?kk3HvS3tk|b7^He+j|Z<cl}oM!b33hUROdJUyw@~H|uYI2Of_w_({9V2cu~wbCHjBfJ='
    'jbp6%r&+<<N%UD@|59nypWwRm^W_I%qTdg_K`<?fXp{>9wSe*{b|EbvrDP^aGus%JU<L;<R1h*7&`25CgZzpo%pqZG$~;=l+9{n_ZOcgrszM9Zm^#eMFV9nIX*E(wkqkA;JD'
    'T#gZcC}kjaL2;3pf&^=Nqt9oQkHjd0GScXQuimogbSOviR)G`i@vxT9p4t=56}dt`30UCb(KYCisquSG=|9~I@zkRPqg_Qq4XK!_^l&8|j=`+_SksN@{a3MEJ<_*wLlP3r7e'
    '0mDAQ`)zUZH^L+Gy(86zP?yP0^QyjfFVtqG&jPGU2mr6>>6al<GqPfQSU5f?A2QJUBSyZqKW7Es__B4P1~&sEa~hs9QQ@m$w(^<QesoDT2zG%PyW1Ra#dxl;7aWJbfz_48y%'
    '$#jmh1B9j2|2Y%{=PgM2Ch@EdE?Q68%+cJ=0R{^GsRF2C3io~3qgfYaNoWlr4*7e2kzZp3*p2_!riTq6+5xo~ly07oUvnn~cVtw3C{zVcr0oE~r9?O%!C<rZ^xO3k^W+etEv'
    'Z0iuOyr|jfS;0%8lAHj$7(|DT|KcXwU{U!kf3-ZjqM{Ou<y0^uvdRC+1J*D|MKqz0`+U&Ns@K?)UNTOb%WAG3wt8xOYU(vZyQva*wxq?l3Kqgi=~oVo|IJ0!@ORo(AMBq4dp'
    'EGb(zV($P>hWR*Za#4-E5qUS^oi9F*STmSC-2!POGi6aiiq{V;yZdHZ$jpg>ZlCb}ikKTz(Wd?Go1U`2pnGXYr^u;-$I@qA^vm0PaEy?{vOt;43EWsFOspcZMOYN`r$s|$}^'
    '&%s4EUiSe)u_BeYp8_C!q<vEh+oD3#s7uLx%3pC?B!2A*P8k}M1D%dfxe+KSYs;<+Cl)%>W14iGHcqOxJiA<;?$g1EPWsO2v;V<@bg4ra8HW)gq@$Ch9Yp={nU<f_wIFX_>#'
    '2^I;GMlY%*+(qtk(pgp$@&A*N+fK(z20fIMgdSrHCX>S*@V}lYAVVZX<r7TtX(c6*(3th3|(J%x?h+Jvo)8)4k6ezE0=yWfZy1Pi4o=WK^Ig5S-}Xy{zJ+Dh#y?UbpS5%SZF'
    '&_4|h@k4z9ka<P#`_ITaHQSOO?Kl;knJ<umawVy<`zLq*(w}{nwAx2b-spsFOq-hzrz`ej~kcMtycm1b>S9lilDBz(k$BzB$8o!u#q_+}PP8L!6K1ti0%HYTTQgqz>)+eo0u'
    'y=IEU}CYl-M5f>wD#L&H}zkG-hhnm)S?ZclWiK9B@f37Kfs8gJJDu&v&T@BX!HeU_Bu2d%Fp$Ec;wY=Q~L9!Mc}~g%8<4Y=w*#x^FRNoFXJ8HJ>-L#*7QxcUulrR65k$@6V@'
    'ka7**e(fj6pKPd(cChX3T78&qO<QH7F@|IXB7bGqwBGoT0$$&<eFx0ae;N+YhYC;^OUEqTxaTEB8G$>VS0mK_F6J@sz9YEaSKQNH?L6DUf)IdT!Umzdsi?5Dk34-q3}NLqm>'
    'UWkva6mTRfqFE;U)J#;Fn^U8rt*8_S$I5TtN`XHgZAjJ99W3Mi(I6tCn6;BlG(qP6wsXvAH^ea}hQJz0ZOCwIS7*@KWfvIbJquf5Y_Ee7cw|sgF6sKe0gs<GS&?mrSWJQ>cS'
    '*hQk1|XU3EevP&I7qC&Uly#UVEvwMV^#YMqEp<M){#L@xO~vw1V3=pq|;p49@eqrGX|aMrJ$L$lOb>ru&2M5CSQ+A`8}cJybd7M{?C=J(vD^LGz{BjZ!TJmtZP?4uwnzyed}'
    'qXycl5uUHs1I7a9IXfA%*eJho$CPdyTuX4r7A^9qNoUlpn=lTWESYRN6>p9CG8SVb}{rX^c-jJW2{EdSu0RMr?;Y>a?L@GFd`6d+c`pW<kuRZPcEPAG1S5|`*fM<y#Fk!2mR'
    't6tTX8zwv%y?pFHDACH{imVMZ5Or0fx<O|UndYN;JalYeSjK{`>P(%r=A}@7^M6~y*hGn+qKNswzbPHy^J{BYf&Sh0KuS;$FB+3&!^!k1g|RKJ@Nhp1_;&cdUH10BbTq$+FF'
    'KP^MtAY7&eUJ*MJzLB?7io^X<U^VarQ9ZoqxHpxSxd#nh9UAKP9roZTM3uQVKxYQ!a^L6rNIgg`i#sDn~cNF{%2<O%j?ZpSm216>Q~LLLYSC5mPc4dfU!w%(h;uyADrVMYDY'
    '$R=q*MQM#5zX`C)=9{@t^f+;<QR?grVecWv*>_|wL2q7;62xPolhG|BSMnVIgB~hadx$tD;U1O&a3eE#u7vSQTnNH`D+2wGKv^1bCFC_VEWP!Bn43(T6=yyj&z-g(3`J3442'
    'ejUO}}-#yI5Ny3n}3#l!zdBm3piW@)HvJAckZNGod?vYvLZI1;{{Kb?kY8mLK7(Oz$MDcAPwHO6}uQjo*tXuR+t0r_G2+l8f<zGa@T@$=Z}!k7#lfc^FSFFN+vK<*j&o={r0'
    'ztvucYN1iC0g%A+W9RwnC7yQdbYBFM_4Jw4l)Wa}c>LMGLD!L-KqQK?VQ<neA+4IK|e&+b?#WQKe$jmnwx0+I236VJ$saz%DVHAUCvi11zW;>c&-3uB$snYNA-@0K?$}>>dh'
    'c8vT+jYPvt9}mbQxK8E11QgvPYSM#nCMh}_~RnJYR@>>e$6QLGgRBD5Up^nkzCRugb_9i;<^8n=Ce)_MaInx=#6qqDK4`q0ZiAt;Ja_`u!I7C{HoqSnu|H+?O1soY5UyeudZ'
    ')t(39N56g!KS<}i|4T?N|`5!a4TDaol7i*5LD7s`{weyQz*Tu;J&hCdTIZ2b3=Uprm7ZQ5$bsYi;fZ=o8|MvHuE_nV*mam;R&;69M{W-`YEi)w%6-xZ@Jb6wvgMj<j2vNcDI'
    'ipRkGPB+G2z%^OHaSLkn=3NWoEp^d9Z@fyM48Ib!we0izb|*ZSTjkInqW+A~nRVc+OChfC^fy|mBg%C~7}{<mi5fCx$Ybb7%690p9;_O%hx2ejaetP~He@?myyWcpTOvkUpx'
    '_Bv!r~`q=0wqIx`6qfgdYxQ7{l!~E?d>*ZA19>K*ZUk6tsP&*3j#*_(SQhjX_UfAyn2^t*;8Zj^q~*A!u%xMA!gakO+?yn5~=BY8}-?@@_4n)UUZ-LZK@o-Srh2bXgd()r%L'
    'Xc?-;m#HBFy!F)Hbvs3|}&L?uS9ztM_X16qj8hJboi&`*FHSF557PM<DdFXh`q&MiG!Sp|V3^9lMcGJ_jMRl?^D}N1M-i(AFy?O8>_OdK&nY1~!5-AeFpyvQQ3io37!KtO7M'
    '70Gw=$lF?M_yghVJcHevS!m<{{0TXqz?1*t-~F~_8DOEmPV`wd{?=lKN_?6^J$k0%`OWCO)s`MYhPS>gf{;Cu&sq9Y672@tB%tSsBUAH+U2ANcZ9GaEbM8sc9bPMBsZ7CK6>'
    'If!~UQ*)|a?UIQ6`KnLp1q$7S-uq4Tyt0~NV04W<!*qYwg+W#9M5e`XXquTQ*5DLK9J`ateCmn0q{lfA$1ru<eqmli7$34U4<VMj<#3;8ScLgRIEiWjnW1AFt=`#unB>;;K-'
    'iDwtt;Y0(1KoU%SKPFmBRzX%wJx_t%E>{V2KnAQP(nZbSW8BNqQBK%#6D`M$L#}Ks&DBRFbeN~;;a1|DnLc`VLdbQ8!qua!ZXFl2NDozYi1^?e-n#jyC>^=ypQzXl%<gk}5C'
    '60C9>Wq#1#)|H!{uSq$IbEVy?;U@00000^`U9~j%Se200G^;0l}04dD!p~vBYQl0ssI200dcD'
)
DATA['n.kinds'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;60iR7F_@UfSl=Z`T5+BrWp%88evYWdyZ?u<TNB>)#q`vpak6HM3@O~4Kc0+=%IFb?KOebtnqp=krBF7pt<wKiqXtmAp|^9d7?jmb}'
    '3-c#I}0}Ab*BJ8!>|5c?OwW1yaiR{V|XqUPy^wC2)Jp7n>L#Nc8bOqFotVytp=CW(kUSXa(IQOtT0<CTGwC_DD5}fWFU|G_8jmuU>!#(@o2fwX}4@MQlEEH$G~<4C`A=YDFH'
    'Hf~nmA+~j|`e!)bc7O6Y%px$_&7}=DtC3LZ=%r79tj%h-Yxa;m9;uzak(|__i<>i~%RK6fTh5cI*LI@QvO0!Ay$r5JlCrPHm-n>byupyvMa1)ax9a6L(Cywlop4d`XdNEbig'
    '$RsYv5j9MGSCx??d&gZ8X$qBO<~OCD_1}|wJ%~(4g#gC8q8wVO8uXV&CQ-{$b;y#^U0$*DGDWevk`Uw+h+@;__y5prvsS@UE@Q9^ZKNVX{#a1Guw^K5=1KlZ`hU2Tf)Jrl6('
    'W|s+AFkdLh}MSAA?}L74kxb0!1;rF=aAJ$cE5ZUWBpYbfx$<gqq7n@7#n(yBwK^QCALC&;O3+BvZI{=gjTh6uS5OzXlk3G|v{Ls<K82TmOAW~g1sr_W;C#X#3wmy7X~B^*eB'
    'cjzI1Z)BK0XgPYCv{hNOMj{0}^Ym_WmZf0fQcPF2M#30k-A3WCJ-G+*=jT)AkM5qKRyKr?@Q!!gqy!c6;`RL4Ek=;nN7LZR0)Z#g1-8;5^9R_W!`(W_9d%eW_XX?DAA!J4aR'
    'Y<5KWW~BE1um?G!_b#-YS`KV4ncR5l8F=*wj0)!})(E5KjSz*&?6BTHLZhnT;Cpyv_;#D%)JVvy`YvUn=qh&-vC1%6?%!6@43`_7+hCn_IuVLURB0W7*6o5eKKZm*_i`_j)E'
    'EwTV$)04@J<x9+7E^W^7~ma=#~RV4T)gdlf;f}}fcXE&hD%)B8zGl2PGoe4zt92Q{wL)Wv|jpZ)x4~dD$*?KW9Qq0{HvZT2Ox}XL9{<P>|(}63pL+NM^Z}Vl@uS$n;E=tEFc'
    'hx#}%KT7mvz{b!WuM}(MTM}YF8u?}ALeVKc8Xi|#|8#U9AMMscCAdePNH<Yz167!-k+)um|lG2cCkog`puE6K%4l_26B<s1diQ0+%euvYkcFIR{u=SVw2`PKLL52O7<b8jl='
    'xce&}(++meVpv^TZU$5bMo$Wh^Dd_lceKky0_Yba0O%NOd}faADE!jFuu&e^5sZ#V#g%UVL<A<k5#nFWUumD)Iwwfv7R0drd_0lUvsM3#_v94mWljr6HFx!B6b<Q*@TvZd8}'
    '_ffT4qzmsZdbu78S+dsjg8-Vm+X^n_+*l8B+#*T)HDedD{66Sl)8$x|!_xDN2a>{l5oB2OwZw@X83n`q`bPJnFgJ`-`m;LNdN(tOaGu45{2C?0mb$aw)BlXM@I?Rj&(OsuWI'
    'aJ$oLQu#qVLtwr{i}Z8U$680Jv%{Z2OkDa)0v8%Q6fVRih}Q$x^J+eT!yHBhk|nc&UzYrM9*fj~+zyCTMzuAjnQQ5V%yqTm4Bm0-62CaZxy&6*wBlc)jL1az(SmqFK8+y|~S'
    'hv`!mx=dpRUiGTM+N-2^p`UPPI4>3iDG9W;EEsG;-Dv;2_1+{v2ef_&Ycirs%^FP2heBiR~K^>g4_QcDMe*mDjiv1DCX|zOkzOo~Q$B`>biba*olw}>*qr|y!yfED4S5j%c9'
    'Zwe}mfBeoCG60W&Aexo&je>#g<&5LdkqNup1daWAyFj**h!=1nxW?blx{~YkAXy*0$unC)fDG}0<0O}B8&ih5!t!ITwrwS9vf<P?jMs23#FL^h1X)DG}lJq8?WcSYv3trmLh'
    'qJfhv*0wYWj|E<9eR>PgF5Vg}*Tc7rPa->q)!dB7!pZG;kO_g9ODg?9C!G#8*jG3kgvh;m-JD1r%M6sVw%>W7iT^5Ty&Ok%b;=Gw5K@78Cq?sO%C`%=G7tYvm1nrP4?lo#+C'
    '%}tF+{?kVY7HR)&*r4hM5*9C3GaAx5^ept_wcP=>+{ddLT<k+WNER&PksH3!A9URyV18BQ#3utmEvK*)4?hvTl?hGu)w;;%e@Q~aGqW4{h4cOu@s7ks+Wvv5kh4(l5j861yQ'
    'pk0h4ZlL-F;lL8t-i_h|f$Tp=zZEVklbpikcZsuhFfMn1p-+HEMe)7B(8-Ar@hw_ucAZyx3byg}7=U@yn?RY)&Q7hPNiIG7QJQ{#{q4ox`U5TB8V?@6p0^GbTCFyG2V%$#~B'
    '|A!3jdm_o~)riZ_ZubojtrOX-_;@P`Zp*9AfjlS=B4p`)!o|-Le{u>vp0tM>86HsD%Pbdj(nk3%|#aQ*)gbV5J%W=Uzu#xR^^BpbxcA)WFbz6W-95O+!_aQ%opUm4ZMK_i+V'
    '-n#fjBarw24s0dM(5BB4sK;yUOR>*oY^60ywo-rAdu86Y>c+O^SU591M7NhE^}WKzIsEF<sf-8y6fT0h;5K!3sXTi+);CnK{{PAAdUCZKNmNolUq5fTwOxvyAsv!g6T}$D3u'
    'W$+;k}a<b@PYU+b?Y=nOPLIfxASt>Ix<XXwAMk_}RHmw;NiR5RX7ugK|(R!KcvLIb^v^;;oQpmx2$vTt680(iwUY>FHn7gWhwPH`oj$Fl$!o6JRwr0=(#{~eEE6qN`oQj(n7'
    '+f}&J!}b6}I;Bpak}^K#<!(L(RK@6L><I$3=AYd-FPth%MYvEA2hBjTup~`WW^63+W>x2FL}gHoSaYV<#eU~%pJN|U=d}wk!cH~P4a}_^>@eKMqa$N<Fwdf)6YLb!4sJT4rt'
    'y4LU^%jn6vcHL&TG!H&5V#gQU~W5j&)?-!~c9S5pSq+T_y~Egs|S<3d$u=+XwqO+8w)EJdTf}8m)Qn?B9nPPHid7d0T+nuP8kM!jx@0^Kv087{O*j*+pwtF{N8`!Y~C1c2`;'
    'fTA@*j_88i(1T4`846#|xc{54M0MmmeGLQZqUN7+}Q$|LnQ%g}$@5=E36KFCXHLs$K#5Nm>*@k$>fe~EDX$DF&H!^nnkbZ5gtHiSDVDzsL)n~Yd|31!z9|WsL+Lmy8_iN$GE'
    '}VytZ?rC*&6ODzi>30#(^B)~re6J)BH&KGHiGKrW|UlG5kQzaat!ThxbK-irWYxu)&9d#9e&YuYDl4kC&0MA*FLf%C@#JCF#pW^!!#(*hRVvL^ws(dSZc+T!eX(Df>P3LqT4'
    '2o6LFO_RXiN*Y956ya;{ITSXoz3mZTS&puc&T#&yx!cj5uq_kTRtFPFJYsYqwK7jWinq%)1IYNUxE!Lt(wN@a}p*9y4&q*!r){7asCU3>|+?y$BuU3W-DfNB$ba*o<a>cot{'
    'zK(j%B^47S%s|Strb)@EjuI-Xp@%j`{$TU#(H?)<_#uWr9Hu4JOg0}TrOE0CD##L&=5TXI&|914qpiS;gJb&D=baV}_9rIQ@DsI<uJ}${I<!!V9|Cv@9OP^o-9$qFfF%}&5`'
    '!Y5PcO`G@N`$TeS-Y(|3r+iKP+HrZYAschCK32!P2Ra!AGOI7+dxWztZEs=bf#iHT#t_cN7)h@)FoT;;-BiZ<e-Qp>{zrCM^BPAk|_tNMIQ;-d41{X+T9F&A65d-zDY^?w#%'
    'lL5z|2Z5D4hJb<Egqa1vseuFydc==SAmQgGsK~ShG4obK^C6>2+bN=sx?Vl;1h-+=OF%zJy!dTn}k6RQtu$kLiIS*X}w2a`ZO;G#hh<jP&ltJL{)fhnGJ0RY0f(|E;97oEh6'
    '9br=q#Hl(UN9=3c@R<(1zUi|-p&s@6wwiFjx27@H1rCI%!z$}{?rlm0vT^}I~;sAZ01sb!JQpR=J7#a--J~G-hu@#jk+};D`z-<)r|lMWw$0?Z0EoiAe)(Y+EFD780w`Uq`E'
    '8wETCJjEu|zvRgqFhgi{{Fy3zcL>3akpW`N~5!Knx8^LAIXAux@hz(x6b+=Zqyr)&2^tkAP2PeiFwaL5(SzW4(pXYeP^oqn>FQwBIh|0oBCJThti0v;DQFZ{XM7)u@55urP^'
    'xdBDkX+(7t7xo>y?t6ElXRrm|;j|Of=MA40F?JGXGhJpR=V=~_wXEOp-pomEg12;1pkOt2>3p~}w7}DRXgchY<V6Gy<}dif3B8FauoxK<cpbu9y4%c`$^rKJj@T>|UO)DS4r'
    'T;V+QX01n$x@e8_4y>HIs~5hst+-Q>@F(Yge1N)DYozF`w<JC!Z8WOAfMa@$cA?(e;j<B%Ilm?aEa5m3E2|a7rb7qqTno^K&JfhZpMwExz4$jg35@5&mU0beX_OFNnbob)DC'
    '?00000!xtq|gDy1B00FWZn|lBNlnCOCvBYQl0ssI200dcD'
)
DATA['n.records'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;c>gws9gXaVBZKk!zthMKymt%JcWrxNLFW|kgx8l7-R{Cd|hjyB7?|*GO<>!eZ-h4W6m3fM;Q2sjX4R(8YZbdyATI`Jr}DBfcRSd!M'
    'X?N<I6U~Ad}oj@+05I8(=Xmu=#u526|YuvX`itrkDCBs&;;?b?qA&M>lziXK0yUDB=S$giGj^Q5v-kzGJ`z2KTp!Do8?>EF_|LZX;c|PwZ<LSVb-^ORm8_JZaLT%Q&&BP_E!'
    '<0dpBV9RqyPt~T$l+Xh4D2wUPF2y%a9q}@+&T(y9TSJ}ryhq_*e0+!$q-;LS}WMHTNRU8l2LDV02Qrdj>r+VEembsT^2F5k@pxc^l7PvJ6+`y#n)Rzmp(2844@ADDn_jbeEU'
    'rBo}zbD*RAjEWBv!Xl=<|uWFoAw#(ylmw`>DT<=v5;~722RAbl+NjJAV%5b#bAm_i|#6R6V9H1w#26c++clixa`lpse3(4(Ekp!7W%yJ_J5b-@W>E4h&ymnK8)&k=u}@9#RW'
    'n?CgJMmis49ach-yRe(z9ML97rHliJPYDvNB{Xiw(S%nlSV^?#t2T=L7R%a(FmMR1vlZO#L<K%+f&&Tohua$a-w)iwy)v0%}Th$Gk3W)J>y1By{IUmnyw)20F>KEVDm1}ts='
    '0(_I;z3sjGQ?<N$Gf65<RzCqXZ(hSSQM^GXCp<^)n26xHQu``QS;(Cp!RM;orGLoDOl@rO9_^IS=1V8&6$_7UU5=Gw8~Zklg)xd!Bz_t<_E=kbPX^SO6WRhWKfPiia|%dZFs'
    'lUZU~cfO-X(r2E8(L!+<}30;)9H~-gZaD0wo3mUFelm*fjQ4asCX5S%hXWIyh69%4^ihUV(V2D8slathZz=Y(o=x(LAfaa<8}Up)bR04F5W(Ayl9}y?b~28PVclh>jFy<yg^'
    'RRcQ_)U_VgA4<r`LR2i4RcNH$6F2_x$xz{u;)b9mcgW=vS#VE0Rqzt)ri7X$(POk^&kx4h1U;8Cx-q@DFL+V4ej)+5!cuplA0963&1}aBuluP}ZSuglP$gfgXvv@J0=y^u87'
    'vVw#__uQpIby_xKI&g^-(&MB-;Yg^0j8Zq`XQF)xWQEXTf<<CBr`{`6Y9RWMkbC_mgeCgR8Q!(8=|uvxLEf<mTf2BIjsabYg;RF)(8^g+AP<DHM843e^wbQGpa;7ibBqD4uc'
    'UU6j(b39+HW?9HgLRy_d?e&nW~fEpA>D-Fd>RIQ~+^#Byf(oU=dgz~6?B`+BmER@{Klb{eKUfatvCut&~QOiM4$>9gEcra3>?+IoI^(iDsl^F1rB64V-BS^?6k`ffeamZ7Zu'
    '^p-*G2ZOA><#{=$WJKl%?~JD1>}3$GV*sn^fSq${Nr0M}8<2Pf!U9ygGV%q4r;F!Q4Q7;Zc_1TZ+rl)_uk0#oM6@9tQMW1y4$UZvR1rl)n7e`xEW2)7t6(1#Csmd#gOq^8CX'
    'D2?3nU#cr3O{}N?rmYE^HvEXRD-l>WD$YRzixMWfZx)C;X)B1rC#KxGo1IE|7ECcBZKqp9Id?Jv;GkLqQ;Zyb~Hr1U1h@6xT%;W0W;DY8&ZT)d=;>RsbmTuQLI1Sz^z86x&s'
    ')mY%1@y;ZU=eY)?XGnS&6Apv7OD;o8aIhQvIo2N^rR{ur_E$&*kErr^?%1hmz{po7(;G1Ra6y?R;^R^;EU<!~+^WZ#~O&Q&COtBE8PSYxe{y1x#zK52n4U?Ae{E4`A<&=?P;'
    'NkEUrt45q1eT$9aTFMwAu4M?h36Lvh(prIkW9T%Zc%Si*xN@eo2Pym(}UTk@k;gI4Ia;ojq&*a?*}^W!)b6AWwt;<yFCkuCXcACTq|AO9840uNP-JLSTM@piRypP*E%2(ZsW'
    'C<bPSZ^zIF<#)WQ7yE8yQ`lX`sylu)kcUpZCX$YW8>TzP;5K=N9=E@?GDOD>Fkm*Z$X|LG1VH-U3;vSk+%!UNh2tg#dZ07NA=8c?E3ymRe1;(QC98=*RxN!w8MzdL&^nK<X-'
    'esJElf9d%&6_41O<J6R6nL?)}(2X`N%o*Gbg*q2gp;1DFvOFcdfUz($pfNa79^_+5*`($oPk9Y(FL9G1F*>M(^13<4ZAPY0RGHTJO8Y!<#?G*qYP-$pKehY|v|ClEk?1z1t+'
    'tH1Or;eDXbLz{{>o>?bB-UdyhZ3eq}F~c@A(zf$nn8yVV1|FRy?AT8(a``GTO~G4%V*Fn(VBjET4qE0!oL+ppaX5?_2dq(ac`liYZwcjQAN%vSde^wnnySt|!oql)B3(bp+*'
    '&!1Lk~mNX5PLk8N`1cvJDL^KQOV!?Lk*R}dKwZJgKaLT&tOTNLGOGDBiN3XFxV6lGSC0etEDld>^RTFUAGcTlL<l;JR|CQRLfV(!oz-u`)7BJ_et!f1vvd2!w@7ve|Z?mZjE'
    'u9#Yjx`8O&`K5D?}i9{S1Iyzb@P}M){)EU(tOw;9Pk@hofQI*gJ|%-?t6q&)WP5NA(7b>F@E@XH9(ulX0bOd%$#O~&k3dxOnRi!Zc3=j)W_Pxm}HK>xrO4tZ!<TQs&#NW&bw'
    'k@klXsGP7!U$ykUS#k0X}>U1w?_U&A?+tqd->b>1s*Z7DiO_?h#gjmQRMX$EJWcU*!83c{>LUZqP!9^pgs0+z$COlihV!~S_n6l!_msC@9vY)F`}tw)P+#L=xNKOy>Nj$Hb?'
    'Q-x$eC!UybYnubatZnoKCokp>v7V`H7d3>4eAKy+l*Vu#qBL<pJ5#?CZ%~9JarU*#zRd(TB%<Lm9y2{?7lM8-#YIBaB?}(wx+xthoe|_X8Ml3<>gWXo-y58_1Ff~F6=y_%@T'
    '!6e`dqV?_H-fRYNc|3soWSn&bN4=g)W2oD)px&2g#rLjMlVWlXHT{I`ZD|@a!K<AUi2P8mt^ZLwoP%?@%F|Ja!zbXIh6Vzq439kT;b={8LfI6vaL_W-icGmeRBkV1=-lQFvF'
    'Tr0%n1^93`^$jc*h7%_nsE0PgFUDAkxSEz4k7Hd$nVH)c!(d+08t4<o~T6e5N5~UKuwD4~W_pxCm=Zvg<3MQvB*ZAJYbY$OzFkup?Uj#YDF#vM80|rg+Hi>Sl@U|8<bDhKn1'
    'AfKEBdn{}0dBJ{Ds!qO&1oHxzp)x@TU#7T;R0F0c7#3R)M!uJ{#STcl&zytKzS1-z;}xSx$Gx!ZKC7sIyRLu++$nS{KsCU2MT6GQ3a%qGD7@9PEE+NyM?V<Q*<aJJ8JxQ5EF'
    '96nMb4z?6u(wl(r{G83K|u#gk+{^3x9>*|2<U&@0^|A#YbFOIaecBdrUm?VjL-o_M@slN&eu%nKMJ!cA9#u=wV6pMa}&VG8jC8XB|Yi2@YQM=$d|nilh@T!`s`!efR6Sb!YA'
    '*S$Sb!l06Yb{`!?n5$n6Qd61F$pS_}#4Z6M2j}uRRssvsfh+qC3-Xy9MkyT!)s5VkFARl-b4Z#?ZP6YBtx$F))ZV6vEL*=`6w=Z~*VIThZ_Vbp$a13IKrS9^>oNtPDQ4B>Q;'
    'l!gu*BJ@T%+7lwS*&hA>FQkEEXpt^w+6}F^DI^E+`>DA3uJ`{jh2o>l_g4&3wow!t)Xa#j9m0|Bl8kIcJDy9J|dZ7Hh<%@_Tg)H(<<9!++1{)vWotBzf=#`RQz%Hep+g@uZ-'
    'iRt}(qw|p8$fh7y)8*tsURd4p{K?(_-&D)cGn_U7+$Iw+#p>GV`B>&0BAOtYg9MSqR@vQ`(kJWn|Ta9^l@bJB|w`LT4E%`_>3F>ax5dIK82bEC*T^Nn{5gmx0S99{`-<E43>'
    '|cTfvh7TPxClXeOX~fD(NA_f3_`)bE)QHYQJ4{y!==;{P`9LRccYN$j3-;HcgkWY_5&)kMuK>cPaBLg%`&HJ$d$@_3+8uo2t^0nB(F!&uEqXvrJZYYudO#i-O}~eiJ|n>TMT'
    '+j0P~i_>5+fp+%HFjpA`|uC&iRgx}os8r0Iy3WZElw$&c19B&O!It#CzS`pOliHJ3V8bG3a!X~4*oi{87>^?VhrCvTi4ro;(cIJ@X!E@G^fP<=P9;2rBmhZmqz7ur`ht?`<('
    'NF8;1tzsEox39lbX_e_7)6a4tDF%>2qP@`#_D|OX3#;X~B->FPe(9g@iPfQciEZxP-ykIM&kbXUoQZbTMLOV?Crfo(kd@O~w8+TR$x@j1!YpJsot9`ZZ5AP&NKP+jLf#JNZj'
    '0E1u6A6ei!&efO|z%rBb?{J;nhZh?+>LWOji#5Vkp(E-uDQfN!VYcTB{^>jX=LL4F!(mus>a(e|T}ap?ZX}mayEJQ&)5(Z%mp36W2oC=nf#GhN`iM*r)343f#I*8mCFA8Nt!'
    'l#(;QowOn1gl!l<{HDfa2FfTp7^_$}BHgk;!j2k(3Mj)d^6cPmJ9_b7X%U<s#ZXX?P=j8@Kgg+zniwAurD@8ps5lw;KKaHR(dU6S$g~p5A!nuWgiLYzbiq;*Unh~O)9zlPjS'
    'N~d3H^OEem}LU<VG9i{1Bjo0#0}+O&liz++f0`xQ1g0jf?vfv1egp6Bk!O+T(MJ<`rE8;C80b#4wrKz4bq>CPno8oZ=q=njd{+1sSoEff}`&U=+G+3ITk5?T6QByW8BiBp6!'
    '<RRGXVIdD4P-+tC0YJf~z1GM-v31P5PCsrL2D4^uZQIEZDfJl)6WQ;4`t2WH;0MGnzyX7FEB6o<nB=l2st*MVW$P<P;APjda<VWK;KxfXSksi(i3zG-hX1E<U!W?UM%HZSdE'
    ')upAl{374cH*qJZg9^#St_H0PI#=ii1W!H~8Z;GCuQAYW-ajh#N~g3nEW-sbz4Eur%6oSev&jiUrIo5X*q@9MHSDSdy-K@PrHG6bbqa)8@_P5Z`kf5;BTyc+yzTK6fgsaGv~'
    'v=>-RYT~480DTA#V2{Ld(BaS>Z<3FyZ*@KeRPh$B3hVxi531vngf4DnL+*e8KthSbjo%*!)&V!Jo^8FK|HfiMUmU1#&G2WrNG<%^Q@R*`#tgF{88``7dHz2aaBciBkez&R>i'
    'bMTJkz=70hTc1^9|ugC!}?;i0$b{5DS>1gk`uQxhg0k!NV;Zj{f!45p5+piY+%zT;S;$r_tm~0j4E@N;AR0nGp3M^4?Ld{$0rGE=zCcY82&TiK8CYQI9xaVh-xe8Vv6}I=n#'
    'O`>y8c&3!FyuV6ZyM}`iUhE&`dae1aZ-6!y$N!-WQ}G$>q*9!f$y@a)DQ1${GTfju;}kNLiCBUBpZ4lOj*lXU6bU#Tdy8@G%Rk8GoX<wL(gy)9~^1F<~<dyT|-~$l6-(a#~{'
    'P3Sq>Xu6qicTc9d!(H`EAiE}Wh%k@8BtHji0b#<wUXn9fXqrS}sDJtF#G$~z{c4KE*GWh-{pbe(DDJZQ6-;$-D4>LyB*9=uJi=(W!!>1UOLKyPx7orH#%3N4w-4YQL#^A}*U'
    '5@dk>Ye@d}KCE6$V|oj^WD<u8#6xYgaD}%8@*kAL2{rmCW(rTQE5l7?UaLy6II8pFztrbn!sqJjoGpz~$*{<67s@m?85e-HD4f2f9DbRFY6>CsHNn7y2gl<H&pfEoAAvq`rM'
    '_P~*>L*>+KF(m#+K)W7V=sL5pc8hmYnmb`Z;s$W;D|lrM^Srj~wFJiI|hh%f3?#zpVMv+enC7H8B3jAl8vZTe=2Ii{QRCDo~s&wkqkCj|Bp^6b|<EVODiV<>7AyM%q!y4($R'
    'yy9!)gcxTL?WdkzMB)xbsM<5a8Th8mld$4j?mYHE(Qg-roB*Bb=2zxBTdV}$wa`98~w6)p|?4(Kv>MS!K!;Yc8Kd1<vHVB==j5hKjl?71m0di#^U+7#UX7xH?oWbuXY77*5z'
    '(y=h@f@nq``_M2e%ypG26q%hOnV(n3rq^cWP#3rHIX8?tH1;@TXFa7leQQVwntUgqDVqzhU|-|<GS|()rJS*AW0rU`0Iz^ZSLix99mbV?kioZxi`HunThrJ;)8USOVHzh)#o'
    'JX<_HyGf7gJ#CvJRM?7^%MPra;B+clD~B-FT1p?X7)ip8Vf{;Oe@@3VbXjd_4$jo4ueK=8v+)_esOrpX;^8#D#hA|l%b46W$5-`PR#A}}*bVqWRE*67X@to%L<dlhC^#6IOX'
    '3A#Njb28y#)9-&5_gdfa6bt@h(TxkX)eB1P446l_u&Q?3#G>Qaf_lqcX7#nxy{ZY)QGo|p3sxCjAh^5`z(!-4rJQ3X&ke(br)@NhJE2Ux_QWY|6|ZQ!=Zr(BHRd!(k=MD@ly'
    'T2?U`E^8t8!OR&3U@P-ne|Q^|%9$)E>Zc^H8PCBXZ~6=Je+vg33oYePaP$uP;(&mO{w5S3yK!Ri5t{V7eo7|2hj^cH+R?ihd)pz;8Sh$&;FIKpgPsAYyO46WbgYZQoJw><=H'
    'CalG~xwqa-3cWCrP2moK2WI|m1%SZL|i<D`aPuH*``++P?y)w#%6>G$49hvsF-#Mboz-D48Cd}ZvO{+aXHi`M=56gH?&kQCMx&MTL|D#VcGVT{7J~a55npOLn(~^Q;D7m@QL'
    'zwJ*`_yxts3#}zb1Z7VBr1n$=p6+<anmLKjT1^AlY!v&7j*N^n3ZDP*h?O@3?|#S>0K4rO73T_fx_|#F;@}y%#;5nH4wJP6P-7(Ej<Q~D`WDz;<mvwgKuGPsTvQMvo$7wTwg'
    'ccO9SS|_rBO&m#|KcV<R{g6L})AT2v8q-Br{-n1M6Shc<euG{z?uhTQi|VU%Tw1dMpR;JfB_Aua@DeyK3(F@6>ckmR(AvJp($*EQegt8c#Fue$6{+Et=#)>9h8S0#MeKbP>^'
    '@_FHD)Y}jdz47W8sLEO)AxzAEq<l7EqQ-e>6R$PIx8=4AL3&3E52R^^-gJA%&Z(^i-^@oe-dnshfYysJ2SIxLmJxNT@`l6fpJTCRJTk%ulm2LK>Mmd(Hp?xozKB5luH#-xHk'
    '6B27zckf<Fd9aymW8F?ecR+1H1N)Ry%mn$^NQ-NXo*(!(3aeXJ+*68h&2&^a4*=7FzTHsVjWFXT@ogdq@Suj6+#<6V&M|xb&6bgJ4CP6Owr6ay32YDkEt9)G$lo<26r;Fy&%'
    'd#4VTy7mJUr*Faun_7iVH{r&50QBahs-~__2xJm>2PZ7f|odo{RLd_&buk5=G+rE)$L>>ma_WM@x^ZhSsG}8m|1QQGuEtBh#-#S^CvzaJe^K<=r%ltDJcUa8x?U<BP>Tf`;T'
    'G8omuj84J75F~N#R3-eZgOG<Fyyjv{<cnJ^!%eCW^8G-?zj&KbDSWW;iR{ds0J6zS;w10Rj>z%HVp18#xmuj!wcU44e`=IC8=G9+OQ=U$B_JgPc}fnhDz{rs_wvmA@oFf6d7'
    'Xdd*X*9r=S`#9)4P0TON9mIO<|F>*5qK&Py{qsk8Lx=L96v=`V_<&DDE5xYg4eZ=GJCb}zB8MG|1k&WtW0Vu|h@JY<kePlyhB0PqKNtnGnCg*)}E9fP}Ot{Dujv}e^gbBad='
    'W>9Xwz>LRvzsXoSu6f%sRO<2|fUHR&i08e(?<SB|RoLz!2L!m_H!gd$=2g>T;jMLu%SSfUSZZ`nzaI2d9i_+LnuZ7YxB;z>R>3*|yjLr*NeDbs0$v^+nbcQQ?qsaJ!gGuLhc'
    'tRT%is7Ji=Ww-?CFK`{r_)>O;6&tDE_CXBVmkrV;q|a(pJD0YseEY8YzAvDG3EzCngv&<6i1~&gwbnm0++Z1e`^^C?`Va#e!X5l{A$pZDRS7hPU*H`7cG+`@<cj?7*dT8+`e'
    '1#&WT&WjIY`Q5RydfrdCy8k+5UUWzhAshnS_gu!G!d<*6AO>p2EqSI^b#0B=km}GMt6c6I9yt%P&7)e~kv=ORAT3lNilVv+d-rf;#uo9Q|zeuzzOgG=NqWH4sTw=U-sh6+QI'
    'SCrx)<kYjk|BETnKOR;rVW}^OZ~6f0m@-F-F<V6rl2ooY%6}TnIGx^?dkY-G8N7107MMnH>*&qEbF5-=$^_%TK`#-sSEStylCw1dpv;(t1l-+H-j$J*ZRp||AMv~2^A{?zUe'
    '-)XUr!A4B?MWYg5rcq2B}Xxg3%tv^y!$6?_C-b!MtIRZ>ew`(<wJ_}6#nEeFslCCuJ-$}Gfei}0cN{XJKosR768R71e<@OL)QTZX2FK`*_@iexGuAF^sYv{2pJDDivHAkVSU'
    '!|{Jcj-Z;vcJ`>KdMBIO*i=o7MKUoN0k%LfZoBN80}2|yWY%JI#hrpFW1pL&K<ZPXd$#D1ubeX%;iRVAab58UKiRLzxy6>sCSv0=<JOWEYL}&Wt$Lyc<s{Kj22ghm4MfC^^r'
    '_g=FFa-HXTj99<GOCA83>GJ*On4}(~=TNp&X0kT<=N{aOj5wOnhOn>EEdlCFVR1;u_^otOT(@e`0KBe}s~u(#>}ry_`VuFDaGn5&=CO`y-;bwSWf=2uX~@P_2U!I!#TmfL#9'
    '!JKk>bOb6RjEF`G&td6Am*3hm^i?k^<m<Hsz`xcx36IYkFXj#gUQcs`Hw*n-ec|#>?rPLrS@Z;5K<y6!6=4WAl3$+tMs?Rvt`9ywkvY_B$7YS&Jn2X%`=?F)B>hxB0`^1xC3'
    '%cMRq4MV9cjCzt-XNt+87GU0VbHXtfUA{hApXKX1!AAMweY!Hk?oqFfflc+%<6Rll@G^K5_S#C=GpI(4udfm%?KaXaMb0o$6`^E>*1>}0T?WDmp1Z=C9P3yx(lo$-!D<$i@R'
    'UbV!swdHtXjQ8MRh|$&jg$dd;T?nWBXU=GDDoK%2zAEC1?7^+T0=cMxS|5OUGwX{78hLZ(wsLKBrBHh$$<gfGA;8VzCEf+KNY0dXpQ<;HsjIPi^V>BEl^Thdev7Yrrj?YUVf'
    'f@WPYbe`c(AcD|pQiFLMM)CXX;8ART_l>X{m|RuqV}#eoIJ}v*IAhpp3>KM05`*#4U{D<bWZXEHkVz!gJE!t5X-tH9+|;h-^K)uO`bJTl*!8p$gPcx}R^9K%wWLN{gRGNt9z'
    'd>s_T7L|GR|Gj)On~pY>oMNBJzs9)y~x(z1*1CploA4Y&jmF-^urjC!-WAW4Mc@6364%8c6*%*g}5Yjcu9vs;dhrVuR>~sOf{>g1gT0kLq8ucmGehj2SSMZQMUZSP8-<WbJL'
    'Tr8{!yqb2oJyd2a$QbD=TIo)0sC#j;>!TV#3z@0EbsklW=uVHI@1=@|Su+oiy#?%|5D+<Y;xVwl9US!YaWc*_6XbRz^{(6X;*kHh!t>`PK8?dFl)J{&f)#8)l-p+QX7TUsHg'
    'O<4+w0j!cZdCg`kycm|T)J3yf$uKL5{uMaKO6}{=9SylqSw~^DvDe`%Q;${qZ&jB?$CTD5Mq=A>`Jbleq3AM-6U(NY;`IFSz*KjVzJ$`%*Fsm*)FS_DT|eHQ?>T<*8O}u6p4'
    'tVlx3A(hX>aXFn+{5HNbbH)Dnb*kdTUxy{4HLR-QG693DH;>1&G1s8fE{1=%v0l2jbPsON=X-yX*K(fM!h7rv|?_R$7L{(52e;W*0y*yauAb92cTi4S>gXAT$JzPoS3qKrIf'
    '*OZkkCe2p^-KX+;fjnQ`GpqAm)m&@L*RG%L2~@^7HWOT3#HOCDQ8L(SE`wIdAJxLS!TLa#Sg!q#RO2rM2wq}{hYjd*>9&FSSU=xQ?42x0Mj-M$&<YDjzU+?bjTZ(fvaP`=yt'
    '^@fc&A3HIt3PIT$D28q1o(eKEK4w3U*C%v>_Lfr#Rrv2+IJso+yg&VgIYdr>_9adAy30iIo8)YWJPnA$GAsM@vcLj0er-`{7J1<wgpfe%5~dSx$+sZ+simO7dt*K$9OT>k|)'
    '))OIAdz@z1|2V)hgYDjCv!SGn-7a$_|j+)wflfamj6PMF>)|gg@$ghT!Z}|%4vJr-(sqQ2BD0_zTt0s|{GFWJ!Qk>PR*i^IVQ-H%R2>1U`aABm*a1-LO8Iy_yQYXCxv$^hyd'
    'o@69AckF_D+@3To+3!5Ft<U4Ogl8DbI*#5bp1l#9=m)e$+5BbC6g($ov)KY@}A=CLRryT_66HI`UIAKL8jceU+3k7?Cz^@AIiF$G`<ah3~_6ua+O~!DC6FF$enBT@$y7(j<^'
    'bl(A4yvmw9k%N?g<dy)LLNV8n6It=rv<SN~n9u20Hct5y;)Qy{roonb^fHuZkV3*x-w=EkL80|ze}ME1<h<0Y%{iKesEk49Zh$$AH?X)M}=b~KX0N}Zu!o&Z@Gp*)>;MTzo+'
    'w_{LkoQx$bw(e@YPG|V_1kyJ5{=T++bnguR@IBMZ{yJ-DhrcPcMVZ+}wl2(o|8^p`7}n5_J%c&Ku*vEkrsT6k5)Wubs*ie`SgvxY_Z_oz3sk{JK?mP$66fA^YDz{S#m*t&j-'
    'Nz2e>n;fKpHuMH?V>5P)n;#b|pLWKX%}mcbS-w`HfP-S#SRoLD1gV$8;BT<TFx%5^g$vF_7{PV6WqTV{*d7z8U1gIP-q(8j?koCO!fxB(YA`n8(Dvzo^<w6ewxmSz}AA2Lu-'
    'u+daHS1LK6!Q1g%2?5qi~&j%}koV<ZT>tu96&I9nWMWHlyG$M3RcPwJ-tQjih*!#7r_HWX0VVA<*#*N`K!*NISb=?jXmwpmSAx8Y-!GMFW#~+(%@f<CL0ECOx#jL_Yw9Lnt;'
    'psnn3y82FOM9ioshh*W>T5HAf*EbH$H!S3=O3x>oU-P(AFS{$hS5AsMoMH{^6{eBLY5v2+3`>gl&^`k|Lxqq<*dapw|bPGP^3#UjvTb1JTsj|_TrIL_O222hcz@Bm#O8&{0R'
    'VFDXQ7-$Qk&vsh5q=WVQm}vU(4_6Gk{XZwF+tGf)2-v)YJ-v<x;VD^cVhj~L9Rd03MEedzx!3y_Nw7_UP{Y%m{>c0w=HS_;0RZqusNkzKzrGDsHv%WZhjGu6lur_2wtaVq#W'
    'ytA4fdt?<hrr*97IV+D91hh%WBPR7wl@jjpE37MMu*U}nXB}uE{Dqh5{&0KfePac!o^QSeB$}dxm$adr@XHw5GGGj5r_c_K6=h`_?oR<Jk&{anBb*J2BQx%}`3^ZRnYblN=1'
    'RNQzQb>C-3oMVNqZc}?BNkkV1BBpt6OX<WVm=<5n`@sMm_{Ikmeyv4zEGz&UTGp?;(R!Td_p%*9b;GhD7N%Dv_-Z;}F0oQgbQrYVI=r)jy>amp7Gdi#+axPqOb#S-~0<j^$g'
    '!vQfN3w~N^{cN2?|@~@NF1rBOuFb}xm(jtioStePL?>#&%n~@4}T>y*|+QuG|MIdX4oYTQMq}0ohNdEkQ<5#8D5GFsT*y0N!(7S*_bb1ipR&o=6CniMAk|F5bP4!=_1zxm?R'
    'LZ@c4QSz}a(|(4v9}5mF?&#$OyyBH%a*nhKJKXJ@vqhIBf?0yV~l(xq>IC((zy`RarYI1ZYagI%t}aCnFvWLBiLK+;XtUVXGs#o>Z#Bu?C2xUk-Pv5WS+SQ(U|Z2zGkT^9(+'
    'yE>lh>0qj2{9K}nA>G#-E1RM8QWMvhy5&Vgy{GXA|@FSSmk6eSv$G6#ub&pDh5ZlArZ(Zoy9x1H#=??$u|yI4ftHI-(V8mhnp6zY&r1$GDl5}f%+?t!!iDW4M&N-1X5QrI?('
    'nR}GL7z8ufJxR>@<E0(Avl+8eV?CxmR85VR(qQ{*9*`>j9+912xNu@R#~u4W?b({NDGorwj44%=Ll>1n(Jgs|fm-(Rm`yrUQLr=0lMbbk8gnyJt%_y}(Nhq@`PE_0DHAVoqG'
    'pYNiI=AW?Zr6ooXCLlj@>;^?HwD4s}knW&t%^-KcbXrt*{xff9n>18b!o1s_bE(oe2<6i~BO&(iC0oLNz`K5@o#;t0>$(jan=qm7`#Qpe6ZXF|uR|dpW0-Wh#l6UJN3!eW5^'
    'Q<i4tjhK0?<gb6A~+TDR~^6*t~04cSPtBmm{*}UdGC|hKXG-kK@P!#>PB=?E!+8yA?Gbq}C`~lfI-k-?2?^|x3gcv9Hojc&^3o#=xUNKm52^SoR;qam-dpmEn3UzGo^mf>u*'
    '<mpVq>cLO0Ko>9z!~H<fk$2Ln`r7HC>kMtl<RMY6j*(u@+vzzbA0~>n_umc9vv5xMmfeIM*tUui!VkBJY)Bog5mt9etFSyLkZm2GvYpS4Fa3PWY1o=i8P8fQ5A(Mxfx!w8=('
    '4HAr$He6-e>flw#6UOg7v;EcV1V><mG1Ks<Mp5I7gJUq960LK;t%%dl@Si{~Mk!Z(bVahW(knJE&YA`@<<XT7>vTN+h<#Nf19tq!JiW-v|+k&3$P9d}R1mflU(RyG0yOu=Ap'
    '3kpLe|GQ(nt}g4l5fc#cjl*H3bm0T7>JGY1W1j=)QKLi8GRa6pT|ghm!lsFjrd?vqNUO3KZktEi*}v?_wqS97rVkNS)O*FgR&U8UhAx1UXizvPb+;C;i13-ZIbzW<EwmikgQ'
    'YpQ&Gc<ZN!0$Vza}3L-3%jEWh+IcxZ=0~t19;p8yRH(qNIP4GY`B<8~&h5zOa<H1}LMz<O7vB9cG<+(O(zRltwu6NqBvYE}yi1o>jQ)me`!hv9WDNa_YUNs+@R}Pj7{b03ZR'
    'SqgJ<;w-iQf&IUXmj+8jSIgE~l)jGE|Yvp`c2_ZiwfcL<cC<|8ojh0KB!vM;SvNvuzUvCLH{J-_RAj-W{7AP1&t_gKUY?(0GO;V`+G(V;vgRHpCg^1=R0?uQf2G?968#y-Kr'
    'ZI|{6tJ%0C$Bz~T^DWntrn!+$g&k@deXX^Lz*{)s5Q6UXik{XHTyY*U0mnpg-jq?P|@r4V{QH>vpaubhW}xd*oYH)f`GHzEqVtMqa3gTIlBhyZ(<i-AoBQDNOSMsiZm1lwF='
    '|QmYz`4`JW-0B#j&ODHG`@I~%W^81STWGH|YDJJJD!9kavD8y|1NuKR=!`D~v2u@E`;wJZjonwqX}d#mtjPFY9&eO)88c|nIU+(nTB_OZ1Sqycsd7%q32T;1pb!tg2db>Mge'
    'muGOfq4lOTiR-u?st>%}zRFPP#*IKZO-CW4JZ2hBFqAJRlqDwQwHrcFB+0}Bm5)x*X$l86O1)H)u^6GPzu6`&%NT<9iL#sV81F2r+}7l@e=o?L+Hy=*ZI1_8lba=6f>d5mzw'
    '>~RiTg0_%DN!cqkc8ssgY{rH}gf08AJ{v2ia4C5?SHhC@{xzf^1EZZri!Yxt+c{kpTqwO5`<-k7rxj3b`_UlYa^gn;qi@VyZT&VyR7mFvhw_No-`IoU=SK;&N`|C2_u{1%H%'
    'lrR;p6Dbk%L`lqI}a67c|x>8ua%|8XU8=}Ud`Sz5KVu9c@v4+?vr0b46;wT5)l{9+aRHZVS9*|lSJgu)#<9zu-=&q!v3qw$9{f_8k;;fZ^M3f5(cPKdJRqmmL0V3oi8D{$E0'
    'Vs*!Llcuz@L1<{)(&_?0Y5&JE9A*F7P+lb8vbrwlvK!8U~q92oKqu&+~}PLD~5#T?oR|GY(}maMpY{xa~r5JxBSTR4J9jL!ThRS60j7_^`uc@A}udvso#ZL2V46T6%;I@1b&'
    '+}7Y{VmY51)oLhtD)7x5C66A4I%$yy()@P5&oK>Y;R%b@%3{>|r78J*|sz;!Kt>VuifZj$#I7{@R8cxgrJN#gsKLhJWOp-{Q7Qu9l=f<_T5c%-JbF#S3znNr0A0=6R|!Q`(Y'
    'Z$09c^-K_8aUA*HdU2s6(55UJ=7RV9LwPU_gAHtKu)yV%E*({nyrjjB&8y`i6zp=Y96%vHe`5|)ee`|=aRbLXLavipi=0U{3hcIhja{M(LA&tQ(FPKTmNdYHf@uWDjzV-PjB'
    'Kt^9Atm`dHSD?rvRe9*!}DNVsdZ_v{i3in`p&m1hX`K0slCQx{$m1-QuwpJUmZ}yu*Q24eo9B=G`FWqM6)-l{+3z;s$9U<U~UE0|(){1;LD1C@S*l|IYX2&#`DH=dj=CV8P`'
    'd!mb_c)x|<ioPGjAXnNl3ch^3&gV22i2}}c)QOK?Qflarbl{_)a@f>*wSXTIX{Et=2_^1gJ^?|g_y~Bje`-e@T*Xxeb!v==snY2VL?IprdX6jdSAGhr2^oex&X}zBFDfUOfO'
    '!vQaNjw;+`}8;0cy>bRHL-9L=Km)=##D9CAM;CCVxnOu9Jo+hF=;a5Ije5HXA@nJ^QMTG*vSZQg&4U-0nN9E<~RWxn5qNI>BA~0oAayCu!fg8MWDK=CCdU5zPVp$?gEJ|Wnt'
    '48s^H*kOY0%5OlE1PL^8m-ge(Z+9>K>5j1x7s-XM?O1?eA)=K}$G$5}Q!AGrZDj!qg-PP?wXF|7AoDa0q!k3gyEGM;~P$^<-s_Fj<1%{V_g<XyEI@Dn#Ngiv;R5|egYi!UT9'
    'PhCS1=t~MGgIbdzqi2C#t3>k8B-<4lUsXlfqu3KX)8kPvzm0H*(2r*YNR1Kv8@k7;6v=<(v$$7|ncWqnCIhVn5!_c&q(33QFel(|jaN?xRm2<i$!cv9R}^VAolYRgI9<){xn'
    'En%1)#m;hO$|>$Jke@1W3DAI+wh#Y_P8@yp?{Tz`33_1A?r~gn181Tr-jM&3_M!F-szic*-mK-cB4Ke`BJLBm6Tg^XXNOxF9vt?x4#c@N;vywz-zXDjF<mcVx^~vFnve(kPW'
    'i-Gw!$0ffad++=Z{IA&SaL6A+D;{%u;b5iAQHrf$Gznaf_kw0pn^+#SOi$`a{7F$)744>~8=`JuQ`AqEWe0{Wa^T{|PV(r}7!+#fD;fH8~mOv1l*BhXy;fZUoYmbZqmA5$EN'
    '?K%gP9<e6ACOoA*eQYmw{XeqNC+pt`fGdNQW!dK!WNg=`8N+NNfNV@LFn7prSj9Q?6Dz4y|!p#AGa`2(}nb=`~VR*Mh_^)93gGmWjTa?&W~4Q4H~RdfgfM1|FHzsCv5$9&K1'
    'Y_fIkDevR!n|VW>BsKwjUeXZnuv#^iZrg^G+V4|<Hh3ekM3)Y~Pm>Q#kHV!}MuS6X=|uFu6j*r|&dZXSE<#ou^#C#sQ4b_EaVCnD}gKK}hUP}1M!I;A#ot{DZ!X|Io`SU3XO'
    'hiQx2|6))hPT>7z?Io&T8Fue>zZFX_^H|_*#Abi+p^x`RQZ_RUHuZabn$ORXbSIYl%Jx6%;9q^Ev7aklJ@e$5%8RT@nPqCOGdorSz{<pGSSkv`OGmuvgBjBlGwD628il!%;A'
    '3u6?Qx1`=8yIz?(x^wJh0l7o-v>;6tJ#7Gqv<mI@S@;hO|JgS&kOH@YjwzeWS>#+<l%g;l`?4ihQ(RY@jC7J!}y?z=pqyKdax7yw&K7igb(e%Lr^ht|F6YERj}&kaY7Uq3Xt'
    '+68z|<j#bG=R!upgvXSJ7%?X-e76@`V0lrNh?uPRiAH`BPKlthkRc_SOh<c?AYwVAhv-QR<ok|&6NrAq!P9Mdf!&N%C5*6lBfAZ!#$f!K!zEpT8$0$?ub(T2XQ3_)WTL&%Ms'
    '=eV}-~GDOC_1jN_0Ugp)U4~-{+xpFL^P+Ofw;<wjz0302co;Q@F0L$f{B1UL!8SEOK;*QOzC+0n6=L~{k9wq6mK>~0mqK6Lk^Kaa1&r(CiiOzNF7Qz8Tw>h>bLpHX9RIB9>!'
    'mLeWg*Q|Eg@l5ZwHj7AQ}9GmnA(8ejIXG9zF#Mv$ZCK5n6Jab0SXJ_q@3Z506AViUzzP~Jex&76W$Cq6;N%sehS9oa;S<HbKN7mu4#ovdqt#^#2ehl6a!jqr{GMSZWFR*g)G'
    'g;Iz67yHzh1`VA(PVv%LS<A0?cWNkz4eQN`mQ9d|v+D>WCDx7>lr38pZ)LJ7M)c`0?+7nnqhy-Baj`t>;ZagpI{7Pk35_p7e9|!HWKknBj89X0`rDfq-RQ~>W9vD%X7CspED'
    'RXcq_#2rzwKBu;Td?h2#J|4Q8iD$-~11{M`_|r8=yWfD&5~1N}cP5>7Zb9ACnhv;bc8F+OES;4sNJ_qMWN`#17da(}yWh8NF`0*fW@2YUlPkDiCi?Im?s?tpKLpl`(E8z_b6'
    '7_U;|C0~F|d5n4vF2z59%1cx>Owm|vCi9uZ+nbZN#vCnr0(VWRgf}{j&QW8qMXm4LiRD1!L;094@$rZ9XU4ehTgb6pEqHJVPZ8`OmDIcABCh$#jY)H|E`~xq`uLeAUE2V?+h'
    '4>=;x%6EYXAet`U9Lg=&J?ldUn)mO+}H`-K`~YGYQ)ImCTt#t-9k4Bz)pDfp3t<R3Qhk=+T-Sa!>gm_7M;&QUZS;zlvAAAR#L=nZs{HU87afv?0LLZYWe*7yK<VU|433Toj!'
    'EW58>Kl*n)<SI#1^P#6O$-3?$Oq%Z2`hLK6ou+p0fnJKPKl(<_!y^Da9l>PWng?7riwF0es&0YBX}=Ey+BmO^=!98mrEY}F8aZcR<sn5DW-iI4GM&F<_jmRQ%F`o*NM-vJQa'
    'uy87a3lndE(LjEV0CAWARacyZ9rwBpt|+u1W}f|;3PT9RA!1#W$hrDu7oRlok&s>YtUqx{HmNG`5NI7^S7N5m`o%8TA>k$6xlzg`mt)s=Of<UWq~c;9%ZFQ+5tvMrRiXLfaY'
    'Zp9#tOPn>wg#x;NkS$51g&FIcs6r@JSFd{PCwYXDy=Nyg&cFq1y+!-o}3$O)0KWM2(4GnIC6C9RCwY3!5cm#oBym{s@zvpaOPiU7mn^RIq1hG{!%pNkkv4KY<e`Z^~;qDSqU'
    '@H^GId(9*XUlfZ>Dr&`xUdbVT;7(qqhQBdZzKLYMR=CO}0&kPtP9VXwy?bL@ZY{q=l`nvq8v{w4_hOE<`l<&%2fA6F!^Ya|o%@BUzvP8q?V8<TMU`d#Ae#JuHGC8}l>mI263'
    'Mjg}iPAOtC^XXEws-icJV{Am<yJ)8w&;^1H3%{u&S{u|vNWz!jezyt-qdrvoPV>A@)^syNPfN#`6{|(<4f3M$Q5yQ@u}w>jzNeK)*&#UFEQaB+*()Xp72vZkf&?VD(QFok*1'
    'm*6^m*HrO+Y?u+Vo!^{MaRZw3$os<p7oh{5ADG^u67E<%;eO@Bg<{2j%QTiSV+Z5KiSeMz9@j10YVsmkGQWiq_p%5xvCqh81gK4`Hsza%@!#ZRg7;aBem^RS`<y4&XlZ>;rx'
    'Jk5RRuQu8>PytUllskpxVc=C~XT0ybjTsE85rf7f#P3L)v-iNi&QNb*=#XZPG^hn&hW>71gOmqhI1CBLPYQGOaH!W-lqwU<L8Iknj<XPKVF+F6uGf<wg^F)lPKW&Tyo(XQO#'
    'Eh@N67s_1#fKb?~BxxVo7dpQDiPIO=IYV&QUQ(O}ybt>Nz_nhRQ54M-*K&^q8&J%vI0r4Bm>Kl=d+e*GomEilk(Xy!-4--u;X(#kzNqB+<?`$NWHi;`4bVPN8oxLLQ0A-*?9'
    'R;lHz^KFUNo0kZfwjm|c-8X3_ffg?e5J{K#TmQef{IpiPT>?Y;e#FZj5TE$^0VGVC^q3U!4A5?KfPil@At8>wML6->}ktznIP*}f>r})VjQAwn6CzD3EvI1|&r$GAz8$VT_E'
    '+BVU+ZeuGsv#|AuDiLM_O4gBppDmWA3s0+Uc-Qy=rkpZ;J0{6Nh3F!O5rRbdlkZ)B$i9I`%5-<ksC_<6_;>Hj4n)xqs?sQ%3mQ8x#pbV=&4}#!9=g4NcqlVM_)85?QM@*4f?'
    'p#fVb#kQYuTPj}qnjs#))K#)ZC0V-yZr;fd?bAj`Oygoax5cUR*W7I+qg-aWx?%%Z0`+_;>lyaeW)Px^zHJ0+f3F)fWL(6)rMJ(H8@+hD&%F6)s%JC4N<S!;RMZ(155vYlg%'
    'L(5Fqi_l$hFZkXrG_}brx}hv{Opc>6n1!@EZ4pc>;yPW;qSM_#@R%|!?6C4Zme{gY-}1$|Mv^t9?TY4})4!)f4Sc0)*S@+g&8#vwB_1Lyfl$GqIX`7f+jD`Fh#QIJ!s9$J--'
    '4?N&1a#+U5X`*o!_H>fIu^B?^bbkbvOBjbY~bqzveXT(mDil2T!(&&c@1KQ_j$V4pkbTuBi>S)u0{^juJ+S*j=xA4-|k1bzm{cEs`|2DiX^NtJ6Gy@ZiwMnG!Mq_?db6pESf'
    'yjxZ&~7(fQ`qlf4w9uQ0g*`&rZyRYTjeaY8uS|JP*d5}}{l^C^P1<knR5`95l-4&_M4txVh#a#XG!0fm|Fl?*M?c|XF)KQ&c%jM@GI{GgIFi*B}Ak~Q$MJThkF_oEWuZOizr'
    'kI3pg~aWx-Vs$CdcDYM<ruJx{d+BEpAs&hBa)2YL6(Kb$@-C*L;-z1@#AbHxo;3uiEv4Wfhp_p2v@L9F}A)|k-Ih-V|_Bl4&2WUIE+fWOH<pE?B}R5^-Mytg?r*Qcpr2pu31'
    '_rj`UZKygB0rYGO$HTZrD&P5#kF?*;ExkEff@!U8F>pp|2E+*;!s1nB@VpL_qM5F}OCgy5PPqnSO5IAE06L9tZ88sd7t{mYTfn*|V~{mIw=GiIOML3Ag<XXG>wNilO7_~uyg'
    'IFrBd`rjFPhu-prTCk|(&MI!+w`i@l2U?pa7i{CLQgRt<z&-66BoGWMlWNATo{QJL_V6^KUnaX;37nMh;^5;kwoG4GI>|GG<x2&7f==J~^?|;U`VY5;$$|Q=y^$(y8CvYyO4'
    'g5=Zsj0J8*mCigpv?jSudhl&Z+bTiPoeGnV(#b)J>%*Pe`Q2EvZv7BYzk28GrI@o6SY?9un|9jJk)s5efd7tj=bpCXg#&tSb>(wnR<=WB+7}1zkj^NDp6nz{K|h<sG;?rvZ4'
    'xx`?6PH+N{R;j=Nfz??$$BXOgR)pGiL<GZ+I4dfwuzcH>&#y=BW8DLh7HgjJ(m6a>~zgXjLqg7q#b?;Kf7(OZox;BlxY%ucS?TF}jQAz$=bM@d+Gr;{j$ENqwtZPA2f>2GHN'
    ';JN-OezNBO3FCX!Mfi)Es;u=wMnc;^*{98FdQj<6Q4j9d$D=%tM?Tq%5EA@##sj~1i#EViQ0i<{`Xjn4imXsQt*b(4(v^N#ee!oL8l|LAs<R$bpc-lJT_Akbh6^~#q=8di(P'
    'mn?}K8%Pp$E$%~$`OlH`yT_8GymoiNcyb4zYHkL=Aj^Jh^McMvEzJ1FiBaZ|0o%&Y4Sdiwn?j8$Oh%YIvDm7g=syvLa01``P>dn0$7j^Zrz8TILtm2_>jl-8TA7ms{;NDg5-'
    'F>rZiF!c=j>KEJ6Erl%}UHm2F8uCr;b3JD@|I_J3o3;(k{`1nOYYZa8KhjbP?_-K@QJNko_FbNuy9Pc|RGP-U(z&Bhr8z?1NOS#rb3&KZ(2oB>@BQVIck>c@i={O`jw551^1'
    '9=R(~1wWXJKM6tS*9n-2VCIvSn*P!Yc_)=Y=L2&sYB6+O09pvKFWU-`LX#Ma*z%$m{Sjpz$#a!SfV(`!=~JX@P~+eiyd<`8;!KmBG*@bN80-mWIOFC3`pWn#Z`>I-o!b2=&&'
    'Wjzpm9Y+eId6i^QrpqM1fr)?fUborY<7D(>o-EBNu79Aj&u5B0V8DpG_{zGlO@_7#I{qfl=jLI%xY(-fVVQR{MN!HES75^USK2KK=%t-oCY35oQxJ3g!CeXTyDW4xd@vLtR{'
    '_I^oMt%wq=DZ4?JnTGOB785bdn?vLXv7<RW8<on47YeRBGfcUV#X7ZK=~DD;lBHoUJFh-G>xOiQ-Umfe&0enVr$R>_|g)=2c?}bnvn;Wz&QVIe?gM;$(Jbml<7?XQSlIGc2`'
    'sYtTReqKYlF0G2n`qqla9h?6+~TOpd{jhy`79sJ?}sboG5PEK~pZ=c$gGX{zJKdi}7wu$_!I>HGn;YYo~zdLXr1%q*7`w6u8_u#-<3*~I;aQG^zRbKubWL6pdC<Ovnc6mT-B'
    'Y$yt6u)bA7@@f;1w>dA>`qyh2=}O105s*U%aag-;nVS($4A94Kv$Tb;56ZxLq)eZEisR&J7`mYn34S~)?qxSAV_MP_l7bsGp)FjxNUWLTQ{{`hzAzJzJz*L%lol43smnIu@!'
    'e40QK};i;l$x!(%e`wt2Ts86S&1+2?$Hxw6%E2`KMPZp{C}hMrI9#P<KsTLz8TlS5;Wqt1!#`kW(>fr@I&<Sb3U5zHD>V*M-|-+CEoT2ET<wV#MT+R){$_Yu|mBe~nma%=j-'
    'pR3?@OY8fa-Fo$RfG$5}W-DBl6ooeG7pl7}6BT4balQy-mx&KM4+F4Ft1@dm<+i1{f+{qy}>ZAfKOLc&Q8sr_E9TuU`<9}SxI)o$$hlN4ta&TemTv91JAl~1YD)%Rr5_f^4I'
    'fpc-Z1H8*j8ufM=pEU$G_*Ciwv~<W={ArIrsYECzk*N=$86&7p2VMzS%_+}f2s-oKfKh=t4QZuAWCKh&Bgb8SU}YxTm^R@gAmGFkPlDUO4@|BFzMu3&M+an;=C{tc<Az?X?5'
    '2C(47c0tvg+YC?hs6*4NyAd36AtzoG4qT8gAA+X{i&%7-d!^W;3{c|tNL*-4k_+?hHQ-R+|0qDKHCXSb2fce4#l?507GYwC4yAF-b2P_YiYN{jO!=VhXXyN$TslrmS4&Az1O'
    'FKz@F!>}dt)OVTmIQ?E(K0ymijg#jq|1rFXh2{PCpLoY{2y^M6FaTMmu(|&-Vl8##7Jv3uxntW344%6UqhXVXtv8nW2|o*RH-5S7!&iea>X0xh#`+`o%2+8UOd9M=m+u>x6Y'
    'ZpZkDFMH0r1^1`gum_u#sXC1n-wiJJ1}kLwuZhtC8$VQpegVR@SLN<>kVK`nT+)kp!?!_FgnAeFffFe<G1mkwI6jMMnyDlfYs?FIh_zjbOgL^xE+5EoQ1!Au~@Rdk3;>x@Ca'
    '^N3s;<UGF?T<TQG!CXo4PT*CrBEshW=22ZLXW|&UKv<Eyv9`>vP3E!tg#-O~fDKms98oY}r8$KjstM2H~Isoj;Qq*|6qW-o#Wsjs2aYiV^P<o~oL+j<i)p!Yu%0e{VO!VWpa'
    'DQf{BT36IJKWk@L<L}Gbn?n6U~}-rZGdJ?=*Vczz6aLggF^p7T&i{5<S&=xOPyC0A<jJ+;h6a9TGYrGNV>^5>^^K|@Lx)_P4^ZT_?l*oE&@6*(>}saeX8cY2JU@Sh)B@`<Et'
    '93**@D`%wL$76=6?8#lx>c{}y~bQg4N2<HdM1u@bs6y{q>!53BQ@)6+CrgT_GG>xoyG$nG|Jnte`F3%BhZ^)QsL$8q2}X~AP+AYLV}>?|W1f5~qlTaK@5I|wY(Sbd|;J1yvI'
    'U1h?21z?dw^yYG!f=QJk{%S^_!w=6w|7QK<2zX98DGCP3OjaeWl2Wy>kVz*Y=b|OWrooFb;1Sq?nn<b;#UQ;RvTt5PjV9-63bPfEoi{O=HH%2a!nWTEB;rUtzB{UYRzt|j86'
    '|!tPSiakjdpz3-%~o2aMU86F@K{l*;p){kSh?@z*m3u?nhc-tj$sgUNokRstw4n%7bhHE@RpZ){sJ64@0SYgoaUcrC!+QOWiY}w0xhznk_e2RHr=G(2aDciO%EU?g&WO+7Pz'
    '9u0<>VNk1c>ynC$ljyvS*cK**()^BV+rs5eF9!)sS&X$L2HL_fvm$AWg=|>9=+<mS*l^$7#cD+2nn8Mkhk4@jhhH_)B{FBBpF5PQkzfjUu?Bn?HRfTksDq`43%Lr@rTks)?k'
    'TrJU3^S(_1tY&wl)D*jPm1Q(Ydc$vY*F1Mto#NhUoE>`cT<ReYc?YZ##A2L0zM|DqkC<uhjG%U*UVH&vVH}3UVS9QxL4=H;O(aSpP*`a0qik~J>-V!hKou^`1!;AVz<=Q=PL'
    'omZ58D`cUZS0sdcoPC{gAr?Hv}KLhhSTW*B&JbyXn7c~9qb#!hnnJREWL7)aD4X38+E3TwD3&k>0@RQ%4mrL1Z=+_Ah#(dw0VvV9=>;CAvix&88bv5R?R_jvBs!j8wd;5&~<'
    'c31FRbt((v1iy|w<W>Qv)DE~x%y2wCka-<N*zC+94`;cl^GD|g!VyXcXF=>uYJfxMl8-Db4j%%vO_MmF_vLEB$4#T)El8GoJLL9sHse$$q;yw3P(nARbKFXwfh(+JqHk^32e'
    '<rV3D(56f@!zb^r*6<y-(!WG`4FMJi>k0T2*X_J)4fQGI%tef|{7+pZ{q{GJjoJb#&kt^kRxSg3i3nOL6FW;LM4;K)D}5A0<IW1tE_J&RU9*^7gj#BToS(y!*rzVya1h<-Tx'
    'amrt`0sKV$#g-IZCoRj{}ujvR-p@gHkuR;RbWTlVZ-?*@8%%LO>KTu|8NEr+@X+TbTAmo)*-g=Rz)(Tg_pl;^ym-fPUs&?ds$t9qUP99k3Une-rj-{AyH^$p6lwcDRpk6XC='
    '28CJ$DKYG+S6;Ic?i{U7<xQRZKzMXj*?OoAyF$}zH+~zqXM*W@U3Ixl#d?U<#1h3WH7@!(W095BjciH#2ME;(DGJz-Td_+B#~e4nwv991~z_+BH`J^sG2h)6mGLPy}4d9479'
    'aCrDxig_)#dI;nE1Ys6vb6hAK+Dp}1)_SN$5@>(~FdQkbE0Lrykd-lR9BvZ|81zC{<6du#oxQIAIdVC?_RxK<}!-6b+Zf4Y=71Fqw5|7+D@HuXFb^JpdJqbYPgR3*glm5|T4'
    'KIN6py6$}Wutj7qyU|P2@%V>(HdwZ=w5pWOqBMLm4bx=p`SO1AF_t_6WHZ(O{Ucc?qL2^x9Wn>VItS_{BNX&sT-*(c1GnoVZ_vnK4Hm)EM}pcQlV!UfX`xH%?|$?&)XNHFuP'
    'F}^%%PnTf`80W<J7W3fTM|9nNQA%RBgsZ0Q*2PU>=S2u_jHF3l<smoBhP{jQ6BHgwCXY?*}W`L!f>ef_Xok*GaBBf32WCTAi%Wk%LK(89kIUGp&iJcUnAINA1@=cY&+p*@kd'
    'lkJl5KLbEMM7h_{;I$08RTVGU_i(*Uv4rhy>zAo3~gaG#q?m?#8dIcgsvIgcOY`}h$0u}HHH70htUF@B!c{dKe66(MQA4pufUpVDq^dDMYjcpK9HM2j6Bj6thhYHAdFu0ZR;'
    'iTNF=C++gLRPNeVqvM2t^Wj@$GEWYr!uDJxMe2kG<1b<#lVQ{f+HLM98>cEW2oVg8~;{GZ4Argku7g>@#;P(5RZ`54T;Mcj|0ivjqouIO>NCM=Vg-xSX&#+c~mMKcYZ{`$VY'
    'P@yBECCM+t8Hs<-hSaqM4m#C+B7$+bQVHHQ{_>Q^_--~pXb+|-!5YYpe?=FdB@ak_zaIWOkNGtatWnm(GrsNzId&OpVPAwLO9fwIFG+NCIT==sk<#{!Ncc=Iw82`dir?t{yg'
    't<-}->W`~Ql<vQipBc0zBe~R!G1$2E?*P<Ny)&S&Y-|2Xb7WtwlK~t(G-k_*Mcy0ZD5w(gNP0AfIjb*sNLIQ=Bv!MN@k)tIo4iN7EYUxHXN6;s2|nU-`fQmg(d%!(&41pxjq'
    '8wTCZpj`1r#T}v!T3^HJVF3XM573nJ-z#Io8~Y7nJzcTBGth2@zI@-``ql&wyYj!1FKw+@G`d5ItXwD<akdCoc2KkDI5^;jpm%x&2u~B?KotBv8jooDDjIm9P^*F8iy_pHdA'
    'FIK-r!tfA!_m8W6s>DrT%$6d#d9ZR*1%0b~Jj_(8l%-d_%p%5qO2q;;*y2DnAF2XieqJ?z-5IkkO`*F&kSp<(um%S$T4)C!xWdfymXfnlsK0A6lag4dUw1gC6oL!)5K!5|n;'
    'x_dXP#?qhg5Q-F<1n`4EZ7@kpok=>;l=|heRh9msnq|BrjARGt)#0J3B&e$U;<&en!{rGg<iZc&i~g}<Xc9cB{4fRFcAMh)l||iDOFrI30kT&n&EYX#W<2Z$ba)|tBR7m^f?'
    'w+OtLHFt1?dqC3(_wDAJzO%2$+I5XU##4(uo$fl)iyv)OjpB;_Rg>k_TuBq&pPXGDd6pd7db&D~<9XVd_LYr0!Z6<v1o<rk6Ygp_^KJfUR@8Oz4olrQNOM1_v`Z0vl{GC7zF'
    'UiwZZ1)y9NkbgeD&!ZjEkyG+ba`6Oz<{V3?!aRA=v9N3<kY-qbTIHo)-M)`G=u-5C3GDs^u0*<BoJY@ps>3*_m<Z;Z&lJYU-HKv<8(102%y9GA;Jhh5!c{gcsRXtDNc^H~Z+'
    '2@2bYJ6qgmB|)4r12?8B^Xfm(B<OEexWn^U*6-blUy?<34<4%|hJkBcqZ^ZUp{nlL!t#Y*%9hc=z5yKDKP{arX<d9<M7+BU1(p^^DU84QUr5`W{9a?a>ih=6hri7^nq^h1`C'
    'l=br1d?F;}G8%Tuy($&RZ9kma?pt9Zz?MXnHkY$O!sKQ_AugJ~aT#+cs?fYt10f5lR$P!KFbv0VZdFQH6Z!`C^enPJkSF?O`P$cx8Qq)(CP|#v;cFNfdRR?Jem2q2jmMHdlX'
    'Ft#C5z(~M<K%V1W{BOM^@)aHZN-vqNTmhmP7<%l5Odp)jv})4il|^=*vBmQsDe)^0km7YOj@gQI&9%RO&u6Zd2Wy+sX7)=$8sPe=A%+-qNV-3(XEZNq0{e6ye5&hknq)&EZz'
    '9PDZ-iT#=DJ<zY*CgY%kfs3yg*eQri*`?8L!Zx^tX6eM#TLNJg9J2EIMd+}r8a+sW74`=0Ot2_vY#i+O!D9HN;{W-{X3&6N>9gahIyfI%9r@Wx1GAO)rizk#_f%N_|4r7lou'
    'AL%|~YX=c{@qnHb{YNKfUT|cg%HzZ=Ng?)n3*b$4jVeb-f@0&W-@#xLZfJ7nZ+CqLXaq?!t=>krtR5VZ#%~PeM~kxXum6iuHFmB4Ik^Kww0jm?iHxmTB#FFyG$?(X|J{}f+t'
    '+4@=<=myQTW^x$k>io_SYj~uP>&>`ELZVG348z&@eqJ=SA0$QL&NHTCz@P-kOWB?MQD=9`w6wmZeIGb7z^CV0Vj3BU?I`%(|Q19GNO<MvE;88iz&K56EKkPuKkEk{R0$sFs)'
    'Bxs23i9kk(Y9(a^?hM@mS?7)eQHzKK*@&%g??vbUmGQ(o}<;sNpiKsd=L;G`Q-$u*Tw-+}!Lmc=$a$KmMR?A@YW{akr+mc-QSwxk04{|CI%wV&j`FYe8^f&=k4w^fK9Lhf&+'
    ';E_*M%V^A%GZV3Q@nrefuvxnWTwVtF|lGvd+u1|Tq@p|^Z9S!BZ`%a>obkLxhyfNo}R`p!B~&WKx?U=8%y#sbm@nwjB0xhVp9-YjwiuCb1-zG!)NI#^L`UJ2gH_|D4LSjNPg'
    'ey<oW(VM%)zh_1j`$n9BGm)RD5u;Mr(TTMHY$0v&8v*#uOYtkjd}CDf6Z$*r=lRS^=-u2YnyAj%FM%Q5XuDMy&}8G#lU{iG@Kd`X+pWE~3Dff7b}6*r>u9!uVv(mm>J0DGZe'
    'loz#JjH3Ujpe|^RRAAIV-soN1@5|02vKGOmd5DeQR@BAWPv{hXSjw2>h8nF*u;w;mA<^KCon08<OB<~bWodChY=z?XJGhwqTh_xXrE*Ed`XE1?+yrOsj8{1<=-s)9X}Z+K(h'
    'Vm_XHm(!*+HWt8G!tO%z2`pUcO}hQ;;>ooF`y%z>SRyI)QJH<rG$(vfQ469TT8yoJ;mPR!Rt@G$2F)35puD(io5OeCj;Z(Ds}g+j6~#+0seRs)ili;?rBehA$pTt=UuZsxaK'
    'UvxU3eqoo0Su4s8dajg#6kux&)u;71&BrV2H`qMJ6h9<<p<LQ4;ATn41_qPV#ab!&`-Yde-ja)fe3Ncx_yC*@y$L@P@ek}w_<A#;DSK=L3Sb!9uk_45uq*s5}hkV@PSvuS7f'
    '^&V>^|L#J>c#_qu${e}5A{!}yg;yFiXkN6aMbNMkk3OLuPyXi^%&RT8QOKNA~MytazFf{y??%$Jx4`5`jP{d!78k4(pV+p4x{~!1Lne18&&nc)bhwDF!3g*L?AQ1xQOM&@#@'
    '*2e~!qyKXkUt@hJm64Zcx)%a_2i)?k|lGjDYo$f&jZgL9ripCbOQmM6C3;SZL_7==_+)OlWUA;`vRc9wMEW`I>l0A*J@LpigZh6%vRX+8nw85gs*%NqVjk=xzX^U}!ip+WvM'
    'M%*!Yz|*JGcqa+y+=~?X^Fn-2DWq{<n~Y52c|S^<WADw#PPGX@Hbgk^bYn?53;?h0nW+k>%#En2ULc*J1Cvteg&kN9o(h9f!L(M~Sx?k|gi>wb2e+}R5GFo(JZ`vm&XhkKa}'
    '#2X>%4F*UCFSnLB~qucRukXhi`A$-#lG8=-`mF@*;2*(01L{BG3WeTE4-y@z#Bo!*l4<Vk1!m=@WSSl1u@S+~(@c60%;AIq!YSf>bNWY_Cnm6TsSt;|25ZW~AqjM&8>W$9G~'
    'EECjEMPCLc)n7R~5QUXCMtW|?w#iaX@zhEMa*{Z~iOtN0(y?$syMFZjG+~sUL>}F^!m!5*MNpU`5W)qLSMkvjWEe6lo{AaLTy}s`YCN0?t+bQ9x)w1AX<F;Tkj(b~Jky(^#r'
    'McsNxPh{vK|Z#I`|kpt4orH4lT2@vT?P+FN=6h^;vR>!2^BUSZTM(cXOve@R)KOIQIVW@2a88LB%bKupx}L8``U3rL~<bgmwgiuBgBxp9~z0R2dQM%H7N<+g}B0zW*OBPxbP'
    '3E#6fc37l1brj{2q36Lz$1J_2lCAQC5e7Qz22@V!JZ?46UvQ9kZG?piT4v>vFhfKSNTh@Qzd%DdJ<3q2GmSIim0jI5RA|K`{&l}4o^(#%ScojlMmm<6v3S$O53RTKG35URRZ'
    'S%7~}9@X(jT4w*;?OF(mZ*KzKfH%uG*5L+N0Xs7Jt6IT%pxH(O|7fXy0oRs10@&6MMQ6ke<sOx@6^h|O&~--m5GWbYPQC0x4wrOuMQ)bUB6oVY)Ze_7@_uJSVVh@0dJWqyzL'
    'VNy!@j`<o_$pPXrB{23Vr_c_;w_e?ThdjW~6F6$l4yJed-od54gWe%h2_ZIO(frp@dv7)bx?g^r6>ao-Ehjd7vFYp}*^_L#aC=ktqi^u%OT$QmpTtz56tTS;*I<9?EzXCE!3'
    'X;}S7W$PxNs+_9$K{X;&n>ue@>Q@~<wcuT^Gs;K!b7KzGKAdk}kJ|(qEIYr2E`!N5f@9HC?%H@uD)zN+-8R;30AG$qG?ILgu0x{OS9g#PI8|Dn6_(|%#wi4#@SNNB~wh8ix='
    '7>HH8JuTh5Xw#VTIqTa1#a`cGmhok=VYx3Nd{RU1cDy&xSx>=7w}m8(|$7vQ@RHrtw5);E63jVcbm$UO?4V;t-I*z)El<|dr4zaLY;ae85uv{>BZ8zQ~o(;7@0s*t(p6w(C6'
    'QezT@f}&o}%97YK1(V1=LPyccD>#@~b8WjN1jn<r0CiQ*vnR{*yYaebs-#%C?}s<EPBbV*%X(0s{ydEO)>b{-KV%$fNL6AkeSXKg2A#1AFakBQ|_fI)wcPSatM)Y4uR+pZzZ'
    '#)o08MW<(F>(Ft~x;)VOG%5{F42?E`RDAn|;pK)j)Sq6OMYjy~zl0vOdJ>wPuklM2H!DldIi4aWz$+}{F02n_#qtk2hrUC@CBpmJ^UgjRh8Sk`pwz8v8CJfM$M1gxvB**MZL'
    'rsa4%bbx_0TQG+GM?7emGxjUnNpWlJdjmn;3<4>`xGo73R(B(5K^IGsX8e1l)J2OajV@>0pdnUT{8kPN;9s;OuEk*)XlZ{JiqFTPHxWM1$=nfyhN5_fxe7%Jonoy2|K}=PSp'
    'j?4rOafT0Za_Lvq{r9}X5(qSIaVXfeuc@K{Bkx%?<4qkz>HUa%5K-AaN*H=U&{G1x?+%1kDtL16jX$+zr8%`ghU+jGy&=C1Bs6|XAPhbFw^K?K%Cx2z8aK0qBXUPB8&L)T#N'
    'v!F&0gA(ty$W!AS4c*labt?6((WGqx2dk*DC=@38?23^s6RKp?5_3<hrYMp;eFdstVw}gEMPJBb0|qigYd5<jCtK7Kq&O+n6CS?>C9VA529u?R2VpfywRUpvtp(@@?s`;9T}'
    'znPEg|bYmq%h1gL;^+7v{Ns0_-KgMUmL_cdt>D(`V^OYe&@_;47>ntqy)OQ#E%g-FkhRJ15hkHn=edn#W*s1da_lPTsBh5^KTeWH65zj5$2`<DeO+i4QH2033FI5;C|T5Nb8'
    'c-UauzEA!iEFpSz564MorKUgnwO@C*05aJL0$fH^yQ%l#ITR+AV60EQfm$diTo-|QUtj$mUdad=@+-Ws@5)H`j0uv7c{d~7F;>Z`1W;W>VbGA9@Ph4FD9E3XM+`QWrsV0}Nu'
    ');^tJpaecs6-6BFVKM7U6!?nQoFf%H->Onf)`-qUa4$4%NMn7?Wf%x~=Xq^q7?pijaJgC43}3xu}46h4gxC$9{i_u2@Nl9;ewX*^}{pvwgb#;oz)!dZQ{pl}&D}jUg~iJsFk'
    '{;j4^ySn2U1%xsvXAxUaA^F#YkAk>QRoRT5y&0JM49xFF_Atvhw<6ndWQSaB!5aj6%PJB!1lQq_INi;47#p=x>x^(0XvFk3_Iptqw@4*m^znyuq>v!xGMmUj#$=|bo9Etu*5'
    '?Q_F&B@mBKQ1_~du?}XoAmv1S!vwrT^M3l`B5bX3+vHUNQR2mLDQ@4Ck=e=PdvEOaa)uxEHF{CGQJHRpSQ&SU9YTDex8epFFlGH<KyV&4uGfl%1vTIL0GFZ?Msl;w>v6%b+q'
    'DZ0Pn6fD`HJy0+~tfNh!7FZq9Z@;sE3v%Q)CC1~610K%k(m1JNu&f8`4kf*+HDj`e(tx(mT-KBwMSvYo87hYpA2PNAhU$(xRp^o=8!&^qbR5ZtqLkA0vTDSY4iPr8U)2Zo$*'
    'b^DZH?MmeJJcIZUqtJK{GA0X0Za{#Lr@DiNOkOz<XRmG90-H)xBg?a0An1HRa2+L4c!!^c-#VG8)ZkgTBe62SvwIvR!-C={q<+Z~RAaoxrTVn8(LmYBk`Sx<h}8js6dd>@$D'
    'MQ_*ga-1>wZqI2>bBflJ-Yi$KZa5i^>H}=kU9w(Xj#x3{|_cvG8AgIXoQH*C3wympxhN?$$%jWB;8M!OlXT<v(B|_LwxvpG69Qxo(Z{^9SJ+9t2}}NU(WYa^tpa>q{33D0UH'
    '6oc>#yif+fRI%XxY|MADgzNQFM67^9F%l4ss>}8`w95q)v2Pysy6R5RTwZB|6#tgD7b8p*6y<ctr>_%m?(=yy9S_8=#c;$919DJ8cH!4fzQ~Vyb#e8`hY@TICq~`^+F9wE!T'
    '@dLz3>ndn{q%9esLyZzgDL2YdXwl<9ym;+8g8|pu{FF3_jlGyTS*wO4ieK3A*^RxfEZSD1dyrteLg@Wm^O`ygsA{a7T9C~Rt&nA3mGPc@<V~MWkDm7DTdk*(8o|{-LMRaA*B'
    '<#L>i1W=`C2L{lIDr8~gnoNRE6nbpGwWu|Yl?2Lfg%9Ui)h_~n1YMZtR=4)YO|j+9_9>fYNeop^>Sc-UCMz}<8s_FU~9CK)e+b%Mz##BThNo4j&oz$}k&RI_SWv4eVeHQZVl'
    'RE|$)r#xVrg+!~&ihmU_d_$|#OQrbCKYV(Cg3#YV`~7rfud}thZf@%$6!<cG(eM_|W<qb=ErS<ma>}XqK})?8N?X1?YZte(yqH&=%V`m04{bDRqql_L?#YfaT-^7cWt*z-E('
    'PW@nZ1p`k17w>pk5GsYlGR5+?*s3n0CiPGFojv?zo>GBe&w(hnJun*DDKJXb62n>$ppkylJa>8h)y{bb3@L_wDJ!X+TI3k?~ZDk(1(Owu&1}1q35MzIgj~1r1}Q9{#lOivTQ'
    'nOn?GrbKB0+4gyU;3+wc+515~T(dIn`7T|NuYFKAW!T2I8VZy<PoI~Zey*Pn3mdzm_1g>Zt_BzK3m1)I4du^+3{fYzXG4<$a%4#H<jg;Y1r>@fZyyI1x=#`~2%YxbHLL*R8u'
    '9Wv4=JBt%NU3d&F0h}k8_iuPSv(w3-=(2>pGhZ21lq$rK#L@`qv@av-~w@YQEW^~xh9ATs}NnY{JqtFU+>YIRsqvb&Y2eM!vBcTIoNG3<Fo1#_6X5$I~)#MRYTKj4d`q^E)h'
    '8T1p`1-njr2=sk}1`Q%>5^i+5iCMjGCZdqM?0Vs!D(^lD5?r`uxBUl;gEj=^uX4QRT{c!$frnbu&Y!xs(0Kg3^AIY$>lPiFWnD}4)Xfxd5NCK-L_#cx_4Y0wShQpfNf=%x7m'
    '+9Z*LVcN+JLV}2*74=WA6-U$z9b*OHA@MYA&rFE|znjjUlMiyiUk~+yHcc|+0R4ZW0Lc6zZNMAWLc&^>#euG~WDop2`<<Qs#kSL;rXvb<ZQTlH5lKf^N-L9;Y8Z;*{_eqFSz'
    'D(<A|Wxg2P6F;({$4{4)r0%e}{>M0oK|Mv2fM-!2TzQ-c<7%D*ziFNP9t?cN#(ud;(gxhH=+dX{f~fx_S79WcA~qnz_f^cF0JB4&<@K0+l6+n&)T?G&p+9+--SQHSud1NaYy'
    'OxywmrNnx1A!GiN}@Pz*RGO|b8bkA9>ByW^c*4YU^&HKwg>KC)J9Hv8vjbi4!!Z?CPShK}HnFP%FGe?6^FaLvL@`(pQ?fQo?c#%V8tj4EtID#f-nMhurYJW_v;88_pMW#cTq'
    '0H^pIv;~pD83a@YNMWXAw_&1wL=(b@kDP0o#2+py=d1VGTV9r_Ad&D!`I7RoBiXuU7V6Y_%<ZqE8FwzGNgFbyALChecOL*^silOLsR0!eZ_f=j1oQDk-cahAM=|n4iG)ci-c'
    '+|@2i;Z`J^NH{>fwP-Km}ShMt#w;?YkObir03V`+ph819}@j+>t`_Ae~UF<kFLUd!{2)aqB6Es*RwnE2^r8Gp^DXu4X4cv(mX@5ls4UsQ8=S=j1KW=Fz$@yw?(`htw6l9%Uu'
    'i<}R6Zx_8!SefS}c>9s*x`SiQEOdsK^Z|s2L7g|~QGjQViEbWImOOKj>o0H+?Mt9akt0B4_kjbsY3L-%%UTZ!RSUV4!=PZ=jth`Krl7ANM}iLdfiy`W!_xiB|L=wY$Tv|l!8'
    '=S9HdbAbuge5*uel0!>FSPkJvDCOTH9QLaSO1)_U_kT=UxfQ!i4bCQ3O$}=2vvXZ;sxD{c+L@gJp#4wkRa~sjl=z1He+^hRGf>BV9$KCxKGNp5_AWHg=3R6pK@%T#o7yITFT'
    '!e-W1&c#M=t=>~XltohklUh^sd^JWB#jRbL;w38n<SE2R7kkrcte#WeY`0sqLPJ~kvdRCcI0;_#h?$6iwkA{s$V2FJW26-RXl-!5aAysf!KcBR5%MLhyem%36AIk9VnXcq9n'
    'U>B|Y&(I)D8B}?2flvRSGgqpwQ%5QhuQAl_gS|Pd`4eglrDP{kH$#`Tp$IDkAB+UNmaw^ULO(WOqn;QAYeJa^aR9FWTbsiZaZ<wMWF<7U+ii&qIKT$e46RAucUZHQg7RO1x<'
    'F6S^@K_8-Zwei~xzgF9TSYrxba1P?SyZk(wh=O~=N<i^xN34)tzveWc#$6#!Br&cI@KJE%;(Zbss{qUB0Uc_-_e9d&47ISv#w7I)Y8Y`3;wwF5@e{_7(CW9+>K-$<To&ebr!'
    ')X0a>kQVEguW`m*-{y}kIeDsiY``-)sbR<18K>f`A+m6SQ!M3cUmkY$rIg%TEAtyT>Pkf_bxihQ)@?FE8FYS(@TbeH&gATTjxzduTW-YwQAr`vTrXc)p3!nCFF-y$dF^V&7B'
    '-3rNA!U&X(JC-ii|z{qo@eBB^`81`@SC^c|GSZB^F3Z?itx=Bwz2}ONGCyv#3FdytZ<eGjJg7_-3zdxc4Qa1Pq*Tw<%(FUnZi?Iw=<FAJp27@*fT=<y<-BG5K*rUB3gEUP2X'
    ';II^T&z3a~Ihv2QFe(GWita3gpql0?A$k*MTX!+p}87p)Dl2DR6`<W>(M$@9_yoAe7p7MTb7lK-tBM!S7-k;?1(wP{lM@fFUb6HJZB>$9o*Y6T!Lw}5^gLWIDz^$fbfT?xqp'
    'eIEiRcT;YdOiffz4{?Q&;{@P>g3=1u8s%ogSt61VU5XqIb%{GAX-J)i%zI6!ZKdSzM}eH)k%$)5b!>r{5#`77ncofZ-JSW_2&e4s3jK*PnlH@rU1PyqWOC;Nr@<*mW_ZQAl+'
    'lc1k27Ex&x@ZINGO#(UpEhsOSUX_ony&pLIq3#<aY^oU_lmzkwXe4LCVs{QzZ!4^`P+x~m6+os;?VN5e5HE-QdINptS9u=lJD`ExK*tu2Io@%zo@+v)0585nm#IQVxCqW+O&'
    'F9`i?lD+q6VQw%l7z{0iT{5EZdaA|&ByOOpC|YFz`e}+)Air=hkP8|m^fJK3Gnc>V{m;6oFB9yz+1a}4FQ*s4)YKk+9kb#rvQOJvfj1v2_RWg*Y$$`qC3!F-V&9?p>DM`&2Y'
    'A@Ixo8}p_j$Zx=CytJq6jo>M0*Fk#mkU6n*98*%{*VJGt=-Bd)c0pil?QePxUsl!FnNI2zYtJ!kW|DKF{}#c5_*j_gBk4H;cy@=VHI8Wcqxf9^&8vV1LMTqx{Lua(%Bbkr$@'
    '8X_{!9*7`7UC^!7XL!lk{X)$-(yH^$C?ATf{(>0*tjk$Ow`9@9~ew_O1&Xp$H28jOVm%&A%*8I0Ct7!lZnmzLtu=HF&J+3FIf%9M4yWP-NW2?lPaIAQ&^>+%g+`6dZHaHiZk'
    'u^j^b-S~BqU(uU$y0%#&uyyis^)wz6oHS`6QR4Zkw7|vi|F_bHN2rkY)j*~WWX)W-TG2$(=6<y>&gjTIvKwxc&st(Gjx{Lr`A7B@$aYohe36#65%X`zmZA{E(>X9T_f)s-as'
    '0%)0<`7fIItQDwn;cxWVumDZ{@Q1n6lQOwy0^NP5(RpHvp?d%sZHy`gK1I$+uh)-_901E0%)$wBD~y<j4gm;EwOfM$35r6+i%Jq?+a);(wfN`-BripuExr3kD0XE^6MWmWzl'
    'daZFzuU~z*B{W7rG1-`5W+|vq>Mki0h6Kn7?b~M1A+Z1Bzcwj!P63cVc$&SK*JwLB_Ia#UV$EthN?z_x0A$idTUXG(mIz^bJmX15HqJn){^GJ4bzmR7rYWz{8n1OIagejyM^'
    'pXl-68cfowkbh_>PJ3Fy#c~>6xHE&RrJmQ^22J(nuxC`m4M}01Qg>FA#fjb3T2=*_?NckLQG4OsfOw<(P*On<?!kp{~A1eu3ir5S#_(xsh--3R&Fu%ho;Fv!G3m7Wm4&Dgg1'
    '4jTipHBVW4I+aSG%gd@7Kp4}w5j(Hwp8?Pi0RDws6TK#<l4+wEm@!#aO4?=<1Sa_OGqoDj^eOdvCa=wM6E?UvrOFj#wQ!zJZjwyms2Hv`DUH&x_0{(-F4@IHQO7ex|{soW2e'
    '~rG!Zft^DP88#W+I(yYu<5(td5a+N>rf3dKKA+>2<T3$#y9aBY2Yu(r`ei+r`}Ba_Le)_?p|UxxI%?CV=!`+SiJdxfF~9R^9w3Op*kt`;f_57mtRw7-@vK_;q+KO;n9l?Kr3'
    'Pyd7X0#vHGISV|8D;o7`~+N>9{m|73A%)^#aQBy>IB*NkcC6Ju~_@8Y~H3Rz#@mR<sD;Vd}syJAv(DveE=QD}k|(0EpU4VZ`FfXq##Hw*CI!sl;BYPJU+o4HVCP$8DfWTUPs'
    'jBe#;EV*W@!DS{{ht3yquT4hF_0t5M8L45G`6R{*?j-!;?1qJXo+(_&KWv6+9(<SMhG`_?Vw5JjuDB8oZgx;6)*?GTLY`rEjt?Vu90$LR#k8>$;%YduG=Dg_(TVDJ0Jt}V0z'
    'tC3XNN-tiMx~JP=fmGizO@64~kpY>D-9Fn_Aa=7mW(<bWqubDg?KJYqB||KQ{XRxkLa3T=t`tO7kymT@FP?G=5w9<Oq(H6Uv!SG0(cdi7#szq(AkHZXk#kj!9IA<Th}iz`XV'
    'F5{J=e<zR~m-duqQOV!>`EPO08J=?--wpjQX=&Glx+cysFyW@oS=!B}g7)KQ5srT=H&PTpBBE*3k_g&*~6X>u>L^Dta6PP0q8f%+L*%-~*`0=3=DSr)j4s47&<&VCqgghm|n'
    'WE1rrCME}hlvEdpKv-&XWU1{2z?oAK(Tdn)^V6G)tfa%=jZVm%zprJS&m?In!zrtvnsMx`?OuTNzd9Q%4@?g;MD(Q<gm!vtQOkJ?elWjy|t>LN#E16)yot?qP=$oICR;=t2G'
    '0zXM~nKsVPrlzfzX$ma(Y4I6x1F?+f+MlDC@d?&bk++!!fsGMLh7IH%(5uq0bm2A!c;?BLq}E4U`s3|0~ldnBZgePOU5r+Z!2`@z3Y$r!!e9jR{}7vwP?IJt8()!1HlgW6aR'
    'E%?VGnT9#7%Tbc#3Xr(#!}G0X<9_K4_4<CusPdKn15DO_rBy#{KY8dXbMx_&El1~h$<PH8xawm>op69h+m?6%bgx|xN-Txo%J^Oz;qXtRT`eA_Sm!l#0LZy{Abw<^O|gAi3G'
    'sD8k;rCE(?^}oH*Pj(Xr)#+3MEXJZ**@PjSUIi{bNU*gCs$6vF&kesFrgc^102K<-SWIfuss~|8UiqzQX4xnqSq-wPpgC?-Y=~7k?+#BOMu4Cxd`vTQ9cs;ys1X@Cp2&H##j'
    'lr>wdVbBQht6sM$t<r};V3Uu+bfyf{BkCl~ZoC0#IOVYzh8Vj*^<E~|n?E0+jmPPw$TjsCqj9>D4LGrp)B|=o7b}F~bd0+9(*McY@Xzq_}n}Zx@A@SyZ4Zhcb_`K`Oi27|K5'
    'yIVp{9G<dWvvCt#BPOfj?AE<W8l1B|5e|;EO8V_<ifsj0$>n3D%2q=XOI6)a-14`4UezaJ)#Wp0vxk{u9J(Qvnqo*3rHV%3u#%sa{BIRd+;uvZHMcj{t`5a*(=~Uv_3f~owa'
    '|ogaaCH;oJ8scSQBv%n;+Z^b7Xa$AT}HEl@1HLAs)Pi(D)%?Ix(lR%{3Km2-2hFntqZawV3%3hFfDq!{P*wmho(@H3hjYF0RfPpa!z5<#Vx@Sr4j+O>0&S*h<J($6g2*bGPw'
    'P1`(^Op_P@W<bpxsqODWZ=l>!&)T2*s!YdtA5=bdsO0Dp<eqX+g6s(SQfFHR*D?&L8j+vt6CX<{tkwq~_HJ1q#iSFSX2OM1EJoy^>^I;8VJ3zOSD$>U>FjqmpIpfVb<0e_fT'
    'AnZDkm(W&xfWmj6^_GJ#Aijsc)6}b2;M7k}7qO!tuCqmHdb<v5^wjD-i)rcW={6(4jGNgvPbGsZKK;^tXGDuG_CG9&=k<hR{oL8|(gxc_K|z_3Yz=gm2=~fISex%M<()8dWT'
    'f(7EWH)N&vV=PVKbfA&cU--z3c3MMwVZhc#h^%+s$_^hJ>6%XYLrVuUP5+@fXU6AJ)^xlDAr~`FMy0bIT;#67%&Gfe~V=LHy_UA;FzKGQ>qgWq`3bG_sbaPo4KeK_>RvROdO'
    'P}zX+{5r5`8J4Kn@M}j6J>hoaHO^iixyvZ^S82<PQ}bF1ClJtr28{(-oExIF0&(VG5F0%Kyl^76>qCCpX>k@<CHS_#Q`>7?iNC=Mpr;r#5`yUgV8Rk)mOgpruFRBfs@(BX?h'
    't;6+gN?)8h*3Y<T|qno&8BXBs##8by)U%s}m;kpH^!d^$4*f>ih5g>Mww|4RF<QBn4m9%<{6CKy=(Goq@{z~-FhR;D@?)$rNx42fQfSnsY#6zP0yEdneP#O@AMr0J8r6={D)'
    'OwRGFl!#Bbp>jCHV6Z72AMgk;*vVEf(01~g=W0@ZRzU3ulb|~x4bjkI1--v18)2Nm$<GqN(^#$R8Vi8m3_>IV$pk0CJ^9<)1w6Q+8*&Fz6O#r*eT&!(z^IjZgwpcEGcdj*)F'
    'R<jLGKt+PV=9^o0`<Yt{wd4HnkEgfC_d%6g@X4qgfbMwsahFSpsMQK*_{c^@r63*(5e;ol})$A+}R)qDjAY#KA=vp5ZsjGqu+gLc!IjLU<)Wo3|y&DRl%%YCiVRJG2kn1sw+'
    '_^jOhS4&Sw~;JqYd^IrbHAixbt5_AoL@MmW-Ab<*9*iFz!`vH2!{yUoc&*i~i_A#2j;4~BW7zg13X7Pm-KS*-*Wg!}3q<=B2-_a7ZVuVKz8Jd?s`IyF_r1`|^zE=N&(y~b~T'
    'nxSFJhXgyq4rtZ)N{ApJSwO%dbG*vF}$}`Yf?*un<u`DxPV|jQ~Tu2T@%^4v9e*o5$(`FtjtWd08eYS7$DCx*`_Fd8D7}sX5Q^J-QX#Ifh5CF1#X;Q=n3o@uDO)oz?u#zi2_'
    'KF>1#V|Oy{&8k<0@?4t968tFyR}MxaF^@AM>$0O(r3CsZ=3^Vn~gJ?%yBUuUm-`j3-R<6LjSKnv?Xd7Z<h@&QRLi=WHty$i_1g2+VI0I{Ig>`Yn}(#+E)LF%epPi^j(4*vIf'
    'aUxIBWIey2!qb{D)(;<6*x;K$@6|MTQ4k^7zr_Ikcv5m?h%20QLX8GoR88BHoh(t&9;8MZ2n~g-2TThU?*xX}!Z@Xm%Y2qVSn9QtV+;Yujg=HQ-d4D~Qt>c1T4ie3ryNsoc_'
    ';<EC|LKHmd*PTPg8{u#S$mSD2%R(_TLa4DK(&xB1!KnK2EW>?r~z)6a8v=+-VmqATV;ywaZeb++@w9?M)2%0xIL*mJs|FQ|eUUI|+t6O|nX-nrwC~^PuiH))zF?(H$R9!5zb'
    'x<Wji~4y7>i;uS8+1$lpDNp~|u^eNhzAugEr0_?8-k2QN8L7T|uDt&Xx@yFcoT@$<5%O}T#&zLKVP^KsZs+S2Rv<^#K$ZuYahI#W*{~uiT;x|r``O8nBU)D3AqM#TmCOHp+V'
    '=%#@0nmd`;>uWYwD7eomkV4RUeOV_`y{j}Ft1&l#v2Dyb0cl7u>#Vc=7Z%tVTR`E2<r9+zn{@s1;ro1J2C-Y=F!dL){}S}H+{N{Gh6x=&LMlAfFC1LPhdF2+>US4c+r+d@Ze'
    ')t*c&65H>DCI6-|3ozJJh%Y=|czQmJsAG;^7THqe=w0G^m5a~nRhLT+1;!sOVWiCr4~esa4BCyg5mW$?bk%f;B{(r2TfS_IMOPo^me+AEj+-<cP&cEfd_HUuCv?v(Ndw@0**'
    'g~VSQqpmR^Yx|`fmI?i)V3<TzV@LhW6fNrXN`W*DzJ1NWXubbzpgK9|JK7zxl^OnCN3G+4xKQw<d?mCdVl4fWgF?Ax*rIFtf*Oq&0_6#s`i!{Kh;|zM<Rp`dY@)fW$Q&G%YR'
    'Xe?sACW^jeSAMBJ8QE`AO%c+2((OpK1|Vg!b<7A5tkMKJi1?%?iYpagZCDxeG4hg<7Z#IL6LU0*vTmeARd-=E4zZ*mh^PVL^{gUNeUiho|VvWHh9uRi9djBBQT#p}&n5K%vr'
    'zBVgJpGs*1A<(~8mo3Xi_PQn5?8O{{>WZ->bBG)?JD!vTYFf9xQIf3u6%veea6f8ZpbdFU3t?#k_&$CUT0cIm-ykHFt>cmV46tPWR)25h%4+~N7rX^#o)c9~p;}bCGmDdr$n'
    'FT+VV+i)f0KhmLrG#bhgRW4tn|F@p<q01f(G>~LG^-$T=D~6_A0K$qrqt)fYoEl;3{&gm;giMBNk~(e5U|w6b8pM_1xdvXWV=gII!w&OB1m(}F7Ddh)gJJ5e=s*J0<ayUTp&'
    '7|#KK)Mv1`akD`zq9)EMOOnaYluhX0*at)kpVLMnXO%WpP2$>NLW{gPp)L@blFXPG`x{agsvKcV|brS(sqOg0sC4eRysJO+<*)F&dI3CS3vHO_UaukY83M>zCBh|xv(HW*1h'
    '1WnfR(IzjQO(U|iL`0FP1Kz}1%JGV%5IIjmKK3MGd%V2UI<Y|>MIT+JygX6NAv@s3^c)MfZu*Yi@URd(lG>oQyX_r^sKZ}hp^l_0xCfSX5BSX6rAH+(FT;Jum0Q;x&p1Sw1M'
    'ZO)2zPqj_wkIU<atfNR9xlw+4l|jU{w=OM{@RrG5MhSkAAbFO+s-gc^6kNWKH)toaW!Tqehn`(ts^9?~2gaZC|S>O~mcE`AxVZp*H#3UKX2{p*m^$zWy+5w53@YshQI)15NS'
    '$ZW7F}VgcJop&OWSqwlyYZMEU1ic2K_u${&oSV)f9fDN}?=>a;>3Z4?nz{o?*!R5!=max}?#0>>IMoT#fEoY(#be+RQJTp1-6}=Lf4Kfrhm`wxw-)B;&Z6jYySn6eEp#l$3S'
    '+oO;U#`}sSN@?Bm9VpKyI_<)6Qup_47E&yr#3u`%f#ZGqQ?%-PGM**y{&<A$%qiLgeaRs50UZHI^NJy_cV=P%Qp&8PG{uw1DQ#I0*km=Hg(k;vb?I!u^fm1xpjA(9^=Mz6HX'
    'D8tmiKp$#@^+!`H%Qa!5FR{@2J;oFr|RUt#4_V*2wB2YWs72)S7Z0xs%#X4UOQ-cSO73Gqs3@joBE;CdMYT*y#2Cgv0+oJL#7gIoUoRV#vCww2-U;GKekW1l;kQiz;sso}4F'
    'b`3JQ!TXI6F%2TDM*IXE-B9?<aG>@*WVx@@XVFIH4z`LKzF~6O8*F26T+IJd!ZsO2bvOusDyj%EuUaNKqE8huZ)Q+!#2HE`1(S4KK)p~HHq1G_x8Ygqy_UA%{5v}{U1kQ<>L'
    'nyZp=gehLo3zl2k^F$v;M4u*eEoB-wbK7zM|^?@##cA5>1^1{8>zoD8EQ%T_i>kir8wDvFx;j+VqjG0fLe7R3A^4M~IhBv4sPr3XS;t8*!XXCwfqvo^5dU8g}fD!nN{zs5&1'
    '$&!vc*sMtF^$dgKEDj3a(;`+A9v1Y|Omdkle@@P|aVaS-Wq~h-m8*Dajv~YVd7VG3XP?+Pv8SUmWuDieMkeT_HIt8!M2f<_1kk_eSm%QLD*o2l_-~qV<&h;2Q;2OP<wzXg#V'
    'L@_QEMS<4=1G(8Jr%NQqA7swCtwv&ps9U5?X}F|4)|a|RwL_@nPg-qm97zKu}~H2m+$1&lj&5;<eY*5ud(LM7Vj`Ocg$E6aMJW%R0Zp+)Wl1lrqH{>9}r9Q&i^}e=WuWU1UK'
    'lELj=lVC(h6c*b~4YMw!k|b>}OA8)cYJq`sw=_KTbHQ(jF3NNW=<_*nR~af7wh=Kc~WITFn{B+Kv^TBIm8FrwIo0l;ImW(EqQg?QLtYW75hJGW}GVhY{PT4QyH{g4|nQ;}@g'
    '%k-8IZ!go*!7%p5;BxUX8}@W8m<|WyaRSpO?)C2~i1Q1=l?{7|vr}#E)E#{sTzLdCBjLNKDyU5fGu$n#PeEFe=Vt}qfpS=vMr=*bc4B1&D)$laFD8gX$rTo^O9uSMs^jp-L<'
    'Qdq^_31I{P93~KKY&lOc*V{73&%gY=DGl6$@9C<n+j*bUyUf4X(}RAsHiN5JxxcTvn6H%0mSOyLc?)YEE-y<L8<-J5%V?E%(B@?}O(nmnD>k*}7(2WhcbHqq13-t8aHdirIR'
    '(GC0Q$1roS7uykeVXnpo^p*@6Dz=vcn*6%i%CmUX1OZ6aBiWgSHyL`tdw)JHmwOt{OkMuv~6p=qEO$Rm<3|g{oV`!O}k9Gjv&NV$GbZpNIj_pQgJ%edzF^|4|*b?eg@=>2iB'
    '|{#9@4ohYhZ=`w7+2aLFLUl9JcuNz!SCVM)}jwvD8Yv6H2XKq$UE+CetkVFQEJ#d_ulNo>{Wb8dZrS)O~z@(*4x7CgGm)dy{8^0TdbpihVGj=eGA~8{YF3~*v#$U?!6<JQ;R'
    'ao^)>A;5^{(D<dC14Um2n?S!U;hoxekIJ0=P-Lifift60tkVt_*Q3Qn7O*sIGG$ZW?Nh;|Htv?X;y?e89jx#;F~e@G2o9&w>Bim;Y_f%b}6dy(r(KPe@K>vKFHHYb|T6rpqA'
    'XA|0bZ725IgY*s_8PNd@8N+?h#~NS7>SjNS0}WMTG{@On^nsFKkt97y!s6WXbMSN_4am9i2Dlx-V<KB%+^-?Tme^D|RwTjIttcQ(9m@^cyb~?;8G-kBt(7+XPA-%xCITrdL%'
    'oQcc(S~z^H69EAcbz#4<^G{hoLnHM7j}!-GMrEnMX*&+I6hC#&B1_^$eUoP7qI49X+Bwq0iw@E}%6eYhf0>!K`Q=Y3U-TcJ72pkQjvN>7j|WVK)l(Kb$9(#0cb0&gzG&G??^'
    '{WsYD}I8s~G6gVi2hfXc_a}NulST~WnC&hF0x;LZuUIE5q+ocLNgb_CO8EF(j#iFf=gL$J)iy{*G#q1@V6|x0%uM`)RV@l|qdrFO0bC}Nuf7cC|fp1)`CeMVtsN)w%-u7|HF'
    '=UfC;id!S>li3Nm<+(Y6rOB-2it=Z42x9oB^C#}jvDV0<Q#owDd@Z&@VE|XfR+RH%n^TA6sp!1!}SF;Y)2g~3^QHt|J$jZ9jJG%kqbxEZWKfICaj-dm*}?0L^d3ma~BtUcy<'
    '??Dex)y%b8}=B|I-t+6)%lpqKn8tDL7r#a!fW{o2pX_q~VUz9m=AMrvRgvuFNE_|+^KTV6j;<b5;({rmf=_d1#DP3wf^ag9<1Suu4qd<_juK8?Jh3BE6lmQ^1P$(6mF_V*x4'
    'aP*qCJl38$l6BwRJM#BC7YUoj5Gzjkd;eiqotJV$YC%%^Ufx0n*<CPK87>E6MZK-3Dl&6w6;4ItHNY_Or5c+0-d7!`W8ed#$4bSfDlhQj;9{m1cbg-e>U~cP4>Z^`O)qQOWD'
    'K(|t{*$egfaeYaB_FA)2O2F|HMl?i~HSE`H`0x|Ipz+|643|GRx0=gz&O`FsPl0Zs0_)ii@?f7A`B+CK6deuM_ORZrY}6C>7R?D!Xw%f@>}F3XzN;(gjsWy3_xH^O2Q8dCgz'
    'mHb!I_qJPWt|CyInsfU+jfVFzSLJUFDnZ?P-0k)8JvJ4#L1UDFqK|M1HXgxMk)SzXVGaNtBos@6~LE{u0l#fBI%>Q*%+X>8TgOdj;+m=bmx|Q=n*IgqBQJWTkIB;)i<-Z;(p'
    'Nh__KDM{Qt}s7t7of~OsqfBzJgsaI^Iu6|V=NWuH&OX=W^dekS%!Eee1yzRsO@{q=>qsfcsoisTWw-p()#C*oO_EQpPrU6j0kS*6S!VO7dGt8Ix4MCcSD@ea2a<rIp7|Hp4|'
    '`M#%_)BtG1(m__KBOaZo6p;8&nnPs|_H>%q=Z&)~@S2jHysAU9`Pnj*se0-}JYbcly;>Z<|jyR7dfasA7D!@+Y>QEltP0iyD>4^KK~A$@%kNl(RxUGims>)L08BY+N@pvy?_'
    'd2hXDLz?SMDo_Tu%i{tys>SSe+&^NqJ&}+ew=#*bbwwC)u?Wwp0>dwWw=(Zp3XcQA;$SLyJE6XKQZ6wnJ{HLhY$|Rfcmx3$X?^8DLp;+UChg%hH7QPsmGNrQEF!dl$|}N%%}'
    'EvZn8k$oDY}v9|B<O!$L#R0@)6%mzh4e8@b7rD6k0@++YqIkVq!<z(jTT0gj4`G7T}=;LV#u#bm_QVv<9_T7($2xJOTJjKy16J6h~>)Ed+B!$wCfB6XfPSiC&$asABYN)NAM'
    '}(Ds;B%`J~G*jg(uHd~_@)Z~emZ|eN{hTPVZ!p6g<8v`l4aN5|cEbiRH9=iNoY*A1j`CpFI3{d)~kp3EnRdbUt0YJSt>|E5)v|IBT7EWZv)$@@aeq2k(XiqE2XD~y9<}E*(u'
    'ZrPocD#qop?F|5CPHZVwnEiUCeW%Wo4egSCD3Rm0~aBuVjQ*`{3PHg!UMfVT-zHlO#Q<cH7cvOtwRN7tTmf&d^yUNE`@Ve((QdY4Cc2w@W`0&nK0=RHX5R45EjJOM{i0>Y4&'
    'zG-($+i{4ygwWrQjYV-h!)viMNamNF9*OzBKq$?~q>1QKkc(K`wxBc0KYE6cn^39jXZjYo%Tvo8(Rdr)n$0LoS_CV)7bJqigZhr}S5xbS+NSC}FV3IZ`u;tgD=i1>oo+D{m&'
    '*=~LVGhm(~!j-?L*%d36^+)@??p+K4vp{QG2K+DXu*&?iZfvXba}z6~5X(OPXXJ$q*=$)a#(0gCIr}W6GqZle!LV?_#XDcb4Xd*g!ZFKRpUMSSKe$x(alqZw6{b{oCF9p^5x'
    'M&gXn-KZ8CDR<N5vPRBZ{&y>QHO()pM%vtlCuf@h3ZltRZ@U`9lwe+c~j~2*sa(=B*@N4B7AM_LJeGR+BQS+7bz3abOIgYn%=t0cdPg-e{<6C{W05-dp2)2kL7rCweJ1Wiv8'
    'GkcEF)NhM8J2gMeHMcVL6Auw=$tPkCL#4F$`)oOvhw<BXZK$E!ggv)o%mlZQvnjasnx8W*5)N8hj0VGBlbRQX8G^_+;$d9TH;`5U<FEywQLLVM{84%$mPGjAy_eZRR)+ir(U'
    'pvRM6PnyS_c`3T7VQ5JWknB(QXxh{ayZLM@jeeflF5hHMHnvS4bfrH>_g!aG#NL{Wk){dM7d@NT48KR#OFK~KaaG!E@<Pz^c4WJ4?Q2c6!rvKlCoU};g5~trVJ7g8)n%-Zxy'
    'H-q(z`gYS3sEqAzk#Z*~>2`1ZjW@_pEcA1j%ErTV}<r`$)H`Ysui^W_<@+9ZSjm!_(_N5CI1nH5V3X?1{by*8z24dGIF<@`j8_Za3VZ8l6H&!EOQ$HOWM_GTfwFpTw(eAQe5'
    ';t!n)He<HL*5~)~)*n0Tsgo>V;wet=lq0#?JugT(y_HC~>B+_VlTVA+8XaSg=E-X8W{PVkPf~-&<x3uk1@x=H^>$w1E-aIxMQy9XAv;4VLGnJ?ekJW|)P|8m!X8RhWLh()Y`'
    'kd3vy_R%rCnf}yN@dmS|^qlubts})@TT{_&KTzF+RYkjYs;Z#bYLBXgRqXWY*5aS66WwnJ$FJ|4B@uU1o?Hk08+D4U5(}Bq1O%ND=#~J$^I3$3Prx{!D$O8xK9h?>_pj>29o'
    '30a4z-EkBov<*s@WD}-`76?J?#og+|!Zf?<q!3mVD4|Jx)Y10(wVg!ECTB&N{oGfEd_)|qU#MT=<meisTGCg3*9xZ=?<qyBe90KY(wOhS)0}m&`q+H<G0V#m(xv1gCK6X8o6'
    'xWm)e(x$Tk#P4qo%B4KvOOjKIBCvT=`HC)ms^zgEu~JzfXz>*F7_Sv>>$0z0GqWbM_}#87eD1j2_;#u(;6%~Q0Q^eYmQWdZ#ZUfXFy0#a|3tVpLUCpgg)+`dOue_iU;QhXo2'
    'B6Qh#9%kWwF{2Pg}hhwUskr&&mrC09&|9}++rd;e3BgHs;lX7yR1y*k<Z=gI;qwI8gLV{PLPY)|433n)}6JK7)b%}3I4Fr(I}iIP$}JUnLoZVCM39_XP3!Wr(2F$K<AGK^>v'
    'E-1f9M)*$!NC4E33yAMXtH_;ip3T0X&>Q=CG7rK%7TIicj<K@X)y-!1(^&F#%?Q7nZa5mPAb4%Fxw$;_GI<aTtzUQ)W#lmacYjE4{3q~bM9ufCu^1Q)i7gF77@%fL3r+;mCk'
    'D~|TW(gm!2!rN?tsb2eqt3JI5P5`qkd5Ydk5!%l`oY6C-*d$11W2v)TKjMXi{^Ju`3dAbRC{{#-rXCDBHlij+IroV12Q)-rROokB_e*nJ0Uwi)HU$!*&&fPV7_0(U2PKDb)0'
    '~REz%lNILJFF#)3Rk)Tw5FVQ_!I0M@YF2!4DY$-vOloSe2*SMXg32lWykIpEj?(!fFFdt}M+NXsX@j4!o5UV>z9WVGJlUZ`^e_p>v_`B(%RGYrWj<(%=VR>HBQC`6ov)A?34'
    'Lavmb47Sijh>$=gPaY0uRhq5!ctyAt$*jhNK{@$)>mp}y{vpgFUi8p7(it4<stg&92J)^by6`m`#X7#&xK>^Bs#VG-JtJDSe8|xk*;x~kOb%#i5RPP$9BKgT`3t>%9P(QFy%'
    'Xz&DToo-`_);shx;(Yjr*@&lM9hDX44)=wU#hLX1^DP805M$S;o*x+@U0GIIn&2`gz`fWF#tsM0vd{O!tYR){zou>o9`FrpJ!^FH+cR2S>S;&q*Jf%q$N#6{vEGC>*ggzb`m'
    '4nPHqEHy6j%h!9~bK+_?T2#!avIzhpbAjk@jEy|Y$fB^7&hz3>QoMfAxGFYp+F)r&_8jatk>P_`r%?!~Ee<#t{y?&(6-5&%t_E|E$hk`B{-C!{xbS}L3za47`TNsj^(0w$V}'
    'uS)NP9RL5#Z97Gh{WCReYY`sCWi1ZQp~UgCTvRe-H6?c@Xmp0Zi1_tGt!o(px9P8k9`X7V>v%;Re&GL0yZgcqQWjG`k87{c)onVnAMEE-3KW9PyR@d+~W$qy}8ud}%S_@+yE'
    'dSbJ>_AIm7bEv7EV0d@0ox+z4pgR!%Jam6|zL&!3t&sZZoK1^*#+pc`c?@@@voe0CgF|+IbMDb}D57VbhPl2X@pUk1iW+t>OXsNIVk?DH$i;~UC;YDb~bP2thj}R6E>gBy7P'
    'GS636fgYfGQV?HEPyePLXiw7)QPUlUZF!6_D|0$vuf>?;g5+g9Zc@6peOemQ36QsKobn9FbJV{QF8y8Vu_7`bJ8YqN{W(rS@HE1|B1?6K_}sA9?|0M{q)qbA{l&yRAzh~r~q'
    '4ltn{aD5@Qupf#P$KI(>K3bV5ok5&^@m!B%_6uGV7p+%+qHw@%I>?1^fCX#432KAfaF9)`W7?R)sx@vYT=N?pTpfZB_+>O!*JKRX|EFnY6Rcg3aPzBAHQ95;@0Z2Jww1}`Aj'
    'Y3H`wQvEiDgtex`y2hF$P}&0Ei~@!_!4^Bw!?y#^NwGPyH2JsV@VBYY(lHE+ADZ%;#xNz#1qu%nRfY;?z&@fPpPz`mac1db`IL^vcJaYtz7O(u663`9t($j%YSs(r7Bi9Zw<'
    '-03qdp{pi<)}lfPx>Is~D|TC|As#`g(loYICKh)ked1!rEx^Djo)eVC%6)ScgRQ!r(8bnz;Huwt#g&Oi2kGKT=?Xj#Lv!sDd7kgP8p9Me7b?Gx9<xWxaywi^`sz<>)!}j}$h'
    '_ie6|#c_HA)zd>)>oIiq~<P4H`N1PS5W*A@Q(vdzN=tYjNo<i|1M!@B)Um`$Vaf#BfX}QZbVLXYIM;PVcm0E_2O}l>Etk(dF7-JUd;6j$pI#b!Ak{zj=B~qZIlV0u@eq}B)9'
    '@ZUPVo8N#wZwovi0tU>l_TQv1*8PAK@E9~RS_*SKp~oX=|{IMz5OyT<@QY+hJ6CGiR-Yi0d?vqKg?4I-)fQ;U4CeiBkKL{X(qA3@jRQ%H!e7Z+bvikdT<gP1}sCrb20<N2|G'
    'miKS{%Z+`?p*D)5L@ex}(Y5JG76muDCmnOK*2I7p^n773TLi8DrKpG*d-J~!JMz66kHI3vuZ)VBq|Nr)Pkii14*ov;7rQhFY(atc1SNM7<*e-k?z_6*gRVk-({TY<<~xRQTo'
    'sSlNQn)H6#=}a;Sa{Xe?Jx;`Wwxs>|<@L4;h<zh%RJ^?(#8m(O3h4RE@6i^8NMUj!r5}csP<RCN^k&k#mQer$H$QAoMJ#+b(m_+x1>t3N%|>E_`H90Y+8YWCA#x`R%ST7-h&'
    '!gG+OAO_g-ep~G3Dhf>0lI28o*Ze5rEJy?Q)$_^opFnBjJ54{56bdSC`#NAqEa&j#m#&9va=Qb+2`<M!MTFQ}Nd-m*pBGHHolBR+@*Y_zw_)LNjVXpNdeeY9>W#Y%u}~!3E!'
    'EZFs$`FMXF0uWxU<3#&w=EcCm1m8IO#QjgIai<=QUjP_DOuP$tm8&XV$8t0MS;Nsb1(D0UWmzj33{PVcgGr5#e!CQt+R`RyVn!viBRV9UGaq1tOpwi!Gf+7#>1O)Qu`_7k#w'
    'JpNfjvUN$-DHiBT{<oW0}79zPFg*FS$u(t(9at4zkNl~Q0J@HLgQv-Af@d85`ONU9&Tr@PVc_&&=L;fUx7%+0bW3ig`=5`5$OlXlZ6{?HRP_XFAQJ-k-1`aEvB8GL&MpzVif'
    'L%3bo&N0XSC$tYy@^+-3V-0`WU054vR18Ic*$jo%3uB|FTb)8Rh+?J_Bin~2F4)21gzd|Wp`3<iqJC~&zruD6Wvp)KN)uZa*=a0rR&1CV8>CnM$r>V?mil?zi2Dy>O6bspH-'
    '#=w37=NPDw=^9HtquS*2S?w3GGaH6&1(3*#y#FI={4BmEj&mvTk04CjOA_Jiuk-}amFhFd`ZXoCe#MW}glDKqnCZLtOykD@VTH1T$Q+)Tur`1?*H1pVvgYK+>JAZzsG^6Fsz'
    '&O0mE$@|3Kw!Er5!)yK%l*A!pf#<;_+6)R2c4skj7=?`jT#y2bV;SguM2T-`opRCuCH^2{drf_Fp+IAA))MFkAx?qW|P{E0j=hCtd{{$+p+(x>Cz9s}7{1YDx=85||?hXXl)'
    '?q&mocFp76kPTD?(3V2}a^FFOFe}Ai!1utD?Yy<vouKtnbSHgmwRmWEz9`mUy?4>~ixrYd|wnk+%H_76jd>gm~bdteSy9<R_9US3-Ng-mI1R$)G)9gVep|E84iI`I7gBeG<Z'
    '#cjpS7FeX_yytSU-Ctim))uEJhuy+Q=qa^9(<;6>Ll>$<!~lkA%tc#&`lB=9j_i7D$N%=Sl@%yH|tcMMQ#rtD!z(Ha+UT!01&a32Jhp>I3iOIC_aHgWuTZ{&W9h5jPctd5b8'
    'Y4?bra7L)xHno2rgFvB5)x)LvwuQP#D3l)_A%^Gk*jo$XKrzv6kQ++z(CJq-&c7Zsj*qdtY&yz!?7deKV(I*n|6H0d|M9j~)}&^{z?FG);iVdn(K{sbJlL2ljD2W?lJ0%s<Y'
    '@I&%?N3)PKviefy*e3|DZpIL<UL9(PYT-<2CitujN6w-rGrMC*b1$CgE+V&7+;=<fqYpPdb<t%XuY=J53wseSl~(HJjTshEWYXhBmfritTEsmp2WzxeONPrsyN3{d(mZxvJo'
    'N#qIL}x=7E~_2`N)`Fi>`h>6p>!KRPc*L_?I-Y(9D;?2e-%@CXu+R;L1jxLyGM@pOA<{abn<fo8m07@fJQh=RZ^s&@9r!@;rDa0NIM#r;*rA*QJ|>Yt?Z)@A<D69{jNuB}M@'
    'Tdvkp{h0BA1e0N(EzL^`%981x?x_hk?<BPJ=`|zs%;Vq;R{01F)uAM3{T&+CWn>fU`jfI?}YfC>E=7H%{ir+{~)1`nAGCQ_1RMTJv-<;d?vIfp{s5<&;uM@3eNF1&J1)6DdU'
    '<udHb@Y)~Bx<p8Ua+>y4mkGpx!IX~JoWjfrk!do*92BEi0!0Q>-AdUz1dS9h`Dzm{Jy8EKQFM>h|dOxmgnGosqbAzQPhsmZ#xBsjl6rjMti&_P3iv*qwHt6Blw(}4T#4g!MH'
    '_K<vBSoHNr9Vw?QZlDSLe7nfZJ*;lu<DDZ)?0C`3IME@SRG8vN?USGM#CqsgWXXQ0Vj^6T_RJ3h&rWyEC5oBvV~Fajm*!nDDN>VXCB5ukf)0<7x2J7;XPICQsL9esy_!rN1u'
    'AF%auEmV@ENCvTdq6G->04HXmcbZGFy@jGWZi1O$k_S@mTy=X0N-`&qq=RjAlmQKA!a$<5t1g}(ReL+&)*i>D^-U#<MAp0i3}>hA8yNy;^VR4Ijeex$=Zg6lzO!NQieNm`i5'
    'dN8k|0JsFhoSeMHCivStP=a|77UIT)*-G|C1hjfe<{c;3-knSyWi_aeKb6z9yG&bWcLZ-)7l1us$%-wn8+R5%R+vpGeTF&+I_9vT_*#$ewzrUv&HeGiZ6|nOZoTdbO>qya6r'
    'Ka3&k;&+Vo7`;Zcl)(j&71(VcEsaSJ0{0*Ij>+rrO6`*|GA&4n(f~sL3#FFXb!271qN1|pIEeqc+cC&{M8olc>pWSO(G@KXd+%a7W$OI_JAJkGUQA<A{Kz8lq*`BxcUv=9MR'
    '}lvjIQteg|D7)%7rAAHYNkjAc{?Imv%LeUUc&*qsR2&%bYP>OdsUwPF?E=#T39HxQ0)<=81Ay2Eou47IBmUyJf-w?k!oS~Ud^FsJA5YdfT5q0OQRL~SJGF&(01=CvZZAkAHE'
    '7Z@xS`Xi`4AEC_v4_79d}=l0$0=sPhz;R<#F1b~ABGTQ^YIXixeNg{x5AH4tz#Xh((UL^f9%=#{H{{jRGidDao_w77<~aKk@)%TFKW6}{ZIy5-JJy^5xhs3u0BvMBAfjBOJ0'
    'Y8Rs==N89|7=Me5MTW!T+x>mgL0@0;*^5H&hE=t19P=8C4r4@*8wW-+yL5ZW4vDG*l+|2ozBSiGuL2Xkv+WbgqwxYM>e%IUlWD*VOuw@^*u-!<P@T&rLoqAAi~cc)l88iUV5'
    'c=DBD)gQZZVwTyB@SF^>6Pn?6k-&{OzFy%Wh4Txti}=sv&U%8BiOMmLf3irmR>trg}1D5bPwv#1;ZDx=Ux|$E|q9q&<QwwBCM%ZCQQDpMf+1m~$26w=ZE<;nyo+xrY=m8()H'
    '6q&dD`Afws3W-NUqDQ&18<#v(+0`}q$X-812&Vi&CvmOr16R0Xt6BWs{yFbm&>4SB@cz8EbCxuk)`29?jZqh&Y<uTN5I*^BOCSoFFCC&T8zaGN$TVOQOi4aZ|J0&g%)sSq*#'
    'D{dr91X}I5F%bF1mA(SofzQ`T|9ypZhKV>f%&V8@@WXpK&R*2OF{=44s?n!oCRY!h>L&)H&ZE@4JSZh@dNr86lP+FHJGzlh(_f*Q;XC%?*KmE<OlE;f6sLP&#p`lb+VzY7ag'
    'O%A3fvBwqgSyv|-Qh(T?XwC9|nL_Il<Qdij(a+FiM>=~$|#NEk(k_n*i`5ig><);Wx|d#w65_LM7VaH{vU#ZnpKA}{H{0qlw))#H1m^jMXqOpCVJTK}*5b>;V)Bq#Sxog(Tp'
    'pz%IGP<q8j8e`4g|K%g_ARNzOvDU*4aq825>a3h6uiXYIoU>H7>AWH-_!>j^kO5N5nEDsonxngu{A6Xsf&EP!Ut4BKA-j-=d(9FWH$!c4FzXhqIP_<V7oL9{JQvLd(tFSIQF'
    'PueXSAX$!@DPBI}PO8Ptb~9zK)V1Z}T>3`K|4xsZr`5)iYHiG~(*@fPAzKt=kL4H*HQ774Pb3^DI)KlZZ{3*n@_GWj%bT!}bk|V1Av?FpV7dBwet8*T(q1uX#NtxRia))JNB'
    '3yfrD=WT<d}Y`q&&qxI54y$enY)yip)b=Ucsi${T}|GJ@w)aQY&9f%v%m(QUG#T5;E<7ZO`azy4J_w!SESWIt4z<YRl9?eNJR9gJoO|1cI*QH)l{IuM>rSKa(^CgqQd_uG$R'
    'lG8Mpa(%HoBL<wUy-fYe*bp|y99EQsGY2nTP!<VD=q)oqkS!iGQ3RRVRl)IOJIoNHD7_j4<>Dm)Y2s|i{kQ&)eWD>P2@rYx42%`J3?RqPJlT4!oik{wtRP}x)v7Lakg9)a7W'
    '{dhP+e$<Xr-9K0+P3M9&yUhjj*G_VRWx=g`g}W{n~~)o7d8x8d~KhBiuF(QjQWaB(iw<c>%U8#Si@JEhVHl{_i7sa(MG;Glt7)J)jja6T9g5gG(-dMr)0WuJHAa;oE}BbwkH'
    '0IP}6j|J!_>{kGbZRaR-V)~j?e!g@4e)RE|EBMKSS_hZyl0Y^xsUp!K6}D|)KIP|y2EmdMrMM2aEe`qq$o`mK*c&$<m?2`?Q`qH^IssjiyBQfT3ytz%Z(!m^SM-0CYm2sSAM'
    '4Wg3*-mYTo`j2vXP?kr$)`-zioEL`%wB7Skdw_cOlkt-x~0a2HPg!vmq9+Vh0^VoEi|>c5-=UbIvQNAz3=MWbS}xMwiL7DkikDR^!)Ac)4=9>CaN=scuOX<-690m%B+(#V9T'
    'l>0SR1HOI>Cy6j|b-z<;Zff1EUG;>ObWd`JarEG7nE!b^gPmB`<3U5`gsId7ALIeNSoQdg6FjOgsJcbgtsTa`8=SP|lqLxKTe|IRxLiV_shoA3)foxwV-pnT&)|s}FSd~oX+'
    'y|lV-?9iu)G;e${9YosagU0F>4NyEK&ZiL9&k$3SF_murY4!itDQU>>}M>QlU`%2rCNiiV1jdN`iF9imke$n)<WeVq&?<7CI2>#fCd?=X)Jl@VYGhjtYlU>Jvps<ySvkMa_-'
    '$`Wzh5991hd8G118gE&&n$Rbu|%->oR9K(!%OV0ztCyS)2TDQGM0SFvok;{i1hD|G1_A$J*FN1<paM-rRrup?Z50`>SK^f~m2X5!GJJU+lqIH|=sz`eXuP~UW6$L&FpNzo2P'
    '*F6w&=lj42prA7x(A5*wxJz|8JL^XgD@#pa;J1xM8HsTN{`2m8N8`0LIQ5;12Brzb4<v8k3<caN!?9V(-_13Yp~cV@HD1{w^4$0tB7lsvhF*(})~|S>q&Wi?kL>kDc}-<zrM'
    '(eS?q8x&FrCti>knZ01O<EsA9^5sOuWjFU_J-1Dr<Ho^3QK(c*`)T&!+m*+-7O+Z1EWKV_S9yVDK{^=-Z%V5~`Ds9-RQ4va@&Gr0%a)oT69m1<CYrnlA{%E-ZxXLiA{x`@%m'
    '>d&xQ}1Xq2nzc?<ua?b-bR83f6Yz4c~q^lpo{oR&?%H*u$YyYDw&iYa7$ThJGsg`>-#0&)kT3yc=8DuDJ?q;Jed10!Ea&E^jQ>!6ivt%!w<yjNpAE;FzWUa!hI$?vZoFt#%&'
    'ItS-s@-ZSyjuKdY=cgNs(v>41Eporxa=-02Y<SzcG^5a{j~!zS*IVn1bR!?3VSH%r*U02Sw$LCVQb&Of#Y*(*TVuzqgYy_HGlVAu<?~LW*f+RN{daSJy7)?cg^AX(6Ng$ga_'
    'vw?s6XzAvbrMH4*c5!#T4{iq6sS4P)>34H7_>jv#*06nzoF*7B~!Ht%P#Gzm(%qhw9}N4r)Hu$8#L?$6+3{s&eLAJRU-HybVzSuc&!fJ~b>fiU&qGx$8?mrpfpP%_q?>hMpE'
    '!=k1xGV2_;7|1m$p<1RnT1uO$(iX-gHAL2QljB%xh{0W#>Lhf*WAAsRL9kY<l`<?_VouU3`kJ>Pc;LU#Pn6yYGlv4r#J>`JWfOh%z;4rMHNxs9^sPwkEXh<pgu`(_vnIzQ`D'
    'Y+VPq)+^X_RQU>@29uYUjbUld666qW0OgghdV-!i59;^l+%P;`}%OspBTUD{fNSB|77H_t?OJH6d?>Ugd^WrO!Y^1P#^)af>K+Ngi01AktlRae`bzQhc8vC&<vw%-VPb%IiY'
    'Y(qW=Ehb5}ob42|L_in@{44M;EL}-ru*deAx+EO!Vf91kO9rh3mE76G3HJZz&seo~|sPDrA^M2$+(CU#VRd5+fOiDm3aw4v5!nnBRkR>uqLnXA;egV&!z~)}Q*U&n#s*$$s1'
    'erM6flK9gahyYy#N-Bp4qN&;iwz{bok$+ssF@e32m=!OSN}Jqzk^a$4*fSX`kyvSB!e?QJK=GRLfrv*V2S~H<HxV9Sn>U_B%_{c^9M(OSj@6>JF1T325S3?`g`>Ew9;iT>$g'
    'n*kkIn?QJ<W1d7|k5d_4$mk;Z}tDj(#c2%>bWle9o(-6@uhz6V3o)7bJAOlwpTSVg3X^aq+OSlzs=y~7DPScdl);Rb`f2tKyCsmg|=EP#W6lQ)bVKcR)OY6^)vfV@px;&uO|'
    'R^IefNfUl>5WjT^{V8%&gBST8d_0D)H6DLUpGha8l42%XICZ@9+EyWOGxwy_th{JV_br{tgCJ5VA?wYO2C4gQwOxijv?+sOU^;et%`Vyj;FBHV>h1ch^b?ISfYDB8&s)L`0~'
    'okcz5&jZf>&A0k4C|I3)hhE*XMUi7GNw{orX?E8f@rGr(M--L>q?q4v_xHdt}P4Cu(X%xm<8NRx#Dc2ql<tutw2pw3;3SBjy<`^;oXZaCV4M?{!TiL@TD}3G;|+20Qa0Bg0('
    '>lZtlf@+-wG>*}|_4L8W3$Eka)IQDI-e0eD~z!M_+giVT^)j8ch7!o&nI@1Yw%KFE0?noc^zg#qOu~w8qGq|$-Gz{00D1~T$Q#GMXG6%9dJzxzsggP=n>fFyM&5I-@y~}sQj'
    'DKv$uM#E?;ZX$@G^#}XqWM03y9>T{PkRmrOT@K3wzE|YO!x|5hOh)ErdUF_!yRe!n39UF$y#LO8QuelE4>|YcZBLU`;P}ITb-!1YcAi|Bii8rXqyCWgA;+yrR1Vg(}N?a3M?'
    'n|*FJx_cJVSxw3n<o`76*H-TSPoEe$?p{XTm9AxBp-3GS;J{(_)D07@p>TUPl^=nJ~lK2NL)M(7Th`&R;XX`wg&i^$Z5Q^CipZ^yy)OAQ~Y4;@D%C=MzY?1ar;yQ@PbA%wA='
    'X<+zIM*rBj-V4Hg`S4%=P~ltp_9?>!h4YK$iME3vanAj$B4B&~?UN?T4nVmy;%C|!EJriX8KWIowPu~*&|Xv|pwl$Z!z1jd>XO0dU3O!!nd_|zzw7GI@@E^UsdpqEC=bqW<B'
    '2EtZH*z%Q|+k5AN7R2EiR839Af)t<k_l$*0B!cV?yr|>OV+uWPd0o^U8GM;Dc?mi7Q#SV{?AeY$ikw^u8vK(KK0>NC+DKj^Eg>fPQ`Ozg(qTw+%*wupJo;CW}{+fw*$O=R6_'
    '8sO#KasW8F6*k7rb8fAI3Z218{5>Nx!=vXJ8gLMV=$S*z)40!ry%@!2E2XVWM!K_p0Qz8N2CM8eiu?!T`bsNP2&+<}hi`%|aPQNl|v<b3&M43w7Smkg9yAa;FT!RZyYZCEK0'
    '&iMEP{E`wfGFgi{I^@y@TJts%5Q^Kcxggb)W(|6pu7elRX*--VtwLpsEqTD!MoScrxyb84XEGcVHGF@+A5E4s-c4S0Oma4c@jXBfHNiA7gX_pME|AIt@dLRR4sHKcYzJuCt5'
    '}X%rFVsHv_QziLAO{Wi1sg@IJ`$OBWtu-3%9_c{jl+XQ9kHaFBx(+Pj$7qI9ZB|9Ug52u)j?T{tGVMxzX>)yk#YOBVdlP<a<H9mnvM+O+U-{?vD6qiRBH&4vSW>legQ?dkr9'
    '6bn@P#B?~@BQMLVW5v!@ttj)BQ!jdz!l1<6S?%RfkQUsyV!w>P3b5U6$+}H!<S(1<+|GFcQ|=>*T#W%;ARRxoT#7?Qo3VBUgcx_%md=FPO0}vYT4|6~s2g=<0<YBr=BGra4Y'
    '0*qxCDJjsa>|v%6c8kRN=yn+P`hdTWHcGCRQ%asyBdjyM*X#Dq*8VBeQ1<{_OLhceDedV=%EOcMNTak}oAid`?~M94W|=Dgv0>8;Ik&A(k%bHKK;iUzGp1rs}L6{?Lei%`In'
    'jXZ4<ALpvI3Gt}qrRd7%5NaxzX97ML-pk`n>X#t5)S<k>im1N`@x?Ikmo7d$qtl*AFel9AA99vVKTeQl8hw4@apZGtV(q9UB_y1|0ScD1z{_$U(#Nzx1GtD&mJU^^v3ko9yc'
    'T1CNj^4Wz$J3a|Hy6RP+P1qoMC#IYYW_|zUhNFpJJSP!EUV&xaJq?LrvHSl-KszLh@_WnCzo%su_%UG0BUmb_td!{d6(gG97Sr#K$Y&%6H6;%Q^^LBszPMF4{cf_ESzcV@7e'
    '%LG;Hc72F1bpd42Uh9yi$dkr7hkJnb*f)tH(#H~ygTw_~6x9z?WfC70nFT@1YWB>{1^zqaUbax_psM5rqNZ8J-{DYl5NV`=}Xi1380EEydvS}$M8c5z;ex-G|K?7myy^~ybM'
    '-y)mB;BIydUMb6{9aDl3T54uL)xlOCj5=VMwfHVQqC&b!349npWalEH_jz_GsAR`UF5Of9w(ZYx+NNvF=LPM!{PPukCzaS}u{Xo>E>U$e0bGLusKQJzKxhm(zah273x)(5%?'
    'rgacQ<({I+2DwKp085O7x=Ln{N3pUP%YQ{*t`s_|JgZW+p0elwmUM_j~m$DpziSU8kexNEihr1C3Kxq6<*8ZSl^h1H1kxG=t}ETO>K;te%#8X)bfEDOKn3ee?-K&Vj2pCJ)Y'
    '-Tc^Nw49YN0!`Y!tRS`&uqx3U#$;-6CUm}yWTLto+baOud@n{N!Y>;Es44HYg3@q!fB+qpMabXDQGRI3-+P<-knQG<q5=38V$`!+JUa^%>dFU1U^ABS`AHca&*k{d}rXFBGU'
    '+ex7N-j2M6^jH;&uD7Ssx6f;PtlSY98f4O-55mu|4#bG#=g=ww8WbT?3#ZiW25o-%ln>lW&)JZJ|&A%<O4VN)Gm`i-%cI2%+}Ie7BMM+M^MQ{Z-$k1|CM9S`z`)F424gt^A3'
    '=9UsHdA@Gy4};Sq0xeKfGA5K=|H&l0H;l%TO;OPpJD;yrF?D9#Mue~Haph(keu+D(!syWGoLsk3yVVnwX*v>#znm!XK_igUE;WRD!=Y{F~DW(eY>l%g0RX78#{RW;{SR-(J|'
    'X4|P-0*drSYU6_Ev{~c_`8>VCF1OR4w7f~vz;dH|sUF>J)<+lNKtSj@`>=Yt`L*(pZs#U^LkDxGYaG6w8;&pI#lPzr#op`)3yagwDGlReB*J*toaus=Eky7DZytDyvo?;D9-'
    'D!ao0Dgld1w8z)#YnrMsdKXn}m`mnJ!f*j{SB9nkiGJp|WAP$X4Dx2uwz!hsG1D1E|D1aCC|>ycNft1Xs4~Ee?t`HE|rp-NxDqIK3RP4$Y@y(*Q9!z-uDjmR$#h!;qmPL;@0'
    'RIB?lqM-JR5sH_R$auvkU;`zRkQj>VCfhO3Z_}{Q}M`kv}oaSJ5ZYS;{1Mk=vfI3OQ(yIKaX+~TQz}znwyq-RKr%<sTnmV$nv-s!m6{nF4IM_SOo~uFrCD-`HkEDMq)53>Q$'
    'TEZ+Z^N-0?Q}KA<QkZ_d;Wj#a(uT&6dGw1UIRUvw7R1ZL3DAmAeHpSrDfjL@MtjC1(C9s6LfW^TnH!jJsl~3ea&b5NS%ih_-Zd0kru|>7u(KV7mzd`Tf4o-WA|4i0EzwlQ_;'
    '}{E)q%let4Z3FW9|C+l)kzj`n}mRR$U!!RRIg8wt!ecXWQ2$$xMas%q>TU5^pa6(<<+s_q4gkz>1BP5tyqG6(0+Syogw97&UvBO|#3*k6Mkh?v`jp_}{XaO&>9mnS|Qa_RdJ'
    '%wyFyPDOveuB+N1l2NpP<C!{Ng_sn9G2Q`{FaNuuv2yzsNH9YEDfa^NU<wA>Uum9Aj3ojj5x;3JeF6Ql6;>^sF#e$zU~AUsimokkZPkzmGKx9R+U+MFboG(WIhrBY&I%%&-Z'
    '_d?Lhw66VRz822nb{G1Yuz_j%*SUD6Wde$|PWWq>;-h2oNmw<Wqs$sIsO4tW7g1q>I+#Fon*BAY<?-e^eQwD)!V8hk50zSd`><iL?>t?kD0SK58_sFqo%L{*fbwaUlh`BV|U'
    '{I7M)~IIKh@CoD{XzZi$d{-k({kWmf`UxK}&t_&scCUEk<n`j3`crMvMqdwh2l}ds-&ylng=UvR)*Bx@(oSirZyW-C&|0q1c4Q_2|dDD!&aE0-P;C{gYwq+y7Yz61{VyGMaM'
    'bwuFkj`(D3vc=IIPkX;VO(aiZwVO*x6E$#J<r@uJIo(>TBTdzv*Adr!j7~dzX5PiKicnFr!1**OKV6wuRwRPtZrtV@3XnRKG>&{ZG|6g6us2dTy?G)e9HnNvcdq?`<xS4pG;'
    'kZyzJENId}^sK<~bXQ6^1WXUH@cLTzoyW2rq#=7}IBsP+BPuQIhoBp(n#$c&P`3|q@W7rMi2W7R0<xa?8ODiS$Smxx`5-G+nBB}Xc2tJ1EG&Y>tkm^CE(bEO~CJL6Kdk8S3L'
    '#M4|?lVNsCBQTQBd!VcaI=9n~*upHb{rJco6LSd#^R`?QFT5vHhi!uvHLV&<dj<sODzP*xbT==n6KwD5cdO86A!h=3?cNfT0Ng6jzwr>1Aat5K;gkfu>>i<<oRtSE6LJghRF'
    'Q!4p_a?VTXQ|7F*|gS9s*yMX)C=rK|?P1p+0(7epUN?jni3~wNRzia`6@=K&X7aXQ|}`&`itzt;+`a9!pSrFS%RFw}S6czB51bb;H){TJzY)pg(&8(9{LBSTSy2e2$bj!OcA'
    'OJ*D*X?_ANGOxJhxw;Eedwoz=sIcZpqSDR7XWKaWFC(3aGQ~c2@g1y!w6N#tSe*V$4+Gr9`@f?e!kdS+UH$41rh4D_S&NLTp3sA~tCb}h(KG<<F>Q_uHsNY5L&vA#?6mY_xL'
    '7Yadba{n$L;p96qON*G-#O7QD<1Nfu0i4Erb>NC3eC-Cm@U=ONakaOj)sdk>ER$-bmV<a1B|;1wrQdE14`AT0xYoo(<#vNpDk?3#gyNVnfMKPROU4vPg{ISx1=f__=_%j?}S'
    '?c|MblEkf8*amrD|}qIrILlO*<-5%oj-NnLa|6d_kVVU8FzhOxk3K2GR>*~iUJwawOXVzR>Ca(UC?0Du`YJImooJz*PK1>~AeuBVqJ#oiafP&+`-`56gCxR|ribj(p$Dvv~C'
    'rKr5_HQy@|-IaF}eBZWh?hUXs*hEL5vqcO>{|WDEBs*ZxTQoQRH{@{eZ^RX>{p)k5A}JQ2MG}5x+P#wsNnFB<>ST7XNmK!=M-NCM19w#t%wG;ZTo?3qB3<h|wVJgK3>hsZ{1'
    'p=+9j3*(2qzD&{~hL$uqKj!k)^n!&#|_4RoCM4g+aW^z2_Q3(YjU6>i{o(kW$wiAlw7q085id@l9<jlBmqAm^Te}mhjXJSfGpPMHqmnuzjrmWg|tE>~w-%Pqp+pxogJtU&Pg'
    'Oo-gS=2X+xxgQu$zDYk;#Y%LxzCJwDLXRNuLUW69_+t^mIOwocg!S89(Al&*Z@85DC_s2FRs-Szza$o~E`>C8qjU-Ooy0%dZLAu>>vCK1z-eFUwRA0XcELA~8$3H$1c%u;8>'
    '})DHBqW{TBCrm#)WU8Oc!C^d$9M~Zde)Bj=!D6f!l{;KUnDPK23+S2>V+;DVM70a@T}Yd8RLR{x}6ymt?9=UNn({>`ZwHyN$0`nkRU0@L(y9LA+=j@4ewA69yj!*j3N>H<io'
    'i=0&i1}!v6}A({1Zi?Cx2iqEmZLD68Z)F;33`QbyjRy%<5T;&U(;H1%`fvB9f)*e?3(a=^>d-O-&5Hoh{Kg6{VpcCp(-5mMc7Rk_9R{(+t~l;z~;=dcUJr3H<N%hI&t3v+vQ'
    'm2mF=0xw)>E((7;-2j?LXZMLAUm$|7y)jQiIrkJSg=<;laHF*c9IFSBkk%ZkN^?E?gS9`At<r76)3*o-6(Js&o)jq<h=D47ES035gHC?~2qG{ouMJcu!NCQ?xm+^b#MWBxzQ'
    'sZ`UDdHsJ-r)18|Pl|nfG`6m}4M*3|neEc!@VXy=OQ1=deV0de%aYRn@tX*v#9iB|D^ed%~ijDE7dgM?RkXaerTJMR<+Y_+f}kL<;M0GPHoEj%wnFy{@MxhE;(~IVr&Rn;qd'
    ')i?5eKKsml-D?GK1!{B%(&C)KLbL8#$E<8{{X3Vz%0(yO#i87u@g#6_z=j`592XtrOUd8QeoxUKmh&&a^K*)r>*TVqCgw+6_ljrfa9tS`kbWYKZeP4f@{y$MsLgC8|f$qKYY'
    '&bS(XNw^_>9?nJp8M0pGhdkTq)7d#ZnlZKI;NSRM@|jlp{c6IM2)*LR`ykP10F3V!KU<YpI=%%cKbR$RI+JUUeezA;elV;8@5lXGPQK_C3AFzdM*<do$tX$czn44u_|!+Kpg'
    'Z3f$;6%zkdymQYg4GFJhd5yyw-kDy<;t#F%+UyjmkE=f_46sR`q{Cxn;r4SwWPav5sX^A;sqNs~=8eH7;YtA5_HpG=q<E1qFoO}1-vo#DNYLc!9i?2U;^vP^Xprd#dOY<Aav'
    'E_oGJT-an?D`nq4$iKL0$fRyyS;)>SAF}iMs2UcO8~!m`(!E_xCMfqqnV$=R1ln+VkKVG;oXF#H@srC6;9XMerE|=TyjYBvFu=+LA`g;kDtqFF8IlZ3=FJMkjJctz2$Ihn4U'
    'm?mik%O=<JaUSs1nJ(uRe$Uh2fkA%7^>Qb0*TV-LV9d6YfVFcv$Twf+!DDBca_g`cf?qDeogF6q3sYzjk6aXIxmJKj7XbsJ+}z1vex*el!Vc|Jv)z6|dkJx!)ZE&G%i({W?i'
    'V^3g=Ot3;T5$g1QWia{`2yVQdJ-MmQ>*8X@*Bs&n@gB-Lu@WKNhUU!s}x6rujNJ7rhZ%OpGk?n^P8S@2Q;|6oSC%Mw3%8doPgLlj9R)d=IrcO69JUaD#XlwI^Vd&hlN}sLi3'
    '5eX0*ld<2Rnp{;@cSc3t-f6Ou{OY>|Es1`7yS^8-WVPhu6R9E$rs2vYB>fes}lBGsZNR^0E473>RPxp!%t>&YJUWYBbYW%%l3=XV!Pp1z8BNL*F_3!VWHsX2})UBSX20bQF#'
    'Ady4V3sZJ22)y>FXZp_Al5A&TjO_*Ekg@?~#X1b1M-aL8p@eF)cVfQq#heQ0E#W?=3C3{2qY^WkCMLbv8N)NKh79fqO_!wl*fG-G!)ppIv-SYGO8O|0$!uaRzedDD+F`xAfu'
    'FG;xmuZ@Q=c|Fv$v@Z90nuv5zcW<84C9-;Joe|i%?b;fRxe_T0n?$?W4X!2>^-z+*q}KO@GRDt3#FIoBm&wUFW5vbA@9*PPQIso+fafv1&@nmu1urc(p-^s2afSMgE)|dUm4'
    '5GZ3$4g^0z+S`<`lma@kb{L8N3m6R1k~uaglH_7}Oza(^07(*%3gXCqQ(mlJoYYn6W>_v3rcR8TIWh-W4XO33i@VZnlDU<dAlln!fq<tZyS}6_eS6I2WR+90G{c{9eQFX{>f'
    '7Hh*ikR?N5}%k0TuGP$C{igYYP>3^qh0*!}K2e~yL7cm6e|6|!cTvbR6isHd$b;Eus+JuZkDJh2iY@7!)U3($_7J?O+MN<c@@6PgDGZMlGQK>M1M`;9wvo2ZSAxZUelFNrg_'
    'T_VI1vZGnCS6WdbbZtYj6|q(M3(3>WIadstt&M01!&vIr&1Gph@@8W_cB$K@biaTn4NJf%JM<^LMt4IhA81Suhwq?<+-YIi#LA#=q<tF-(kuL8`_a7(E{0qtu7My>N}N41vh'
    'n9;+s^{!A9dP-!@;cghX2I>IQNWw^Fn%-=gMH+}NWd8gwrE0*GtKX!_zL^M+R`yD;Be8l@;(j*YU7chjPy#Wgdc#oyqggQfQQ4hqaVn@m6eMG=xH7JiEkwHJpY_igwE@Upn^'
    '5VgsrX$T*rl07}6eRWdDDxaU2J1$)-l4mq?^(&bU^O7lWpqry}9W$qmtS9`(!i-_4%l8=-&f*)?MT6_>xKLS!l*toXWJ?<%btInCc7}{8MtoH9sorZ(x%Ay1kDLfo$E5JX38'
    'EBIbTeN;PQnz?!^!v8DI{z^sP)STR4DM^t}CvqRpa`pU-OC4LSs)+7)^Fo*9$j>GkO&-i90ElIV`-+5ORg4?%eizNH-=P9TK1`wC}JXgYw~q_C0k&>D-+bOnqnVw9G~m_S>Z'
    '2F@G@Rt6#1CoBCb``5($+b34L5LlsAvZavLF1A>Yi#=<rnFS~;r$lu%*M5PR@|La3!7RwAO8j1M;N+-2-$v}_?6?W0iaG9P4xWStTqFGH_3@A?h4CK|gdp)1bG!W-ACbr<R{'
    'WtJQzFZCxo3;@j-Viu;>C7UcoQTDR#fFGkU~Z+pwF`R-l}*pI8Om(Mr1L+kRSkZaHqG}B*j+5IZt(uPn^hl1_Qjko=h=`)oU|TRxzAl6)o_mrZ0Ei-7?CPP(o$%MW>~v=9Ta'
    '<ZzJn(CnGHi<!~eP*)ZNRp8#>Loz38#`70DN#&&O1fnYZbKdp@reX3%a+L%wm^{zk;(klkx>vJ~m_5pq^Do(RaO-A1rSA>A!}-q!pas(8Qbjbv8Fi!N~c3xduJrFKZR2AceA'
    'I*&v4m{rv0)6UPf`t}mh@Cj*lV7KrJynvYOmab_i38&8rR#@Pc&}rMrzxDtfh72ts5CWWwp9DRXSy=ToCW>D^$v#x8*vU=AtQ1Ny2LxB3k<cLi`tE{+9v>glL}aM2R6}S?A0'
    '9SX;p+KyA%1b@Er3&B<g7jP0Sdp~S@|w{P|jg$_`Cikb?C#}-cf4k)z~k5Y-}fEbvR?#mO}N(?&5~NmQ+9y2a;=qh4O)v-RJvLdk4LM^dCa0ME&BU=a?5h02^`YbK}H+@=;a'
    'RzVhi`mtRaHd1()hVR*AmD5Lm5&#{E9*gciBG(l`~S~otITK&J&*hEsqdo>T<SUzx@CjR;IIvG^_$E!Ot+{>9b1H+TSudgUt{PVgA)dX`ZwZl<wF*;gi8jidFXHQX36l0@!5'
    'n$hKxhmCY6x+Fqj(^Z>m!MDQy%^&$qD|8z+zjppm)nN!97n-eQCD!+sy(ul!*y#@p8w9I!BfZBOTO_Ss)Qqo92xzv9DWU!ejGc&>nXG}GnBA|mYBou&8wv~BAq$-WFE{@t^r'
    'z@i%%(;l$-`hmVkv>7;@(-^76&5oe&Gcb1(8S(6tyaMkRcdUMb0x%K2gh)1d|(*i(}+zPv{+c3Ru95Ps|Dd(a(`gxlS=Zb-0tw})l}<fkM+aC*49?xvUjBDF8D5Mp}xN*HGz'
    'FL4{_5J&hPaAdFbnChV{>YvdjU=UyM^X`Nw=+Bq?wrvV`X=-$~Ln6iMrb{4l8?%@*io?j9>bfsZ%#|l%*_(ki8aA-l1fv{{=ocYc;^HUCL|1BUP^?&&3io#Hqn7Y=BoF|#C!'
    'Y(vt0TeuErB(U`#&^MwH#2e*9uyDcQ^4&C-HY5c>1g4U(b8Mvs0NO1v(T;kt^?-=WWTyrSucOnMd$=z2DP+U#fVD!;#*o5XbDz4WFVT!cOj%DR~ai6fh=`=PM5E7VLshAe3-'
    '!O6&}LjUHPKOR(<q7DlYpPr788KJ1j9Y!)Nyh|B95W*qn8qpufZ-AY{vLV}mSGpr!yVs*Q@U)9(xc`%6>-3EB3Abxtnj~&0{xG+{!<@e+@8AS%OXMtdV(+SEL7Nv;#%;Myid'
    'QZ_oT>k?c0=1fdc#1T}Dp*DiaI^R!eqb~UY?e4{gT9MJGtbkBRML-L7m+0~9ROi_`xP#!@zA~k*o{yD<Pb%Mx?qxu^I!fO*|8Ii?R9x9)=-yjG%nbD88e6qKwz^>VJlt>^RD'
    'tj+b~17eOsKHv*K+ToT3>qDP9x~yrY&_?iJ!791MnlYLpKCVL5_wu>(WGdx2#ZY$NABRq>d=3cp21u4^8sI~zSE^hz}!Z954vfhYCQ`Y_9bc<%qFDXi;dx<)99^Ls-KEeIFM'
    'c!oV|t2)Ly&57U}WGv~vy?BJUcsX0dVY$#Ey402qk#8#-_2{B@zL(fa0k8X;Had&rk683QNnbjB`p_Gj!L356+~qmNI$C=jG1U|wNX?kenP=tf%)s<ubLOIER@IW4*<;a6s1'
    'J76w6N}ii{iLKdY84#?AP;!^?bE{y0^38iMi}^@yD|@;t0{}*%tP$4@s~=0+o!n`ZN&i1A;1x)&X)j*YOrUwwXKke^~LB(NL}z)NgNh{L{4o13S6ts7D-t&kvcxT;;uRu_yP'
    'nGU~^WGH4D$$F%dk*%;LUV}$6A8`06Q2Ozg7uB01W0p&nUYlIHZt4EL-#L21?7DqYe?WN_xR_f=9`0M-=NE}U(9fi`KKn9-bil^n4UL#O(^66@(e=BriVLBdSwhV7DJhZ!5>'
    'W*`>BJBBIYt*G(Wn$Vgs<uS#ZL^D{H&!1asy<$>h1Z!9Da8G|sbF=RUKMYJfhZPA;l+OPxjHm@_3r}4EWGxm`c?*d(Wv;a(Rb@aCSZmKN#2EgE{A?*J+@Zu3-;A(6>-srzho'
    'F?yFgr|$yxkjYhi@KjRWlCe!r{|Ds8{>66a9N>50>8cF%__mZKKyb%=)icqT0v`<pboczEpt(KY%NWypRs%220x8$oL@6K#{4^7@4D6*QcUe*zU&L6na3IKjRPdhMNpG5^h*'
    '3r3nNfzWSgKd3?IdNn$hBa>@`IloB#BbW$Utv5inT-}!R!)Wz22TG2uT>-u&o5>CKm=YN8eQi@G8#g?i{`56~0v@lI6Kjk^(rA<_9YhtrR9SmzoX%WXv187Y)}!}v#DVmt3P'
    'AeMB5I?L_;ke7Z7ce2?+~TNKBz?BU`27Z{EewK!stfU06WP0ttE0>%Hc+~eCg++7^=kI#xGnWrZZhCC}=xCl&`*EK62ma(bd{ZaSWrMab|h{`oHHAe8b!%;_ZzXm*jP%hL7?'
    'RRQtB+^69(rVfcSa*lef#4a=>sWzV`M{LZOalPCdhe>onBSPsR^m_i@ELd(-$n8PSn$EbuOf}+7#jt$kjsFT-gCJ;Y1VLPEKNrqF1g8gYhzG18FC8v#+Da(53w8I*b+_?W_='
    'sd6)Tq+0+)w)qRSBUsFhN4MW&pQTN)T_56@Ugm~0D~noPQd^2Vn-_RAH%VT4gB3_(C~OO%=4qRiP?tMM}6*m!SV#&NV&7T;BjnUmWH#ma>Hg#XWU^pxb(C+)x}+hdE2Q*sfD'
    ')lfrfTTM1Hq*S6MLp5TwH)Kcsf8>)&31$5@8l1l$RhL`LkZpc1?T&I%0j%c2-RRl3TjaLA4qE@}Vl+MPgvoGYIG#{TnJk^5fj;+yc>&)JfG=cA#VMMoQ=jy*r37Dbb@WN3b='
    '`E?a|%1CB=Tp;yX#-?uAQUdsNfyc4pgFF{v?K-T6BCDidnn!1_+pKn|%k*&mhpg!+9qGkS7U$*P6f~VET+6Nlj?o-6snc7K8)s(LmK;562uU0iSrjuedWYFOz~67A`WzZrCS'
    'zt07Otsz^@JIcD9w!}Jv1+8*Tu!@g71h<5Y5$~UDT)0fAKdR?cz(7K@9x3L0ls=GXZMfMDHP_?#KEW9P5GO`{cDyuoCuKpu8r%-yMF9Gt(TIZwT!CK!|T56}6@(VGrhnf*t='
    'PTd$op(j_^)WKO|n3`)aR>*0QR;?BXChJNFM)jg8ImZ-RdvUfwK3APi3P0j@(OX->+nVrQD39tGRdcs0?2vE-ZYJio7GY|bO>?_0c>a}r$=}|x5(#KSLfAY9WYu_?zuZv;`<'
    'Pcl@5p-ZS$cD_AqChj6t}A(qb08uqGOmKGXEeg<1voI!LdSIcPrdUw(?~rlFBq^9a%Ns+0PSb<AIWwC0!$5>N;CbYafuh7Y#m&>2)Mv8!`f~%t8+Bn7BZVRcH>Gag@>Wnjuf'
    'A%+h;Md4rdE{s9c+Rz`gxWZx}0NMbDo=s>_KXSl<QV+hMvs&tKl5x+DGTQ|BooO$e|N@5<^L_+)KYwyhL2IuvVyGXV~ju_Yg!8fP{k^3lszERq$nBp|;e9vM3Ol(f3>_)JQw'
    'Gg=qdQscxRJLqjcbI|c+qSM*Y&qJCD>zkky?N5yQC~^}+d2op%y7PfM*4;TJf;anj`jIdATJM2Qx&=Zz<-imgUKhKQV88WSGHr51qkLOg;%1zzoLQ}*-f>FMTWc=W*O<*Z>n'
    '{Ph1QohhP{xphC*i+O`RL9s$CXiDGoro0s&`@GOq^)>j*13>$zgX&5yKMC*6#FE1jLgG#s>rOJU9tUA`Xq~5DIHue2zKd;x`%cFwhN&@jU-a!*5v#`>M{hKfPcANqU2h^Dkd'
    '^nPUwbqxW*JjTa<04uOP;f7;`O^PyQRUO8{5Z#$i6LI_Ch@!8nV5?dhH$N1fw8^mpTq64^!fdaJSEN+Wq=tFCx@ELjW1cH{6l-p+kms@5T6FA{rDW=poJy`^VQ&l5uCJU}D?'
    '-*w=J@qiwvz^GmED3G!5(viUsDjQ;A&ws6a}<MpiMg^K`Y}XE?vPbB>Qx|^;uqsM+!dENea=ewNx*^3Z%W}?p8jt^uU}y(A0R3AMP#%(p-qY>NHzB%G_ussA7Zx#!K`udHa>'
    'p?<Ni*G0J&5cymOzRH9xPwH@9TFwnL+kK9(382+rYGMwFl`o_p6%7@CxDFS4$cN&%I^-{oHw5`%kPup6Xwwqw#Wq{Rl}E?=%i($l68)>l)-AJQIt;=^Z!cpympeqaMnIu~+)'
    'Yy*P%%{MkjBHv*6#zz*UR>=>g1XLJ$%padz-6{hN|7xa1+|!nNVi)2RZt+_XT$IWFeP6n^obs+hBs|r#pfztddnaVd|7e!jFrw7Lm)8Bdn_cbKG4dp-UOxfjxBq2H%RbJ`it'
    'X)e(Hp@I5KD*~t%{vGPb{v=p|vXx{bR5uctenn8jgwm0@i$k#`Mg4p6FO_{Bm9OLz7*d^UC3v&os=CB>OU}IraH4FtA+|!S+dN|D)e@v(s#XseX+E={r1-_0tA}OcybF0w9p'
    'X|B~(bMFMPx+rxqQfx+lL_AtkRD7~7a=8fo2EXCMnRbw<#%BA>|^jfhj705(qQ=U<Z)CWH4KnWLQX1UXZhd{cC=DN%6&@}J$f>aD}2AU&=5GWoe0squ8nO--;_7)KaJa)w@-'
    'bY8ovSOOVk^`lu`D@E1I`VZ(NB^w}KMdh(eT@J|)>fR#{vxNG5%V!-zRde5&`)IG2mE0n_T+v_V9>qQvZk(33u%SYCo<$)0@H6Pe;`}dY=}xw;5;?OizPs4wqal4EI;+C1E6'
    '=<jIDZ!EbZt4p-cyVoPg7X#f<=X6}<J&1v-9WioU-vTH$9d5hBJS!(HiRoDw(41ax(p?XP_4M)**#BNO?V6n_qjD^0iUUc5L}<k}aTt8}OX#~U?O99)<enx=Z9!U!ul-l3yJ'
    'M3I1V?fb&g!sf0Qh52cMNyY)vwfOlVtbyR)KPdygL^4nbPiM#LGlav<akP3P`OX0oNiC6~8_A|U2!yI|TX6*gTv_NjiE4e~6G*egF>!2!tTjKq-{g%u>Uj0eO{JOJ@J1Ac)A'
    'klrQA&P)vXw2j5w1JIJA{NFW^z>JF&s`IoERXXlv4XO+;K2fKhKM>G<-lxkXvaZX;_fU*8`jvC=k;U`k>e&`1e~eyzZ!<u8_u)m&OMfv&IWVDK*`~|5snb!S8ITw9+flSXMY'
    'hjS){$0q4EgTE6Ij7|T_x(#Jimb}ip72bUjYvNS|T`ei{#>3c47daj#@c!7o|taho11(aWC${|pcJCiiuSMpr7couzG;Fy$jPw^HdQBrxu%UxaV8{I8iMRt+a$+bnsVider?'
    ';i;YkzYn9W7S1JDqP`J3}Z4>4~Qdw`B`x=tsIO?30ZEb#2MNMwE!5Lv_-v<55>Gu?S2^q;9zAy$G*D=TL6}))oC>6_Wd>l0T~x1Kw?)wpo)~tIAh_Faf;<OEW6;i{gajYvMV'
    'chL#x}LVeinUb#yrs(B<fICE>op<*(5%_<uTd{tW&=QESD&O+CJ?KCXvE@6)%ZF@`SMcTZNNKG06fnGQKm&$yVY!-)kvHgmTL?~zwWE<^-`=T+64NFMWL;RL21B0Fkz9x}Ja'
    'rdZ0CJ5=GV;UUMz;HLt;slegHPjX$U8l4_*%xi#^)JP@D{fW8;`oaM76VK%gcT^h+^F=bN->+@|EV*-snPdPRKy?ygv;o@E+Jt#s^V0lu5M(;AC{Cixqxc-(*MK8X8tL5MN#'
    '{;rIumA@rOn}*3#tuKHhyWV_C~Z%TPiMiou^W!@kZ1)D&~7M1n7f7x79WcHZ<hq;=M<7xKpO9WVCJq!3sEGKYJiMw>rPk&^RDt(8G#>>@EF0y0t$$mv#wq7rmv}u;wk?NZM%'
    '((M#Bcl!~$|_QV<gszQM=_2l{Usm&UT;W6b2F7YaA!u9)qKndMg?g@j2Q+Dl(p^Ly8<i6Gj{pXDwphXF<znquThMDUMNA7_<Zd!1wsAlXE55?>9TTZ|OS}%)YiumP>A^t?xs'
    '1y5?NclZ`H}A0x&qWJ^C|YP~R%7o(dY-RKu}eSKe*db+GAnE4S}V^ubqK4QG~6qm`=?}Pl}E@?XucdOdw*1(z!%nX1sgP8G~y<)w|cm$<py|WQ_=2+qgcF4>Kqyvv16GA=OM'
    'W4h(-*p59n8TqAlryoIPvo?_qD7s>g+xwJS6$*I6hb`mY-=6Cn-Eww#gS?q2FZ^vr6ORRMqv98>U`u#{V3p8VV1CROVSeR~qfI74Xju^eRX-_+AsewsC%X8uzOGqpuXwJ$Xr'
    'r1(?r2PvD3%n`;03e*&suXn(i)EJ8)GV4=qU0t&vY4}Ng{-}W`4sOn51J%0m{1wQv_WLT?CfZsE&ibuxkCY^hQ`v%dqt(zE-uK1K<|He)!4`VCS)GOYrL=N0XhiCo(OeE=F!'
    'Ed(N^gte#3w+mWwD%=gz9&EGd<{Btxl|7Vo9?jinKw^0%}~1n19s*rMFs*$C|MyD4^enx&vgCP#GaGtB}wusrQ$r-VdV3cVA1)tpjPXup`KUwPX)r+tM^2kqT%8HoqEoF@uw'
    'OA<GuSSiAyJ&K_Tvhbmq5>2ZjlETnQ5Rt}NdLA2^0KmsWa*%zbd4Srq;(m_|g-MUJ><|^LMy>~x2S+Fju>AHM0!T(>t`Ec8)w|nWZdn@n}f{}{u*m0k?+3s}kTPB&LQ`kJ+V'
    'wH9H34jyB$jFszxBa($Z^?+*K*Bu&t4fMGnefUYd{ME2%r4ana>50QnG|<XMW+Ba`-`5*Z+(-?q}x95KMd8gMec(eB9-AP87$E+286@iNAyd1Y*Tf7bvQt9HhoX;?NNE@9h='
    'flpL%6*ONS~LRR}~?OB$0f?P}p<ph5Aq?03Gx@R(+v2RXQNHZQ;1K&($2Lk{y&BKbz>Yk?g_>Rii{n8tbc0H>?;KeQ>b!||zSChJ|%HR%~_8%U~`ilcGeiJDkXQjK|LD)8ZK'
    '_f#?nv~Sfa;plsWKSUtM`N!9u9>F?|D>>TgpfhKA0#Mcfcc!VTJ-1z+&*8v--!ZnC3n$|%rR{m8xLfKe=c1^9Bw;7xA+q?T?tz-920Ff|i&h=rB*QH5J(d|xtC*9XCS`cfRW'
    'R214Ad~3TO-BNTPu9KKkk(MO=|xq)%g@8>_cMdIzDyYbFnPL-;bd$HfEvY3jr#opC$E)5|c$B{HUq3V@}cTp-`<b-K3^0$77{MxAZ@R&CvE(*)U-DlS<ma&yvHKhDF02Fp^c'
    'W^0qpSR9dx6>XTb>G^>bM%=afsn-(5WV;_{<7c^M2w6BRuGKnnpYfNEcy7G~vaNahm|IQd62KLzsj|1|ib+A-T7-IyD(Z`V|A0zZ%b^n^T6T60QWg601EFXTD_;Q!b*sNx_B'
    'HUiUKw*LRdj>Q|-|WEpA`r3fIZfTesr4<Vvnd)nKA&K1cDor)`!Ie7wk?0vU2l`Fy^ib(3B`*hE~EN-77YC|mCy*eHao-h_sxA36ep4vC=@5vb@K`wQ2P=5uflA{jFF9Uf_O'
    '5@p!EmzxqIDKOlwxNY^&hsI?uqPcj6`qDu5}6rzPHuLzItrA~Tn{iray{ji~sC)8(DS=I-)lyee&s562&Q3P-$TAW#izOP)vkoI(Alh}l=Pc0u$@%FM(H72Qd~_--8%43b11'
    'WB(IY@kKI$PO=j3Lx5~X;IP)>7HUO1cPYBCMMq{hM?GzPfGaE#XMfp9H{_X0Uoexe)`9pY(&)=*eKq|CHnzVD;NCd)g6u~NhA91g&6?<W_lv(f7YWV-of~|h59{LLEk@OVB{'
    'nQy8C);bSYh(yXm=*J%8riZGyaY<k$e>5&6cz2du~uER#t?LRAAu5?54Vy3ZzR8pCwVB=8=ZXVS=pQ%9x1DRY(jAh2%+77V3|?kDwtY{+pbble6rp@eHgOO%J1^ws8#K5=-+'
    'p@xcb&mGFccbrUrn3x;V8Gr<^|*cL>3!b)9HXwR1#gfY!_Ph?&pcs}A$r9|KxXqH4Bap5)2OAhedw^)c{v4pzyGiraog1&TOgmW!~l$F+eJ+f@x%O;^h;H0%ag7lL<b2GUAo'
    'c2`3hU!0HR1+13jTFFhs8_WSlnEiD#+CYVt{H9tLmgBq3mNlDr{8m-_^wZHWHl$2K|A^@RVa?JC(J!uUl2t1#)3pkz)`J4-;{t(5^CzZjthsvXLKD!ItSmY^wxG41;iNxX~1'
    '!2i~OY}-xv#YquB|m9?nP=%h7hXHy<-eUB?M;1tGJjc^sjq4oBG{)XlhG`V`Qo@(TO~=lQhCJ)ua+>K%EI(Z#}LvP6J6@$hTkFV;0SKCIyJyPqaNdUlFHKW$lP0YJb9{RxyO'
    'OV_>+nM-Q@6Z@rO)8Hjp=-Qm@MMmU4Z=EM*i~X3owG*4u!3nB21YkiV+*v^6{&{Wq9@?pzf$Byvsctb^YC}n5QN0P;9eR*t&%dY-6Jg_dnmX3!g;>F0ih0Z1g{=EH%a(++7-'
    '?`;fy1&~zc{zd7u^_O2=TY@)F?tiJ7(3vt_+@AQ8!H$cqUTjs4G=C5^*R6p}{v@lkYX<dnU%#>#j%%2uLRPfpNd~cI?NhMhK3_T-tNR1B7B>#m&g9I>n3fHKv*WjJAHImTO0'
    'xz(;9qWKz$?tsPzJW9w7W6$WFbcs5HXsuhORi%n9)iPRMG@6r#l)A5yN#Mvv7Swq$WFyR0*=d?&1`W2;y`a35+Tm!8<kZ*XrC&0^I6&qWi)XcYUc-#`NskqUU@lBCNjcj+mw'
    'f$tyYD*A)5QRQdd9$`ju!Z!#=NJ;fLV&^^Z5QXKP2a3GFg|;IMdBtvuJb*3+S=vd$2=5i7Gt2j6-HY$vLI>A(oP%KbXWI`L1kZ43%M-@lhuDie{O4uGaNtb>IHbxFl>dYg|B'
    'p^sY^jVFj5E%$3FZ+(6z{?hLn^Glt2Jooc|XhoL>6xNlqMeEVEp}&s6vV8eMiE#Qo4wz(yYLzz1_7er~_as!}9Ww|1Iqy?acD-0~C{CB-uDV?Xx$5X)<M?bD#h$>0M&&b#Oy'
    'pX;y)#1H=%b$pwjBadWb0)sk1-p4Yfj4ckSq>4g{Es@)ZZbyTCteENQH}+6N(7=_m#fWf1JjGKK)}oId8-HovF@az~Cq4=46_j=%sCbi<7|^YfRzMUfGsF7Jq2;)Qc)=$59v'
    'cisxOF4b4B!2u&b78WT5MHz@Cg2KyZQ@eG4@)E;rTExH7=vsnBTZY=Vdf4)@@gx@LSi<*D{H=OZ5y`Dxw@b43NVC%;M%R#W7+BLvIh(mWSdOTtha4=`>`u7PH!{@;&>yOuw<'
    'GbuTZp7vD0-&F3!GHXuTug&_n#aTKJn77tQ4`t}M<1!5=X`bDDLgcV86%BS~M4Coy)gIrmQ3|#`;lT#3D*K*5xhr7%w+T|pNxl@%nrTcR!XTo8P+4;}``UHIBc9#O((%WMp`'
    'Byq{FFHX)x|{%{P-@1HN-U-7#ncL1gORjWvda1&lz;yTAq-+PC9b{DaJDJORoM8lN0GRNW~-xvkm*oM{)F&xh8YoBWUdY_1Gwbx;UNw?%nAhH{;f&KBpKs4!&8pS-#OPU_IY'
    'UdflIVgryjRQFNP9~$@gEw)B4%RZDcL}_1e@v$tx*3Kblf910xQh0qkAbS(D*eQ=_HDtZ$$0MD`Z<rkt^DLwtEZYd1Tsl9&6DEuDzVAA?BPapv!bD+W~x8q%dU5(ym9b+r&g'
    '$mpPrr^nIRIm(pV+$AESmspx0#3<}sn2Oui;4(1vM#H`VQ9R}ux&FauS$+G?0_oRp?&<sEQmCT<s)Jla770I=E%374e=DCiBq9~_!|k$kO|Sw(FuUnBbzsg%In+-yQW50J=h'
    'Hl!Q_lw-OO3wND4--eu_va_rv*4@C>JT<ghH2yziyjqWT$9vlC~wnhlR|n#>NLLc6B+`Lanb7O%$snP(XsE`**)z4+qgY>k^(JKguJ1WE|3qf=o#;7S%LUAW_4Xf1?WblSWg'
    'Y3Tz|1?01z(%7)<Cl25f)4U>4FX&qe4ECDdQdxE3J&(i2`R+(F~J&h4;Khm52uXiIdot<AS;Q<ld!^Zob(nQq><rf1~xR9+VHn5keE@*_bwG>GV9<Hu&dwZFne`m%MO{gOux'
    'C|EF@%NP_K!(kDWznY#n|1qR-HA_vai}%{Ii$d@?luvJ4#`sEUo3qkF+P?mH#`FY7&jELObakne_j1pH+{pQFEdo;4?C}--7w{dNty0xv;rcaLu{<fjgx~*7`%V-<5ELotRT'
    'rfo)NqJ>8qT3!0FX7X5Ktu-ys>_a15q@4Z;0qF>-l|qz?=g_GhKoU!_0~6-|enJKr1Ptju?LZ-ds=*Ep??PU?p$d{-A=(om0E4eMT1hw2?U#YQF^nE}y6HcAZpFP4%!@Dgvl'
    '&wt0w-1{NoFq@cqy{Q|ZP|B_};oRrd)~r(ci<V(LD91ti4j$$}i`~>xh(hZX)CAfl)@oV#E!?B4q0FaW=kpr<|AAKjBYUB>y)bxxag=p<!y%td46PeZx#Ac4*flW3_la~T-Y'
    '3rSY$9P%L7%8_wq{2byOwsYe5W3M0qR$efuxnTIRODKp;`-ELV=tp$#_RWm9zyRMqm#&c1>8%RgUx8Pp3Dj-&qsjl%xy)Nv)PZJuS_<lGfMH1a?Z<<w|#p1VyTLm$`IUls{='
    'ppRuOX-vkVq={<rY?B{+H(4igV<24M-IZcY91YQ<U)<oyHSTl_lJfr_3*0iaHO*@}uE-yO1nDf85-G=uj!}d6kq|4{3B6q85w1W0HVfaM*zYIZowb)E53M&fLdpiTk&~Wr3I'
    'Y0T;&Mk~5u}b)OB3{4ZEev!^uQ6*TT&7CeRVr!qs9JGph|rnUm;W0T*iA!*Zoa+Ip|D`PAB{zrO?`sSH@HIqzD9?kYpQhz#4q>&*!-Tdc`W4=@i2pyat^b$FO(8o6J!YwGR*'
    'QshkOqY-cTC!)&4Ay-I&7$d<RWNs{>dxj&r;&T)o>l>WId_rJ3M@4hnKi!?8&BoDPb%g5Zfx|Dz3%Vlp;ciOBvQWKh^xmtgM;?Kzos!t)xyo6r$_R(?sf_%Dz(ZRMVc`AE>_'
    'sD5VQ$-wbib#b<f@l}XbAyFt$UxIm&GLV3o`JeZgcxSuvsYcpjt7mtxwvnFEU`kO{i#{6oJby6nKGLwf?f=Kfrx$>b8(E{}86|*}U~N@&Qv^qXl>3=N3YuaV>&u(CI-danHL'
    '%Rny(CobMoCRnm~v)=0V**w88kRZZsTnm+Jod7Y~NUn@&Mn}(rMmj+4Pub&0!WK`C!CVzgmioMD{zH!S+BRn*{p5{+&%AHBu;N{C6z!@>R)(vjj4P51k{*hB6Y#!z@(qkPXW'
    'xOwzx$EQQ<A22;j$=p^R%7oSj&u2$sjQR2V#JH+<H!HWV0LurRtk^u89tH+RF)La~j)ct%)s7}{)bvUniyAzhg{`A|d*&W+%I|6lEZNjMx1KAHL51j%15usPbA<(@5>cq6IS'
    'Nx#nyyY8eg*(Jpp-jwQVTnV>x*j$7$u|H10217>A&x)E00G3S1H9t}!rBv+vBYQl0ssI200dcD'
)
DATA['keys'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;8Yh5OI-jhh=LnY5V{hu7(>YD$e!hlzjQ_>i`Q;I|CG>H4Og3}KTC0?SeL3Tk`nbe1KJ+&iHiUP+8H(1Vw-p(kD?o)>cD=`Qf_++2L'
    '<!G*&iH4QPYe|$-1}$co0^Qib$Ba^x{fx3qg@DY;FA~FQWBvEg+}^slKd@0KPwQT-g3*0H#kPM2vNirtxjc*_0dgRbdkbvPpM;4TdpUupJT2mE4@9HQNwh*T!=#lMh=TI!>s'
    'Bx|j?#VLWf`A-$&3B<&EJL-Kq?p$AubVS==YkuWeo$Mh*hVdY)%%l`m@cqn?}pQ<PTY?(e;sb`^d09u9<(ImwD@BPsl7Xp8VZ~;GjMYoF7wOc)FXZw^OzP5|sC)@+H!$9{ju'
    'Yh$)C+7`MVsD@=l1s>V@r(&P0-ivSx#(5VvrPyZY0ckwCA%2F544yvZi+40yH!8=Gf}DbrK`xoI!fP`5HtBh2E!l1TBDw;U<Yf9PhZIx1H8@FW&&Owa9fOYTQUsFWsoraF}2'
    'FGIrS1%hUd=AWvN&jrl9a<1#{L)a@#zIBLX-xRmRbdRp{}JTx6U{!dY$)ksSql05TvPCuJ5z(VDAA0sJOg!He8T0E8c6XQ5r%;lPwE^Kwzj;Q<?U_)$V*BVTBRI(Qj&z`O19'
    'Pf&gGNQ|0pRCokT`XPs`*p)ihRn@#N$#wDDv*KO<>x$Uhd6st8Vh+Y7pT*9tvT3i=lB%+wPe7pO05V~ALEEjS@}8S;?b?biiMJ*Twv_BUB3ITS?Dr7<?ZZ+Wlt6bLR}5s3Ax'
    'Bm)7WXYeYftCOaBe)h%v(#(ygUd3H8knmMMUFL#PEMx+wd8GCilDw*-Dp%K9c7`eIPKT`e9w-T;dqp#bLRUZ15lW+{hrP4o;R#vl0>2n?U@vTO7+fQL?iXYqGe#I96KH+uFN'
    'M_^X3Tpdp^QCaNSfV=#?8kB~<VK3r4xZ$sKCpqqfOfUMq|(v}lLU@1qjpdg*xZMtsGQdLQ~gy86lM2>ol5<D)6{AUR91)4aiDeVX?lTjaSoncc8sD#M*b5_o8Oy(yH5O~t$o'
    '*;HVOJJ^7EN@I{@e-M25awAcY~w0-Ya*f)VGbmv8b#6YR?X{ORlB)r;euCRmLsxuwNODX9)EvEwd#%OmS5EJiF9~`lDsInXy*@@0hc>i!^U1sNU@OTJ4UZr<V7;4@O4fV{;p'
    'cbOwh>5Fam$o@$|@S!{$pcxWqM{Oz?Z{ajc}f*-o>?vE<>4Hv~U(9aECejlp0qx$s?E6~iXg>DH>EIQ|G+$JEjiF8b4&<zBF)ud~DoPal^GIZrXrT3{}5eyU|m>EMCzb#A>M'
    'SSCY0fUDy1PHHZ_+yZhEK~tJGk-z3S@O-hVQaxTg-&!?G@R?D!+RyTI{16aExGM8GZd@j9akg#X0x7+(&6cy%0!I`KAV`)<r>vAp`B#GJU&i>P8)kyi9b=Fi$_ilR+)sQprs'
    '8j;lOE?60eiTfYBGn!g3`n%F=Rfb^RQGQDLM_FRj283j^#NC|7vJ*UWyR(uMeD`nAstub|YVVuAwPMD??hylavY6s%+NlP;mmVYKJ^zJ<(vnD{}EqJCKCD=^^>(%I6ua@luU'
    '82=l1}C3aRp)P!W7UgnkQONijW^}U%k4D-l4B#y^DHNK{f^z1DM#Ky)*ukly99*+0^3tBQUfePLnBK8Y54sQ3jRN}*V*Yikd|0EXR-u(yoC7?3V^+Vq^rEf50<{W93df~c0t'
    '*z$~H2mOm-MlC+A2%69N9u>}chw<#`=8qKcq=ceejiq!q^;?;R)*t~<267DByqURha3=V_vzUWSVnN^&)J<jsLoR_7efD{n8Zz;CBHE#FE8`1mL<$mf5V4R+jW?{=g%kU@lx'
    '^%lu){GAMkXaKd4qH12*V8pZ9jTTgT4E!`U?*kHOH(^m}}X$Hz}7UhCRG=$QC2#l$~BU1{40^>smKn%H5nJArd8_Y0ea<=ZF3IKf%Z8!LgeO&@6lMiB)WX<XW<zfoA0T#0)+'
    '=`bS>lun0X7HjLs4cq{pYzj=pHEY9M1}_vVHHXGSrIHNnvHWnPSlVD)>iS$McStD}O$ffa1o@%rT3z}nxj;k<R#_<d7?P7-uE{vRItKH71G>c~FUn-Pq_dChSp|mN=lazikp'
    '2b%Z^+Nt92S)9`YsJ6i_kq6|8`-*0ZNEx53N382#z{vsK09-Enlkp53v2#Cj$5>)Ta+9Cc~P$Mee_PLy>z!p4}5hB51TaTdI+CKhL`*&2hRQ0-tH4i#xfBg3lg?6H0g6_P~s'
    'img}EsCt$s>do6z)wqhW$Idf~!-ioKGZ9-4~C>PnMZenU~z_g1JzoR1C>}}1SpyDk!+lI8_=mN+_^8RRAUJ9>iZxR5SVl$!0DTwXO@Q)ET^iH<i5CT=7{$VIn`wPS|nbc~Nh'
    'ic7XN%pCj08COs1*THTdug3RG&*GXdHrt`5j}x{B<hvZH)KlU&pra4n6b!~7#HMGr|zWv&L9;MPf1|Qv^r<xMn;Qbk!BM?iF~K_{$~nZ_D=XZY<_Yb{?K<?6AhMWw^E||S&`'
    'gpvkWl2Pt>f#fw~zOEtwW=Qwb8^JZHOl!Lg)tR_&q++((az>LsIKyC|5}FW_vSfRE;}5m7Mbyj2$eoCO5bpNvYj8dWJ~%DS)%iH-v__7Ue6Pz#K^aBi@jnBHC3qH%P_W>jM|'
    'S!`@BdJggHO{d6LU@uk1c88{9$}4q=9U9g#{7=C_*qWV_E>Lc@E-uL!Twvqcn<jRc>My3bVf|2CFDnQH5)fK&!v{6VRVLj@*AHb4)yHuG+jID=T8)$h-tYMTN*1CY+~LAT+-'
    '<IyoMT3UnXMhr;-3;cx};Yua^z>2jEZyb`Z6P}oqUj5wZNpK3l17(UDg<zn7T1wuV#jiz<bRAiNdh--T7rRfJ2x)_9O-SI)%ALaBsG7O$9;4w>rG)_xSnDQ>T9chXp{|$-w4'
    't7CZLKvHBmFT*bOqU^hguMUyihx`(4>Qz3Z0K~F6|<1%xiYbSE8R%nAdH%CURB)wc>2>`^$u^xASJ$>6!E~!Q2)1RA;5QV+b3uFPV^Cz(iU;n0FXo9V3tKQjd-~!|Rlat#IM'
    '|K{5JVW;sHn&zk^kh#>1zuuWQa<UL^-W(bANgL3GF9ItvDkzTXxA$Cj6MtgsV&#CoNK;SY9=I2o3*xY(dzm49cwMq*Uk?n7_PPZSNthOF*>`kq@uvGdGzI8JW^Hj!9-o9ya%'
    '^^{YdtUK1j4#0(i`3Yt8~SE(l^sArxP_LMdIV_5_H#8r73W>t092Er%<XsF@G}+Kj>?%mU<>zS^{U)rO5m1d9EwnX@11C{;ulIm;k$-rv43cw{3htG<q9xyF{|4jD{=PO+1o'
    'Kk}hL`t7>FPuZ<K0b%x;4j56NbZ690pxA_yJq#W!41}ao<op7Z)7C@ybL6mYx!UceDElrB@SaNEzW<;|xp=tUXIhH}->Te|U|+10SVFrpzatFNl7e3v@ie{IAa#xe6Qt2?L;'
    '=?xegR!)SAWWT_SAHQb_ZM86B{DmZm~Z1E%);oCpj?KM#<WPRT6E6>%WA&($p$ZeGBzc{&8*z%L2_3n9~cW70cz~w0W_eVz-9odFkA#<?Zi4*kvf{MP9Pk-P?f%adr<gnDo+'
    '5prJI96?87IVu-Ut$>#%$=(&ShPCrYt(XuiDW8^M`Ky+I%S$%PT1VG|}=h8bC#AO-EY>%N4TP|VqbwtXIyoB9{XCFr}Tody6dP)ghIi01J4+at!AQ-(AV9+3Hz+dI^$U}U7_'
    's!gvxbz3FUNlT{C-bdJSMS{qf^vY&_&uRj-7F!Q3g5o$+pl4zww&<xro1q#;n~?ofZzgH_V!uJg7TtifHOT;=}_KEsf9JF%<vAcuE|4nolge0`wz9JYX6o6|GCPgsbfnSE%1'
    'Op-<p6m*lF2YapaXyP?od%3ki;O-%0T<h(FK0dZj*8P}1M<N!SdPBWUnhwft9?nwik2$r6C>M<lx*-!a$%L<5YVy@3;h{+x>#$0Zs4nBfAvNgmFCs3afH$wEr$U9cNj85DM!'
    '$h0@YO5u<n-OanWz)W94Xo1=O`f#^IyyJ~J?&&d5rI!q{OyuAmSi(ylnGvlm5@S67EFl6ETha<EB(o|<9t&wjlX(63Yk}Eqor@-%<m9BYwur{qBx+7X3m$WL#lbD5!%R99Aa'
    'k%)K)3y3`T#pZ$|9Jgtk0fGiXyjt+2snJ>9+M1w0eklvZ(la$XP%*VA-@9t?1IzP0!~M=1c7So?L;5PoK}m(k_hx`C^=?Q6gOsDVO{(<IFkL5S8=UrJ8Vra&fLpDz~%IiG2)'
    'z&rgQ62sPiz#NYvhZ~-&ZMdiJLw2?$LmE+LI0X;)mI-3&mCvR`krnU%br07TpUeNPw`w3|v&wI&JGYv#&o0QKLY5kr`c@1tf`+1uY$^Z^*aEaCm(qUFcqRKj|g6Le+K?=>MW'
    'R;Pj4K6<ro-IsI>nXKHQg(bF6WX;^rX?pYYfn)(i!4e5O*UDK%V=6fM(9SHEh(!ENY?=|{i&`QKft7Cj5VQdB6+>A7(l>IsoIgV;ev0+^D&7U3ahj(QCHEx)%yn*ZMohQIy9'
    'tL;8AvcUiPdl#^l>elLWMofX;+GorG^UmV5lL9Kfk4#E}E=14*So_694jN*6_9)TlU<2XmG?VQD(2sD$Jsk6-IUT3G7KD->c+6y*1(PO1psBSAhy6>Ha+Rb(e%fB*mhz)jX}'
    'DIlv>00HM5n5Y2&wsC;lvBYQl0ssI200dcD'
)
DATA['g.pivots'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;b#<=E?oc)U}Qd}b-3|cBa5nY=ZY4)sIlNM1Q6c9lNu#nqdoMwn<;S7hs9!HBMe32pBNzO2w=DOLgx(WyS+Jr!qjVIvatYWTU18BfV'
    'vw&kbS}QTM2>UjD}ckQAq%w=2y==+MDilUKV^|MhyQQ1^NEJ%#Uv2>&(5G(5sp*WdjL2R19B99>sg&vRAl!`hB%rk&oRwIAxcTPDBXO=lym66#!0c?rhl)^r*578P`QJ^Q6$'
    'W)PrqSA3$qJVk}wM3sp4lR}X_boIY6g4y4kn0njw|`rjI?D(h#ps7b2H<>1xTXpnW`h){e6hs$q;Ic=jt8OYnWsxgp=mQFD(+FD;S`;-JO>m&_8cs*81nh;G{*ZHD6nf?NKE'
    'e&x}>kOvYbs@lu)PkHGU_(c_|6p@)Bb4mVjO2(4*=vSB_pTh<zi?Z-hfelC*_PP<DrsRr%$|opj0}gajzqfwoTCCEWpTdu$C*6F!7$NdTVPVZ1bUAh6eL-qo2DYvB4auy2ja'
    'MIV>=y=5)SN#?oT-e;xbV)bnvx)XUeDFRjRaL+)FC<vlPCE^ZULK?0o!IX@Fct?FlaL|1De*d(qG&U(MlG)EX`xlW@3el*+ca>GOPXu6IdlXS+2QQ<kYAzLbD&=|tN+5j?C@'
    'PN&H3Z}@*xnBipB&~pzcsFczc-V~<`QEc)j8U{nF+N4-8MND(z9lBB!#LIb9*vAt!jj3ZXee~#_v)>9i0QaiKApU0NTA0;a@r5R&GAn|44R|_On4k@u$Dw3rQQmvqbD_T~ST'
    'F$hlP?Wz|GSOY-ngreJeq>4ku2V6>S$qHf}dY3MKVRdRdV*5K8Q^0apk`up`GH)Up<`zC$r+6O~8vgwf*(8U#;+LE9w-22c5+&$9_)^89ZS2FJ9^;L)+V$ixa7~_?>!*wAIv'
    '9!#nC3c+Ri~ogWX3`;(~Z@|7R$dP9b=zX(Ku(r4dgP>lxSI}4c8pdD?fKQh|oDIMyLDI9-b#S^65U_UrIWBL*)T7!Z(G-(X=>dU**XaeT&?~AdAnN*DC@{cY7fWCc1jd8-Eh'
    '|ZX-vCa?zh9qdcD=UjIK?m5)_(YijwNDxVj_vi+L#w-G!CSAWb^cO`cFr`rr^}225OXFGSi%;c!7_OE`G7-*2x&vtLHnz3qc(Ww;mP5O{FAMe(*2!GB9m|J0URUHbL0p+J2O'
    '`T2lrP}WL;yBKmPmZ^~uo>63ID<!2F=^V$6N>sHFRNvHFr36j(w!(+b8SQMCpbM->)3gSD8vQNz6%0JZ@#v674G@7!-O#gZ%*%PNyVi2%FNU+P4>)QuamV(LD$D9YqK>$mvS'
    'IxpjelMWga+#%P7?hC8Lwesx^Sh_j6j$vuR5Y3nkJ!SHyg5YqWhWO9!YQSutuQ>+4%ayG@(ksX%lvJ7nMwc7M1a&O$#{eZxuDiIe-C5pDaVJu|)Bgfih=~N`Z4hg=eHltvGz'
    'o(=l2&cW8P$cR=<-$d`%s<0t7Fh7McH2F?QOM~$~I}5zxKeWv|`c1kBp)U*K~iGbWVbMOxF;z_=`?5o`4b4!ajIs4DgRo3@=s{lIWH7-Clsc9S{a&Rzc%_ynG9Wvt-EB;;nd'
    'lt^!kZ_u}0?)%Gv=t0$~jmb*juIkD=z4ytXCkyd3tS?L=)2kB)oW!MsjR~>Q=z#GKF%}hKa9dAus^`23wRo2u<Z6DS9%hHK{UtW^4AXQ(WIR(X163IP@SqeCBH79DZe=*9)T'
    '|gANh$kYDh3+4Z0NXBTG$rLYsl+sPL`15ppW~ru4tE&1MCQ=-63-(;?O{2=8^x@dX9)VhYyqf!@*D(^aKrvDRY-^_zoyWKE;JKqYYbl03A_u=X{5sBw;nYzm%`8Y-tzN+sZ5'
    '&*jn>2q4P{$wZPT9Usu>u^r=OlB4-<JoJR?M1RM1xAQ{^AW&Q!cP2+^iVf=UJSEA!MvhYm!qqT{@2@JsBZ#0hHg7gg}Mg6Ia8-S?2{3YY^IrEsg^bR3~4WD{t=>(T#pz&Zi('
    'vUUADjht!(PDI3IdV5%M4oWLYRHBtX@SFYuiR{!rxA)x*OL&nxle?0lSd#%enI%@8-V)pRFYYElzH$~Z%P_j#aJ%ntwfQ)&-kiZ->Sb*a2J%RZ)&lF+27<j_I-Zq?EOB!uYE'
    'No8E%XJ6-Z5AFg+<v>Gin^rqgMjPdi<+@;DeZx6_QR^w+O3$ZglyW_P?tEx~~WYbU6;T=I(9DkewjZTl?Ez9j?_cZWOd4_t-1yl|PXz3~8wefLpn_v5#Hhi?AwcA0dt#)LVd'
    '6Ta-CU?DboFx$(N4u$r=a`SilRh&!E0IPNL=wZ+j<2Agf{`vxfJOC{}QdlCF4(pL1cnqQOOUKAjlcHE6e%swd8PB!XZDLhHm=%M~f-44j&e>KRmDcW&oJoazZq7-XZ18ZQ1N'
    '6OIAc1FVqybIjq+x^L4&PzaQVGtq@c#%D!tPDHM;??hzH~WkW1l&p_G>m|oEuJowZk;|S2WXTqms()1T;QVww+xTIgP(;phw5%b5N5ZD?P5|b588+BCC3r3yg3Oo+|2lLN|#'
    'sC%bYW=bJyqc`5nm92~)GC4FHO=bZ5dkpJIU!s0m7uuB=Ppw4U`*X#P-F#XaSt!Xi|L-L-7{akkp$^<~%>H@?X0V2~0r!WR+6D0R2Am^!V2iS4D4oMMP+Nt8f-?;^GQq4u16'
    'Heo__2WVf*i@vY|C6$hbi-5&!$sfbDz>=RKL4$>4O46y!vP<LG_7t1m(m*$gg(w#CQC%coja>Lh$&vH1CP1~){#*QGz{Hc?*xUhaZZ6KVr*~<^@LF60E>2G)BFxk}j&xe+RS'
    'qStuj-AAP;3v2bhZ<d^A-W%O^1AgwR3cDvu7IOHf<wHY>+_g%$3X=jQkey8J1(IjcO}=nIUNxM?kTA-OlIWY!w?lVERx&&dfePMoD*?I%z|`vT)*)16+_<|ER{~8>rlbxtSs'
    '`^N~yuHK<HKxDMR#MnKnzfLK5SYfCUOa4eWo5<4Of*gDaa*inJ3?7<^d0v8v>^9K2ff3oZd$ev(2zYfm`2l>3dob}i`bZ@?UfnLPJi!I7ClHMBRz7$><SacG`;41s(6kxWTI'
    '}BPekP(M9^idXH{;nOSQ*Lv-a~0wBWh1Ya<rVC&v@~2LbUoI4r4FeuAC%L2>G-Sv)~(JX_!UHq$~y7Vqs^M$PH4a!=$ESuDdFV1U?qQXT+)Zi=di#{7Xv?OL%RfxuVGs2;GK'
    'vp5wGCL8*eVnNdl}q_!5E<>0%5Q29XzM-u|*<`D9*26P*uXQ$YaEMf;s{q1xvA_%QmwZ>2r<1JDl+F%V&0zGp}=F9PXG52=Zwa$*mI_97`Vd|`qFk#lj79Nz9t@^cwbdXx~^'
    'Y9)SGblDJ1NNvicDFjV%McoUD0}$_PbuipWsftwMcM8fWJt}=!!=Ij$;q~MHRS+)tS*x}?Cu04fe$nqs*CEDT!NXq*&eCc8h(t|$9yp5V^Qz>v5~s_SMAipjR$yuAQ}aJDn!'
    'S60&_X-NxI0yXr+|lxdt&+Z%?2!EBAJU4Fjh3Y^tM}AF<nEf5Ojme7Dgz6J|1C7UM&-cn4t+Ru2Y9z$PZ0#eCVBMMOS$a9cRSn08~u>i00U8nMsxuJu_>r55}Mc^Ff6cJdha'
    'HL9=VAoO1i|#ED6oyY!ZLF2h0~styuzf(p2bEvCNvE5Ex$)?xnJgK=<uv3|k;d~wR%%w=XdW(s!W<3<n-#zvgNdHSR<Y$!(Yf6;Gd6Qz3+=x7F7Hl%%+mWPhKj4oa^OxUFNC'
    'B_U(WVD_^)GEYL;bwXim`C1QeF28CoXW)`+CTi$&sQ;UAKN_2tj3t>hT7&Sks>xR;!v{E-EBJoI|vi!0Y&mApz#A&)8?s<XY1~^#Z~Ir#er?>6zVRq)Dz+drbE-=-d(FOhDe'
    '+5-MB9;g5+4ZKmp4v^bwQXDQoc2FV5HFUm0{K_SyLkaJFAM-|)c2k~R~B$luC(SqDc$mGK<#|6tSw280=0oOit#k$~hQ(T?@q4#eZhH<~QVQLcbnzteHVsL7c!*#38G?z84;'
    'f}`FK@57{*vniO1*Pr~4WguU=Sq8y$4sc3`{It~)5kFzIF$?W$O>`%}e__;nYh10)*@ERrva833+cQPLMarrr^(h0UOjN6#CSmUqRg#R?j;L=^mRH6A_pED5jM1Hw6mY`|a#'
    '=w{+m|ZAO#WX#2!Z4KOj&h;7suxz=#TrCF9>+%aAaUHWZ{Y*7hYr+C@Uk;`yH2%*%hnk*#?7!i=T0-eEeM**Q>-m|Bl07!x+z$bf6k{2tg#?xG!%^gW}#e@=L!eKx59$y#^6'
    '-R%WAAGm@Ojs4S`!>*j{3?$j>QXlr1;?~ZkIIkU^pMMdN4-d%OBXq4gE&{IMZaRnCUFc!T0mJD^CJ=Qd+X*~-gn8eMa;pm(kPwgk#fM|zaqP%bJMCrT@<np^E>esn+w_(Ln1'
    'amYFx3!|d4d4u4c>SY(da$-_$<HaeKBI}c3~cHiKYd?hGu5l%3xLC47lp;2vh$kR^+ICSN)@L+(SB6a;uYWr1%#Os%27TzZS?k+YE~E$T)Pw3lDj%erA>`%yW!jrqob<P4?b'
    'c{#MPp*B-3}Me<G#sz{_f!qFVYJSg9@MK&#EIrt-OgTz(J)&Xr`(0&-`p(Pemdf1}5>USDXN!gcD-(EqIUZ|&mD$~}r@zqpJK=}<}!axZ@(Jx}2w7*5()xP0~ouD$SGWhX6O'
    'wANa@xmGlR2$-NbCVxuX{JE|8oo4_>!<QXlspHJ;EQSBq)WAxHaDnCnlvvEeGiLKGmN8Ji@$`pcbLbZzu%HOoH}QEBCvNh(>lzZzqqVgDlPE_9E1Wo{O&Cf%H>Kj#VKU5B;G'
    '9T1J)5%ZmKHj~`9^g2V*EnnJygs=#WwG)&WJRLz!`GdF$b{HA_h}n8qF-=;!1$F(?}3DKQ1#%7d#ZOSf3$qnXLF*JAtDK0e_XTwY%)2T9Lz<O;^`qeeI2ClZhpM@^SY+$Na%'
    '`xekz9Df(?Y9zBo^EIZ7lJW;NmBly`>-}mF(XKS0RB5LA7n9;Ka^*hRvUlmd8hR>0PIS{4aSoFi`u3yXP3Gz#%qA6NHR+r&SAYLg{!nniZoA!z##|1jhGJ%L^M8t(v`=(mpl'
    '8^{DJ1in44D$i1VAbm|J<_Q-i5%*dF)Hu9E=z7WplW0J%n$Lezv^Ja#V1A5A|a8mRGw0l`?gw5?lmp?LXWQd)tmT<^#JSMs`eB*yp<v(_;dq`_Xu1WWk5001(JL4GEAo+0@t'
    '6DCnce4p~L6^W6&J>J+LGLQP#7sAhX0DBVA`!eX=rt8bX2S!sV7DR3&Ngt(jO%T_){f15*|N4oCtXo8`7MitJ*D5i+SMcR_1+<@wh%H5$H%m`TLzM7sU|pZlgBGfDC4rSiPM'
    't-gtxKmZC&TLHw_FIlZY%!vkx_>qReekRfDWtX~B8VxsFI`2kACSR2|BNk31!gSg#tK^0CAp37md~Nr{Q;j{KFLu5*LXPjfE#4POinzaDL{eM{U%14Q@~X~}Hc(o3llW=mk6'
    '?lm9)Cob84T{~W#-$SqAGXLRH1T?W6aT#>iU4qQSX+OmC+Wvra}ol+r_^Hb=%!id!fx5wT3U2nUcMc3UAU^2cXhF<+&T=_UoRFwe{py1(_7|WDT+*vOi%`?_nk*stUBRnqrV'
    '^i5c4nYH%lV6-C<#CwM(-#S~=%U&kTeA@FaE=K$^2GYgx#8#}2N&(Cq{k>QP%h7ymB1d&MkulmpYe7%r=oo&oB-jp@1%bM$I@w(s7b@d8ca7jw#Gjq`yT5D2S@4^w(EP#fN_'
    'G8ScNor6*9Ie7~?nA^U<lb7e6?F2mM`yb|OH~~GuXI<YkBU^bLZMrGbpC*i_p=Auv9`@oz_~2rG<vT-PS*{wJfN`7N@MA(3+y%sbh^}61*sN+>V~Ov{es~?B_c#*Xy|QSYbu'
    '*FFw&fRaiw*-t?t80(^fn<1^0H)Dw{saQ1LC<oy(02jN=AqBqU{?5^%G|-)1kS7oTB(X$hpju7vB1>xR-c$=>U7-!YdZtl*ID0txf%9Pv3ul$ZKfZ%7fQlqPpKO08p~SC2N;'
    'tEjNENcb;o)i;>U4f#P!DUddH0AOm<Kin=T2Li^>i8|gPRFleM4Nb(CwEm{wj#dY<TxlyW<9fZ*v@&$%%nkfsr9P=Y-Pd*HyV2^T^zW957Xt#mIE8J*BbwD(60Di)yzM-9Fk'
    'K$QFv!^mu0e>UDK42@td<or)x<~C56n<RhZ~{2*w622zU8JYW+C(%+Xuwk8Ra(;KVcvcNc}6GLYUWj`oPqGn<AE`0w438d4ZIiW*|^v<AlsMvzw8!9>_EX!$@?<Ja6einYVV'
    'O0(cwP4NMh`;X_PwO!6z8d7w5y`taCcOhmbETNvlA(oR26$;olUv_y@cPWoCj(ZZDHXl|NsT7&c94*1N~$k}a|@uXj-s>av|4CZks;1GTyV1kk?h#>bp|78?KY-7X@6uB$XE'
    'Fky%tJsiPF=kE{c2JKWs@#G|JT7a0-JK92VO-#fJZd-M_{Il@?_HS-(}TVPN;PLsDEgi}?1Lf>+*blSeYSB%DB+G#_K2)<aAsO1gBd>^NNU1f2`|<ef7xghd|c@z0kVvMtFE'
    'F-t_9XaPBi9S-h&1OmQpcEl`TkiU(y_6Zlzho=@l%PtVZ9RF(2NBd41j~I!@y6SQ@Clt4&VFVc{0eNbZ3W>bytK-FF0AO<ZDgdH%qXipB1Ck-?XCDSvLcD8X0}rISjfM2Fs9'
    'Jj=q=4d@+_7L2s5-R#&ZBS#rW1=}~ynlh~CugGi)vML<R$kF;t*lC5ji3w}oJ0#h>DpxS>anPznO^kw3SItZfO>Ys)mu&T=fr}PSRorB&+zk8Ne%*qUXsG~(WBJ3LaftOCuq'
    '0{OVldM181Mlf5-uwb%xs2RT9M>29^4iQY0Z|-bR``i<GDnAE7vp(aFBl_;R&hD4;0O|<$3L=VXl~aqIz;_0AqlP!M%JbdNKOZV=2RQjksrKyTqrrHq0daFit}<EdoBUNL6`'
    'qdn~fb(RX1*vkaj6uKQ<JjZ6teM11V$%|-wQ*Ayk6##wBPdO0KXIH0<YULB3N>7$5H6qPOJB{pSH8L+c;TRVUW_7EPp9y<Y9?*o(kXZ{G9h?GQLh(iPV(1SIZ!xg;lr%Jt|+'
    '%Qo5_d889gUu6<3XOybB9OPWB5OOf4$f&10t8caH<YVeW|N{GM`1Lw(=kN0FBI$yJ6ra(jkAAgsRb?CyGrDe{scGO9t{~2%pmmX6#t@sL5=45ZWbp4iU4ZG>hx_7LTM8l@IQ'
    'oprQ-})5ZIUcN(3ywiX!)2or+uKmTat(@S9uT2a{PUwiKl;G==DPff6ZIl?nO;ksC0nd~jMxuAEo^soyO^h1KbIeft`kWGn69#RVzvcvpNVQsnmjJVO(~5a=lOLZd0R^C%iF'
    'q{fOHZmiD^<tauS<$~i$C6Br8JlwKJwG0-bfroceY(o=_KmNvs;fTEFqM#8cF&?uv^gx~zandosl`J)Q3o6j#!bf-(KiMFK8X1bvAF8gK_<s<H(dOA|;%dG>?-{s?u~DhU^h'
    'vPVLcHazWtdp&MJe<Q3y0LIuZ}TvBHsaAgU7{^x%?G6BWA&ndUOx=nCaPDrLi!x6V<F*a2Ml^4W#GQ=w*P%`W3I>BEjQsF>@dq1U}ro+zUU)Wz|%=shq0}a@61qiGNn`6b@R'
    '><kaD;rvoKtbb-#OI;%?A9`ZhBl-GwvJP)VtT0Z(C5IX-FKN~1NtvL#*?Y*e~RszPknJ)YMt_z4vCHT+&dxH9x4oFtx?qWOTX45<tulxrKxo;6%t&+4kA2BJeINvTur|g;%k'
    '|t9p&YpgxMnM6>$gU=m2D8YCMnRs<yGzv`6a_MttSmR=Zsoeg7UKA_iW!+X7Y<HFHui7`x*gPIzGibz8&tMnc8W-!6SpaV5GCzJ@#f>%#b()@us)bJh+Ih}zZ#~x$Q-V_#!('
    'qAC+ek=F8Yx)0C*{zW{d4tNi8JSh4Vs5_EFu{sR_a508-cGI{jF#08IOH(-^WrpGSi30XG3DnQhn-N|(S8X3Mhjb$Q1P{k<GD@fxRg{^-4z_#c7pe((WDs!=+*wt63G9z|ih'
    'L-gk125g~sO>Q?o>dMYBj(Z&cP&$%HRFA$7k!1j4^gjrw3ZyJs`R_2|0q!FrOXbN3!H?Er?cJa_`O2V&d7|59ilcR#+3MyCk}{e@GdFh3(+juv?ZnW|u8+YQApL(1&I%>r$G'
    'c5X4b2D8_Gz$zL4>h9P;Yx7uyrTlb6Cs|!F?v^O#|ABR^7~BA4@6z`AI~`ieZa!>^tbS1H}zRp5VT~<SGedt~EC}oWUclJeB};JKCy*jUgQms8xCJwQNX5#g%2b9{Q{Dg;k}'
    'b?9#Z^BTd&`23X9oJ_|PkqW^$rQ3vr_dbpDO8=(CKY|5X0l-%2Na%TBU;SrSQ7o>}UHpUDO1#|+$a4`vHjXXSwE@1TH_FAK$yj0YL34!mheDsDoOzak$BS1G)a6+rlNFVt9;'
    '9dVmX8y1QX?D90c%iUnMOU_6+b<4C0`EmHVW|<^9S;D_meo9O86%>-tf5VD!3%9$Gf8`XJOBqY2=#QeI%lCoE)HMKsTdt!qBfP>MpQ8VVvaw~LE4&E7KV*4Oy=bXOTjH1mI*'
    'Fq9A`S9?uM{2pNZUa+u!<Qk3##ne`f!+z%;P~=WLF3%4;=`r{ZfIvG_MZ75@N^&`Ahri_#nNU^7U8n$iBJXu_s{Z83@oNSzN<a-@?AH~dQ6K^DHGO5#%ii_|Wxh~OCHU_1w4'
    '0vuI9PDz~0ld>lkdLUwF+1|iQWR*wXxu%!O6#2S`UW+T2vdCp~{gL!9pMF*Y^VYgIwO8b_UAo(IV2v+3rkz>G&?(N;UDo0qyK4pHb9FrLv0@KqKQGW+bftWpa$$e6hR5qBQJ'
    'Nlg&j9|4OLV;npm$>H1(B)gE{!1|Pn^Juk~32B$*gQux{X*eaqVEk7Uf(`g-^?St%dI&qNE;O6RF*Rmcmxu!#Y+}A1-YG>;`RG{p+%3Ap}JZu_ytb#}17^;PLH5PM5c&VSp+'
    'hts5N$St4&V7+ip;1omdcJG9Me)LUCmReHea{Zc)cXWpSW*`97xNczXGAK!=ME-*G2@<qizg{OTHi69YpWCc3T;j)4aIMf-I%1IbN7xWscuA1+~LfV}-|6oZM?`4h^rNBYab'
    'i}0eAh$6f>|{t6`}!WY%m?+_3!gH)&eKUH2>63t5>6+H60QNStEB`L3V|0%k^n}MC4lEL+gsq`(u&Vj-ChlOJ{F%Qe~YTi`CP&lpHn7@foGX9)=JkV*tX_@;uXIWXoW2&lcz'
    '$?S*Zp(Mv8vysf{uDDV(o%Lz&K@h4)N~=YJzz@hJB^))2Z7?j%ulb*&r-!%h1Eas>99s7+%S6u%d7_9MY`e8h6Rbyhaz9wXwfnF|eW|LD4_c&*MI;A?U>_cD@YR$QI7irl%Z'
    '3PsG1&nz+>_bgLejx$gAgX5LGt((=%V{TtmSvCC+)x)8CYpt8vQ3Q?qQKm(aIKqkM@OQY(sJOeD*PG$2bi)y%ze0~`tUa-V*Yz}oM0@Xv3)8)Eg(`4Gr>zF98GmK@(t*bSNx'
    'N7)_wRJ4mI<?*=S_Fz2`^R+7(`xD>Mj3e2C1>GuW`C+Mnaa#cgs4ISEQUq04I4agrC&RtAOZ4K%Xx^8i3?F6?(496K=45AZ0C1gvUmrH>ArxVgmBQv-v?T+)rhMTT@vv2Kvz'
    '1#;8!Nu}F;2S+<L7r`1p6lMxK{OyrYLVb93EAYZ`he7>6)t=P~5QenEn)xpSQgD+d&!+E92Q<r_zD?ON~v?4&n$WQg9Cf?xKQBtm3?FR=uH71pu(@unn_C2cSIC=D<1mp>?h'
    'twPxcz4FSxeV9S6kd<eGF>@<)E1l!$y4{~B`qIkPPgT9%YdZPOv-O@CQy<C?DAuc8SfD&*qDNIL;C?_QJ3<k|3Hk97G^+dIvcMU4Ay-!jf|NwyV$k+>2#B-14n6PKJV|_F!J'
    '~~+EZ!eh0{nooOksu{G_cDttKAD#S{7Tlg{1<581j-b`zE(=rjmVnOll(1VXpAX#5+Q(2iFFh&Yu7axTGe@oMmt1%y2kdmvBQ*gv$vwVJ1XHToW0HjDYwns9%<o>u-g_n4w-'
    '_WX;{mts~5spQMp&z(DJRkV`+d^EK9KEY5C%-Po3USIHlZbT~>E7)p>dLolm!l}{1TOX2p{+c9tHzdo4Y;qE;J&thh!2oEciOaQskE2yDV$(R?ndS8ZlTsJBD5A@&V!sE2eG'
    'QV>Qn)K#c)=#%tH51u3Lg0mqM3b_)p>fcn0wMqGP9hWgqqf20O)h~0)@&EbbtGTA-dDCTbCGN3_!SR(e}%Enpy0kOixAk%`5g}ttx2Q48>|W<?Bs;KwMz%CPki;5kOJp8L0R'
    'kGz*M`<3DiAa|zFK#Qg-@{XBp4P#h1+8Z?jHx_==nBP0O9)eBsK3!giecU=H>j8Su3*Q*^oGrdcoza}j4cE54Kc%{IONY?upXk>j*Yi_2YSzdP6ekr@r83684|3B<`4@3#pm'
    '-<5dg}(EbQf>cF9g3<fW#m@s5VxE*_B=@HiA>NWyFzQ>fUp?>RbAZo&k1!BI`kk<OKnFng+C1iXYNx(7a}!i>>2<X0t^t%HP<5MMNr^2Lp+2wE4Sq)?k4B2jA3DP*BkdraBn'
    'V6l|NjnUJ?lAq#1ye1b7w>m`j(54Dkc&ws)b?W=|wu*UM;5Vi{F?s9g7SmZx%F-W?9#P^WF;$Mm>DbgFE}9BH~Gjb6jq%t8rqXo+Z!2!yrO3lrDowdAO(v2gI9S_GQIaa3a#'
    '{7D4obXlYjLmydPq0J~D$aVL-1B0`IT2B8&8+~-_Y#Dm|U)ldvV0{Y=>)wqOe3q2WiQnHkyvj?5_p;0E+Kk!#_2qQbbTgd1uS~99t`}VFUEH7|s{v@wntDKwR_Ki0K8#zgG*'
    'K!nrfUR$#!Z$;r|VGT_=$VS9w=g=)b$cIS=oASsB@M-3MNS-nL4yO2!oGluK%SCl<cPKk4B+~tU@fCq8d0QN6_Y8fx@n}R|?4SnJS|aFHDcUn4qNI++#+4t%jn24F%Qf%t^{'
    '$TL49YdX6!TLUPBTzrLV>ao_7DdI>T3gS_rSJXVk<SJTj3`eVh81a6&n0Exs>=}HNeX-od_nhfjYNa&9MNN+K*P-ZNeXG!<3GrtV1KEpF+ebOff(Zt&UD}UtnLc0B1+uxx}m'
    'c^b@a#_qTUw+Pl@V^m5R3N(*aJ};)pIk_5s*lF!pnPnhny{v9bIe3K%1X_sJ!9S`JXobYV{RtRCFMrOos?}}$GFQ>dTYixu*t<JcER?GI5$$jq{<PX)cfX(&_iq2OE@S#2{)'
    '^~!6OT&;u71xyN3i<`9BWHLnGizdGnF8(+qZEi0<m9rG`96(H=m3a-CumBN@mmz)5dHN*i!6eQ|$J6`dniyNZph$9+Z{Ql0tm&;OlqZW?w3%|B_WVi;tC+c+RrO<i`3r#y9%'
    '*a1FG!|L`Hit5z&<9++sOgE)g2c%bNysP5LTyc-~kO$g3P3$ft;Lg!Kck-_mtrZ=vJQyXYPXK~)i_h5;DS8?WG+!q)fWCeRSY>p-%$|DTQj9uw=@Y^%BH28&s@x4xV=kVzL|'
    'z&vJU88fF$QhrgTtw2mzB{gI?6l=*lKlgy5g6Q0Kkimr76>}GmSxM@B-C(#i9i#Ypa-@D5F(2I1KgkG0cvZ{imfjB&A@i)1FZhTta=VhlucEwxcbFp{nn=em2Il#a#Kf^})d'
    'JSvYEL(iI310C-5$(_ly}{a&X&>!TDv)i+_qvfvWdcn%s<ZmVFbn7ghV{d&6>zzT-k$;yc_k5ybrB!C=&K+|N&G4B#jczZ92#NHuc_N5wv$7OU0PE9D0n8M*y$GUSBys-FER'
    '}9V+g!oS$mVA%xO9lMZza0wCT!r;+Iu}jSh@H15T`=0(Yq2CV9t+o3lW$#t@FYpXW$7s{ysS95{K#qKLB53!7S_c@%pH$1Sz)-!*kA~DdA>eh;**z41CRx<#AX8ShFsugXwr'
    'cK)4Z{>^*k)08I#pWqJ2~3f#DHB25qr49m<F^!7M+4+Pvo<`&d=Kn6_V2inee-=s}-f6+0OP-Ci9LfuZAnS0)y?V`)BLvN6dTc6303x;jpHU}v{QZM@yJ9YD%i%H-#&i*ij1'
    'i;@12#%QY*!1NmWrN*Y-b@cuS-)hK3HN8ut*DJ;~QV6TL)7&?w-4r4Jg=j=ELWe@N{3WA)#JWdbTA`!aHg9R+^7|py81pc5z3Q4$+&z6T(AONC<t68cx++~fKR&LgKR`bQeZ'
    '&LybI8nr>^K++S;dex{vAIV$T;Ae;qZ|XtXGX@LCUB+jBUB_vA-b9oN0-JFOZXxHIyAsh6;qp`-X*cwp}F_g6r>XH}jYgr82FlZW5>B@3A<NRt`ZY+}dLIc&1{QwFL;83qH7'
    'VpeQ4BX2zxK7`cQ-d0rmew_B_A-Ptz#<TI8yI(Ol>m=!KX$@;|iERyCEb2&8uZ<EC8Pj^Bf=l{Ma1j|Fh)r^Q!I3!%AFIQlO23+>#CSY|60t|G7#tex1Ruu_$8h&W&&<D1O7'
    '%COYfTX#8-|y2l9E*lj>hzZ_i^SBS1L&A1I8!0tIn!rDTr+Ogjgr5tewe=Bw%@AU$l|-)^`eD&C8nwRCm-4Rc&cc=Smd4XY0K?<!O%~2*WSDU@Y6miuBQM#buNmEB@M<3A8g'
    's$(g_~H<p!=S(L7JdlZ|G=I@A>Gvhhq@(DCQ7FP`c@_9>Zd42O(WLx&apS7@far<<$Bf-wxhwT2*V7)GARWb{8)FnTqZKa{Sd{rWUyTM_dBNTXot-KGrzYWLtYPC*?>l?~&T'
    'Tlm`|#o6<L({U=6ebLp#ggv7f0PdhsMh~kz-qkvW$na<|fw^c|rIZ8OFJYV8@)kNSYN3vogC&a*K{Pf&?6ePX6y={g8u!J`m)lNA;ScLJP3Ho3-mMHgl2R!o7};*8od!~eW$'
    '0oah$7t`A7RcT;Cun!n2uJZcu2P4XQ)Ys!x;x=rh474#5T48;|Xv(<?tn)f<9YLOMgJ5?aOIZ!~A`#4S)D=nn6#iYy>Gc#8=Tlou6@WHD#Te^Azxnh2txwO){Zgy2iX+m6NP'
    '3n2Wen&9;5J#Qjt}G2`AeZ97sYvWQHC@H;koz$R&&3UtB(@6?+Ey6vv^-QmV+v7Nb}+$gs#9^1|vm-fq<+8farIo?>=<JfP%=rYjI`}c4%tnDpI?;W)i`?2_C&PnDm+xOH&N'
    '$t492}N*f-||W~gq1Aq3_;RG-bpS1PPnmhaUN&9{P90t_;5hKJ7Yp1reuc(-$Eexac&rXnHVf}U;!OZsJ7p%T$WpG#yRa6;KK~G5%QH0@Be`%hbQalD~97#C7vh+l%vHmM(|'
    '}yVS(9XcX0jZcdiE{D|o+xk?#28m9lK*)553TnsN`PVP9=JCq=@u%+tyH|4+g*Hn!9-bzNB-n>{>g8oV=LXDt?-(Jn!>5<|r@mf2i%EU~$WL<iW3D%7uu=*V=!#~s-{#K)K|'
    '^4?s}xbw&2<*25$nNxFe5}9c#DaZ_pRe3@o5;qb@^fg}xy|ERclWX7jV%iUqo+X9X<1Hirc8v|6Rm4v8Kdo)&8j{G+YSn11Uu7R~bWU&wMm;(JUo?lL{G6Ud|EC+$^gK&9R('
    'J(%iBn~YGn(DoMh#JBc1PSX!r**J)>yfV8}ij*Dt%5!yLiGfU%N;BxN~}8q56BJFmeC+aj5FjImaXtN9#)dw?kglCV^T@=w9pG{f();WALiuoUe+*=Z3KQbS3~IlUWJDbvB+'
    'x1YS>Eip!4gyDPS$z>0<EQzC?cKx#{V{(kxt(70M3PD^jvdOMN(i9|C@ohxB`#CF$so)_6+aX9`jYnJ}q#0n$zhtpzDW+@l;W<NdzaeL`C<N+QkHHR#EIa$*meyxmAPtuq@F'
    'yfG^^3Y7N)WnP!wl@dXUn2eknqpEifUM1n=xXs9_e>jm-o{3snCQ9LO+7TRbB}Gl0Mc7Xkp(0y2Mg}$%i8EGHbk>`y$k;FB$|~}IVZ!^sHr)Ns^ynMXV9-x<~Bx#dOT7VV}u'
    'ZgGB33ZJl@Zpkc_qM{nsS?RkY2h=g4%(XFFa9F4x4Lgm8P;!XP3XJhc$+7@RR^l=S#={)L|-M>2UDWLKYe`KdB%<PS=Lmpm5^mTiHmnXvhx-nM_S&6GTzNM<~(SC(6ACQ^fQ'
    'VIly=u<28q6{)uK)60V+(oy^R=d)^^0VeeUypTcNIBDP;1b0H31Jg*eR|pS;wkhj7XoN*7k!ILGb5#RuLv4`ygXnhZrbq`2&2=|YL<<KaXe(2?eew#DcnaL6-pE7Kbi<zvTU'
    'GL7ywxiyjt*1X6@0OZ@g&?O#{TCg-8%DeuEP>y5?v6@i-p`(0uOBqc0$L>9AiOKRJ{d5PO#UQ9S}9`nACm5OXc@nFNakxI@6K<1TT2v{b;&Eg{Z>}S$!>|Jb1gGkGu`R?jPB'
    'A+DLGT;>zOZ-QKDQpET2-C5Zdfs=3zMu#`l1Jcf7KZB8qvDL7v{CK;2jL`f)9`zm6Q0{tqd?|vGXkJ*mRVJ0eQu0jJ@ZLMijfDo%M^~B@V&M#ibn2BbB+OlTO58c+$I%f%RM'
    '#3B<c1RUpY3P@f{@<a)2`awYA6hfFn+zub9GftwVOX)%w|yO!SWAsqVzR$+=Od4tLwZnlxn}m7wcA;}v)c8u@-5YppU44~28o~<9gH5uxqH8Mq6~Vvd$)1SZIzeQ1vFJqnA<'
    'i)!+COkPXh5nKgmZ>8pAUGdKZ}5W#3j>g&HcI@<vFSw=1%ycr_f5W%Q<t?X1VAYe!#fnECD(csKo^w4;OS8WIV`Y48+|<7U~8ctJWnKvTc+O~kH7JOs7evU9tHEvomW=8)=W'
    '({<lZhK|bFx4+Ba7`9>*TFKrnmeL%Ip-L?BQgxctcuH@Orh+STEY2_=)6T===>^Zt%0NqGE}_^wdaSoQ{-_?IyVh>?I7x$!T0p64;+^h-1>22*bXGvM?))9_y~|pXj#XYeRw'
    '1ry9|Hk#5s<jlQ-dX7zMno77!^Je$`#_mkL`e&E{9i}=4l*|Ei>9i>*E2d1f=-K3xk3Zs%m1+1J3noPY;bz5c+IHZvhOlV}=k5rXVh3OAK=Irs=)os>4j4peuW&?Jcw!1M{S'
    'iyR`u-!|WA543x8znWrV*L^AJfN-&xr0H|HeP%-zYyT)_J1xNT4;}FYY$%**|F#>hjJcMMh>>ZZ->g!A*^(rqE)h<Nga?ZpF$P+B@*+M)(-?&|!CPOm1dDLMZ(@Y4o+E1%IV'
    'wU8cWx*T30vV3frt|i<=x~{ZGt}^VVMBVUEz7psP6w|yW?5PZm#Du0rpwx+iP&BH(oXiv@Q<0x<we3jf?9(FoyK>C6yMa7(b*6J`1w~yZ%@KPTKr-gC%zR|0}FTJN3#jv%5v'
    'Tbb~`^E1W32ILSb(GHv2m9VmjxR_dH;&;L!Lw)x`?Vd>JGBq$OONzzYre84CpUpX6}CTbmR1KqQz1!^blMa8nM*O8Su7G!~xSz07O^TGHoZ@PBe5-pOlmf%F+%t6Hi@$uw#-'
    '_FvqureoTxyVuyYTy8?aT>qp)v*-p8;jVz2>djJzno!d4sa!Ms5)~RZsA6u5YXdo}Bgeqh{Bl8A+Wbl-d;@?FG9Zw~t*Y1SoR89sE=^$Z$OGZpIu*V6K2=B|+vJ65ofq}0zL'
    'YCL{H{sA*00D29;ArZD}>z{LUbv)Ca2+=Sq5;8p~-I%9Qu~VaJ%L(Uo>m~I}ZdgzfDN*bUP4!P5?Ct*y;s9cd4^o>`Xeo7@B7K1W@ScN)r)zNe6ui59ahk(BNC$<wct2c+bO'
    'm{Ru$;nxx`tfww`TlQu{$6cecmdKQrPM<QYz1O-(02k+W<i78(@7g&cDhs|>(@^I;`51`A8*SNCRH&qrng30D3&7=D?jfwBl0ep*MwC{y!q$K@*q2JkPiNt7r6)ei<><q%#9'
    'svzUY>>xr`3VJ}C~SmmYrX!CW=Mwb!|o#O2|e!9Pa*K>-p^)i$GqZB%-EXsQ)@=kY|SZ>KIGk0k^rd1G=utYX0b^8o3%`$(0><Yc2F7ozbtW|g!i?5ziU^>Jg=W1`oGZpP(B'
    'U_l{Jhr;erf&Mnv#JPtUZP#0@bunk6qdT{+epJ`$L75~dAMD0ArP6y)f)pc1*&@5D4*KZ^})A@E#IURIIcNZQE@CFLcldg@R1V_6Z2XwaChIzbK0USk8M+VAfWqh?+eVKc5M'
    '#;>@JwCcbWC!lquQqcb9`Wm6aecP`>+Q?IpOyPxw<hnPUM@i+!Ib1JWgHip7H=1I_7AGbCtCmX|fP%L>fs$y7Dhkbk+ZX$}U*#2T*RQ-%7A>{y6u}d>2*6qN{DO90U1o_e=E'
    'W_X$I7;$jzjSb8tFCovqe+#?DAY<f(aBT1k<Db8zK`tYPct=p+XmS&1d-tmNHejtzJp8?PZVfhSWg7DsIH1jp>q8;o`7nV%aOGe%dI5DY8Yrb3*e(EICCw<Af(GDtd{&yGXp'
    '(Zv$VYJopDc(S{3CZ*oFI!p=oA8dPkV3=fRZ%PdZ2*YtybT^c64XW8%k>Cd>c?Ku$!t(m28!I<gcz3&(R^ulH8u!{YVunOa%^)Ic%5QyZfOi|in3LjA&ZP)tcBp&$@;S{}TW'
    '#uD4ngMI}90gmJg<B0GDcc(V%_+2#;JL(|@HJoq^RwD%o#kvw<X*o)%TXTxMQ-kKF`TczhXcsaAn>hcf)>u|-#Xs!m4tzF;cSby&~abKrzdPnZk5l(P-)4@CGv(oLbq8oFK9'
    '{JPj_Da5rZ^F=EA_z3Q!v7@IPKmfe(S<$KQnEb4xlFr=E11ZOwGuHvZ}Nm4_x1?RTSCI3Z^2>+h`nQdAd2T4d4U0Ej&NiWoGpvHt4h6>T{x^h`O+{>!_i=V~1QW|mA~r;1OL'
    'mDAhW2Fh6fzA&Tp#PeQ)013zOiN23+kxPTzz0qD#*NDw{{KNNI2oe(>c*aileg`;g&r5t8S?+Fi-d^6TEH7W8Ly_>gXJ4#h2iWHx6!Edx6~!QdduTWf)$W;QSdZU5eSkJLZ%'
    ')=Mb2a$frYmz?8s9Y`?Ux+4-`J=dSyFBU&!W5cE?4Zcl(@G-a3g-ea?>qlfD5A%f9Q|g9V<)`;&5f1d!eUHxMSXEM%dT7N&4Bq5BfrG9w^Nh%a#GgG7wzY#q=`iZ_(&d9J=&'
    'p{JgZ168L-hvyMLIoLP{;x==r%3rbBe4Un0<t8J!eUC%>9R0rX^6aTd#=wj>l`sJsiow45^@c;tB_I4N4^^MD~O-Mbedr~{MyqxzTVB~-&h6q^?n*)$7CI`RVh^*WU76X_Vj'
    'KZIR*M(x_ougLm#Bi)(4r}A88ToGZ-g6rCq?9Bcowi`>8sUin2~7Gw!7F8YmDG6iU~nbnnIvXDeG8siGu^P$!;E|lSZ!G!lFj@!pCpXsx@FV2Tmn}hi@K-=cUgy@%%}|wNWt'
    '>O;C0Nz7vU=Q#pwx3n_BiR0(*7piW&mhs}r9aVW`fAvR9M~=|Q7;YaD)A>Syp^WnBKO&=>I5wuq1r*N3NE@MaD3do7%TpI>LADMgq%1(>#{?)jg2buT3*Qjvr_RG)ZuS#BEc'
    'brH<scB!E9QT;l)5*)N%!mBlBIe@skgjTO^_|b2{@70XOOW=S8<=Sf~o6~Z?iP+%mh7&9am!{p)X*J#9e$=-2h>zN|8haEI_yWpAAo5|Jr^;5u6VAq{nKYDg6}(8i-(A+HDz'
    'ak_dz?%a#(;(xH^P5#;h+7L_{9ljUJ+O3&mWSOsX}Zi^f^<b*eU$X>&T8YZK1K<Z|Vn`&(I=VP)j7<L;0cS;5PD7Pv&n_xfQD-=a35^=!LijVhCMux)Nx02|v>fIZ*^a68=;'
    'pa~fRa$&t+zr&lVI>X?`h>;1lq7P~f988wsG<u)G07LHq+wIld^=U`vmGdS`)HTy15OhoNM>DP!Nt$hY%h0=lw6gV<)9-%aB1PB->C_iRvKkPX4!j)8CWi*EEl-SuS@LZ1{`'
    'xst*)ENY*qJg4^OCDKRmGfhZt1$^K295)I<YdVyQnYFHMfJ$&{bXt^4g^C6PzuhSq{x{SpPkU4$M(85DPeKO+|IZM$EB~dcX4DD1TqJs-!*@kC?M#kWHs7Q`0lc&#W<^;;_Q'
    '-W;C1AvO4ho7#|v#0(PDu#nsBYl_7JYJ!O$i4o`Jc=5|39Z;bk*pK4-7!W!vqmO21QdqD^#e)hY3}=(XO9{r~3nyr37)lv0eV(Ce|kCdX8pNG=12woUCW%=TwIBCmWJr7wMg'
    'm&=OS<f=>Dg9OWEYLD~FM?~7iJveII8H)8OL4yE50h{N2bxPREtMt(>e>%Rr<$J_g_UjB}ZN_VoOC$(pK){HBtHtXqjSOG(1h?$@wf-?d4C;I_q7)xfBLAz`O-@N%ooe?h8!'
    '?|B0)TFk_6KNqexQFu2<+(bL@wWIgTh#WT;!P#@)75QE~*##%+_Cv^mU+@Xz^2Y_SXPhZ}mTm89KrL)yH}bW}a{#VqwraL`e@RR(K#ruylfS$TYk95$2O<oM{;z>~#p=%w(I'
    'BJ}q<l!&Fg%rB`)@e3=7uN)&TU#Q`Zx*8uscpUbNwSuAj}mRXWuMOUAtpW(@wXni1M;%_NYzXAGVbgvNY*HpYY!&=YVdHi_n(Yj8_;b_;hxoB%QABThoR>mDhsM&V0fw&m-o'
    'OE_%_giG)nqUQZdGFy8*7`iDnoN--X^bn6Qd*b4k02t*gw!`Ly|Ss1^J!CmNcWJ>)|U-<1s)%GOPuW<R7R5AhJ*>nNnSWPd1D&FRQsmm`+8DpO_dC{gFB3a2X?BmzCttb7Zl'
    '+d@oJ(^sMUyr1XW48>EOwyn$Ni{@$Q$dxaxSIg@s5alAhv_{Fo5@Ux{G&?C4b{Q)C5~*Jv?+)saRlXgO0V2h!H<+{xB-ZN?l}L$tY14ZeYJpp@M|h2h9@8H_)Qt(?42bH=dS'
    'NRW5`_BXbPx4a2S$Q(y_WEAbLc!6xC)M0L{Dvr>P0!7A3yzgW8AR+wqCd*aIn5X3p-{$Tdbw~%kJ$n04rXEZl2wF_{d}sT{sYaiz7~%X6PY+4c^4L-~FStNcF%6GH2ND`D<e'
    '}KZF!!1PqT5V}SQeNP!FE5$2KDs1+!<F_2~ih$d|wY<gziyoUw6vHRy?GBZ@b~0L^;X8{39}kJ&@wQXb>b<4mFg4KlH-x4u1M)s}}RD^#RkXI;b&@ngie}@I;XDEPPc`%Ldc'
    'NZ3>>bZqSO8y7>%NH_4e1vN#H{24RVt5@270+N3Vx->6X~r&;ug3IXQ=N7n4%GvVyK>2R55T1H+yNnt`4JHj^o?#)>9|8=_xIyJO&)**1;o^<C!f@M=RQ_gX9MYT>uoiGb+x'
    '-SHhYozw10Fdg5Ok*OVWR7z^ml=;JoK;diI`wQ&*iV4uDS|vfX_DY!=3aS|omc>j4h|ajHrh8nXa`8;_k7A6zaox;^$qMKuAAV*`JfN}Fab}fr}=0@U20<`TPlQk<5nfLUk%'
    'rGoH^AC=vK<y6n0mZyLaZ|N8fu^9p`6PtfL5Ma<hXMq#zHj87>k01}fhuOze03z>W8oA(iVD75#6(5`BKDjBg0OUgPgXm~Y*C|E_fW+jSX*(vT2rxhDD&sUb|g)>=@7Gf$Ol'
    '@dYSR#URx(_=72<J`6l0MZNvTN1>d%R|ktodtyXcr5Oi@l^|DswK&nuX%8sgB-~pL(?}}CxdFBD=pCT39T^)BX@aT8=Bicvb72uV?4PRURWz$I+1m{bwprtz*gt|%Dn4U|c-'
    'ZCzhe-VInVcL7fZOTPZpuwh9hZ4L?UiBGlE=*9`x?ypN4%Ym5^~%vL#Y*^^kt;uxPE=m@@JYvuphZ~xP;=0iTTWnjr%eDn0EQd7X9@Hw`$lwy{glqd6B8<K})XhuBESVT;Po'
    '@9LZubg8v*|X-_KPzB0HOWK58F1_LPVYj>6Rdzp#_1S9%)_>1o<rbC?SFib*K%1@B`S5VdIP7|FvG<Z>^9Q@x?n!On@-I}Ime(0s0omAA<NJ<oTT3q;aO;~i%o$t3`x*Sh#h'
    'T(FL)G{~0(S8QWGwsmHC56DwZVcSV6{MCia)G=$PUuo9;#sMa!jdY3`^F5!G2i^h!^orGa>2t+g+^C8YHisL=<o+T0~UL^n1@ckT;{zOnQi|Q?u&IWYHABP+EW<u4YX@AT3W'
    '-{?--!ZcXdD{#dU^|YKP(NGx8)B^x4S~IZG;)l#{?-t8}SG)-4sHNoZ$rc$@=plsKrRO@NkryP@q-8~du<nywG0p-^iD8!5bPle)@dnci0RrX0>b4Z%`b^$#?J56s?xSG7x3'
    'Tl>LDA}0L>_-V!%%O(!3wiE?<@bz_o6<s3$6VB_@B?tqAz^1}gV5$!Jb8PMa=lMDXLDN*p%0-Rk$pIxYA8)+k_1SwEH}vANa;m}k*0v<vK79p8t+ES-0~jSQJpHh(kRxXEx9'
    '%B4MM$lcGE1-l9crq#jot3pPA`mRV*KQ$gWjK=;gU3p;8hhJY{IV5hymX4U%x=MTKl%RakWZOJ@K`S_-Izi2OPCY&00)&YtW^<o0tdvc`8MHfnmM<;dz1Ja^pg#1EStSObwA'
    'l$;n@rPr=jMPd4CYlm2&(MtyVfwvev~lnP*=3QeqB#uc;%H~xnCwF~OVC2s^b8aS{?a9m=>k7b+YL{+*i6B%uu-lw(f);$Z8%HUOy_7TNWUvymLxLEl6qK)0GLOVJPyVau5J'
    'icjMhHa->2byuh2x7*3q-il(*HdAJ(FNR_y^|N7I7edLsuduo_<JQWf5^*7MMVc6u)L0$fGRO*GH-6~Yw7gx&XdrR9DTs1VGEFkv2mk2-Snlo|5JcLn^1+X42fh-@TIHImC3'
    '`R>{~D6e@A^mbnA~6u{4m?v<r|{zMccqei}1}u0`o2&77g~0k2ah;btD{C3?G8nKjrTw6?90{6=TOrQlh@X#~l`72&zOzM!BU5{U3TG%B}dyKc)t%{d#mS!B3rt-G)U(oR9%'
    '0XiR^Sn_kfGxUMkW_R)BOEdpBxZ}HDY#SdWcZE(&4uQi={Je75@xm%&o_2S`*3q0ReN&RKh}>!nlg*@F_>v|;BG}0ntY|<wXDo~vM_m%TQFnIVMrL6lln^Ivj*L4Z$+aQAN|'
    'h}rbH?F9=r#clmRQ5>S5{8Yf?qTET5+8VakrHJ;yiAN#^Qiz`~Fp4nmF4YQ;2ijs`2%-jO^V@S(d}_8aR7M81H2;OY<GX+)hE^a$bwCH~|y|ST)tj`I4A+)ENol{2UcZ;8Od'
    'p<fh%Tly0mOFrrYI=uM&Vt+Ejr_g_LvlEe!|BPyY+aahBiR18gcPGD9i2wO1Fct59|zw`rq^ftwzySMPeDNF)?nDXm;tv(WsQkk@$vQ0KHF^tJW?O8DYy5f4)vvGdEBDw752'
    'V>a+NR{y~{`1oKr*Sb1kOnZ>^^dT2O<CQ>)8hyrQBw*!>t}p3;n$>nS{PBhGZ9KCInx6>$~%vQ-h5BGaSUoBkI}$szGl~E{Vg76fEP1tuZ%%4<#qCALb%L|v~2jO^)^Su%)c'
    '}l5;Ln~r`vLcyN3x64}_0fz;~_)ykmDBFru6tZ9p4Uh1gkh42Qj60d+l=<8GFoBUzx=F|l@5Hx;_Xa-sB1RSzB+3VpK?>qKAD#59sJ@0t_Q`x3M8tV#?Nn?}`G&Tpwh<I?w>'
    'S5^Swy#jE4G;b_C(ynqnWqyxq6xp47)R^6gk?QeeXt7l|T3}Q}bE2Y&E06uyZxNojIRmgSSR8|FrLA`3*vDoIq2%oL%>SScV|s9wvBEnBU{BzKUu?cXyNt_xdkU*D&9s0tx3'
    '+Q?Uds<!Wcsnj%=-U?*ntwMEt*suFehNbIw&VCJ0QKA{s+igff!M1{V!b{*pBtIeWL#j1wN}h@x8_%;N!w`@tH_Nfx9r>RFSh_U2arVo&gdDljZrB%dS{-ZSp69vOli{k5#`'
    '!dsr3Fhq1^^{nF+VCy)_~4?~}r8njz+BKt{W49*Jzd^Z&=(+DAas|w}1VcfYrXOkU@-Y;9)A!Zg@msCdxNqD>qMR5z^Z8w;xWnOO}3${24(k6&NZ9pPGK$+>pH3XC@a~%m$h'
    'EL8f@&l(ur(4cGB0ztZxp}&p*eZ**J-BucAwUVBVF31bY9m&8<b|ZnL6favqI35zC$8kFv4mz<deJ`Q6I+|aYZ#wkPc{-|xO*`=BIgIooiE=4>p#{%^UY_*8fS?o!1*CIz5*'
    'V|w4QU!8XagqHafJ?C!}>!E|yYRYz!%|=8b{FxUE*xPC%%Rq(SQB?IJOM!_d&2d2B<g<Z5r%*i^K?mK$s7*o&KNCTezi10IdGIL)WYiN6fwN3pr%AmwTXX{F&c!V!kVg7N^i'
    'FrykuvnK5>NH=ML$PyPKY%1*lawKM&nmqjK#s4^g$R~g5C7^AZ3?(!*8ON%>oLF3|emTue>mVLl$AaIlK|TuG?r_fOUOOtkx^xSJ%=6eov$iG|O$VdSY3Cx26PQ&@&r#PpG2'
    '}jgl>ngQ{L24FzH9q%ka{FjC43~aP29Y}t!yKoa=cBC>CRpDbU~D7gYskyCIzbCEH9HPAj?Y}ai5`#Xbq`?kuZODF=P7-dN)qHmNuPdOhnCmjX?gDGS^1j;7|``rpNl=A?LZ'
    'Rs^ppo8P&%#J9BYiC=x|aD4T*sUBufjIU!MW`zAd;<OhP0B<E$WFR?=J(SifYI@cK@ACq3zB4iR)+%?A(KSRMQi;;hjC0*dAu}nu8o)zI}MZ6`}q!M_u>fQ<FnQU$a#E=dT_'
    ')B)KU07oY*YEUaNZ=HQtzIZ@y{yXji>b?4`)BHrBx1K7+$s*3wk~`;gKg&OKnwv5iR>{GcIjMCopnM>GVH)l!H7>1>>>m%-GNoDHqP+KP~Q2}ApEXOzIh!3CYofVVk&8I8J?'
    'SMkN>dSc}FM)fbloPmfab3j1d`);R=b=HzOIF45w;VJV{@HKHO>p%Pf>hGdG2)Q5bFj)}3Ttm~WjDEiEnD0UwVEx@yv$vw0e$eFl|7k{w4b$y3Xcr7631>D0GWzuRP|@B%f-'
    'wj?-OQoaZ_xG_q|=M21HKdP#d_RbBOp@~v;7PZ*6%rfs%2<+P8k8ljTKd8xEDF6$lhJ`S~9Kk09mDP2R_cb59&k7y!Kg&y{ooWVLz6I@I7k~tHvBu0M!z!m^Tw4F-fP5igC+'
    ';Ku5k^A(mDnc$rfj$*Q?~S=w1UwwZ1{AOZyrrY6?1TU4=D%Ba|1ou)H|GX9GxA<JBdkbBNWe_-l>JHd{20>buPH^C$~hN$B8)>RsK5i>AYjqVvq7VLrenwQX5j!$Z0YUTr5p'
    '%+zDyck|t2&I=%2cXXWT4tr~H+l+WF&Zn*8;{$_YfoLt`ZJKi1QKP0C8gSNS<=zmg+0sQgc4JK?>Q+TLG_;Jl5LCj^GMbV-bG54zrH5~`d4HttmzOu?HIH*?I+P((`t*Ut13'
    'i(-~E^3fKsaJkQ?>eG*dMd=Y!*ZW~YSTG_;f&qgsMx&8IdHS^a@dXvr`L<yd?CU!)mQ=*2%uiG?Ni`=)Y2yn|M7@_G8$59E5ggzi@$q2i{#=#kEs?jNYDC*m<K?K+aD-4<Kz'
    'z*mcC+D0jmaf2!%IExw3L>X8$EE@Z<~QtNeAa<bOo9Ql8TufI)y^9Bh2*jo3*hhP8bS%+ybHuF$i7;_l&L7Xon~3X@=0|HB~}6xfN53#@G(*QsX(1f?>?s#-C>jhW)j&)ZFB'
    'GNNJqx-fZsCFSgSv-ZFK=I(|Zdx{nx@~$eADKP18!N?(x`im%#r40!Gj-{p*URLT~KlBjS#cNJ9{+&U~u4uDcGHKOX*eHEyUQW6fPo%g_s}9ymD_A`C7<Zr&z4Hx}idfoCy*'
    'X;06RAyyQwlg1oOkzC`Cg7$tN1oKQ~6)X=Nu|Zo3OcMggZpOv|zay^WMFI$JW;Wrjdei{}X)NUzQ8pH(#P0IKhu^urPJD_(dwgT)f4y9WI<ADhcE&^g6T}OC~Dy|Fc!}BKa*'
    '<S^3%8KSkJ!m5}a(bMQoICtJ|u>ov`~t`CO_)_jzK`A5DJd-8MRBJVC<`ZEwt=tu+;;g`eY4eO3cMdxF9fBX-X#?hUU6f|;VEvJzZ3M=Sisz)9pyUMw91yc#vY`^6$(UaM|7'
    'Q|}bu5ok2nxOc-Jf4ewc=YdhB9Uju<k-2A>ZU6tSqg`5SVr0lXV+QF<)gFd=oayat#)^zJpFlC!uOd**sPOTd!h8r(=Oi_cZm}@54^%u{O)aZis%Q?4<~dIn!v+_JrT%ecq$'
    '$(Pu@rtsT~Wh&!yDetvDJ|iaRc6XiO<Lb5jGDE9Sa693hhm<|3>Tk(VP~qIKQSLzHrYW?H*#1I2h2PVLSgtY(|noEnPni(1PoSz^_*{*G#Ac$ZpSS<B%(;vFx%EJ^fdI{1c6'
    '9*2C_<xPwyP<iK1y!u)2$z<och*a-w$-05|s$Kv36Sb!2!FcKMcToZy-zcGj?CZ1p4#B60P;Z<ObbxP)R8{idU~YP%>RNbzPzoya;>-H)Jm@jVOW7&(pE2dD(#NFYBz4Be?Y'
    'a6j7Iv)9GD00_F`l9980O*9Z@D?Ws*K33Ky)MV&Q}uSU+nv1e2+j5^;`gm??Dj1_z?_I<J6+k&mGs4Husw?gD-sg-H=oG7`d^Z?k&NRU-iTA={`;x#X?K1=Ko=7g8__t>Rba'
    '3JrjJ7Vn*hGm<1&%Szs`fg1k4r-S4J)2@(N97JD?evnrD~aTIr>{m?fr+g)v5I2Ix4-pc&Pd$>KZ(UiQDI(Ep}uT@sdTDiw&Cr9{!5R0q;ulXdHr^xgxWe2*aKO^9SiFj4e5'
    '2ZaYC}1o_onff&OM@8G8HhtwXNDK+t-%xMjz6s6vGSkVN?z^T^Vw><H$VY>vLk4Sd_K;`GNB<H6$Vn!XYS{yYDB=M@kkp2NF|8dsn1LRyi!xbS%_?#J<~rwTsgHHj`Hz>{Sf'
    '?n!3Jp~BVDT>Z|Yr$@0^#hL8QHl#yb`vI>o%5!rZ|vh)Z_T1hLi%D0^mxJ-CDdp#>A3awnXlBPgi*R3}W1(Q|(~H#~=*RfWMxCqWGIr`xqF>Yh|*j-c7}Y@#~@+M7sct3bk5'
    'BVD;ZGC#v``$wy7%zbsVhXkjPDz@23uw#l|D^y>|G)At9C|D7l)Yly%SEMLVcB53l!(v_`4K+=vJ61TwVyuc+*-_;CPT+d$$lGDTsykEdMh$;W+}+CZ3B*I-*j4duOK>21Ed'
    '%WJ5{hk0fp)t6_fKsDn@gu&JtaRt|B{ORSg!g>g%wxr)JM_1IT_qHdJ-5n%I!3`UQnF61;;x32lz5a=0Yzw!ae2peUp#ym6X5%nh6+JoM5k@qMxHXK+0=B3D316&F1gmV-l|'
    'dw$iS&X_j0X`tc*^hTp8V<=PzKkZyVd)34dw^dYM8)r2)!f7p7(Bt0AfTMh7kljs^I?@f~|=<1)P_w*voQ`}0cDojjLJX(ccl}Wg;wm6snp3lOV%GurVjM03@g*(FP2DePj;'
    'c`hM{-xV*L{((7X7P^5=!}9?txQ2<YSP)uGmfihv9n0_vr#a`eyd8h--Y8T3`pd{^(RuN27kj+4wAl~Ckvd8ne`S1Nmro_7}Cix?4$fmYEFnoM4ma#+jd3<G1{t(p^LX48wv'
    's%vGSMj<qJEf?n#R;jPL~N1W!J!_!4g?yK!&Puy}^HGlL?ft?}!fmU2H<k1E_$Ndmb@*>8)s)D1vk0`3x$%S-I#f3f_|{*!O{>?#XQ8>h;;FQ^ucp6NHcP1@+USMaz-n1KZH'
    '7^IAHB3c%j#JK{mbr`Gcv$~p$IuXw_53fems6i+_1zHNhne}s*O8)8x9Gare6rwcKXk-$xqgw?{{it9YS7ewnz<pS3)R&=Hsk_Prf${;?`7bhxwRAj>D&RmXh5&>dz0VSN_@'
    'Jy;>q=Ja?q6pqTzgPQDL7I|ES6r49Ia*jH6z4}DA>D)5cG1?|5QGk&!o8C;@M>u7NqddRYg0lTjE|yYyH6oDFfnSX<Du1KEjMW!<I{(JnWB8Db|0bj!`fNV$c{c2?U_d<KQB'
    'RD75hZ1ebn#qV#k20<9hL!pa%eOjZn&U$x_{EmICbyk_B73w;3(+BSTHt5Q^7S(c`E)uA^<Go`@j2TE8<;~@!kD+%%HLr#Upyiuav!@txUUy;ohZ&|JO$1b8>j`+mjtnD@QT'
    ';3-NDfGKM6jP#g5n)I(oauF>P8vvKon6Xd`5=U4n)qB^F&SN!KV^+M%d~@d3#iSYvZvq$syUPW0jfHM#$_4a@QjB$;r_+%JC~<}TaGr)0V1@j!ZkSAynpJ4Ej-ONLH&icFXS'
    '7cyD278=`C<3j)WK;mOS3a4G)1tR2^z4LvoL4Um8=^tRSJ;;jl&IVkBa$Dzja&<3k?5Nc@j7OfK=nL#8C`Ed-*%-|A{ZUm|%JBKP`VBg^e#IhZLflY!@g#UQp{3)v*l{V*Mc'
    'wG1A1l8&N}%726P(#dx9F^v{tNn4~lHvG2pbB=wf^|Y|FljIlao?=1P!C`2`PLcv~sZ>G>QT8#mLO-mbyba*hnT64GZEhm}HBU>?+bv*rG8*X{Ty0;jA$`tkJ8<k^f3?Z4(0'
    'v)vPg)3*W1^P1Kl0yVxcNK|ziJcaT~9?hLfbB_=txZQ5?cm@TWVmB=ja+)gCNlYbP#wd=3f6JjVcTvYaVjgwJD}a8gLMeWL*U)hUaWNCmF;P?mRBsbts3ZX7}@r$E}R7X5kT'
    '`H4M!_s^?EJ$;Rs5@Ux$;hmo?STX|BZ*|iw=^JS0+-zU+NSatbU+0d!W>P%^3WYN}0mpXSv!m@Fbvs?^STF{z+R>5Ze^zI-a2{l*4DR)w4U<Pih%yc0&z}~0^xON7WL&IueS'
    'Hlr7BJ-(9&{{Q-G+gGr&f+V(T%zBev#w4=HV2+!NT^fDMJvpt(cvp;_;SSu<*DPLUb7@m9dawe<vfM40zwLdif_~D-v8$qKBx`p1aQlpeRerP9n9zML-^i}NNO<`i^z{RtM+'
    '&j!VTe69gT@pa-030*4nllb?FL8psd0(SP5sNxK0V@Fhm-K(t|laT1pvGLS7-Gi1)A}0e<JZI&q&;n|SqB(So#>p_sZuc47q_*$!S_e9i&ggnI^)!!kx%$UGnMhF+7Q6)VJ%'
    'Xc933fHDry4o0lG9>}ia)-V}*3K%$nJ<ek!<BPt<rC(Bk_4vLL<AVUH6`Fa&!`8KffLiB(bi2lN|GQ5Xf=_<^;Zm6zPEf|uk)i)jgkupaC8uP*h6V0W){OshDh;<>5EJaO+%'
    'os*z%c(N=EOj=VSR^EzK_4-QIEI$n$V-U<PSl2&(D@Bo#Og5zoY}vkp>}~RsG%+^vxroiF0R2=Z~I5+maSjCe^)O$7+I-K7q4&m|m8_NkhiP$VBQJ1qT7iMl5Z*L-9}dDB9V'
    '|9OXaB5_VN}!n1aQU*t{&tn(L)qvhh3SeE`c^rLS+fhDSAbRqtDwpWKL@R`V2!@<x>>0_2U3?OiU1RX&5-m0!!R!Ee@ufD6n?pIYd)Fpb>@%`102i$d;=eNEdpe#_Q)<H}y5'
    'SvI@EU^&3Wgs@uu@;ZsPe)9D#{?1cKu0?JhsFE<<N9#E{wWvGZqDV8(|SnIg`t=;ENnrB;Y=Y;H^ocytZuyY_w0*!#F}n}K*8m{2FT1^h33pXISvTU#VWMzM}sgVt8930PNv'
    'G{yHmo6?|rdW(2AW6i_FSdAbd?aJ<nlXf^8(iG<2+RpAM6nvF#BJn#R`}qvDjipDkonr<XtT;(EYN127f$bm6<74A>rwn|e`0<y`C%^Z@{H6-AHMHjMYTYk58!ieS)=q}WG;'
    '?QlMYR~hVA&pq3slL77mv;6eN$CA{oV;0DX>2ytVs}se_MzZh0aB<|3Nmhm8b185yiU%0~+9*s|=M9M`PTh>x0T4PL7I{=cSmjDgI51Z?fP-FMI)I=FCg>%O+snl3>$~OwQQ'
    'B-<G_qPbdTw#=>)SZ4u>polGaqB|w3I#sPNp+kQYkH(D(yb5<h+Fh^UO>=p1UUQ<{YWt<gwAD`{+WJ7;7UJi|*#NeF}l^T_lZ}?#T=l2Qq;SkmkMqwdbnbt>R7a&AcB(r&ZS'
    'ig1X4yS2CXfzC*kfuL|T`@L52H{DX{%nSH9pB(#PEO=Y(GipckQYZBn)7Z;Xp!&aTov~G%WcX755kOLrlv;5dg`GU^i*Wvr42}yrBgiE7n0e)mVinwk73ZV^mU<Ini7(-s1Y'
    'urXq?4%>P-6BH-RzYj8M@Pe_f>^kGx$yfin{r~;Q4A{3kT8XN<K%I@;wr35d;tx*W?HN!(m9>aeU^bNgV);?x0l-7i!JNIswXF^6V2pp!;q#1I*j_Z*R&aMll~g}p-ix?TK^'
    'OtjPWmXe&2#@J7i2*=Npd{7Ffp#=IlFkZV|2$BgJhMmC`armB@k*Rkg`oK!%IXUd6dES1)zj0KyFCq+6dN5{5Rq-uydZ<)y$^-}OZNe8`4?9$RRz5PI}KDN9^lyzdOzEX9=F'
    '=E3w<`J`paMly?OPL5iWcn2UWWb4;(C*NP>Ub0bj<3|pHkypjTSeL-MtH#5-@UxojEZ@?%gBw!dS`s!@YM{TPPv}urS%?~5I8kz+ETy9et+PeNE(a<K2J`ZizfXh@Vrs{Ehy'
    'QEy+I6!CAeaIGToB^O^(o+$E0kQ1TBtrB7PA2`4_47%ydC)T?Hn#tSm3VLmB!+mgj}0sJL4MY*xc?q&puC_D_O+e1SpQW7i;A*zs_SNwc$gdx66q_GC>y0FYrQ+${H|~dAGg'
    '2Jx1g#b9{UDRANgR+!N85CxW(DS*rxk@z>P8Eg3l+U%J*k6l34(B+(d9k%9(NwC%J(pvX<5>U^Bv&)-R0jA$Xvsi5^I%S3m^*;zVNxf|d3qbh9HttheDn_pL*eY%7qvoz#qG'
    'dCX7g(rf=bm^7+Uf1n~i5`S}oLXx4Ja=6vD#b`k8@*}NSx!$EU^TDP-T7~!Sb8D^cFhQTPLX2nd@U^VK!k2n@yEku5fnCHJ*|q4zQW5zyMp?tlfA{%kRw51_ZHKbVB1*PGJr'
    '~fSAtl4!3P{Bu<pWn`@}y28ImtKkoF?MVo3hzax)UuzBa?$^&J|%H6r`)y)S?2H=j0JGUY>JEtnyF!oJX*JPmV@j|b^lR9)BC8HRf7?jW1~ddmJ96QJ{QC*QpgCZhob=vIf{'
    'RmrpZ+z^Il)<sLa?i(-nDPl|tnjMZ5jiy*gM~`*Vs7o<S=VRG=In_!b+Eeb6Km>+TH?04>VsSv34%-YT-9Iu|aoy<63H(rK)G9#@D1E6sCV#DBVZ~g}&Vi01MRsW3nK<Zape'
    'Hm2Iu#{*uA;VfSgVon-iFaumcV$~>ml=cH@6E#7T92ei4BATv#cLxkV}>y`-~Kr66m6qy|}l~`hWpd47(y!2Cw8~WvwpMMuXnmo*06~qfPno-WgiotFgl1$OyKRkhRIU=_iB'
    '|K>kf&2%^p=qQ0zEokQ+C#&|O>Y~{i7Fu)Zu1e4Ie_Xz!_o=RJoaOW%sG>f{={8)g9a$1lUMAi{+?u_^b3vnA_MZL-1UmmPs@1Dl>>SLHPh(vF}3X&|OgER2B0XA#l!g7HWZ'
    'ZQarDbV0*Tpu`|>41NSCf83^J1zUoJ~^2z!J5NlrXW!N^&>cueF|alV5qtr`Q`0*5dGYH_eO4#XMVt7w334sgn+L2ID4C6cJ|+nlcHPSX#LXiA>rfx9X<-~oa5Z68wE7qf_O'
    ';r%m@N$qc3H4m5!0ym9cHQHlb60i(v0F_<8IpC|^)g&?tRD&YEro+Iw6cGr4)dn-H2+)a6(xDNGSSUIgjBrSb5_GwihCURk_fg2+i&>nVn6IQ~na(=Xg^<jgNmhMIS4b4OLt'
    'UHVrIrupT7?P(VZfR*0BhLEq|(}@u<&pIfEJ7bq~;o!27wC5!0=~cEzqwX?3P?mLGt!=ZCui*l1LKc@(DzvZrZuwTN2F^q*G@re_;ME*4SFkNK@EIO?E2~j6f&Ma8WxmMFUM'
    'Pkp-#-1-1{R{F>QZU}8P&tu@A}36p3UGF7jlrtvYGK=sA$I9Ta@$I5wPlR{v)x9st@meBED8kj6|NhUAv}|^t5XY`dI-xT2mOqBAGCl`{gn**rX-(Zzea?U^d5hnuT$t{NV0'
    'S3=&orbb%-K9SI>5%07k(QI%=;{0=FGl)Beed@ritM`Hc3>|<(WS6;eQ$d4BpaE%j=bauEy2Y{T7mL#je_lpAGCMHX}uRk^6ujj`u=j_@`5rY6ky{`9^9fJMV1rW7ei6TFGN'
    'OUNn+iVbKqb7Ov@urpGpP}R7^Jv*)!wj#Qr61-=>D?Dz#s6_kdrpi5G<`*BzghXkcHf0HnPFyuX)@>rl2(=`a=%x;h%dGD^8K3ee$V2&gZ(wji8rCn%^50QNE}#@zf?s~SBO'
    'in2A2_8J|CcDL?Q85>b+9~dYDIT#yQC0E1qRKK1??#yb~8}S>20nD1+eanW)c#6o0;+jdg2_zTl!iO(%#)aK)Jv!z1_6xx>Qtcp*Xh?X4@rT@647?a3nv%knJKx67RDqn=5~'
    'nE-4g#~0*6<sKq1WE5PlM-L``V@U`a4h;jWz=HQbL1$qHE>W@<CC*Um^@tM{lM5Mrlqh?77U}W18}&iAxYLZsVT<7FhEz1p_MJ={!Uc8)k8PQ3pk!C4y<YR@J42Beq5;0IS>'
    'l$$YO^O!vA8@JRyofFuc(7L___d-DmacvSOr9v=Q`BB15K~ba?@OGeH*_H=8UDUGowtlCF*1U@5-*3^CgI<=}D?YDSi}{=@fW?EbN{&l^iwsh>g0$>YYQpvtBD;Q7P~MiDPk'
    'eSuV&Mz&%=N-N;4}pSf3-Fca5R=cc1xS=~m^y7arjHLHK*8KPdo8O8&MmIZ>;x8rJp$uN>-y%)31!hVI5xDaeza?(BhAo%-CfaiWyQa&o!J*CsP>Le@4s66?Zd-+SA9h{tWB'
    'K(3fqpno|@3s&Lx*_l8)h?J)t@K}mpF1y#ial2b(YprD(O%AFi`Wt$W_&Bn(@%XS$=(s$u0l-jHA02Lmk{M-Q-c3!Xr01(2=CTjQ=AF{vtCE*oy4})BSVDYGAS~UCPAOnt;l'
    '|Dc$IB})Y0diqqg=LDDsu%E_TWK>zebfy1=2py8W`JF=U{Mqx)%BSDZT^K`6LzBEX;o-zcuQ=e`t&e7C{xxjOJ&np<opWW_tfPaFxvUEISL8i^N4^WI!l2Q6V;{ihXrP+Nen'
    'f1FKL=<==V3>{_7+XOuA%x%cPQpL{i+jvRh1Y>%F-)2EiZqJ;K<=>F|B5Q_nD@xfG>Xrc?ti}axa!2ePMrSu?L7hsIYdS7<jLTUn@$A<v<@8sVW&+q~y^gJYX8@kUwFycs7H'
    'QvI4SLm!;oEzK(CX7LR(O<HZawb2f|&+q33O6qU_9~o8PI<=DkbAe9cwZl!#I-pEtQYz$N_U0s<Uj9Ib&aAaSVQ{LHUxi&rBDvZ#odYXB%;9uj+CK4Y1xJtJl=tOg2nNub^='
    'M<*8p@ibQEM`Azg})1#(iILFEC^&N-U{Lb3hyafVUbue>l^>0szQw*LNV)~{dP>#uJNiF+LK_Wawv-_jX%iv(+W7lC^b{YG+4lY3ogZ>-BmNHNDDYRmpw?Q9b4jtqpzeY27E'
    'F0{BH!?|$YLl}F<WutUFa{d})+uqsMUyZv+RB$=uce#U9QW3bWq#-N2tIUEa#i-Gi<3W?eK9e_wUxY(W~$3^$djv1h&BO~2=bje*wm<O<m>X3kWbM+p(x2JkjN!KWwh4h>@w'
    'T=O!dE3{VKwNKfM0JIp$zcI$9tWm-P@$e^94+PTcz79B}d6+Y7<~5G2OSfczN@P6}+ll<O2!WzWP*@o&>n6z9PzPE0A!{sogqTx;|oBFXy<XsBv*V_)^9f;UG@hV^hvlZF-9'
    'Sc}j!H@DkjfhiilGLjg<%vWc@`DUb`_%`|Ec@uc|N(+z#{WD4NP_zof)%GLcLcbD$613+O?|gX5(lEkf*c`VmMkota(^E~@xT4WX3PTXyCAMl!t}r}n;hvS0VJp9T6=3I@a1'
    'BkoZ5;-Q>P+My$bQ%PlqK$|NT8P^_MWbrB|oF+C#E@J=uD*jR_gh&x#tNse+yxZA=(>|DbwDZ!(0lo+4JCHL4U^9&o?gcM#KS<K#{j5!Es0zWx2$?i~WiuI06_}SPd4yYQ-O'
    'uopf$%c*{jY(n93OQ&-rxb#;w(DSB5-V)SO}iCDx<QD+uS29v-&tGx?1J=Rw=UAB=-Djy(3w5I8W;yTRKDEX~;tqbUvkT}x^z!mueL2Ta0YDsW^g;=cxL25}@*eb<rw~M5mL'
    'F6lk0;LuC&xO-g-3@UtkAwmM&Li>o9`c+Z5jh|JyG5s#2(=?Gu5gSVb9XIqb-|?ZEFWn2u{BJXJx$rX=bk;aK6H)3&sGI3IZ5teJ?vROjR>vt<vj)$W>HQ#u^E~TcHnQLoCX'
    'NwJs|px>Tp_+@B%?7K{{}W9Y*iI(e?j(eb=z^6Jjla0=j|eaf+N{QapD{%yxxrksLUAq7MIe4Gp<Utt_3k^U3YN3Zy+E5>o|eW{tT6Qbo_EgW{D#6lVGR4Gvw8{%!}IJAcr8'
    'f@LYad{X((c^(;@{pu4?(N(ki+eqpL3w!?@2NRtrVk>LJRRTTFneysm2+IyXi?$+R^*IM$;!{@&sC~&lB4-D38N?htWB9v**m4_n7@Q^qCUm~l&HMlLR@V*8+ge{T*@nCn;b'
    '=F#2vynUXYRp5v<*Qem6BfX1M#lJySmr36?bg!ff?FaK~BVz&z%5G)N^c6+28heGqdf+UTo<r*KRP;ie6n)*;z3*5Nf7gP3<!&k&u*ZbJ!*o@77-_AIZ_BXv36qTEhey+YE^'
    ')F0ayGOgctN=m3be+Hk0D$9vSM$f$g?e5dZebiuQ710b_59yVR)%VTZ^;b*lf-$-eIws3z=ge>6Jr+$r2og<ZQvr3esyjK7^&3BWO?RvAQF&3RWemf|)!`VcD`hPcKs3gFP_'
    'KX;3+_UbVZ9v+!ihEKL87djze~C@?)!u*7-otZcLDLPn+cQ&B?!^uqi7ZVgN#T?ZZ1(N&!XoLfienli#s9jC2Q~?5kEN3uQE~pe87n=eXDU(KlXx}TrEAgF#=8LN-C}AnPDz'
    '17-tmclIZk=13fAxmy_R^eV%{^b(C;+4Dk72zo}WOPWO9aq!=}3P^4@rL#cF|}J>y|Tz0~w09`}EI-9u>A%}zXT1)Dv-JMOfsH0>w+?@S~zHC>gW^E3Xr-Pkf3b7?!%_K}Ut'
    'dItF)JgOyokQ&?Jd-xC>#+nlZ=0rWzyMFj%xh$^<l6IY5Yo=-FNTOOE@#<S*bJy5F_x!l50Nr)9Y&^U!x5X9$QgHiIY+7w|qZl0(1otTdA)DG(=ACPV5b#JYJ)jE*m!V@Hr>'
    '8r}W6Bl#Sz?v?4H8Ascxks862TuSG2m~mH4iOB)y65v0^^B#Mja4!4cv43BPD5Bk*vv|0?0Y|y+{&i{4mZ_W1&tlDl?gEsI8(rFGFHom<ZOqplT@FD0q~iHQne<Nfj?4Lj}&'
    'mD-0U>LDd$W(L~_Ann#p>c9VfrzL~y7RbzUDU<8r+d<eZbA19ovZk!IOW!nQ%W|<GsJDhW36B3bPV71GMTT}o@HxgB>Y{ctDFlMBflkagZ-?H%3R1yeK%@2=AuC9x4Gm&>3w'
    'nvE=x5d{M`<OBrBt55){r~)Mdv0@x@0-P!Y!PIu^)P~Z&ATw^k-b5mRsur<@l6gI6D~+!cj<HOpwFTYMTDNS3$GiOJ_M1ty(?V%D}RJv?4i@5L4JR|N3%6|N<)R3Te<cSRZ<'
    '1xj-C-ecBzOQ3z{<xw2#N<+Z=EYBZ+pLJJ(r>rZU*P&~TZ5f6Ok89!aLmSYr4E#i*rv4u`3P@KoVgwDrMhB|-adg&jWbZCyuA>zQ(tN|vXn)9`7KnXPIicYd|>50ZqFqw4e^'
    'EJ%Fpr5llIDeZ#?ISIQo4TM46f@52H&A3x>CJJX_wySssJ96B@;<=dn3LKELGB}Xsrr0Tyx+XWYQ+Xjgd-0j;>A8&@{RtUXfp{zv1SZ^<If%mSu*@=Zy;|*e|A2fjGs0csh#'
    '!eC{wtvcBCSE&tso0+)?5L8s{)DDR_?jy;#9AbkBGaZ5yf8NjUQuej=oN&SiLkGsQn)Ob6*A$+Rbu1PuEc?nxJLb%uHzX@igMhAlU%-h+WLi>#+R*Hw@r1mh=xZ6pB5KG6>j'
    'A&x8}-8W9Ks47(TJv&*h>fR1*loDQ`?aqo4*_wVd$##q-59Bvnz7TSR@=?5F+!nqKMB6t79b@9FZZO{>`N}M`srff^*YTX%e%9gV+jvEHrnux`{{CeeP6gXSAm-g#~5dqj8T'
    'ANi2*KH@ZY=~l>82CDiN40>azuKh@l}zYPEUkG3-aTD*T?JuY)OEDV6m>_9U|_-FVLR=hA8}O+M{!=OrNs$=kS=jz{i)es^pOLv6d{UE{}ZXj1)5-XpD4^Q+E?d835J^>lzg'
    'H4`?lG%N{scIYXs@hQw*Dhxt26QVB-t~jVyk+@afrPqZB=}{irk0?JAGLUOujO+@*{OCxRjxOyGk$)Sbh1oN*=XKdsw$@UV3-sw!x5m<<fdfG)!yuV<WsrJj){d1`}vPx7Pe'
    '+KW%%`vmb-QiJ8g0U%4=H(V#Fj^{+%v;&(zN0Czy+_gi|8^3v9(5MJ~6#m#b8LzO4PNJsB&T)>AEgKVnp{<F=etIDmBT(-z&O~%fXSWV%pi^miInCTF(eARxtJ6t{L?k!S-P'
    '?y9%#pr@`(Pw6RKeGt`OuPq#0#{ogH9Q80;N);MM<;~1%JJ(3a19_A2Tk1sDCzg9Mz1jk{sC)%P(ypvyiP^MPIXw9C;a<`B2mzqc5EEO$i`xw1-Q!E)9i&7L!MLv_x>1&I97'
    'Y02@LJ+4Olnw$0OD4@@q8FX|X^!HFn+k!iUdA%;Oa4hJ&^&(M_t$)*rLm^<8+PNMEADX8cN7sE%!4ogjAcl=@=t&ZKJIe}jFC#Zexh6PaEclo@vz)-cY1ZsOOB@e9pqo?-re'
    '2*;h0Xqf>ZT9Rn$Zs)vsN=Fkt<@DPKH;Xwm!``o*=!5;N_7ODQjqw=zzt5melM%t(+Rx{426;<R18la3u*ljejXqqL8&;$1ujiS@C}-{r^W~fjYIiJefiOCj6yWp9B0`QNgo'
    'aLnhcn3!M~;X*!Y$qCQzHld7wgJR%~@(^y2pL+Pf*j+uq(uT9QlE8A%Udaol_1Jx?7*9zjf)Ugaix9TL+DC%h*R9_TmOX%LJf5@L}lJWwcac*>@cB=(JM1e+d%#8HYpOV{&T'
    'Q0`Jb%|FRs)z|#VP-SFmzWgZuLzKPR>IfyNUaba!)qbs_iNV(i%gkc@EcXNg82mw2)Gy)U+=Z<=dscy4FvYXwZ&h;JSw-wR1j610leN_-pjx?;EWYx%0}X^{4nD&(Dg8JoL`'
    'O!vAm1?SI?7JVZBnaOD(A$XJCZ_vOcXCn3c^^_!ufeBecIqb69Ul~<{>s@0U&Z%&O2E1to5ceW^rhKdWqToWbpaPWfB;dsL#n%&yKA`1j4;nm_Y)^Ao#PJK80QC4RfRb#ihi'
    'y05`f21eowNFv}K4bo3s=Q&mHp&O}=!)Agb_N1l#P%24)(Jnk530nGu`&K^b0@+ySj_fu@#h!?ZoePL1&<-E!B<bfacW|8xGK6U3tKQA1^5G3{Ud^Df#6WX^XVfN!@Jrh2LO'
    '9pFWy;|QXv8v;rP1tn64QsPmAo8c`@!Z8mzcmcO#!|`sV8VmJmH!5R&>N+0!~ymv_QF2Assf_RT4%2v?Ub*OIaas7Rv%JZ&2o96<S^L_w4j3Psg2d*(0TEoE;nk<DT!bRY|S'
    'K+<F_#1FB3}@(t(@?&IUjqe9rvNmF9`gu8RE&gJ`Cg3lAw4wQsqEz}c2nqf#uf_N8Xbqw7$ntBD`+(xbV|*&RVGA-+#hM*t{y9zI7PK5)9H?JY<sxLq%{4TM4A_$QyaI&BJi'
    'Qt}$LGBdM!j%Kr$%UIH;W8rn*9XkO4$8j_molVMzlLBF}LGj%fX$fm)W!`6^k5^V<ru_tN82;x4ISR&4;E!t-l?u>F(Cb1+F11rG|3j#gPMz_)+PjpsEx|;+sjK4&4dz=r-b'
    '&blbwRBcj}wB~xYpH`3d|BbZwH5+kY7&uyU$|0=X*yAWMZ)v4(~N{z8}?~#@sFbZo+1V_!0p4=lc*%M^GZFozR_=Ems$ns!bzjTjxf8^HmI?{k|c14UvkR%dg-|)^P3h+o`~'
    '<{khBWa+0U15iJ#;8_*B0R1#Kq-bBG%AEF&Eic#PY!6z^|JU1cA+;R_}M1d&yCkOwWJ$UsXgE|=5#$kw(_aQC-tziFpM;kFhH^28?Zws2dlh#myF@0c;kV-rF+pFJe7GtQcP'
    'uOVl{)Y_wW-EQ-YW4h~NceBpUR(gXsX_dh6>N(~$*i8tTf5RjZulPsl!8KyLJB7IUDnaBF~+jM2#Kf6=ieJrA2o=ChAF-+YRh>g0kuNdzjg3UACKB9LGKXORM|5@Ub)>EiXJ'
    '7xtqz({PN92!#*Qx2j}24-$P_2^DhFp(`Ep#Ma?r=I@mLv9X=)+11_nIa8$0?I_RachwMG}b<+I<3f3a>Z!^&Z7AFK5A=G*hY%W4lr6Osp4%tp~-v(8cuGv>F#U5Ud?PnW+?'
    '0_>bC>x~u%-kUH;71XpigJG2asc>wl6oY1->PEr|ntIv&e%i{Uzv3fRBH7RH`8!7b>|E+Hl{XvCqxdJIUdaTKQELP0wA)6$cvImU-~iZwj(RXLu?YkdrH**8IEbO+&a?Y?#y'
    'Nq+j^Pqn>s{+W$?2Z2W2X@Kev7fztm`fD|B2i1aqG<lPdU>~&XQ(@`|^fz8{RtR$6bO!4@%Fo=IFaGI`=7hqkTW;&ZbFuvtK@^%0z!jPNxayJ$L&ZEg-!!UIz~P@)CXwW(sA'
    'O>V(UO+BX{>#)$@pc4)u9n8052b0ubElp7cySX-TjO^iRYUqHb&?!1uH2(_#=sNK&EN*P|)Y7pIe#uD+W;;Nu{e3<FX+CGuXxq)D%-?z`=U;)ADV*>k{C)RDeIi`t=V(AEMI'
    '|jr%Y$T}TDY?C>HrySoqW}t1j;P~>6Q<#lI>?ztWqB6Av=Oja<1ao>O%)seL=c4ocNH}+)*T=mR@FkfSf6dtVO~K(d=B^wkoR=;2dV`S+*lA8uqo#Ii<-q#VLs5iUQoa(sR8'
    'lu=-czd+{jv$q7dLo<zkgck3jo(TJuyh`)p;rTyFxc?DEXW5?JWx)2#~@?UzYOszAxWsh-G;F<c*POSis;$(Wom!jM14s*PQxeJ^of5jSDOjd|~r&}}GRbonJsW7sJ8Uivyw'
    'qe!$aj<4k`ecNKdCTPYr4A15;5#c%WWBK}4sV6}UEMoufFRyJJ6x0Vk4)8B#BN@Dm@1N`rw=nxsqsCNkCksr4fV<6a+PdvK>ZTE&V#$f#GC9SAxcdufQuErnRL9QRhLoaIW#'
    'ql6M-Rv^&Jh)IB}_OySX)anz<9~YQ+khZBXwr8ULh9Qf6cXrxOj}zD_83g1QGQopcnahcQw5vIUJiIWV}CiIT<R%VpPn(tmm!tj}+J4!{e-jOx8`GDT&}40&|x+q0X&o?12Q'
    'w(5*4nh*MRf0jQRDnKS*-(tZlme5O@t%8G$rV_ZM3)!~dEMBIYmNe79Cst@;jt@Z}hjF*<5AO^FVcNuMrWWv5`gLZkf1bLRL>s<d3aSL6>f7}NwDp<Y6Qw^Cr_pHpt=Zvt-U'
    'r*5TdfC$^W_oA$*Q~0~FUMh^z@tZqG<zTS!Gq6#4YichJl^y5_|2!!?(DcYukD&5tL{v*Hy9`ij-lU(KW1>DLCaD^YMvY?d-!-`if{nP&+3^Ybp(+Cs1R8$NkfC%;AsFMMPn'
    'LnU=B($*$~%)?cO<%##bkzT(mDiSCl#bI}OGl+)+d7WOwetb0XLBpiQd^<8|yytGr1!BZQot8p|AG1G6nPX|s4LX%Z7^bqKrndK2kJH;lkE(e;ol+^PX~Qa>E$Y^_O`Fk&M7'
    '{x(BySD&<9Z<?^kmb#P;I^6juZK6e(k|HlaB`#b<YaJKPyr!c$DbQR1ecp1iojoaZD6T}&)Uy_puSjz{MX}SxA$bfEGw)P^?ZhAdeH8nZ#R6SA;<!+Hy{X|yX-9`%;$ePl2B'
    'S#87;qj>8Jbc>rAJr9TCIZ$Jbo-)sSDgk4yEmvayUbz!tRwFg}$b;9P=o8IiAeO50c<2a9~=cUi7YGipdUTm!OUaZ+Z6Q7E&j3D7HNG9i?}%3inva{~aEjiY3<uzX5l7?{Q;'
    '0HkzI27B55ZyKQtz=-)nQ6L0*Q1GEq%lE3-5gz{WzC|LL&m{J2ENn6>QH2V?h*)mKD78p*o7fB1oNO%vvd_pN>1!c}8M{eOOL2hCEw%Mzl<=iu%b}B$t@^;co4b1DMV}7_lI'
    '0J+8o$>~)OB+b1{G~+;CTUXm9kH3h&wS-5GVUvff!R2AFn&$7+#|_?$C~*7YZjUu;C*o8QwXj~VJ9tTs-Sm%!#9iteBKhCg_QjrlCk503aaLbAj>u<5jmLJ*Zz7&Q?gK`x1q'
    '?XCP#jTMRY3-A!3^)=FsU563%zVvkkxfvubp(MAb~RP~8KsUsNSagaZ|u!~pk2a&bo@x}wdo_zR`^2b2!4==7hpTSjuIZ7u$Se*P-s=07uGEp}C15J=u7s@o(x3AEspreki6'
    'sMjtxp*{rD2u#)OjzTiJXmq^HWFs$usQ^kd&BVwUF|gs?_z8$%jF~)WDJWXPZsijM6Z@g3<CLm$u|17y5(cH;T17Q~uapt}bUiPSoyhtE!v{0~<L2y_E@v~_az=8-1Y}K%BM'
    'M$_G&n6Y$LHn{pHLknEnH$I%S~$T7V&$Q+>Ky;A<~>VYKN>Hhv4^khZ4-4WE?oOB=zM3sfs9~(Plm(i^Al*k4;%>Vz*dj`Ww~mxVHBDaKS!B;mEx|4_$QA5Am2(!<J{^0d-1'
    'lIufZF@st`b4K!KA0s7&mw(!zmOyS5Hy+#kR%^n?O5v15K0|2;i-g9-d5909dT7&G{`D|iZerbgc`+NTu!U-hclCh3d5O!^e+c{Batt=~x6lpLf6$iTFx)+Gffv+%jBfTfx!'
    'SA0{qwDF`#;q0BZN%^{0#ux&Sw(<R-a+aRoo#uGof0`#b>+xxCtOZ5A>CD%n#o@%)b_rvDuNvBNZlFExz0+n>JsS21Bh>Kj5|lUmpJ<4kY}NWm}m!}O(^@EOR>!j9+YHINgw'
    'BFQ(ra!f)2&beNN~V>^iC8BFK|$HTQ4!7$?PsyB$#*(VWbF!9CC<@1X?q>XCh-|M+2|cCSp;4@3#~%uuE66XKFv6N&_TIs61l<Q5Sd6$Zw#R}^cOL4Y1EtGFuq+j0upA6YZ0'
    'MvmSBNcCS7CmZ_G4e~1rwWlhPrebubcD+SOe$r$9s4_?}E|1*D0uhL$(}VbCXKo&IbJ#y8VUD{E^+?JoMtgNUQ@Xkrqaei3?Iq%%=DR&^c2vS~oyIkU${K}SQqRuVT5lU5kh'
    'rma$A>c>UU0I?=ZX+RodOv0!)2MCk@(o-TR`uVpnR6515s~5YAcg(V)AFn?rOe#oa8EVKt*{pSg{oIx9(G5e(NlxYRH1+q`E=8f^ES~Q}-ySc)swo;h{-W8BbP4)ZGqKN62U'
    'H$e|{w86UW~7ne2cjgx(nj4E_#R+Fm3Jik*=*iBnKt2fOnf_rO?cbHB0#KxKk{0-(hf%<MQsVs_e#b%{Bwyribhs?vvzBq0HrbgnQfeF`*u(>4%u{xufdz|oDgVA!$v7~oI2'
    'V~+cDW4tgY7jF#?W#9K46hD=rtOsIK>U(s2W__RBO~#t#iwwral3GuvnAyh9vaOQ>~jHworV=87s76=!td3jB$fhpm0sp=hxbXqQ%z27_B}nW*H9{Op=z7ChcRjM#UnKx4xY'
    'v_Ar(_+J;J={Q_wU+;`KTVbVGR1F@rs2iE`I1m5V{%&1e%ltMcbz8%pN!2}e4bq|^=q->QEFRpB_dBDRF>@*lh(tmv8m`0F7Tz9?(!45zbe<X}YT=z<7G<SNSCK+drx?+c|_'
    '<KAw*<c|n;3@N(6bRAlwXZ!tJwNQC@Up!Weo>x+j4E#c}`XE_lDy*>Z|N5Kv``nfE24%zMOdNsi0Kq_I_EgJ8COutkvQ28!E8avgMZlMoPn3*Objj4P8yRjg!FGdl46%bQrL'
    'G#)<Q^QDEtzSuRtJEw!;C3H&k%I>!8?12d|MS4cuMqS6+9U%uiopnd%?8<jWA<Wd0jrb1h$pw754`wO6z(<AXjsz2(hT3T+jM6T_a|WU?6Ax<*^DkClh7rh7zcX8hFUJp2H_'
    'U;~%~|#GQG|3PzLyrXYF%QF31kb;pz^C*@UAT7G*xP>evCFY8`)uhx};LDEc8{&3iHlk%GW&>CcZa#f>j41V2Z>H&~={Af=Nf)gbp<fY+ackuWyClW<?;S8zK8nrMw!<Fldw'
    '@8g}0YqCVn!6+k=?$V9k@&Sgx`H@mV3V;Xh|3N&Leiw8dsXCj8!a{$=pZlec020Mpj$UM4a+!CyNuK->BONv{RFB81{tRFUqG@8*x)@UEt@y3*~YgBxpCLDae<>-H0`D+Zv4'
    '*tT#tT+H)pSf#zmMd{IZ1!8hih!hmc<U?j)Uv)TZXP!bZ#5*;f~)^HCe8R#2cG)LNUu-PY-kdvIN$k=9-#q<>fsh+{SWgkm>QKL1*zC4dCbXGNW6(>22ez#W_Xh@Y#)Tnt)Y'
    'Dj#vAXkR>aYJIB*6ZQHncGGLX^NBLqQ8q*}-_Y(sfk^MHU72xSH9&atQr%P?koVx*0K6^mpj8sX13tE`C$Z}HIuBqkgCrh*c)rB6390(-G(n0P+{08E!p0+c)YX)a_{4c-AR'
    ')5}y&39t=i(c8h2A#Ih<7}KWS6~o^}M-W&g}4GC-P;i+dD!i(6(qw?^zJJ((Oct^?W7Gq!(1qJpN++bV>%I)^?ntA4RtpXY>D%Sm%Y$4?@?`rAuj4y04^mE-}8tw#KX5SGc7'
    '$Tk%Zt#wbr7IibU)-2DeCCqYxabZG*Ab4zGsK!H!5C1Tdl7G}^Ftvty7VIcQqH(B%ksiH}2p2_m)akVf!w7`~M;Si8v---~dh~;+($QPcU{2K7GbMTeAnPJR3%sdx1N1$hCq'
    '4_=$){JVFk3Z%=w2;_*7t$3KC!8x(!D*rb8$qyhs4rvzRJkK`qlXt62BmyDLcwKJx^ygw^vgv~MA|==w#3Uk4(jH8OqUBs%^tp|YYFwn7kz=?7;>n9r+`Ed18J*!X-wa*l+U'
    '4@Qy|rl0RkK(>*R?a)=qgREOzFS$%isXh%HPKh7%StJgAdAVGXJiJ}+=ScLN%Qqh`ELeYi!mU^p0Fn%lk0b_?>lfQ#fE8$Lkv0jiyn&TAz!D@eqS04?+yt4F)3?Jw6C=ra<s'
    'XiEbTk0gnLoS*>FKcy91W;Uo`^i!`ZE@svCG`+9j+fObnrU^^3PEe`sb;_*j`fRI(TgX`M=Z`Hxer=v<u>9MbiejweXRKg!bIT|FxZ`Wcch%?$t=~AJMVqKwdw^bcbZZ~`+c'
    ')=*zE^O1)uZ|2Q*&y^LjrD`lHq`827sb_VfiLP=(UZ`Nj3*r?vq>jpzUn1R;HOSo~58ruaMtt1w?LjoF!b3ZIoVL+Z~nc-BoCN_`n9^$r*yy?js9SJ8USqp(KVg_|%HS2ly;'
    'EKA=XCb=MdcmW%Z#5NrL>pd(jmNfL@_K5LRF&5h<Q;*{KZ+^Cu}xWbYDPsg$PvH`@=_51x$s1qXOsw#j=Bfux~^v^q~^L)r^=9yN*P;(}5an4#e7@Dva%ShQ82Qnc9Ohv98a'
    '`b)zbCpM%8#`MvUB7|ZjF)tRY{f|1%BWi9+c{}Fvij9n%QBL#BjCK6jxV_u0u_PGE?<*r77l{niJP@P5exipmLTpVFsAkI{@{t#S%U){rOhTA$WHEin3w*or85&;j(F_0Hy!'
    '^0{e5n$5@EBId4n;hulEo+;jY?gp7n#d>NRga<|V2V`4brH&TiJ=YumiAJ>Q@fusZu)(~x?DZw>+*(3o%W!kp2Hq8#+)3E4aRd4H);sXVa3G3H4xgh|Ku8t`K{aDj6_M2=Tm'
    'z#{u%HdNphO^eN+doh!PFgyfIgtjNSgPE_v-i1vV$sNlf&vPJW>7Ir(B&U%jTdr1V-EHIMQeAh2P*LWCBDaIjhawc+b3tAU+)Up%#|43VHgP(ML)McTYXQ9$-;lCGLATDyDr'
    '-%cKBI;xN^_Z_QNS*4>7s)n;uVj|9&dG)A+eI8Oxi}T+&(mjxE779h0}OzW&u`Fh4uM<z9Ky12RJnOfomE|xOQGqI<A}SynJU1mzSwhSPSW1q;$=4*jU-Ne-4$aNvCM7h$yz'
    '-Hp|wx<~Bx6i)gC~|Narfqo<4|X>)mtP{!|TvB}`D(jR#$reaUv#q^mn=~<s06BG(!UxNb=nU!YkFlV!sL7VZMn&SPr0b*n=v`WOwPIpZ6>-ZiRi6XTDT6F}6F)<@ar-2E=%'
    '0Xj0L|ulzl#_S#T3ZtOCjei`s{Ldqo!Jw;;~*Phw#RFe@frD9b*0E5THy4&dl*v)2H3TUAx)#AW7mC$!_y*PHEh(w4$k6lU2|L%`Kg-P_@l8jz-AQ^Sop0?aYT?pHYOrs`XC'
    ';$icC)oY`$1%XIre{<5h_Tk72j+Z}xXK%UFy3j<iZ4bjYtb{bk$T?3H*c#JcJz%Xu9*G@`O^j-)?Ye6aYl0W{+s%9G;ADhJ??Pbbt|h_u2SyOkFpQPv0sV?xSZjNy><Ifs*6'
    'j-AjtliLuwS5i_^hy@-TtMB2E>z``jg)(^Y)f)+Pf5bohM4O7TaJy@?z^6_7C9e!dK<WIk@fFeY+*u@UombTC3L$Q5NR6ph`D}a7zsl?m#&~yLM=~l|Su15?KKAwaP-hTjN4'
    'Yv5O5I<;5};oy`8({TQ4em-Is01%g@?Fbgt3$*H%i!7T)&O)XY|Yg?Q)Bx2IGIwY!lfpGi3n=tRkU0_yfFCz;+&)T$41KzAs%2OT3g=Pnm>=^q~J4MI7B#+nY_-)70IQzP~u'
    'gcXA*<MzWS?AZ#Zd9Y7bu6X)E&Jh(dU)Shk;-}=o7#)2E|Ay%gdXi@}87_p5ulK;c8uhPS1yiR+K`?7h;MnX`{jZS`POO#8W&nO7gEeBNXA_*0d(l4o%kfWRMZ5xVvw8CiUN'
    '>rOrAA9f2rZM%5Z0$WEk)-NRn!z1hKv#r}T}Z99wTh`*%?loT>9&U6J1{>$jcei5|M5>amb&yyHu11gh6%?A{ex@C6U+gtS}0FHnfSAxUeMqVniFr2%Dgt{%w%?P0YgbLw~5'
    'u7T!WBVb33g`fm7AAe?hC$_ON7QuE=$yZEA5MeR39_0(Z~%wY`a@)a`5(89eFxI#Qd}k=}k#yk2*LEF*`+$=!4p#R&6_d7RO;C37)lx>a-lDR~d-VQC@zp^nJR?uk2HUeuyr'
    '`YWY&^Lv2Z?@W8e=(ZgdH<6mj+-)<G+i~tY`3Yc&i9P7W0@c4|;KNY35dj9NkbTyf89IxU!U9<+9K!A(`UoV&W@^ulB;GiNPKaNxSm(pTtk-IR#JOful$??cAxh|uPAp4hC8'
    'Lr7JaB5OCLqP$T+NZUh_VgNvO0D_@Y8)KbnAy>n&_QSvx&7<u@4JGI?J|-U7+feC=ntQ!cWJ4-KMde>$QtXpcgxR?GT`O^Nsar*47z`PsX7s8XiguxZeH^Zp7w2b+EP7$`Tn'
    'vl|N0<dZSPMBUY9NG`O`nI->lVcPuX2j#osAml(aa5Q4qQ?HQ?voUw$R*_yR5Zh(LgkO?UjHE~Bh$v1w&=psR81?MsmGjX%tgmopfLg`zE-?lb=9!h_n>FLa2iMrsXbEzq+2'
    'U{Y`-*5|&EfMb<U<Ykxbwh32y}LL>-eQh#+?%JCJyg=bYb`(C$K^uEfX1rm#y6lYp4f@ZHer}W!r#PY)XlNfPSarz*@%p=j}6S?z#{ko(XJ;e#fyydG{&e$;oSC;(UnKD3j&'
    ';!MXg1k=$RfFi{@b#{F)<fcsg%6bRb)NsG_4y!Hgj);t`&c5bMR9>485V3!y7EesUUuCxOB_h>CAv;bfi#&S#RRmt{R(#xGQJ*@z&s(SZWG>EaKab481gEKk>8))Q6KaPa%a'
    '_+j}Bs_O*=RqvY8>*ZBdit4pe-eZ~`GJ{XmDQv~+^nvCK*D@31rJXyBP;4fDm+*-<Nz=Vkx5Q~Gp3c5G8A*5<*VcKhS&hnwGp0lmo$V5Qu^{BdFVM;ysLN`{5M}!?r~>STm^'
    '4S6^S{07qkxraZ*Lnn6#TsbJOxYyu~I-oIo>AY5x@|62(#LY8Xvv5A>!!p%IRH%&^hddqDIOO`8=HD3K(;gx%;jGK(ij+fV%c^^+eygNnx>Mg+rIhG)TfIDFRMTb%W~VL`hE'
    '5*U9Ah?$ZNYVg@41GDaPF7%~}P_&puqL%@Z_X5$_Tq1Wc=q>02;Fro^Rk-(Mu+tf_iRx3qByH=ixKQoAw1f3zgWi;lSP=@Qhm_*u=6v`mB%9X3K4|hObp%1VV=(zFUIr+oj@'
    'Vz1HVvYO6Huk9S^Y90Onsp6tvk{$Xp1KHw*(JJ1D2=6rdZW00s<lpV3Ov-(49-)iB#t|xBS_SvG{{Z+zH82xD!39N1I7T2xWTu>{aqTN5qUIcwAjB~r|t)}ccVMfodj`v{#P'
    '{(8+0cYSR8l3H7d;@N3mB$>8SwrNyEV!%QYj|B<9SJ{>ChD;H^fD&~#e~xCU{ku#H9~+GWk2vdr^O$<;8*87Vc-sOE|WoH)}}q4rNa-1$B1+|+fG{avjFV|yp?&HQ5Bg(1?A'
    '=!PyeOGTZ1)sL&mjzW(&MHS!nnR{NHofnaVI^VHr-60NZJEIfVxxn;0b-6<Pq&n4h<rR{lq>q4;5j{E<1$0ooWm>8nn7Sh=wHe^P;|k@h$kd7b7a{bvn{f6j93iUn)_S=1KE'
    'y+dA!2!3i}q`t!9vt*g3oJ~$WFx-mxx^|zlp22kt=%{oI1#P+T9mi9<sBtpqs&eN`yO2@Wxq6fd{oh^Kv993-}HKKVBET@DjPQwPH9Txtq7**?5Hjcz=iIpVz;NSk1-GgeuR'
    '!a}))J^h|mo+X1+wgjpx%5;0NuZijBG;On(bBLb<~NnwxkC%TafE<T*-qM{K^Qn-Z+UbjFEhxj~wCnrm>4l0kE_xqRERt?dWr?C~O``+{=rW$>i8Gh}U5<vZza9Z+v*(Ooy4'
    'z0MJfV1Z7oTVWHwKmG(2ph}D%0x!jmuUzboc`#VJBo4-$%sxNJ`bVb?Sdr<wGCR*vp*vpZ`{vF`JP@!W|=$7)xbN7hL;5?34BAVmN)b~Ac85v>6T_u^6L3K85R!JRnfQdY|@'
    'XC**<ZrzYAUU;~5!M!>fiubPH#Y=gf+ZH_ZOT--3>^U8U}5b*CmC#M(o^MC@dFLmXJt!F>9Te>nAUyNIPWX;8!*x?2BGd&=2}VIlxNKRs+Shup-N03ElYt~TfeB8GDfk2>H!'
    '8t}Y|xnkpZF#NTLKAWMw_5}h>ItL@s-Pa3$IQu6!OcR8Av0z`}EwZ0mYb~9BF`?hCfB&2SH$pvb_sa3I)R%2$yyn?On;~aQF;|Wck-gQO2U{t_7o=O7K2jal*=YpwgcMl7RX'
    '>mG3N~J@>QHU|PnaJ=GPcK`-~-ICtZ_r;u>EAh9U$R^*iRqPrp2qmQU0iCoBLRwC1h|88I>GSrvYUgL+gNeMWB?yaa)AU9;XBxWDzL`ek5j|=zus6>2mm}=5%QDrs$iATQv7'
    'uo$uX_yCgM{LG$V)Cbx$+fWevU#SnBPXYq6&?i%N4uk3(+qefjmN->DGuf8$n*l<)BP!TlbZ>Cg2y=ZH^xIc^itAB?*JbvrXEy4)L=#SIlv*S(OkEa3R`J*ykk(7E1Kf13?D'
    '3NcD-s&F{t(w`S=FV^d!mO_rs|s{~;Aw?4u&lNBm<c2;O)N8~E@bvjBZDf!m0v|PA`zsM;ZOCh^hkuW!xiry7!lVUb8aIBO+oBdm~v8LtI|+03o74KJu*jbCr2_s>t(IJ(BC'
    '}U4<f>=s)$IsIfaQPFHAZizN$O)&@FDve3_ggVVQgj1+2_qZClOtcGNb)@-;V{)$YI131xhX0eecj2DM~yzc)0}9`KR}Ov|c!+ZcUJ+ECs%At6XvV|*JqxKrf>h~dn&t2ptP'
    '<@eqDgSuzQfQ!rtBVKV`NhC*OS<$Cwh(#0-L$<5mVsZ5v@tPiM#EV1gL=44nk!|EVdDrSg4}WT#v^q2)3Rz8qNeP2@OBDx<&E$|zJURxxXAelu);B(Mu|CE5P}f2Bv@FQHBA'
    'A?*7og~-kJ-FtC|zSjJ-Q@&i3uNQ+$^lvJueUboYf{8tm6daUKL_^buK(YQ}W>Em$6Eg;)BGmN<dqPF4<}-`I7fg!fszhwV^~10D<HDi!1elaXZLw3CaXrw70?JXl$`bR-$l'
    'G=311F_lvd%++{&nO3UsqR$!Kah6n00p~l1prqxt~7N)te5>>|dXLH)3=jr4oq_7i%#lYM@zt&#uD$l2j*tAkKrKxc;Mp%fk2h*u!x+X?=&V1Ex5ZEg}6}fujuJf@E9SdeG3'
    '%F(OQEs@9#VRJ0^$|0tYs`t@7vCs?(V|eqx|G|Q!RN^lz#VT>FVRSF_MnHNr*>!;0gMzsmpg|>0b@1sd+8Hnt<}bIsDuRs%sS7ke3vpQf3}AJ*8-1w-qW-uz29a6E@IK{o-+'
    'KlI<PMfg+*^Hn-;VzLQu&I{Ij&SyW;@6VoxRt{|H<=t>hKI-^#7^JX=zIQZXPY^iOXy;rk%96HcbnzGA~d6HGscF85;(gSqp1$HhRtq6#TOodEu1LvP7!sgU_u$$87GD$<8M'
    ';{Y#9$~T4{zB<x9d$QRfc?-Y4XvJ(?ChonwO?s(9VC3IbNvs$tC$pXN(D@3gT9<-m)BE)Y!Rtd#uHBSe`q!?$q02CBXSL?33)C+L^TcaTipyeF%620~?^zEGu--UFyfD*az#'
    'w@_(q<!o<H*%7&be5nOo|d?ElQN26zZKadeK#ie`sC{kwk^xJAh6SNNIJnbo+=?qAS~lS^Pb~DP8{x-Vf+?1^H-Q&BJecm6s!<+Da=tHl|SW(^IjPF#g5Iy5nElfL<K6y1@1'
    'JTb#|Gy%3dcj3{Exk82CNy&&J&&u*rJ_~ScS0fJqo3k?N*O}6EOi_i7BZgN)_CdZvAKNEaUAa+1f9!728Q-_FQUWDWFbH89K6(=N!>q3%z{&x_&dQ;20<ns@=z$KwRr7YMA7'
    'Rm;NfBJtW&_|rBUV~nlyBLlm(C)?y^d30qrW?z#2~(Z6Fw#h~uq?ioar<p}?v}Zo)t_?s*|Z=!{X=F0sZ%vHu@iOc2Py3t_T9X*SeHVRUcEFsmlsQ->wkwZg<$SR(M|zvSOt'
    'Sn$Tfa!J^#uWWT-(<BL=LI`61jQnp8t!i_MrOcdmE!$*6~5>FJj-v}R7c2X%!V=x&;D6jalPTX5dU3L?n!yNmkefjk$S>XM82L;;W7X`g5{5fiXlYg?tEqap746sEyU;dt68'
    'm0IgiFg{HbqJz9bzbnJ1r-cv(8QNMfrw<5`N`^|>EYNm*!j8BW#7kp^GH*7${DX)AXyD%t(@Hg5yF{8u4x&evDhTc`YYeA=>^wD8JFBb!%%ps29E2U2D+v<!#$Wtco7#m<8t'
    'BY`_-Gqf>&>aG_Kf+!D+fXSodS6t1XMS?==wvRF`-Ryq{F_gMl_=TyQ@{Xf`>2XOvY{UJg9o5l9#^yG^+HpGLYoZj~&*7en+Lx3|72zlwmy7-k_PLSH5s;i%s65nS)|Rh@xi'
    'm+V=$O7I)vwQX)+5C?xaDP*81Yjw(5hx@x+SH_?w?|0~{{RKWnh6cR|w=GNHUI+uoCX)vN<Uzb&b+%)(YtjCY>u+v%97Q}vRJv4YDAQVMOow*5X3>4V5u#)bf7z&VeTs}SNb'
    'xfOlXYb68jop>%0e|1#aR(Mfc9nq>+k^nyWdjTo<?$o&2Gnxmi}t=o4%HX)4NHv~CPG7&%%jU=qcm5;&e*-5I3ws}1zWt&59l9w>6ioAe7mYNKag%M)^i&=%qLzf#$6<fZy%'
    'Kr{V?5}e{XY*_#``;*08RS@(MpbMa=6i^j)$+8QuyO>ic^s^Au#lft^-I(pqDUoMk^8k{~3(nA2ClQhKtX_lhC923(3sl-gvBJEe@Eh2>k};S1E0(w<utYq~@en|c7obJzgB'
    'l(lluymti^n;RPqi2_{e@g5DhLNNPQc7<xcS!~DbS}T0O`B(fD{4+@Dr&a^TXVPcu**^{(L^ZyPBgh`C4nA<ge_!(n#Il8MfuQ}SV9`p-fEw`@qy;b5RR8jy^O{JpShM6VuA'
    'aRd3n%~$`{%V?uBvwBw62QyoFFDuPKo*u#3r}Iq45+PDhy7Ld4k#!790|@P&lDxg1#SyCeF8yk)<t4Ca*i`i9c}y=lK}mVCC1t*%&Zm;DIzxO-?OENO7ooPA79X{MoydpD&h'
    'jbW4FXs!dwslrng!%7sL<TfhUMo;Y#h{4dAj%`@cOooN`{%p3;(c&yKjgFmQ1s3#RK@BafW4bC$&yN000Zb{1KrO0^O(I<FJZXDfBUTD|8{KI>vSD!>N6I@4r23_)$=`pp!#'
    'lY1|yMsSX61lIK1&kTY-RufB?fJzT{ghq2DS~VknXhavcHW#{gEd}?kvUm7UhB&OIFEeLkI;num-3LWQAE*xNl*U^TG{=Hn6+$fn7%gbCa0G|A517IH3ETDUqL+fx&EQAzHV'
    '0mAi<>`RB>!C6K?|jNm@F$6&mlsWkH96<(qdyrm{$G-XDk_Gqpp75Y9Lz)N|f-?BKRRyiZ!e=c14szH{fOXPS*711v4nNY0{e9&M7+51dR=Q3*?MXn0n*&8F}K_k!xQ9lqc@'
    '(9V!s$s^mvsLE6sMQVsFq$va(Soyud@!T%<Da&u#{SJeF4Q4jXwp1c<l>_HqBpa*4O#?v<j3^-z`#RkeGo!novz7AO=hUOT-^1K5NHtYsBaI%pR(^#iK<9inqh312Bt(HrN7'
    'xJJ-Ga~A_<iGAos#3uTd}9KD8<M#``u?^<PiKhAwRjiVV{RADseE8e3nbTi8jTchs=rbmH-Td%a7cWx8sCq)mxQt@+APh^P8wd=cQyRylDT^5Ne{qurmCyLtJlc@27y${o=c'
    'OQ*RAsfr1=?+*IgA1ni%sr-j%A?WsnPkOm7=msq-i=8O)_(MZp)Ud(_Vs?clWY2FsCBC)_4$P9oUrkRBgLgSZx#pGJ$v=p*jcAuyXzFlv!ymr1Z|HH6H@D}J8CY}tZD#X7F&'
    '91W_+gyMr;oV(HvcQxXI9(CsJPC@xst@Kk%Qh$-QKypx%q{VgFuoH-f&)K9E;c5MI=F&4?4n7dxebFP>#g@>m5VK$^IkcKl%zs>6j02X@!$ka=p5Uca?s`{_TYj^eBiYE$Z~'
    '6v4N=YKE@VX)<orWpUKq-;mv&@l!cegtX-$ex`{w5&7!Anx=xvM?%d#rMMRKcGX-hLd6}D-Ro3WlUiuobGtKo`!b?K4Y`yTeW>SOMy0TEvD8_6)D_iCdnpCOt$<{|fE-HE^4'
    '7<-J1(l!`duxtE-Ay4ow7MmRa?I70_vk^_>k9ed#B+d4JOPEE!L%gl*=R~+zy4Xx&RrJcVl!ftpRFqZr_0Qi9yq0OP0=3MBM4>&M{R9s{6*<h*TUTF<lc-k3e3Q-;)0SD`V>'
    '6mmIL4VEGwpKXL%thz8;$GkHY8TyHXR%cAWY1Q9TYOc4AP4h1W>)InuDtll6XK|IopJ(QsJ&H1@6}BF99#hJ^^)aYFMy*@}&9Fv+>2CSpWb4&kUWcQe~y300GLb0+r4MCv@}'
    '3vBYQl0ssI200dcD'
)
DATA['g.cuts'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;bkiC{#^h7Vh@GaJZR`JzbL1y{2Sp~GLl0^nSnZMd!|A{c5lW6sW;?`;chTAAoq+0ByY5f9-p^ejTgf#xZD4s*rB31F7&Rh^EHVUmV'
    'pcQ9$xOgODyUENV-za=(BlZC;EASsEj;dgU)oqE*txkxPHh&+%gDXt95|m+t9iq0XTUq6~x8R@H}nx+C(U=s;GQH=m<Wq6=m_Xe{d=!dM;&te6P0h&yIe)Uzf{rAI7Ss?pL<'
    'Rk6zo=tT>g^9z;B2-+1c#&ehHvsS>_gOD?;f+n$w)dg12g)2+j9{*@SS(`O(H@>G{2@|`?vpNqJ5byTfMtYC>?H*sib^V#Y=Y)dx5X(y%*SIBogiD_&xBC_TH*Ia^_g9~78g'
    '`vuP1KRDW|CRii4$2N1khfloN=|9iQK0V%*Py9gnl}N7Gk|=8$PCwhOK#-s_%2NMWh8J1z>lA6Q1@RQ0+Rxic=Ee%p&oROa(wX8d?*4i(Av(?-`g4e<5z#b|CMh}lfn1QL3q'
    '*wlh5Z0dBpUzn~oU>G6%ZVBIz|P5U6SwMrtLC4bC@pTd?@tdX7O(bJDKVHdyq6Y`&B0>%<PC#~-MZR7We*Dio8La(ynGJe*JB9qU_PqNE;>iN9bbmWZdcGL{tRP*iB5rF=63'
    'GH`l~=T|kdH!iCm69cEZ@eCtySyml?ZG=%bH2Q!<SoUYWo&C(;sZ;O0#cV0maqXCjo+8SlFI+F3(sOj94ol|`|KLzsD9_~fe_nc_#rB^aCeiLMfLyg6+}FirV7!gG+5zZk+d'
    'MfsFLky0G%03ZKl%Zxv~M=bLAqs(s=8Q@UcDY-)j&{cc-Gm14`n9L@FihnBqBJ(VQ<P0GS<DV<|*CIBr-v|Te95HPw<fMWA@BbVUnRHo<=d`%a`y8MnlTxbSj&%@ET}e^v(u'
    'n*HJ#G)tJ|2*&y1myQpu;_Pi>&^)PZcnPK=@O%VsA{$QSRWE1eXS>f6lEnDOw0p%0BmBp%3pw45h6VU8-x<dR9=3m86{d<}HLy()9q%X+(Fa)gCN?@*m>Y*BvVJ4=15}MZWt'
    '!!X-ao?{EOmvG*wZ({B(E?`Z5l!nQDOxr~oI1eD+j4azMJ4<Cy}FE`=7s{|0DxcX1Xr}qBJi+=Ija~~{`|Yvmdi=X*fid6rAl)C{MZ@wL+*bhvMLf@*vIN~QR1TT38XM8W8v'
    'F^8LFK^*H<=M6QZK&@QOES4E1Ge@!w5(N$bQ@CFL-gcXQFmtT&koMMdsEMdV74rz7StIxT<6F#S1rOajkd$P(?2UG4wF@3V|6RA~*q#Q*~&`;R*G!6511R=L_-DCq%s|Kq=}'
    'lQOon4O&_krS^qppJ5Nadpazf_~Ftzw^1a#mM)ofBIdFl!Gt%WV*SA9ODXx7X*A(Dbt@weS`%ahca}%Z(WanCuZL^3y!AkCy=(o&82*X(O7$dZ8W@3|+OH2(>wN5~DRnHkt('
    'u9M)Z-XPq^y?kyJf03O)mSW|DJrCE5ct|a4MrSu1^mY_e_f;6bCX6cf|Wb!?c(Zw3IwjOn=Tz<G!9orCzO3k;n>WEwU18`xS&GoC+%5ifyX!^Aph9gLkc!acei0xVZY88Sc4'
    'rVz+s9w>-Px>@{P1Fd?|eH~fvZ#$l+$5-Nf7DskU?FjWJfLs4!Bgp=33J_H3PZsP2!mj9Ppnc^?mCg+l1A~lU^a{YRPUFo6*JE+BdDy!Ak0`)QfxLo|0N1;(VY8%>7Ml|cIG'
    'r%s8rQ4qf!u~3GRZ+ZSP(Mn{%@SdlDOuhgyB#B20me0Uxu$aB2xpio^<z$%#y8=Belx$bf8!+d$~aReMO+MhpEgzzLSXRak^_tSP2xuD5$?a~<qg5z+D*A8QS|@-PiP8T8w#'
    '%PeuWrdb%#jqn96Z1wPT5z-+?QCu6BW=8TCQ5vag?9u7^Ygq-Fm@OM;{2bU0Z`{QZt!gxFYv%725gs*3{v!7H{$yCY_p{jkz_gfMdj0U3`B9n%8<3r|xkSc`cCQx7uHzefz*'
    'pfqFW!?Q6X*VlLKN5s)49dUQNfuNBmFRlGzOPdv_8Qaac76&d%HL8d-UvrQm`P9l%<a_MSxRKNCr159c;O+4AxpChSZ+ezyNOEdSa?nMa)@Y2FW7bs*JR~B&Y|tML2Rw@|Sx'
    'x5BD)<^BjmOKSq#In5Fc@QY_mhC^p|r||{YW>U?++KT^ZBJx2IMHouQNJ<-vdg+&e$es9*m-sf*QKjS`A|>E36{71al-()6___#zbmmE#EmeeNzbV2#^Aw@jD4C^h^pA@fKV'
    'xCOE=e<7c;tB?yB(D#X!_+0bUE?n>4_#b-XKV-#&hc6^w_k(76&eTYRLg}s{w-DIt7n%c5fDW_10nU}bFQwmbAWDbi}c5^}X0D8NTeqep5!;O4xJ(YNqa;|bssX4}2n-Y!(R'
    'n36Q=!M=E3?A<qWaWy2IqwI^NtXg-WKAN{5-v3B3pr&^&H9!b&U^7%w%D#s3$<g7l1O=8X1;Vum=pAA1*K7;=+uF-*24;g|8Yn?K7do<8pMu8><;o%IqQ)e+4!Va4CqiX!`1'
    'n^4AkZU|Mob8Qxw}_v~nFXOk#xP{P;0ECl8ITaZ}!vd5RIS93P6-*%XahM1eXb`Tq5wUKzx?HbuG=zIBob@wfV;CsCb=>=*^pzKglS`*%N~$Pwr8mlT7YYD0Ua;IvZHH|GuY'
    'lQ5SF;Gvg5S}ow}SkEhiTCza!_!MKf0rY#e^q355?3=5?nj)R*-ey{^)Us`v1_dp(CJ{?M^RNX5>g;owoo0N8jQgB5$^R5-MetoNzKcRTK;y5iuVJ`L7CAAQ*q`I{zlF~=!R'
    '$SrnIdWE%16K>SD9f-GD|gmf;jIIi^&aI)8zl(f66gmZl3*H7?m4ie?P>B!smM6#@%tf>8u@9K@3Zfm(+ox4y3N`V3#PO%|paUC&tvztj4~g00UscJWqN(dIFLug6Eya!b40'
    'r<$ajzY82k?gv0rfHRpF;T8&xf_PBW)C4v#skSc}e#Ng0IX#wRLXmeuO%QkUyDs}u<{9MGpr>9m!xnhESJ(SwhuWAurk4z}Jf)|x&tLelJuvx|6#UDGBVF0jcCr3l4a4SZR7'
    'DPG53}ukLdSPQb8Z$|4$b7NwmbQ~MFlN#u->*XRLP_PM+ql<YKFvo=ea4`H<Wn-{;d3{z)9RnasLn|EDvCp+`Pvj3or(P^0h+eV1XwtD-zWGHUJY#wkSR=<iDMC2=M5m2$#R'
    'kc!;*inCavL3T(ZHE?ahJK;IHj8PC*72EtKKuh4fCHW<lTG7|6T1%<l@HlvoVZu<Pn_WTnG$M1fgjmUcIA@Bwh1SIr2JW9vr#uxkuDTDbDvH(}I01fYifHXw?r5Mcm9b^Hp!'
    'h+#lTSH^UOR*CV8t(FePz|QT0AHpNeL8+0FUM(yw<lvA{M6`y|YC45Yyf30Le*sIZJ;!7NUgqgZW*%<{EQ@yFSCujW!~7HgCpDA|tdLQ!v0wUg-}N+nAyOG`GhUdUMU%6xa)'
    '8RA#y?#SyaZRWM)kzoeNsL%KV{39wAS*WTJCg^_P4|N9z3&@A?s(0=P+OI-aSdH|I?-p1<8bT41qpG<+rF`USR&^WJ@nq2IDVOI`r@!{45EUSv=IC(5{P2&osb?QW|jlB|tk'
    '!ICB$a+zXa0o!}fDb&6}3t(H0=4z{cjj;6;F!-)R^B*cDhvB@q&yPv?HiOJ^X-T&QOM2gk~55WY0u<lx++p4-a!Fs`xi!`v_a1F2HLYTW+KjsSkKQLdCccDyYn=sV=e)VH~8'
    '$8d4r1@NMfuuNU`V-K4QfceW+tXUABbhhl-P>8G8gf~$K!?&m-<m#Sja7XoT(PT)OQGz6Ta2|Czj~njGxap(NKYNY4KNqj6xpr_0jlF846}F~;@VZGm~rGPnylq8x>c(|{9a'
    '3gUsyjy5@sg|E6(-3Ws5;m4WeidXy-t5wCX-=`EOu0nNtl16Hu;Y--P{;Kc(um@qnoKuC|`GTf1Hq?;Mzz+^78q@<l~GU1G4yqL*_joK7ljR!*`a09zP;EBp3Nj@e#LYS8(u'
    '8e2ue!AH4J@853wk0C@sM^DR<-({|b?Y8oHIKAlDm}ryaH1GoNJqPym;OfiFExFPp$q`l3rHN=JxY*S*2V8B8<U~Nrk6nDi=AXo6^a(7zv;`3mL`9=BP}PsJ80P!=$?Xi!w7'
    '{OPk;-#r-$agf!dEAbo~=&-V10e38F3(t*(DS02RKVGzAmA8hnC<rpILEa=2d^KVPbM@rX?y=c!I?xG;leWzBvG76VYebKild|2<h&=9Emaayux*d185`STjs<NM&wNZ)D1$'
    'hb|3aebIqIZkAP=1D)OE4b9e5miI!WtRc#`e1DJRc&P&VqYCW(fE(#)z!$D>tg(>5l*f8j8G8YQdJ`RaRe`Q1pC{BFTRSv!gISaMEEQC72EcG*UXZ})0uxwd_k(Ne%B3^sBd'
    'KKUe<;DMRbfH*qY7ujULFw$$kT!+AHg&ou8zZ2fcTg;K8CaCP1f(esAH!7#ksf5*Pcu2^uVrDgQx9x4*5QP59jIr4UIg1@B6@=En1dZYjyr@{x-dWYpdy$Z8lFNjAK84nUf='
    'UI$b`ldcXYY1S!#6Ja?NI}K96h}h1m0IiIpA+e~(Y8vv)X%zb*>pN&@7wMvY66J^af{QNsA#;h6D^inlHJV+~tBtXpNRa-EvLC5M0_ZF0mDPQzsrU#So@7(h6||2aJI52kmk'
    'o5fCKBZ{z&tiM17U%3i63l9dnq>>YGcS@%w{-$zNBAJj9Z&^*}^TBd4Yv>exWQ`l1{m0}b5yqqjx+7`6fLa!<8!q)>Bu$ui=uypH5lrA2SsZ&}3YfM#f<bxWW5|*oBhXaqMV'
    'CRrU=ad8cO`^JFP5Awnh<%MaaQf0nqdF@Q07_1s*<S~jY=TiG3)Xws>&$V{R1ri+atS9CAxZ9%GG>vs4@|cb$iNSw@#@cUpV`(H69ywaXS`&CGGeqi+UH{mi)+pO`6JIW|Q?'
    'o-5NTaFWqT&eAW!}wTw=9j=XrXp&1#q!E+d}=O9iz_)0-7`T8aUl7@n?Qy81mYvt#uk|7)p6qh@w0v9AF|EHw)N#;@vQ%7eb$LHhM0C4kQ^c-&L!GQQh)oq?w^*>8(u<K>!5'
    'pCi-^JnrQrH>mkRqhnscVFK?0saz!{*(Jl!Gdi3Vzp^x3pJ6~unFVkdNk2D%^%9E`rrIh<C3J2<`45j2*CBIIRQAVOA_@Ss(imfahK{;l%E$K@Q`pe8S}Q<6|b<{<@}=r!jc'
    '5rnR_?4|Mq=$g+iwcQ~A8!y5u~0V8S2*387U@;(;WnGk7&N=K0o@O&>{$&e5X16SnujzIpa@)bqPzM7u~2zwp)+#5#1iszFrwQREcdqMjt?Z%8gmvdnSM*PGET=rzmKay$yG'
    'Ln}>*5lQ`KXuBSCe2RZCwZvcpfdRS3h17Igb~<OzFN93YG%1CrYc1TImk$lSVgZo$+&Bm09VYnK>Z;Jih<-FSWo^c-3Y(<UMF0+1R^$TrX<oq==pbk5_yJ5xG;(|0whub=wQ'
    'qlfFt@XvZ*_1h^j$f}NwyJ{O<0mY@H+m6{=z6QxC;R2U%?~}6;&nh3IyRg_DV^rIo*^~qmt(z3*ir)z50~H66pWy+!*8Az8y#l_O6k|>53@&m*ovAKzhijspm9{MG4cSZyp('
    '-R+!gSN;g%#6Miu)z^=vQk*4o)&TP{H{^Cn;^Xj8@Du*`bbm#$`SN~S+v9W!YZ@(*Hc$AWJRo{lX8Zo5If8qFe(~W{ev(G0u;#TmHKeq8*7_2Y4@`dO#!jXhRo`f)D8sCk(k'
    'JID>M)@`K4nU`bI+)#75?un`-D1QG7<-VbdFTjpsTRZgO+rJdkIG{8&f&=RX+@xA?J-gp+zr%mAE<8S)YwM7@8p^=-Y*k$gdp|GiP$Dh)5&S-PG{$!29elI$P42(w@c2ZfFO'
    'h2(yd8Az&5;}2ScpT<Lzs?hh6S2v=A3%pWvQGn18wT{Lv`{<23iHn%%!meiHQp<y8#}F_!QUs<duQM&X)d`Ko4nWqb)mgXP{<pOLD{HdNL`7Nt5u<eKGvGaCR0u6FuIe%IcI'
    '(IwcQvD_nXvdg9|lyGCY-VRhCL#EBbs#r<@%<F#D*q*`!T@OqntuVI6O);9>dNIPmk6RU{dh)7fzOk1q4+8Hxlm)uPd+z}O^Mdq`9l`c`T!UC5(T~qSGK#Xj>Ro*>dvdJ1)>'
    'j9g7{F`H#mw`8By-LJ{oW9Hhn2u}FJQ$x^4^L4zc>3SG*JgVUO;IsN!7O(q|ynjK$+d@g^oPsf2369D~unzJr6{IWao&22NK<nf}(4X3+<9Mz<(t$KI8b?=vY;uA$Xuc>sGn'
    'vf3capEbhGh!GjduLcu_o(e&iTL*`2Ca}Fg(cn-NNYp~#(4US^q_@X8(b&d|@>|CUB0@{SiMZO`H*p|PkB<(9$Ee#jW=qPFjGU`j{VtX;jqwRE6A1QWgjJHu>01GuOGyHI+8'
    'NkR2UN7rMWt?SfIE9|0izLxA1^YwImw|vd%Xi4ERU_p$qg+TiV^mT?CiFZxkpDTL(E1;--pLa6hU+|EqRuj70UrOI&}`<X=bI>968sjJ8UWhsJ^j-N`QawUE{Qs8iYn>1srF'
    '7$tg)ZOpy1gy2+=|5$Nk!yP@zPn`NEiN>Upz8`TNu5Oab>cSIyHW^5(`XrNAgT#n;#_VL{jYxzo0`wqT7C%{V3|%9by92a|pk{|G`7Pk?^2b#8@{Yjuk$Run47%sSyIX|g8t'
    'CGQx*J7_Vo$`Gs6I0mNDdXm~39W)ow{wDvFvHX7Sr^*dxVR|+{yB>0&cun6zZ}Vojdf39qZJ4(Wb2elWr34S8_iveNF=X82FRRYqT*AKsF%#G9vdsWpw4Kix7bV&GX)|Wsi9'
    'uVsM2v3^@WHt$37UegrEuR<M5HIu>NjaS2uPOO#h-=M)KC~K699j(W+Woc=H~DOCdAg|*4rX$cX1Na)guAvnB+P(C}RrT5!%hd8@-!Z>?`+oOpBWb3R8iG)ntSxK@lEp`+YW'
    'L8U?76VJR55=7YohpwS#mFU=g4!IB*~(V#S@PV^y9+Vf}z<iZ`(=nY~5E&GSyEi9p9#Z=j`HeOyRD;3DYIJ2l5a?xx7forhyz`>8w^UFY@Z+ZVCv=N}D=<l;;GZl$7dLa;pa'
    'SgoH#Ja`X$+O-U)3EaN(oJ6jEp07#%#j7|GW!O!aF~de7vtZQr{`ntj;rLlPIa36b{ylM{_Z|qeGD^ydEEeLE!ew}1GOCrt5b~RCgwO6l;yf&ASOO?o+M>t>6zAL;!-Nr($*'
    'fBGjDQ*wnCHYEeAG%6)!B(c>k^X+6X~r7gvL1$cWjyav&pDGN2^+xAO{{PARrwnsf>TeG~R<iQ%H$#aKGC9u|x$OE|~xPXTnl<v)T_cTJ{*6~zd@iMsYFLQI|qGNmI^%-U>!'
    'Gfd^ctcRGXSKq&*ZPy{zB1dM`BikRf5p~h^sTauSUiDBR0qREw3cIe{<sRG~_Yxc=+U!+jEc-_|YT20$1<OhAOx_yFY)p)c$>z2dIBq=J%z7+Zju=7vKkaENe>2dZLO1`<Y?'
    '6x78V`oEso-!Vd}2x-W+lRs%$VC>WIP+}>2LSeQ2_Z9|1znOb_bzOE?)}M$s+xNAk}A_^w$VP^0+xclH2c8(1CNc1Cofl0-Y~QRr)kEJ^?xw2q#y$a+mY3zj1^yi@(m<c1pP'
    'sr_knWTlFC%Yk@#qq~ic2O`LD93Qo)3!=09dpzXO0#>_V|p_Nhzdk&U#XM@{nI>4MG$M9MX$R_hp7rS0;Sv4{DpPpb4lWYRO?$L5?i31lEpy;RErm?u!GXLmup%Rh(DL;ADw'
    'ie&m_mniVPM6J5{lDec@*!-5#tI!s7#P$F#Y58#1Cv8>cpye)h2Atp25oVe7?|fY6K{*<Ays;d?K-Cfa;m2bH#6lL=l_JJCqs9QVe)i)g71&`=W0rBoTq(l{f?X9Y2KM+ow-'
    'c8Xb1+rLA(Er_Za1Q&74qQB{#F8Uz-45(V13~P+BQzF+d8@4P_VtCtY`5zu8vg0-mS7LkunC9t!$X-O&!{dy<T>7Kd61Z`lzKXA#PpgcTecMsRlaOTsLzSr^H+)(Wwk@Mocf'
    '#ccOTFD<XXd_HHUT(;BiaVQLF$peXx6g;@QTYX$3M|!GchjuQ6Klm4wpSlQqF27<~;ZAWQ4!OK9!J(>1;6jl)^C&w#*{-o*twM2Q+LoOji({pus1W;7BtHRlKNUuilIRjF(@'
    '=E9%ngy_E85ay2T|!=imwL`omSxUoG**JC){#=wJn~3n8=fqUO%2Nab~N;d4RTf<+(Bp{pdztAL{zKFG1v$gYO~6NiFZ1x|I_9@`3mepL8=n{gz`GCdbeV<jvKcbVbw?x;Cq'
    'lG%821=kZL|w0{1bps8l}ac6kZ2WQ#@aDY3ZtLm>d=P8UH%U#w4^U@9#YLu8rt}bKt&w9G`zNoiQhX>|UMacK_jG@TV`lg!`-^zCVuH|16BtT8XeyvC0Mq}KRJ^V$ynIPBt|'
    '0#JT{?wfDH{0P^ewJQ$GMzE=bELVwEL%Dxpe9XI5NOGa9kgIVoj4}{d{DKNE$81?#WHH&)uj*uCv^ZBp!s*PIKn|mC}2u&jRnvsjE(~SiJijsaXC2}an&m+a2!5@s5R-3XvB'
    '!JwE9%3@A{<I19%~Oct~C*3pbqRu_Tgc)pR<!6!V-=7$BjstU)V5rKd?uTMc(YX}c6Ov~Sj>?SoBr|KcN+gBoS1s{I6Ca|^cp$#vnt8RkOSVT$g{lIR$(@-P;d?1|T2y$fE?'
    '?s#VuFbw9Ze((XvNf;fdPiQ(}8fCn2Iw}{_aR?(cpp35==aw@E_E-!w=}a5gkvTkmwF4#xoUd;0W+S5uC8c8Pk~&DLwEIrQYex%~>q_AOUIBDzqRDmlYpZ6e4HRjucbN@50v'
    '!iULV5c^?|%{@A+wfCuMTUO8SlnM;VBj-?5t`Lw!a0>s!*6)lXxI&RQ4VqS1rthuXU;;V59zGL`E`f6)(oYpLpqBiflgT+m<Dadoixs1WUwICkv1UEa<(;k%SueJe*r%b=M7'
    'FX&!^}QtN5D-nb39D`-jAJV0yjCBEc!oUECLvjM{QU{Y}Po7v0)u^BeT+7lj)PDLS>(GFOTvl^MWd)#U6g7zi2NoC_)w`75K!WUgFqFsJ#1b7}GmxCw<Q6!rk<pT~;nv4Rw2'
    'gzWv{J#+h?$Txo<7W2IW5S&6!l6D8TM7&0vrvpLqj5$;6A&*2d7v{rfEetlDmo#lOxtZy5Bzh!4++edfWeWR;j30!<EW<8bEi)MldLZqPq7hK9dADm0xG?BjQ;FHUs+Zen9_'
    'kvqgsQqzwmtUn75fdY<?JAD-rE=&`K#ImXMf~zToimd8y9xS0C!*F8ut5a#Skux6fo{H~)*5lH3O9)@>pOi#WwHo;B!-K^AQ@n1q@%NAc_u(NT>t$#M;=n$(Ar?<uw(WHF9B'
    '6}16|nPMnRaZv=c?G>%?DiIFl&UJi1SDSEiQNvCR*A7chi>ULRKQxAWs}&eV$}6=+GXKMHQ<&lBzjR3H8GzcbUnyDs3CJun>-;5Eij<`_nAF`*ha!imx4knPD<dIt;GuOiC%'
    'FL+4Z-uUkRyGS^z*E&&djAf|1)GB7OwrNy&1@@L~q)lA7?`S)uD>3&_>}q+#~0dvkF-IsrH~BH;IMMR0|QIydpCPYSSty_D%_V6PH1n7lm!5))q_b`X6m<t?|}#jj`T2I07='
    '2)L(3zy7xoGy4C_|QK+<$!HJGEBtv+E$DsMT^q2wFVM~AmIyT%3c~XG`X;lyKcmZTEcd#xx&jWFQi@~#*f|J;$op9Jc@jnZPZ3G<9uJxL(t~5{!dcW0>`PM5znI{i7J@HAM@'
    'h+-gLHsCCsnG}Zvq!R{5yTymfl6AJ(zh_@cql*aobAUb$C*aRHqYT=8u#8tbX^XLF|Mfi_%&s?SXKxsn0zA6440DTBWdNyS{f!C8UV|yBo65`zQpmex7#F_d!i;?RjV-iWap'
    'n&k-qo8dFDO549@%&Re?Va8Ir5h818xD768=uBo|w8W|y}3prB~ufOVkTBhLAfHzxIk?Ee&gFGmlBkNbqOoF+MP^6CMD<R4WX9)df57ire)<NiNCmy4B~FLzD2Z2k~}({+ZW'
    'Cf3ocRWS~7ipju@B5=S!y51XvhN+BbsVoUMdRmIvq#yK*_%I>GCdsciFCmNEPrpGXgz8bHKvNm*5_iql0xwRhi$uMM^Fi1*lK@U~6S1gWdWpI{wXOyGWui%-;l|uCNK1jfEX'
    '8e5ys3}Is!e)S#DhzuB4ey{X&>=M9<;jQv(iaOJ`hR~W9=Izy}pU~{&G74V7;Gka2Cu|93C-GtES){6h3(gY-UIf@Y{rtP@qP(^+8S#G$n>|F?`||aMcsQbNR^nz9Ld+u#EW'
    'O70uR^o4R6C_Au@p#_<cm``b6NvtgRky&<0}%b>EOqXW!>x?td~8#0Gs)ws%Xx2f3H$)}9s{^vp}qg=-J5d2E<UraJ2LQk@efWnWbe0oPCUI1d1OJO)T;X0krDWEi-uT!?>w'
    'N{g?O|-jUMQ!=?of%%gV?4!U8V2nXFZ2pG=<Llt+~JM%0lIzW3p_Z}LN2kw3egD@p0!#C*hb=8L^F-nH)6y+%Xh5e?K!F;bZK|Axcu@js!c6~Jj_UJe6pDHca5`L3lo00i1o'
    '>$??2#CF01F3Oc&}%6HniN(1Q7h-=-XhyYo0Ph0x6*NzeM{lc=ZTk#JJ$Ot+QrU;YF*V=hhf6)YFN#rKsByDvbl5SgfNcgW7sUvS^I{O={tAP?fXfnSr~5g6CZ5O)w!_mM9D'
    'LgG4oY5KpwL;p-tPLn~YK`i*@HSpLz9Ygj@=V2BDX?9D1cdGG_t)fC8Y9u&vf#!bh1(ZL4h2Wmi2z-sf=Vw{*B_-$0Sf~bj!wfo}Z%x1|{PX+-fO%$1x7c|g-{Ja!$HROj>o'
    '}MA@u(yJG)wOpCY11F$yrJZj7L=NC&O+XTE2_$#P&Gmn8PIpIVihjqbu4!2#i>#2l0^$1PP-wG`e=tuOCJ5maMe7!FmLVZqJGs<QkTq-ghEpu|3}8B6hmMQf@O<BE;Ax>~vv'
    'KhdCFx#~m7`ysu4E(E-*Oa@0lp@*2B8`-+Eg9rH*>0S2XRt5Pkyvgp>JA}lqaaPcb8fWV`b*|?P^=t@(HXWMZJ<riWCC1PwevOWzD?Xn8VD>@Bo>fb+0LMM06o%i`Q3G0X<w'
    'wx3WU-*(+KTJhVkwr`x*c~VG5A55N*)@&}*1@M$*z*?zf9PBE(b@Lu<#NefW{iv8rX20L|K?T!SD?k{n%`|HU>37qnTu%Z`qG%q?IP+*LPm@#MK-$>7_smoMr=<gfKcz>`-I'
    '*V`j`O083BNtt-9MCSp0>^>GGib)w9SJy$Oc+zyqR$TmN>{ri-J%7$`3Wf@M=>rS`_q!;0FLkbw%NsuSUvJ@oi$p4P+@>*P1lhZYA<sGXkxiF5ENW~4Z<;tm#6%_orWD5#hG'
    'E5rPElu|^L1r@*eZ8p+RNsjf+>t>r%Vr4X-2GL(l5<2sr3YKXoXi3wToA}Hp;Ek;k5ja|d^*hLQkM2CjOpTf<iNe5tFt_vuHz-QdXR{Ac_gL>XCablXn~MnLv7&~gP#AdL&O'
    '&!3<!nMV(xm`X{QC!ys7Q2=NrHe2Z6v}<$<Bu3x))=@SedJ3ewsJs&UD8(JXqWC%&F;H{KKfS8jre8Wt)lT)kUm$#~d45P?8?nk+><T%5RLNBpLe;IC3Ld5kl&EFUbdbc`Dr'
    'stl^E^Q|(;#NX41KE$d;=z+L6naty68i~rX!24IL#skIxAMnl<-fI<!zv<M#MZov)kA#0Sh>e**A&P~R&J7Fx+_3O&lwRbWK?`aD|!mM=ui+Pyy>gX7~Go)ppe(#d`O!$VSA'
    '(T}CC>Ge(WVk2Ati}2s5C-WE3i~V1xfLPxfW&Ei9|1+}Ic$HAqLEO|-c$U*B$RY_9$914k{`FO=@`&9dJ*+6)LgJDy;d>+Y7?sLr_C#ZX)^EbKpI#HQJ+RD@V{n_9QKRPQv>'
    '#ujbm7q)1Y`){gF!tUUfSMcd$Sg8P==FBbW0uljo}<32ZNb6>5X0i!Ht#{Im!O(4Vk_JG+ngS<9jDv7pwR-atWCUP!>wBNu+oDdbZXl`O3^P4PA>31;uKljK70f3|O2)yx9='
    ';~HS6ojHlXH!zv-A@P!sr4cSzmP0XQN|8=7Vz_z2hm}@YnaWl<1HaVmg~ZKxXwEJ7y9Q%$QqBvr^5(*D`lr>QKWd)ggrmXvI8{st%ThPnvlB}0q_lDi)<U>4%^ty`J0-)F79'
    '=LoPR2rrUKey{eYFMeNuI+M4iX@F2-dwuMPPoFs$%Ij&80hfGR`CTFAq2gK<(#0#3;8bQFO5@gGTR2Syg3~vkb89uhSOnG}f!*N3}}it*EZ1{U^83Q#j*|Dm;pQILNgJX%Il'
    'duNpWm!vFK|CmVk=&s@}ibw>h?YkioEBedn&NFA_cNTP_}{uMPZV$fU%up9}}Gox3w4J$vvQ5wZq(EP+H*iqk^7cz~nH<pVh4Q5g-f^XCZ@y~YE*YKfGaeKU>b95sP`o<Tf5'
    'BM^Gk<{&NWd+nsajtrRPY$%Mvb7z$uyX)s4+3eCR@ckqqF<pD@;mlKqMh)ZIN%>mrw1j?b@-fuq)%M4LDhHZ`8c|Z@S*}puX@A;tLkch^Uf|)<yi=nQ9|=tl5e5hicc~{Knr'
    'Yf+~gBkkUgu|7tjC8Ph@t17QgE$tKlBrJ&#UT3Qwukfe<9znOZh&OYyoxN42(S1~FMW8!b%S=y1)7wl@j5=f-v(inQ_JA80L2MVTU7_)r@npKto~*uJ4CDmkp8-Sw7Szg2Ua'
    'sV1|NOVfAsBl65u=Q{B(c-P_P{RLG4Gw9cJ*`k2%hnW`AB%zp{hd0zY%M1~wSaB{cf#H`JiwMa`8d3oC3>1Wl=0IX(65YYrF90wYT06QOp>2>vU6-BP!guCdvr!;%gjP9v{q'
    '(fG8(vi?ltb^-v;9jU%kFee3Nv!}ZV3=^Giqu8EWmO-Jlg%n8z0dt-_5xH27Q@;c+)fBzsI0VQeyI)TiVuM)Xsj&Orjzw(x@Z}dmB5MNN0WB>p^<Yt(L6n90Z)Kp-Xnr3g@O'
    'YGbhLTh+Es=0;)PS(b-_$jkkJetI`q~TaAqhO@eSv#uqAl!0>e349lw;e)*aQp|j<L{k`4f3#-@!vC)+UT@?ibD9)8evUEgUB%MQl`S|0DAou2nT77(ApB)7B<s6tlA8rG4C'
    'K&=m?e7yh)JL3%@A}JWAYy2UpbLb8S|{dB0j9W$))0&9u7hJnLtpl&>39HAGu8i}<B3H!M>HNIPy~6LwM5a@8|h3Lfb}k`Tj-JZW&6U56l{y?;Nz8vFIYdxE-Zm-`I$q~0>|'
    'i?6b&cy0xEK8z%i;!PGmxNPV<^d16^ZX*T*v!C5c;NLy)XTRk1!Oy^h4gf&>F5ji3(V*_>sUZ(X@|&=Z#0ct}bBVwFw6E9$1R4UURlZy!r;$L*sUnI*is(#Uc*CwrB0BN+4|'
    'l9=Xhpd0m|02ug18-nLuKrFiURwAvFZ4X-q3f;Jo;ew=O`!|}06+A{^Rme8(fR(tB2<|C=6|eJu^3_1A>ovW6Oub2f-)BM~Uc&gCpR;<fZX!;c1hG#?^nMMPT{w&1o0BHloz'
    'hoyHsVB*$bk1HCsKE`%d4<It=SO^ME#5r<5)KBS6=tK@@v(pSWoMQ+&`cp^0qtzjp=E2qmKK-g;e@Y6tsu(;n~kI=EU!b?@(=<%my88YfnedCm@i<0kt!CR=9L)d27Mq_{u4'
    'yYv=2Z68Zn-^#ON=1Vr)t_|}^Xr^j^tlHOOsY#JHg#?DGT8Qfq~8S^-XTX-)C(xVu9$`*y7=<r3ci8F*GWixwy3noYPaq~g_b(f#=ElU?WW#^ap?6XKJM|8`FoLtWEHC+;Ji'
    'x9I{+DnL4f02G$7VJnmkaK~%tW=jCxSe^{jZV3IQVZhCHn?e*X6T@)Q8Sk$gk{6@?^;Tb5B`Px;{NB@u=c-B=z|-??TPcvo@L<oun&y40*M>9N&628$L{y%N~D*~+W>N>2Cq'
    'Zx6TF&OoYk0{*rG*bkTSXGYXnAErAS$rC#IMEu~VNeNQK7dXLKS|Im#JT!xi!%oZOwl?RIJqf+DM<8OrAW5!HXs=inbATa2o8cZglby7OrdI>doPJ)0HLRhoSy<KSmIDjv>F'
    '%U{bgnGt#RdBRt8KUFqyDN`!!-EiXcvO$^o6iB<L&XoeR$)Lb}ta!$WG<?_DT{1qfS7AqfR?DK<tziuMJotu?hh9_f8d_&3`XgeKOwnCLMAa_}<YbYmFuK5uDOtQraOrD_&_'
    '{iB@rWE|s{v^=q+S#Qu;!u0jm@*+NIaRnS`QRf-G<uvz(_*FKtG!QML*XhNlp_lEr9!2MwKjXn?DLho3=nHLH`&?wcf$MTYz$60K|(x23w|xT~53w#gCUVfy~fbhB>#I-L5$'
    'DFrk4txtTAP>>aw=Y-+<noIU-cqZ;Gr;Xaq;fs|IIK(p7KfnJ0U8DBGj+1|ud8}r99tbOgXLm~=viKfvamfnl>gBBiGmcbM<(#L_9b?9);HcroA=pHsKz?1z_Lk1;5I<-&^D'
    'cWNMMDL|8LUa{}ci8Gz7yydljYlo@F+R=soq#$T>s_svvN`QN8XYT9jOGc09ia=O|J<HEd_O-XyhF=Dh#A6TJ}j%Z2aht_Y>F~0k9kq7$!MkTI<doG*uQkKXH7T%#SZV(RoT'
    '^=8rCtdvRf{GI)(Qt96HE^eMzWgPqbm2eAW71dri_bFbgRfz_gX3GWu?^Ut>~KUrOk-6q6x2E2pcL^b<>b@W3JN)8Wi_(Cr<_B3a-qknu%>1V1jHDh)TqjJW*tqaf&KCcu^f'
    'H43huK1p^ZMxiDu#cuVm!z!N7yE#qsc#B&Y)W7F2%|8hx`qT$E#V+(z?`0VD5tSk7;NU&AZOo|}UUN4{!$1G5tUwC_y1vFM6!$qB7|>}EILLkvWy|NutmS3SoIcp1Ces)SEa'
    'n!U+oTSv7NZJ}>{kqEI*VGC)}|1b_F|q2@c09)6q(se2v^x_BBM!d1`XZWKZrFhN3zj(${ad=LeK#Qh#x+Ms@lHOKWfICs;NJjwAW?D$+ZsG@xp&64))o&&_*nBmwgHvM2&2'
    'sAMNKtW96SEo7b$JO4ajqPLW_avk}G~By<^hHY1KVhARq-Dw|*dEs5t`{xVr8Ea~L**`_dtRke~a=ghfK8U8^kXR1Fmb_1<@H|VAy+r{b}emSq#&p>M2uv9aLH3xDU|NUL(b'
    '*#rsL%j0--qQ!5iqGqf!Kf~~0kt-Sm_n6>JS4aG{Xls%(`f3hYoV%1*)&zm>aCeiiIc2*-Am@L(!}!=>o8dg$A5gfTEu@Pkn8Q|m7}O<yWT|15%}z0{72W}(`r|Qdx?sKX*('
    'Pn$8mfw6Y5Xo<#4RfsyD|-CD!MrwTEzjraejb$jSMwq$qdjF1SE@-M>kufiDC3IEcng=Hey(mk2RntRoHWHl<n+`5o+PU?~CFLFC7CRv_kNrQU}vPKxnpcR9Jhzjayym|L3Z'
    '_XJEverEjvd^aYQE#Fa|@h6h!vr{-VKuuzJ51K6?;z!_C0Y`e<$gyV+J!+nz{o_zN3il<sQ;+E)buCKP*24yqt>oM7leu}iByj5r$3o)pZgVR>p2^>J3pbl+4}NIhLG<drUz'
    'praB1eaRe<z(q^>T#-i+m3&+oI>f9%08LnqwC6IZ7{$=`N#?@W+mu9(ZaDv5VyOASW3fw&R3mTEf-F%0PgxheQlbG%saWE^j&V4Po^E&#u?x4YQFS9-C(5K`U#jHdPyGx7>`'
    'xwL#FX!uz^b@blv6CgiqYyO$Z=TG8TTCat;xDYs?Oy+vLD$&O6=CaE7#nETIT)(WUVml(W?XD7VYYr1}@X4t)?KC~c9#}@8S0G%k5hHEqJoqU9|f`Qo7yL%y8-jW7xQi&szP'
    'W(G1YIm>~O=FR?v8T$`OO|KDy>uxFMbTLV)Awqi%d8qbGj{fqHiNQ=1KRc1%W&w1y%uNKb`@Z5#v~vPu-VCO+nVXIK0U}!4l~^`K2fk_GqIXU$0EcJ&Gn)Z70;%V>xoak7{u'
    '!gPb1(hg#3~r6z-!>ZK7JwzZu92q$7mvok^-mpoy3j2!tnAtk55|<$K|N)`Jx2Mcj|SZ^7se<D<Zngy~#&7I$g(_|CwNMV(6i^e3+RCA9d{03xHEFVdN7-q7;9&`q-k9r0J#'
    '5gzzj`~;S`d~T2=Rx2t63sX<;s3W!`pF<MTGpl~=vSL)qXoi_t#H;>6V(?d0#oy?YW)4bte<H4|U^mVVN6wNgN*<&-bHOz!q~)^Kb0Z!`fSaWMD?ntl?Yu~vu=P;PZYf2~RF'
    '>Rw-&4ts1bU?3f)~o=R7utgwk*5Lvw!}0-Stm5D0yaXLEaEN0Z9F!$g$kaj5lmQbjYz}=8YW}RIecKZi0GORQM7IJ7DE5(J%EEBk_h!WVSKxP5QHitK@Z5m@Ukou<(82quUA'
    'w(97}>R7L|PZhNKB`+3||1J>H~E6Q?8WhKsE{2>MQGwNYpsZ3cmfu|`KX|pTZAu3YCYmjF2{K$Hwo^r@WGjvG#fqiO#6?;vhu#kmv0S>_^O8*^2o5uXw<@zz3if-0wa6TZP7'
    'hI7iVHp%&EE$F)ihDj<g;bc6z1YQh&1V({;=42rN|2+#SUle05)2qCx@Ga`^+TR05TB8!u1*SV+3y|2L(8CfLrIIk>s#f1OW%jY|FE!S5~4jvls?(l1R*{YHi$m+qum0yBZl'
    '37?{<4N?pPxkL+0ntd<=|Xb2hK+Z@a{AxnxmUfy!DCcN0iM;flBX(wuLG7C+7R4hW<7IwbxtZf4GS##?$WdersYg54D}$2cQ9GYI^?%BHLbR;(Ha^-jv%<qkNXWBrzSLUK#t'
    '_iVZioDDsen36mtE-O9`w%%_r0;M|&sBbBWDiNbett}+|xse!z8Y!JBL$AZ?IG(M?dL=_4GnTl&J&XunDl|PCTORyI+xGJQxD`pe;bJh+=Y|T3h`xMn#|k2QTZ~;7hPHpC&|'
    'qPXK%4>5nioD}Cd&c9kb3tk$6e3%L<I?eoZS}zQ-~Y>3MXy-I2YGJwSy5YL*EYL6Yu6`si1yyn9FnyKySP}sjt;b){)ra1b7X~K_z&NiCH$^E&~s;wIK)SIa*%g469#h!j2E'
    '6Ft_*4bk*jEGItuLDk_9AkO2aB&x-q8aIwto3b2NtZat66BQgnd=*ua$lNqDWb$~6vet#hs9O`70oEoq4@4D_*@TtK^ZrPSRT7pP!P@*cvS$Ctafnw6nn=e;t`)s-A!7lwK$'
    '#P=clKp`(NC-!Elx*H_p^3A08K@@{vuigg69W4D%XD2-{RD!1oM-&J>k_&_*drQb0(2FK*?{o3r|fC5!je-E4y)yVnWCAdc4{}1qd@A|zdtPI#V7n!*^LqgH3hno;c*ut6o;'
    '>MV4+K78M7MCt0Kw@_Z^(j7$ISnw?Sy?0)MsJXwskx<ahLEIeE`tw;sT<{BfM{82e53L@oK@2`bv8H=r7S5^#<=J|J9Xw4pTds9MOv7*W~Y<(WKDFTt5xs}f#O9Y12)!)zIr'
    '*!3SFHsLQ|r8x;Dji=!;Zb-`X@1;6;oL7Th^;lbSXMt(egWb(4;IO8-j3N~>aD|1PC_4*@G17Pw)2bpVe-|78Bl&M&Ze-0?=gJZ|!e*ch`eu&&;>S-J$>t>@(TV;VMT3ZpkD'
    '{j|KVi|z5<`q1xpM50qebVhj(TaqzU#ht#U=Rgfv=~o?BfiQfD3Wb2w|??(1d#WR)aBT=(yi82?z>4V;s{olrKXA_OF~0ev<Epy9gT7T9TSE<Jy_{FKI2lYNuU7E^KFg^S#J'
    'eeXi3$1*m@Flyu1=2y0x#0kco!4R$GBur+zypQ^2}0x6Kk#mxO+AOnd$V<ZS}MwA+8+tSxLWchF>WjNp%V`4^74sv<nDcpkO|JHO!aI!|?r=xq;<PTn_#ZM%%HWY6Si$k16T'
    '6sQFvE~>LpnYc+8NZazeBHLM#R-E-xv{WMBXGc3Qzf~3er9qSN7oQVoQ2q-Ry$yiuSGMQJz?WGn=Y8b_@c1$g?zm%0^KiSi6gL+txi35xBJZCJs>9vIT4nSFmQYFe)h(f;bE'
    'EPRQhGA9DL7wELAm>qKY{cW33kA##_MUi+~`63-AcXmU?vRWju>W*$WG;?|<D~4iRntxmz&pc+|!)ya-T)as4%iPnrjL5|7MyPM-5NGbGh$Vx2X8s(C@+7*NtjAS7-ZA3<)V'
    'fT47Kc$W7^I|mo;cAhp{a_Vq(hH$7+d_)W4)ZZhCyGbje9Gwg0R9|g`4Rtl6l)syUbAdR}TVbun6!xkVtU6vsCEn;nvU@=!7HWxGo1i3I{GzLOq}TVFTE_ij9Y+*&ZbuI^Qu'
    'XZ@#1~B^1F-Rq#u#2St-|3FMZ*@{Z}CjqP<{G{OMsc|lmRthhnawUQ^bc5U>3jWAt{JGNngNf93u}uNt|m|(?sC7{RY7}52*I^sH}eGUU(d2qh{^K7vgv_W)-JZM%}_MrtJf'
    'G@S%(gv;dR<VjA27SyNr=Bc6Q|uR|s$s2gPfDc@7fzd10pA>ZgM=?{4O_4D{m;8P4+Tq&v7rUlQHYNBi2dZ6up0;{PPn{Epv+uTgVx{I&G!*t~oSuro25*53X(Bx29b-|TC0'
    'M+~+%I}AFPPXjwX1Ds?jpNnteXlW4wk;pHl$r7&I~S3g0Y@|dO|skJl@c8Y6W{&1<vJb;&q<2msOOK}P#XudIBIckVn2NHfJAltJM>%hEF#WSQREEesy8Dte#5jd8kWre>(A'
    's@&sqJ~g&^Vh9eyKU=W)M7KWLHBW*Y1aDQ2U)jJM*)LdpB%j^gCkN(%`VHRp4q;n8V)u<wwz%zx+3A4ud&P}fLf4VtJJJs9~0<{H4<fn*S}Z-~}Jz!~zx!yr!@U)4#w8D@^_'
    'KayJp{SpY<uE!CHag>`e)URg*c|!H+Gw1{+DH7+jATS!P+=^%Wi^gihVo#Gx#aN(B4$|yXbVP9umEZu;`<Z$KyCd<>uuNpH9!DeSPxL!%0d32w<Y<w&Qq^i@{Li7lH$T%>CO'
    'go7_fKX07wf6gc4X!mB9l6f$Q|7ZDRbRP9Es|gdRE`_9Q~fbLz{r<SKbj6tyvn0wehr`g)|1a#5u6gK!W_z?lCXfPBoJ&t{xf@9LH}^4!>l^TWFtfzr%e9Qc?+@|KykDKdj7'
    'T?Z~%)%u9Os4Gsjfz;(u*#8+JvQTS-6naj)w*AI}x3~`!bvF#Ljdr0dUy7jHiNjW}V*t6Bdb^(sgPk0#OxDjsa!-V(kc;==M9g#WXqwP^Vew4UjuZ^s?7&nhJ*m4<aH~zp=t'
    '!c;#-HgvkGUs^I`^_cB&!va~=X-FvC3x?(RzInv+c)e<0hwch>Le60AjhX;rhkmG6!sGWwmO$crmGU5v{91T0R(G*m?C^7Rs3F!1tCf$v|*$vQ}T~c9NF}+pv!5FBI}_!8DY'
    'l=5nSS&@8F{~f2?g;$T6ZLi>^ugGX@g0Ipk0^T@>xIpNtGT)<#ZaJ`iThuLcKomehJ-Yzky-alky9spi9E0@PnW8%8iFDE1vT50?#x3s&FZA2GJ##8l&7DQI>_JLg%LI@Nu6'
    '{Z#3SPp)>Gch;Rv1z-JoL>D_{p>LU`0wn#=AxA>Qm2TfFqjbAyS;&FJ4T%vmAloa+O$=X)GG(r7C-+MOT}gcAkz8qF>;SVpc8WBt2KQZ<9YE_iE;S-aJWvTr{V_l&{wEa&jO'
    'Ts|^33xpEa_!DGr*s>_tENZTLROI^Up3T6e1~$l@vhK(ve?Qr+JdEJKMzJ-jQA8dBu{2U6yl$t;r)T|Gv5lr46+D{rQ-2(g3jAf;c9Z0gFd*VCoBj(>fEHW=isOzP+@Qpzsk'
    '=ii*+<!jn<phUg<`5h0Y14cZ&3Q+Gdh%p;p(0!Uu02upw`fhv}G?MTa89yG&qfR05Opllx)H@(967Edv14>g3{215N-6G1B+U{VxNX3CmcmaO5~zi3A+)48i;QoV3e8yx`I|'
    '2hG+`9pr8?1Os%4r?AaB1foCD<*)F)%D<<EwBf$6a@Na<L(&ZI6vNU1x*G1YM~M&5p}7OqxI9_QwAy7$eRF~GBe9|lRTZ9{qMGimt?ny;o3<aTqd_51mKHAfNBU80olLuS<+'
    '8%Mx%@u&_5NyK)l*U!cYIwgDqNLegxT-_0NTBoh*RhWZ)aclUPx4eBxF$OE0taDZ9OANbz^&xG@X-I!Cd~_Swa(Il0!=eIVQsFwr=6Vr_8BIY|Y;<?KcY#-VXA19a$|P5(qY'
    '%j#pgp;^FOsgQ<TA}9Q}_PJLe_REAXmK<$lH>MXXOPwvBG|Mu*Os?J#!GvYs-JE>U!I4G8$j>c7gx%AvkT_fMNxM1O_B-V14Q;D2#qKhDP+Dbfq8K2gr;q=I!0vaKBZ^dFDp'
    'L$=&rYgJIjvHLJ1HwCXg1U6z;nIS&9P~C{TQYXe7p9>%`d3g4^un?7wEHX<y3P<D7+uy=U%lOhjwQfi~nto>&U6gbWJv;O;l=G+1MGROE2D@RakE~rG;|%^`i)12f)RLC<c5'
    'F0l`W*^W-M*4ks?LJQVNF!C-{<_s2fRd59F9&31CU#Ux74@gWi&%@9ujwU|93j~_{(@`s@2l+JadjPyWE)OBr`{RgX*OU@r08aTBQ9lZ4KhXil}MYF2wTmp{Dr03E|><JaK$'
    '=EjX5y8ds3W;2T2fXQR_Ye-CN8%1p0nO<$gLlNDX^sjsf<GqhhK-ot4Il}S=k|LIO5U;}wr;^kZ{kFhuYl%+o6pms9MDH@^AXOKhlJT8hC^10B?M#%IU-wk@NQbRFj!rCoHz'
    '(QiihAebZRGd2JjNj#u?(3O%a#b_vduo$1O$v7evA@$+or@Qv{i02{J$(uGsXKg!xdrxKFgc_Wavl86XN7rrZUa_3h(&i3B<x+lg)7RsR>MOeD3m0gXy|TImr<N4<QWSKNVO'
    'WU7)Cv;5FSjvac5_FE@I2<+lgG!}hq!AkFAxfx(xLQupvce>VTs*UK??!FV^x|YIt@F>(fT1qaF5Xain$fE{P*_Tr|f2+V;b$yONh=V)8@Li@h^E`b(s=Gzqn8TFhPhwBup!'
    'D<Xhzs}8-=;V~n{Xzw=RglhQYH)G{|lHWq~8!djz;ZB4mU%Ii*By%>_tccbnJ;2GvQcdU=(hmt4@vMnXuxbj}RXp07&u=d`Pd`>dEvNGKwL;b37S{t|$K0$>)1R{M(@Yhk!P'
    'RnMqCEb=B@@&o5KYfCm=Ha{N&xQ!~ufK*#DoRxFdYc^vcdUyT8dPE7w%yz$*$Lzy*BUK%SVg_L7pf<qw1IIZ-Z7|LBN!e*C=EqgTx)DXJD?S>A*nTn(SXjWs$f}oBprgEwr<'
    '0!8}o)Yn|P~Fa<{BBOwqxP?)>0Y&qzZHF@n{eUm^$2#il<7#}HfZ~h|C2A(za=WNg*An-<!!!{%gIIg{`jac*bf!><b5Wzw6FLzWYSEJwv$CaD`SiNSOrQ75#sNf9P0$2`-b'
    'ZLLZDij*{{ot?{wk2&zD)AO6z5O3=^5^erj_!n`K2(p18`4H}zZXP;Mj#)<mMn&koqcZ1`ET38&u$Y_%Irm?=te?Z(wKPSgbllK~9up=}7ka{w;Of&^d#axc{R<Ptl#C42>)'
    '1f!B#1=j=IwM9WQ1|)3iTZ|+s@5zc|=w83OPT{MrKD1QvUcFB}Cz!To?YKgh_NX|F!Ud1EKYzAz>ddCo&2!Gtb#T@x9k}AAMzA%ZWH*`iJMao<Fua5}hT_EC%wIem=%uAU#H'
    'DFY)NxTJ3{PiB_-F@dW&c1lal;s%ZQe3BAC#ycL%3OpzaLaY+N?`(t1UV!h6c7pVTxC|$}^scPnIVET+@86mmQg_b>I^*ju+^uxsY%%Q2r1l()IcFQOgbAGlJ7nX#;+95(Z-'
    '@&M1J#b$^I)Iu9p>tT1$ig6{TIhVf2&?1vHQ@}=T(I&l#A6I>|XF(cOaKbBU;Qe;S(@aky<YgbXvzav$5C3vsA2jwlF68|qnl0q9?Yv!1qTMo-qrgxt!s}~9NyMcB+)mZD88'
    '*P4{d1<kohq26k1o86#Y5{6HEB*+4geKY|s=Z)G#3MeG+^P&Fi=rNoghb+$h^1$O#?#A!v;x0}hu1^Lu*{AodSpeOUcSBq<{WH6S;Kb=H5ykt6L2hU>CFzYXF;qzxs_wKRQ!'
    'gu&uoxODWyrca0rJ?^Z1$DpOPtNw6GR01HEb0ocvkx;&w}@lB7QJ@K$IwkunE={&saS4TF>TfW&l);>!4nNbhZevAge3W;1lV>hV?aHta-_Dct6AA=7uE-{l?J=2<IoJ{j#I'
    'g*5oW?BA)k>OXrB`GLD04~&O011{+sY1Y){*GmbdQ*Uk|kyU~1wyD?xc+SeT%y_`jD%I`8*p|QJ91i)Rg#Y_ec{vo?73AL;YRf+I=dpb#@ztxO%QyMn8XNx(yB=1IsPC@|<T'
    '+>XrTHIFFi(W%pOi!|t+nF~Fu)&wHF7Y)VMM{X7mv*mWWglNpzN7lJqx}%h+!ESYPq;nDZ*}az>8+~Xc2fuiPG{=+aYz%$zwPo9G@~Sfzg;*4z<mVS`UUD1zBPqb(S6>3WJ&'
    '&{sM~g26Fc}GxRo^Yli*<=BU3$_*SFf0~P`I6ImpGS)_g$O`jzU$!DP8w&?RCY0i)*7RZmt@Eu^*t&BMz|5^l#(BvOX7!+crS*P2NjCQsr$U*61$br+rMnbX`1*CW@7mq<~^'
    'G>o-)}v)P?(Jy}(!8p8?*O;|L)9LDD^aCdDa<YR3R}8H@r!g2YnwJS*~(KOVP$wW8aKckh#OfrGH)eV{1r6wUfuSqDscXxMX8rFArKq~j3HBLHBW<>eO=?)VVwPwS}{_ES<O'
    'TyP@kwwARbJIRDNhJ^>C0)u5lwuo1f^ox|XgOAku6nGhtM7GbhuWl(n@;ZE!`N*hbD!uYb&%1-0Rck}9Lq4Wm5)CC(GgA%+mPnw2^t2$;~!Mh|381i$Jeb3-l-q^|LkR<BpM'
    'w8gOmkN$K|FeThsfmUzoHQTWGN!oJ%zU6(+-BRt?Xdx?L-TiaU|GV1T4IH+_5WZsM<;R~iDH(09x;5J>dGhCs^`>@KTLwYRDcEY=mj;Qe*(o;_NYZrReVJjvXBm{a8q~r?S3'
    '31?%&UH>Ov)|M7O+kGE6ge5(Kp63RxQkg3UMn9HpP60+X~s4Y3zt$(&uQfjsyS8P!L|oDXyLJ`iGR=|8&`u{wpHhfViB2p_d;*Q4MQ~^^#~v&ZQbjr(2SpTL^j0i6;{=W|f1'
    'cY)+icJm`6EqEv!cXWjOvu4eRU%(`Ps!4%S&3z8}rzwHr=;VvK5DCsdP>pq?b=TstSJXBisFL%X?IW3oAt|cxNJ)V5zcHDOLY9m!VH{m^U(!a%Jvyb>@|8LbG8)?MSE4HOrQ'
    'I)25r!#{}d5Af;b_FaD=$q%^sAg8t4qAz5|3?-ntd%uCiS_p2n-&B|#KsrUyh|XXd9*D=MG>`a{uilO<j$-<LFAK)1@Fqymci{5e;DkBfLp|1R~(ie6HMvSl9AHY4VsxJ{FK'
    'I=HEI<R&LBOd$?}-W@-J~<0Z^Wy&O^=W$XQ8q)_;l|!|m=ww%<U1cEmJ85HN2?DgZe01nkv;sD88Pt#cS^oc~SRu{%xZefhIN-+8_(J=!(x&WIw3HcIq;uBi={mK^=2wXdIC'
    '!aHoWFg~s^S4%&<9PICywLlc3)?Ku)@H)rpJNa`f;{2Vh1l=|0lZnaPzG;(HL@B?!t5GPt{;l)%QbNua5xF`faZm{wc(nBbo}VxA7A4x{PEIhNsm%!0O|W=^?9$P#r^mN_6$'
    'Nn9gfc3ku<_C{5<n1yb_JIvSPwyFNNZYkR6qlbC}SYUe9;c(9d#h6kbrnSZBaykTX{m|0~jo+r1un5%F|{6z^Ij9(VHeF350FBJpL26OquPm4$=7yr%O&ohkHh(UF*n5!J^5'
    'U;&ycNY?~p3qrl@kE{V!PJZ*aI8j@A-UQI4UTgu@VNy_N=+@y{zs&+ZGMszB<PujeRY2x2Pc42~BIL1kl?2^c+*7DESJ2~Ny#+|5WYvj08VHk_w@Ah4r$cUz~`D|?v$cz`6>'
    'G-SI(Fo2rjk@%z+`dzycl+#fKE<wdAnNu<E@kk}bk8yg_9M$Wm{RMFz$9wrLFCE!lDp3%?<<P?Bi?71!-2wDWz?}HubVCwo$gnnXYll@JU^)x`<B_EFcS}$UXp;>CryFVP-b'
    'jAfjL!}cA^YBaFV$X5}88bCw)7=dg)_>t13UkacsxbSwsOk9Y(=B1=r2d!E_?|tJ6ec*0<VX65Xg@D#v1D`e}d&BC7Ww2{&dTO7ykEuD3V35JH=LsM_!U((91twEW@$eMV({'
    'nk#mJs>hsJBzqQvrY1{dR9B}*Drt)^La0uRMPbiQ?#Y1mkLIafuW@yNwg?jE-lRjl$|lZhkn?5YJ)=7e2?OsyNDxODj{=I5W#^Ojzunz|<Zm*VWY&E6m&`GAiVugEnzqi0du'
    '2Uhq6%np4#&w2mU7**O_NY;C~FsUC?lRK4aTR(@A$HYdBKhH&l9_Gy?Y}gIDGEo)i^ou^59wj)#Nwx+5F9-LfAufUEW6jN|`RTUq-XG@R0GX%y+?iC+D`?g%`sY8F9{GjKvR'
    'A=8+%xH@95;I0o<9qgZid{RA4uUq)tx#Nwc;hxEXnDHafNcP_2qlJzzG{38GPaeYa!_LVUlr~KxXW(2)$Xghp2>^h>E12H62$C&pUDs&w*=v~UUf!>1GHke4*BdH7;QHBcxX'
    'F7mpZPNoGIUbG3f3+t4C*|AHcnKj$Co^hURhF!t|9lhB*ac}q@3`a~?fTQq{@N8wEhOxu7uau?pXSk(8IeqZ3-DnUU09BT5S9EMrtZrxWD)m*8Y(ZF5Khs`E1j+1LDRdVhZb'
    'CT0tJ3Y!aX3JKxm%$1aF-!^BBWBAY+uRz^akkl|9@=79V>4s2BI#vj|k6O!+F68}hLnECF5EV3yh}f&Sya?Kah`>`eogXAL?%i3?ZMZ3=S0R_?Gb6ON|vo|r4F;a{)nlvq;q'
    'Xiq)PhAF=Wu6NT~{`10$lq>8LI(Hm+v4F#h&4>BkHTo7rU>7$Fx<JGU6U6G4wpNHTs3%E~($x0z`SE;T71z4imW(L>uJ@ZBtg$D&=+%J5tc3VT<Wj6(Lv=y8a`8`4EjM|m?%'
    'Z)Xu}c;_{H{UF_9R|I3@?L~^tXq5=9s;@mT>RG^|4`QvGY#$_;(svqCk~YXz<=TYH&M9KSL|>iS%jAv?XL-MMHU|?JHJkF?huSL!W4&g_lYrv=IcAdDRp|zZH&PwX&CLI|jU'
    'U*^>5-G4=qWJS}Ep#(T1IoY3F@2;*j+3c0bL-@G?{SnzdZ!zcT!pjmxcf6M<=tETfw63waPB;=SbcsI++O@Y&9q|v0<(Q)2rqYcYUr36tJ)OT!=iLTv^nE^cN3dKX1cAh$b='
    '5+I>UWjYN@I9NQ(kX(3!14XqZY3$2!FcJLuIl3W^ZZ>1>Gfe<Ov<W|_{PPj(}?=I(Xeg{oMcmR5O5t{FSsTqQOg1UY9-wOXmG?P&TZ|rkMQxI$kCCWkt#f^3rfO<c$=eIOZ!'
    'i1*k}3|zR3p#k98m{A_V<S-AnCUg-&Oc+vPwiC8A9h5KhBz&?>nLrA$g=Ca6aK7?%11*{>sn=U+SgX}t2t0?~1tL{m3Uw*}Zps!GjlLTVodjDS04a<bcJ-?H|^PkfCg(F0FU'
    'sl8beIK?_F%SPu|G~<nHq?Bm!MrpoLOZG}BTWJ8vEl>lWh%XZJdu+vvia_k2<3k}|HO?IRWZ#INVwR9t*mhEEK;rcDSgRUAY`(mo(f;sFJZMy1_FQPac-uUMOR;92irPxmRH'
    'A@e09ihpb|1EWxNb}+p0Ldr>-yd#!plbx+5f&_IuGO`H(E0$@HDB;i(K_#S_5Xv0|H}S?!q<1Ewi}lzVKt`zGExQmIN+9VzGNa0Q|#WW{KI<nv(-6_mLr2Tfqgk>2z?AJ$V%'
    'EBhSYn1Fh)Fg<tHy5AI5V1YnpCg7Xh~1uEsP;^!FG_&Q-OxT!GupJ(>RvU%?Fjbd(axKZi~>in){k)S>lb}n#CYp8+-rKV0~ab|9)5F#`e+FT7*8b(>LCQB11Y)DId<x4z$+'
    'I?dlw~(D8w2paBk_oO(%N3W4J0uaHE&w0p2D7fE^u*hp(GKiFOHFK3%3lpAWuJJYmJ$gIR59Ta?4)b0<6RgILBpZq3}zV5|GX?@Xi7VuZXq7-<(`*3!iD|LDqSQ&P9wv^G(s'
    'k-z}5`TiPEj4iizN#VVi#Ltc302`DG`~fC@dlhvb#((3fPv?t)asPcvQ&g=j<FWAqf6`q{Ky%?AWCoQ)O0=g%#;BIrq(x2U>Lm~MV8ksS+>E{_u^(Zknn;IelcetiD`I`Uo<'
    'Ce+#D)|Hmd5}%~aUGR0Y0>}zhhbg$^tj~+?3)U2QhSbLrX#9GATxJ@DMSVOX`1CZ7%2172bNw8<iEqZ%y2glq*l+N`;H9f7iFIjEHJwm7au|4?WUCqQ2F@)ioD~@W1-a%AnA'
    'sQ!<JBPx6aJfxvR^DoXj!~*vE&7pW&~<A@l~mz=<a%6UPb4<=5vwfP;J?X>1E91W)(zR>AA!+<8_Z@lsXtX8_|964$x=I1jammYE=-MHWzy<vD;{!Qr(qu7lW(D8n2u2CR@G'
    '?0pwTd#>snWnkCzj%hANwg;<U)xDf>-+{b2rPU!E~yXWgmZpaL)vbc>@A<yr~n#-dC#kSAoLdFMSX2kK3NM^pwIu02R$gELQq&W!vf4C8a`||G!PIGmt<3`Nn3PjXvXrq4e`'
    'kV3o@K+WKp_Z5t-=RM9Ti-k$qhtB-6jSk{%4U}-2DF*6J)NY;#XCiCLk&@3`X^wWJXUYk3cAUs(`1|J{X6t%0f<fVkLzXth2PMYZDq{Yk}#8_a8OkK<oi*Q{~C1YUbQg3Z(f'
    '=Yp^hAGuX<tmZPSLzn!fVVOO38?ca^eNZ~MC7C<XZXz(ea>O9gTnmV?Iq?ZSR_lOtf3?791T94ZuanF*}KYdF+SeEeA5HD5?mYbh-*+C1CHmMWDN1_RSHM?2F)!;}&%dnG5V'
    'CuzBlOnyc{lChW%lqMthClSC-|5%d1#E9P>!0rhs`WTt(XaGWgLCJZ6P)ni^f_m`;ev6jt>2+_FA^Zn9z&jNC;-WAH@xr5vYwKH5nyyRHcb8cx`3~GTs3B0sg5klX=}3{3yM'
    'g<X)C7tbOk8)hLp;jCr-LgP&$$5Hw(ejPWI~~6lzq;f{Y}K!ASh$9&}(CJ-t<?4XDhTd--95oLVql+s$zddB6x;0J9*f4cF91`8Oar{`L$-3r>GGY_o}(Y)n?Kg|G+9CkeeI'
    'eTE&*ut`NOL@q7GM=n%h^fNrRguvIRha-1c9^@Dw^qZJhbYa?=`lZ^*_GaytJ+LS%v=seLz9Vq??T14RUM2vl6VpH=ir8oUrJZd<}(1aylZsY!p-v)r>>MuM65@rX_>%-iJ&'
    'wGjjrMbD4jBmHVObB?Y<v52$Sug?XGpdEeQ+x`foAmeKh*PK0jx!gr*4V&}V!D|9#C<KPUODpA6JKT0-p1fN^q#^&tSzbwP<wnVVOore5q^^@s#EjKjgnvp*Jjq#Zh%0YZ&m'
    'iJe#mOPr%}y906T*bc0RlJ)>0%?#_x%snN9S&QqAtc&;b;84zf2JeL_siv-Yz!s0zOlY|2kT<gkUhN3tLGYL4lJ(rd}iczO7fmz}5Cp5&b&up>pC|7%DWb&1f*WEe9Yr|rDE'
    '6P^LuZ$#=Tjp#AtUSQvuCJv8Jz8WWQh1E=N0WSCbC@t$Z8#){ISj^pyO&8;-K6wKOn^nM8Re&%~y52oTe8*ZORcC0x-@zNOk)cv|q5$9I#kHH2vZO-cqHHeB#LAU?9O5x35r'
    '5SUS|NFXbn<*QjF#OT#fKVzAEc~Vn>T*m-58UntcYdqDUI_|rQ|8x+N9rvNTIW&B?xs%4hO`3hIR?5cIw9@ZPG=`ZIyq(QZ9TeR-Ey<0$=UP;f148&0IeEQDF4_Q7Fl1n9z;'
    'cM>*9zeEu5o*#giU;>`Q1U8&X{m<|F(ffO#Y;$;C7wSjV`lysKeInqqtoG1JiXJuh^&r&ppXF8_`g&9SX2~g|ce0_f(zC!bA)_~=k`WP5{THKA3)U4qVE_<r96qIFlE!-|N0'
    'm&B}hW|BH{aa7CRAoN21nuP0V)%6J>XF617@<KC*o9rK^7zwclS^9#T`zB|M~Kr%Rs?~ZY_px6CceG9bd)kxOWBSt-bb`7i;%gJ3jA0R_1yi}GD01WFunHs@Egw4)goUSp!Z'
    'TiEP<ftuGGN%nVr4V6O^_XyTzFD5Z?$nT>j+TPJonzxoEeCL5hy(l6l1a4f&9)rmqt-2`e*1&<X%67ovUA6s(f_&BSnjA}2deBjV@$+9_GCHvQ7|zx0uz=w+`7ni(!KvOHZH'
    '7RMqfhWq9uvcLPtBAplV<Q~YUvT95e_4KE^vGO(T14Hm&O+`J>hf1vG=s@NjqMaX`%fiJ}y&}9+2HH9BOU#zy+_8zwq#Sf54pPERpd;J-0zU0E7-GaiFL=-uV<d9I>E{kSsr'
    'qt{^0%nA!=v7`C^hCWH{(}qGN`XNWKV73h$$RC=z#0iRE{R?(9ieCLiu$dPk~A$8Ck0M+%RuR7hruS>9iJd(;Xpu`JXD?-Av|w-RNv&?9H+$ampn!462Sy)_UK?<!K_7o{B|'
    'Gx#4}V)USC`3!h`4nb~!kV7OQ?5yI>>#2jO{{g~SImVX8bNj+(LDzxiu>jvILRmpW&5A7g_TF{JAPs;7>BP`@H0$2gA8fQKb7bXAVPCl@w&ZpxBmj{fpkr?$RY!<`@(N$PDl'
    '2aNFB&C;nID_R(?<v{{IkR{psg`~*tTRk%)WT(E7)j}VrZj`WUJVjH7j`qg14I4xDLF>2aj(ndWiL~9wB11D>jmii#N+VbuD%dn-d}GDNH8`TdeN7>{FPn)lSna0WymsKtxV'
    '~tpRQ8kDTm>Zirnk)T}g5(UjCgveNBYZ5)6Qx;yP}P!d9fhixr<1+HJ<YI#iLp-I|Oe8|i8m=3;cb+-67jL9J5=_gV{~<eW|L9YwOTiY<hixC{q*Rf$-DDn!A{fEoIQRMe_0'
    'cHAO4tPLfw5%4(xY4)P`{<~(H7GU{qU8wv7Pz6WKG!IbbKY+F`97}i09+NupwNa`Z9U6}GSUFeEWOFobx^n3G&8=!dij+r>sNXFu_d%p31}1^=>*xrep6I*&NXD!stw=3>Dp'
    '$v4z3m=)a@(ht?4(Dl7$}22s2&+v)*22#c6aw2>x$;zHToaI4M4K}YQ6m3#lT?r7v^%9VHTKWf~&JOx{`2EEhGnE^b<k$^NMz~)(C%G8-6(>EyW1YYx-u`gJ{TDz&@Ec8M}W'
    'ByXQ7>!PhLP;#*<cY?-ORU6-3~Lu~5G7yDo!Vo3h~9j(au=@<R$p7nEc(`<iQyBSX;OOEUd{A*w>dAckKo46n9JH95`<-Ys9@wsktAf}y3|HFj573#~Z8UtPiGDn|){=h2kv'
    'soR!os%-@6y-E3JgZ78V7dnk!!RL)>=0xNCKGeY8Xb9LnmI?y*7%$tvl~z-Qaw?+KimeBbg%m+1zta0^{4y7td<18;C$qua0y*QGiO$4s&{_659kzSp!-$iXPvD_nf+gudbn'
    '0%;XNU4h+Ml{Kmb7uX^=P3KVl|uc558z9%@>$!Uz*euk}UUcnc}vwwCl6c!m)iCh&Y4?Q{x(v*VM`NFYIchx}*0&3*S;&GqM|tNs8_zJBxjjy<=kpeD)+`_6u@urJ7F%jj5w'
    'S?66YYWj>lqKi*fv$0Rijo6YoL&+CP=hcF-oO{8cagZ;atoZ#Fp`Yu3z7O}>p|JquWB`6lCAbT%z$&&E&_0?0nTzT)Sb#mqYmZ?>IJ|V>fdpKsbOPdnvhyS~JL!!HL=J{-7H'
    '85p3PT}$=5j2f4{X7xz{CQrcs4Al)`jEe2qk>dZ9vT1+x)3P8IVX=&sS*C6h0LYH&I^HhLud5bol=X{F*<AKITkIsN%)62kT!C>9c8rTUR?BuF~h`>TG_p;ESvmJrG=2fWxi'
    'gN9g{&$^jV<yNrzi(1urzxG^@9Q8bJJFZZ_vGWhYzB<^WXpT_w73^nuje)|+iq|2)Gl0xMYu91fZ7TkuXBB9a#aQXTSg@A9^=hit5f5N1?JbPu+VPQ9Q9fkm!hF6=OaS;N6L'
    'S!vZ_6st*s8x|5=8YvJpVedbo;%}j4Z}wrGX-~R6fTmd?}`By7=g7rXa?NKM!mO49OWjHS<IIL3(4KlKz9a8jN8%^B3CqN7tL)LKu&h1kags_VkcF+e;i3==m2CZBQ0PAk@t'
    '$^I(%2`3iNb>E96G>ew>9EOzu=-L}aT#;eNgSu?#K5b;2lmR17P8S^lyAJ;<d<@9k$7vckoUTSU(Rrr8>}=zoq^LhJ7*k2ixCWcrAA>>demT49Wqju{yXS;fFfXb=!0dKsUo'
    'TrO&_E(IjE*qn?tHn9;Ti8J_)3%a%?-~COotf0tMnQft=7r*pRj-1Nr=^E8_>~G3K0(R?Xzb5@**)3g0>{C5Y*F?+5S<1=;6Cxp9R5A$`2J%x2iY*oz0`&ZTgpw7lZ2-yT>Q'
    '|`7b5sM~T`lY})!6RI;V`Noz55Yk`EX<MOI)}N(L{}?7rA4n$R@!kNO$ADAnCV@t|^5^Yxd*V5kQI`30foohlY-?k|RcWMth+?g}V*xhYBXscFF*_vD_w{uIPiKP6WtuOh|o'
    'mYEQJ82|4yV0PA2amhjZ;Rw_m<tqbW5{tdO5p>EVm)v!kflF2a)Vt9Le?9{^eTO8z*G8%1Qbm7=2IgO0<I%C7X1N~-Ujq6aD_l^S_nu%EPk;r4*oCSHAv_3;-K4?;g3-0Vtd'
    '^8ZOnyC0QHCa6OcK!~hD)8yH^Rgk~EU?XHP1u$>tAz4Ds#>RbrgZ9GyH%Qq-eTnwY;yvm(t#h;DxA-&u>;InYS;fMQNC%$YE-LE#cg=PVrzxvIS6IK3Wsmfu?iK4CDLoLv;@'
    '|cf_w>tvA5{w&LuBUSb#q;I|a{j$aly3;f?gU*z8-fz=KN25CjxO#m8Mb+fTb|?P;27MPhVuasm+#{#uWxjo8D>rtyKx^&dYE9!)-KZR4<rx02jw_sxh2LWR;Gy7q7bDcl`b'
    'xd@^cLsO!_&yNpWO(HbKiQ5y_MQU%XO~l&6^+lqb`{m~F_)4kxVuXTq?|gHHfxFLOm9qFT>gkCro~G%f@t&0Kmtw-3OPXIhAF8}|m5<L=pihT>JbWvBrZjqtonQih<$V7@G)'
    '{g)*hT`X_pGrvS>0+&L$7+v)OH%q`2`7TEE5JQhu`%>oNqa_uB5+`f4`WR^>Pg1Jr%cv1GP@*(YH+tcIUR4-F`!%_t|g?#2s%iPB!RyQ$SN!(0Xk%zjr^s@YlxB07>$8pm57'
    'n6!Hx8U@4|6i@TKgPnnUqbn;KyPLZ?&3;eN33Z?8|0$|E8wjo8M%sqV9tz5klglDh~RXy~FBGEE3>GWGbc&-sy;J#68oPbkbugi|RR=ZwJnI*L0mp6=7(K}u2#G&lHrCJcx='
    'uOA8VBL01DmZ0aqxVK$d>R0=4duaV+#|_{lCC4im~SS8ouO8(*jXZq?6EL-HaN(j@s<;f$AX<t02HNPfG)hXo;pHigFp%VY+H}*Ly#)V-hVE8Q^4&B8`=wt)7F(E$dEd%id7'
    'ViV_xphwSbC>83d(?keO$6JqCzy*g>Wg`+nVGsKa6ml7*f7yI(9|c*WhH3?IR)vNB%Q(ECY7_5AcWvL>+j&rwsSa{#s?cWUfTi_Y#cl)Pj2)UtKvvJ-;YKAM0Utlv&@O{emB'
    'Ql8B1ZKwv1`;-eK-~-l(&Yet3QJwL|Q@#(OLXH#3oPC%S=Q8#8Eg<i<{ObpxuBSWb-2~#Nf@-3~Kly(%n`&5Cxg~|V^I7w54yD1mTl+r{u5H(fmfm8s_F=fIX;c|Hs<1Ao{5'
    '2sAdU@!knzMqn<&ChbGPi2d`rASIV8qPa0rVnk(Q5jN5ullj<7!k)Ccd^ZqpY=mD`2augvsI|y_D$PWNx%Oi7w<aAnV^xO0;EsF;~QgeH;v|s&KB+d~a({2u$f;$r3#bq!|v'
    'l?JrR$)1DO?W%!Y$!FBi&yHRp-hTX6JA@0<^;CHNVS7E=7kZKxbp6!8byG5w+Us$40#MAOU^h^sxKdW}v99fMt{SnHwa`2c$R&gDQgsQljkX_*1SH~2Bv2Ux%&nnmyg${B$A'
    'MsdvkOLKVT}gpxI<hwA@QrhDE2V9<Z9JQI$jmYaROyX?c?fr@#he8-2+ch%fTM{YE2&MuvdaN%*P!X<d*Y}&1M4$dryC4cnaH1x+dq!k#oE(Lu{lYSmi{Ex-i-_tEUS|vK9R'
    'e(y)1M^h_*!9uwR6AUUW+T`^!URBqF<R+&^qfrTqYLrNOa|8K5%PNEe$aXu>en_=DCG3SNx<2B=R-a?{EfGk)Kg{JAn_f?&J<(NLbDQ|}~B2<OY*s(WJ3K|Z=-Kn~A2(Z$vC'
    'XIKP>yF`R>k*YRfd4_tJ6Z2R?7uL;E?V>S~;8|$^bwM{YTJSxfEb^sy1Vq;PyGezG0l(2QX%SD5Qal8w1ymUS-lhDfhUbisl`xx&c<hTX(HW*gmaNcDORE;X&69{B*LTh&CF'
    'KeQp`$oqRh&8rEn7{~pqw@+1R-ToNYK(_I1cSfRRBz|1=xBT7q(7DjOZA;GYg(_#xd-;a|nz0d)~B8^2E>rDVnP0niw5|VZH;b&31r$Py#5WUT`pLOsZU(7KEfwI7VA&D|o~'
    '$DPW0J$#Di!yGnTX)xD2<cr|JU2HJT<J4A`d%w_OU)5xD>maJBPa!O^WfTfk`n@H_$MU8Wc__e4%`rx&nevHr{aZswDbt&EjkymVF+eH7K{t8Shi|<Cp)y8pN!(F|mR!i4_#'
    '4*&2*&}v!dHK9;J6)G);YhF3Uun@7PU{Bdx_xn7y4uevrxroIU}c!*zs?oJ6+4ZEY@df0I23JE5HN6Bu-yV0p^9QT=`N90wZZ(}YZ=!HbZ#A&2`&fVClP|E7Nqtr2@~yA@~_'
    ')Ue0_W$brOc2lhvFB^3MxcVlCo5f<!E>qL|eI&{U4!aQ56}7-}vjiK=M<jT&*)Y<>_12@wm>q@9JquqJ8|e~;$1GwVJ{@k7n?iSJ<KwHfp4GPpS0YWE!HQhJ@BPutXb?K!q~'
    '_&gah3C141lZN<X$c^N^2YGn-vmBayPCIi=Y+kx*f8MToW6M-@K>#$u;jhoCyUK(i_;QSz55pL_dOkPl8sJ~|1Qc@8Wvz$-JboFM)+_Qdw}uoYBFETepUYxG=5v9cm4^17Kt'
    'M`+SA4hwMuFWr8)2R=!kQ}{SoMCZaAY-w?0ALrwlJIeSN4)SF2E=9<9yTXWyn)v=m?PLvEnob*|^@L+tu;_oXW$0ZNm4{)!s2>=e`g;tQYNZQay5`uU!lO4d&-%Y}ExrqPUY'
    'vy2S_+$VI1P-NOm7Jw~E<u!*E6X@=KAwCU;)B$G;6ClLl{U!d?r&t4TBsPg{^R=H3dS03JPgZWo%1>_zj9PNj$r7bHyR7aoyAp4!5izF_aNWI!`?`cU6k>!1qZ2ytdwxRdXL'
    '#$7vDzG|zFAAWEZQ=2^7L1JY{<|F3Hc0F7KMtwxp9<cQ1vDnSJIyk>h)>hI1y2*uuPoKA<2W7%jqeEKmf6^hwH@;aZg(FLfn^}g>kj!f;Ol%NHkW$a(W|YkWc)#zT%FIvyX='
    'K~>H~XftNz4I19uqi8Sx<6Mj#LIxpNmz$QzB1j&vx48pjSV$dxpP8!z&Dt$Cbje<&MT1(_(|Q?S&770~V9Bwz8CSvY>GWn57Vt_6EKj+mTSo6_iPsrl<wZ+;QxgdCGR)V=gn'
    'u@AZQ^lGCa$|T3MHxLJA6GHpc(P$DHBDK+uSG&3-V0X;^KV}cdTAZXC2tN+OXM}1<-7(G)6Z&G(Y+<r=>pP<Oi1)b?c`EhkssRAynFI6)Cx23IS4&+(K626*K<-iMR(<odQM'
    'n94q&%8ne7jmQm<^E5`pWPQhqHXe&U81FYVMFrq+3<Lq&nH#DOzm^waIwIrI2>UVTs-4;toH<vyTp?_zVoo=Gcc<XQ<*v9e-YLX(+C&)on5BGOsuNr4iE5b$6B9xYSQl86S^'
    'q2MZn8z^tXgV7>~T-3Y4PT~tMMH~@0t^4U?F(MiXm2+AO7P@)>IZ=#X3+CDHyVs#&gwOo=z7WgtQgQmJM#fGzyi*!yg-w2qp-RPXW&Tcff<1Ya+gO|o%yN9QXfy+~pZvA!uF'
    'G!z)fWM98@~v}DfV6aHsDNaC_Q5`_dF4?0ro4eEMKmCmQbai!=h-s-8u<2z-D3|?JY%CC$i!yPL%Jc-jS#!mI#J!R={S?ketL}|fl`Oaq%0dNd%d6%9zxYJ+>AD`?2F6ULBG'
    '7)DjVmWOjVMgj(<htjquDEjc{+lu|9Wo)$d?=Hu6F$(fNP6eH^srsBdizif5fj%SbpQaIzI)W1<|Et;p#|h3Tt6+MED)DuR?<1{720=XYC9eM{w6gWQGiW!D8^;4mui8`Ei*'
    '#;Wv+8zg|=jTx{ruWk<MGACY17$)osbzg6f;cr`g#@!nTyyewdLP%gL=Vmk=Yt-6j3O@Hhu{R|`E^4H=FSUzSrR*jMz(0`gAQLK`X*xW9p?i7B=~$=$b`TIk%3?GCf)_035B'
    'dU$eG91E>8B_OTy6x&5T1f&_?-809)x>aB6E8XgK%9|-j7>nX+Qy7Ww!1bINI8dFg~)hZPW&6K?stluuqoU_N+xrnNa1cT_#JRFi<3JzVZGN!6g4U2I2rq(l_&zYQHIkAq&~'
    'orwfiN51weWS*}e3zdNelv0<iBV+-EEw~>bf`i%7>LqcF_O>}-VqeIr(sru?HjelFJ;9S1N14-ojUGM(y*c>_kZ3=fb?(MSN5h$d%#-5>rd3+i1<RIY4Yfk~97?(aJVroVjN'
    '!qC;Qv)u~?sAWlI8v8Y>?g}nrLKbyEsjeSPx2RWJMe~<>R&P59U>p%SImYRlj(1l!zALT4TU>lZ~BDT|55SBJ`tZuEOVg2f{bn_hk-|D+h5x%!ud6!;@iWV6fPr9&by8_3+A'
    'jp0~k^j`uuCmy7#seQVUBmnufFpSmioQ!Wt>}7r8j`A1-LBGV=(G1<5lyJdQfmnDJlKd>T@~9)|~#_d`Hy$ISsYxynMw>H)15l-z(1rK&dMUx$u809f1IEn+Y>QjK2Avmt!P'
    '$b6!6lSu3lInVY5+4SU*K*7~W{g0V`cBX-%ruvg}?A7A0Heg+Zw)WfA!C}h)kLm3ffUVnH-;?vQe3MxDl=|>Ns22_D!uSNYod<hiAYf7#Ge9gbowDEE2A0pQ!6H@XrkBh9qs'
    'B)<?&q4>AwhU@j09mbEe3J~Ep=boOYl`r!@$9w7g7@q9^;v=(m20~Jid?i37=6=jxt;EWY&@oA(S3X5+?PuCJy^@1e8-E9S<}L1nJE(Y>c{9t_FSZYD5Fl=_x{ChtBO{fL!J'
    'Wu>r|r@R+&mw*|?DIEgeaHjhE48w8!pAj4;E7{7KDik{;O4J+2UF$=Qu5_|;jwL7N|Wf^is*AM=ufiBh8-fB-fdW3fsXCJfcvHzMV?mJ`Iv`6PvyrgjY(|&vUAH+n4HxM!^w'
    'm+?_eK@1G!-A_T^CBzKujNE3R<Ab|UAsAcg^XVE%e=;g&m;jlehs@PK2uJLP2#Z}Z%0^F`08BY*~3tH+b3N(i$&S=ou4P%0;RN+A9u|=eJs;%$GuC<D5B4FFCP}Gnt%_qfKz'
    'nQEdB5B>vw^=`v^e&9_q5Tb7gT>F*oglLSYhR@owcnY0cA4I71dupgpWuGg7%Tr*=6Wvyu77h>2}3sO2y}u8b-}t;c0iY9J~d%=R8V8S=G5_Ajs&c#9mQ)Z@((64&!0Au&x;'
    'yDi_>+#IjS`n5X*F!35|<=gMLk$gmH*e+}RdMGnE+Cs!*!nZ41NA1z@avFR$!}J%lCv<a{|2n1AZeW!8XO;N|7`cb3QPDAd-!iND2!pd3kDil7+Sl&0WP?3FTReV$$Jp?0!o'
    'Z}A^9`P=`Vu25NsJ~LA-6JUEO3Kr4Il~%P+{OA+2K(<_UKu2sM;R6zGb9XH)A^G^u3d=V6!1Ec}7)<_;LwaLQZY5L-Y>kIsd{RIMFkK&(9p-H~wC0)Y6le!b=aUY=lU$D$Xy'
    'e3~3?F!YY;=@FNJ7)vt?mN{1i|5K3!|hyB8fjLwYEPl>f>5V*WpSLo=-PV!X3;VI(90Q%zb5>koSM5n<)4N-vk|8szG?~HoVg+8m1UV)8829kR23}Ht^&a)hmgCBfml<e}Mx'
    'pHqmMDJe%5S{Vxc2uU(co&0gcQZwooqsFz79AWF!*>F^RxC}&5W9>W{8o2d7j-%kU-19emd7|1R{YX&`JI?RoVQRH*|^^7WGLjQ5vC3V4p8py%nm8Z4=a9tAy!Xj=z%sNL;k'
    '<m!<Y?vW0|J#4BG}Ap3ypG<@eJgXi#YY3c**zC^0NHw`V2bVUZ|Q9r+4#<m=|43r2Wz;^zmE;I5ADa*>sTBwy*R625rYQ5DyS?=418C_zB+Fy7jD_=O$0gC4%C9<p38W79(o'
    'pp$nQRijG)Fjrx(8T{3ZVa9ja`@h$=C}+J*DKp-BKufO`P2o70@r^XRCaY+fQ)kizlnEYe_1|sfCQS3Yo;ghY(rbQy(c~~Xa3QT)lj-;E*ZDE;@Gn1S{c3D>VzbBqF^mw_zc'
    'osf+0lRiV)-iAREBhbJ*0laOBo^4B|&Vr(dkdb3;YYq%z#6w6(JM&5<w(uqFuQ^>ncPp))HeNXm)OtTPYRK1y9D7aHu@_sPW0fGhbXJbH7j!g!~ya&*hIe_}8fm*|)JmB{<7'
    'zupQ>%a=LD~j~Mbjci=en5m*1)&(5Sfo3UU%6u}o)g=`fnQZH({gpJ4i0|S3}azv7ha@j4T+1K;bF~ZXhSBHK8fQ@<fCz_Q09sm>O$>}<ikI!)G^E?SeB&;sZs_lboatfIvm'
    'VG{${NcFt2`2eywso=onIiG=dzAS**Hi8`Re#CLksyAfXtXu#%HP4>=`aH0Q8THA^lza+AeWk%ZM8K)JD3G2P>i5CYFAf}_DY5N0d7Nx)+lHq47znAqu^pUal9^O!iVF$hsj'
    'LJMm7`xPlEjVb|%fr1!=L-k(jPMj>BflqsOi@dm(xKQOzchzT6=C1yqBYP0Elw^w)Ax<ZF9GZ!;CroS$-pc4^ng{_z50Mff))%v3Ft3r)gB!!2D!F+DI}V#Y8`6B|BAsSp2-'
    'QgsDq1o%nxh1_TdmB1uh%6O6%YB3}Cq(#!vm)PAuv=ESg<Thxgh5)Xgo1oT#!Q-nI%0(;?evek+df~1t3TvpUx>~hXj|7i=F8|Gw6LnBP=mQczX7jsOgD(nn5Kt%trfnS~&('
    'u0uyD*R`H?O}Fxl!g`oyOiEllKwvyO>0SoZ4pQ+l<x)7%A!iWE@(JTrJX9apv3vs-bO@e>$qe!UR;|6t1AM7@h0riYPxq1ebg$))%A<$BcG>An#lG?5E@j08!VKA{gitYcny'
    'Y<T3AnE`YJ3KR3LplCUWI=q?7C%zh_;cA%BK#6x^WzYQz>sOXan@<#ZB-Fy_W*w+HvVH-$qUW7~RsjSOvX4$JaeU4!~<##irHh=*fvzm4lt^c8~DYJdao+Z3{%iy4Kia9?hP'
    '+qE|#hJe#`=~1>U9iJq=?O0!T>o^AeD{NHnr%Wyc%}zAe*GD?I?mrI{b<IAePv$1Yv;~u6j5<EQm1#nxY32deAIW-?Z5H4?ld{O>g^^DUtNl+am?D}u4IdqR`TjYa+0F!Jg>'
    '08)al_YMhZNK|8NvGXI+T04Bz4-px4rkVqWOT6+_W=aCFy=X}5jIOS^xbx#N&U%(~-F5;i4*N*yko|CMZ|HTBvM6q1WBD9a$OKG3Zn%|90<iP`}*`2k!(DHBS0KiR#yY@n6-'
    '^D-<{f%F7u?gp@Uof;phG{q9_N_YfR-;9}xZ#Uxut{E%!O&zX50+akO_-rA9S~z@Q94>OG7hn+|*nN9WaEuSRvbfOz-q-Th61Db|I`6Xw!V&P$_))6ejX?t*PFp&^p@--~O}'
    'q<X6q@$+3d=H)#lYA^H@w1_wVKz_3>+74xhJ~Ay_&9@Ch<5e(4Hs5nN}SOO=*D4chQzqn%o8)wDgR>ts8%+48=1jhwa;<z?my%VgrvOXUP_BMV9;F?q36*Zlt4a<PUP}MIG$'
    '>9kP^X=F5Zm<uT6KMpqwoY*9{{A5@DSx$waXT|I0-TP0?gPDXkn+8O2%PO_)+IeAyd*WS`L3~aTEECY{Hojqz))#aWxuNB;ak<D6oa`3Pd_>JH7iJvW<tGgNh^-);)z<>M6m'
    'EzYMC0#PmXRaWK0DqQ8;~i+~keuxkKiuAF8v({DI*$*wRZV+Vi5wVQYIz`Vp!Iv!o$tHy*6`@;bZ<CH;TQUNh~&r5DwCrqqy2F#8dTQbO7l5Pg8lt$%G0M73c+Z~{8}#`A!F'
    '<(o@+?Oou<f2C1gLV^QOLT-NU49ou^6uGhtA@0&+Me;Z3&2ip6Xr;;C;~f%vQNVBj|^@d)3r?6~hbGixszRa!-+S?M^GTKQZ5xyN);pZGqbUMHjj8_e`_!t!x_4<EkiT~c`4'
    'pi<N4D|*C|0frF6X}7iVx=C*5x?2g}Ow{3xXgqE9j7n{8cvW2vq7rY0V3lYzEj)`YDY;JbzE>Fp;t*>W6pGo1OwPm(&uxP*fLO;q$;GW_>08cs-WP!bLI<{mN}oN*OUF(PpG'
    'vvkocjSl_*-D1SPVFq2Ag(|H|a2<1)e{q<8I@u3VUpz5!%6^eByIoJl+hV@gxVU$;G)usW(8_w)ACS0B^P^!W1Hr5`cmxn1&b?sSbWPAol6pYF;2Ixx#6E@SZ!#u0?z*5zR6'
    'jH2}rDZReB^`uU7v2^n#B9$bvvKYALV3hwDKHEYceOjhsAnasEEe104}Z<Mm0Q62B0mYJR}bjVp&1gm|YD@%{5#PU|mMP}q|y<;?){P10$o}dQ_=&p@oJe&1K)XGs;0<FBni'
    'ym9|<Mx+??dW=?PdKFG!vT7P)ZGLcSYRHr62=A1vAMxxyzXoRAf0VA=uGaB>YDgX8w6jO^j}UmLqAj9s&x(7HF_^fP}~{k!-|MhvXEyGBG-%0W70<?Tb-E5YtT)rOgGC{PC*'
    '6-g-?y7MXhNO$q|l;_>3T6;}5@E<Lyyy%6u*Gjd<&YR&R+0k=xXye$k@6Qf^(HUm7ZLT|*>7rq%s){>OG^oMDAmxhmOC9DDxNu1+U$B4n<|CItE^q0@#YoMR)u%b7j=!1_Be'
    'J3B)Xc@Q!@{y52|L2|!>1!Z$(B-~!y-0S0Ns4xu<L>Hgua>TIC^T~zuP5-04x}rwzCG%>6_-wV1e(0iBgbw)~htQbh;7_}*ul&po!ZDU0752hD%M5Td9^D@To;Q|t)u5$Ap0'
    '9xY>n<`1;%lSfH3eLUh`owwv`tKYLM~|u)6?Z$+h!5#O*>Vp;amx|E?sab2CpO%=k^(>^t^|3gQaO&oA@sJSz;Y7o~r=eNvNd`vo1jPE^E7o`;J$ex}NA^zYepdY=@&(LmA#'
    'URHTv28=<FqUS*)nq|HkVi-gm*^Y?~G{+Q|{)ubK_kBgh{a`numdTwplq*s$nlJ11~WPi_&o;qbrBf>XS43m>Kl<8&=4xVs<MuEm4=*pU<7ufZ>cztn&@dKb@aWco1X%9Yqg'
    '-*si+ZVfb%C(xY-t(l8+!YxyD@1>1`VDVVp-#9<tIc`ugmic1YW{Mp^q}$11a<wO{BdCpbNlB)>n%Gpn9w}Vz}nHM!Xi<Q*-IL&#j7?6Rk;|_Z1geOl4y$nmfwO}8l*+Bew%'
    '^_+G{cu++!MrcMnl*Jrl)#ww`Fk#O3f%%)V?nNmaFA&=r~R-X8nvh-CY?qUm2`9ViU&z<(az#whcNYhOQ)`0M8a$Zx}y{0xn^QM8FbrnCz8%G*b+*~fgOFCu};Yjb!s4>@r6'
    ')v^ALN9sqvAKY78bC9eAkAOj~{I`>LoLBKEx2+5l#7CovJbmf36QvW#u!=v<S}>Aw?z9uFwVh|2e;1H8$ER{7E+Fp1H8zdR3)pb#*^<xK+^sTQ5<1c09Z$+pf@~fwpsV1aX='
    'zn0FZ<m-*9(Xg&hX$OwG!2I$P3kXvJ7kVcWstc)&QX9(tj?N!-(<lu+g@LpBu2q15oi>4y4u;Y=Yz<l$LKRQQZ^=w?#@Jxlh89KY`cqrR6(a%16kTzS7>{;5D}6%q*Ix_jZS'
    '9I34;Un-0b!VLnQWchk!Cm6g7B|4%zJbJdJ#^7Ws!X9Q*ZUwy6Ef%h}{0RhuLEVf2%5xZwm{Gqo|8YYoz$~J#0L%KmRD&T-Kvw&0h7vc2c^QB}lr737538f#vkASnr15`~5h'
    '50|C3R8NaBF3rv64%*SL?fR9pYhnto{d`*(=j8TF+ME%YInxgl_V5}nVYWw-jK9ieC+tqx#dTchI5MuIAoAs>WZ4!=@vLY5YJa9NkSj0rrqQ(2OX8Lf@jIPa~7V!;3zjWKAA'
    '9n--J0ZItO0!^%KB?rKN(QB*0hAgj`MI5!D5_(j;Z4+gnlkm^uvIV%+=><?ictHvy8aVz}u89-D?Oi_Cs8_?V;kEpXf|>Tk*XVAj8(8?4%7mgBYN$w^;TLmCl|2!j-vTG3)w'
    '`pK9WL<Db-N{0}SBtar(s%mYJPqbV7LS8t{(Us$}vxL6CffjXp;@f%0N3{US*Eo~z_EmWVgo!gcl@kbIlKYNzO&AjEZNf7_8m)%yK|h&e(r~|-b!AN_H1X71uCW$6wj<@fbU'
    'c3h;HBBrV~&b<o)f2z+PNo(`Lt@qJ@~$u4ogHtsY$VtBF_TL?Cn3BJRnPoNzL#5s?0%EVea_k_fh<x4j&@;R@lAld?y;Oy{{;$j3WZ9Ec1Kil(EDR6~lZb^<<F=35nwN?@qY'
    'YHZ-=aZ<hl>`=Z1FbxLXJbo70nWFfJZ;MaTVt4540{r>e?l2~u0$hnqAop<z&=-${~q{jl2#eFeD`5f`p!{bO>i&BLf%+A3_bbV5;u^<9V9Q8;iU@V0&D-rP3R8XiNc*C?}E'
    '$PL?sa2R90UlK8OWU3wN{1Qr=BpnYz5*vT@iC?qETw;<Gs|sLu6aWj3KeMFytGRd%p*Kdy7^qdH_{`b75ooe<Lla&>cLVBoVV(jdIZ6Ak9_So!2m1O_XjftAx6=JlO~aW-bb'
    '0AomYvD(|laxJ4l3dNw;pp%aYt35J-~mmw(z>=#5CtXT#<!W-M=55PR0#zU=oGDQAZQTl0uZEeW}Oa{=RK;s-(eG+=o+#}I7#{|3}El&_4?;8_&<S@DQd7qeET*;o280nDsK'
    'aQo>D^10a0Urm6>bz;c=EHEzUrR2RZp%mj$r*R>00dZ)l%w=t<KZx(Yy<PeY#9Ss1w68<r;2pef3%n7i8s4@FT&)0mG+gDz2e=fJux}q1Pk7AKeTHvi>cNFt3EPM_%T<4@nk'
    'yshnDi)TKe!J~U_!1M!u+5Nva}RRhb)97A{bkW*cdT@>hT0jqVE7#dm5qG?rLU#u%-Aklw?1lQU-b^#N_3gkqWn_eE&G*Xv*Bku%kO&{q-M#!W7!bEo!u_vyrZX@s(Nud8VY'
    '$v_88fSH9=fb7QV^j*0<BaVc4>QB9jCfk{;XnrBQqS5yip#pc#B!~#~HY)dv??lmfl^#b!ChkDfL3rfd)ggYsEt*$^lSDjbN7nh6xqND(N|1^JtqpPl{B4S_aF~*=0EF*o4_'
    '@Q$HwW=>1b-B9`wu>_5gXiYp1Z5RV%rBNUVuluia2+ThAGxB0;fL}M9d}T<&$|?La7Z>G@zN@(doeNQ5!pEkT^xKKAYt2LWU3PGicLU1QTKh6gPUDD_&I%qa!l9*<tqedVKL'
    '0kYdRsnDghOE@(D<SuC2c>`W?6L1IH|9;~K-eV+TBaxruA~%15qx7Iz=t5G&ci-;i)7s3pajV+W147NVIo0BK1$inf9?b2h};;UXqg#8C252fY^G(3ZDaWdLm|Pk1Ec3aLOT'
    'JQ_=*kQMY9&K;dOZ0sEtYP#W9U_jP`BnA#E>M(X-9vCzbH4G`*Fyip?jjqdgBfbFS!`~%tgb5n-M_}(@$Kq)a;K0Sm6mjb;pOZeyP@@Y;qgRT1yP*dRA2MNp=wy5F3HaEdVb'
    'x1Bny}bx_@tI+Zr3d<RGFIAZ_Z4+&6&UUQ+PjwH|wG=+nned@R0QrJ!hvd7mIt7(~31>Y7JnBlGYVMneb#3rr{Ic((JglH&X2_bI2Y4t~!r-HlY^pggPY(QOjq<d5m6wq9`%'
    '9mKUlWS3^3JQyX)8&Btfezp3M_N=#uMRl2&9qH;+I%c*48v5J&2zZfAi^BX9#H>G}jdFGPtL4~Lnos9&5m}7=?WpkT#vaupxzugcIxz$P>bpcl(Th@*(kb((XhMv0KGQ>g4G'
    'pl*UuY<dlN~ID{=Gm*(+rc|rF)szZ^rO6g03Bud+`?80!kYNo%+<*_BU!-uz_vPkPdf~3c&QRa|J^X2iA3<$3-Wu>B}#!?I|70D(#fdtzx8g%2?{M?pZBJ@qmbUt0Vk{$TtR'
    'aTVHvSTathUjah<JjP3eE@;`_w;H|W}f%qjt)S_sQvyF`exdIW^iirbqLQ@PaLb&`bGf=Q()EjPu@8Nq)<*_d%O|2a}Yk`EgXTvo8zYA)^9*8CQUZ=7YndS<wP>#oXY8v59i'
    '9aU6~v#&LA&m)<O!8~PaQb3^L!9D4^^3LEw^*BrBp%gtEu_~;QK98+>9-@XjG&TK{otmL6Cd21`bpY?bcL%Aad5HXuP`Ay~FV0cfOc1U!yZgcTvY-H3Ok`8JvfQfEG+DIR0L'
    '}(kVb&}y$44^{u<sdy+w36i-qsy!d4i-F=U+*_9Oi}?Np9##`J_}e8@KB75lS*<JwW-Gz{w$T1O307x9~e4fk+vE*;{4RHar%{as2wWiD2mwZ2moyxHj!3bB9$bZ~3)+mpYM'
    '?iQW+!qIKMWQl38h+xm$uLUS5I%8MEZarE5NO=Vv%pp8p@b#oWoDlORL`0-Eo&uZ)!2^^(X_vsizV)^6zsED-@Q45>d@8`1B@6PyISS?S1Dc^(>0ow$Q=+-q*ilELuX{R(|5'
    ';Bf_YPvrGa9oMwwx1<>4lUl5lM3k{MVPbe8HmX0D-rddoV7<EQiv{_iIemby&+Bjh?2vgBWvjrd4Bi3ekUbr1<Sv)*0p2r9CreF2zI}S+thsW!0Z1-^B`BsX~7nT&UPxg^JI'
    'QGKf={k;$X}6B7v_R)T+r1!rmiS*lk_$I<Vykjs=aLe%+Nxu%rwVvgS9?Cm3Onbh@qNrGyHE&BX4E<@md(ZaF!O`*Otaqh$Sr2|LTqB|RDTxLoHMm$Hup$+hU(Vk%O%grL!L'
    'e$8y{5imX=$XY7{9#h>@&7Sl_Pb^pFZA*zDb>qL*O5|hIyTW~z{4zhFKplz^RumVbXMU&F$MCZokA^`UTKQbl{|HK_SM`}BthI>L6i+m&0RL=W@7ff@J)!0N6rV1n-Y3>?_f'
    '~M<9Ze7>vCk7x=93!CZ3PK~o+4dK=SsZ4uZrAD+5Rf2jDIE+?C%=f#jfjkU68kLqwuR_s0g@X&kup!di|WrV{6Y04dMCU0nKRglIhOpsqst-R6h1xEg3Q=r!;>Et0ZgPq{%)'
    'A1G|*wa@5e>`ieh)oT;kp^|^+Gd`EN%pUL&iUcLOY%QnvGN;?@3)C2l}Lke2yEx|K)V1EVW&8)*+ww{yFvv|xVE@x35SG_Y}j#AP$8pNGQS`Vm+(-G_xEpjK{Su&=I>iaPv8'
    'Y{#!sp4)Fh%d1r;kgHRx1PtowZ<}xisP?9x9m^VcY)0bx@?q=hMyj4K#h3z1aQ{KFx1RWjyvokpHVjgT`uG3eEk*GCBF-0My@E4(v;I3RA>U4#XD%HQq2XD*4TB(a`u^C>)L'
    'L#tD0XBmR%^iao;;J)?nfJGHdX35d%Qao|0AX2zpJq!&n3cO-_#~Wn=XkVT5HC#`$E9blT^0?zmCeZ+zoGvZlQ;!(D`kU)PQwzssjnzT9u*F=NMb`x>%j5^{XYBLOsXYZVp)'
    'JysSbuwLg&DGRh7q9W6|to)4M2Op~jlPD*TD^|?YLlE+lys;zXP;iBw7pkwSeM+JR>WcnMwZp(g77~CR()Sfc@g0&3xR>x3fVtv69EGLIfsff>g#FemT0{NfMgxx$M`H?uy4'
    'P$%fv4I1Kim!yl9e;57+<5yLBn}jk(*r3TG^#o;BpEpV@Mq~#-5Z4?a*@~6nzG1QCbe`xS{6@#N`T+Gg?KTD1}8y>YzV+s`F4eY*KYdmtA<zBvE^<UvM=+qIQ-1YXInPFNBU'
    '@@xUk|py!JSL5hI8w8{66H^`g;@6#?9T03rqyeridxI1l2!$^^1nl8R(OFb@quJWZ7vY43Y^8Jvwd366hi)PjSau64wE#U##3m0MxjD^z{+pzMtwY}1I24ww%`dMnKSb&%jO'
    '@B?smYZgoyoOg)ik6m?J&TjuFQ1z-)?=RPR^JER-m_LNZOX&_Z~`6~KT#f6(2um)Z)*Q%g?gv4WLC=rAMf#hEbTyxTGpUOAZ!xRyTXoyko);&0&~sFXoEH?Z;5?zf!BR`P>J'
    '3#BI1fjhJy3Nk8t3wd5lG{ZS!Rrljp=;tS@U(F~H-YdsO!<(Np?8TXSg}AWzv@(U^q03D$-qybz7Sa{u*uPEx<}>|Y3e(_R$bo#~drTQt#5s&Lu&>t4WZ!8y}WJiN2tN)v6Z'
    '=U~Q6phR;q70_<|w-^p0JDqnzDhY7~6N)^C3nthqn%&a`SP*%wkOCR!5~#MgIG`RE@nWKvS=ZG|`Z{5^Xc(bjP~tYT!OI24>aSFF_%s2s_h3<LIcbqp`kP)J=HRhc9azvf0H'
    'p}WK?tYPcgW#_sHYlKR4k%D9wc{!!gQ91dvHa?mp9bOziY$xovjUNjv4U*f#5I~7X3)1vMfY0Qlx0gI-v$Jvx_a`w;2!@Av7)g#svQ~5v`byt-!aeqT;zMRP~E;r|l!N1(D)'
    'pcF{YKBp%P3*C-c}PSB52<+NN8|2Ku!6m?jf<$JSl7K)MnnDfz59}Kx`<may0o@K@{t!<*G0b1*|uF8K%(pT>-0_$dn0}(jT*SVhpmoSkGvQOFaf7d}~T%x~mGUT<eeNL$U^'
    '~dpLIH0Bz4Xb0(Eq7{XQF!DOk3^8Ai@FL*Rye_Spc16>x=sBhJ(P`W8>zcb`U?_I^D^VeO!p9O6p0a<81h+7i_WIUc=c6OUwnc)LTiXrTC)z+F0b%43_*y*7}Jw9?mZU#4do'
    'yWr<}WQN41Vnrx0Fq^A0)Hh@R^~2nm&pMn*`f+_W<o+DhsSZty`uyniZrlL!8{ZbfXM%bE`pD*_bwsL|Pze(y`gA*@ezaSimM#}c}0cyfaTOI|129BeAkc>l@&PvCB&J|~5c'
    'U;sr>L7(3HVHXQ{?`^mbyh=RvzQFI_ngv+b=$_n04+v3S<&A=6cq-79h9OR$<#rP}IcEOX`xf;%Vln`7?X}6F9#?f*8qxVdDsH`WUqQ7J{YYp6>}qn}>fVu=%De?dr5GNN-7'
    'LmOu-s(t8Ko=<ljTrt@#|2fCUO)#7puZ`LyWc?RJIoq(NJS~^b6{(EZN-P8JOZ{mj!~_hwm9271tAN<oPIzIjZ+cvJ|Pl+%h8iIAgIV?V;c+08(ZqbyL=_c~~qc=vF&E{@Ux'
    'x5DYDogomTONiVmKhK5#Nd|Z6DTkb_AIZukET!fnA!;siwFiuOsI~4~v{A_|k@u}q0k!m&nZN?>h0G{z)@WU<8iI?q9hZR<q<kI_mCPuyQZY_&clo{W4>)*MvAET8l2pDp+('
    'd?At(!w!vOY;g$UM$k5fwSb`=I9_Xs)Jx{z??&_1OWs&*DB>;W1Cfi!=-iHaBMCAV0i^XIY7ejrw>6)0S#;pWp(mSJ%E54I;XT+m=SiV;c+g_T<Z||H{t?U=L2?3C5hYw0s7'
    'qT3Vb6sOnt!~$`fL_YMc|k{`i&J(ZSBK1EVm^6o0q{GeDC$&_z~{Y6#P8ME`L92^o86A<|T$M$HEJo(x9|k>CJjT2qCC29qhnfSim8-iwNyZ?J9p69!M(O&xXQpRt5jg0+Cm'
    '3Yx;2=S0DlF8L*Swq;qLrofoM-SO@{M)V9oHwZEbNB^T09ynYo>AJW+y=Q4`cm2qd(7?p0*|(N}1=whJO4L@O@NImD^R;(Gy$406s==Gql}4y`1_b}gm<#v{=l>*6iVB<-5F'
    'spS3)701R_Cg%YHHwpr>1t&emq9+))M0BrjL92%5t>v21G=vAUhT*nUj|X{Ro&|DbOvR<kz4ooNwlCfwMRr*)-JIUA*&=qiNPqalt%%YmqJ@c0b&$wn^ghMsS}65`qEZ^sQY'
    '&5l!0#DzG8OM>6viGSDjUm+&ZiyJmtMtQgihkVf(`z^j6q0gIxLzjm2E<dln<zVd_InIS3@&|I>lTD1>l!J~Y>ZZ{t!mWNaN*#>@p&fbBX?A<i+NT*JE?qjRV1Vt&T<~Wn}$'
    'ms88OTjxVrR~HWs-EobytcRdybt>yDzfA^xo;Wda;ra><mTA+i)2p8%QnO@y)F-IJl;ci8+|MqMccU00}KT55+hW~{G3xQrJ$<vyFq0r&rbG?`5-;q;_swM_h;0ZFrbF*F70'
    '9S-lHAaBW|RLA{*Tq@sy}$1;=%SdGsEsp9^NF2i{cPPG0NYR7Os>gBhG(?@%k|Q1B1c`oj+=Mn#Eu#<xBgcZRhsG=E(UJkklflj$s7myRnvckX%bq5wez*MIM>#~x<Gveh{L'
    '15*^8RWt_vO=nl|kx5UDqoi=4Cu~?TZx@VUXH3?On0!!Rt=H`>J}u44&StNs1D*15%1x=&M#jL^&1@E=AZd)D^Wc-ENzcNlT9vDJ^L1n-ayj;P4-BA6=9(LxF=@iL_Z*ST)!'
    '5fwC7n>0VdkKE`C9#rL1|{$I$;X}g6pv5iIVIKUT<ydCik_Fb9&h5^DIJHGcf7$XEN)qG%%+<Umb;qbf4<EeJVSyG~SXk;1@F6po;nS09_V*&LwI&?6{LUG`8wnh}M`Et;?0'
    'Tq0n0Geh({^#4pVp4^nr|-YF7v+~CS242niYAHBSyzobGzu0{UzmeG#mcl$>>T&ynjJ#NX1PKslNEGBM^zqB;(?AJ;{t(3}XWC?ob;`QRU763VE6RMAfvL1ML>1w_DEEt<z?'
    'fqB!OV_=}`HKy)q$b`XYDe8aZJI4WX*q)IbPsw8@yygQaI4(!tEk&<^R?q7-oe-_83m(1nkYnwGK|Fyu#I^y?)ZaJmz$K{;zjrtZ@44~P(;=pPnxe4{^Z^g!U?OqiD;*w4p6'
    '^#!6NZ4_EuSlOJ_b%Fv3LIP80D>jkPckN|skV;P&eHrN*+olAE`7opFcVaY8|3sGF(&%vthF2R@-G(L`oXT9w%(Qp)U12rEC-4S|8)%8ZP$kOI|U><;qZy|>PR*^m?zCp6a$'
    'juD<mx`@1Iw(-yCyd%15caxf@Hz<vAhg3)T{jO&W552cD@x8~UDI3r0YkwcG$IqZ-ZfgQQ1d;oJbh8^)avQ{CQ6&O>#8u8FNV{ylc^c{>m2k+Y+OAo6Z?L?HlFHwvUSedRG*'
    '{QWnvI8LV)eM<DPiS9NW&H$eKvfdn?K-=Yy|o54vZ{xVua=U#su*e(yIVdalNA7+5BC|A)@9R(C5@dN;_^r+e``cYV9E?5%jW$?*ujR7%ynYS(cvl*Xh&BrZuF+e>-p{u1fJ'
    '_@1-(Uv(?)TRT>C@6tHpzuHG&!#KoP#%3JZMBWULhq+UNe)@q+M)LBOt(xWNrK~TK7ruNG7$}f%Ebc03qQr0vE`F*lCBCiB{6%};)H`Gzq1#CUo1uux_m&F1bdl%6PVIVWz6'
    '!28CL~nr`##iPr14uP%X6Q&gsSI_HJ%1g5OW*yi9*CGwgAg@IpKcpzJ83>J=Jh9VWvphO=*P%CPpiagyZi@vR_uIWtQPTo>_m~F#NuZZg+p){%z2L5H>xN|Kj363{lnyLTCw'
    'p6GL39M8BJYQ9=X8w`dubi1g{XIpJx~iyl?Q#V?tI|IouqxE4o;=+3&2fTB&qq&S048`XJ{IK;V$`l5g#N(3BCgIe%*`ds%cT`~59{^yJ>`_n9dbvSJeEdiOnK;Ig+sNnwlh'
    '&sTAP17oqzQv&^0nTtG51XWrhpqv|KyQiK`&e-`0-pH2zvKsIN;h@`SSzZ#$5hb&?<QsXHqfdvcxS{KLB3eCI^NWE$lMQRoVuOn!%u3C<=4`60=)s(@Wh_{lp=&BCsWt)+16'
    'NPcKKRmhb)Y0?o+X61WAE1VCZf)c{Ai*Utd0xsW6C+%X>kOLYX45N3^GDLzlrw@BqAJp*dP9KP2zeXO}9S(`tfol{uYCPz0e7>v4||6$w(>Omex0lH76qmb_%W~869RAqCda'
    'yH(Z4Of5k%{G-&njjc4YZ73mA3zB5t$H`2EZ6pk)PQh@0M<(I8fSMlJ{@MMWIabSdJ=dtsO$vn}}9&Nxc5(%JxyYlj;rh{@XW2JRAGS}A_2*s3jN6M2S*Ua6l&e~UBU$Mo@W'
    'a}9V8JcUOLJ(EyqU((bs(JTFc&nq0=DW4ky@eZZ6a7IoWQAAWWnsKtqOmHCW$6=7P!l0}V1GK70W&Dq5+diU1Uz9rThr{}BSdWzwAcf=d5oesF?%hNkMtU+m!QrsH8yUiF^d'
    '+XynNC)8VcUCH%7Ntjlnb0=mAqr<@KV*6tEHLCek<k*)88#O<DDD4rtNFT-J?V1H+-_Yz-hwfSwJm%^=T^6LSb`zGoWm;>U6Q0$k;eKVdlVU=*MOMaAdk@)!HHsL`WmEEXh~'
    'j^zj~j2fQuo<ofZ8LN*mQqUNQy%BEG(q3-LaRXgl^ps^BGTM(|Tc##GJJ_f$-P|{sKGK4?ZI#UZMBzAI$b@^KYJ1skS8)o|zxIw+-1+T3#YuyJQ}2>QiS8RjJ22g&4OZO%(w'
    '4FdtlEMHsklGkAc~-En;&ZT8p18SVgi`~6lNvy%bJ=@iAxvG0U>twoQwLO{)vEa^ru(l`hF4ctNxX9%}$0c(mn)ftWF)2)(@`0%;i9tC6k(Te-sTaRq!CY%Sr-3%TIlLn+@g'
    'Hq#xrwC*afoj)t1JlSgNXmokW?0OBJ%p{roZm0DgDLo%M1g;RfECwlJmTD8kso3;|qCGPTV0+D3XNV=I5s3>!Wk57S$T|y_n(;23y2^ua&^<>#~9*TmgeiFvzZQci3Z$pRNK'
    'qGS`Y?oExPr<4gGV)N^an7s?uG>cU#X2h(qCk-u?GzSgZO@Gm!VvgCTI0z?S<FgEQCbq6sU{m#8OCo@?EQ)CeIfMq{Q6>ghhs;PR1<{-3-$-vD_094MI*_H@qT7L(W8av>BL'
    'hBKqu-O;&nXF;!1Z`z1Qb@S24{$2!7zEJx);K1Z)uru5ruLePEMMLM)sNT1Tckvk$%_?H15q|FFdb`oF-TUe5atZ^d6eiC2<c5^t$+KqvD?ej={~z4TBpc3!`cd3OKeZ);@8'
    'ihIZyC?^fN1<qL@WO6}}U@p)gw7fTGhcIhhCa~C)hL{$DKc<o2jxl?$n=B5j?^8UcKY=&IP?%4iaMIhHyRS|BjJAJpi6bKhX41+$@bZO}YIPt!ZDl<qYp`AvL8YL1><al+97'
    '~|@OM8zc?bl~T9LAOiusVpR+#kCRgx}IZP|t?7U`FhhL(Q0pr-Vz}7QgZLCzWB^-Thd(mg{QGU+)CJJH0*-mZ~byJ>V?H>fb;|{&&oNB?c|ee9lEenUfV>1@!l&HxV||uHPI'
    '3q+DI2!45I(4f<D_@JN?Ig@m#LB-9sDFoD~f30P;;pYZu9c{R=^?g@_7t1u}q1_wmm)ZJ;*=kz)n6qiS<hp1q+wtb){N?`ETl){<p3H)mq@eHc#(HHMRM<vSwl+y>dP<Vc5H'
    'G@Rgb47w<UD7X_=xABY67_4~`Vn13Sy&k9AK-CODj2+ZMI$2CsLU|jSgvNxiZ@Ei8R@P{W6f99;(=2M<powfs|>X@E%y4()JV)J<wZu^eD4P}b3(8Bdql8#W{sv3XOqXjfbt'
    '$8fPX+y+Gad&{OTIfsS;0J3!?4rN&<d3W=!tW6)sW?6)$QmgYum6<%Q@RK(2iXrW+z`A71cy$@H1qzsWY}4nM?sVt3k1qY3reTLc^u9B@v4*Q%3P;5oc=QmKAm#E-H!e!Rc<'
    '*lOCW8-VFjvzhQkHMljar}D)-3pH-rvgQN2?jnQXR1o*Y$i3r;fNb+dHX9(fa{@7N9YN(tVr}n14nFG8su67FvxpS`xPOF>0v&N05p=W7{fVQ3Iww^otW0S|Pt<3dXfszDwv'
    'Qb&y}5HmofL&yUtK#(#gg>?lBJ*tjsqb7{;NA7($}tn*sObh>G-GklI)`j-q2G*h*U*?NcT^JJEw2C=A7;QHZA}N?ze7G{2A%B7I#D?7}lp%d~d%yuR0=e1bA56l56dy03&Z'
    'hps89=+p^@97N3>e(`hRdEWZJik6`!1{?nLg(*z~k{^mKeav$J_ZdhBhCINTUukpPaA4(L9%pId$+K!(&;4r-V9!3uCcB0Vx)HqCGE|8wd8?;ny&-8*aWL0#OYi-$H<KzwFD'
    'JUias3|NH5{Z4U;Np=Bfbjc=ee?UUZY-8S6Fo_Xb~7A$?6>%ot2_0!*trLQhc>xnMZ$DGYVLfm%n6LieN>)=X{g~AwAcTSC6#FHD^z#1S)zK4MvgjAKpyAjnLj9j-Sgy}(k2'
    'I%t5{Vv&}-??j*A}jb(EcKgltkXFW9Lq2d@*j$`KHRG~Ubi8u#pY$It0}K*iyM6WmK|FGepe-&AEYUxN8xjDyo^*LQ?j>_Of*Xtz@l1BqmIKFopE+e+}%L_OnCh07a_J6<e5'
    '3^Fm4FZl#y!z;me$iYCP7Ah42*4x#E5j*Ra<ra&HULZL)$$@gvej+EjkHdvP13J1<U341vfBDkWX80D%^E~puWBHmsRqpN8g~2!)u5M~;0%=Tm3EkA|IuRJjo(@oRz`fgFr4'
    '#BW`b&y@bV|=fvJx#KUwL|g@dEh6x8UfO98SA7=%(|uDB%<CfxHhVMpC9UY4PKk75zN=`w{0cKW^x8t@N6Kyu58SAjV_tS;)86GbMO;S_ooH$Y?ag?gnJ_UZ+guY3#AZ2xoA'
    'o;0_;QK@Td{MiD<O*d-rCNR&>OiM9lbs#C@n)l2T@C~y2(l|ETNPzb$M)3QNcHLRzcoI`kOmb8bJoe_fYf>X>xxgOI#M#SpLofgzuAXt(+A+Viy*Oa^n=q|@Ia9cODO@b`iC'
    '_w7Pu|0HRa|7jQ9Ek0@Xc5blLPkEC!wMBxFJM|(daV7-{|G^3d^8}n8q}gZkU|YkZWnSz2d~Pil)vt*y|qdMVW$_T6b>CVlUjv#J#<3^_bZV!Fy5wKuR^<bf{as`FUNZ<c^<'
    'ZGcB1^?H#~Yp7E<e$r{+JA<{$UH0}w+lSHm_=Wm!wy=o<TjmRwk_rVwsY_DY(Z1rMOeMNUIM6QMYnDEaIbF6k1CJBog8%;Z>Iv%t5IUA@#FaPNs}fHJUg^v3v<UH=U!r~d9<'
    'sxJFl(`OquS<KHKSZPTt37p`g3~aZb7f|ZP3oPO-3wi`60YK8qM|b-TQ7#KFfAf+xK2Bf6VR}JtQ)Y<xcXRVQ4E3!5c_(Q%bw4c&ANVjbA~0@>W1DY(xwbJ2a!2&*0(k0lmG'
    'Za48&Kw*x3xOa!whykc5H#bl>Ee&UUlii)OKMZb4k(js5sH%Aow9Hz>(lQ2>5n;u!rH^GRPuSMZuARWY;p!_2_hjMCGtmJ`x9gXMN)cz+QsPzcRF1?m?hR`K&`Uk2pfkqyu7'
    ';B;}wQ)_tbHRNBev5lj(=52vBT=?!_D9uS5UaX?f&pf9fRuJ7r>kPdm*LT8D?0bnX@a4SyrBv!Qg%Njh|H1bt;@j0StX~-o=HsgIu=0FO&591HIP^v7BwB`;ZLTOEan~3YeU'
    'S$jN0%_L*we$KgXkkB&3%9}FBq(dgx|T=Avd&k*g{WqEeq~G=*ZQ*AS3(SSUZ@KcPl&~h7{JkYeUZaG1jjx0uIW|5m9cj;xnva3?NRjvPC^p(N2`TOXEAZpxDr*lhdrtA)&E'
    ')JwN0Fh@6?LdHv877*pQo9TuzseceB)`YE3j3qOx5Ktm-mYqsz=RTOw@qI<I@2FanYa8+g>loh~nhAH)14tWU=Tyn3`3!kDW-T)3D?y&*mosPH=sQnj@Nwi6EhpUK)MqRb||'
    '-x^YD6D6!b6N4xgsU2!F7sI5&495t->s;DSO1EGNppE`g1vp7tHa!_MR*h<rbvrd|??IGoApLdysV!kAn;ccsKMtT`C){;zRAE77td{^YvHd1y2E3GkdB6TuU7?=2qpPEZka'
    'P;qK#uZ$VL6==r*30~1vU>l^8kPC7#>Iu<%z^(nNL_c=rw?@7PBg>l32DeNS@URfMe21V(fG^Bd@mJ-)Tz`)1-^WiWR690#3Iky|a$^e5_a&U@%-}?F&x*QfC2wUUEx&^(Z1'
    ')^`cao8Qx#(XGYZV&$(_KLn+Wng8H5mv^`ZU0(I$H0fp}QGhZ00B8D-Ugb*5wIXUmA<%DbruU!Oz+RrrP{Zjly*L_BbCF0AXw+kJgDM33>m>^th_biHz0r}*nI7-SuWC1TJ?'
    'q1<wciAB!0YnS)_!DW9pgI@uD9s*<+a!~r{=$`6^e<bc)y&p_dXsEGXW%kd5?Q9SO(xh|sE{*CRgKdzPK6b}%#+o>)aN&8uUD}lbv7JNL1up0zZhwmDL9!?ekGcD3lwcsM&h'
    'dHY<y$%F&ZOqvot;e4~@tx-wh9%T=1KdfdBjEFF}QAn7gYE433Elvn09e8sLiI!TOfQoXL{ziC94+IdBn{xZSPw!<!L|i2Qn~6E7(a<G*gxk~I>Iw-}Vx>Z1~h*;6+unK~zk'
    'XyrMG@$k9UhQ7T@Zp<q1DpfKnCQIv_o=b^cer(X!mSLO_%Q>gzGL7TTW$8P_0f|}v9AB9HTRRBcS6S=p_|9n89n<7VIo3R&6f3o4ouR_%;7^qvSJEwvUXUv<x-;fVH9miqe|'
    'cLXW^|+#VHAWqfVUMUbO8dbKZqiCJQ_W~i^tMtkZ8#&&2BgmhL(3Q#8`e@s!XKyGCnwW+@TLg>SrS(#gBxYV=m%Q9G{fRbg(h|JNyZDq9-zcea_{cT_zd&ImMcnG<TGAWnu`'
    'e+a3~FKK&^wenh><b!V?{TnRJ7r3_r8%Wj0Vv64k_deFEBxG|C2IP9U?DagIJT$P+K@#}fcT;?^7i-2Jq(-N>7;)OtUENY6J!RIccrMU2fy#m1Eh(8_2e?Kp=Fngv>ofF_3>'
    '6=Y$GEx)9;GZNNd0Fe9zN!+_5N*ot29@>B9exH(wg|{~YK9%69C539bA{U*MM^>ahDqxb?LVpCk@(gYC*5e;1$KHLG8Zx!Jp~;bz4j{dKlMdvO_Ai8N72L>Fd0^mmF}tGhKS'
    '|`6d2S{DCflV*8dkD@vM_r%}GjuHZ}_%3dc!NRp@2ut#Y-sVCOMj)nN3!>DvWuGRUIM($|;U&&E}vqjSq4TFq=uqB3~4Vij}-MsJH-6)d@C&A;=#i-=QcYy)i6cLvt_JQ*83'
    '?(Hi(y02)ekE^MEKV}_)^mEzb?FU5Bs8VE`f<0C>o&&23;AQb=57v*!69$uj#G7_=;!8_}zY&^n_5SqqwdB;3qRGBb)DMJn59-6j^-b~b=rQN&{|xq{)0R2ELcAUU*uI?U7>'
    'Owjo)gH~%+rG_P4xjbiHe}$X?=m1i%R2_^epf$^?-sJ@)V}=gltKXT?x`Tx*3)W`o=?ehQXKV_m#g!_z?TA)$h9-5xWNbP<Eyd(oCrjChy`-N@wp6^UOtoO_q7W8)S-S;PCh'
    'VbsJj8QqZb<1v8LYV(U<S@8HV@<lY{cXR&kYKbEJL87^TIR#~+_TQ#Oi69W8WD{gOAHnL{Ib{o|!sB|TEAPHDJXx7B?FZgy7WLfCfZA0=Ol|BQS*@t*{&gW<i9+<dEKV$b8D'
    'O!zJ*44EC4Ck^GQN{H;8;Bb47?2M!x%L*lhyh?OnkU-AOph$NMa`ORH~O#1Y73K&VD8w@+vp|j-VJ|2zd=CzYaLD9BEa#zSw9tcSTNryPm7LZLa_~Q*om!AtN@BUh$vGzn>U'
    'l*Hu&H>&onNKk|Xo|u!`b=2=s68jwenby;t$78I^~GY9jZT#fnQJwskf4G6Qa5rJv~usC>1|RvdD4Nb_gMx~3TSvO_KcsAOVOlTCRB9`ZKtf<-nBwxX|IL^_`y*C(dU|EBV<'
    'Qd)c1V`LQ5q1(z34bq4kCc{HosHCoh0?2na0A<5d$iPRjo2rksgV_JJs`j&U(Y$c|8cqssYK$Xk@_aQiG?@Ze=^ZaquD6Pvc;PZihQM=fp?z-r0)WqvhhS<3=gvR;^gYbPW9'
    '{lQZ^8%hUnm$^FRf6ul6b3dTJljGU70ML|ETxk{pTc}vDWf>wfag6bux8xQ>k|!QFiDB=c<R}b63wrXf`6YqJzgs6Ko*Eg}%iACE17%Zhr87avsGbx;7=5Up}gbXg+YN|Dcs'
    'I|BMg%l1v<=^gk=13TSOj;RTk66<hb5bu}w3Hr_SqqwqDQU%$E^6>As*6@p2*^w0Jb@8*lp3t3sCBb(JwoqfOj(w%6`#pOc4^R?U^$NV=!@>VcZid#BFbA$=l0o&t^yf}V&F'
    '__E05D>fl$Z8-JiDWXha?wQ6B8>ehxR0+y!wEU19%;FLB7hN!5QAm%I%!FqeBg2I#s-b1v<Sf!@G@UKf|=R~+kg{kLK;G7Ixa@ym9fEadeS+?`Y5@T?C6XwE%F0|Q#uH{9Jh'
    '^~cybzp3spGmf`f9k!PSO7fk94yKF>`RGA>CNb{Lr|r=my^=g~A!v$!2&eOrpoUv~l?068+`A6JyknLn9_oHt?It4`aECrV^|(J2t8cbUrt?Z+HeKe*_iYVLxH3YWO=4pGjL'
    '5C&@S^rZ5LYLDMkx<!UmIqzbAGK_MTQSB!KLT4g<-0MEPp^a_`0%5>M167^*t$^?mEP9Reh;d?aZBYt?TkU?dxHMe(vpE0sdByTiUuil6cL8|G%YQ$iOTZuFwcQ@mlTtP|y{'
    '}c^SoyM5I-xmuJtCnu-002#MC26~_GUuY^D4cyjxQlleI{RSFGa)FpxxAB?xSHNV%PG;dq6c9vvB<7nt>#qW(2J?6ParxBmvjW-GXrIqRHC_C4Ee*W7wLwSkRjQiGyd2jzy>'
    'bJT_FRS|;_el=8-)<uw*-e_kX|P_Q3;SI)+wK252~k2d5dynNfFYJoTvZe0*~Dt~nqBQs!NPKF85GlwgHLrRBxHbbulXibzgSFDP6?q0nRI<}FFX{fZEi+T>Xl0|e=*M<)tJ'
    'pF#=Yo@54+Wr^>9hB&0)x`_~{drY<3Y;nwm&fZ?p8JCwIDvCTiC;%Idde5yjrs&ri%h!8H;hd169>2G;XS?Di0mq!VKeVVJb!pPz(l89M6@yr);oVzO>)$Y`%?5x`-ZDE5Y!'
    'K3B)!oi*QOt<=ga^y;hWZowgAo=_f|1M=M!uja`$E|Om}@cg9GJK8+-)P*ThA)@#;)5a;t#3GDu_v;#$I8=#FaFys-Yh#*>Zku&b?(fI|l>*vac2`#HKi9XshBA1|pwhK1AC'
    'L{>sAK{EVvd+62wCAs750`XzF-j_||$y_HcxNeT}WAG&x_DBlPmxI*Zkd-bbEgNJi07n<(+E?RnFj4Kt_{b<AuRZ*b%@^hJ_+E(8+S4i3w|_8n@!06qO0Xn15?V_)VE9qfM;'
    'i=hD#BcvzZzISB;F%hfMsy;Lf*cQZrY85&-W5Q{g$?6TUW{M1greZ`u{u{b5IPq)W%S=^p7XK#Wa>~YZhoH1_9r7t~uWx16F<Lzn-Tn38O7%c|JPoL#OYEVkaa;HuLVF2J)a'
    'MscC?znEJP9Rct@LY8^X$1q+|Mu1gmHIx_3LBc^#;S*d<D$?cp(s8225zih&cW%b0hK$)i)LVvdg1Fq{(vuz~5d4NGge@yE~U%z`+D5L<!gfH{{Lb4~d1g*%&c@0={@jrh~v'
    '(e3As7Vw2rnMZTx!e|>tp`HdpcJ)cFsYUKD0=S+g2(=o=56z~5TNa8PV2nCGPIwjet%8$%dF_P*@UVC@aJdTGjj<e{9M6A?+`h_P%+lI>za0}81Js!mk&`Mv>E=SK3Y@^mKU'
    'z6e68T4RDK|H6le*X{@uKP7-~->UVQXN<O~3mg@AB?EoPe~F{K4%vHsIDsAJYYxZudAS>+VYN4k)(qMz316pc!ibLT$<lLV};JG{>byd!%pOZSq{xp+;ej3$tTZQbUpM^RAH'
    'y07D9(yG@A1C1g-uc)4>!%xA&d9>H^+fz0d5xRvPt=aVQ=70<Ic){r#6Df=hBKkxR7Hc-XGn{>DHIdC1PPg&`uZe#;nJG^)sZ8j|tH)~f9k!tWYB!F?>3Ts_AMG)&@2*I#e;'
    '}ecgU5wL!(JEoiiFGtdhq9+5peuV>9&*kfkrnq=OPH+4+2x9ZRFY~-AfsZHFrA!x^<ND&LyI;djF?dV(8kc1k=lTo))qWSSzPyk!o|^QZFR*&P3+@7}AH0)tHv^F4H9KQX-G'
    'Mb$$uf{KafmBruR(jT7hbu9};KFRc0F3P?&77$*8R`DC8I;Yg4DVZ?>DRFqqr)246<|1&+h+qXI2gbcBtA@#{8RBtsErCc8P7_b0O(Lwt@RV;Xr*?J<X;iyS)*YZ*1Mm(94X'
    '60QK)t${sdfLhMBvJg<1WQFu-dYAz&^W&!ZA8Zm?mm@`X+cg|cQCV?LoF4x;<I?jP%H&buZqjUn`i(Ny29G~Tf7RHP=&o-N6kXRAgA%zv`;m22SI91v>_++AqNIiAPsJy=!t'
    '_fkyb$HSV(HM1s7NgjA5Y|HMJ2vC-t1_UaG7fI$&6ix%W0yf)%umR1Ex5%62O+ab+p>HxsFkc*?2gz-;9_72QaPmg$^&xl+an77F9>=P=%RHa!!Fg5n^Gc%chh;5Q1$@tLj+'
    'X&I;0u~{R;EB`;=;Cxt-D#DQJa-w4Lg{DpjJ^b$L*0cX-W{(5dFp|_U8FU(u!}Fga&&=biu$eP7Bjo;Vj<qR%Y_I7m)&Z1X>c{}Jvh#wJh5xBnKctL|j`YP4G9!oWTx`-5IF'
    '!fUIkAytSz!-tK-D%={!c=e<F)n&bDd(JdMfmKu=T#H$gB9m9=g1}$qp<a25Y%^$UjbEeKuUj5!ozd)S-3i^5*=|rCXMkm<HAR3<(4N_xaGp5lQ;6yst*c*Ou-Zogw%ZuG^P'
    '8clwoD9*-Y*o*T2%pah@e4<H2rs^-TIL>^(sPK^0;X+hf(@&jT>P#{k^aCHpwGFH!%OynFsq?MYTZ0#sC3dJEW^@M=lLg!9y(rPP3Vg(n4$7`(?3B7fMYuNtRY#CwVUj}L(c'
    'Z?|`tAAIiDZ%M1<AD6#(O(rJ;$9Fp<k8Ol)|8KnK>nsBm6SeHsV@M>LSjb>1`fl>9r*n21H9QHE3uq2XC6ctfj^L6LFiXrbpD~5TFyOqszsk+-oj=)^}q1r=t--wV&IX+=mG'
    'OJ+D1Q8)n~laKFlCPX-Bgm4<izivRRO-M%RpH3soI)r#14>Z(`$miE?{9-O=zsJA<k3COk4(ZsLSTH>832obW!$K)y+RRE4KQNbd&MWLu&XvE3r<>IrDAHOi(om$75KA);sK'
    '{mj;s%R~8ws21~vwu!5WmsCNWc(U%!<BabA_#~jwz_-$veh97aE}p%&QyOHW?h2lXp@?EtJOX881<ew{v^Z{n6^cr+9TL?^TpoMK+BJ^JWup0K+wVrGXfA~v@SX)@v1QQ8$g'
    'lDS2W|>}DY-OYfWmp(y5}IHVNzU0p>|XLW3@~{hqm8L4CeKyW3s>^$uclQ^r(tJP=hz2Iudrt05}C}bJ;#`%y#uo8Pu#r!j#Dv_-SISqb-l?XX!?(x@`n=(q0#ZNLg8HX!zK'
    '}=$0o8@9)G$Fo`xrr3CQ?`^5~=@&vd(I80>mo=H{4hgYg#)KErazMGEaNXib?8JcN8Yz0TV%CI}v^eIwznM-;NW${^zV4S?icTIFzgb?X!4>q)unF}vw=2S8e10I>xC>n?{n'
    '9o27Wm=0+hh<zVN_naz;5z*_<oyH}2u=k(mCA|x8e-yPi1DR6V9(i5<^537b%7pWzZ4s@5s@P8tC@E9jL!4`kifZgdi}rLO}*3j3Te|ucbQ!)pHJ=3`<4+zOvSd7-a0v-NT7'
    'BcMVI#bV<ZZr)`ZV??oJv=GTU)8kQah{I1QB*87-Ytrks?0W$n~|Cvl|6NR)Z%EV*j;UxsbfA{c|q!(4yeC1&QIf*FW~w5GTabZZF!Tax0vA%~d5#|*4jkm5{Mlc@1H2Uy<1'
    '&eKSd@F%bEu{hFGF$7QmM^7yQH}9?+;aI_9M#YKw7*TJ5hbeUEZeU&VE{e%|nc<2|8~%als2wuEC_J)jq7&Y@_u3`Rn@^XaJbut4R&bgn{wAu;8-U3WGrKIfp9>>F8>a_vk~'
    'LQ&mJ9Jc3^F$l*Dmp+)o(uLBIfxcYwiH-E-#^F#**E!s79)*LTYf6tR^bn&N0e@HvzL2;fpaBdW5t&(DXhoI)yG(3=6}%6UH7yNBJ}y@Dj`>WQWv3I2w$#te9I_Oz&N}KZ()'
    'PeTNpVk8C?l{$$%ItPW*{uHb|&+Z<M3j22UdD{Z+am<WxpEN1MTd2cHRFc|QUTDkG4FXw7FdOm)>Sg@%H?d?ha-N9Z_Eb%p_o&qe279oeK%`@)!G}&Vj)KqM34C}J#6AEv9z'
    'ybbG4bXw2mlCDLy+Bv(*_w6pfkS#|>iQmkbuB11$j?C7!eNC6qZ#mop~o8r+%>(5I3|Nke86%Q;9`+XyWYK<pOBv44t?=YFwG)dkd`#ImIBAVAw{O!`PNLSB~i4+4Y`vHzw>'
    '}sTJ@S#+uxA-mevMmTO~15lvT3wYH@=0yQ7=o^@H=nr^?8Y-`>Wf0I#D6&*)nBtnbq=)AX7~o;mh&hzA>yvUAqF6|cOKgaocpF1y&iIE1nsk=#mKxmO`CwBZbtzKo7lODjNJ'
    'oo3pQeI&)1V5k|e_L=95^t1aet9IwZ#KPjCBh`&Qt^IOo`gcUCT&0`otX%KI^c7TrE{8WC{^(WILZyc|#JzteF>-}cG5Q(^j*ik&=Sa~3Up@ZE4wgmoIJ)$8eCAJP%Er48!?'
    '6KPX`K(yc~2Ay4A-|g7NO+U;reXDEG2{Sm?^S1jlh?(LEYZG$T^vY)=tFhhvrHcs)`^~WNU1IpylTi2$_eA^?eFm*$6)Tc^?63IgW_?tukPZy%@LiT`mcO+>qZ@4Hg%k-I37'
    'vXr1G8-ny{Xfb6GS_cxTv!&1$-V!vaw0n;=LNFUrYM@4s);Exseg^VMRyFdCBBrXpXA{EMv#sPCU->#|$#@l!pPdA;&isJ_*sCKShgcT>`)|<s5$h*jt<pcy&!njyywN1~D`'
    'c)~0fBH2v`{+A12vlci^XncWz%Shs+~ZLaW+~t)7K~5vX;M2-eD(eI7m(4_DNCQn^sn-#G|7_=h}cW>-N(Z(;UtnTCZW?UZLiQ}-Ak!OyxLX;NZakv2s#h@5Ssn(JX2Qb)ql'
    '>q!6^p->0zY%hvMx~lR=()rGh*M?f&%A+gm%jDMb)?p@Q09xzE3vPw6%el~9xz8ofA``&-!qdp@W(L^PB-C)c&;Y1`w9zpvBFxu#}%CeyM)iYTC&3-5yy0?W4T8u5BpBc9J~'
    'r{SO6EY;&3DOQ>B4g6<|`vU}*LPuPEcbKi37r)*vB;e39MPiQEW+ZA|CuG7D4@GurbVNf>|GlKZ_sX$P;6nJCQxZ5mtzA|7Yb-MDR@y6xt(fNfE>P;xuY1be=p(<EU?w0!>*'
    'TE}w0eIw91R0ag#YV_#ij?i-Y^Gh@g>IB+zKV%kgZd2D|Rd5fppb|FWvXx+VBFsNzeG9V$@)7U~5&m0!&=dy=SbQ=&cCMBhf6{Qf7+^zUFM=qeuG3%$KBT&fG_31w=|;^fA5'
    'NBnv$R!!XFWz!JN~ZiAW3I#g_tD-X10h!JE4ZSF4SpiF8@0ONI1&McB_aO{@5=t08`M5IN8;xl^K^jJ*Xgm>b9xb!aawNY*uH~4DA25{Uok;P@;nLtp+hcv*edG|SAKe-#Ea'
    'bh05i=@gmpp2qjwx@{dN~XDVpD|CYb^a0i?|Ku>F{TwV7Ls=F->*Ez*V^T2Ak`+`<|=)o+x_jTE`g;!VNXdaR)t0WVn>dV9jvksHAU&j*=e-HM8SlyWPnh*a5GK_>L~pIUeb'
    'gVf03OGO&dv9dzKbmEEQ2eSZ2G6F>+?UxZJzOgy?EPdVj;o(@BuMXeMbtdDPd99dgeG$dMA>1kLB8vmNVS*5V$P`pLC0jOLSX7<tK~b*C9yP?b866@LBRa9=OQti;nv#N7+G'
    'WYsLsr!SnEZw3{6$%B2H*mO@BasE0KT3G7rVkb0mWU??UEr^fjVhW$IIK2|Q88?kY?{5~j@k>2==ji2$omlT-mK9;6tIq~QqA*V_vI(lSQfN<dAUCg1$x&mjcOI8nE68AgqS'
    ';m>G3k?~hh6BlS#8x&s-Kh+XV?C}5>0A27r~O3+uUHx11Y8*XKpc%4(BzcBQxnwbLt)3I7(wIoIWnf-HfCdp4xN)WqTHM5ai)`?*&l%wC8!q_CpFj7vwpB<PM3k9uJ`+v*-Z'
    '7Z*pm6*GB=gS=+15W%^(SqqdRS=FL=LYy^c}vpcc48_O(nCRuG(>5UMs9C6Z>-Iy;(>IZFO1OVWDlbwAx6^#RtSzc@aBM0ga<M-H!L1fDDy48Kx`}9sT;b&w5a*Y^FU!6<yr'
    'xPqB(ydal@p{L+Np0IIT#v5V?7)AAt(JhjRC~jAb~VXqY_^!c;PFt#Zq9&NXi4?_W3N)GplX2=-LfH62_3_sEHCe82GtyEg>eNNNRWZTq^uoy_>D6=$5>*MI1)^dM{-Be8_<'
    'Y7L>Sq6I6HQFn}g77Fh7TMqa{sF`Bpe<>-YY?YH#jMC-_kmvFyl1Z~T?x?koH~)OZ)Ez2PHOz;Eopa+k3|2FI$D{_`AlLxbLue72wRc1*oS(6d7LH*%O)+A4YfBr8h2Bm_NA'
    'BA}-Do><L@oG8pU9#T<DItnZSUQ{9Ho{9oU+%R&;$HE;GzeSQ(aBw$(@{^lom~1xNj6xoiBFZztJ`RJH0&{>(2DdzrGHWEfncAz_U4p&xnXaah0PBYzEH6@j0C|u_d7%C3EP'
    'V|_1FXc?9EYvipH$|i4q+pjagg`zoAq~%HwQ9-F0Uv~5`MRU2-aZx@r-;wjU486FpdcDHFLNd_hz%SsNTrD1FCn&{$=+s`rNb4|DrHu(j=bH(~S!I!<O~u_n<L4@RvTf29KD'
    'n&V_e1l`!(jL?w*qlY3qf9fwf1;4j4r#1@@>Vj{6^cY#>hxy$xQ!K&F%P0mOMT{kfA%#60P`g<ia{@Lsq^Ztez37q8xD9M3C$1lDKu^RohM-IEZ0L2dbANX(IfJdkj!d!uKt'
    'S<Pe#w*;2sP*?Z8J(l!J{H21ayYQ!zkT%(+M-{p_`}Ryx1r#&wCvx>%S9eN^lrSJgA#9|1{w0U16NW5?`hLBn_@CJK(~^JZeHqFRlm!g!9S;psT;jnUc1bes%m>@wR#9?Fo~'
    'SZTyR*R7!;)>L+L&M6FrSxP&pqh0zf(Oc^Cjaqiv#5k!QUIqrm60lJALX_y)Ru2F)vBHu&t7I7*w<ibx3i21pRN?TE?CCC9oZAK17Ul&U^xWQ5V6XB*X;l{L|l>1BPNZ~t~7'
    'TcSuwnUb<6oUy@-!!g?iIRlL9km;)?iIAHM;%8v+SvLLt;g@2R2=7I~Ge^*m57MyQ-O^y|ypZe`U-dnyvJ0Y6R`VVg!w9Z4m?|8xlYSo?g*693`N>06^+{n545|Hz*jqW(Fn'
    'rnOBbyH01$D|f0H_!RXiU|Q%KjwNW6$u&87n2@iqe|m1lgKa-v5)qTe~<?4SjXUm+CZxxoZ#?4I-?)JixJ?BWq=-v}$9^_Gr);Fvo}!Nfy4qIydOwOm;68?2nFLp<k&rQ*Hd'
    '+=N-rK%y86{3raO|K9fI`zC@VKcll$}C3Jc*kELyC?47eXF+ZIV=fHVqAl`~*=^X@X3s=Z&!3ACf7kqk`lVKkbu%ina9PE-%vHO0x$TTN7aGm-8lc``h7QL0C>wHg*uYlI;M'
    'nBe)-6uWpB9r=mju`ug@n~TzqP=Ixr|wjgQ}0?NQHllT4kN1LDv#Lf&FBa??(Q0|e0XCv!$yktRfMFVp=%plXv)NB)(RzfjG<N!j;Ui^Qxv|G%|xe%t1|Bvg&NPYQHC5_{Ch'
    'KvoA~;DLDg`F)0J5aY8SkIbIlpo4<R1XB-XR>YC`U2%<U*&+9KuB$Cu^$QyQdw^M67W5D}8gf$P<YlrLizu|omF{5v~!(vdDnrka47nP{4(r(?@li4&+6LP}7rS$XH3SIjK5'
    'PO)v|cn)ZbjpuaO>&q@(y_N%)wH;r5w)HfQqY1D{khLWeqEsIN67QNij=Yw_;9p>4r1SebJT{t$9A&fS&IgA8neTl86}jT@WDE9XD@Lm0z<z%b8AByerOC}(SiDHSQE6Sf4A'
    'HATL0J+tw}4|^Fz^f~WgY9R?4#2$rM{3i=owoUj#L)0iHLXa1Z3L|iyRmXTU|IQv^pjdkJALfC3u&<;Ro*L!zs(^k)g!FL6v@x80!8YkSXJMUy;35>^_38{r8tr*{7?!1@={'
    '4=gc?lAxMalHWxq!t<d~dKX!*I$D3bkj71wM7~`|7LHPQss<OCGL}OX#T3Cp3NJzT6FPQ1u(CTPFgESXg*41=OZ_2bkf4m?6!2VkMg_tGpMX{^Ho43zvR^>f|Jq=XM&OTsKR'
    '>#WB+UH5yYK<xPEy1gW?e3g{w)lQW0c2c(j8w7wCe<13H6=L6rcaY&t#YNEd7KPp)KUe8BW%QLt?z`T;NAFouK|u6xWUPJ^7D-~cCNc=^rC7g7s&F)xaCL<$_h~wOwJ-48OK'
    'rHLIIN2&-h#v=ewFp#332)h52>Rgn;zW50#5M-0!U`V5lQBt{n_chx9b|*!fd25Ar8zp-W}a)*TjM^)jBxR&7zP;^ZS-{j(^vmVMX!#If187l1p0CavAp*?%p`)LjU<cFVfL'
    '?TO4RH#Fg&>|DT?tsrv_@T$B3EdXAbcju<-UB$O=9B<kCp<E)7kg7jyp@!rsJVq`F4G_7A)<%F-ID5O2{hPI5NKg#2Yf;-A{K+R!_7uSBx(myhy7GXVD>2*hSzDf<4)OYxEO'
    'eWaX?K5y8{(|}18=)0eTaipwG7?51^}8VvLE_BhrH6XsdjnsgPAklcoCdA+W6~1;?dD{DwE+7QjLIK^ER$nnuI+CtsKzEqOzhf-{UF_guTB3WM5$w2l$R|HS7E^h9ibD)YQG'
    'fcJ`cXb)nKgb4V->dP6_5#(K=&53%PhLd3J!Rlgysrd}6T!sfp2n&kYNF4TL(xZy{1lP{(1PY!e0P)Ox{kj2CkHFq?W#{U_I@7ygAzM>o%<Ay}n=+_=Oz+mg$6;pB|#BxMe$'
    '5dA}@7SNH2&hQJ>}@v{hml^!$2e3)o4|DQws>INf<B>Z{;B<C;Jq%2w+pra;s6BxL8;0qa@p4-VWH@SVaD_f-<SLw(j_9#CG>4w$6V#(48cFAxm8p7RzWDZ8rWh?7~j~Y&GV'
    'LP%#TGPe)TkFm`r!;fuKJ`O2ht^drn#qij)%^XYG8kBmKP0F)8xQ5el<&u)QT__^rH4ihdH@>hq65(@yrxeft4Nz%@U=JH{?>-ABykC-OEE8vXE?-nHdg7j-Cs5NDvn?(`b('
    '7DOQy^$IisiW*XNzir5-GehzFzVQfJ@M9X(lP(>l7|$?LcJgV%jVNfyQ}8+h&C{WY`Y3ffH~MTn5aPct+w=SAJ~G%7Rg^653}mEV|G1vIR^tLy3~3_+?%(frqYzDzDI#`G3g'
    '8gnwDHTkqCThhUXml7vOJ#@<*f`)m3``IT>oi1>2MXWdctCpK;Bo8?AP6izEV0bc7X!4?m4(|Q00aiA@$mDEn<w7^}%&o6>5_tsKc(^he8yVU@&1W=eO6{#PXdZ)$lqt&A1f'
    'EKT=oi(gwX51SVRKZ8?)0-2mHZRTk^vtuXFj%Otm>+dgRVt1+tazt9y?8k`PSrpgh(`-``N@6q^cwM!-X8Z%YaAmv-0q&rqSh~`{S;~%3Uy4<-E>%wl_d1maQF(lWZm*N$R`'
    'U!27!K(_TL4biPr?sJ-!qthpU_L5bnQYEjf}3D{d10^pTX@{t>t2JIs|tQgiOE<?Xp7SS=YMCJb4`q5v-pga@V6G?eHAT%`|&+aT(>i&bdsR7MCKR&7_vF%F$l%=0ah_NK*$'
    'AH1ZUVET1Y>x_<SG@sCOcJ3R<VQDD(2<d&lhD4q}YDPW5Erd0DLJvp@r#4o0ul+&Y=eHcuHmtPW<%vC6UkEhS^2_h}6p$2rVpF|;F;)Ohb{Vd95vZcLa{KsieFIGWvz#)={y'
    'yMJ9Jp=3_(Nz`w+hK(w<U4=GE-O}U)oga!<&6@lhqaq2mU_0>@maB;81P<Oe%W(aNJ|*%}L_lzi`$Kt@%Ia0r=`q1xqW$x`ad%t)cnpvZ=jcgYJBNCr3h9`U^q5AyZGRkC@u'
    '>-3_{gMTQM^HnB;g2pq@=D`8Pj5j`1>&tGDhWZgDEu@vH`{n)-40qzoc_}I^b4I;|<e%+($zoqmjVI>u`*$n}{xqOz`2|K+CbqNCZiX70*LENQ3C_P#>KYg8o-M=w%2frClg'
    'CLp9*hRZ{YE02x#9o}3WXJ9BlRGpTS4Ljp_utl$*w;k}Q`*aUD|Hp;lApmd*}9#&eoUWy2_InhcHuH~Ig=qL^Ck3YA$1GW{*&l4w^?AFhV9teg%6Phxe_j9P0OmgOd5F`^GP'
    's4A5dV-ZIZyAVQsZ%6BEY+}?n@QvtWMG6D9687Rs-lH`1pU#1yjcg-Ca9jL$s%6BvQT_NkG2q6jnML725^Huao6nHzM~8q+&j0DquPBXrKq#gc4u@+j`hX6eT-8P<ayf>xb{'
    '1F`t#s=VkSN^5g}Y2o&*k{dH-sIzKGxOl3Q6jZCjxFz^9+>I!`c;1wZo-cBp_x;r}IT^N1>sdR$AT{XSU5O1m9p`G`;-x!3N}!SRh-^VMOAY#~*C`QP;z?SYL9*FS13$11pL'
    'Z^kqed2x0$=(_VcYzHmV4XD$I=qZNh*$c%A6D0J-r4YSY>5N#y=0IuvggIMf^-cKs;s+O}UnJTIx+PbeM4o~QSV*X%z*jW{6c^{JmnvecpX;2ttGdd60%fIDM{ISum=oWli?'
    '<8TQT1Vq#N(_&7by;qD6T6mfo&^|m7ntIC$haZK4y+ru%y^O0ZFxr=tQs$U(L##a>}xlq8NWm^6-)Of5O26>G#ClbhwkXZ;XXRh05y}$9g16v~?{Gu2(DVgI%VMtQVx55uR-'
    '*oaqM{i+(y<(#R#l`lqQHypbPKBe5grqXK#XX{Gji_*V*j;Poi`f*&0GzZ^>&ZWIu8!*uBIexaI|{Q_(KwIw#CM<6b2HH)!+U_e#0N@^gQ`V^zE`oiFfikMvrpS=;wL4=;IG'
    'b2OBXdXy4A}B%)@<>-Gi!WaA@U3=>)-sB4Hsr|d^Q_ab!3HI5=`uX)QSB8EC;*^o<Nm%mH$0#kllZR3$(PIT2tZh7))a;|*awa2xe`eeM{7Qs%_sBqpIG46rTiP-!#9{za#U'
    'N3s4ismX_@)&BLnjP%8s_E_Ph^$RlsxE!woE~YjUmDm11rSXA!VGqRrqpOM#9z@2H7ilBj%t<-&om6!vhbrp(rDmK}t4CBiQ?0L-LHsu}qk;KGqOMv4~4lwvkf*M`WnJ#7pP'
    'h$@m7@>j1|CAp->rs$f!*&Z-FO^}#U-pm7QgC<`sH`sFLgi;nL_yz9xC06dRfe=t=u8#;!<ieFqW@zIF2@eiWQD)Tb9o>&x<E28;kY^?-f7oB7s)K;Ns0xC%?BEiU`_%PB5v'
    '-l#Vf$!@onXp7O?*u#2iWmS7$5q))JqNeu_oJ=`c7u;@OK!izG}<Gpx~h?k|bN!Z34%QkH{oUi5(JD!~7Wj%wS<bjnX%vKJd}rfi+0x?t4Ks+u`Lfpp}%u2^!GrGSWUW$Ee?'
    'l3O)MBe&$U_y=5t!h4h0Ym~LQ$i91_VK1`|vrSo)sLV^3%g{wB#lhO$qu;F+O$WpQaM+RR;T+p8tn)5tN4#~<{`VMe`I{2v>Ah(2tYKTuQb|xY(b@#xRoSj}?Af4h&<*xUe|'
    'AJF@ebuAT25&Xus<NrfFlbFuPU&(1HrVh4MkHo!)E+x>Cll)bH~h18@z@UGYhNhJA^Y%%DVGx-Qr`3?Cw!GP8~HTyC_Uh#X$#iw$+oEwti$=(>AsnAwZ0DBWXL7K%#L>~?Mw'
    'M&G>@A&szWv8pw1oDB*b6+IgzBY|2_@;k${$NnvDcDU?^?APD<dD|Eoj-A2;+IxkzDGzqA=&(VdWY*)inWoPZ%zQDA-%#5E|-!^nzy-Yo-6JLlZFj!5-7jpB)$SS^qQfJ<IC'
    '2r_bcYDkil)^jOg`Q@$S49a1kltFUl04GNJAnH(YH{zXqbn&wW^Jqkz=6+#;)~G`;>*~Uue1)U`E6rxl0*_<|?hw90_@35kCPmw+On(jl_T_F3RrbtE4dS&iZm1q@uo);*vT'
    'xulJZg}lI?e+aOWd!qSb#qqGEB1)%#fCK{%2qC4IT`3iOucs0e^5FtdV@~QYRE~|GnmkWwcChrMMFp7g~*G{LZZkf~KgV&BvJoj&rr<*^4R->6og8ge62*ci<|B`hXS!6Y7n'
    'MBS0x4>Ry2x$SA{jhgya_ijuWR4zO^nF2NW#qOk30gs|7JP=Zplvx^7P+<e#C;;?7K?MRf?jfcrnNEHZ`Wa(KB=;3Er-%wwm9#*O2ypq+^QD%DVb|-?iY4UeflJQ1Nxf7<CT'
    '!!pd6^P9}L}O!ab!Yl<f!%whl;?$J1xVh~8BE{w@qSE0I|ivNcp@p67p0XUCkYZUe0R!wgrSc`03iR)H%71>Q*i<fC8)SFf9;)oGZP?UqlBbX)2Mso<p6hqVl}}61>q{o(p0'
    'fBvSap^?{pOF;7YSjqj5%z?U*$<J#9d+x-^q^Q0?SK$rCg^U{?ZmUNmQlKc{v!a1wg#QfkB-BrZH}T&pijGhWL?CB|N_YpxxE%Xe#-IYMmQlMCZ*biIwZ&Vxu$mz1WB&kHEC'
    '<4#5&cdcEIu5v*FL)CO`1c4vmiJG@~iKP5r#K2UPfSfiJAu_=yQRh32BM$nw_9n^_q{%7ZW2H3h*r1MkX-NjNPcHznj@6BX@m*<LjL*~ZzI7Kq40&ELv~JF49C*G9v0w9cq>'
    '!G~7DJOIFFKRsrWPtPw!pq2!hBH*$Fg{K5gfPI?FG>f2c9PUVKQaTHC4&g;Y_$*+h~bN5&ylU*Fr$yUAxa73{^|eOl0gAdcFJirPg~c4SGK7AQ8LF*^M(h0f2)PqXKKt80j|'
    'L&qE-|`RBEdG<!&1vvC&X)7nX)Z6zkN!dvlMjd2@|yibX=X0SnDWSaO+G)8H*mcFWWLKD1;fV4tW=1lnnD$!G6nKH+$W}o3THWK7t*pnLO6Qhf+<)pNi;?$qym~kqP4>z7z+'
    'p?Orepo<_P<9IcEd#`|W*kKiM_-|_)PC0`;pPFUa>fLSXNI1G`xjLIIB92~0K(nC;ZtpDYxLWrM+3m-Wpl8w5|VD*hsAd2|9gX#Tm4Os{@>_pqanN$lA(?Bf8^f_9Ppdy&O8'
    'I~vn2{0+uTUnCOjg0pFC@ZZ8sFAV%zve$&jn7xN?XPY@U09{?^+-3dir$dE6U@p8a-vp5IDc_YHQ)<*IlFLpzc`bs5GW*xLw6Z(izHOqDayB5Dr<BrnEHuh4n(;v^10B{cb)'
    'ZK~ZA-9p&(++)yVM)b)El?)H$x#i{(16;}u;~i!g87iWSauJo};;i%340y>X#hJoJ=f_qmKCz`o$Y_GTc0m01%1-%`#rUZVCum1tW?c?gQ@0yL%bU!axP_+)VMXd)8}_OObJ'
    'N%$Rf)1yGEr@MP3bOAUy+6Nu5k8CjpKY7tkpZN=Pbi;!vdCa6CJ0_%W51ucHbw&<_y#*{a|~Q1k189*6#XP<#kFNK(Cn%-bey0ok~Q8>R)4lY#^2!KsMo(<O&IXqGsBKZg@V'
    'S;W0nK3m3`m$~=r1E_RdN_x?bYBh>ae+oW0pJ1=~jAS}W=XVjLW<C`t1$CRNYio>;z;y!4(v9x;M>_bzx0GBVm-P{CcR6K?Xgi5=rXtY6wO`PqdCIJTRf~s4*gVD<!%_=SI*'
    '}yY2?Agd=n{6wh_Q_(ma3}F)%l0d*nI7}Pv5a*KmK{Wv<}R{_E24|uqyo9JBcon$$~2#h5sm&<b57l2W3u$JDv5|$)g9cA5Nc6bplpf0ZM^^GD)X046%DG1oal$kfE*yHbZ%'
    'Jb?$jv3n(~q6a9+Y7Umw!XiL)316J9Nc|KY?eHJ;3vX3-I2Y_ZAHFD_EddZK9JIF<2)SjFO)Qu0A+K<^sZ-Aadmgc_jz7DZm+HVq?ekzRp0kvtwC8j!T&$iR&X6`&Vi;2iTz'
    'R2C=|>ZHy|%rnKb+%g3QOKCa?&YJHCIT))cIs$SKm7@^KlJ?~)d;S|*3*DsO@Tj7WXVNa9BE_pSUfJyWmER}(IMxmqiNYtzKEqH$27lpG@LcQe>ZU&Yle={=1~IAr5dJ3Her'
    'rAlH}=k{y9L!E&eJFJ*k0BS-JB~O85tdsy#n^%{|iLLd5zQU++?aYS{sG}>CELze^THM5ca4*texXskXhW^G*@XYg#7-oAA|eKhc(e?5`0Sz-#0+h#qV&DHH$0l8Ulx{)fRy'
    '~;LwkXJ;EVDp8V{H7k1shZ5-bN(o+Bp03zJsS2i`zxiHFTfNenwbBa}@Az6UYh!GwJt~I`bMJZPA8A2;w2lvZwPzBaO3uVG;(xQcKm~&_sxVkVJC`D)>ttS7%cMUjhRC>?|v'
    '6uLXK3gU9vvD7Fan0cJ6s+l%M1yP`&DRh>1kZmoS=7u<f=ZU&i-bv}nu;;@b-vzQK(1^tU9T(t3M$*#=}gT+gf?ONaU6g0c<w0GpJS%uNbFnZlTm?tk5h3NqFAQ_Sv&JG9+3'
    'I}5?n9R`TeWVy{$PS`pL~>#o(aW>?IG?IMGN6wQ1sCt#Vwdb}$K*mQI3%nz#og9s#-VC4-eUHn4}=ZwuKbp8=&h^IRbq>Mkt+xCIVUWu$c76BWue9@#UrB6qEF#M;&?Ap0i|'
    'h`4vG;*y_?E7!)OCrW({x*e3q(2~fo@n%R9lFkaCSkI~#et2~tPy=tBKh<eOiIcQeL+mpA$iHku)I+IuwmD6YNM(5p?ejDeLcRN1y9=t%DM@yg_`@ux<+!L_W{yrrYQo8l6X'
    '=<4Gn|N<A)g1kXbV*ZCJA*#YJINAT9@yudVNe*8h!B*+|++TgHta(aq^kyTs@SV57*a=-xdbmiT)KN*X2=f5|1QJ?*O#)hRijotrc*gloGgCR=(L3RKjRsjRX(?F?>S}UQho'
    '$`>^$5P=16;<y^^>WrXNX7n86p)_l4v)oY?NWH&JeZ`>VhBQ`Ed??81*w6LVYPgHTMzK!e^z{D<ENN7E$W(O6(nN{%8u1vILs7o)<Avr3GGhbz<`IvDb5ux|<=j`a`+DPAzZ'
    'nb~EX33jSVyomQ9ghcfahq$sFK0yQcH_78lvc-X2k`if#;?C(I{Rya<0r>0c^kSeV)X+vv7B&>W@HJ&Xz-F*1|!E7sKYx5tG8ajb^<_3?Ja6;mO2whKbLYzKCE4<ODTE0qm;'
    '*#PAZ8Zg+cY7z(J{JVj|nTkjvG0@YB^wAp0<`bY<Ew!%HevjCfCuK+kuJ5>yH3!hpM7l*DI%&2=I8V%@GYa5V3&GUKM)f%Z`5pXx`6@7d*9Hlrc0(7>ZH8GPM=M#a56>@5O6'
    'wAnK<et`ghBTC**mu#AYakG&<dBmplVH~yWaBXE+svK*FE)Ji%Q_gRs#nxA+jjv{pI5h`8cVD78Rr%C*9dzLnx*SaQfZBm=C%PqdUUj6q<6G<W>?wB5F^)}!n4SK_^qq&M|D'
    'qp37m2l^^vaE2<7xv$_njWwdJ`g}uFwupMkV#|sx!`v^*rTljnH}yfHEBr2XbpI*Xs;dhbwSZ_wj=K&t!-wDe-|{`A_aetKeJXOqFIQfn?E1gX;Fe_rqH8^X7Rwh@W*Oj9=;'
    'FgY&8^9N_Vd{gN@Zm;cB4iIr->t6Ir!tSx<fBzO5697+5ROJn~qL<~y29cb1qW4vYi>>#SQbylOS{NqzPUKRvsEGUx5ux(_|&g`%(DUhl~FN$_MEaNZ;9Fm{pDL9?Ygqq(xr'
    'HD!vL~F81Q{lR*BCOm?)uaO&*%=kg`J~@|6t?@ZV0FI?q}WgfVz|;@Ge0W7Ja=~phwYA8)K;k#XDKt-;M6nMd!FuAuN;3tD{`53XIXLW()E2|w_fcL()kT6yNEs_d_^1Lq%)'
    '@O18pm^O&T=aEn6Vp;ChuLbwS!FkX#Y+q5)n;QzC_4c_uKAY#ggB#O33)<}{z9;X4t+PT6#YqP+I@h<6_6QDLz~USaika*-7X{P5spUIAUc&-%+@eV6nT5C2@@<N4DnLqDT('
    'uG3GWA_@JU3BznNi;p;222XP&K$eih83U7Hg~G75-GeNEG=9y_kH>ieNF=tmE8W*K&<vFXixb`awLp>fTQ8`}F^Ha&_N9bVhWYm@>)GbC-WM#ky~MFqaBv}odRpN@jQ3MS!#'
    'G&<|AXdvi*cW?0|uZ1<bC(Yl=ld-Q@q7>UG5Ln$gn|gsldbx(vL~O5zqDm`$`2mjo0@z7wb3q{Fp!V^mr8R`E)ys_one8{<Eb!1^J%9*C7YpTa+*t?t17c^^}auVUXo5){~8'
    'p-*sG24dXP-m9^4@F@NQps;Onw7(y=c&x&txW_gVY1wa!7VAtsHsj|xo71nc2wEsShS<Dth2;Gg$WTFA`r>8Afvc<doN3zb4m!={x7W*D|DSdv8$h6q2s$jjUE~N8fOsr|zC'
    '`}!5uQB_EzCbsQK_m<W;yiQ8p3e>+96YJ6H}`|M3Oj`Zcuv*HhisAC2-@Uoz=cS&oiHlvETAcTiX?3tI`brC8ST{-cFNEguunHbFqWr6o|qgh3YnFn-k7G=7!O3{jMm@mqsO'
    '0uEzu}N$}#Qs)ATv;W^ZegTWj0`+a}!o7;9dVs(zXURF<V#K9C7wMC0g+Yt7mPWgHY$(4m=$$x<Nyz>_o(4COe9L@vH^j2p`&ykZM&9!Ojw^3)w^TkVbUD75TS%pyW#H36O+'
    'TIS+1mgQ5ogqJc4lCL<vU0Zs@!TLF|rF`3G)MMLwOl3ssQnW!>z^tt3^HERn4Vyphx?EzcL1jUU`6(0`KnmL|GuFabpqZLgi6y&~5&h-V3pt*+wBX^bN*{wDJL6UmXKND_eK'
    'x83{aBQ|tEuH^IczF$ENM+l2MlUaL~ATfZcOUdaLLfWn}_mEo|ai=d4(Kqv%-T@c#2OuX3GrMp@Y2mZM})5?vwQLHAZy%Cf=23d6#>AK>xwdt>-!;O(jl;lB5%0=#GdeAU_i'
    '*XvKY-=M`owuiQccQVT!Ve)f_@@018SZWFuNpOm96bopUs(#gCNO!G;V820f@@*dqZv-N+7{zJpFFzsFg?a{w?&8bx_(9^x@<R+dQU2=DL%&n1S4cO{RscPRPN;Pj#H9;;h3'
    'ICL``d)dY5n^`?F++3X=UoAUk)95p!|FWfxDR+Nkz8EMs^}4$CCZDiyVjrXjNUp(Z4?cH<m)DPfVn|2ro{svfwMC5Y)e{FNqx1Dq|cI*rb((elxH)S4>&GF-L8l@#`@Gw;GE'
    '2inDn=w6m$7!az{y%OwWJd`{ySs;@f?PYU2x>*?l?(7Z_z``Hj^Fk_gw)tAw|KWJnv6{hLQL0$e*cG;k^LM=gtoe{aKK1yz{zUUSK}ymS34Zc(}w3jfOfF^T+gbo~!1^6qYS'
    '{Upvk)2Tc22ALRTuwZ5Vu<`qk3xk@?Lc81%w((_zLE^Tn6_P}JRmBxW!2M=YIkZi_t*jrTJ;6xITo}Df?j{iY_w473H92+VX5Rg0o$WSIK>SU<4_<c-(J_4BaXcyfw*S&rk&'
    '7l>N!r<o#)|IjJJijBRz<v-ZaUm7T&z<NSHIXphB$-vx(x+5mC5(SiX&{0=H9q2G9HX}vX)bT924-pl#_rY>zrVpD^s#OM^kP;Jr^;13SM*Z=JGjhMMo1TnlnK7EJrDk0c50'
    'ySiv2J+o5oN^jg-`5|#WyMIr`wBez3x$x%vyH8Kd65?Qr1c5Sv96$e8wIo?x9M5<7zm9hZW|9D+8dWM!k-C>$xw?$=ZnID8rPSw3&<#$8no*ihvF&wRF>XId%NW%)*s|zpPx'
    '~rR*+kB+Jc?Jqp-gy2qFcAOw2_<Qe6%@C!?l;zY3>D%y5`{h_tvR)BmT91v$<x{|p0BLhGMYTYFr(Q-qB=?GE>UanQl<)g^#G_(rJz>gE|Dg3%hDsNLB_r;&~z&@w}(SVl7;'
    'kfuCq|!P)U8+!wx~u3y}Mx(`ZblsW%uV&CS{s>knrmboZ8@@_=Q?Hk0vfmV13<G)a?CW%lXV06ctQnhzXc!>YI5AYktGcfj85G`fe(BKw*z!BM^EK#|f4DNW<ads4+T$}BwN'
    '@i~rdqkl#1<$8x~I-bvvCm`k6d|EQ4nDt9X+N(t2$}W;s5~ejLyJ~^52=fsbx6*m`;@FDuh?YYV4%zLsNOhh^gp$6n$f%ey8UsjU@E7uu5V>UVxAz%Z>gC7r=6cB2OUVwymw'
    'S35bz2;q;t?T?LBJIpndngGZ}1H*$c+R{i>Ru34mUNtpMN1%2QGMQG#tRM(bK2bfz&itrwAT9d?{R=l(x-Z$_n>ZVUaELrCTDnv=uBCD&P<VHEh`AG7cMF|A1<(NVcfp+ylC'
    '0qbo_Z1x2OF2-lpP$rtkfJ;2MWH$37APj#>0obJ|Zu}`A&Zn0<8le@b+y^QTY00l{2kpiq!(k>ru3Z~w{ne~<Z<ca&qk-jV2p;X~{ZpN1@fom-gbOk*udPp9PWYQEiPyW4Q0'
    'hn|846feRBS@wqq9c))K4->a-~!5E$1Aee`bR#d2bWFB%P)8!o2Io9KZx&N7zyXN{0J0I=|v<pdCA*e7=%RykpV0ehO5ve!3&wT54KCQ`QA+z+Tk|mcEh&<iSFpYvxEe|zNh'
    '61BXH@u@0%%-OnP5Z%++JQr7)q3ftcDru<$2gx6-MrrZwpXmWmJbo$sc?IE(LugUoR0{fCGr0K?AQ50NgWtx^9492DOOa2G>zsqI^GT@JTo>+S;Y#`kIgt@PKPl40-WIv?U^'
    'J(cYe2K5ANcH%bCaIk}#c;|qegO-b14@ZoW9W_USgLh5gavHn&7P{NLd21j6=&Id@@ChNL2(rTQu6i&=AkOBJuHEEc%iBvCA!#jqE=xsBB=Zz<VfW7lGJ-cFT_GTGZ<W|hC~'
    'uDNgQ*^9P<rNmQ3+t2K;pN;^{<ObD*F`p^(Pu{>d*v&sg92pkE+3?g063cRZ|ZF9a|SJu&+z{)`E$YB?x(iXEdXt)`SyO;2go4B`m^is&E4LQV6rJ_N*7}MNrjpgP=QVI!lg'
    'OTnC<nOe=vPLj8k&ORD{XKW94sWe~clfN}+N2HSr<l8p%YF{lSwb6^=!l<B2Nmcd_}k|HduS7DTxkL`nb#75e@FYkaZFJ(B>-QW#vD=IlYM?vS;!2Rd*($_CB%3Xk;l1{V6S'
    'S&_nsYcY+aQ(;m*pg}ub=2(Ye+RIIz1AFkPCHzLNw~HkHM8}m=30eW_MOzfW7Gg{gDWXTaG(0+HnHM6e!M5Sb)A`IVyq1y5LsSTsjbUimG$^aPW)Or<5(ZFEXon&D?7cJwfd'
    '*0V}FAcJoqtRM@0;xb^<$b8m^4O=@AT!KtdA}fUZPD0#LyLRu{oZauG^;ZVZ4lwcqQ%F(=aHmg!nFUIQ;g;YWx7h<b(JtKKijaHu3E{u#rpFBEOR8CDfXnJZaL_kAfkkQh)I'
    'nUj)XUamc4Ng>dvG+a#oSP^y|=nzqp3HtjPk83DC$HvTWX~fM=icj6*D-fSZvV@jqWWE9^E|k)uyA)iqx!<bE1#xC+pPODBAI|QTE=DHK@(0<>)#OF)MlI6_J6bVUQ!HlhRn'
    '`0DUR2g|iV9N^7X8I~7IE6E@I%G20VlLvn;!umY-&qNJJFXx>xSUZFZ_XCcfv&Db*JIagXf70gacs%(deL&l+mFft%oUuYQ3zT5-|{4onzy&kvIvoU4Bl@9Vu9JVnxv~MYYr'
    'zO2o&^Pn}pr9Tkp0N*aLwHR;NV<}gHS?ms*;R&bO_Dzo*|lic?}ZLb}Z0rKv*ILCEQ2~^@jvnjRY`i()dXo4xR2Q8}FQ}hfB{t__ROnI$leM((wdL!q2f>qx=&I#MbUF@>u!'
    'j$Z@L}-X8-G>NyIpiCjKx&2bfP~#c?PL>9dSCJEs*yA*z6;N^j<i!RRB{JGWI@IbOVDBz|DvXP%fBw?O|GfTw=RyLcT$%h+ph6v=(tRr5IQ3lAMz+WPyQJ>(Y$tL8;1m@A3i'
    'FTHV_Mhp1CrPj9y<$B_CIKiglpt!GK#<%`Vak>fA+8M_2qnYiNL{(-xyXOuFdoH0)Vbab;#!8kH&%I%CDN$9C^~M)}Y1TWNJ8sc}XMDJnyI<CR@IEhvk!Q`hAhgbCP4;yM*z'
    '2QGV9RFUL=Tt2!3shNlpfa(KjE%T~5VShu(@d+{0a-5b6<%l86^~Jzj2%n}Xw?iWW=T!3KJ(LXNlm(TY_gpi}Vs>z+#rV6YJ76RZ`6Pr?rV(d&|EFRWC%}UKAp=bW5X50Hp&'
    'UOSjqyf7&AD!AVD9$f7vnJBreeR7%gw5RvAV-d5lwIm%t6_jn)t1?ap8_L5Rk8)d3tDQu5LGUkMI5I2R>;gC`_3%X3@2lRg99mqBxVD3&3Xq@d=;YejN<qA=BC&<~czo)DY0'
    'nsIz)til?hETT7;GqL`>Xq+um*d*9UktvA{=iE|N<dpWeXY>d|Bpa~xqzzQ0$r?lbSYpAEo6R!zim7@~-_$VX7PT}Izl$v;-_NtpKE+otC^DG<nKoNgurGbz~B|Du47Hw^3e'
    'X=2(q#o}YXk;s!YGYV(#SRmXfbo`Y@eEt;;hmQ=8pA4*rHHHV^cu{}g{_3Qq(I$Ydv(+op(`xq>)xP!@KYX(#xev~I9!|Y^)sIvF0u3BKI5Q{cX%YIg&(E6`Qdr&bJC}QlAg'
    'k(`(`qlF$Y5EPcJ<1j+M7Sk!*cki!dz#L?~WOni6j?Q2;`!pGE7CGa9&MuQ%C`#DHK)TM&|n@q@TjDMn1i!0jG{+@mQ!p)_3ug_G6hb+ViM)tJO<uCHd-!7|uCgHgs=BKQ5c'
    'e!4r%H?u3&aB?Pgx=j!eA0}9Nc0ev1>ch9EV7aL7_y@&wlq8By1!tT->OvET7)Wp5YrXeJ#5{ts^zX*cvP@I}5frWXkK$OLUVZ9Y$n|eQycCG>ZlAZ^T$9?K3OoYXZrJ=w@}'
    'YX*l)pYL2}$6-$aLP9SgY#$0zz3cJBn!V%#!nM0tCsET>mDlfo@17{y7MSV<#oppu3MHFnz*2Pz#37?vxw-d<A@v6&!^#n*p$BU>Uf=ONtN;RwlsxJH4?h>!-x2?(^LH^`Mi'
    '(Yj=?yX|64?`b&+&ZJW)*3+?#yfot{DIsMmXKggkR;0@x=Lf!WNf=8_ls86vhZ*OQz4}ReDuA9rOfAyR`!K!ZO*H+L%5-9hU7C!;55tRvy9|Pj<ypd)JxCogg@HOq0<EWmH*'
    'LSX83Ad31n(zjqlvFgN%RTFsc2|5&mD9N6LPUWhX_w$XB*0Z)ZiImrR)PLUfxpaPQ@I#J?bdG9kj=gN)_OGOrm{c*1Lb1;iwcX|q+UQ<7mCFICB3~>$3q383InBTX_~*g8dV'
    'gglL!_mVsT<urzl6TkRGYhPjlw@eZb1h!sIXjozAWd#Fth0=?Tyb<O+8G;H=*ard+N!7h@Fgo=^j@L!(;|^dB?szZXU)-D9-$4iE){fCDQ6pN7~=ysq`YelsC|I1kq6KzxR6'
    'W>7plmrE>-!%6IAXsbEFjOtWz`Ni-eJ}i*YX4plOAdKJ$7yppuMw%E7e@o^lydt{=V4gPXb}2M(#TCF7jV_G-5ri5OULQbw?gP;6FI%Y@!>gewL1o<J)Tbe!9=3lLu`IJ8*1'
    ')jvVEW5qx{-M;o4jExv`VLcLNAekR1bS58wqpKh?vFc`myPBYm!B!&DXEly`#iAf)P$}xL?RV3Q?pVFd}&QRxGT->~{D1g0grsV(y<}1P&~J#FM{aGf{&j=@YqN{&DIr{B@;'
    '-OL!T4+^uh0Wt=0~*glpp0|Ra{RyxDTh8p6+I)F`uNDm*<(q5yv>tTY}5rDi({4Pi{ChpU-EsV>ZJ&{lo4AAA1kV)9+Wb6<Ft<<KtbodvKbt&qR`~w*+aRpC^ng=r|j>wggd'
    '?jM@b{<%mRfa>bw|qjp0%e<!c|Ly3pTeubx0fNOjC=GoP`&GyNXq8&H4t~EQ^#xQb!J89QovP*II=}J=TQ3l3(|pv$t@Lrg3b6;F|QMg)`zxI+c+=?&sd1IBj=vr{7(7kh3w'
    'bGD){K@e)eSe7Xe-kB$c#CMcJ2VqUEi#vInI4n8Tc`E};ABk8Q09t?c@($4#>ex7bXucu<M@avmqw?KE6n-Uw>e$WDRjLVkD@3+A}W1&ZHrSqz#<?_rYrG%35Q(eIC-!yi*%'
    '+*ItK7-9|>TF#qMz*hcG)g3>Jc-s<mY<<k<SBum~^Cr<DEOSL3c3)<sn957sd2Pde23u<#e^V6bL5$}Id0TxfVu*r))7}kmcZWp~eCM6q{>lRelW5dS5%NY)dfeexm}3j($y'
    '{43(%F?A9dDvm8Y33%oXJCLovn&z%J!p$s6h48dJo)H+!6&`$yZ7I<k#d0RUl<Ke?kND_1$i%@N_(~$w55<LW?Bq3ZQASm;rtr#p*MfnIcM-4(%6&$cWeLo{DJqr~mUIi=vP'
    'e=n7IfT4}s9|Ka-~N4<A{v*>_^$g47KJ22o2llLd0hu+E{gXVZof=RSfooluQQOWFg-}I*1l2Ll4dl@~iRp59t4u|mHNqyqZCs8$L0y<ciBtlGt1A_V~VHupM&%uJ_*9#8F5'
    'Xy(|=7U7ngsFl;l0cSxNQzHd8;Lffr{Q!y?lP!40zIn?!=89!Wr15(z@~(|F>HREU~8NOnuPxAcmbvnSZ1j7a*UxbvtqcLx5^eP*Q!3j#=O23+Hc#v_1hC6MYn@o{h~S%`GF'
    '{bz0*x7dkri;86PrwCTJBQ)ISNRE#iS744~VNURZ_xB|{2(Y&d*hiM@Zb(%m9($GSHT-_Pq$5UjH)0b$kS3}nf#BIQarHSUNrI8ZwL@A^4?EEd%w<REba<c|I9A~i3Sy?@k>'
    '`xfaZb5-9c{3KY|z-&@5*pD@|{IB_@<B20o+oIPsx2bhgv<m(g@-)$f#xdqeyLfQK4B$;v8_fW6b1E+?b8^z3eWc(>ufWnMGZCJ#;7{>nur-z5(r`I0Wpa@(x=W>m@kBDK8y'
    '~%&o)Z<O=~c92(!7Q6L$W?NR2zSlNvwI_lxOH<y^YYLOHz$xul|*&qE)K(&Be#9_@HT29n4|wTA~YnkG}_95c$n|gr24*0iD#@+!MI(gfY{9mur4!;(9a=$W>rvT{D_W5s>H'
    'efCbU+F1VTVEn(yQ0lAalZvf_T+p^p=>Me~VXAoe(-96;?sax&FbMpl3nZnb8t=YVUx5W&q*)e{L$YH66g*gLV*GjFe4RK3QdXoi4iJbsen-brF!5#(0V!n{UHY`+?{I2X-R'
    '+6Lzu@HeE&zs6grIU4RDJ(7rT2CH`CXvE7J2?GmsQjoSi3n8ILN0VFw0?*}GS>+royggTF>UtVZPN!C!In4R<SL8JgRM_nhcyDy+Qn5E)3GGUxk}pg0gj`f13_?4q)Y)k#-O'
    'E0(%nBtvKEdj=DGbXLwE-Uq<>hCeLQDopi*q5;pxw=^lP{V)Uau|=>fTbm_)JrLhJbmA}<F(GpcTIi*{^u!3Dy)i_(5K<v14<MkK&Ti?=7PsfYL=Qx3$pAb<MZ%8sR3YR#%+'
    'Hw*yc%kA1uR$93!>z=Kxyp0*5C*reY2NZXHVyv>}ZRA#BggS6efa72mlI;X@$ipB>OCA6GDf?zmPaCpO+)Jigv5e(I1N{rMM7%=_uLXwmh_tk!t68ppT%Ty_+r(xXs$v@_K='
    '-mK((qc4p4Z;Zw`GgXMR`JC4-+_dx|1WKMhLR9aB)LA(G4FOy0$YQG#rTF*2j-a8V>!;-hV7Ja5fO#8~c767J`y{ac7v0b#jeN>kb<`o@pC0MZgI7Sw7B*>e_WqzpT6HquzT'
    '95nNcb9KsTEwmSESJF-w@X658|%UAn~>X+ute2-h>ESN!|HovKh1l|LMDBfQ|@SgsQmrj+Gm)g>&yZ?zPxFZmY&2SlMBM;>WXuKS+Cv5CN|89&cVfxj}oq*h7`7#Bp6jXV!A'
    '+uZjL3AN&Zc}NNJrx^w-dS4z@v?02$|We_aVjhdxOHkKPI-QSEU@4DoH*Avm=W!JFq7)XGIw}Af<RltQ_5~liniH(n@B=t&1Vwsc@}|z{*M%G&~eRNeUP;<T6ztuFO}-@hS^'
    'FU5K4S-*1$7;m9HjTp6lNu>FL7D<BTDHG!dG4D9v<rJJ4&kEDXiEVNsCP<~Z$cQqbb5Thdyc%pcy`@SymUOMn>Hfl*jCNX3Bj8RZbyqP{-zH0I1+McsSpV*rcWh-o+i+?p<q'
    'C`OSg{dyqxiiUoHYZfy4h+6$l#qZfy-a3{%SnNG8fT0PGqmq@HlTt~IJ_PMT{<`a+lH%gthAY$8qvt9zgLhz7k>O)i%1#&A8#2T2YG6bHAO4-SAL>-w#>Ful1l$?s-oOQfiF'
    '%4nd`X$sSrklhHIU?J_|NNr`li-=9_U>7B*KW<xV+N+WQoQ{@B+xUFRc(C0ozoMUHdE2vWu&LDk+EaKf$D)9265arM{$om4F?D9AXB#N$COLdfK77c4@6Y5h!~;p~;NjbwsM'
    '!eg&ZlHWh6CNPs@(B@h5Tvb-W7TOWSSgI^qhVjRUY8CgXYt&Bf=sF!{xwEZjh5ykr+-^R#U>(&i~zr$p4saZp>H{i`xJb-|^Do|k(dyyX<nE&$lhDOhgD4~$w5g4=jz|cY(E'
    'icH<nWTTh$kg+CLnU1^PdB%FGthtc(<_>G<QdSFUiSDT90(8ngd|>ojF^MSFX<2Y%094Nm(Iri>AoeB<e~s~RygZ>P-Bj#s(6=Pfs~I!jQPq65`t|i16)_E>Ya#eu29278Q7'
    '8+P%|G+>WlvG{_t?_P5>>;3ozeyzc3H9t`B=~&&<Iwo`V2yaZq*$yKe1c!9GkzzVtVH3EA#fPd$DHdKtXsq7wx_FSrvpo>@_68(iNfE174217K;7ph>Anh(wT$x=&#y68maC'
    'haWTth@bdu+R9<H#7)HL&TD-mn^aM!p-_}H8P?LA(u_{#yI8wW^E5=mZ9oY0fK(%HIm`ph6{QjPZgATrAp_h~%n9Tnb0p&T-wN0Y^d$&%rnel0iqk&8<!eXLNc%{ko9zrE^%'
    'Kv@!x8kBrK2o$P17U}p{La&Gu}2*cY81q(GS7E9ue)gVbZd|+(20;YxtG171Ou=PfuqJnjb}AS4;xU-2K|Kz>VjgH2nDUB~E?)71BGq(4s~(f9W!dkPYdsD$nyHsPQRAVbDP'
    'f*1*W`tdZf<2A}DTt5>&G!)7J*XpO|1fQ#Fn`72R$-2jxE4fI|ekeQnN#>l*-B|iZC2tV3t2db?A8=#5QI+@>jOkdAnrU4OeTlMGXLhPPb5Alfk$+uscQoTKN`P%1s1H&qI*'
    '%3gOI=+6e4m0!)uu>x<p8J@^MkETr6w)UUeti0UaLHkWXMcNa;pTh*9bnY55Xaj;E;0Sb82iRcCHMm2^;61>Ew+kDaPS3a_JAsB`eZgtDeY;~c><ggfePw@ZG42-7CCQ+B2;'
    '=2Swm+=a1M#|x%uH!v|+=N1DII-^35`x8c_ugCC>6M<z?(Rqd*8SW5c~Q9r*lTkJyDYX#K;F<9kDF5^P3LuRzta4yYL?MYTZOI!MT&8>CeYWnOs{rU@xiKnnvdA_{Q`J`cA='
    'lbFX(F&AD9<%R-`6MNu06`XC(i#OWEr{9)qXDsp}U3ggOHTCNLf4~*_r_6-VbMcKwzrhth=4{&5i@MXqb&wrJ;6^6xgB6HEa|IwQ(&lI9r+1kcS?Pm;R3uYJ>T<_Vry196N='
    'N(uW8IJo7KgDudec@SYYai53ZmAflsJU?moV=HfZuq(fjiK6mIFa<Uuh;x!sFBv7D>nq;Y^&W7agaf&MK}<Xt-Y~T>oT+VIeCFmBDdI3o+@kp@}xv#0!KO<22gPQJf6jrfci'
    '945oTA`*+90m?}zCegX!*?A&^|cO=3wd&{07kFIF(-{YCpFGVR|9eEIw12!5rQ}Pg^SmY16B6`Pv?7G+@T6qe@<($Ve%;g~43RX?kiu5Wt_LE@fL5CgNc&VkKC7}^_nLq4?z'
    '?VIGdnajo%bW(kJywIwbQoxoMy5EjiqE9EvG5f0NqOFK*JaY=&2M%=<RuHAy<u`=5CY0KrHjUKqMACjs5i+PG*8=agD+>}oV2|v_X5niz$sV#nJJ0?+Jon;lr&~iA`l(b(XP'
    'iDsGK9l<cI(RN%;>+TN1%zWE&yJn%VeP&<|h1jhoB=rH=RVZrMuh>AB5i)!!DCr<#~XH1k}UT+&v>z+^;e>r?r^*@7tRaR{oIvNDYc8KZDJ?qOFJqxo3*)0k#Ink@jS!rR!v'
    'qlDYWP_wAi&CNGfYfWa<w`r@l{e0UbHTDvD)2V6J-lachw_O8yNb^PQvhecospus+^89g7RTydfFMhT58Gw^yUU7@dcdH&s7{Szx|6}nx^eN)>-0yB=Uc^YV6>5a%giZRp))'
    '2`hXaVYN=2niUF-2<)o~v{B$e2+$8d8ESLPMC1CkF3sHlLkZMrH1XXYG`8Su+^2=og>b0V3K$q<uwfLiN>U)*ngc60XM^@0gyBZ7${>2S*^e(v!a7M`PC_5&!|n+)`W;pTRP'
    '5DU8VDolq=X7!TlHTQ|%`=}lSY7Tfb;#w}36;c%78jv*)J?a`0Vh*++O^N^L%<cM8yx1w&jM-DhYvp|lihyWr87ROx{UJ-o^MJ&wRpR9u58niF9{$<z8bNsBJ!`svoP5}xs!'
    '@G0OD3d(Jiywz<94~f7)(kOODc8n(@~YU6*}YC+(w5wr7pZ9%HmOIRIkaU&{=X#dG>{_Ir8?4COK=k3bszdOaepV{Ms}WRKulI3wk*x@Ql7=QgFk7DRSjJ;=%G2_Yh5_!+DT'
    'yaB*RtqU8z9w#Cvu&l)jaE8tH_{9G5YQ8e27GW9dRBFZm*OB83^+-tHYyZY8OV>;&*Pby-~HT560aed{ify&ZZf4e|5l$u(c00bWrT@9M-*b}@ueCwyCKr}zV-{63a4-D>EF'
    'Jyx)YO4je8Dg{V#yqi$qMF*;Nf~bBNM-{&xReo`I3cdeToOwr<jR<?bTWSBaNb-}SGUPI}xOM&P(ij5t#gzi^oY<B|HYrue!C+Q$m`^?gB}sr2qjx453-s`fV=5<Rk%P<AsL'
    'pmEP5Z@u#2m?YP?RGym#fivG2X?YoOtfn_~cpV74(OCFQkJcK=AAZz%0hm@pE-=)4+|aQn5~7w)8X@BLA?iYmb@H>1$J%jC_WYQ|{mtJUPq3Bxz5a&Lt^I^A5_9Z8(QL^Hz!'
    '#msUwbM~X(u5xYO?W?T{QU;DNGVk3yrrO{hGu5Tu2E~Bu`23A4Qrruh4ep$rC#+*ha5Qy!7PklEpd)fLrhV6s{{s3l7$(x3<QjLke2pUiVu6{geJYF(-bPb^lh9=tgrg1!5+'
    'JG7E!YtNiZa8P4URvV_sj6uXyKw_E)624ID;F=Icm9`p#C`ZpEGA=p&4r&WemSG>Qvf$UiYi;xx{i%slkeauB(9=dw-z<#T_?#_!}J|r5W>Kplh*U9R<+KcIlqa-cXMxfM5o'
    '<GF46Vxdq;QBxWg%(`%jnX&QQV2uCB_bwUU_lh-%hyjN*)gA$ps0fU=Oy@ar!uB4qKge!m&QvG!wPzOhenQQ#RCQcXk<z8FuL-8ka^;-7vW_DlkRTDFX^m$r4RrL3LT_TP<='
    '7W#eQ!B4y1zxICvv?MSih!V$?^<#fuR2cieQrCJU$n6tE_+%}(a70p)-o()Lezgi6(GuwxycY`Wy@teh<ZM8lZ+U@H_RgKc&OtqJ+ewzxdH?nao<L}#41L008k><)P4Pf;x0'
    '_nRf@xoYEU%cQo772`xX7@n4gDG$1rySrK6^ZZymhyop#4xXCT!v9#f~#KrD45b8oE>BY@|X<c&61DZs@{u^q&rbr}srBQKS-m^H<Dpu?fvnnWJ=g$Ve0nXjWfY;&HO)D)Z{'
    'ixddh%R|SK_Fe%M!$C)`ZBKewF)&1xM+QS~`bdanO%F)YziW_mikzXC{tUyLE9J_Jji4Wj}SJSc^GC2uL9S`j;HHSqQSrYBdJhP5n+;Q8DriT=NqMfy5jdApi1F(L?DW9gs6'
    'leiFcozttH=3!w1gMM$yC1eLEqPZW?1>dj&Iw4}ErpsqmagUh=Qh!qm@_EPAAkDfye5vQJ(@_!Ee3ytVLCqVY$Br$VpbpGV9Y7A^esY-wNWD4I{UI!zBbKm;082ClRw1s?yU'
    '$};V&#_Tn+syykQV$V^okd-hYR<kNR>C%;``Cx>a&uY2y#y!QPxoBl`&OE0a!wr$%`z^7XB|^*kjqNv^v>*O|^hE8Kuvh^>o2{WUBreVw~3sEkEThDsgq=*c!@{lG%Yy^hk~'
    '2Xy!;u6^+AVYK2m5b35=(taJv4)`ZZ$NT-@L-Q;e#9)UD5{a_%+;c%8mc2UYTewiiN`h5)9)v3$XXfxvqK>85C6<Eg8Coyy1D{Mz+NBkOz?OxIxE^h&R46Hc?84PxwF_0Agf'
    'v#5;oCJ#Z5r$H(Ti3H;v-;ZYgg?%nLA(OJ?HZtzd}+>3n>=k=<qNwo>@&8vi5c<r8V`QOX!;AdQB5gEnV{;fNn>V>{1lYTI?3jSvJCu_(>*uq`f6s3%O49JO5qO<041c1~1`'
    '{)PbidOkK}H+{qA6F4ue=9A>@_x4z-6Ardv+Ph-4OcqNsWRQY-b3^%L7ANZ%l8orgnZmRF*$HCx%R<$TC3qh^l76UxUY*4v~Ls@T<uVQ*bDl>&z3d9oiTceNT+U*P5-iOYJH'
    'w})R&n%QA6f}a8;pP|~9rJ5{w-2@Y!i{gEg<c2@O42c#A`--oOlfi}?wm^dz^Byb*vk6kEsBbtkCXlnuXo3!gN%mZ_ziqo1lt=idov%36vF1;qkI!ynGR$smH(SG0B$1X5}a'
    'oqdCD;jI)c%hBjfq80TpyS-sB`(=8W2QsovncdjtilW3P%mvH)u!Lv^Guu_?+uo$4aKHDS9|fx>u=UGK!fd=ucutPzO@ny~7OI|^UH%UKPQB}YHLCsYl3B(Xfu1bg9GL|ov1'
    '|3TsqO=ji*mS^6xfF8E#!<0N)etAQ$hjLyWSa2X?t{o<K?s)|EgK$xSP&>aaXKLBqa5Qp`uJ#buRJ%wE#4g-t8>s2Qn*Dl+$5g{e*Fd`glgfHli;T%PMYt7M&E^V(?hZoKkO'
    '<dhPVK<@3NFughQqe2?A3i$d^6BM{v4)}lEX;lc6VsGBqh)THYnLuqNR?sZex0s@-PJMW6{n5D^CP=WQ5m>Lv_1v7W5A92U0LTgYp}rHA1+O%>16F24a@Z4mwEa8EtiSVDFQ'
    '@-vS5`xi*_$0{d(-7!`vU<aB}x^X+2+D72-sX$IzAU$Yo>u0({cS8vz&`c7z@7ymSh#TsOqD!{S~0cr?8$frW+6P(B$h5n!jNwgCiA9K%r(g@__2`6)PE>g`WWw91jMhOvPa'
    'rHM=SfDS;-#*J~(0jJClnTO1h!vu7DBTy}Ys&~Bd4`(Zh*1|rN||`O#j))02|Eo)0E+1;v(;$`L9@I}74?TNS3B39-$eQ6?DtA;?5uxxQHA7eoAeMq`<p73Xu#Fm#B-^5et0'
    ')5*0(}yrzGN)qAO<LrhIx?kAII;18k;TZzG|mW(>hI#x}8p*>=+Osd3~|ZzW~z&IL0$i{sJU85>45hA4k+eArOT3enU8LQSj7-I4Ho=R&OAQYR|jUWM$JymfDqBz1QZiD`!+'
    'Gg<u}Y$6+Q(K|i%l6RmY?sHnNpwKkC?})wKV$jQULGnSMPZH$$*+GDuhPG*qYbhJLHQyJ8@qT+g9KyrsSmL_4Fd`#FsoEWw)@iKyN=nOW#oevX9UBAJn$Uj>n?#%Q!suTbJ^'
    'Qy`$+VEcIuJtwQ%v0KHnEZ#E`iy=atb~2Rv#oq&)Boc>Adr5%4~>JYPcU`9<;f{4nv>T*QbiwRJKj`P!({8bl$9h#VpbzHvNYNbprT~Z`E*QrsNOX#b}fD@i0xRK+Fnr&=T^'
    'SNz#haX(^-zI(VzRUobr#d0u)0CvaTU?UZ4*2mSiUSdE5{Vz&1OBOcBpVn2Wo=-x-9`%+;W_*5C^jx>71P{a--^_d<F`%u-C1fDz>QNYi|L^0}s=`P*BJ*I7Y*YfJ@ub*{4L'
    '1v3$)#qY2MdxIMi=l7RzF)aD2>fPbrF+>$0$JM-hzE)g?_QOGe{9LT##Jd!=!#Y?%NY<otG%D<;BR;+Ua&`nit9;jY9Fx<2GHqrwYJ%yxV<TI?+Fs9aABTrjI^d;W+VRhgjo'
    'DVCKT@YO3UnB_g7f1X&`nxnhY8b^(S&d+}7tNkW)m`OA;RbL$d)RT$vRHG!Yz(Fq+^E!QMAP3Ze8oRNU)3H*d+zx-3{<m=Gef&8Qg&;sw1|pckyZ6*^g%e%=~R-3<~Kq+@hN'
    'th;Rv5|5xnS9#{@N`HIjvhem5GY=+Ie2C0G7ga}I09$^yjjfOCSg1o^!yFcAJI&7t;hphfgZ{LmDR&WwrYzjv;dJLoc8@|O#~j?``h3W}{A4>sDRSWmSzT<T>1B&TF!j-SGN'
    'sHJ&i=wpd-@qg%{Iflz|)IYK{0oPHW(+VfW`QHQ7;G4TRW_Nx$b1{Zp0&mAH8nMo?LT>_!Tfo!#x`mvGfkD+SSb;-DD=ny0=$B=vrYnhzMO$D#--GI|tz`RB$?8SmdVtD>e9'
    '&k`ksm8$BA82B9=v{N>7waof@i#rvS{DT?}vVGFIe?rMod)PM)6<;1gpmI#+o@P1LN(ggTjfIm}VH=%cGSxu$Rw$f()9)(_a&2)uXaLFZ<%d!6keDG&CEu0t5p09DoRhSD__'
    'H}<g4=Dpn0O}G?MV!G4@AP1UJzaS6vL$)&K9O2Q;mNNNOD_Euc@Jgw;`6?z&|5q!Dy@<m6U3^i>u}o_P6HjDJLnborg?Ig2Fh0pKz6Df2OdgjATw4CdZZYM%(2$g(GIBa(<n'
    '`5d$-VF^rZRUN4ewPj#kC){ALJwN)C50Aug~PE32Malj}CjH0clemMmu@KHYeTy~QXeyb(*}2EG<3JRn1nrWQ0V?8}57z%P;g2vds_0*?})herQ8j`OHNF&dmBqeQ4I_;q2O'
    'L;v|{eRv>~wC_XF2CBTeL3nq)CQi|K3Bk|_Ra4a*jIT1fpL8FX43|Pmdzlbg+2c!~Lm&yGC?yIps<4!rbvp4(kMw12h7LvxDWX3&V}g)LR{B&lpF%*5CRPj6T!KEILDB4N)T'
    'RD6{^@8p-36hNEmCpI2YU*we?UkMdz5f1!k!NS$y~7MQkzs*J|rJ!IiO-X55aB)&QAtcSQ~~Fa13r-Y9bP>0LjiDk}uWsYJV!b?>X{+2&nhd7}*nZ?K=)B>GoqDq{F?1>~OR'
    'bI{-)XxQz+DdkY&~jS{mcdF~UNj6HG(k7LI5c&M(Ri+0`s*!${J@idfh95LA7I{Qs<zvy9-Mt&1%N!XmCaRO5eB1tl7IPx}QmvhxTFU@IvVk)pJLXi}6Lkai1Ay%T#sA#8@m'
    '-7;H5}lk8?21z6-kOX_D(LD$fr^*Rm}=yrp}tqBbz%WuTF;DSKl**M+{hU;;S{>eVZhBR`!fVU={r2Eg~*KX+FMOW%~xV)WtOa62mDs!)*4UQ>ZakRXBtn}34tE~aOFs`>c&'
    'tJ8q3mLj+~#Rn7?*!>S;*S-s{Ei5v5Q5;uy9hF7t#Zk%l;hR-nzgz#daq1LAHQQ<qaw^``3wVJ^W#)mCl?5t(Ke>)K8d#mck2d86i@cskI964lazZIg?_NMq%`%YP@)4&k5`'
    '13n?qT{wnqaCl_Ateb3%fI=GFDjdy(ie%d98EQ5Br(N?CnCr&RV&=1d5aYfoXG#5F0e$9}`*}4`KL$l(rWFMx)bY?K@S+9la;HM?_Ns2ZoqR)e-BI=myr=?4r>ED74@TLy0%'
    '^GQ2%;!H{z!%D1?jdX#(p9o4ZRWrvH{{V3kr%3#x_{r2qGW}k`DKv&bDB@M#I#Esh!s*D8Pka9n^GFH#2ySh5;b+mT=ZnQD^64WGbQKJ#s@7X1eu9F3$DwqdX_<0NlSalkX)'
    's$z!0A07sPIX}G}hZR4Az+O(B>nDZfj9n{|gx_iZRNly++PUEbu$CHXnB0g2Y@J#5MQxDPtVq;DuhlWkso0A2%_o3q}6s1ZsXeuePkb|w1e-7ZW_Bv)8_BdfS{{F3uG7X;!O'
    'kJ<uBKf35M)_7F6_dAqGTLp8h~w^ULG&m%OA*3<`9T|jBxzqp7Y-XP&g*;qHlw9dYKZLnVkPIr{(*80#=X%>OAkRf(;soaT>6D&x45XjuGc!M%-d>VmhewGUeiA3h{iIMq{='
    '5+%&YEWDXkR??afefV0qLl%GZpm2AcK};YRQOnHAw_@fEU|)`#XahOt)a@;5dKVC>|HAo2(&Jj0UVT*AW50r4NnFJqUkj5QANzG7u^`xL^GER<UgNj4b><Hz1p&wqc2UwSgv'
    'G={#~vof=$)ZQvT`yk~8#c<%n%cIr)Z?SIZGDr?%>VNrA-y|8{putdNpG_Ql=5}{HBU6bjtWz!;p+ERCK?zAqMv(a453>-wmGzPNtZ;h;`IxBu`E^D?P~0db<QtIVQZxJU)%'
    'jHKqV`CXK^|VR)okc!@7|C|UIU=CD~N)`_Ta_lUn`?bTrw)dhg%}!K8SBM^QqCeGv&Vk-a&swp9)v2WF-}zW9c2#;$#_A&9>UQHS2W?e*)ltE2NU}K-6@&GM`kg`u0-o3*A>'
    'juu`F6l{4aj)b}Vv{c`)m1m;KeUdHuilsQs?+~b;EoGdy-4C?>(@kGZrK{s+Y-^J|Kb;K+}HQpoHBnr7bNq5vI%Ax<eUTUFoMHUgE%ggh85a1-9_-0$uQA6>f86Gy5Q0Vg|R'
    'gT}qX*RKC^g#On*%ib?c`{flb{IwahKPq351!N9d}HNd3-7kMSD!oi6^hPtPx;Dy^Ny2`(`k`OKp6M1YGbz)3sCKKc{o}kAgFr8&Cp;xv<5->T@(?If4TavzpKno`K-wfat@'
    'fduv=oyKG$JjxbZ)1yxofpy%&ZO40PP{?mPHPLs8H;%@f4@KNLs!AsBog(l?KkX!|#_z2@IcqR1R?T~kqN5UO&nFT<%#iouqe<ul@BJRHLvjf`V&#uYFcB}QOB>U)|V2|s}g'
    'vlBm0N4S*G_42~Gj7QZ5VrS3ZalpPGo65hBgBySLdO8b*Vv3$}$AN4Z5NB(#?z`mo+FTARKrKSL_lS}$3iTXuCG+eqZ=D12?-v5>Ik_^88DExIh?&nGsspkOKo6r4RXcy6i}'
    '_C}9+7RKjy3mgPC9nMiZhw@$lD6F_48lsqX@IM;w5`o)L5qU2T_vVgzG8KWDCX~wuSsNex)V=2%H#|D`h^(RCxrSkNc*|;XpMfZg+lw&ow{T<pIV9bTC3;O=I{{3od{wp*>G'
    '!jb9xhEBx-%iLU-s-cS1g1oT$o6YL;xL?k+WMZ3vPdj7ZLv4D>Q>`lU2#1+wlc{a3}hNy{N<apV!<QNu5X*PxIJG5Y~3MGQPJv>g+BqLq08~Gn4nQ1&m3iv(!rXwYR(3h(U@'
    'x*j)s$cRu8LvnSJ?IE&XZLhSW|0WV^U{NmoIo5KZhBLwB?d;i34sNL2RC!>Uv8kjG?+KD$`2bDUK=*fLwf}UzJ|1Uq;bGeUxMxtwN+P(wabfeMr3U){G}z-tklHqFQ#_}!hL'
    'WI5^Wh!Jb#hbBEv@lLJR-Q6{g_pL%_56oTJ=*ph5oF=c`Hjm9f;^!Brq8Wu16w+$=ast$!^%(EJ#S`@n9^;mI>x@3B;|tDEno`ol50**K3B>&&L?o3Wvg#1Wl9u$@o89KJ>>'
    '4H`#fWYsP8wpM9(E8vie@J?ce-d96(*!FvVM!b`56=3EiyUu2v<{07er`YW*hc)vmr?w7V4WK{Hg6djHByAO^mOL)pQ(q`>_>8R(<U#yGh}xK3uRiOw7pnN2rOXu?-dSVwYi'
    '_^SJ7q6vC5acw@H=#e=$LJm;5;U_F<G0n;elC~@WdmGJBRWYr1dix56ogfW|(gDKOpfA+}A)~LEkQrC6tPpv-XtNq#<E3l8EW)e;ghmzYz=D_QXPu&Nx6~3i44`dw_sM4~ZM'
    '7V^x!fxTju6muxa+N7H(An*uJ4$s5z9U*ec9OH7E^pd^$8gnyL3f}zyBJ+-Xp;9?XMqkiq_w-M3H5C<D_$lTrs#!`RUD#A=r0q;E*OSINqvOByxXTc1Y6p#02y<cr35=TT%1'
    '#v{HgB%_gI^eF@G#Tvk=}OakbNNR=S>8o#8sd4FCBAV2s;~-$33@LN-VIiS+{!p2&=fZrMN(tS)V5uFRQbAOuwWEzJ3tpUiI=;Jsb8Fs_VHBud6iiD6@sO$;Oz04A6z;=VNg'
    'eeeJ4d(4$(s__@%tP-}NV8K#^bo!=aUrRiWB-5D}@_Rsl8&csN<g$5Fg{Gq4?dK=}aFSw5E<zGoGxU|A<<-bZ_vbp`MsT1B5lX1|!wC3G17l;sM};QGs{HVjL-OO3sx?^Hy<'
    '?SF3?Agg~lu=PPV^B1JG`+fMz?fxb{Ei>z%ptUH9Wbu2o`MUWsXCE?o^vg(2UrBt?-O|owv_6Oc+ySQ)lWohU<zcl#Jr0&&Mkr4)#Z4foNxQXHP>0BLWO)z_E;4gfQ$7*Iv*'
    'jtIx>u<5NZ|LL##edUT2>)S*9;;e_6ZUDCn^TOda_7;qd&G=GQ!gDH?A6H`cqotutml|6TqY*3j<Dk4E{%cC07MM#~zlUIVNhflk-!Wwb(R37GC?m@d_!yvq(?~a17e3LK5^'
    'OU`^ZH{iVq~KGzfqO!r}=NahR<SkCozAN{>i4zE%HAgYRoL(TbX$PnhrMd8uvJLyl4LXy!m=%13)6ITBy=Y23t36aLkVEKNHFNy~w*Q6_UKRe-6_gaHE`)<{u>PvZc(3RdPf'
    'J<vSOD*~FBv?~>-O$?*_T$IadCF@bBGFneC;$%iQ@5ZrVK*E%m*`HE7?Di-VC8p@m@-4AZldacK<!i?i|UFTonk`R>;2W~QLL7b(Wki=ZqtMxTxtMuUn`UWubM1K+j4!DDo<'
    'I>0VjI6g@I>5d_JWwAn#d@5FMq7b1%W`Tin{Q8z_vwYlT@ha+}8B|JaUKb|&Z9dcLWTEf?aRm>IiMp{}W36Xp3^2<232dxQdpd*{-tCo!jjx&Bl1^gz{}Pt!s3E9E+8-#3WG'
    'l)IbDlg-mh1-Wwa`_j#Yt#LLrjFp7_jJx6!o1t@J=&+WNJ_q8^0s`n24a`2Q=;H9KbA?>zvTBF41^^oh#D(A4UqDhil((wbz($LMqv;S|N}-(h=ziNDq9!CyYB6DrnDPA~CP'
    '6fBDYa_X{0677YDbfA?y%kiM_fs!^rK2oth%deA#pCrRa(b|FjPP&-^N=f8dJa-3%P&e_v!X5f-WaDm1f$U8`b<U-j&O&WgHB|S3tn{dg4to5UdJq!f_OX8i&QaOkXw?8CpH'
    'i{lqjjF)QJ?emN^cng6ZoGm8$#fhV<lR*dyHgcyf_%3k(6fJ&%vKjK2rFAel~C?vtf=1o;UOrA&|&t|O?Yl+sje@kV$*&EmhP|t)|dYOrD3A9+Nfb?ls%D$}9_Xvpyz3_`0a'
    '-}ZtO)!AVC#T_^7(+?ed)rc25Bp0^8T$XhF@!wQ2>kw2i~5@Z<|{Sko|@D`3Es~%=By2%BI32Od&&QUhi|9k9o{fy_)`%0q$h(vSCCj3v}nPzB=(D3T6RxJdi*!{mVrV%I!I'
    '5BA&FaM9W-piXq@}SjL%Ms#HmZ@4Xpgw5o5#K6$uHn{F`RlwY2AXfD0b>TjRMeCjPyYW|~<Dr@J^_%D!+ruUZdtwThzL%Cd{7<MA3Q$UHS4gXkC4O<1Si)0$G{T(Lx1S$zc2'
    'y=he2;4f-PF_mKUP%7l6e>P-HwjS+rZm|&uOcmK)m@0D}8qPvOesyZ+uz=^{$qDtX6BDwOt&?yAAmHvha?Z1D#oj>@Hyn``O}AH@wLtOU5+0Cl)Ckx-K&`dClmZdfG6|y26O'
    'm<^m@vQwj7x1cc@3jQ-0oFlz!b?`G?P?oB++R*q$GoZeC{wo)xaz+9ZFR;8_~&oMLgb04Tbb8M8C5UG$?7)zpfK?W|`yb4W$ZQ_yaO(hSvxT)=ph0^VGOq(OGs#zHMhfodwV'
    '0ciAkr_088sQ;LUB0e>vJ+E#(Cj%H++jm8&8-f@`4N2%LjR=Ljm*XWI&YXvGF^m0r{b$&<k_p4(IEJBS_#*=f8ij}pxp&Yf2l%AG&^#A&63%XA6_rHy+LnKO<8$Q3Gyuivk6'
    'oF4R7D(w~jcx}CjDh#zTn%T^@v@%WNj95{nIHO2dz{VUF~9Hl@yFfHP~*pRaNH+Af-$14WLB)2C9aF>VsFfQo4VeY?`vYW#HCG^1unPk>km6lP3oCRV?|Bslk8vAU;W6%hh6'
    'AB-K)WI1L$=>OJVY~RjGOj00}JPx7;v$O#3msKsw64R@5OfxMJLD5AOULjSzR&-#wpw(%}~~qvQrm6zt$p@kHa=U+P>C(f~uMucxIJp&;2x03G}onCXvn1lFDhe@!~AfRx`{'
    'KDF&BhL^Un09muu#VG7gOmAhtiU~zvpsdSAHwE64E735GUH^nYi0PoaqzBLbN459ly4DqBv!p6{q)r;!Bm4B8gTm<h68O|h38M%cISX#jt_k{Fk*EOnpp_hp3zxA74F&R~d}'
    '!4c8h5bm+KQ20R0+gH$_*Phw#V-(Y>v#vu$1m;fn=5hSL(_;zcH4g(^et3p~`rZ<y&RGOSb;?I6=2ByX|7(p|c7Sk*&EZo5pQ7=Q62xZp4d#;tvBG)_R$jD)CN~&|B^ccuV^'
    'Ljf*sTYyjdL00FS71d_-GB}2V<vBYQl0ssI200dcD'
)
DATA['g.kinds'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;I+UkEnNTr0FD7{jhIl=qY%u8{NX!258`dj7$UCIeJ)LC(BA-rU77`VvNs_ia_|Z*DUxZ;MEPYNPC0|dC4+}*T)2!l##M+zxQen+t`'
    'f^!ghS>JihjP-n1+=8FGP~%Ve`}Z7N0tH8VllSRjx7*a{#Ct%G?NMqa7MQpmk^BO{eaudGOPwv#TK2wuNSqwakkfc8Ow!vQUJVqbt;GQ{ooa2c#uWxRKk}QE%ZRGH*7tysbr'
    'iYwSrTP9G;zJHuHKfe*)jfdfIYSZI9<d{<P`+zaJYOL9QftKg-i^=+f@%@vZaNBY}PGr_2Xo<yDc#9-n#LYdo$I&~byiY^XHU#8<An3+p_+y0;VqYkrVmy%@kwBU>f+(~TIZ'
    'DFUtzRL|(A^-jVclqxb*u423t<LXeHRs-L>HHHntd0wz7mKt@>Guf6hHy+~Wqu8ePC=B`q8!y;MG;IJs|T(cPm}zn=HK!5L}z~CPBNG5(1@9M1CmNTeSKyzYDklz)hL+vx&M'
    ')at-FRnWx?s+J(q>361u}>*p+jPuVUZw4e1AEJxVanGV;?GY_C{$ZxB}6^r}d|(=fk!#Nk{?Q-XjW1&XEVq^bOi1P))rw$qq~wSkV0vE;!bb#uk`BF9NIq|tpl4MlZ)<Q2)x'
    'dl$<vUP#M$3~@pH_TdLd;vaYx&DfZ#ZLM)YMLQQI6;|s@<8iKWr2)U*YyS3w)E9BsSc3%zQdPCNRUGhct?vh*uTU^=8<i|KS6b2LuXD>A%Ao{MJxT*NF84uGA&!v-bSo9QhV'
    '+l<YQC0ew$*WGeu3V-9>k=C-)u9`0Nimq&2-tg(!?*_>%cd=%yUHdm^f+VbGt#Lh94CYn_7x93;PL(BFJX(ccf*~eE0!pK)gbh;UB#W%Eo@I7!$`0YR)E<2rp1e^w8r<QUG$'
    'N_hT!}R~?CCTB+1zP;86ZtV3IXRhiY*Z1F=6*g?D(jhc$TBv}O0@4AddE;SjSYQK&QBJUzV_Sr0Uq}08*)htAyz-uPl`K9}qAx~mO0?HDROca!|iFBxpmwt{aNK=Ws@fuhl!'
    'W)(%p(@1QprH~y5%Y?64@v-!1~}n1xsR44+wwN-BYc@8*bdVEh|BTw?1CpBK6sm?MkB;t-q+y}aoP=&la-?GFbR7MUF3NFAy0SJ>Er>~S3kwYl|x#@W~)hSXS5EfF_<$FT8#'
    '7Vq_t<fzap=JydKt?fi<OG0f&%=f{?BiDatoe<rZq0cqPqF0niICp%2Z}(d&i+cYj%O_e4mqPe5$+0ma&Yb>DRlQbljwb^S$$wc;r!L|#1f_JjzFLe)>=X9L-nsvl`xQY3d?'
    'AS(d)M8;-YtCec~U6&Z-aqPc(u&1x_FffmohA1c2(BQ!D23{&Ss6{<qQ0z4L)U{o8x0-HdZ?+^jH(k5DeK|gz5-c!SMNVX$>ouodV-O<jV>W%Bz7;3N5c+Yki)fl@=|KaOkA'
    'Z_2Ls5MPRm`lPfiHwsdPVbDtteIEHX%5CZd$7RfJbJ}eiDrM^QNZOk-&o<Gh;w!CLpH92AHK&s;Z%i!<tAi%W5XSa}CEpG}#J_HoDdrVPuAH#jYl_s_8?M@8!{iKq_lMJ8EX'
    '6psn%Gi>%pTxBe5HGj$7@Ji<U?qJtSj$oB2bIaVwNj1VC(gRD$_=WXcVmMDK<!&3!DF^c$ksTxE1<!r#0+YzwTxhQn`7AA9Xp0P8>s;Kd}?JL6&wWXg`d=GSEypS>tJ%U3BL'
    'Cy~7dgZ6v@yqnH%^II{4Yu-!r_fueL8w=%EPR#Tjm{D;Ax;JWP_T1C{d<*#O(2@@+t)Cc$6`L3uy@T^8!!NgMYe@37k+WJ$;ijk+@99z==6eXM4^5*pIValiG98g7!cg;Oy6'
    'K)u~YJDBl-xe9OU|l&n0)vcO>N>_ZYPF?iaf`;3ieCTuw7^4D8F>7&V417t!&#L~(2TT}Vr&m&1oU-IzB(8)Q17-9ya{(aChV3Gh97W6I86bAfsA2vof9=~$~(G_4b85KvmM'
    'F%m^%GjzgjzF2cE6C(~+E}bv?N{STrkwo?>ZDNPe3wtNuAt5jNQSNJ}eymVQZE+XBZF<m|gfOxaIloD$M(^#m{I?q6Ygjq-j{-5rv83F=TffdBdI?Ps3`x{EeRQ$5q_)P$6i'
    'p%pt&K2iqcx?4JQ>9e9}2`|^ElUN*!XL&RXa!``+5#uZcoWU7hEC0N9{84py4}K3_D|}#5}BsnR{9!;l0z2A`cG2lS&O$**fGTo$ix%9aG=P7er`Ki<9^Z4$%Uy`F0c~gJb<'
    '3x$W>DMi1B+D1xyU2#1sKR^r#V?aG4rirP2^o!*1{7EW;;nK^JtFkhY(KmD`hA&EkUkR`OYsRr{*-8y(0*6fH%zN|wyt1R(V(}<Dz5aOXui7jG~yQ$$Jc|uIeE$=;mqoM&@+'
    '?99lZ;`ur9p*(1b_-5xH)ZiTV%aA*6pW}2dsQB>)ymrZ^I0BGw3o15I4fWrp2;(qe(Cw_!=0)OCNrhX8>aCZEpok@k7*MmlSI(~^mvFxEfv`~5_m3MkUzie5`YkkD5h_Hdh~'
    'UnG{tFZtrlf*LF?`~iWZS}M&(p<Rs0h#1`O6@{IUmKRkCajv0oTFz7!LZ$8CU>$$<RZF`?Pr{~%zETuk-kJ6RZq^Qt<Gffm9Wk|SSA9$qij3R=XA3@y%boDgQl;M!t7LCk|}'
    'RM*uqj$x!l=W)5l{k9=E3ES}CqG*vd&cP)$CWK{>7-i#|&bkNoBx|%k=RqhrT;cj_#-g|5Gx?LyCo-0z{BtzIEhjjJRz=iI>}2Z{r?ixRE&j5vjCw=Y3jGkT{pyX^+y?4{El'
    '@H~TOd%mO_sp`aY5HsXtNfJ_GIpY1e5ZllsJl2HO&S-HnL_&s)y)e6k}}?ySN_BF`iHg>Vqz*@lK1SINC3?{(67UZd4o)bZPE3^oUnrH=jlZem5@bb3PoOI4CubQf|S~7kb+'
    'z46E>ZjZ!Y@*QXz{7`dkZd&f!(I<1x&_9=a;2LsN&^{m?r2M4zUYJce8Jd^00?vOOHf)z9i*S(X;<q}lUvkNINwh(KaM!kk)I2@6lDHYIC{7kUdR_G4xGp;z7E_|quSyVpY<'
    '?H^n&;nq@HXLj%-j`DQ&TEUuZA*mxBtaxu!~0c#)tkwp+p#DUL;q_yp$B5Sx&`Gr*Z9k}%dcJ<p-`hn+5!Wx>`CQY@5UMZ3VTX7LJfzZz<6Ezb_+e@fS}Mlj=xF3>KG|_a6V'
    'xG%w`JgZn?($5)~fMv%|xQ<(b&w+#}p2s;&KLAA$zGw2&}?`ALqZpKqy^SP(g_niL@vIikY%=g0ZTM9W5ELw^dnp&$a(sm@$PdIfN{>F5$z@r8(HrD6(8v0P2Wui-U4t4<z-'
    '`wSdzq%Z_-{V`moD7$Ty46*bxK+p}vq8+jFNxVEUIxajU>_ZnI=CBiG+IrW)s<Fw`>1KVFfQtEvzIoIXnx2*sa9JgM<9&>F6Ah9yQxYu#&0+a@v3r{soK}$<4C9Trr8DyFy('
    'nvSB)_0}Dvih9J>%Yvqk8I!E4Ts-Z-$1f&%(w7hA{H9{rdk#7gi0wgb>P<MBk^H&f?i+U=z5!(^;h+SiaTl*E77^JRY7nFTkz)(zMgx)qXOu@v2)=XeH4?r@&JJ0HFkR{P)}'
    '*k~G`pu18z<j{a+<EpQUNO$|%K^n5bSUU8GMp{+IywXIK5imF^jtg8+;5-<UX@lPsLQ+WxUmB73nK9+bu$N~<Y0Fzc8*?%YGIM@Fzi*eo+EbZq!vQ%Li-`+c7FQ`U?_Qu_s;'
    '&g_w*9kyz2Q{yMIs`mr=b$ru8?(MES5^bTfIH01bgUxz&)PZXIs$;tncI0Cy?`Kv_dQjx_aai2ZmZO8yxm<dkkXH?bz}aW^ovp!;C}$qK9?GbHrBl|zD}0^g1NTlx*?A7EZf'
    ';aeahpyGNqZKW4k^1qV8Zb=)`hF^M&?s#m3v%@v)ifO^M=qAZBe_4=|KDIaBr@t9lG*{T^^bVkz}i)n#+Vu&C({+SSus%A&P8$Y_({sVrXi@aNRC1wo%HVkl?7DK>Npb1bcC'
    'i><B_O4}>s-!7mJa!xQKNurn~aM!BVyP$un;WzRLpZUIR!HxcmpLT~4{q?yy`ecx_$ILk*9YfC3r+<TZQip}iIC1)rmAmw<+%5*Yz!@^YJKT}!i=k7f_tP=GmGtHhbm@FxX_'
    '=RfQL?!8M)0&f=St`1miG;4TC{kyaHQDOu4X7<!T27tE&Yqg^#*b0OWO=3v*m2(JG9h$ME012EEg=&!<h7srKBC3mhb)^0=BWFetFh)-9{40I~B9CqgpxsRA~Afc!vm&fZpb'
    '3uv3MLS(c-r+lcIZ&5?jhw=6@IKhK+e&Ei)$BxPgcO|L2KS6>A<m(&Ju(d$7_0Fozn5E8<0o9h<VoFV%jw9+Ax@mv+OjC_=mNSwWu^=>^L%0uM@XkPdIP-TaP*^SqYA<Puhn'
    'hTr+EpCptelv<f7ZyHCAwgPX%_&c%K84M5TyZPWb?nk{HzjO0SfQ}EG~glf-w$dzjp?*(y59A#DI^r>oeco38p%D=Q_bPc&2VS*l4zcUvY!QrhY3_j!%!H)^I~H-Z9k`BLW('
    'W7@*l6_;&wCJrSh~FYULDhC`E*uSFNEfi_P#d+7w061n<dRmANPuq_!X}D%fCrg%tjz$S%K{RJS^8SNGufWMAtjDta|OY1Njp7W}-D*D;FqJkW)1+c`>|5`$(&!E%9g_kFPn'
    'x5@(c*L3Tkw+L?@;^@Zk7~GGGIka1)tYK(?S~wx<|GohcD@z)I$<=goWH*>kiQQV6-Ez}rB={``d6gwE*ur%!MBfI=NlOc3(`C;ZoA0CJGJdD9Bb77EkhC*z<8JidrQZlAI-'
    'j@g>2yY<jV=YVZu(%msjFZs-h#+fC`B%~u6I1U-7HuMD&xfdU8;^;?xVaQ9{3dHm0;!E*g|Rds#n(vj;csxgvxRSvW9h&9{8j3Fpi_dZ-dRl{_}L&bVB??aL}!?GZS1)XpR='
    '2<R#%XidhDTtYX%`$C#F0?-STpe8u(XJLTZK+|wl6Y1oeOTRyZQBKK9{Sv!l%mSLxbrZbM65gfG1>-v29;Blq_4z6ucJv(uylpGm4sPuis#=WAQPe8QJ_<%|@#;46pXgU{?V'
    'NZ4M6QIGKaL4~12{+|(;a`Xb{I2D_Z5g2^GdW<Rv82B<y<G{1m{{%&Eh#hPus}Y~U^yW0a+phXTKZw7q|4-(3WHQu9}2%STHWr7<h)W@5F4u3r6WjU_T#J9ko0OK4@%l)VWF'
    'in0=!cJKUcy_n$6b|l~t_0IzAV%A9{Gbs1m%eRP8e2{LkVN1}C52n4djs3(yJ8^P^B;@+pz;>&qp&X$IYW^LF`_Q*tU*7K5s`NgG}j&=jfFlsD}|>rdgLkMI#SwfF3es1aKe'
    'PFYaq-%^OmbD?i2ZOmh?1Fq|??BX2SSeBde>x#1&bwCFxv!jNVlqQv0D0!dlPd2XEc9CXjJ;5w(njha_Gw}dB;f_X}Etx%zsw|KKv)iIRjAr`8yNP2%>~+;X0ljQ|weuMpI$'
    '6G;j7kAww^;*m4`d?P%{?$c#9wkb{xk&e)us2`!BhdLha-{o3pw@`ALYe*IKj&@0sB9y2~A`Fg@zN}Ctbt$w$4FI((5N<&Z;;X=LY;5M-2(L$!~}~-`KHM3JVkoDVswUZ;A('
    'dFc-=6YequitV|V<=GD#y^js$4bGCSka3o{=?zdg`?Z))E#Vm+8$?m8VFU~lXSs-j{{WZ*G4Rz!XRtTCFFx=s!n8x8V371}IP4{$bA1DQaev5+yxM>WP5OBt>p!T3e(@$oqF'
    'BEoBe*qiWF?P5bk3{o~SbmaD@f$-C&QmU^58MRDD}*eVTQ+Xmp)FCjU%ztlO})ugN)g_CDdZz<RHziS&)w#~3hNC*Mw@y4b6h66%JFPkMArLT<p~e&qMMO5TDG$TS@u$0hnN'
    'S;LuYG-_<9P<V&a@FF6AB(1dfS9{9~OztXR2Wtw|{9e$kHh$_nia<Uv-+wamT3--9%{d={N8xw0@GM)&{YY#IpFo`!e6_L5u+OvzIjWjkl%w<P=v{Xr$MJiT81*f4<0r(>DI'
    '263_knSSzItS3;-K%Ao^S8-~_EvqrvDvlM2WtB%2k3Dy-8eXy3Q_gsAaGOyVEAK}e04Oa(x^t?);P6!8Yd%Tx0FVDswDG=fTatSiFbt5QXX6vb5XuB{D^^mlW$4SpK@6yG%X'
    'A~&_@Gid8^7U@xU2uXmF!bfE>Nu(8{%WnGJ9hGl<5g#24Qu-Ekl`|Cz<Kn`06a^1v34QV$Xp0xp3I7*$sOjEBlI}rRi(B05|J$jImpIp1I#G<R&C)I$>jD|E><3BB1n`*ju2'
    'hI)nTRhaU>e?uZFEE|VN&Z|+vEBwb6I1{0mgfmeXKp9%yF;;(rb#I*hkaoE~}wA?N-_P*;hKb<vgS=VhZSFv6I#31W7S{Sq!ErE&-=y6`>B9mXV3Pyv<_stJ&3RtK&z;o~vd'
    '40TxA$-^OUxC3G<`bq3#6b+u@cMXgzH>e6ss)c9edMINY5_I?24tsTEa_RyievDzrW5rGdeH;k*}CEWyE~#!U}&J>dn&I~lY^2AvJ7(aAp}z-10AzqRdm7IiG1n?w6vY~!04'
    'W0fZO+W#Iv!(wE{F};v=&Cvo<88O7?(?_0E+UxZ|g;+D+@ZSrNVT1Mt?G2@^u!i!O#0>XZl8{mK4X$UOUJCe3dz-+XPl0NW|;jho(dq$y?#HE_u8;2(L$II;}hs_fqdD^<Ct'
    'to8bMhK1+k)ljcE_878#+4WzTC=j_G2A(pepGsAWIx;$<T7oRE8O8zJn+%v)|3@buXIYzlavV5kk`P`yU6VbF*b+2j-i=LuEZ@ND5%C#izU;xmz0EL5)&N{}Kw<Yml@GFVyW'
    'hNgA-82phW?{0E7|8ug+;DQ69e@dYW9FVp(mU}{)6os2!Om!ZPuflUcRui==(_w;>1!94w7=?)7Uc84ur}HTMHI;T`@mSPIz~Lrxl2_s?omw+acH~wj1rG{o1$IC?Bj~2>WN'
    '3tRu1=cG58Krfl`oDY!cwK<zhVa8iJ6Kyc47x+_tKI>*A4Tb<d3J6kGMr$8l49vl(hGjG`0ky#UOM>5*396aJ!1%j`>C|*dVWGtT?x&Uoo#3>09Qm2WaL9S?e#3E4ScF!)Gt'
    'HVcOD!*I($3x*8-}*x*C0#JKpGW>n;fMwjes)PD*ArTjihmd(s)MA;EFGpshk~G+Hf!+Q9OO7+AgPvL?D*2uzz(5yYw--A-Oyguy@YqD;ZtWdUVBh9f%Zep@-xPA0JqcEx@('
    'jU<3cW4=3L1bT>NA3c$-Iil^Whu1^9t#)h*uxRYmi;M`h}0spc-`VyD*T9H3E4=&Ni&*?pf%K$Oof$(xM@!RHU>57<<aW`(6?635?7R>f08oLFyX&bR!zUS3x-`PgMB`A@&A'
    'GNK8TgpvHGJnC!%q-UmvXc{#uQxkB7!!-<F5&sbb_??^ScC#-ku7qMFBzscj0%H0<7^}(yw`z$ym2j=I_g6He3n!?0?SK6l?}kUPU-dz_OVoKMyN_YTnSlh;c^3^fnJ<AO4i'
    'K@)RV&eC*CSS$wBvgP$TNoGz&Hv83TSm|H9*d0t?77Kc2!q+F>^)8gOHXosGU!Kv@XV0ci2RFjKV8Z{AnLu;n}E;R6UO{5X5^7B9Sgm8e!|SF-Qo+<p|R224<M;z__Kp8#K)'
    'B1zOi>*Yu(hT~@3r{bCbBo2vRKq9lW}a#GnGT{hkr>GbtAdlBf9=Al!dL{H6av)GS*O@_=c8w%=)Z1JT%v{UMb9HkjP%P~BPA0|Aax`zgL5%1AymK#|?c1+Zhd+P8_4Xy(PW'
    'bIWS$~oyuu4oH3m`g&CU}<60(G_<IMqrpjnrn`ZDfq#{m~f?;|J70-E{!Fj4jG+eS1h>yF^sb>_P{81mv}U^kyDDY>!*Na8OiQNog)GywlLm=9=2R6zhuI`N!2~y#trqUMjs'
    'b-S*zNS{0G7w4MQ4l`)W8C$o^WQ_5a08ow_oiB)X-%7?A{>6T={dhF@aC0vNR`-#ECE8Qt89D<+qHRWif5NEQblwKw8EVahBOFE6uIJEG3|O|E{eCwdaAH9yE*RPyWz)+D6{'
    '7+kJQjd6eLq%en}mJlVO94nEF$*?#LI}}IKe>?Vp`32Mfr}B))bk~nIXm;Sa4raOd7y8<i0daY@TT?&$_2gf8A=hG?)9{9o)vdHMYvlZ9O3ziP`b;ZnjGmHVhxcYw!%}%HZw'
    'SYQNY7y8X#g}16qtkcJnp-lS_F>6J~iD4tV>6>A6?3YtWE`-{7C#6jHdF<EYrkd<G%^4r`<#)v!FXx=I8e!KRbw0KE#LN-35>thQn0h1GN}y@K_h~9<Kx0Zm712l7%!c8La*'
    'do7+|h^Xfq%qlv#qOuRNTMb>x(ocUQTM0G}=J&pi5ez8)i3y(bjxiGLjLr*&l*VA~E&j5Q;fGG_MPT86guwKoP&Qkf>)?ct*>yMO>vc#_ioB?ozN>R*5_U}f}hVt5%JvCIWL'
    '=`{!&Wh0&21vIUVLwgK5heNoxRcZ6;r4qqAEgLV9(Ak*KXo*T3cL=jh#;dhQ2A_ZvnoAeLtEDTntt_{P1*N(;XCsIHF>O*bP%^4&~GnOeqi=tI5o<fA1~};cusyxo{2-cfF5'
    'JfF+4!VWenQr{5$(z1MhsXi^2O<4R}$@VkHo=J~~H5d<ZYP;kq;2BdMohnWpAzCp4~8^{SqZbVsqLC$AA%p!_Hk2A$Ng)0svB;=20YTDlOYl^Qz5?p^tJ#EV)yeO~v}^7vGw'
    'p9~j{=2gp&Ovk~hEtzol&7yt4#-WwPQl9K{@Luk{V_}4r_re1dOesO6Bx%}yHP>IY8AAnEY`=qyhD?OHg1KS_&9vb&x*yvsI3CyTEexXvWpz1{W@rsXV}`^oL^%am$TGeLCD'
    '?VJa)u$KkGV7(Ogp$m>7AZMJP1?PQBVp3)<zI3S)LA{r9VJ!Ay={PO1r5g4X}+ThZEgve%2Atk`4s%KnNW~wu(E?$mwv9_rv;WM?{_$xS&!1_u>>)C-D8)QKnN!w-Y!>dU)2'
    'Tqdf@6h<$#|>T?SbN-XK#F>)zG2+?S?EAQ@1e?BM02;Q7t#@g6-R4Pv?-2n)x1PK&wxM==;8T23P^!wtJ=_$eyC6U^RcMP%EhD|j4vY3O?^jhA~E^V&uGNDMhAjnhmg6tpqh'
    'N?y>*MV@y#XfU_LpyO(e!{~1%W#!-r6yg-ct2sxX$V)^!3MHfkZApXi~b*Kx6b4^OF&j;p!C`jn|KsxhGMgzzp?Z>%59vl`?%jt)aKim-(syl#&KTmbZvI_+1fjq?ydSCLnm'
    'L&G(;NWXEzhIpPb;+pUA37uKYviX02a*;KM*hE*N+PzL^V-a2Io~0h}aH(MmC(Sx}Hg(Tzqs_xkEb>ci<g`GtXUiqvfO=`eZqPes%DeK4iYU9byc<Y8g2oe_u>Dlf?eRr12d'
    ')U;gspWU6WOxkQX*3|GE2jV>$ciLcvEyM!)7qKf?EbSKQs!B7bxEke=NaOe+tUZ<w<Sqf89dF}R{jBOMYP?9)j$oMu9Nrs1bBCim<^N+Fw52m=?9KmOI>ETP<aA!*>coTU8b'
    'bJG_Tk5VpIa5=%R5SA<-9n8mp&L7g)L~41~+CG<T>ZzeA$UY<GNTsB)FXyg^IOL@i1i^4b3tMMe6Zo^hu69P1>ZS1GY-lH`S!o+2p_ljb0-{B@c%uw)1A|L=RKT%z6imAf!{'
    'QA+-cj8y!JjS`krnKq9_^qO{$Pn4+$~kX$|&5Qtd27V-n|XpW_z0<gU@hHgq9uACap8Hx%TBRAZ?#G#QrSYQvfYVFF3CJJwwW_s5PHFkv26#Dkvc)^-LOc*g^sUY`{OrXV1-'
    'eASRbmP)7WHW5Of@2vv|HR}~Q*FcrD!%q*88|UtDbLo}h0L+6dijGZO-ylhwIZ*Ra$h?uzj+9W;IYJuMTF+^36qpOopG3>6C6%Yj?yWi3O7X@SJ<x4n30nF?`3T7vE^bWI_`'
    'B`8y_$cyXnuXasw)(+t`259;D9ePRdyj=FGAyBAC|TnNp&0tkBDI;!zYa8bY`!rw;J-`q-jw@*qTWZ$nmarsf_wzV!8-^v8Nxh78t7=oq=FHKWO(LaXxv@nb{}+Ksm@q%#)W'
    'p02^!hUnk^Grq^GR&0}L=(!5w{|Ny(je`vTz(KFig>m3=r&Fdcwi8#Cz5FKY>iu3scO)F~B3BnU%m;e_jxcuQRi}d4&Eu>f-gJbLUx}hV49BvpA^MIj-Y_Y@a4Bz#uQ2thGz'
    'kIQ7RPRsx&f-ydIaUdV(AeU^9Z`Znsha-CIerN8Ybe02fIt8rdHjv`BVJrkf@gD8Ti}V(9-ito-14a0h~7?4m>SpDAP$48{m0C$0z@NW4LEV%KxQkpK|wML-GAi&_%C>VbS1'
    '|E?%&R9bDqj#e3BA!j&^yV#Ie+8Q5%6LcrmChJp;fu$@scnZOs6EF=uaTc#w8;U@CSMB`IbQpp%ca^b2{%uRH$s^3WAcpmpa3wMo`mG_jAtjO|&AAS&~jNsLC1CtUnEX9Bi;'
    'swQP{*A(akM{$~d%fTuCx37<BmF;wve?N8>`xshCG|o044F>qjq$l7gWN~j?78a>F$P<=&UUs`CEzj6ct+VS*uE8-s3e<g58~Z8-hrLQk5un1#1Ar&ZcF>CneyQ8x@j@3FH)'
    'a+*ZSn90Hv=St>$xN^HOxbnDqu|7b7{O51l>xJ)3rGLkTgYC`?vJ#<RwVlYYt;2<ugiB&yT#;wtpS80r;Q^8i6;WGxVTF3O)uQVO3k?=8;-`jEvRLs?J0RBH)L@`GS3aR$yO'
    'c!Qtt_^HT0#WuDVK1nK~5;r$d>J9Mb`nbN(sBe0*rnB7>^tCS<S+-?+JF8SB{kQRcT&Adk%S1SJ$k7H>Ml{1yhBqUdh0cI?8Hf73G6d``jsriU(~oKujc)_?HPyf2dcn{wd&'
    'H0OSvIc5K|;BSvXUnH%pbcMkupB_pY}i0gvmRXkv^!Mn=F*EOmS{GA@(Q1Pi=&PRHMi5rn+F6Q(KfMPZzjm8eVh+U#)7o+?T}pboMzhKXH`<<uVze-p&j~W6lbkXaw&Ac2C3'
    '5clhBiN4ib4=%x%Pel_B#gXu-q1L|IU1q0_|+F*8;2+GNjc;L&$Dar^sMw6QtaJ+hoA*An(rV4CJFSa)+u6w&1SAvETWGGpq|LeG2qd7kimg6H}?a2{5%TALAqeu)9T$F0`U'
    'm(O^oo(ojbr8PCAGJ`sdR^_`08yHoa5ALag8Nwuwu~SjCB%-H;SD_@IQm8$DD?p*WAO5PR%}!f`^@0g3Lo<7z2IhcNhzppOTv<Yx)iuodg0-D!>me4<zi<-+E<JTi}>Kj$-2'
    '}F6-Lm7=|niXt8Zo1_mK?tr-0r*wtL>;-=RG^smL7dsAS`><1!bM!;xzd^?wf9UxIMX!peA5E$?PS_9JBU)n<)$&&%!#NnZ*k4?WM;3tM&DSHu}c5aJfMa=@YcV;u+>7^x!e'
    'mwiGkct#nB>Z;Kby6ABIZsq4Omq%fMG(kUC?4C<<fjI)tE*fG05KFx(kN<rm#o|$Pe0@I<!N!;pg|ipw0Z$;!J@G!yh-owqxCow@I(jw-Ogr*L=wvnX>3DHnxe1lG2jDH(hE'
    'VT;ofuy!NT<P9Vz@$zHlF~|17a?gCMpy}Auu=A1}&W~nAl3BMRxjxwRTZRp(~PiS;^wq#is^*Y)zq;qBn)*hCPIjH!(0I@lMUB7y(s|n?g;?74tlhLFrnjnIM1Y2+%u1cq-8'
    '@Q?qDX!%^z|Nz6BMszX6>oMN`$FV)Stz6yR(VlrA_%J+O0h^|Vz5ai(Yhcut%68K^^@5~n>*1}Yvj4sS{49H93WP>!E$8#a5^Kf9TxoRb#9iNf1Pi&|XLmT>q-V@tBk9BaA*'
    '<yzbSTd*YKrM-%;$19Igm_F*cb~_Y44jR~hrTM3B@rDyNVn^VD_;Mk!dNm#bUi{4G^)~8YriT@C(DeUx?Orw7i9n|i0;i4phWvSx86h_OB#V){$*pVG-%`<lIlPrCG-Y|5*4'
    '%jia-fEXv7)_$E0zyML2n#>~uKKyD3HO*t1`;?%siCpm|PB>I8*10;tsW!+RxFvp&O0UOp+oSKuVF1c2CotLMw_`Bx3>d}vrn#7S)*JGN84^dYKk8`8EljKeU|H?UKR#s@ei'
    'DgUCyOtw46%0?J9{nWFID9KgFtk@nFS}+M)xe#D2DGw6f{VUfvHA+a9W;GyF5|i3>6V*@cabi0pDbzf%)<=14AanH46Jk9Z)mpuCm0jOW3_JtN3<EuAHd$`9+oLE;;pI;5j!'
    'Mt`V4MbYdDceW#3noXuNI{M>P3K3WD%G@oT`D#e^4PX{FkGJNKL<$#|!4fv(k(gwB#jZNahh5UNK06eV~j=wo}0>wig$m^HGI}%l+ku<MD=O0H$XTohVZawUqmxY1cOa$HIo'
    '*TW`im#j$#(!5y6qLuM8ycH(DB$Qb~6)3h&uP)=j!bb&UQ`sCovPIb>E(4*H0D)WeRb8Z(%JD}3Jm%sh=O~lj$3uxVb{7d*W?q6cjuYwvYRd>@4Gi*7#htD7c)u-If-`Iv%B'
    'KniNoH4-6w<G0?zAmSN-@;;{JpB#*ap8r-L@bKn8{&gx9gyxDz%O1=60_LDDq2>J)>;Q(Q&W*n>Hy&cPt0OuFvtVrqd6nN8H+GU2m%MgOmw#&@sSbXlDbQ>sp(uM!scO2%R+'
    '&Q1%^6P(CjwFiIl8W;!hX1G)#}Nu_UE-j9H2?asGsY+EwVGMtjbjD}^!?a!sd}xj1uRZ&Px!Nj01vT!my77Ky<D<AiG7fL+}%Eng0Ie(0GDtnNcfcBG>5CuqRW291K&|M)fz'
    'AEx7@<=)Xt2FoK$8)MbpEn5CIX!uK9go>Qn!mWW~lU6kucHQ)uNfskDc6DwfhEiq2susF~OY^ci*U4@>>$9yUUUo(zU2IA7UPY3F!eenRs~TacdLHyJt6ZJfHC0Iglr-VW!$'
    'r&k=pA4Y!tK&TT!Vak*rSzI<cdf>2a@IS^nfSN=VFi(8q@TJ6m?K`b_p}0(})r1!z6w8rpBy}oE`*CfGZ7UWU^Kip$4^u9DHZ&0HJlPB^OH8sU0&&tN4OiRoR?IqqZDv#B#8'
    'LQm^?b!?XJ=!o$hJhodrbd>hnd)&q`nii{ijS9Z^%`|=NEnbQ@HE;nCN=n<}8q0Au#q!zlH>*F%9l-Ietz*?rDa#sQA9t2)8pS0Viy0LSLp7s-}>?e77j3T2vQ=9$TfNe$4N'
    'KN4sx!w3YSQ?m`*3hE1*?+RtS_}#TsSOPn?_>8p-$b4S?{4>6R^RvJu)jO0n~}qKVtp^eR-lbBp~MKk@`^w`MGoDFuRz8YW>0{ukSCaNmFn)OAmtPn5@qqTj18prFJ5b-p<r'
    'fxwvq?U`WCkud2L8k7qcOs*upMlq9`3Org^Q}PpX74?;l%G_}^>B?-5Ly=n-#N8EeC&#tKOUG2Z+CNOo&YHgzN}iD}b0B-2+zSkjpjk9Qnb3YOca3@(iY-tG#}BDoit{#`G4'
    'N7aw!NBu$i*REkuUOM9?!z`si<`4t4c1*3<B9p+Bl@aIqUz3X676DIXnZ_r3S^teLj@k9-<Ld0PYhvi83<A9*BMhA}TYkt<tgkJ%3#g$QDP`wRp5r(HAvD$*5ogIY4&P9;jW'
    '+dhC^jxWx^E4~i7#UNLEZ|0&d>bUYh-bP*flqvRdBoN^aR_eMCg|Wo{uag$DuQdO+utZDbx!65z;<L-D8j4`~2bJW-g?QX?S7W+z{n&-v~6RB}e~n`aN#X9Ja=3+oHLHJAK*'
    '*ZgQpk-VZS&KIl~Vw0GwPstC+17&(-?`6VK+zs&ODHT3_p08W577FuXQJ3u|QF>`(r=Q7mgeL^$uTpMujCNymEdG0<$n0iJjo9gzA#cRc96aU4LY9kd@<6U2V;*qWiX^8>Pq'
    '7O%;M-;lT%n33uC~?*+DGBapRS-SlJZ>?N=PtwEAnJwQws3=RYd$Wm26GzYBX&ZN!Bag}T@#=@H0&746|;-~3=aEI7XGcgHhg}PCzYv@Aq8Yu4SBf0(>~x%OmYkJ;TBL2ark'
    '<RM^g7*I^)URJqgYcMk-aY!r9<aoxdW={K$2NO8+im=mN{LD0+Yi=REhfnrKjp=Y3~SwXq8BP0AaYccIf$@prP@n%J0_fTbqpQbBVm{xCCdF^*E)UNOQ}-Y1c=9h9!WA#4wV'
    'JTYXJ3?gRdt2qXtAct*qFkk1r@SiM?`1sORKnt#CqQvJFuX^!auElR8D{5kZiAA)ig8(Pw*!+r!z}pRxqMx=w5BrN)4on=$U)WKzGXPC69v3;?Nk6_u&Hhdl^<#wG&H#u*im'
    '^C=#U%^eZV#l(e{x~^$O}P|(*B$8$ee{q9+}x!Ahe;-5)KDhSIE;Fjs<A|$FpF<=3(<`H>A&0EJ|QFCnu?#xT$loW~|hLPK}Oe==R+5&o_6nGmS{t_VhnDOk1A2V=z`O?qpU'
    '<Y>4!l6m0=3S_H&}E+|hyW=^H~R8Niv_Qrmx!&5#S7z|scmvyL^00000?VSZgN;AhM00GHZ!RrD53(KLTvBYQl0ssI200dcD'
)
DATA['g.records'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;2^*o8(jbx4=i*vP-M|!Zgq4zC(Jt;WQevX-tkEakGaa3ia&x(_a8?k4k%MuP*Kv~E={jez)~EWYjo(TCq-bOtN?#Nsb1tR_FDVT9b'
    '$cAqcYl?K7qV}izIYrL&IF>iwiEr;bIvfjCACbQx^}Lb*Pu(DNXzZ*F$c_`}bUw2uXH2c9x%aY#rD5wl`}oSvin(=puysMkJ#zf0cc|6OnqJiO4O4rb;*Ia#5}tsKW`h77he'
    'N-X6XBz&wuj@EbJI0)Be$X2yIvW_fr`s{9RMQ!>FH&vcyyD9i{)MlpzU&hRsKz&gpG)K7F?O5h5H;mxg`IpAkuV2JAL2%CCbg_i<XQH*nF{0PJ|eC!YryXyE+7{D8%hrRH#M'
    'f0Ab(WXCJ7}>Tl(Zj)9$O6xaGh0;G$_BYkVjL`4bNJXLS1(WHbr$yCc+>{$&<I7-9?g}skLP`;p;)9^f%Bs?*MkNIj|w|uNNRiW;6Uym=@;36@zX#}df+l(k|W)0v20xU`Ut'
    'joS0-npx3_}?=Y~Oat2>>$mB_v;A5n4s;KfyHj*#nP?+OX8-b;I|=a`Yia8ycF_V49lS3NNf&nrptds{}Eg25DJoHAlrD8`QrV^6mC*3(&<<@7p!SwlJpDk&Bc>sSB@EFY|F'
    'ICp2oJ9HEpD{hlKD)bprD}Vt!+kD_uJObQc$;cqv(mtHS%W1Obnk0w4K`|=hNIM62;zJp%k@&EC2_w!_)ReVHc;;!ZhmlM5q!M9jA@#|cV<LwS(u^04#0po#-VpaG>xZ11{4'
    'zQl3lIS>T|rq2ht9Te^PhUurtg?uOk@w^PTUClyo7Ao;B7qcRP``o!bA7Uu#o8=jm^2cr>`a+@}9dYxoqaLmLol(WYg)ekDnsGFdW*L206GUD!tn-I!7B44-UuS6kF7v$sE4'
    'CbkC}S;+No=4TJU`NtTGIX=LTtCteTfUe#l@Qa#;i?mxVu0tPYqz(z>~sBxe_U^eSXV+t#Sw7oUWEdDRQkxBBo2aI0-U}{kv9+(Eqp0E_O?kbUv*ff|-XUUbtTaKWX&m1WP>'
    'H0`1su!@@yl8C|pj-^V?lWP}8nkX!Ux96<B}shHhaI6<T9);vRS!qH{)jql{oZR%bP}I2>bomX+&Pg;%!x@JAOZ>os+O2VY|v+dv#gE_Z<zO-+~1Z@VI5)QTC&a#YulNXYfU'
    'vE$JA(lOH2z8FeX?!3w}+$i7~WD)V)js|AZj;-tLp+UN%n27yb>`@lkpZbY&+MWj%k3E@VRwl?K>f{5+idECGpq-&wK<Iq=3JLA3=uu!PKVG8E8-h{C9EMK*(r=x{xG;&8^z'
    'R57QQpCwp}hXvHAxDJu(V))dFopab;)Fy2F5zakF^0Un08@lqlP9c8BgoOCdzE>8RmE0vq9x1JRi6=C0!8tV-7zFkF+Wk$@0te7t{K)GJ*pG3K=r}PdX|29gFvY7!JienfJt'
    '`YrmU2JHH3x1J%|sX9GopG}nJVE~vd6m|Qiw(Thd1NC7)AVukHmHaye0jEjhqB`^8Ue(hmvy#rUw;^fIYdM?sG%tpLHj_3Wnf!CCH3!cqZ6$xlt(W6k-sE>a4?S8xD|SP5s9'
    'l6!@@3;ZUs6KQ3Qo*n1+t?{5A}nC{meYX3NK&XI;k$TBebH$+PO$b(P9J4`()dTn8<DCiq3m3YV4Z&Vnf?^}QlvrXeS>K{K9zhz!2p<wDkbpH;?Bbfk7KR@;$VRBv2n$!d4b'
    '_y2a4>|$Z3*;Ta=PeY{s!*aR*S^c4M<q!ywr~hk%iEc<`o_*FR^A#*uJd%7bl&(!vwMz8QKJICgJi%V^gI4AVzPfd6-R{?O2=<u)9uX=Rh6k0u0Evr-l}mvtU;q(%++L?taV'
    't4194Di9n60CkaC@X((N*7D|;nn2m<DeWA!|&lwTl7ULs@~8?@svrG&0Zjor76X=_%}y`}j|tZ5oArw7MruUG=^MYU{C%Y*Ux@;P61!gZX$C44=}^?`x@kZr9I$MtR5B~xJc'
    '3YB*~0i4TkKClpBs!kjp(G^LH&7aAdlBb~&l?(z7>PMEj6<PNU_VBJ2nJ@a%*&}^9{OIu3QLdA5-edbZhI4221!AQT@Ob*+U9gx3J|$PL0o0PpuPC2mnRLc@@b(8ABzR0a2I'
    'D|E5GdkL1lpzOnLCArV~%QiwI+PFNPh!0G|Y4J`YI%;CphOSpgSuUw#DWoem7YEL(mXgw$^U#v<@{6ZjB5h5Z^F9ZO`OtMf|JY;*G#aW3_hGevpr#w*+W-ZccU2EW8=ClJ;;'
    ')n0G3hJ!5=X%k~;w|HOL{GIhEp-r19<Aa@_vrC|apxf4kHq76P>vL7Jr;)ndtnc&XDyQ76UW$LLBXmaOq){W$xtJD=ntUnD04r$ly?eU461_>^Qr#$B3uaoI}QQ4SSngUOC!'
    'WBl|yit|CaG37jDp&P?WZ3we3$(zqSf0d|%o01KuU9UMPv(uL82N~8%Fgkqa)f&sp+3`GEsn***oGn38N-*$b&%gDQ9KXFE`p75BNwTNmYGH2U{)i6IR3{D%YorTsERiM8~*'
    '_jHs~+K?}DETy<J>4YMok?11kK>2i?wvWXCBy(t5pkVFvErr^E1ZKd6DOb!<Y@;XV}%Jvb4^<$?f9;2*9YDDQ#CJj-Sc1xYA`&s@@&7SE1n>sUR_X4aLdZhx8-A`g?A3TT#o'
    '=**AfvMN3nb7~-ro**&cyl)&OlHT5I^@NRx9g#JP+lL|MOr!(aRBT%nvVStctmIi=aVI7sUkpo8UmvT46bHxZsWSOqH2f*tz@?9OG?n9dxq<8LxzyT-5CF)c3!B<~9d*zx$r'
    'r}S|HGSBI^@Xr3Cw|9Cn#%>T}z)z4oibzg*(27*!;<-y#!%27w)4gkxWJ6)*z^tlxA6s78c+Rvgtc=fQNO%h2W$|G332ErT;loXlXlr<G@fKd%KDcpVmr+aVH5dt3TyYYFRT'
    'vwnB<ZfWUgQ^0qk?SHM%<6wqqoMaEX8<ZXUvd`<x6QaijIuR4pjn3!0uJ;`s#`4hIi-&LW)0+B_;EE1eTcr0i)y8M9?MGPf<T`t(c&zFaz+l0nQLGU6;0n{>bBUKUIp<W*7@'
    'j5G>Ix(V0rprEo4Hqse?9gFO4fahwFyOeE23tHzGKp5+h+dgl6J)LLgt0P0yQNP487)M4A3A)3PT%V5fNR~kOPROA>g8k*n+)hD0(oqGjtXsbEm0|G*PL|0#~7M|NbfT(A4e'
    '{^j;>NS>}ze24->qqwvuKLKfnhehzYkjWWrqdAsqu4KpLgRU&_V#4KPKqsXW6d$6hcB%~L$ZcZ0D(sokIn0Z=!h;#O?`vk&%J`S7P_b#@Z-Ezrsus4&z~!0RzvFbg!L($(pU'
    '#WZ<~_#Mcq2kbhQx-bMbz}S6B{j;DsDTvvhi+YK8(Gsz`wTDer_7*HY=Soob(x&@r@EFBfTx4mOq`{*!#e~xt!sGi>{KtS}M+$-O%chVaSdS<&&FEydwR)i9mnji=xJKcg$Z'
    'oN|XP>OhKJxgCGD+3RPAR78tGRTrEWm948UFeXb;qyRAbCC}uTRW)q+66(GEmWk(Cb`5ww+DP_kptbTFUbV8bk|M^k><>u(^1%DC9%$f)WgtCA>!lZ80ca`0;K6Q5ZvBi|-S'
    '7-*NtCJF_Wh>%;2m+?9PWmbb|WDR@*<K3Aut*O>71X)af^kUs@6N!?2my?9An``3D-_X0O8nPXGOIZ?xg0o~0ap3(6tgL9u&|MD*;f;c&6N1QQY^Os<mSEU+xZT|uus0pn>>'
    'Szt2w6G-TYA05}C>Zx04?PpFo_Q)Dj_b(w0TeSX1CUYC(AcK_aps*9kG#WCb&Ov+MXX}f%w=u>;RtnY#Q!EJVhv8a@(AgE1hm5)q9a2tlmyl7G;(L*kqSdcN^GQ3l^VlI1|r'
    'QI3Xsu;`(Yu@{feBC6HO%;if9JB?DrS|sOy!i1=6pi$|1rp5!z(~$q7{V(GUam<L*%}>FAo8?j>-Mz-F{RASo+Gma)%8E|P)M=GV#Lgja?Q<*FMpEfV7d?oHCyzo3bP6k-S@'
    '|1omFfR2VD=x%UD!7lLB*)!X`XqDytvrG`2vSAJ$L~bo-y~NOtN+IcdR*nVu+@!4q8Ez8!lE5LFpr@L^6{oalQW5;enBuI&LfTQL-1Mx0y<dLR=MQrsiS$f1Ns1sKrG&ZwPu'
    '$eoJH5I#7uGQwGn5nJ<wp#Is+YHdY_eLUeT&{y1+J`E-E+N%cV4yoa3!9MFDaKYtZ*zHx&J1wixU9snMIR8*}d1mU(?*a@>%S}GVI3lkX5Mqu{dfbxHE}*C_K-ScLy9}P~9R'
    'qn>990;R_-5jHiBqqd$fV1j|rG&#!+5jwC;lM0PWtM>Q$h8P5?KIdV42V~kVCIZKc!ceuS24VsBXD|ow?+Z1aR%Ubp2i}^~TjvH&Q`ZfO}D*z%3UE^MN3wn$z8k2Ck1|Mh5X'
    '!pj_#!2Hmuv?crVgH(ppoyH2zcc$^NtuxFu-4Sxx$3lk9~<UR3_>u}2pJ?P-2-9y{RIIjA7i^JRHS0FuLPD|+#c+Zp%)d81~FpRluoyWZshQq0VSZ$uMeP+T_qfIPbo0&wMF'
    'b+@VH&z+@1c3oPO6PGC`_k3$I)fD&h7T+F8v14E6NE1>iy`CE{Mu_RKxyM&Dk%{AOf3AYKc5RGHsR%mbgM)`H_fU64;K&t2;lO}+jLmbnl6A~q8cH&K(QmslTAyb~5*$wr&@'
    'q#HY7>TsuqMUhsq|Bet1o0w%8q6^kae*${<)Pm9nP6K}<6x(07!aLtnee=;Aci0V#B9&XBEeXe<xH!K>mr-xmmCn~t(D4`4-gOxbbiropf?cb0=c8nS4UfIq@avrd)aY|G)9'
    '#b1id>mzuSdNCvcxhh&}Bi@ijcCAJSj50sr|zYOaN@~Rq{p-x)=T$S3~ePa`eX9F`MKh`fVju+5&HS9CJK0S*xT<C_b9P3Ea}+i8$oadpkJ{(lUNV{(fdSPEc%CB~HMNkIpw'
    'Q!Skw_GT+e3R!FgI5%gl0$7V(O9#N11==#^OJ6$g{$DT|RO+Hx^Wt9{Zckj9(^7G-cD>d<@5#(5X-?bFXtuGoW<OS1tpSbq#b8g^_HmxzJU{Q&xb4kxS?wbo)!n83jXJ*0#r'
    '3ExZJ;IB?z?6J4&f5rOt%dccgkf5K&=$bZx)vs_n_H9hz6K0nM+SCaQY4b8qSS|uEUGZpk43@Ejhb`ax=keJw6Y(NEp&qT#3Y)9vO$P;z0E^J7r}SjLw(%8uT)?i;gd}pnx6'
    '`laWv3~2ugUgH?e;5iscp~j8GD!djbaz0N$pfg5|ynn$9-UvRQ@X`CEnlPVnVbXIn@Rj+jiYCQ)o}58`rUMp^pq3C^GCLxDBLAfO_P^h#@6C0U@?8Q1@Egh+ES;<+|Ksa+({'
    'tPqQmI5abS)nm)=kV-d)t<rS$J5g<D77R4Gw|VoKkn3Szj2LyI^5HDe>JE!ynxw5L&K?IFT)PGv&;ieDBI&2nWafjOWJ8@xG0%lTC20IS+<#_sNnrNQ7O<MFpe;m2a#<%~8s'
    'REm0@OTfUR}LuO0VxzvhmHJ=`57<pUIbxet;AI&{J+=gK89udVP4=MBGHqgN`85X1H5?KtX#!=%V1x#v_crw-M0<-C`@$c(!LR8-{u(q<8iBy5;Z|HUH*cc$!%O8P||;usYG'
    '4j(UvF`17KRaG&OFd%x?W81G|p)BMJcHQ`wok*D~>m4e7BGr#^WdO=vk;8Y)Wzd`(I0|#O=jnZShR6&nL_E3u_*5=J8zI&G3T8AjDhyBQ3*E;LlRsCsY)teA8S<)dk2tkJeT'
    'NEi<U79OtrzBEe$`11;yO$I2(gTri++xpFuk8dy#x7pa3OACS%GIRWr>ATF{f-BdHd7}1l)ZVs@!*4J1?dBo0fHdbLi9=uD{S-f+3efBEhl2Qw6CJNAa0_On{GXvZ#Ouko6a'
    'yOm^iqZGUl7;7?<v}^=}huFE2bLdvv*_MSBTy4Dys6@a3TW$7@#5whmjOfbeJ0ro!{+CL!GRKYQx41D2@mTjFs9GyQ^`)T=e>T%nCj6BYf)&4uUd&GjZyQn0v?Z<Di1i<4xe'
    'f;_4E&py3F*7DX1@_o6^Hniru`7-Fbn8G}F1LP$~1MBk08B+tw{&{ltGp4cceu*mIfcj%ooI?Xj4SiR;@nbivL?}|HI^0z^nZ0On{rLFnhuet9vA=l9SM(^pc?p_lI&_9S-p'
    'Kh*OgQZ;r2#5vGjeA7Vo{p|@|CVJ`qT3nPaOkYFshvlMC9j&y1btPRgwVx$cv1b>T?7TQYKG-ec<3ji56dIWI~1F<^J935k@U<##LoKj?bEW@_=_g(RVFvvZJUAi?Q%gDHgK'
    'fy=*t(4cICBdPT7G1`t@Qova7siD?<Yk5s8qK85sc<+e=NC;}t(<5RPLH(j#$14GxK4R}7CdrhFV?2RAW9c#03c(6HC-n^0uH#K{WTQJodd_!-$VCN8SkQKV_ohtwzj(*JbF'
    'q$0S6)On!OLAcN2MvEPMz|cGW4X~|*&N(ciCGb~-<oqns>2@0*KDN7h!48RbgLT0uK<HuzXE!+yVKD_1{rb1FCNJ;wMCzC#rsDsktxk>7?~+}Tz}d3*E;;7Dsg0vhyME`(E;'
    '?9K6}*t0iTohO_aT(_Ae?QY;lHOrC?5`tVw%*^qVny`R#$Qi0?^kPM~X|#|=HtY(@OudVu0xKXa77DzNz}dyJ4|3Sz2+4`-iJaYAG;E-GmYe7)QOP!={$5T^Zu@i{EiD3uJ;'
    'Ex%j&UIKC)xXZi0%IuYe)#9+3TE6a&qdT~QRT#8cLoNEk<ogATtK@)PC@nx6PhwoC$FlKQJjPJWb$$HQo3H44ORT$fgJETJ9vqwFx(K%Fm$!m8J{pc`1K{5Z-uLq3liiC-QL'
    'tih+0x@!`U$hHLOG`i)Z4G&807P)JKaI8F*OdfKBoGo&sd=g46>+q#xVhtyVD*9Fc8ya0rqxr%uPEXw2E_m3)Hj0u%keKfGBMV2tSie0@obx5J|}=uB0c#(NO>vUus5R;V`h'
    'KRiS_R%}h0ktvV%qm%i2oeISUGdTGWk@|oaH3x4=Yhh^ajc^G>!sSYhB^-AWb$c6;*m09U`gcI@aK>_hcUcQ30z*)I&_J=X#lZ4Y7T`U3=MA@8lM@aU&xD$?+96b*RHDwkK)'
    '7mfPqdC@hlLO5KA1TeYKn%a63Vgs4m<l}b*EB@;calDLXV|qHoFzzs4%sL)JI>IPK}cx&8}IV&rRq;eYArMh^)&HpIqa!rvvtd;w-@tKWvc=a!&tC{rZDY}ig)Iy_pO9XHG$'
    'F9op(VRN>{m>SQ+q2%8m?^yNDJ%FMzWm&P>8EoA9zhDOb8ZlVoT?2m}_~iD4ItP`RRz?;v4y)A!b4fv!MomxuriRwn!Y2$7>q+=ej^Mr{$5vqh;J?&^;fbs44|Of2gnVuiSI'
    '=Xy%{LQ|U)>)mM{jq5&hMsl@4{vQ+Gs@$e_tA*Yz+%cy}NNi-3H{5bL9CLk{?9U*OrFW&0^F98Yy|*N(?6E}?Bg!*2XsT{7@N>^dDL{Z0I<N5bT%5K?k9b&EQ_dEs`<!PV^O'
    'BM~Uv@Z@-%m#U0#Q4bE>|55A6tU2?#$whz5m0&W1^m0r$=9YW<}vfPU>pz9Wr@nD{Y=nhWu&-xRlBZY7d5!Rpn;S>ZTsltIshW<xgjr&$>2C?z$TQ^nxYpI2fo^a6V=<D+<a'
    '6j_z|pLEv4|7K5hmz@uhV@R@~K^IIt5%_py-SEaK5$2=IWsGO;A0t0)v%9W3EQdUZ>XHr*y$mvloe^8W>74Wl0a0dj5wrVQ}FB7|544n%Uv@}P5g?}B!%t!PT@H;FdsgOUGs'
    ')`UQ8;{i^V2dya;gw|2YK^|}gjy&Y;lJ0-B`(ZgM=aVtU$ehLxf9+tw{@AB=U9eZl|DfU(bYi0m<6sC>hVYb9Do(2wD?l%zyBb6-d51nnSt;{C4dDXBAcvvbrb2+>(;Y=k;v'
    '8mq_pw!A`8J1$qIP}dLL?m>w`xW1VSIGT3+l+NHT+iP3~Z~#Eo7I*uB3Gy*tYFKLFw3FQeh3{G$R@>!EUy#<R>>?W#=dCA)ZENhcZ@yCdw86c4y!hkY^Y+p0L_se;~(a8Otf'
    't-BXax+&Ra(lJCD;-<#~p)lgar8|0)j#8J>QC1A(zi-dFu=l=GA2n|IH(h&dP#iE=r-a%K+(*G}u+TS6@@v(nnbqQ7&sW*;Ean?W7!Dh8po4>`gHD^!mz_|QsJBcv$zsiI-T'
    '<R)1GV6QpbPU`OvJ;4j?l-0z`5v~?6d;iw2lq&#I?@m7~jq1cS#CoByx68ib7PR7d&N^v{(yn%EXJlO3<sznzjL$Qi&(P-mHRh4E$9$6rRxHZBR}3e(PonxB1_@s`a94(W|_'
    '7!8|pck98c=H*BtP^!(^F?ssqh(!*kASB!)R(i!wD03gJ)BiiKfQ;dh8S>d30sGL-%28>r#i`g`5<i{rOZy0Lp`)Pmkq1Svyfh-;KQG(Ml{hXrzx(2y_o0jKdLMEMsAC;kR7'
    'xE$dI8^UT(Tz!f3rF>Z=>;c8Dd!%CMmKHyVF7UGbA-J%=d<eqhy?Iv+m)YFhV{|)kM^*Ku*zq<1Iv54c;cRXmmgD#K$|!k#B<8<FsVF2UHf5Na<shdrEz8(NY7&0bZK9Jj{z'
    'A`SZ>1L@_uh+d5K=A#c{@B&|1owcpKl&yLLgxGB;4p3hZmt<_5DtEL3Xqzdb_KP|}gQLgFA34OTDVay5SA<!TsECDQQPi37F9U%}!RAjC!V!zbJ=q?v)H<#7VehBxcJ@sp0q'
    'I(G~j9KqYy$1$%GT&%&p+!}4?w`AjbhXCUX!SzED+iu2eOfZKPt9H{+VI;p-KSAjdRM8?AMS10xt=TqiE$a;!%mG>9<osEAvngF@x~{k$XlW$dv;TxKBTII>hWZSr@Q)~J*#'
    'H0l>}3PEi-V%A00Fl)!9f53qSR7VvBYQl0ssI200dcD'
)
DATA['rays'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;3)(Kq+I|#f`9=c><N$l9uQtyO};l(u;mvugGNS<no#&pk|t~11mnOWvx`8sU|7^-i5+5~7(4HBv!olg>(o!vtLIW7AE&h<Pev5ocf'
    'jI!gvO?`6AFC4XpWF)EN-8)fc<zIWBk6K3K<VvRj~zmXzUX)@)YHovO^@;UQAS*rD`Pje(-A8{xcM5T5|Z~fSP!Ge{`~1j3`!BT!(di9F+lAp4}fTwjJWc&%)t)SI{r89%zs'
    'RSqPZ5`s_HQ*P^X@J97T3H7-a33eI^vNH4%A6rIeCl>qTNc~gHArmmwrJ)~_^g6>_B?a;D{ww)e-Tw4RY{VRSiiR8-tp?e%W451HB6mjtN5kyBOK^y_Tr8ub3hx!eGD(>6di'
    'TD=8Yj7k(3rNI+syQf?msq)wb*CdJ&gDpdGC*?tHKiHYvrN5uLoJX|=Y?$dX3TXT@=+ViKz8E~HRR{3uA+{L55MBO<+i|(UVZoUj$AguP}_)Ww{jRcGoqy&i)J3}^LDngqA*'
    'FD5$aSehQ{_U5Q*EfDr~*uNv<BD@)<@~u`jgflN!(iLrl3oOjivi2LB}gvZnJRy^zl<<wDQ@5|4yBUl4Qm4aUE`r0l@FYCh;;%y_n_e!sFH>BRzOFQ?lS75B}|l#_;|@>K(3'
    '3lCI40sDH8we=@e<B%v9y~Cr1{(Vo?l<D_pTw-oCexYQ8X6A1jl%5}&qEmKJw2blQvX>piD}Kvy`;Ii9pqO+sj`!4GKpzHOzz4Bv2l!!q^oT(bjDiNz^%92~ild^b`;VS%dD'
    'j48NgIHa)-p5;m_gfn-MSu}qhwpA7IN`60#3D*P6z9y0n{0m5gf}zW;UEFP31JR+<nr-UI@2UEMq2sM}3*~dWXZmG2!jM)A-!Qc($VbS+FEuN`JeC4!dMHUQI0)=4t6WzMac'
    'ga;9G|KJ8UPP0`*6alS@q9O>N7@yf{pKRPWvdiU>MT!Fj4|FKX{A>+PA*g5ee4icG}pr8mPSBhAxbrN7uFdzqG<dO5l;_Q^mC!+mZ2$211c(zunFH+&=SHj5iorahAsPB#38'
    '2C(G5jB*NL9dNCjK+|ltrpJy^<m>|WUKUQ{%M{#PPUr$U)aG;W`VMFo-heraG?|b0q5Me=RT%ml0~Ud_O~NfZ!96oTg+57J`N97gQex)e;r)33v@r{u!C$jZ3jfFvOh#8ug@'
    'Md8D(C?!T02}GiL+DD)fMJm3H4C;$zVV(;4($kBOP>S)>C^C^|pquz~_nRyt8l{zAwz@dU)BjJcw1d47KwJnQ4HAJ8|LO+tj{#qV@Mt7inj+8U}{GU*OqJjn}Gl`h1`W=)Ww'
    'Ye$UbvyhYHx<cP2o2$PTXW|n0=kukPa<K|qRNXp!lzwf^wRZ`4^@_E71)mrid8XSE_Cr@xKA?`oYp#_s*QYy*e2B?1vDT>NCpP(dt0Pq_6c2MbgaAJ0a2P;*v7;>@R18Xmf*'
    'bOQmI(jB!E&%fx3_z|^R~mHgWKR&907vpD6NUn-lYNp*qCmgHjc||xu1q>NJ~MLJ=?j8F4Jet@Szve)vT|<K~1p$1D#hg)O%Ykpub*QbzU-w6j_3BxE)$;B;NWI0kYPw;?+#'
    '2Dz5e{Vgp>|1?wc0*t#pPeKUJne)(g?)5j(n;)4y%WGjhkZSkyt$u0k~z$RP^h>a$!uAM1qPNXlg5Vv$Q&VpGgLc|wQCni@NQ}XK*1V1886|?WOWdPLX3{xZKC{2|+`A3y>`'
    '5@3OcR&Kcm@s<r)`6fcwsc!B(<$fNUBeS@^<5MYlAxgE!_lRnYdJS4aNA|m++|zXoP${juhba+wr2c@LNNZqtfa0{;z)~~+@;8Wqe_C@ris~5DFIFv!7Q&Qjm9^<zQw2}%mb'
    'N3`@TSK>h;e^IvM)`1I`gk1Ri|5>dh_rs{C2dTqn1WA^G(Npc|k3bwExQ_BT$DjxHWq=QB_qZqu9PT8YV)-J6*|kl{PNlC3YH{EabA1pnB^%p_;`k|fR%;ofr|3qFlaCH-Cp'
    'qfi(vthZy3dU}e30aftMQFpxD5MC>y6O;o-s%MMGd(+63`G0fe_?s!$v-GLBn!&E-S)oF<nGP!Hz});5eb6NMh5V-t9ZF3hQsBh4{gXf6+uKoV$)`_o{+G4F?j*Yg6UgNZ5q'
    ')@s|2-1DLz!a~Bv%S*AoqzKYy^gQ%NGu42@XvSKN5@2um#O=%eVjl>ks^CPP|^y00F=ag;D?j53-V<vBYQl0ssI200dcD'
)
DATA['seven'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;j`$Fx?KQ0h=Ln25cnssV!B2mXMq;3+)+{v%aB16K=77XlG-5De112dnGchw9WjCqkT#oHBi!{Xcbq#umd>j)R+vaBk1I3GWWio=X='
    'FW0o!X>_d#7S#gqR2v62i=xJ4D6*Q6aGJV(34cK<oCGa3-q)l(;AO4KCvxz0Tfqs^S(7sfvBt^}vlRHC^tQpr&L_kF@SWLx`Ge&{$;`q0M91gn*-4q>>htFQFepZ5-Hbk5)d'
    ')d+!-zq?^+8^P5x&qrUEc5O-&IJ*_DB6O@|u{Gx_Kmp0``XGbQBu0BOdCR?A===;Rv{fSmT%5n&LJx?+}454Hp+rkv=l345vYvWcyGBIb*9jC!c<{5*$OMInoxFbmE=D%~(q'
    'C3CZ$X-FHBB88&@|VzQe2#i*51Ys>AUdWcceuE}wJ3w){<XR5xC92mJ-nr=Yvu9#Vbj`49)cNT7VMr3yG_?+`UD{lR|qP!6|BSEhQsIqUlui^SF*{8dYqT*Z>`7M5LdffNnm'
    '&~)~?5cUgK6I)4@MMqem)f8xfBYvRwuQ_BHM!6d0QUFwKhvXWvVwsuFF4zvA{DE`)oMli;SA2tmS?-ux7387P*@Wjz+;6)~Lw56c)^4`@C<98>-QzpKg%a)nUe$<XCu&Nmev'
    'GJ&usls>s#W)baKe}QIYMDl<qcaqlS+GP(eu4!C{2o8Pm(Y@z!udwo9%!^fK-jJdv6ckI|?_FN6YzzWt)~iyCF}D803L2|A|76?i+)Vr5=Xi#;%Anh=^V^W*m4dWMAjgmn;R'
    '6>>%6JDxoV%RJ#_9vL%=H@fAdDt&V|?ffT&A}R^{j{ui8FPXTJlQ*jKtJn?>}G!02&*eotzjQ+s5T2NQ86YdfCNho+!tzM^U>;a}(0+NR2Q=o-A=ajT8Jv?*a02Vg^~M6RyE'
    '(?vnq{1}HP4m36RE;YSILU=j_T2gR0GR(|xM1bv&z=0UGO_!4`I-op<J89tF%|ESWmWv8A<+?7P7yl4pYD%037QD&5_6rM4lIVA{pA9}6|+p@BoNyY(dqLA`+8X}gk=9Jq@V'
    '&0xB(+V;QE!&Ui$6MUWty#rG<8sxE6VA=Qk}uG+gz0+{{dt{GEwm|*@|Fun!^!ltywzoU!}*r0b<TOA@9M;fP8bpw16U^8verfKIX$!Oev#++v|C;OKqTn#U(k8b&1=)QHOF'
    '_5%SkYE@b(Rm3_Xmua>|UOw;FCH{aUEL685{%ueeBszO_Aim}x@Rr>IKj=CLx^>z+ru<7!;%5>QsmQr4h-p^3B#e0sH(QWMn_2?nlpXmHJBq3mx1x5w-XP=&%d)8Gm;B~SGJ'
    'oKC7KkQhH9K<Q@tHuT)=tm!VhVD$<yybBIiL-e}tR8k*#*a=uP4N@stWsrYKHPYK_13mg&q$ouwd^6^(A?R*L+3lolB?Mpk9X&Wxa|*9seMhB37qyUx0#jm=4DVkit#5Eu;m'
    'O~Z$;{I~45&*K)gYM+NgV9KWQa+O{JB?kTGixv6vS;XoVN8r>$MUzSwY20X*wqk5XHgm*W4{7{|lp-7p6Ar<Xcvaq`L2AU>==yQ2N|KN{tY$tbOASD$>?(wwMqM?E|n2dG{G'
    'C;UYvB3Kj;%9q015*Lv)FEFSSC7=>v}GK~yUu<{xGMo|@+8+acJ9}AzaRu-j(;g|t<!q~-I3SzV}vCtTd#PPUDKbGVoP|jV^Gt7puUU3lt)rUm?O1*GkRUIEx#+A8?A0g`d9'
    'C3Nf70JT{7;#<=a)?Yoi?yK?xh!<fW?D?29K}k>H995!w=%s>K>bu;{#d_)g~LmhLDf2^Q0<>Z+RZTCk+a_1ozcGj1B-WkE6Ng%qe;GoDq$QnRnR5cFjn=H5-9Xt_-ZuzJL$'
    'w|fFtS>HNUA{n(;nUa3MxUJpJR-=K^Z$OC7Q3@W#yCE|4&u>CavT6o}`}pHujeYUg0nz~Zd35%+^>V5Me!WJA?jU}{$p2&9y#_5S>BfZFzkpeD5P>!sY0z7+5rMkqQQ7`H_&'
    'H%k=+IJ?zSDC~xi1~D4x71c4Q<L-jB$l8o?dbk*xE6>ip%u8o5XpilnY0Az&@SBqa_<va#Z(XT}Zz~5RWAd(iUj9+77ccYzdr$7?M*$awBacFwrdhu*hR9MUBgs&4-6_)aod'
    'Xj4rPYt)PF$U8uY|zlioU8PI<J;s$SOtCB#v1=h;{{%<`3+~b|<ox3|gtCu}CdjDhcgJbPU91ds(@q9O=wX7ciqq9WtFaFekX+uH4k$2b$Ev!!ITU*KQm_@v`4twbxmAB9&='
    '*t0&lIExAqll*)&%RttRVS|HaskQKL?wk%()%DjG>B!A;QO^A008VtQ$-|-qS3_e?W(5Qx}q6UX@t-7PGk1XMvc}M3UzNw8y<9&cjl8J`JZ2-uobAp5^qsXzjBO6FS`tN%nr'
    'aL;@R&x*En|1zXn(o`1nrPf+&<6P<kj{?(kd?NA9}cImF-{HL!d;{(pOJt1b|mQ9q+M@GMg4;R8RtFq9{iKMf%nI5Z~g<{7W`{_ma+llGoO+_)f!I`svueWSym|TKtjTrptl'
    'jZeHQ#zgRbh)#C33Su?-W=+7(qRHOt}i>PMWpz`v7r+}6}NzNb(Jq*<NrB+j6E<NoC*m=nm~;ipqmIof^4gz`dA2_5jPo&0{A9qgzbnRNqu$Yt^+BI+}<$LtaAM(Ik>GBbYz'
    '=`u1Jj1M1G`nyCX!BRKgEUsgev_s9j2~wEQm=X<#f47~9+C4v=vhRVZc*Oktmt=R(sY>f=vDk3TDlvR271tFEYwO%}-$ku5Ib<Zhy<m~FmEM7VqV>IA$K(oRJJ@E_LT2y69|'
    'et=S`X@T?_jB4V~Mw8;MG#0hdY~!=%6v=dfAQ=fX><$!g-;MdG!k{gScT)E$PJ+YxIUWLI}tke#dl!lqUY0f_jBE_CFZ|1`Hv%Ct$$5e^_RxhoDx2g=8mX&1@Mh%X69kcF+1'
    'nSO!hw8a%-%d<wT#_C^s{MgtV11xC3k%`pPY?I^9ISFZgFE!v~UOx_CMpKYgtXp=pBwE$TYi}=7A!bh~a-LSudJOVp>Q63Av_ZR1A@7hj)^;o!>$|gS)g~gGcPIG?V?BI&H+'
    'yVzF2b{ev*yVv8`QeIORN9LZ@0}=ptAW3jAY%|eKl7#0dq%!u7#jj|+_}FJf9@k!v%tU9VwTYE85M@N9c#^8HJODUk?90LY>e3<=A7%rmkT8Ma`?AGV=9lJWRoMKs~MioUoa'
    'ccKCM?&vVmxKps(vNA3b_jfiz-P5>I)Hy|zWI0xt;fJgR$bYAsqmX>~Fh1`kN8__tFiVShFQsZA1BXEq@RZ&(>p+kY;E%2-Y%WF$h7aGWDt%I)>i_2H;FE$7N;I6zQ=#M|98'
    '-~%6-WI?XQ&xp{d2%`IqypCw$Hz$MXUz+x4UA6?36W`LOXS;M2%p2?#MB$Ot%E#heI8<ix<)lE=FOpvF$Gs+6kq$)AyTmMPPwL&N*W6yQ%!I5CbH`q}5~7w|6Rhj@?b2{Ocj'
    'k9UAd4Bdf7|OisoH0v6=N6I^}2RKYbA{8-{HPKyRr~mB&B~jeN({d1gZJ|i%Wud*H-fJ2dwu+$?>epHhg!Co{Uw;KUH=&W%2)>T?Hg@lp0&!5Ft^V<N)%YY!#ko&UhgBo6X1'
    '8qa?EO^0ruOB0ed*5Vt>C>oA4eGpx@B(yM^E2A}-6(-1!SjPiI<Y<U90l@)TZ_M*aHIw*?}?eXc{kk{#wBX1geAIP#H7J=DrzpYY^4%Vkh7h?j9qC+7nB$jVYt0W&PnTPK3i'
    '6VqM?<0S)y9n0nLBSuDjg*3l0jXxLk<e``PoJ71ODqFTwfT$z#r6BcGe7lk{NHm_H`tTB!cBEPKa6AA{-Sk8H5c5&M6$l)Z>><><G6oJgp)j{-F_`fK4Afd3s4#()0x_86m}'
    'qk^-TpPiztBI^MVP$$rM{#_iq47A^^BYl<m0Mw@|f6*JGD@szrTcg%*|z=!M!6kH+XfSK`qT4QcJGUA|Y+@#7B+MXQeWjV?^zjB`O%<{t}%>U>pjI-PyLyJiaWL`8Xd&mkI5'
    '=O!U`cD)}!aN!n->&YE$tKnSv?!#aKZKr7a92MWV55gK8-qR<6=lLUx*xG=>FH>jh&(rfVfG|2V2AA&X^}?9mk>vyT<ADyOWi+z&jMo+;CQ6M_;3NAy;Z$;T8TjoTFOR}XvB'
    '*Y+qG+}RX8@6?Xd@Qg2mhROHe4vpdbQ#u*%>tMElDO0frZvLiX7(mg<2P~JiBbhNJ6xep%oNBBqA3{o@=^}Fvp>_MH>C|(2nkP>kC2S)LZF~S3KARN~)FS?ZA%gT(&NsPOft'
    'PwoXxV{m3YQQEvQb7GjqOMG-(>(i8kD*WXa~(Zoz!QPn@0woN8#IM@4A{)+{Cp?}bJrJTy|hVDoS7jZ1AJVO-st)A4o6T{388RTYb0CS>{14ck$#!xvs4HZ%fPGxMRNf7hv1'
    'bzQmxQAc&U#qPC3~;m6)fpKv(dX62<M{l6=~jtxW;c|?Rv#8HW>a@&?w`Da{glW7w$B8>h@VKdcROFG(;`|StMFj}5v4?Oi<3L)YiV}EGz9UlDlci`TSH~n^~2KVadn#)30t'
    'Nw>|ddvb%@qBH0+u`3UqfXWQ+>5ZfJka5T>ddxq3<9vvT~t0=p(hqZzi$J*tXhEIK5)@hP>JDg%c6R0t3A65nGY!Z=a;j=la-W5ivvmCcu{Os1%JTgZ#gWte(a^3To*jn%iW'
    'kx%W=bM6r<=S37`)(7-FmDR)|D2kH!nbn~E;hlVu<Kl4?4|EW~Td_?VT7OkHI~GdxAXK+KZZAfI=HSLCs)h%vqH+O9|42$lhoJQY)DsdTa?5yKqpJL|2hawTsdfBGU6t=8LF'
    'dQZ7zMijMg-Qw%oVoq4~9mC0_-ewNBOMKA!|7vTeN)u`j|tEZ1()?qt8tgef_~b?H%oJ&W@Ey#&lek1pB|=qzmSLAh2tu2VDb4)|-5lzu?2LY@bF#UCJ7(Q=KN^Mte_0wKW{'
    '9L^ACobIhP(trrTj@HLOhMs*-eW=X;gUt-)t%p;>6(71BLmwK8-_#!qf<{v&UZR@xp>REvR@&J&>n~_?}eViK6Ga=3#FG?J~lJ0@&dG}?U@AW2|Oy6=potZKUPO<$9m0e;~R'
    '*uPOd@@0*2(lcZ;=PwMDL3Nx7Y%$y&m{f`{*8&~by~bpt<d~+@1nm|C4tblXGFeKi%hXr`p}&35E_tskWg(WwsfrfmC?>#gzE`U>A<bVB<))2r&@s^qmMhRjeMV{Q}_x6N#T'
    '>iCi`ZyqK>tLQs>(&<OL5ylvq}o2LLrRRL^%jI2+{{j{s()X(K}le^-&m=>1ZMrpPP0Ty&~_PTfyVN7bxy7XFxSJcru6op|^R?4#qzDWc8xQMZkEhgocxxRXy@TA^q$>9g&J'
    '5rpq779@!SeQ<v|nlI(!c8*SB1WT7|pS;P)fu{G^sg_93cj*|9c=fX8RKP3F?TpZfcP2j$eGPx$qJFfD1RS%V?_p3)ge|k8Lq=S1vamQyETq~=|C8c+HZrpYFZdUIU>tXJ5`'
    'I`YT^-OX0~=IuoRiLODTqD&HVg$T9sPA(tZYKt>Mc(LKxce~>Q<l93_PG|nt5K`21<?H+<lmPORLi&)U=`s*O(^wvW_u?a{?4MXDpbr7RvN@GY55F_suy;f*OltJ*kv{o+mt'
    'xZ}wL8{29@{gH(gUNbGtQVA*FRZOX>L(Tla%5ekYe9!HG850jraZ@@xm%nx;$d&Wqr$fD}UN3O<k>dX_;<9+<(5Lt<)k21d?g9t|$29&86qCudWbWE4+=(aK5cDi}G_^^C6I'
    '$1m=?j!aNY`_1tdaan}x*O+kqs-L$k7@FLFn19{&DzlWEa>uH>Ukx6Ge_Fv-dpL65$;_f@p5Ul-6~O8`1~Kb$^Fqy#E{=suow+5LIvK#kqrVTcJIvfbB(vtg1T2KRuOMg!ZH'
    '=_^6J@wAD(_X8x^~jPE^1&nfNRAyoCh=SkFKBjBdQ^x%?>?qFkwG{JafwH&w_3!Ibq<vXFde4W_Q$IM^BAals)Z6!+^sN9Ot;H*VbJGt$s2%Bk8Gc<sBa**o(qYbCX@ioSJ2'
    '&+I^Xap5)Ub{JG!P(Zqj388TEF@b?oH(ytf<dhWUMOr4@dBrGGda!F0B#Jwn{}My1o=Q)ArjgMRh>t$oDMzV?KlU`{BK}{Xbd1nYKU;qU<Za)f$H{M&uhM!p6!7n)Ru7`mog'
    'YZ9*_kbCc7(l=`?N^brk$;ygQvb^TG$H<Dqt0zP*+aJmtdUg*RP{7#GRqeK`AMZRAUY@<d^|`QrewAnf!KcM-vzM(jv?kBcbqc)iV-J`zI3P=Ju(b&I=Jd&7u}PSHC+QCnrS'
    '!j;XN#1cTGKjd$PW(mxKtGr#V3C~lm4^7FR7MSYby_t&4~OST1|-By={k$V<4cmpxRF-(!gVf9Vr-r_UEwsd=6pE0TpQwQ@arCQ!)8I!7(cy?MS{yEa7S;^Uriq|aksFeKAY'
    'KqrA^B}jlrwt;4y<=39{|9(Pt%k?~Z_L@Z&j2X2EI+n4^<jn+t%Da_S?2;8HN@=oZ1?42uxV%v6%O3>EnpwmCMpC@vB6!~h-#4vgBAr6BWK&)J78Aw@}&!o(OSfmdN)-t13m'
    'dItF9)CY*a)_{Yq1$nKcF6h_q$mR@v_)XTz)p57ad@{>1(Pm(?Tc#i}+FUZ8A(l8k<C4}>`xu~!o3HK*r#>+tj@d8eD$J>-UH1=-)=reqS(XXH^TdX0zk_eq2mMi22~Rn<+%'
    '7Gb;vbke=z)|Xi#;5r+@L9%5E@w~^{{tt%c<$DG7^Rp<|PWrvtLtz!x#xiF)y)BuKEWQtiE;xa`(e;TYphGHp1Y7L<rfH3oifIT#4xk628@RsmNQ4ONe3&`sy<N72>gm@}q8'
    '`9f{cJ658u4@*kPf&Z|7q0Yq(FGipKgx8+i<pmd|&-_5fgTuSK!OhmZww3Yg!6iMueZjc#Eg)UN6ze)diUkd<{yYHtUcfB)dE$k=&3V2%?2X(5X<}`><U%>MBab;>hut<<l>'
    'wwv#b!tw=V6%ir<F@|bx*KfDImzG$@*@{|4X5`5K-nM7l2U~1X?EI0}!NQG=93M9w|PfHXgGVV8C2w@J<If(Z@;=)@9sqiEU{hZn0jnT0x&}y;?x~k!`$DMK_PbBV!vwM?D6'
    '0!>IMD;+9dH}jD*qzdBW4{wd124B-8SVDp=zM|zKs~BD;lbZE-Q7uh!DG{)r$h5y_q5ow`b+#tgx*6YQS*K5!K3|IjNY9eaN!P9KL>CN@p-Eu9Y|t;A<c*iPGZOsgd}b?e77'
    'HUxScjMg-iygZ0{;A1c6VZuP2ORW8UIMEh_hjt!p2k6qQtu8(=MC;m=|e&P3lVanrkmuNyNBAelHrxPr_ign-YYXInTOaK$RrvB<)Fn-t4*nv>d_R5R1bDMglS;$oV#231l+'
    '^W;rFU-;Mqeki4Ny?~4uV;Anj2h1bp%V{w`LiWzTdu8`rtQt&X{xkN}h!i``yaNss|JM-7VT|9*6q>c+G}99Re(c~c4enzfBdylHt*>6#NxZ|>@}XteC!*q{%vUHt^FT=ho@'
    'f7O+WE@#wUst#=(UN2?9Nj*X5K>u9EgJKh|q`AX_$pjm`Cu79`M6hD#%D7c@lBPD8X8hrKISWwxf5sT*ZPx8Kxa$Sm?x}PR=^yA&Qo>sZNaoDe-XN4`dFL-FJL-GYPOhxj@a'
    '2uQW3)z(!MqT~7()nqH;9wst+t3$ZiMj_{drn9JP$AmvWfQFj56P;lwT1MU><A%qG1UDVn>MCl=Z5D09#OGzCo`Ifq-1b9-L7Ns!sVbx-X@IeC@_i-KXp8A(;w&PXDD60=Zp'
    'H+2$l>0@lu4qrM4szhC>Db8RpGpiG1JgKgy{}qnv>LZhGeVnO^6ycarbAs?h}1P5dZ_5K=J~a}V`h$ItS4J%#eKdNc3GVyJ2L9vsW~hM8zb^PuNn?R?V=Y-9JS1fuRyF=7FQ'
    'WTdIF<r5N^3F0eS<mIQmuUAnp9k5N{`E`f_b97~?$?!`jxNk-=E$%3<WiRbWlw**DwFbI25wUO>=;WObdUCQ6B2bgT|P2FU1C!MvCi`d}_}B0lXo&GkUS?w>fXCZR>??D~PT'
    'w9-kQG@Z)}iyoq30wY{2TmtZ6`-jUyH#(Ewvo_W!JdG-~`4YN7R7GG;v^Zt7X^NvdM-tE$&3|#rHqAejU5x|u*W>LsQfNr7J0Xn^l`E=abqNhu*W4}@NhtC=ozui7cje>iGH'
    'kkAlYjhytvK3_;>;h}Yty!-kZz5<<Zg-K^>`}eN$8MO3IRDf4k91V=;u9KskD5)_nj96#@+nzyec_phRi&cYoq&Zj@|<FefqbfT~%2j_m*Hm5B0!xl?91~qaNZ+U(|d{o3~h'
    'E@aXnfP8Q^xYwE$ztCpf3tyfRnVI}c&F5J-7E4fd4I^c4X%|j%-h(mrR7MT(ewYOduJI6lwx${N0b=XjNdCG8-=+?l$tF4Px1x|-LaVrgjAm4k8y>MY{zTu60glx3(5^BJI*'
    '3kG}$_=m>lrcwXdowGU2--aj8K{3o9({Fk*bGIv8&9u~*nGZUc!efPRp;7ya@wNXyhsOCo)Lx9SO0`H8NoGtzPxd3`LG%?x};-RNa@X^QAv0*1(v$ZLKIKaISpkL3qCeH(y}'
    'gH3hlQVmDhLifNY4F|B`(pe-r2QQLBr2eT`FZVRzW4VIc8Im>IIcyw$u=L1Tz;4;Hp}!SdYl19$`|V0gD36z{>xyG%+(vTP&53m^5<F+(o9_Qk|WRB!4*k_A3T-+aiW8_2f0'
    'X94xtag6Ch{~C@wtKEd3coZH5u@Us6wSd-+ypYbmuz?3ZLgwYj{)o{c(8X@T-PqDvsLex!MXv{r&4fwgFkmzG+>HWNlT0)hqDD0B^3GpK5va`iv{-mZR;uGKl-W^1zyK3zAm'
    'vx;QR*t8J+pV831Xz53X5S*FT}`<N>*~s>Y(sL`Xq}zLeb0qYTz&0Qc!xwyZPxJ3iKtWu!Igw6679*)GxM;la@MSV02OSyTxQ`D#SS>`NK>0^C7V&JaQMyGIzlPm5Ov*LK(8'
    '4rol-Zz*GzwEAMl6E<L|ZNLZfjF{ygJ@UFtku0o_#A{$<jv+9324?z4(@XoS#JaN}oKO$9qvq64p)qW<KH9oT4c2@L2s|lbPfcPTW+k)lqT|CTl9@CXp4CpZYBPP*j4k<AZ`'
    ')!8${e4U{bO$EW&KLPGYz8D2jL)%#16=&&H7raDGCye#Ht7Yukq*~gE?JTOAuo!pG}F%N`&kOACkQ=@Grq)c=QmwfN9p0|5PgvzgNhQwyiyHmd|G`SBpori#=Yn!z7ML}3!b'
    '4Upju-l{8t;l*P`A?$W#QkkxziPc^h3NI~R{yiOW!_a_;+G6;cjAuw#tK4*s4W$9PzbKyd?yE5b<+EolRdI}lYC=m*g?*A`L|sH^tw3tYw&fA39Iy5KZ=aWb&Ns1<a+pV>rg'
    'R1TP$!&<?y@)=yLo=nxj%-ncAt>lFgpP5Kxlkge5er0>6<Qg;780W8<eQ1uG7!?ZL6CJw1Ce8(PKF3+#2e*Q)^D*u9;F@N=+-l6mx&Sk2o)!voG@SSd-O{YB0NFbzhk>L<6W'
    'ti+Sph*_%Tpb3vrh)@r~ZQWwac@X>>W&BhdN<Lbo2N8>=glPF}v~J9&jg=M(Rfy!l$a#GYkhn{3ZZUs`UOy8xWsuL$U;LG6J~~Zk`}^O-#A%Ix{<Ipq-fL9B_34E+SrunCQQ'
    'Vr&M(2Sbf{k(v`|uVxR=_7A%}VOlGLhMgdWG7~yq3=zKs(rMF~equ~rS-e<&Ov#CVfcOq)5t)~_5XinYKhawnXxJ%hnpW-E_sdy6yQn?)-lZ%U>k0LP(i;X6R(!c)(x!jQ31'
    'o@qbHtJvs*P*AE7Fh}!F$w|YPr~3`aws4z;VA@uRqzRG&lQ$lpp##%$~kUvXWZbDK4hlfg(RHXD7hAjrZq5>7LI@2qqTU5adC!_)LwF+&}I#FnaN3z&Q8qc+RlA2c>tY1b=l'
    '>)0v}icHkxx+&uW|w9_Jz6XmVQJs0fl@bGl2(Jk}tWkHO($tHUMETN0{snA4kZru>ytIiVjGbFthCLG#Ooe2Pk-6eJQ3$;!%c;*ir@Q?olVs+$yoUf;VLM10t@Ccv!f(j!el'
    '!6B48=~Sja5}EiG|I8P3Skg(!5&C{FF5Ir-1-ndow{*{3dVa_ZBP;C(8EmP)3GEz=LgUycXFX?iK5=uENSqJ>h5&ebVH0;TZmA&Kfr~c5cP?+G+j1;G6%xLj|2kF(e)e>O4R'
    'K4*xuVsXJuZq{_4KTOuVmfCnCr`TLnik8w{^kgj8(Ukwl9AJk!YYgu+-N%rVI+^i4XQA-Esr@B0M>L^~y||<yYsA4D&+%?q+`4RlPOU>7E&XB5!xf&i3eYIQ1`vg-;TRK3{R'
    '~7_rw0zXJVoA~n?<#13SQ_M%xO`)qf-mL0;-kPQ;23)`*^V12w6dZ)3a7DO9Fy!*aX(`6_J26}K%96^>v^{KYYs<94wVm<i$spl@gJ_DBM5fxQ_vc~bV2e({v52V0J6Sw4v#'
    '^Ml_(^tjT&HoqgR8&^%6N{c_e|+Sf*mzx+C&wUIc1w~C!vXXlOE{I`XkAogqyd#pg#~Gc@58N_nEQ+}L<N#)C;n2fJ{+cNn-kO?$6KJB${8pWWW8PYssN{^C8m8TyLWd1oY1'
    'q+Wb`OcSeu3#rOi%oPbjC#=Y=xQ$zkDPn_5ulyBR=s_6{6lPJ`!sSYY7eQN`bp*uYMRII4Dg1?0dk8=my11}XN%=_b4nNzGF!iFR2b7%lgRu-s_e=yfA!;i$Y4Ks9wqWKO{|'
    '3k7|i1BRi*jD4(vg3MpKU|Wn@^V7V-An-~T@)EBknQmqdK}!QT=cu^v9qUwSsW_oshd<S~@mVp~DX9J!OyC`Yl4wwTGA_b?^GiAUNYRdvrZ(oc$Eh=zJy(v?261gW5n3}|KT'
    'rUBdmlcx6<fApRquoavdrMooRQ`cG#$7TV5q175lbq9vN}C>(yq%lw<{A5pnN>PGly-mfYb<RHc0_`(5fi`x?Evc`SW53D<+%wX23_@d#peyTgD0$ewBM=JkJP#M&)iX!=zC'
    'YN-ZY4B)2mMR{3^nkJKZpV|ugo1Q91&KZ+SXSp+4OsC3)nx|Qo2?iGW7S4_<cnpPDw$gbGFjKZ6`1~~zz9DwzJY@_}HTUxFvmr*OD`PT$80^Du!Wap!~IikP|&#q(NEUs(h&'
    'Z4WWD8pUny3TL}LF0L<f38YBDg~Oc9#<Dc!qthWtSWck{yIAJ^d6n$-_?ENSkg5;($X|1v0}!1=4o=HU0NY?h)e@&n3o9%-cY;9kMz<h#udoRn93TM`MYs#u_;?NhCO@cIyc'
    '+jpD2=rCf5dLr3n8`9S4PCNhiLJ78t-oz3*RVQr}cqC7}t-h)wB!sGY+{&ihvW2m-BwWC3W&@E8?lxJWAeKEe9!vT<98IO~2~Jbp5K;c~AR3ucOx(t~ba9w3t9<Rs?gKcR%i'
    'g`S3+zYU2ZoZi`<Ff+{FA^>-@Zh&8R)`5PvL!Xjxc7oh3rhkvH!^gsvr0|>pHoOD@j6hUgyK-ou=8+PfT=aI|c!J?HKDb71)wf-P(dRQLdN^yQB@K?GNC74gI}nYBoQFbkAL'
    '=2cB-567SD0_xai}+N>X!Vup(*{imfX?(5X&Mq!j@+-zHz<9ME~e7Bpy8;r;n0M*NiWxUTAT}@?qOEb?qv3Cy>wD^G9Ge>x@|_&+n9S*U<{f*Tb|OzYIJNjNjQJS0|uK(i(='
    '8tSBL;cV^+MB&BG`ZWg&BuQSxOTSPz;6%2xh%%U!Rw(C&K0aO9$QT7|Y8qmlzUYEdRBu-7ulXi$TC_m8hsr&$em4lJ+NOsx-Mx_UUu=0*HUUAldePdEDY)<-fdniDtjBTylB'
    'Dc{>!93^`FwDNg>~DtNz(e&<YK9Vw1VPiFl~{%^faCB}ur@RXD|r7*b$frl{qrw@a4Qv^)R&*&lASs|GJR?|(I)6+0|*V4Gj#Arg2TqJxF1eXjOxQPCPtxv=J%~dYG${zaO0'
    '19=rfSKbgBz0O#$}X`np&WVw_z7GST??!=w#v_>D_3I*F0s8ul^y)JVTczdM7vtlO|@S9IKKY5K>?`b&K8nqXAlWcF<Uz)Ocwy$L1{b^C?><L?S8f68%N57RYQKsuWKk9|6q'
    'qwwXmTBvxUOVPYXY9Gy69cz&d!;KQ)=weVDr?fooAmZs}n(B8vn-U97t7sZW_j<++c+*lCZWF6Vrs7J3sifvZGc2w&qs&%i#v;-Wr+DoT^WO_YkicHxzD>S!8MGWxKyy|KoF'
    '2Zr)MZxM;8t_}jp|}#EkH9(Dgbd#^Oz6Ex|Uc^%8TF(@@03YGa-6EYH20NTGpxat~#$8dTKpPZ$X-0G5MWqcowAczliQ`?<8E&SB+2<&iC0EFDMqhgg8mYOPs-vO%k(aCB;R'
    '<9G3@;ob;bd<E?&b=9chs!9J$g>S71|_-+~{|47P#MR8X_5y{MnrY86~3mu>;N>WZ?X${uuUlp>M`EGT}tEk-GG10|LNc*`ORg_m*8fSB%=&ASYjIaw>xa<M8>-kb3K+{oi('
    'fSHx930#FZQo{~z+`pi4h$@nQ`2)?`I3wtcJE-iT-Mb2n_!lxlR)-CXKC5;U0m2)5@io4(jB%J&jz;0GGB@4R0(=eY=v8vByd>sMyxKqJZDDKIV2Jl?7S?d@@dPP;>$CZxce'
    '7)5`=~m$T7n3Pm!I76ah{ptW}yXiN#=~B=VFuOfAWwt3iLkB7J`x0S++4$Q)lKX00!`SX^uC<(jm6B2m_fWVzfXU|x5eu_V|9APXIBM%oYf8!Pp;5U+AGv7q3ois>(8FUd_V'
    '4VTm`58gq&bC2yg2W{oHx6qvm(29=)<$*1xlH_Uuwb%AsLK296k-ezb8S5X-I{~)%7jO!hjTh;&Fv=^z9^1>g1;{#+v(sRf&&5|Ex06p<<DChT^V3-_?GpKa44-73LlWTq6i'
    '+&3nHg>1bk2goJcIRjHRQzgyFR6CC#w2(8dB7d<x7i2ld?39=?%t?#qq9pFPy8=OsA<&W@w7$nTKj1eDgSpsUkEsbq^!RGijsLCol6z-kK9$>p#FJK`1>&neLf#DgLNBz%g)'
    'rCsx~BC<;xZu;|-|eq}N{H`K5ZmiHs|F90TNN)g$J1{~X&CK-!B*}^5a2Xm{5JD|xaEjc{Ic2)|-d8~Pum>>;x=aM`VI=zRl8^GBD;P4k0>QRwdwlc*A`5MePc(;?ox(^hGJ'
    '4<6xvXw8J#-c!DC0B$5wlI=WZu(<fyhTQOLHeBY7i837HZ&Q`#Bs(Dse46{X5@g7qNwZ*q{JbItO>B+Lf1*l#+y5b9?Ga&6V7IvJ%SEOF>yM?ldLtg_Y42>zg}5`UE4>#f9>'
    'D0B`owf+zNMuMEf?TvPO%z-2byz5&qnuc4Q)+>-eiAAUtw29xl7TlEl|}+4XVE&aladfw&hqx?saUZ&KFm6?aSqV&OLnTA*X!rV<uj6$LelIXFq+@3(h5VSC^_qSr5d1|Uf^'
    '`Ux65!<<2Dir65OaySTkJ?C2I#>x8A^CkyKgZF^bsqP8>3mEzgUT63AjdmBYu(X&DiJ>ejt31(8S2`^HNYDfk#W-KbO9gs|+z_w&U|L!n+nZJAdR2@*&cK+Mp}K3V{||N->w'
    'cMS1~@Rj<lrHY&(3WFXL8Vd8ks?oJI}W){7X&!*OZ-k(0r8l;d`IEkaU0G`*Eb#{xm$fXeAgadw5WNEb;N8br{B_s(YRA{h{Y@NOc=R>?R!pIFx`Mu4@-jk=}1{Lj!2x?6=v'
    'Qpa^y>TLx(@#-`0}^WeEuXyjfQi^^ZjCvl2C-jdj*Ird1`F_`3j6QfLmu}Oy68;eM1^BsSTiJ4<23Z<MiAtBQ0;S85|?K)zZ0TfJYp)Zr9?uDK-Mr3wmk`WxjqG?WAs~F@a`'
    'wICERw#?Q?H&fx8r!Ewwu`woDYCfyBOv7t;MaRr1NCvBMGpNvlx+(V+Rm@K5Z&oRTs@!AlhUV7<Lvu>2iY{XzO}eG<14CrX4+UtoSAlVv&Xlfw0zPeu*900KjTFgh_*mwsde'
    'yyyw@=t?V-{Iy+S+f3X>ahgbfT2{T$~k!^ST9DB1iFAz_5RlPwGPir0<d>K5CkWv6P<vq{8!<+DwaxH7bjpUu~gR&GL4|9fZqM3l)EZ&&T;OI>HiA3kh$-4VDI&1cJBhPtlU'
    'x!r<j0bub_(IIZz7v6ZfQX*!QffV~)?#t)@A>)<84Uwj%+ZgAYQW)G78yN%n5k?dAD;IA}H^YUjb1U4f-{O;SK<)HFlCA{9YbRHnuU9QUGk>RMjnt=jqDQ(!dz=aF(xYe9HU'
    'V!}-aDsYW+`z9O->-ax9@mZJ4J)f7PoIsB!-BsP4;-2vIZ{!DFX+}8?>Q5(bJ;j?nqZpJ@me$iLA-o=(fm%CB563yH>1HDw4b<{z&&b)U#s{9M4KNrm!F$R&idt@(`Xr6@j5'
    'sx;M#sf83W<qRDWnHJ5cPXb8=gO&~qniL1mrRMl)E;n&FV2(Co5OkiY~UFqjO(C;Y+oimXf1pAXEZK?R*^zW45#bwa^5kD*Y)mwvq^ZpRim0hz&Y7bunk85McPr=s~Oz>Z`+'
    ')ZOjJU>;kFaA;jCf5+j@u+Ijj5vWpNL9-G!wT6C2;6cEv*0Y`#f|>~^4WS{Gy`kUJrjSQu>gg4$>-OZ-yLMfg>^wn4X9sI5agY(BGCPeBCJ9!n1kF#$lAxnM=dw5DNw~$gp7'
    '<Fp5H8Qc<5!CgXan3nL$IA<m`Z*PLQ&JC=5%@gRk;G;zKyStH)XxvSN>!AGN0}ZgNZi>-oTkK2!x|Udl{~(}tDkoOJhmi8>ye=ShMnURA$kxJYSc#Ggf`a}DzS|7!p9k2U6p'
    'DIe-;rdn!QnI#739Bbui@ma>OQY~<6awT=h)hsdQmsEw9&xvCgs@D}=;T{4h5X8&^@{MhCG^jT5RfwR~$tM$moUND`&?&KCJ#B<et<4iHi;nIiLHcv`dI6k!N*9uQ4%G1R%v'
    '-HKZ1z?WM^ihD>SV&i0bno88StKbv{nU;f>0%39cD~Wkq=79JrW%K(ePn3s&Y=-(ke~=Y<NhrY~X(BjvJxzu$grd&m#Uhd{HLf>pZI^@B48`Z>|6kf5xs!#}C47^;AyZFOqH'
    '_5z2|2;#~(@YNdKiN`qFP;Sg=aDxDelXG<dkL=-tJ3>jBM&sN^P<URyNnIQ;c0xZ&NJ?`2VM5j=f{!8A}-I7cjco%h_x>(>`(16lf5~dmFSMjgM9)UNnZfL<iuFA|9JJB4s1'
    'F#pntfTS#hArQ$yLpLq8nDNgFV#T02f!7QDx_JuS|2^o#U^V$b^mvi;n6Z9jgzP;G$A6d`#luAR9TUrGC+F~r%3@142$!adt}R^9HaS7z}5V`%IMuP50r#@yW<A=BtNF+xnu'
    'g{>7{bPS5)e&HT}D}JJ14)csrH4O};l#XzPoRMswwMb&Vbfa(Fpg)Yz1$kmsKXl5O*o(M>(r8BYpcHsX1u341l5L_{a4xP&_MI{bUSOuDE4Rn$6a;w+hR#tOKSLnEB=8bPz3'
    '?79}=Pvyh?3G`qloCKl%-sxwN?*JH$6Ng!4gDEP9L?_|lKGEUyjh%j8wfEpH0f?!=R{=Tbm~ccOs8m-JbLEU_gwhY0MRDJ(iobE{17GaDF#gwW_o3l6rtpaZ;r|CIqA}^Iqw'
    'fD!x~;wzPp-@kBc_AlaBY>s&KUJeDUGD$^ICbMs~@e|$pV$&n#(fh?{F<C?^TJK{NzWg^ejgu_Q?+OTWC!B8j_?qG)=zgblG!7NQVi%V%)s$;AwN)v|_ged~Q`0*>7I}UIvD'
    '0eW4)hg03=TQ|Xl*mM9LL0-0r$_OC$k6$+^+j=bRe6TmmswO!@!teG`)G>OTkXCswyr!u7U^pd{_7VETAe7j+$dCx)ZL$!Cc%tP-70AtW1nD%qo65Z&><R}f17(P0|<0jV}I'
    'tr|G)o@>{RBA{sDH|pji^*G+G?e?+?Ca$jZ_WgE9F`2%>f?+OB&*$17BxyUgUYsz9m>tJ&{fARw;?=W9D`n-06|*9stnTfU@c#D)xdhATSf8t`fCP!Jw=0}O-8J(Fq{@&e6}'
    '&nhfZZk`k6AtH<j;XGb_@sSqu5%iWj>WIJt-CzY~fIpGEFe0ZK8vz1%y67(q*>^k9iI8tH139bSnYeJwLQ{FFvMN^w2in1X=svG<YRsfz<M@bWQE2qw8mxHRVqLR#jB&*MYB'
    '&h{d&w{W(IwQUishRCrows<^C^S>{knkfXtz!IaQbETsxkvg)Y-T^zZvB5Lq^;TY3?t6V{@mbcWFs7{pD!HSSro(wnhAnD5%2l)D><*G(zh)RB>I#;_sOL@yPiIq{oK6fD?q'
    'fcKdd5d7ZFhJc$>l5?UbX0VaFOF#w7OSuWaF3Ef!S+IGEl~2wvBx;PA=&IxmW%LY7E}-s?a4YIDv`!oG>@BYHLPyY+x4#naxiFPj;1e=(Ol&?)!*LUZ@c$H2<NG0xu)QX<gU'
    'Euo9~Lf8*lCri1pin{XUvA{Y#e1PVKZ$xiS&lN97Q1{*VzFIpm;>A)+v;)+jH>NmWDP7pq3WKdg=nK3izonUFE*LzZNph$a8L-$dZ@0(}U!f={vBPmj9QgC@pq}mKW&ad<yz'
    'yPXvy;2!L<Sv`7?n=QUEA_!lz+;giR+@4~eSlyJfx3RmTpd@{n*JdSr8G4G8Z7jGraA13hrrW={j!=ILNoC*$a2~w`qcepR^53>0>eQFfN^RO+;IZtI3C2|H4(jmSp-`&)q`'
    'u1|5i%U6I&*_Z!c7YhE~&R%q?=F2mm$G-jbRZ?R_yE6flt(WJy1(W?b#AQ))4e1_jl4M=6e^pyY>shg<m`mzAPv!Cuy$PZf_roJvDY3I5n7bdVWPPL8*#CS(G(C70xY3~oHW'
    'q6(@{XVVeuO!52<bAb=wH|n1C3hDI{Lk|^a#Gi+i{v2_)$NRe7`B<qf#9OSkUR@Isc2uopXT+y9Ri;+b&e11G%F6D#KI^5>E5yB6Ybcdo>45#>NVECE=0~d}<m`7)GKJ%vXP'
    'bq3JMbSaEh~9zfiSb~MW1SXf0G(*=O0Qj$e{Tbig)YVT8?&S+hPNgheA7lQblB1uB^8wWjjXU?%8e~CGO`A2R`8V^=y(E=g8?=K85nUMcuLU>A3~oH>_op7I4u~U&s`tHM>Y'
    'A%>PwHoxQ6UV4~n9KZ~GPmO^LGrWriNfs!2SG<dGvXm{eNYh{94=!|{Vb`&ZyGv_F<5lwB#t^<jOD(uz&+Ww$0Ue^w|FmmNis;4fQ<;Q^yX|9;c+iEeL3yODs(-e3iW^@n;9'
    'HOI+g3CM0xlGJHyJ(`MMH1F1dCwy#+2l6X&mnm23RZiEC0SS-)7lZR6=gEIDLL|s<wF}OUftF7)Au?-m_yTmMkc94k1uH`GE6Owm_XHk-vtEe9q1JG9V)ykWef;4A=_6C_7~'
    'm(n|bt0%hzMWMWFuna=!UCn%um$+&toS_vLAht=7u%c#9^Bhb8a1wv;jN5p(%yP}cwpxrIYw9YdC(B(C4-k2MWGmUoMIm{z(Om(`34B&vnr1D|Md+hQ$C?aLXJ`P!n*Cy?}2'
    'TBaI8W;odU?lzR}8YY>S(yXe{e&yD+;cG9a`X$9Dn)7^y`WCvIgo>9Ms>ThbRg$CN)_U`6BM7f3{9CNWFC9>e;&z#4K|lG-A%^!dI4?_^+c=#I+G;CCN~l><!6`>xd~V$2kW'
    '?BsN>9SAU=b&umG-Sm*@3_AWiz4{4&_eOKLmiol{SW?NoWCQ{A^Y6)<9e<Cb-qwgn2%c<PUVr?cfS+&HE2IuI{`a&*dY_HPFX|PDE?2n{yEzJ&ne#T-ZlYbs@H%jpk}iFu}6'
    '&FE&>?g-i8&i1D5umo$N4jYz$MbJQ~M$WBU+d}&Mo#n>LB#Ff!3`jLi5HA(i8!APzBSU%UBTzM&emAhnrbKH|o&6pUOgdq<SE)9a(6zxnU1SGhbg_B3+s+K5|@b~$NI|?1N^'
    'CXSO`fZcoq2ij*dT<aitmYKnJ>nCx<7<0^^w{hkuiyWm$_&Vg=`<PSOI@AdR1Vt_F$^JWPY8ZnrXQAeoFY332$7$<P{&XVABQ9C{Rzo_rbvEJX&x(eXLfsI(}s=6Cc9IPPjH'
    'gBvh=^m9kSR3+WtTeRmd6SBk%Hi@A<_spTYcP{8onXFI-nBsSf1JubM_2>QRt3POC3AD#$2mHOo(vgb6E>qa=>XBr8zgmFXQdLBSDSDuLgp)F&M6wybK^^%n88Fpv0no(LeR'
    '4WhcU-fLtA{6H8fh$iKCPzAD~ei_qgPgfBtnFH`I(P+MjWp9qZEC%3_Z25Yg`Ge-qiZhkOj)59(A*<%vqQAQaE=fZ*sE~aGe5jMSp5{p;vFm38>m578=PFYQ>UzuIpf=T3Ac'
    '%6KrPV6Q5RmpWO4j=E54tUZZ$zrPlK>sPI2T{-GGO=X=E&!c%^Doji^k@=_>x7T#4+uW2s*?n6XrGx^u*h_bij|Dppmm$D!VJp1F$i`b;Z*F=E|GRT_YVnH3LwZ0R8kuqNg1'
    '<Oa<&<v3ndDA10b8%G(510N02e$0@vl{*SZBcfuPbY}j(Q1#k7#kFdRVZ5AzTt2Zzb@9s@SY?&zvmj-EPnPp$`RcyLA2jn+j<eKE|Z)LeR#&INx%8><h{!Y@u$!Wb!eeP9Ep'
    'W=Wvmx8g4jNb;=a&7pb7&dY{gvj2KsR>-bUDA&wp=BoqRZ`W|;`<;nvE*>JOCE4I7u&~}?SA!x+GdkVVCXilMKxO>M3h+7V<fQo?D`22rtTnbh{_%Pd`rK|w-3ZpLUN~xoLt'
    'Twr0YxV7D5MXYB{3B;Ci%D!koqPu}b%3Vk0FGeg0cHBlol4x<r+|7PJ9!5U_9utOPNDiry4`HJ0W+v8bz<7b?}7bO->DwuZ9@XV-gHl7z@k=g>R?rKv%{xFX)u_&hW(Nru?c'
    'x}pZUPK7j2XTK+Xn!wV5wW6A3ksQrzV8jTSO+8oomSFAW1IsAtU11r;^ZqK3a7QEv{)l{#1inQaOuMEL@9=gU{NCx1fgU!eLHbyj?@x`E1<qb4hF#2A!q$0ctD+SEnROXa&;'
    'aZ9ooN!@E*z_R+-t5NqJE4JW#2;xi7~uy?9}OOl^-i{tCWeC+EI+{zgJy&?2Ab|RveEDo1}EWZ{xgdMB3uwn+FL4W&K3{e3>C4rZ?M6%E%$&MtrI0R28ck^I^4@{XoHP0dO@'
    'UxldCn39jXVqs=m%Tvq*HrX7%GNU_)})1I>~#NRZ(qO5@|bxs9(^jqwD?C=&1-CL7yh<L;tMf8|)6%-5mHdg!9)x3!*C{WM+HOnWdq<P>%eE|J~>(94@D;BLr&IWNtb+e+<G'
    '2&{D34$tB9eijbDFmVo1yM9<(>LUBNrQIg=4K-K8kw#T%7iX`5?@G<E{PIkXyXL4FA5d7{TlPx;6^cfxXOA@ni;Piu6Z9krsDDAopawlX?864b*k`jmD<2tEwW%y*VY6#n7w'
    'zMc%xhaQ(m!>r(LbD{y*B|@*VDf*1Y%)PC9#@s6BS;jBO_v&rpvEPMHp}30Uw780|;$`FL+R<{$lclhkjM`51l4#|)BmYSVrUYBgYDN|%~jUdSUIQvi8A?04NK>=-B`dob<6'
    '%l+(L(*>@{Z?E*uDRvmlbF~GIJmZ~#Rcl%Kz&LQkP%757NBL%!{s~#YKgZhwN(LEDPMZn1MlnY(v%rEU4fEKWp7w@CWMdl{_PQ9nq>4u>eCI5qkpX}AjMQ@in)tp9-UG>elL'
    '0v<tO7&h2}D+C4nvYTWJmv^P05Y5Ucqh8+65M7PnpeXRoht{?aG+-rI-BPGg#yaNl>)^eREz-;)J0XDcvTdP`CahET7GcRL!N{@V<F&lrhNSOJ@@`SjiYloKp>7rM4YMP!DU'
    '<)nA2>gtp+4vQehIt0&({QmpG^MZeN^MzQhIy>`@W2DW%p5Cn!$3m6jixiszCuwLSOH_>(7?BohMyjEK56PFf+O{>$W`Uy;zVs1v!&Y+4bB59K7CQkREwaF>_T-y2lcAioLY'
    '>|4Adz%<x;(Pj@*eG}h#=x9TJ<zeF#9%7L5xgtL8!uAmpZ_YWxun*31MiGO@d!5(L#FC2%h5T0rFBNqdcxIqJpA8nGhs4R>dU4C`0<-O$2?5Z=rZaM2EfQvX-9>2tI(NXh<m'
    'dTvX`v#Hjv}o@Tyxs2Rw<2Zfx^^5nBuz1ZJCRK8K$^uT{j`c%B1|E2+LHYRT7K*k!XoeaYIA{n%TGZt7kA*dHWugG-|DaT8s1)J@cPJMQ&!*$)now;YEJSE^5ZoVT8|&KT6s'
    'iK!<|22IiDnXNGOvk2(xlQ?F7L$Gy?Wj4xNi`bi$Vase$8QgzL8#HR9s06JDA7iKqGQD*v?i0@^@pC6~&Qvu<gc>9MInwf&*ioLdfk&tP=p-Iu{xZc4v$t1&P`U+dw0u)j=4'
    '@*~g-;fiZ+?J!%evZ`HRid3{?arbA+f_Pwklq5nn-bhX86@`qFtC;maO{6C-zkmKI(QSMWXd^%XQE(#XCk4)*3%$8%wE9Yd4o1a5w^(N;u8fNQ4}nYK?5k7mS0|w%mleZ#~&'
    '*^{!2DlSiX*ewg5POQh1$zZqzasOC*o>W*`;h?;~rwxn_w$-HV7vfu)UlO)0t$QaC%(a{cm4Pb{Bj@TPEB_NbKh4@C^v8~wbf(n`}OyP}@HGGt0P@-axTge-La2rTEdVEH=_'
    'jhVo&1{h&iGyY~%q-0$pBG2%+hc3Q?WJLszX6V7uXdXM-N37=MZYNQGAgYlir&A-=Ig4YM)jbFtrb3MY_#;M0BoqYM-tpiIaf)T%E)!=$+W|SCV$(J7rzwWw;rmBxQCKb!3Q'
    'udm%p4NG2RHH7o~Kz{1TkIQv>$=PCeY5v^)a<HV*r$<3Q-T_npHAyXrKJ%o?~c_@d4e-0!YLw9I*_RT|+mUvFSd?y%S?r2PFWrV8bM`AldYA+p?Tz65voFTOj7K>ujtrr;z&'
    'RzS#kFakiXk+w;#!QNL{W<4gaG6(O39IL5dsX?PHY;wfm09dt(-ZD1!gA0-Z_x!!IT0sQ>qz?hRb3pui3aR0o$ptt0{$!KBZ->pmbBOe>5$bmdEjB;0Y#<E0`-xnIoY-CQ5R'
    'inp(^|hV*J@YR@1tfoJX6hPc+{=iQ;`;S+uzv?K2-4E6GVN3<nt{x1ldZ@PsR<xe9SlMP0$EvEN4}pj;3tFKJCN<H5Z9cYwnz={3d^Z27~{Wb!Xhi61%D)V_+}_@4A|}ZGB7'
    'xgOz>L4e?ThRhv2~k*i`CYKF1*8DA~D7wX~`D_Ms->8=(H%uTyDD+q_d$&CdgxPgxrIq(VyM?5jy9S6g}@RQ$PPOTT5<)9Ay>P2R>Cd)GAv4nVZ6G{{s-|Bf2jd`7#Dtg3Of'
    '|FQd;g|}));gaAK`LUCFuU*z2tMfTQOm%alq&i3;{PTM&Klnkji!Yb6<OOWS<=4Hc70n!vzGZ+rQ`!<L$*e!<g+&*uji0Bs|;pcE+~8RR?>H2C}hKtLt;q*ruiT4)<*0C#Wk'
    'Yn#dvsY1T&tqFVL>ZA9qlDi8+!t^e`8hBTq#Hx$N(<`X7nO9ZxE{0-gTZVeUD7{e6bl26f0{^x-w_zb1llaQW?dDQe#g+H!)br3eD>=Kw7Dl|=Yt=YJ&(x>soe+K*)x&Q$N2'
    'kxsVEN;@Fss5boyCm~3;h29mBOun$t7w~!qR0(g4lLH8B_%gLimS1OeOZU&X`20x7a7F}S-4+b)avn1H86NQs8U}xEh0nnD2lGaj9{g<j0tYsO!XS_>etq99ojM{Nk4zv-%m'
    'fVSaF56tdVD!kDMuvCID@DPvR9HqYiYm=$v~xgh#h)RG|6>{R-dh@$q)~_f!G68d7uYxgHxs$aG1yNp&s@)(^moy?pCtA481zIt|n7Tz0ghw8ffc@jbfuQ=yIv>Wb1IqXI?9'
    'fqcoa3YNFM9j(=Y7;$8Q?7^=)iTEot(jGV*TW=lDOG%Jrv6(K;Mn2hcuWr)5j3X4y40SLT^&4zv>A`_5D!aP<eQIOv731S>Vw_-ik^7EXYHpYw~So5LMClD=5CKwbqdEhR;h'
    '>4|ZzelP{2s0CwyQ1OrtM%CB<dvP~28R&CAN;F2djUhfEW0`2R>x_>!uOnle0PIUa<nal3*9d8+6QB1<fAay^?rJvp?4i$95WENMOsdkC=&&1#?%+=Y|yyb7fIL}6AWiI3n7'
    '5XX~j$M(va?HOF5a<*(BcjEa~-;z8;%kKC<>W3q~7NNw~+rYIXKC>LKwO%mn_JS89NW^DBN@=)wQfKJ0Xwo3gf?aM*?}Mz<HGLfD7_iQ)I2e~&?)?#p8&*OA<tpvI$xb4#lQ'
    '{IW?_YOv-;OalS-{Vj}HlT_`fL}P3`*oRj~ko-D!96W5ONiC%%>}8d84)8=fsYM;KYqfT>PgAX=#jmGX57rH%xvhm&K3wYcmqEtKC$W+P7n8C%XoqDr=L7ssp0nr4VIE;EBj'
    'iKm%-^BCK2@6G&8|{;2m<UW)zWAk?Go=aI^=9V_FOd+5xXKD0)OY`hf{n{tvigNwlew1Y5iWLs!-CZH@$T@jF{ASb`-K^m(oJT3cu<j-Hpu)o@PADh+M61)(=6xZr=XeFH?V'
    'lXTSldA5VvnD?&5CW2MOk;GXtk#HOqbYD-@IjTldn;lWHyWy>=!^a?E_NI&@Gix0WslQr}tSG8}PPr!oAP{16+FfD2k5DSc&2}=<jXFsX6py_&c_&*Lj8K6xNg6o!HyB66Jn'
    '|h@Co`Jo8L6dtpJg}I0Y>VT>p^HN|BfM+locg2jSeG#$F~n8Lz&1o|_d=stU$~?Q4IoR+WLi;m#=WT7e3s;CMCYy7U^tLY_-=u_THh?>^qv;!LZ+sv#z#q#ZD*!ceWxDf^Z#'
    'a38+8+#jRCtPoF=Ng?2the+*izpLVilSP-CMrYIvF-Q#o}#kEYdC!Y|F1XDq39wBN|{<ZCIi;Aj|Mx_c{n=|w!x(xC_pj&2h)b*bvh`l5vu>uUDqv)5H(PXBL}Sb0AWIm*<Q'
    'Vz96SK#QRh$=@!SyptnX%U8Z%LM!+U;X(4BKB&ffmF#NLFghC{<}E1#)n2yQC{mQdVWLwBv8ZRT@lYeo!Y4|-rW0VT{mpvVyS)`XIzT8R6h?T0A8BdGyTM0@iC3k?O-9Z1ZO'
    'w-f+|>=y+0+9h%P81H(3|lToZO%zV7dhX7C4VoUH?t)s8;|QMJhGQ%sNCzoU+Tc*c}3j{Q_kcaT8N(N`n7xQj<&qdCu+5B4uJtkx{<BXuplaJtuQfYOtgWLvpRcb~fsmFj8q'
    'pYuEsIV8%TJN!TX}_Q_ylj+(epf;c(1&3;~fTQQ|}kcSlVq9{@gEhgH8uD`f2E2nKL$+&I~o)d<3euDv#?LaBK2e!^zVsx0}{9@HUOQ3&Cx1W=^{O?TpdsV<`cjw$oUMKli8'
    '6Yf|&co!@M2K1y&kEP-;>v9&Z^pf_!P}_)@IKw7w5P@kwdKMpFDzXfsD$$B=w-%OE!BxJ^<(x|xTzU@q<8yH{@;keAn8lfw??(~4SQV)ym<#R(grZw#2H?j=hwVj(KG^Pl7M'
    'Bfb21$hw8>aCN<vfStfXXC;vnTSJ$yn?q{Oy(hZ)#vt0C=<?6i!M<14uf1<!rMU&qZdwo}OsoH{P15qtaXkqylSpY3{FtfbnNQf_dn!PttfGl~=c?aV>ox^W&VKrJOKQxAOt'
    'Wzf98T3w>P_Lbc?i6saCBL~lftU&TvyXP~=*|exwS+W@7(z#--ohvV&B}%&37Ke8~Nn<-=78>SmLotFT;bryb2gQY1GJ)~X(aC7?XD>)KyvBYMR5U|`q~_TBeHoT4CqT~cb{'
    'MA(=X$M$3zRqFiuT~hCwh8)=!gqauRRI!%#{}?*G5mgs4gTvl4q!YaK}_LwVTi_*F*1Q;d1>4e+OexqoP?1Ah1RgtM!Z5Xta~X5#aViUmhKs6Nz#1aV)fsRb>`aL#|J!?hPe'
    '7PlC>iS;w}K)_}1(88oy6MRf_9&cW;whl4yh6TJ6_l+9H31@4tR#s4JbWeQnUwhN$alxhVkEmz0NiiEZm`Faog?4>==a#^6mMnhGhmeir~cMYyV$*kavDhRo5UxSB-#2)DXz'
    '=jx6BFn4Fav9ZVA0QlUXA`Pa_@jPnK#W-X!-f6gnk_+m;HOw4f-;T5>VfIBXcN!j#>2x|#J$oU_MChn%hfwn*zz!#{2Be`%dga%u!Abf{2)xO!BwzI@0!VJJAJh`XeVr_CbR'
    'TpY+sKc-EC_Mfo-7{2CaiRMR~aN52<`i=h9Cw7ttiCDmgFZ*O_VUJm0VW5G&;8fH5nt584^MQ#P87)fJG-2hg;-(xfJI@44No<MG;=T*(qwx7KDjb7N5i{Be3wh^vGS$S3F`'
    ')?1RpG7hyan$8Swh3YHk%XXxT>;7Az<-J<e$*_KtgJF53zO<P&{S5i$e%j^K4Pr}>o$bvz{(Ewrvhe1wUpSo6R|w+R&ulqVTc;=*4){32$6lDU``lxY7ajkt8^xy1d?tmet9'
    'bOx>E8y*SPGzRPLEq_j$v4-&f%L3ES$v#@7)Dq8v$ksQYpM9W+e%EX!Tp1R1?V01i1J>nfG-scRAZEgRF!{M)u#d=pl^04QGeZF63Uv6p62NcUBq0a$uT)KVLD(%$wBvd=?='
    'mrB!=Flq*0eG8BrBcg}&ZidaoB&j}x$k;wO=B${A6zU|b;YQGhaC%p{B8sE>8`@Khy2)$_}4GMmMH36=xU}V9RIR@K6oR|}sFH7qW!DpMX7J-*+mXxm&E!5aqV$^Yaz$J>T+'
    'wCJkCb(+HfdYHKAhfXy*jm&kpG($4>YE{SNJ&D|pC<~eM#-P5wE(y&vq})wt-=xWZ9J3}ZVCKm9`lR<gAYZmEVEk=+CQK%_IEX%Sz`-2iy3UEMyh*oCW!$X`IiZ-mV(x<rKm'
    'uo7^Ia1o=Y%>P`sLm0RLQarq+f(4CRfP{OoZwQ1%~9-);*0eN~MMp!6$x$!Lr<knMi)4!n(SVb&g47&dO>7+qZUM+%=BxW^OpiE*6!lm#(4yi)v|X*?LWCi|TB^R-E+XnGQ1'
    't{gtEiQ#=TP(X&P<ejLvQ-E(fp=zL4#dA9?I|L2VC%%0GJAxID8FU^$!3qtXN84cr<cyIzCK0agP=EIhh25ldo72ummw)3gA<ZFkiTD+Cab9XHa(Zabe|S(1uh8y<s376o;!'
    '5D6t0#Dp4=|J_00=-!PO%|D;2k7Hi8ekK99P$RM!kXW4H2(|PpisqS>aS-tskOXsRvId@{NcxniY%-;R1Cmi*4l~`RA$k;U+X|O4sjK45i*m3!el*Q@aO?5`0Zb3>|HX@d|>'
    'ukeKCb_4W!j>G^a<N9gEt`DD1ilg;Nx%^R&vO^pqvx3K*e>V&p2Audx1(h|e)IZ<zeZ!T87t;g_mUfPWZfM*>yEDX2%nRsqH<b-BI`krXq5$G)O7<=RVz9b>=nd1;}cxH)dn'
    'Jr2)pzS|1E_BS9S3C{Mj~B$xu`wFn6Sah#0`9lxLzNAR#;MjV%qwb9ItAedqUH5unm1w)5{%I%*n+!kF7)^)R4nmy&#0rLwcCtm?*V7Q>^skh6bjLi+g1rdFcP!~a5Us<F@#'
    '>)6U>!@u_Qgq!sXF)T58zrMK+NwZG0^vWcM;ZmG36rK}~mme!NBzZSp%RM{aQi5M5wg^1C^w-GhBKB%Li;i2C>Nm9S7og^t-{nO5l$>xk=exqNGj9^@&<G31pG2MwI;wSZ3K'
    'eoJQ_?QePlzG$C8n-#0wY@uA2MH|M}nSF?!C2XoUZFe=3e4&-@_G9n7cu^9RXp!U8atBe@v;v%jkO69Vp*9kOk-T{=cw?1xl9Gr#!nu_|&hviBDv<c|0Mz>#1?iX}??FbYn+'
    '{}s@tsTSRm59MRDdf=B*Vq_{gQz8+VMROOlOw1pRmg!4{`T{*MN!AC`cr^;2IR@<v8<8+!i1J6ZlTVIZY=h&=UCxxgUjgxM!^PTADG~Osac!wdN~iT7}9!-BXQ}ChUOSuWle'
    '1K=WC)%Q%7|nK^X8w<kxln#lIY*&lP4SG;>gnX0zpg>sdM79Jc@<LC&wg77;<hXyHwXP)GZK@quk19D2sq{NnIs*f*44Eml^W1lV9p15v#cCNOaM)ZO<R11bRUI52fn-JD77'
    'd;Rm%hT;0i^A&v6EmN-#ma+8-To1S0YNWnH>4^;BlUz0c6Y2<;X+t`%pDy}iFf9`DyKfvmvJQ8*&J&hT4fmmEE5)y=T2wSDW`&JNm3E1>GnER+Z%f`*h+(7CdW=XYvzL%QhE'
    'l<l<!q>6V`ANA5B&4j{hlnofwT(Uw12K(D)2vl!k_wGEd~hLhsxkxljxp0Z*Cd$<qzF7<){txX;!I?U0i7AepToyQpyG#E1rupc<7^ZI)DXhk-mKHuWiFOaZC!5CTF1UOGD+'
    'gBdwrnSHthrI{b(%g$a&-3jhSCtl+CK=3gt7csn9FT&#EWW6Lu7Oyg9x>9(s-!a^NtU6--)#N`4?T$kubsak0<hbLwYoXmu6uqrO`C#v>gx-7FvemXv?^-{Bp*`a;nr$&E+l'
    'JmcjL^50wyj{ab?E;;IYe>Dc$I7tW$Q;{3tl^R^d<k2+u>vWP#q2Zfp;SOd}=7oHj4f{X3p1jhXMj}!S5_hG8U{!wG*ytD%eSje>2Y2za?+7P80`V_OXkvz#S-;4<e26HlJ0'
    'quZyJ`*^&B0@m#zr8gMCvok7I5j;Ze$ez(-uC}?QbF4fXmXA7t4pvcOqt+J}?kOWMnvL{kL?<APS0snfYXeNj)qJDE|gq2MuJNb57`xw#yZ1cCQca9=udQF((njT`dA^CP~2'
    'HN55;i3du4>wfkWoC-6&_7%+pArB4uvZFw(ZY4Un9rZtsAY~|<)W~yPKQueS<o1Jh)7@(ra|krB^7PO?z@>SjtHWV8cKB2P3A&_aX~TAjGvi&+!clyl5`Nmhym7lIiT7Y$!n'
    'xcoNIJv&!m&ToR5-a0$#Tt&b;;dXO#ynJ5$!vRJbm#qBhjOz?@ul-;8nx-HIk+Axh8_%)U2vK=R~Hi82;;Q`<$|xHjte-<4Rb4g`0AxoCRTz+AtS29*b;rV;X)TvsmKR1vC#'
    '6(`Rnc?3>Ve~-8jJAHhA6h5@%oEt(PWZO?G5O)JaxsK7_r`Hs#?$bRX-oD^~Kg05nkSFO5%7F24n$89yB3t*9VKLV3NV8Q?-s|61sa%xaJQGEefA@4_D-DV0vSCHG%aHXTHz'
    'UrSf@|xc7_%-AiE=@|8L~D~Z0FR5k^lFXvuR1lCfZmPP8sj%=RH;N@lxlg1`D3iv#)xC**ib5AON{!WJWPCTBg4BJcAl=gAr;_?3?UzlOKpW{)g0FM_UbrZLSpfZlzx8LBnc'
    '#8>#n4#PH=cTzR)D{?{N!#=e+OGjd=U_?E*@xU|-dpP}H|Uy6cXgE+~^tFBIH!zaXJI1f*@cx-I-@Np+1;aL!r_`!I5BG}3M<7)C=fesyvD%c|$3Yr4cHQsq(W1$+aAv7NwP'
    '`KA<0mckwZSE!SthbZb?>*(A3C_1gPQm-yT(k*?AW8kn(Z9Q$+8}sfBewp4;p0C@9$(2D)1cW%jsG&(Ge1S^|KK1%A@ZJsfN0u1)&Yv?K2yug7U|pu;(K;`^#tx1L3@s1+qf'
    'i4<znbf7rh=G=-<zaEJ3c-%qwGHM@J=CpG(>h$Fn)cY{^0GSL%a$boH}-q;imoDZ)J~oPtMy`g<Fy*|LE!qaZRZR4;cZOTFhqFufk<PMk<iQvzj|ML&AX%SC;%1gL{o7^M>!'
    'En<{)L!h-reMENGiW-R**AvdpE{l{)AH*c6<S7l&?A(KP{?)Q*+vYrg?qXHC1nc$;0Z*L_;F^>(H7ejSH(@KP_H6)MP7z@~gj$tggY?UU8uFIn1!<~;Pn?xfuKmm$!H#A471'
    '43CD8y2=#}W$r`QtS?RTT2;;{H3;Hb|vzoxW>h8asl^J4iRrBQ%EnqyY-%GV$8GbSkoqlhDTD{yWJ&PMbN+tA`fR&3CJ@L>jv^fYP<Uhvs0|zd$@XCg;v))&mHYOa3;SY1On'
    'FvHbS<@9h<<${0{_#j7i8b3t+;m^oQF*CcH4*DjxsJrop{mVF@}<Mi#1qafZ$2TAw6{iF~Lw>PGyvwq6$`iw=9q8~5Y;lFF-5$qP?t17c7nrQ`$89Xs((Inia)(8loQIaFU('
    '`pcdsq)x8%gG5lYF2doDoR*bF6$JZB@4SOO@KjIGpuwX8aX!FM6)&HdjnVzeC{;DQ1MvdGXb8E=NgGiNs@vS)i#&*;ZRjdsFS4n#!3!eucSuUD?OwkkU_1KI@SiSd1%u?;;P'
    '%_Cfw;;LW+bsWI)_y;#MX?gnNfxS}~%up)lql#&E-1E6wULtMufjW4%ByW=~LuKVVoUrybI(@`kclY<k1RY}K)W*IE|jH~b+$YS{^%Eaod<X9b^!4~DWjGk5*xCxSXy;ha<P'
    '{)|qu2V-n6X}HL@R`$EoWUAO_#8jCm&!w+K^^k}fm$FPClC;G!nzDd0zA{A4QiKZs=DDqaTDtv(43ETdhsuxvbeP(NHGO)RCG;7k2e5A;G0p_ANJ2t`NI`UGUC;5W!_4&ySB'
    'xZBOnNvjZ55MQ*QE6HV93j)occl2j%kDxrVcZQIQ>;%3RQJe(e3=}DTyAyYk-|=Ck87DZI)1a>DZAiX}!D!*%0E+G{F@VyBdj<E=!RvQ=D@LKqK^@DDqB(Al$P4*w@Y*%$OU'
    '5K})!f@_9hiGwu=jWEPv!TITU;Mn3*0RRhmmZ{Q|Tb}a^n^VN+U<lR&qZca4KX)%NGeZOU0=O}PQ2F7zHArx)~VI^@{esnC}g)Zh61vYp86Y82-8e*m-)3o;t3E`@mrZN$ZX'
    'GAdbveQSBGJb_HSYq589;|v_UnWqIejCOzXb3a+C$e$G*ME0r@YqK4&XT+cFwTJ9|LbhqO9C}sLQ@<ew_x=<J~y|H!m>DG=2bx_k5fR}%Az}r>4ba3urK(wapo}DY+d#ZPi='
    '^*Xb{nFty58v9Xj%EF9g{rM;>iAEjK;rO7ibz3if1SJf|57r=VtES;z12zi58+^D5aqZ`4&mrB^FRhSFE?>n-|hqdA8fL9(cx(1l(R(+)Miu-@53Irdz~42Eq)4<n;Moyk)k'
    'ZXB+mEAW?|k~BhwRnzBW^9;8@@sc)x=T{1pE3xHZIyq}LZonhxu2+R4nNV(Tk&&Qroo6S*sf59fyV>P@#`luP$3~kYLVopscJfKFd}E(O(tk{8bwPH?w3{c=MP`J1DogUJn@'
    '4!H;}y~<##qw;^e4q@ySL3x7@b2eIg@_uANlUvh!e0$vPO%o+!YVkUqrZET&Bqy70=$tOW7o0QiqV9+Vbr3)Ti0NDAy|Qtp{^+12Rj4`D?X#Xycek(nb=4^dC#|ae9b**fYg'
    'rTJY4QzAf)}XB>+MF{-aJEj%#l)^aoX(>w8|>uBaOaK!vsrAx~M)1|HuH9e~by0Mu>!t6ZAhYYb}(izuA`5GsfQnHt^wRGB;Ew}!514(y!%zZn1a~b87tOjtCu{fGC@CYf^K'
    'YLYuA*dQv*?AY2&=fBw<j^_Max?txp~XOd<;$!2<vh<hNFF>QvZc(u(_PDRF}NpFl(MsjAyozMDe{WB#ZB5MI3t;dmt>=Ncs1<<5327uQJDGyGZwYQ=U|)^W29-~2ZlN|e)4'
    '|?VJF=@jO>YWo0>~X<VuxTm6>om)tJnK<cOennoFB}pXF=<^;_S}IAy3c<Uz8W1<N%=v-%o8{y>@;Kdb?o@dJ5sGU>Kdkh-yr6Y-4{CdxArLLB^iZm+%vj<N+sIa0!}*l7i*'
    'NXd@Os}deP%Kq{FCYGIOzJzZ92DYmX;$@l6muBSORDQ$ew7)+;fI*3QAe(z?2%av!goq9teDyrpWDRIM2SI$wwc@~~*IHw~{c6na59iTL61`CFVC)we`ZaXpMCwqtJ0*?xli'
    '|ex!H|f6*CZG%IT<X#3*>~lfZ}w_OYJ@Ne_caowO_4NPt`5yV>T(#8sF+AsfW!pymA(aDu~SmKJ663ZTP)c=SK6yLDC*$PK2TRa?<51(r}Ey5EvTs3XKl3H+Dd>zCW<Eux&k'
    'l@m-AmK4McnlMV<DD@Wk9=QajH9@Z6)tIok$HgNaAn>ikhtLGs%`BFZLkDtygh;Mc4X?qv7VL}X3-@(i88(N}oPead!-S)0aA%_h5Fw{OC-FFpmIa4&#z6U#C&AGGs-QW0$('
    'ODtF{OE}9lbndWDnP9w%92?NC=fN0o_?yO;-Y5R<gn#oaNGM_a9cx=J8UUxh(|n*;4XKz=hpeIZkkuZ{!81dM&9q_m@%{{)XOFtnW3j5q`J3|pMp_0=MIo?f!DFPbdC6*&n|'
    'rWir(>NfKT%EFz`RdPI^<9B<Q!ekcjYe1yfx#2@d_qvBr1Ttv5Favk;%D0-*kx93=Qtv(W=->!S7=<^h}@3G{Mx|6qQF`h1v%l>*p<QQ4H$|4%lU3xST0@C%6?;2fwBU7$w*'
    'Ml!D0$VB%Id3ztX3P~ya`fcb+Z>9$)_l8cpx_q~@TrC=l@ruA$6&|fCHVWh?{!NUv|2NJ^jC_gXz|S8lGuLLSgHnGOKz_429zXPF)y3n|Iyma;ZjeU)f%HAip|fz{DLU1;j|'
    '9mx<8j<fo7WHA<ZQyh+wwMc$pNy6nzlm?M?tp2i|Wo-^TeJQXJVKQYii}eKD(e&0vAj6S#$$JHA*+m`8jyh=w|1ua7K;)ZVdR?HVT{vJ=qPL)&HcXEx-PR(lv}@#>=r#aB~C'
    '2j}7j^Rn6u%9t_~~;#3~~(&a=dOp(`Z$x8YT$fTk}ErwalvDa<AFxSsysJ;tHZe=dmE-^m{4-6JM3)2vb0m2FVX_4Hrh3239Tf5Nf5hiK0X7is8a!&OnEzi@Lf2IlK?mH&hy'
    '42`qxee&#HCBN=i_BcJl-gMXiaWU2#<CkJ6jKw2LU^)k-SYbcm9zGY11tPdveU655{T9gn^jax`Zf#E0(7?rjQvAkxlR|%{7Eoz8F+EH7M;L^)*EkZ2VXL)4Ik?IIhUOLr6r'
    'kN5}wye_Sy+R6Kb9uP@ptO&Vd^gbctZCU-6<-E#H)lFQJM%wQyb7k+Q-fe&dY|*rX$ughtLx$muEfdW9G8%fe1T35#=XjD>7dESmy!i(+SlHiO*^Pa!X}=ny%l=Yx+RrcITr'
    'PaRxwi(SEnccMlxlDFWWGAADN7|lG`K<W`Wt_Vijvxi@=g1e0JYRu2A5PlM1=Pkuj-oIxwghX@*P?jYpz8ZV6BuoEk*snsF<UaLxE`D(IG7syVd9Nu~>V;9XUd@15DzHgK+q'
    '%Z(WhyC)nm(Q+$2Ja$-`o|}w)Zn)>M5ZB<r<>xB(sQ~4-4?iSVlA))*?meeLdg4KUd5F7q>oK`*#52S@8;=8N6hR{T60~9GW@ups-VE>8LLBr32cfLR*~eHLo^cUK*5|OxB~'
    'K#`ngY!+(7UGqCMSHR9e!yDf(#24Oj8j1Arpkr^JVxGam*en0IYP%Y^PT`H8euKG%*69=~Uu<$QGcj#_yIYT{g;MP`$(+`fK_r&4dc*_&L*KuP-$VdeYZ23k4<IMO?#4@vtU'
    'g<87;txt)qLI`H<u5pmQD_~OQoNF0XKq%@OJ)AA%Z$qVs(ZJz)5MyWQs<b|XOh{FDQ2vN;kMD*RX5$)VglA$SQ+U(r(3Kb@PJX<8FACsV1La9axFa*JS2GTnOX;>+NRihyCp'
    'F<E|AX;)9N0c1(6#?#p)*$4S}$x7I=SB+8u=`{5*pHmtp)L^wtX&+kE+m)T0((vaC_Z-=H-G;IW*gPvXtp_~njzwO*3Mx4h<Ae09!-$q?r7o@<U`8Z$P?Pe?&m+@6A2w$l3*'
    '8PqvxeG5@E$1Of1NbG$f9nZesW&1Tyn;l|V$6v11=I*NF@n`%C_OJ8-2XGs#WE(ybeFS(#d^Ip&fmMjzMDgGEY_$(oJ|d^uP(u9X8NUg3oGy3kI{kVKY(lyH$-b5z1&|LnhK'
    '=7{FX6eb*Ot)aunZ<j_mL&$4=T4R7M7ZaHbu(f29|)mw_ZS$51e1yr?xB+c<{Q->|Ll*Kkm{4#&ijdEk_;);cLrZAHiVaQpJ-RRm<byJpFI$hdLoZ1g1(`0o&cE7Q|S@fnql'
    '9aK94M`@L1lNc3<Fchc^BZs0*Vc@xysD!MbnN+owH`|7`V(rwrMT#a6;h^l{|PD)#|8+w#FpoSWjHRAL1N#<zJ7%h=KhKooDT}V)C3g~q#=4pgSiy&rIFmZve0|mblcr0Awx'
    'JrtI<y2C7Kr_B@OmiJD;l3t0f!?cePat83?)lh{Rs5>$M8Sl`e-lM`X4;N&yax!r_J#TZ)Oatan`Z^#gkUUC$BXUG*cs-~47gF-S7%12KG=EkZ*5T@RzXaX2NMxAP)~3R=Cm'
    '|7Hm9h_j^b*P%}xNpXkN_2%U_uzL6j+?AZrZp7x{#WVj=t5;w<>NwM4RE|EV3(u$ta8N{ub_t2YGU^a&P9iE2SF%upz4T3xkGQzNL6Zaj$Pp9^G4-Y+}P_bQ$wPxq#AX#p+y'
    'Fd0ckI^~?U3q;0u=q&QgU1GgE6Z)JQZ8j>(FrNBsFbJekdli-R9(v@uwmM1_he=rN9~q`#5#Szn3tZH*xeZ&^;dUsz0WK+En0kZK^}Ry1L51Um`>FcPi~sfZXeO2?r<=6Mg~'
    'q1nDLo^EO0}9{kW<p~s{+GE3PR0S!X`bBP9K>(Cikb<^Uk*zP;RsxPl5S95-j@!EJQ&`&$L$>6oZBj=(hdwN1l_iXk)SY?`r;CnXR5~o$J}LUd-i>8<L=KwLfm6zaeNjbb)V'
    '_{9U+0`#acKpK4Mt`{VSpy+_^)P`{QP=Ny5(PZrfLzzPpwBLY=Ed=#$^)Wk?7sdxs?4*XR#F`OC1+%eYAis=JueMR$V#_GcBx=D3~zD25u@U0bC7cpSSBZ1I(w(;V~$coaNp'
    'nOE?27Rm?oE=$N03ZHKijZ%DPTw?8?6d)n#~jVn(gAgfU@@JUHqvDNee=m@GZ!W0vA(qV?s+CJAEB;+n{(8gr^YK_rz1%EU36|AQ&cw14W$Bnw(8*7@dz$^s<*jU^QWKi4^('
    'ue;l3h~HyFDklcj2DUCC^kofa?*uL`Z}8L6Y_n+)i=;;KC#L4!O0xp_oEv0NK^G%7`ujizO`))6lZ_Ux~Y1zVP3uMuUvlW{9X`}8Z*TwLb0i-^PeY)O5SaWuBsLr$<`bG`06'
    'O2Vdu+G&JLrf2#5ufF6GVpZcB?zD7aEaIS2o*<k#79aWrCCVvL)k4K6m&Fd9NpR8#06ul<5WSI`o0ss}0X|AQ&;U2<I;zkO^r3=JIsOV-mCoGPBZil#O|1R<?a{OaONEnlw<'
    '5gMLsp^jdO6~k%j5GJcNW?LUEbeyN6*F)VNvPiW&KFlWi1HgQ}4HPGocc!Q)VY6P_0-5UU-Oa>bW?LNyKma2|`C_deQxpvq?aIUzSRma#6c)dhm}vwMK;dlB8mgk&|NDtt7T'
    'sV<DV1W=5R+o-%S9U3?qJ%_7Ju;`AeFw6^6Lz=qYDV+$YAqvRTlUH5z54wfr;tTu#+rV0bz#p#=cF>tA~cqfRt6eFk}>w7J=`qc;ag^^J~8Mkj!7FDJquH~9c2>mLGP{p8mB'
    'Z3W@yt$g+EZJ^nKp4dI?*AN@(ytTl(M5gSV4avNG(x=+MP3=!k82bxNbPBTnr#zJFaPO!x{_cENq!|)qj&j48X7Yjn2di9ZfvoCkDwjtcAmc$A4c&$niMO+5%I;NE4IcyGBi'
    'xQNo=cbZBrsK0<gB$g^B5_#AlYud2S7LI=M6=d*h1zn@1JBhjqy>=_6<Bq8);SuyszR#3<v#M)84%z=RU{9xVJ@*H}9_p#Uu7wu(mQ=Egi^Xff%LYq!_#@dk`#&*#%v01zYq'
    'uQ%@w&?O3?JDd+)nlXBwD5BRFw2`mXUEIKiqFLrq@W4{!rJ)|hEv>#vn4*6Qm9roGBi}EX+C!cve1WF5JT703Zt#aQIZmJTN5>poLyVASW|?M1heC-60+;K`qw9f|K(b~z2a'
    '!^@-nb3=^78aA9?yp*sGe;~$uu~uF5O`ySaEH*`JZSSj%hyH(VlAW^&O7nn)>*8l@T~ZCfD)-F$N)IYGoL<UPa?&QR_iXiKXkDjQ5{L!6LjM5OJOJ!Bg5AF~vF|`57zfR6cS'
    'eiVyjkMgKK&3$MKoyZc&0>joE^ZD&}Kc8OkGlIbUaIbF*328m;V87o?2=dV>XlUO?#4(^G}g2uorH)Iglt=$Damu-?VqsL0(Hw#5F2EqE9@?A!ldm<95NJ0gcrBDt<cXW~It'
    ';xOLsxR}<XYt1{B=<G;j<Y-7Zl|8V6yduW1um!lxUO->@JenzYhpeFln!SEuyQM)uoKsH4B+KNKAvX6tIu@-<XYfdoBzB#rO#oHRs6i^f37s`Vdulo2qp|A7_rIGG?r`kGyv'
    '3(Lk4Mr->2y=<@T4;()BX*v-WQso&7g1>?QR5dHPjv*}dS(a8imDIrv8qq~E<5lxB^7@kamumWb7#8sCc*Zc^g?AUfru$2hI@ORWti(j|><mfuMmE2Rgw7>;@iSYi%lT`Zoo'
    '19=>e&3qeUtZ^tCHPY$KNCk`&LVO7~1Wn!H+XFc$Zb?v0SCRJKCKQIlAdKjk6U;|XhYJ3!{xpXmr$ng#UEsz<iVoCb^_$~`%xIf=evDaAP=D9QouZ`Uw$*J5kTU7j*fE3Orr'
    '*AJ&j+D~{o}dwE3)Q5*)Zfgl~;u@lk<6>R!xFKB*1}R{IZ<CU~jtPFqHy<kv(hQ^c^!ZPeUE~_X=20*DnaBhnwO6<BWS$ggt#2tcsqcQtxP$IyPT@Cn$Y<cs=4?qvW<kZ%5M'
    '&SzT*TPfjkMk(yr&GXNbf+7q`5@BY)=KUl7s-Ir%KKe|vQXXj$lJh*=Hs)1o|;T@egm_u|GTb1ov7h7&63SzELfZEHUS|<YjwtHjOD(s)u|6pwA1`VEGC)jt&QW|%xfBC?vi'
    'i#U<U-T9S+qF)u)ysK5M_1_o&esD1@@HkkJCzJdO$s+TRZzZG9kyQ=+D2&|rUj?62a2``%CxiHu&-HaN?WZTSiTA5OyZ;Q=DMTzw9oqz>V(CApO{5lwU$l59*w3>=e*xG$A#'
    'w0ni^RYD+c}JV-;{6?Za|dq>c935YxzwRq$LX9b49~(*ou{BXrd48RF@M)hdb<`6oZRpafvCfos-0H*ysYY(p^*MYST0W6ytiuL;2eW3_RCE%!MS3WL*INic-lSwg)KmuW^a'
    '8CawZaQ+A%Vj>LIc^yOJw9H?N)BeaVoRr@*k2n+?9)Qm8L9PlqYol}>+Jz&qM&JYO3E#N@Jw4dELntvf5I_27^txU}YrPA}*MHY;5;IJ24m4$KZCl}$QXz;!m1kzYi5KR@=O'
    'M~PPo{J#k|9`_thK93;!tkKN>$3g$_HO7EZC1L)1C@vrOx*DSB$Y}%n6g%za=_AuieX%oRSG)iH#45{P`$@6ib25IG?_%K2HjU%M4<F?}W<W{5$4IX^+WtSBs@w$jRl#@^C)'
    'E$aDXW!@Q%6p4|r}q(hJ>ecE;cGqg~0SWV-7QH?+@&9Ie2JAbFdI(HQQxq+3f&{VjILC(nvzX1pGZt9vT@vGIbKe2Q2iORl$;m$oj1EUFkKXkf6$eEznD8CvmWAm*VBmSD3z'
    'D^sRBg(g^dGv+fNF0$pIF*U1v9l22OeTxx#h}2ln977Wm%C(uYui(EdO#$eGeZ>}RSNhKR&x<nFgVuro68SG6N$>Z7ga$1L&5uS<`~L}?2(y^!sMC-j*B2Qu$Ee|aIctBz?O'
    '<lzCtNxuzUk>PqH5oNhP6-UNkEut*?Ob_&pC;TTM^S*J18Hb<@o~5hBvwNMBj1esp-z?vAQ^V}tLiQ4)C|9V2PB7I(<Y($wlf)UZy!z4Q4orMOiqfj!R~Ez+to$Whwm9!QJe'
    'xy@NrY)u@1q$i_B2fmZpdjSgZ%RdScwhrGt`OR&ZD`aQt5uKzn*VVJM3<7QM4slAf+<d9DTejX?$@agA4a?t{c$!J1KW{cL&*QK=S1hyR4^lo$f%0{f>O?&u#Vw>US0oKtRA'
    '6v=7Q$!8u$gT90N}nZL!c<XC(<aLhZd{N6O+t(iE93?3S@#(KNHK43x~w%ibv^CpL=_xKb7o-JVJQSLeP*<NV5fsRsN2vD}!N{Lu!OTjdKK?AEs%2z%~LBk%hx(C@&GX?>&a'
    'iq`GUQoFeuVR3q?2`|bbR(XI3W_}E}~a;zgqV0Ak!(b{OMG*bOknwE@E%GB@_md7@xRhU$$fZ#{f88UgMDTn5ysx%`<$Fk(>5`rn@quEzkSo85l(Ap={!4n#yBaoimjU$uQM'
    'XP_wF8kly;f(s5|F1jpk^)e<E1j_OdkJcWXs>3L<Fg7zjsvX3?|;%GWrEt0GHC}~Lte?hl2a*^lN#0nRaDSJ3gb}LySAVT%xWr!$Pjbrb}k>ee}P1X>4%f)3W8t+H>Wf2-W<'
    '{k!L$MQaP5ew8Epp_8~vC}@{!UsSu}nn`woH~4oRni=5@mm44FK8jWP_uG4gi5#6F~FOd=Mtr~KPA@PISGRsuD!B{tuIU)IkzDv)GZ4p#61hMv{JzCLBx%8Usryg+8Lx1(dd'
    'SP+INidIfEQWgTqmB@l0Ak;q&U7hahdF_Uo829!NJN8$~yd&6}FgEvbzp#CO9Z*lkN&3IUYpX(e9kcM#ZlHy41@SQ^HQ3L+F?&XQF(WQ|L{6(b7e19lhB4|peW^K&l*Wq$K`'
    'M7hfG2^+w73%Z;FA+t|KMGja8IGvdYz#agEHFhS}p?CeS{iJW4En1m=pTqJD9GX@X0E6e3#|pgOhAEUXc>ELSiBdXRJymi6<eLO}NI`%sE^>xb_GtZvG%DHE@f<h6va9yDC0'
    '_P|I>c*aY63>oA8m1P{Nhc}9rc>w?6lk<<)ze?8@Vs2cNLFxi~U;2cAdI&UGH|9~QL=C`<idY1M&XTI^4+g$<wC7jgqdozdy$$kvJ%*$8B-o{x#-&(Tv+=70t(Uhb21~?#IS'
    'dI9%xbs3-hipP<vYcU6;RXr~=WLU`TJxHu;f_t|X~;xpoG2u!ZYlymUW>Gd5>96}|2pQer}2`*{kwe_{7ys4xIOA82UYF_JjH$^cAY5bjDcG2>9DY!r&s`weeU$MTiLTZYh<'
    'rfeCaI5enE3qhnt`Eq$4iE-!52w7rg9oguMp`eBMGTv(0}?a=Ibpw{>lc$2S8e^fptiuaF!6m6|u+le$@iznJcywW=Z0YfznAb{51^LfWAR5X^Lo5_Xd7i5}p$H$CRjGVwvn'
    'cY+A**GpDi#<so)9-12lWett;wd`GZDe461{GgGkvATL(PT9xVFtj+ISwHu3ILK|qiIWQ}q!<~i61yO>AA-`E#&<t_e#sknIJVV#Kn7P~{xc2l9RT+P?j{jw#+eNrDR4>_Bd'
    'DGbEOTp*|2xa%X4!?eCYrr<k<POw8=Du<b5+1Fso+|cwp23_9G&7-c{NG>j+CBM+;(19y!`t59OEw!t;gZlflVLh-C&+B{XjeSNtmJ*2Jy-Cb1L34^@^mk(LaFws65yG)P3|'
    '`0Dw}D)h?uf-KD^x%gsl@-xscc7~JxDYwiC<)Md7B8<x$lr@srarAF28r3g2_YVdb`i8yz)u`2`|1Ues9&-?2DE+u=~Fw3O@n_>mYSKPHBwr#c<^(iV}IO#0gh->7IYc}|hM'
    '1h|9#mLb|h+qcPAT!D7^CApVHuybioS|r3Fkum}hRmSJ3%JFMoW*7ibzAFzu*shteAlmrO2gYPNpdSB4_rIvs=cG!P_igT!Mc6J5@Tp*90@g-`PrF!#|s@stj$-6t+>N+IW-'
    'Yi=#8t?Spyz}$YY;ancVQSSzorQ`&FNR$jM&yAMJwb-aOdkxdafyl(i7vx_a=Y>2)MMSOpuzuZ3BqclBltLYdkH5tQQ7tXV+qP_wy~*e(`@Sgq^9qBEIPgsoB2VsUCIN<7w~'
    'qx0w9`l$ezTGI{OJKT&wA~=q=Skn0%M$C0NgPFhEA--d}9Y$4=S6xv#?uwt%PXBXcZ(!NT6IvZs2g|L`9y~EQSVK>`V9-BR_>rAc`W}u{+b1N`AIgT;OE2up-zl~~xYvE|aE'
    '-FPs~eC9<f)BWe?XPKyjHNGrH6m3H^y%{Q9i4mr^b)(>AF<^SzA<xl+`s+p!C>G>=_VZT}OS9<XHiLiq3M-TVKG1BQD9(JzkEElcukTY}QJ+dV8xA>OmPb$u_8+B>#jRT`5S'
    'x)&xBK4Q?@aLiU#ryfQBwtIA4q_Q>LC49}I#Fd;A^&Lu<gS*TDa4qCQ=g0q+@NM3Dp|HrX8dizT!xVwHJaLo1~Y&;29hKLB;X+UHS4#BYQLw`fpERGye<_{9$OTBMo-udj-e'
    'ds`hFBCZR3@!TAwJcbyzqd(`Xqo4-K?cZ3P7c;<$Pr{Pb)t1H^C*9$kD2fOm1Hqv^Vm)x#CPAtr5`JO(pdrK0i2a%ODd8b)8M8-lk?#=N?b`@^%>=bhKg~a9oPHtCXh4qR7z'
    'aNQS~SIEqU*v>LYnU)q~-aHuP_QO_>5<)$Z9JRTM>qp`H7k`u<K}8y~|v%$44IWcXu_A20A-+!$ghUJ=~X9C$gK1=-03b3WhksVgU-`#fj!TpRg-@ryC18el30LnD~rkcWtF'
    'QsCCEF6nc8f74%fzFPWX$wECSEl9u_(!MhxW%(7D<S6VLU3tKq5@%rAa%dXG)6b<1G0dIJy9EFY{-_7U+Y4{15&AnMfM>&-vN2isj66ZdT~$b2oD7MBA#<H5cYOL2%-Q+lt|'
    'JR5b}dZEPc<un(R=Mdp++yDG)70!zwVyx{T>IVd~n2;@MmTCA^4BCw!Z{76@H!x6=4p0b-*~VZx(k>|9~Osnywn!B{Rkb7hQkm*82s52oBLgwJ~L(ZvlIZpITS9+n-}aCS(-'
    'g{J53LhM3A)9oD>wary9sPdDIOE}fTv_lszJEG6g!bcF(X+GxpJQ@GK5{dEp{_m&{(Y(yI$)FOox_sFdfrvd=ao{idx;xs$*d0NE)Dso}I4RS1P7Q#xTb(B?C6xz9?ikfrFJ'
    'OO(;^{z7+4v{LBzhD4Ax;jmOKt@?iir8vh8kaT^;T7r^-S-G41ooePaxCg)pOeFtvv}uy@1cO0V5DCv2E>Zl?*)J=0)kS08JrTkzeX~D8-HFS5IN69Oz&D&Vci5G+i+ZT>$S'
    ')P3016Uhi3-3@=P-=8+K4>xJsDo>#LBc24-$RjR{sH=e=RWnE*0Mft74<Bw-Mki(mfG97QUW97MtnIHB`L+&ASOCI5{yjk`oN*Lp-?10`FKA)2%#1m1@SvVe(~<d6r*ARf2+'
    'y_-Q@+B|$f5t+P|0UL!X5sZhBqfm%Vdu*0ZLRi$1|Ba&~A8F$T@a4M*t@)K;YmGHdZ%6w-j4pX_-yYTAqi>KnB4i9M(SGF=L}eSkyOCC%y$Go?k&#%UkF&$&X1mF1eK30B#V'
    'mYH38=;d`CAOSWE1ITz|~`T#FDkC2WZyJS<@tIQlbF--PmDH)`_lUAPlzV7Z6{#ozQ&;ETg_h;nF*M_F<^&<~1{3^JzLf=n~(eU0EUPM)?(fSr3^C6H=ATl}wFerk99AJi3@'
    'WD)@cAv0n1x?$YGO!4r5azJ9!6%wkjqJIG*Zew;B*lZ%r#o=AH4zzJ=Y)EXV3J(1WZM>=ejUJjXlUMU=tZjynI)_n*E#x_bKq1r%tNP;ngeYO5=B_%gi{1eNq_<Qt+scSzUX'
    'H9RAgn;>y{72P}8Q89XXga;tRw*G)i6_s=gzR&R1VKWIpBX_V2OTP;fhwn^xsjFhd>8*$DD1vhN|Ahm7zvK3LS!3b3^;OxT#E#OXdCMa)lP*=8R7a14~b$*$z6;heT93Y=Tv'
    '`%4peB6DvFyNrr6{HC$CEh<{r7#ho(<z*Iku{fz?n8@efTiIXjyxG&6zzn;l)2RcB;s_42WCxn|tpq+z>nF=dA+I}zPpo!C<DD`p9MlTPFeAqPV^KhPK6MA+_9@Q*mC4Z<h='
    'mb^B(FI-Y#{--f>{cKm6dc#Y71V#DgdB`-Fd+F5^Bh=a0`v{%b$6Vn`lltm%P<hufAL%ryOaOQiD2_+-+se^EFbsez63NJkv_c8<toKPj15)rRsPIm(GI`84h2xBEsaDb0uE'
    '4TtAC-C-a7k4lcXn_!_J4-bqRhJiwJg&fYPq`UNUopvmd{<m*Ptm#e$GS`*^eC<d(Z})2`1E{;EiC(`fP+B;>|iaZod^;BZ!2=1SPQdk%G$Ki?84X|Ej(8kvsRNwq3-C3KWR'
    'O`>d=*m`n{Y*JivIzgkd4UnaO7K?gf)v;HlLku`)1N}4GM{<<7YICK=gd>E=Q#p{bQ$fFPy=95S$Fa3J`70ZLk^hK#XCq+FxL#XF+kW@<H^&LZi>X=K<>K;v%{C5$DOa4aA>'
    '|97kzHVpn3#!Aqkt?bWVWzcqKJz5KqaOMfLS&(-xzf$DpvdaNpN=RMd(0al@^alPn><|%+r2TCWC^VgBZ@!UOuW;7TsF4%9wf4yIILqT=^+k+Ljsk|Uk3cagY%CsekoDPI0y'
    '$qFboGOY#Hinl10Ty;yJ>bbRpDuHMYJZFrlQ-B)b9xN!s^UMRyk<2~Ks@3(|B!TkdTIakC`lM$X8vVmFfUg`F?TWG{Sjl4V`m`PuJ1R^^5}DOy8#_Z2Sjp9S*J9XH4EmI7L*'
    '_a%Pv^E;qZNM^;&sE3BXB~1`Ys_NPWEL)QE)^uOFbesa@wcLmoHi<^lGSjs)yvrqVR;QNMA%jbl71)+3J<s~-)H-aaFaeJ3pb}VXk7ArD5sH5<(Q{qDlu4iZ@rEgCtpKKS1~'
    'C?Kn|v#RMCfi`7>pO?=mX{V$dhajq~M!cAA9C3_>0*)(CwXIxhcpz#rl$9_(K-f$()={+*~*?WHQQ3p{I2cYc4dAl?lc80F~@75%{j^g3!yXkpE>v8h%>sl?&tejMqGHh$;>'
    '?*(^i19Z8PygD3$IB|hN$)+0tyl$Gr*1#>xhxz26RdNPtnx3Lfzi(y(hO!_8*J~e}}V_lH24fFuSCuy?bitlHxfYjj8`fnn-&1G#FKXm|O#W1ji2sY|G_A)l1UVA6M!wEyma'
    'PQobCT3jjGbE2#&(&pRt$FKkny*H@>Psajx1v1C>6RFd^1k6Xl;At&p_Bd37#oS_YbBgXq;*t6j5_O(Wv0C^9sISyR9Y_4a1NpI-e1AiNbeMbfGjEDQZ}}!cydSdMrpMC$xx'
    'OljsPpfEx`Q-o$n6gpf8mMyjb7zlGR+gpS5uVu5&UDDiW1^cUH5`(v=z-GNx#mkg>9gD}z^QPVzq1(=BUbrz0j4yiwd+7BO*vTkle}$<+v`v~q5q2f0VVc65$E5+Fa-2OJ2t'
    'XaV#S1GfJG0ulYNgT}Wey}a%y9H%MQxO@QMW3B2!ab1kL2PP5jzCAr;Ta39htO<NI(+9OS_$a%|L-tSZn4s?+5i<<gSSXuP+&aNYcdd*zgP&p1i7)30x<fOMILlQhVVPo1F9'
    'v5@>{YuoUdCfZxPJ9^LiO*NAiZr{7!~53r!37B6oS!O@>~@4Bx|NUB{K~f0v}u9e~Vm05qK8D(12?*d5p0d1O%7OjK&c<=56#kb*vWpLnICjmw>wr1Q$M7t1Hln7R^GeNo3M'
    '!Je`nT>w`Z7=zfA-phL6o7pS~PJjGBnkWD*1D_e)%cE6BRYPnFFk;>cHJvsRCFI$ktc=0j=$e~ZMei03SmN%Cw)VIVRAODM@BKqA`K{%Iih2-O#MPOeeCk%Ij<;8N#S;W@{p'
    'lDL-A?=Ec7@V~WDk&1*x}`19zO%Q9lKuG_FEti2O6DWuST7C4Eu%zBrjVQH0+^Q7NKp#p@-fmUls8#Fs@cf@9=skQxw<x0wEIex1&Ks+<*X`q;=2>LB;-$4*v>hT;`*+Vo~='
    'OTMss}zjAHl`3PmSIjaxADFQF;%c3p`|QyuLyo-rS-S<(vn=beK+d44id1ymeEj6Go>MlPG<ZffCDr{OI<w>>BwVq^4m(2lIaF)-Thq5^9b*;b_Y6CNcSKP$0uVe=>98JG0Q'
    '`l>~^B#)u(U<K3hk{r)Ey|B5uM<(W0qaZZH;d{0-3BHw-)L1G{hda6<VBsen^>&VB9rcWPAr;hCF53@I?S#yzm#vCO4wucc<JPN)SqMf_37+R>u$BpfGFVPoP??e#?D2U&;P'
    'n(zxC1o;Hb0<1qfNA1HJ0-Z^rrTwPfm+tp>mdUViP7eK*Am|JK{|W_VUVYH4lu&-6v{(QHxv+!ps#f46fS*p_6vAo_u=@j_+N0u8321zP*GZ4bhyeOl`GV*nny^j3j>4*My-'
    'bK9j_3NSo?p+P|~EA@&5ow*`zpP^^$u$FaME)!zl;Qs={`4WjTTozTwA6B&sJ&5RZ}Un$}FgaCSRclU1f*%yM@13+PZ)*#2d>yQzZmv`cY{sea<=w5E{^F|EkM!GuDUajbo('
    'wsD>{scJg!3I#S)$)zbJNJ%fRq-KFjqP;%D*Sr3?IgS4E$>?%jTSQ_i@MYkQ`<}-(#&%=_;W;2j2l~<HJoI&F<=z=n@cF#!FGv-O2tnX{BJLiD72<!WmAHY2`$8pjSYx@_ku'
    'rff&^_`i7mE^2Jez^p=;XzhL=1ZU_EwYkW9T}QR~UGB#Ap&F8bgNbN@aPkj)UJcjD8Z$g_G07`pJ5A`@SyaC!k;#?$Yp_FmY?elspPl5zm?fU4zfPfaSuX0OzU3^CN0&VkE@'
    'fN}nTwA@Yz9g!G<D8wv|kzbD$=;w%l(@I1vk}^q`J`6H+98iU&un~5^2tPg82ucjLve1(>fpi+Il({28fZ;!lOiA|(tLOV#%&WV14SH6Ap-934+bSO2=QpM!L4>J5?X_Lb6f'
    '+=8sEBq+G6o4>QES<A!><guLy+PR)5#E4-v}Z<98nu;ux4=6K$<X(4LF<`QXE#u5D65#pwOR{6<j8X5jDv~c;bJd*ra@KK!r|Gd2>D2Jl0vg@nu~k?n}w)o%MDz7V?DZ4CI4'
    'lhB7$3qq{956>ocssF`W-#HN@2n(2}fy%;v6<6cw-drlr~-&<;Q!`~z9F^!4J7r#?0_AF^vfjue&ki!~S>daTdu4ih;qIV3X(HIt7001w2t^C*FuG8lrs`Vp{n^xAav<)s-e'
    'LHdavN3lhv6HCzec9P=GVb849H72f&oy45sV4}7pO4?s<J~3mQ^zL0YAZhwjP!W-byYURiCWr;`%<e3!y~ZrBBjuE@BI6+?LP>~4h0BsP~{?F5B)kmC}C@}SeNFNON_sq0AS'
    'uXaCGGEZ~&#bz)Qn=%DzR>rEdwx_tda@Ev$iIiR@J>tUOT6M>gNn`C<ig5|C7K`e}x5D+AGC`!%@g1p(K__sU((n=La^h3>ue$;l^^eI!td^~^B29AF_j2>c8TCIhjlw+6oi'
    'KQgPrqUx#0vtqnnC~X3GdivKHJUlHDb*56Dd?|^5D>o5KspCm1S(?=0NHYn-w*juzO92C~C_wX8JIf#<m9m7v&=7jCzQN(0U(mmxnEtd)xVzq}GpZhZRdO~z?}t~~^D#g3+8'
    '0qeF1(L5=K121oRIq2_l+D3SkoDQ@jOh!Dw>*>fmkAU8+>t)xT65U`JY;Yu>;PXb5arkmzp?UG>`eC{FI9@LDp8NeRQYNlJ>Ec4x`kw>$L+D(g>itCL&GS^+Vahg-{pnal|C'
    'G?U8_8Nw27(lR0-p*q@5qKi7{=^P#V7s^tdaOn%!~uG%*eCuEhov*?jpYeM1)tY|_KP<i=^U%5K*+O-5_B}wN)_+|q~ZC-Y{)j}Fgj2cUnlC>nGR#@wpf+1ED?vOE6kq|9=#'
    '}uUW6cYr;EZJC5q1~xJR}r!|Yi{t4<9^p;WO^-kmbmu$aULC%{H1TEQ>%wN$#apx+W>MM4eLV}G;Icc%{hT<+$6<y!Y3qc0YVDzCxrb5CnavjY-_VKZDm`c#lbLWp7$tTC<*'
    'ansx7}TMl|C=I7&>8Mg-b;Mu5TFUja@0Iugqa;nuJFFerk;^z<;fzO5!3p`vv4HQP?&20IZfzUL|_-O4*do0vCKOn`ApS9IY4=jW8)?R{A`dxKRjrgFUKlX&%8^0!s3U-0i('
    '+NhfTLDAU<e6<XxfFW#EDH##jvYgS>A7Z&bPUtNCm;Lod;c3*;YYJrzmw;#KdbqwpbJ3Iw9J!Vlt>0I-wiC^H-G$uFt$n0La~0{6lQBg*`Db|!LI$U$S0PrRXV~CO;Anee7K'
    'A>)*yCJ%Vuxgy`zEPkhO3}6>s@zATf{oYK3E!!)7&n6U{XxPPHkd(4{>>?bUJa&8xGiGEcUXy1`0NO!o=9)jJ?Qw(f_Qk(Y_v)*WO7;tO4p(sEkkH?aEUl>c8A~c$chDG}~H'
    '9cJa>)0e-7=+!~iQpLJ9W(XL5HtD5C3j}(&GPbr#)$UHtur~s`}+x_{xLHlpN9!;&0YH)AgOF1lbgrLX#&j(DGetIsxtGu5kgy;I8=(qog7QsUpszsRF_%B2Ij!uA-@R&nH^'
    '-QK4!F6o%B70OzMt9}l_p7;YWNt{IIgM+NEIR^)PF1NqMiw>mY#g_tKP72)+`@iI!&dJw&rkh#8`lTfM2dryY$HG5i;ma{jZzx;JoZ=!BM70Ay0+|vLg6NnnRW(7oj*J|n=e'
    'SbKZ7QbGK1m8^PN8CI#v&F*og`f=;5$tC4&cn4SznlEqe|wj)cmhB38xTK%)^dsc9o?y-fWC9{6tU))jw35G6`ZgTb_%XQP41R^$9JLF^*^?-{VXT=x#E_G)-G696;L<I{?^'
    'E9PNH>BdDRR9(}#OEE%!>?-^DIFu4xQlKEQ%=x$}gj8iX8klwUwJabJHl}&kcfat=mziK-nPR?XM!Nb$uGBa7j*^GCz5qnfX~1SMXb7I56TH!JkDhgn0xn+?WBvJ*$fxeTg#'
    '9StaxXh>$CX{^mg51VQ#5^IcRP9Ziiq&;?Zg-(I%)O?y`EeW@HplJELz3~ja?$gGhlw?^VBRO-t)1%3l#p~$*^W??~UNBT9?>&DMPa8sHWjFI$xK;e1sO@{nwb;$WWf=GZ0$'
    'Q869s<#O@oM?RiRq^09#jGK<uy@i|**x;fO%E<I6;s#{FQ#yX9G!r0;V``%i9iv=TweJm+u727$#xq`yv&KAa3u2=M84+HTa(>g5!R8G8F!`@0%y?t#T=NwoHT5zZv2H+gZR'
    'c6=BrGgJGpd<7rd~sQY$G<aQ)G#1y5g`hr47>D>78YWHm$LgLdhqm7(4jgE21W8>zr&&Z(HCl<oDNHe!7^x_@omexioGRawO;tUd}8)g`c5)`c!V&;e0}sHT^GYG#T4LX4)o'
    'f5X&f_EFDBZvhB%((1sT+MweQg9c032xRSWk&_+GMuH_ZqO=ry*cO*+BH$`EyTvDy2I`{v;FVHxiLN&`3V&B*3eyb!;9b2z=Ep~k(*XG3TtCO7@n;I*xrbbRF6$r?Oo<piAm'
    '6;=tHMSS39y^^nXJO)46aZn>c17)^w3c>iOHOhbceUcuNS1NS(@3k&fS*5Bn2<$-cG@PVOhuAc_3@%~9PIV~eRr&-)&m3`dgoQRSh5@xv2Pvh@nhC%4fzdA#mimE;fVOMdXZ'
    'woabF5Czh_;XySrCz8%6bulK1(HH9;AM{G|C}Dd~w~pAYlufKLkOry%{!z@ScEcvhbN(Ujn-iZdU|aO=l`7|28fD`Cct!sdO6!YG9CJSf*DNZKP*YWp1j!ZzL7^B|UCJaPNe'
    '3-?8ctW?=dlZOj8q-%-z%y4@cHM0KjXG2bRK10Ea<4ctoy7YD7iy(UISQXcsVOe{u|f+|cxmJ=jsO%R$nsLg;F#w1I)P8^&H^_{sN{R6~*g3h1|(Whm1FBtv@uEBR@64VS(H'
    '$va>*5t}CiB!E%j1R{N=?eq5WF-*0)RW=HUzzhuC1Sva0Mc@d0|;yap}v7_O`YzE)=P~gOdeu4vey4NKi@XqQ{zvVTb-6-<+GMZR7IIBw~1W5#3ay{Wp9_v;qi3=#i>^3zQ6'
    'hI8(G@3jo<QoK#k=`oTBNG=*P{o^JyoRCzC^kf6k$$RrHxXWn6WjGZ`g?x4R|Zwyk@4Tj<hJl6KLghts{5Eg`O22vsRZ9RZV$KsxV;*n7?KmU6DewxvA1@<?TS*N6IaMk0tc'
    'cROnBnt^dR_5ghwEEWkYichi{^aD3O@h&8n(N`e1I0wgfWQlF_e5y3Vnf(1?U6C%*C^~-qkht*#d|WPW+RF}3^0PBPxER0J*Q-XJ0nSL;38uQ!)N`{<s<^&E_i%X=xzG=E)7'
    '~ei*Fn_ChNek3v+G|dbeD#aK&^nW1{vjo+pWj<)6e*`tqR-{-<V)4%C<#{r0Af1hM;Mg@>`<6{e_uSp6tfAL+Zl+V{koP??%|N?&qY({iioqdAavH6jbOUi)@I~>wCw-(JJ5'
    'M>9>}*BMt&f&SNyWmmT1hjrmu@pbTcYWw1?$*g!A&hUmf)8fr3Souwv-iKxN4flGS8+JuJRLD)pYAFDzbcm4sZ>{A3tpU{i*U^-W@<tYiDqxZEL!D?dEXSp&UI;tAwV-7@Wv'
    'u0-Ok<x9R3RW30DLo}aB5Twke*;62ARcNJCE#gh$zH@UTg8yGu(XYr{@eCDPbro)B{v$!uRM{kXg)M?eiOW#q>m}sGH%M74wzukpX+kV@M}01_Ysmi)!Gh?Afln4R8qp~n#v'
    'yztYUt*z?<VOWWe@yb0wL@8L-3jCLz$8O*k<vwgwdXsfx$JO6=cPJP|Ry^QE`+&pWL^7)4S`@PPyl(cKq3L+7QwBHCaQ17JJE#-o^rYm^ZL<Oz6&EZ#qB0)-DTk#m`X5r=PI'
    '=b0@y0$BH0N#`S!F$IjPoKr8J&>J(S8#md@_k)@Y|Eg9&_;?9K&iMD(WO|B_2+Zx7g4N!OP@=zsDYrqPN#NJff=wloWWom~gk?LttX;3gmsRrTrBv*-E9@O8=4N(r)>;^wkn'
    '8d3{1aFgN+^{F|NkV^(io_8RZFPL(3P!hs9LZm?-C=Jw6(_A5nwwsSPe#cIt+J?hg95HSnU5>vGD@re-8(H@!$w$WG5#xhGjGn43BGNZ)|GRrs10UV09rprL>g!@fsb{6$|K'
    '`s0>~Y(bbnd@I*rGY(_K>tFmM-&ZIsNXpT8jS8~;MTah+jY3t%er;^S*KV<c}PyhIqgXQy4(-L#OI26()t0$=L9_Rd{#WzG~{o~R;f2b=cYQSHD<k9Ahyes5soeK61j8iYP{'
    'iZIda+_RNmAA^)IfhTWenh_1e94e&+R5s_Vf{>0di=pP1hp8iA#e($*9Ze&C9w9etj|Lc6o|(3j(`-BKVsD=EjaA9T%&4a%INGZ`{>oJw<Cz}ve0Zr&UR$Ctxt1WN*vTy4UP'
    'aLMoQw4N??*J;97;^6J&){uwiu~bam_Otq<a;=i-k}1Ofr}Qhlli;=;?#HBOYwi0bp-Aj@|w4W0Qie#O_t3UJ+D0T2?JA5N>LG0+`R<KX}X7kHjtB<AP`2ALs;#Y>Jgi>}6h'
    '(SfgGdUI$M#Q$F%R;@i5(EQ+ta}myDl<^h*Fgg0P<%-UyT9%G;a_mjGVpGq&)8hzjAGbFsfgGA-ENKmTJN;W+O3;4IuudEtN!idW@gd4_N1kmRlxmDhQ<|9T0Th;ZBjKPG%g'
    '6DTQ;WbsweUjzkGWWn00000a_tic7Uvyg00Gva0_o=lbAA)PvBYQl0ssI200dcD'
)


if __name__ == '__main__':
    main()
