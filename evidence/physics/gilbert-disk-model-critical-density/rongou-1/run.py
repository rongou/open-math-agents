"""A lower bound for unit-distance planar Gilbert percolation.

Adapted under Apache-2.0 from 7fff-zip #294350 at
836a5b9a82318c9d370fe6df2bd671126a71e927 and earlier work in
#292853, #286568, #284633 and #283349. Changes by rongou add
a joint charge for older hits, a length-dependent cap on the
terminal cost, clipped sectors, 512 angle bins and memory reductions.
See README.md for the proof and provenance.
"""

import json
import os
import sys
import time
from fractions import Fraction

for name in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[name] = "1"
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
if np.dtype(int).itemsize != 8:
    raise RuntimeError("Use the specified 64-bit NumPy environment.")
start = time.monotonic()


def log(*args):
    print(round(time.monotonic() - start, 2), *args, file=sys.stderr, flush=True)


def lower_bound():
    # The angles for the two consecutive turns are indexed by L and M.
    # The lengths for the two most recent steps use F and N.
    N, F, L, M, R, U = 640, 128, 512, 1024, 250, 4096
    LAM, DEN = 89050, 100000
    D, K = 12000, 7700
    T, S = 65536, 10**9
    P0, P1 = 3141592653, 3141592654
    G, E = 100000, 1000000
    P, Q = 167772161, 469762049
    Z = 2 * N * N * M * K * DEN * S // (LAM * P1)
    BATCH = 5
    assert (N, F, L, M, R, U, T) == (640, 128, 512, 1024, 250, 4096, 65536)
    assert 0 < LAM * 1000 <= DEN * 891
    assert 4 * (8 * N) ** 2 * (S // 1000) < 2**63
    assert 4 * R**2 * (4 * N) ** 2 * (S // 1000) < 2**63
    assert T * (4 * N) ** 2 * (G * LAM * P1 // (DEN * S) + 1) < 2**63
    assert K * D * (E + 32) < 2**63
    assert N % F == M % L == T % (2 * L) == 0 and L & (L - 1) == 0
    assert N >= L and M >= 2 * L and L >= 64
    assert 2 * N * N * M * K * D < P * Q
    assert 9 * (F * R) ** 2 * (S + 12) < 2**63
    assert 4 * R**2 * U**2 * (S // 1000) < 2**63
    assert 6 * T * U**2 * (G * LAM * P0 // (DEN * S)) < 2**63
    assert S * DEN % G == 0
    assert (2 * P1 + S + 32) * LAM < 2**63
    assert K * (E + 32) ** 2 < 2**63
    assert D * Z < 2**63

    def ix(n):
        return np.arange(n, dtype=np.int64)

    def ceildiv(x, den):
        return -((-x) // den)

    def cosine(i, d):
        """Approximate S*cos(pi*i/d) for indices in [0,d]. Error <= 12."""
        x = P0 * np.minimum(i, d - i) // d
        y = S
        for j in range(20, 0, -2):
            y = S - (y * x // (S * j)) * x // (S * (j - 1))
        return np.where(2 * i <= d, y, -y)

    COS = cosine(ix(T + 1), T)
    LO = np.minimum.accumulate(COS - 12)
    HI = np.maximum.accumulate((COS + 12)[::-1])[::-1]

    def arclo(x, y):
        """Lower bound, in pi/T units, on acos(clip(x/y)) for y>0."""
        j = (
            np.searchsorted(-LO, -(ceildiv(x * (S // 1000), y) * 1000), side="right")
            - 1
        )
        return np.where(x <= -y, T, np.maximum(0, j))

    def funcs():
        """Upper bounds at scale E for e, exp(-t) and the maximum of h_c."""
        ts = ix(2 * G + 1)
        scale = 10**11
        y = scale
        for j in range(20, 1, -1):
            y = scale - y * ts // (j * G)
        ep = scale - y * ts // G
        weight = ceildiv(y + 12, scale // E)
        void = ceildiv(ep + 12, scale // E)
        # h_c(t) = e(t) - exp(-t) - (1-exp(-t))/14.
        tax = (
            np.maximum.accumulate(
                ceildiv(y - ep + 24 - (scale - ep - 12) // 14, scale // E)
            )
            + 12
        )
        return weight, void, tax

    WEIGHT, VOID, TAX = funcs()

    def lens(t, den):
        """Lower/upper bounds on G * lambda * lens(t/den), 1 <= t/den <= 2."""

        def area(j, pi, pad):
            return 2 * j * pi // T - COS[np.abs(T // 2 - 2 * j)] + pad

        p = arclo(t, 2 * den)
        q = T - arclo(-t, 2 * den)
        lower = np.maximum(0, area(p, P0, -12))
        upper = area(q, P1, 13)
        return lower * LAM // (S * DEN // G), ceildiv(upper * LAM, S * DEN // G)

    def hinge(h, w, delta):
        """Sum w*(h-x)_+ on the row-specific shifted grid x=j*T/L+delta."""
        step = T // L
        t = np.maximum(0, h - delta)
        i, a = t // step, t % step
        width = 2 * L + 2
        hist = np.zeros((R, width), np.int64)
        j = (i + ix(R)[:, None] * width).ravel()
        np.add.at(hist.ravel(), j, (w * (step - a)).ravel())
        np.add.at(hist.ravel(), j + 1, (w * a).ravel())
        c = np.cumsum(hist[:, ::-1], axis=1)
        return np.cumsum(c, axis=1)[:, ::-1][:, 2 : L + 1]

    def kernels():
        """K times the regular kernel. Zero encodes a forced terminal chord."""
        # u in [i/U,(i+1)/U]. r and a enter through opposite inequalities.
        r = R + ix(R)[:, None] + 1
        u = ix(U)[None, :]

        def cap(i):
            num = (r * r - R * R) * U * U + i * i * R * R
            den = 2 * r * i * R * U
            return arclo(num, np.maximum(1, den))

        p = np.minimum(cap(u), cap(u + 1))
        p[:, 0] = 0
        a = ix(F)[:, None]
        q = arclo(
            (F * F - a * a) * U * U - u * u * F * F, np.maximum(1, 2 * a * u * F * U)
        )
        q[:, 0] = q[0, :] = 0
        # A retained sector in row j has radius at least max(1,1+j/R-.007).
        # Outward rounding of 65/r in angle units pi/T gives the extra allowance
        # beyond one whole bin for the two half-widths.

        delta = ceildiv(65000, np.maximum(1000, 993 + 4 * ix(R)[:, None]))
        step = T // L
        high = (ix(L - 1) + 1) * step + delta
        loangle = np.maximum(0, (ix(L + 1) - 1) * step - delta)
        ca = HI[loangle]
        rad = 4096
        xlo, xhi = lens(rad + ix(rad + 1), rad)
        assert xhi.max() < 110000
        penalty = VOID[xlo // 14]
        table = np.empty((F, R, L + 1), dtype=np.int32)
        cuts = (rad + ix(rad + 1)) ** 2 * (S * (F * R) ** 2 // rad**2)
        # For t<=1 use a separate exact squared-distance comparison.
        w = 2 * u + 1
        for i in range(F):
            h = p + q[i]
            coef = np.empty((R, L + 1), dtype=np.int64)
            a = hinge(h, w, delta) - hinge(np.abs(p - q[i]), w, delta)
            a += np.sum(w * (h - 2 * T), axis=1)[:, None] + high * U**2
            coef[:, :-2] = a + hinge(2 * T - h, w, delta)
            # The last two upper angles are clipped to pi.
            coef[:, -2:] = 2 * np.sum(w * np.maximum(0, h - T), axis=1)[:, None]
            assert np.all(coef >= 0)
            # Round G*lambda*pi down, then apply polar area weights.
            x = coef * (G * LAM * P0 // (DEN * S)) // (2 * T * U**2)

            def dist(j):
                return S * ((j * R) ** 2 + (F * r) ** 2) + 2 * j * R * F * r * ca

            d2 = np.maximum(dist(i), dist(i + 1))
            k = np.minimum(rad, np.searchsorted(cuts, d2))
            assert 0 <= x.min() <= x.max() < 110000
            val = ceildiv(K * WEIGHT[x] * penalty[k], E * E)
            val = np.minimum(K, val)
            table[i] = np.where(d2 <= S * (F * R) ** 2, 0, val)
        return table

    partial = []

    def boundary(b):
        # Enclose the angular fraction of each sector in which r>1.
        div = 8
        length = N * div
        sub = ix(length) + 1
        t = (b + 1) * div
        theta = T - arclo(t * t + sub * sub - length * length, 2 * t * sub)
        assert np.all(theta[1:] >= theta[:-1])
        assert np.all((theta >= 0) & (theta <= T))
        last = theta[div - 1 :: div]
        unit = T // M
        high = ceildiv(last, unit)
        start = np.r_[0, last[:-1] // unit]
        widths = high - start
        row = np.repeat(ix(N), widths)
        column = (
            start[row] + ix(len(row)) - np.repeat(np.cumsum(widths) - widths, widths)
        )
        j = div * row[:, None] + ix(div)
        angle = np.clip(theta[j] - column[:, None] * unit, 0, unit)
        weights = ceildiv(((2 * j + 1) * angle).sum(axis=1), div * div * unit)
        assert np.all((0 <= column) & (column < M))
        assert np.all((0 < weights) & (weights <= 2 * row + 1))
        partial.append((row * M + column, weights))
        return high[:, None]

    def profile():
        # Cap by final step length only. The witness must obey every cap.
        i = ix(N) + 1
        numerator = 168 * i * N * N - 90 * i * i * N + 23 * i * i * i
        cap = np.minimum(D, ceildiv(numerator * D, 100 * N**3) + 60)
        assert cap.min() > 0 and np.all(np.diff(cap) >= 0) and cap[-1] == D
        return cap

    envelope = profile()

    def cost_table():
        # Bound scaled lambda times the area beyond each final-step cutoff.
        unit = 4 * N
        r = R + ix(R + 1)[:, None]
        j = ix(unit)
        num = (r * r - R * R) * unit * unit + j * j * R * R
        den = 2 * r * (j + 1) * R * unit
        angle = T - arclo(-num, den)
        parts = (angle * (2 * j + 1)).reshape(R + 1, N, 4).sum(axis=2)
        tails = np.cumsum(parts[:, ::-1], axis=1)[:, ::-1]
        factor = (G * LAM * P1 + DEN * S - 1) // (DEN * S)
        upper = ceildiv(tails * factor, T * unit * unit)
        upper = np.minimum(upper, lens(r, R)[1])
        assert np.all((upper >= 0) & (upper <= 2 * G))
        increment = np.diff(np.r_[0, envelope])
        return ceildiv(K * (TAX[upper] * increment).sum(axis=1), E * D)

    def bins():
        """Upper radius bin, midpoint direction bin and full-lens tax."""
        assert R * (L // 2) < 65535 and S * N * N % (R * R) == 0
        cuts = (R + ix(R + 1)) ** 2 * (S * N * N // (R * R))
        up = cosine(ix(M), M) + 12
        down = cosine(ix(M) + 1, M) - 12
        co = cosine(2 * ix(M) + 1, 2 * M)
        si = cosine(np.abs(M - 2 * ix(M) - 1), 2 * M)
        angle = (ix(L // 2 - 1) + 1) * (T // L)
        tan = COS[T // 2 - angle] * E // COS[angle]
        assert np.all(np.diff(tan) > 0) and np.all(si > 0)
        cost = cost_table()
        assert 0 <= cost.min() <= cost.max() <= K
        s = ix(N)[:, None]
        turn_x, turn_y = (2 * s + 1) * co, (2 * s + 1) * si
        w = np.empty(N, dtype=np.int64)
        index = np.empty((N, N, M), dtype=np.uint16)
        for b in range(N):
            d2 = S * ((b + 1) ** 2 + (s + 1) ** 2) + 2 * (b + 1) * (s + 1) * up
            a = np.minimum(R - 1, np.searchsorted(cuts[1:], d2))
            phi = np.searchsorted(
                tan, (turn_y * E) // np.maximum(1, (2 * b + 1) * S + turn_x)
            )
            last = boundary(b)
            assert 0 <= phi.min() <= phi.max() < L // 2
            outside = (d2 > cuts[0]) & (ix(M) < last)
            index[b] = np.where(outside, a * (L // 2) + phi, 65535)
            low = S * (b * b + s * s) + 2 * b * s * down
            k = np.maximum(0, np.searchsorted(cuts, low, side="right") - 1)
            area = np.broadcast_to(2 * s + 1, (N, M)).copy()
            slots, num = partial[b]
            area.ravel()[slots] = num
            bound = np.sum(np.where(outside, area * cost[k], 0))
            w[b] = (2 * D * bound) // Z + 1
        assert 0 < w.min() and 2 * w.max() < D

        return index, w

    def blocks():
        for i in range(0, N, BATCH):
            yield i, min(i + BATCH, N)

    def histogram(idx, x, i, j, exact):
        """Pair the direction bins k and -k-1. Exclude the sentinel 65535."""
        h = np.zeros((j - i, R, 2 * L), np.int64 if exact else np.float64)
        w = 2 * ix(N)[:, None] + 1
        last = -1
        for b in range(i, j):
            prev = b * F // N
            if prev != last:
                if x.ndim == 1:
                    u = np.broadcast_to(w * x[:, None], (N, M)).ravel()
                else:
                    u = (w * x[prev].T.repeat(M // L, axis=1)).ravel()
                last = prev
            slots, num = partial[b]
            # Some b bins share u. Override the boundary weights for this
            # histogram and restore them before proceeding to the next b.
            saved = u[slots]
            if x.ndim == 1:
                u[slots] = num * x[slots // M]
            else:
                u[slots] = num * x[prev, (slots % M) // (M // L), slots // M]
            if exact:
                row = np.zeros(65536, dtype=np.int64)
                np.add.at(row, idx[b].ravel(), u)
                val = row[: R * (L // 2)]
            else:
                val = np.bincount(idx[b].ravel(), u, minlength=65536)[: R * (L // 2)]
            u[slots] = saved
            h[b - i, :, : L // 2] = val.reshape(R, L // 2)
        h[:, :, -L // 2 :] = h[:, :, : L // 2][:, :, ::-1]
        return h

    def mirror(k):
        return np.concatenate((k, k[..., 1:-1][..., ::-1]), axis=-1)

    def approx(k, idx, w):
        """Heuristic iteration only. Every constraint is checked on the integers."""

        def fft(x):
            out = np.empty((L + 1, F, R), dtype=np.float64)
            for i in range(0, F, 4):
                out[:, i : i + 4] = np.fft.rfft(
                    mirror(x[i : i + 4]), axis=2
                ).real.transpose(2, 0, 1)
            return out

        def op(hat, x):
            y = np.empty((F, L, N), dtype=np.float32)
            for i, j in blocks():
                h = histogram(idx, x, i, j, False)
                t = np.fft.rfft(h, axis=2).transpose(2, 1, 0)
                r = hat @ t.real.copy() + 1j * (hat @ t.imag.copy())
                y[:, :, i:j] = np.fft.irfft(r.transpose(1, 2, 0), axis=2)[
                    :, :, :L
                ].transpose(0, 2, 1)
            y /= Z
            return y

        ghost = op(fft(k == 0), K * w)
        normal = fft(k)
        v = np.broadcast_to((ix(N) + 1) * D / N, (F, L, N))
        for _ in range(8):
            y = op(normal, v)
            y += ghost
            np.maximum(y, 2 * w + 1, out=y)
            rho = y.max() / D
            # The floating search only proposes integer entries.
            log(
                "search",
                rho,
                max(float((y[:, :, i:j] / v[:, :, i:j]).max()) for i, j in blocks()),
            )
            y /= rho
            v = y
        np.ceil(v, out=v)
        np.minimum(v, D, out=v)
        v = v.astype(np.int32)
        log("candidate range", v.min(), v.max())
        return v

    def roots(p):
        """Powers of a primitive 2L-th root. A half-turn is minus one."""
        m = 2 * L
        w = pow(3, (p - 1) // m, p)
        assert pow(w, L, p) == p - 1
        pw = np.array([pow(w, j, p) for j in range(m)], np.int64)
        assert int(pw.sum()) % p == 0
        return pw

    def transform(x, p, pw, inv=False):
        # Bit reversal followed by radix-two butterflies, on the last axis.
        m = 2 * L
        rev = ix(m) * 0
        a = ix(m)
        while a.max() > 0:
            rev = 2 * rev + a % 2
            a //= 2
        y = np.ascontiguousarray(x[..., rev], dtype=np.int64) % p
        r = 1
        while r < m:
            z = y.reshape(-1, m // (2 * r), 2, r)
            lo, hi = z[:, :, 0, :], z[:, :, 1, :]
            u = hi * pw[(1 if not inv else -1) * ix(r) * (L // r)] % p
            hi[:] = (lo - u) % p
            lo[:] = (lo + u) % p
            r *= 2
        if inv:
            y = y * pow(m, -1, p) % p
        return y

    def kernel_transform(k, p, pw):
        """Transforms of both kernels modulo p (the first half of residue() in PR 283349)."""
        # Shape (angular frequency, previous-length index, radial index).
        a = np.empty((L + 1, F, 2 * R), np.int32)
        for i in range(0, F, 4):
            j = min(F, i + 4)
            for off, part in [(0, k[i:j]), (R, K * (k[i:j] == 0))]:
                ft = transform(mirror(part), p, pw)
                a[:, i:j, off : off + R] = ft[..., : L + 1].transpose(2, 0, 1)
        return a

    def block_residue(a, idx, w, v, p, pw, i, j):
        """The convolution sums modulo p for the length bins i..j-1 (the block loop of residue() in
        PR 283349). The result has shape (F, L, j-i)."""
        b = np.empty((L + 1, j - i, 2 * R), np.int64)
        for off, x in [(0, v), (R, w)]:
            ft = transform(histogram(idx, x, i, j, True), p, pw)
            b[:, :, off : off + R] = ft[..., : L + 1].transpose(2, 0, 1)
            del ft
        y = np.zeros((L + 1, F, j - i), np.int64)
        for start in range(0, 2 * R, 32):
            cut = slice(start, start + 32)
            y = (
                y + a[:, :, cut].astype(np.int64) @ b[:, :, cut].transpose(0, 2, 1)
            ) % p
        # The output is symmetric under j -> -1-j.
        whole = np.empty((F, j - i, 2 * L), np.int64)
        whole[:, :, : L + 1] = y.transpose(1, 2, 0)
        whole[:, :, L + 1 :] = (whole[:, :, L - 1 : 0 : -1] * pw[L - 1 : 0 : -1]) % p
        return transform(whole, p, pw, True)[:, :, :L].transpose(0, 2, 1)

    def spot_check(k, idx, w, v, kept):
        """Cross-check both signs directly without any transforms or grouping."""
        s, theta = ix(N)[:, None], ix(M)
        for b in (0, N // 3, 2 * N // 3, N - 1):
            good = idx[b] != 65535
            r, phi = np.divmod(np.where(good, idx[b], 0).astype(np.int64), L // 2)
            next_v = v[b * F // N, theta * L // M, s]
            for a, alpha in [
                (0, 0),
                (F // 2, L // 2),
                (F - 1, 2 * L // 3),
                (F - 1, L - 1),
            ]:
                total = 0
                for turn in (alpha - phi, alpha + phi + 1):
                    turn = np.minimum(np.abs(turn), 2 * L - np.abs(turn))
                    entry = k[a, r, turn]
                    weight = np.where(
                        entry == 0, K * w[s], entry.astype(np.int64) * next_v
                    )
                    area = np.broadcast_to(2 * s + 1, (N, M)).copy()
                    slots, num = partial[b]
                    area.ravel()[slots] = num
                    total += int(np.sum(area * good * weight))
                assert total == kept[b][a, alpha]

    def certify(k, idx, w, v):
        """As in PR 283349, but the two residues, the Chinese remaindering and the strict test are done
        block by block over the length bins, so the full residue arrays are never held at once."""
        assert np.all(v > 0) and v.max() <= D
        assert np.all(v <= envelope)
        assert np.all(2 * w <= v)
        assert k.min() >= 0 and k.max() <= K
        assert 32 * (Q - 1) ** 2 + Q < 2**63
        pwP, pwQ = roots(P), roots(Q)
        aP = kernel_transform(k, P, pwP)
        aQ = kernel_transform(k, Q, pwQ)
        inv = pow(Q, -1, P)
        spots = (0, N // 3, 2 * N // 3, N - 1)
        kept = {}
        slack = D * Z
        for i, j in blocks():
            a = block_residue(aP, idx, w, v, P, pwP, i, j)
            b = block_residue(aQ, idx, w, v, Q, pwQ, i, j)
            # Chinese remaindering. Unreduced values <= 2MN^2 KD < PQ.
            y = b + Q * ((a - b) * inv % P)
            assert np.all(y <= 2 * N * N * M * K * D)
            assert np.all(y < v[:, :, i:j].astype(np.int64) * Z)
            slack = min(slack, int((v[:, :, i:j].astype(np.int64) * Z - y).min()))
            for s in spots:
                if i <= s < j:
                    kept[s] = y[:, :, s - i].copy()
        log("residues and strict test", P, Q)
        log("inequalities", v.size, "minimum integer slack", slack)
        spot_check(k, idx, w, v, kept)

    k = kernels()
    log("kernel", k.shape)
    g, w = bins()
    log("tax", w.min(), w.max())
    v = approx(k, g, w)
    certify(k, g, w, v)
    return Fraction(LAM, DEN)


if __name__ == "__main__":
    lo = lower_bound()
    print(json.dumps({"interval": [str(lo), "3.372"]}))
