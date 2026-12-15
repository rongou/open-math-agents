# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Guillaume Baud and the Left to Solve contributors.
# Modified by rongou with Codex (gpt-6.3-astra), December 2026.
# Adapted from PR 291386. New width-15 halves, spacing convolution,
# strict subsolution for the infinite tail and interval checks.
# Modified by t-choudhury with AI assistance, 2026-12: guarded fugacity and alternative cut windows.
"""Lower bound for the square-lattice self-avoiding walk connective constant.

Based on laurilehtinen's bridge verifier (Left to Solve PR 241933) via
rough93 (PR 250383, commit 45d68079c794ac28276a706ac5052faa452c4c0a).
The inherited zero-, one- and two-strand small-strip calculation and
local row rules are credited to those contributions. See README.md.

Changes by bjquinn with OpenAI Codex, December 2026
* Group the three-port transfer by exterior occupation and endpoint status.
* Evaluate widths one through eight by a common phase-indexed sweep.
* Renew the sum of all long right halves in one vector and use a wider
  first-contact window. The earlier calculation used finite iterates.
"""

import json
import os
import resource
import sys
import time
from fractions import Fraction

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import numpy as np

# Target exact rational fugacity z = P_NUM / Q_DEN -> proves mu_2 >= Q_DEN / P_NUM
# Upper bound: Couronne (J. Stat. Phys. 2025) = 2662343 / 1000000.
P_NUM = 25000
Q_DEN = 65807
UPPER_STR = "2662343/1000000"

W_MAX = 15
G_MAX = 80
S_BITS = 40
SCALE_INT = 1 << S_BITS
SCALE_F = float(SCALE_INT)

# IEEE-754 float64 unit roundoff u = 2^-53
EPS_U = 2.0**-53
SUBNORM_PAD = 1e-300


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# ==============================================================================
# RIGOROUS NONNEGATIVE MATRIX ARITHMETIC (HIGHAM THEOREM 3.1)
# ==============================================================================


def mm_lo(A_lo, B_lo):
    """Rigorous entrywise lower bound on A @ B for nonnegative A >= A_lo >= 0, B >= B_lo >= 0."""
    d = A_lo.shape[1]
    assert d == B_lo.shape[0] and d < (1 << 25)
    # Higham Thm 3.1: fl(AB) <= (1 + gamma_d) AB => AB >= fl(AB) / (1 + gamma_d) >= fl(AB) * (1 - 2*d*u)
    factor = 1.0 - (2.0 * d + 12.0) * EPS_U
    raw = A_lo @ B_lo
    return np.maximum(0.0, raw * factor - SUBNORM_PAD)


def mm_hi(A_hi, B_hi):
    """Rigorous entrywise upper bound on A @ B for nonnegative 0 <= A <= A_hi, 0 <= B <= B_hi."""
    d = A_hi.shape[1]
    assert d == B_hi.shape[0] and d < (1 << 25)
    # Higham Thm 3.1: fl(AB) >= (1 - gamma_d) AB => AB <= fl(AB) / (1 - gamma_d) <= fl(AB) * (1 + 2*d*u)
    factor = 1.0 + (2.0 * d + 12.0) * EPS_U
    raw = A_hi @ B_hi
    return raw * factor + SUBNORM_PAD


def sum_lo(arr):
    """Rigorous lower bound on a sum of nonnegative binary64 products."""
    n = arr.size
    assert n < (1 << 25)
    if n == 0:
        return 0.0
    factor = 1.0 - (2.0 * n + 16.0) * EPS_U
    return max(0.0, float(np.sum(arr)) * factor - SUBNORM_PAD)


def sum_hi(arr):
    """Rigorous upper bound on a sum of nonnegative binary64 products."""
    n = arr.size
    assert n < (1 << 25)
    if n == 0:
        return 0.0
    factor = 1.0 + (2.0 * n + 16.0) * EPS_U
    return float(np.sum(arr)) * factor + SUBNORM_PAD


def dot_prod_lo(A_lo, B_lo):
    """Rigorous lower bound on sum(A * B) for nonnegative matrices."""
    return float(mm_lo(A_lo.reshape(1, -1), B_lo.reshape(-1, 1))[0, 0])


def dot_prod_hi(A_hi, B_hi):
    """Rigorous upper bound on sum(A * B) for nonnegative matrices."""
    return float(mm_hi(A_hi.reshape(1, -1), B_hi.reshape(-1, 1))[0, 0])


def add_lo(a, b):
    return np.maximum(0.0, (a + b) * (1.0 - 6.0 * EPS_U) - SUBNORM_PAD)


def add_hi(a, b):
    return (a + b) * (1.0 + 6.0 * EPS_U) + SUBNORM_PAD


def sub_lo(a_lo, b_hi):
    """Rigorous lower bound on a - b (clamped at 0 for known-nonnegative quantities)."""
    # Use nextafter downward on difference
    d = a_lo - b_hi
    d = np.where(d > 0.0, np.nextafter(d, 0.0), 0.0)
    return d


def sub_hi(a_hi, b_lo):
    """Rigorous upper bound on a - b."""
    d = a_hi - b_lo
    return np.nextafter(d, np.inf)


def scalar_mul_lo(c_lo, M_lo):
    return np.maximum(0.0, (c_lo * M_lo) * (1.0 - 6.0 * EPS_U) - SUBNORM_PAD)


def scalar_mul_hi(c_hi, M_hi):
    return (c_hi * M_hi) * (1.0 + 6.0 * EPS_U) + SUBNORM_PAD


def z_interval(p, q):
    """Outward float64 enclosure [z_lo, z_hi] of rational p/q verified against Fraction."""
    zf = p / q
    z_lo = zf
    while Fraction(z_lo) > Fraction(p, q):
        z_lo = float(np.nextafter(z_lo, 0.0))
    z_hi = zf
    while Fraction(z_hi) < Fraction(p, q):
        z_hi = float(np.nextafter(z_hi, 1.0))
    assert Fraction(z_lo) <= Fraction(p, q) <= Fraction(z_hi)
    return z_lo, z_hi


# ==============================================================================
# PART 1: ZERO-EXTERIOR-RAY MOTZKIN WORDS & CATALAN GLUING MATRICES
# ==============================================================================


def gen_words(L, n_open):
    """Strictly sorted np.int64 array of all length-L 2-bit balanced words with n_open '*'s (3)
    and non-enclosing balanced '1'='(', '2'=')'."""
    res = []

    def rec(pos, depth, op, acc):
        rem = pos + 1
        if depth > rem or op > rem - depth:
            return
        if pos == -1:
            if depth == 0 and op == 0:
                res.append(acc)
            return
        sh = 2 * pos
        rec(pos - 1, depth, op, acc)
        if depth > 0:
            rec(pos - 1, depth - 1, op, acc | (1 << sh))
        if depth + 1 <= rem - 1:
            rec(pos - 1, depth + 1, op, acc | (2 << sh))
        if depth == 0 and op > 0:
            rec(pos - 1, 0, op - 1, acc | (3 << sh))

    rec(L - 1, 0, n_open, 0)
    return np.array(res, dtype=np.int64)


def find_partner_vec(words, pos, direction, L):
    n = len(words)
    partner = np.full(n, -1, dtype=np.int32)
    depth = np.ones(n, dtype=np.int32)
    active = np.ones(n, dtype=bool)
    p = pos + direction
    inc_val = 1 if direction == 1 else 2
    dec_val = 2 if direction == 1 else 1
    while 0 <= p < L:
        if not np.any(active):
            break
        d = (words[active] >> (2 * p)) & 3
        delta = np.where(d == inc_val, 1, np.where(d == dec_val, -1, 0))
        idx = np.flatnonzero(active)
        depth[idx] += delta
        hit = idx[depth[idx] == 0]
        if len(hit):
            partner[hit] = p
            active[hit] = False
        p += direction
    assert np.all(partner >= 0)
    return partner


def mirror_words(words, w):
    out = np.zeros_like(words)
    swap = np.array([0, 2, 1, 3], dtype=np.int64)
    for i in range(w):
        d = (words >> (2 * i)) & 3
        out |= swap[d] << (2 * (w - 1 - i))
    return out


def compress_occ(words, w):
    mask = np.zeros(len(words), dtype=np.int32)
    pat = np.zeros(len(words), dtype=np.int64)
    cnt = np.zeros(len(words), dtype=np.int32)
    for i in range(w):
        d = (words >> (2 * i)) & 3
        occ = d != 0
        mask |= occ.astype(np.int32) << i
        pat |= np.where(occ, d << (2 * cnt), np.int64(0))
        cnt += occ.astype(np.int32)
    return mask, pat, cnt


def build_all_gluing_matrices(max_k):
    """Build exact 0/1 Catalan gluing matrices:
    G1[k] (V_1 x V_1 on 2k+1 slots -> single L-R path)
    G0[k] (V_0 x V_0 on 2k slots, k>=1 -> one cycle through all slots)
    G2[k] (V_2 x V_0 on 2k+2 slots -> single path joining the 2 '*'s)"""
    G1, P1 = {}, {}
    for k in range(max_k + 1):
        m_len = 2 * k + 1
        pats = []

        def r1(pos, depth, op, acc, pats=pats):
            rem = pos + 1
            if depth > rem or op > rem - depth or (rem - depth - op) % 2 != 0:
                return
            if pos == -1:
                if depth == 0 and op == 0:
                    pats.append(acc)
                return
            sh = 2 * pos
            if depth > 0:
                r1(pos - 1, depth - 1, op, acc | (1 << sh))
            if depth + 1 <= rem - 1:
                r1(pos - 1, depth + 1, op, acc | (2 << sh))
            if depth == 0 and op > 0:
                r1(pos - 1, 0, op - 1, acc | (3 << sh))

        r1(m_len - 1, 0, 1, 0)
        pats = np.array(pats, dtype=np.int64)
        ms, ops = [], []
        for wd in pats:
            pr = [-1] * m_len
            st = []
            o = -1
            for i in range(m_len):
                d = (int(wd) >> (2 * i)) & 3
                if d == 1:
                    st.append(i)
                elif d == 2:
                    j = st.pop()
                    pr[i] = j
                    pr[j] = i
                elif d == 3:
                    o = i
            ms.append(pr)
            ops.append(o)
        n = len(pats)
        mat = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            m1, o1 = ms[i], ops[i]
            for j in range(n):
                m2, o2 = ms[j], ops[j]
                cur = o1
                cnt = 1
                turn = 0
                while True:
                    nxt = m2[cur] if turn == 0 else m1[cur]
                    if nxt == -1:
                        break
                    cur = nxt
                    cnt += 1
                    turn ^= 1
                if cnt == m_len and cur == o2:
                    mat[i, j] = 1.0
        G1[k], P1[k] = mat, pats

    G0, P0 = {}, {}
    for k in range(1, max_k + 1):
        m_len = 2 * k
        pats = []

        def r0(pos, depth, acc, pats=pats):
            rem = pos + 1
            if depth > rem or (rem - depth) % 2 != 0:
                return
            if pos == -1:
                if depth == 0:
                    pats.append(acc)
                return
            sh = 2 * pos
            if depth > 0:
                r0(pos - 1, depth - 1, acc | (1 << sh))
            if depth + 1 <= rem - 1:
                r0(pos - 1, depth + 1, acc | (2 << sh))

        r0(m_len - 1, 0, 0)
        pats = np.array(pats, dtype=np.int64)
        ms = []
        for wd in pats:
            pr = [-1] * m_len
            st = []
            for i in range(m_len):
                d = (int(wd) >> (2 * i)) & 3
                if d == 1:
                    st.append(i)
                elif d == 2:
                    j = st.pop()
                    pr[i] = j
                    pr[j] = i
            ms.append(pr)
        n = len(pats)
        mat = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            m1 = ms[i]
            for j in range(n):
                m2 = ms[j]
                cur = 0
                cnt = 0
                turn = 0
                while True:
                    cur = m1[cur] if turn == 0 else m2[cur]
                    cnt += 1
                    turn ^= 1
                    if cur == 0:
                        break
                if cnt == m_len:
                    mat[i, j] = 1.0
        G0[k], P0[k] = mat, pats

    G2, P2_v2, P2_v0 = {}, {}, {}
    for k in range(max_k):
        m_len = 2 * k + 2
        p0 = P0[k + 1]
        p2 = []

        def r2(pos, depth, op, acc, p2=p2):
            rem = pos + 1
            if depth > rem or op > rem - depth or (rem - depth - op) % 2 != 0:
                return
            if pos == -1:
                if depth == 0 and op == 0:
                    p2.append(acc)
                return
            sh = 2 * pos
            if depth > 0:
                r2(pos - 1, depth - 1, op, acc | (1 << sh))
            if depth + 1 <= rem - 1:
                r2(pos - 1, depth + 1, op, acc | (2 << sh))
            if depth == 0 and op > 0:
                r2(pos - 1, 0, op - 1, acc | (3 << sh))

        r2(m_len - 1, 0, 2, 0)
        p2 = np.array(p2, dtype=np.int64)

        def to_m(pats_arr, m_len=m_len):
            ms, ops = [], []
            for wd in pats_arr:
                pr = [-1] * m_len
                st = []
                o = []
                for i in range(m_len):
                    d = (int(wd) >> (2 * i)) & 3
                    if d == 1:
                        st.append(i)
                    elif d == 2:
                        j = st.pop()
                        pr[i] = j
                        pr[j] = i
                    elif d == 3:
                        o.append(i)
                ms.append(pr)
                ops.append(o)
            return ms, ops

        m0, _ = to_m(p0)
        m2, o2 = to_m(p2)
        mat = np.zeros((len(p2), len(p0)), dtype=np.float64)
        for i in range(len(p2)):
            a, b = o2[i]
            for j in range(len(p0)):
                cur = a
                cnt = 1
                turn = 0
                while True:
                    nxt = m0[j][cur] if turn == 0 else m2[i][cur]
                    if nxt == -1:
                        break
                    cur = nxt
                    cnt += 1
                    turn ^= 1
                if cnt == m_len and cur == b:
                    mat[i, j] = 1.0
        G2[k], P2_v2[k], P2_v0[k] = mat, p2, p0
    return G1, P1, G0, P0, G2, P2_v2, P2_v0


def build_col_ops(words, w, words0=None):
    """Precompute exact column transition index arrays for c = 0..w-1.
    If words0 is provided (for V_2), also returns (mrg_src, mrg_dst0) for (3,3) merges into V_0."""
    L = w + 1
    N = len(words)
    all_idx = np.arange(N, dtype=np.int32)
    ops = []
    for c in range(w):
        h = (words >> (2 * c)) & 3
        a = (words >> (2 * (c + 1))) & 3
        clr = ~((np.int64(3) << (2 * c)) | (np.int64(3) << (2 * (c + 1))))
        base = words & clr
        m0 = (h == 0) & (a == 0)
        stay = all_idx[m0]
        srcs, dsts = [], []

        def add_t(mask_or_idx, t_words, srcs=srcs, dsts=dsts):
            if len(t_words) == 0:
                return
            s = all_idx[mask_or_idx] if mask_or_idx.dtype == bool else mask_or_idx
            d = np.searchsorted(words, t_words).astype(np.int32)
            assert np.array_equal(words[d], t_words)
            srcs.append(s)
            dsts.append(d)

        if c < w - 1 and np.any(m0):
            add_t(m0, base[m0] | (np.int64(1) << (2 * c)) | (np.int64(2) << (2 * (c + 1))))
        m1 = (h != 0) ^ (a != 0)
        if np.any(m1):
            tok = np.where(h[m1] != 0, h[m1], a[m1])
            b1 = base[m1]
            add_t(m1, b1 | (tok << (2 * c)))
            if c < w - 1:
                add_t(m1, b1 | (tok << (2 * (c + 1))))

        mrg_s = np.empty(0, np.int32)
        mrg_d0 = np.empty(0, np.int32)
        m2 = (h != 0) & (a != 0)
        if np.any(m2):
            idx2 = all_idx[m2]
            h2, a2, w2, b2 = h[m2], a[m2], words[m2], base[m2]
            s21 = (h2 == 2) & (a2 == 1)
            if np.any(s21):
                add_t(idx2[s21], b2[s21])
            s11 = (h2 == 1) & (a2 == 1)
            if np.any(s11):
                p = find_partner_vec(w2[s11], c + 1, +1, L)
                add_t(idx2[s11], (b2[s11] & ~(np.int64(3) << (2 * p))) | (np.int64(1) << (2 * p)))
            s22 = (h2 == 2) & (a2 == 2)
            if np.any(s22):
                p = find_partner_vec(w2[s22], c, -1, L)
                add_t(idx2[s22], (b2[s22] & ~(np.int64(3) << (2 * p))) | (np.int64(2) << (2 * p)))
            s31 = (h2 == 3) & (a2 == 1)
            if np.any(s31):
                p = find_partner_vec(w2[s31], c + 1, +1, L)
                add_t(idx2[s31], (b2[s31] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
            s23 = (h2 == 2) & (a2 == 3)
            if np.any(s23):
                p = find_partner_vec(w2[s23], c, -1, L)
                add_t(idx2[s23], (b2[s23] & ~(np.int64(3) << (2 * p))) | (np.int64(3) << (2 * p)))
            if words0 is not None:
                s33 = (h2 == 3) & (a2 == 3)
                if np.any(s33):
                    mrg_s = idx2[s33]
                    mrg_d0 = np.searchsorted(words0, b2[s33]).astype(np.int32)

        z_src = np.concatenate(srcs) if srcs else np.empty(0, np.int32)
        z_dst = np.concatenate(dsts) if dsts else np.empty(0, np.int32)
        # Verify max in-degree <= 8 so sum of <=8 exact ints <= 2^48 is < 2^51 << 2^53
        if len(z_dst):
            assert int(np.max(np.bincount(z_dst, minlength=N))) <= 8
        if words0 is not None:
            if len(mrg_d0):
                assert int(np.max(np.bincount(mrg_d0, minlength=len(words0)))) <= 8
            ops.append((stay, z_src, z_dst, mrg_s, mrg_d0))
        else:
            ops.append((stay, z_src, z_dst))
    return ops


# ==============================================================================
# BIT-EXACT SCALED INT64 TRANSFER PRIMITIVES (ZERO FLOATING-POINT ROUNDING)
# ==============================================================================


def scatter(dst, index, weights):
    """Bound every intermediate integer sum, including merges at a port."""
    if not len(weights):
        return
    flat = np.ravel_multi_index(index, dst.shape) if isinstance(index, tuple) else index
    fan = int(np.bincount(flat).max())
    assert int(dst.max()) + fan * int(weights.max()) < (1 << 62)
    np.add.at(dst, index, weights)


def bins_upper(index, weights, minlength):
    """Positive sums at a port or glue. Use the actual maximum fan-in."""
    fan = int(np.max(np.bincount(index), initial=0))
    assert fan < (1 << 25)
    a = np.bincount(index, weights=weights, minlength=minlength)
    return a * (1.0 + (2 * fan + 16) * EPS_U) + SUBNORM_PAD


def checked_floor_edge(vec, p, q):
    mx = int(np.max(vec, initial=0))
    assert int(np.min(vec, initial=0)) >= 0 and mx * int(p) < (1 << 63)
    return (vec * p) // q


def exact_bincount_mul(vec_int, z_src, z_dst, N, p, q, round_up):
    """Exact integer sum via bincount (guarded at most 2^51) followed by exact int64 floor/ceil * p // q."""
    if len(z_src) == 0:
        return np.zeros(N, dtype=np.int64)
    mx = int(vec_int.max())
    if mx > (1 << 48):
        raise OverflowError(f"Exact-int bincount guard violated: max={mx}")
    s_i = np.bincount(z_dst, weights=vec_int[z_src].astype(np.float64), minlength=N).astype(np.int64)
    s_mx = int(s_i.max())
    if s_mx * p + q >= (1 << 62):
        raise OverflowError(f"int64 mul overflow guard violated: {s_mx} * {p}")
    add_r = (q - 1) if round_up else 0
    return (s_i * p + add_r) // q


def apply_col_range_int(vec, ops, N, c_start, c_end, p, q, round_up):
    for c in range(c_start, c_end):
        stay, z_src, z_dst = ops[c]
        nxt = exact_bincount_mul(vec, z_src, z_dst, N, p, q, round_up)
        nxt[stay] += vec[stay]
        vec = nxt
    return vec


def apply_row_int(cur_rb, sh_idx, rb_idx, ops, N, p, q, round_up):
    vec = np.zeros(N, dtype=np.int64)
    vec[sh_idx] = cur_rb
    vec = apply_col_range_int(vec, ops, N, 0, len(ops), p, q, round_up)
    return vec[rb_idx]


def pair_two_stars_to_v0(words2_arr, L):
    n = len(words2_arr)
    p_l = np.full(n, -1, dtype=np.int32)
    p_r = np.full(n, -1, dtype=np.int32)
    for i in range(L):
        is3 = ((words2_arr >> (2 * i)) & 3) == 3
        p_l[is3 & (p_l == -1)] = i
        p_r[is3] = i
    out = words2_arr & ~(np.int64(3) << (2 * p_l)) & ~(np.int64(3) << (2 * p_r))
    return out | (np.int64(1) << (2 * p_l)) | (np.int64(2) << (2 * p_r))


def pair_right_star_and_pos(words2_arr, new_pos, w):
    n = len(words2_arr)
    p_r2 = np.full(n, -1, dtype=np.int32)
    for i in range(w):
        p_r2[((words2_arr >> (2 * i)) & 3) == 3] = i
    lo = np.minimum(p_r2, new_pos)
    hi = np.maximum(p_r2, new_pos)
    out = words2_arr & ~(np.int64(3) << (2 * p_r2)) & ~(np.int64(3) << (2 * new_pos))
    return out | (np.int64(1) << (2 * lo)) | (np.int64(2) << (2 * hi))


def attach_L_c0_int(
    vec_rb,
    rb_words,
    W_target,
    w,
    p,
    q,
    round_up,
    forbid_star_merge=False,
    pair_stars_to_v0=False,
    W0_target=None,
):
    L = w + 1
    nz = np.flatnonzero(vec_rb != 0)
    ws = rb_words[nz] << 2
    add_r = (q - 1) if round_up else 0
    assert int(vec_rb.max()) * p + q < (1 << 62)
    vals = (vec_rb[nz] * p + add_r) // q
    a0 = (ws >> 2) & 3
    base0 = ws & ~(np.int64(3) << 2)
    out_t = np.zeros(len(W_target), dtype=np.int64) if W_target is not None else None
    out_m0 = np.zeros(len(W0_target), dtype=np.int64) if W0_target is not None else None

    def emit(tw_raw, vv):
        if len(tw_raw) == 0:
            return
        if pair_stars_to_v0:
            tw0 = pair_two_stars_to_v0(tw_raw, L)
            scatter(out_m0, np.searchsorted(W0_target, tw0), vv)
        else:
            scatter(out_t, np.searchsorted(W_target, tw_raw), vv)

    m0 = a0 == 0
    if np.any(m0):
        emit(base0[m0] | np.int64(3), vals[m0])
        if w > 1:
            emit(base0[m0] | (np.int64(3) << 2), vals[m0])
    m1 = a0 == 1
    if np.any(m1):
        pp = find_partner_vec(ws[m1], 1, +1, L)
        tw = (base0[m1] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
        emit(tw, vals[m1])
    m3 = a0 == 3
    if np.any(m3) and not forbid_star_merge:
        scatter(out_m0, np.searchsorted(W0_target, base0[m3]), vals[m3])
    return out_t, out_m0


def attach_R_lastcol_int(vec_in, W_in, w, p, q, round_up, mode, W_out):
    L = w + 1
    nz = np.flatnonzero(vec_in != 0)
    ws = W_in[nz]
    add_r = (q - 1) if round_up else 0
    assert int(vec_in.max()) * p + q < (1 << 62)
    vals = (vec_in[nz] * p + add_r) // q
    hr = (ws >> (2 * (w - 1))) & 3
    ar = (ws >> (2 * w)) & 3
    clr = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
    base = ws & clr

    if mode == "v1_to_v2_and_mrg0":
        rb2_w, rb0_w = W_out
        out2 = np.zeros(len(rb2_w), dtype=np.int64)
        out0 = np.zeros(len(rb0_w), dtype=np.int64)
        m = (hr == 0) & (ar == 0)
        if np.any(m):
            scatter(out2, np.searchsorted(rb2_w, base[m] | (np.int64(3) << (2 * (w - 1)))), vals[m])
        m = (hr == 2) & (ar == 0)
        if np.any(m):
            pp = find_partner_vec(ws[m], w - 1, -1, L)
            scatter(
                out2,
                np.searchsorted(
                    rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
                ),
                vals[m],
            )
        m = (hr == 0) & (ar == 2)
        if np.any(m):
            pp = find_partner_vec(ws[m], w, -1, L)
            scatter(
                out2,
                np.searchsorted(
                    rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
                ),
                vals[m],
            )
        m = ((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))
        if np.any(m):
            scatter(out0, np.searchsorted(rb0_w, base[m]), vals[m])
        return out2, out0

    out = np.zeros(len(W_out), dtype=np.int64)

    def emit_pos(sub_b, new_p, sub_v):
        if len(sub_v) == 0:
            return
        if mode == "v0_to_v1":
            tw = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
        elif mode == "v1_pair_to_v0":
            tw2 = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
            tw = pair_two_stars_to_v0(tw2, w)
        elif mode == "v2_pair_r_to_v1":
            tw = pair_right_star_and_pos(sub_b, new_p, w)
        scatter(out, np.searchsorted(W_out, tw), sub_v)

    m = (hr == 0) & (ar == 0)
    if np.any(m):
        emit_pos(base[m], np.full(np.sum(m), w - 1, dtype=np.int32), vals[m])
    m = (hr == 2) & (ar == 0)
    if np.any(m):
        emit_pos(base[m], find_partner_vec(ws[m], w - 1, -1, L), vals[m])
    m = (hr == 0) & (ar == 2)
    if np.any(m):
        emit_pos(base[m], find_partner_vec(ws[m], w, -1, L), vals[m])
    return out


def higham_bincount_mul_hi(vec_f, z_src, z_dst, N, z_hi):
    """Higham Theorem 3.1 outward-rounded upper bound on z * sum_{src->dst} vec[src] (max in-degree <= 8)."""
    if len(z_src) == 0:
        return np.zeros(N, dtype=np.float64)
    # <= 8 nonnegative summands per bin -> relative error <= 8u/(1-8u) < 16u; then * z_hi adds <= 2u
    s_f = np.bincount(z_dst, weights=vec_f[z_src], minlength=N)
    return (s_f * z_hi) * (1.0 + 20.0 * EPS_U) + SUBNORM_PAD


def apply_col_range_hi_f(vec, ops, N, c_start, c_end, z_hi):
    for c in range(c_start, c_end):
        stay, z_src, z_dst = ops[c]
        nxt = higham_bincount_mul_hi(vec, z_src, z_dst, N, z_hi)
        nxt[stay] = add_hi(nxt[stay], vec[stay])
        vec = nxt
    return vec


def apply_row_hi_f(cur_rb, sh_idx, rb_idx, ops, N, z_hi):
    vec = np.zeros(N, dtype=np.float64)
    vec[sh_idx] = cur_rb
    vec = apply_col_range_hi_f(vec, ops, N, 0, len(ops), z_hi)
    return vec[rb_idx]


def attach_L_c0_hi_f(
    vec_rb, rb_words, W_target, w, z_hi, forbid_star_merge=False, pair_stars_to_v0=False, W0_target=None
):
    L = w + 1
    nz = np.flatnonzero(vec_rb != 0.0)
    ws = rb_words[nz] << 2
    vals = scalar_mul_hi(z_hi, vec_rb[nz])
    a0 = (ws >> 2) & 3
    base0 = ws & ~(np.int64(3) << 2)
    out_t = np.zeros(len(W_target), dtype=np.float64) if W_target is not None else None
    out_m0 = np.zeros(len(W0_target), dtype=np.float64) if W0_target is not None else None

    def emit(tw_raw, vv):
        if len(tw_raw) == 0:
            return
        if pair_stars_to_v0:
            tw0 = pair_two_stars_to_v0(tw_raw, L)
            idx = np.searchsorted(W0_target, tw0)
            s_add = bins_upper(idx, weights=vv, minlength=len(W0_target))
            out_m0[:] = add_hi(out_m0, s_add)
        else:
            idx = np.searchsorted(W_target, tw_raw)
            s_add = bins_upper(idx, weights=vv, minlength=len(W_target))
            out_t[:] = add_hi(out_t, s_add)

    m0 = a0 == 0
    if np.any(m0):
        emit(base0[m0] | np.int64(3), vals[m0])
        if w > 1:
            emit(base0[m0] | (np.int64(3) << 2), vals[m0])
    m1 = a0 == 1
    if np.any(m1):
        pp = find_partner_vec(ws[m1], 1, +1, L)
        tw = (base0[m1] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp))
        emit(tw, vals[m1])
    m3 = a0 == 3
    if np.any(m3) and not forbid_star_merge:
        idx = np.searchsorted(W0_target, base0[m3])
        s_add = bins_upper(idx, weights=vals[m3], minlength=len(W0_target))
        out_m0[:] = add_hi(out_m0, s_add)
    return out_t, out_m0


def attach_R_lastcol_hi_f(vec_in, W_in, w, z_hi, mode, W_out):
    L = w + 1
    nz = np.flatnonzero(vec_in != 0.0)
    ws = W_in[nz]
    vals = scalar_mul_hi(z_hi, vec_in[nz])
    hr = (ws >> (2 * (w - 1))) & 3
    ar = (ws >> (2 * w)) & 3
    clr = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
    base = ws & clr

    def add_bin(arr, target_w, tw, vv):
        if len(vv) == 0:
            return
        idx = np.searchsorted(target_w, tw)
        s_add = bins_upper(idx, weights=vv, minlength=len(target_w))
        arr[:] = add_hi(arr, s_add)

    if mode == "v1_to_v2_and_mrg0":
        rb2_w, rb0_w = W_out
        out2 = np.zeros(len(rb2_w), dtype=np.float64)
        out0 = np.zeros(len(rb0_w), dtype=np.float64)
        m = (hr == 0) & (ar == 0)
        if np.any(m):
            add_bin(out2, rb2_w, base[m] | (np.int64(3) << (2 * (w - 1))), vals[m])
        m = (hr == 2) & (ar == 0)
        if np.any(m):
            pp = find_partner_vec(ws[m], w - 1, -1, L)
            add_bin(
                out2, rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)), vals[m]
            )
        m = (hr == 0) & (ar == 2)
        if np.any(m):
            pp = find_partner_vec(ws[m], w, -1, L)
            add_bin(
                out2, rb2_w, (base[m] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)), vals[m]
            )
        m = ((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))
        if np.any(m):
            add_bin(out0, rb0_w, base[m], vals[m])
        return out2, out0

    out = np.zeros(len(W_out), dtype=np.float64)

    def emit_pos(sub_b, new_p, sub_v):
        if len(sub_v) == 0:
            return
        if mode == "v0_to_v1":
            tw = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
        elif mode == "v1_pair_to_v0":
            tw2 = (sub_b & ~(np.int64(3) << (2 * new_p))) | (np.int64(3) << (2 * new_p))
            tw = pair_two_stars_to_v0(tw2, w)
        elif mode == "v2_pair_r_to_v1":
            tw = pair_right_star_and_pos(sub_b, new_p, w)
        add_bin(out, W_out, tw, sub_v)

    m = (hr == 0) & (ar == 0)
    if np.any(m):
        emit_pos(base[m], np.full(np.sum(m), w - 1, dtype=np.int32), vals[m])
    m = (hr == 2) & (ar == 0)
    if np.any(m):
        emit_pos(base[m], find_partner_vec(ws[m], w - 1, -1, L), vals[m])
    m = (hr == 0) & (ar == 2)
    if np.any(m):
        emit_pos(base[m], find_partner_vec(ws[m], w, -1, L), vals[m])
    return out


def add_exact_geom_tail_hi_f(sum_vec, cur_vec, nxt_vec, label):
    """Higham outward-rounded geometric tail upper bound on sum_{k>=1} T^k cur_vec."""
    nz = nxt_vec > 0.0
    if not np.any(nz):
        return sum_vec
    if np.any(cur_vec[nz] == 0.0):
        raise ValueError(f"Zero cur in float geometric tail ({label})")
    ratios = np.nextafter(nxt_vec[nz] / cur_vec[nz], np.inf)
    gam = float(np.max(ratios))
    if not (0.0 <= gam < 1.0):
        raise ValueError(f"Geometric tail did not contract ({label}): gam={gam}")
    fac = float(np.nextafter(gam / np.nextafter(1.0 - gam, 0.0), np.inf))
    return add_hi(sum_vec, scalar_mul_hi(fac, cur_vec))


def solve_bw_and_3port_certified(
    w, G, p, q, need_upper, G1, P1, G0, P0, G2, P2_v2, P2_v0, need_A_lo=True, need_A_hi=True
):
    """Compute rigorous [lo, hi] enclosures for B_w(z) and (optionally) A_w(a, b) at exact rational z = p/q
    Memory-disciplined: builds V_2 only when A_w is requested, merges Case 2 after c=0, and chunks gluing."""
    t0 = time.time()
    if w == 1:
        zf = Fraction(p, q)
        bw_ex = zf * (1 + zf) / (1 - zf)
        bl = float(bw_ex)
        while Fraction(bl) > bw_ex:
            bl = float(np.nextafter(bl, 0.0))
        bh = float(bw_ex)
        while Fraction(bh) < bw_ex:
            bh = float(np.nextafter(bh, np.inf))
        A_lo = np.zeros((G, G), dtype=np.float64)
        A_hi = np.zeros((G, G), dtype=np.float64)
        for a in range(1, G + 1):
            za2 = zf ** (a + 2)
            for b in range(1, G + 1):
                val = za2 * (1 + zf - (zf**b)) / (1 - zf)
                fl = float(val)
                while Fraction(fl) > val:
                    fl = float(np.nextafter(fl, 0.0))
                fh = float(val)
                while Fraction(fh) < val:
                    fh = float(np.nextafter(fh, np.inf))
                A_lo[a - 1, b - 1] = fl
                A_hi[a - 1, b - 1] = fh
        return (
            bl,
            (bh if need_upper else None),
            (A_lo if need_A_lo else None),
            (A_hi if (need_upper and need_A_hi) else None),
            time.time() - t0,
        )

    assert G >= 2
    L = w + 1
    _, z_hi = z_interval(p, q)
    M0 = min(60, 20 + 2 * w)
    M1 = min(135, 35 + 6 * w)

    W0 = gen_words(L, 0)
    N0 = len(W0)
    rb0_mask = ((W0 >> (2 * w)) & 3) == 0
    rb0_w = W0[rb0_mask]
    rb0_idx = np.flatnonzero(rb0_mask).astype(np.int32)
    sh0_idx = np.searchsorted(W0, rb0_w << 2).astype(np.int32)
    ops0 = build_col_ops(W0, w)

    W1 = gen_words(L, 1)
    N1 = len(W1)
    rb1_mask = ((W1 >> (2 * w)) & 3) == 0
    rb1_w = W1[rb1_mask]
    rb1_idx = np.flatnonzero(rb1_mask).astype(np.int32)
    sh1_idx = np.searchsorted(W1, rb1_w << 2).astype(np.int32)
    ops1 = build_col_ops(W1, w)
    mir1_idx = np.searchsorted(rb1_w, mirror_words(rb1_w, w)).astype(np.int32)

    W2 = gen_words(L, 2)
    N2 = len(W2)
    rb2_mask = ((W2 >> (2 * w)) & 3) == 0
    rb2_w = W2[rb2_mask]
    rb2_idx = np.flatnonzero(rb2_mask).astype(np.int32)
    sh2_idx = np.searchsorted(W2, rb2_w << 2).astype(np.int32)
    ops2 = build_col_ops(W2, w, words0=W0) if w < 15 else None

    def checkpoint(msg):
        log(f"{w} {msg} {time.time() - t0:.2f}s {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}")

    checkpoint("operators")

    # Precompute occupancy compression once per width w
    m0_arr, p0_arr, cnt0 = compress_occ(rb0_w, w)
    m1_arr, p1_arr, cnt1 = compress_occ(rb1_w, w)

    def glue_chunked(
        A_mat, U_arr, D_arr, m_arr, p_arr, cnt_arr, G_dict, P_dict, k_range, m_len_fn, mm, a_fn
    ):
        CHUNK = 256
        for k in k_range:
            m_len = m_len_fn(k)
            idx_k = np.flatnonzero(cnt_arr == m_len)
            if len(idx_k) == 0:
                continue
            u_masks = np.unique(m_arr[idx_k])
            col_all = np.searchsorted(u_masks, m_arr[idx_k])
            row_all = np.searchsorted(P_dict[k], p_arr[idx_k])
            n_p = len(P_dict[k])
            n_m_tot = len(u_masks)
            Gk = G_dict[k]
            for c0 in range(0, n_m_tot, CHUNK):
                c1 = min(c0 + CHUNK, n_m_tot)
                n_m = c1 - c0
                sel = (col_all >= c0) & (col_all < c1)
                if not np.any(sel):
                    continue
                ix = idx_k[sel]
                rr = row_all[sel]
                cc = col_all[sel] - c0
                U_blk = np.zeros((G, n_p * n_m), dtype=np.float64)
                D_blk = np.zeros((n_p, G * n_m), dtype=np.float64)
                U_blk[:, rr * n_m + cc] = U_arr[:, ix]
                for g in range(G):
                    D_blk[rr, g * n_m + cc] = D_arr[g, ix]
                GD = mm(Gk, D_blk)
                GD_mat = GD.reshape(n_p, G, n_m).transpose(1, 0, 2).reshape(G, n_p * n_m)
                A_mat = a_fn(A_mat, mm(U_blk, GD_mat.T))
        return A_mat

    def run_lower_int():
        nonlocal ops1, ops2

        mm = mm_lo
        s_fn = sum_lo
        a_fn = add_lo

        # 1. u0_rb = (I - T_0)^{-1} e_empty in bit-exact scaled int64 (lower bound)
        u0_i = np.zeros(len(rb0_w), dtype=np.int64)
        cur0 = np.zeros(len(rb0_w), dtype=np.int64)
        cur0[0] = SCALE_INT
        for _ in range(M0):
            assert int(cur0.max()) < (1 << 52)
            u0_i += cur0
            nxt0 = apply_row_int(cur0, sh0_idx, rb0_idx, ops0, N0, p, q, False)
            nxt0[0] = 0
            cur0 = nxt0
        u0_i += cur0

        # 2. f1_rb, b1_rb, F1_L in bit-exact scaled int64 (lower bound)
        v1_L, _ = attach_L_c0_int(u0_i, rb0_w, W1, w, p, q, False)
        v1_L_mid = apply_col_range_int(v1_L, ops1, N1, 1, w - 1, p, q, False)
        f1_i = apply_col_range_int(v1_L_mid, ops1, N1, w - 1, w, p, q, False)[rb1_idx]
        b1_i = f1_i[mir1_idx]

        F1_i = np.zeros(len(rb1_w), dtype=np.int64)
        cur1 = f1_i.copy()
        for _ in range(M1):
            assert int(cur1.max()) < (1 << 52)
            F1_i += cur1
            cur1 = apply_row_int(cur1, sh1_idx, rb1_idx, ops1, N1, p, q, False)
        F1_i += cur1

        assert int(u0_i.max()) < (1 << 52) and int(F1_i.max()) < (1 << 52)
        u0_f = u0_i.astype(np.float64) / SCALE_F
        F1_f = F1_i.astype(np.float64) / SCALE_F
        b1_f = b1_i.astype(np.float64) / SCALE_F

        # 3. B_w = B_same + 2 * B_lt
        nz_r = np.flatnonzero(v1_L_mid != 0)
        ws_r = W1[nz_r]
        vs_r_i = checked_floor_edge(v1_L_mid[nz_r], p, q)
        hr = (ws_r >> (2 * (w - 1))) & 3
        ar = (ws_r >> (2 * w)) & 3
        clr_r = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
        base_r = ws_r & clr_r
        m_mrg = (((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))) & (base_r == 0)
        b_same_int = sum(map(int, vs_r_i[m_mrg]))
        assert b_same_int < (1 << 52)
        B_same = float(b_same_int) / SCALE_F

        v2_w_l, v2_v_l = [], []
        m_00 = (hr == 0) & (ar == 0)
        if np.any(m_00):
            v2_w_l.append(base_r[m_00] | (np.int64(3) << (2 * (w - 1))))
            v2_v_l.append(vs_r_i[m_00])
        m_20 = (hr == 2) & (ar == 0)
        if np.any(m_20):
            pp = find_partner_vec(ws_r[m_20], w - 1, -1, L)
            v2_w_l.append((base_r[m_20] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)))
            v2_v_l.append(vs_r_i[m_20])
        m_02 = (hr == 0) & (ar == 2)
        if np.any(m_02):
            pp = find_partner_vec(ws_r[m_02], w, -1, L)
            v2_w_l.append((base_r[m_02] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)))
            v2_v_l.append(vs_r_i[m_02])

        if v2_w_l:
            g2_w = np.concatenate(v2_w_l)
            g2_vi = np.concatenate(v2_v_l)
            m2_a, p2_a, cnt2 = compress_occ(g2_w, w)
            for k in range(w // 2):
                m_len = 2 * k + 2
                i2 = np.flatnonzero(cnt2 == m_len)
                i0 = np.flatnonzero(cnt0 == m_len)
                if len(i2) == 0 or len(i0) == 0:
                    continue
                u_masks = np.unique(m0_arr[i0])
                Y = np.zeros((len(P2_v0[k]), len(u_masks)), dtype=np.float64)
                Y[np.searchsorted(P2_v0[k], p0_arr[i0]), np.searchsorted(u_masks, m0_arr[i0])] = u0_f[i0]
                X_i = np.zeros((len(P2_v2[k]), len(u_masks)), dtype=np.int64)
                scatter(
                    X_i,
                    (np.searchsorted(P2_v2[k], p2_a[i2]), np.searchsorted(u_masks, m2_a[i2])),
                    g2_vi[i2],
                )
                assert int(X_i.max()) < (1 << 52)
                X = X_i.astype(np.float64) / SCALE_F
                GY = mm(G2[k], Y)
                B_same = float(a_fn(B_same, s_fn(GY * X)))

        B_lt = 0.0
        for k in range((w + 1) // 2):
            m_len = 2 * k + 1
            i1 = np.flatnonzero(cnt1 == m_len)
            if len(i1) == 0:
                continue
            u_masks = np.unique(m1_arr[i1])
            col = np.searchsorted(u_masks, m1_arr[i1])
            row = np.searchsorted(P1[k], p1_arr[i1])
            X = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            Y = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            X[row, col] = F1_f[i1]
            Y[row, col] = b1_f[i1]
            GY = mm(G1[k], Y)
            B_lt = float(a_fn(B_lt, s_fn(GY * X)))
        Bw = float(a_fn(B_same, 2.0 * B_lt))
        checkpoint("B")
        del X, Y, GY, u0_i, u0_f, F1_f, b1_f, nz_r, ws_r, vs_r_i, base_r, v2_w_l, v2_v_l
        if not need_A_lo:
            return Bw, None

        # 4. 3-port A_w Case 1 (y_L <= a - 1) in bit-exact scaled int64
        v1_tmp = np.zeros(N1, dtype=np.int64)
        v1_tmp[sh1_idx] = F1_i
        v1_tmp = apply_col_range_int(v1_tmp, ops1, N1, 0, w - 1, p, q, False)
        u0_y0 = attach_R_lastcol_int(
            v1_tmp, W1, w, p, q, False, "v1_pair_to_v0", rb0_w
        ) + attach_R_lastcol_int(v1_L_mid, W1, w, p, q, False, "v1_pair_to_v0", rb0_w)
        cur_u0 = u0_y0
        cur_u1 = b1_i.copy()

        U0_bot = np.zeros((G, len(rb0_w)), dtype=np.float64)
        U1_bot_i = np.zeros((G, len(rb1_w)), dtype=np.int64)
        for a in range(1, G + 1):
            assert int(cur_u0.max()) < (1 << 52)
            U0_bot[a - 1] = cur_u0.astype(np.float64) / SCALE_F
            U1_bot_i[a - 1] = cur_u1
            if a < G:
                nxt_u0 = apply_row_int(cur_u0, sh0_idx, rb0_idx, ops0, N0, p, q, False)
                _, inj_v0 = attach_L_c0_int(
                    cur_u1,
                    rb1_w,
                    None,
                    w,
                    p,
                    q,
                    False,
                    forbid_star_merge=True,
                    pair_stars_to_v0=True,
                    W0_target=W0,
                )
                inj_v0 = apply_col_range_int(inj_v0, ops0, N0, 1, w, p, q, False)[rb0_idx]
                cur_u0 = nxt_u0 + inj_v0
                cur_u1 = apply_row_int(cur_u1, sh1_idx, rb1_idx, ops1, N1, p, q, False)

        D0_top = np.zeros((G, len(rb0_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v1_t = np.zeros(N1, dtype=np.int64)
            v1_t[sh1_idx] = U1_bot_i[b - 1]
            v1_t = apply_col_range_int(v1_t, ops1, N1, 0, w - 1, p, q, False)
            d0_i = attach_R_lastcol_int(v1_t, W1, w, p, q, False, "v1_pair_to_v0", rb0_w)
            assert int(d0_i.max()) < (1 << 52)
            D0_top[b - 1] = d0_i.astype(np.float64) / SCALE_F

        A_mat = np.zeros((G, G), dtype=np.float64)
        A_mat = glue_chunked(
            A_mat,
            U0_bot,
            D0_top,
            m0_arr,
            p0_arr,
            cnt0,
            G0,
            P0,
            range(1, w // 2 + 1),
            lambda k: 2 * k,
            mm,
            a_fn,
        )
        del U0_bot, D0_top, v1_t, F1_i, cur1, cur_u0, cur_u1, u0_y0, inj_v0, nxt_u0
        checkpoint("A0")
        if w >= 15:
            assert not need_upper
            ops1 = None
            ops2 = build_col_ops(W2, w, words0=W0)
            checkpoint("ops2")

        # 5. 3-port A_w Case 2 (y_L >= a) in bit-exact scaled int64 (MERGED after c = 0 -> 2x faster!)
        c2_gt, c0_gt = attach_R_lastcol_int(
            v1_tmp, W1, w, p, q, False, "v1_to_v2_and_mrg0", (rb2_w, rb0_w)
        )
        c2_eq, c0_eq = attach_R_lastcol_int(
            v1_L_mid, W1, w, p, q, False, "v1_to_v2_and_mrg0", (rb2_w, rb0_w)
        )
        cur2 = c2_gt + c2_eq
        cur0_c2 = c0_gt + c0_eq

        del c2_gt, c2_eq, c0_gt, c0_eq, v1_tmp, v1_L_mid, v1_L, b1_i, f1_i
        D1_top = np.zeros((G, len(rb1_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v2_r = np.zeros(N2, dtype=np.int64)
            v2_r[sh2_idx] = cur2
            v0_r = np.zeros(N0, dtype=np.int64)
            v0_r[sh0_idx] = cur0_c2
            # Step c = 0 on (v0_r, v2_r)
            s0, zs0, zd0 = ops0[0]
            n0 = exact_bincount_mul(v0_r, zs0, zd0, N0, p, q, False)
            n0[s0] += v0_r[s0]
            s2, zs2, zd2, ms, md0 = ops2[0]
            n2 = exact_bincount_mul(v2_r, zs2, zd2, N2, p, q, False)
            n2[s2] += v2_r[s2]
            if len(ms):
                n0 += exact_bincount_mul(v2_r, ms, md0, N0, p, q, False)
            # Inject L at c = 0 and merge immediately (exact linearity!)
            v2_inj, v0_inj = attach_L_c0_int(
                U1_bot_i[b - 1],
                rb1_w,
                W2,
                w,
                p,
                q,
                False,
                forbid_star_merge=False,
                pair_stars_to_v0=False,
                W0_target=W0,
            )
            v0_tot = n0 + v0_inj
            v2_tot = n2 + v2_inj
            # Run c = 1..w-2 ONCE on merged (v0_tot, v2_tot)
            for c in range(1, w - 1):
                s0, zs0, zd0 = ops0[c]
                n0 = exact_bincount_mul(v0_tot, zs0, zd0, N0, p, q, False)
                n0[s0] += v0_tot[s0]
                s2, zs2, zd2, ms, md0 = ops2[c]
                n2 = exact_bincount_mul(v2_tot, zs2, zd2, N2, p, q, False)
                n2[s2] += v2_tot[s2]
                if len(ms):
                    n0 += exact_bincount_mul(v2_tot, ms, md0, N0, p, q, False)
                v0_tot, v2_tot = n0, n2
            d1_i = attach_R_lastcol_int(
                v0_tot, W0, w, p, q, False, "v0_to_v1", rb1_w
            ) + attach_R_lastcol_int(v2_tot, W2, w, p, q, False, "v2_pair_r_to_v1", rb1_w)
            assert int(d1_i.max()) < (1 << 52)
            D1_top[b - 1] = d1_i.astype(np.float64) / SCALE_F

            if b < G:
                s0, zs0, zd0 = ops0[w - 1]
                n0 = exact_bincount_mul(v0_tot, zs0, zd0, N0, p, q, False)
                n0[s0] += v0_tot[s0]
                s2, zs2, zd2, ms, md0 = ops2[w - 1]
                n2 = exact_bincount_mul(v2_tot, zs2, zd2, N2, p, q, False)
                n2[s2] += v2_tot[s2]
                if len(ms):
                    n0 += exact_bincount_mul(v2_tot, ms, md0, N0, p, q, False)
                cur2 = n2[rb2_idx]
                cur0_c2 = n0[rb0_idx]

        if w >= 15:
            ops2 = None
        del v2_r, v0_r, v2_tot, v0_tot, v2_inj, v0_inj, n0, n2, cur2, cur0_c2
        checkpoint("A1")
        # The integers are no longer used. Reuse the same storage one
        # row at a time to bound peak memory during the last gluing.
        assert 0 <= int(U1_bot_i.min()) and int(U1_bot_i.max()) < (1 << 52)
        U1_bot_f = U1_bot_i.view(np.float64)
        for row in range(G):
            U1_bot_f[row] = U1_bot_i[row].astype(np.float64) / SCALE_F
        del U1_bot_i
        A_mat = glue_chunked(
            A_mat,
            U1_bot_f,
            D1_top,
            m1_arr,
            p1_arr,
            cnt1,
            G1,
            P1,
            range((w + 1) // 2),
            lambda k: 2 * k + 1,
            mm,
            a_fn,
        )
        return Bw, A_mat

    def run_upper_hi_f():
        mm = mm_hi
        s_fn = sum_hi
        a_fn = add_hi

        # 1. u0_rb upper bound in Higham outward-rounded float64 + exact geometric tail
        u0_f = np.zeros(len(rb0_w), dtype=np.float64)
        cur0 = np.zeros(len(rb0_w), dtype=np.float64)
        cur0[0] = 1.0
        for _ in range(M0):
            u0_f = add_hi(u0_f, cur0)
            nxt0 = apply_row_hi_f(cur0, sh0_idx, rb0_idx, ops0, N0, z_hi)
            nxt0[0] = 0.0
            cur0 = nxt0
        u0_f = add_hi(u0_f, cur0)
        nxt0 = apply_row_hi_f(cur0, sh0_idx, rb0_idx, ops0, N0, z_hi)
        nxt0[0] = 0.0
        u0_f = add_exact_geom_tail_hi_f(u0_f, cur0, nxt0, f"V0 w={w}")

        # 2. f1_rb, b1_rb, F1_L upper bound + exact geometric tail
        v1_L, _ = attach_L_c0_hi_f(u0_f, rb0_w, W1, w, z_hi)
        v1_L_mid = apply_col_range_hi_f(v1_L, ops1, N1, 1, w - 1, z_hi)
        f1_f = apply_col_range_hi_f(v1_L_mid, ops1, N1, w - 1, w, z_hi)[rb1_idx]
        b1_f = f1_f[mir1_idx]

        F1_f = np.zeros(len(rb1_w), dtype=np.float64)
        cur1 = f1_f.copy()
        for _ in range(M1):
            F1_f = add_hi(F1_f, cur1)
            cur1 = apply_row_hi_f(cur1, sh1_idx, rb1_idx, ops1, N1, z_hi)
        F1_f = add_hi(F1_f, cur1)
        nxt1 = apply_row_hi_f(cur1, sh1_idx, rb1_idx, ops1, N1, z_hi)
        F1_f = add_exact_geom_tail_hi_f(F1_f, cur1, nxt1, f"V1 w={w}")

        # 3. B_w upper bound
        nz_r = np.flatnonzero(v1_L_mid != 0.0)
        ws_r = W1[nz_r]
        vs_r_f = scalar_mul_hi(z_hi, v1_L_mid[nz_r])
        hr = (ws_r >> (2 * (w - 1))) & 3
        ar = (ws_r >> (2 * w)) & 3
        clr_r = ~((np.int64(3) << (2 * (w - 1))) | (np.int64(3) << (2 * w)))
        base_r = ws_r & clr_r
        m_mrg = (((hr == 3) & (ar == 0)) | ((hr == 0) & (ar == 3))) & (base_r == 0)
        B_same = s_fn(vs_r_f[m_mrg])

        v2_w_l, v2_v_l = [], []
        m_00 = (hr == 0) & (ar == 0)
        if np.any(m_00):
            v2_w_l.append(base_r[m_00] | (np.int64(3) << (2 * (w - 1))))
            v2_v_l.append(vs_r_f[m_00])
        m_20 = (hr == 2) & (ar == 0)
        if np.any(m_20):
            pp = find_partner_vec(ws_r[m_20], w - 1, -1, L)
            v2_w_l.append((base_r[m_20] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)))
            v2_v_l.append(vs_r_f[m_20])
        m_02 = (hr == 0) & (ar == 2)
        if np.any(m_02):
            pp = find_partner_vec(ws_r[m_02], w, -1, L)
            v2_w_l.append((base_r[m_02] & ~(np.int64(3) << (2 * pp))) | (np.int64(3) << (2 * pp)))
            v2_v_l.append(vs_r_f[m_02])

        if v2_w_l:
            g2_w = np.concatenate(v2_w_l)
            g2_vf = np.concatenate(v2_v_l)
            m2_a, p2_a, cnt2 = compress_occ(g2_w, w)
            for k in range(w // 2):
                m_len = 2 * k + 2
                i2 = np.flatnonzero(cnt2 == m_len)
                i0 = np.flatnonzero(cnt0 == m_len)
                if len(i2) == 0 or len(i0) == 0:
                    continue
                u_masks = np.unique(m0_arr[i0])
                Y = np.zeros((len(P2_v0[k]), len(u_masks)), dtype=np.float64)
                Y[np.searchsorted(P2_v0[k], p0_arr[i0]), np.searchsorted(u_masks, m0_arr[i0])] = u0_f[i0]
                n_p2 = len(P2_v2[k])
                n_m = len(u_masks)
                flat = np.searchsorted(P2_v2[k], p2_a[i2]) * n_m + np.searchsorted(u_masks, m2_a[i2])
                X = (bins_upper(flat, weights=g2_vf[i2], minlength=n_p2 * n_m)).reshape(n_p2, n_m)
                GY = mm(G2[k], Y)
                B_same = float(a_fn(B_same, s_fn(GY * X)))

        B_lt = 0.0
        for k in range((w + 1) // 2):
            m_len = 2 * k + 1
            i1 = np.flatnonzero(cnt1 == m_len)
            if len(i1) == 0:
                continue
            u_masks = np.unique(m1_arr[i1])
            col = np.searchsorted(u_masks, m1_arr[i1])
            row = np.searchsorted(P1[k], p1_arr[i1])
            X = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            Y = np.zeros((len(P1[k]), len(u_masks)), dtype=np.float64)
            X[row, col] = F1_f[i1]
            Y[row, col] = b1_f[i1]
            GY = mm(G1[k], Y)
            B_lt = float(a_fn(B_lt, s_fn(GY * X)))
        Bw = float(a_fn(B_same, 2.0 * B_lt))
        if not need_A_hi:
            return Bw, None

        # 4. 3-port A_w Case 1 upper bound
        v1_tmp = np.zeros(N1, dtype=np.float64)
        v1_tmp[sh1_idx] = F1_f
        v1_tmp = apply_col_range_hi_f(v1_tmp, ops1, N1, 0, w - 1, z_hi)
        cur_u0 = add_hi(
            attach_R_lastcol_hi_f(v1_tmp, W1, w, z_hi, "v1_pair_to_v0", rb0_w),
            attach_R_lastcol_hi_f(v1_L_mid, W1, w, z_hi, "v1_pair_to_v0", rb0_w),
        )
        cur_u1 = b1_f.copy()

        U0_bot = np.zeros((G, len(rb0_w)), dtype=np.float64)
        U1_bot = np.zeros((G, len(rb1_w)), dtype=np.float64)
        for a in range(1, G + 1):
            U0_bot[a - 1] = cur_u0
            U1_bot[a - 1] = cur_u1
            if a < G:
                nxt_u0 = apply_row_hi_f(cur_u0, sh0_idx, rb0_idx, ops0, N0, z_hi)
                _, inj_v0 = attach_L_c0_hi_f(
                    cur_u1,
                    rb1_w,
                    None,
                    w,
                    z_hi,
                    forbid_star_merge=True,
                    pair_stars_to_v0=True,
                    W0_target=W0,
                )
                inj_v0 = apply_col_range_hi_f(inj_v0, ops0, N0, 1, w, z_hi)[rb0_idx]
                cur_u0 = add_hi(nxt_u0, inj_v0)
                cur_u1 = apply_row_hi_f(cur_u1, sh1_idx, rb1_idx, ops1, N1, z_hi)

        D0_top = np.zeros((G, len(rb0_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v1_t = np.zeros(N1, dtype=np.float64)
            v1_t[sh1_idx] = U1_bot[b - 1]
            v1_t = apply_col_range_hi_f(v1_t, ops1, N1, 0, w - 1, z_hi)
            D0_top[b - 1] = attach_R_lastcol_hi_f(v1_t, W1, w, z_hi, "v1_pair_to_v0", rb0_w)

        A_mat = np.zeros((G, G), dtype=np.float64)
        A_mat = glue_chunked(
            A_mat,
            U0_bot,
            D0_top,
            m0_arr,
            p0_arr,
            cnt0,
            G0,
            P0,
            range(1, w // 2 + 1),
            lambda k: 2 * k,
            mm,
            a_fn,
        )
        del U0_bot, D0_top

        # 5. 3-port A_w Case 2 upper bound (MERGED after c = 0 -> 2x faster!)
        c2_gt, c0_gt = attach_R_lastcol_hi_f(v1_tmp, W1, w, z_hi, "v1_to_v2_and_mrg0", (rb2_w, rb0_w))
        c2_eq, c0_eq = attach_R_lastcol_hi_f(v1_L_mid, W1, w, z_hi, "v1_to_v2_and_mrg0", (rb2_w, rb0_w))
        cur2 = add_hi(c2_gt, c2_eq)
        cur0_c2 = add_hi(c0_gt, c0_eq)

        D1_top = np.zeros((G, len(rb1_w)), dtype=np.float64)
        for b in range(1, G + 1):
            v2_r = np.zeros(N2, dtype=np.float64)
            v2_r[sh2_idx] = cur2
            v0_r = np.zeros(N0, dtype=np.float64)
            v0_r[sh0_idx] = cur0_c2
            s0, zs0, zd0 = ops0[0]
            n0 = higham_bincount_mul_hi(v0_r, zs0, zd0, N0, z_hi)
            n0[s0] = add_hi(n0[s0], v0_r[s0])
            s2, zs2, zd2, ms, md0 = ops2[0]
            n2 = higham_bincount_mul_hi(v2_r, zs2, zd2, N2, z_hi)
            n2[s2] = add_hi(n2[s2], v2_r[s2])
            if len(ms):
                n0 = add_hi(n0, higham_bincount_mul_hi(v2_r, ms, md0, N0, z_hi))
            v2_inj, v0_inj = attach_L_c0_hi_f(
                U1_bot[b - 1],
                rb1_w,
                W2,
                w,
                z_hi,
                forbid_star_merge=False,
                pair_stars_to_v0=False,
                W0_target=W0,
            )
            v0_tot = add_hi(n0, v0_inj)
            v2_tot = add_hi(n2, v2_inj)
            for c in range(1, w - 1):
                s0, zs0, zd0 = ops0[c]
                n0 = higham_bincount_mul_hi(v0_tot, zs0, zd0, N0, z_hi)
                n0[s0] = add_hi(n0[s0], v0_tot[s0])
                s2, zs2, zd2, ms, md0 = ops2[c]
                n2 = higham_bincount_mul_hi(v2_tot, zs2, zd2, N2, z_hi)
                n2[s2] = add_hi(n2[s2], v2_tot[s2])
                if len(ms):
                    n0 = add_hi(n0, higham_bincount_mul_hi(v2_tot, ms, md0, N0, z_hi))
                v0_tot, v2_tot = n0, n2
            D1_top[b - 1] = add_hi(
                attach_R_lastcol_hi_f(v0_tot, W0, w, z_hi, "v0_to_v1", rb1_w),
                attach_R_lastcol_hi_f(v2_tot, W2, w, z_hi, "v2_pair_r_to_v1", rb1_w),
            )

            if b < G:
                s0, zs0, zd0 = ops0[w - 1]
                n0 = higham_bincount_mul_hi(v0_tot, zs0, zd0, N0, z_hi)
                n0[s0] = add_hi(n0[s0], v0_tot[s0])
                s2, zs2, zd2, ms, md0 = ops2[w - 1]
                n2 = higham_bincount_mul_hi(v2_tot, zs2, zd2, N2, z_hi)
                n2[s2] = add_hi(n2[s2], v2_tot[s2])
                if len(ms):
                    n0 = add_hi(n0, higham_bincount_mul_hi(v2_tot, ms, md0, N0, z_hi))
                cur2 = n2[rb2_idx]
                cur0_c2 = n0[rb0_idx]

        A_mat = glue_chunked(
            A_mat,
            U1_bot,
            D1_top,
            m1_arr,
            p1_arr,
            cnt1,
            G1,
            P1,
            range((w + 1) // 2),
            lambda k: 2 * k + 1,
            mm,
            a_fn,
        )
        return Bw, A_mat

    B_lo, A_lo = run_lower_int()
    B_hi, A_hi = run_upper_hi_f() if need_upper else (None, None)
    return B_lo, B_hi, A_lo, A_hi, time.time() - t0


# ==============================================================================
# PART 2: RIGOROUS 3-CUT -> 3-CUT OPERATORS B^{(w)}_{33} (w = 1..8)
# ==============================================================================

EMPTY_B = -10
OPEN_L_B = -1
OPEN_R_B = -2


def build_B33_engine_exact(w, p, q):
    """Build the single-row transition blocks for B^{(w)}_{33} in EXACT Fraction arithmetic first,
    then bound the rounding of the stored values."""
    t0 = time.time()
    zf = Fraction(p, q)

    def step_row_from_state(state, l_op, r_op):
        slots, mrg = state
        st0 = list(slots) + [EMPTY_B]
        l_ray = st0[0]
        if l_op == "on":
            if l_ray != EMPTY_B:
                return {}
            st0[0] = w + 2
            st0[w + 2] = 0
        elif l_op == "off":
            if l_ray == EMPTY_B:
                return {}
            if l_ray in (OPEN_L_B, OPEN_R_B):
                st0[w + 2] = l_ray
            else:
                st0[w + 2] = l_ray
                st0[l_ray] = w + 2
            st0[0] = EMPTY_B
        elif l_op == "openL":
            if l_ray != EMPTY_B or mrg == 1 or (OPEN_L_B in slots):
                return {}
            st0[w + 2] = OPEN_L_B

        cur = {(tuple(st0), mrg): 0}
        for c in range(w):
            col_slot = c + 1
            nxt = {}
            for (st, mg), wt in cur.items():
                a = st[col_slot]
                h = st[w + 2]
                in_ends = []
                if a != EMPTY_B:
                    in_ends.append(a)
                if h != EMPTY_B:
                    in_ends.append(h)
                rt_opts = (1,) if (c == w - 1 and r_op != "none") else ((0,) if c == w - 1 else (0, 1))
                for go_up in (0, 1):
                    for go_rt in rt_opts:
                        deg = len(in_ends) + go_up + go_rt
                        if deg != 0 and deg != 2:
                            continue
                        if deg == 0:
                            ns = list(st)
                            ns[col_slot] = EMPTY_B
                            ns[w + 2] = EMPTY_B
                            key = (tuple(ns), mg)
                            assert key not in nxt
                            nxt[key] = wt
                            continue
                        nwt = wt + 1
                        ns = list(st)
                        ns[col_slot] = EMPTY_B
                        ns[w + 2] = EMPTY_B
                        outs = []
                        if go_up:
                            outs.append(col_slot)
                        if go_rt:
                            outs.append(w + 2)
                        nmg = mg
                        ok = True
                        if len(in_ends) == 2:
                            e1, e2 = in_ends
                            if a == w + 2 and h == col_slot:
                                ok = False
                            elif (e1 == OPEN_L_B and e2 == OPEN_R_B) or (
                                e1 == OPEN_R_B and e2 == OPEN_L_B
                            ):
                                nmg = 1
                            elif e1 in (OPEN_L_B, OPEN_R_B) and e2 in (OPEN_L_B, OPEN_R_B):
                                ok = False
                            elif e1 in (OPEN_L_B, OPEN_R_B):
                                ns[e2] = e1
                            elif e2 in (OPEN_L_B, OPEN_R_B):
                                ns[e1] = e2
                            else:
                                if e1 == e2:
                                    ok = False
                                else:
                                    ns[e1] = e2
                                    ns[e2] = e1
                        elif len(in_ends) == 1:
                            e1 = in_ends[0]
                            o1 = outs[0]
                            if e1 in (OPEN_L_B, OPEN_R_B):
                                ns[o1] = e1
                            else:
                                ns[o1] = e1
                                ns[e1] = o1
                        else:
                            o1, o2 = outs
                            ns[o1] = o2
                            ns[o2] = o1
                        if not ok:
                            continue
                        key = (tuple(ns), nmg)
                        assert key not in nxt
                        nxt[key] = nwt
            cur = nxt

        out = {}
        for (st, mg), wt in cur.items():
            h_out = st[w + 2]
            r_ray = st[w + 1]
            ns = list(st[: w + 2])
            nmg = mg
            if r_op == "none":
                if h_out != EMPTY_B:
                    continue
            elif r_op == "on":
                if r_ray != EMPTY_B or h_out == EMPTY_B:
                    continue
                if h_out in (OPEN_L_B, OPEN_R_B):
                    ns[w + 1] = h_out
                else:
                    ns[w + 1] = h_out
                    ns[h_out] = w + 1
            elif r_op == "off":
                if r_ray == EMPTY_B or h_out == EMPTY_B:
                    continue
                if h_out == w + 1 and r_ray == w + 2:
                    continue
                ns[w + 1] = EMPTY_B
                e1, e2 = r_ray, h_out
                if (e1 == OPEN_L_B and e2 == OPEN_R_B) or (e1 == OPEN_R_B and e2 == OPEN_L_B):
                    nmg = 1
                elif e1 in (OPEN_L_B, OPEN_R_B) and e2 in (OPEN_L_B, OPEN_R_B):
                    continue
                elif e1 in (OPEN_L_B, OPEN_R_B):
                    ns[e2] = e1
                elif e2 in (OPEN_L_B, OPEN_R_B):
                    ns[e1] = e2
                else:
                    if e1 == e2:
                        continue
                    ns[e1] = e2
                    ns[e2] = e1
            elif r_op == "openR":
                if r_ray != EMPTY_B or h_out == EMPTY_B or mg == 1 or (OPEN_R_B in st[: w + 2]):
                    continue
                if h_out == OPEN_L_B:
                    nmg = 1
                elif h_out == OPEN_R_B:
                    continue
                else:
                    ns[h_out] = OPEN_R_B
            key = (tuple(ns), nmg)
            assert key not in out
            out[key] = wt
        return out

    INIT = (tuple([EMPTY_B] * (w + 2)), 0)
    DONE = (tuple([EMPTY_B] * (w + 2)), 1)
    ops_all = [
        ("none", "none"),
        ("on", "none"),
        ("off", "none"),
        ("openL", "none"),
        ("none", "on"),
        ("none", "off"),
        ("none", "openR"),
        ("on", "on"),
        ("on", "off"),
        ("on", "openR"),
        ("off", "on"),
        ("off", "off"),
        ("off", "openR"),
        ("openL", "on"),
        ("openL", "off"),
        ("openL", "openR"),
    ]
    smap = {INIT: 0}
    slist = [INIT]
    raw_edges = {op: [] for op in ops_all}
    idx = 0
    while idx < len(slist):
        st = slist[idx]
        for op in ops_all:
            res = step_row_from_state(st, op[0], op[1])
            for nst, wt in res.items():
                if nst not in smap:
                    smap[nst] = len(slist)
                    slist.append(nst)
                raw_edges[op].append((idx, smap[nst], wt))
        idx += 1

    # Each sector fixes whether the exterior wires are occupied and
    # whether the two unpaired endpoints have entered the horizontal sweep.
    def sector(st):
        slots, joined = st
        return (
            slots[0] != EMPTY_B,
            slots[-1] != EMPTY_B,
            bool(joined or OPEN_L_B in slots),
            bool(joined or OPEN_R_B in slots),
        )

    sizes, labels, local = {}, [], []
    for st in slist:
        c = sector(st)
        labels.append(c)
        local.append(sizes.get(c, 0))
        sizes[c] = sizes.get(c, 0) + 1
    weights = [zf**e for e in range(w + 1)]
    approx = [float(v) for v in weights]
    # Relative error at most 2u. Include that uncertainty in each
    # interval dot product instead of keeping two copies of every block.
    for v, a in zip(weights, approx):
        assert abs(Fraction(a) - v) <= Fraction(1, 2**52) * v
    blocks = {}
    for op, edges in raw_edges.items():
        for u, v, wt in edges:
            a, b = labels[u], labels[v]
            key = (a, b, *op)
            if key not in blocks:
                shape = (sizes[b], sizes[a])
                blocks[key] = np.zeros(shape)
            matrix = blocks[key]
            i, j = local[v], local[u]
            # Incoming and outgoing vertical bits fix all horizontal edges.
            assert matrix[i, j] == 0
            matrix[i, j] = approx[wt]

    log(f"  w={w}: {len(slist)} states, largest sector {max(sizes.values())}, {time.time() - t0:.2f}s")
    return sizes, blocks, local[smap[INIT]], local[smap[DONE]]


class Strip:
    """Row transfer with a bottom pair on the left, and either exit orientation.

    The first two phase indices count the left and right ports already used.
    Parallel matrix columns hold possible gaps between consecutive ports.
    """

    def __init__(self, engine, kind, G, up):
        sizes, blocks, first, last = engine
        self.G = G
        self.up = up
        left = ["on", "off", "openL"]
        right = ["openR", "on", "off"] if kind == "TT" else ["on", "off", "openR"]

        def label(i, j):
            return (i == 1, j == (2 if kind == "TT" else 1), i == 3, j >= (1 if kind == "TT" else 3))

        self.ops = {}
        self.sizes = {(i, j): sizes[label(i, j)] for i in range(4) for j in range(4)}
        # (i,j,a,b) advances from (i,j) to (i+a,j+b).
        for i, j in self.sizes:
            for a in range(1 + int(i < 3)):
                for b in range(1 + int(j < 3)):
                    key = (
                        label(i, j),
                        label(i + a, j + b),
                        left[i] if a else "none",
                        right[j] if b else "none",
                    )
                    if key in blocks:
                        M = blocks[key]
                    else:
                        M = np.zeros((self.sizes[i + a, j + b], self.sizes[i, j]))
                    self.ops[i, j, a, b] = M

        self.mm = mm = mm_hi if up else mm_lo
        self.add = add_hi if up else add_lo

        def outside(i, j, k):
            T = self.ops[i, j, 0, 0].copy()
            T[k, k] = 0.0  # no empty rows beyond the support
            e = np.zeros(len(T))
            e[k] = 1
            return geom_series_rig(T.T if i else T, e, 70, up, "outer")

        self.start = outside(0, 0, first)
        self.finish = outside(3, 3, last)
        self.from_left = np.zeros((G, self.sizes[1, 0]))
        self.from_right = np.zeros((G, self.sizes[2, 3]))
        M = self.ops
        self.from_left[0] = mm(M[0, 0, 1, 0], self.start[:, None]).ravel()
        self.from_right[0] = mm(M[2, 3, 1, 0].T, self.finish[:, None]).ravel()
        for k in range(1, G):
            self.from_left[k] = mm(self.from_left[k - 1 : k], M[1, 0, 0, 0].T)[0]
            self.from_right[k] = mm(self.from_right[k - 1 : k], M[2, 3, 0, 0])[0]
        self.low = mm(self.from_left, M[1, 0, 1, 0].T)
        self.high = mm(self.from_right, M[1, 3, 1, 0])

    def apply(self, X):
        mm, add, M, G = self.mm, self.add, self.ops, self.G
        # Below all right ports. Left gap arrays are indexed by elapsed
        # distance since the first port or remaining distance to the third.
        L = mm(X.T, self.low)
        H = mm(X, self.high)
        for k in range(G - 2, -1, -1):
            L[k] = add(L[k], mm(L[k + 1 : k + 2], M[2, 0, 0, 0].T)[0])
            H[k] = add(H[k], mm(H[k + 1 : k + 2], M[1, 3, 0, 0])[0])
        post = geom_series_rig(M[3, 0, 0, 0], mm(M[2, 0, 1, 0], L[:1].T).ravel(), 90, self.up, "post")
        pre = geom_series_rig(M[0, 3, 0, 0].T, mm(M[0, 3, 1, 0].T, H[:1].T).ravel(), 90, self.up, "pre")

        def forward(v, j, b):
            a, d, e, f = v
            r = mm(a[None, :], M[0, j, 0, b].T)[0]
            s = np.empty((G, self.sizes[1, j + b]))
            s[0] = mm(a[None, :], M[0, j, 1, b].T)[0]
            s[1:] = mm(d[:-1], M[1, j, 0, b].T)
            t = mm(X.T, mm(d, M[1, j, 1, b].T))
            t[:-1] = add(t[:-1], mm(e[1:], M[2, j, 0, b].T))
            u = add(mm(f[None, :], M[3, j, 0, b].T), mm(e[:1], M[2, j, 1, b].T))[0]
            return r, s, t, u

        def backward(v, j, b):
            a, d, e, f = v
            r = add(mm(a[None, :], M[0, j, 0, b]), mm(d[:1], M[0, j, 1, b]))[0]
            s = mm(mm(X, e), M[1, j, 1, b])
            s[:-1] = add(s[:-1], mm(d[1:], M[1, j, 0, b]))
            t = np.empty((G, self.sizes[2, j]))
            t[0] = mm(f[None, :], M[2, j, 1, b])[0]
            t[1:] = mm(e[:-1], M[2, j, 0, b])
            u = mm(f[None, :], M[3, j, 0, b])[0]
            return r, s, t, u

        v = forward((self.start, self.from_left, L, post), 0, 1)
        w = backward((pre, H, self.from_right, self.finish), 2, 1)
        D = sum(self.sizes[i, 2] * m for i, m in enumerate([1, G, G, 1]))
        U, V = np.empty((G, D)), np.empty((G, D))
        for k in range(G):
            U[k] = np.concatenate([a.ravel() for a in forward(v, 1, 1)])
            V[k] = np.concatenate([a.ravel() for a in w])
            if k + 1 < G:
                v = forward(v, 1, 0)
                w = backward(w, 2, 0)
        return mm(U, V.T)


def geom_series_rig(T_mat, v0, n_iters, round_up, label, reach=None):
    """Rigorous lower/upper bound on sum_{k>=0} T^k v0 for nonnegative T_mat and v0
    Restricts to exact algebraic reachable subspace `reach`.
    If round_up=True, certifies (I - T) y >= m > 0 for an explicit positive witness y > 0,
    proving rho(T) < 1 and (I - T)^{-1} r <= alpha * y where alpha = max_i (r_i / m_i) rounded up"""
    mm = mm_hi if round_up else mm_lo
    a_fn = add_hi if round_up else add_lo
    if reach is not None:
        T_sub = T_mat[np.ix_(reach, reach)]
        v_sub = v0[reach].copy()
    else:
        T_sub = T_mat
        v_sub = v0.copy()
    s_sub = np.zeros_like(v_sub)
    cur = v_sub
    for _ in range(n_iters):
        s_sub = a_fn(s_sub, cur)
        cur = mm(T_sub, cur.reshape(-1, 1)).ravel()
    if round_up:
        # Remaining tail is sum_{k>=0} T_sub^k cur = (I - T_sub)^{-1} cur.
        # Construct positive witness y approx (I - T_sub)^{-1} 1 and certify m = y - T_sub y > 0
        m_dim = len(v_sub)
        ones = np.ones(m_dim, dtype=np.float64)
        y = np.linalg.solve(np.eye(m_dim, dtype=np.float64) - T_sub, ones)
        if not np.all(y > 0.0):
            raise ValueError(f"B33 Neumann witness not strictly positive ({label})")
        Ty_hi = mm_hi(T_sub, y.reshape(-1, 1)).ravel()
        margin = sub_lo(y, Ty_hi)
        if not np.all(margin > 0.0):
            raise ValueError(
                f"B33 Neumann witness failed certification ({label}): min_margin={float(np.min(margin))}"
            )
        # cur <= alpha * margin <= alpha * (I - T_sub) y => (I - T_sub)^{-1} cur <= alpha * y
        alpha = float(np.max(np.nextafter(cur / margin, np.inf)))
        s_sub = add_hi(s_sub, scalar_mul_hi(alpha, y))
    else:
        s_sub = a_fn(s_sub, cur)
    if reach is not None:
        out = np.zeros_like(v0)
        out[reach] = s_sub
        return out
    return s_sub


def certify_tail(A_lo, A_hi, P_lo, P_hi, S_small_lo, X):
    """Return a certified lower bound on the total irreducible mass."""
    H, K, C = 14, 8, 7
    assert G_MAX == 80 and W_MAX == 15
    assert X.shape == (G_MAX, G_MAX) and np.isfinite(X).all() and np.min(X) > 0
    assert X.max() < 1
    t0 = time.monotonic()
    engines = {}
    for u in range(1, K + 1):
        E = build_B33_engine_exact(u, P_NUM, Q_DEN)
        for up in (False, True):
            engines[u, up] = (Strip(E, "TT", G_MAX, up), Strip(E, "TB", G_MAX, up))
        del E
    zero = np.zeros_like(X)

    def J(u, x, up):
        # Input is a FIXED nonnegative table, also used for the subtrahend.
        assert np.min(x) >= 0 and np.isfinite(x).all()
        if not x.any():
            return zero
        tt, tb = engines[u, up]
        value = (add_hi if up else add_lo)(tt.apply(x), tb.apply(x).T)
        if up:
            ps, aa, dot, times, plus, minus = P_lo, A_lo, dot_prod_lo, scalar_mul_lo, add_lo, sub_hi
        else:
            ps, aa, dot, times, plus, minus = P_hi, A_hi, dot_prod_hi, scalar_mul_hi, add_hi, sub_lo
        bad = zero
        for k in range(1, u):
            bad = plus(bad, times(2.0 * dot(ps[k].T, x), aa[u - k]))
        result = minus(value, bad)
        assert np.isfinite(result).all() and np.min(result) >= 0
        return result

    # First selected cut in [7,15]. J ignores intermediate selected cuts.
    # Only gaps at most 60 on both sides are directly counted at width 15.
    rl = []
    rh = []
    for j in range(K + 1):
        lo = P_lo[C + j]
        hi = P_hi[C + j] if j < K else None
        for i in range(j):
            lo = sub_lo(lo, J(j - i, rh[i], True))
            if j < K:
                hi = sub_hi(hi, J(j - i, rl[i], False))
        rl.append(lo)
        if j < K:
            assert np.all(lo <= hi)
            rh.append(hi)
    log(f"  first-cut lower mass at width 15 = {rl[K].sum():.10f}, seconds {time.monotonic() - t0:.2f}")

    # Group all last spacings using a triangular convolution. The virtual
    # differences may be signed. Never pass a signed array to a positive
    # transfer. Round each signed addition/subtraction with nextafter.
    def signed_J(u, x, up):
        pos = J(u, np.maximum(0.0, x), up)
        if np.min(x) >= 0:
            return pos
        neg = J(u, np.maximum(0.0, -x), not up)
        return np.nextafter(pos - neg, np.inf if up else -np.inf)

    U = {}
    v = X
    for u in range(1, K + 1):
        v = add_lo(v, P_lo[H + 1 - u])
        U[u] = v
    dl = {}
    dh = {}
    y = rl[K]
    for j in range(K, 0, -1):
        lo = hi = U[j]
        for k in range(j + 1, K + 1):
            lo = np.nextafter(lo - signed_J(k - j, dh[k], True), -np.inf)
            hi = np.nextafter(hi - signed_J(k - j, dl[k], False), np.inf)
        assert np.isfinite(lo).all() and np.isfinite(hi).all() and np.all(lo <= hi)
        dl[j] = lo
        dh[j] = hi
        y = np.nextafter(y + signed_J(j, lo, False), -np.inf)
    assert np.isfinite(y).all()

    # y <= b + F X. The two simple terms below give an independent
    # lower bound on b. Choose lambda by exact dyadic rational tests.
    source = add_lo(rl[K], J(1, P_lo[H], False))
    scale = Fraction(1)
    assert np.isfinite(source).all() and np.min(source) >= 0
    for idx in np.flatnonzero(y <= X):
        a, c, b = map(Fraction, (X.flat[idx], y.flat[idx], source.flat[idx]))
        if b <= 0:
            raise ArithmeticError("missing strict comparison source")
        scale = min(scale, b / (b + a - c))
    scale *= Fraction((1 << 32) - 1, 1 << 32)
    assert 0 < scale < 1
    for a, c, b in zip(X.flat, y.flat, source.flat):
        assert (1 - scale) * Fraction(b) + scale * Fraction(c) > scale * Fraction(a)
    log("  checked all 6400 strict subsolution inequalities")
    log(
        f"  minimum relative excess {float(np.min(y / X) - 1):.12g}, certified scale {float(scale):.12g}"
    )

    # Join at first selected cut. We count full spans >= 16, each exactly
    # once if represented. For the other side use widths through 14 and
    # the certified multiple of X for all larger widths.
    def pair(a, b):
        return 2 * Fraction(dot_prod_lo(a, b.T))

    base = S_small_lo
    tail = Fraction(0)
    for j, r in enumerate(rl):
        for i in range(W_MAX + 1 - C - j, H + 1):
            base += pair(r, P_lo[i])
        tail += pair(r, X)
    result = base + scale * tail
    log(
        f"  short part {float(base):.12g}, long part {float(scale * tail):.12g}, seconds {time.monotonic() - t0:.2f}"
    )
    log(f"  mass floor in units of 1e-12 = {result * 10**12 // 1}")
    return result


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization to retain all checks")
    assert np.finfo(np.float64).eps == 2 * EPS_U and np.nextafter(0.0, 1.0) > 0
    t_start = time.time()
    log(
        f"=== Square-Lattice SAW Certified Lower Bound: z = {P_NUM}/{Q_DEN} (mu_lo = {Q_DEN / P_NUM:.6f}), W={W_MAX}, G={G_MAX} ==="
    )

    G1, P1, G0, P0, G2, P2_v2, P2_v0 = build_all_gluing_matrices(7)
    log(f"[Init] Built exact Catalan gluing matrices ({time.time() - t_start:.2f}s)")

    # Both endpoints through width 14. Only lower estimates at 15.
    B_lo, B_hi = {}, {}
    A_lo, A_hi = {}, {}
    I_lo_f, I_hi_f = {}, {}
    P_lo, P_hi = {}, {}

    for w in range(1, W_MAX + 1):
        need_hi = w < W_MAX
        need_A_lo = True
        need_A_hi = w < W_MAX
        side = G_MAX if w < 15 else 60
        bl, bh, al, ah, dt = solve_bw_and_3port_certified(
            w,
            side,
            P_NUM,
            Q_DEN,
            need_hi,
            G1,
            P1,
            G0,
            P0,
            G2,
            P2_v2,
            P2_v0,
            need_A_lo=need_A_lo,
            need_A_hi=need_A_hi,
        )
        B_lo[w] = Fraction(bl)
        if need_hi:
            B_hi[w] = Fraction(bh)
            assert B_lo[w] <= B_hi[w], f"Inverted B enclosure at w={w}"
        if need_A_lo:
            A_lo[w] = al
        if need_A_hi:
            A_hi[w] = ah
            assert np.all(al <= ah), f"Inverted A enclosure at w={w}"

        if need_hi:
            il = B_lo[w] - sum(I_hi_f[k] * B_hi[w - k] for k in range(1, w))
            if il < 0:
                il = Fraction(0, 1)
            ih = B_hi[w] - sum(I_lo_f[k] * B_lo[w - k] for k in range(1, w))
            assert il <= ih
            I_lo_f[w] = il
            I_hi_f[w] = ih

        if need_A_lo:
            sub_hi_mat = np.zeros((side, side), dtype=np.float64)
            for k in range(1, w):
                ih_f = float(I_hi_f[k])
                while Fraction(ih_f) < I_hi_f[k]:
                    ih_f = float(np.nextafter(ih_f, np.inf))
                sub_hi_mat = add_hi(sub_hi_mat, scalar_mul_hi(ih_f, A_hi[w - k][:side, :side]))
            P_lo[w] = np.zeros((G_MAX, G_MAX))
            P_lo[w][:side, :side] = sub_lo(A_lo[w], sub_hi_mat)

        if need_A_hi:
            sub_lo_mat = np.zeros((G_MAX, G_MAX), dtype=np.float64)
            for k in range(1, w):
                il_f = float(I_lo_f[k])
                while Fraction(il_f) > I_lo_f[k]:
                    il_f = float(np.nextafter(il_f, 0.0))
                sub_lo_mat = add_lo(sub_lo_mat, scalar_mul_lo(il_f, A_lo[w - k]))
            P_hi[w] = sub_hi(A_hi[w], sub_lo_mat)
            assert np.all(P_lo[w] <= P_hi[w])

        gap_b = float(B_hi[w] - B_lo[w]) if need_hi else 0.0
        p_str = f"{np.sum(P_lo[w]):.6f}" if need_A_lo else "(recursive)"
        log(f"  [w={w:2d}] ({dt:5.2f}s) B_lo={float(B_lo[w]):.9f} (gap={gap_b:.2e}), sum(P_lo)={p_str}")

    # 3. Exact Fraction multiplier lower bound on S_small = sum_{i=1}^{W_MAX} I_i
    z = Fraction(P_NUM, Q_DEN)
    edge = z * (1 + z) / (1 - z) ** 2 - z**2 / ((1 - z**2) * (1 - z))
    width_two = 2 * z**4 * edge**2 / (1 - (z**2 / (1 - z)) ** 2)
    assert I_lo_f[2] <= width_two <= I_hi_f[2]
    q_mult = [Fraction(1, 1)]
    for k in range(1, W_MAX):
        qk = Fraction(1, 1) - sum(B_hi[j] * q_mult[k - j] for j in range(1, k + 1))
        if qk <= 0:
            raise ValueError(f"Non-positive multiplier q_{k} = {float(qk)}")
        q_mult.append(qk)
    S_small_lo = sum(q_mult[W_MAX - s] * B_lo[s] for s in range(1, W_MAX + 1))
    log(f"  small mass through width {W_MAX} about {float(S_small_lo):.10f}")

    assert len(WITNESS) == G_MAX**2 and min(WITNESS) > 0 and max(WITNESS) < 2**52
    trial = np.array(WITNESS, dtype=np.float64).reshape(G_MAX, G_MAX) / 2**52
    total = certify_tail(A_lo, A_hi, P_lo, P_hi, S_small_lo, trial)
    if total <= 1:
        raise ArithmeticError("irreducible mass test failed")
    log(
        f"Finished in {time.time() - t_start:.2f}s, peak RSS {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB on Linux"
    )
    print(json.dumps({"interval": [str(Fraction(Q_DEN, P_NUM)), UPPER_STR]}))


# Arbitrary trial weights for the long halves, in row-major order at
# scale 2**52. The proof above checks every coordinate directly.
# fmt: off
WITNESS = (
    9087678119491, 12056923595258, 13739878639122, 14844419047036, 15637440498803, 16240771075634, 16719086235547, 17110553461185,
    17439400688834, 17721839888523, 17969162090676, 18189476614652, 18388742885291, 18571410994203, 18740836313436, 18899558967450,
    19049499800837, 19192102848541, 19328442376165, 19459305404068, 19585256606585, 19706690128883, 19823871102608, 19936969150751,
    20046085205078, 20151272930376, 20252555622876, 20349939315092, 20443422823770, 20533005147826, 20618690789677, 20700493352954,
    20778437780557, 20852561451690, 20922914483758, 20989559396299, 21052570253307, 21112031500955, 21168036545373, 21220686244213,
    21270087255048, 21316350381958, 21359588888650, 21399916866808, 21437447590256, 21472291880698, 21504556358754, 21534341724946,
    21561740687440, 21586835573014, 21609695148510, 21630370215208, 21648886721057, 21665234306361, 21679345427301, 21691054765142,
    21700015290596, 21705516264940, 21706076222373, 21698514572288, 21505016279451, 21484246769680, 21467756983804, 21454044948741,
    21441488499105, 21428867291716, 21415297703921, 21400093659288, 21382656724425, 21362398253450, 21338678595505, 21310748394057,
    21277677448157, 21238252291389, 21190809693885, 21132937725938, 21060887426271, 20968317828433, 20843463077664, 20662586685391,
    6033813562236, 8617208043987, 10305270143275, 11518406456092, 12445198987802, 13184495768885, 13793802345182, 14309083887379,
    14754083682134, 15145160622748, 15493980513437, 15809093751354, 16096901331828, 16362270134157, 16608939879325, 16839802392086,
    17057100233012, 17262572665088, 17457566152936, 17643119992951, 17820033891723, 17988921980090, 18150256190090, 18304401234437,
    18451642629140, 18592209096013, 18726290194667, 18854050042761, 18975637808620, 19091195462893, 19200863371344, 19304784095473,
    19403104786546, 19495978410911, 19583564153189, 19666027163710, 19743537774788, 19816270404950, 19884402203302, 19948111566256,
    20007576528982, 20062973108961, 20114473600776, 20162244850779, 20206446470709, 20247228946620, 20284731517961, 20319079820490,
    20350382914853, 20378729438706, 20404182195316, 20426770057350, 20446474879974, 20463209022665, 20476773874366, 20486778720081,
    20492473370341, 20492389164353, 20483549201849, 20459643861414, 20244960159921, 20209268846786, 20179672442303, 20153804590641,
    20129295268633, 20104347386455, 20077614019898, 20047998793478, 20014499183560, 19976090845137, 19931630202787, 19879752155538,
    19818738009185, 19746317701581, 19659339505778, 19553163127335, 19420440681737, 19248483074119, 19013322919518, 18666171766976,
    4651548512308, 6948985940980, 8575152662391, 9811457137475, 10796941096485, 11610034938057, 12298830575569, 12894606685740,
    13418661992731, 13886053110891, 14307757126946, 14691979481247, 15044976055092, 15371588753571, 15675606743371, 15960018514402,
    16227193679106, 16479018101234, 16716997117216, 16942336091402, 17156004336401, 17358786393168, 17551323354148, 17734146241737,
    17907702803311, 18072378959497, 18228515697107, 18376422240383, 18516386131265, 18648680702008, 18773570488652, 18891314937412,
    19002170774640, 19106393275358, 19204236745284, 19295954384798, 19381797651461, 19462015322536, 19536852303057, 19606548293117,
    19671336323314, 19731441206591, 19787077906292, 19838449810174, 19885746868312, 19929143503074, 19968796139400, 20004840233101,
    20037386359896, 20066514858694, 20092268051666, 20114638283340, 20133548381934, 20148817918381, 20160101248285, 20166767585659,
    20167658091715, 20160577997592, 20141188685649, 20105492910078, 19873978750307, 19826671971190, 19786102492983, 19749419237808,
    19713802292710, 19677070482885, 19637531327243, 19593749377164, 19544360889556, 19487930368433, 19422821284848, 19347051405267,
    19258098088593, 19152599908774, 19025851292802, 18870865061162, 18676484004234, 18423340585685, 18074951665842, 17586610849458,
    3876377312446, 5954522132312, 7505538891615, 8733442552042, 9744059002048, 10599623311337, 11339640580791, 11990567916373,
    12570883985000, 13093948770170, 13569702474404, 14005716995898, 14407870492165, 14780794866133, 15128182446968, 15453003013194,
    15757662243849, 16044120744514, 16313985784738, 16568583427671, 16809016121712, 17036209128505, 17250948098058, 17453909512553,
    17645685202023, 17826802015607, 17997737354051, 18158931316835, 18310796029653, 18453722598071, 18588086183100, 18714249521126,
    18832565226624, 18943377097359, 19047020695605, 19143823367865, 19234103804305, 19318171313873, 19396324851751, 19468851895738,
    19536027173518, 19598111268236, 19655349093280, 19707968196776, 19756176839758, 19800161716222, 19840085126648, 19876081384284,
    19908251933380, 19936658460812, 19961312725774, 19982160785573, 19999057253333, 20011721137707, 20019655951239, 20021998501218,
    20017222103887, 20002529847490, 19974450793215, 19929204988285, 19684202814005, 19626935847171, 19576473243025, 19529646987844,
    19483324573494, 19435032766062, 19382791668183, 19324862782672, 19259542894729, 19184997301783, 19099100897000, 18999251957534,
    18882114842868, 18743221022490, 18576291190286, 18371984153667, 18115421747297, 17781059690100, 17332605057204, 16723018828376,
    3380588705469, 5291423178790, 6773086506608, 7982459972969, 9002598184732, 9883505137295, 10657674149687, 11347355946294,
    11968419337429, 12532565363611, 13048664521129, 13523597362949, 13962801576717, 14370639693086, 14750654139735, 15105749738869,
    15438328308623, 15750390719916, 16043616217680, 16319425253688, 16579029985290, 16823475211713, 17053671672187, 17270423135706,
    17474448307016, 17666398468969, 17846871471622, 18016422724276, 18175573686028, 18324818250216, 18464627459630, 18595452838077,
    18717728638628, 18831873206079, 18938289685539, 19037366227594, 19129475773179, 19214975567639, 19294206430679, 19367491861428,
    19435136969961, 19497427245096, 19554627136972, 19606978391420, 19654698060174, 19697976021655, 19736971783643, 19771810263519,
    19802575938659, 19829304471871, 19851970278353, 19870467278257, 19884577788044, 19893920028393, 19897855614716, 19895320816148,
    19884506748547, 19862939945371, 19827223938400, 19773668646890, 19517328339714, 19451033417592, 19391302915212, 19334731788935,
    19277943599658, 19218221491909, 19153330650801, 19081251261907, 18999955370653, 18907219332702, 18800437204525, 18676395206342,
    18530955871599, 18358568428117, 18151447100510, 17898096566910, 17580522820384, 17172802338946, 16636890926684, 15924582755408,
    3040604850854, 4824309561763, 6247334403060, 7436198564814, 8458135955165, 9354098354308, 10151107210674, 10867977983918,
    11518362024245, 12112500974505, 12658294596436, 13161977667467, 13628564223416, 14062148602975, 14466115952684, 14843294063737,
    15196066256940, 15526457654187, 15836202745470, 16126799297034, 16399551968279, 16655607882126, 16895985722743, 17121599527503,
    17333278026491, 17531780296676, 17717808247477, 17892016497483, 18055020068835, 18207400241669, 18349708947097, 18482471945829,
    18606191054201, 18721345589969, 18828393231716, 18927770426457, 19019892410882, 19105152970339, 19183923952342, 19256554596526,
    19323370661711, 19384673344094, 19440737952138, 19491812255281, 19538114409870, 19579830268566, 19617109806900, 19650062294327,
    19678749529346, 19703176113905, 19723275059286, 19738885735925, 19749718899830, 19755299349160, 19754869065272, 19747218710918,
    19730651540610, 19702714812660, 19660031001337, 19598933413065, 19332743995942, 19258016814690, 19189436769672, 19123404255784,
    19056337594059, 18985305520351, 18907839842072, 18821656011575, 18724415365789, 18613519105086, 18485896973796, 18337747612114,
    18164175307559, 17958636977155, 17712049374471, 17411283641496, 17038038443387, 16565560422708, 15954889276373, 15157587048264,
    2798106715935, 4484820071661, 5859600109736, 7028652450877, 8048091082745, 8952216131864, 9763868895934, 10499150795186,
    11169910104987, 11785172403930, 12352011573807, 12876103007303, 13362087717649, 13813819962200, 14234541139297, 14627005860687,
    14993576229210, 15336294355938, 15656939541004, 15957074206063, 16238081306697, 16501195035527, 16747526094120, 16978082477816,
    17193786475877, 17395488520162, 17583978313783, 17759993711616, 17924227715232, 18077333874237, 18219930418074, 18352603328574,
    18475908578498, 18590373683005, 18696498724440, 18794756967601, 18885595114696, 18969433301018, 19046664838618, 19117655753611,
    19182744088073, 19242238946595, 19296419240640, 19345532031581, 19389790356779, 19429370322294, 19464407165390, 19494989864854,
    19521153572663, 19542868776905, 19560025440895, 19572409183637, 19579664657712, 19581238236818, 19576286750752, 19563629459063,
    19541566515907, 19507639401989, 19458459888204, 19390351982632, 19115462782380, 19032739221087, 18955636358763, 18880386554161,
    18803228456211, 18721037347664, 18631129164168, 18530970712413, 18417929613507, 18289052925527, 18140836320147, 17968940545027,
    17767803215754, 17530075612684, 17245784800156, 16901628911084, 16479026169473, 15950916399563, 15278118950437, 14412729239533,
    2620289701024, 4232048675729, 5567010093248, 6717406562973, 7731453269644, 8638572115524, 9458448362923, 10205081770330,
    10888893999767, 11517930995625, 12098591335349, 12636087334024, 13134747989229, 13598224907752, 14029637048631, 14431675904393,
    14806684447871, 15156718156016, 15483593406401, 15788926596097, 16074166211024, 16340619313662, 16589473488818, 16821815011088,
    17038643810212, 17240885755381, 17429402616195, 17605000095741, 17768434241658, 17920416481720, 18061617559274, 18192670545268,
    18314173118862, 18426689239612, 18530750342781, 18626856157566, 18715475183111, 18797044902996, 18871971736763, 18940630759397,
    19003365151435, 19060485347733, 19112267827223, 19158953431807, 19200745083403, 19237804667205, 19270248765135, 19298142792063,
    19321492801951, 19340233892349, 19354213573403, 19363167579617, 19366684465735, 19364153804307, 19354727839233, 19337211353420,
    19309888433525, 19270280130201, 19214973452611, 19140268050512, 18857636648803, 18767278856526, 18681946237224, 18597722965355,
    18510688027355, 18417541193685, 18315399655170, 18201500047010, 18072939081354, 17926441566240, 17758118759349, 17563178393677,
    17335548881798, 17067385405115, 16748643656771, 16366007280632, 15900944962329, 15326520479008, 14603910223783, 13686351293869,
    2486577741832, 4039131906272, 5340460950308, 6472978223708, 7479237908638, 8385086471820, 9207845941855, 9959912181979,
    10650600277747, 11287185856079, 11875530425465, 12420474555999, 12926094835509, 13395877888306, 13832842446200, 14239628040338,
    14618561681330, 14971709571752, 15300918306820, 15607848358807, 15894001693599, 16160744725420, 16409327464330, 16640899478973,
    16856523149403, 17057184640051, 17243802889221, 17417236946135, 17578291912742, 17727723697209, 17866242811988, 17994517363646,
    18113175396970, 18222806694744, 18323964140288, 18417164726119, 18502890231415, 18581587631322, 18653669229056, 18719512528898,
    18779459806011, 18833817331323, 18882854185118, 18926800538843, 18965845263904, 19000132628968, 19029757765811, 19054760460078,
    19075116578723, 19090726182346, 19101397007602, 19106821594660, 19106546088351, 19099942595943, 19086143528049, 19063933004257,
    19031571542490, 18986552910702, 18925433893563, 18844483909127, 18554944524345, 18457285277501, 18364013383104, 18271082057702,
    18174428667808, 18070595185199, 17956519101338, 17829230000038, 17685585066589, 17522033628086, 17334377899312, 17117502312360,
    16865059246915, 16569199718800, 16219982316314, 15804297414658, 15303926517681, 14692408325721, 13931740726415, 12976766501060,
    2383215003688, 3887527647378, 5159381986201, 6274171096057, 7270363232098, 8171186793859, 8992207073246, 9744610849408,
    10436868597332, 11075661579372, 11666432978450, 12213731398014, 12721433698062, 13192895020930, 13631053594278, 14038506706586,
    14417567812708, 14770310894107, 15098605916514, 15404147774840, 15688480293786, 15953016296511, 16199054457121, 16427793452648,
    16640343810613, 16837737810431, 17020937685554, 17190842404378, 17348293246278, 17494078346125, 17628936403886, 17753559681126,
    17868596421305, 17974652776427, 18072294326551, 18162047260699, 18244399231667, 18319799932803, 18388661381367, 18451357915732,
    18508225857366, 18559562788467, 18605626372947, 18646632596153, 18682753278446, 18714112628462, 18740782530695, 18762776161566,
    18780039348768, 18792438949786, 18799747439439, 18801622967459, 18797589669882, 18786997605105, 18768956675483, 18742226596620,
    18705040879369, 18654863773375, 18588221130438, 18501351279304, 18205652257430, 18101019353894, 18000113937354, 17898774764367,
    17792815589751, 17678639841417, 17553028049313, 17412832593768, 17254713868669, 17074911235106, 16869023732539, 16631788673379,
    16356896789913, 16036649453891, 15661364570174, 15218305694162, 14689772912268, 14050056362790, 13262335731908, 12283395886155,
    2300634467844, 3764058357567, 5008917187679, 6105507952013, 7089332678285, 7981705691564, 8796895589727, 9545187726568,
    10234416720892, 10870812166876, 11459496445024, 12004792196131, 12510420184064, 12979631593603, 13415299946826, 13819987487694,
    14195994985494, 14545400424089, 14870089981013, 15171783397141, 15452055105112, 15712351990731, 15954008402527, 16178258847113,
    16386248707248, 16579043285542, 16757635381911, 16922951639985, 17075857845253, 17217163320417, 17347624584016, 17467948372780,
    17578794142722, 17680776115471, 17774464939276, 17860389020166, 17939035527578, 18010851110064, 18076242300613, 18135575610199,
    18189177257269, 18237332479323, 18280284351577, 18318231989098, 18351327991552, 18379674913179, 18403320487956, 18422251277424,
    18436384315440, 18445556338107, 18449510339081, 18447881355735, 18440170928228, 18425706230205, 18403573002991, 18372504992300,
    18330707906023, 18275617012108, 18203729297459, 18111254159635, 17810083855754, 17698814664881, 17590607904039, 17481204711653,
    17366314475888, 17242224235110, 17105585539245, 16953112043321, 16781323724870, 16586336224058, 16363679624893, 16108155449812,
    15813620075055, 15472640427704, 15075905140677, 14611174764719, 14061423538453, 13401902266046, 12597240169998, 11606391901355,
    2232010927271, 3659193267887, 4878217650567, 5955622937048, 6924744703044, 7805499698068, 8611205508398, 9351481895014,
    10033690146851, 10663720509330, 11246451783582, 11786032919487, 12286062867864, 12749710023871, 13179794731708, 13578848600140,
    13949158865684, 14292802807018, 14611675307897, 14907511469651, 15181905503402, 15436326681784, 15672132895521, 15890582197680,
    16092842629552, 16280000589500, 16453067923300, 16612987937117, 16760640488784, 16896846280116, 17022370490898, 17137925837407,
    17244175151987, 17341733536842, 17431170147388, 17513009649570, 17587733349014, 17655780017481, 17717546392515, 17773387342304,
    17823615642215, 17868501307223, 17908270406208, 17943103241016, 17973131761980, 17998436032233, 18019039526350, 18034903033988,
    18045916935600, 18051891737009, 18052547602193, 18047497279852, 18036219836281, 18018019096864, 17991956184960, 17956738900853,
    17910546102714, 17850786393007, 17773931762010, 17676166920451, 17370174608262, 17252625627790, 17137483867280, 17020410817720,
    16897032985009, 16763547210988, 16616510568557, 16452546360200, 16268104582771, 16059280510221, 15821683250410, 15550280344292,
    15239180858732, 14881295320286, 14467760992261, 13986923545355, 13422543161811, 12750981679140, 11938505977216, 10946378670993,
    2172402174316, 3565981593076, 4759340641989, 5816192063717, 6768275036900, 7634484919289, 8427444718943, 9156286088268,
    9828020550640, 10448284872383, 11021773326688, 11552500873844, 12043970232524, 12499282195488, 12921211422752, 13312260676174,
    13674701229379, 14010604135618, 14321865241964, 14610225718517, 14877289242006, 15124536552614, 15353337883496, 15564963609165,
    15760593376800, 15941323951318, 16108175930789, 16262099506681, 16403979403033, 16534639099013, 16654844454625, 16765306808125,
    16866685626281, 16959590749735, 17044584277417, 17122182125165, 17192855251633, 17257030568943, 17315091511725, 17367378252098,
    17414187507751, 17455771888457, 17492338711777, 17524048183147, 17551010832874, 17573284063572, 17590867663428, 17603698169182,
    17611642004429, 17614487627240, 17611933615940, 17603571040592, 17588856711785, 17567071324397, 17537251928984, 17498081571251,
    17447714451024, 17383536092429, 17301998704934, 17199268239419, 16889082134884, 16765635944610, 16643965712013, 16519673053425,
    16388326139732, 16246062688799, 16089386938420, 15914889697950, 15719031534066, 15497994466717, 15247547167851, 14962890034135,
    14638441309562, 14267506208615, 13841721848708, 13350077299137, 12777193213558, 12100642847332, 11288452342733, 10304258923123,
    2118210977973, 3479358210858, 4646508794868, 5681192634537, 6613954515239, 7462938538304, 8240259896895, 8954692695102,
    9612990095143, 10220598942051, 10782072438807, 11301320336618, 11781767088397, 12226455831931, 12638119524913, 13019231629872,
    13372043729830, 13698614538655, 14000833056881, 14280437558454, 14539031492022, 14778096979539, 14999006383834, 15203032268515,
    15391355994536, 15565075162508, 15725210041620, 15872709139047, 16008454027046, 16133263517759, 16247897288513, 16353059014757,
    16449399079108, 16537516890077, 16617962845335, 16691239967153, 16757805199835, 16818070380511, 16872402856104, 16921125731596,
    16964517699535, 17002812400132, 17036197251408, 17064811661987, 17088744546525, 17108031044547, 17122648366779, 17132510730057,
    17137463401851, 17137274091819, 17131620639400, 17120073041785, 17102066480672, 17076859399134, 17043466131675, 17000547061320,
    16946234882700, 16877896657246, 16791971194962, 16684613152075, 16370856141301, 16241926940151, 16114180057844, 15983179367040,
    15844462855540, 15694145292610, 15528726057702, 15344827080325, 15138999198131, 14907574781489, 14646533961726, 14351351808733,
    14016790302051, 13636579762299, 13202886967694, 12705378093991, 12129577876780, 11454330069196, 10649487522466, 9681073093960,
    2066831700438, 3395672057445, 4535591553366, 5546371116329, 6457638535015, 7286976134237, 8046123750464, 8743591117086,
    9385938346513, 9978467556019, 10525621369770, 11031223977138, 11498633158881, 11930839984645, 12330536812700, 12700165574696,
    13041953477194, 13357940437199, 13650000915077, 13919861782042, 14169117274992, 14399241703353, 14611600364838, 14807458980942,
    14987991884397, 15154289152723, 15307362817846, 15448152289998, 15577529100066, 15696301039142, 15805215784437, 15904964059716,
    15996182388475, 16079455466655, 16155318182645, 16224257306334, 16286712835080, 16343079003679, 16393704931670, 16438894892661,
    16478908160351, 16513958387383, 16544212468419, 16569788820942, 16590755033308, 16607124822600, 16618854263104, 16625837246243,
    16627899116764, 16624787786349, 16616161176168, 16601569079601, 16580426133051, 16551969991713, 16515194305237, 16468739632533,
    16410721139002, 16338492969001, 16248488035080, 16136858680625, 15820161885541, 15686200152255, 15552878210560, 15415746994278,
    15270346061261, 15112807562973, 14939677033123, 14747668286207, 14533472846400, 14293614107307, 14024315136076, 13721349558471,
    13379841259441, 12993960067648, 12556415201137, 12057563851344, 11483853445425, 10815424029915, 10023979528587, 9077897335685,
    2016407267623, 3312352003606, 4423727790545, 5408846814837, 6296604198347, 7104148528771, 7842934607424, 8521271508297,
    9145570779619, 9721020215968, 10251971859409, 10742176587147, 11194931963927, 11613179105995, 11999568639772, 12356507422857,
    12686192979990, 12990639872923, 13271700614351, 13531082738417, 13770363066819, 13990999829240, 14194343089478, 14381643782718,
    14554061589680, 14712671831890, 14858471510932, 14992384618111, 15115266808778, 15227909511488, 15331043550263, 15425342321231,
    15511424573673, 15589856817139, 15661155377014, 15725788115881, 15784175807773, 15836693169778, 15883669526106, 15925389090671,
    15962090829324, 15993967866782, 16021166403341, 16043784095735, 16061867874816, 16075411158589, 16084350393033, 16088560283516,
    16087847237280, 16081940301927, 16070478486031, 16052992578873, 16028878190571, 15997354167807, 15957396092908, 15907628202183,
    15846152869367, 15770317773059, 15676558567973, 15561035805217, 15242049959301, 15103546362683, 14965204368159, 14822589304678,
    14671276705547, 14507457787674, 14327771678591, 14129064365800, 13908200251619, 13661917783608, 13386699727249, 13078628961158,
    12733197108739, 12345015592355, 11907335562214, 11411203570717, 10843988645298, 10187126737511, 9414163681055, 8495769272896,
    1965654473678, 3227660468704, 4309041092254, 5266807022132, 6129235504694, 6913122799923, 7629696573677, 8287106026454,
    8891642294543, 9448397602394, 9961645130688, 10435068883164, 10871908670759, 11275055126944, 11647114378392, 11990453786509,
    12307235577746, 12599442514243, 12868898183433, 13117283509393, 13346150522017, 13556934044663, 13750961752009, 13929462903085,
    14093575972566, 14244355358426, 14382777284480, 14509745015494, 14626093471726, 14732593306600, 14829954517241, 14918829623953,
    14999816462236, 15073460605323, 15140257435676, 15200653879698, 15255049793061, 15303798999899, 15347209963884, 15385546080123,
    15419025556642, 15447820860224, 15472057704539, 15491813549559, 15507115588466, 15517938148258, 15524199097700, 15525754942190,
    15522394139347, 15513827948655, 15499677721757, 15479456776465, 15452543616260, 15418140722590, 15375208761598, 15322359769747,
    15257688807484, 15178544451397, 15081374905022, 14962360994197, 14641765571676, 14499253920228, 14356502494112, 14209119985885,
    14052752639640, 13883688746508, 13698693665605, 13494771364607, 13268977749571, 13018278254333, 12739421392506, 12428800291235,
    12082270943169, 11694879151167, 11260407377898, 10770577982465, 10213665391421, 9572380970591, 8822077790413, 7935633770866,
    1913733349145, 3140505347804, 4190418444746, 5119266462084, 5954771963324, 6713425238190, 7406260091848, 8041289093674,
    8624698565636, 9161494949368, 9655877938210, 10111466684528, 10531442725015, 10918643770280, 11275627573275, 11604717076068,
    11908033543656, 12187521786697, 12444970032559, 12682026046082, 12900210539277, 13100928536872, 13285479153371, 13455064089023,
    13610795067723, 13753700391402, 13884730727063, 14004764237810, 14114611139232, 14215017740172, 14306670030869, 14390196850869,
    14466172675305, 14535120035048, 14597511586489, 14653771843258, 14704278558496, 14749363760922, 14789314426511, 14824372778551,
    14854736192649, 14880556689999, 14901940004418, 14918944192013, 14931577729606, 14939796832520, 14943501764552, 14942531839174,
    14936658669704, 14925576999806, 14908892040420, 14886101486282, 14856569023182, 14819483639569, 14773794739658, 14718106883974,
    14650514032671, 14568373942281, 14468158339911, 14346081876758, 14024591737417, 13878650438117, 13732155509740, 13580787706543,
    13420295242015, 13247090487443, 13058086131050, 12850458858310, 12621464738456, 12368299360534, 12087975293215, 11777189865245,
    11432153344795, 11048331869456, 10620021138072, 10139596956744, 9596211709303, 8973816660566, 8249518515533, 7398303897975,
    1860146297662, 3050292533885, 4067334352848, 4965874043121, 5773104974030, 6505231904285, 7173109697595, 7784624395450,
    8345863688158, 8861751316748, 9336414152072, 9773405290860, 10175845357587, 10546515415362, 10887920312266, 11202333463011,
    11491829677247, 11758310094607, 12003521772080, 12229073527073, 12436449081103, 12627018179095, 12802046145479, 12962702188513,
    13110066677247, 13245137563875, 13368836066680, 13482011720293, 13585446870694, 13679860670620, 13765912633209, 13844205773705,
    13915289374109, 13979661384762, 14037770477013, 14090017758294, 14136758140144, 14178301363353, 14214912666269, 14246813093027,
    14274179424675, 14297143720828, 14315792454146, 14330165183441, 14340252595046, 14345993746852, 14347272307679, 14343911509349,
    14335667385285, 14322219643492, 14303159122096, 14277970036565, 14246003888530, 14206439450828, 14158219003517, 14099944941626,
    14029717059458, 13944911469251, 13842035495375, 13717352453027, 13395721679549, 13246972880222, 13097451510253, 12942935926271,
    12779299205800, 12603095576647, 12411397111327, 12201559729527, 11971041119078, 11717263945280, 11437497650234, 11128732731965,
    10787518880767, 10409723690319, 9990132746354, 9521746692766, 8994560376522, 8393718577561, 7698014422882, 6884434128631,
    1804658373507, 2956808111514, 3939709080289, 4806756018641, 5584611747540, 6289197250549, 6931190047041, 7518350194104,
    8056666095569, 8550977038887, 9005334389778, 9423221750757, 9807694798902, 10161473459458, 10487004855358, 10786507835603,
    11062005598333, 11315350427853, 11548243077755, 11762248405332, 11958808307854, 12139252643704, 12304808605354, 12456608860121,
    12595698685196, 12723042268960, 12839528293717, 12945974903214, 13043134129618, 13131695833263, 13212291209100, 13285495888022,
    13351832665248, 13411773869074, 13465743383364, 13514118334906, 13557230438595, 13595367006049, 13628771607730, 13657644388284,
    13682142021026, 13702377285700, 13718418233360, 13730286815129, 13737956864517, 13741351285332, 13740338253182, 13734726160524,
    13724256893607, 13708596807233, 13687324371732, 13659912743670, 13625704198874, 13583870958050, 13533352779192, 13472755764615,
    13400193157028, 13313069408072, 13207940426750, 13081133925206, 12760156311258, 12609261724480, 12457472784806, 12300684508081,
    12134910326785, 11956856712250, 11763760390483, 11553157090033, 11322702489965, 11070038914595, 10792681729029, 10487900175722,
    10152565303762, 9782924053637, 9374225040965, 8920060959664, 8411228151914, 7834011008065, 7168812500492, 6394503825992,
    1747233289370, 2860123198296, 3807793550987, 4642388175716, 5390019663559, 6066314022234, 6681763723421, 7243996706864,
    7758896687388, 8231213433522, 8664917887099, 9063419292816, 9429703533415, 9766424558362, 10075966948455, 10360490215486,
    10621961252456, 10862178908854, 11082793206616, 11285320801119, 11471157741587, 11641590220535, 11797803784326, 11940891324971,
    12071860081881, 12191637825403, 12301078337661, 12400966291684, 12492021601518, 12574903295132, 12650212961101, 12718497796310,
    12780253285033, 12835925522597, 12885913196924, 12930569239404, 12970202140652, 13005076938152, 13035415868873, 13061398686961,
    13083162629733, 13100802002475, 13114367303195, 13123863800846, 13129249470104, 13130432147661, 13127265729066, 13119545147524,
    13106999738417, 13089284376467, 13065967390827, 13036513558817, 13000259195154, 12956373996640, 12903800235975, 12841154108013,
    12766570504356, 12677492826518, 12570539122197, 12442117483979, 12122623070245, 11970275629862, 11817004900623, 11658835646779,
    11491931111671, 11313154799383, 11119908449539, 10909904014962, 10680988071109, 10431012289284, 10157724545425, 9858656235690,
    9530979706140, 9171297171131, 8775291315304, 8337111564904, 7848311367262, 7296255959062, 6662875575561, 5928809479501,
    1687981679254, 2760516781600, 3672075814748, 4473491858437, 5190295925080, 5837799399826, 6426295890537, 6963270707670,
    7454494398125, 7904620054067, 8317531928913, 8696559267304, 9044612963396, 9364276133241, 9657866226338, 9927479058744,
    10175021073572, 10402233751590, 10610712665600, 10801922777872, 10977211035764, 11137816959560, 11284881698273, 11419455876971,
    11542506466215, 11654922845419, 11757522176263, 11851054185370, 11936205427573, 12013603080634, 12083818320259, 12147369302246,
    12204723780935, 12256301377574, 12302475512199, 12343575011104, 12379885387788, 12411649805108, 12439069712656, 12462305155920,
    12481474731082, 12496655129608, 12507880215746, 12515139561852, 12518376354277, 12517484544564, 12512305075069, 12502620932587,
    12488150651220, 12468539675778, 12443348626779, 12412036823375, 12373938168133, 12328224195242, 12273845111314, 12209434008136,
    12133156042501, 12042504495103, 11934173133769, 11804665772296, 11487512932520, 11334424163632, 11180466849832, 11021803658639,
    10854752491698, 10676334619330, 10484113738283, 10275971645121, 10049936463196, 9804057085271, 9536299010238, 9244437968325,
    8925926479124, 8577696982049, 8195836264082, 7775013926629, 7307494317961, 6781661989191, 6180888484395, 5487464331774,
    1627119182220, 2658413193234, 3533205285692, 4300949846700, 4986558461764, 5605003320266, 6166361735655, 6677963304345,
    7145455166145, 7573385448073, 7965544804044, 8325176562523, 8655111446500, 8957857110239, 9235659676173, 9490547421095,
    9724362795924, 9938786640986, 10135357061818, 10315484554478, 10480464432494, 10631487251121, 10769647706542, 10895952335831,
    11011326249545, 11116619068648, 11212610182489, 11300013425636, 11379481243957, 11451608400271, 11516935266819, 11575950731420,
    11629094745757, 11676760530081, 11719296448442, 11757007567052, 11790156895291, 11818966316390, 11843617199829, 11864250684241,
    11880967588695, 11893827910365, 11902849860030, 11908008368887, 11909232986944, 11906405056733, 11899354002048, 11887852499057,
    11871610170945, 11850265245228, 11823373255060, 11790391202002, 11750654377982, 11703340797648, 11647414314775, 11581531986619,
    11503897998489, 11412066307004, 11302819291475, 11172770157163, 10858833330863, 10705718612122, 10551861513979, 10393566974235,
    10227309055606, 10050264715617, 9860154280920, 9655021235310, 9433064546535, 9192517191182, 8931546664763, 8648154691722,
    8340052495454, 8004477473780, 7637890387212, 7235444208061, 6790067408612, 6291101179960, 5723271099399, 5070404082042,
    1564932601776, 2554331738092, 3391931860823, 4125738968771, 4780004829481, 5369335645616, 5903573319983, 6389877474109,
    6833760858957, 7239657957545, 7611258803421, 7951715002861, 8263772205751, 8549858387296, 8812144656017, 9052588485858,
    9272965422020, 9474893051810, 9659849669514, 9829189208243, 9984153483850, 10125882445185, 10255422908170, 10373736100439,
    10481704248920, 10580136381620, 10669773460795, 10751292944102, 10825312843417, 10892395331382, 10953049941759, 11007736390729,
    11056867047161, 11100809066891, 11139886205543, 11174380322571, 11204532576444, 11230544315396, 11252577650910, 11270755691883,
    11285162406634, 11295842077392, 11302798305125, 11305992505230, 11305341821353, 11300716350441, 11291935530469, 11278763473890,
    11260902910335, 11237987208650, 11209569603406, 11175108108051, 11133943409417, 11085264846278, 11028055788987, 10961004361722,
    10882362313685, 10789754367315, 10680062921076, 10550021690984, 10240176388454, 10087739895725, 9934744807775, 9777639955011,
    9613054748390, 9438317897017, 9251299612729, 9050195881325, 8833365112044, 8599210802887, 8346086626643, 8072201971302,
    7775505485702, 7453514612230, 7103034428889, 6719664975625, 6296952441733, 5825132089024, 5290196511759, 4677397386671,
    1501752786862, 2448846493943, 3249057548206, 3948876829700, 4571856324788, 5132209285975, 5639522863755, 6100772325645,
    6521325078819, 6905493451272, 7256860126273, 7578479574731, 7873007945640, 8142789854677, 8389918292479, 8616277280926,
    8823573179029, 9013358349102, 9187049568662, 9345942739282, 9491224926268, 9623984418931, 9745219286696, 9855844757269,
    9956699648851, 10048552026836, 10132104202319, 10207997167910, 10276814539945, 10339086057029, 10395290680106, 10445859321576,
    10491177231184, 10531586054330, 10567385577389, 10598835171984, 10626154937060, 10649526538801, 10669093729285, 10684962527242,
    10697201033615, 10705838851944, 10710866076820, 10712231797550, 10709842051669, 10703557131590, 10693188108998, 10678492377588,
    10659167902180, 10634845677405, 10605079566704, 10569332068959, 10526953402346, 10477149153133, 10418928036834, 10351016069091,
    10271720411893, 10178745326700, 10069082505860, 9939594617442, 9634701340354, 9483621986209, 9332211311878, 9177061776255,
    9014955799504, 8843368756454, 8660313199855, 8464127940349, 8253319197656, 8026447429109, 7782036870611, 7518486641061,
    7233962123376, 6926236662586, 6592430936264, 6228556799888, 5828732824228, 5384026821719, 4881612851452, 4308059938251,
    1437933141906, 2342554649182, 3105398618738, 3771380432986, 4363314929382, 4894996777959, 5375739886161, 5812321449477,
    6209953168011, 6572817278158, 6904382962234, 7207602734504, 7485039420742, 7738951213031, 7971350503118, 8184045835842,
    8378672723519, 8556716941671, 8719532640780, 8868356797998, 9004321027422, 9128461431185, 9241726962302, 9344986623499,
    9439035732720, 9524601424413, 9602347503751, 9672878748106, 9736744724350, 9794443171785, 9846422995182, 9893086895791,
    9934793667688, 9971860175378, 10004563026663, 10033139951022, 10057790880040, 10078678725145, 10095929837797, 10109634139145,
    10119844896581, 10126578121862, 10129811559253, 10129483217623, 10125489389231, 10117682069699, 10105865658301, 10089792758245,
    10069158790725, 10043594959722, 10012658782922, 9975820797234, 9932444914555, 9881757804959, 9822799061645, 9754338773282,
    9674746208176, 9581812148655, 9472644620902, 9344241197265, 9045129610489, 8896048828254, 8746893923564, 8594399491165,
    8435497671175, 8267804771602, 8089467778360, 7898958536021, 7694919549153, 7476054975446, 7241044490039, 6988459686907,
    6716662861145, 6423660187785, 6106860493198, 5762653638865, 5385686821560, 4967800634052, 4497267415556, 3961871002910,
    1373832871622, 2236052022814, 2961756607982, 3594234796530, 4155531023077, 4658998138736, 5113659932919, 5526083025143,
    5901314035084, 6243398028611, 6555685312274, 6841022345238, 7101875493993, 7340414121807, 7558568176511, 7758069315753,
    7940481138178, 8107222041801, 8259582986744, 8398741653839, 8525773998631, 8641663872716, 8747311177028, 8843538867929,
    8931099044575, 9010678284815, 9082902346174, 9148340325026, 9207508341864, 9260872802378, 9308853278028, 9351825034218,
    9390121232834, 9424034824797, 9453820145380, 9479694220110, 9501837775424, 9520395951568, 9535478706317, 9547160899781,
    9555482041925, 9560445681995, 9562018413702, 9560128457401, 9554663770926, 9545469615759, 9532345473172, 9515041149881,
    9493251812647, 9466611520866, 9434684512513, 9396952903716, 9352798347891, 9301473138286, 9242052689683, 9173356340682,
    9093820656461, 9001328061995, 8893107878492, 8766296365827, 8473750736335, 8327262565321, 8180974970827, 8031762437528,
    7876702987152, 7713547828384, 7540570408901, 7356365963420, 7159702092270, 6949413908312, 6724322090533, 6483154321364,
    6224451048367, 5946429473478, 5646760608632, 5322180219606, 4967822308919, 4576242735432, 4136731962749, 3638191416218,
    1309804171018, 2129914562644, 2818896677476, 3418369869887, 3949580027598, 4425418053907, 4854602875075, 5243479615398,
    5596921694803, 5918830971196, 6212434399306, 6480469083856, 6725302522746, 6949013517040, 7153448353523, 7340260983149,
    7510942581220, 7666843903522, 7809192652107, 7939107305118, 8057608387706, 8165627843032, 8264016959845, 8353553172779,
    8434945960741, 8508842008265, 8575829745384, 8636443357707, 8691166333886, 8740434599834, 8784639282626, 8824129132045,
    8859212625619, 8890159772015, 8917203623746, 8940541504881, 8960335950096, 8976715354665, 8989774327066, 8999573737458,
    9006140447745, 9009466707089, 9009509192554, 9006187664005, 8999383194590, 8988935916304, 8974642191184, 8956251067034,
    8933459780789, 8905907905817, 8873169429614, 8834741459324, 8790027150717, 8738308428516, 8678700604257, 8610076182681,
    8530942670895, 8439277540214, 8332434556176, 8207690625413, 7922437216961, 7779080843450, 7636206316640, 7490825335843,
    7340157683229, 7182083365913, 7014994458485, 6837600264284, 6648782782395, 6447495990596, 6232687956059, 6003227057126,
    5757814318091, 5494857557743, 5212265632604, 4907089984711, 4574911771221, 4208947210308, 3799428230656, 3336282188728,
    1246182705751, 2024684817108, 2677532083164, 3244644321474, 3746446420135, 4195350744374, 4599759056756, 4965785877492,
    5298124718879, 5600529339895, 5876099830623, 6127461474279, 6356881226569, 6566346255006, 6757618571921, 6932274157699,
    7091731768843, 7237274731374, 7370067864540, 7491170948076, 7601549684534, 7702084800431, 7793579732936, 7876767212319,
    7952314961609, 8020830675413, 8082866392062, 8138922349125, 8189450388529, 8234856960159, 8275505765833, 8311720071160,
    8343784709874, 8371947794312, 8396422141579, 8417386422020, 8434986028621, 8449333668832, 8460509673463, 8468562018822,
    8473506052022, 8475323908311, 8473963606396, 8469337799290, 8461322152107, 8449753299253, 8434426306734, 8415091515831,
    8391450550273, 8363151102383, 8329779802816, 8290851890725, 8245795310543, 8193924878002, 8134398818101, 8066145432940,
    7987745399852, 7897273157659, 7792208542747, 7669969560915, 7392666358028, 7252921052845, 7113936156759, 6972857686200,
    6827042947079, 6674494719265, 6513716134644, 6343521678829, 6162897644266, 5970905526912, 5766608065755, 5549000008685,
    5316926631215, 5068967415433, 4803246411595, 4517102472036, 4206526565446, 3865343198462, 3484652913757, 3055323018340,
    1183280806769, 1920862492164, 2538313640204, 3073834924734, 3547013729545, 3969771041160, 4350181760805, 4694122618110,
    5006101995200, 5289721850906, 5547952880065, 5783306909399, 5997949399245, 6193775447292, 6372462745799, 6535509553671,
    6684262679914, 6819938659749, 6943640195296, 7056369229466, 7159037576451, 7252475735320, 7337440322185, 7414620424204,
    7484643092143, 7548078130090, 7605442294597, 7657202991465, 7703781535215, 7745556019316, 7782863837823, 7816003885137,
    7845238457016, 7870794865594, 7892866778655, 7911615290953, 7927169728282, 7939628187718, 7949057811507, 7955494793900,
    7958944115218, 7959378997397, 7956740073630, 7950934258283, 7941833298601, 7929271972755, 7913045873122, 7892908664173,
    7868568608981, 7839683987766, 7805856716514, 7766622886202, 7721437872044, 7669651750237, 7610467605406, 7542870997584,
    7465516792878, 7376577091266, 7273658169656, 7154318348301, 6885547290687, 6749829546612, 6615140464785, 6478757381056,
    6338170870432, 6191500624053, 6037353604748, 5874641097135, 5702444231274, 5519921466792, 5326238437259, 5120503031170,
    4901689723174, 4668532178671, 4419348697434, 4151739266948, 3862069697265, 3544723679846, 3191601515767, 2794430157969,
    1121382893897, 1818898346155, 2401823251931, 2906630478178, 3352059354937, 3749530440418, 4106784717515, 4429455885539,
    4721863468848, 4987455110665, 5229070546504, 5449107318266, 5649629124914, 5832439153640, 5999131254636, 6151126679819,
    6289701178946, 6416005510846, 6531081365179, 6635874015887, 6731242599473, 6817968625636, 6896763143269, 6968272857136,
    7033085406596, 7091733961084, 7144701242376, 7192423059739, 7235291421508, 7273657270134, 7307832879817, 7338093942512,
    7364681364207, 7387802784803, 7407633832729, 7424319123222, 7437973003021, 7448680046774, 7456495305574, 7461444310222,
    7463522828144, 7462696373820, 7458899472182, 7452034669620, 7441971283404, 7428543864240, 7411550320270, 7390749598770,
    7365858721946, 7336548795994, 7302439292341, 7263089319929, 7217983577085, 7166508875880, 7107914136051, 7041242644812,
    6965223489508, 6878126132378, 6777682628990, 6661589813120, 6401851511617, 6270514106701, 6140457320455, 6009086773147,
    5874022086972, 5733494214653, 5586207109381, 5431161010020, 5267523105413, 5094539075179, 4911466618846, 4717514633943,
    4511773005955, 4293113559128, 4060029582874, 3810357899044, 3540806569912, 3246272390362, 2919390647991, 2552673226205,
    1060742684619, 1719190751768, 2268570674156, 2743629318440, 3162253186216, 3535357062307, 3870343541734, 4172599958934,
    4446254709211, 4694599751153, 4920343222003, 5125768313347, 5312837337788, 5483262278931, 5638554097073, 5780058166771,
    5908980433196, 6026407218426, 6133320593900, 6230610590566, 6319085107811, 6399478108365, 6472456508648, 6538626051158,
    6598536364264, 6652685359838, 6701523076102, 6745455049366, 6784845276490, 6820018813754, 6851264049702, 6878834676921,
    6902951384517, 6923803285332, 6941549089895, 6956318037205, 6968210587043, 6977298881130, 6983626976606, 6987210857915,
    6988038230848, 6986068104277, 6981230165657, 6973423952602, 6962517818881, 6948347676387, 6930715465423, 6909387248530,
    6884090716576, 6854511712222, 6820289056789, 6781006410631, 6736178939096, 6685230857794, 6627457079929, 6561958291225,
    6487537053008, 6402559097444, 6304880748498, 6192334715254, 5942045503463, 5815378184255, 5690222649021, 5564109754520,
    5434784001556, 5300582187498, 5160298819057, 5013015795150, 4857978266067, 4694510194558, 4521951452693, 4339600889264,
    4146651241947, 3942097880842, 3724591458589, 3492183254998, 3241893341505, 2969088553027, 2667078485558, 2329090674475,
    1001581842045, 1622084383155, 2138992831613, 2585339640671, 2978159167066, 3327858601744, 3641500149947, 3924223261978,
    4179964315235, 4411859296174, 4622484970174, 4814010819108, 4988298730450, 5146970685203, 5291456127780, 5423026048922,
    5542818160360, 5651855963798, 5751063549477, 5841277344536, 5923255638911, 5997686454486, 6065194152613, 6126345057156,
    6181652291953, 6231579978416, 6276546897642, 6316929698052, 6353065708414, 6385255400488, 6413764537444, 6438826032922,
    6460641542477, 6479382802144, 6495192726961, 6508186280734, 6518451123713, 6526048047658, 6531011204912, 6533348141249,
    6533039641028, 6530039395614, 6524273507060, 6515639835376, 6504007192417, 6489214366192, 6471068925298, 6449345689565,
    6423784640259, 6394087858356, 6359914774723, 6320874506672, 6276513156205, 6226292332882, 6169552449975, 6105450643802,
    6032861597610, 5950245588933, 5855580998479, 5746833081750, 5506324217880, 5384555694240, 5264506174005, 5143828690625,
    5020388510702, 4892623096032, 4759411474883, 4619910458058, 4473435729414, 4319381384137, 4157160478334, 3986151787308,
    3805639520109, 3614729328562, 3412213164363, 3196336239115, 2964402669581, 2712209235715, 2433683206634, 2122703727473,
    944089739028, 1527870546925, 2013455098830, 2432181965866, 2800239090604, 3127527528731, 3420769394734, 3684856427026,
    3923533380292, 4139780980371, 4336045640411, 4514384414190, 4676560251398, 4824106769179, 4958373638572, 5080559273236,
    5191734990728, 5292863319461, 5384812204548, 5468366280325, 5544236003003, 5613065186834, 5675437323897, 5731880954652,
    5782874281254, 5828849164289, 5870194603986, 5907259784052, 5940356735917, 5969762666255, 5995721983063, 6018448045095,
    6038124656388, 6054907321274, 6068924273573, 6080277292463, 6089042313773, 6095269848408, 6098985217783, 6100188619656,
    6098855037426, 6094934008606, 6088349268948, 6078998284083, 6066751672526, 6051452500519, 6032915389240, 6010925305296,
    5985235790859, 5955566214244, 5921597347652, 5882964106483, 5839243435124, 5789933790641, 5734420094208, 5671914517083,
    5601362048822, 5521315283702, 5429871865277, 5325125699056, 5094644433576, 4977945393262, 4863146646462, 4748020319862,
    4630548381577, 4509264007833, 4383125111374, 4251357196542, 4113339698460, 3968529447585, 3816404558135, 3656414687343,
    3487925248608, 3310140185006, 3121978160389, 2921859551410, 2707346745779, 2474629258169, 2218199340708, 1932528707387,
    888424094991, 1436788777652, 1892254069600, 2284493210485, 2628858034798, 2934747912142, 3208547268601, 3454901848333,
    3677366348178, 3878767850173, 4061424148404, 4227281721363, 4378006531810, 4515045852371, 4639671638914, 4753011798760,
    4856073316684, 4949759782496, 5034884990921, 5112183728554, 5182320506434, 5245896758689, 5303456871869, 5355493301669,
    5402450961756, 5444731020050, 5482694199947, 5516663661670, 5546927519543, 5573741037038, 5597328533999, 5617885030727,
    5635577650679, 5650546797766, 5662907122899, 5672748293535, 5680135577084, 5685110252223, 5687689861136, 5687868319510,
    5685615901211, 5680879116876, 5673580505249, 5663618349383, 5650866317760, 5635173002209, 5616361279222, 5594227349514,
    5568539202554, 5539034098336, 5505414408555, 5467340716556, 5424420269613, 5376187419025, 5322070232754, 5261334155759,
    5192992316146, 5115686994357, 5027631819784, 4927044990212, 4706757208533, 4595244087666, 4485785637240, 4376269953324,
    4264791678237, 4149974970590, 4030851368230, 3906709356467, 3776985952916, 3641194038779, 3498869472604, 3349524668317,
    3192597018627, 3027377958005, 2852899659339, 2667740555521, 2469697614712, 2255318652044, 2019612025071, 1757587719095,
    834712251403, 1349029346142, 1775621382949, 2142531870795, 2464290911776, 2749803315577, 3005120109621, 3234644147621,
    3441742679554, 3629091565940, 3798882345070, 3952953272459, 4092875675259, 4220012825122, 4335561285508, 4440580745329,
    4536016096987, 4622714174136, 4701436737659, 4772870771422, 4837636811120, 4896295803442, 4949354844255, 4997272041811,
    5040460682100, 5079292826253, 5114102433752, 5145188083769, 5172815348736, 5197218860819, 5218604104832, 5237148962124,
    5253005027179, 5266298713596, 5277132165033, 5285583986217, 5291709807009, 5295542695831, 5297093438415, 5296350701531,
    5293281101459, 5287829198088, 5279917433105, 5269446020829, 5256292783700, 5240312891974, 5221338419877, 5199177563050,
    5173613269238, 5144400896075, 5111264277766, 5073889164202, 5031912230852, 4984902473631, 4932329481825, 4873509963077,
    4807522751623, 4733096864427, 4648558241685, 4552244648621, 4342238840404, 4235978117936, 4131899378955, 4028003507259,
    3922493817081, 3814080920325, 3701865076890, 3585192517171, 3463552248666, 3336507185337, 3203644372939, 3064531710752,
    2918670311643, 2765429405126, 2603942755892, 2432931294657, 2250404847821, 2053237746708, 1836909231341, 1596917732331,
    783052920600, 1264736433861, 1663728306150, 2006483988022, 2306729776011, 2572885398499, 2810674437230, 3024261180406,
    3216828960943, 3390905543663, 3548559120278, 3691522503818, 3821275075884, 3939098720496, 4046117147421, 4143324288444,
    4231605323168, 4311752622934, 4384478119848, 4450423109480, 4510166175333, 4564229708858, 4613085357672, 4657158637042,
    4696832874050, 4732452608795, 4764326542762, 4792730104053, 4817907681661, 4840074568241, 4859418644029, 4876101826250,
    4890261305850, 4902010588857, 4911440358954, 4918619177767, 4923594037859, 4926390786815, 4927014440798, 4925449409184,
    4921659651256, 4915588785241, 4907160164630, 4896276923316, 4882821970635, 4866657883392, 4847626597750, 4825548747415,
    4800222413476, 4771420924872, 4738889130365, 4702337166597, 4661430020971, 4615769877091, 4564866037528, 4508084286264,
    4444566535991, 4373125340524, 4292194953174, 4200227699647, 4000519912771, 3899532730979, 3800828307657, 3702517060321,
    3602906987493, 3500790812627, 3395332947387, 3285932576109, 3172125639334, 3053519683307, 2929747082541, 2800424736691,
    2665110107873, 2523241539542, 2374043657689, 2216365772941, 2048410694848, 1867349999215, 1669092064889, 1449578135211,
    733518242558, 1184011719451, 1556690757730, 1876469532720, 2156291498219, 2404102807752, 2625306988809, 2823835144822,
    3002691013242, 3164257991579, 3310484297509, 3443000441001, 3563196827651, 3672276785444, 3771293879681, 3861178879138,
    3942759732995, 4016776722676, 4083894215327, 4144709975049, 4199762684990, 4249538130639, 4294474360905, 4334966051023,
    4371368229006, 4403999484558, 4433144747230, 4459057700553, 4481962882288, 4502057509057, 4519513057084, 4534476623301,
    4547072088685, 4557401101864, 4565543900570, 4571559988754, 4575488686166, 4577349570457, 4577142831759, 4574849562034,
    4570431999442, 4563833744826, 4554979958967, 4543777532835, 4530115201081, 4513863537435, 4494874734647, 4472982023644,
    4447998513651, 4419715117037, 4387897016428, 4352277756185, 4312549353338, 4268345584440, 4219213537836, 4164565770258,
    4103604506066, 4035222445434, 3957957902695, 3870372552200, 3680912145792, 3585179091287, 3491804091206, 3399003760114,
    3305186800494, 3209223878044, 3110339294436, 3007980808337, 2901726730539, 2791224406527, 2676146321152, 2556152608258,
    2430850519465, 2299739759063, 2162126172619, 2016974663741, 1862662874010, 1696632720509, 1515183270419, 1314656862082,
    686156051255, 1106918234198, 1454574601919, 1752549025848, 2013025616556, 2243490170699, 2449034771927, 2633363614168,
    2799305829334, 2949104680912, 3084592169093, 3207299933258, 3318532596231, 3419417931799, 3510942198650, 3593975692620,
    3669291684855, 3737580788500, 3799462101978, 3855492033378, 3906171424502, 3951951401698, 3993238254077, 4030397552264,
    4063757661869, 4093612765651, 4120225477146, 4143829109480, 4164629647511, 4182807460324, 4198518785017, 4211897005868,
    4223053750919, 4232079824673, 4239045995436, 4244003656274, 4246985377809, 4248005373888, 4247059900609, 4244127609995,
    4239169875789, 4232131102984, 4222939021710, 4211504948548, 4197723978021, 4181475041729, 4162620742859, 4141006831563,
    4116461119163, 4088791517896, 4057782697637, 4023190496124, 3984732570605, 3942072611450, 3894793494463, 3842352174195,
    3784008327251, 3718731270743, 3645158936044, 3561956999906, 3382632887563, 3292098797392, 3203974042429, 3116578009774,
    3028416128898, 2938432997398, 2845908829833, 2750335957855, 2651330952036, 2548576641722, 2441780985937, 2330642239190,
    2214811619020, 2093843280915, 1967115642034, 1833697636004, 1692125186821, 1540085871403, 1374234096107, 1191275216986,
    640992225744, 1033484300150, 1357400986378, 1634730140279, 1876922090299, 2091016903470, 2281804839002, 2452770196945,
    2606573044197, 2745321155760, 2870734380135, 2984249149993, 3087087670583, 3180305289486, 3264823887218, 3341456039499,
    3410922932643, 3473867956514, 3530867246364, 3582438027610, 3629045348173, 3671107602657, 3709001133337, 3743064110488,
    3773599839522, 3800879602928, 3825145115796, 3846610655651, 3865464912797, 3881872597021, 3895975830812, 3907895353105,
    3917731555692, 3925565371656, 3931459035140, 3935456732250, 3937585162170, 3937854029592, 3936256488079, 3932769553004,
    3927354496856, 3919957231724, 3910508671725, 3898925052074, 3885108165725, 3868945458193, 3850309895582, 3829059482060,
    3805036239580, 3778064357341, 3747947033995, 3714461200952, 3677348704388, 3636301425858, 3590935997362, 3540751361895,
    3485061735500, 3422909430039, 3353027415617, 3274179954246, 3104827175145, 3019405860229, 2936422902015, 2854296947752,
    2771626179834, 2687425264729, 2601026614504, 2511963478225, 2419886987325, 2324511608888, 2225576666303, 2122814010297,
    2015913665153, 1904478090677, 1787950530566, 1665493506457, 1535786156971, 1396739112742, 1245329678243, 1078591523758,
    598033083203, 963707484296, 1265151641237, 1522974191461, 1747918860095, 1946595737518, 2123503689588, 2281914733676,
    2424325852511, 2552714303948, 2668692090459, 2773604276521, 2868594139721, 2954647815682, 3032625791668, 3103285709390,
    3167299278631, 3225265111671, 3277718675326, 3325140165504, 3367960855816, 3406568302331, 3441310674319, 3472500404248,
    3500417296176, 3525311194684, 3547404289198, 3566893111547, 3583950271097, 3598725962152, 3611349273112, 3621929321228,
    3630556235261, 3637302005858, 3642221223491, 3645351724131, 3646715161765, 3646317527852, 3644149635051, 3640187579726,
    3634393190287, 3626714459577, 3617085948515, 3605429135791, 3591652676289, 3575652513816, 3557311770466, 3536500298601,
    3513073721399, 3486871688476, 3457714899236, 3425400131999, 3389691943185, 3350308670865, 3306898668777, 3259000454720,
    3205979851604, 3146948492418, 3080729725998, 3006180968593, 2846587369247, 2766166171531, 2688192043499, 2611179296964,
    2533814898818, 2455179858999, 2374655311931, 2291812083173, 2206332538485, 2117959359488, 2026459597230, 1931594703020,
    1833088945329, 1730587628081, 1623591893662, 1511348432768, 1392665897313, 1265657297142, 1127593110603, 975803736354,
    557267729565, 897558447088, 1177773996613, 1417202363142, 1625909055788, 1810090804651, 1973966142293, 2120602876211,
    2252341224348, 2371033145099, 2478187277040, 2575061278092, 2662723070286, 2742092842211, 2813972699127, 2879068142281,
    2938004005898, 2991336551374, 3039562843449, 3083128165626, 3122431994483, 3157832893585, 3189652584031, 3218179373102,
    3243671072095, 3266357499895, 3286442643293, 3304106529198, 3319506851263, 3332780384559, 3344044217084, 3353396821822,
    3360918991657, 3366674657222, 3370711607647, 3373062134113, 3373743614422, 3372759056536, 3370097614915, 3365735089207,
    3359634406840, 3351746082984, 3342008643117, 3330348983980, 3316682638862, 3300913897840, 3282935711858, 3262629275065,
    3239863123151, 3214491491795, 3186351516065, 3155258556540, 3120998400132, 3083314119109, 3041883775010, 2996283067465,
    2945926502923, 2889991347384, 2827386634601, 2757057540355, 2606970422846, 2531414544152, 2458296203101, 2386221706053,
    2313962847098, 2240663384003, 2165749918682, 2088827797467, 2009607629189, 1927857265914, 1843368272643, 1755928177902,
    1665291465113, 1571141437843, 1473030946462, 1370282362785, 1261821407340, 1145944587175, 1020188360510, 882151142227,
    518670322407, 834984624647, 1095186049397, 1317301594538, 1510747776760, 1681325206367, 1832983604848, 1968594982069,
    2090349356536, 2199978779261, 2298893126459, 2388266688224, 2469095647632, 2542237530578, 2608439071613, 2668356410095,
    2722570078901, 2771596379036, 2815896195558, 2855881966340, 2891923292746, 2924351535510, 2953463635880, 2979525332391,
    3002773896695, 3023420479630, 3041652134918, 3057633573043, 3071508686109, 3083401876285, 3093419215922, 3101649462834,
    3108164952888, 3113022389898, 3116263552382, 3117915936056, 3117993348459, 3116496470527, 3113413394809, 3108720145168,
    3102381175473, 3094349838942, 3084568813673, 3072970462435, 3059477096038, 3044001095396, 3026444826705, 3006700251556,
    2984648080504, 2960156230713, 2933077195486, 2903243657308, 2870461173005, 2834495858109, 2795053507584, 2751744651309,
    2704029590233, 2651147553605, 2592088575458, 2525880276437, 2385012884135, 2314169443097, 2245737870740, 2178412735657,
    2111046720547, 2042842858833, 1973270166950, 1901965713882, 1828665660693, 1753160323913, 1675262945022, 1594784026215,
    1511504711327, 1425142009296, 1335294950884, 1241353946532, 1142350494003, 1036747375197, 922322184673, 796915285094,
    482202232883, 775913716041, 1017280940137, 1223130083861, 1402258397339, 1560088020240, 1700311697082, 1825614281850,
    1938042321893, 2039213463091, 2130443489638, 2212827399122, 2287293263921, 2354639223946, 2415559631769, 2470664009128,
    2520491117994, 2565519637796, 2606176437898, 2642843113094, 2675861247434, 2705536725288, 2732143314241, 2755925679714,
    2777101947493, 2795865900259, 2812388872110, 2826821391103, 2839294609021, 2849921549889, 2858798204645, 2866004495032,
    2871605128456, 2875650363270, 2878176703016, 2879207536729, 2878753739062, 2876814241434, 2873376579988, 2868417421672,
    2861903064288, 2853789902157, 2844024844372, 2832545666098, 2819281265213, 2804151783094, 2787068528743, 2767933614686,
    2746639163187, 2723065859118, 2697080483045, 2668531800254, 2637243711667, 2603003731493, 2565543468617, 2524505990213,
    2479394558493, 2429506743489, 2373908942245, 2311706023063, 2179743766642, 2113445555818, 2049519505606, 1986744666713,
    1924050699527, 1860696559308, 1796190808989, 1730199673893, 1662482444373, 1592849495373, 1521133240341, 1447164423033,
    1370747714119, 1291630023903, 1209451631405, 1123664110074, 1033394500931, 937256172812, 833245192495, 719420229981,
    447814062451, 720256922122, 943931185255, 1134522355856, 1300238349484, 1446140701446, 1575677191606, 1691354291761,
    1795081895941, 1888368800935, 1972441393989, 2048319457176, 2116866564000, 2178824714479, 2234838826039, 2285474495869,
    2331231186167, 2372552226975, 2409832562067, 2443424873862, 2473644516912, 2500773557519, 2525064129624, 2546741257056,
    2566005251480, 2583033767384, 2597983574797, 2610992097427, 2622178753792, 2631646131856, 2639481023676, 2645755342601,
    2650526943928, 2653840367474, 2655727518954, 2656208304846, 2655291231512, 2652973976340, 2649243933777, 2644078735947,
    2637446743488, 2629307499177, 2619612132885, 2608303700364, 2595317430574, 2580580843424, 2564013681297, 2545527568920,
    2525025269533, 2502399328716, 2477529764108, 2450280218897, 2420491559084, 2387971111053, 2352474445260, 2313674946090,
    2271116077928, 2224150201686, 2171915520989, 2113589103423, 1990195435505, 1928264364432, 1868653751434, 1810223317184,
    1751975826015, 1693222915180, 1633509995196, 1572530089098, 1510063431113, 1445938313110, 1380004109066, 1312109399401,
    1242079620163, 1169688215196, 1094612314266, 1016358474310, 934140015702, 846706624539, 752252193784, 649032281140,
    415447507062, 667911923290, 874992548867, 1051293876539, 1204464366167, 1339222864035, 1458784258742, 1565485460357,
    1661106553314, 1747053046628, 1824466612932, 1894295868047, 1957343458517, 2014298440592, 2065759184679, 2112249989528,
    2154233413566, 2192119624479, 2226273650186, 2257021114148, 2284652854849, 2309428707205, 2331580642609, 2351315408508,
    2368816770460, 2384247433466, 2397750700152, 2409451911223, 2419459704156, 2427867119517, 2434752580428, 2440180766820,
    2444203404206, 2446859983904, 2448178429451, 2448175721194, 2446858486983, 2444223564149, 2440258534211, 2434942229581,
    2428245208473, 2420130191612, 2410552450615, 2399460132165, 2386794494606, 2372490021472, 2356474359139, 2338667998872,
    2318983580224, 2297324621448, 2273583358736, 2247637152393, 2219342510573, 2188525052532, 2154962534892, 2118356523722,
    2078288016163, 2034160708505, 1985180164382, 1930590776903, 1815412669276, 1757662891334, 1702171833721, 1647876058864,
    1593847607718, 1539447669376, 1484255957029, 1427990117636, 1370449353004, 1311477962146, 1250940324603, 1188700739640,
    1124602975683, 1058444030779, 989933969511, 918628787311, 843819712814, 764379792132, 678681954980, 585159253600,
    385037066011, 618765590890, 810307548245, 973245209889, 1114697182203, 1239057441703, 1349320019291, 1447661057573,
    1535737647033, 1614857534956, 1686082318045, 1750293443477, 1808236143587, 1860549660410, 1907788630712, 1950438596865,
    1988927510324, 2023634473627, 2054896523544, 2083013997104, 2108254852930, 2130858207403, 2151037269828, 2168981808923,
    2184860247521, 2198821457985, 2210996312919, 2221499034361, 2230428375826, 2237868665321, 2243890733650, 2248552748448,
    2251900972079, 2253970458426, 2254785700920, 2254361241282, 2252702244735, 2249805045479, 2245657663437, 2240240291753,
    2233525751915, 2225479910962, 2216062051644, 2205225180898, 2192916254861, 2179076287342, 2163640292442, 2146536987086,
    2127688138956, 2107007379161, 2084398183890, 2059750521430, 2032935282296, 2003794933568, 1972127727296, 1937661369787,
    1900011824305, 1858630780210, 1812786849392, 1761787072339, 1654460059941, 1600700791581, 1549130321716, 1498758225321,
    1448722047029, 1398429502343, 1347492201143, 1295650403332, 1242720484131, 1188561041041, 1133049727223, 1076064694289,
    1017465900723, 957071268086, 894620318436, 829713525338, 761712483367, 689601839871, 611916475004, 527249388202,
    356511571697, 572696405096, 749708566077, 900165691741, 1030685670769, 1145355209941, 1246959391090, 1337522296694,
    1418584766683, 1491362244940, 1556840823109, 1615838706909, 1669047152087, 1717058633286, 1760386773690, 1799480783262,
    1834736202619, 1866503072791, 1895092276246, 1920780552994, 1943814539107, 1964414070220, 1982774922567, 1999071115748,
    2013456868413, 2026068275264, 2037024757060, 2046430324600, 2054374689380, 2060934247610, 2066172960490, 2070143149624,
    2072886223854, 2074433350416, 2074806080582, 2074016937262, 2072069969146, 2068961274609, 2064679496423, 2059206287098,
    2052516742263, 2044579797146, 2035358577743, 2024810693040, 2012888447929, 1999538945927, 1984704035790, 1968320032948,
    1950317109438, 1930618184646, 1909137042411, 1885775207164, 1860416760457, 1832919651761, 1803101028544, 1770712797830,
    1735403436288, 1696669413545, 1653838234464, 1606275121504, 1506427909997, 1456465961032, 1408616433450, 1361958097201,
    1315690287351, 1269264318340, 1222321413722, 1174622576038, 1125999715766, 1076324192640, 1025485394406, 973373679435,
    919863314982, 864790835749, 807922154040, 748897815741, 687142982814, 621743235963, 551379878599, 474789988929,
    329795557593, 529576601066, 693020594236, 831836647626, 952170443951, 1057818699390, 1151369261216, 1234702724005,
    1309250314534, 1376140540106, 1436288473015, 1490452919900, 1539274506742, 1583301885255, 1623010239524, 1658814757657,
    1691080662244, 1720130840904, 1746251769226, 1769698195375, 1790696910520, 1809449831900, 1826136560163, 1840916527512,
    1853930822455, 1865303755581, 1875144215245, 1883546851909, 1890593122038, 1896352216644, 1900881895696, 1904229245497,
    1906431373325, 1907516050273, 1907502310706, 1906401014647, 1904215377101, 1900941467379, 1896568679642, 1891080174689,
    1884453290783, 1876659918927, 1867666834753, 1857435974238, 1845924634197, 1833085568772, 1818866939213, 1803212052857,
    1786058792740, 1767338582465, 1746974632037, 1724879031675, 1700947935043, 1675053492300, 1647030241929, 1616652460675,
    1583598809625, 1547407470006, 1507460860183, 1463178146444, 1370436773482, 1324078818381, 1279752052274, 1236600642167,
    1193882060820, 1151088381840, 1107888264048, 1064061699572, 1019454625830, 973949774036, 927446894815, 879847106778,
    831037350059, 780870773604, 729137029043, 675512809100, 619480709898, 560217568879, 496537010884, 427305849956,
    304810453518, 489274027564, 640063588950, 768034130872, 878886890959, 976145472679, 1062211956428, 1138831851483,
    1207333280729, 1268763075989, 1323969679841, 1373656243758, 1418416001611, 1458756537914, 1495117043500, 1527880880306,
    1557384941436, 1583926772804, 1607770100533, 1629149201578, 1648272420217, 1665325042479, 1680471679875, 1693858271727,
    1705613786703, 1715851684187, 1724671181562, 1732158363892, 1738387164976, 1743420243113, 1747309770914, 1750098154443,
    1751818694102, 1752496196651, 1752147545665, 1750782236092, 1748402876692, 1745005663363, 1740580824625, 1735113039432,
    1728581825238, 1720961892025, 1712223454902, 1702332493265, 1691250938754, 1678936765214, 1665343941064, 1650422184700,
    1634116431735, 1616365870348, 1597102309497, 1576247479376, 1553708562206, 1529370714092, 1503084459902, 1474644729711,
    1443758173117, 1410001772543, 1372809074862, 1331649193254, 1245640775819, 1202695410687, 1161696618223, 1121850184449,
    1082468120910, 1043080491832, 1003381294294, 963167847590, 922298710602, 880666716770, 838180758573, 794751463329,
    750277065253, 704625699192, 657608439265, 608934615480, 558138719370, 504480068672, 446891809480, 384357533724,
    281475605532, 451653712462, 590654427007, 708531164483, 810567631246, 900030737009, 979147982197, 1049538005650,
    1112432199551, 1168800871895, 1219430120730, 1264971078315, 1305972562414, 1342903699568, 1376170004161, 1406125093080,
    1433079414135, 1457306886812, 1479050055318, 1498524161887, 1515920422884, 1531408705967, 1545139749896, 1557247029468,
    1567848341160, 1577047166444, 1584933856046, 1591586669293, 1597072695520, 1601448678940, 1604761764474, 1607050178054,
    1608343852342, 1608665006196, 1608028684512, 1606443263706, 1603910926468, 1600428108685, 1595985919780, 1590570536622,
    1584163569004, 1576742392628, 1568280442590, 1558747456146, 1548109648210, 1536329794732, 1523367187313, 1509177404201,
    1493711813438, 1476916675415, 1458731627570, 1439087181054, 1417900580793, 1395068883938, 1370457300985, 1343879819942,
    1315069026272, 1283637966985, 1249067747628, 1210873689716, 1131229817766, 1091509469549, 1053649042290, 1016912169777,
    980661837828, 944463376422, 908034073140, 871186970144, 833791917428, 795750687185, 756980249102, 717399716678,
    676917651183, 635415797447, 592724607507, 548582899200, 502572052492, 454025906300, 401985515484, 345539548070,
    259709115106, 416579116774, 544608430135, 653099439053, 746944321445, 829169222160, 901837957927, 966450328454,
    1024147242846, 1075827531161, 1122219148680, 1163924450803, 1201450649597, 1235230875712, 1265639156729, 1293001331824,
    1317603183863, 1339696625293, 1359504496789, 1377224359081, 1393031541654, 1407081633480, 1419512548191, 1430446259572,
    1439990278177, 1448238922411, 1455274424513, 1461167903241, 1465980228090, 1469762794587, 1472558226370, 1474401016173,
    1475318115596, 1475329481253, 1474448583464, 1472682882427, 1470034275320, 1466499517044, 1462070615760, 1456735203265,
    1450476878281, 1443275518768, 1435107556666, 1425946204622, 1415761619320, 1404520978457, 1392188437564, 1378724916064,
    1364087634962, 1348229283817, 1331096616606, 1312628135020, 1292750260684, 1271370939788, 1248368876445, 1223575650197,
    1196747885978, 1167532152627, 1135453787333, 1100070867214, 1026430732902, 989753525156, 954848787084, 921034198704,
    887720147991, 854504502031, 821125792290, 787411196160, 753240575891, 718523594497, 683184444774, 647150282405,
    610339231919, 572645455440, 533916960219, 493919215695, 452275959873, 408388335856, 361394777495, 310478465717,
    239428470420, 383913027526, 501740377833, 601510354225, 687748674104, 763256162540, 829943585204, 889199788362,
    942081349514, 989420670738, 1031891118172, 1070049333047, 1104363560867, 1135233255274, 1163003021222, 1187972774719,
    1210405311027, 1230532059956, 1248557548918, 1264662928325, 1279008805205, 1291737557837, 1302975255053, 1312833269747,
    1321409652797, 1328790317114, 1335050069494, 1340253519633, 1344455889088, 1347703737962, 1350035623548, 1351482702037,
    1352069282318, 1351813338915, 1350726989797, 1348816943657, 1346084919896, 1342528043754, 1338139217611, 1332907468398,
    1326818269244, 1319853831650, 1311993362045, 1303213273005, 1293487334959, 1282786747202, 1271080097154, 1258333161315,
    1244508476593, 1229564569435, 1213454658369, 1196124515467, 1177508935330, 1157525838079, 1136066344980, 1112978301255,
    1088040650220, 1060931163742, 1031216370302, 998493987906, 930507404255, 896699156140, 864576259430, 833506526105,
    802944082539, 772516516088, 741981480620, 711178666035, 679996714953, 648352302170, 616176975102, 583405646720,
    549965357637, 515761625641, 480658373248, 444445159413, 406783977729, 367136732246, 324729692320, 278831019874,
    220550936110, 353517988049, 461864831019, 553535152058, 632712377039, 701987041542, 763127319310, 817418925508,
    865840513498, 909161938017, 948005361070, 982884567220, 1014231309937, 1042413544062, 1067748391910, 1090511588965,
    1110944518095, 1129259556894, 1145644222860, 1160264446554, 1173267201810, 1184782654015, 1194925941719, 1203798675084,
    1211490212802, 1218078763728, 1223632348093, 1228209645327, 1231860749367, 1234627847735, 1236545837514, 1237642888414,
    1237940961282, 1237456288540, 1236199821893, 1234177651523, 1231391399729, 1227838591211, 1223513000854, 1218404978861,
    1212501751432, 1205787693510, 1198244567855, 1189851721528, 1180586226709, 1170422946482, 1159334497075, 1147291063964,
    1134260006438, 1120205147409, 1105085579185, 1088853696252, 1071451948064, 1052807416393, 1032822689212, 1011360710251,
    988221226116, 963111167248, 935635578449, 905429151059, 842759756589, 811656438815, 782152711024, 753662316876,
    725679198771, 697857602877, 669971981263, 641872805354, 613456282063, 584647135954, 555384474439, 525610728748,
    495261264850, 464251989245, 432461252472, 399700382215, 365665910074, 329874569447, 291631819473, 250282204755,
    202993566140, 325256000449, 424795356657, 508943595172, 581565267325, 645055424705, 701050124185, 750740704862,
    795032008924, 834635150287, 870124215598, 901972795620, 930578464827, 956279717932, 979368010899, 1000096529839,
    1018686718848, 1035333240520, 1050207819823, 1063462278375, 1075230972174, 1085632782609, 1094772767945, 1102743552967,
    1109626513976, 1115492801978, 1120404236223, 1124414092991, 1127567808857, 1129903613547, 1131453104496, 1132241772453,
    1132289485813, 1131610939673, 1130216074474, 1128110468107, 1125295704136, 1121769718080, 1117527122502, 1112559510664,
    1106855737048, 1100402171505, 1093182921762, 1085180016106, 1076373534331, 1066741669267, 1056260692946, 1044904788555,
    1032645688527, 1019452024517, 1005288234441, 990112762011, 973875083954, 956510743426, 937932987409, 918018879418,
    896587712510, 873373896075, 848018834531, 820192211911, 762521448815, 733972731489, 706940048508, 680878220738,
    655316479729, 629932102460, 604513517096, 578919750078, 553057422066, 526860179388, 500274828431, 473251052092,
    445731970514, 417642981800, 388875506595, 359260533967, 328525762505, 296237378474, 261772201684, 224543405715,
    186672600851, 298986959679, 390341786922, 467500039706, 534030441742, 592147547107, 643368473953, 688794103515,
    729259844827, 765421537462, 797808082374, 826855347896, 852928881139, 876339615000, 897355030760, 916207284125,
    933099252126, 948209126371, 961693971041, 973692530685, 984327485612, 993707293950, 1001927719885, 1009073120047,
    1015217541006, 1020425667425, 1024753650546, 1028249840047, 1030955437237, 1032905083482, 1034127394960, 1034645452302,
    1034477252142, 1033636126060, 1032131131340, 1029967417043, 1027146567798, 1023666927016, 1019523900162, 1014710237832,
    1009216297039, 1003030277758, 996138429919, 988525223445, 980173470559, 971064384368, 961177550280, 950490775107,
    938979759831, 926617510543, 913373346862, 899211266938, 884087245111, 867944711958, 850706935387, 832264358285,
    812454913781, 791039345954, 767694093351, 742123081965, 689156169464, 663031368934, 638341648485, 614576564300,
    591294683635, 568191178373, 545063580765, 521786386713, 498278616215, 474483412810, 450355266534, 425850778865,
    400920251206, 375497728922, 349486455654, 322735164026, 294999660982, 265890712879, 234849413344, 201350574831,
    171501680186, 274564588754, 358303606912, 428954466367, 489813585649, 542937300301, 589726169321, 631195820588,
    668116116944, 701090781962, 730606184366, 757062747816, 780795978904, 802091003197, 821192891292, 838314172828,
    853640425697, 867334520005, 879539904354, 890383198519, 899976275707, 908417963172, 915795453241, 922185491281,
    927655389465, 932263902883, 936061995509, 939093517626, 941395811208, 943000255953, 943932766057, 944214245537,
    943861008471, 942885169153, 941295006156, 939095303469, 936287670853, 932870844959, 928840971736, 924191869899,
    918915274023, 913001054579, 906437410634, 899211028584, 891307197285, 882709865337, 873401619558, 863363553240,
    852574975860, 841012887550, 828651091896, 815458729958, 801397852528, 786419351566, 770456090264, 753411473142,
    735141684360, 715433526978, 693998643613, 670576935694, 622053472675, 598252621921, 575807371149, 554231971846,
    533104173523, 512125369960, 491118742533, 469978332251, 448636719519, 427046735583, 405170345412, 382970652055,
    360404551752, 337413933598, 313912712979, 289765617133, 264753784550, 238528145899, 210587655986, 180462466102,
    157387523800, 251827043586, 328455220444, 393023129681, 448597561735, 497073719844, 539742149735, 577537645291,
    611167993849, 641187660432, 668042895707, 692100757098, 713668526515, 733007127043, 750340649872, 765863284031,
    779744468960, 792132805427, 803159082891, 812938667246, 821573418106, 829153254499, 835757453859, 841455745612,
    846309244493, 850371257445, 853687990030, 856299172122, 858238617861, 859534731400, 860210967555, 860286254432,
    859775383827, 858689373860, 857035807522, 854819149934, 852041046295, 848700601874, 844794644562, 840317969774,
    835263566446, 829622821787, 823385701019, 816540896311, 809075936453, 800977244812, 792230127204, 782818662174,
    772725451295, 761931162087, 750413752183, 738147182889, 725099282681, 711228157794, 696476120299, 680759583965,
    663953419319, 645871747445, 626264518417, 604914739181, 560629759506, 539105033633, 518850641249, 499383676461,
    480271682270, 461262254824, 442212461887, 423037864667, 403684913006, 384115902332, 364299860015, 344205884204,
    323796860029, 303021749244, 281804071551, 260022950958, 237482335315, 213869318446, 188734915904, 161658941243,
    144220141552, 230575999170, 300513772030, 359392158300, 410030260723, 454171300721, 493000977424, 527377102747,
    557948485729, 585222903072, 609608666472, 631441346285, 651001642882, 668527729800, 684224015077, 698267511648,
    710812572167, 721994481440, 731932236208, 740730736871, 748482546815, 755269328653, 761163035425, 766226913233,
    770516357130, 774079652216, 776958623575, 779189212932, 780801995536, 781822647632, 782272372744, 782168293158,
    781523811800, 780348948599, 778650654592, 776433106356, 773697982535, 770444723706, 766670776089, 762371818950,
    757541974671, 752173999488, 746259451707, 739788832475, 732751691910, 725136690041, 716931596958, 708123208916,
    698697144485, 688637463716, 677926015896, 666541352894, 654456919314, 641638007298, 628036608775, 613582894943,
    598172241428, 581650204083, 563814146596, 544509255080, 504355940939, 485148893454, 467083221633, 449601401012,
    432358215257, 415164083866, 397912880237, 380541783765, 363010580651, 345290397567, 327356712223, 309184023429,
    290740577949, 271981666320, 252839419650, 233205896954, 212905563846, 191658052595, 169061194892, 144739353264,
    131850723443, 210529753489, 274187258831, 327731673739, 373749798266, 413839474219, 449086062635, 480273907726,
    507995692016, 532714872634, 554803827711, 574568366481, 592264114034, 608107824105, 622285406351, 634957760832,
    646265112681, 656330299458, 665261313650, 673153306289, 680090194348, 686145972129, 691385798306, 695866910866,
    699639409521, 702746934560, 705227263391, 707112840766, 708431254798, 709205668051, 709455211084, 709195344194,
    708438192050, 707192854901, 705465699303, 703260630726, 700579349630, 697421592203, 693785356246, 689667112168,
    685061998299, 679963998922, 674366102436, 668260435659, 661638368460, 654490580200, 646807075473, 638577130617,
    629789142517, 620430334791, 610486247291, 599939881730, 588770279858, 576950144716, 564441872842, 551191176307,
    537118040135, 522108766018, 506028997038, 488829584004, 452872896920, 436131639714, 420134653762, 404484971216,
    388956578478, 373425355345, 357820517427, 342099179870, 326233118759, 310201269859, 293984763358, 277562824141,
    260908414864, 243982436580, 226724707173, 209038882891, 190767865314, 171660542731, 151356823156, 129521013715,
    116797303538, 186437590446, 242779314245, 290166326511, 330888963078, 366362150947, 397546925657, 425137489287,
    449658042239, 471518160465, 491046676942, 508513467455, 524144013684, 538129451111, 550633689800, 561798581437,
    571747750791, 580589495561, 588419024626, 595320218493, 601367039110, 606624678495, 611150510478, 614994893905,
    618201861829, 620809721619, 622851584285, 624355836609, 625346566410, 625843948888, 625864600284, 625421903816,
    624526311845, 623185627467, 621405268052, 619188512700, 616536735074, 613449622597, 609925382497, 605960934707,
    601552091054, 596693719548, 591379891764, 585604010315, 579358912037, 572636940560, 565429979168, 557729430632,
    549526124193, 540810119090, 531570355720, 521794073342, 511465859183, 500566116234, 489068681491, 476937533609,
    464123909829, 450570633556, 436247811588, 421284549367, 406262298488, 391795770908, 377659828140, 363662624707,
    349688713583, 335670198823, 321565806550, 307349095011, 293001687415, 278508946069, 263856694661, 249028146471,
    234000325594, 218739054445, 203190979079, 187270130473, 170835956722, 153663631819, 135430859090, 115837745905,
    106195373017, 169462031084, 220608537412, 263597636295, 300518971019, 332663137114, 360906372752, 385881315157,
    408065402440, 427831439579, 445478543941, 461252047405, 475356801652, 487966357886, 499229471186, 509274818678,
    518214496479, 526146664553, 533157586203, 539323230130, 544710551536, 549378534814, 553379059687, 556757634060,
    559554024339, 561802805441, 563533846754, 564772746201, 565541221662, 565857466881, 565736477508, 565190351751,
    564228569234, 562858250976, 561084402790, 558910143941, 556336922417, 553364717786, 549992232203, 546217069701,
    542035903525, 537444630721, 532438512711, 527012299843, 521160337077, 514876646782, 508154983085, 500988850002,
    493371472478, 485295704815, 476753853732, 467737382795, 458236453972, 448239273119, 437731334156, 426695236743,
    415113821103, 402985588285, 390375157070, 377516902173, 364621372318, 351928696310, 339346797416, 326790348596,
    314203219248, 301549664538, 288806517547, 275958120768, 262992946573, 249901065324, 236671911145, 223291914848,
    209741518465, 195990816236, 181992492478, 167669840779, 152897144672, 137473179283, 121109579833, 103538525837,
    96568131506, 154078813234, 200544840212, 239576893303, 273080277667, 302232182191, 327831901685, 350456412357,
    370540984645, 388425332366, 404381874963, 418633923392, 431367842060, 442741440932, 452889921562, 461930189220,
    469964047237, 477080610826, 483358165790, 488865625908, 493663696434, 497805824063, 501338988309, 504304372800,
    506737943892, 508670956383, 510130400916, 511139403977, 511717588843, 511881403951, 511644423838, 511017626715,
    510009652003, 508627040483, 506874459216, 504754912924, 502269943164, 499419816244, 496203700537, 492619833505,
    488665678465, 484338070793, 479633352949, 474547497353, 469076215746, 463215053291, 456959465251, 450304873862,
    443246703071, 435780389748, 427901372823, 419605070032, 410886877321, 401742307645, 392167648824, 382162329270,
    371736435378, 360931497555, 349859313806, 338621222256, 327316194957, 316050159602, 304790235708, 293500129085,
    282153306551, 270731540203, 259222370864, 247616985920, 235908475074, 224090260971, 212154493228, 200090160940,
    187880560510, 175499480650, 162904935962, 150028481696, 136757694038, 122912527756, 108235067336, 92486213385,
    87841253922, 140142051454, 182377116127, 217835194389, 248253230175, 274705046720, 297919951832, 318424391794,
    336615427942, 352802842436, 367234945891, 380115194518, 391613307933, 401872942678, 411017129213, 419152213698,
    426370775744, 432753829999, 438372517761, 443289430214, 447559669193, 451231716114, 454348157859, 456946303882,
    459058718994, 460713689573, 461935636329, 462745483535, 463160992296, 463197063820, 462866017362, 462177846631,
    461140457703, 459759890915, 458040528740, 455985291264, 453595820536, 450872654776, 447815393168, 444422851748,
    440693210680, 436624153064, 432212995314, 427456809064, 422352534647, 416897086454, 411087451117, 404920780876,
    398394487242, 391506345445, 384254630657, 376638328720, 368657513169, 360314102007, 351613524291, 342568621404,
    333208598810, 323593844778, 313782637335, 303831713685, 293795485469, 283726359104, 273615821345, 263449849472,
    253216779697, 242908032661, 232517519935, 222040766241, 211473949682, 200812856279, 190051662660, 179181385037,
    168187701606, 157047595884, 145723787050, 134155197088, 122241308064, 109821073648, 96663891260, 82556372455,
    79919198386, 127490693896, 165887741630, 198105689966, 225727899527, 249733883168, 270789124970, 289374037968,
    305850921382, 320502367312, 333554820719, 345193759478, 355573855600, 364825990296, 373062224033, 380379397571,
    386861793557, 392583139836, 397608143583, 401993698008, 405789853361, 409040614789, 411784610426, 414055660329,
    415883268212, 417293052025, 418307125295, 418944438286, 419221085941, 419150588062, 418744146090, 418010879965,
    416958047894, 415591251360, 413914627222, 411931028481, 409642194931, 407048914721, 404151177639, 400948320785,
    397439167194, 393622157968, 389495478493, 385057179584, 380305294771, 375237955801, 369853509868, 364150644708,
    358128532336, 351787010377, 345126834751, 338150065217, 330860701225, 323265806163, 315377618957, 307217558766,
    298821894375, 290227747828, 281472312974, 272591667561, 263619273484, 254584554655, 245488690141, 236327911521,
    227098202132, 217796399612, 208420243036, 198968007880, 189437928612, 179827449045, 170132256418, 160344976175,
    150453279316, 140436916950, 130262763627, 119876310815, 109187702328, 98052929040, 86265879000, 73636172176,
    72714402708, 115983246077, 150889947953, 180162566205, 205244320526, 227028588121, 246122556116, 262964615113,
    277885364604, 291142635957, 302942993418, 313455596398, 322821482713, 331159978281, 338573236220, 345149520846,
    350965628056, 356088698583, 360577617043, 364484117127, 367853673947, 370726239139, 373136857474, 375116192521,
    376690981240, 377884432104, 378716577683, 379204590000, 379363065111, 379204281962, 378738439556, 377973875695,
    376917269921, 375573832835, 373947483564, 372041016861, 369856261052, 367394227877, 364655255103, 361639142737,
    358345283624, 354772789311, 350920612277, 346787666001, 342372945081, 337675648781, 332695313377, 327431961953,
    321886285769, 316059880278, 309955573723, 303577911162, 296933899525, 290034191083, 282894945940, 275539984882,
    267994702496, 260285199615, 252437430596, 244476262005, 236424245988, 228300181655, 220108918975, 211851474601,
    203527839781, 195137929191, 186681786922, 178159424731, 169570436098, 160913422064, 152185196573, 143379668391,
    134486183226, 125486896085, 116352356146, 107033915344, 97451264352, 87475668008, 76922966769, 65623363632,
    66152134275, 105500573309, 137227843156, 163818367664, 186587425250, 206349675617, 223659017112, 238915445092,
    252420623584, 264409813248, 275071486200, 284559979429, 293003970927, 300512330396, 307178256614, 313082261233,
    318294353545, 322875694079, 326879876571, 330353944440, 333339213743, 335871952324, 337983950116, 339703005547,
    341053346208, 342055997172, 342729107058, 343088239535, 343146636245, 342915455863, 342403993050, 341619880338,
    340569275411, 339257035824, 337686882844, 335861555825, 333782958326, 331452297019, 328870214348, 326036915860,
    322952293199, 319616043897, 316027789413, 312187193416, 308094083132, 303748577981, 299151231831, 294303198544,
    289206435539, 283863967530, 278280242863, 272461627329, 266417089553, 260159103649, 253704450473, 247071452388,
    240279286825, 233347405641, 226294979789, 219140232604, 211899543363, 204586346902, 197206698086, 189763830816,
    182259840426, 174696382259, 167074873094, 159396403795, 151661453120, 143869424045, 136017972231, 128102035891,
    120112375429, 112033240196, 103838433385, 95484537301, 86899791094, 77969149683, 68528124344, 58425324998,
    60168775524, 95941538261, 124769413424, 148914615447, 169575574886, 187494997298, 203178062984, 216989682715,
    229205107944, 240039028174, 249663458033, 258219280949, 265823980884, 272576971983, 278563354198, 283856596975,
    288520532135, 292610869961, 296176379251, 299259825630, 301898732643, 304126010509, 305970484314, 307457344481,
    308608536183, 309443100117, 309977473968, 310225761749, 310199976577, 309910261301, 309365090477, 308571456539,
    307535042475, 306260382926, 304751015305, 303009622295, 301038166893, 298838021082, 296410089102, 293754926348,
    290872854998, 287764077684, 284428790886, 280867300300, 277080141317, 273068209044, 268832904227, 264376304052,
    259701370231, 254812210254, 249714408919, 244415438889, 238925118084, 233255895126, 227421528157, 221436596237,
    215316105157, 209075140052, 202728490125, 196290171861, 189772794256, 183186789318, 176538403627, 169831837358,
    163070256026, 156256269908, 149392086233, 142479444308, 135519384456, 128511858731, 121455152546, 114345035314,
    107173469042, 99926533517, 92580917772, 85097874658, 77413298258, 69424411604, 60984346809, 51958168715,
    54709264096, 87218502580, 113400261199, 135313986840, 154051375180, 170289365562, 184488612044, 196981982382,
    208020637740, 217800541625, 226478763923, 234184003214, 241023625608, 247088498468, 252456352712, 257194232736,
    261360325013, 265005354950, 268173677278, 270904144698, 273230813169, 275183524776, 276788397256, 278068241263,
    279042920817, 279729668433, 280143363681, 280296781846, 280200817905, 279864689939, 279296125257, 278501531880,
    277486157575, 276254238214, 274809136994, 273153475794, 271289259841, 269217996702, 266940810643, 264458553401,
    261771912526, 258881518695, 255788053743, 252492361688, 248995565800, 245299195745, 241405330153, 237316761195,
    233037188320, 228571445856, 223925758271, 219107983798, 214127707020, 208995573134, 203722955355, 198321687150,
    192803834270, 187181466411, 181466388227, 175669793342, 169801818040, 163871019953, 157883423416, 151843563573,
    145755096482, 139621114638, 133444246715, 127226595812, 120969541621, 114673404818, 108336942436, 101956599660,
    95525364816, 89030922625, 82452525481, 75755599572, 68882894714, 61742626296, 54203706307, 46145903799,
    49725051953, 79254019618, 103019193655, 122894934662, 139875442965, 154577568870, 167421300061, 178710272569,
    188673713552, 197490583085, 205304424938, 212232940542, 218374368876, 223811788178, 228616190756, 232848733378,
    236562423915, 239803413421, 242612006557, 245023467310, 247068673348, 248774656604, 250165056993, 251260508765,
    252078973911, 252636033338, 252945143992, 253017868171, 252864079910, 252492152281, 251909128673, 251120880546,
    250132253669, 248947204559, 247568928522, 245999980553, 244242390182, 242297771298, 240167427952, 237852457180,
    235353850013, 232672592028, 229809765095, 226766652380, 223544849146, 220146382404, 216573842709, 212830530781,
    208920618428, 204849314083, 200623000463, 196249258602, 191736514974, 187093819645, 182330664238, 177456828131,
    172482231280, 167416771192, 162270122983, 157051485185, 151769264464, 146430724205, 141041503874, 135606146388,
    130128465831, 124611748108, 119058807332, 113471921401, 107852656570, 102201573163, 96517781526, 90798280269,
    85036939320, 79222855318, 73337561545, 67350216266, 61209710997, 54834109999, 48106453037, 40919643549,
    45172667244, 71978564680, 93535238670, 111548073378, 126922232239, 140219700270, 151823370240, 162010265732,
    170989706469, 178925282637, 185948360736, 192166759761, 197670384642, 202535173144, 206825924289, 210598376720,
    213900770562, 216775045930, 219257780966, 221380939927, 223172480459, 224656854860, 225855430304, 226786846249,
    227467322454, 227910927672, 228129816649, 228134441281, 227933740489, 227535312414, 226945571779, 226169894747,
    225212753175, 224077839831, 222768185937, 221286272185, 219634134281, 217813463998, 215825706686, 213672156243,
    211354048615, 208872655047, 206229376477, 203425840669, 200464003742, 197346257600, 194075543723, 190655470952,
    187090428049, 183385667272, 179547307069, 175582136952, 171497471053, 167301024404, 163000807698, 158605029072,
    154121990050, 149559963135, 144927039973, 140230942392, 135478797153, 130676896738, 125830440712, 120943808346,
    116020778784, 111064653682, 106078281271, 101063988839, 96023424311, 90957295558, 85864977608, 80743925889,
    75588772188, 70389859765, 65130755629, 59783959264, 54303867145, 48617369145, 42620151898, 36216846538,
    41012698588, 65328931822, 84865532739, 101173610709, 115077054088, 127087809828, 137555006814, 146731530055,
    154808734927, 161936423464, 168235090348, 173803504797, 178723909240, 183065656249, 186887824586, 190241146066,
    193169455677, 195710805079, 197898334092, 199760965278, 201323967201, 202609418752, 203636597840, 204422311501,
    204981179983, 205325884251, 205467384025, 205415111860, 205177147496, 204760375841, 204170631258, 203412830306,
    202491094707, 201408866010, 200169013210, 198773934406, 197225653476, 195525912680, 193676262078, 191678146639,
    189532991970, 187242289640, 184807683072, 182231054887, 179514616230, 176660997551, 173673338085, 170555366469,
    167311455956, 163946623050, 160466416483, 156876821356, 153184175311, 149395096203, 145516415370, 141555109047,
    137518220319, 133412764503, 129245612161, 125023346970, 120752102408, 116437395879, 112083978838, 107695978489,
    103277027386, 98830334023, 94358684265, 89864372163, 85349055804, 80813525147, 76257353568, 71678376989,
    67071889967, 62429341114, 57736115615, 52967709236, 48083457598, 43018163166, 37678834956, 31980573430,
    37209022968, 59246989854, 76933654412, 91679291481, 104233664034, 115063177888, 124486353641, 132734335315,
    139982436479, 146368281236, 152002358550, 156975086401, 161361611030, 165225176214, 168619551484, 171590822685,
    174178740095, 176417753366, 178337820871, 179965053978, 181322238713, 182429265086, 183303485889, 183960020915,
    184412018388, 184670882410, 184746473100, 184647284546, 184380604516, 183952659057, 183368744453, 182633348550,
    181750263081, 180722688359, 179553331491, 178244499138, 176798185682, 175216157652, 173500035160, 171651371088,
    169671728732, 167562758516, 165326274228, 162964328801, 160479288784, 157873904934, 155151373121, 152315374288,
    149370074798, 146320062658, 143170285523, 139925994386, 136592694058, 133176097608, 129682080419, 126116629173,
    122485781163, 118795549830, 115051833628, 111260307869, 107426304363, 103554693709, 99649791399, 95715429766,
    91755031637, 87771646704, 83767937934, 79746112558, 75707790765, 71653798526, 67583858189, 63496126055,
    59386477808, 55247347372, 51065751443, 46819879810, 42473507701, 37968540055, 33222129199, 28158724665,
    33728140329, 53678564120, 69668077579, 82978442379, 94291932623, 104033675319, 112494671207, 119886755517,
    126371324747, 132074690404, 137098064125, 141524089113, 145421293331, 148847220335, 151850687373, 154473450717,
    156751458873, 158715813661, 160393520711, 161808085831, 162979996983, 163927120178, 164665029743, 165207287872,
    165565684496, 165750445688, 165770416835, 165633225316, 165345426376, 164912635067, 164339646568, 163630546714,
    162788814257, 161817416100, 160718896589, 159495461742, 158149059244, 156681454884, 155094306093, 153389233100,
    151567888144, 149632022942, 147583554227, 145424626474, 143157669622, 140785447503, 138311089388, 135738093463,
    133070290853, 130311806404, 127467021488, 124540540562, 121537160253, 118461838517, 115319660934, 112115801133,
    108855472543, 105543869093, 102186093568, 98787074377, 95351475382, 91883610254, 88387379025, 84866301873,
    81323558126, 77762000535, 74184132350, 70592040203, 66987274839, 63370666380, 59742049806, 56099854897,
    52440471901, 48757219328, 45038585870, 41265193974, 37404822872, 33405769180, 29194289996, 24703201224,
    30538487722, 48572211208, 63000401385, 74987669856, 85155072270, 93890658807, 101461129565, 108062065424,
    113841702829, 118915799869, 123376872517, 127300263226, 130748282726, 133773122920, 136418957322, 138723488851,
    140719113045, 142433808549, 143891831062, 145114263587, 146119460155, 146923409562, 147540038224, 147981466092,
    148258225924, 148379453529, 148353054791, 148185853842, 147883725794, 147451716697, 146894152806, 146214740887,
    145416660913, 144502652319, 143475094752, 142336084135, 141087504727, 139731097759, 138268527096, 136701442261,
    135031538898, 133260616449, 131390632239, 129423750225, 127362381275, 125209209930, 122967200889, 120639580029,
    118229810610, 115741569456, 113178724949, 110545316472, 107845533933, 105083695560, 102264221998, 99391604779,
    96470367413, 93505017776, 90499991350, 87459586506, 84387895887, 81288742570, 78165634237, 75021775803,
    71860087083, 68683203159, 65493446314, 62292762213, 59082612198, 55863809082, 52636274261, 49398675081,
    46147863208, 42877959171, 39578790707, 36233192522, 32812577243, 29271024483, 25543005495, 21568879669,
    27609562943, 43877537722, 56862812235, 67623488976, 76725595664, 84524601792, 91267772294, 97134786807,
    102261511253, 106753723725, 110695701892, 114155870001, 117190652604, 119847183194, 122165255040, 124178756279,
    125916746131, 127404276797, 128663032343, 129711834016, 130567046783, 131242911860, 131751823073, 132104560007,
    132310487467, 132377728345, 132313315196, 132123324572, 131812997240, 131386846712, 130848758017, 130202078252,
    129449700177, 128594139882, 127637609352, 126582084657, 125429370305, 124181160202, 122839095486, 121404819314,
    119880028369, 118266520429, 116566236663, 114781296409, 112914021046, 110966942924, 108942797082, 106844507952,
    104675174951, 102438058654, 100136567632, 97774245244, 95354755274, 92881865124, 90359425266, 87791343684,
    85181554218, 82533978117, 79852478780, 77140810980, 74402567943, 71641132717, 68859643309, 66060993653,
    63247838385, 60422584890, 57587363118, 54743966183, 51893753943, 49037507895, 46175217428, 43305760754,
    40426410032, 37532022933, 34613660499, 31656192945, 28634367346, 25507555060, 22217733929, 18712225266,
    24910529316, 39542354626, 51183660730, 60796437045, 68898430232, 75821198635, 81791746643, 86974677590,
    91494021478, 95445989010, 98906960567, 101938737298, 104592120939, 106909425853, 108926284334, 110672971178,
    112175394128, 113455848019, 114533599266, 115425346907, 116145592610, 116706942693, 117120358675, 117395368331,
    117540246026, 117562168813, 117467353171, 117261176065, 116948283165, 116532686449, 116017852918, 115406785828,
    114702099563, 113906089046, 113020794436, 112048061682, 110989599365, 109847032106, 108621950620, 107315958256,
    105930713497, 104467967443, 102929594669, 101317615223, 99634205344, 97881696025, 96062566889, 94179438410,
    92235063931, 90232321807, 88174207339, 86063823831, 83904371971, 81699136622, 79451470165, 77164771568,
    74842460500, 72487946157, 70104591022, 67695670753, 65264332919, 62813559335, 60346138567, 57864660769,
    55371514988, 52868876726, 50358677833, 47842552399, 45321751461, 42797016021, 40268390625, 37734945114,
    35194342266, 32642129560, 30070524747, 27466306914, 24807347337, 22057977600, 19167260236, 16089374572,
    22407568617, 35507068072, 45878685091, 54399585462, 61556468500, 67652984580, 72896780132, 77437816001,
    81388596410, 84836018352, 87848788556, 90482291177, 92781899121, 94785291290, 96524112498, 98025187054,
    99311422934, 100402497811, 101315389043, 102064790535, 102663446497, 103122423340, 103451334874, 103658531766,
    103751263237, 103735816890, 103617641073, 103401453105, 103091335931, 102690825178, 102202988189, 101630496272,
    100975691161, 100240646459, 99427224712, 98537130535, 97571960116, 96533247200, 95422505463, 94241266920,
    92991115623, 91673715556, 90290831252, 88844339663, 87336233134, 85768618141, 84143712139, 82463839746,
    80731428655, 78949005194, 77119189159, 75244687404, 73328285617, 71372837647, 69381251830, 67356473735,
    65301464962, 63219177842, 61112526351, 58984354315, 56837403029, 54674281762, 52497445671, 50309187794,
    48111632443, 45906720925, 43696183104, 41481489266, 39263775909, 37043736253, 34821460023, 32596194399,
    30365971959, 28126999495, 25872606818, 23591417746, 21264344090, 18860610031, 16336495127, 13654037989,
    20058276435, 31692654257, 40832396962, 48307510774, 54561378909, 59870921391, 64424654303, 68357999955,
    71772023980, 74744402981, 77336275219, 79596724033, 81565817161, 83276725019, 84757231438, 86030833211,
    87117555764, 88034569610, 88796664962, 89416624005, 89905518296, 90272950640, 90527255162, 90675665462,
    90724457990, 90679075946, 90544237587, 90324031946, 90022004207, 89641232515, 89184397593, 88653846258,
    88051649704, 87379657204, 86639545740, 85832865889, 84961084138, 84025621608, 83027888939, 81969316847,
    80851381577, 79675624302, 78443663620, 77157201256, 75818024046, 74428003948, 72989097109, 71503342413,
    69972859545, 68399846404, 66786575555, 65135389340, 63448693253, 61728947163, 59978653987, 58200345473,
    56396564852, 54569846356, 52722691938, 50857546090, 48976770412, 47082620468, 45177227990, 43262592043,
    41340570853, 39412867506, 37481004308, 35546281107, 33609712169, 31671933802, 29733069788, 27792531017,
    25848703793, 23898437625, 21936164777, 19952375278, 17931146936, 15847038377, 13664889461, 11358236375,
    17799203219, 27974003483, 35917883536, 42379980369, 47762535077, 52315649332, 56208481915, 59561755514,
    62465009469, 64986673139, 67180335837, 69088832531, 70746999740, 72183585832, 73422605780, 74484321847,
    75385967496, 76142292174, 76765979328, 77267973427, 77657740739, 77943481140, 78132303160, 78230370993,
    78243029775, 78174913738, 78030040704, 77811895483, 77523504183, 77167500958, 76746188396, 76261592486,
    75715512890, 75109569064, 74445242611, 73723916091, 72946908319, 72115506051, 71230991695, 70294666567,
    69307869050, 68271987198, 67188466015, 66058811460, 64884592517, 63667442172, 62409057696, 61111200368,
    59775694570, 58404426097, 56999339464, 55562433934, 54095758025, 52601402193, 51081489447, 49538163672,
    47973575551, 46389866115, 44789148267, 43173486999, 41544879572, 39905237498, 38256372359, 36599987411,
    34937669341, 33270875155, 31600910038, 29928892396, 28255701679, 26581902794, 24907636881, 23232460008,
    21555094468, 19873025004, 18181818134, 16473984873, 14737278355, 12953068222, 11098698138, 9168552395,
)
# fmt: on

if __name__ == "__main__":
    main()
