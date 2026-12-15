"""Exhaustive interval test for short classical Henon cycles.

Adapted under Apache-2.0 from xymoxy (#294657), 7fff-zip (#292606),
detochenko (#274138) and jaykobdetar (#262446), with the marked phase
argument of laurilehtinen (#242178). This version extends the rate test,
adds endpoint contraction, and replaces the weighted residual and its
error analysis using two exact grids. It also treats parameter disks,
return-trace constraints, eight separate nearby sinks, and the reduction
from the entire plane to the trapping quadrilateral. See README.md.
"""

import json
from collections import defaultdict

import numpy as np

WINDOW = 109
LIMIT = 117
RATE = 1.001

BOUND = 1.33
minimum, maximum = np.minimum, np.maximum
ARCPAD = 8.0e-15

RADPAD = 5.0e-16
SMALL = 1.0e-190
BATCH = 6000


def pick(lower, upper, t):
    ids = np.flatnonzero(t)
    return lower.take(ids, axis=1, mode="clip"), upper.take(ids, axis=1, mode="clip")


def relax(lower, upper, alive, count, forward):
    # Propagate the delay equation and its signed square roots. Coordinates
    # are in reverse order if forward is false.
    for i in range(1, min(len(lower) - 1, count + 1)):
        lo = lower[i]
        hi = upper[i]
        lp = lower[i - 1]
        hp = upper[i - 1]
        ln = lower[i + 1]
        hn = upper[i + 1]
        if forward:
            z = 1 + 0.3 * hp
            t = 1 + 0.3 * lp
            xlo = t - hn
            xhi = z - ln
        else:
            z = 1 - lp
            t = 1 - hp
            xlo = t + 0.3 * ln
            xhi = z + 0.3 * hn
        rlo = np.sqrt(maximum(0, (xlo - 1e-14) / 1.4))
        rhi = np.sqrt(maximum(0, (xhi + 1e-14) / 1.4))
        lo[:] = maximum(lo, np.where(lo >= 0, rlo, -rhi))
        hi[:] = minimum(hi, np.where(hi <= 0, -rlo, rhi))
        alive &= (lo <= hi) & (xhi >= -1e-14)
        # Clipping protects even the discarded columns against overflow.
        minimum(lo, BOUND, out=lo)
        maximum(hi, -BOUND, out=hi)
        min_square = 1.4 * np.square(maximum(maximum(lo, -hi), 0))
        max_square = 1.4 * np.square(maximum(hi, -lo))
        if forward:
            ln[:] = maximum(ln, t - max_square - 1e-14)
            hn[:] = minimum(hn, z - min_square + 1e-14)
        else:
            ln[:] = maximum(ln, (min_square - z - 1e-14) / 0.3)
            hn[:] = minimum(hn, (max_square - t + 1e-14) / 0.3)
        alive &= ln <= hn
        minimum(ln, BOUND, out=ln)
        maximum(hn, -BOUND, out=hn)


def strip(lower, upper, b, c):
    # A t_{i-1} = J t_i +- E. Keep it homogeneous even at a vanishing pivot.
    A, J, E = 1.0, 0.0, 1.0
    for i in range(1, len(lower) - 1):
        V = c * A
        T = b * J + V * (lower[i] + upper[i])
        W = (
            b * E
            + abs(V) * (upper[i] - lower[i])
            + 1.5e-14 * (abs(J) + abs(A) + E)
            + SMALL
        )
        drop = W > abs(T) + abs(A)
        J = np.where(drop, 0.0, A)
        A = np.where(drop, 1.0, T)
        E = np.where(drop, 1.0, W)
    lose = abs(A) < 1.0e-80
    den = np.where(lose, 1.0, A)
    q = J / den
    r = E / abs(den)
    pad = 2e-15 * (1.0 + abs(q) + r)
    return np.where(lose, -1.0, maximum(-1.0, q - r - pad)), np.where(
        lose, 1.0, minimum(1.0, q + r + pad)
    )


def mark(lower, upper, mark_index, alive):
    l0, h0 = strip(
        lower[: mark_index + 1],
        upper[: mark_index + 1],
        0.3 * ((11.0 / 6) * (11.0 / 6)),
        -1.4 * 11 / 6,
    )
    l1, h1 = strip(
        lower[mark_index:][::-1],
        upper[mark_index:][::-1],
        RATE * RATE / 0.3,
        1.4 * RATE / 0.3,
    )
    lower[mark_index] = maximum(
        lower[mark_index], (0.55 * l0 - RATE * h1) / 2.8 - 1e-14
    )
    upper[mark_index] = minimum(
        upper[mark_index], (0.55 * h0 - RATE * l1) / 2.8 + 1e-14
    )
    alive &= (l0 <= h0) & (l1 <= h1) & (lower[mark_index] <= upper[mark_index])


def contract(lower, upper, mark_index, rounds, count=7):
    for _ in range(rounds):
        if not lower.shape[1]:
            break
        alive = np.ones(lower.shape[1], bool)
        relax(lower, upper, alive, count, True)
        relax(lower[::-1], upper[::-1], alive, count, False)
        arc(lower, upper, alive, True)
        arc(lower[::-1], upper[::-1], alive, False)
        if alive.sum() * 1.35 < len(alive):
            lower, upper = pick(lower, upper, alive)
            alive = np.ones(lower.shape[1], bool)
        mark(lower, upper, mark_index, alive)
        if not alive.all():
            lower, upper = pick(lower, upper, alive)
    assert ((lower <= upper) & (lower >= -BOUND) & (upper <= BOUND)).all()
    return lower, upper


def bisect(lower, upper, peak, origin=False):
    x = np.arange(lower.shape[1])
    lo = lower[peak, x]
    hi = upper[peak, x]
    m = (lo + hi) * 0.5
    if origin:
        m = np.where((lo < 0) & (hi > 0), 0.0, m)
    assert ((lo <= m) & (m <= hi)).all()
    left = lower.copy()
    right = upper.copy()
    left[peak, x] = m
    upper[peak, x] = m
    return np.hstack([lower, left]), np.hstack([upper, right])


def gather(parts, n):
    if not parts:
        return np.empty((n, 0)), np.empty((n, 0))
    if len(parts) == 1:
        return parts[0]
    x, y = zip(*parts)
    return np.hstack(x), np.hstack(y)


def selective(lower, upper, mark_index, rounds, depth, width):
    finished = []
    n = len(lower)
    for _ in range(depth):
        if not lower.shape[1]:
            break
        scaled = (upper - lower) / width[:, None]
        peak = scaled.argmax(axis=0)
        use = scaled[peak, np.arange(len(peak))] > 1
        if not use.any():
            break
        if not use.all():
            finished.append(pick(lower, upper, ~use))
            lower, upper = pick(lower, upper, use)
        lower, upper = bisect(lower, upper, peak[use])
        lower, upper = contract(lower, upper, mark_index, rounds)
    finished.append((lower, upper))
    return gather(finished, n)


def widths(n, mark_index):
    a = np.arange(n)
    w = 10 * np.exp(0.63 * maximum(-1.4 * a, -0.38 * (n - 1 - a)))
    w[mark_index] = 1.2 * max(
        np.exp(-0.54 * mark_index), np.exp(-0.19 * (n - 1 - mark_index))
    )
    return w


def fit(lower, upper, mark_index, cyclic):
    """Choose test multipliers. Correctness holds for any finite choice with the right support."""
    n = len(lower)
    c = (lower + upper) * 0.5
    # Multiplier alpha[marked]=1, cancel the other linear terms approximately
    # by solving the tridiagonal equations, with arbitrary fallback pivots.
    v = np.zeros_like(c)
    w = np.zeros_like(c)
    w[mark_index] = 1
    order = (
        range(mark_index - 1, mark_index - n, -1)
        if cyclic
        else [*range(mark_index - 1, 0, -1), *range(n - 2, mark_index, -1)]
    )
    for i in order:
        den = 3 * v[i + 1] - 28 * c[i]
        den = np.where(abs(den) < 1.0e-10, 1.0e-10, den)
        v[i] = 10 / den
        w[i] = -3 * w[i + 1] / den
    a = np.zeros_like(c)
    a[mark_index] = 1
    for i in reversed(order):
        a[i] = v[i] * a[i - 1] + w[i]
    assert np.max(abs(a)) < 1.0e50
    assert cyclic or ((a[0] == 0) & (a[-1] == 0)).all()
    return a


# Each row (p, N, d, values) gives a radius N/10**d to exclude at p.
# The four integers supply a witness at distance < (N+1)/10**d.
# For later periods before the next row we exclude the upper radius.
WITNESSES = [
    (
        101,
        41023985939871947,
        38,
        (
            140000000000000000000019913062402262293170906389808245481043410293194056309431470735542359686141414476657573686522837579316118830703201567183,
            30000000000000000000035866939765728816715710767867114834277390377249698055974968568762007722761982630845873133011283100818565583058029074934,
            -42301066035356733327026194911318149179499527058596916004388503647775559325161807761517836702340024333861467521978177174952547057571593655516,
            28560948537268006255779568529845464692382686013864595352107981727226998530220074425264434273299072865005479881869372819871775593777782138922,
        ),
    ),
    (
        102,
        2144969271039052617,
        40,
        (
            140000000000000000000010396355802689071294800762190780073930947778206419464198168685208519653043847745989418556192199637365249650813046038514,
            30000000000000000000018761799044709805046219304821590096895115488122460054953827673678218688227444712409302063654617866180142010860063688241,
            108709263828274764972179618353401150677551873927255666930652890098166442638165163878826843896949045726862331499907968780630208371971217523067,
            -11109829729468486486756400776400637111087011817384041714777608728904224893314382651545708314009097362400479200031059737572678000021915769106,
        ),
    ),
    (
        105,
        1932821332732817105,
        40,
        (
            139999999999999999999991033930997942282597193683457211537017386383026459274616638858705843999457474446841831507517774099185511576078023490793,
            30000000000000000000017122775390603185067652550795934788189990994802258947344506994851916592103590325444401962255917411371008047991850094884,
            57819052153108915215100962727048592728177555998881135932038386962966049082884130956827936010847602936603170458854663897238889828799212740617,
            10456801660363949412207921704921138235820990221122931257054873056429303483110447426206519822096984046454531941482094042752613736414799805072,
        ),
    ),
    (
        106,
        813391629702532889,
        40,
        (
            139999999999999999999995019751880136351612340133115454987028546792263133869853329076672626623673748686577587758826073949179126613464359962689,
            29999999999999999999993569002955092512733213475880068082320352171263482219339118986364017866312521459083081138336656740033857599591150658622,
            91710546908761546610215800800041461252551340363130444026460282133372668073754040189958578315467949696223974625691226997532493332989553045129,
            -16182790291248444693007016763125939429906743007821402955700195357181991773700564226719031441585259405130805644292529220977093355880780485316,
        ),
    ),
    (
        108,
        536831314656846412,
        40,
        (
            139999999999999999999996713080086218251288252366865338045181778353992739152266915906283928023673994799512266837306422489963853584840852249477,
            29999999999999999999995755598567523945215154714347863960859243525254090202325061210481602130654834304284676940885941242706721549197988378080,
            75344472794873481233590020178752795659181140019134417572402655061026081691245680574544563165519093001070166770562428757815124523717823162960,
            16661432784576128419954728466747382999113466555384131671163651722864311754883506032855585107967423045343885048521093416266156623173330009038,
        ),
    ),
    (
        109,
        280634289147014770,
        40,
        (
            139999999999999999999998633100325344382248129146467983590703750137793103511931139921480601039078922348193932044907232307554180009684730721492,
            29999999999999999999997549052080534676976285014312623051450373479816201036369852064843267534862350982010555767139687181417632574547501457339,
            56941402734331743466243787311944288124731173807505841481524754678258222243524361371403869641072304281633667742074389258009994102351155883308,
            -22003848713234015306558366934052285520913282402969659463645313880402012769838964972773736955931661623410207335935681235656343842037314338848,
        ),
    ),
    (
        110,
        7534874114128191,
        40,
        (
            139999999999999999999999963479550950828229381536248841363808840461171848062642868629585594663088143994508081303241399388974862576608817183058,
            29999999999999999999999934093326644240656230600266944240723615116811583210854266737936963466044401762875667969463748392443935770958228870051,
            110093983250516333819366888932540508326587441313985680681738850455304261650740825916039320548814271821877130775648921729645293411145836193598,
            -11553282263257899788242052192058707219191261339364748206751351079271108610312143042724741966275109648016466171329042442271245803723127491780,
        ),
    ),
    (
        117,
        108803688079007097418,
        46,
        (
            140000000000000000000000000666185073958433372865563765500431043071671108284354231794430168057441710833367324250933787482584763663045343970064,
            30000000000000000000000000860245140174813061541002818538213220547441612239282632320155756084079447879213219455907239733256882524371644463750,
            58476473508114414931789259528918140135271543615894891429456776637280341098482189631310634839369661010564990521954714371578174572521988050022,
            10224634692707998456483360789410754069166975908672013155660100076924069793953338807648843977344470834825750508867162330730614260707787052421,
        ),
    ),
]
PAR_DEN = 10**46
OPEN_NUM = 6334 * 10**21


def radius_num(period):
    num = OPEN_NUM
    for p, N, d, _ in WITNESSES:
        if p <= period:
            num = (N + int(p < period)) * 10 ** (46 - d)
    return num


def variation(a, c, R, num):
    """Support of the parameter disk, allowing for all coordinates in the box."""
    left = np.roll(c, 1, axis=0)
    prev = np.roll(R, 1, axis=0)
    U = abs((a * c * c).sum(axis=0))
    V = abs((a * left).sum(axis=0))
    # |x^2 - c^2| <= 2.67 R since both terms are in the global range.
    U += (abs(a) * (2.67 * R + 1.0e-12)).sum(axis=0)
    V += (abs(a) * (prev + 1.0e-12)).sum(axis=0)
    return (10 * num / PAR_DEN) * np.sqrt(U * U + V * V) * (1 + 1.0e-12) + 1.0e-100


def weighted_residual(a, c):
    """Residual of the delay equations from two exact grids and a tail."""
    assert len(c) <= 150
    hi = np.rint(c * 2**23) * 2.0**-23
    mid = np.rint(c * 2.0**46) * 2.0**-46
    d = mid - hi
    r = c - mid
    # All intermediate results forming f0, f1 are exactly representable.
    f0 = 10 + 3 * np.roll(hi, 1, 0) - 10 * np.roll(hi, -1, 0) - 14 * hi * hi
    f1 = 3 * np.roll(d, 1, 0) - 10 * np.roll(d, -1, 0) - 28 * hi * d
    tail = c - hi
    f2 = (
        3 * np.roll(r, 1, 0) - 10 * np.roll(r, -1, 0) - 28 * hi * r - 14 * (tail * tail)
    )
    term = a * ((f0 + f1) + f2)
    err = 4.0e-14 * (abs(term) + 1.0e-12 * abs(a)).sum(axis=0) + 1.0e-100
    return term.sum(axis=0), err


def make_arc(BOUND, ARCPAD, RADPAD):
    c1 = 1.0 + 1.2e-15

    def arc(lower, upper, alive, forward):
        b = 0.3 if forward else -1.0
        s = 1.0 if forward else -0.3
        ab = abs(b)
        thr = 0.125 if forward else 0.0375
        n = lower.shape[1]
        f8 = np.float64
        # buffers
        B = np.empty(n, f8)
        A = np.empty(n, f8)
        E = np.empty(n, f8)
        T = np.empty(n, f8)
        U = np.empty(n, f8)
        R7 = np.empty(n, f8)
        aB = np.empty(n, f8)
        span = np.empty(n, f8)
        nm = np.empty(n, f8)
        nr = np.empty(n, f8)
        recip = np.empty(n, f8)
        mid = np.empty(n, f8)
        slope = np.empty(n, f8)
        offset = np.empty(n, f8)
        rad = np.empty(n, f8)
        delta = np.empty(n, f8)
        m = np.empty(n, f8)
        r = np.empty(n, f8)
        take = np.empty(n, bool)
        tb = np.empty(n, bool)
        # offset = (lower[0] + upper[0]) * 0.5 ; rad = maximum((upper[0]-lower[0])*0.5, 0.0) + RADPAD
        np.add(lower[0], upper[0], out=offset)
        np.multiply(offset, 0.5, out=offset)
        np.subtract(upper[0], lower[0], out=rad)
        np.multiply(rad, 0.5, out=rad)
        np.maximum(rad, 0.0, out=rad)
        np.add(rad, RADPAD, out=rad)
        np.add(lower[1], upper[1], out=m)
        np.multiply(m, 0.5, out=m)
        np.subtract(upper[1], lower[1], out=r)
        np.multiply(r, 0.5, out=r)
        np.maximum(r, 0.0, out=r)
        np.add(r, RADPAD, out=r)
        first = True
        bs0 = (
            b * 0.0
        )  # b * slope with the initial scalar slope 0.0 (keeps the sign of zero)
        for i in range(1, len(lower) - 1):
            # B = b * slope - 2.8 * m
            np.multiply(m, 2.8, out=T)
            if first:
                np.subtract(bs0, T, out=B)
            else:
                np.multiply(slope, b, out=B)
                np.subtract(B, T, out=B)
            # A = 1 - 1.4 * m * m + b * offset - 0.7 * r * r
            np.multiply(m, 1.4, out=A)
            np.multiply(A, m, out=A)
            np.subtract(1, A, out=A)
            np.multiply(offset, b, out=T)
            np.add(A, T, out=A)
            np.multiply(r, 0.7, out=R7)
            np.multiply(R7, r, out=R7)
            np.subtract(A, R7, out=A)
            # E = abs(b) * rad + 0.7 * r * r + ARCPAD + 6.0e-15 * r
            np.multiply(rad, ab, out=E)
            np.add(E, R7, out=E)
            np.add(E, ARCPAD, out=E)
            np.multiply(r, 6.0e-15, out=T)
            np.add(E, T, out=E)
            lo = lower[i + 1]
            hi = upper[i + 1]
            # span = (abs(B) * r + E) * (1.0 + 1.2e-15) + 2e-15
            np.absolute(B, out=aB)
            np.multiply(aB, r, out=span)
            np.add(span, E, out=span)
            np.multiply(span, c1, out=span)
            np.add(span, 2e-15, out=span)
            if forward:
                np.subtract(A, span, out=T)
                np.maximum(lo, T, out=lo)
                np.add(A, span, out=T)
                np.minimum(hi, T, out=hi)
            else:
                np.negative(span, out=T)
                np.subtract(T, A, out=T)
                np.divide(T, 0.3, out=T)
                np.maximum(lo, T, out=lo)
                np.subtract(span, A, out=T)
                np.divide(T, 0.3, out=T)
                np.minimum(hi, T, out=hi)
            np.less_equal(lo, hi, out=tb)
            np.logical_and(alive, tb, out=alive)
            np.minimum(lo, BOUND, out=lo)
            np.maximum(hi, -BOUND, out=hi)
            # next_mid, next_rad
            np.add(lo, hi, out=nm)
            np.multiply(nm, 0.5, out=nm)
            np.subtract(hi, lo, out=nr)
            np.multiply(nr, 0.5, out=nr)
            np.maximum(nr, 0.0, out=nr)
            np.add(nr, RADPAD, out=nr)
            # take = (abs(B) >= thr) & (E < abs(B) * r)
            np.greater_equal(aB, thr, out=take)
            np.multiply(aB, r, out=T)
            np.less(E, T, out=tb)
            np.logical_and(take, tb, out=take)
            # recip = 1.0 / np.where(take, B, 1.0)
            T.fill(1.0)
            np.copyto(T, B, where=take)
            np.divide(1.0, T, out=recip)
            # mid = m + (s * next_mid - A) * recip
            np.multiply(nm, s, out=T)
            np.subtract(T, A, out=T)
            np.multiply(T, recip, out=T)
            np.add(m, T, out=mid)
            # take &= abs(mid) < 2.75
            np.absolute(mid, out=T)
            np.less(T, 2.75, out=tb)
            np.logical_and(take, tb, out=take)
            # slope = np.where(take, s * recip, 0.0)
            np.multiply(recip, s, out=T)
            slope.fill(0.0)
            np.copyto(slope, T, where=take)
            # offset = np.where(take, mid, m)
            np.copyto(offset, m)
            np.copyto(offset, mid, where=take)
            # rad = np.where(take, (E + 2e-15) * abs(recip) + 6e-15, r)
            np.add(E, 2e-15, out=T)
            np.absolute(recip, out=U)
            np.multiply(T, U, out=T)
            np.add(T, 6e-15, out=T)
            np.copyto(rad, r)
            np.copyto(rad, T, where=take)
            # delta = abs(slope) * next_rad + rad + 5e-15
            np.absolute(slope, out=delta)
            np.multiply(delta, nr, out=delta)
            np.add(delta, rad, out=delta)
            np.add(delta, 5e-15, out=delta)
            li = lower[i]
            ui = upper[i]
            np.subtract(offset, delta, out=T)
            np.maximum(li, T, out=li)
            np.add(offset, delta, out=T)
            np.minimum(ui, T, out=ui)
            np.less_equal(li, ui, out=tb)
            np.logical_and(alive, tb, out=alive)
            np.minimum(li, BOUND, out=li)
            np.maximum(ui, -BOUND, out=ui)
            m, nm = nm, m
            r, nr = nr, r
            first = False

    return arc


arc = make_arc(BOUND, ARCPAD, RADPAD)


def projection(lower, upper, mark_index):
    if not lower.shape[1]:
        return np.zeros(0, bool)
    a = fit(lower, upper, mark_index, True)
    c = (lower + upper) * 0.5
    R = (upper - lower) * 0.5 + 5.0e-16
    S, err = weighted_residual(a, c)
    p = np.roll(a, -1, axis=0)
    q = np.roll(a, 1, axis=0)
    Y = 3 * p - 10 * q - 28 * a * c
    pad = 1.0e-13 * (abs(p) + abs(q) + abs(a))
    square = maximum(a * np.sign(S), 0.0)
    bound = ((abs(Y) + pad + 14 * R * square) * R).sum(axis=0)
    return abs(S) <= (bound + err + variation(a, c, R, radius_num(len(c)))) * (
        1.0 + 1.0e-12
    )


def exact(lower, upper, mark_index):
    if not lower.shape[1]:
        return np.zeros(0, bool)
    a = fit(lower, upper, mark_index, True)
    assert ((lower <= upper) & (lower >= -1.34) & (upper <= 1.34)).all()
    scale = 1 << 61
    left = (lower * scale).astype(np.int64) - 1
    right = (upper * scale).astype(np.int64) + 1
    c = (left + right).astype(object)
    r = (right - left).astype(object)
    a = (a * (scale / np.max(abs(a), axis=0))).astype(np.int64).astype(object)
    scale *= 2
    assert isinstance(c[0, 0], int) and isinstance(a[0, 0], int)
    Y = (3 * np.roll(a, -1, axis=0) - 10 * np.roll(a, 1, axis=0)) * scale - 28 * a * c
    # Exact integer residual and bound in its direction.
    score = (10 * a * (scale * scale) + c * (Y + 14 * a * c)).sum(axis=0)
    adverse = np.maximum(0, np.where(score >= 0, a, -a))
    spread = (abs(Y) * r + 14 * adverse * r * r).sum(axis=0)
    # Scale the support of the parameter disk entirely in integers.
    U = abs((a * c * c).sum(axis=0)) + (abs(a) * r * (2 * abs(c) + r)).sum(axis=0)
    V = abs((a * np.roll(c, 1, axis=0)).sum(axis=0))
    V = (V + (abs(a) * np.roll(r, 1, axis=0)).sum(axis=0)) * scale
    num = radius_num(len(lower))
    d = (abs(score) - spread) * PAR_DEN
    assert all(type(q) is int for row in (d, U, V) for q in row)
    return (d <= 0) | (d * d <= (10 * num) ** 2 * (U * U + V * V))


def _iter_chunks(groups):
    """Pop the groups one by one and yield (mark, chunk lower, chunk upper, total columns of the group)."""
    for mark in list(groups):
        chunks = groups.pop(mark)
        total = sum(cx.shape[1] for cx, _ in chunks)
        while chunks:
            take = [chunks.pop(0)]
            width = take[0][0].shape[1]
            while (
                chunks and width < BATCH
            ):  # merge small chunks into about one batch (bounded copy)
                take.append(chunks.pop(0))
                width += take[-1][0].shape[1]
            x, y = gather(take, take[0][0].shape[0]) if len(take) > 1 else take[0]
            del take
            yield mark, x, y, total


def _iter_sorted_chunks(g):
    for mark_index in sorted(g):
        for x, y in g[mark_index]:
            yield mark_index, x, y


def trim(lower, upper, at_start, span):
    # Work in sweep order toward the new site.
    x = lower[:span][::-1] if at_start else lower[-span:]
    y = upper[:span][::-1] if at_start else upper[-span:]
    alive = np.ones(lower.shape[1], bool)
    arc(x, y, alive, not at_start)
    return pick(lower, upper, alive)


def prune_open(lower, upper, mark_index):
    """Turn the two free linear endpoint terms into interval constraints."""
    if lower.shape[1] == 0:
        return lower, upper
    a = fit(lower, upper, mark_index, False)
    c = (lower + upper) * 0.5
    R = (upper - lower) * 0.5 + 5.0e-16
    p = np.roll(a, -1, axis=0)
    q = np.roll(a, 1, axis=0)
    Y = 3 * p - 10 * q - 28 * a * c
    terms = (abs(Y) + 1.0e-13 * (abs(a) + abs(p) + abs(q))) * R
    S, eps = weighted_residual(a, c)
    eps += variation(a, c, R, OPEN_NUM)
    linear = terms[1:-1].sum(axis=0)
    for j in (0, -1):
        linear += 1.0e-13 * (abs(p[j]) + abs(q[j])) * R[j]
    square = 14 * R * R
    pos = linear + (maximum(a, 0) * square).sum(axis=0)
    neg = linear + (maximum(-a, 0) * square).sum(axis=0)
    alive = np.ones(lower.shape[1], bool)
    for i, j in [(0, -1), (-1, 0)]:
        z = Y[i]
        e = abs(Y[j]) * R[j] + eps + 1.0e-100
        cost = (abs(S) + pos + neg + e) * 1.0e-12
        l = -neg - e - S - cost
        u = pos + e - S + cost
        use = abs(z) > 1.0e-50
        y = np.where(use, z, 1.0)
        dl = np.where(z > 0, l, u) / y
        du = np.where(z > 0, u, l) / y
        lower[i] = maximum(lower[i], np.where(use, c[i] + dl - 5.0e-15, -BOUND))
        upper[i] = minimum(upper[i], np.where(use, c[i] + du + 5.0e-15, BOUND))
        alive &= lower[i] <= upper[i]
    return pick(lower, upper, alive)


def grow(kmax=WINDOW):
    """Cover the marked phase. All extension choices and cuts are heuristic."""
    ratio, nrounds, depth, bias = 4.65, 2, 3, 0.62
    lower = np.array([[-BOUND], [-0.555], [-BOUND]])
    upper = -lower
    mark_index = 1
    for i in range(3):
        lower, upper = bisect(lower, upper, i, True)
    lower, upper = contract(lower, upper, mark_index, 4)
    groups = {mark_index: [(lower, upper)]}
    for k in range(len(lower) + 1, kmax + 1):
        parts = defaultdict(list)
        for mark, x, y, total in _iter_chunks(groups):
            for a in range(0, x.shape[1], BATCH):
                left = x[:, a : a + BATCH].copy()
                right = y[:, a : a + BATCH].copy()
                if total < 800 or k < 55:
                    prev = np.full(left.shape[1], (mark * ratio < k))
                elif mark <= k / 6:
                    prev = np.ones(left.shape[1], bool)
                elif mark > k / 3.4:
                    prev = np.zeros(left.shape[1], bool)
                else:
                    coef = fit(left, right, mark, False)
                    prev = abs(coef[1]) > bias * abs(coef[-2])
                for before in (False, True):
                    t = prev == before
                    if not t.any():
                        continue
                    pos = 0 if before else k - 1
                    at = mark + int(before)
                    X, Y = pick(left, right, t)
                    X = np.insert(X, pos, -BOUND, axis=0)
                    Y = np.insert(Y, pos, BOUND, axis=0)
                    if k < 35:
                        X, Y = bisect(X, Y, pos, True)
                    else:
                        X, Y = trim(X, Y, before, 9)
                    X, Y = contract(X, Y, at, nrounds)
                    if k >= 15:
                        X, Y = selective(X, Y, at, nrounds, depth, widths(k, at) * 0.15)
                    if k >= 59 and X.shape[1]:
                        X, Y = prune_open(X, Y, at)
                    if X.shape[1]:
                        parts[at].append((X, Y))
        groups = {at: P for at, P in parts.items()}
        if k % 10 == 0 or k == kmax:
            print(
                "Window",
                k,
                "columns",
                sum(a.shape[1] for P in groups.values() for a, _ in P),
                flush=True,
            )
    return groups


def folded(lower, upper, mark_index, p, idx):
    n = len(lower)
    # Intersect every group of repeated variables. New sites can have either sign.
    a = np.full((p, len(idx)), -BOUND)
    b = np.full((p, len(idx)), BOUND)
    for i in range(n):
        t = i % p
        maximum(a[t], lower[i, idx], out=a[t])
        minimum(b[t], upper[i, idx], out=b[t])
    a, b = pick(a, b, (a <= b).all(axis=0))
    return a, b, mark_index % p


def around(lower, upper, mark_index, t):
    # Copy both ends to allow changes to propagate across the seam.
    p = len(lower)
    w = min(t, p)
    idx = np.arange(-w, p + w) % p
    left, right = contract(lower[idx], upper[idx], mark_index + w, 1, 2 * w + 2)
    lower = left[w:-w]
    upper = right[w:-w]
    maximum(lower[:w], left[-w:], out=lower[:w])
    minimum(upper[:w], right[-w:], out=upper[:w])
    maximum(lower[-w:], left[:w], out=lower[-w:])
    minimum(upper[-w:], right[:w], out=upper[-w:])
    return pick(lower, upper, (lower <= upper).all(axis=0))


def remove_periodic(lower, upper, mark_index):
    # Each box bounds one full cycle. Work on the two ends together.
    small = []
    for i in range(24):
        if not lower.shape[1]:
            break
        if i % 2 and i < 18:
            lower, upper = bisect(lower, upper, (upper - lower).argmax(axis=0), True)
        lower, upper = around(lower, upper, mark_index, 14 if i < 6 else 24)
        if i % 2 and lower.shape[1]:
            lower, upper = pick(lower, upper, projection(lower, upper, mark_index))
            if lower.shape[1] and i >= 3:
                narrow = (upper - lower).max(axis=0) < 1e-7
                if narrow.any():
                    small.append(pick(lower, upper, narrow))
                    lower, upper = pick(lower, upper, ~narrow)
    if lower.shape[1]:
        small.append((lower, upper))
    a, b = gather(small, len(lower))
    return a, b


def sharp_check(lo, hi, m):
    """Contract one small box via the trace of the return matrix.

    All polynomial coefficients and all interval endpoints here are integers.
    Both elimination and inversion only choose test multipliers.
    """
    n = len(lo)
    num = radius_num(n)
    assert 3 <= n <= LIMIT <= 130
    K = 10**48

    def ceil(u, v):
        return -((-u) // v)

    L, H = [], []
    for l, h in zip(lo, hi):
        a, b = float(l).as_integer_ratio()
        d, e = float(h).as_integer_ratio()
        L.append(a * K // b)
        H.append(ceil(d * K, e))
    assert all(-134 * K <= 100 * l <= 100 * h <= 134 * K for l, h in zip(L, H))

    def product(table):
        # Output central product, bound on linear part, bound on remainder.
        if len(table) == 1:
            return table[0]
        j = len(table) // 2
        A, P, V = product(table[j:])
        B, Q, W = product(table[:j])
        return (
            A @ B,
            abs(A) @ Q + P @ abs(B),
            abs(A) @ W + V @ abs(B) + (P + V) @ (Q + W),
        )

    def trace_test(C, r):
        # 10K times the one-step derivative in (x_i,x_{i-1}) coordinates.
        z = ceil(K * num, PAR_DEN)
        par = np.array([[27 * z, 10 * z], [0, 0]], dtype=object)
        table = [
            (
                np.array([[-28 * c, 3 * K], [10 * K, 0]], dtype=object),
                np.array([[28 * s, 0], [0, 0]], dtype=object),
                par,
            )
            for c, s in zip(C, r)
        ]
        W, _, remainder = product(table)
        pref = [np.eye(2, dtype=object)]
        for A, _, _ in table:
            pref.append(A @ pref[-1])
        suf = np.eye(2, dtype=object)
        U = [0] * n
        for i in reversed(range(n)):
            U[i] = -28 * (pref[i] @ suf)[0, 0]
            suf = suf @ table[i][0]
        assert type(W.trace()) is int and all(type(q) is int for q in U)
        # Divide through and round onto the same scale as delay rows.
        D = max(1, max(map(abs, U)))
        t = W.trace() * K // D
        vec = [u * K // D for u in U]
        error = ceil((3 * (10 * K) ** n + remainder.trace()) * K, D) + 1 + sum(r)
        return vec, t, error

    for _ in range(6):
        C = [(l + h) // 2 for l, h in zip(L, H)]
        r = [max(c - l, h - c) for l, c, h in zip(L, C, H)]
        B = np.array(
            [
                10 * K * K + 3 * K * C[i - 1] - 14 * C[i] ** 2 - 10 * K * C[(i + 1) % n]
                for i in range(n)
            ],
            dtype=object,
        )
        A = np.zeros((n, n), dtype=object)
        for i in range(n):
            A[i, i - 1], A[i, i], A[i, (i + 1) % n] = 3 * K, -28 * C[i], -10 * K
        # One scalar projection against the actual disk support function.
        # Fixed-point tridiagonal elimination to choose the multipliers.
        # All later bounds are valid even if the elimination is inaccurate.
        v = [0] * n
        w = [0] * n
        w[m] = K
        order = range(m - 1, m - n, -1)
        for i in order:
            pivot = 3 * v[i + 1] - 28 * C[i]
            if pivot == 0:
                pivot = 1
            v[i] = (10 * K * K) // pivot
            w[i] = (-3 * K * w[i + 1]) // pivot
        for i in reversed(order):
            w[i] += (v[i] * w[i - 1]) // K
        W = np.array(w, dtype=object)
        P = W @ B
        linear = sum(abs(t) * s for t, s in zip(W @ A, r))
        square = 14 * sum(max(0, a if P >= 0 else -a) * s * s for a, s in zip(w, r))
        diff = (abs(P) - linear - square) * PAR_DEN
        U = abs(sum(a * x * x for a, x in zip(w, C)))
        U += sum(abs(a) * s * (2 * abs(x) + s) for a, x, s in zip(w, C, r))
        V = K * (
            abs(sum(a * C[i - 1] for i, a in enumerate(w)))
            + sum(abs(a) * r[i - 1] for i, a in enumerate(w))
        )
        if diff > 0 and diff**2 > (10 * num) ** 2 * (U * U + V * V):
            return True

        # Replace the marked equation by the bounded return trace.
        E = np.array(
            [14 * s * s + ceil(32 * num * K * K, PAR_DEN) for s in r], dtype=object
        )
        A[m, :], B[m], E[m] = trace_test(C, r)
        guess = np.linalg.inv(A.astype(float) / float(K))
        M = np.array([[int(float(x) * K) for x in row] for row in guess], dtype=object)
        I = np.eye(n, dtype=object)
        radius = abs(M) @ E + abs(I * (K * K) - M @ A) @ np.array(r, dtype=object)
        shift = -(M @ B)
        assert all(type(q) is int for row in (radius, shift) for q in row)
        for i in range(n):
            L[i] = max(L[i], C[i] + (shift[i] - radius[i]) // (K * K))
            H[i] = min(H[i], C[i] + ceil(shift[i] + radius[i], K * K))
        if any(l > h for l, h in zip(L, H)):
            return True
    return False


def last(lower, upper, mark_index):
    for i in range(12):
        if not lower.shape[1]:
            break
        if i > 0:
            lower, upper = bisect(lower, upper, (upper - lower).argmax(axis=0), True)
        for _ in range(4):
            lower, upper = around(lower, upper, mark_index, 32)
            if not lower.shape[1]:
                break
        if not lower.shape[1]:
            break
        lower, upper = pick(lower, upper, exact(lower, upper, mark_index))
        if i >= 2 and 0 < lower.shape[1] <= 12 and len(lower) >= 3:
            done = np.zeros(lower.shape[1], bool)
            for j in range(len(done)):
                if (upper[:, j] - lower[:, j]).max() < 1.0e-10:
                    done[j] = sharp_check(lower[:, j], upper[:, j], mark_index)
            if done.any():
                print("Trace check", len(lower), int(done.sum()), flush=True)
                lower, upper = pick(lower, upper, ~done)
    return lower, upper


def matches(lower, upper, p):
    n = len(lower)
    gap = n - p
    if gap <= 0:
        return np.arange(lower.shape[1])
    q = (gap - 1) // 3
    i = np.flatnonzero((upper[q] >= lower[q + p]) & (upper[q + p] >= lower[q]))
    # Enough to test a few overlaps here as folding tests all of them.
    for a in range(min(gap, 6)):
        if not len(i):
            break
        k = (q + a + 1) % gap
        i = i[(lower[k, i] <= upper[k + p, i]) & (lower[k + p, i] <= upper[k, i])]
    return i


def batches(g, p, anchor, chunk=6200):
    parts = []
    count = 0
    for mark_index, x, y in _iter_sorted_chunks(g):
        idx = matches(x, y, p)
        start = 0
        while start < len(idx):
            take = min(chunk - count, len(idx) - start)
            a, b, k = folded(x, y, mark_index, p, idx[start : start + take])
            parts.append(
                (np.roll(a, anchor - k, axis=0), np.roll(b, anchor - k, axis=0))
            )
            start += take
            count += a.shape[1]
            if count == chunk:
                yield gather(parts, p)
                count = 0
                parts = []
    if count:
        yield gather(parts, p)


def exclude(g, p):
    anchor = min(21, p // 3)
    n = 0
    finals = []
    for lower, upper in batches(g, p, anchor):
        n += lower.shape[1]
        lower, upper = remove_periodic(lower, upper, anchor)
        if lower.shape[1]:
            finals.append((lower, upper))
    lower, upper = gather(finals, p)
    f = lower.shape[1]
    # Limit simultaneous Python integers and repeated endpoint arrays.
    # Each column is independent, including any descendants in last().
    for j in range(0, f, 4800):
        x, _ = last(lower[:, j : j + 4800], upper[:, j : j + 4800], anchor)
        if x.shape[1]:
            raise ArithmeticError(f"{x.shape[1]} candidates unresolved at period {p}.")
    return n, f


def nearby(p, N, places, values):
    """Interval proof for a nearby attracting orbit.

    The four decimal integers specify a, b, x and y with denominator 10**140.
    The interval operations below are on integer endpoints in units of 1/K.
    """
    K = 10**165
    R = 10**58
    a, b, x0, y0 = [z * (K // 10**140) for z in values]
    dist2 = (a - 7 * K // 5) ** 2 + (b - 3 * K // 10) ** 2
    assert (N * K) ** 2 < dist2 * 10 ** (2 * places) < ((N + 1) * K) ** 2
    assert 100 < p <= LIMIT and 1 <= places <= 46 and N > 0

    def add(x, y):
        return x[0] + y[0], x[1] + y[1]

    def times(x, y):
        p = [i * j for i in x for j in y]
        return min(p) // K, -((-max(p)) // K)

    def scale(m, x):
        return min(m * x[0], m * x[1]), max(m * x[0], m * x[1])

    def mag(x):
        return max(abs(x[0]), abs(x[1]))

    def image(x, y):
        return add(add((K, K), y), times((-a, -a), times(x, x))), times((b, b), x)

    # Whole-box orbit and derivative. In parallel enclose the point residual.
    X, Y = (x0 - R, x0 + R), (y0 - R, y0 + R)
    x, y = (x0, x0), (y0, y0)
    J = [[(K, K), (0, 0)], [(0, 0), (K, K)]]
    Q = [(-1330, 420), (1320, 133), (1245, -140), (-1060, -500)]
    for i in range(p):
        for (s, t), (u, v) in zip(Q, Q[1:] + Q[:1]):
            # All corners strictly to the right of each oriented edge.
            assert (
                max(
                    (u - s) * (1000 * h - t * K) - (v - t) * (1000 * g - s * K)
                    for g in X
                    for h in Y
                )
                < 0
            )
        if i:
            assert X[1] < x0 - R or X[0] > x0 + R
        d = times((-2 * a, -2 * a), X)
        J = [
            [add(times(d, g), h) for g, h in zip(*J)],
            [times((b, b), g) for g in J[0]],
        ]
        X, Y = image(X, Y)
        x, y = image(x, y)
    assert 0 < 2 * b < K
    assert 2 * mag(add(J[0][0], J[1][1])) < K

    # F = H^p - I. A is an integer approximation to K DF at the center.
    res = [add(x, (-x0, -x0)), add(y, (-y0, -y0))]
    for i in (0, 1):
        J[i][i] = add(J[i][i], (-K, -K))
    A = [[sum(z) // 2 for z in row] for row in J]
    (d, e), (f, g) = A
    det = d * g - e * f
    W = [[g, -e], [-f, d]]
    assert det != 0

    def apply(row, vec):
        return add(scale(row[0], vec[0]), scale(row[1], vec[1]))

    # Krawczyk with inverse estimate K*adj(A)/det(A).
    for i, row in enumerate(W):
        err = K * mag(apply(row, res))
        norm = 0
        for j, vec in enumerate(zip(*J)):
            z = -det if i == j else 0
            norm += mag(add(apply(row, vec), (z, z)))
        assert err + R * norm < abs(det) * R
    print(
        "Nearby sink verified, least period",
        p,
        "distance below",
        N + 1,
        "/",
        10**places,
    )


def full_plane():
    """Two quadratic edge tests. Every weak cycle must enter Q and stay."""
    from fractions import Fraction as F

    a, b = F(7, 5), F(3, 10)
    M = F(143, 100)
    small = F(1, 10000)
    assert OPEN_NUM * 10**20 < PAR_DEN
    assert (a - small) * M**2 > 1 + (1 + b + small) * M
    assert 2 * (a - small) * M > 1 + b + small
    assert 1 + (b + small) * M < M
    assert (a - small) * F(598, 1000) ** 2 > M - F(93, 100)
    assert 1 + (b + small) * F(598, 1000) < F(118, 100)

    Q = [(-1330, 420), (1320, 133), (1245, -140), (-1060, -500)]
    edges = list(zip(Q, Q[1:] + Q[:1]))

    def verify(lo, hi, y):
        # On an affine graph y(x), each oriented side evaluated on H
        # is a quadratic. One unit of slack covers parameter perturbations.
        for (s, t), (u, v) in edges:
            def side(x):
                X = 1 + y(x) - a * x**2
                Y = b * x
                return (u - s) * (1000 * Y - t) - (v - t) * (1000 * X - s)

            l, z, h = side(F(-1)), side(F(0)), side(F(1))
            A, B = (h + l) / 2 - z, (h - l) / 2
            assert max(side(lo), side(hi)) < -1
            if A < 0 and lo <= -B / (2 * A) <= hi:
                assert side(-B / (2 * A)) < -1

    for (s, t), (u, v) in edges:
        lo, hi = sorted([F(s, 1000), F(u, 1000)])
        verify(lo, hi, lambda x: F(t, 1000) + F(v - t, u - s) * (x - F(s, 1000)))

    # At the marked site, bound x_{-1} by a constant or a tangent line.
    d, q = F(555, 1000), F(945, 1000)
    verify(-d, d, lambda x: -b * M)
    verify(-d, d, lambda x: b * F(93, 100))
    verify(-d, d, lambda x: b * (q**2 + (F(118, 100) - x) / (a - small)) / (2 * q))



def main():
    if not __debug__ or np.finfo(float).nmant != 52:
        raise ArithmeticError("Requires assertions and binary64")
    np.seterr(all="raise", under="ignore")
    assert 100 * BOUND.as_integer_ratio()[0] >= 133 * BOUND.as_integer_ratio()[1]
    assert LIMIT == 117 and WINDOW == 109
    assert 1001**LIMIT * 2 < 3 * 1000**LIMIT
    assert all(0 < radius_num(n) <= OPEN_NUM for n in range(1, LIMIT + 1))
    prev = 100
    for p, N, d, values in WITNESSES:
        assert p > prev and (N + 1) * 10 ** (46 - d) < radius_num(prev)
        assert 0 < radius_num(p) == N * 10 ** (46 - d) <= OPEN_NUM
        nearby(p, N, d, values)
        prev = p
    assert prev == LIMIT
    full_plane()
    g = grow()
    total = fine = 0
    for p in range(1, LIMIT + 1):
        n, f = exclude(g, p)
        total += n
        fine += f
        if p % 25 == 0 or p >= WINDOW - 2:
            print("Through period", p, "folded", total, "fine", fine, flush=True)
    print(json.dumps({"interval": ["0", "1/" + str(LIMIT + 1)]}))


if __name__ == "__main__":
    main()
