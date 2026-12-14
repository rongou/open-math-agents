"""Exact certificate for the simple cubic bond threshold.

The new comparison charges a deficit for three useful exits against
positive gains for one and two. See README.md for the finite-box proof.
The column mechanism adapts mrcoven94 (#284706) and Ajaypal260 (#285639)
in lefttosolve2/open-math-agents (Apache-2.0). This version uses a new
deletion policy and new weights. No optimizer or input files are needed.
"""

import json
import sys
from collections import defaultdict, deque
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as combos
from itertools import product
from math import comb, prod

# Cubic edge probability, height cap, seed cap, flag cutoff, layers.
P, D = 32724, 100000
H, C, R, L = 9, 5, 4, 6
U = 10**15


def order(iterable):
    return tuple(sorted(iterable))


@cache
def possible(h, C, R):
    """Every horizontal mask is classified by successes, span and two flags."""
    out = []
    for z in range(1 << h):
        n = z.bit_count()
        span = z.bit_length() - (z & -z).bit_length() + 1 if n else 0
        flags = (z % 2) + 2 * (z >> (h - 1)) if h <= R else 0
        out.append((n, (min(C, n), min(C, span), flags)))
    return out


def raw(P, D, H, C, R, m):
    """Mass by sorted nonempty types and parent height, with denominator D**(m*H)."""
    atoms = {}
    for h in range(1, H + 1):
        law = defaultdict(int)
        for n, x in possible(h, C, R):
            law[x] += P**n * (D - P) ** (h - n) * D ** (H - h)
        for tup in product(law, repeat=m):
            w = 1
            for x in tup:
                w *= law[x]
            t = order(x for x in tup if x[0])
            if t not in atoms:
                atoms[t] = [0] * H
            atoms[t][h - 1] += w
    return atoms


# Integer weights for joint vertical growth in accepted columns.
Q = D - P


@cache
def moves(k, a, b):
    """One layer, given active mask a (including possible hub) and walkers b."""
    check(not (a & b), "active walker")
    hub = 1 << k
    arms = hub - 1
    out = defaultdict(int)
    for z in range(2 * hub * hub):
        # one bit per arm for forward or backward steps, one for hub
        f = a & z
        w = b & z
        spokes = z >> (k + 1)
        if f & (spokes | hub):
            f |= hub | (spokes & ~w)
        back = f & arms & ~(a | b) & z
        inc = tuple(((w | f) >> i & 1) + (back >> i & 1) for i in range(k))
        n = z.bit_count()
        out[(f, w, inc)] += P**n * Q ** (2 * k + 1 - n)
    check(sum(out.values()) == D ** (2 * k + 1), "layer mass")
    return list(out.items())


@cache
def standard(k, n):
    """One side, n aligned children first. Scale D**((2*k+1)*L)."""
    active = (1 << n) - 1
    dist = {(active, (1 << k) - 1 - active, (0,) * k): 1}
    for _ in range(L):
        nxt = defaultdict(int)
        for (a, b, r), u in dist.items():
            for (c, d, add), v in moves(k, a, b):
                nxt[c, d, tuple(x + y for x, y in zip(r, add))] += u * v
        dist = nxt
    out = defaultdict(int)
    for (_, _, cnt), mass in dist.items():
        out[cnt] += mass
    return out


@cache
def side(flags):
    perm = sorted(range(len(flags)), key=lambda i: -flags[i])
    idx = [perm.index(i) for i in range(len(flags))]
    return {
        tuple(r[i] for i in idx): u for r, u in standard(len(flags), sum(flags)).items()
    }


def add(x, y):
    out = defaultdict(int)
    for t, r in x.items():
        for s, u in y.items():
            out[tuple(min(H - 1, a + b) for a, b in zip(t, s))] += r * u
    return out


@cache
def both(flags):
    return add(
        side(tuple(f & 1 for f in flags)),
        side(tuple(f >> 1 for f in flags)),
    )


@cache
def singleton(k):
    """Produce a common lower law for singleton and surplus parents."""
    extra = defaultdict(int)
    for good in product((0, 1), repeat=k):
        mass = P ** sum(good) * Q ** (k - sum(good))
        for t, w in side(good).items():
            extra[tuple(a + b for a, b in zip(t, good))] += w * mass

    def pool(law, fac):
        out = defaultdict(int)
        for t, w in law.items():
            out[order(t)] += w * fac
        return out

    full = standard(k, k)
    # Pair each sorted vector with dominating surplus outcomes.
    # Unmatched mass can be passed down to a smaller vector.
    x = pool(add(full, full), D**k)
    y = pool(add(full, extra), 1)
    out = defaultdict(int)
    states = sorted(combos(range(H), k), key=lambda t: (sum(t), t))
    for t in reversed(states):
        if not x[t]:
            continue
        for u in states:
            if y[u] and all(i <= j for i, j in zip(t, u)):
                amount = min(x[t], y[u])
                x[t] -= amount
                y[u] -= amount
                out[tuple(1 + i for i in t)] += amount
                if not x[t]:
                    break
        if x[t]:
            check(t[-1] > 0, "singleton underflow")
            x[order(t[:-1] + (t[-1] - 1,))] += x[t]
    check(not sum(y.values()), "singleton coupling")
    return out


@cache
def gap(n, s):
    g = s - n
    return [(n + j, (j + 1) * P**j * Q**2 * D ** (C - j - 2)) for j in range(g)] + [
        (s, (D + g * Q) * P**g * D ** (C - g - 1))
    ]


@cache
def grow(t):
    """Pool counts only after both exteriors and internal gaps are added."""
    if not t:
        return {(): 1}
    if t[0] == (1, 1, 3):
        check(len(set(t)) == 1, "singleton flags")
        return singleton(len(t))
    law = both(tuple(x[2] for x in t))
    for j, (n, s, _) in enumerate(t):
        new = defaultdict(int)
        for u, w in law.items():
            for x, v in gap(n, s):
                new[u[:j] + (min(H, u[j] + x),) + u[j + 1 :]] += w * v
        law = new
    out = defaultdict(int)
    for u, w in law.items():
        out[order(u)] += w
    return out


# Bernoulli square comparison. We allow an adverse three-exit term.
B = 100000000
A = B // 2 + 1
T = F(597, 1000)
NEIGHBORS = ((0, 1, 5), (2, 5, 6), (3, 4, 6))
DEGREES = (3, 2, 3, 3, 2, 2, 2)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


@cache
def one_star(sizes):
    """Weights of at least one and all three exits reaching the target.

    Each row has g spokes to the target and n to the neutral component.
    Other spokes are irrelevant. Use separate coins for all nine bonds.
    """
    one = all_three = 0
    for bits in range(512):
        target = neutral = 0
        for i, (g, n) in enumerate(sizes):
            row = bits >> (3 * i)
            if row & ((1 << g) - 1):
                target |= 1 << i
            if (row >> g) & ((1 << n) - 1):
                neutral |= 1 << i
        if target:
            h = bits.bit_count()
            mass = A**h * (B - A) ** (9 - h)
            one += mass
            if target & neutral:
                target |= neutral
            if target == 7:
                all_three += mass
    return T.numerator * one - T.denominator * all_three


def outer_bound():
    """Conditional on the first successful direct outward bond at site f."""
    for f in range(7):
        eligible = 1 << f
        total = slack = 0
        for bits in range(128):
            if not bits & eligible:
                continue
            # A nonempty outward set is necessary for a target label.
            mass = 1
            for j, d in enumerate(DEGREES):
                if j != f:
                    fail = (B - A) ** d
                    mass *= B**d - fail if bits & (1 << j) else fail
            # The two shared sites may still join two exits when inactive.
            usable = bits | (3 << 5)
            best = None
            sub = bits ^ eligible
            while True:
                goal = sub | eligible
                rows = []
                for face in NEIGHBORS:
                    mask = sum(1 << j for j in face)
                    rows.append(
                        ((mask & goal).bit_count(), (mask & usable & ~goal).bit_count())
                    )
                delta = one_star(order(rows))
                best = delta if best is None else min(best, delta)
                if sub == 0:
                    break
                sub = (sub - 1) & bits & ~eligible
            total += mass
            slack += mass * best
        check(total == B ** (sum(DEGREES) - DEGREES[f]), "shell mass")
        check(slack > 0, "three-exit bound")
        print(
            "shell",
            f,
            "margin x 1e9",
            slack * 10**9 // (total * B**9 * T.denominator),
            file=sys.stderr,
        )


def dominate(delta):
    """Saturate all excess along edges that lower a single positive count."""
    flow = defaultdict(dict)
    src, dst = (-1,), (-2,)

    def arc(i, j, c):
        flow[i][j] = c
        flow[j][i] = 0

    check(sum(delta.values()) == 0, "transport imbalance")
    due = sum(max(0, x) for x in delta.values())
    for t, surplus in delta.items():
        if surplus > 0:
            arc(src, t, surplus)
        if surplus < 0:
            arc(t, dst, -surplus)
        for a in set(t) - {1}:
            b = list(t)
            b.remove(a)
            arc(t, order(b + [a - 1]), due)
    while due:
        pred = {src: None}
        queue = deque([src])
        while queue and dst not in pred:
            u = queue.popleft()
            for v, c in flow[u].items():
                if c and v not in pred:
                    pred[v] = u
                    queue.append(v)
        check(dst in pred, "insufficient reachable mass")
        v = dst
        path = []
        while v != src:
            path.append((pred[v], v))
            v = pred[v]
        amount = min(flow[s][t] for s, t in path)
        due -= amount
        for s, t in path:
            flow[s][t] -= amount
            flow[t][s] += amount


def thin(m):
    """Each table row gives a budget for dropping a specified direction."""
    terms = raw(P, D, H, C, R, m)
    scale = D ** (H * m)
    mass = {s: sum(w * r for w, r in zip(weights, v)) for s, v in terms.items()}
    check(sum(mass.values()) == U * scale, "raw mass")
    keys = [(s, c) for s in sorted(terms) for c in sorted(set(s))]
    budgets = dict(routes[m - 1])
    check(len(budgets) == len(routes[m - 1]), "duplicate budget")
    check(all(0 <= i < len(keys) and w >= 0 for i, w in budgets.items()), "budget")
    # Process larger tuples first. Several directions can be dropped.
    for i in sorted(range(len(keys)), key=lambda i: -len(keys[i][0])):
        if i in budgets:
            t, c = keys[i]
            v = list(t)
            v.remove(c)
            dropped = min(mass[t], budgets[i] * scale)
            mass[t] -= dropped
            mass[tuple(v)] += dropped
    check(sum(mass.values()) == U * scale and min(mass.values()) >= 0, "thinning")
    return mass


def verify_m(m):
    law = thin(m)
    nk = [sum(a for t, a in law.items() if len(t) == k) for k in range(m + 1)]
    check(min(nk) > 0, "acceptance masses")
    gains = []
    for i in range(1, m + 1):
        miss = sum(F(a * comb(m - i, k), comb(m, k)) for k, a in enumerate(nk)) / sum(
            nk
        )
        gains.append(F(B - A, B) ** i - miss)
    print("m", m, "gains x 1e9", [int(g * 10**9) for g in gains], file=sys.stderr)
    check(min(gains[:2]) > 0, "one or two useful exits")
    if m == 3:
        margin = (1 - T) * min(gains[:2]) + T * gains[2]
        check(margin > 0, "signed continuation margin")
        print("signed margin x 1e9", int(margin * 10**9), file=sys.stderr)
    for k in range(1, m + 1):
        # The singleton rule uses k bottom probes, other cases use k gap laws.
        denom = D ** (2 * (2 * k + 1) * L + C * k)
        got = defaultdict(int)
        for t, w in law.items():
            if len(t) != k or not w:
                continue
            part = grow(t)
            factor = D ** ((C - 1) * k) if t[0] == (1, 1, 3) else 1
            check(
                sum(part.values()) * factor == denom and min(part.values()) >= 0,
                "growth",
            )
            for u, v in part.items():
                got[u] += v * w * factor
        check(sum(got.values()) == nk[k] * denom, "full supply")
        demand = defaultdict(int)
        for word in product(range(1, H + 1), repeat=k):
            demand[order(word)] += prod(weights[i - 1] for i in word)
        check(set(got) <= set(demand) and sum(demand.values()) == U**k, "support")
        dominate({s: got[s] * U**k - v * denom * nk[k] for s, v in demand.items()})
        print("passed", m, k, file=sys.stderr)


def verify():
    check(0 < P < D and B < 2 * A < 2 * B, "probabilities")
    check(len(weights) == H and min(weights) > 0 and sum(weights) == U, "weights")
    check(1 <= R <= C <= H and 1 <= L < H, "caps")
    outer_bound()
    for m in (1, 2, 3):
        verify_m(m)
    # The one-sided endpoint allowed by the brief uses the published SAW bound.
    check(211 * 47387 < 1000 * 10000, "walk bound")
    print(json.dumps({"interval": ["211/1000", str(F(P, D))]}))


# Proposed height masses and deletion budgets. Keys are indices of
# (sorted tuple, deleted type), in lexicographic order for each arity.
weights = [
    321271972849698,
    269653905982722,
    179269991195181,
    108718712557487,
    65440274302442,
    32014777125742,
    14513798457074,
    5815615710117,
    3300951819537,
]
routes = [
    [[0, 71711746376638]],
    [
        [1, 18806604653483],
        [2, 7693911701953],
        [4, 12182977773602],
        [6, 10443828098179],
        [8, 5925973076035],
        [10, 5925973076035],
        [12, 6417813712231],
        [14, 2100217406866],
        [16, 2100217406866],
        [18, 3825755669170],
        [22, 2100217406866],
        [28, 1021575516117],
        [30, 1021575516117],
        [32, 1860901785450],
        [36, 2043151032233],
        [38, 5448963195375],
        [42, 496908811306],
        [44, 2488695885913],
        [66, 1050108703433],
        [74, 1021575516117],
        [78, 26565341577385],
        [92, 1576276905857],
        [94, 1050108703433],
        [100, 1860901785450],
        [102, 1021575516117],
        [104, 248454405653],
        [134, 496908811306],
        [136, 2198235995365],
        [140, 120851744613],
        [142, 1301071385854],
        [144, 400660860220],
        [164, 496908811306],
        [166, 120851744613],
        [184, 496908811306],
        [186, 120851744613],
        [204, 1042448274824],
        [206, 328281623749],
        [218, 496908811306],
        [220, 120851744613],
        [230, 496908811306],
        [232, 120851744613],
        [250, 783825163794],
        [252, 255902387278],
        [260, 496908811306],
        [262, 120851744613],
        [274, 941232172383],
        [276, 376844868152],
        [286, 507061617000],
        [288, 159680835001],
        [296, 58784001586],
        [302, 58784001586],
        [312, 762527339913],
        [314, 248949096893],
        [318, 117568003172],
        [324, 1673393170400],
        [326, 700151716932],
        [330, 185452053268],
        [332, 60546184722],
        [335, 14296685801],
        [337, 583616436606],
        [338, 523379169564],
        [341, 134631536463],
    ],
    [
        [2, 4712049346764],
        [3, 3038089010464],
        [5, 3038089010464],
        [7, 4490194009880],
        [9, 1477769557917],
        [11, 1477769557917],
        [13, 2954318801022],
        [15, 627815997795],
        [17, 627815997795],
        [19, 849953560122],
        [21, 2046259589959],
        [23, 627815997795],
        [25, 1417247426853],
        [27, 1437022540648],
        [29, 305378600271],
        [31, 305378600271],
        [33, 413429459264],
        [35, 1990659338303],
        [37, 610757200542],
        [39, 2231841400757],
        [41, 484142459321],
        [43, 148540479744],
        [45, 1260792466986],
        [47, 338724404395],
        [51, 2392737753471],
        [53, 1315380876918],
        [56, 627815997795],
        [59, 2327723118039],
        [62, 2327723118039],
        [65, 627815997795],
        [68, 627815997795],
        [71, 1699907120244],
        [74, 627815997795],
        [77, 305378600271],
        [80, 305378600271],
        [83, 826858918527],
        [87, 610757200542],
        [90, 148540479744],
        [94, 2392737753471],
        [96, 627815997795],
        [99, 2327723118039],
        [102, 2327723118039],
        [105, 627815997795],
        [108, 627815997795],
        [111, 1699907120244],
        [114, 627815997795],
        [117, 305378600271],
        [120, 305378600271],
        [123, 826858918527],
        [126, 610757200542],
        [129, 148540479744],
        [132, 8797594379269],
        [134, 1674531242778],
        [136, 305378600271],
        [139, 305378600271],
        [142, 2329936946278],
        [145, 305378600271],
        [148, 305378600271],
        [151, 1616190007272],
        [154, 305378600271],
        [157, 1132347467145],
        [160, 1133314356234],
        [163, 148540479744],
        [166, 148540479744],
        [169, 1572275456269],
        [172, 297080959489],
        [175, 1787855168239],
        [179, 382388534031],
        [182, 72252194827],
        [184, 1014913259698],
        [188, 276473113917],
        [190, 3189753392524],
        [192, 566118759399],
        [194, 1132237518799],
        [197, 305378600271],
        [200, 305378600271],
        [203, 826858918527],
        [206, 305378600271],
        [209, 148540479744],
        [212, 148540479744],
        [215, 402195898239],
        [218, 297080959489],
        [221, 72252194827],
        [226, 566118759399],
        [228, 305378600271],
        [231, 305378600271],
        [234, 826858918527],
        [237, 305378600271],
        [240, 148540479744],
        [243, 148540479744],
        [246, 402195898239],
        [249, 297080959489],
        [253, 72252194827],
        [255, 5254027219111],
        [257, 892914405630],
        [259, 1241720676242],
        [262, 885956460055],
        [265, 868652446930],
        [268, 1207981075252],
        [271, 1404511751592],
        [274, 293789558732],
        [277, 803291865444],
        [281, 223425524776],
        [283, 1918518511781],
        [285, 152689300136],
        [287, 305378600271],
        [290, 305378600271],
        [293, 148540479744],
        [296, 148540479744],
        [299, 297080959489],
        [302, 72252194827],
        [305, 1918518511781],
        [307, 152689300136],
        [309, 305378600271],
        [312, 148540479744],
        [315, 148540479744],
        [318, 297080959489],
        [321, 72252194827],
        [324, 1293361393284],
        [326, 413429459264],
        [328, 402195898239],
        [331, 3628978570733],
        [333, 433625672606],
        [335, 639565452964],
        [338, 603990537626],
        [341, 843686694236],
        [344, 1021168334945],
        [347, 205190583434],
        [350, 591670471190],
        [354, 170377935636],
        [356, 1918518511781],
        [358, 152689300136],
        [360, 148540479744],
        [363, 148540479744],
        [366, 297080959489],
        [369, 72252194827],
        [372, 2458635042071],
        [374, 295404318260],
        [376, 430941780112],
        [379, 622187403615],
        [382, 988919387889],
        [385, 151320386140],
        [388, 622543404567],
        [392, 220236200247],
        [394, 2555633312298],
        [396, 211262431427],
        [398, 587579117465],
        [401, 683174424150],
        [404, 142903405672],
        [407, 390732549569],
        [411, 108677342184],
        [413, 933194598066],
        [415, 36126097413],
        [417, 72252194827],
        [420, 144504389653],
        [423, 35144491698],
        [426, 933194598066],
        [428, 36126097413],
        [430, 144504389653],
        [433, 35144491698],
        [436, 2113336579507],
        [438, 97816892904],
        [440, 3530373231128],
        [442, 410381166867],
        [444, 993421505225],
        [447, 199615216490],
        [450, 575593807575],
        [454, 165748485813],
        [456, 2477146396675],
        [458, 144504389653],
        [460, 70288983397],
        [463, 3852067281505],
        [465, 836439494282],
        [467, 241607150670],
        [470, 1072656644177],
        [474, 396787548413],
        [476, 1241000324383],
        [478, 24273917684],
        [480, 139988493364],
        [484, 40311206446],
        [486, 746963949413],
        [488, 8547389458],
        [490, 2155224052351],
        [492, 354861482818],
        [495, 282415946500],
        [497, 2055982556692],
        [500, 65701530802],
        [506, 123107132379],
        [528, 152689300136],
        [530, 37135119936],
        [569, 305378600271],
        [573, 74270239872],
        [577, 76344650068],
        [591, 152689300136],
        [594, 10220975154],
        [600, 148540479744],
        [603, 36126097413],
        [622, 152689300136],
        [634, 148540479744],
        [637, 36126097413],
        [665, 148540479744],
        [669, 36126097413],
        [682, 152689300136],
        [685, 74270239872],
        [688, 74270239872],
        [691, 148540479744],
        [694, 36126097413],
        [701, 152689300136],
        [704, 74270239872],
        [707, 74270239872],
        [710, 148540479744],
        [713, 36126097413],
        [725, 76344650068],
        [727, 74270239872],
        [730, 74270239872],
        [733, 148540479744],
        [736, 36126097413],
        [741, 18063048707],
        [743, 36126097413],
        [746, 72252194827],
        [749, 17572245849],
        [754, 18063048707],
        [756, 72252194827],
        [759, 17572245849],
        [764, 97816892904],
        [766, 591386702023],
        [768, 72252194827],
        [770, 35144491698],
        [773, 300220757357],
        [775, 4273694729],
        [780, 156953999449],
        [802, 152689300136],
        [804, 37135119936],
        [808, 76344650068],
        [822, 152689300136],
        [831, 148540479744],
        [835, 36126097413],
        [865, 148540479744],
        [868, 36126097413],
        [884, 152689300136],
        [896, 148540479744],
        [900, 36126097413],
        [913, 152689300136],
        [916, 74270239872],
        [919, 74270239872],
        [922, 148540479744],
        [925, 36126097413],
        [932, 152689300136],
        [935, 74270239872],
        [938, 74270239872],
        [941, 148540479744],
        [944, 36126097413],
        [956, 76344650068],
        [958, 74270239872],
        [961, 74270239872],
        [964, 148540479744],
        [967, 36126097413],
        [972, 18063048707],
        [974, 36126097413],
        [977, 72252194827],
        [980, 17572245849],
        [985, 18063048707],
        [987, 72252194827],
        [990, 17572245849],
        [995, 97816892904],
        [997, 1696641098744],
        [999, 72252194827],
        [1001, 35144491698],
        [1004, 410617094642],
        [1006, 4273694729],
        [1042, 75548895664],
        [1044, 8786122925],
        [1046, 204448890065],
        [1048, 56476435997],
        [1075, 17572245849],
        [1101, 17572245849],
        [1122, 116196379558],
        [1125, 324127364911],
        [1128, 91425302525],
        [1150, 17572245849],
        [1169, 17572245849],
        [1188, 81294967788],
        [1191, 239356949691],
        [1195, 69897733056],
        [1210, 17572245849],
        [1223, 13933921293],
        [1226, 60725857492],
        [1229, 255795392489],
        [1232, 91641907773],
        [1242, 274268760677],
        [1245, 56519566036],
        [1248, 157660144618],
        [1252, 44470563051],
        [1264, 8547389458],
        [1274, 8547389458],
        [1279, 162589935576],
        [1281, 399801985650],
        [1284, 79086049286],
        [1287, 232853226163],
        [1291, 67998496240],
        [1295, 35144491698],
        [1297, 17094778916],
        [1302, 342932337965],
        [1304, 97234676396],
        [1307, 442163750956],
        [1310, 165591635868],
        [1313, 223061982283],
        [1315, 9617143843],
        [1317, 56631554886],
        [1321, 16537716206],
        [1323, 136754706059],
        [1325, 2078785693],
        [1327, 1577649822634],
        [1329, 147060545337],
        [1331, 118405970474],
        [1337, 27799798588],
        [1359, 8786122925],
        [1389, 17572245849],
        [1411, 17572245849],
        [1430, 17572245849],
        [1453, 17572245849],
        [1466, 8547389458],
        [1476, 8547389458],
        [1487, 17094778916],
        [1490, 245132998299],
        [1492, 2078785693],
        [1513, 8786122925],
        [1534, 17572245849],
        [1553, 17572245849],
        [1576, 17572245849],
        [1589, 8547389458],
        [1599, 8547389458],
        [1610, 17094778916],
        [1613, 100628608646],
        [1615, 2078785693],
        [1635, 128761090126],
        [1637, 37086631433],
        [1658, 190916995594],
        [1662, 56921223206],
        [1677, 550690060],
        [1680, 208776848788],
        [1684, 76157806020],
        [1699, 125262438709],
        [1703, 36078926423],
        [1712, 61076427837],
        [1715, 185729465599],
        [1719, 55374579589],
        [1725, 76948210058],
        [1728, 362572105872],
        [1732, 138180183944],
        [1736, 7427110056],
        [1738, 45170722340],
        [1742, 13467490208],
        [1746, 121511435467],
        [1749, 99440821480],
        [1751, 700691273725],
        [1754, 23641441312],
        [1837, 2078785693],
        [1900, 2078785693],
        [1924, 71238520749],
        [1926, 21972356678],
        [1944, 161758305088],
        [1947, 60673704267],
        [1964, 92864732800],
        [1967, 27687289794],
        [1979, 138605705035],
        [1983, 42750662937],
        [1992, 282980460788],
        [1995, 110768732021],
        [2002, 33709889794],
        [2006, 10397264210],
        [2010, 95962325596],
        [2013, 80475672486],
        [2015, 257612392933],
        [2018, 19483084035],
        [2075, 112809789714],
        [2077, 49446440372],
        [2093, 101552018547],
        [2096, 37044236343],
        [2108, 157363064858],
        [2112, 59025099543],
        [2121, 411606037350],
        [2124, 186971600503],
        [2131, 38271812641],
        [2135, 14355322533],
        [2139, 149197389195],
        [2142, 143288342259],
        [2144, 559321086726],
        [2147, 38401470587],
        [2157, 30464712857],
        [2159, 8774650605],
        [2171, 90341444680],
        [2174, 26934980416],
        [2184, 176360211555],
        [2187, 67212800098],
        [2194, 21971679616],
        [2198, 6550778131],
        [2202, 59104884568],
        [2204, 48369425086],
        [2210, 11499532158],
        [2271, 20794528419],
        [2280, 275291414437],
        [2284, 107758962681],
        [2290, 32793936430],
        [2294, 10114753374],
        [2298, 93354870766],
        [2301, 78289015591],
        [2303, 316201741664],
        [2306, 18953696473],
        [2323, 178230872448],
        [2333, 26207743436],
        [2337, 279129511035],
        [2340, 276681667539],
        [2342, 1203509459724],
        [2345, 75988123586],
        [2351, 1229989853],
        [2355, 22704566197],
        [2357, 19040443443],
        [2360, 18816173014],
        [2363, 4609673311],
        [2369, 70173578052],
        [2370, 109456590258],
        [2372, 437759658719],
        [2375, 62329793860],
        [2378, 12636965737],
    ],
]

if __name__ == "__main__":
    verify()
