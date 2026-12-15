"""An open set of escapes and a nearby binary collision in the Burrau problem.

See README.md for the graph residual bounds and the two-parameter zero test.
The global chart follows OMA PR 217947. Inverse-power residuals and signed
error transport draw on PRs 274744 and 285602 (Apache-2.0). This variant uses
affine time polynomials at every graph node and short, right-composed blocks.
"""

import json
from math import isqrt

P = 132
S = 1 << P
N, M = 34, 15
DIM = 9
D = range(DIM)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def up(a, b):
    """Ceiling quotient with b positive."""
    return -(-a // b)


def make_graph():
    """The nine state nodes come first. Each subsequent node reads earlier ones."""
    nodes = []

    def record(kind, x, y):
        nodes.append((kind, x, y))
        return len(nodes) + DIM - 1

    def mul(x, y):
        return record("*", x, y)

    def add(*terms, den=1):
        return record("+", terms, den)

    def force(a):
        # (R + a r/9) / |R + a r/9|^3
        x = add((9, X), (a, rx), den=9)
        y = add((9, Y), (a, ry), den=9)
        q = add((1, mul(x, x)), (1, mul(y, y)))
        g = record("i", q, None)
        return mul(g, x), mul(g, y)

    u, v, p, w, H, X, Y, V, W = D
    uu, vv = mul(u, u), mul(v, v)
    s = add((1, uu), (1, vv))
    rx, ry = add((1, uu), (-1, vv)), add((2, mul(u, v)))
    a, b = force(5)
    c, d = force(-4)
    fx, fy = add((3, c), (-3, a)), add((3, d), (-3, b))
    # e + i f = conjugate(z) times the tidal field
    e = add((1, mul(u, fx)), (1, mul(v, fy)))
    f = add((1, mul(u, fy)), (-1, mul(v, fx)))
    rhs = (
        p,
        w,
        add((1, mul(H, u)), (1, mul(s, e)), den=2),
        add((1, mul(H, v)), (1, mul(s, f)), den=2),
        add((2, mul(p, e)), (2, mul(w, f))),
        mul(s, V),
        mul(s, W),
        mul(s, add((-16, a), (-20, c), den=3)),
        mul(s, add((-16, b), (-20, d), den=3)),
    )
    return nodes, rhs, s


GRAPH, FIELD, TIME = make_graph()


def conv(a, b, k):
    return sum(map(int.__mul__, a[: k + 1], b[k::-1]))


def jets(y, h):
    """Rounded Taylor models, constant and linear in the incoming errors."""
    # C[node][degree], L[node][input index][degree]
    C = [[value] for value in y] + [[] for _ in GRAPH]
    L = [[[S * (i == j)] for j in D] for i in D] + [[[] for _ in D] for _ in GRAPH]
    for k in range(N):
        for i, (op, a, b) in enumerate(GRAPH, DIM):
            if op == "*":
                x, z = C[a], C[b]
                C[i].append(conv(x, z, k) >> P)
                if k < M:
                    for out, dx, dz in zip(L[i], L[a], L[b]):
                        out.append((conv(x, dz, k) + conv(z, dx, k)) >> P)
            elif op == "+":
                C[i].append(sum(t * C[j][k] for t, j in a) // b)
                if k < M:
                    for l, out in enumerate(L[i]):
                        out.append(sum(t * L[j][l][k] for t, j in a) // b)
            else:
                # Solve 2q g' + 3q' g = 0 for the center,
                # then 2q dg + 3g dq = 0 for each input direction.
                q, g = C[a], C[i]
                if k == 0:
                    g.append(isqrt(S**5 // q[0] ** 3))
                else:
                    r = sum((2 * k + j) * q[j] * g[k - j] for j in range(1, k + 1))
                    g.append(-r // (2 * k * q[0]))
                if k < M:
                    for dq, dg in zip(L[a], L[i]):
                        r = 3 * conv(g, dq, k) + 2 * sum(
                            map(int.__mul__, q[1 : k + 1], reversed(dg))
                        )
                        dg.append(-r // (2 * q[0]))
        divisor = (k + 1) * S
        for i, j in enumerate(FIELD):
            C[i].append(h * C[j][k] // divisor)
            if k < M:
                for line, deriv in zip(L[i], L[j]):
                    line.append(h * deriv[k] // divisor)
    return C, L


def start():
    return [isqrt(3 * S * S), 0, 0, 0, -3 * S, 4 * S // 3, 4 * S, 0, 0]


def step(y, divisor):
    """Propose a step using oscillation, crossing and free-fall scales."""
    u, v, p, w, H, X, Y, V, W = y
    s = u * u + v * v
    check(s >= S, "invalid starting radius")
    h = isqrt(S**3 // (S + abs(H)))
    for a in (5, -4):
        x = 9 * S * X + a * (u * u - v * v)
        z = 9 * S * Y + 2 * a * u * v
        dx = 9 * s * V + 2 * a * S * (u * p - v * w)
        dz = 9 * s * W + 2 * a * S * (u * w + v * p)
        d = isqrt(x * x + z * z) // (9 * S)
        rate = isqrt(dx * dx + dz * dz) // (9 * S * S)
        h = min(h, d * S // (rate + S // 10), 2 * isqrt(S * d**3) // (7 * (s // S)))
    return h // divisor


def tail(a, b, n):
    """Sum |a[i] b[j]| for i+j >= n, without rescaling."""
    suffix = [0] * (len(b) + 1)
    for j in range(len(b) - 1, -1, -1):
        suffix[j] = abs(b[j]) + suffix[j + 1]
    return sum(abs(x) * suffix[min(len(b), max(0, n - i))] for i, x in enumerate(a))


def step_model(C, L, h, B):
    """Prepare the time-uniform nonlinear remainder test."""
    # A is the center coefficient norm. W[k] bounds one coefficient
    # of the linear variation for the entire incoming box. T sums W.
    mass = sum(B)
    A = [sum(map(abs, x)) for x in C]
    W = [
        [up(sum(map(int.__mul__, map(abs, col), B)), S) for col in zip(*row)]
        for row in L
    ]
    T = list(map(sum, W))
    defects = []
    rnd = N + up(M * mass, S)
    for i, (op, a, b) in enumerate(GRAPH, DIM):
        if op == "*":
            lost = tail(C[a], C[b], N) + tail(C[a], W[b], M) + tail(C[b], W[a], M)
            defects.append(rnd + up(lost + T[a] * T[b], S))
        elif op == "+":
            defects.append(rnd)
        else:
            q, g = C[a], C[i]
            lower = 2 * q[0] - A[a]
            check(2 * lower >= q[0], "central inverse")
            # Integrate the differential residual, then divide the linear residual by 2q.
            c_err = 4 * (1 + 2 * N) + up(6 * tail(q, g, N), q[0])
            lost = 2 * tail(q, W[i], M) + 3 * tail(g, W[a], M)
            l_err = up(
                2 * M * q[0] * mass + S * (lost + 3 * c_err * T[a]), 2 * S * lower
            )
            defects.append(c_err + l_err)
    # Differentiation multiplies coefficient errors by their degree.
    rounding = N * (N + 1) // 2 + up(M * (M + 1) * mass, 2 * S)
    initial = [
        rounding + up(h * (sum(map(abs, C[j][N:])) + sum(W[j][M:])), S) for j in FIELD
    ]

    def enclosure(R):
        e = R.copy()
        for i, (op, a, b) in enumerate(GRAPH, DIM):
            if op == "*":
                v = up((A[a] + T[a] + e[a]) * e[b] + (A[b] + T[b]) * e[a], S)
            elif op == "+":
                v = up(sum(abs(t) * e[j] for t, j in a), b)
            else:
                low = 2 * C[a][0] - A[a] - T[a] - e[a]
                check(2 * low >= C[a][0] and 400 * low > S, "outer separation")
                gmax = 1 + isqrt(S**5 // low**3)
                # Mean value on the error, quadratic Taylor bound on the linear variation.
                v = up(gmax * (12 * low * e[a] + 15 * T[a] ** 2), 8 * low**2)
            e.append(v + defects[i - DIM])
        return [c + up(h * e[j], S) for c, j in zip(initial, FIELD)], T[TIME] + e[TIME]

    # Only a strict componentwise inclusion authorizes a step.
    R, _ = enclosure([0] * DIM)
    for j in range(22):
        R = [up(17 * x, 16) for x in R]
        need, clock_err = enclosure(R)
        if all(x < y for x, y in zip(need, R)):
            return need, clock_err, T
        R = list(map(max, need, R))
    raise ArithmeticError("Picard")


def flow(A, B):
    cols = list(zip(*B))
    return [[sum(map(int.__mul__, row, c)) >> P for c in cols] for row in A]


def act(A, B):
    return [up(sum(map(int.__mul__, map(abs, row), B)), S) for row in A]


def join(x, y):
    """Combine x then y. Charge rounding of the product to the earlier input box."""
    size, m, e, b = x
    n, z, f, _ = y
    noise = [u + v + up(sum(b), S) for u, v in zip(f, act(z, e))]
    return size + n, flow(z, m), noise, b


def extend(history, m, e, b):
    """Return a box, additive error, and signed map from the very start."""
    history.append((1, m, e, b))
    i = len(history) - 1
    current = history[i]
    # Each block of 16 replaces 16 singletons. Form products from the right.
    while i and history[i - 1][0] == 1:
        i -= 1
        current = join(history[i], current)
    if current[0] == 16:
        history[i:] = [current]
    for j in range(i - 1, -1, -1):
        current = join(history[j], current)
    _, a, d, b0 = current
    return [x + y for x, y in zip(act(a, b0), d)], d, a


def lower_abs(poly, k, n):
    """Horner box for [k/n,(k+1)/n]."""
    lo = hi = 0
    for a in reversed(poly):
        lo = a + min(lo * k, lo * (k + 1)) // n
        hi = a + up(max(hi * k, hi * (k + 1)), n)
    return max(lo, -hi)


def separated(C, err, goal, k=0, n=1):
    # goal is a squared distance in the z-plane, scaled by S^2.
    if sum(max(0, lower_abs(C[i], k, n) - err[i]) ** 2 for i in [0, 1]) > goal:
        return
    check(n < 1 << 28, "binary approach")
    separated(C, err, goal, 2 * k, 2 * n)
    separated(C, err, goal, 2 * k + 1, 2 * n)


def clock(h, c, r):
    """Physical time increment by integrating the squared LC radius."""
    a = sum(x // (i + 1) for i, x in enumerate(c))
    return h * (a - r) // S, up(h * (a + N + r), S)


def integrate(y, b, end, goal, div=9):
    history = []
    lo = hi = s = 0
    for i in range(3000):
        h = min(end - s, step(y, div))
        check(h > 0, "step size")
        C, L = jets(y, h)
        e, r, T = step_model(C, L, h, b)
        separated(C, [T[j] + e[j] for j in D], goal)
        a, c = clock(h, C[TIME], r)
        lo += a
        hi += c
        s += h
        b, noise, matrix = extend(
            history, [list(map(sum, row)) for row in L[:DIM]], e, b
        )
        y = list(map(sum, C[:DIM]))
        if s == end:
            print(
                "Validated steps",
                i + 1,
                "physical time x 10^10",
                10**10 * lo // S,
                up(10**10 * hi, S),
            )
            return y, b, noise, matrix, lo, hi
    raise ArithmeticError("step cap")


def product(y, b, i, j, upper=False):
    c = y[i] * y[j]
    err = abs(y[i]) * b[j] + abs(y[j]) * b[i] + b[i] * b[j]
    return c + err if upper else c - err


def escape():
    y, b, _, _, lo, hi = integrate(
        start(), [up(2 * S, 10**12)] * DIM, 89 * S // 2, S * S // 3000
    )
    check(10 * lo > 613 * S and 10 * hi < 614 * S, "escape clock")
    j = 2 * (product(y, b, 0, 3, True) - product(y, b, 1, 2))
    check(10 * (y[4] + b[4]) < -81 * S, "energy")
    check(100 * j < -33 * S * S, "angular momentum")
    x = isqrt(sum(max(0, abs(y[i]) - b[i]) ** 2 for i in [5, 6]))
    xhi = 1 + isqrt(sum((abs(y[i]) + b[i]) ** 2 for i in [5, 6]))
    w = (product(y, b, 5, 7) + product(y, b, 6, 8)) // xhi
    check(8 * x > 55 * S and w > 2 * S, "outgoing")
    check((w * w - 4 * S * S) * (8 * x - 5 * S) > 192 * S**3, "hyperbolic")
    print(
        "Escape confirmed. Lower bounds for X and radial speed x 10^4",
        10**4 * x // S,
        10**4 * w // S,
    )


def collision():
    y = start()
    # Only the vertical coordinate of mass 3 changes. All velocities vanish.
    y[6] += -62644051252769 * S // 10**21
    width = S // 10**17
    b = [1, 0, 0, 0, 0, 1, width, 0, 0]
    h = S >> 20
    target = 4155469416119678 * S // 10**14
    y, b, noise, K, lo, hi = integrate(y, b, target - h // 2, 0)
    C, L = jets(y, h)
    e, r, _ = step_model(C, L, h, b)
    _, dt = clock(h, C[TIME], r)
    check(
        lo * 10**9 > 59481962297 * S and (hi + dt) * 10**9 < 59481962298 * S,
        "collision clock",
    )
    # In units 1/(2*S^2), each row gives two slopes and a total
    # residual, including the center offset. See the Brouwer test in README.
    rows = []
    for i in [0, 1]:
        err = noise[i] + up(abs(K[i][0]) + abs(K[i][5]), S)
        err += sum(map(abs, C[i][2:])) + e[i]
        err += up(sum(sum(map(abs, v[1:])) * z for v, z in zip(L[i], b)), S)
        a = 2 * K[i][6] * width
        d = S * C[i][1]
        bound = S * (abs(2 * y[i] + C[i][1]) + 2 * err)
        rows.append((a, d, bound))
    (a, b, e0), (c, d, e1) = rows
    det = abs(a * d - b * c)
    check(30 * (abs(d) * e0 + abs(b) * e1) < det, "offset")
    check(100000 * (abs(c) * e0 + abs(a) * e1) < det, "time")
    print(
        "Brouwer test passed. Collision time x 10^10",
        10**10 * lo // S,
        up(10**10 * (hi + dt), S),
    )


if __name__ == "__main__":
    escape()
    collision()
    print(json.dumps({"interval": ["1", "1"]}))
