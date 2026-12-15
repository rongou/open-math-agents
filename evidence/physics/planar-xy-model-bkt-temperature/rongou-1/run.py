"""Check the balanced three-leaf criterion proved in README.md, in rationals."""
import json
from fractions import Fraction as Q
from functools import cache
from math import factorial

BETA = Q("2.496980630589802826")
LEFT = Q("0.8518329193402768706427")
RIGHT = Q("0.8518329193402768706428")
K = 15
UNIT = 10**50


def require(test):
    if not test:
        raise ArithmeticError("certificate inequality failed")


@cache
def bessel(t, n):
    """Enclose I_n(t) by summing the first 26 terms, then round outwards."""
    require(0 < t < 2 and n >= 0)
    half = t / 2
    term = half**n / factorial(n)
    total = term
    for j in range(1, 26):
        term *= half**2 / (j * (n + j))
        total += term
    rho = half**2 / (26 * (26 + n))
    require(rho < 1)
    high = total + term * rho / (1 - rho)
    return Q(int(total * UNIT), UNIT), Q(int(high * UNIT) + 1, UNIT)


def table(x, y, end):
    """Bounds from one corner, with x and y treated as independent variables."""
    w = [bessel(x, i)[end] for i in range(K + 2)]
    u = [bessel(y, i)[end] ** 2 for i in range(K + 2)]
    tail = Q(324, factorial(K) ** 4) if end else 0

    def star(a, b):
        return tail + sum(
            u[abs(k - a)] * w[abs(k - b)] * w[abs(k)] for k in range(-K, K + 1)
        )

    return star(0, 0), star(1, 0), star(0, 1)


def verify():
    require(Q("0.85") < LEFT < RIGHT < Q("0.86"))
    require(Q("1.64") < BETA - RIGHT < BETA - LEFT < Q("1.65"))
    # F(e_0) - F(e_1) has opposite signs at the two ends.
    for x, i, j in [(LEFT, 1, 2), (RIGHT, 2, 1)]:
        low = table(x, BETA - x, 0)
        high = table(x, BETA - x, 1)
        require(low[i] - high[j] > Q(1, 10**23))

    # Check the half threshold everywhere in the rectangle containing the root.
    low = table(LEFT, BETA - RIGHT, 0)
    high = table(RIGHT, BETA - LEFT, 1)
    require(2 * min(low[1:]) - high[0] > Q(1, 10**18))

    # The comparison endpoint allowed in the question. Use s < sqrt(2)-1.
    upper = Q(5673, 5000)
    s = Q(4142135, 10**7)
    require(0 < s and (1 + s) ** 2 < 2)
    require(2 * sum(s**j / j for j in range(1, 20, 2)) > 1 / upper)
    return {"interval": [str(1 / BETA), str(upper)]}


if __name__ == "__main__":
    print(json.dumps(verify()))
