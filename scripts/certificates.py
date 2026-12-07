"""Exact root enclosures, replicated-pair LP, and Bernstein certificate."""
from fractions import Fraction as F
from math import comb, isqrt


def root_bounds(value, degree, scale=10**10):
    """Bracket a nonnegative rational root on the exact 1/scale lattice."""
    value = F(value)
    target = value.numerator * scale**degree // value.denominator
    if degree == 2:
        k = isqrt(target)
    elif degree == 4:
        k = isqrt(isqrt(target))
    else:
        low, high = 0, 1 << ((target.bit_length() + degree - 1) // degree)
        while high - low > 1:
            mid = (low + high) // 2
            if mid**degree <= target:
                low = mid
            else:
                high = mid
        k = high if high**degree == target else low
    left = F(k, scale)
    right = left if left**degree == value else F(k + 1, scale)
    assert left**degree <= value <= right**degree
    return left, right


def sqrt_bounds(q):
    return root_bounds(q, 2, scale=10**12)


LOWER = F(739, 625)
B_PLUS = F(21167, 10**6)
B_MINUS = F(274820, 10**6)


def squared_slack(x, v):
    # x = 1/s, 2v-1 = signed t; common positive denominators cleared.
    u = x * (2*v - 1)
    den = 1 - u*u
    h2 = F(9, 8) * (1 + u*u - F(2, 3)*u)
    rhs = LOWER * x * den + (1 + u*u - 2*x*x) * (
        (1 + u)*B_PLUS + (1 - u)*B_MINUS)
    return h2 * den**2 - rhs**2


def solve(matrix, rhs):
    """Small nonsingular rational linear system, solved by row reduction."""
    rows = [list(row) + [y] for row, y in zip(matrix, rhs)]
    n = len(rows)
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[pivot], rows[j] = rows[j], rows[pivot]
        divisor = rows[j][j]
        rows[j] = [x / divisor for x in rows[j]]
        for i in range(n):
            if i != j:
                m = rows[i][j]
                rows[i] = [x - m*y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def bernstein_net():
    degree = 6  # squared_slack has degree at most six in each variable.
    nodes = [F(i, degree) for i in range(degree+1)]
    basis = [[comb(degree, j)*z**j*(1-z)**(degree-j)
              for j in range(degree+1)] for z in nodes]
    rows = [solve(basis, [squared_slack(x, v) for v in nodes]) for x in nodes]
    return list(zip(*(solve(basis, col) for col in zip(*rows))))


def halves(values):
    left, right = [], []
    while values:
        left.append(values[0])
        right.append(values[-1])
        values = [(x+y)/2 for x, y in zip(values, values[1:])]
    return left, right[::-1]


def cover(net, depth=0):
    if min(map(min, net)) >= 0:
        return 1, depth
    assert depth < 60, "positivity was not certified"
    # Alternate the coordinate being bisected by transposing at every level.
    splits = [halves(column) for column in zip(*net)]
    a, b = (cover([h[side] for h in splits], depth+1) for side in (0, 1))
    return a[0] + b[0], max(a[1], b[1])


def weighted_dual():
    assert LOWER + 2*B_PLUS < sqrt_bounds(F(3, 2))[0]
    assert LOWER + 2*B_MINUS < sqrt_bounds(3)[0]
    assert 0 < B_PLUS < B_MINUS and B_PLUS + B_MINUS < 1
    return cover(bernstein_net())


def column(s, t):
    if s == 1 and abs(t) == 1:
        gplus, gminus = (2, 0) if t > 0 else (0, 2)
    else:
        numer = s*s + t*t - 2
        gplus, gminus = numer/(s-t), numer/(s+t)
    cost2 = F(9, 8)*(s*s + t*t - F(2, 3)*s*t)
    return [F(1), F(gplus), F(gminus)], sqrt_bounds(cost2)[0]


def sampled_weighted_lp():
    # Solve the finite rational LP by a proposed basis and verify optimality.
    one = F(1)
    active = [column(one, t) for t in (one, -one, F(17, 30))]
    rows, costs = zip(*active)
    a, b, c = solve(rows, costs)
    masses = solve(list(zip(*rows)), [one, 0, 0])
    assert min(a, b, c, *masses) > 0
    moments = [sum(mass * entry for mass, entry in zip(masses, col)) for col in zip(*rows)]
    assert moments == [1, 0, 0]
    for i in range(13):
        for j in range(-30, 31):
            (_, gp, gm), cost = column(one + F(i, 6), F(j, 30))
            assert a + b*gp + c*gm <= cost
    assert sum(p*h for p, h in zip(masses, costs)) == a
    return a, b, c
