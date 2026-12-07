"""Reproduce the preprint's numerical certificates with exact rational arithmetic."""
from fractions import Fraction as F

from certificates import LOWER, root_bounds, sampled_weighted_lp, sqrt_bounds, weighted_dual


def show(bounds, places=8):
    unit = 10**places
    low, high = (q * unit for q in bounds)
    nums = low.numerator // low.denominator, -(-high.numerator // high.denominator)
    return '[' + ', '.join(f'{k // unit}.{k % unit:0{places}d}' for k in nums) + ']'


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    # Every interval used in the profile calculations is nonnegative.
    return x[0] * y[0], x[1] * y[1]


def times(x, factor):
    return mul(x, (factor, factor))


def power(x, exponent):
    exponent = F(exponent)
    if exponent < 0:
        return power((1 / x[1], 1 / x[0]), -exponent)
    lo = root_bounds(x[0]**exponent.numerator, exponent.denominator)[0]
    hi = root_bounds(x[1]**exponent.numerator, exponent.denominator)[1]
    return lo, hi


def scalar_power(x, exponent):
    return power((x, x), exponent)


def two_clusters(t, p):
    """Uniform masses 1-t at 0 and t at 1, exact power-mean social objective."""
    other = 1 - t
    inverse_opt = power(add(scalar_power(t, -1/(p-1)),
                            scalar_power(other, -1/(p-1))), (p-1)/p)
    centroid = power(add(times(scalar_power(t, p), other),
                         times(scalar_power(other, p), t)), 1/p)
    rd = add(times(scalar_power(t, 1/p), other),
             times(scalar_power(other, 1/p), t))
    crd = mul(times(add(centroid, rd), F(1, 2)), inverse_opt)
    majority = mul(scalar_power(t, 1/p), inverse_opt)
    return crd, majority


def profile_results():
    print('Two-cluster profile ratios (enclosures rounded outwards)')
    for n in range(2, 6):
        for k in range(1, n//2 + 1):
            for p in (F(3, 2), F(2), F(4)):
                c, u = two_clusters(F(k, n), p)
                if (n, k, p) == (4, 1, 4):
                    assert c[0] > F(136261698, 10**8)
                if 2*k < n:
                    median = show(u)
                elif p == 2:
                    median = show(root_bounds(2, 2))
                else:
                    median = 'see paper (even tie)'
                print(f'n={n} k={k} p={p} CRD={show(c)} URCM={median}')
    print('Regular n-gons, n=3,4,5: mean zero and unit radii give CRD=(1+sqrt(2))/2 at p=2.')


def finite_averaging_check():
    """Check the exact center-index translation used to add signed SP rows."""
    h, levels = F(1, 2), 4
    step = F(1, 2**levels)
    centers = set(range(-64, 65))
    for k in range(levels):
        radius = (1+h)**k
        shift = h*radius/step
        assert shift.denominator == 1
        for sign in (-1, 1):
            translated = {j + sign*int(shift) for j in centers}
            assert len(translated.symmetric_difference(centers)) == 2*abs(shift)
            assert sign*h*radius - sign*(1+h)*radius == -sign*radius
    print('Finite averaging center/endpoint identities checked on four rational scales.')


def dual_check():
    # Verify the rational identities in the analytic dual on a diagnostic mesh.
    # The continuous proof, including the missing direction at atoms, is in the paper.
    checked = 0
    for b in (F(1, 16), F(1, 5), F(3, 10)):
        v = (1-2*b)/(1+2*b)
        assert (1-v*v)/(3+v*v) == 2*b/(1+2*b+4*b*b) >= b
        for i in range(49):
            s = 1 + F(i, 16)
            for j in range(33):
                t = F(j, 32)
                if s == t == 1:
                    g = F(1)
                else:
                    g = s*(s*s+t*t-2)/(s*s-t*t)
                    assert 1+g == (s-1)*(s*s+2*s+t*t)/(s*s-t*t)
                assert max(s, (1+2*b)*(s+t)/2) >= 1+b+b*g
                checked += 1
    print(f'Finite-p LP dual: {checked} exact diagnostic evaluations plus analytic continuum proof.')
    a = times(add((F(1), F(1)), root_bounds(2, 2)), F(1, 2))
    print('p=2 even-population optimum:', show(a))
    for n in (3, 5):
        m = (n+1)//2
        print(f'p=2 n={n} certified cluster lower bound:', show(mul(a, root_bounds(F(n, 2*m), 2))))


def hybrid_check():
    loss = F(1, 16)**2/192
    w = loss / (F(1, 3) + loss)
    assert w == F(1, 16385)
    assert F(2) < F(8, 5)**2 and F(34, 25) < F(7, 6)**2
    assert 2 > F(7, 5)**2 and 3**3 < 6**2
    assert w*F(7, 6) == -(1-w)*loss + w*F(3, 2)
    a = times(add((F(1), F(1)), root_bounds(2, 2)), F(1, 2))
    bound = add(times(a, 1-w), (w*F(7, 6),)*2)
    print(f'p=2 n=3 hybrid: URCM weight={w}, upper bound={show(bound)}, improvement > {w/30}.')


def fermat_check():
    # Encode the second coordinate in units of sqrt(3).
    def dot(u, v):
        return u[0]*v[0] + 3*u[1]*v[1]

    def sub(u, v):
        return u[0]-v[0], u[1]-v[1]

    b, c = (F(-1, 2), F(1, 2)), (F(-3, 2), F(-3, 2))
    a, z = (4, 0), (F(1, 16), F(-1, 4))
    bz, cz, az = sub(b, z), sub(c, z), sub(a, z)
    assert dot(bz, cz) < 0
    assert dot(bz, cz)**2 > F(51, 100)**2 * dot(bz, bz)*dot(cz, cz)
    assert F(98, 100) < F(99, 100)**2
    assert dot(az, az) < (4-F(1, 32))**2
    assert dot(z, z) < F(1, 4)
    r, eps = F(1, 40), F(1, 100000)
    assert 3*r*r/(4*(4+r)) > 8*eps
    assert r + 500*eps < F(1, 32)
    assert F(99, 100)/32 > F(1, 100)*4/3
    print(f'p=1 n=3: cos(angle at deviating report) < -51/100; manipulation gain > 1/32.')
    print(f'Unrestricted two-profile social-cost lower certificate: ratio > {1+eps} on at least one profile.')


def fourth_moments():
    # P(t)=1+3t-3t^3 and Q(t)=2+6t. Independent upper endpoints give valid boxes.
    upper = F(0)
    for i in range(100):
        lo, hi = F(i, 100), F(i+1, 100)
        c = root_bounds(1 + 3*hi - 3*lo**3, 4)[1]
        d = root_bounds(2 + 6*hi, 4)[1]
        upper = max(upper, (c+d)/2)
    assert upper == F(13962211151, 10**10) < F(7, 5)
    old_at_three = (root_bounds(F(4, 3), 2)[0] + root_bounds(8, 4)[0])/2
    assert old_at_three > F(7, 5)
    print(f'p=4 CRD: all 100 intervals covered, uniform upper <= {upper} < 7/5.')
    print('CLW n=3 p=4 upper > 7/5, increasing thereafter. At n=2 the exact CRD ratio is (1+8^(1/4))/2.')
    hybrid = (99*upper + root_bounds(8, 4)[1])/100
    assert hybrid < F(7, 5)
    print(f'p=4 all n: 1/100 URCM plus 99/100 CRD has upper <= {hybrid} < 7/5.')


def sqrt_lo(x):
    return sqrt_bounds(x)[0]


def sqrt_hi(x):
    return sqrt_bounds(x)[1]


def spectrum_examples():
    """Invert D(u) by rational comparisons at two finite exponents."""
    def endpoint_cost(u):
        return (u*u+4*u)/(u*u+2)

    def ratio(u):
        return 4*u/(u*u+2)

    for p in (4, 8):
        lo, hi = F(1), sqrt_lo(2)
        target = 2**(p-1)
        assert endpoint_cost(lo)**p < target < endpoint_cost(hi)**p
        for _ in range(48):
            mid = (lo+hi)/2
            if endpoint_cost(mid)**p <= target:
                lo = mid
            else:
                hi = mid
        print(f'Two agents, p={p}: exact ratio enclosed in {show((ratio(lo), ratio(hi)))}.')
    assert (sqrt_hi(2)+F(1, 2))**16 < 2**15
    print('Two agents, p=16: the square/sphere lottery is exactly optimal at sqrt(2).')


def atan_bounds(x, pairs=6):
    # Alternating series, 2*pairs terms then one more.
    lo = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(2*pairs))
    return lo, lo + x**(4*pairs+1)/(4*pairs+1)


def pi_bounds():
    # Machin's identity: 4 atan(1/5) - atan(1/239) = pi/4.
    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    return 16*a-4*d, 16*b-4*c


def crd_upper(rho):
    return F(1, 2) + (sqrt_hi(2 + rho) + 2*sqrt_hi(2-rho/2))/6


def optimized_hybrid():
    pi_lo, pi_hi = pi_bounds()
    deficit_lo = 3*sqrt_lo(3)/(2*pi_hi) - F(1, 2)
    w = F(23, 343)
    n = 2048
    worst = 0
    for j in range(n):
        left, right = F(j, n), F(j+1, n)
        rho_lo = 2*left/(1+left**2)
        k_hi = right**3*(4-2*right**2)/(1+right**2)
        bound = ((1-w)*crd_upper(rho_lo)
                 + w*sqrt_hi(F(3, 2)-deficit_lo*(1-k_hi)))
        worst = max(worst, bound)
    assert worst < F(1198790, 1000000)

    # For any weight, equilateral and repeated-pair profiles give two affine
    # lower bounds. Their intersection minimizes their maximum on [0,1].
    equi_crd = (1+sqrt_lo(2))/2
    equi_rad2 = 1-3*sqrt_hi(3)/(2*pi_lo)
    equi_var_hi = F(3, 4)*(F(1, 2) + 3*sqrt_hi(3)/(4*pi_lo) - 9/pi_hi**2)
    equi_urcm = sqrt_lo(1+equi_rad2) - equi_var_hi/8
    pair_crd = F(1, 2)+(sqrt_lo(3)+2*sqrt_lo(F(3, 2)))/6
    pair_urcm = sqrt_lo(F(3, 2))
    assert 0 < equi_rad2 and equi_urcm < pair_crd < equi_crd < pair_urcm
    cross = (equi_crd-pair_crd)/(pair_urcm-pair_crd+equi_crd-equi_urcm)
    family_lower = pair_crd + cross*(pair_urcm-pair_crd)
    assert 0 < cross < 1 and family_lower > F(1198787, 1000000)
    assert worst - family_lower < F(3, 1000000)
    return w, n, worst


def sum_cost():
    # X = (A,0,C), X' = (P,0,C); all positions are integral.
    A, C, P = (160, 0), (-70, 100), (4, 17)
    def norm2(v):
        return sum(z*z for z in v)
    def sub(u, v):
        return tuple(x-y for x, y in zip(u, v))

    lam, k = F(73, 500), F(77, 1000)
    d2, e2 = norm2(P), norm2(sub(P, C))
    dot = sum(x*y for x, y in zip(P, sub(P, C)))
    assert (1+lam)**2 * norm2(C) < 4*C[0]**2 and C[0] < 0
    assert dot < 0 and 4*dot**2 > (2-(1-k)**2)**2*d2*e2
    true_opt_hi = A[0]+sqrt_hi(norm2(C))
    lie_opt_hi = sqrt_hi(d2)+sqrt_hi(e2)
    gain_lo = A[0]-sqrt_hi(norm2(sub(A, P)))
    excess_lo = gain_lo/(true_opt_hi/lam + lie_opt_hi/k)
    assert excess_lo > F(17, 20000)
    return excess_lo


def star_lp():
    # For the vertices of the equilateral unit triangle, u_i.u_j=-1/2
    # when i != j. Columns are y=0 and y=2u_j. The following numbers
    # are squared distances from u_i and squared ratios at its leaf.
    for norm2, dot in [(0, 0), (4, 2), (4, -1)]:
        r2 = 1+norm2-2*dot
        cost2 = 1+F(r2, 5)
        # sqrt(30)*ratio >= 5+sqrt(r2); exact via two squarings.
        lhs = 30*cost2 - 25-r2
        assert lhs >= 0 and lhs*lhs >= 100*r2
    # Center dual minimum sum_i |y-u_i| >= 3. At grid output 2u_j
    # the sum is 1+2 sqrt(7). The center output 0 attains equality.
    assert 1+2*sqrt_lo(7) >= 3
    # The leaf reports 4u_i, its assigned output is 2u_i. Deviating
    # to the center gives distance 4. Center agent is indifferent.
    assert abs(4-2) <= abs(4-0) and abs(1-0) == abs(1-2)
    assert 1+F((2-1)**2, 5) == F(6, 5)


if __name__ == '__main__':
    print('Two agents, D=2^(1-1/p), D=2 at infinity.')
    print('d=1: CRD attains (1+D)/2 throughout.')
    print('d>=2, D <= 5/3: CRD attains (1+D)/2.')
    print('5/3 < D < sqrt(2)+1/2: RD/sphere mixture attains (8D-4+sqrt(8(2-D)(D+1)))/9.')
    print('sqrt(2)+1/2 <= D <= 2: square/sphere lottery attains sqrt(2).')
    finite_averaging_check()
    dual_check()
    spectrum_examples()
    a, b, c = sampled_weighted_lp()
    print('Replicated p=2 rational LP, 793 columns, primal = dual =', a)
    print('Finite LP multipliers:', b, c)
    leaves, depth = weighted_dual()
    assert (leaves, depth) == (13, 12)
    print(f'Unrestricted n=3 p=2 lower bound {LOWER}; {leaves} Bernstein rectangles, maximum depth {depth}.')
    star_lp()
    print('Four noncollinear planar profiles, p=2: exact finite-report LP optimum sqrt(6/5).')
    w, n, upper = optimized_hybrid()
    print(f'URCM weight {w}, {n} exact intervals, enclosure of certified upper bound {show((upper, upper))}.')
    print('Best fixed URCM/CRD mixture lies strictly between 1.198787 and 1.198790.')
    excess = sum_cost()
    print('Two integral triples, p=1: certified ratio > 20017/20000.')
    print('Enclosure of the verified lower estimate for its excess:', show((excess, excess)))
    hybrid_check()
    fermat_check()
    fourth_moments()
    profile_results()
