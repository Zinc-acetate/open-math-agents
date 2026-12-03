"""Independently check all ten middle bands for A262669 with rational arithmetic."""

from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt, lcm, prod

from 复算切片证书 import farey_points, root_interval, rounded_up


WHEEL = 210
SCALE = 10**13
BANDS = (
    (2_000_000, 4_000_000, 494, 12, 109, 700),
    (4_000_000, 8_000_000, 406, 16, 151, 300),
    (8_000_000, 16_000_000, 333, 20, 151, 300),
    (16_000_000, 32_000_000, 276, 24, 151, 700),
    (32_000_000, 64_000_000, 224, 28, 79, 700),
    (64_000_000, 128_000_000, 180, 40, 109, 700),
    (128_000_000, 256_000_000, 147, 48, 151, 700),
    (256_000_000, 512_000_000, 117, 64, 151, 700),
    (512_000_000, 1_024_000_000, 99, 80, 151, 700),
    (1_024_000_000, 10_000_000_000, 83, 96, 109, 700),
)


def sieve(limit):
    ok = bytearray(b'\x01') * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if ok[p]:
            ok[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p in range(2, limit + 1) if ok[p]]


PRIMES = sieve(3000)


def factor_limit(cap, after):
    pdt = 1
    count = 0
    for p in PRIMES:
        if p > after:
            if cap // pdt < p:
                return count
            pdt *= p
            count += 1
    raise AssertionError('grow the sieve bound')


@cache
def cyclic_weights(period):
    """Maximum excess on a closed integer block over its *real* length."""
    q = len(period)
    denominator = lcm(*(x.denominator for x in period))
    nums = [int(x * denominator) for x in period]
    total = sum(nums)
    prefix = [0]
    for entry in nums * 2:
        prefix.append(prefix[-1] + entry)
    worst = max(q * (prefix[a + count] - prefix[a]) - (count - 1) * total
                for a in range(q) for count in range(1, q + 1))
    return Q(total, q * denominator), Q(worst, q * denominator)


@cache
def small_boundary(d):
    return cyclic_weights(tuple(int(gcd(j, d) == 1) for j in range(d)))[1]


def coefficients(upper_line, prime_end, prime_area):
    # Compute the wheel mass by direct counting of 210^2 pairs of residues.
    mass = tuple(Q(sum(gcd(gcd(i, j), WHEEL) == 1 for i in range(WHEEL)), WHEEL)
                 for j in range(WHEEL))
    average, width = cyclic_weights(mass)
    assert average == prod(1 - Q(1, p*p) for p in (2, 3, 5, 7))
    endpoint = []
    for j in range(WHEEL):
        d = gcd(j, WHEEL)
        endpoint.append(small_boundary(d) + factor_limit(upper_line // d, prime_end))
    end_avg, end_width = cyclic_weights(tuple(endpoint))
    ps_area = [p for p in PRIMES if 7 < p <= prime_area]
    ps_end = [p for p in ps_area if p <= prime_end]
    tail = Q(factor_limit(upper_line, prime_area), prime_area)
    area = average - sum(Q(1, p*p) for p in ps_area) - tail
    tv = (width + sum(Q(1, p) for p in ps_area) + tail) / 2
    height = end_avg + sum(Q(1, p) for p in ps_end)
    end = end_width + len(ps_end)
    assert area > 0
    return area, tv, height, end


def geometry(n0, rho, order):
    rlo, rhi = Q(551, 1000), Q(552, 1000)
    stop = Q(125, 69)**2
    ratios = list(farey_points(order))
    covered = Q(1)
    count = total_tv = total_height = 0
    for (j, b), (h, k), (v, e) in zip(ratios, ratios[1:], ratios[2:]):
        assert h * b - j * k == v * k - h * e == 1
        assert 0 < h <= 4*k and 1 <= k <= order
        left = max(Q(1), Q(j + h, b + k))
        right = min(stop, Q(v + h, e + k))
        if right <= left:
            continue
        assert covered == left
        covered = right
        count += 1
        a0, a1 = root_interval(1 / right, SCALE)
        _, b1 = root_interval(1 / left, SCALE)
        _, ia = root_interval(right, SCALE)
        _, ib = root_interval(left, SCALE)
        sh, _ = root_interval(Q(h*k), SCALE)
        height = rhi/rho * (h*(a1 + b1) + k*(ia + ib) - 4*sh)
        height += k * ia / (rlo*n0)
        total_height += rounded_up(height, SCALE)
        _, curved = root_interval(1 / (rho * n0 * h * k), SCALE)
        tv = min(2 * rhi * (b1 - a0) / (rho * k), 4 * curved)
        total_tv += rounded_up(tv, SCALE)
    assert covered == stop
    return count, Q(total_height, SCALE), Q(total_tv, SCALE)


def uniform_parameters():
    n0 = 2_000_000
    m0 = n0 - 1
    # 3.14 < pi < 22/7, and (8/3)^15 > 2,000,000 while e > 8/3.
    assert Q(8, 3)**15 > n0
    normalized_error = Q(17, m0) + Q(1, m0*m0)
    tl, tu = Q(30365, 100000), Q(30430, 100000)
    assert tl < 3 / Q(22, 7)**2 - normalized_error
    assert 3 / Q(157, 50)**2 + normalized_error < tu
    assert tl * Q(m0, n0)**2 > Q(551, 1000)**2
    assert tu < Q(552, 1000)**2
    assert tu * (1 + n0 / (tl * m0*m0))**2 < Q(69, 125)**2
    assert tl * Q(m0, n0)**2 > Q(607, 2000)
    assert 4*Q(552, 1000) + 1 < 4
    assert prod(PRIMES[:11]) > 10**10
    return prod(1 - Q(1, p) for p in PRIMES[:10])


@cache
def summatory_phi(n):
    value = n * (n + 1) // 2
    first = 2
    while first <= n:
        quotient = n // first
        last = n // quotient
        value -= (last - first + 1) * summatory_phi(quotient)
        first = last + 1
    return value


def boundary_examples():
    # Spot checks of the *original* integer strip, including both product ends.
    for n in (2_000_000, 2_000_003, 128_000_000):
        m = n - 1
        t = summatory_phi(m)
        h = summatory_phi(n) - t
        assert (t + h)**2 * 125**2 < 69**2 * t * m**2
        if n > 2_000_003:
            print('strip geometry:', n, t, h)
            continue
        band = 0
        for u in range((t + m - 1) // m, m + 1):
            lower = (t + u - 1) // u
            upper = min(m, (t + h - 1) // u)
            for v in range(lower, upper + 1):
                band += gcd(u, v) == 1
        children = sum(gcd(n, j) == 1 for j in range(1, (t + h - 1)//n + 1))
        delta = band + 2*children - h
        print('integer strip:', n, t, h, band, children, delta)


def projected_endpoint_band(log_lower):
    n0, upper = 64_000_000, 128_000_000
    order, pe, pa = 42, 103, 550
    assert prod(PRIMES[:9]) == 223_092_870 > upper
    rho = prod(1 - Q(1, p) for p in PRIMES[:8])
    assert rho == Q(55296, 323323)
    weight, tv_cost, height_cost, one_end = coefficients(4*order*upper, pe, pa)
    charts, height, tv = geometry(n0, rho, order)
    correction = 2**8 / (rho * n0)
    margin = weight * log_lower - tv_cost * tv - height_cost * height
    margin -= 2 * one_end * charts / (rho*n0) + Q(393, 2000) + correction
    assert margin > Q(151, 1_000_000)
    print('two projections:', n0, upper, charts, margin * 10**9 // 1)


def verify():
    density_floor = uniform_parameters()
    x = Q(56, 69)
    # Even truncation of log(1+x), distinct from the atanh series in the source.
    log_lower = sum((-1)**(j+1) * x**j / j for j in range(1, 121))
    last = 2_000_000
    for lo, hi, permille, k, pe, pa in BANDS:
        assert lo == last
        last = hi
        rho = Q(permille, 1000)
        if lo >= 128_000_000:
            assert density_floor >= rho
        weight, tv_cost, height_cost, one_end = coefficients(4*k*hi, pe, pa)
        charts, height, tv = geometry(lo, rho, k)
        correction = Q(2**factor_limit(hi, 1), 1) / (rho * lo)
        margin = weight * log_lower - tv_cost * tv - height_cost * height
        margin -= 3 * one_end * charts / (rho*lo) + Q(393, 2000) + correction
        assert margin > Q(6, 10000)
        print(lo, hi, permille, charts, str(margin * 10**8 // 1), sep='\t')
    assert last == 10**10
    print('density floor:', density_floor)
    projected_endpoint_band(log_lower)


if __name__ == '__main__':
    verify()
    boundary_examples()
