"""Independently certify the Farey strip bounds using Farey successors and rational arithmetic."""

from fractions import Fraction
from math import isqrt


def farey_points(order):
    """Reduced fractions in [0, 4] with denominator at most order, in order."""
    a, b, c, d = 0, 1, 1, order
    yield a, b
    while c <= 4 * d:
        yield c, d
        quotient = (order + b) // d
        a, b, c, d = c, d, quotient * c - a, quotient * d - b


def root_interval(value, scale):
    lower = isqrt(value.numerator * scale**2 // value.denominator)
    assert lower**2 * value.denominator <= value.numerator * scale**2
    assert (lower + 1) ** 2 * value.denominator > value.numerator * scale**2
    return Fraction(lower, scale), Fraction(lower + 1, scale)


def rounded_up(value, scale):
    return (value.numerator * scale + value.denominator - 1) // value.denominator


def check(scale):
    order = 128
    n_lower = 10**10
    rho = Fraction(3, 20)
    r_lower = Fraction(137, 250)
    r_upper = Fraction(553, 1000)
    last_slope = Fraction(250, 139) ** 2
    points = list(farey_points(order))
    covered = Fraction(1)
    count = 0
    oscillation_units = edge_units = variation_units = 0

    for (a, b), (h, k), (c, d) in zip(points, points[1:], points[2:]):
        assert h * b - k * a == c * k - d * h == 1
        assert b + k > order and k + d > order
        left = max(Fraction(1), Fraction(a + h, b + k))
        right = min(last_slope, Fraction(c + h, d + k))
        if left >= right:
            continue
        assert left == covered
        covered = right
        count += 1

        # x lies between 1/sqrt(right) and 1/sqrt(left).
        x_lo, x_lo_upper = root_interval(1 / right, scale)
        _, x_hi_upper = root_interval(1 / left, scale)
        _, inv_lo_upper = root_interval(right, scale)
        _, inv_hi_upper = root_interval(left, scale)
        root_hk_lower, _ = root_interval(Fraction(h * k), scale)
        oscillation = h * (x_lo_upper + x_hi_upper)
        oscillation += k * (inv_lo_upper + inv_hi_upper) - 4 * root_hk_lower
        oscillation_units += rounded_up(oscillation, scale)
        edge_units += rounded_up(k * inv_lo_upper, scale)

        width_bound = 2 * r_upper * (x_hi_upper - x_lo) / (rho * k)
        _, curved_bound = root_interval(1 / (rho * n_lower * h * k), scale)
        variation_units += rounded_up(min(width_bound, 4 * curved_bound), scale)

    assert covered == last_slope and count == 11226
    components = r_upper * Fraction(oscillation_units, scale) / rho
    components += Fraction(edge_units, scale) / (r_lower * n_lower)
    components += 4 * count / (rho * n_lower)
    variation = Fraction(variation_units, scale)
    loss = 14 * components + 3 * variation

    # Alternating expansion of log(1+z); an even partial sum is a lower bound.
    z = Fraction(111, 139)
    log_lower = sum((-1) ** (j + 1) * z**j / j for j in range(1, 97))
    margin = Fraction(273, 500) * log_lower - loss - Fraction(1, 5) - Fraction(2, 15000)
    assert margin > 0
    return components, variation, loss, margin


if __name__ == "__main__":
    for precision in (10**12, 10**16):
        results = check(precision)
        if precision == 10**16:
            assert results[-1] > Fraction(248, 100000)
        print(f"precision 1/{precision}")
        for label, value in zip(("components", "variation", "loss", "margin"), results):
            print(f"  {label} {float(value):.12f}")
