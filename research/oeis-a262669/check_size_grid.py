"""Rational bounds for the primitive-box argument at every order >= 500000."""

from fractions import Fraction


def coefficient_bounds(limit, scale):
    # Sum_{d|k} mu(d) = [k=1] determines each mu(k) from smaller d.
    coefficients = [0] * (limit + 1)
    coefficients[1] = 1
    for d in range(1, limit + 1):
        for multiple in range(2*d, limit + 1, d):
            coefficients[multiple] -= coefficients[d]
    assert all(abs(v) <= 1 for v in coefficients)
    floor_sum = sum(scale*coefficients[d] // (d*d) for d in range(1, limit+1))
    return Fraction(floor_sum,scale), Fraction(floor_sum+limit,scale)


def main():
    n0 = 500_000
    cutoff = 16_384
    grid = 65_536
    density_lo, density_hi = coefficient_bounds(cutoff,10**12)
    # The intervals [2^i,2^(i+1)) each contribute at most 1.
    harmonic_bound = cutoff.bit_length()
    square_error = Fraction(1,cutoff) + Fraction(2*harmonic_bound,n0)
    square_lo, square_hi = density_lo-square_error, density_hi+square_error
    y = Fraction(3041,10_000)
    assert (square_hi+Fraction(1,n0*n0))/2 < y
    area_numerator = sum(min(grid, y.numerator*grid*grid//(y.denominator*i))
                         for i in range(1,grid+1))
    raster = Fraction(area_numerator,grid*grid)
    hyperbola_error = square_error+Fraction(4,grid)
    hyperbola_hi = density_hi*raster+hyperbola_error
    slack = 2*square_lo-3*hyperbola_hi-Fraction(1,n0*n0)
    assert slack > Fraction(2,10_000)
    assert square_lo/2 > Fraction(30365,100000)
    assert (square_hi+Fraction(1,n0*n0))/2 < Fraction(30430,100000)
    # Verify the fixed decimal comparisons by rational inequalities throughout.
    print('Mobius coefficient between',density_lo,'and',density_hi)
    print('Grid point count',area_numerator,'of',grid*grid)
    print('Normalized primitive square between',square_lo,'and',square_hi)
    print('Upper bound on normalized weak hyperbola',hyperbola_hi)
    print('Lower bound on (4*T-3-3*S)/n^2',slack)


if __name__ == '__main__':
    main()
