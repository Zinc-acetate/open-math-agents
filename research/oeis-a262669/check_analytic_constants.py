"""Exact checks for the prime sums and numerical bounds in the Farey strip estimate."""

from fractions import Fraction as F
from math import isqrt, prod


def cube_root(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        smaller = (2 * x + n // (x * x)) // 3
        if smaller >= x:
            return x
        x = smaller


def prime_flags(limit):
    table = bytearray(b'\x01') * (limit + 1)
    table[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p::p] = b'\x00' * (1 + (limit-p*p)//p)
    return table


def main():
    D, E, scale = 100_000, 25_000_000, 10**9
    sieve = prime_flags(E)
    small = [p for p in range(2,D+1) if sieve[p]]
    block_sum = sum(cube_root(scale**3 // (d*d)) + 1 for d in (1,6,10,15,30))
    block_sum += sum(cube_root(scale**3 // (p*p)) + 1 for p in small)
    sigma = F(block_sum, scale)
    sqrt_sum = F(sum(isqrt(scale**2 // p) + 1 for p in range(2,E+1) if sieve[p]),scale)
    assert sigma < F(39,2) and sqrt_sum < F(15,100)*5000
    print('wheel and small prime weight <', sigma)
    print('sum of p^(-1/2) through 25,000,000 <',sqrt_sum)

    reciprocal_squares = sum((F(1,p*p) for p in small if 5 < p <= 1000),F(1,1000))
    assert reciprocal_squares < F(53,1000)
    z = F(69,131)
    assert 2*sum(z**(2*j+1)/(2*j+1) for j in range(9)) > F(117,100)
    assert 9**4 * F(31,100) < 7**4
    ps = [2,3,5,7,11,13]
    tau4 = prod(max(F((e+1)**4,p**e) for e in range(17)) for p in ps)
    assert tau4 < 9**4 and 18**4 < 2*17**4

    # In every interval of length L beyond 7 there are at most (8/35)L+16 primes.
    delta = F(8,35)
    assert delta == prod(1-F(1,p) for p in (2,3,5,7))
    assert 47**3 > D and F(8,1000)**3 * D**2 > 16**3
    assert F(39,2)+F(8,1000) < 20
    assert 3*delta*47 < 33
    # .151 + (16/35)(t^3-1) <= .2 t^5, t>=1; unique interior minimum at sqrt(48/35).
    assert F(15,100)+F(16,E) < F(151,1000)
    assert F(48,35)**3 < F(161,100)**2
    assert F(16,35)-F(151,1000) > F(32,175)*F(161,100)
    assert F(16,105)+F(16,D) < F(153,1000)
    assert (7*F(153,1000))**2 * 10**12 < F(34,1000)**2 * D**3
    assert (F(16,25)-F(53,1000))*F(117,100) - F(2,5)-F(34,1000) > F(1,4)

    # Worst-case density at primorials, for the two ranges of n in the proof.
    initial = [p for p in small if p <= 113]
    assert prod(initial[:14])>10**15 and prod(F(p,p-1) for p in initial[:13])<7
    assert prod(initial[:30])>10**45 and prod(F(p,p-1) for p in initial[:29])<9
    assert F(24,1000)+F(7,1000)+F(16,10000)+F(4,10**6) < F(1,28)
    assert F(100,26)**5 < 1000 and F(100,22)**9 < 1000**2
    assert F(396,10000)*F(22,100)+F(18,1000)*F(26,100)+F(4,10**6)<F(1,36)
    # For n>=10^45, 1+log_2 n <= 1+4 log_10 n and the ratios decrease.
    assert F(6,100)*F(1,10**6)*181 < F(1,4) and F(1,10**6)**5 > F(1,10**33)

    # Detailed charge for a scaled strip, bounding absolute error as a multiple of M^(2/3).
    pi_lower = F(314,100)
    assert 16 < F(122,100)**2 * F(7,2) * pi_lower
    assert F(2,1)/pi_lower + F(2,3)*F(104,100) < F(134,100)
    assert F(104,100)**2 > F(17,16)
    assert F(3,1)/pi_lower + F(1,2) < F(3,2)
    assert 1/pi_lower + F(1,2) < F(82,100)
    assert F(244,100)**2 < 6
    strip = (3+4*F(31,10)*F(134,100)/F(244,100)
             +4*F(245,100)*F(3,2)/10
             +4*(F(5,2)*F(82,100)+3)/(6*100) + F(151,10000))
    assert strip < 12
    print('strip error coefficient <',strip,'< 12')
    print('All numerical inequalities passed using integers and rational numbers.')


if __name__ == '__main__':
    main()
