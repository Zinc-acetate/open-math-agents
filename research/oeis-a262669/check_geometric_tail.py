"""Large-order extension of the elementary slicing proof, without Fourier bounds."""

from fractions import Fraction as F
from math import prod
from check_middle_intervals import certificate, PRIMES


def main():
    row = (10**12,10**45,110,160,210,127,1500)
    assert prod(PRIMES[:30])>10**45 and prod(1-F(1,p) for p in PRIMES[:29])>F(11,100)
    delta = certificate(row)
    assert delta>F(12,1000)
    print('Fixed charts, 10^12..10^45: surplus/(2 phi) >', F(12,1000))
    assert F(188*181**2,10**9)<F(1,100)
    z = F(125-69,125+69)
    log_low = 2*sum(z**(2*j+1)/(2*j+1) for j in range(10))
    assert (1-F(454,1000))*log_low-F(1,5)-F(1,100)>F(11,100)
    print('Growing charts above 10^45: surplus/(2 phi) >',F(11,100))


if __name__=='__main__':
    main()
