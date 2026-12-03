"""Rational geometric bounds on the primitive points of a thin hyperbolic strip."""

from fractions import Fraction as F
from math import gcd, isqrt, prod


SCALE = 10**15


def sqrt_bounds(x):
    v = isqrt(x.numerator * SCALE**2 // x.denominator)
    return F(v,SCALE), F(v+1,SCALE)


def up_units(x):
    return -((-x.numerator * SCALE)//x.denominator)


def charts(kmax):
    points = sorted((F(h,k),h,k) for k in range(1,kmax+1)
                    for h in range(4*k+1) if gcd(h,k)==1)
    first, last = F(1), F(250,139)**2
    covered = first
    for j in range(1,len(points)-1):
        _,h,k = points[j]
        _,lh,lk = points[j-1]
        _,rh,rk = points[j+1]
        low = max(first,F(lh+h,lk+k))
        high = min(last,F(rh+h,rk+k))
        if low >= high:
            continue
        assert low==covered and h>0
        covered = high
        yield h,k,low,high
    assert covered==last


def bound(order_lower=10**10,kmax=128):
    rho = F(15,100)
    rmax = F(553,1000)
    rmin = F(548,1000)
    osc_sum = edge_sum = tv_sum = count = 0
    for h,k,low,high in charts(kmax):
        # x = u/sqrt(T), from 1/sqrt(high) to 1/sqrt(low).
        al,au = sqrt_bounds(1/high)
        bl,bu = sqrt_bounds(1/low)
        # Minimum of h*x+k/x on positive x. Using its global minimum
        # is conservative even on the partially clipped end charts.
        root_hk,_ = sqrt_bounds(F(h*k))
        osc_sum += up_units(h*(au+bu)+k/al+k/bl-4*root_hk)
        edge_sum += up_units(k/al)
        root_hhk,_ = sqrt_bounds(rho*order_lower*h*k)
        tv_sum += up_units(min(2*rmax*(bu-al)/(rho*k),4/root_hhk))
        count += 1
    osc,edge,tv = F(osc_sum,SCALE),F(edge_sum,SCALE),F(tv_sum,SCALE)
    components = (rmax/rho)*osc + edge/(rmin*order_lower) + 4*count/(rho*order_lower)
    loss = 14*components + 3*tv
    return count,components,tv,loss


def main():
    count,comp,tv,loss = bound()
    # Direct upper bounds on the prime reciprocal sums used in the paper.
    primes = [p for p in range(2,1001) if all(p%d for d in range(2,isqrt(p)+1))]
    assert F(1,1000) + sum(F(1,p*p) for p in primes) < F(454,1000)
    assert prod(primes[:14]) > 10**15 and prod(primes[:12]) > 10**12
    assert prod(F(p,p-1) for p in primes[:11]) < F(20,3)
    pi_limit = 10**15
    # log(1+15 log 10)<3.6; the two lower Taylor polynomials suffice.
    from math import factorial
    assert sum(F(231,100)**j/factorial(j) for j in range(16))>10
    assert sum(F(36,10)**j/factorial(j) for j in range(18))>1+15*F(231,100)
    assert F(36,10)+1+F(1,3)+F(3,pi_limit)<5
    z = F(250-139,250+139)
    log_area_lb = 2*sum(z**(2*j+1)/(2*j+1) for j in range(10))
    margin = (1-F(454,1000))*log_area_lb - loss - F(1,5) - F(2,15000)
    for label,val in [('components/H',comp),('total variation/H',tv),('sieve loss/H',loss),('surplus/H',margin)]:
        print(label,val,'~',float(val))
    print('charts',count)
    assert margin>0


if __name__=='__main__':
    main()
