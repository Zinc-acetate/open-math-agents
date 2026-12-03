"""Exact slicing certificates conditional on the *individual* density phi(n)/n.

Orders that do not meet a row's density threshold require a separate check.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod


SCALE = 10**15
PRIMES = [p for p in range(2,10000) if all(p % d for d in range(2,isqrt(p)+1))]
# lower order, upper order, density (per thousand), maximum denominator,
# elementary wheel, prime-count cutoff for component ends, cutoff for main weight
BANDS = [
    (2_000_000,4_000_000,494,12,210,109,700),
    (4_000_000,8_000_000,406,16,210,151,300),
    (8_000_000,16_000_000,333,20,210,151,300),
    (16_000_000,32_000_000,276,24,210,151,700),
    (32_000_000,64_000_000,224,28,210,79,700),
    (64_000_000,128_000_000,180,40,210,109,700),
    (128_000_000,256_000_000,147,48,210,151,700),
    (256_000_000,512_000_000,117,64,210,151,700),
    (512_000_000,1_024_000_000,99,80,210,151,700),
    (1_024_000_000,10_000_000_000,83,96,210,109,700),
]


def sqrt_bounds(q):
    q = F(q)
    lo = isqrt(q.numerator*SCALE**2//q.denominator)
    return F(lo,SCALE),F(lo+1,SCALE)


def ceil_units(q):
    return -((-q.numerator*SCALE)//q.denominator)


@lru_cache(None)
def periodic_discrepancy(values):
    mean = sum(values,F(0))/len(values)
    before = F(0)
    low = high = F(0)
    for i,v in enumerate(values,1):
        low = min(low,before-i*mean)
        before += v
        high = max(high,before-i*mean)
    return mean,high-low


def big_factors(limit,cutoff):
    count,product = 0,1
    for p in PRIMES:
        if p <= cutoff:
            continue
        product *= p
        if product > limit:
            return count
        count += 1
    raise ValueError('prime list too short')


def weights(wheel,P,Y,limit):
    core = [p for p in PRIMES if wheel%p==0]
    assert prod(core)==wheel and max(core)<=P<=Y
    # w(l) is the coprime proportion on the row, for the small-prime sieve.
    vals = tuple(prod((1-F(1,p) for p in core if j%p==0),start=F(1))
                 for j in range(1,wheel+1))
    mean,osc = periodic_discrepancy(vals)
    medium = [p for p in PRIMES if max(core)<p<=Y]
    eps = F(big_factors(limit,Y),Y)
    area_weight = mean - sum(F(1,p*p) for p in medium) - eps
    tv_weight = (osc + sum(F(1,p) for p in medium) + eps)/2

    # Cost of an interval endpoint: wheel discrepancy plus the maximum number
    # of primes >P that can divide a row already divisible by d.
    cost = {}
    for d in range(1,wheel+1):
        if wheel%d==0:
            _,err = periodic_discrepancy(tuple(int(gcd(j,d)==1) for j in range(1,d+1)))
            cost[d] = err + big_factors(limit//d,P)
    cm,cd = periodic_discrepancy(tuple(cost[gcd(j,wheel)] for j in range(1,wheel+1)))
    mids = [p for p in PRIMES if max(core)<p<=P]
    return (area_weight,tv_weight,cm+sum(F(1,p) for p in mids),3*(cd+len(mids)))


def geometry(low_n,rho,kmax):
    centers = sorted((F(h,k),h,k) for k in range(1,kmax+1)
                     for h in range(4*k+1) if gcd(h,k)==1)
    first, last = F(1),F(125,69)**2
    covered = first
    osc = edge = tv = number = 0
    for j in range(1,len(centers)-1):
        _,h,k = centers[j]
        _,hl,kl = centers[j-1]
        _,hr,kr = centers[j+1]
        left = max(first,F(hl+h,kl+k))
        right = min(last,F(hr+h,kr+k))
        if left >= right:
            continue
        assert left==covered
        covered = right
        al,au = sqrt_bounds(1/right)
        bl,bu = sqrt_bounds(1/left)
        root,_ = sqrt_bounds(h*k)
        osc += ceil_units(h*(au+bu)+k/al+k/bl-4*root)
        edge += ceil_units(k/al)
        root,_ = sqrt_bounds(rho*low_n*h*k)
        tv += ceil_units(min(2*F(552,1000)*(bu-al)/(rho*k),4/root))
        number += 1
    assert covered==last
    variation = F(552,1000)*F(osc,SCALE)/rho + F(edge,SCALE)/(F(551,1000)*low_n)
    return variation,F(number,1)/(rho*low_n),F(tv,SCALE)


def certificate(row):
    lo,hi,density,k,w,p,y = row
    rho = F(density,1000)
    alpha,tv_cost,height_cost,end_cost = weights(w,p,y,4*k*hi)
    height,number,tv = geometry(lo,rho,k)
    z = F(125-69,125+69)
    log_lower = 2*sum(z**(2*i+1)/(2*i+1) for i in range(10))
    children_error = F(2**big_factors(hi,1),1)/(rho*lo)
    return alpha*log_lower - tv_cost*tv - height_cost*height - end_cost*number - F(393,2000) - children_error


if __name__=='__main__':
    last = 2_000_000
    for row in BANDS:
        assert row[0]==last
        last = row[1]
        margin = certificate(row)
        assert margin>0,(row,float(margin))
        print(f'{row[0]}..{row[1]}: phi(n)/n >= {row[2]}/1000, lower margin > {int(margin*10**8)}/100000000')
    assert last==10**10
    # All rows above 128 million are unconditional since n<=10^10 here.
    assert prod(PRIMES[:11])>10**10 and prod(1-F(1,p) for p in PRIMES[:10])>F(1575,10000)
