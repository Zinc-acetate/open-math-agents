"""Check the transition archive against independent counts of whole Farey orders."""

import argparse
import hashlib
import json
import struct
from pathlib import Path


def arithmetic_tables(limit):
    # Linear sieve; independent of the prime-multiple loops in the C# checker.
    phi = [0] * (limit + 1)
    mu = bytearray(limit + 1)  # encode -1 as 2
    primes = []
    phi[1] = mu[1] = 1
    for m in range(2,limit+1):
        if phi[m] == 0:
            phi[m],mu[m] = m-1,2
            primes.append(m)
        for p in primes:
            mp = m*p
            if mp > limit:
                break
            if m % p == 0:
                phi[mp] = p*phi[m]
                break
            phi[mp] = (p-1)*phi[m]
            mu[mp] = 3-mu[m] if mu[m] else 0
    return phi,mu


def count_rectangle(m,threshold):
    # For reduced common divisor d, i ranges to m=floor(n/d). The partner j
    # satisfies j>m-i and ij<=threshold. Group maximal constant quotients.
    result = 0
    i = 1
    while i <= m:
        q = min(m,threshold//i)
        if q == m:
            end = min(m,threshold//m)
        elif q:
            end = min(m,threshold//q)
        else:
            break
        start = max(i,m-q+1)
        if start <= end:
            result += (end-start+1) * (2*(q-m)+start+end)//2
        i = end+1
    return result


def direct_count(n,phi,mu):
    threshold = sum(phi[1:n+1])-1
    result = 0
    for d in range(1,n+1):
        if mu[d]:
            num = count_rectangle(n//d,threshold//(d*d))
            result += num if mu[d] == 1 else -num
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('report',type=Path)
    parser.add_argument('orders',nargs='+',type=int)
    args = parser.parse_args()
    report = json.loads(args.report.read_bytes())
    raw = args.report.with_suffix('.int32le').read_bytes()
    limit = report['limit']
    assert len(raw) == 4*(limit-1)
    assert hashlib.sha256(raw).hexdigest() == report['deltaInt32LE_SHA256']
    assert all(2 <= n <= limit for n in args.orders)
    samples = {}
    equal = [0]
    current = 0
    requested = set(args.orders)
    for n,(delta,) in enumerate(struct.iter_unpack('<i',raw),2):
        assert delta >= 0,n
        if delta == 0:
            equal.append(n-1)
        current += delta
        if n in requested:
            samples[n] = current
    assert current == report['aAtLimit'] and equal == report['equalTransitionsFrom']
    phi,mu = arithmetic_tables(max(samples))
    for n,want in samples.items():
        result = direct_count(n,phi,mu)
        assert result == want,(n,result,want)
        print(f'a({n}) = {result}',flush=True)
    print('Every archived increment was nonnegative; all requested whole-order counts agreed.')


if __name__ == '__main__':
    main()
