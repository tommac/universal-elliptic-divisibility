#!/usr/bin/env python3
"""Integer checks for the signed expansions. Standard library, Python 3.9+.

The input is the arithmetic depth rule, not an enumeration of curves.
The tests concern finite identities, not asymptotic or analytic estimates.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt, lcm, prod

LIMIT = 1_000_000


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


def primes(x):
    return [n for n in range(2, x+1) if all(n % i for i in range(2, isqrt(n)+1))]


def H(p):
    b = isqrt(4*p)
    return lcm(*range(p+1-b, p+2+b))


def power(n, p):
    out = 1
    while n % p == 0:
        n //= p
        out *= p
    return out


def local(p, q):
    return 2 if p == 2 and q == 4 else q


def subsets(pool):
    for j in range(len(pool)+1):
        yield from combinations(pool, j)


def terms(p, L):
    """(modulus multiplier, signed 1-prime measure) for each excess."""
    b = power(L, p)
    yield 1, [(local(p, b), 1)]
    m = p
    while L*m <= LIMIT:
        yield m, [(local(p, b*m), 1), (local(p, b*m//p), -1)]
        m *= p


def signed_replay():
    Hs = {p: H(p) for p in primes(isqrt(LIMIT)) if H(p) <= LIMIT}
    # H_p contains p and p+1. Only these primes can be active up to LIMIT.
    expected = {n: prod(local(p, power(n, p)) for p, d in Hs.items() if n % d == 0)
                for n in range(60, LIMIT+1, 60)}
    coeff = defaultdict(Counter)
    for B in subsets(tuple(Hs)):
        L = lcm(*(Hs[p] for p in B))
        for R in subsets(B):
            parity = (-1)**(len(B)-len(R))
            for choice in product(*(terms(p, L) for p in R)):
                d = L*prod(a for a, _ in choice)
                if d > LIMIT:
                    continue
                for atom in product(*(v for _, v in choice)):
                    coeff[d][prod(q for q, _ in atom)] += parity*prod(s for _, s in atom)
    nonzero = {d: {k: c for k, c in v.items() if c} for d, v in coeff.items() if any(v.values())}
    require(nonzero.pop(1) == {1: 1}, "constant coefficient")
    observed = defaultdict(Counter)
    for d, weights in nonzero.items():
        require(d % 60 == 0 and sum(weights.values()) == 0, "zero mass", d)
        for n in range(d, LIMIT+1, d):
            observed[n].update(weights)
    require(observed.keys() == expected.keys(), "support")
    for n, v in observed.items():
        v[1] += 1
        require({k: c for k, c in v.items() if c} == {expected[n]: 1}, "inversion", n)
    mass = 1 + sum(sum(abs(c) for c in v.values()) for v in nonzero.values())
    print("Signed inversion through", LIMIT, "nonzero moduli", 1+len(nonzero), "norm sum", mass)


def parity_replay():
    # Check both the test value and the coefficients of the finite Euler product.
    for y in [5, 7, 11, 17, 31, 67]:
        small = primes(y)
        A = [p for p in small if p*p > 4*y]
        L = lcm(*(H(p) for p in small))
        require(all(power(L, p) == p for p in A), "baseline", y)
        R = 10000
        assembled = [0]*(R+1)

        def extend(i, d, c):
            if i == len(A):
                for m in range(d, R+1, d):
                    assembled[m] += c
                return
            p = A[i]
            extend(i+1, d, c)
            d *= p
            c *= 2
            while d <= R:
                c = -c
                extend(i+1, d, c)
                d *= p

        extend(0, 1, (-1)**len(A))
        for m in range(1, R+1):
            n = L*m
            sign = 1
            for p in A:
                q = power(n, p)
                while q > 1:
                    sign = -sign
                    q //= p
            require(sign == assembled[m], "Dirichlet coefficient", y, m)
        print("y", y, "selected primes", len(A), "multipliers", R, "signed sum", sum(assembled))


if __name__ == "__main__":
    signed_replay()
    parity_replay()
    print("PASS. Finite arithmetic identities only.")

