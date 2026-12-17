#!/usr/bin/env python3
"""Finite checks of n/G(n) for G(n)>1, using Python 3.9+ standard libraries.

Run python3 QuotientChecks.py for a standalone replay. To compare against
the separate closure algorithm too, pass --compare path/to/UniversalChecks.py.
Only pass a trusted local file, since run_path executes its top-level code.

The finite enumeration assumes the local formula for G. The checks do not
establish the local formula, the infinite classification or Andrica's conjecture.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from runpy import run_path

N_MAX = 10**6
K_MAX = 1000
DENSITY_MAX = 53


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


@lru_cache(None)
def primes_through(bound):
    return tuple(n for n in range(2, bound + 1)
                 if all(n % d for d in range(2, isqrt(n) + 1)))


def upper(p):
    return p + 1 + isqrt(4 * p)


def interval(p):
    return range(p + 1 - isqrt(4 * p), upper(p) + 1)


@lru_cache(None)
def hasse_lcm(p):
    return lcm(*interval(p))


def enumerate_witnesses():
    """Sieve all n <= N_MAX directly without using the proposed classes."""
    values = {}
    # Both p and p+1 belong to I_p, so larger primes cannot contribute.
    for p in primes_through(isqrt(N_MAX)):
        for n in range(hasse_lcm(p), N_MAX + 1, hasse_lcm(p)):
            power = p
            while n % (power * p) == 0:
                power *= p
            if p == 2 and power == 4:
                power = 2
            values[n] = values.get(n, 1) * power

    first = {}
    for n in sorted(values):
        g = values[n]
        check(g > 1 and n % g == 0, "local formula", n, g)
        k = n // g
        first.setdefault(k, n)
        check(n % first[k] == 0, "least witness does not divide witness", k, n)
    check(set(values) == set(range(60, N_MAX + 1, 60)), "support of G>1")
    print(f"Enumerated {len(values)} witnesses and {len(first)} distinct quotients"
          f" through n = {N_MAX}.")
    return first


@dataclass(frozen=True)
class QuotientClass:
    p: int
    e: int
    A: int
    D: int
    P: int
    forbidden: tuple

    @property
    def scale(self):
        return self.e * self.D

    def accepts(self, a):
        return gcd(a, self.P) == 1 and all(a % h for h in self.forbidden)

    def density(self):
        allowed = sum(Fraction((-1)**j, lcm(*subset))
                      for j in range(len(self.forbidden) + 1)
                      for subset in combinations(self.forbidden, j))
        return allowed * prod(Fraction(r - 1, r)
                              for r in primes_through(self.p)) / self.scale


def quotient_classes():
    """Generate every class needed by the three finite ranges.

    For p>K_MAX even the next prime exceeds K_MAX, and A>N_MAX.
    A stopping gap there would have only k=1 below that quotient cutoff.
    """
    primes = primes_through(upper(K_MAX))
    for p in primes_through(K_MAX):
        y = upper(p)
        D = prod(r for r in primes if p < r <= y)
        P = prod(r for r in primes if r <= p)
        for e in ((1, 2) if p in (2, 3) else (1,)):
            A = lcm(8 if e == 1 else 1, *range(1, y + 1))
            if p > DENSITY_MAX and A > N_MAX and e * D > K_MAX:
                continue
            B = 2 * (A & -A)  # First power of two missing from A.
            exclusions = set()
            for r in primes_through(B * B // 16 - 1):
                if r > p:
                    h = hasse_lcm(r) // gcd(hasse_lcm(r), A)
                    if gcd(h, P) == 1:
                        exclusions.add(h)
            reduced = tuple(h for h in sorted(exclusions)
                            if all(h == t or h % t for t in exclusions))
            yield QuotientClass(p, e, A, D, P, reduced)
        if D == 1:
            break


def class_predictions(rows):
    first = {}
    for row in rows:
        max_a = max(N_MAX // row.A, K_MAX // row.scale)
        for a in range(1, max_a + 1):
            if row.accepts(a):
                k = row.scale * a
                check(k not in first, "overlapping classes", row, k)
                first[k] = row.A * a
    return first


def prefix_witness(k):
    """Construct the forced prefix and test all Hasse orders individually."""
    if k % 4 == 0 or k == 2:
        return None
    primes = primes_through(upper(K_MAX))
    for p, q in zip(primes, primes[1:]):
        if k % q == 0 or q > upper(p):
            break
    else:
        raise AssertionError(("missing stopping prime", k))
    m = lcm(k, 8 if k % 2 else 1, *range(1, upper(p) + 1))
    # All factors of m come from k, 8 or J_{u(p)}. Strip contributing
    # prime powers to evaluate m/G(m) without consulting the class tests.
    remaining = m
    for r in primes:
        if m % r == 0 and all(m % order == 0 for order in interval(r)):
            while remaining % r == 0:
                remaining //= r
            if r == 2 and m % 8 == 4:
                remaining *= 2
    return m if remaining == k and m > k else None


def check_witnesses(rows, compare=None):
    observed = enumerate_witnesses()
    predicted = class_predictions(rows)
    bounded = {k: m for k, m in predicted.items() if m <= N_MAX}
    for k in sorted(observed.keys() | bounded.keys()):
        check(observed.get(k) == bounded.get(k), "bounded witness", k,
              observed.get(k), bounded.get(k))
    print("Every least witness in the enumeration agrees with the disjoint classes.")

    found = []
    for k in range(2, K_MAX + 1):
        m = prefix_witness(k)
        check(predicted.get(k) == m, "class vs prefix", k, predicted.get(k), m)
        if compare is not None:
            other = compare(k)
            check(other == m, "closure vs prefix", k, other, m)
        radical = prod(p for p in primes_through(K_MAX) if k % p == 0)
        base = predicted.get(radical)
        expected = base * (k // radical) if base and k % 4 else None
        check(m == expected, "radical test", k, radical, m, expected)
        if m is not None:
            found.append((k, m))
    check(predicted[15] == 120 and predicted[35] == 840, "dyadic correction")
    print(f"Classes, prefix tests and radical tests agree for 2 <= k <= {K_MAX}.")
    print(f"{len(found)} admit witnesses, including "
          f"{sum(m > N_MAX for k, m in found)} with least witness above {N_MAX}.")
    if compare is not None:
        print(f"UniversalChecks.least_with_quotient agrees on all {K_MAX - 1} inputs.")


def weighted_tail_bound(z):
    """Bound omitted sum of d_{p,e} eD/A for p>z>=3, without a gap assumption.

    Each term is at most 1/J_{u(p)}. Beyond t the j-th prime has
    J_{u(p)} >= P_t (t+1)^j, giving a geometric bound 1/(t P_t).
    """
    t = 2 * z
    primes = primes_through(t)
    return (sum(Fraction(1, lcm(*range(1, upper(p) + 1)))
                for p in primes if p > z) + Fraction(1, t * prod(primes)))


def check_densities(rows):
    expected = (Fraction(1, 35), Fraction(1, 70), Fraction(1, 105),
                Fraction(1, 210), Fraction(568, 15015), Fraction(8, 5005))
    initial = [row for row in rows if row.p <= 7]
    check(tuple(row.density() for row in initial) == expected, "initial densities")
    print("p e A D forbidden density")
    for row in initial:
        period = row.P * lcm(*row.forbidden)
        count = sum(row.accepts(a) for a in range(1, period + 1))
        density = Fraction(count, row.scale * period)
        check(density == row.density(), "direct period count", row, density)
        print(row.p, row.e, row.A, row.D, row.forbidden, density)
    check(sum(expected) == Fraction(290, 3003), "initial sum")
    check(sum(row.density() for row in initial if row.e == 2) == Fraction(2, 105),
          "even density")
    print(f"Initial density sum {sum(expected)}. Even quotient density 2/105.")
    for z in (43, DENSITY_MAX):
        weighted = sum(row.density() * row.scale / row.A for row in rows if row.p <= z)
        tail = weighted_tail_bound(z)
        # Certify a displayed decimal prefix by integer division at both endpoints.
        places = 32 if z == DENSITY_MAX else 24
        units = weighted * 10**places // 1
        check(units == (weighted + tail) * 10**places // 1, "decimal precision", z)
        print(f"Weighted partial sum through p = {z} is {weighted}.")
        print(f"Upper bound on omitted terms {tail} (about {float(tail):.3g}).")
        print(f"Certified first {places} decimal places by truncation: 0.{units:0{places}d}")


def main():
    parser = ArgumentParser(description="Check least witnesses and quotient densities.")
    parser.add_argument("--compare", metavar="PATH",
                        help="also replay least_with_quotient from a trusted UniversalChecks.py")
    args = parser.parse_args()
    compare = run_path(args.compare)["least_with_quotient"] if args.compare else None
    rows = tuple(quotient_classes())
    check_witnesses(rows, compare)
    check_densities(rows)
    print("PASS. All finite checks agree.")


if __name__ == "__main__":
    main()
