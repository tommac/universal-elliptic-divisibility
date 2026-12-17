#!/usr/bin/env python3
"""Private finite replay for the universal denominator gcd.

Python 3.9+ standard library only. Run from this directory with
    python3 UniversalChecks.py > UniversalChecks.log

The replay tests the proposed local formula and its arithmetic consequences.
It does not enumerate rational curves or prove the local or asymptotic theorems.
"""

from bisect import bisect_right
from fractions import Fraction
from math import comb, isqrt, lcm, prod

LIMIT = 10**6
J_MAX = 4096
GAP_COUNT = 512


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def prime_sieve(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [i for i in range(2, limit + 1) if flags[i]]


def orders(p):
    r = isqrt(4 * p)
    return range(p + 1 - r, p + 2 + r)


def upper(p):
    return p + 1 + isqrt(4 * p)


def cell(p):
    j = isqrt(p)
    return range(j * j, (j + 1) ** 2)


def full_power(n, p):
    a = 1
    while n % p == 0:
        a *= p
        n //= p
    return a


def local_factor(n, p):
    """Use only after H_p divides n."""
    pe = full_power(n, p)
    return 2 if p == 2 and pe == 4 else pe


def division_replay(primes):
    """First route: sieve the multiples of H_p; second route: test each order."""
    values = [1] * (LIMIT + 1)
    direct = [1] * (LIMIT + 1)
    occupied = {}
    hits = []
    for p in primes:
        # Both p and p+1 are possible orders. Their product divides H_p.
        if p * (p + 1) > LIMIT:
            break
        interval = orders(p)
        hp = lcm(*interval)
        if hp <= LIMIT:
            hits.append((p, hp, LIMIT // hp))
            square = isqrt(p)
            occupied.setdefault(square, lcm(*cell(p)))
            for n in range(hp, LIMIT + 1, hp):
                values[n] *= local_factor(n, p)
                check(n % occupied[square] == 0, "cell divisibility", n, p)

        # Independent enumeration of simultaneous order conditions. A covered
        # p contributes one copy, and one per higher p-power (except 4||n).
        for n in range(p, LIMIT + 1, p):
            if n % (p + 1) or not all(n % m == 0 for m in interval):
                continue
            direct[n] *= p
            if p == 2 and n % 8:
                check(n % 8 == 4, "unexpected depth", n)
                continue
            power = p * p
            while n % power == 0:
                direct[n] *= p
                power *= p

    print("H_p sieve through n =", LIMIT)
    print("p H_p multiples")
    for row in hits:
        print(*row)
    print("X sum_G count_G_gt_1 count_G2_ge_n count_G2_ge_X max_G first_max_n count_n_gt_1_G_eq_n count_2_exception")
    total = nontrivial = tail_n = exact = anomalies = 0
    largest = first = 1
    target = 10
    for n in range(1, LIMIT + 1):
        g = values[n]
        check(g == direct[n] and n % g == 0, "sieve mismatch", n, g, direct[n])
        check((g % 2 == 0 and g % 4 != 0) == (n % 120 == 60), "2-adic rule", n)
        total += g
        nontrivial += g > 1
        tail_n += g * g >= n
        exact += n > 1 and g == n
        anomalies += n % 120 == 60
        if g > largest:
            largest, first = g, n
        if n == target:
            tail_x = sum(v * v >= n for v in values[1 : n + 1])
            print(n, total, nontrivial, tail_n, tail_x, largest, first, exact, anomalies)
            target *= 10
    print("The count G^2 >= n includes n=1. The exception counts 60|n and v_2(n)=2.")
    print("All values agree with the separate order-divisibility enumeration.")
    print("n G(n) occupied_j L d=lcm(G,L)")
    for n in (60, 120, 180, 240, 420, 840, 2520, 5040, 27720, 360360, 720720):
        g = values[n]
        cells = sorted({isqrt(p) for p, _, _ in hits if g % p == 0})
        base = lcm(*(occupied[j] for j in cells))
        d = lcm(g, base)
        check(n % d == 0 and all(base % p == 0 for p, _, _ in hits if g % p == 0), n)
        print(n, g, ",".join(map(str, cells)), base, d)
    return values


def triple_valuation_replay():
    """Rational point calculations for the marked small-prime models.
    The models have a3=0. Values are computed on the displayed equations.
    """
    def add(P, Q, a1, a2, a4):
        x, y = P
        u, v = Q
        if P == Q:
            slope = (3 * x * x + 2 * a2 * x + a4 - a1 * y) / (2 * y + a1 * x)
        else:
            slope = (v - y) / (u - x)
        xr = slope * slope + a1 * slope - a2 - x - u
        yr = -(slope + a1) * xr - y + slope * x
        return xr, yr

    print("\nSmall-prime marked models")
    print("p a1 a2 a4 a6 #E(F_p) x(2P) y(2P) m x(mP) v_p(B_m)")
    for p, a1, a2, a4, a6, x, y, m, depth in (
        (2, 1, 0, 2, -3, 1, 0, 4, 1),
        (2, 1, 0, 4, -5, 1, 0, 4, 2),
        (3, 0, 1, -1, 1, 0, 1, 3, 1),
    ):
        def equation(x0, y0):
            return y0 * y0 + a1 * x0 * y0 - x0**3 - a2 * x0**2 - a4 * x0 - a6

        points = [(u, v) for u in range(p) for v in range(p) if equation(u, v) % p == 0]
        check(all((2 * v + a1 * u) % p or
                  (a1 * v - 3 * u * u - 2 * a2 * u - a4) % p for u, v in points),
              "singular model", p, a4)
        check(len(points) + 1 == m, p, "point count")
        P = (Fraction(x), Fraction(y))
        two = add(P, P, a1, a2, a4)
        end = add(two, two if m == 4 else P, a1, a2, a4)
        check(all(equation(*point) == 0 for point in (P, two, end)), "point off curve")
        check(two[0].denominator % p != 0, "premature reduction")
        denom = end[0].denominator
        check(isqrt(denom)**2 == denom and full_power(denom, p) == p ** (2 * depth),
              "marked depth", p, a4)
        print(p, a1, a2, a4, a6, len(points) + 1, *two, m, end[0], depth)


def prefix_replay(primes, direct_values):
    """Compare direct H_p divisibility to the first missing prime power of J_z."""
    initial = primes[:bisect_right(primes, J_MAX)]
    # A power of two > J_MAX and <= 2*J_MAX is enough for the final lookup.
    powers = set()
    for p in primes:
        if p > 2 * J_MAX:
            break
        t = p
        while t <= 2 * J_MAX:
            powers.add(t)
            t *= p
    powers = sorted(powers)
    hp = {p: lcm(*orders(p)) for p in initial}
    for p in initial:
        block = cell(p)
        check(orders(p).start <= block.start and block.stop <= orders(p).stop, "coverage", p)
        check(hp[p] % lcm(*block) == 0, "cell lcm", p)

    largest = [0] * (J_MAX + 1)
    all_good = [False] * (J_MAX + 1)
    jz = 1
    factors = {}
    first = set(initial)
    cases = 0
    print("\nPrefix lcms J_z")
    print("z first_missing_power J_z/G(J_z) lost_primes")
    for z in range(1, J_MAX + 1):
        jz = lcm(jz, z)
        if z in first:
            factors[z] = z
        elif z in powers:
            p = next(p for p in factors if z % p == 0)
            factors[p] = z
        check(prod(factors.values()) == jz, "factorization of J_z", z)
        largest[z] = max(factors, default=1)
        # For each prime of J_z the full power is maintained separately.
        # This side uses the actual H_p and never consults the missing threshold.
        missing = [p for p in factors if jz % hp[p]]
        deficit = prod(factors[p] for p in missing)
        if 2 in factors and 2 not in missing and factors[2] == 4:
            deficit *= 2
        check(jz % deficit == 0, "non-integral prefix quotient", z)
        all_good[z] = deficit == 1
        if jz <= LIMIT:
            check(direct_values[jz] == jz // deficit, "prefix/sieve mismatch", z)
        if z < 16:
            continue
        t = powers[bisect_right(powers, z)]
        predicted = [p for p in factors if t <= upper(p)]
        check(predicted == missing, "missed prime", z, t)
        check(all(factors[p] == p for p in missing), "lost higher power", z)
        check(prod(predicted) == deficit, "prefix deficit", z)
        cases += 1
        if z in (16, 17, 19, 25, 30, 50, 64, 100, 125, 256, 512, 1000):
            print(z, t, deficit, ",".join(map(str, missing)) or "-")
    print("Exact deficit formula verified for all", cases, "integers 16 <= z <=", J_MAX)
    print("Square cells contained in every tested Hasse interval for", len(initial), "primes.")

    tested = 0
    violations = 0
    last_pair = None
    for p, q in zip(primes[:GAP_COUNT], primes[1:GAP_COUNT + 1]):
        z = upper(p)
        check(z <= J_MAX, "increase J_MAX")
        # sqrt(q)-sqrt(p)>1 iff q-p-1>0 and (q-p-1)^2>4p.
        cross = q - p - 1
        gap = cross > 0 and cross * cross > 4 * p
        check(cross * cross != 4 * p, "unexpected equality")
        witness = largest[z] == p and all_good[z]
        # Direct local obstruction from the successor order.
        check(gap == (q > z) == (hp[p] % q != 0) == witness,
              "gap/witness", p, q, z, gap, witness)
        violations += gap
        tested += 1
        last_pair = (p, q, z)
    print("Exact square-root gap, successor obstruction, and J_z witness agree for",
          tested, "consecutive pairs.")
    print("Last tested p, successor, upper(p):", *last_pair)
    print("Gaps above one found:", violations, "(finite check only)")


def fixed_family_check(values):
    from math import gcd
    a1,a2,a3,a4,a6 = 1,-15,-19,-8,0
    b2=a1*a1+4*a2
    b4=2*a4+a1*a3
    b6=a3*a3+4*a6
    b8=a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    disc=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    c4=b2*b2-24*b4
    check((c4,disc)==(4321,23135029) and gcd(210*c4,disc)==1)
    def equation(x,y):
        return y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6
    orders = [1+sum(equation(x,y)%p==0 for x in range(p) for y in range(p)) for p in (2,3,5,7)]
    check(orders==[4,3,5,11])
    def add(P,Q):
        x,y=P
        u,v=Q
        if P==Q:
            slope=(3*x*x+2*a2*x+a4-a1*y)/(2*y+a1*x+a3)
        else:
            slope=(v-y)/(u-x)
        t=slope*slope+a1*slope-a2-x-u
        s=-(slope+a1)*t-(y-slope*x)-a3
        check(equation(t,s)==0)
        return t,s
    P=Fraction(0),Fraction(0)
    two=add(P,P)
    three=add(two,P)
    four=add(two,two)
    five=add(three,two)
    denoms=[isqrt(R[0].denominator) for R in (three,four,five)]
    check(denoms==[5631,1268516,187249405835])
    check(all(b*b==R[0].denominator for b,R in zip(denoms,(three,four,five))))
    check([full_power(b,p) for b,p in zip(denoms,(3,2,5))]==[3,4,5])
    cases=family=0
    for n in range(2,LIMIT+1):
        g=values[n]
        check((g>1)==(n%60==0),"threshold",n)
        check(n<7 or g==n or 7*g<=n,"proper ratio",n)
        if g>1:
            check(n//g in (1,7,15) or n//g>=23,"second gap",n,g)
        s=prod(full_power(n,p) for p in (2,3,5,7)) if n%2520==0 else 0
        if n==s:
            check(g==n//full_power(n,7),"witness family",n,g)
            family+=1
        eq=n==7 or (s==n and n%49!=0)
        check((n==7*g)==eq,"equality classification",n)
        cases+=int(eq)
    print("\nWitness c4, discriminant, orders, B_3 B_4 B_5:",c4,disc,orders,denoms)
    print("Equality cases G(n)=n/7:",cases,"and witness family indices:",family)
    print("60 criterion, proper ratio, second gap and equality classification through",LIMIT)

def forced_power_check(values, primes):
    # Test the independent minimal-multiple criterion for all potentially
    # occurring squarefree bases with at most the four contributing primes.
    pool=[p for p in primes if p*(p+1)<=LIMIT and lcm(*orders(p))<=LIMIT]
    subsets=[1]
    for p in pool:
        subsets.extend([p*b for b in subsets])
    print("\nDistinct squarefree bases b with b^r dividing G(n) for some n <=",LIMIT)
    for r in range(1,6):
        expected={b for b in subsets if lcm(b**r,8 if (b**r)%4==0 else 1,
                  *(lcm(*orders(p)) for p in pool if b%p==0))<=LIMIT}
        observed={1}
        for g in set(values[1:]):
            observed.update(b for b in subsets if g%(b**r)==0)
        check(expected==observed,"minimal multiple",r)
        print("r =",r,"count",len(observed),"bases",sorted(observed))



def least_with_quotient(k):
    """Least n with G(n)>1 and n/G(n)=k, or None, for any fixed k>=2.
    A newly forced prime q outside k must have H_q|n. If 2|k, the only
    loss of two for G(n)>1 is 4||n, so v_2(k)=1 is necessary.
    """
    check(k >= 2)
    if k % 4 == 0:
        return None
    r = min(p for p in prime_sieve(k) if k % p == 0)
    h = max(8,upper(r))
    primes = prime_sieve(max(k,h*h//16+1))
    n = lcm(k,60)
    while True:
        old = n
        for p in primes:
            if old%p:
                continue
            if k%p==0:
                if p==2:
                    if old%8==0:
                        return None
                elif full_power(old,p)!=full_power(k,p) or old%lcm(*orders(p))==0:
                    return None
                continue
            if len(orders(p))>=h:
                return None
            n = lcm(n,*orders(p))
            if p == 2:
                n = lcm(n,8)
        if n==old:
            break
        # Newly generated primes outside the bound must divide k, which
        # was included from the start, or the quotient cannot occur.
        residual=n
        for p in primes:
            residual //= full_power(residual,p)
        if residual!=1:
            return None
    g=prod(local_factor(n,p) for p in primes if n%p==0 and n%lcm(*orders(p))==0)
    return n if g>1 and n//g==k else None


def fixed_quotients(values):
    first={}
    for n in range(2,LIMIT+1):
        if values[n]>1:
            first.setdefault(n//values[n],n)
    found=[]
    for k in range(2,101):
        m=least_with_quotient(k)
        check(first.get(k)==(m if m and m<=LIMIT else None),"least witness",k,m)
        if m:
            found.append((k,m))
    check(found[:3]==[(7,2520),(15,120),(23,lcm(*range(1,29)))],found)
    print("\nComputed least witnesses for k <= 100 with k>1 and G(n)>1")
    print(found)



def fibonacci_replay():
    """The weighted slot budget j+k<=s gives sum_k binom(s-k,k)=F_{s+1}."""
    prev, curr = 0, 1
    for s in range(501):
        total = sum(comb(s - k, k) for k in range(s // 2 + 1))
        check(total == curr, "Fibonacci identity", s)
        if s <= 18:
            # Enumerate subsets of exactly s-k free slots independently.
            brute = sum(1 for r in range(s + 1) for v in range(1 << r)
                        if r + bin(v).count("1") == s)
            check(total == brute, "subset enumeration", s)
        prev, curr = curr, prev + curr
    print("\nFibonacci support identity passed for budgets 0..500, direct subsets 0..18.")
    print("PASS. These checks are finite arithmetic tests of the formula.")


if __name__ == "__main__":
    primes = prime_sieve(LIMIT)
    g = division_replay(primes)
    triple_valuation_replay()
    prefix_replay(primes, g)
    fixed_family_check(g)
    forced_power_check(g,primes)
    fixed_quotients(g)
    fibonacci_replay()
