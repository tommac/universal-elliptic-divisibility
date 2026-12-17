# Hasse intervals, Andrica’s conjecture and denominator divisibility

This Lean 4.35.0 project verifies 121 theorems and audits 27 definitions.
All five modules use the namespace `EDSBridge`.

| Module | Theorems | Definitions | Scope |
| --- | ---: | ---: | --- |
| EDSBridge | 26 | 6 | Local lifting, radical and square divisibility |
| Andrica | 21 | 7 | Unconditional arithmetic equivalences and explicit witness |
| Universal | 21 | 8 | Conditional local minima and universal divisibility criteria |
| Gap | 20 | 1 | Proper quotients, the equality criterion and a prime bound |
| Quotients | 33 | 5 | Least witnesses and a boundedness criterion for Andrica |

## Andrica.lean

The positive integers in the Hasse interval at p lie between
(√p − 1)² and (√p + 1)², inclusive. The predicate `HasseClosed n`
requires every such integer to divide n at each prime dividing n.
The real endpoint and interval agree with the integer tests by
`upper_floor` and `hasseOrder_iff`. The two strict comparisons for the
square-root gap use the fact that 4p is never square at a prime p.

- `andrica_failure_iff_closed` proves that Andrica’s conjecture fails
  if and only if some Hasse-closed n greater than one exists.
- `strict_gap_iff_closed` fixes consecutive primes p and q. The gap
  √q − √p exceeds one exactly when such an n exists with largest
  prime factor p.
- `gap_iff_J` gives a specific witness J(z) where z = ⌊(√p + 1)²⌋.
  `closed_multiple` allows further multiples with no prime factor above z.
- `eight_dvd_of_even` uses the orders 5 at 2 and 8 at 5.
  `eight_dvd_of_closed` proves that 8 divides every nontrivial closed n.

These results do not decide Andrica’s conjecture.

## Universal.lean

Let B be a natural-valued sequence nonzero at positive indices, and let
n be positive. The local hypotheses in `LocalInput` are a hit at some
order in the Hasse interval, a lifting inequality, and the strict lifting
bound `ExtraTwo` when the order is 4 at 2 and the starting valuation is
one. For the converse, `Detects` requires an eligible sequence for each
order m greater than one such that p dividing B(n) implies m divides n.
The eligible family can depend on n.

- `universal_iff_closed` and `andrica_failure_iff_universal` transfer
  the arithmetic criterion to any family satisfying these inputs.
- `depth_lower` proves a lower bound at each prime. It is zero if some
  Hasse order fails to divide n. Otherwise it is the valuation of n at p,
  except that it is one at p = 2 when the valuation of n is two.
- `SharpTests` additionally assumes examples attaining the stated starting
  valuation and equality upon lifting. `least_depth` then proves the
  lower bound is the minimum at that prime. Separate witnesses can occur
  at separate primes. Simultaneous geometric realization is outside Lean.
- `square_universal_iff` uses the same tests for members of an indexed
  family good at each prime dividing a squarefree b. If N denotes each
  member’s positive bad-prime parameter, universal divisibility of B(n)
  by (b/gcd(b,N))² is equivalent to coverage of every Hasse order at
  every prime dividing b, divisibility of n by b², and 8 dividing n
  whenever b is even.

## Gap.lean

`HasDepth n g` says that g is nonzero and each prime exponent of g is
given by the formula `depth p n`. All claims here are arithmetic
consequences of that definition.

- `seven_gap` shows that if n ≥ 7 and g differs from n, then 7g ≤ n.
- `seven_eq_iff` characterizes equality for positive n. Either n = 7,
  or 2520 divides n, 49 does not divide n and every prime divisor of n
  is at most 7. The second case is exactly n = 2^a 3^b 5^c 7 with
  a ≥ 3, b ≥ 2, c ≥ 1.
- For n = gk positive, if p divides k and q divides g, both prime,
  `HasDepth.missing_interval` bounds 2⌊2√q⌋ + 1 strictly below
  max(8, upper(p)). For k > 1, `HasDepth.support_bound` gives
  16q < max(8, upper(k))² for every prime q dividing g.

## Quotients.lean

`Witness k n` means that n is positive and equals gk for some g > 1
satisfying `HasDepth n g`. The theorem `hasDepth_exists` constructs an
arithmetic divisor with those depths for every positive n by finite
prime factorization. `HasDepth.nontrivial_iff` characterizes g > 1 by
divisibility of n by 60.

- `Stop k p` picks the first prime p such that its successor divides k
  or exceeds the upper endpoint at p. Theorems `stop_exists` and
  `Witness.stop` give existence if k has an odd prime divisor or if
  k has any witness, respectively. `Witness.even` proves that a realized
  even k is divisible by 5 and is never divisible by 4.
- Put y = upper(p). The candidate index is the lcm of k, J(y), and
  an additional 8 when k is odd. `candidate_iff` proves that, given
  the stopping prime, a witness exists exactly when the candidate is
  a witness. `least_witness` proves that for every realized k this
  index is least and divides every other witness.
- `andrica_failure_iff_bounded` proves that Andrica fails exactly when
  one constant C suffices to give every realized k a witness n ≤ Ck.
  The proof under Andrica takes arbitrarily large primes p and the
  quotient of J(upper(p)). This quotient is coprime to every prime at
  most p. Any witness m for it must have p dividing its divisor g, so
  m/k ≥ p. In the other direction a single gap bounds all stopping primes.
- `cofinite_prime_quotients_of_failure` proves that failure gives an index
  n with quotient 1 such that for every prime q > n, nq has quotient q.
  The proof uses q+1 in the Hasse interval at q.

This module does not establish a converse to the last implication, the
periodic classification, radical invariance or density estimates.

## EDSBridge.lean

The arithmetic uses mathlib's radical of a natural number, squarefreeness
and prime factorization. For a prime p, the exponent from factorization
agrees with the natural p-adic valuation.

### Hypotheses

The sequence B has natural values and is nonzero at all positive indices.
The index n is positive. For a prime p the predicates have these meanings.

- `Hits B p m` means that p divides B(d) whenever d is a positive multiple
  of m. This need not be the minimal such m.
- `GoodOrder B p n` requires a divisor m of n coprime to p with this property.
- `PrimeStep B p` says that once p divides B(d), replacing d by dp increases
  the valuation by at least one.
- `Lifts B p` says that replacing d by dk increases the valuation by at least
  the valuation of k whenever p divides B(d) and d and k are positive.
  This follows from the single step and nondecrease for factors prime to p.

### Verified deductions

- `nrad_dvd` proves that n times its radical divides B(n) given good orders
  and lifting at each prime dividing n. The variant `nrad_dvd_step` uses only
  the single step by starting at the index with its full p-power removed.
- `nrad_dvd_with_factor` allows each prime dividing n to have either a good
  order or a hit at a common divisor h of n. Under the lifting hypothesis,
  n times its radical divides h times B(n).
- `square_dvd` gives divisibility by b squared for a squarefree divisor b of
  n, requiring the local hypotheses only for primes dividing b.
  `square_dvd_after_removal_step` gives divisibility by (b/gcd(b,N)) squared
  using the good orders and single steps only away from a positive N.
- `square_dvd_successor` handles orders p+1 dividing the least common multiple
  J(z) of the positive integers up to z, with J(z) dividing n.
  `square_dvd_even_order` handles orders 2u with 0 < u < p, u at most z,
  p greater than two and 2J(z) dividing n. The hypotheses include the hits
  and the single step for each relevant prime.
- `square_dvd_family` uses common n and b for any indexed family, allowing
  the orders and excluded primes to vary with the sequence.

## Scope of verification

The local data in EDSBridge and Universal are hypotheses. The Lean proofs
do not establish the geometric inputs for rational elliptic curves,
classification and realization of groups over finite fields, formal group
lifting, marked-point constructions by the Chinese remainder theorem,
prime distribution, or asymptotic multiplicity estimates.

## Replay

With elan installed and access to the pinned dependencies, run
`lake exe cache get` and then `./verify.sh`. The recorded replay used a
local dependency cache. The script builds all five modules,
audits 148 declarations against the allowed axioms `propext`,
`Classical.choice`, and `Quot.sound`, and runs Lean’s kernel replay on
each module. See `verified.log`.
