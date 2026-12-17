# Universal elliptic divisibility, prime gaps and the distribution of common denominators

**Verification materials for [certXiv.org](https://certxiv.org/)** · Tom Maciejewski

Publication pending.

The paper determines exactly which factors occur in the denominator of an elliptic multiple for every eligible curve and point. It classifies the complementary quotients, computes their first occurrences and gives a sharp upper limit for the rate of convergence in total variation. It gives equivalent forms of Andrica’s conjecture without deciding it.

[Detailed proof guide](lean/README.md). Five modules prove 121 theorems and audit 27 definitions. The least-witness formula, the factor-seven bound, its equality cases and the equivalence with bounded least-index ratios are proved for the arithmetic depth model. The local geometric inputs, periodic classes, densities, analytic estimates and total variation result are written proofs. Andrica’s conjecture remains undecided.

UniversalChecks.py compares two computations through one million and checks the marked models and equality cases. QuotientChecks.py compares all 12,010 least witnesses with a direct sieve and certifies 32 decimal places of the first-index density. DistributionChecks.py checks the signed measure expansion and selected finite Euler coefficients. For an additional closure comparison run python3 -I -B QuotientChecks.py --compare UniversalChecks.py.

## Replay

Use Python 3.9 or later with only its standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B UniversalChecks.py
python3 -I -B QuotientChecks.py
python3 -I -B DistributionChecks.py
~~~

The Lean 4.35.0 build uses the pinned Mathlib revision. With elan installed and network access for the first dependency download, run

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

[Local axiom audit and kernel replay](lean/verified.log)
