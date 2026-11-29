# Literature audit: the 2026 3-Higgs route is not an accepted upper-bound proof

Date: 2026-11-29. This note is deliberately separate from the
formally verified Erdős1052 parent and the project's independent
fixed-support prime-successor results.

## Relevant preprint

Tom Maciejewski, *Bounded-box reductions in the Subbarao–Warren problem
for unitary perfect numbers*, arXiv:2605.20475 (May 2026):
https://arxiv.org/abs/2605.20475
https://www.alphaxiv.org/abs/2605.20475

The abstract explicitly says the preprint **does not establish
finiteness**. It introduces the auxiliary set H_even, defined via
prime divisors of 2^m+1 and a recursive 3-Higgs prime condition.
It describes a conditional finiteness reduction for H_even to
the special exponent shape m=2p, but that is NOT an unconditional
uniform upper bound on m.

## Logical issue reported for using 3-Higgs primes to bound UPNs

An independent research audit at
https://erdosproblemaday.com/report/1052
identifies an invalid step in the preprint's claimed connection
from arbitrary unitary-perfect prime factors to 3-Higgs primes.
The criticized implication is

```text
q | (p−1)  ==>  q | (p^e+1),  for odd q, e odd.
```

This implication is mathematically FALSE, because if q|(p−1),
then `p ≡1 (mod q)`, hence `p^e+1≡2 (mod q)`.
For odd q, 2 is nonzero mod q. E.g.,
q=3 divides 7−1=6 but not 7^1+1=8.

Therefore any proposed unconditional H2 bound that needs
`every prime of a unitary-perfect number is 3-Higgs` must
supply an **independent valid proof of that connecting lemma**.
The above modular contradiction rules out the quoted
argument, but by itself does NOT disprove every possible
3-Higgs conclusion or every other independent theorem
inside the preprint.

This project must not import that unverified link as
an axiom, pretend it is Lean-accepted, or use the
preprint's finite H_even computations as evidence that
Erdős1052 H2 is solved.

## Verified ingredients we can still use

The multiplicative-order lemma

```text
q | b^k+1 and q odd prime, q∤b
  ==> v2(ord_q(b)) = v2(k)+1
```

is elementary and does **not** depend on any 3-Higgs premise.
The exact immutable parent balance, prime-successor closure,
squarefree odd-support restriction, and the 28 owner-accepted
auxiliary Lean declarations likewise do not depend on the
questionable preprint.

The next legitimate research step is to control the roots of
the actual 2^a+1 and 5^e+1 sources in the descending prime
forest **without invoking the unsupported 3-Higgs link**.

The original Erdős problem #1052 remains open:
https://www.erdosproblems.com/1052
