# Audit: pure five-source chain obstruction

Date: 2026-11-30. Source: `PureFiveChainObstruction.lean`.

## Exact proved statement

In namespace `Erdos1052Phase4.PureFiveChain`, define

\[
\operatorname{PureEquation}(b,h,R,N)\iff
2^h(5^b+1)(2^R-1)=5^b(5^N-1),
\]

where all four variables are natural numbers. The exported theorem
`no_pure_equation_of_exact_divisibility` proves that the following
explicit hypotheses are incompatible:

- \(b\in\{1,2,4\}\);
- \(N\) is even;
- the displayed equation holds;
- \(4\cdot5^{b-1}\mid R\);
- \(4\cdot5^b\nmid R\).

The wrapper `no_pure_equation_of_factorization` instead assumes
\(R>0\), \(4\mid R\), and `R.factorization 5 = b-1`, and derives
the two divisibility hypotheses. No positivity assumption on \(h\)
or \(N\) is needed for this conditional arithmetic theorem.

The prerequisite \(R>0\) in the factorization wrapper is essential:
Lean's natural-number factorization at zero is zero. If that
prerequisite were removed, \(b=1,R=N=0\) would satisfy the other
hypotheses, including the equation \(0=0\). The actual theorem
includes \(R>0\), so it has no such zero-input defect.

## Verified mechanism

The proof transports divisibility across a single displayed equation.
For a modulus \(q\), transport from \(2^R-1\) to \(5^N-1\) cancels
only \(5^b\), using \(\gcd(q,5)=1\). The reverse transport cancels
\(2^h(5^b+1)\), and explicitly requires both
\(\gcd(q,2)=1\) and \(\gcd(q,5^b+1)=1\).

The three complete propagation results are:

| Case | Input divisibility | Forced output |
|---|---:|---:|
| \(b=1\) | \(4\mid R\) | \(20\mid R\) |
| \(b=2\), \(N\) even | \(20\mid R\) | \(100\mid R\) |
| \(b=4\), \(N\) even | \(500\mid R\) | \(2500\mid R\) |

For \(b=1\), the factor 3 in \(2^R-1\) and the separate factor 3
in \(5^b+1=6\) give a factor 9. After cancellation of 5, the exact
order \(\operatorname{ord}_9(5)=6\) gives \(3\mid N\). The
prime 31 then forces \(5\mid R\). This step does not incorrectly
cancel the denominator's factor 3.

For \(b=2\), the successive moduli are 31, 7, 151, and 101.
The reverse transfers use 7 and 101, both coprime to 26.

For \(b=4\), the successive branches use 31, 7, 331, 23, 13751,
1801, and 22501. The branches force \(625\mid N\) and \(9\mid N\),
hence \(5625\mid N\). The last modulus forces \(22500\mid R\),
which implies \(2500\mid R\). The reverse-transfer moduli 7, 23,
and 22501 are all coprime to 626.

The exact orders used in the Lean proof are:

| Base | Modulus | Exact order |
|---:|---:|---:|
| 5 | 9 | 6 |
| 2 | 31 | 5 |
| 5 | 31 | 3 |
| 2 | 7 | 3 |
| 5 | 151 | 75 |
| 2 | 101 | 100 |
| 5 | 331 | 165 |
| 2 | 23 | 11 |
| 5 | 13751 | 6875 |
| 5 | 1801 | 900 |
| 2 | 22501 | 22500 |

For every asserted order \(k\), the proof checks the full power and
the power \(k/p\) for every prime divisor \(p\mid k\). All such
prime divisors belong to \(\{2,3,5,11\}\), as certified by
\(k\mid330^4\). Thus these are exact-order certificates, not merely
upper bounds for orders. Other forward steps only require a checked
power congruence, and do not incorrectly infer exactness from it.

## Scope and prerequisites left outside this file

The source of the arithmetic equation in the research argument is
the exact quotient \(Q=(5^{bp}+1)/(5^b+1)\), together with a pure
multiplier-2 chain ending in a Mersenne leaf. The paper
`five_two_leaf_attack.md`, Sections 3–5, also derives the required
divisibility level from that equation using fixed orders modulo
powers of 5. Those source-to-equation and equation-to-level bridges
are not exported by this Lean file: its input equation and exact
divisibility level are visibly named premises.

Consequently the proved arithmetic obstruction excludes the stated
pure-chain pattern when those premises have been established. It
does not classify all unary chains, which may have higher powers of
2 or positive five-adic cost at later steps. It does not assert
\(L_5\ge3\) for every exact solution, and does not prove the original
absolute bound on the binary exponent.

## Formal validation

The file compiled with Lean 4.33.1 and the project's pinned Mathlib,
with exit status 0. Both principal theorems report exactly
`[propext, Classical.choice, Quot.sound]`. There are no `sorry`,
`admit`, or newly declared axioms. All modular certificates and
cancellation steps are part of the checked proof. This is a local
kernel check, not a claim of acceptance by the external problem desk.

