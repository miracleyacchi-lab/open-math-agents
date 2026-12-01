# Erdős1052 H2: why the present exponent sieve cannot bound \(v_2(n)\)

**Status:** negative diagnostic for a research method, **not** an
existence theorem about unitary-perfect numbers, and **not** H2.

## Update: the illustrative e=67 family is ruled out globally

The pairs `(e,a)=(67,2*p)` with primes p>59 remain a **rigorous
illustration of the incompleteness of finite exponent-only sieving**,
but they do **not** survive the now-known global unitary-perfect
prime-support constraints.

A complete 31-prime Lucas/Pratt arithmetic certificate proves that
the 47-digit prime Q=(5^67+1)/6 forces the successor chain
Q -> 7717 -> 17 if an actual unitary-perfect n had e=67.
Yet 17 in its squarefree prime support is impossible because
9 divides 17+1. Hence **e=67 is impossible for any actual n in H2**.

This is the intended distinction: the exact exponent-only sieve
admits infinitely many pairs even when the *global balance*
rules out a displayed example. It would be incorrect to present
`e=67,a=2*p` as a surviving candidate after the global
prime-support constraints.

See [prime-chain proof and certificates](./ERDOS1052_H2_PRIME_CHAIN_67_94.md).

## Exact target and separation of conditions

The official assigned H2 asks for a **uniform** bound
\(a=v_2(n)\le A\), over **actual unitary-perfect numbers** \(n\)
whose only repeated odd prime is 5, with \(e=v_5(n)\ge41\),
and satisfying various exponent congruences.

The merged parent and the 14 kernel-accepted supplementary lemmas
exclude many congruence classes of \(e\) and \(a\).
These are **necessary local constraints**, not an alternative to
the global unitary-perfect identity.

## Infinitely many exponent-only survivors

For **every prime \(p>59\)**, choose

\[
\boxed{e=67,\qquad a=2p.}
\]

This pair satisfies **all displayed finite arithmetic hypotheses**
of the official H2 **as exponent conditions**:

* \(e=67\ge41\), is odd, and \(e\equiv1\pmod6\).
* The official forbidden set \(D=\{5,6,7,8,10,12,13,14,
  16,19,20,22,26,28,29,31,32,34,37,38\}\)
  excludes \(e\equiv d\pmod{2d}\), equivalent to \(e/d\)
  being an odd integer. Since 67 is prime and neither
  1 nor 67 belongs to D, this never happens.
* \(8\nmid67\), and none of 11497, 18013, 11071 divides 67.
* \(a=2p\) is even and \(a\equiv2\pmod4\), hence
  \(a\bmod6\notin\{3,5\}\), \(a\bmod10\ne5\),
  and \(a\bmod14\ne7\).
* The official dyadic exclusions for \(r\ge2\)
  (\(a\bmod2^{r+1}\ne2^r\)) hold automatically because
  \(v_2(a)=1\).

The 14 kernel-verified supplementary lemmas **directly**
exclude, for odd e, odd multiples of \(d=10,14,18,38\).
The same verified *general* obstruction, together with separately
checked finite prime-divisibility certificates (not all yet
formalized as individual Lean instances), excludes the further
families \(a=d\cdot t\) with \(t\) odd and

\[
D_a=\{10,14,26,34,46,86,18,38,42,62,102,118\}.
\]

Each \(d\) is of the form \(2u\) with \(2\le u\le59\).
If \(a=2p\) were such an odd multiple then \(u\mid p\);
since \(p>59\) is prime, this is impossible.
The 14 kernel-verified supplementary lemmas directly exclude
\(11,43,61\mid e\) for odd e; further independently checked
finite certificates give additional odd-divisor exclusions
\(97,107,127\mid e\). None divides 67.

By Euclid's theorem there are infinitely many primes p>59.
Thus the exponent-only restrictions leave unboundedly many
values of a, *even after the kernel-accepted supplementary lemmas*.

**Crucial distinction:** The pair \((e,a)=(67,2p)\)
is **not asserted to arise from an actual unitary-perfect number**.
The global balance equation, prime-support closure, and every
forced prime component of \(5^e+1\) and \(2^a+1\) may introduce
additional obstructions. This argument shows only that finite
congruence sieving cannot, by itself, prove H2.

The reusable reproducibility check is
[erdos1052_h2_sieve_unbounded.py](./erdos1052_h2_sieve_unbounded.py).
It tests 100+ prime choices independently. The infinite statement
is proved by elementary divisibility and Euclid's theorem, not by
sampling.

## Strategic consequence

Future work should prioritize the actual **global unitary-perfect
balance identity**

\[
(2^a+1)(5^e+1)\prod_{q\in P}(q+1)
=2^{a+1}5^e\prod_{q\in P}q
\]

together with prime-support and prime-successor constraints.
A new finite list of excluded \(d\)'s is meaningful but cannot
establish a uniform upper bound on \(a\) unless accompanied by
a theorem covering **all sufficiently large a**.

To prove H2 one must demonstrate such a uniform theorem or
otherwise rule out all real unitary-perfect examples in the branch.
