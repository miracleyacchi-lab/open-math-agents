# Source and valuation restrictions on a unary affine intercept

Date: 2026-11-30 (JST). These are additional necessary conditions. They
do not establish a fixed finite intercept support or exclude unbounded K.

## 1. Exact hypotheses and notation

Consider a complete five-source quotient chain with root Q and terminal
leaf z=W-1. Its affine data satisfy

\[
Q+\beta=Az=A(W-1),\quad A=2^H5^T,\quad W=2^r5^u\ge4,
\quad r\ge1,\quad 0\le\beta<A.
\]

Here H,T sum the internal multiplier valuations; r,u are the separate
terminal valuations. For a nonempty chain beta>0. Its complete source is

\[
D Q=5^e+1,\qquad D=5^b+1,\qquad b\ge1,\quad e>b.
\]

For source-support claims Q is assumed prime. For the five-adic identity
the ordinary-leaf condition gives 5 not dividing z. All these conditions
hold in the relevant full-quotient residual when it is an actual complete
ordinary-prime chain. They are not inferred for arbitrary selected factors
of the source.

## 2. Intercept divisors cannot be supplied by the residual source root

Since z>=3 and beta<A,

\[
Q=Az-\beta> A(z-1)\ge2A>2\beta.
\]

For beta>0 and prime Q, this implies gcd(beta,Q)=1. Consequently, if a
prime ell divides both beta and the full source 5^e+1=DQ, then ell divides
the fixed denominator D:

\[
\boxed{\ell\mid\beta,\quad\ell\mid5^e+1\quad\Longrightarrow\quad\ell\mid D.}
\]

This implication is kernel checked as `intercept_prime_source_divisor_fixed`.
The beta>0 hypothesis is essential: every prime divides the zero intercept
of an empty chain.

Combining this with the previous fixed-D intercept-support finiteness
theorem yields a sharper escape description. In a family of these full
quotient chains with fixed b and e tending to infinity, arbitrarily large
ordinary prime divisors of beta must lie **outside the complete five-source
prime divisors**. Indeed, any such prime larger than D cannot divide D,
and so cannot divide 5^e+1. This is not a statement that it belongs to the
binary source, to the actual support P, or to any particular successor.

## 3. The component leaves a definite five-adic budget outside itself

Because W>=4 and beta<A,

\[
AW<2Q.
\]

Also the complete quotient equation and e>b give
\(Q<5^{e-b}\). Since H+r>=1,

\[
2\cdot5^{T+u}\le 2^{H+r}5^{T+u}=AW<2Q<2\cdot5^{e-b}.
\]

Therefore

\[
\boxed{T+u+b<e.}
\]

This is kernel checked as `component_five_budget_strict`. It remains a
bound in terms of e; it is not an absolute bound on a chain length or
exception count. Neither this component-budget argument nor AW<2Q
requires prime vertex labels. They hold for the displayed integer affine
data under the terminal and intercept inequalities.

In the actual L5=2 residual with b in {1,2,4}, the base components are
3; 13->7; and 313->157->79, respectively. Their total five-adic costs
are 0,0,1. Writing c=v5(2^a+1) and T2 for the binary forest's total
five-adic cost, the full valuation budget e=c+T2+Tbase+T+u now requires

\[
c+T_2+T_{\rm base}\ge b+1.
\]

Thus b=2 requires c+T2>=3, and b=4 requires c+T2>=4. Additional parity
facts that force c=0 may be substituted only in the branches where they
were previously proved. No such substitution is built into the new Lean
arithmetic theorem.

## 4. An exact five-adic identity for the intercept

Multiplying the affine identity by D and using the complete source gives

\[
D\beta+1+5^e=D\,2^H5^Tz.
\]

The right side has exact five-adic order T because D,2,z are coprime to 5.
Here 5 not dividing z is an explicit required hypothesis, automatically
supplied by an actual ordinary leaf. Section 3 implies T<e because
b>0 and u>=0. Adding or subtracting a multiple of 5^(T+1)
cannot change exact order T, so

\[
\boxed{v_5(D\beta+1)=T.}
\]

The theorem `intercept_five_valuation_identity` proves the corresponding
`Nat.factorization` equality directly, with the source, affine, and
coprimality hypotheses explicit. Its proof uses an independently checked
integer divisibility-transfer lemma; it does not rely on an analytic
valuation argument or subtract natural numbers without a bound.

Since D is 1 modulo 5, this entails beta=4 modulo 5 precisely when T>0.
More finely, if T differs from b, then
\(v_5(\beta+1)=\min(T,b)\); this follows by comparing the unequal
five-adic orders of \(D\beta+1\) and \(5^b\beta\), treating T=0
separately. The latter min-formula is a paper consequence, not a separately
audited declaration in this file.

## 5. The first dyadic reset fixes v2(beta+1)

If a top-down chain starts with m multiplier-two steps followed by a
pure dyadic reset 2^h with h>=2, and gamma is the remaining intercept,
the exact prefix expansion gives

\[
\beta+1=2^m(2+2^h\gamma)
=2^{m+1}(1+2^{h-1}\gamma).
\]

The last factor is odd, hence

\[
\boxed{v_2(\beta+1)=m+1.}
\]

`first_reset_intercept_two_valuation` kernel checks this arithmetic
statement from the displayed prefix identity. In the previously proved
full-quotient prefix, m=s+v2(p-1) for b=2^s. Connecting that previously
proved prefix description to this formula does not introduce a bound on
m or K. For m>=1 the intercept is 3 modulo 4, which restricts its prime
factors but does not confine them to a fixed finite set.

## 6. A genuine ExactData control for the limit of source-support claims

The file kernel checks

\[
a=18,\quad e=4,\quad
P=\{3,7,11,13,19,37,79,109,157,313\}
\]

as `ExactData`. Its complete source factorizations are

\[
2^{18}+1=5\cdot13\cdot37\cdot109,
\qquad5^4+1=2\cdot313.
\]

Its actual local chain 109->11->3 has multipliers 10,4 and leaf value 4,
so A=40 and beta=11. Thus the affine intercept may contain an actual
internal prime that divides neither complete source. Both the exact
balance and the concrete chain/divisibility facts are checked in Lean.

This control has e=4 and does not satisfy the target H2 cutoff e>=41.
The root 109 belongs to the binary source, not the special fixed-D
five-source full quotient. It is a counterexample only to an unrestricted
claim that local affine-intercept prime divisors must be source roots.

## Verification

`InterceptSourceArithmetic.lean` uses the pinned Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474. The separate verification
JSON records its audited declarations, source hash, and build result.
The new facts impose necessary arithmetic conditions and preserve the
unresolved fixed-support and bounded-L=>bounded-K questions.
