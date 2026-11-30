# What the complete-packet fork theorem does and does not inherit

2026-11-30. Follow-up to `source_arithmetic.md`. This file does not change
the frozen two-leaf classification or claim a proof of the original H2.

## 1. An exact obstruction to restarting the theorem below a fork

The two-leaf theorem applies to the complete ordinary closure of a source
of the specific form \(2^a+1\). Its proof does not make an arbitrary
successor component into a source of that form. The following complete,
collision-free example shows a stronger obstruction than the loss of a
particular polynomial expression.

Take \(a=22\). Then

\[
2^{22}+1=5\cdot397\cdot2113.
\]

The entire ordinary forest is given by these exact factorizations:

| Ordinary vertex \(p\) | Factorization of \(p+1\) | Ordinary children |
|---|---|---|
| \(397\) | \(2\cdot199\) | \(199\) |
| \(199\) | \(2^3 5^2\) | none |
| \(2113\) | \(2\cdot7\cdot151\) | \(7,151\) |
| \(7\) | \(2^3\) | none |
| \(151\) | \(2^3\cdot19\) | \(19\) |
| \(19\) | \(2^2\cdot5\) | none |

All the displayed ordinary vertices are prime, they are distinct, and
every ordinary factor has been expanded. In particular this is a full
source certificate, not a single selected descendant chain. Its leaves
are \(199,7,19\). Its costs are

\[
H=13,\qquad T=3,\qquad W=H+2T=19\le22.
\]

It also satisfies the abundance inequality used in earlier source work:

\[
\prod_{p\in D_2}\frac{p+1}{p}
=\frac{2^{13}5^4}{2^{22}+1}
=\frac{5\,120\,000}{4\,194\,305}<2.
\]

In the Aurifeuillean notation, \(m=5\), \(x=32\), and the non-five half
is \(A_+=2x^2+2x+1=2113\). The proof forces its first candidate child
\(x^2+x+1=1057=7\cdot151\), so this is exactly one of the forks
detected by the new theorem.

Both children, however, have **odd multiplicative order of 2**:

\[
\operatorname{ord}_7(2)=3,\qquad
\operatorname{ord}_{151}(2)=15.
\]

For the latter, \(2^{15}\equiv1\pmod{151}\), whereas
\(2^1,2^3,2^5\not\equiv1\pmod{151}\); these are the proper divisor
tests for order 15. If an odd prime \(p\) has odd order \(d\), it cannot
divide \(2^b+1\) for any integer \(b\ge0\): raising
\(2^b\equiv-1\pmod p\) to the odd power \(d\) would give
\(1\equiv-1\pmod p\).

Thus neither fork child can be an ordinary source factor of **any** binary
source \(2^b+1\). The rule “apply the same complete-source fork theorem
again to each child” has no applicable premise here. Neither the source
uniqueness condition, \(W\le a\), nor abundance below 2 repairs this
failure. This example is not asserted to extend to a full exact solution
with the five source or the H2 restrictions; it disproves a proposed
inheritance lemma based on the binary-source conditions alone.

## 2. A valid inheritance lemma inside one solution

There is a limited source inheritance that is exact and uses only one
ambient source.

> **Divisor-packet inheritance.** Let \(s,d\) be positive odd integers with
> \(d\mid s\). If the complete ordinary closure of \(2^{2s}+1\) has
> unique ordinary visits, then the complete closure of \(2^{2d}+1\) is
> an inherited subforest. Every leaf of that subforest is a leaf of the
> ambient forest.

Indeed, writing \(s=dk\) with \(k\) odd gives

\[
2^{2s}+1=(2^{2d}+1)
\left(2^{2d(k-1)}-2^{2d(k-2)}+\cdots-2^{2d}+1\right).
\]

All ordinary source occurrences of the smaller integer therefore occur
among the ambient source occurrences. Successor factorization is a
deterministic operation on each prime, so its entire closure is inherited.
Global uniqueness prevents a descendant of one of these roots from also
being another ambient root or from being reached by a second path. A leaf
is defined by having no ordinary factors in its own successor; its leaf
status consequently cannot change in the larger forest.

This does **not** assert the existence of an exact solution with exponent
\(2d\), and does not compare two exact solutions. The smaller binomial
is used solely as a factor packet within the one original source.

## 3. A quantitative statement that inheritance really proves

Let \(s\) be odd and let the complete closure of \(2^{2s}+1\) be
collision-free, with \(L_2\) leaves. Set

\[
\mathcal P(s)=\{p:p\mid s,\ p\text{ prime},\ p\ge7\}.
\]

Then the new theorem and divisor-packet inheritance imply

\[
\boxed{L_2\ge3\,\#\mathcal P(s).} \tag{1}
\]

For each \(p\in\mathcal P(s)\), the packet \(2^{2p}+1\) inherits a
complete subforest, and its exponent \(2p\) is outside
\(\{1,2,6,10\}\); it therefore has at least three leaves.

For distinct odd primes \(p,q\), the corresponding source packets have
no ordinary common factor:

\[
\gcd(2^{2p}+1,2^{2q}+1)=5.
\]

Here is an elementary proof. If \(g\) is their gcd, then \(g\) is odd
and \(4^p\equiv4^q\equiv-1\pmod g\). Choose integers \(u,v\) with
\(up+vq=1\). Since \(p,q\) are odd, \(u+v\) is odd. The invertibility
of 4 modulo \(g\) allows negative powers and gives
\(4\equiv(-1)^{u+v}=-1\pmod g\). Thus \(g\mid5\); conversely 5
divides both packets.

Their ordinary roots are therefore disjoint. If two packet closures
shared a descendant, there would be two ordinary visits to it in the
ambient forest, contrary to the hypothesis. Their terminal leaves are
also disjoint. Summing the three-leaf bounds proves (1).

## 4. Why this does not yield polynomial leaf growth in the exponent

Estimate (1) measures the number of distinct prime divisors of \(s\),
not their sizes. For prime \(s\ge7\), it gives only \(L_2\ge3\),
uniformly in the value of \(s\). The two-leaf theorem alone therefore
does not imply a bound \(a\le C L_2^k\), for any fixed \(C,k\), by this
inheritance route. This is a statement about the proven implication; it
does not assert that collision-free examples exist for arbitrarily large
prime \(s\).

Nested divisors do not solve this additivity problem. The packet for a
divisor of \(s\) is nested in the packet for a larger divisor, so repeatedly
applying a lower bound of three leaves may count the same three leaves.
After removing the smaller packet, the quotient is an alternating sum of
powers, not another integer of the form \(2^b+1\) to which the theorem
can be directly applied.

Consequently an iteration proof still needs a new **hereditary arithmetic
class**: it must either include successor primes of odd 2-order and force
additional disjoint descendants there, or attach a quantitative resource
to an entire packet that is provably spent at each fork. The current
source-specific quadratic identities establish a first fork but supply
neither such inheritance statement nor a quantitative rate of repeated
forking. The example in Section 1 pinpoints the missing premise.

## Verification and sources

- The complete two-leaf theorem is proved in the companion
  `source_arithmetic.md`; its full-forest and polynomial controls are in
  `source_arithmetic_check.py`.
- `iteration_barrier_check.py` independently checks every integer identity,
  every prime in the exact example by trial division, the full closure and
  absence of repeated ordinary supply, exact multiplicative orders, the
  budget totals, and the abundance inequality. These checks certify the
  finite counterexample; the general inheritance and order arguments are
  the proofs above.
- No external result beyond elementary unique factorization, Bézout's
  identity, and multiplicative-order arithmetic is used here.

**Status:** exact obstruction and restricted inheritance proved; arbitrary
leaf-count compression and the original H2 remain open in this work.
