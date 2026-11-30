# Fixed binary exponent: nested supports and five-exponent extension

Research date: 2026-11-30. This note proves another exact obstruction to constructing an unbounded family. It does not prove a global bound on either exponent.

## Theorem

Let P,Q be finite sets of odd natural numbers with P⊆Q. Suppose both exact balances hold at the same binary exponent a:

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

\[
(2^a+1)(5^f+1)\prod_{q\in Q}(q+1)
=2^{a+1}5^f\prod_{q\in Q}q.
\]

Then

\[
\boxed{P=Q\quad\text{and}\quad e=f.}
\]

The theorem needs only oddness of the support entries, not their primality. It is uniform in a,e,f and their sizes. The natural-number exponents may even be zero in this algebraic statement.

## Proof from the two complete balances

Put T=Q\P. Splitting the two products over Q and cancelling the strictly positive unchanged factor

\[
(2^a+1)\prod_{p\in P}(p+1)
\]

gives the exact identity

\[
(5^f+1)5^e\prod_{t\in T}(t+1)
=(5^e+1)5^f\prod_{t\in T}t. \tag{1}
\]

Every 5^k is congruent to 1 modulo 4. Therefore there are odd integers u,v with

\[
5^e+1=2u,\qquad5^f+1=2v.
\]

After cancelling 2 in (1), its right side is odd. Hence the product of t+1 over T is odd. But every t is odd, so every t+1 is even. Thus T must be empty, and P=Q.

Now (1) reduces to

\[
(5^f+1)5^e=(5^e+1)5^f.
\]

Subtracting the common product yields 5^e=5^f, whence e=f.

This is equivalently a 2-adic budget argument. The formal proof uses elementary parity and positive integer cancellation; no unformalized valuation lemma is an input.

## Connection to the actual unitary-perfect support

Now impose the actual ordinary-prime conditions: every support element is prime and is neither 2 nor 5. If

\[
5^e+1\mid5^f+1,
\]

then the complete old source (2^a+1)(5^e+1) divides the complete new source (2^a+1)(5^f+1). The already checked theorem

`Erdos1052Rigidity.support_mono_of_complete_source_dvd`

forces P⊆Q **from the two original balances**. Applying the theorem above gives P=Q and e=f. Support retention is therefore a conclusion in this corollary, not a separate construction assumption.

In particular, for e>0 and an odd multiplier m>1,

\[
5^e+1\mid(5^e)^m+1=5^{em}+1.
\]

Thus no pair of actual solutions with the same a can have five exponents e and em. This forbids even one proper odd-multiplier extension of e at fixed a. No H2-specific lower bound e≥41, exclusion 8∤e, or residue filter is required.

## Exact scope

At fixed a, the possible five exponents of actual solutions form an antichain for proper odd divisibility. Also, any two different fixed-a solutions must have incomparable ordinary-prime supports under inclusion. These statements do not bound a, e, or the sizes of supports. They permit families in which a changes, or in which support changes are not inclusions.

For example, the proof does not exclude e→2e at fixed a merely because the exponent grows: the needed source divisibility is absent for an even multiplier. If such a pair existed, the theorem says its supports could not be nested.

## Lean verification and provenance

`FiveExtensionObstructions.lean` imports the checked local `Rigidity.lean` and standard Mathlib. Its namespace is `Erdos1052FiveExtension`.

| Declaration | Content |
|---|---|
| `five_successor_twice_odd` | 5^e+1 is twice an odd integer |
| `nested_five_cross_identity` | Cancels two full balances to obtain (1) |
| `fixed_binary_nested_unique` | Fixed a plus nested odd supports forces P=Q and e=f |
| `fixed_binary_unique_of_five_source_dvd` | Source divisibility supplies the needed support inclusion |
| `no_proper_odd_five_multiplier` | Actual full balances at (a,e) and (a,em) are incompatible for positive e and proper odd m |

Compiler: Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Audit results are in `FiveExtensionObstructions.check.log` and `FiveExtensionObstructions.verification.json`. All five displayed declarations were accepted with only the standard axioms `propext`, `Classical.choice`, `Quot.sound`; some use fewer. No `sorryAx` is present.

The source-support monotonicity result and its proof are documented in the local `Rigidity.lean` and `rigidity.md`. The odd-power divisor identity uses Mathlib's `Odd.nat_add_dvd_pow_add_pow`. No literature-wide novelty or priority claim is made for these elementary construction obstructions.
