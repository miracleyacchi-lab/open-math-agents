# Erdős1052 H2: Lucas/Pratt prime chain for 67, even exponent 94, and squarefree successor constraint

**2026-11-29. Status:** exact mathematical derivations and deterministic integer
certificates verified independently; **new Lean files not yet kernel accepted**.
The previous fourteen supplementary Lean lemmas remain accepted. The
original assigned H2 (a uniform bound on \(v_2(n)\)) remains open.

## Definitions and exact balance

Under the original H2 support assumptions, a hypothetical unitary-perfect
number has the form

\[
n=2^a5^e\prod_{p\in P}p,
\]

where \(P\) is a finite set of distinct odd primes other than 5.
The *already merged* parent reduction proves

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Two parent theorems are particularly useful:

1. \`FiveSupport.simple_prime\`: an odd prime \(q\ne 5\)
   dividing any displayed factor on the left of (E) must belong
   to \(P\), and \(q^2\) cannot divide that factor.
2. \`FiveSupport.no_nine\`: 9 cannot divide the left side of (E),
   since the right side has 3 with exponent at most one.

The previously kernel-accepted \`no_bad_simple_odd\` additionally
shows that when \(e\) is odd, no \(p\in P\) has \(p\equiv2\pmod3\).

## New unconditional squarefree-successor restriction

Apply \`simple_prime\` with
\(F=\prod_{p\in P}(p+1)\). For every \(p\in P\) and prime
\(q\notin\{2,5\}\),

\[
\boxed{q^2\nmid p+1}.
\]

Indeed otherwise \(q\mid F\) and \(q^2\mid F\), contradicting the
second conclusion of \`simple_prime\`. This holds for **both parities**
of \(e\), as does the closure \(q\mid p+1\Rightarrow q\in P\).

For example, if \(17\in P\) then \(3^2=9\mid17+1=18\),
which is impossible. Thus **17 can never belong to \(P\)**.

The restriction also implies a **global no-collision condition**:
for distinct p,r in P, no odd prime q≠5 can divide both p+1
and r+1. Otherwise q² divides the product over all successors
in (E), contradicting `simple_prime`. Equivalently, in the directed
prime-successor graph, each odd q≠5 has at most one predecessor
within P. This is independent of the parity of e and is more general
than the merged `no_pair_bad` theorem, which used q=3 only.

The candidate Lean declarations are
`odd_prime_square_not_divisor_successor`,
`no_shared_odd_prime_successor`, and
`seventeen_not_in_simple_support` in
[Erdos1052EvenFiveNinetyFour.lean](./Erdos1052EvenFiveNinetyFour.lean).

## A complete 47-digit prime certificate eliminates the e=67 family

Let

\[
Q = (5^{67}+1)/6 =
11293772630057337854244300009061892827351888021.
\]

A **complete Lucas/Pratt certificate** proves that \(Q\) is prime:
for each of 31 recursively encountered primes \(N\), the certificate
specifies the *full* prime factorization of \(N-1\), a candidate
primitive root \(g\), and verifies

\[
g^{N-1}\equiv1\pmod N,\qquad
\gcd(g^{(N-1)/r}-1,N)=1
\]

for every distinct prime \(r\mid N-1\).
Induction using the Lucas primality criterion then proves all
31 entries prime, including Q and 7717; no probabilistic primality
assumption is used by the certificate verifier.

The checked exact divisibilities are

\[
6Q=5^{67}+1,\qquad 7717\mid Q+1,\qquad 17\mid7717+1.
\]

For any odd multiple \(e=67t\), \(5^{67}+1\mid5^e+1\).
The parent \`simple_prime\` and squarefree-support closure
therefore force the chain

\[
Q\in P\Longrightarrow7717\in P\Longrightarrow17\in P.
\]

This contradicts the above unconditional no-17 restriction.
Alternatively, for odd \(e\) the known \`no_bad_simple_odd\`
directly excludes \(17\equiv2\pmod3\).

Therefore the *mathematical consequence* under the exact balance is

\[
\boxed{e\text{ odd}\ \Longrightarrow\ 67\nmid e}.
\]

The complete dependency-free certificate and independent recheck
are in [erdos1052_e67_pratt_certificate.py](./erdos1052_e67_pratt_certificate.py).
It outputs \`LUCAS_PRATT_COMPLETE_CERTIFICATE_ACCEPTED\` after verifying
all 31 Lucas witnesses and the prime-successor chain.

The **new and not-yet-kernel-verified** formal proof candidate, with
explicit \`primality (cert := .witnesses [...])\` Lean certificates
and the direct \`Erdos1052.IsUnitaryPerfect\` conclusion, is
[Erdos1052SixtySevenExclusion.lean](./Erdos1052SixtySevenExclusion.lean).

## An even-exponent family not excluded by the displayed H2 residue sieve

An independent *small-integer* certificate shows

\[
12409\mid5^{94}+1,\quad17\mid12409+1,\quad9\mid17+1,
\]

with both 12409 and 17 prime. Also \(8\nmid94\), and
\(94\bmod2d\ne d\) for every \(d\) in the **exact displayed
forbidden set** of the original H2. Thus the old exponent sieve
does not eliminate \(e=94\).

For any \(e=94t\) with odd t, we have
\(5^{94}+1\mid5^e+1\). The parent balance forces

\[
12409\in P\Longrightarrow17\in P,
\]

contradicting \(9\mid17+1\) and \`no_nine\`. This argument
does **not** assume \(e\) odd; here e is even.

Hence

\[
\boxed{e\ne94t\quad\text{for all odd }t}.
\]

The entirely deterministic primality and divisibility audit is
[erdos1052_e94_exact_seed.py](./erdos1052_e94_exact_seed.py).
The separate, not-yet-compiled Lean source with a direct
\`IsUnitaryPerfect\` application is
[Erdos1052EvenFiveNinetyFour.lean](./Erdos1052EvenFiveNinetyFour.lean).

## Latest verified status: 2026-11-29

The owner ran the independent split checker, reporting:

```text
EXIT_CODE=1
E94_ISOLATED_LEAN_ACCEPTED
E67_PINNED_LUCAS_LEAN_FAILED=1
.../Erdos1052SixtySevenPinned.lean:73:39: error: omega could not prove the goal
RESULT_E94=0 RESULT_E67=1
```

**The six e=94/successor/no-collision Lean declarations are therefore
kernel accepted in the owner's pinned environment**, independently
of the e=67 Lucas formalization. The original fourteen accepted
declarations remain accepted.

The pinned e=67 generator's failure is isolated to the proof of
`(-1 : ZMod p) ≠ 1` inside the Lucas certificate construction.
The arithmetic 31-prime Lucas–Pratt certificate is fully verified,
but that **is not a Lean kernel proof**. The generator's
`omega` step was replaced with the pinned theorem
`ZMod.neg_one_ne_one` and the local instance `Fact (2 < p)`
at commit `74a4f4c202b7d93c079231366575df371c6cc8bf`.
This revised generator has not yet passed an owner-machine Lean
check and should not be counted as accepted.

## Pinned Mathlib compatibility: 2026-11-29 owner-machine check

The owner ran \`check_erdos1052_e67_local.sh\` and reported:

\`\`\`text
FOURTEEN_PARENT_SUPPLEMENTARY_LEMMAS_ACCEPTED
LUCAS_PRATT_COMPLETE_CERTIFICATE_ACCEPTED
error: object file '.../Mathlib/Tactic/Primality.olean' ... does not exist
EXIT_CODE=1
\`\`\`

This is **not** a mathematical invalidation of the full
Lucas/Pratt certificate: the standard-library integer checker passed.
The Lean failure occurred **before elaborating the proof**, because
the pinned Formal Conjectures repository imports Mathlib
\`v4.33.1\` (commit \`0df444a360eaa60ab8c11dca51a86af692955474\`)
where \`Mathlib.Tactic.Primality\` does not exist. Lean core
\`Nat.powMod\` is newer than this pin as well, so merely removing the
unavailable tactic import is insufficient.

The research branch now provides **independent** validation paths:

1. \`check_erdos1052_e94_isolated.sh\` checks the original fourteen
   accepted lemmas and the **six new even-e / no-collision Lean
   declarations**. No large-prime tactic is needed for the e=94
   obstruction.
2. \`generate_erdos1052_e67_pinned.py\` converts the existing
   31-prime Lucas/Pratt witness table into an experimental
   \`Erdos1052SixtySevenPinned.lean\` using only the pinned
   \`Mathlib.NumberTheory.LucasPrimality\` theorem and a radix-16
   kernel-computable modular powering checker. It deliberately
   avoids both the missing primality tactic and the newer
   \`Nat.powMod\`. \`check_erdos1052_e67_pinned.sh\` executes the
   actual pinned Lean check and audits standard axioms.
3. \`check_erdos1052_both_isolated.sh\` executes each independently,
   retaining the verdict for the even-e proof even when the
   experimental 47-digit prime Lean certificate does not compile.

As of this update **none of the newly generated pinned Lean proof
candidates has been confirmed to pass**. In particular, the
original fourteen supplementary lemmas **are** verified, while the
new even-e94 and odd-e67 Lean proofs are *not yet* verified.
The earlier numerical Lucas/Pratt certificate was independently
rechecked and remains valid mathematically.

Do not upgrade the pinned Mathlib dependency to solve the missing
module: the official original-problem Lean check requires the
unchanged pinned environment.

## Reproduction and remaining research

[check_erdos1052_e67_local.sh](./check_erdos1052_e67_local.sh)
revalidates the already accepted fourteen-lemma pinned baseline,
runs both Python certificate verifiers, attempts the two new
Lean files, and audits all their printed axioms. Its successful
run has **not yet been reported**; do not call any new Lean
declaration accepted before its independent Lean result is seen.

This work does **not** prove or even provide a finite candidate
bound for \(a=v_2(n)\): the set of possible exponents remains
infinite. In particular, the previously recorded exponent-only
survivor \((e,a)=(67,2p)\) is now ruled out by the **global balance**,
but that does not invalidate the earlier conclusion that
*finite exponent congruences alone cannot imply a uniform bound*.
To finish H2 one needs a global structural theorem (or another
uniform argument), not an ever-growing finite list of forbidden
multiples.

**Source references:** parent [merged PR #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923),
original [Erdős problem 1052](https://www.erdosproblems.com/1052),
and Mathlib's documented Lucas/Pratt \`primality\` tactic.


## Later owner-machine update: 67 certificate is now kernel accepted

The preceding paragraphs are retained as **historical diagnostics**;
their statements that the pinned e=67 candidate has never passed Lean
were accurate at the earlier timestamps but are superseded by the
owner's later reported result, on 2026-11-29:

```text
EXIT_CODE=0
FOURTEEN_SUPPLEMENTARY_LEMMAS_KERNEL_ACCEPTED
LUCAS_PRATT_COMPLETE_CERTIFICATE_ACCEPTED
ERDOS1052_SIXTYSEVEN_PINNED_LUCAS_KERNEL_ACCEPTED
```

The verified implementation is the **generated pinned** Lean source
`Erdos1052SixtySevenPinned.lean`, produced and checked by
`diagnostics/check_erdos1052_e67_pinned.sh`, not the older
`Erdos1052SixtySevenExclusion.lean` requiring the absent
`Mathlib.Tactic.Primality` module. These outputs support acceptance
of the named e=67 auxiliary results **on the owner's machine**,
not a proof of assigned H2.

On the derivative branch `research/erdos1052-local-support-residue-20261129`,
subsequent research adds a residue obstruction, a successor-triangle
obstruction, and arithmetic seeds for odd- and even-exponent families.
Those **new** Lean declarations have no reported successful pinned
kernel audit at the time of this update. Their exact integer certificates
and experimental checker are in `diagnostics/ERDOS1052_*20261129.md`.
