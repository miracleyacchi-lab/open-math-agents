# Erdős 1052 H2 — new odd-five exponent obstruction (2026-11-29 JST)

**Official Left to Solve task:** [Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2). LEAD posted official plan, note ID 268291. The exact parent reduction is [merged PR #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923).

## Mathematical result

Write a unitary-perfect number whose **only repeated odd prime is 5** as

$$
n=2^a 5^e\prod_{p\in P}p,\qquad a>0.
$$

where `P` consists of distinct odd primes other than 5. The merged parent gives the exact unitary balance

$$
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
$$

The same merged parent proves:

* **no_nine:** 9 cannot divide the left-hand side of (E), because the right-hand side has the prime 3 at most once;
* **simple_prime:** any odd prime `q≠5` dividing `2^a+1` belongs to the squarefree support `P`;
* **no_bad_simple_odd:** if `e` is odd, every `p∈P` satisfies `p mod 3 ≠ 2`;
* **prime_mod_three:** any positive integer congruent to 2 mod 3 has a prime divisor congruent to 2 mod 3.

These established facts imply the following genuinely universal NECESSARY condition:

$$
\boxed{e\text{ odd}\quad\Longrightarrow\quad a\equiv2\pmod4.}
$$

**Proof, case 1, a odd.** Both `2^a+1` and `5^e+1` are divisible by 3, so 9 divides the left of (E), contradiction.

**Proof, case 2, 4 divides a.** Since `2^4≡1 (mod 15)`,
`2^a+1≡2 (mod 15)`. In particular it is 2 modulo 3, and not divisible by 5. Choose a prime factor `q≡2 (mod 3)`. It is neither 2 (because `a>0` makes `2^a+1` odd) nor 5. The merged `simple_prime` lemma forces `q∈P`, contradicting `no_bad_simple_odd`.

The only remaining residue is `a≡2 (mod 4)`.

## Immediate effect on the unresolved branch

The previous team notes showed that **only the displayed exponent residue sieve** permitted `e=43`, `a=2^k` for all sufficiently large `k`. The new unitary-balance obstruction rules out that ENTIRE infinite exponent family for every `k≥2`, because `2^k` is divisible by 4. This is a restriction on genuine unitary-perfect numbers, not merely on the residue-sieve surrogate.

Further, whenever an odd prime `q≠5`, `q≡2 (mod 3)` satisfies `q|2^d+1`, the prime divisor also divides `2^{d t}+1` for every odd `t`. The same argument gives

$$
e\text{ odd}\ \Longrightarrow\ a\ne d\,t
\quad\text{for every odd }t.
$$

Exact seed examples verified independently by modular exponentiation:

| d | prime q | fact |
|---|---|---|
| 10 | 41 | 41 divides `2^10+1` |
| 14 | 29 | 29 divides `2^14+1` |
| 26 | 53 | 53 divides `2^26+1` |
| 34 | 137 | 137 divides `2^34+1` |
| 46 | 1013 | 1013 divides `2^46+1` |
| 86 | 173 | 173 divides `2^86+1` |

The Lean candidate presently includes the **general** odd-multiple lemma and checked arithmetic instances d=10 and d=14, rather than all six instances. Additional seeds are in [the exact Python audit](./erdos1052_h2_odd_dyadic_audit.py).

## Second-generation closure of the squarefree prime support

The parent \`FiveSupport.simple_prime\` applies not just to the two
large factors \`2^a+1\` and \`5^e+1\`, but also to the product
\(\prod_{p\in P}(p+1)\) in (E). Hence, **without assuming e odd**, the
squarefree prime support obeys the universal closure:

\[
 p\in P,\quad q\text{ prime},\quad q\ne 2,5,\quad q\mid p+1
 \quad\Longrightarrow\quad q\in P.
\]

The new \`support_closed_under_prime_successors\` Lean candidate
encodes this exact statement. When e is odd, the published
\`no_bad_simple_odd\` theorem prohibits any \`q∈P\` with
\`q%3=2\`. This creates a **two-generation** exclusion:

\[
e\text{ odd},\quad
q\mid 5^d+1,\quad
r\mid q+1,\quad
r\equiv2\pmod3,\quad r\ne 2,5
\quad\Longrightarrow\quad d\nmid e
\]

for each **odd d**, provided q and r are prime, q≠2,5. Proof:
if d|e with both odd, then e=d*t for odd t, so
\`5^d+1 | 5^e+1\` and the support closure forces q and then r into P.

A particularly useful exact certificate is:

\[
9547\mid 5^{43}+1,\qquad 11\mid 9547+1.
\]

Here both numbers are prime, neither is 2 or 5, and \`11%3=2\`.
Consequently the **entire e=43 family is excluded** (in fact
\`43∤e\` for every odd e). This supersedes the earlier, weaker
diagnostic that excluded only e=43 and a=2^k, k≥2.

Other independently verified successor certificates:

| Odd divisor d of e | Prime q dividing 5^d+1 | Forbidden prime r dividing q+1 |
|---:|---:|---:|
| 11 | 67 | 17 |
| 43 | 9547 | 11 |
| 61 | 367 | 23 |
| 97 | 29683 | 41 |
| 107 | 643 | 23 |
| 127 | 2287 | 11 |

The first three d-values have explicit Lean proof candidates; the
remaining ones are independent exact Python certificates pending formalization.
The same argument for \`2^d+1\` gives a≠d*t for odd t:

| d | Prime q dividing 2^d+1 | Forbidden r dividing q+1 |
|---:|---:|---:|
| 18 | 109 | 11 |
| 38 | 229 | 23 |
| 42 | 1429 | 11 |
| 62 | 49477 | 11 |
| 86 | 101653 | 53 |
| 102 | 409 | 41 |
| 118 | 3541 | 11 |

Again d=18 and d=38 are encoded in Lean; the others are finite
arithmetic checks. The finite data and primality checks are reproduced
by \`erdos1052_h2_odd_dyadic_audit.py\`.

**The new closure still does not give a global upper bound for a.**
Many odd e and arbitrarily large a≡2 (mod4) remain after every finite
list of modular obstructions. The original assigned H2 remains open.

**Validation:** The newer successor-closure Lean declarations were also accepted by
an additional pinned user-run Lean check (see 14-lemma status above). Until a complete Lean
build succeeds, this is a mathematical proof with candidate Lean
formalization, not a formally checked theorem.

## Earlier checkpoint: five Lean lemmas verified (superseded by the 14-lemma run)

On 2026-11-29, the owner supplied a local Lean log ending with:

```text
Build completed successfully (8992 jobs).
ERDOS1052_ODD_FIVE_TWO_ADIC_LEAN_KERNEL_ACCEPTED
```

It printed the standard allowed axiom set `[propext, Classical.choice, Quot.sound]`
for each of the following **five** original theorems:

- `exclude_two_exponent_odd_multiple`
- `not_ten_times_odd`
- `not_fourteen_times_odd`
- `odd_five_exponent_forces_vtwo_mod_four`
- `unitary_perfect_odd_five_forces_vtwo_mod_four`

These five are **kernel accepted** in the owner's pinned environment.
The newly added **nine** second-generation successor theorems, including
`support_closed_under_prime_successors` and
`odd_five_exponent_not_divisible_by_43`, were absent from the reported
axiom listing. They are therefore **NOT yet Lean accepted**. The latest
`check_erdos1052_odd_five_local.sh` explicitly audits all 14 declarations.
It now captures the long upstream warning output into
`.oma/erdos1052-parent-build.log` instead of flooding the terminal.

The accompanying Python audit has had a regression fixed: `a=26`,
`a=30`, and `a=34` were incorrectly listed as surviving exponent
examples although they are excluded by known odd-multiple seeds. The
survivor examples are now `2,6,22`, and the excluded values are checked
as a regression test. This **does not** alter the mathematical results.

## Earlier failed recheck: primality recursion depth (subsequently fixed)

A subsequent owner-machine Lean run **pinned the correct parent blob**
`bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, built the parent
successfully, but returned exit code 1 for three new proof obligations:

- Lean source line 249: `Nat.Prime 9547`,
- line 286: `Nat.Prime 367`,
- line 347: `Nat.Prime 229`.

All three errors were specifically `maximum recursion depth has been
reached` inside `by decide`; no counterexample or error in the
general successor closure was reported. All three integers really
are prime. The corresponding finite congruence witnesses were also
rechecked independently.

The research branch was patched at commit
`2c6d9ff220dd6bcae6e443523812fa1cacdeeb49` to use
`by norm_num` for exactly these three primality subgoals, a
certificate-producing tactic specialized to arithmetic prime
statements. The new patch **has not yet been compiled** by the user.
The mathematical claim remains conditional on the subsequent kernel
audit returning success; the five previously accepted lemmas
remain accepted from the earlier log.

The Python audit's complete 13 second-generation q/r seed triples
were revalidated with an independent primality and modular-power
check; all 13 are correct.

## 2026-11-29: all fourteen supplementary Lean lemmas verified

A subsequent user-run validation reported exactly:

\`\`\`text
EXIT_CODE=0
PARENT_BUILD_ACCEPTED
ERDOS1052_ODD_FIVE_TWO_ADIC_LEAN_KERNEL_ACCEPTED
\`\`\`

The checked script \`diagnostics/check_erdos1052_odd_five_local.sh\`
requires the 14 exact named declarations to have valid
\`#print axioms\` outputs, with no axioms beyond
\`propext\`, \`Classical.choice\`, \`Quot.sound\`. It compiles against
the original, SHA-pinned upstream parent (Git blob SHA
\`bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8\`)
and the repo's own pinned Formal Conjectures checkout.

The earlier 5 theorems, plus all 9 new recursive-successor theorems,
including **\`support_closed_under_prime_successors\`** and
**\`odd_five_exponent_not_divisible_by_43\`**, are therefore now
**Lean kernel accepted in the user's pinned environment**. This
includes proofs of the odd-e exclusions \`11∤e\`, \`43∤e\`,
\`61∤e\`, and the dyadic 18-/38-odd-multiple exclusions.

**This is verification of supplementary lemmas, NOT proof of the assigned
\`H2\` and NOT proof that unitary-perfect numbers are finite.**
No official solved-claim PR is warranted until H2's uniform
upper bound on a is proved.

The next work item is an analytic uniform bound on a; finite lists
of modular exclusions do not establish such a bound.

## Limits and validation status — current final checkpoint

The user's pinned Lean validation completed successfully for all
**14 supplementary lemmas**, including the new prime-successor
closure and the \(43\nmid e\) prohibition for odd \(e\).
The official H2 theorem has **not** been proved, and no PR claiming
to solve it has been submitted. The required uniform upper bound
on \(a=v_2(n)\) is still missing. The even-\(e\) branch is also
unresolved by the odd-exponent restrictions.

The finite arithmetic diagnostics leave values such as
\(a=2,6,22\) under certain *limited* local filters. These
are **not** examples of unitary-perfect numbers and must not be
confused with genuine candidate constructions. Finite congruence
exclusions do not bound \(a\) uniformly.

The checked Lean source is
[Erdos1052OddFiveTwoAdic.lean](./Erdos1052OddFiveTwoAdic.lean).
The owner-machine validation procedure is
[check_erdos1052_odd_five_local.sh](./check_erdos1052_odd_five_local.sh).
The validated **supplementary** work can now be shared with other
official team members using the prepared
[DONE collaboration note](./ERDOS1052_H2_VERIFIED_DONE_NOTE.txt).
The note has not been sent to the official desk by this GitHub
repository update; it requires the owner to call
`tools/oma.sh note ID <file>` under their lease.
