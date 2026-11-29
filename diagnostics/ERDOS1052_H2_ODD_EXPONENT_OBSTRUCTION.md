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

## Limits and validation status

This result does **not** prove the assigned H2: `a=4k+2` remains unbounded, and even `e` is not handled by this particular implication. The modular arithmetic filters alone are not expected to bound the entire 2-adic valuation. For example `a=2,6,18,22,38,54` avoid the listed new odd-multiple seed exclusions (these are only hypothetical exponent patterns, NOT examples of unitary-perfect numbers).

[Lean proof candidate](./Erdos1052OddFiveTwoAdic.lean) uses exactly the published parent `FiveSupport`, `FiveExponent`, and `kernel_balance_one` declarations and no new axioms or `sorry`. It has **NOT** yet been compiled by the pinned Lean kernel and must not be described as formally accepted. A reproducible owner-machine validator is [check_erdos1052_odd_five_local.sh](./check_erdos1052_odd_five_local.sh); it pins the upstream parent SHA and checks the Lean axiom reports. No full-H2 PR has been submitted.

Official collaboration note prepared: [ERDOS1052_H2_TEAM_NOTE.txt](./ERDOS1052_H2_TEAM_NOTE.txt). It is tagged `TAKING` rather than `DONE` until the Lean proof passes and the global bound is addressed.
