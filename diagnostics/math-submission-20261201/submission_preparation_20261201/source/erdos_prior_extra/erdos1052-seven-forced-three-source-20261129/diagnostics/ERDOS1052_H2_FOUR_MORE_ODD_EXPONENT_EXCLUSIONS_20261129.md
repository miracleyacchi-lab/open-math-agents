# Erdős 1052 H2: additional exact odd-exponent exclusions (2026-11-29)

Status: independent **integer certificates and mathematical deductions**; this file is **not** a Lean kernel acceptance report and **does not solve the official H2**.

## Assumptions and inherited lemma

Under the parent unitary-perfect balance, write
`n = 2^a * 5^e * ∏(p ∈ P) p`, with every `p ∈ P` a distinct odd prime different from 5, and `e` odd.

The already kernel-checked `exclude_odd_five_multiple_of_seed` says:
if `q,r` are primes other than 2 and 5, `q | 5^d+1`,
`r | q+1`, and `r mod 3 = 2`, then `e ≠ d*t` for every odd `t`.
This uses the squarefree-support closure and the existing
`no_bad_simple_odd` result. Hence for **odd** `e` and **odd** `d`,
`d ∤ e`.

## New exact witnesses

| d | q | r | Exact checks |
|---:|---:|---:|---|
| 109 | 19403 | 11 | `5^109 ≡ -1 (mod 19403)`; `19404=11*1764` |
| 131 | 263 | 11 | `5^131 ≡ -1 (mod 263)`; `264=11*24` |
| 173 | 347 | 29 | `5^173 ≡ -1 (mod 347)`; `348=29*12` |
| 199 | 2389 | 239 | `5^199 ≡ -1 (mod 2389)`; `2390=239*10` |

All q,r in this table are prime and r%3=2. The explicit finite
divisibilities and primality claims can be checked with the attached
Python stdlib script, using exact modular exponentiation and trial
division up to the integer square root.

**Conclusion:** Under the parent H2 assumptions with odd e,
`109 ∤ e`, `131 ∤ e`, `173 ∤ e`, `199 ∤ e`.
Each assertion removes **all** odd multiples, not just a single e.

Proof: suppose d|e, write e=d*t. Since d and e are odd, t is odd;
thus `5^d+1 | 5^e+1`. Because q divides this factor, squarefree
support closure forces q into P. As r divides q+1, it forces r into P,
but r%3=2 contradicts the established odd-e support prohibition.

## What is and is not achieved

These are four new infinite classes of impossible *odd* five-exponents.
They are useful additions to the proof ledger, not a uniform bound
on `a=v_2(n)`. They do not address even e or prove Erdős 1052.
Before asserting formal acceptance, add dedicated Lean declarations
specializing the kernel-checked general seed theorem and run the pinned
official checker. Avoid declaring the official H2 solved.
