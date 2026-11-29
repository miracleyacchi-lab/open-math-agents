# Erdős 1052 H2: parity-independent forbidden successor triangles

2026-11-29. **Exact arithmetic checked; NEW Lean lemmas remain unverified
unless the pinned kernel/axiom audit succeeds. H2 is unsolved.**

## Structural theorem, both parities of e

Take the H2 parent balance
`(2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P} p`.
The support `P` consists of distinct odd primes, none equal to 5.
The parent theorem `simple_prime` forbids an odd prime q≠5 with
`q^2` dividing any part of the LHS. The kernel-accepted
`support_closed_under_prime_successors` forces each odd prime
r≠5 dividing `p+1` (p∈P) into P.

**Forbidden triangle:** Let p∈P. If distinct prime r≠2,5 divides
p+1 and prime q≠2,5 divides both p+1 and r+1, the balance is
impossible.

Proof: r∈P by support closure. Since p≠r, the two
different factors (p+1),(r+1) in `prod_{x in P}(x+1)` are
both divisible by q. Their product is divisible by q², contrary
to squarefree odd-prime support. **No assumption on the parity
of e is used.**

This is a deeper second-level *collision* obstruction, distinct
from the earlier prohibition of a single 9 dividing a successor.
It is a finite directed-graph local obstruction on P, not a
bound on `a = v₂(n)`.

## New exact families excluded

Write e=d*t, t odd. Since `5^d+1 | 5^e+1`, every odd
prime p dividing `5^d+1`, p≠5, must belong to P.
A forbidden triangle rooted at p therefore forbids the entire
family of odd multiples of d.

| d | Root p prime with `5^d = -1 (mod p)` | r prime dividing p+1 | q prime dividing p+1 and r+1 |
|---:|---:|---:|---:|
| 68 | 137 | 23 | 3 |
| 86 | 173 | 29 | 3 |
| 379 | 4549 | 13 | 7 |

Detailed exact witnesses:
- 137+1=138=2·3·23 and 23+1=24, divisible by 3.
- 173+1=174=2·3·29 and 29+1=30, divisible by 3.
- 4549+1=4550=2·5²·7·13 and 13+1=14, divisible by 7.

Hence **e≠68t, e≠86t, e≠379t for every odd t**, under
the exact parent conditions. Unlike the previously verified odd-e
restrictions, e=68t and e=86t are even exponent families.

## Reproduction

```bash
python3 -I -X utf8 diagnostics/erdos1052_triangle_seeds.py
bash diagnostics/check_erdos1052_odd_five_local.sh
```

The new Lean source contains a generic no-shared-successor lemma,
a generic forbidden-triangle lemma, a generic odd-multiple
exclusion lemma, and three finite instantiations.
The pinned formal check is still needed before claiming kernel acceptance.

This is not a proof of the original assigned H2; no uniform
constant A with v₂(n)≤A has been obtained.
