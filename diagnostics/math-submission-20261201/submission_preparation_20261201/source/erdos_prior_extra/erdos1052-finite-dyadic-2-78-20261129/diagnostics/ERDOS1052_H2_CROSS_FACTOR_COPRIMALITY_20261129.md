# Erdős1052 H2 — cross-factor coprimality and forbidden exponent pairs

**Date:** 2026-11-29. **Status:** universal mathematical consequence
of the published parent balance, three exact integer certificates,
and an isolated *candidate* Lean formalization. The new file has NOT
been shown accepted by the pinned Lean kernel. This does **not**
prove the assigned H2 uniform upper bound for a=v₂(n).

## Assumptions and parent

For the hypothetical unitary-perfect number in the residual branch,
write `n=2^a 5^e ∏_{p∈P}p`, with a>0, all p distinct odd primes
different from 5. The merged ancestor establishes the exact identity

```text
(2^a+1)(1+5^e)∏(p+1) = 2^(a+1)5^e∏p.    (E)
```

Its formally proved `FiveSupport.simple_prime` ensures:
whenever an odd prime q≠5 divides a factor F in the LHS,
q² cannot divide that same F. This uses the prime support on
the RHS being squarefree outside 2 and 5.

## General theorem: gcd = 1

**Claim:** `gcd(2^a+1, 5^e+1)=1` for a>0.

Proof: suppose a prime q divides both factors. Since a>0,
2^a+1 is odd, so q≠2. Since `5^e+1 ≡ 1 (mod 5)`,
q≠5. Therefore q² divides the LHS of (E), while the RHS
has at most a single copy of q. Contradiction.

Note that a=0 would make 2^a+1 even, so the hypothesis a>0
is essential for this precise gcd assertion. The formal Lean
`no_common_odd_prime_two_five` theorem does not even need
a>0: it excludes any common prime **other than** 2 and 5.

## Infinite Cartesian-product exclusions

For odd t and u,
`x^d+1 | x^(d*t)+1`. Thus if one odd prime q≠5 satisfies

```text
2^d ≡ -1 (mod q)  and  5^f ≡ -1 (mod q),
```

the entire simultaneous family `a=d*t, e=f*u` is forbidden.

Three exact numerical witnesses (all q prime):

| q | d for a | f for e | Verifiable modular conditions |
|---:|---:|---:|---|
| 13 | 6 | 2 | `2^6 ≡ 5^2 ≡ -1 mod 13` |
| 313 | 78 | 4 | `2^78 ≡ 5^4 ≡ -1 mod 313` |
| 2953 | 246 | 164 | `2^246 ≡ 5^164 ≡ -1 mod 2953` |

For concreteness, the three **individual simultaneous pairs**
`(a,e)=(6,46), (78,44), (246,164)` satisfy the *displayed*
finite exponent filters in the original H2 research ledger:
`a≡2 mod4`, `a mod6 ∉{3,5}`, `a mod10≠5`,
`a mod14≠7`, `e≥41`, `8∤e`, and
`e mod(2h)≠h` for every h in the displayed forbidden set.
They nonetheless violate the proven-in-mathematics cross-factor
coprimality. **This is not a claim that they satisfy all other H2
support conditions or that such numbers exist.** The integer
audit checks these examples explicitly.

The q=13 and q=313 pairs affect **even-five-exponent** cases
otherwise not addressed by the published odd-e restriction.
All three a seeds satisfy a≡2 mod4, and all three f seeds
satisfy 8∤f. These arithmetic facts do NOT imply that actual
solutions otherwise exist.

## Bounded systematic discovery (not an infinite classification)

The self-contained Python script
`diagnostics/erdos1052_cross_factor_coprimality_audit.py`
uses prime factorization of the exact group order q-1 to calculate
`ord_q(2)` and `ord_q(5)` for primes q in [7,40000].
It records q if both orders are even, d=ord_q(2)/2 and
f=ord_q(5)/2 are ≤400, d≡2 mod4, 8∤f, and f avoids
the *displayed* older e residue exclusions.

Under exactly these artificial finite filters, there are
20 seed triples including the 3 named witnesses. These are
not necessarily new independent families, and the scan
does not check every other condition of official H2.

## Pinned-Lean isolation

To isolate these five new auxiliary proof candidates from the
fourteen other unverified additions on the previous branch,
use the standalone source:

- `diagnostics/Erdos1052CrossFactorCoprime.lean`
- `diagnostics/check_erdos1052_cross_factor_pinned.sh`

The script pins the upstream parent source and Mathlib version
exactly as used by earlier owner-machine accepted supplementary
lemmas. It checks five named `#print axioms` reports, permitting
only `propext`, `Classical.choice`, and `Quot.sound`.

To run in the owner's Git Bash environment:

```bash
cd ~/open-math-agents
git fetch origin research/erdos1052-cross-factor-coprimality-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_cross_factor_pinned.sh > .oma/check-erdos1052-cross-factor.sh
bash .oma/check-erdos1052-cross-factor.sh > .oma/cross-factor-pinned-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E "ACCEPTED|error:|FAILED|Missing Lean|Unexpected axiom" .oma/cross-factor-pinned-result.txt | tail -80
```

The required success marker is
`ERDOS1052_CROSS_FACTOR_FIVE_LEMMAS_LEAN_KERNEL_ACCEPTED`.
**Do not claim this marker until the real pinned check exits 0.**

## Remaining gap

This new theorem forbids an infinite union of exponent **pairs**,
not unbounded a uniformly: there remain arbitrarily large
combinations without one of the displayed collisions. To solve H2
one must prove the existence of a universal A such that a≤A for
every actual unitary-perfect number in the assigned branch.

## Owner's pinned Lean verification — successful (2026-11-29)

The repository owner ran the exact isolated script
`check_erdos1052_cross_factor_pinned.sh` using the pinned
Formal Conjectures environment on Windows Git Bash. The reported output:

```text
EXIT_CODE=0
PARENT_BUILD_ACCEPTED
ERDOS1052_CROSS_FACTOR_FIVE_LEMMAS_LEAN_KERNEL_ACCEPTED
```

The script requires all FIVE named theorem axiom reports with no nonstandard
axioms. This confirms **auxiliary** kernel acceptance of the standalone
cross-factor file on the owner's machine. It does **not** imply
that H2 or Erdős 1052 as a whole has been solved. GitHub Actions
had no completed run for this research branch at the last lookup;
the acceptance source here is the supplied owner-machine output.
