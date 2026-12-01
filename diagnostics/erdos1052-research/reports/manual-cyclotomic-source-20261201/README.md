# Erdős 1052: source-order and cyclotomic budget results (manual report, 2026-12-01 JST)

Original target (unchanged): `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
Status: **OPEN**. All statements below are conditional on exact balance and complete unique ordinary-prime supply. These are **M** (paper deductions) and **C** (integer certificates), not new Lean-kernel acceptances or official Left to Solve submissions. They must not be confused with the R2 reduction's two open children.

## Common model
Positive a,e and a finite set P of distinct primes other than 2,5 satisfy

    (2^a+1)(5^e+1) prod_(p in P) (p+1) = 2^(a+1) 5^e prod_(p in P) p.

Every ordinary prime on the left occurs at most once, hence every ordinary child of p is in P, all ordinary descendants decrease, ordinary prime squares cannot be supplied, and two parents or sources cannot supply the same ordinary prime.

## M: unconditional source-order lemma (within exact balance)
For b=2 or 5, write n=2^v u with u odd, and let q be an odd prime not dividing b. Then

    q | b^n+1  iff  ord_q(b) = 2^(v+1) t for some odd t | u.

This is an equality of multiplicative orders; it needs no Zsigmondy existence theorem. In the parity branch where one source already supplies 3, a forced ordinary descendant q=3 a second time, an ordinary prime congruent to 2 (mod 3) other than 3, an ordinary prime square, or a repeated ordinary supply excludes every exponent satisfying the associated divisor condition.

## M: all odd-exponent source factors
When b^n+1 (b in {2,5}) is the source supplying 3 exactly once, with n odd, every prime factor of n is 1 (mod 3). To see this, 3|n would give a square of 3 in the source; if a prime r=2 (mod 3) divides n, then Q_r(b)=(b^r+1)/(b+1) is 2 (mod 3) but 3-free and composed of distinct permitted ordinary primes all 1 (mod 3), a contradiction.

In particular if e is odd: a=2d with d odd; 5|d would force 41 | (2^a+1), impossible since 41=2 (mod 3). Consequently 5 does not divide d and v5(2^a+1)=1, without assuming exactly two binary-source roots.

## M: necessary source budgets (not exponent caps)
If a is odd (and e even), complete supply and the cyclotomic congruence Phi_(2t)(2)=3 mod 8 for squarefree odd t>1 force

    e >= 2^omega(a).

If e is odd, let a=2d, d odd, and let

    M = (2^omega(d)-1) + sum_(p | e, p=3 mod 4) v_p(e).

Then cyclotomic source packets force M pairwise different depth-one critical vertices (leaf or interior vertex with smooth multiplier other than 2). The valuation budgets imply

    a >= tau(e)+tau(d)+2M,
    a+e >= tau(e)+tau(d)+3M+1.

Here omega counts distinct prime factors and tau counts positive divisors. The deductions are written as M, supported by two independent integer regression programs; they do not imply bounded a or L=>K.

## M/C: bounded finite certificates for infinite excluded exponent families
From the multiplicative-order lemma, exact ordinary descendants of selected small forcing primes were checked to yield contradictions applicable to whole infinite divisor families. Earlier 23 valuation classes, an additional 19 classes, and 137 divisor-qualified certificates were recorded for Aurifeuillean S prime cases. A separate **source-direct** program removes the primality-of-S restriction and treats both b=2 and b=5 and even-e branches.

Independent standard-Python checks included 410 minimal exclusion certificates for checked layers, recursive Lucas–Pratt certificates for 97 primes, and 16 additional large prime divisors (8 on each of two odd-exponent sides). Conditional conclusions reported for exact balance: odd e>1 implies all prime factors of e >=73; odd a>1 implies all prime factors of a >=127. These are restrictions on the prime factors, not upper bounds on the exponents. A previous certificate for 67|e was rerun and is not counted as new.

Verification reproduced on 2026-12-01: `bash RUN.sh` in the saved source-general archive returned 0 with `ALL_CERTIFICATES_VERIFIED_NO_H2_SOLVED_CLAIM`; `bash RUN.sh` in the source-budget archive also returned 0. No new Lean compile, upstream checker or official H2 CI was run for these papers. The source direct algorithm uses trial division, exact orders, explicit parent-child divisibility and Pratt certificates, not probable-prime acceptance alone.

## Exact local archived evidence
Archive files are maintained in the ChatGPT conversation/library; the binary ZIP contents have **not** been pushed to this GitHub branch.

- `e1052_cyclotomic_sieve_20261201.zip`, SHA256 `b7ea6c78f9ecfc4e3992c806b6c39ee7d5211def86d21eb1a9382620ea448229`.
- `erdos1052_general_order_proof_20261201.zip`, SHA256 `6b9fd06c367a9b5f0e941129a2f82da6b0727cd2d9dc412c4a5be1954f3988bf`.
- `e1052_source_general_20261201.zip`, SHA256 `b689693fc84acc9c96f095a6375a45cd2a617ff0266feac25a4c8b9a31cd4dc7`.
- `e1052_theory_1201.zip`, SHA256 `5a349ee4776ef09dc39d9ec75d6ab8ee65afd0005f1ae68d73bd0a95c469adb8`.

## Other manual developments noted, not republished as formally accepted
Earlier manual work included rational-gap/finite-forest theorems (`math_next.zip`), paper ESS source compactness and unit-slice restrictions (`math_more.zip`, `math_src.zip`), two-root dyadic-tail bounds of 28 and 9 (`math_tail.zip`, `math9.zip`), and a root-branch bound of 4 and a conditional one-leaf five-cost bound (`math10.zip`). The reported auxiliary Lean successes do **not** certify these whole paper reductions or the original H2. The complete source documents are retained in the corresponding archives; those are not reconstructed here or claimed to be uploaded.

## Outstanding
Prove a uniform absolute upper bound on a under the exact original H2 hypotheses (including even e), or prove bounded total leaves => bounded interior exceptions and bounded total leaves. The prime-factor lower bounds above still allow arbitrarily large prime factors with bounded omega, tau and M. Also independently recheck any proposed new general implications before assigning K or publishing a one-file formal submission.
