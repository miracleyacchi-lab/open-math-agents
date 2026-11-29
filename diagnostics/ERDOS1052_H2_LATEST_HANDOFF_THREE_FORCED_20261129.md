# Erdős1052 H2 — final research handoff: prime 3 forced, 2026-11-29

**Original H2 is not solved.** The remaining target remains
`∃ A, ∀ n with the exact original residual hypotheses,
v₂(n)≤A`. Do not interpret any conditional prime-support
bound or low-exponent exclusion as this global conclusion.

## Newest substantial theorem

For any a≥1, e≥2, and finite distinct odd-prime set
P⊆odd primes\{5} satisfying the unchanged
unitary-perfect identity

```text
(2^a+1)(5^e+1)∏(p+1)=2^(a+1)5^e∏p,
```

**3∈P is mathematically necessary**. This eliminates
the ENTIRE 3-free subbranch of the original H2.

### Proof/certificate, with only B=128

Assume 3∉P. Both a and e must be even, and all
p∈P are 1 mod3. Recursive successor closure,
squarefree support and unique predecessors imply
`P∩[1,128]⊆{7,13,19,31,37,61,73,79,103,127}`.
The exact product of these ten small candidates is
`6710886400/4601725747`.

All large supported prime paths either enter the
small prefix (reciprocal ancestor bound ≤5/32),
or end in a large leaf `2^k5^t−1` with k+t odd
(smooth-leaf bound 499/7200). Hence

```text
Σ_{p∈P,p>128}1/p ≤203/900,
F(P)=∏(1+1/p) ≤6039797760000/3207402845659
                  ≈1.88308050177559.
```

But if a even≥6,e even≥2 the balance demands
`F(P)≥320/169≈1.89349112426`, impossible.
a=4 forces 17≡2 mod3 into P, hence 3, impossible;
a=2 has |P|≤2 by the exact dyadic budget,
so `F(P)≤16/13<20/13≤F(2,e)`, impossible.

This proof is human-checkable with exact fractions,
ten small primes and five elementary geometric-series
terms, independent of the earlier 100-million count.

## Parity completion and negative controls

In the both-even branch, 3 divides neither source
`2^a+1` nor `5^e+1`. Hence its unique supported
predecessor b is 2 mod3; all other supported primes
except 3,b are 1 mod3. This yields

```text
b mod9 is 2 or 5;
|P| even iff b≡2 mod9;
b divides 2^a+1 iff v5(2^a+1) is even.
```

If v5(2^a+1) is odd, b is a nonsource with a
larger good-mod3 predecessor. The known fifth
unitary-perfect number (a=18,e=4) has b=11,
a 109→11→3 path and |P|=10, a positive control.

**Important correction:** the plain source numbers
a=14 and e=8 are NOT admissible controls because
2^14+1=5·29·113 and 5^8+1=2·17·11489
each have two distinct prime divisors 2 mod3.
Under the actual unitary-perfect balance, the
already-proved no_pair_bad excludes these seed
families. The independently validated control
script now marks them as negative, not positive.
A general two-bad-source Lean candidate extends
a=14*(odd) exclusion to every e parity.

## Verification status

**Previously accepted on owner's pinned Lean:** 34 main
supplementary theorems in groups 14+5+9+3+3, plus
separate e=67 and e=94 certificates.

**New research PR #27:** seven additional auxiliary
Lean declarations, source-code and standard-axiom checks
present, **not kernel-accepted yet**. The exact
cutoff-128 global mathematical theorem has not yet
been formalized in Lean. GitHub Actions has no
confirmed completed run for this new branch.

One-command reproduction from the owner's main checkout:

```bash
cd ~/open-math-agents
git fetch origin research/erdos1052-three-forced-cutoff128-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_three_forced_bundle.sh > .oma/check-erdos1052-three-bundle.sh
bash .oma/check-erdos1052-three-bundle.sh > .oma/erdos1052-three-bundle-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E 'ACCEPTED|error:|FAILED|MISSING|NOT_ACCEPTED' .oma/erdos1052-three-bundle-result.txt | tail -80
```

The bundle first runs two exact Python integer
certificates, then the pinned seven-theorem Lean
axiom audit. An exit code 0 and
`ERDOS1052_THREE_SUPPORT_RIGIDITY_SEVEN_LEMMAS_LEAN_KERNEL_ACCEPTED`
would accept the **seven auxiliary Lean lemmas only**.

## Remaining decisive task

The new result says every H2 hypothetical solution
contains 3, but it does NOT exclude any of the
remaining 3-divisible parity branches or bound a.
The global root-order/source-exponent compatibility
problem, including possible prime parents beyond
a finite cutoff, is still required to derive a
uniform H2 upper bound. No official solved-claim
PR is warranted.

## Owner-machine independent verification accepted (2026-11-29)

The user executed the exact branch-pinned bundle on their Windows Git
Bash checkout, with this reported output:

```text
EXIT_CODE=0
ERDOS1052_THREE_MUST_DIVIDE_SOLE_REPEATED_FIVE_UNITARY_PERFECT_CERTIFICATE_ACCEPTED
EVEN_EVEN_THREE_PREDECESSOR_ARITHMETIC_CONTROLS_ACCEPTED
ERDOS1052_THREE_SUPPORT_RIGIDITY_SEVEN_LEMMAS_LEAN_KERNEL_ACCEPTED
ALL_THREE_FORCED_AUXILIARY_VALIDATION_STEPS_ACCEPTED
```

Thus the cutoff128 integer certificate and both-even arithmetic
controls were independently executed, AND the **seven named
auxiliary Lean theorems were accepted by the pinned Lean kernel**
with the checker verifying their named `#print axioms` reports.

**Scope distinction remains:** this does not yet amount to a Lean
formalization of the ENTIRE general cutoff-128 theorem that
3 must divide n. It does not imply H2, which requires an
absolute upper bound on a=v₂(n). Earlier statements describing
the seven auxiliary theorems as awaiting kernel validation
are superseded by this user-supplied run.
