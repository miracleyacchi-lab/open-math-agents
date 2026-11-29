# Research checkpoint — Erdős1052 H2 and independent verification

**2026-11-29 JST. Status: official H2 is NOT solved.**

## Exact target
The assigned Left to Solve H2 requires a uniform bound for the
dyadic exponent a=v₂(n) in the residual branch of hypothetical
unitary-perfect numbers with the prime 5 as the sole repeated odd
prime. The original problem asks whether there are finitely many
unitary-perfect numbers. No upper bound A has been proved here.

Under the published ancestor's hypotheses:

```text
(2^a + 1)(5^e + 1) product(p+1; p in P)
 = 2^(a+1) 5^e product(p; p in P)
```

where P is a set of distinct odd primes other than 5.

## Owner-verified before this branch

- Fourteen original supplementary theorem declarations passed pinned
  Lean and checked permitted axiom reports (owner logs).
- The even-five-exponent 94-times-odd auxiliary obstruction
  separately passed owner-machine isolated Lean validation.
- The new pinned Lucas/Pratt version of the **67-divisor** odd-e
  exclusion passed the owner's `check_erdos1052_e67_pinned.sh`,
  with output `ERDOS1052_SIXTYSEVEN_PINNED_LUCAS_KERNEL_ACCEPTED`
  and `EXIT_CODE=0`.
- These results do not entail the complete assigned H2.

## New mathematically derived and integer-audited results on this branch

1. For odd e, p∈P with p≡1 (mod 3) and p≡3 (mod 8) must
   satisfy p≡4 (mod 5); proof: factor-free `u=(p+1)/4` argument.
2. For either parity e, distinct p,r∈P cannot share an odd
   non-5 prime divisor of p+1 and r+1.
3. For either parity e, a **forbidden triangle** is p∈P,
   primes r,q ≠2,5 dividing p+1, plus q dividing r+1.
   It produces a forbidden q² on the balance's LHS.
4. Using the generic odd-multiple deduction with that triangle:
   `e ≠ 68*t, 86*t, 379*t` for any odd t.
5. Using the same triangle *on the dyadic factor*:
   `a ≠ 34*t, 86*t, 758*t` for any odd t,
   **without assuming e odd**. This directly touches the
   unresolved H2 exponent a.
6. Two additional odd-e families:
   `271 ∤ e`, `283 ∤ e`, with elementary prime-successor
   witnesses. The preceding research branch also has four
   exact odd-e witnesses 109,131,173,199.
7. A reproducible bounded scan with p≤100000 and 41≤d≤400
   enumerates 52 exact triangle certificates. These are
   examples of infinite odd-multiple exclusions for fixed d,
   not a global finiteness statement.

## Verification levels: do not conflate them

- Exact numerical scripts confirm primality and modular arithmetic
  for the displayed seeds, including both parity branches.
- The newly extended Lean source contains **28 named theorems**,
  including the 14 previously accepted ones and 14 new *candidates*.
  Every declaration has a `#print axioms` line, and the pinned
  checker audits all 28. The new declarations contain no
  `sorry` or explicit new `axiom` in source.
- **The new 14 declarations have NOT been shown kernel-accepted**.
  A source inspection and script-exit check are not substitutes
  for a successful pinned `lake env lean` and axiom audit.
- At this checkpoint GitHub Actions returned **zero workflow runs**
  for this new branch. No CI status is being claimed.

## Reproduce on owner's Git Bash with pinned Formal Conjectures

```bash
cd ~/open-math-agents
git fetch origin research/erdos1052-local-support-residue-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_odd_five_local.sh > .oma/check-erdos1052-support-residue.sh
bash .oma/check-erdos1052-support-residue.sh > .oma/support-residue-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E 'ACCEPTED|error:|FAILED|Missing Lean|Unexpected axiom' .oma/support-residue-result.txt | tail -70
```

The checker fetches the exact branch source and checks the immutable
pinned upstream parent. A 0 exit and
`ERDOS1052_TWENTYEIGHT_SUPPLEMENTARY_LEMMAS_LEAN_KERNEL_ACCEPTED`
would establish kernel acceptance of these **auxiliary** theorems,
not of H2.

## Remaining decisive gap

There is still no theorem ruling out arbitrarily large
`a=2*(odd)` over all real unitary-perfect configurations in H2.
Finite unions of forbidden odd-multiple families never suffice by
themselves to prove a uniform bound. Research must combine the
exact balance with global support-graph or analytic restrictions.
