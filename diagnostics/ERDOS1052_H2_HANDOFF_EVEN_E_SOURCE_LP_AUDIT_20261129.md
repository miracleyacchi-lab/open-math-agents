# Erdős 1052 H2 — latest exact even-e source audit handoff (2026-11-29 JST)

**OFFICIAL H2 remains UNPROVED.** Goal: `∃A ∀n` under the exact
published H2 residual conditions, `v₂(n)=a≤A`. This branch has
not established any such global upper bound.

## Previously verified work

- Owner-pinned Lean checks succeeded for 41 primary supplementary
  lemmas, in groups 14+5+9+3+3+7. Separate e67/e94
  acceptance is outside this count.
- Draft PR #29: owner independently executed all three
  EXACT arithmetic certificates (92-root rational dual,
  47-prime common exponent near-miss, 160 fixed-pair
  two-budget equivalence) with `EXIT_CODE=0`,
  `ALL_THREE_EXACT_RESEARCH_CERTIFICATES_ACCEPTED`.
  No new Lean theorem is claimed by that checker.
- The full uniform prime reciprocal tail bound beyond
  10^8 has been computer-assisted exactly derived,
  `Σ_{p∈P,p>10^8}1/p ≤1816920646113/819200000000000<1/450`,
  conditional on the original prime-support graph.
  This still leaves the normalized finite-prefix gap UNPROVED.

## Uploaded "LP solves H2" text — mathematical audit

The externally provided explanatory text is NOT a proof.
It claims 13 divides `5^e+1` for all even e, but
`13 | 5^e+1 iff e≡2 mod4`; e=4 gives
`5^4+1=626=2·313`. The original `8∤e`
splits even e into e=2·odd and e=4·odd.
The quoted LP code neither fixes the mandatory
source q13 nor changes its successor capacity from
one to zero. It also eliminates all p≡2 mod3,
which is INVALID for even a/e-even true supports:
the known fifth unitary-perfect number has
a=18,e=4 and the required unique b=11≡2 mod3.

The quoted floating LP 1.981766... is not a
rational dual certificate, and a finite prefix bound
at 10^6 cannot simply be applied to the H2
1e8 threshold. The exact known uniform tail
upper bound at B=10^6 is
`617869221/51200000000≈0.01206775822`,
so the quoted LP decimal times the allowed tail
factor is >2.0059, not below 1.995564.

### New exact LOCAL binary countermodels
A deterministic standard-library verifier provides
TWO finite 0/1 support sets with p≤10^6,
including ALL odd-prime descendants, respecting
single-parent successor use, and requiring the
appropriate source q with zero selected predecessors:

- 66-prime e≡4mod8, a odd mock: forced roots
  3 and 313, all other p≡1mod3,
  **exact support product≈2.002580137>2**.
- 70-prime e≡2mod4, a even mock: source13,
  3 supplied by the UNIQUE bad-mod3 predecessor
  b=11, **exact support product≈2.215111858>2**.

Full exact products and parent factors are in
`diagnostics/erdos1052_corrected_even_e_lp_countermodels.py`.
These sets are **NOT unitary-perfect numbers**
(the actual huge source factors and 2/5-adic
budgets are not satisfied). They rigorously
disprove the proposed LOCAL LP upper bound,
not the original Erdős conjecture.

## New mathematically exact infinite exclusions

For any positive odd t and any even e with
`8∤e`, the exact balance rules out

```text
a=750*t  OR  a=778*t.
```

Break into e=2·odd and e=4·odd:

- a=750·odd, e=2·odd: source13 divides BOTH
  `2^a+1` and `5^e+1`.
- a=750·odd, e=4·odd: 3001 divides
  `2^a+1` and 79 divides 3001+1;
  five source 313 forces 313→157→79, so
  the successor 79 occurs twice.
- a=778·odd, e=2·odd: prime 51349 divides
  `2^a+1`, 13 divides 51349+1 and
  `5^e+1`, creating source/successor overlap.
- a=778·odd, e=4·odd: same p=51349
  supplies 79 through p+1 while the
  313→157→79 path supplies a second 79.

All primes are trial-division proven, with
exact modular pow checks. Examples with
DISPLAYED original H2 exponent-only filters
satisfied but the balance impossible include
`(a,e)=(750,44),(750,46),(778,44),(778,46)`.
A previously displayed e=42 example was
INVALID for H2 since e%12=6 is forbidden;
the replacement e=46 is correct.

## New proof candidates and reproduction

- `diagnostics/Erdos1052EvenFiveSourceBranches.lean`
  contains **9 named Lean candidate declarations**:
  no double source prime; no five-source successor
  overlap; no shared successor; four seed-specific
  e=2·odd/e=4·odd exclusions; two theorems combining
  these branches under `Even e ∧ ¬8∣e`.
  Every named theorem has a `#print axioms` report,
  and the source contains no explicit `sorry`.
- `diagnostics/check_erdos1052_even_five_sources_pinned.sh`
  compiles the exact immutable upstream ancestor
  and audits all nine theorem axiom reports.
- `diagnostics/check_erdos1052_even_e_source_bundle.sh`
  runs three exact Python certificates then
  the pinned nine-theorem Lean audit.
- A dedicated arithmetic GitHub Actions workflow
  is configured. No Actions run or new Lean kernel
  success has yet been confirmed.

To run from the owner's Windows Git Bash checkout:

```bash
cd ~/open-math-agents
git fetch origin research/erdos1052-even-e-source-successor-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_even_e_source_bundle.sh > .oma/check-e1052-even-e.sh
bash .oma/check-e1052-even-e.sh > .oma/e1052-even-e-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E 'ACCEPTED|error:|FAILED|MISSING|NOT_ACCEPTED' .oma/e1052-even-e-result.txt | tail -90
```

If `EXIT_CODE=0` and
`ERDOS1052_EVEN_FIVE_SOURCE_NINE_LEMMAS_LEAN_KERNEL_ACCEPTED`
are reported, the NINE auxiliary declarations are
pinned-Lean accepted; the original H2 upper-bound
goal will STILL BE OPEN.

## Correct next research priority

A proven global normalized abundance gap must
enforce ALL source prime divisors, no ordinary
prime double ownership, exact 2- and 5-adic
successor budgets, and possible external
predecessors simultaneously. Finite local
source masks and floating LP optima alone
cannot establish such a gap.

Research-only Draft PR:
https://github.com/miracleyacchi-lab/open-math-agents/pull/30

## Owner-confirmed nine-lemma Lean acceptance — 2026-11-29 JST

The repository owner executed the exact branch-pinned bundle on Git Bash.
Its **actual supplied output** included:

```text
EXIT_CODE=0
EVEN_E_H2_SOURCE_CLASS_AND_NEW_COLLISION_FAMILIES_ACCEPTED
TWO_EVEN_E_SOURCE_AWARE_LOCAL_LP_COUNTERMODELS_ACCEPTED
ERDOS1052_EVEN_FIVE_SOURCE_NINE_LEMMAS_LEAN_KERNEL_ACCEPTED
ERDOS1052_EVEN_E_SOURCE_CERTIFICATES_AND_NINE_LEMMAS_ACCEPTED
```

The full branch-pinned script runs the exact arithmetic auditors, then
compiles the immutable original ancestor with the isolated auxiliary
Lean file and audits all NINE named declarations' standard axiom
reports. Thus **nine auxiliary Lean declarations are now
owner-machine kernel-accepted**, bringing the five main previously
accepted auxiliary groups (14+5+9+3+3+7) plus this new nine to
**50 named auxiliary declarations** in those groups.

The formal verification does NOT prove the original H2 uniform bound.
The local 66/70-prime forests are demonstrably NOT unitary-perfect
numbers; their accepted exact arithmetic audits show why the proposed
local LP strategy is not sufficient. Earlier references to awaiting
Lean acceptance for this nine-declaration file are historical and
are superseded by this report.
