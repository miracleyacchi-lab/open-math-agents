# H2 research handoff: normalized gap and new low odd-a certificates (2026-11-29)

**Status: original Erdős 1052 H2 is OPEN.** Its exact target is a
UNIFORM bound for a=v₂(n) across all n satisfying the original
sole-repeated-odd-prime-5 H2 hypotheses. No such bound has been proved.

## Owner-accepted formalized components (41 primary auxiliary lemmas)

- 14 original odd-five support and exponent lemmas: pinned Lean accepted.
- 5 cross-factor coprimality lemmas: pinned Lean accepted (PR #18).
- 9 source-successor lemmas: pinned Lean accepted (PR #19).
- 3 exact support-generation lemmas: pinned Lean accepted after fix (PR #23).
- 3 odd-a mod-three lemmas: pinned Lean accepted (PR #24).
- 7 three-support rigidity lemmas: pinned Lean accepted (PR #27).
- Additional e=67 and e=94 kernel-accepted exclusions separate,
  not counted in the 41.

The complete cutoff-128 mathematical proof that 3 must divide n
has a user-verified standard-library integer certificate, but
has not been formalized in a single Lean-kernel theorem.

## New exact mathematical equivalence (PR #28)

Let H(P,e)=(1+5^-e)∏_{p∈P}(1+1/p). The unchanged unitary-perfect
balance gives the exact identity

```text
H(P,e) = 2-2/(2^a+1).
```

Uniform a≤A is EQUIVALENT to a uniform strictly positive H-gap
`H(P,e)≤2-δ`. This removes the extraneous 5^41 threshold in
unnormalized gap discussions.

From the already mathematically justified and independently
100-million-sieve-audited full reciprocal tail β
`=1816920646113/819200000000000`, define

```text
B=10^8;  K=2(1-β)=817383079353887/409600000000000.
H_B=(1+5^-e)∏_{p≤B,p∈P}(1+1/p).
```

**Still-unproved finite-prefix conjectural bound**:
For all ACTUAL H2 supports, `H_B≤K-ε`
for some ε>0.

If true, `2^a≤2(1-β)/ε−1`.
In particular ε=10^-8 would imply a≤27.

Even a≤26 are excluded by prior independently checked
360-case finite arithmetic certificates under e≥41, 8∤e.
The only odd a≤27 allowed by the original H2 congruences
are 1,7,13,19,25. Explicit exact source-successor
arithmetic excludes all five. New instances:
- a=19: 3·174763=2^19+1; 43691 prime divides
  174763+1, and 43691≡2 mod3, so a second 3 appears.
- a=25: 11 divides 2^25+1, 11≡2 mod3, again a second 3.

Therefore proving the **unproved** ε=10^-8 prefix gap
would make the H2 branch empty. No such inequality has
been proved, and finite-root screening alone does not
suffice because small primes may have external predecessors.

## New validation artifacts — pending pinned kernel

- `diagnostics/ERDOS1052_NORMALIZED_GAP_EQUIVALENCE_20261129.md`
  (complete mathematical argument; prior art Graham 1989)
- `diagnostics/erdos1052_normalized_gap_criterion.py`
  (exact fractions & primality; independently locally verified)
- `diagnostics/Erdos1052NormalizedGapAndLowOdd.lean`
  (7 new auxiliary candidate theorems, including odd-multiple a19/a25, not yet Lean accepted)
- `diagnostics/check_erdos1052_normalized_gap_pinned.sh`
  (isolated immutable parent compilation, seven axiom audits)
- `diagnostics/check_erdos1052_normalized_gap_bundle.sh`
  (one-command Git Bash owner-machine arithmetic+Lean seven-lemma suite)
- Research-only draft PR #28.

## Next decisive mathematical issue

A universal upper estimate for the normalized product over the
ACTUAL finite prefix [1,10^8], accounting simultaneously for:
- source-root multiplicative orders of 2 and 5;
- all original H2 exponent constraints;
- strict unique-predecessor support forest, INCLUDING
  possible predecessors >10^8.

The 40-prime local mock forest in PR #25 has product >2
but violates these global constraints. Thus naive local
finite optimizations do not prove any such prefix bound.
No official solved claim or upper-bound theorem submission
is justified at this checkpoint.

## Supplementary infinite-family strengthening (added after initial draft)

The exact a=19 and a=25 small-odd obstructions extend to
**all odd multiples** `a=19*t` and `a=25*t` with odd t,
for ANY parity of e, using
`2^d+1 | 2^(d*t)+1` for odd t.

Two new Lean candidate declarations have been added, and
the isolated checker now audits **seven** total candidates:
`no_odd_multiple_two_exponent_nineteen`,
`no_odd_multiple_two_exponent_twentyfive`.
The fixed-prime modular regressions were independently run
in exact integer arithmetic (t=1,3,5,7,11).
**The seven new candidate declarations are NOT YET
owner-machine pinned Lean accepted**.
