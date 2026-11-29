# 2026-11-29 — H2 uniform upper-bound research checkpoint

**No unconditional H2 upper bound has been proved.**

## Original objective
The officially assigned Erdos1052 H2 remains
`∃ A, ∀ admissible unitary-perfect n, v₂(n)≤A`.
The repository's 28 owner-kernel-accepted auxiliary declarations
(14 initial, 5 cross-factor, 9 source-successor) are independent
from the missing quantified conclusion.

## Today's Lean diagnostic
The user ran the pinned three-lemma support generation check:
`PARENT_BUILD_ACCEPTED`, but `EXIT_CODE=1` with errors at
line 68 (`simp`) and line 70 (`omega`).
The parity-mod rewrite in `odd_prime_successor_lt` has been
replaced in parent research branch commit
`b47ae3a015f5afc2321143d059dc39da69c2279a`.
There has been **no owner-confirmed passing rerun**.
Do not mark the 3 support-generation candidates accepted yet.

## New exact root-order theorem
For a supported source root q, q divides 2^a+1 or 5^e+1.
For any odd q prime not dividing b,
`q|b^k+1 ⇒ v₂(ord_q(b))=v₂(k)+1`.
For odd e and a≡2 mod4, each root q must have
`v₂(ord_q(2))=2` or `v₂(ord_q(5))=1`.

The exact standard-library witness
`erdos1052_root_order_barrier_witness.py` exhibits a
34-prime closed, collision-free, odd-e-compatible *LOCAL*
successor forest with `∏(1+1/p)>2`.
It is **not** a unitary-perfect solution: root 1999 cannot
divide either source because `2^333≡5^999≡1 (mod1999)`
with both powers odd.
Thus local forest constraints without source origins cannot
supply a uniform product ceiling below 2.

## Odd-a parity branch and new global lower bounds
For a odd and e even, 3 divides 2^a+1 and is forced into P.
No supported prime may be 2 mod3.
Original H2 congruences give a≡1 mod6; the balance mod3
implies `|P|` is even. A verified recursive finite list of
the first 16 individually eligible primes, plus exact product
comparisons, yields `|P|≥16` for a≥7,e≥41. With the
dyadic budget a≥|P|+1, hence H2 odd-a/e-even implies a≥19.

For a even≥242, e odd≥41, the same envelope gives
`|P|≥16`; the existing odd-e parity equation and accepted
a≠10·odd family show |P| odd, giving `|P|≥17`.

These are **necessary lower bounds**, not the requested
upper bound; the three new odd-a Lean theorem candidates are
not yet kernel accepted.

## Precise conditional solution route
If an absolute **finite** prime set R could be proved to
contain all source roots of all actual H2 numbers, then
their prime supports lie in the finite successor closure C(R),
yielding an EXPLICIT upper bound:

```text
v₂(n)=a≤A_R := sum_{p∈C(R)} v₂(p+1).
```

The missing hypothesis is the **global finite-root theorem**.
The order-profile restrictions alone leave infinitely many
compatible possibilities; a bounded numerical search cannot
establish such a finite R.

## Independent literature caution
Maciejewski arXiv:2605.20475 (May 2026) studies an
auxiliary '3-Higgs' exponent set but explicitly does not prove
unitary-perfect finiteness. A separate research critique
points out a false implication used in the asserted
connection to UPNs:
`q|(p−1) ⇒ q|(p^e+1)` for odd q.
In fact the second remainder is 2 mod q.
The unverified bridge is NOT used anywhere in our exact
prime-successor or root-order deductions.

## Commits, checks, and references
- PR #23: https://github.com/miracleyacchi-lab/open-math-agents/pull/23
  (corrected support-generation proof, still pending owner rerun)
- PR #24: https://github.com/miracleyacchi-lab/open-math-agents/pull/24
  (root-order barrier, exact integer certificate, odd-a proof candidates)
- `diagnostics/erdos1052_small_support_envelope.py`
  (stdlib exact recursive eligible-prime list, rational comparisons)
- `diagnostics/Erdos1052OddTwoModThree.lean`
  (3 new supplementary Lean theorem candidates)
- `diagnostics/check_erdos1052_odd_two_mod_three_pinned.sh`
  (pinned kernel & axiom audit; no success yet)
- `diagnostics/ERDOS1052_2026_HIGGS_PREPRINT_CAVEAT_20261129.md`
  (precise prior-art / logic caveat)

**No official solved-claim submission is justified.**

## User-confirmed pinned Lean kernel acceptance — 2026-11-29

The owner supplied the Git Bash output for the exact pinned checker:

```text
ODD_TWO_EXIT=0
PARENT_BUILD_ACCEPTED
ERDOS1052_ODD_TWO_MOD_THREE_LEMMAS_LEAN_KERNEL_ACCEPTED
```

The checker requires the original upstream parent build, compiles the new
Lean source, rejects `error:` and `sorryAx`, and audits the three
named `#print axioms` reports against the standard permitted axioms.
This **confirms owner-machine Lean acceptance of the three auxiliary
lemmas**, not the official H2 upper-bound conjecture. Earlier statements
in this file saying these lemmas were unverified are historical and
superseded by this checkpoint.
