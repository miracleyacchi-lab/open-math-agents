# Erdős 1052 H2 — exhaustive parity/source classification after the forced-3 theorem

Research checkpoint, 2026-11-29 JST. **The original H2 uniform
upper bound on a=v₂(n) is still OPEN.** This summary cleanly
separates source-origin, residue and parity requirements.

Let `n=2^a5^e∏_{p∈P}p` satisfy the unchanged
unitary-perfect balance, with P distinct odd primes ≠5,
a≥1, e≥2. The exact cutoff-128 theorem in the accompanying
research branch forces **3∈P for all parity cases**.
The 3-source statements for odd exponents were also known
from earlier accepted Lean supplementary lemmas.

| a parity | e parity | source of 3 | support restriction | status |
|---|---|---|---|---|
| odd | odd | both 2^a+1 and 5^e+1 | 3² divides sources | IMPOSSIBLE (accepted ancestor) |
| odd | even | 2^a+1 | all p≠3 are 1 mod3 | prior 3-source Lean accepted |
| even | odd | 5^e+1 | all p≠3 are 1 mod3 | prior odd-e support Lean accepted |
| even | even | **neither source** | 3 has unique parent b≡2 mod3, all other p≠3,b are 1 mod3 | new mathematical cutoff-128 + parent closure |

The official H2 imposes still more congruences:
e≥41; 8∤e; odd e implies e≡1 mod6; a odd forces
a≡1 mod6; odd-e/even-a implies a≡2 mod4.

## Detail: odd-a/e-even

Because a is odd, 3 divides 2^a+1 and is a SOURCE root.
No other p∈P can have 3 dividing p+1. Thus p≠3 implies
p≡1 mod3. For a≡1 mod6 and e even, exact reduction
of the balance mod3 after cancelling its single 3
gives `|P| EVEN`. This cardinality parity result
is mathematically derived but has not separately
been kernel formalized. With prior component lower
bounds it constrains this branch, not a upper bound.

## Detail: even-a/odd-e

Here 3 divides 5^e+1 and is a SOURCE root.
All p≠3 lie in residue 1 mod3. Previously
owner-accepted a=10×odd exclusion together with
the five-adic parity identity gives `|P| ODD` in
the H2 residual odd-e branch. This is a necessary
cardinality condition, not a uniform a bound.

## Detail: even-a/e-even

The new cutoff-128 theorem forces 3 into P although
neither source contains 3. Exactly one supported
prime b≡2 mod3 satisfies `3|b+1`; no other
p can have this bad residue or 3-successor.

The source b is classified by `f=v5(2^a+1)`:

```text
f EVEN: b divides 2^a+1, so b is a source root.
f ODD : b divides neither source, so has a
        larger predecessor c≡1 mod3 in P.
```

The unique 3 occurrence additionally gives
`9∤b+1`, and the balance modulo3 yields

```text
|P| EVEN iff b≡2 mod9,
|P| ODD  iff b≡5 mod9.
```

The known fifth unitary-perfect number has
a=18,e=4, b=11≡2 mod9 and |P|=10;
its 109→11→3 path is an exact positive control.
No new unitary-perfect example has been found.

The special seed `2^14+1=5·29·113` forces TWO
bad-mod3 source primes, so every a=14·odd is
impossible for any parity of e; this strengthens
earlier odd-e-only finite exclusions.

## Why this still does not prove H2

None of the three surviving parity branches is ruled
out by the source classification alone. In particular,
both-even can have arbitrarily large possible source
primes and their larger predecessor chains. A full
solution still requires a *uniform global upper bound*
on a or an independent contradiction for each
surviving branch. A count of 34 previously accepted
auxiliary Lean lemmas, or any number of finite
exponent certificates, is NOT a percentage of proof
completion.

Formal candidate audit:
`diagnostics/Erdos1052ThreeSupportRigidity.lean`
(seven new named lemmas, **not yet owner-kernel accepted**);
`diagnostics/check_erdos1052_three_support_rigidity_pinned.sh`.

Main exact mathematical proof:
`diagnostics/ERDOS1052_THREE_FORCED_CUTOFF128_20261129.md`.
