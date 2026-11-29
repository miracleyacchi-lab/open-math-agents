# Multiple-chain cancellation: the exact remaining obstruction

Research note, 2026-11-29. **No extension of the single-chain theorem to
two or more infinite prime chains is proved here. H2 remains open.**

For a pure chain `p_(n+1)+1=2^k_n p_n`, the product limit is

```text
R = (p_0+1)/(p_0-S),       S = sum_{j>=1} 2^(-K_j),
K_j = k_0+...+k_(j-1).
```

In one chain, rational R forces rational S, hence eventually periodic
binary gaps. The affine recurrence over one period then contradicts
primality. With several chains, rationality of the total product only
forces the product of the denominators `p_(i,0)-S_i` to be rational.
It does not force any one S_i to be rational or periodic.

## Exact countermodel to an expression-only periodicity inference

Set

```text
x = sqrt(47),              y = 131072/(625 sqrt(47)),
S_1 = 7-x,                 S_2 = 31-y.
```

Both x and y are irrational. The inequalities `36<47<49` give
`6<x<7`. For y, the exact integer comparisons

```text
16,523,437,500 < 17,179,869,184 < 17,643,359,375
```

are precisely

```text
30^2 * 625^2 * 47 < 131072^2 < 31^2 * 625^2 * 47.
```

They prove `30<y<31`. Therefore `S_1,S_2` are irrational numbers in
`(0,1)`, and both binary expansions are nonperiodic.

Nevertheless their corresponding chain-product expressions satisfy

```text
(8/x)(32/y) = 256/(xy)
           = 256 / (131072/625)
           = 625/512
           = 5^4/2^9.
```

Thus even a rational target of the precise cross-source type
`5^d/2^b`, here `(d,b)=(4,9)`, does not make the individual binary
expansions eventually periodic by algebra alone.

To see that these are actual expressions of the recurrence form, let
`K_1<K_2<...` be the positions of the one digits of either S_i and set

```text
q_0 = 7 or 31,
q_n = 2^K_n * (q_0 - sum_{j=1}^n 2^(-K_j)).
```

Every q_n is an odd positive integer, and
`q_(n+1)=2^(K_(n+1)-K_n) q_n-1`. The associated infinite product has
exactly the displayed value `(q_0+1)/(q_0-S_i)`.

**The prime condition fails.** In fact,

```text
1/8 < 7-sqrt(47) < 1/4,
```

as follows by squaring `27/4 < sqrt(47) < 55/8`. The first one digit of
S_1 is therefore at position 3, giving

```text
7 -> 2^3*7-1 = 55 = 5*11.
```

This is a countermodel only to the proposed implication from the product
expressions to binary periodicity. It is **not** a pair of prime chains,
not a unitary-perfect integer, and not a counterexample to H2, the
single-chain theorem, or any unproved multiple-prime-chain conjecture.

## Why ownership alone does not finish the argument

In a genuine pure prime chain, `p_(n+1)+1=2^k p_n` has exactly one
ordinary prime factor, to the first power. If two such prime chains
have disjoint vertex sets, successor-factor uniqueness is automatic
between them. That condition supplies no additional equation between
their binary gap sequences.

Finite five-adic budget makes the tails pure after deleting finitely
many exceptional vertices; the deleted factors contribute only a
positive rational multiplier. It does not by itself prevent rational
cancellation between two irrational tail products.

An extension therefore needs an additional argument using primality
and/or the full source-generation constraints to prohibit such a
rational relation among distinct chain limits. No such argument was
obtained in this investigation. Assuming that a product of irrational
chain products is irrational would leave a genuine gap.
