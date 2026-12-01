# Bounded cross-budget, single-chain finiteness

Research note, 2026-11-29. This is a mathematical proof, not a Lean-checked
declaration. It does **not** prove the original Erdős 1052 H2.

## Setup and exact source partition

Assume positive integers `a,e`, a finite set `P` of distinct odd primes other
than 5, and the exact identity

```
(2^a+1)(5^e+1) prod_{p in P}(p+1)
    = 2^(a+1) 5^e prod_{p in P}p.
```

Unique factorization gives each ordinary prime exactly one occurrence among
the two sources and all successors. An ordinary prime dividing `p+1` is
strictly smaller than `p`. Partition `P=P_A disjoint-union P_B` by which
source its unique upward path reaches. Let

```
u = v_5(2^a+1),
b = sum_{p in P_B} v_2(p+1),
d = u + sum_{p in P_A} v_5(p+1).
```

Telescoping along the two source forests gives

```
(1+2^-a) F_A = 5^d/2^b,
(1+5^-e) F_B = 2^(b+1)/5^d,
F_A = prod_{p in P_A}(1+1/p),
F_B = prod_{p in P_B}(1+1/p).
```

Since both `F_A,F_B` are at least 1 and both correction factors exceed 1,

```
2^b < 5^d < 2^(b+1).
```

In particular `d>=1`, `b<3d`, and the total 5-adic successor cost in `P_A`
is `d-u<=d`.

## Lemma 1: a uniform path-product bound

Let `p_0<...<p_m` be odd primes such that

```
p_{i+1}+1 = 2^{s_i} 5^{t_i} p_i,
s_i>=1, t_i>=0.
```

Then `p_i >= 2^i(p_0-1)+1`. Consequently

```
prod_{i=0}^m (1+1/p_i) < (p_0+1)/(p_0-1).
```

Indeed replace every `p_i` by `z_i=2^i(p_0-1)+1`; each individual factor
increases. Since `z_{i+1}+1=2z_i`, the resulting product telescopes to
`(p_0+1)2^m/z_m`, which is strictly below `(p_0+1)/(p_0-1)`.

The same bound applies to any final portion of a chain. In particular a
chain portion beginning with a prime tending to infinity contributes a
product tending to 1, uniformly in its length.

## Lemma 2: bounded-five-cost infinite prime chains have irrational products

Suppose an infinite increasing prime chain satisfies the equations of
Lemma 1 and `sum_i t_i < infinity`. Only finitely many `t_i` can be
nonzero. Delete that finite prefix. Multiplication by its positive rational
product does not change whether the full product is rational. Thus it is
enough to prove the case

```
p_{i+1}+1=2^{s_i}p_i,  s_i>=1.
```

Set `K_j=s_0+...+s_{j-1}` for `j>=1` and
`S_N=sum_{j=1}^N 2^{-K_j}`. Direct telescoping gives

```
p_N/2^{K_N}=p_0-S_N,
prod_{i=0}^N(1+1/p_i)=(p_0+1)/(p_0-S_N).
```

Since `K_j>=j`, the limit `S` exists and is at most 1; hence the limiting
denominator is positive. If the infinite product were rational, `S` would
be rational. Its binary expansion has ones exactly at the strictly
increasing positions `K_j`. A rational number has an eventually periodic
binary expansion: the usual binary long-division algorithm has only
finitely many possible remainders. The ambiguity for dyadic rationals causes no exception:
the displayed nonterminating expansion must then be eventually all ones.
An eventual digit period must contain at least one 1. If it has length `L`
and contains `h` ones, then eventually `K_{j+h}=K_j+L`. Taking differences
shows that the gaps `s_i` are eventually periodic.

Choose a prime `q=p_N` after the start of that period. Composition across
one whole period gives

```
p_{N+(j+1)r}=A p_{N+jr}-C,
```

where `r>=1`, `A` is a positive power of 2, and `C` is a fixed positive
integer. Modulo `q`, the affine transformation `x -> Ax-C` is a bijection
because `q` is odd. The orbit of zero under a bijection of a finite set
returns to zero after a positive number of steps. Thus a later term of
this strictly increasing sequence of primes is divisible by the earlier
prime `q`, a contradiction.

## Theorem: fixed cross-budget bounds a in the single-chain case

For every fixed natural number `D`, there exists a natural number `A_D`
such that every exact balance in the Setup satisfying

1. `d<=D`, and
2. `P_A` is empty or is a single chain (in the nonempty case, equivalently,
   it is one component with one leaf and no branching)

has `a<=A_D`.

No parity restriction on `e` is needed for this theorem.

For the nonempty chain write `p_0<...<p_m`. Its successor equations really
have the form required by Lemma 1: each nonleaf has exactly one ordinary
prime child, no ordinary prime is repeated, and its remaining factors are
only powers of 2 and 5. No child can lie in the other source component.

### Proof

If `P_A` is empty, the exact two-adic budget gives `a=b<3d<=3D`.
Thus these cases already have an explicit bound `a<=3D-1` (and `D=0`
has no cases).

Suppose instead that there is a sequence of nonempty single-chain balances
with `a -> infinity`. Since `1<=d<=D` and `0<=b<3d`, pass to a subsequence with
`d,b` fixed. Put `R=5^d/2^b>1`. The exact source-partition equation implies

```
F_A = R/(1+2^-a) -> R.
```

Write each `P_A` in increasing chain order. Lemma 1 implies that its first
prime is bounded, since otherwise `F_A -> 1`, contradicting `R>1`.
Pass to a subsequence where that prime is fixed.

We now explain why this extraction can be continued indefinitely. Suppose
a nonempty finite prefix of primes has been fixed. There are two possible
obstructions to continuing with a fixed next prime:

* infinitely many chains end at that prefix; or
* the next prime tends to infinity along a subsequence.

In the first case, `F_A` is exactly the fixed prefix product. In the second,
Lemma 1 says that the remaining product tends to 1. Either case would give

```
prod_{p in the finite prefix}(1+1/p)=R.
```

This is impossible. If `q` is the largest prime in the prefix, no numerator
`p+1` is divisible by `q`: the smaller odd primes have `p+1<q`, while
`q` does not divide `q+1`. Therefore the `q`-adic valuation of the prefix
product is `-1`. But `q` is neither 2 nor 5, and the `q`-adic valuation of
`R=5^d/2^b` is zero.

Thus the next prime is bounded and occurs infinitely often, so another
subsequence fixes it. Repeating yields an infinite increasing prime chain.
Every finite prefix of it occurs in actual `P_A`, so the total five-adic
successor cost of the limit chain is at most `D`. Its infinite product is
`R`. To make this last limit explicit, let `G_m` be the product through
the fixed prime `p_m`. The path bound, applied to chains whose first
`m+2` primes have stabilized, gives

```
G_m <= R <= G_m (p_{m+1}+1)/(p_{m+1}-1).
```

Since `p_{m+1} -> infinity`, these bounds show `lim_m G_m=R`.

Lemma 2 says this infinite product is irrational; `R` is rational. This
contradiction proves the existence of `A_D`.

## Equivalent abstract gap statement

The compactness part proves a slightly more general fact. Fix `D` and a
positive rational `R>1` whose only prime factors in numerator or denominator
are 2 and 5. Among all finite chains of distinct odd primes different from
5, with successors `p_{i+1}+1=2^{s_i}5^{t_i}p_i` and total five cost at most
`D`, there exists a positive number `delta(D,R)` such that

```
abs(prod_i(1+1/p_i) - R) >= delta(D,R).
```

Include the empty chain if desired; its product is 1 and causes no issue.
If there were no such positive gap, a sequence of chains with products
tending to `R` would produce exactly the contradiction just proved:
neither a finite prefix product nor an infinite bounded-five-cost prime
chain product can equal this `R`.

For the source forest, the gap applies to the finite set of targets
`R=5^d/2^b` with `1<=d<=D` and `0<=b<3d`. Since

```
R - F_A = R/(2^a+1),
```

each positive gap yields an upper bound on `a`. This formulation clarifies
that the theorem supplies a uniform structural gap for all finite chains,
not a verification of a finite list of exponents. No explicit numerical
value of `delta(D,R)` is supplied.

## Effective strengthening: a terminating tree computes A_D

The uniform bound is computable for each specified `D`, even though the
proof above does not give a closed formula for the gap. The following tree
uses no cutoff on `a`, chain length, or prime size.

Fix `d>=1`. The strict inequalities `2^b<5^d<2^(b+1)` uniquely fix
`b=floor(log_2(5^d))`. Set `R=5^d/2^b`. For a prefix of a possible full
source-A chain let `q` be its last prime and `F` its product of `(p+1)/p`.
Every such prefix satisfies the stronger necessary envelope

```
F < R <= F q/(q-1).                                      (ENV)
```

To prove this, first consider a complete chain ending at `q_M`. Its unique
source root gives `2^a+1=5^u q_M`, so `2^a>=q_M-1`. Thus

```
R=F_M(1+2^-a) <= F_M q_M/(q_M-1).
```

Now proceed backward. If `p` follows `q`, then `p>=2q-1`, so

```
F_next p/(p-1)
    = F (p+1)/(p-1)
    <= F q/(q-1).
```

This proves `(ENV)` for every prefix. The strict inequality `F<R` follows
from `F<=F_M<R`.

The tree is generated as follows.

1. A leaf prime satisfies `p_0+1=2^s 5^t`, `s>=1`, `0<=t<=d`.
   By `(ENV)` it also satisfies
   `p_0 <= (R+1)/(R-1)`. There are finitely many such leaves.
2. A next prime has the form `p=2^s 5^t q-1`, `s>=1`, with the cumulative
   five-adic cost at most `d`. Since `(ENV)` for this child requires
   `R<=F(p+1)/(p-1)`, it must satisfy

   ```
   p <= (R+F)/(R-F).
   ```

   This is a finite bound depending on the already fixed prefix.
3. Retain only primes different from 5 that satisfy `(ENV)` with their
   updated product. Use exact rational arithmetic in every comparison.

Every node has finitely many children. If the tree had an infinite path,
`(ENV)` and `q->infinity` would force its product to tend to the rational
number `R`. Its total five-adic cost is at most `d`, so Lemma 2 would make
that same product irrational. Therefore the tree has no infinite path.
The finitely branching form of König's lemma now implies the whole tree
is finite. This proves termination for **every** fixed `d`, without
inferring termination from finite sample runs.

At every node compute

```
S = sum v_2(p+1), T = sum v_5(p+1),
a_candidate = b+S, u_candidate=d-T.
```

Taking the maximum of `b+S` over all visited nodes, together with `b` for
the empty chain, gives a valid upper bound for this `d`. Taking the maximum
over `1<=d<=D` computes `A_D`.

One can safely sharpen the result by retaining only possible terminal
nodes satisfying the **exact** source-A equation

```
2^(b+S)+1 = 5^(d-T) q.
```

The corresponding empty-chain check is `2^b+1=5^d`. These terminal tests
are necessary for the original balance. They do not claim the existence
of a compatible source-B component.

### Exact implementation control, D=8

`erdos1052_single_chain_transfer_search.py` implements this complete tree using
Python's standard library, exact `Fraction` comparisons and deterministic
trial-division primality. The complete run

```
python3 -I erdos1052_single_chain_transfer_search.py --max-d 8 --include-nodes
```

terminates with the following values. No upper bound on `a` or prime size
was supplied to this computation.

| d | b | Retained tree nodes | Raw safe bound on a | Exact source-A terminal a values |
|---:|---:|---:|---:|:---|
| 1 | 2 | 3 | 9 | 2 (empty), 6 (chain 7,13) |
| 2 | 4 | 2 | 8 | none |
| 3 | 6 | 1 | 8 | none |
| 4 | 9 | 1 | 12 | none |
| 5 | 11 | 2 | 15 | none |
| 6 | 13 | 1 | 15 | none |
| 7 | 16 | 1 | 19 | none |
| 8 | 18 | 5 | 29 | none |

Thus the exact arithmetic control gives `a<=29` before the terminal
equations, and the stronger necessary bound `a<=6` after them, **only for
the subclass `d<=8` with empty or single-chain `P_A`**. The universal
mathematical contribution is the termination theorem for every fixed `D`;
the eight computed cases merely exercise that procedure. Full H2 remains
open because its transfer budget and branching are unrestricted.

### Completing source B for the D=8 control

The surviving source-A endpoints both have `d=1,b=2`. These values force
`e=1` and `P_B={3}`, without assuming that `e` is odd.

Indeed every prime in `P_B` has positive two-adic cost, so there are at
most two such primes. The source `5^e+1>2` guarantees the set is nonempty.

* If there is one prime `q`, it is both the root and the leaf. Its cost is
  `v_2(q+1)=2`, and its five-adic cost is `e-d=e-1`. Hence
  `q+1=4*5^(e-1)` and `5^e+1=2q`. Eliminating `q` gives
  `3*5^(e-1)=3`, so `e=1` and `q=3`.
* If there are two primes `q<r`, both have two-adic cost 1. If they are
  separate leaves, then `q+1=2*5^i` and `r+1=2*5^j`; primality forces
  `i,j>=1`. Thus `qr=1 mod 5`, whereas the full root product
  `(5^e+1)/2` is `3 mod 5`, a contradiction.
* If the two primes form a chain, then its leaf has
  `q+1=2*5^i` with `i>=1`, so `q=4 mod 5`. Its root satisfies
  `r+1=2*5^j q`, and is therefore `2 mod 5` when `j=0`, or `4 mod 5`
  when `j>=1`. But this root equals `(5^e+1)/2`, which is `3 mod 5`.
  Again this is impossible.

Thus, in the restricted class `d<=8` and empty or single-chain source-A
forest, the exact balances are precisely the two already known numbers

```
2^2 * 5 * 3 = 60,
2^6 * 5 * 3 * 7 * 13 = 87360.
```

Both have `e=1`, so neither is in H2's `e>=41` residual class. This is a
complete classification of the stated structural subclass, backed by the
finite exact tree computation and the source-B argument above; it does not
classify arbitrary branching source forests or unbounded transfer d.

## Scope and remaining obstruction

This theorem excludes an entire asymptotic type, not a finite table of
exponent congruence classes. It still does not supply H2's absolute bound:

* H2 does not currently give an absolute bound on `d`.
* Its `P_A` can have several leaves and branches.
* Even a finite tree with one root can have a limiting sequence where its
  branching point tends to infinity, leaving several infinite components.
* Products of several irrational component-products can be rational. The
  single-chain proof does not exclude that possibility.

The terminating procedure computes a bound for each specified `D` in the
single-chain subclass. No general fixed-d finiteness theorem for branching
forests, no absolute bound on the transfer budget, and no proof of the
original H2 is claimed.
