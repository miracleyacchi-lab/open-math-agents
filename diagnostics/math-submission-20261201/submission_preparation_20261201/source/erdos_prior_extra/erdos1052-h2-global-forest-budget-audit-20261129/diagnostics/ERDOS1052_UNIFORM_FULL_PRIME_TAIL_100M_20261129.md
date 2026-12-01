# Erdős 1052 H2: uniform FULL prime-reciprocal tail below 1/450

**2026-11-29 JST. Status:** a precise mathematical covering
argument plus two independently executed deterministic C++17
prime enumerations through 100 million and exact rational
arithmetic. **No Lean-kernel acceptance of the NEW counting/tail
statement is claimed. The original H2 upper bound for a=v₂(n)
remains OPEN.**

## Original support assumptions

Assume the exact published unitary-perfect balance

```text
(2^a+1)(5^e+1) product_{p∈P}(p+1)
 = 2^(a+1)5^e product_{p∈P}p,     a>0,
```

where P is a finite set of distinct odd primes not equal
to 5, and 5 is the only repeated odd prime. No e parity,
e≥41, or 8∤e assumption is needed for the TAIL result.

The published `FiveSupport.simple_prime`, successor closure,
and `FiveSupport.no_pair_bad` imply:

- for p∈P, any odd prime q≠5 dividing p+1 belongs to P;
- q² cannot divide a successor factor, and two distinct
  p,r∈P cannot both have q dividing p+1 and r+1;
- at most ONE member of P is 2 modulo 3;
- each successor q of p is strictly smaller: since p,q odd,
  q|p+1 implies p+1≥2q, so p−1≥2(q−1).

Therefore the successor directed graph is a finite forest:
**every vertex has at most one larger predecessor**, each
vertex may have several smaller children, and every path
descends to a leaf.

## Complete finite prefix count B=100,000,000

For every prime p≤B, p≠2,5, the C++ sieve checks these
individual NECESSARY conditions:

1. each odd q≠5 dividing p+1 is itself eligible and q<p;
2. q has multiplicity exactly one in p+1;
3. the descendant closures of all such children do not
   intersect (otherwise q occurs in two distinct successors).

The checks are valid by induction on p since children q<p.
No hypothesis is made about the source status of p:
**outside parents are correctly allowed** (this fixes
the previous erroneous truncated-root filtering approach).

Two independent C++17 implementations were compiled and
executed: one constructs least-prime-factors by a linear
sieve and checks descendants with a stack; the other uses
Eratosthenes factorization and recursive DFS. Both gave:

```text
B=1,000,000:
  total eligible=7399, good(3 or 1 mod 3)=6005,
  bad(2 mod 3)=1394

B=100,000,000:
  total eligible=130505, good=110860, bad=19645.
```

Because **at most one** p∈P can be 2 mod 3,
any actual supported set satisfies the rigorously
deduced **finite-size bound**

```text
|P∩[1,B]| ≤ 110860+1=110861.                  (C)
```

These counts are deterministic finite *computer-assisted*
certificates, not a kernel-verified finite theorem.

## Cover ALL large primes: a two-way path argument

Let B=100,000,000. For every p∈P with p>B,
follow ANY descending path in the successor forest until
one of two things happens:

**Case I: the path first enters [1,B].** Let q≤B be
the first small vertex and r>B the vertex immediately
preceding it. Because every small q has at most one
larger predecessor, the upward chain from this q is
unique. Across ALL such q, the union of upward chains
covers every large p in Case I (multiple counting only
makes an upper bound more generous).

Starting at the first large r≥B+1, successive ancestors
r_0=r,r_1,... satisfy
`r_j−1 ≥ 2^j(r_0−1) ≥ 2^j B`.
Therefore their reciprocal sum is at most `2/B`.
There are at most 110861 possible first small q by (C), so

```text
sum_{large p in Case I} 1/p
 ≤ 2*110861/B = 221722/100000000.             (I)
```

**Case II: no small vertex is reached.** The descending
path ends at a leaf `l>B` with NO odd prime
successor q≠5. Since all prime factors of l+1 are
then 2 and 5, necessarily

```text
l+1=2^k 5^t,  k≥1, t≥0.
```

The reciprocal sum over all ancestors of such a leaf
is ≤ `2/(l−1)=2/(2^k5^t−2)`.
For l>B, `M=2^k5^t>B`; since M≥4,
`2/(M−2)≤4/M`.

As `B=10^8=(10^4)^2`, each M>B satisfies
either `k≥14` (because 2^13=8192<10000)
or `t≥6` (because 5^5=3125<10000).
Using a union bound and two exact geometric series,

```text
sum_{large p in Case II} 1/p
 ≤ 4*[sum_{k≥14} 2^-k sum_{t≥0} 5^-t
      +sum_{k≥1} 2^-k sum_{t≥6} 5^-t]
 = 5/8192 + 4/12500.                         (II)
```

Every p>B belongs to Case I or Case II, so combining
the two *universal* estimates gives

```text
sum_{p∈P,p>100000000} 1/p
 <= 221722/100000000 + 5/8192 + 4/12500
  = 10072229/3200000000
  = 0.0031475715625 < 1/250 = 0.004.        (TAIL)
```

**This controls ALL large supported primes, regardless of
source roots, a/e parity, or exponent magnitude.**
It is NOT just the boundary-parent subset.

By `log(1+x)≤x` and `exp(s)≤1/(1−s)`
for 0≤s<1, we also have the exact rational bound

```text
product_{p∈P,p>B}(1+1/p)
 ≤ 3200000000/3189927771
 < 250/249.
```

In fact, by replacing 110861 with the crude π(B)
and using π(B)/B→0, this argument shows the
**uniform reciprocal tails tend to zero** as
B→∞ for all finite closed collision-free successor
forests. The smooth-leaf double series also converges.

## Finite-prefix necessity for any actual H2 candidate

In the official H2 branch e≥41 and 8∤e, earlier
exact low-a exclusions plus the odd-a source chain
show a≥19 (even a≤18 is excluded by the existing
finite certificate, and odd a≤17 by short exact
source chains). The original exact balance yields

```text
F_total = product_{p∈P}(1+1/p)
        = [2^(a+1)/(2^a+1)]*[5^e/(5^e+1)]
        ≥ F(19,41).
```

The TAIL result therefore implies

```text
F_{≤B} ≥ F(19,41)*(1−TAIL_BOUND)
       > 19937/10000 = 1.9937.             (PREFIX)
```

This lower bound is independently checked by exact rational
arithmetic in
`diagnostics/erdos1052_h2_finite_prefix_necessary.py`.

For a or e odd, every p≠3 is 1 mod 3, and the first 14
individually eligible primes contribute less than 1.9937.
Thus at least **15 actual supported primes below B**
would be necessary. For the even-even branch, at most
one bad mod-3 prime is allowed; the six smallest eligible
primes under that condition also contribute less than
1.9937, so at least **7 supported primes below B**.

These are NECESSARY conditions, not constructions.

## Exact reproducibility

```bash
g++ -O3 -std=c++17 -Wall -Wextra -Werror \
  diagnostics/erdos1052_tail_sieve_100m.cpp -o /tmp/e1052-a
g++ -O3 -std=c++17 -Wall -Wextra -Werror \
  diagnostics/erdos1052_tail_sieve_100m_independent.cpp -o /tmp/e1052-b
/tmp/e1052-a 1000000
/tmp/e1052-b 1000000
/tmp/e1052-a 100000000
/tmp/e1052-b 100000000
python3 -I -X utf8 diagnostics/erdos1052_uniform_full_tail_100m.py
python3 -I -X utf8 diagnostics/erdos1052_h2_finite_prefix_necessary.py
```

The two prime-sieve implementations are independent at the
arithmetic-implementation level; the proof that their sieve
conditions are NECESSARY is the mathematical argument above.
A future Lean formalization would be valuable but is not claimed.


## Sharpened exact tail: sum < 1/450 (supersedes the coarse bound)

The preceding `5/8192+4/12500` leaf estimate was a
deliberately coarse `sqrt(B)` union bound. We can sum the
same infinite double geometric series essentially exactly,
with no floating-point approximation.

For each fixed t≥0 with `5^t≤B=10^8`, define

```text
k_min(t)=max(1, bit_length(floor(B/5^t))).
```

Then `2^k5^t>B` holds for all k≥k_min(t), and

```text
sum_{k≥k_min(t)}4/(2^k5^t)
 = 8/(2^k_min(t) 5^t).
```

Since `5^11≤10^8<5^12`, sum these exact
fractions for `t=0,...,11`; for `t≥12`,
every k≥1 is allowed, and the remaining
geometric series contributes `1/5^11`.

The complete leaf-path bound is therefore

```text
L_exact = sum_{t=0}^{11}
          8/(2^k_min(t)5^t) + 1/5^11
        = 574022113/819200000000000
        ≈ 0.0000007007105871582.
```

The boundary ancestor contribution remains
`221722/100000000=0.00221722`.
Therefore the **strictly stronger universal full tail**

```text
sum_{p∈P,p>10^8}1/p
 ≤ 221722/100000000
   + 574022113/819200000000000
 = 1816920646113/819200000000000
 ≈ 0.002217920710587158
 < 1/450
```

holds under the SAME original balance assumptions
and the same independently checked 100m finite count.
Hence

```text
prod_{p∈P,p>10^8}(1+1/p)
 ≤ 819200000000000/817383079353887
 < 450/449.
```

All these rational values are exact: the revised
`diagnostics/erdos1052_uniform_full_tail_100m.py`
checks the formulas using `fractions.Fraction`, including
the infinite tail in closed geometric form.

### Sharper original-H2 finite-prefix implication

With e≥41 and prior independently validated
a≥19, the new full-tail estimate yields

```text
prod_{p∈P,p≤10^8}(1+1/p)
 ≥ F(19,41)*(1−1816920646113/819200000000000)
 > 39911/20000 = 1.99555.
```

For odd a or odd e, the **first FIFTEEN**
eligible primes have total product
`228492260147200000/114593338438909833
≈1.993940164934<1.99555`.
Therefore **at least SIXTEEN supported primes**
must lie in the finite prefix [1,10^8].
For the even-even branch, the earlier lower bound of
at least SEVEN primes in that prefix remains valid.

These strengthen and supersede the earlier
1.9937 and 15-prime necessary conditions. They
still **do not exclude any full H2 solution**:
the finite-prefix upper-bound incompatibility
(including external predecessors and simultaneous
source exponents) is not proved.

This is a rigorous mathematical covering argument
backed by finite deterministic computational counts,
**not a new kernel-accepted Lean proof** and
**not the H2 upper bound on a**.

## Exactly what remains unsolved

The uniform infinite TAIL is now controlled by an exact
computer-assisted certificate plus elementary forest bounds.
**But the small-prefix product is not bounded above** by the
present arguments. A known 40-prime LOCAL forest in PR #25
already has product >2 yet fails global source-exponent
compatibility. Thus a naive local finite optimization will
NOT solve the remaining problem.

To prove H2, one must rule out finite small-prime
configurations with product >1.9937 while correctly
incorporating unbounded source-root congruences and
possible parents >B, OR find a different uniform upper
bound for a. Such a finite-prefix restriction has not
been established; the original H2 and Erdős 1052
remain unproved.

Prior owner-verified 34 auxiliary Lean lemmas are separate
from this new arithmetic/analytic result.
