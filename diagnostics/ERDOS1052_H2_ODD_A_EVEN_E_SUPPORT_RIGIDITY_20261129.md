# Erdős 1052 H2: the odd-a, even-e branch also has mod-3 support rigidity

**2026-11-29 JST. Mathematical deduction, NOT Lean-kernel accepted.**
The original H2 demands an absolute upper bound on a=v₂(n).
This note develops necessary conditions in the previously
under-treated case a odd, e even. It does not prove that bound.

## Exact assumptions

Let n=2^a 5^e∏_{p∈P}p have 5 as its sole repeated odd
prime, with a>0, e≥41, and P distinct odd primes ≠5.
Assume the immutable ancestor identity

```text
(2^a+1)(5^e+1) ∏_{p∈P}(p+1)
 = 2^(a+1)5^e∏_{p∈P}p.                     (E)
```

The formal H2 hypotheses prohibit a≡3 or 5 (mod 6).
When a is odd, this leaves **a≡1 (mod 6)**.

## Source 3 rigidity for odd a

If a odd, 3|2^a+1. The ancestor's proven
`FiveSupport.simple_prime` forces 3∈P and
forbids a second occurrence of 3 anywhere on the
left-hand side. Consequently for **every p∈P**,
3∤p+1. Each p≠3 is an odd prime distinct from 3,
so p≡1 (mod 3). This fact does not even require
e even; when e is also odd, the two sources
already collide at 3, making (E) impossible.

Thus for the genuinely possible odd-a branch:

```text
a odd, e even ⇒ 3∈P and every p∈P\{3} satisfies p≡1 mod3.
```

This is the exact analog of the previously accepted
`no_bad_simple_odd` theorem for the odd-e branch,
but now treats odd a (regardless of e).

## Parity of the support size

Under H2, a≡1 (mod 6), so
`2^a+1≡3 (mod 9)` and `(2^a+1)/3≡1 mod3`.
For even e, `5^e+1≡2 (mod 6)`, so
`(5^e+1)/2≡1 mod3`.

Divide (E) by 6, extracting the factor 3 from
the first source, 2 from the second source, and
3 from `∏p` on the RHS. The forced factor p=3
has successor p+1=4≡1 mod3. Every other supported
p satisfies p+1≡2≡−1 mod3.

Reducing modulo 3 gives

```text
(-1)^(|P|−1) = (-1)^a * (-1)^e = -1.
```

Hence **|P| is even** for the H2 odd-a/e-even branch.

## Global cardinality lower bound for odd a≥7

Under the exact balance (E),

```text
∏_{p∈P}(1+1/p)
= [2^(a+1)/(2^a+1)] * [5^e/(5^e+1)].
```

For a≥7, e≥41 this is ≥
`L7 = [2^8/(2^7+1)] [5^41/(5^41+1)]`.
The 11 smallest allowed primes, with 3 present and
every other prime 1 mod3, are
`3,7,13,19,31,37,43,61,67,73,79`.
Their exact product is

```text
U11 = 78433484800/39526435533,
U11 < L7                 (exact rational inequality).
```

If |P|≤11 the left side is at most U11,
contradiction. Therefore in this subbranch

```text
a odd, a≥7, e even, e≥41, H2 congruences
    ⇒ |P|≥12 and |P| even.
```

This applies at **arbitrarily large odd a**,
but gives a LOWER bound on |P|, not an upper
bound on a. It does not use unverified 3-Higgs
assumptions from arXiv:2605.20475.

Exact arithmetic verifier:
`diagnostics/erdos1052_odd_a_mod3_support_audit.py`.
No Lean kernel acceptance is claimed for these new statements.

## Strengthening via recursively admissible prime successors

The preceding |P|≥12 argument was deliberately generous: it
allowed primes such as 43, whose successor 44 contains 11,
even though 11≡2 mod3 would be prohibited from the true support.

A second, strictly stronger **finite exact certificate**
checks each prime up through 223 by recursive descent. A
prime p>3 is individually locally admissible if:

- p≡1 (mod3);
- every odd q≠5 dividing p+1 occurs with exponent ONE;
- every such q is itself locally admissible;
- the recursively forced descendants of distinct child q
  are disjoint (no duplicate odd-prime successor).

Every prime in any *actual* odd-a/e-even support P must satisfy
these conditions: otherwise the already accepted squarefree-support
closure or the new mod3 source restriction is violated.
These are **necessary**, not sufficient, conditions.

The first 16 eligible primes (fully certified by trial division)
are exactly

```text
3,7,13,19,31,37,61,73,79,103,127,139,151,157,199,223.
```

The product of the first 14 of them is

```text
U14 = 1142461300736000/575845921803567
    ≈ 1.9839704641091775 < L7.
```

Thus if odd a≥7, even e≥41, then **|P|≥15**.
The preceding modular argument shows |P| is even,
so in fact

```text
a odd, e even, e≥41, a≡1 mod6, a≥7
       ==> |P|≥16.
```

Using the exact budget a=Σv₂(p+1), and since p=3
adds v₂(4)=2 while each other supported prime adds ≥1,
we also obtain **a≥|P|+1≥17**. Combined with
a≡1 mod6, this gives the *new necessary lower bound*
**a≥19** for the H2 odd-a/e-even branch.
(The case a=1 is independently impossible: p=3 alone costs
two units in the 2-adic budget.)

For comparison, in the even-a/odd-e branch, the
independently checked even-a≤240 exclusion gives
a≥242. Its required support product is at least
R80=[2^81/(2^80+1)][5^41/(5^41+1)].
The first FIFTEEN locally admissible primes contribute

```text
U15 = 228492260147200000/114593338438909833
    ≈ 1.9939401649338468 < R80.
```

Therefore **|P|≥16** in that branch; the previously
derived parity relation |P|≡1+v₅(a/2) mod2 and the
already accepted exclusion of a=10*(odd) show
5∤a/2 and |P| odd. Hence **|P|≥17** for
the odd-e/even-a H2 branch.

These are mathematically derived necessary LOWER bounds
on support cardinality and on a. They do not imply
a uniform upper bound. The full cardinality theorems
are not separately Lean kernel-accepted.
The exact finite admissible list and rational comparisons
can be reproduced with
`diagnostics/erdos1052_small_support_envelope.py`.
