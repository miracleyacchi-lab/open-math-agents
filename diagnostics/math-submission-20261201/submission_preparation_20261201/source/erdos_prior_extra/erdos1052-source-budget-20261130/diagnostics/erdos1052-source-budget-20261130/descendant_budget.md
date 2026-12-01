# Source-descendant valuation bounds: mathematical audit and checked Lean proof

## Result and verification status

The proposed five-source bound is correct. The binary-source bound can be
strengthened by one from the original proposal. Both bounds, including the
connection from finite successor paths to source divisibility, have now been
proved in `DescendantValuationBound.lean` and checked with Lean 4.33.1 and the
pinned Mathlib environment.

For an odd descendant p of an odd divisor r of the relevant source:

\[
r\mid5^e+1,\quad w=v_5(p+1)\ge1
\quad\Longrightarrow\quad \boxed{2w<e},
\]

\[
r\mid2^a+1,\quad a\ge4,\quad w=v_2(p+1)
\quad\Longrightarrow\quad \boxed{2w\le a}.
\]

These statements need neither a unitary-perfect balance equation nor
squarefreeness, primality of the vertices, or an exclusion of the vertex 5.
They apply in particular to every ordinary-prime path in the original problem.
The bounds `w <= e` and `w <= a` are proved internally from sizes, not assumed.

The final compiler run exited 0. The eight printed arithmetic, power,
factorization, and `padicValNat` theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`. The exact output and invocation are in
`DescendantValuationBound.check.log`. No finite search or numerical certificate
is used in either proof. This is a standalone Lean development, not an official
OMA checker submission of the original H2.

## 1. Exact path abstraction

A path consists of odd integers at least 3,

\[
p=p_0,p_1,\ldots,p_\ell=r,
\qquad p_{i+1}+1=m_i p_i,
\]

where each m_i is an even integer at least 2. It points from descendant to
ancestor. The zero-edge path is allowed.

For actual odd-prime successor edges, the even-multiplier condition is
automatic: p_i is odd and divides the even number p_{i+1}+1, so the quotient
m_i is even and positive. Lean provides `OddSuccPath.refl_of_prime` and
`OddSuccPath.extend_of_prime` for this connection. The weaker
`extend_of_odd` constructor already suffices without primality.

Every such path has integers A,D with

\[
1\le A\le D<2A,\qquad r+D=A(p+1),
\tag{1}
\]

and the additional alternative

\[
(A=D=1)\quad\text{or}\quad A\text{ is even}.
\tag{2}
\]

For the zero-edge path choose A=D=1. Extending the path with multiplier m
replaces A,D by

\[
A'=mA,\qquad D'=mD+1.
\]

The upper bound follows from
`D <= 2A-1` and `m >= 2`:
`mD+1 <= 2mA-m+1 <= 2mA-1`.
Nontrivial A is even because it is a product containing an even edge multiplier.
The path is increasing, so p<=r. These facts are formalized as `path_data`.

## 2. Five-source proof

Let r divide 5^e+1 and let 5^w divide p+1, with w>=1. Exactness of w as a
valuation is unnecessary; the theorem holds for every such power divisor.

First w<=e follows from

\[
5^w\le p+1\le r+1\le5^e+2<5^{e+1}.
\]

Write e=w+u. Define positive integers c,t by

\[
5^e+1=cr,\qquad p+1=5^w t.
\]

Both c and t are even: their numerators are even and their other factors are
odd. In particular c,t>=2. Put k=5^w and K=cA. Multiplying (1) by c gives

\[
k5^u+(cD+1)=kKt.
\]

Thus k divides cD+1. For the positive integer s=(cD+1)/k,

\[
5^u+s=Kt,\qquad ks=cD+1\le2K.
\tag{3}
\]

Because t>=2,

\[
5^u=Kt-s\ge(k-1)s\ge k-1.
\tag{4}
\]

Powers of 5 then force u>=w. If u=w, equation (3) becomes k+s=Kt.
Here K and t are both even, so Kt is divisible by 4, while k=5^w is 1 modulo4.
Consequently s is 3 modulo4 and s>=3. But (4) now gives

\[
k\ge(k-1)s\ge3(k-1)>k
\]

because k>=5, a contradiction. Therefore w<u, or 2w<e.

No assumption about primality, unique parents, or other source components was
used. The parity facts c even and t even are essential to the strict inequality.

## 3. Binary-source proof and the improvement

Let r divide 2^a+1, a>=4, and let 2^w divide p+1. If w<=2, then 2w<=a immediately.
Assume w>=3 and put k=2^w>=8.

As above, w<=a follows from

\[
2^w\le p+1\le r+1\le2^a+2<2^{a+1}
\]

(the last inequality only needs a>=2). Write a=w+u and set

\[
2^a+1=cr,\quad p+1=kt,\quad K=cA,
\quad ks=cD+1.
\]

Here c,t,s are positive; t need not be assumed odd, since the formal theorem
allows an arbitrary power divisor 2^w rather than only the exact valuation.
We obtain

\[
2^u+s=Kt,\qquad ks\le2K,
\]

and, because t>=1,

\[
2^u\ge(k/2-1)s\ge k/2-1.
\]

This proves 2w<=a+1. To remove the possible equality, suppose a=2w-1.
Then 2^u=k/2 and

\[
k\ge(k-2)s.
\]

Since k>=8, necessarily s=1. Thus Kt=k/2+1 is odd. In a nontrivial path A is
even by (2), which would make Kt even. Therefore A=D=1. But ks=cD+1 then says
c=k-1, and

\[
(k-1)t=k/2+1
\]

contradicts t>=1 and k>=8. Hence 2w<=a.

The improvement uses the fact that the edge multipliers are **even**, not
merely at least 2. This is automatic for odd-prime paths, but must be retained
in an abstract path definition.

The non-strict binary bound can be attained in the abstract prime setting:
for a=4, the source divisor r=17 has descendant p=3 through `17+1=6*3`,
and `2*v2(3+1)=4`. Thus a strict binary inequality would be false in this
generality. These examples illustrate the boundary; they are not used in the proof.

## 4. Formal interfaces

All declarations are in namespace `Erdos1052Descendant`.

```lean
theorem five_descendant_power_bound {p r e w : ℕ}
    (path : OddSuccPath p r) (hroot : r ∣ 5 ^ e + 1)
    (hw : 1 ≤ w) (hpow : 5 ^ w ∣ p + 1) : 2 * w < e

theorem two_descendant_power_bound {p r a w : ℕ}
    (path : OddSuccPath p r) (hroot : r ∣ 2 ^ a + 1)
    (ha : 4 ≤ a) (hpow : 2 ^ w ∣ p + 1) : 2 * w ≤ a

theorem five_descendant_valuation_bound {p r e : ℕ}
    (path : OddSuccPath p r) (hroot : r ∣ 5 ^ e + 1)
    (hw : 1 ≤ (p + 1).factorization 5) :
    2 * (p + 1).factorization 5 < e

theorem two_descendant_valuation_bound {p r a : ℕ}
    (path : OddSuccPath p r) (hroot : r ∣ 2 ^ a + 1) (ha : 4 ≤ a) :
    2 * (p + 1).factorization 2 ≤ a
```

The two `*_padicValNat_bound` corollaries provide the identical statements
using `padicValNat`. The original proposal's intermediate bounds w<=e and
w<=a are exported as `five_power_le_source` and `two_power_le_source`.

## 5. Consequences and precise limitations

For e=2h, every positive five-adic successor allocation in a five-source
component is at most h-1. For e=2h+1 it is at most h. A single vertex cannot
carry half of an even five-source exponent or more.

If the entire five-adic budget e must be supplied by five-source descendants,
at least three of them must have positive five-adic contribution: one or two
strictly sub-half contributions cannot sum to e. **The premise matters**:
in the original unitary balance the binary source and binary-source descendants
can also supply factors of 5. This three-vertex conclusion cannot be asserted
for all candidates without accounting for those contributions.

Likewise, for a>=4 each binary-source descendant has two-adic successor
valuation at most floor(a/2). This controls an individual allocation, not the
number of descendants, total path length, or a itself.

The original H2 remains unresolved. These proved source-local inequalities
do not by themselves provide an absolute bound on a or e.
