# Finite prefix certificates with no leaf or exception bound

Date: 2026-11-30 JST. Original H2 remains open.

Let `E : ExactData a e P` be the actual complete two-source support. Put

\[
S_m=\{p\in P:p\le2^m\},\qquad D_m=\prod_{p\in S_m}p,
\qquad F(S)=\prod_{p\in S}(1+1/p).
\]

The denominator `D_m` is the positive, possibly unreduced denominator
of `F(S_m)`. It is the product over the entire actual prefix.

## 1. The new fully checked uniform tail

The actual smooth-leaf identities and a finite forest argument give

\[
\sum_{p\in P,\ p>2^m}\frac1p
\le \frac{2(m+1)^2+4}{2^m},
\tag{1}
\]

\[
0\le F(P)-F(S_m)\le
\varepsilon_m:=\frac{4(m+1)^2+8}{2^m}.
\tag{2}
\]

Neither a leaf-count hypothesis nor an exception-count hypothesis is
present. The source definition `ExactData` is the only structural premise.
The proof of (1)--(2) is given in `UNIFORM_SMOOTH_TAIL.md` and the three
modules `SmoothLeafTail.lean`, `SmoothGridTail.lean`, `ActualSmoothTail.lean`.
The earlier paper-level smooth-leaf tail argument is acknowledged there;
the new work supplies the finite dyadic formula and its full Lean bridge
from actual factorization and forest data.

## 2. Source gaps become finite exclusion certificates

Write

\[
T_5(e)=\frac{2\,5^e}{5^e+1},\qquad
T_2(a)=\frac{2\,2^a}{2^a+1}.
\]

The previously checked rational gap and exact source identities imply

\[
\frac1{4D_m^2}\le T_5(e)-F(S_m)
\le \varepsilon_m+\frac2{2^a},
\tag{3}
\]

\[
\frac1{4D_m^2}\le T_2(a)-F(S_m)
\le \varepsilon_m+\frac2{2^e}.
\tag{4}
\]

For (3), use
`T5(e)=(1+2^(-a))*F(P)`, so the target gap is the prefix tail plus
`F(P)/2^a <= 2/2^a`. For (4), use the symmetric identity and
`5^e>=2^e`. Both derivations have been kernel checked in
`uniform_prefix_gap_binary` and `uniform_prefix_gap_five`.

For a certified complete prefix `S_m=S` and an exponent lower bound
`a>=A0`, the strict rational comparison

\[
\boxed{\varepsilon_m+2^{1-A_0}<\frac1{4(\prod_{p\in S}p)^2}}
\tag{5}
\]

rules out every completion of that prefix in the specified exponent
range. Replace `a,A0` by `e,E0` for the symmetric certificate. The
remaining primes may be arbitrarily numerous and arbitrarily large.

A selected subset `S` of the small primes cannot silently replace the
complete prefix: equality with the actual prefix must be established
before applying this particular bound. In (3)--(4), the prefix and the
tail are both constructed directly from `P`, so no completeness premise
is omitted from the formal statements.

## 3. A necessary lower bound for the product of small supported primes

If `m<=max(a,e)`, one of the two source-error terms in (3)--(4) is at
most `2/2^m`. Therefore

\[
\frac1{4D_m^2}\le\frac{4(m+1)^2+10}{2^m},
\]

and hence

\[
\boxed{2^m\le\bigl(16(m+1)^2+40\bigr)D_m^2.}
\tag{6}
\]

This is `ExactData.uniform_prefix_mass`, with only `ExactData` and
`m<=max(a,e)` as premises. It supplies an explicit necessary condition
on every actual finite prefix, independent of `L` and `K`.

Equation (6) is not an absolute exponent bound. In an arbitrary sequence
of actual prefixes the denominator `D_m` can increase rapidly. Thus the
rational gap in (3) can decrease faster than the uniform error (2).
Increasing the cutoff alone does not guarantee the strict comparison
needed in (5).

## 4. Large-child branching penalties are uniformly small

For an internal vertex let `delta_p=1-rho_p`. The exact node
factorization gives

\[
\rho_p=\frac{p+1}{p-1}\prod_{q\in C(p)}(1-1/q)
>\prod_{q\in C(p)}(1-1/q),
\]

so the finite product-defect inequality yields

\[
\delta_p<1-\prod_{q\in C(p)}(1-1/q)
\le\sum_{q\in C(p)}1/q.
\tag{7}
\]

Let `B_m` be the set of actual branches all of whose children exceed
`2^m`. Their child sets are pairwise disjoint by supply uniqueness.
Consequently

\[
\boxed{0\le\sum_{p\in B_m}\delta_p
\le\sum_{q\in P,\ q>2^m}\frac1q
\le\frac{2(m+1)^2+4}{2^m}.}
\tag{8}
\]

The two upper inequalities and the equality with the original
smooth-multiplier expression are fully Lean checked in
`GrahamPenaltyTail.lean`. The generic formal upper bound permits any
vertex subset whose children are large; for leaves the same algebraic
expression is negative. The interpretation as a sum of nonnegative
internal penalties in (8) deliberately restricts to branches.

The existing lower bound `delta_p>1/q_min` remains correct. Equation (8)
shows precisely why an increasing count of branches whose children all
escape beyond the cutoff need not supply a fixed total loss. The source
arithmetic would still have to force enough charged children to stay
within controlled size ranges. No actual infinite solution family is
constructed by this observation.

For a fully explicit finite modulus, `SmoothTailModulus.lean` proves

\[
\boxed{\sum_{p\in B_{2n+8}}\delta_p\le2^{-n},\qquad
\sum_{q\in P,\ q>2^{2n+8}}\frac1q\le2^{-n}.}
\tag{9}
\]

The required numerical inequality
`2*(2n+9)^2+4 <= 2^(n+8)` is proved by natural-number induction.
There is no appeal to an asymptotic estimate or an uncomputed infinite
sum in these formal theorems.
