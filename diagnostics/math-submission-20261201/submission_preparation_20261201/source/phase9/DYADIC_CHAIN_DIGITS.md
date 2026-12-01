# Exact binary encoding and effective reset growth for full dyadic quotients

## Scope and conclusion

This note continues the full-quotient chain analysis without changing the
definition of an ordinary prime, source ownership, a leaf, or an exception.
It gives an exact binary encoding of a completely dyadic unary chain and
an effective lower bound on its exception count.  The latter is stronger
than a qualitative fixed-exception finiteness statement, but it does not
bound exceptions from above or force a branch.

Here **completely dyadic** means both:

* every internal successor equation is `q_i+1 = 2^{h_i} q_{i+1}`;
* the terminal equation is `q_n+1 = 2^r`, with `r >= 2`.

In particular, a chain with a terminal value `2^r 5^u - 1`, `u>0`, is not
completely dyadic.  Section 7 explains exactly where such a terminal value
enters the binary accounting.

The congruence restrictions `q_i = 1 (mod 15)` and `h_i = 1 (mod 4)` for
a 3-free, completely dyadic residual component are inherited from
`five_two_leaf_attack.md`, Section 7.  They are not new results of this note.

## 1. The deterministic arithmetic path

For an odd integer `q>=3`, put

\[
f(q)=\frac{q+1}{2^{v_2(q+1)}}.
\]

If `q+1` is a power of 2, stop at `q`.  Otherwise `f(q)` is an odd integer
at least 3 and is strictly smaller than `q`.  Consequently this procedure
always terminates, uniquely, at a number `2^r-1`, `r>=2`.

This is an arithmetic path.  An actual ordinary-prime unary component
must additionally have every intermediate value prime, must avoid the
prime 5, and must obey source disjointness.  The arithmetic construction
does not establish any of these extra properties.

Write its complete equations as

\[
q_0=Q,\qquad q_i+1=2^{h_i}q_{i+1}\quad(0\le i<n),
\qquad q_n=2^r-1,
\tag{1}
\]

with `h_i>=1`, `r>=2`.  Define

\[
s_0=0,\quad s_j=\sum_{i<j}h_i,\quad H=s_n,
\quad R=H+r,\quad
\beta=\sum_{j=0}^{n-1}2^{s_j}.
\tag{2}
\]

The empty-path convention is `n=H=beta=0`.

## 2. Exact binary support

Successive substitution in (1) gives

\[
Q+\beta=2^H(2^r-1),\qquad
Q+\underbrace{\left(2^H+\beta\right)}_{d}=2^R.
\tag{3}
\]

Since all `h_i>=1`, the numbers `s_0,...,s_n` are strictly increasing.
Therefore there is no binary carry in

\[
\boxed{d=2^R-Q=\sum_{j=0}^{n}2^{s_j}.}
\tag{4}
\]

The one-bit positions of `d` are exactly `s_0,...,s_n`.  Thus the path can
be recovered from `Q`: consecutive one-bit gaps of `d` give the ordered
internal exponents `h_i`; its largest one-bit position is `H`; and its
terminal exponent is `r=R-H`.

To see that `R` in (3) is the canonical binary length of `Q`, first use
`0<=beta<2^H` and `r>=2` to obtain

\[
2^{R-1}<Q<2^R.
\tag{5}
\]

For the lower bound, `Q>2^H(2^r-2)>=2^H 2^{r-1}`; for the upper bound,
`d>0` suffices.  These inequalities also cover an empty internal path.

Let `wt(x)` be the number of one-bits of a positive integer `x`.  Equation
(4) gives `wt(d)=n+1`.  Moreover `d` is the bitwise complement of `Q-1`
within `R` bits, and `wt(Q-1)=wt(Q)-1` because `Q` is odd.  Hence

\[
\boxed{n=R-\operatorname{wt}(Q).}
\tag{6}
\]

In words, the number of internal edges is exactly the number of zero-bits
in the canonical binary representation of `Q`.

The normalized intercept has an equally exact description:

\[
\frac\beta{2^H}=\sum_{j<n}2^{s_j-H},\qquad
\beta=d-2^{\lfloor\log_2d\rfloor}.
\tag{7}
\]

This binary information does not impose a fixed set of prime divisors of
`beta`.  Binary support and prime-factor support are different data.

## 3. Exact exception count and binary runs

Let `B_1(x)` denote the number of maximal runs of one-bits in the
canonical binary expansion of `x`.  The internal exception count in (1)
is

\[
K=\#\{i<n:h_i\ge2\}.
\]

The consecutive one-bits in (4) belong to the same run exactly when
`h_i=1`.  Consequently

\[
\boxed{K=B_1(d)-1.}
\tag{8}
\]

If `Z(Q)` is the number of zero-runs of `Q`, the complement relation in
Section 2 yields

\[
\boxed{
K=\begin{cases}
Z(Q)-1,&Q\equiv1\pmod4,\\
Z(Q),&Q\equiv3\pmod4.
\end{cases}}
\tag{9}
\]

For completeness, `Q-1` starts with a one and ends with a zero, and the
complemented `R`-bit string for `d` starts with zero and ends with one.
Thus `B_1(Q-1)=B_1(d)`.  When `Q=1 (mod 4)`, adding 1 to `Q-1` creates
a new one-run separated from the others by a zero; when `Q=3 (mod 4)`,
it extends the last one-run.  Since `Q` starts and ends with one,
`Z(Q)=B_1(Q)-1`, proving (9), including the Mersenne case.

Now take

\[
Q=\frac{5^{bp}+1}{5^b+1},\qquad b\in\{1,2,4\},
\quad p\ge3\text{ odd},\quad e=bp.
\tag{10}
\]

The alternating polynomial for `(x^p+1)/(x+1)`, with `x=5^b=1 (mod 4)`,
shows `Q=1 (mod 4)`.  Primality of `p` or `Q` is not needed for this
congruence.  Thus

\[
\boxed{B_1(Q)=K+2,\qquad \operatorname{DC}(Q,2)=2K+2.}
\tag{11}
\]

Here `DC(x,b)` counts changes between adjacent digits, with no leading or
trailing zero added to the canonical digit string.

## 4. A signed-power lemma, including carries

If a positive integer `N` admits a representation

\[
N=\sum_{j=1}^{m}\varepsilon_j2^{a_j},\qquad
\varepsilon_j\in\{-1,1\},\quad a_j\ge0,
\tag{12}
\]

then

\[
\boxed{B_1(N)\le m.}
\tag{13}
\]

Repeated exponents and cancellations are allowed.  Here is a proof that
does not assume carries are absent.  Adding one power `2^a` either changes
one zero-bit to one or carries across a consecutive run of one-bits.
In either case it increases the number of one-runs by at most one.
Subtracting one power from a nonnegative integer has the analogous
property: it either changes one one-bit to zero or borrows across a run
of zero-bits, again increasing the number of one-runs by at most one.

The carry assertion can be checked at its endpoints.  For a carry through
positions `a,...,c-1`, the old block of ones becomes zeros and the zero at
`c` becomes one.  The change in the number of one-run starts is
`1 - 1_{bit(a-1)=0} - 1_{bit(c+1)=1}`, hence at most one; a bit below
position 0 is defined to be zero.  If no carry is required, flipping the
single bit also increases the count by at most one.  For a borrow through
zeros, the change is
`1_{bit(a-1)=0} - 1 + 1_{bit(c+1)=1}`, again at most one.

Apply these operations starting from zero, adding all positive summands
of (12) first and then subtracting the negative ones.  During the
subtractions all partial values remain at least the final positive
integer `N`.  There are exactly `m` operations, proving (13).

For even positive `N`, the canonical expansion starts with one and ends
with zero.  It follows that

\[
\operatorname{DC}(N,2)=2B_1(N)-1\le2m-1.
\tag{14}
\]

## 5. Effective lower bound for reset growth

Put `D=5^b+1` and `k=wt(D)`.  The values are

| `b` | `D` | binary expansion of `D` | `k` |
|---:|---:|:---|---:|
| 1 | 6 | 110 | 2 |
| 2 | 26 | 11010 | 3 |
| 4 | 626 | 1001110010 | 5 |

Each one-run in `Q` is a difference of two powers of 2.  By (11), `Q` is
therefore a signed sum of `2(K+2)` powers.  Multiplication by the `k`
nonzero binary digits of `D` expresses the even integer `N=DQ=5^e+1`
as a signed sum of at most `2k(K+2)` powers.  By (14),

\[
\operatorname{DC}(N,2)\le4k(K+2)-1.
\tag{15}
\]

Bugeaud, Cipu and Mignotte, Theorem 3.1, give an effectively computable
positive constant `C`, depending only on the two multiplicatively
independent bases, such that

\[
\operatorname{DC}(N,2)+\operatorname{DC}(N,5)
\ge \frac{\log\log N}{\log\log\log N+C}-1.
\tag{16}
\]

We use (16) only for `N>32`.  This avoids an inconsequential ambiguity in
plain-text extraction of the small cutoff in the primary PDF.  In (10),
`e>=3` and `N>=126`, so the condition holds.  The base-5 expansion of
`5^e+1` has two digit changes.  Combining (15) and (16) gives the explicit
inequality

\[
\boxed{
K\ \ge\ \frac1{4k}
\left(\frac{\log\log(5^e+1)}{
\log\log\log(5^e+1)+C}-2\right)-2.
}
\tag{17}
\]

In particular, there are effectively computable positive constants
`c_b,e_b` with

\[
\boxed{K\ge c_b\frac{\log e}{\log\log e}
\qquad(e\ge e_b).}
\tag{18}
\]

The source theorem establishes effective computability, not a small
numerical value of `C`; no numerical cutoff has been claimed here.
Equations (17)--(18) are our deductions from the cited theorem and the
elementary binary analysis, not statements copied from that paper.

This bound holds for the deterministic arithmetic path of every integer
in (10).  Therefore it also holds for an actual completely dyadic prime
component if one exists.  It quantifies required resets; it does not
convert a reset into a new leaf.

## 6. The inherited 3-free congruence as a binary language

Under the additional actual-component hypothesis that 3 is absent,
`five_two_leaf_attack.md`, Section 7, proves

\[
h_i\equiv1\pmod4,\qquad r\equiv1\pmod4.
\tag{19}
\]

For the quotient (10), `h_0=1`.  The exact encoding converts (19) into a
whole-string restriction: every one-run of `Q` other than its final
single one-bit has length divisible by 4.  Equivalently, its canonical
binary string has the form

\[
1^{4a_0}0^{z_1}1^{4a_1}\cdots
0^{z_{K+1}}1,
\quad a_i,z_i\ge1.
\tag{20}
\]

The leading run has length `r-1`; each remaining nonterminal one-run
corresponds to an exceptional `h_i`, and has length `h_i-1`.  In
particular `wt(Q)=1 (mod 4)` and

\[
H\ge n+4K.
\tag{21}
\]

For `b=1`, omission of 3 follows from the disjoint base component.
For `b=2,4`, it is an additional hypothesis, exactly as in the inherited
argument.  Neither the regular pattern (20) nor the quantitative lower
bound (18) presently excludes all quotient values (10).  Claiming such
an exclusion would require a further theorem about powers of 5 and these
binary patterns, together with all prime-chain conditions.

## 7. Why terminal five-adic mass cannot be ignored

Suppose the internal equations are dyadic but the actual leaf is

\[
q_n=2^r5^u-1,\qquad u>0.
\]

The canonical arithmetic path continues beyond this actual leaf by the
virtual step `q_n -> 5^u`, with exponent `r`, and then by the canonical
arithmetic path of `5^u`.  The latter is generally not an ordinary-prime
component.  Let `K_ar(x)` denote the canonical arithmetic reset count.
Its exact additivity is

\[
\boxed{K_{\rm ar}(Q)=K_{\rm internal}
+\mathbf1_{r\ge2}+K_{\rm ar}(5^u).}
\tag{22}
\]

Thus (17) bounds the sum in (22).  It does not bound the actual internal
reset count alone when `u` varies.  For uniformly bounded `u`, the extra
term is bounded and an effective lower bound for internal resets follows.
For unbounded `u`, terminal five-adic mass is a real remaining escape.

If an internal multiplier itself contains a factor of 5, the canonical
binary path already diverges from the actual prime path at that step;
the same shortcut is unavailable.  These restrictions are why the result
does not establish `bounded L => bounded K` for arbitrary source forests.

## 8. Formalization boundary and sources

`DyadicChainDigits.lean` proves the affine identity, strict intercept
bound, increasing partial exponent list, exact binary-defect support in
`Nat.bitIndices`, and the equality between the exception count and gaps
between those bit indices.  Every successor equation is retained in the
inductive predicate `Path`.  The analytic digit-change theorem and the
conversion from signed-power sums to a digit-change bound are paper
arguments, not imported Lean axioms or claimed Lean theorems.

Primary sources:

1. Y. Bugeaud, M. Cipu and M. Mignotte, *On the representation of Fibonacci
   and Lucas numbers in an integer base*, Theorem 3.1 and its proof in
   Section 4, author-hosted manuscript:
   <https://irma.math.unistra.fr/~bugeaud/travaux/Ribfinal1.pdf>.
2. C. L. Stewart, *On the representation of an integer in two different
   bases*, J. reine angew. Math. **319** (1980), 63--72, Theorems 1--2:
   <https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/j-reine-ange-math-1980.pdf>.
   Stewart's stated `L_{alpha,a}` counts digits different from a fixed
   digit, not adjacent digit changes; Theorem 3.1 of source 1 is the
   precise result used for (16).
3. The inherited project proof `five_two_leaf_attack.md`, Sections 6--8,
   and the phase-8 `INTERCEPT_SOURCE_ARITHMETIC.md`.  The present note
   preserves their distinction between pure and mixed terminal costs.
