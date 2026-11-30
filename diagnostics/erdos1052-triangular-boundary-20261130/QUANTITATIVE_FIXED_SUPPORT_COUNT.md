# An explicit number bound for fixed-support, bounded-leaf solutions

Research date: 2026-11-30 JST. Parent proof commit
`26c29e860ecabbe4c17f503d67c9d5a238317887`.

## 1. Statement and distinction from an exponent bound

Fix an integer `L0 >= 1` and one finite set `S` of ordinary primes.
Here ordinary means prime and different from 2 and 5. Consider the
actual triples `(a,e,P)` in `BOUNDED_LEAF_INTERCEPT_SUPPORT.md`: both
exponents are positive, exact balance holds, total leaf count is at most
`L0`, and all positive canonical unary intercepts have ordinary prime
divisors in this **same fixed set** `S`.

Put

\[
N=2L_0,\qquad T=3^N+2,\qquad d=2+|S|,
\]

\[
\boxed{
\mathcal C(L_0,|S|)=
3N\,[4(N+1)]^N\,T^{2T}\,
3^{\,T(6T)^{3T}(dT+1)}.
}\tag{1}
\]

Then the number of these actual triples is at most
`C(L0,|S|)`. In particular, the bound on their **number** is uniform
over the choices of a fixed support set of the same cardinality.

This is a quantitative consequence of the phase8 branching theorem,
not a proof of a new absolute source-exponent bound. The largest `a` or
`e` is not shown to be bounded by (1). Nor does (1) allow the support set to change
from solution to solution and still bound the union of those classes.
The latter union can involve infinitely many multiplicative groups.

If `L0=0`, the positive-exponent class is empty: the actual forest is
nonempty and every nonempty finite decreasing forest has a leaf.

## 2. A fixed exponent pair determines at most one actual support

The complete source reachability predicates are independent of `P`:
`SourceReach a p` starts at every ordinary factor of `2^a+1` and closes
under every ordinary factor of successors; `FiveReach e p` does the
same for `5^e+1`. The previously checked partition gives exactly

\[
p\in P\iff \operatorname{SourceReach}(a,p)
                \lor\operatorname{FiveReach}(e,p).
\tag{2}
\]

Consequently, for two actual solutions with the same `(a,e)`, their
supports agree. This also shows that the binary component depends only
on `a` and the five component only on `e`, whenever an actual solution
exists with those parameters. No finite search for its support is
asserted here.

The four direct consequences of the inherited complete-source partition
are checked in `SourceSupportUniqueness.lean`:

- `mem_iff_complete_source_reach`;
- `support_unique`;
- `binary_component_source_unique`;
- `five_component_source_unique`.

Thus it suffices to count the attainable exponent pairs. Equation (2)
was already implicit in the complete-source construction; its separate
formalization is recorded to justify passing from pairs to triples.

## 3. Explicit bound on the number of shapes and monomial terms

The canonical contracted skeleton has `n=L+B <= 2L0-1 < N` vertices.
Overcount by allowing every `1 <= n <= N`, and temporarily label the
vertices by `1,...,n`. A parent map with value 0 marking a root has at
most `(n+1)^n` choices. Ignoring cycle and degree restrictions only
increases this number. There are at most `2^n` source-colour choices
and `2^n` zero/nonzero unary-segment patterns. Finally
`c=v5(2^a+1)` has the three previously proved possible values 0,1,2.
The number of all these discrete patterns is therefore at most

\[
3\sum_{n=1}^N[4(n+1)]^n
\le3N[4(N+1)]^N.
\tag{3}
\]

For a retained vertex use the unchanged recursions

\[
q_v=A_vz_v-\beta_v,
\qquad
z_v=W_v-1\quad\text{(leaf)},
\]
\[
z_v=M_v\prod_wq_w-1\quad\text{(branch)}.
\tag{4}
\]

For a zero segment, substitute `A=1,beta=0`. Count raw nonzero
monomial terms before collecting equal monomials. A leaf top has at
most 3 terms. A branch top has at most the product of its child term
counts plus 2. If the subtree of `v` has `n_v` retained vertices, finite
induction gives

\[
\operatorname{terms}(q_v)\le3^{n_v}:
\quad
\prod_w3^{n_w}+2=3^{n_v-1}+2\le3^{n_v}.
\tag{5}
\]

Each complete source equation has a product of a subset of root tops,
followed by the two source terms `-X-1` or `-Y-1`. Therefore each of
the two expanded equations has at most

\[
3^N+2=T
\tag{6}
\]

nonzero monomial terms. This bound is independent of every unary
length, multiplier exponent, intercept size, and exception count.

## 4. Quantitative count of the ESS templates

Use the one common multiplicative group
`G=<2,5,S>`, of rank `d`. In a zero-sum block with `k >= 2` terms,
normalizing by one reference term gives a nondegenerate equation in
`k-1` variables in `G^(k-1)`, with rank `d(k-1)`.

Evertse--Schlickewei--Schmidt, Theorem 1.1, bounds the number of these
ratio vectors by

\[
\exp\!\left((6(k-1))^{3(k-1)}(d(k-1)+1)\right)
\le \exp\!\left((6T)^{3T}(dT+1)\right).
\tag{7}
\]

For `k=2` the unique ratio is immediate and is also bounded by the
right side. Since `exp(1)<3`, every block has at most

\[
U=3^{(6T)^{3T}(dT+1)}
\tag{8}
\]

ratio choices. Coefficients of the expanded polynomials are fixed
within a discrete pattern; ESS allows these nonzero rational
coefficients and its count bound does not depend on their sizes.

A set of `m` labelled terms has at most `m^m` partitions: map every
term to the least-labelled member of its block. Each equation has at
most `T` terms, so a pair of partitions has at most `T^(2T)` choices.
No zero-sum block is a singleton because each term is nonzero. The
two equations together have at most `2T` terms, hence at most `T`
blocks. Their ratio-vector choices number at most `U^T`.

It follows that, for each discrete pattern, the number of templates
is at most

\[
T^{2T}U^T.
\tag{9}
\]

The phase8 positivity and multiplicative-interpolation argument proves
that all actual points in one template have the same `X=2^a` and
`Y=5^e`. It does not need all internal coordinates to be fixed. Thus
each template yields at most one exponent pair, and by (2) at most
one actual support. Multiplying (3) and (9) proves (1).

## 5. What the effective count does and does not provide

The number (1) can bound a list of distinct valid solutions if a common
finite intercept support has been certified. It can also bound the
number of exponent pairs in a proposed fixed-support classification.
It supplies no stopping exponent for brute-force enumeration: a finite
set with a bounded number of elements can contain an arbitrarily large
element. Enumerating some or even all currently known solutions does
not certify that the count bound has been exhausted.

Likewise, a rank bound for the group generated by the intercepts of
**one solution** does not place all solutions in a common group. The
common-group hypothesis in Section 4 is essential. No replacement of
that hypothesis by a per-solution rank bound is made.

The elementary explicit `A(L0,K0)` from phase7 remains a different
theorem: it bounds the height of both source exponents from actual leaf
and exception caps and does not use ESS. Formula (1) is a count result
under a fixed intercept-support assumption.

## 6. Verification scope and primary source

The source-reachability and support-uniqueness statements are Lean
checked. The skeleton term counting, minimal-block enumeration, ESS
application, and assembled cardinality bound are paper proofs. The
external ESS theorem is not introduced as a Lean axiom.

Primary source, checked at printed pages 807--808:
J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt,
*Linear equations in variables which lie in a multiplicative group*,
Annals of Mathematics 155 (2002), 807--836, Theorem 1.1.
https://arxiv.org/pdf/math/0409604
