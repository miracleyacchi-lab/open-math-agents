# Independent audit: multi-child charges, log losses, and unary segments

Date: 2026-11-30. Inspected `ForestCharges.lean`,
`MultiChildGraham.lean`, and the complete `MULTI_CHILD_GRAHAM.md`,
including its branch-minimum and critical-frontier additions. No
substantive mathematical discrepancy was found. The following records
the distinctions on which that conclusion depends.

## 1. Exact finite-forest counts

For an arbitrary valid selected child at each nonleaf,

\[
\sum_{p\text{ internal}}(d_p-1)+r=L.
\]

Unique parenthood makes the unselected child sets pairwise disjoint,
and roots occur in none of them. Consequently roots together with all
unselected children form a set of exactly \(L\) vertices. This counts
every extra child, not merely one child per branching vertex.

For a marked subset \(J\) of internal vertices with every unmarked
internal vertex unary, roots together with all children of marked
vertices have exactly \(L+|J|\) elements. Both the marked-subset
condition and the unary condition are explicit in `cutVertices_card`.
Taking \(J\) to be all branches and all exceptional unary vertices
gives \(L+b+K_u\). Because \(K=K_b+K_u\) and \(K_b\le b\),

\[
L+K\le L+b+K_u\le2L+K.
\]

These charged sets need not be antichains in the original forest.
A root can be an ancestor of another charged vertex. The proofs use
disjointness of child sets and roots, not disjointness of all descendant
closures. The final report states this restriction explicitly.

## 2. The local split is multiplicative

With selected child \(s\), unselected products
\(C=\prod_{q\ne s}q\), \(T=\prod_{q\ne s}(q-1)\), and
\(A=MC\), the exact split is

\[
\rho=\frac TC\,\theta,
\qquad \theta=\frac{A(s-1)}{As-2}.
\]

It retains all children. The formal finite-product theorem assumes
\(s\) belongs to the child set and explicitly excludes zero
denominators. For actual ordinary-prime children, the required
positivity follows from \(M\ge2\), \(q\ge3\).

At a branch \(C\ge3\), hence \(A\ge6\), and
\(1-\theta\ge2/(3s-1)>2/(3s)\). The exact fixed-child-set envelope
\(\rho\le\prod(q-1)/(\prod q-1)\) is attained algebraically at
\(M=2\); it does not assert that every such parent is prime.

## 3. Linear defects and logarithmic losses are not interchangeable

Writing \(u=T/C\), \(v=\theta\), the total linear defect is

\[
1-uv=(1-u)+u(1-v),
\]

not the unweighted sum \((1-u)+(1-v)\). The additive multi-child
charges are valid for

\[
-\log\rho=\sum_{q\ne s}-\log(1-1/q)-\log\theta.
\]

The report consistently uses this logarithmic identity. Its prime-star
control \(1301\to\{3,7,31\}\), with linear defect
\(29/65<1/3+1/7\), correctly exposes the invalid stronger inference.

The separately stated linear-defect bound sums one minimum-child
charge per branch. Those minima are distinct by unique parenthood.
The strict version requires at least one branch; the report correctly
treats the zero-branch and zero-cutoff-count cases separately. The
degree/cutoff implication also explicitly assumes a uniform degree
bound and bounded branch minima; neither is inferred from H2.

## 4. The global weighted budgets

The full product identity and the exact local split combine without
double-counting a factor. Charging a branch's unselected children and
its residual \(\theta\) uses two separate factors of \(\rho\).

For the critical cut set, roots carry coefficient 1, all children of
a branch carry coefficient at least \(2/3\), and the child of an
exceptional unary vertex carries coefficient at least \(1/2\).
Unique parenthood keeps all these assigned child labels distinct.
Thus the report's logarithmic budget below \(0.53\) implies

\[
\sum_{q\in\mathscr R}\frac1q<\frac{53}{50}.
\]

This is a reciprocal-weight bound. It gives a count bound only after
an upper bound on the charged labels is supplied. The inequalities
\(L+K\le|\mathscr R|\le2L+K\) alone do not supply that upper bound.

The cutoff product bounds also use separate factors correctly. The
branch residual class contains branches whose selected largest child
is at most the cutoff, which is equivalent to all their children being
at most that cutoff. Unary pure-reset and positive-five-cost classes
are disjoint from branches and from each other. Conditions on a charged
subset are not silently reinterpreted as exclusions of the same subset
from the whole support \(P\).

The numerical cap and exact rational certificates are reused or checked
by the report's named verification scripts. This audit checks their
mathematical use and scope; it does not claim to have independently
rerun the already completed finite numerical checks.

## 5. The integer-label relaxation has the stated limited scope

The recurrence \(m_{i+1}=1+4\prod_{j\le i}m_j\), with
\(m_1\equiv1\pmod4\), gives pairwise coprime exponents and hence
pairwise coprime labels \(2^{m_i}-1\). Their successors are powers
of two, and their labels are not divisible by 5. The star root
\(2\prod\ell_i-1\) satisfies the displayed local product identity.

The correction product is exactly

\[
\frac{\prod_i(1-1/\ell_i)}{1-1/(2\prod_i\ell_i)}.
\]

Its negative logarithm is less than \(\sum_i-\log(1-1/\ell_i)\),
which is at most \(2^{2-m_1}\) by the displayed geometric estimate.
This verifies bounded loss while the integer star's leaf count grows.

Composite child labels are allowed in this relaxation, and the example
explicitly exhibits one. It does not preserve the ordinary-prime supply
conditions of `ExactData`, and it does not satisfy the two source
equations merely by satisfying the local formulas. The final report
correctly states these limitations. It is not a counterexample to H2.

## 6. New elementary unary-segment Lean support

`UnarySegmentLoss.lean` uses upward indexing:
\(q_{i+1}+1=M_iq_i\). For \(M\ge2\), \(q\ge3\), it proves
the exact positive slack

\[
\left(\frac1{q-1}-\frac1{Mq-2}\right)
-\frac{M-2}{Mq-2}
=\frac{M+q-3}{(q-1)(Mq-2)}>0.
\]

It then proves the finite sum bound

\[
\sum_{i<n}(1-\rho_i)
\le\frac1{q_0-1}-\frac1{q_n-1}.
\]

For \(A_n=\prod_{i<n}M_i\), define the affine offset by
\(B_0=0\), \(B_{i+1}=M_iB_i+M_i-2\). The same file proves

\[
\begin{aligned}
q_n-1&=A_n(q_0-1)+B_n,\\
\prod_{i<n}\rho_i&=\frac{A_n(q_0-1)}{q_n-1},\\
1-\prod_{i<n}\rho_i&=\frac{B_n}{q_n-1}<\frac1{q_0}.
\end{aligned}
\]

The last inequality uses the proved estimate \(B_n\le A_n-1\).
It has no input bound on the number or sizes of exceptional multipliers.
The zero-length segment is included: its sum and product defect are
zero, while its product is one.

The sum of individual linear defects, the defect of the total product,
and the negative logarithm of the product are different quantities.
The Lean file does not identify them. In particular, the product-defect
bound below \(1/q_0\) must not be restated as a logarithmic-loss bound
below \(1/q_0\). The corresponding logarithmic bound, as a separate
paper consequence, is \(-\log(1-1/q_0)\).

## 7. Verification and remaining scope

The new unary file compiled with exit status 0; all five principal
axiom reports are exactly `[propext, Classical.choice, Quot.sound]`.
It adds no `sorry`, `admit`, or axiom. These are elementary rational
finite-segment theorems, with all local recurrence and positivity
hypotheses visible.

The two Task2 Lean files establish finite-forest counts and local rational
identities. Their full forest/log-budget applications remain paper
proofs, as the report states. None of these results gives a uniform
bound on \(L\) or \(K\), and none replaces the missing arithmetic
control on charged vertices that may grow without bound.
