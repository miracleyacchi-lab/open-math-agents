# Branch-defect aggregation without a degree bound

Date: 2026-11-30 JST. This extends, and does not replace, the completed
phase6 `MULTI_CHILD_GRAHAM.md`. The original H2 remains open.

## 1. What is inherited, and what is added

For the complete exact-balance forest, let B be the set of branching
vertices, let G be its roots, and write L for the total number of leaves
and r for the number of roots. For each internal vertex p choose its
largest child s(p), and put

\[
E_p=\operatorname{Ch}(p)\setminus\{s(p)\},\qquad
E=\bigcup_{p\in B}E_p.
\]

Supply uniqueness makes the E_p pairwise disjoint. The earlier formal
finite-forest count gives |E|=L-r. It gives |B|<=L-r, not the reverse
inequality. No degree bound is used below.

The phase6 local split proves, at every branch,

\[
0<\rho_p<\prod_{q\in E_p}(1-1/q)=:t_p\le1.
\]

The newly proved aggregate is

\[
\boxed{
\sum_{p\in B}(1-\rho_p)
  >1-\prod_{q\in E}(1-1/q),\quad B\ne\varnothing.
}\tag{1}
\]

Thus all L-r extra children contribute to a lower bound on the sum of
the linear branch defects. They contribute through a nonlinear expression;
adding every reciprocal directly to the linear defect would be false.

This is stronger in scope than summing one minimum-child charge per
branch: a single branch of arbitrarily high degree is included correctly.
It is not stronger than the full phase6 logarithmic product budget.
Its purpose is to give precisely the requested linear-defect sum with
all child charges retained and no degree assumption.

## 2. Elementary proof

For any finite family 0<=t_i<=1,

\[
1-\prod_i t_i\le\sum_i(1-t_i).
\]

This follows by induction from

\[
1-uv=(1-u)+(1-v)-(1-u)(1-v)\le(1-u)+(1-v).
\]

The strict inequality rho_p<t_p gives

\[
\sum_{p\in B}(1-\rho_p)>
\sum_{p\in B}(1-t_p)\ge1-\prod_{p\in B}t_p.
\]

Finally the disjoint E_p turn the last product into the product over E.
The empty-branch case has both sides zero, so it must be kept separate.

## 3. A cutoff count and a rational lower bound

Fix a real or rational X>1 and define the cutoff count

\[
N_E(X)=|\{q\in E:q\le X\}|.
\]

Deleting factors in [0,1] increases a product. Each retained factor is
at most 1-1/X. Therefore (1) yields

\[
\boxed{
\sum_{p\in B}(1-\rho_p)
 >1-\left(1-\frac1X\right)^{N_E(X)}
 \ge\frac{N_E(X)}{X+N_E(X)}.
}\tag{2}
\]

The last inequality is valid for every nonnegative integer n=N_E(X).
One convenient proof is the induction

\[
\left(1-\frac1X\right)^n(X+n)\le X.
\]

The induction step uses the exact identity

\[
\left(1-\frac1X\right)(X+n+1)
  =X+n-\frac{n+1}{X}.
\]

If every extra child is at most X, replace N_E(X) by L-r. This is a
conditional lower bound in L-r that remains valid for one very large
branch. If only a fraction alpha of the extra children lies below X,
use N_E(X)>=alpha(L-r), with integer rounding as appropriate.

## 4. The exact collision condition

Write U_kappa=1677721600/493936569 for the earlier complete smooth-leaf
product cap, and

\[
R(a,e)=\frac{2}{(1+2^{-a})(1+5^{-e})},\qquad
R_G=\prod_{g\in G}(1-1/g).
\]

The exact full-forest Graham identity gives

\[
R(a,e)
 =\left(\prod_\ell\kappa(\ell)\right)R_G
   \left(\prod_{p\in B}\rho_p\right)
   \left(\prod_{p\text{ unary}}\rho_p\right)
 \le U_\kappa R_G\prod_{p\in B}\rho_p.
\]

Since 0<rho_p<1 on every branch,

\[
\boxed{
\sum_{p\in B}(1-\rho_p)
 <-\log\prod_{p\in B}\rho_p
 \le\log\frac{U_\kappa R_G}{R(a,e)}.
}\tag{3}

Consequently a branch-containing actual solution is impossible whenever

\[
1-\left(1-\frac1X\right)^{N_E(X)}
 \ge\log\frac{U_\kappa R_G}{R(a,e)}.
\tag{4}
\]

This retains the actual root factors, so it improves when a known source
root is available. The prior global H2 floor a>=14, e>=41 supplies

\[
\log(U_\kappa/R(a,e))<53/100.
\]

Hence the fully explicit sufficient condition

\[
1-\left(1-\frac1X\right)^{N_E(X)}\ge53/100
\]

already contradicts exact balance. A weaker all-rational sufficient
condition is 47N_E(X)>=53X, from the last inequality in (2).

For integer X the following are the first cutoff counts which make
the displayed geometric lower bound at least 53/100. These finite
numbers merely illustrate formula (4); they are not claimed to occur
in an actual forest.

| X | First excluded N_E(X) from this linear-defect bound |
|---:|---:|
| 7 | 5 |
| 10 | 8 |
| 30 | 23 |
| 100 | 76 |
| 1000 | 755 |

Some of these counts already exceed the number of available ordinary
primes. The earlier logarithmic charge budget gives stronger occupancy
constraints; the new formula specifically resolves how to aggregate
linear defects without mistaking branch count for child excess.

## 5. Why this does not exclude L tending to infinity

The condition |E|=L-r does not bound N_E(X) below for any fixed X.
Even if r is bounded and L-r tends to infinity, all new charged labels
may lie beyond the chosen cutoff. Distinctness alone also gives no
positive lower bound on the sum of reciprocals for a prescribed count:
all labels may be taken arbitrarily large in that weaker model.

In addition, L may grow through the number of roots. Then L-r may
remain small or zero; a branch-only estimate necessarily misses that
growth. The phase6 charge set C=G union E has exactly L elements and
its product/logarithmic budget covers this second possibility.

These observations identify gaps in a proposed inference. They do not
construct a family satisfying the two exact source equations and do
not disprove the desired theorem for actual H2 solutions.

## 6. Formal scope

`BranchDefectAggregation.lean` proves eight declarations in rational
arithmetic:

1. `one_sub_prod_le_sum_one_sub`: the finite product-defect inequality.
2. `grouped_strict_defect_bound`: strict aggregation of group charges.
3. `prod_le_prod_subset`: deletion of factors in [0,1].
4. `cutoff_product_bound`: product envelope from a cutoff count.
5. `cutoff_power_defect_lower`: the rational n/(X+n) lower bound.
6. `all_extra_children_defect_bound`: (1) for disjoint finite child sets.
7. `cutoff_branch_defect_bound`: the strict geometric inequality in (2).
8. `rational_cutoff_branch_defect_bound`: its strict rational corollary.

The file compiles under Lean 4.33.1 and the pinned mathlib
0df444a360eaa60ab8c11dca51a86af692955474. All eight axiom reports use
only propext, Classical.choice, and Quot.sound. There is no admitted
proof or added axiom. The generic theorem explicitly assumes the
disjoint charge sets, positivity of child labels, and the previously
proved local rho bound. Instantiating these with the complete forest
uses the phase6 count/local theorems. The logarithmic global budget
and the final application to H2 remain paper deductions here.

## 7. Provenance

- Parent mathematical scope and definitions:
  `MULTI_CHILD_GRAHAM.md`, Sections 1-8, phase6.
- Formal finite-forest identity |E|=L-r and uniqueness:
  `ForestCharges.lean`, `extraChildren_card`,
  `sum_extra_children_add_card_roots`.
- Local strict product charge:
  `MultiChildGraham.lean`, `rho_lt_unselected_product`,
  `rho_split_finset`.
- Earlier smooth-leaf product cap and complete source balance:
  phase3 `global_graham.md`, phase4 `GRAHAM_PENALTIES.md`, and
  phase6 `MULTI_CHILD_GRAHAM.md`, Sections 5-6.

No source branch enumeration, numerical exponent sieve, official
submission, or claim of a uniform L or K bound is made by this addition.
