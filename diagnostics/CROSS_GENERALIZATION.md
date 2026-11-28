# General cross-block tangent lemma and exact obligations

## Theorem (mathematical proof, Lean formalization pending)

For every integer a ≥ 3, the predicate Cross(a, 2, a) defined in the
SixSliceTensor reduction holds over the complex numbers:

Given any tensor T indexed by Fin a × Fin 2 × Fin 2, there exist fixed
x1, x2 : Fin a → Fin a → ℂ and y,z : Fin a → Fin 2 → ℂ such that
for every T there exist v,w : Fin a → Fin 2 → ℂ with

  T(i,j,k) = Σ_t [x2(t,i)*v(t,j)*z(t,k)
                  + x1(t,i)*y(t,j)*w(t,k)].

PROOF: Index t and i cyclically mod a. Choose distinct complex scalars
p_i=i, and set

  x1(t,i)=δ(i,t),   x2(t,i)=δ(i,t-1)+δ(i,t+1),
  y(t)=(1,p_t),     z(t)=(1,p_t).

Since a≥3, t-1 and t+1 are different, so the support is unambiguous.
Define the linear functional L_i(v0,v1)=v1-p_i*v0.
For each i define S_i(k)=L_i(T(i,·,k)) for k=0,1.
The two vectors z(i-1),z(i+1) form a basis of ℂ², because their
second coordinates p_{i-1},p_{i+1} differ. Hence unique α_i^- and
α_i^+ exist with S_i(k)=α_i^- z(i-1,k)+α_i^+ z(i+1,k).

For each t, since L_{t-1} and L_{t+1} are independent functionals,
there is a unique vector v(t) satisfying

  L_{t+1}(v(t))=α_{t+1}^-,
  L_{t-1}(v(t))=α_{t-1}^+.

Define R_i(j,k) = T(i,j,k)
    - v(i-1,j)*z(i-1,k) - v(i+1,j)*z(i+1,k).
By construction, L_i(R_i(·,k))=0 for k=0,1. Thus
R_i(1,k)=p_i R_i(0,k). Define w(i,k)=R_i(0,k);
then R_i(j,k)=y(i,j)*w(i,k).
Expanding the cyclic summation yields the exact required identity.
QED.

This solves the Cross condition mathematically for every a≥3,
not the Border condition, which remains necessary for tensor growth.
The Lean implementation and axiom audit still require the local checker.

## Concrete arithmetic certificate for a=7

The explicit cyclic construction produces an integer 28×28 tangent matrix.
Using row index 4*i+2*j+k and column index 4*t+direction, direct
fraction-free integer elimination gives

  det(A)=-640000 and det(A) mod 3 = 2.

The 28-row base-three right inverse in diagnostics/CrossSevenGF3.lean
satisfies A*B=I modulo 3, all 784 entries. Therefore, independently
of Lean, the explicit 7×2×2 complex tangent map is surjective.

The Lean file proposes the complete existential witness cross_seven;
it has not yet been kernel verified.

## Conditional even seven-slice family

The existing SixSliceTensor.grow lemma states that

  Spans(a,d,d,base) ∧ Border(a,d,h,base,extra)
    ∧ Cross(a,h,extra)
  ⇒ Spans(a,d+h*t,d+h*t,base+extra*t) for every natural t.

For a=7,d=28,h=2,base=90,extra=7 we have the exact identity

  ceil[7*(28+2t)^2/(2*(28+2t)+5)]=90+7t.

Write D=61+4t, N=7*(28+2t)^2, r=90+7t.
Then N-(r-1)*D=t+59>0 and r*D-N=3t+2≥0.
These exact inequalities prove the ceiling formula.

Remaining to prove the infinite even family formally:
1. Spans(7,28,28,90), with a Lean-accepted source certificate;
2. Border(7,28,2,90,7), the key unsolved block-extension obligation;
3. Cross(7,2,7), now mathematically proved with a Lean candidate;
4. accessibility of the existing private growth predicate and lemma;
5. bounded-grid conversion to the parent IsGenericRank predicate.

The odd square-ended series and strictly rectangular critical formats
are separate outstanding obligations. The conjecture as a whole
has not been proved.

SOURCES
- Friedland, Conjecture 5.1: https://arxiv.org/abs/0805.3777
- Formal statement: https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/
- Growth definition in reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean


## Verified finite input certificates for the growth construction (2026-11-28)

The earlier archive TensorSeven_GF2_GF3_GF5_Verified_blocks.zip contains
the exact factor arrays and reproducible scripts. All five finite algebraic
claims below have now been **independently rechecked** in the current
session, including using a second C++ GF(5) elimination implementation:

| Input | Exact arithmetic verification |
| --- | --- |
| Spans 7 28 28 90 | rank 5488/5488 of 5488×5670 tangent over GF(5) |
| Spans 7 29 29 94 | rank 5887/5887 of 5887×6110 tangent over GF(5) |
| Border 7 28 2 90 7 | right inverse AB=I of 812×829 tangent over GF(3) |
| Border 7 29 2 94 7 | right inverse AB=I of 840×859 tangent over GF(3) |
| Cross 7 2 7 | right inverse AB=I of 28×28 tangent over GF(2) |

The two GF(5) rank checks completed in 1.26 s and 2.01 s in C++,
respectively. The pure-standard-library GF(3) and GF(2) certificate
checks passed separately. Deterministic finite-field nonzero minors
yield nonzero minors over ℂ; mixing different primes across three
independent existence conditions is legitimate because each gives
a separate complex witness. The existing SixSliceTensor.grow lemma
glues these three conditions.

**Mathematical consequence, pending Lean verification of the large
certificates:** the entire even series

  IsGenericRank [7, 28+2*t, 28+2*t] (90+7*t)

is supported by explicit exact finite certificates and the already
formalized growth argument. The dimension-count lower bound is
the even ceiling identity proved above. The same inputs yield the odd
statement for t≤27 (29≤m≤83), but the odd series ceases to be sharp
at m=85.

Lean formalization status matters: the finite 7×28/29 GF(5) and
border GF(3) certificates still need kernel-checkable proof terms;
a reproducible conventional rank check by itself is not the same as
official Lean acceptance. Do not mark the full conjecture solved.

## Structural obstruction at the odd 83 → 85 jump

For any proposed Cross(a,h,extra) witness, its coefficient map has
2*h*extra complex input variables (the V and W variations) and
a*h*h output coordinates. Surjectivity therefore requires

  2*h*extra >= a*h*h.

For a=7,h=2, this forces extra>=7. Therefore Cross(7,2,6)
is mathematically impossible, and the odd 83→85 jump, where the
expected rank increases only by six, CANNOT be handled by the
existing width-two growth lemma. For h=1, extra>=4 is necessary,
so a single width-one step increasing the expected rank by only
three also cannot use the existing Cross-based growth lemma.
An independently optimized seed at 85 or a genuinely different
inductive step is necessary.
