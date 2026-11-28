# An integral Cross(a, 2, a) construction for every a ≥ 2

**Status:** mathematical finite-block argument with exact integer arithmetic;
only the case **a = 7** is currently accepted by the Lean kernel in
[`TensorSevenCrossUnimodular.lean`](TensorSevenCrossUnimodular.lean).
The general-a direct-sum argument below still needs Lean formalization.
This is a lemma for tensor *growth*, not a proof of Friedland's conjecture.

## Statement

Let a ≥ 2. Fix x₁,x₂ : Fin a → Fin a → ℂ and
y,z : Fin a → Fin 2 → ℂ such that, for every tensor
T : Fin a → Fin 2 → Fin 2 → ℂ, there are
v,w : Fin a → Fin 2 → ℂ with

T(i,j,k) = Σₜ [x₂(t,i) v(t,j) z(t,k) + x₁(t,i) y(t,j) w(t,k)].

Equivalently, the 4a×4a complex tangent matrix of the above linear
map in (v,w) is invertible. It suffices to make this matrix invertible
over ℤ.

## Two explicit unimodular building blocks

For each block, rows of x₁ and x₂ are indexed by t, columns by i,
and rows of y and z are indexed by t, columns by j or k.

*Size two:*

    x₁ = [[1,0],[1,0]]
    x₂ = [[0,1],[0,1]]
    y = z = [[1,0],[0,1]]

The 8×8 integer tangent matrix is

    A[(i,j,k),(t,dir)] =
      if dir<2: [j=dir] x₂[t,i] z[t,k]
      else:     [k=dir-2] x₁[t,i] y[t,j],

with indices i,t∈{0,1}, j,k∈{0,1}. Direct exact elimination gives
det(A) = -1.

*Size three:*

    x₁ = [[0,0,1],[0,1,0],[1,0,0]]
    x₂ = [[0,1,1],[1,0,1],[1,1,0]]
    y = z = [[0,1],[1,0],[1,1]]

The 12×12 tangent matrix defined by the same coefficient rule has
det(A) = +1.

## Direct-sum proof for every a

Every a ≥ 2 is a sum of twos, if even, or one three followed by twos,
if odd. Partition Fin a into such blocks. Extend x₁ and x₂ by zero
outside each block, keeping y and z unchanged on the corresponding
local t-indices. Each term of the tangent matrix connects only row
indices i and summand indices t from the same block, so after permuting
rows and columns, it is block diagonal with 8×8 and 12×12 blocks.

Each small block is unimodular. Therefore the full 4a×4a tangent matrix
has determinant ±1, hence an integral inverse, and therefore is
invertible over ℂ. Using its inverse to solve the linear system for
(v,w) gives the desired Cross(a,2,a) identity.

## Reproducible computations and formalization status

The exact factor construction and inverse can be rebuilt by the
standard-library Python file `cross_sector_all_dimensions.py`
inside the archived `TensorRank7_exact_growth_certificates_20261128.zip`.
It verifies AB=BA=I over ℤ for a=2,3,7,8,32 with no floating-point
arithmetic. The concrete a=7 proof was independently checked by
Lean 4 in GitHub Actions
[run 46151822215](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46151822215)
and has only `propext`, `Classical.choice`, `Quot.sound` axioms.

The general block-sum construction has not yet been formalized in Lean.
It does not establish the large base or border conditions; odd and
rectangular generic-rank formats remain separate obligations.
