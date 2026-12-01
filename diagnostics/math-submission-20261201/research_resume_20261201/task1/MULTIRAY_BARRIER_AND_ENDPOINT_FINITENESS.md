# Multiray remainders, a precise relaxation, and a finite endpoint theorem

2026-12-01. Original H2 continuation. These are paper results. No Lean build is
claimed. The unrestricted prime-ray irrationality theorem is proved in
`../task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md` and independently audited in
`RAY_IRRATIONALITY_INDEPENDENT_AUDIT.md`.

## 1. Why the single-ray finite-state proof does not transfer to a product

For each of r>=2 prime rays, write

    p_(i,n) + 1 = m_(i,n) p_(i,n-1),
    A_(i,n) = product of its multipliers through n,
    alpha_i = lim p_(i,n)/A_(i,n).

At an arbitrary cut on each ray, abbreviate its tip and product by p_i,A_i.
Let tau_i be its remaining normalized tail. Then

    p_i/A_i = alpha_i + tau_i,       0 < tau_i <= 1/A_i.

Suppose, as would follow from a rational total product after removing a fixed
finite prefactor, that product_i alpha_i = C/D for positive integers C,D.
The simultaneous integer remainder is

    Z = D product_i p_i - C product_i A_i > 0.

The product difference inequality gives only

    1 <= Z <= D sum_i product_(j != i) p_j.             (1)

For one ray this is the fixed bound Z<=D. For two rays it is D(p_1+p_2),
and for more rays it has degree r-1 in the growing tips. Hence the integer
state space obtained by this argument is not finite.

There is also an exact obstruction in the transition law. Advancing only ray
k by p'_k=m p_k-1 and A'_k=m A_k gives

    Z' = m Z - D product_(j != k) p_j.                 (2)

The subtracted term is the product of the other current tips, rather than a
fixed integer. Even when all multipliers use a fixed prime set and denominator
normalization makes Z free of those primes, recovering m requires the other
tips as part of the state. Those tips are unbounded. Reverse uniqueness on an
infinite state space supplies no eventual-periodicity conclusion.

These are exact identities, not a proof that multiray rationality is possible
for actual prime forests. They identify the missing bounded state parameter.
No uniform count of ESS solutions for varying groups or term counts repairs
this gap by itself.

## 2. A fully explicit two-ray integer relaxation with product 2

The following model demonstrates why one cannot discard primality and rely
only on the affine recurrences, positive limits, unique children, and pure
powers-of-two multipliers.

Set

    b_1=3, b_2=7,
    alpha=sqrt(6), beta=16/sqrt(6).

Then 2<alpha<3, 6<beta<7, alpha*beta=16, and both are irrational. Put

    theta_1=3-alpha,       theta_2=7-beta.

Each theta is irrational and lies in (0,1). Write its binary expansion as
theta=sum_(j>=1) 2^(-H_j), where H_j are the increasing positions of its 1
digits. There are infinitely many such digits. Let H_0=0,
m_j=2^(H_j-H_(j-1)), and recursively set

    x_0=b,       x_j=m_j x_(j-1)-1.

All x_j are strictly increasing positive odd integers, all m_j are powers of
2 at least 2, and the usual telescoping identity gives

    lim x_j/(product_(k<=j)m_k)=b-theta.

Therefore the products over the two integer rays, including their bottom
vertices, are

    F_1=4/alpha,       F_2=8/beta,
    F_1*F_2=32/(alpha*beta)=2.                         (3)

Both F_1 and F_2 are irrational.

The two integer rays do not meet. At every nonbottom vertex x, the preceding
label is the odd part of x+1 and is therefore uniquely determined by x.
Both bottom labels 3 and 7 have odd part 1 after adding 1. If the rays first
met above their bottoms, iterating this unique predecessor would give both
different bottom labels on one predecessor path, which is impossible. Neither
bottom can be a nonbottom vertex of the other ray for the same reason.

This is a two-leaf, disjoint integer-chain model with unique chosen children.
It is **not** an actual ordinary-prime forest: some labels are composite, the
first ray already includes the reserved label 5, the full prime-factor child
sets are not being imposed, and neither source identity in (E) is asserted.
The odd-e modulo-3 restrictions are also not imposed. Thus (3) is neither an
H2 counterexample nor evidence that its remaining assertion is false.

The useful conclusion is narrower: rationality of the product cannot be
excluded by irrationality of the separate factors plus the affine identities
alone. A further use of actual primality, source supply, or cross-component
arithmetic is necessary.

## 3. Positive fixed endpoint defect gives finite chains, with arbitrary multipliers

Here is an unconditional finite counterpart that does follow from the new
prime-ray theorem.

**Theorem.** Fix a prime b and positive integers C,D,E. There are only finitely
many finite prime chains

    p_0=b, p_1,...,p_n,
    p_i=m_i p_(i-1)-1, m_i>=2 integer,
    A_i=product_(j<=i)m_j, A_0=1,

satisfying the endpoint equation

    D p_n - C A_n = E.                               (4)

No smoothness, bounded-prime-support, or bounded-number-of-multipliers
hypothesis is imposed. All such chains can be enumerated by an algorithm
whose termination is proved below.

**Proof.** Put z_i=Dp_i-CA_i. Then z_(i+1)=m_(i+1)z_i-D and z_n=E. Reading
this recurrence backwards shows that every z_i is positive. More explicitly,

    z_i = E/(m_(i+1)...m_n)
          + D sum_(k=i+1)^n 1/(m_(i+1)...m_k).

Since every multiplier is at least 2,

    1 <= z_i <= D+E = H.

Consequently

    m_(i+1) = (z_(i+1)+D)/z_i <= 2D+E = R.            (5)

Construct the tree of all prime paths from p_0=b, with A_0=1 and
z_0=Db-C, keeping only vertices whose integer z lies in [1,H]. If z_0 is not
in that interval the tree is empty. At each node only the finitely many
m in {2,...,R} need be tested, using the exact integer equations and a
deterministic primality test.

If this tree were infinite, the elementary finitely branching tree lemma
(Konig's lemma) would give an infinite prime ray with z_i in [1,H]. But then

    p_i/A_i = C/D + z_i/(D A_i) -> C/D,

contradicting the unrestricted prime-ray irrationality theorem. The tree is
therefore finite. Its nodes with z=E are precisely the required endpoints,
which proves both finiteness and termination of exhaustive tree search. QED.

This conclusion is effective in the sense of a terminating algorithm, not a
closed numerical height formula. One must not describe the proof as giving
the earlier explicit bounded-(L,K) recurrence.

**Uniform finite-data corollary.** For fixed positive b_0,D_0,E_0, only finitely
many such chains exist with b<=b_0, 1<=D<=D_0, 1<=E<=E_0, allowing C to vary
over positive integers. Indeed positivity of z_0 implies C<Db, so there are
only finitely many possible C as well. Therefore chain length, all multiplier
values, and all prime labels have a computably enumerable uniform bound in
these three input bounds.

## 4. Application boundary for the source equations

Equation (4) is a genuine additional condition on endpoint data, and it permits
arbitrarily varying multipliers before finiteness is proved. It applies whenever
an actual source quotient and the valuation budgets supply fixed positive
integers C,D,E of that form. It does not require support control on the affine
intercept beta=A_n b-p_n.

However, the full bounded-leaf problem has not been reduced to bounded b,D,E.
With several growing components, D or the positive defect E obtained after
clearing the other source roots can grow. Formula (2) exhibits exactly this
cross-component quantity. Bounded L alone does not presently bound it.

Thus the finite endpoint theorem is an alternative rigorous sufficient
condition; it is not an unconditional proof of bounded L => bounded K.

## 5. Provenance and verification status

The restored latest shared ledger through Section 17 was checked, with special
attention to M22–26, C09, and K32/M17/C10. The source is
`../source/ERDOS1052_SHARED_LEDGER_20261201.md`, SHA256
`209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699`.
The old mixed-ray note already proves the simultaneous-gap necessary condition
and warns that products of irrational rays need not be irrational; that warning
is inherited here. This note adds the explicit product-remainder transition,
the fully specified integer relaxation, and the positive endpoint finiteness
deduction from the strengthened prime-ray theorem. The relaxed construction is
not used to redefine the actual K, as warned by the prior C10 correction.

These statements have paper proofs above. They have not been Lean checked or
submitted to an official checker. No full-H2 solution or new formal acceptance
is asserted, and no published-literature priority claim is made.
