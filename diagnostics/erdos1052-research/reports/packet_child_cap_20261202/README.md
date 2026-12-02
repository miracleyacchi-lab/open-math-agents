# Erdős 1052 — prime-power packet/direct-child cap (2026-12-02 JST)

M = paper proof; C = exact computer checks; P = uncompiled Lean candidate; O = original H2 open. Original H2 statement, assignment, and official submission are unchanged. This work strengthens the previous direct source-height inequalities by selecting one root from each maximal odd prime-power packet, and eliminates the independent root-count hypothesis for **all** parities. No Matveev input is used. Exact positive balance and unique ordinary-prime supply, including closure under ordinary factors of p+1, are previously established H2 inputs. Ordinary means an odd prime other than 5. We use the existing a>=14 consequence of H2 only to dismiss a=1,2 at the end.

## 1. Definitions and exact source hypotheses

Write a=b*u, b=2^v2(a), u odd; k=omega(u). Write 2^a+1=5^w prod p over its distinct ordinary roots. For each root p let p+1=2^h(p) 5^t(p) d(p), where d(p) is the ordinary child product. Unique supply makes each d(p) squarefree and the d(p) pairwise coprime; no child ordinary prime can be supplied again at any root or other successor. All such child primes belong to the exact forest. Put D=prod_root d(p). We do not require D, root count, X, e or total vertices to be bounded. If h>=3 then p=7 mod8, so (2/p)=1, and the order of 2 divides the odd integer (p-1)/2, contradicting 2^a=-1 mod p. Hence h<=2. For even a the order has two-adic valuation v2(a)+1>=2, hence p=1 mod4 and h=1.

For each maximal odd prime power Q=q^j || u, put s=q^(j-1). The full packet is

    G=(2^(b*s*q)+1)/(2^(b*s)+1).

This divides 2^a+1. For b!=2 it is 5-free: b=1 gives odd exponents, and b>=4 gives 2^b=1 mod5. For b=2 use the 5-free signed half packet described below, denoted R; for b!=2 set R=G. In either case R is an integer >1 dividing G, odd and 5-free. Every prime p|R is an ordinary root with ord_p(2)=2*b*q^j: the order has two-part 2*b and odd part dividing q^j; if the odd part were smaller, p would also divide 2^(b*s)+1, duplicating the ordinary source factor. Distinct maximal prime powers therefore give distinct roots.

## 2. The signed packet and its exact 5-adic valuation (M)

For odd s let A_s^eps=2^s+eps*2^((s+1)/2)+1 (eps=+/-1). Their product is 2^(2*s)+1. The halves are odd and coprime, because their difference is a power of 2. Exactly one is divisible by 5. Denote the other by A_s. If q is odd, set chi(q)=1 for q=1,7 mod8, and -1 for q=3,5 mod8. In Z/A_s^eps Z, x=2^s satisfies x^2=-1, and y=2^((s+1)/2) satisfies x+eps*y+1=0. Substitute these relations into x^q+eps*chi(q)*y*x^((q-1)/2)+1. For q=1,5 mod8 it reduces to x+eps*y+1; for q=3,7 mod8 it reduces to -x-eps*y*x+1=0. Thus A_s^eps divides A_(sq)^(eps*chi(q)). The 5-divisible half is transported to the 5-divisible half, so A_s divides A_(sq) and R=A_(sq)/A_s is a 5-free divisor of G. It is >1: for s>=3, the smaller numerator half exceeds the larger denominator half (2^(sq-1)+1>2^(s+1)+1); for s=1, A_1=1 and sq>=3.

The nonfive signs for s=1,3,5,7 mod8 are -, +, +, -, respectively. Hence A_s=1 mod5 for s=1 mod4 and A_s=3 mod5 for s=3 mod4.

**Valuation claim.** For q!=5 put v=v5(q-1). If b in {1,2} and q=3 mod4 then R=2 or 3 mod5. In every other case, v5(R-1)=1+v.

* For b!=2 let x=2^(b*s). If b=1 and q=3 mod4 the odd exponents s and sq have different residues modulo4, so (x^q+1)/(x+1) is 2 or 3 modulo5. Otherwise b*s*(q-1) is divisible by 4. R-1=x*(x^(q-1)-1)/(x+1); the denominator is a 5-unit. LTE at 5 gives v5(2^(b*s*(q-1))-1)=v5(2^4-1)+v5(b*s*(q-1)/4)=1+v, since b and s are 5-units.
* For b=2 and q=3 mod4 the nonfive half residues interchange between 1 and 3, giving 2 or 3 modulo5. If q=1 mod4 then s=q^(j-1)=1 mod4. Write A_s=2z_s^2+2z_s+1, z_s=eps_s*2^((s-1)/2). The sign table gives z_s=-1 mod5 and the same for z_(sq). Set m=(q-1)/4. The sign ratio is (-1)^m, so z_(sq)/z_s=(-4^s)^m. Since s is odd and q!=5, LTE gives v5(4^s+1)=1, and v5(z_(sq)-z_s)=1+v5(m)=1+v. Now A_(sq)-A_s=2(z_(sq)-z_s)(z_(sq)+z_s+1), whose second factor is a 5-unit. The denominator A_s is also a 5-unit. This proves the claim in the previously problematic b=2 branch.

Select from R the root p with least t=v5(p+1), breaking ties by least p. If q=5 then 5|p-1 implies t=0. If R=2 or3 mod5, not all t(p)>0 (otherwise R=(-1)^number_of_roots mod5), hence selected t=0. Otherwise v5(R-1)=1+v. If the selected t>0, all roots are -1 modulo 5^t. Since R=1 mod5, the number of roots is even; consequently 5^t|R-1, so t<=1+v. This argument uses ordinary squarefreeness, not any bound on the number of roots.

## 3. Elementary bound by a selected direct child (M)

Write c=2^(h-1), d=d(p). Thus c<=2 for b=1, c=1 for b>=2. The exact order implies

    b*Q divides c*d*5^t-1,    ell=(c*d*5^t-1)/Q>=1.

If t=0 then Q<c*d. If t>0 and v=0 then t=1 and Q<5*c*d. If t>0,v>=1, let m=min(t,v). We have t<=m+1 and Q=1 mod5^v. Reducing the identity Q*ell=c*d*5^t-1 modulo 5^m gives ell=-1 mod5^m and ell>=5^m-1. Hence

    Q <= (c*d*5^t-1)/(5^m-1) < (25/4)*c*d,

because 5^t/(5^m-1)<=5*5^m/(5^m-1)<=25/4. Thus in every case Q<(25/2)d for b=1, and Q<(25/4)d for b>=2. In particular Q<K*d with K=13 (odd a), K=7 (even a).

Every selected d>1. If t=0,d=1, p=1 or3, incompatible with the primitive order 2*b*Q>=6. If t>0 and b=1 or2, necessarily q=1 mod4, q!=5, so Q>=13; d=1 contradicts the strict bound. If b>=4,t>0,d=1, the bound Q<25/4 forces q=3 or5; q=5 has t=0, while q=3 has t<=1 and p=1 or9. Thus every selected root supplies an ordinary child. This is essential: the number of arbitrarily large leaf roots does not enter the bound.

For b>=4 there is one extra selection in the base packet 2^b+1=2 mod5. It is 5-free and not all roots have t>0, so choose one with t=0 (least p on ties). It has exact order 2*b, h=1, and b|d-1, whence d>b. Its root is distinct from all the selected odd prime-power roots. Let D_* be the product of the selected d, including this extra base selection if b>=4; empty product 1. This is explicitly determined from the source (and its immediate successors), and D_*|D.

Multiply the inequalities Q<K*d over all maximal odd prime powers, and use b<d_base for b>=4, b<=2 otherwise:

    a <= 2*K^k*D_* <= 2*K^k*D.                       (B)

No root-count hypothesis and no bound on e or X occurs. For b>=4 the factor 2 can be removed. This is an upper bound on a conditional on child-product data, not yet a uniform bound for H2.

## 4. Absorb the exponent-prime count; sublinear child-product branch (M)

Each of the k selected nontrivial child products supplies a distinct ordinary prime ell_i, by unique supply. For eps>0 define the finite, computable constant

    C(K,eps)=prod_(ell ordinary prime, ell<K^(1/eps)) (K/ell^eps).

Indeed K^k <= (prod_i ell_i)^eps*C(K,eps) <= D_*^eps*C(K,eps). Consequently

    a <= 2*C(K,eps)*D_*^(1+eps) <= 2*C(K,eps)*D^(1+eps).       (C)

For any fixed C0>0 and 0<=theta<1, impose D_*<=C0*a^theta. Choose eps>0 with theta*(1+eps)<1 (e.g. eps=(1-theta)/(2*theta) for theta>0, eps=1 if theta=0). Then

    a <= [2*C(K,eps)*C0^(1+eps)]^[1/(1-theta*(1+eps))].         (D)

This extends the previous high-dyadic-only sublinear-product cap to all a, and replaces its analytic argument with a near-linear elementary bound. It also only needs the selected D_* rather than all direct children. In any a->infinity sequence, D_* cannot be O(a^theta) for any fixed theta<1. More precisely (C) implies liminf log D_*/log a>=1. This is a necessary condition on any divergent sequence, not proof that such a sequence exists.

## 5. Complete exclusion D_*^2<=a in H2 (M+C)

The preceding local bounds also give a genuinely all-range exclusion, with just a finite set of small d checks. Since selected d are odd, squarefree and 5-free, d>1.

* b=1: a odd, so 3 is a source root, and no root can supply 3 again. Thus d=3 impossible. Also d=11 impossible because the ordinary child 11 itself supplies 3 through 11+1. If d>=13 then Q<13*d<=d^2. Only d=7 remains. If q=5 or q=3 mod4, t=0, Q<2d<d^2. Otherwise q=1 mod4,q!=5, and a possible failure of Q<d^2 must have 49<=Q<91. The only such prime powers are 53,61,73,89. For each, h=1,2 and 0<=t<=1+v5(q-1); direct congruences Q|2^(h-1)*7*5^t-1 all fail (18 checks, including 89 as a conservative superset). Therefore d^2>Q for every selected packet. Since a>1, D_*^2>a.
* b=2: if d>=13, 2Q<(25/2)d<d^2. Otherwise d in {3,7,11}. For q=5 or q=3 mod4, t=0 and 2Q|d-1 gives d^2>2Q. For q=1 mod4,q!=5, a potential failure satisfies d^2<=2Q and Q<7d. The only pairs (d,Q) are (3,13),(3,17),(7,29),(7,37),(7,41),(11,61),(11,73); the last is a conservative superset. In every case 2Q|d*5^t-1 fails for t=0,...,1+v5(q-1) (16 checks). Thus d^2>2Q. As a>2, k>=1, so D_*^2>2^k*u>=a.
* b>=4: selected d=3 impossible since p=2*3*5^t-1=5 mod8, whereas p=1 mod2b. Hence d>=7, and d^2>Q from Q<7d. The base child product satisfies d_base>b, so D_*^2>b*u=a, also if u=1.

The H2 input a>=14 excludes the empty selections a=1,2. Thus all original H2 solutions satisfy D_*^2>a (and hence D^2>a); equivalently the branch D_*<=sqrt(a) is empty for all a. The small cases are exhaustive *after* the general estimates, not an upper search range on a. The exact finite checks are in verify.py. This is a stronger statement than just the finite cap (D) for theta=1/2,C0=1.

## 6. Verification scope and residual problem (C/P/O)

Run `bash RUN.sh` using Python 3.10+ standard library. audit.py uses trial division, direct modular quotients, and exact integer identities: 8,428 modular valuation cases; 788 integer packets; 420 signed divisibility checks; 35 source rows (from a<=42), including 32 selected prime-power rows. Synthetic divisibility checks and concrete caps are recorded in verification.json. verify.py independently uses a prime sieve, geometric polynomial evaluation, an explicit sign table, independent source factorization, and 34 exhaustive small-d congruences in Section 5. All are regressions for the general paper argument except the explicitly finite congruence checks. Source-only rows need not be H2 solutions, and source rows with collisions are flagged. No numerical testing is being extrapolated into a universal theorem. PacketChildCap.lean is an arithmetic candidate, not a formalization of the complete packet proof; no Lean kernel run or axiom audit, zero new accepted declarations. No external analytic number-theoretic estimate, no Matveev invocation, no conjectural axiom used in the paper proof.

**Still open:** H2 asks for a bound independent of D_*. We have not proved a sublinear upper bound on D_* from the coupled exact source balance, nor contradicted the supercritical branch. In particular, D_* can a priori be comparable with or much larger than a, so (B)--(D) do not establish the original H2. The official problem is not marked solved, and no official proof is submitted. Next: derive a genuinely uniform bound from both source equations on the selected child products, or exclude divergent sequences with D_*=a^(1+o(1)) or larger. Do not count the previous bounds again.