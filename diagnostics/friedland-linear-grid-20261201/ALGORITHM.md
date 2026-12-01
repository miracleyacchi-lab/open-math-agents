# Polynomial-time construction of full tangent witnesses for the a=4 square family

2026-12-01. **M: mathematical algorithm and complexity proof. C: finite-field regressions. Not a Lean-checked theorem or a proof of a>=8.**

## Effective exact-rational algorithm

The proof in A4_CONSTRUCTIVE.md is already a deterministic algorithm in the numerical dimension m:

1. Initialize with the explicit 4×3×3, 5-point integer seed (full tangent rank and two projected rank-two annihilators).
2. At width m, calculate both 2×m rational annihilators alpha_Y and alpha_Z. Pick standard basis y0,z0 with independent functionals alpha_Y(-,y0),alpha_Z(-,z0). Such a pair exists and can be found by testing at most m² pairs.
3. Extend W,Z by a unit vector and adjoin points
      (k1+h*u, e, f), (k2+h*v, e+y0, f+z0).
   At h=0 the enlarged tangent matrix is full rank, using the two independent annihilator functionals.
4. Try the positive integers h=1,...,4(m+1)+1 and select the first with full rational tangent rank. A particular maximal minor is a nonzero integer polynomial F(h) of degree at most 4(m+1) because h occurs in only 4(m+1) new derivative-Y/Z columns. Such a choice always exists.
5. For every h≠0, the new projected matrices have full rank and their annihilators restrict to nonzero multiples of the previous rank-two annihilators; hence the invariant persists.

The coordinates at width m lie in [0,4m+1]. The algorithm performs O(M²) full-rank tests through final width M, each on a matrix of O(M²) rows and columns with polynomially bounded integer entries. Exact rational Gaussian elimination via fraction-free determinant methods has polynomial bit complexity in M: any intermediate determinant has at most O(M² log M) bits by the Hadamard bound. Thus this is a **deterministic polynomial-time algorithm in the numerical dimension M**, though not polynomial in log M.

## Optional finite-field implementation for any final width M

Fix the finite integer product C of (i) one nonzero maximal base tangent minor, (ii) nonzero projected minors, and (iii) nonzero rank-two cofactor minors at the explicit m=3 seed. All are nonzero integers because they are nonzero modulo 101. Choose any prime p>max(4M+1, |C|). This ensures the seed's full tangent and both normal-rank conditions survive reduction modulo p.

Perform the same recursion entirely over F_p. At each step m<M, the maximal minor F(h) at h=0 is nonzero modulo p and deg F<=4(m+1)<p. One of the positive distinct residues h=1,...,4(m+1)+1 is therefore a nonroot. Testing exact modular ranks finds it. The resulting coordinates are ordinary small integers <=4M+1, and a nonzero modular minor certifies complex full rank.

The constant C does **not** depend on M. Bertrand's postulate gives a prime p=O(M+|C|), so the finite-field matrix dimensions, modulus bit-length and number of tests are polynomial in numerical M. This alternate implementation avoids growth of rational intermediate numbers. The local archive currently contains an F_101 regression for M<=9 (not the arbitrary-prime implementation).

## Scope

This yields an **effective, exact** construction for an already-known nondefective subfamily a=4. It is not a proof of the unresolved a>=8 cases. The stronger all-format conditional coordinate lemma in THEOREM_GENERAL.md is independent of this algorithm. The all-M correctness theorem is paper mathematics, not yet checked by Lean.
