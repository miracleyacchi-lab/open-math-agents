# Independent mathematical audit of the finite endpoint theorem

Date: 2026-12-01T00:53:09.197751+00:00

Reviewed file: `../task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md`

SHA256: `d7dcf39500c0faa786765bfdd2dd14a74428d7ae4b28d56856d6aaf00140dac1`

## Verdict

Accepted as a paper proof. No Lean or official-checker acceptance is claimed.

The primary review concerns Section 3. For fixed prime b and positive integers C,D,E, a finite prime chain satisfying D*p_n-C*A_n=E has integer prefix remainders z_i=D*p_i-C*A_i. The backwards recurrence gives exactly

    z_i=E/(m_(i+1)...m_n)+D*sum_(k=i+1)^n 1/(m_(i+1)...m_k).

Hence 1<=z_i<=D+E and each multiplier is <=2D+E. The finite branching search tree with these remainder bounds contains every required endpoint chain, including a possible length-zero endpoint. If it were infinite, Konig's lemma would give an infinite prime ray with bounded z_i, forcing p_i/A_i -> C/D. The new unrestricted prime-ray theorem rules this out. Therefore the tree is finite, and exhaustive enumeration of all its endpoint nodes terminates. The enumeration must retain children after finding an endpoint; the paper describes precisely the full tree, so it imposes no premature stopping rule.

The uniform finite-data corollary is correct: positive z_0=Db-C forces 0<C<Db, so bounded b,D,E leave only finitely many C. No bound on actual H2 endpoint data is smuggled into the application.

## Other checked identities and scope

Section 1's positive product remainder satisfies Z<=D*sum_i product_(j!=i)p_j, and advancing one ray gives Z'=mZ-D*product_(j!=k)p_j. Both follow by direct expansion. This bound is not a finite state bound for multiple growing rays.

Section 2's binary construction gives strictly increasing odd integer rays and Euler products 4/sqrt(6) and 8/(16/sqrt(6)), whose product is 2. Unique odd-part predecessors prevent the two chosen integer rays from meeting. The document correctly states that these are not actual prime forests; the reserved label 5 and composite labels are not hidden. The example is not used as an H2 counterexample or to redefine actual K.

The theorem supplies a terminating algorithm, not the previously formalized explicit A(L0,K0) recurrence. Bounded L does not yet imply bounded endpoint b,D,E, so the original H2 and general bounded-L-to-bounded-K implication remain open.
