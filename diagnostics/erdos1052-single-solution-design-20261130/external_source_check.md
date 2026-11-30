# External source check relevant to the proposed route

2026-11-30. This is a limited check of a proposed input, not a review of every result in the paper.

The primary preprint [T. Maciejewski, arXiv:2605.20475v2](https://arxiv.org/html/2605.20475v2)
keeps the binary seed explicit and discusses a remaining divisor-level obstruction. It does not claim
to prove finiteness of all unitary perfect numbers.

Its Proposition 1 proof contains an invalid divisibility step: it treats a factor of p−1 as a factor
of p^e+1 when e is odd. In fact p^e+1≡2 mod(p−1); for p=7,e=1, 6 does not divide 8, and 3 divides
6 but not 8. Its exponent-cap argument also invokes bounded-box restrictions when asserting a
universal claim. Thus this proof cannot supply the general transition to a p−1-closed prime set
that would be needed here. This identifies a gap in the displayed proof; it is not a disproof of
every separately stated result or of the proposition's conclusion.

Our forest is defined by factors of p+1, with stopping primes 2 and 5. No theorem about a
p−1-closed set is imported without an independently proved bridge. The source-complete
recurrences in `single_solution_route.md` avoid this substitution entirely.

The original problem definition was also checked against
[FormalConjectures/ErdosProblems/1052.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1052.lean).
The present target is the more specific, unchanged reduction step saved in `target_H2.txt`.
