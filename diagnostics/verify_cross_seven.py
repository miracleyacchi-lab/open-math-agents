#!/usr/bin/env python3
"""Independently verify the exact 7x2x2 Cross GF(3) certificate.

Reads the 28 base-three inverse rows directly from CrossSevenGF3.lean.
Does not rely on Sage, Sympy, numpy, or the Lean compiler. This verifies
finite arithmetic only; it cannot substitute for the Lean kernel checker.
"""
from pathlib import Path
import re
import sys

def cross_matrix(a: int) -> list[list[int]]:
    size = 4*a
    mat = [[0]*size for _ in range(size)]
    for t in range(a):
        for i in range(a):
            x1 = int(i == t)
            x2 = int(i in ((t+1)%a, (t-1)%a))
            for j in range(2):
                for k in range(2):
                    row = 4*i+2*j+k
                    for n in range(2):
                        mat[row][4*t+n] = x2 * int(j==n) * (1 if k==0 else t)
                        mat[row][4*t+2+n] = x1 * (1 if j==0 else t) * int(k==n)
    return mat

def bareiss_determinant(matrix: list[list[int]]) -> int:
    A = [row[:] for row in matrix]
    n = len(A)
    prev = 1
    sign = 1
    for k in range(n-1):
        if not A[k][k]:
            pivot_row = next((i for i in range(k+1,n) if A[i][k]), None)
            if pivot_row is None:
                return 0
            A[k], A[pivot_row] = A[pivot_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k+1,n):
            left = A[i][k]
            for j in range(k+1,n):
                num = A[i][j]*pivot-left*A[k][j]
                if num % prev:
                    raise ValueError("Non-exact Bareiss division")
                A[i][j] = num//prev
            A[i][k] = 0
        prev = pivot
    return sign * A[-1][-1]

def main() -> None:
    lean = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("CrossSevenGF3.lean")
    source = lean.read_text(encoding="utf-8")
    marker = re.search(
        r"private def inverseRows : Array ℕ := #\[(.*?)\]",
        source, re.DOTALL,
    )
    if marker is None:
        sys.exit("FAIL: inverseRows not found in Lean file")
    numbers = [int(x) for x in re.findall(r"\d+", marker.group(1))]
    if len(numbers) != 28:
        sys.exit(f"FAIL: expected 28 inverse rows, got {len(numbers)}")
    A = cross_matrix(7)
    B = [[(word//3**j)%3 for j in range(28)] for word in numbers]
    for i in range(28):
        for j in range(28):
            value = sum(A[i][k]*B[k][j] for k in range(28)) % 3
            if value != (i == j):
                sys.exit(f"FAIL: GF(3) identity at row={i} col={j}: {value}")
    det = bareiss_determinant(A)
    if det != -640000 or det % 3 != 2:
        sys.exit(f"FAIL: unexpected determinant {det}")
    print("CROSS_SEVEN_GF3_ARITHMETIC_VERIFIED")
    print("matrix_size=28x28 identity_entries_checked=784")
    print(f"integer_determinant={det} determinant_mod3={det%3}")
    print("Note: still requires Lean kernel acceptance of cross_seven.")

if __name__ == "__main__":
    main()
