#!/usr/bin/env python3
"""Independently audit the 7×9×9 GF(2) tangent/right-inverse data in Lean.

No Lean runtime, arbitrary precision external libraries, or floating point.
This *arithmetic* audit is independent of the Lean kernel checker; both are
needed before an actual formal proof may be claimed.
"""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
P = HERE / "TensorSevenNineMinimalSupport.lean"


def extract(source: str, name: str, count: int) -> list[int]:
    marker = re.search(
        r"private def " + re.escape(name) +
        r" : Array ℕ := #\[(.*?)\n\]",
        source, re.S,
    )
    if marker is None:
        raise ValueError(f"Missing array {name}")
    values = [int(h, 16) for h in
              re.findall(r"0x[0-9a-fA-F]+", marker.group(1))]
    if len(values) != count:
        raise ValueError(f"Expected {count} values for {name}, got {len(values)}")
    return values


def main() -> None:
    text = (Path(sys.argv[1]) if len(sys.argv) > 1 else P).read_text(encoding="utf-8")
    xs = extract(text, "xWords", 25)
    ys = extract(text, "yWords", 25)
    zs = extract(text, "zWords", 25)
    cols = extract(text, "colWords", 625)
    right = extract(text, "rightMasks", 567)

    # Reconstruct every bit of the actual integer tangent matrix
    # directly from the finite factor arrays, independently of colWords.
    for column, word in enumerate(cols):
        t, coordinate = divmod(column, 25)
        expected = 0
        for i in range(7):
            for j in range(9):
                for k in range(9):
                    if coordinate < 7:
                        active = (i == coordinate and
                                  (ys[t] >> j) & 1 and (zs[t] >> k) & 1)
                    elif coordinate < 16:
                        active = (j == coordinate - 7 and
                                  (xs[t] >> i) & 1 and (zs[t] >> k) & 1)
                    else:
                        active = (k == coordinate - 16 and
                                  (xs[t] >> i) & 1 and (ys[t] >> j) & 1)
                    if active:
                        expected |= 1 << (81*i + 9*j + k)
        if word != expected:
            sys.exit(f"ERROR: column {column} differs from tangent factor matrix")

    # Each mask is the GF(2) vector of 625 right-inverse coefficients.
    total = 0
    for row, mask in enumerate(right):
        acc = 0
        for j, col in enumerate(cols):
            if (mask >> j) & 1:
                acc ^= col
        if acc != (1 << row):
            sys.exit(f"ERROR: AB != I_567 at column {row}")
        total += mask.bit_count()

    print("TENSOR_7_9_SPARSE_GF2_CERTIFICATE_VERIFIED")
    print("matrix: 567 x 625, right inverse: 625 x 567")
    print("tangent columns: 625/625 reconstructed exactly from integer factors")
    print("right inverse: 567/567 XOR identities verified")
    print(f"total_nonzero_inverse_entries: {total}")


if __name__ == "__main__":
    main()
