#!/usr/bin/env python3
"""Independent exact GF(2) audit of the five nested Lean proof submissions.

Usage:
    python3 -I diagnostics/audit_seven_nine_five.py ROOT_REDUCTION CHILD_REDUCTION H1A H1B H2 H3 H4

This reads the stated integer 0/1 factors from the *submitted* parent
reduction and all 567 packed inverse masks from the five actual proposed
proofs. It reconstructs all 625 tangent columns algebraically and checks
all 567 right-inverse identities over GF(2), without importing the Lean
sources or trusting their precomputed column words.

This numeric audit does NOT replace the official Lean kernel checker.
"""
from pathlib import Path
import re
import sys


def words(source: str, name: str, count: int, kind: str) -> list[int]:
    pattern = (rf"let {re.escape(name)}\s*:\s*Array ℕ\s*:=\s*#\[(.*?)\]"
               if kind == "reduction" else
               rf"(?:private\s+)?def {re.escape(name)}\s*:\s*Array ℕ\s*:=\s*#\[(.*?)\]")
    hit = re.search(pattern, source, re.S)
    if hit is None:
        raise ValueError(f"Array not found: {kind} {name}")
    values = [int(n, 16) for n in re.findall(r"0x[0-9a-fA-F]+", hit.group(1))]
    if len(values) != count:
        raise ValueError(f"{name}: expected {count} words, observed {len(values)}")
    return values


def popcount(x: int) -> int:
    return x.bit_count()


def main() -> None:
    if len(sys.argv) != 8:
        raise SystemExit("Expected ROOT_REDUCTION CHILD_REDUCTION H1A H1B H2 H3 H4")

    red = Path(sys.argv[1]).read_text(encoding="utf-8")
    deep = Path(sys.argv[2]).read_text(encoding="utf-8")
    x = words(red, "xx", 25, "reduction")
    y = words(red, "yy", 25, "reduction")
    z = words(red, "zz", 25, "reduction")
    factors = (x, y, z)
    if tuple(words(deep, k, 25, "reduction") for k in ("xx", "yy", "zz")) != factors:
        raise ValueError("Nested 81+81 reduction uses different tensor factors")
    ones = sum(popcount(w) for arr in factors for w in arr)

    def b(word: int, index: int) -> bool:
        return bool((word >> index) & 1)

    columns = []
    for t in range(25):
        for choice in range(25):
            bits = 0
            for i in range(7):
                for j in range(9):
                    for k in range(9):
                        if choice < 7:
                            on = i == choice and b(y[t], j) and b(z[t], k)
                        elif choice < 16:
                            on = j == choice - 7 and b(x[t], i) and b(z[t], k)
                        else:
                            on = k == choice - 16 and b(x[t], i) and b(y[t], j)
                        if on:
                            bits |= 1 << (81 * i + 9 * j + k)
            columns.append(bits)

    if len(columns) != 625:
        raise AssertionError("Wrong number of tangent columns")

    all_masks = {}
    densities = {}
    spans = ((0, 81), (81, 162), (162, 324), (324, 486), (486, 567))
    labels = ("H1a", "H1b", "H2", "H3", "H4")
    for offset, path in enumerate(sys.argv[3:]):
        label = labels[offset]
        source = Path(path).read_text(encoding="utf-8")
        factors2 = (
            words(source, "xWords", 25, "proof"),
            words(source, "yWords", 25, "proof"),
            words(source, "zWords", 25, "proof"),
        )
        if factors2 != factors:
            raise ValueError(f"{label} uses different tensor factors from parent reduction")
        if "theorem OMA.solution" not in source:
            raise ValueError(f"{label}: no OMA.solution declaration")
        found = re.findall(
            r"(?m)^\s*(?:private\s+)?def\s+mask([0-9]+)\s*:\s*ℕ\s*:=\s*(0x[0-9a-fA-F]+)",
            source,
        )
        start, stop = spans[offset]
        expected = set(range(start, stop))
        actual = {int(k) for k, _ in found}
        if len(found) != len(actual):
            raise ValueError(f"{label}: duplicate mask identifiers")
        if actual != expected:
            raise ValueError(f"{label}: extra/missing rows: {sorted(actual ^ expected)[:10]}")
        direct_rows = {int(k) for k in re.findall(r"(?m)^\s*theorem\s+direct(\d+)Z\s*:", source)}
        if direct_rows != expected:
            raise ValueError(f"{label}: direct proof terms missing/extra: {sorted(direct_rows ^ expected)[:10]}")
        density = 0
        for row_text, mask_text in found:
            row = int(row_text)
            mask = int(mask_text, 16)
            if mask >> 625:
                raise ValueError(f"{label} row {row}: mask exceeds 625 columns")
            acc = 0
            for colidx in range(625):
                if mask >> colidx & 1:
                    acc ^= columns[colidx]
            if acc != 1 << row:
                raise ValueError(f"{label} row {row}: A*B != I over GF(2)")
            density += mask.bit_count()
            all_masks[row] = mask
        densities[label] = density
        print(f"GF2_AUDIT_{label}_PASSED rows={len(expected)} mask_ones={density}")

    if set(all_masks) != set(range(567)):
        raise ValueError("The complete certificate does not cover all 567 rows")
    assert sum(densities.values()) == sum(x.bit_count() for x in all_masks.values())
    print("EXACT_SEVEN_NINE_CERTIFICATE_VERIFIED")
    print(f"factor_nonzero_entries={ones}")
    print(f"tangent_shape=567x625 tangent_nonzero_entries={sum(popcount(c) for c in columns)}")
    print(f"right_inverse_shape=625x567 right_inverse_nonzero_entries={sum(densities.values())}")
    print("proof_source_coverage=567/567 all five submitted proof sources match")
    print("Lean kernel verification is a separate mandatory requirement.")


if __name__ == "__main__":
    main()
