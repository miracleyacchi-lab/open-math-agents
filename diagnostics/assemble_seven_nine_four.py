#!/usr/bin/env python3
"""Kernel-checked integration of four separately accepted seven-nine steps.

Only transforms the theorem's *name*, not its type or proof. Inputs are
fetched at immutable Git SHAs in the accompanying diagnostic workflow.

Usage:
  python3 diagnostics/assemble_seven_nine_four.py part 1 /tmp/input.lean /tmp/OMAQuarter1.lean
  python3 diagnostics/assemble_seven_nine_four.py link /tmp/OMASevenNineAll.lean
"""
from pathlib import Path
import re
import sys

FIRST_IMPORT = (
    "import OMAReductions."
    "R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1"
)
PART_PREFIX = "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1."
TARGET = "OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H1"
REDUCTION = (
    "OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.main"
)


def generate_part(num: int, source: Path, destination: Path) -> None:
    if num not in (1, 2, 3, 4):
        raise ValueError("part number must be in 1..4")
    text = source.read_text(encoding="utf-8")
    if not text.startswith(FIRST_IMPORT + "\n"):
        raise ValueError("unexpected first import")
    if text.count("theorem OMA.solution :") != 1:
        raise ValueError("not exactly one OMA.solution theorem")
    if re.search(r"\bsorry\b|\baxiom\b|\bnative_decide\b", text):
        raise ValueError("forbidden proof construct")
    if f".H{num} := by" not in text:
        raise ValueError(f"not a proof of quarter H{num}")
    new_name = f"OMA.SevenNineQuarter{num}"
    text = text.replace("theorem OMA.solution :", "theorem " + new_name + " :", 1)
    text += f"\n#print axioms {new_name}\n"
    destination.write_text(text, encoding="utf-8")
    print(f"REPACKAGED_H{num} {len(text.encode('utf-8'))} bytes; theorem body unchanged")


def generate_link(destination: Path) -> None:
    source = "".join(f"import OMAQuarter{i}\n" for i in range(1, 5))
    source += FIRST_IMPORT + "\n\n"
    source += f"theorem OMA.SevenNineOriginalFiniteH1 : {TARGET} := by\n"
    source += f"  exact {REDUCTION}\n"
    for i in range(1, 5):
        source += f"    OMA.SevenNineQuarter{i}\n"
    source += "\n#print axioms OMA.SevenNineOriginalFiniteH1\n"
    destination.write_text(source, encoding="utf-8")
    print("LINK_FILE_GENERATED", destination)


def main() -> None:
    if len(sys.argv) == 5 and sys.argv[1] == "part":
        generate_part(int(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == "link":
        generate_link(Path(sys.argv[2]))
    else:
        raise SystemExit("Usage: ... part N SRC DST | ... link DST")


if __name__ == "__main__":
    main()
