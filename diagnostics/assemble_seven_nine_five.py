#!/usr/bin/env python3
"""Repackage five immutable, separately proved Lean obligations and link them.

Source proof bodies are unchanged; only the helper namespace and final theorem name
OMA.solution is renamed so all five proof modules can be imported.
No theorem statement is weakened and no untrusted axiom is introduced.
"""
from pathlib import Path
import re
import sys

ROOT = "OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1"
CHILD = ROOT + "_H1_R1"
FIRST_IMPORT = "import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1"
CHILD_IMPORT = FIRST_IMPORT + "_H1_R1"
TARGET = "OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H1"
PARTS = ("1a", "1b", "2", "3", "4")
EXPECTED_TARGETS = {
    "1a": CHILD + ".H1",
    "1b": CHILD + ".H2",
    "2": ROOT + ".H2",
    "3": ROOT + ".H3",
    "4": ROOT + ".H4",
}


def repack(label: str, source: Path, destination: Path) -> None:
    if label not in PARTS:
        raise ValueError("invalid part: " + label)
    s = source.read_text(encoding="utf-8")
    import_line = CHILD_IMPORT if label.startswith("1") else FIRST_IMPORT
    if not s.startswith(import_line + "\n"):
        raise ValueError("unexpected import: " + label)
    if s.count("theorem OMA.solution :") != 1:
        raise ValueError("not exactly one OMA.solution")
    if re.search(r"\bsorry\b|\baxiom\b|\bnative_decide\b", s):
        raise ValueError("forbidden proof construct")
    if EXPECTED_TARGETS[label] + " := by" not in s:
        raise ValueError("theorem target does not match split: " + label)
    # All five original proof modules define public helpers under the same
    # namespace. Give each helper namespace a unique module-local name;
    # this is alpha-renaming, not a change to proof statements or tactics.
    old_ns = "OMA.SevenNineBoolBridge"
    new_ns = "OMA.SevenNineBoolBridge_" + label
    if "namespace " + old_ns not in s:
        raise ValueError("expected helper namespace missing")
    s = s.replace(old_ns, new_ns)
    name = "OMA.SevenNineQuarter" + label
    s = s.replace("theorem OMA.solution :", "theorem " + name + " :", 1)
    s += "\n#print axioms " + name + "\n"
    destination.write_text(s, encoding="utf-8")
    print("RENAMED_ONLY", label, len(s.encode("utf-8")))


def link(destination: Path) -> None:
    imports = "".join("import OMAQuarter" + label + "\n" for label in PARTS)
    proof = (
        imports + CHILD_IMPORT + "\n\n"
        + "theorem OMA.SevenNineOriginalFiniteH1 : " + TARGET + " := by\n"
        + "  exact " + ROOT + ".main\n"
        + "    (" + CHILD + ".main\n"
        + "      OMA.SevenNineQuarter1a\n"
        + "      OMA.SevenNineQuarter1b)\n"
        + "    OMA.SevenNineQuarter2\n"
        + "    OMA.SevenNineQuarter3\n"
        + "    OMA.SevenNineQuarter4\n"
        + "\n#print axioms OMA.SevenNineOriginalFiniteH1\n"
    )
    destination.write_text(proof, encoding="utf-8")
    print("LINKER_GENERATED", destination)


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "part":
        repack(sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == "link":
        link(Path(sys.argv[2]))
    else:
        raise SystemExit("Usage: part LABEL SRC DST | link DST")
