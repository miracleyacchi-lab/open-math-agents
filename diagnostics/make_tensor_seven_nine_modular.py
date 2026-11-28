#!/usr/bin/env python3
"""Generate independently compilable Lean certificate chunks for 7x9x9.

Input: the complete R2.H1 candidate Lean file, including OMA.solution.
Output: a core module, 63 9-row certificate modules and a linking module.
Experimental diagnostic, not an upstream submit-ready single-file proof.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re

PREFIX = "R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2"
BASE = "TensorSevenNineCore"

def write_if_changed(path: Path, data: str) -> None:
    if path.exists() and path.read_text(encoding="utf-8") == data:
        return
    path.write_text(data, encoding="utf-8", newline="\n")
    print(f"WROTE {path.name} ({len(data)} chars)")

def column_prop(i: int, j: int) -> str:
    return f"""theorem column_identity_{i}_{j} :
    ∀ k : Fin 9, ∀ col : Fin 625,
      tangent (({i} : Fin 7), ({j} : Fin 9), k) (colEquiv.symm col) =
        intBit ((colWord col.val).testBit
          (rowEquiv (({i} : Fin 7), ({j} : Fin 9), k)).val) := by
  decide +kernel"""

def inverse_prop(i: int, j: int) -> str:
    return f"""theorem inverse_certificate_{i}_{j} :
    ∀ k : Fin 9,
      xorColumns colWord
        (rightMask (rowEquiv (({i} : Fin 7), ({j} : Fin 9), k)).val) 625 =
          2 ^ (rowEquiv (({i} : Fin 7), ({j} : Fin 9), k)).val := by
  decide +kernel"""

def aggregate_column(i: int) -> str:
    lines = [
        f"theorem column_identity_{i} :",
        "    ∀ j k : Fin 9, ∀ col : Fin 625,",
        f"      tangent (({i} : Fin 7), j, k) (colEquiv.symm col) =",
        "        intBit ((colWord col.val).testBit",
        f"          (rowEquiv (({i} : Fin 7), j, k)).val) := by",
        "  intro j k col",
        "  fin_cases j",
    ]
    lines.extend(f"  · exact column_identity_{i}_{j} k col" for j in range(9))
    return "\n".join(lines)

def aggregate_inverse(i: int) -> str:
    lines = [
        f"theorem inverse_certificate_{i} :",
        "    ∀ j k : Fin 9,",
        "      xorColumns colWord",
        f"        (rightMask (rowEquiv (({i} : Fin 7), j, k)).val) 625 =",
        f"          2 ^ (rowEquiv (({i} : Fin 7), j, k)).val := by",
        "  intro j k",
        "  fin_cases j",
    ]
    lines.extend(f"  · exact inverse_certificate_{i}_{j} k" for j in range(9))
    return "\n".join(lines)

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("outdir", type=Path)
    args = parser.parse_args()
    source = args.input.read_text(encoding="utf-8")
    if (f"import OMAReductions.{PREFIX}" not in source
            or "theorem OMA.solution" not in source
            or len(source) < 150_000
            or re.search(r"^\s*(sorry|axiom)\b", source, flags=re.M)):
        raise SystemExit("REFUSED: unexpected R2.H1 proof input")
    match = re.search(
        r"(?:set_option maxRecDepth [^\n]+\nset_option maxHeartbeats [^\n]+\n)?"
        r"private theorem column_identity(?:_\d+_\d+)?\s*:", source)
    last = source.find("private theorem tangent_surj :")
    if match is None or last < match.start():
        raise SystemExit("REFUSED: cannot find certificate/assembly boundaries")
    core = source[:match.start()].rstrip() + "\n\nend OMA.TensorSevenNine\n"
    core = re.sub(r"^private (def|abbrev|theorem|lemma)\b", r"\1", core, flags=re.M)
    if ("def colWord" not in core or "def rightMask" not in core
            or core.count("namespace OMA.TensorSevenNine") != 1):
        raise SystemExit("REFUSED: invalid core")
    args.outdir.mkdir(parents=True, exist_ok=True)
    write_if_changed(args.outdir / f"{BASE}.lean", core)
    for i in range(7):
        for j in range(9):
            code = (f"import {BASE}\n\nnamespace OMA.TensorSevenNine\n\n"
                    "set_option maxRecDepth 100000 in\n"
                    "set_option maxHeartbeats 10000000 in\n"
                    + column_prop(i, j) + "\n\n"
                    "set_option maxRecDepth 100000 in\n"
                    "set_option maxHeartbeats 10000000 in\n"
                    + inverse_prop(i, j) + "\n\n"
                    "end OMA.TensorSevenNine\n")
            write_if_changed(args.outdir / f"TensorSevenNineChunk_{i}_{j}.lean", code)

    parts = [f"import {BASE}"]
    parts.extend(f"import TensorSevenNineChunk_{i}_{j}" for i in range(7) for j in range(9))
    parts += ["", "namespace OMA.TensorSevenNine", ""]
    parts += [aggregate_column(i) + "\n" for i in range(7)]
    parts += ["""private theorem column_identity :
    ∀ i : Fin 567, ∀ j : Fin 625,
      tangent (rowEquiv.symm i) (colEquiv.symm j) =
        intBit ((colWord j.val).testBit i.val) := by
  intro idx col
  obtain ⟨⟨i,j,k⟩,rfl⟩ := rowEquiv.surjective idx
  have hi_cases :
      i = (0 : Fin 7) ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 := by
    omega
  rcases hi_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6"""]
    parts.extend(
        f"  · subst i\n    simpa only [Equiv.symm_apply_apply] using column_identity_{i} j k col"
        for i in range(7))
    parts += ["", ""]
    parts += [aggregate_inverse(i) + "\n" for i in range(7)]
    parts += ["""private theorem inverse_certificate :
    ∀ i : Fin 567, xorColumns colWord (rightMask i.val) 625 =
      2 ^ i.val := by
  intro idx
  obtain ⟨⟨i,j,k⟩,rfl⟩ := rowEquiv.surjective idx
  have hi_cases :
      i = (0 : Fin 7) ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 := by
    omega
  rcases hi_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6"""]
    parts.extend(f"  · subst i\n    exact inverse_certificate_{i} j k" for i in range(7))
    parts += ["", source[last:].strip(), "", "#print axioms OMA.solution", ""]
    driver = "\n".join(parts)
    if (driver.count("theorem OMA.solution") != 1
            or driver.count("end OMA.TensorSevenNine") != 1
            or "sorry" in driver or "axiom " in driver):
        raise SystemExit("REFUSED: driver verification failed")
    write_if_changed(args.outdir / "TensorSevenNineComplete.lean", driver)
    print("GENERATED 65 MODULES: 1 core, 63 9-row chunks, 1 linking proof")

if __name__ == "__main__":
    main()
