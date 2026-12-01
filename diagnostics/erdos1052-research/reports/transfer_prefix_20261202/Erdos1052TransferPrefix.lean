import Mathlib

/- Arithmetic candidates only; not compiled in this environment. -/
namespace Erdos1052TransferPrefix

theorem next_upper_cross {p H F L : ℚ}
    (h : L * (p-H) ≤ F*p) : p*(L-F) ≤ H*L := by
  nlinarith only [h]

theorem next_lower_cross {p F T : ℚ}
    (h : F*(p+1) < T*p) : F < p*(T-F) := by
  nlinarith only [h]

#print axioms next_upper_cross
#print axioms next_lower_cross
end Erdos1052TransferPrefix
