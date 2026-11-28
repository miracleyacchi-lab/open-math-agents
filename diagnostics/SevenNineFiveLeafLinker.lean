import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Formal composition of the two verified reductions

This theorem is conditional on the five finite leaf proofs; it does not
assume any leaf is itself already accepted. It verifies that those exact
leaf theorem *types* imply the original 7x9x9 H1, without modifying the
tensor coefficients or losing any of the 567 basis equations.
-/

namespace OMA.SevenNineLink

private abbrev Root :=
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1
private abbrev Child :=
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-- The original bounded 7x9x9 tangent spanning proposition follows
from all five finite row-group obligations by the two accepted reductions. -/
theorem finite_case_of_five
    (h1a : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1)
    (h1b : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2)
    (h2 : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H2)
    (h3 : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H3)
    (h4 : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H4) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H1 := by
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.main
    (OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1.main
      h1a h1b)
    h2 h3 h4

#print axioms OMA.SevenNineLink.finite_case_of_five

end OMA.SevenNineLink
