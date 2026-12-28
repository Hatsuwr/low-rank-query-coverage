module

public import P12X.Four
public import P12X.Estimate

@[expose] public section

namespace P12X.Four
/-- Four-vertex bound in the real normalization of the coverage formula. -/
theorem four_loss (G : Graph) :
    1 - (j G : ℝ)/3 + (P G : ℝ)/6 + (R G : ℝ)/6 ≤
    8/7 * (1 - 1 / (2:ℝ)^(components G - 1)) := by
  have h : (2:ℝ)^(components G - 1) *
      (42 - 14*(j G : ℝ) + 7*(P G : ℝ) + 7*(R G : ℝ)) ≤
      48*((2:ℝ)^(components G - 1)-1) := by
    exact_mod_cast four_integer G
  field_simp
  linarith only [h]

#print axioms four_loss
end P12X.Four
