module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

public section

namespace Erdos23

/-- The inductive edge-neighborhood upper bound for the normalized four-cycle
density reported in the newly audited mid-density route. -/
noncomputable def inductiveC4Bound (d : ℝ) : ℝ :=
  3 * d * (d ^ 2 - (4 : ℝ) / 25 * d * (1 - d))

/-- The earlier EFPS edge-cut upper bound for the same normalized statistic. -/
noncomputable def efpsC4Bound (d : ℝ) : ℝ :=
  6 * d * (d / 4 - (1 : ℝ) / 25)

/-- Exact comparison used in the mid-density structural paper. The polynomial
difference factors as `(3d/50) * (161/232 - 58(d-33/116)^2)`; on the stated
rational interval, the squared term is bounded by `(9/250)^2`, proving the
strict improvement without a floating-point grid scan. -/
theorem inductiveC4Bound_strictly_below_efps
    {d : ℝ}
    (hdlo : (2486 : ℝ) / 10000 ≤ d)
    (hdhi : d ≤ (3197 : ℝ) / 10000) :
    inductiveC4Bound d < efpsC4Bound d := by
  have hcenterlo : -(9 : ℝ) / 250 ≤ d - (33 : ℝ) / 116 := by
    linarith
  have hcenterhi : d - (33 : ℝ) / 116 ≤ (9 : ℝ) / 250 := by
    linarith
  have hsq : (d - (33 : ℝ) / 116) ^ 2 ≤ ((9 : ℝ) / 250) ^ 2 := by
    nlinarith [sq_nonneg (d - (33 : ℝ) / 116 - (9 : ℝ) / 250),
      sq_nonneg (d - (33 : ℝ) / 116 + (9 : ℝ) / 250)]
  have hquad :
      0 < (161 : ℝ) / 232 - 58 * (d - (33 : ℝ) / 116) ^ 2 := by
    nlinarith [hsq]
  have hdpos : 0 < d := by linarith
  have hfactor :
      efpsC4Bound d - inductiveC4Bound d =
        (3 * d / 50) * ((161 : ℝ) / 232 -
          58 * (d - (33 : ℝ) / 116) ^ 2) := by
    unfold efpsC4Bound inductiveC4Bound
    ring
  have hpositive :
      0 < (3 * d / 50) * ((161 : ℝ) / 232 -
        58 * (d - (33 : ℝ) / 116) ^ 2) :=
    mul_pos (by positivity) hquad
  rw [← hfactor] at hpositive
  linarith

end Erdos23
