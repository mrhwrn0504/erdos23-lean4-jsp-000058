module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

public section

namespace Erdos23

/-- An integer-valued bipartization number below an integer target plus a
strict error of less than one is already below the integer target. This is
the exact rounding step used in blow-up/integrality arguments. -/
theorem integral_bound_rounds_down
    (beta n : ℕ) (err : ℚ)
    (hbound : (beta : ℚ) ≤ (n : ℚ) ^ 2 + err)
    (herr : err < 1) :
    beta ≤ n ^ 2 := by
  have hlt : (beta : ℚ) < (n ^ 2 : ℕ) + 1 := by
    have hcast : (n ^ 2 : ℕ) = (n : ℚ) ^ 2 := by norm_cast
    rw [hcast]
    linarith
  have hnat : beta < n ^ 2 + 1 := by exact_mod_cast hlt
  exact Nat.lt_succ_iff.mp hnat

/-- A graphon-scale error of `25*n^2*δ/2` can be rounded away whenever it is
strictly below one. -/
theorem blowup_error_rounds_down
    (beta n : ℕ) (δ : ℚ)
    (hbound : (beta : ℚ) ≤ (n : ℚ) ^ 2 + (25 : ℚ) / 2 * (n : ℚ) ^ 2 * δ)
    (herr : (25 : ℚ) / 2 * (n : ℚ) ^ 2 * δ < 1) :
    beta ≤ n ^ 2 := by
  apply integral_bound_rounds_down beta n ((25 : ℚ) / 2 * (n : ℚ) ^ 2 * δ)
  · exact hbound
  · exact herr

end Erdos23
