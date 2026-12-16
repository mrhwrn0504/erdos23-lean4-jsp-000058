module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order

public section

namespace Erdos23

/-- Aggregate rational mass of finite flag blocks with a common normalizing
denominator. -/
def normalizedBlockMass {t n k : ℕ}
    (A : Fin t → Fin n → Fin k → ℚ) (den : ℚ) (i : Fin n) : ℚ :=
  ∑ r, (∑ j, A r i j) / den

/-- Exact total count equal to a nonzero denominator implies normalized mass
one for every graph state. -/
theorem normalized_block_mass_eq_one
    {t n k : ℕ} (A : Fin t → Fin n → Fin k → ℚ) (den : ℚ)
    (hden : den ≠ 0)
    (htotal : ∀ i, ∑ r, ∑ j, A r i j = den) :
    ∀ i, normalizedBlockMass A den i = 1 := by
  intro i
  unfold normalizedBlockMass
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [htotal i]
  exact div_self hden

end Erdos23
