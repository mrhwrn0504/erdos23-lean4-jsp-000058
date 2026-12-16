module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order

public section

namespace Erdos23

/-- The lift of a distribution on larger states through a weighted deletion
matrix.  The first index is the smaller state and the second is the source
state. -/
def deletionLift {m n : ℕ} (D : Fin m → Fin n → ℚ) (q : Fin n → ℚ)
    (i : Fin m) : ℚ :=
  ∑ j, D i j * q j

/-- If every source-state column of a deletion matrix has total weight one,
then lifting a distribution preserves its total mass. -/
theorem deletion_lift_preserves_total_mass
    {m n : ℕ} (D : Fin m → Fin n → ℚ) (q : Fin n → ℚ)
    (hcolumn : ∀ j, ∑ i, D i j = 1) :
    ∑ i, deletionLift D q i = ∑ j, q j := by
  unfold deletionLift
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  rw [hcolumn j]
  simp

end Erdos23
