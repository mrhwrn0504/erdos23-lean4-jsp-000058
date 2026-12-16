module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Order

public section

namespace Erdos23

/-- The row produced by pairing a state matrix with the row-major entries of
`v ⊗ v`, matching the algebraic expression `D @ outer(v,v).ravel()` in
`fa10/mccuts.py`. It does not assert that the package's intended validity
condition is statewise positive semidefiniteness. -/
def mcCutQuadratic {Ω V : Type*} [Fintype V]
    (D : Ω → V → V → ℚ) (v : V → ℚ) (ω : Ω) : ℚ :=
  ∑ i, ∑ j, D ω i j * v i * v j

/-- A sufficient statewise PSD condition makes the linear cut row
nonnegative under every nonnegative distribution on states. This is only a
generic sufficient condition; it is not the package's stated blow-up
minimal-counterexample condition. -/
theorem statewise_psd_cut_row_nonnegative
    {Ω V : Type*} [Fintype Ω] [Fintype V]
    (D : Ω → V → V → ℚ) (q : Ω → ℚ)
    (hq : ∀ ω, 0 ≤ q ω)
    (hpsd : ∀ ω v, 0 ≤ mcCutQuadratic D v ω) :
    ∀ v, 0 ≤ ∑ ω, q ω * mcCutQuadratic D v ω := by
  intro v
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (hq ω) (hpsd ω v)

end Erdos23
