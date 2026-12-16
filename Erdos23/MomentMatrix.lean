module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- A nonnegative weighted average of copositive quadratic evaluations is
nonnegative. Equivalently, the moment matrix formed from nonnegative rank-one
matrices pairs nonnegatively with any quadratic form nonnegative on the
support vectors. -/
theorem weighted_copositive_moment_nonneg
    {Ω V : Type*} [Fintype Ω] [Fintype V]
    (q : Ω → ℚ) (x : Ω → V → ℚ) (H : V → V → ℚ)
    (hq : ∀ ω, 0 ≤ q ω)
    (hcopositive : ∀ ω, 0 ≤ ∑ i, ∑ j, x ω i * H i j * x ω j) :
    0 ≤ ∑ i, ∑ j, H i j * (∑ ω, q ω * x ω i * x ω j) := by
  have hexpand :
      (∑ i, ∑ j, H i j * (∑ ω, q ω * x ω i * x ω j)) =
        ∑ ω, q ω * (∑ i, ∑ j, x ω i * H i j * x ω j) := by
    calc
      (∑ i, ∑ j, H i j * (∑ ω, q ω * x ω i * x ω j)) =
          ∑ i, ∑ ω, ∑ j, H i j * (q ω * x ω i * x ω j) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ ω, ∑ i, ∑ j, H i j * (q ω * x ω i * x ω j) := Finset.sum_comm
      _ = ∑ ω, q ω * (∑ i, ∑ j, x ω i * H i j * x ω j) := by
        apply Finset.sum_congr rfl
        intro ω hω
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
  rw [hexpand]
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (hq ω) (hcopositive ω)

end Erdos23
