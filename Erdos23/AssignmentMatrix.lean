module

public import Erdos23.CutProbability
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Exact rational form of the `umat` entry used by `fa/solve_fa.py`. -/
def assignmentSameSide (pi : Fin n → ℚ) (i j : Fin n) : ℚ :=
  pi i * pi j + (1 - pi i) * (1 - pi j)

/-- Product probability of a pair of independent binary labels. -/
def independentBinaryPairWeight (p q : ℚ) (x : Bool × Bool) : ℚ :=
  (if x.1 then p else 1 - p) * (if x.2 then q else 1 - q)

/-- Each outcome weight is nonnegative for valid Bernoulli parameters. -/
theorem independent_binary_pair_weight_nonneg (p q : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Bool × Bool) :
    0 ≤ independentBinaryPairWeight p q x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b
  · simp [independentBinaryPairWeight]
    exact mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)
  · simp [independentBinaryPairWeight]
    exact mul_nonneg (sub_nonneg.mpr hp1) hq0
  · simp [independentBinaryPairWeight]
    exact mul_nonneg hp0 (sub_nonneg.mpr hq1)
  · simp [independentBinaryPairWeight]
    exact mul_nonneg hp0 hq0

/-- The four outcomes in the independent pair model have total mass one. -/
theorem independent_binary_pair_weights_sum (p q : ℚ) :
    independentBinaryPairWeight p q (true, true) +
      independentBinaryPairWeight p q (true, false) +
      independentBinaryPairWeight p q (false, true) +
      independentBinaryPairWeight p q (false, false) = 1 := by
  simp [independentBinaryPairWeight]
  ring

/-- The expected same-side indicator under independent Bernoulli labels is
exactly the `umat` entry. -/
theorem independent_binary_pair_same_side_expectation (p q : ℚ) :
    independentBinaryPairWeight p q (true, true) * 1 +
      independentBinaryPairWeight p q (true, false) * 0 +
      independentBinaryPairWeight p q (false, true) * 0 +
      independentBinaryPairWeight p q (false, false) * 1 =
      p * q + (1 - p) * (1 - q) := by
  simp [independentBinaryPairWeight]

/-- Every entry of the assignment matrix is a valid same-side probability
when the fractional labels are in `[0,1]`. -/
theorem assignment_same_side_entry_range
    {n : ℕ} (pi : Fin n → ℚ) (i j : Fin n)
    (hpi0 : ∀ k, 0 ≤ pi k) (hpi1 : ∀ k, pi k ≤ 1) :
    0 ≤ assignmentSameSide pi i j ∧ assignmentSameSide pi i j ≤ 1 := by
  have hs : 0 ≤ assignmentSameSide pi i j := by
    unfold assignmentSameSide
    exact add_nonneg (mul_nonneg (hpi0 i) (hpi0 j))
      (mul_nonneg (sub_nonneg.mpr (hpi1 i)) (sub_nonneg.mpr (hpi1 j)))
  have hd : 0 ≤ pi i * (1 - pi j) + (1 - pi i) * pi j := by
    exact add_nonneg (mul_nonneg (hpi0 i) (sub_nonneg.mpr (hpi1 j)))
      (mul_nonneg (sub_nonneg.mpr (hpi1 i)) (hpi0 j))
  have hsum : assignmentSameSide pi i j +
      (pi i * (1 - pi j) + (1 - pi i) * pi j) = 1 := by
    unfold assignmentSameSide
    ring
  constructor
  · exact hs
  · linarith

/-- At a deterministic binary assignment, `umat` is exactly the indicator
that the two vertices receive the same side. -/
theorem assignment_same_side_deterministic
    {n : ℕ} (pi : Fin n → ℚ) (i j : Fin n)
    (hpi : ∀ k, pi k = 0 ∨ pi k = 1) :
    assignmentSameSide pi i j = if pi i = pi j then 1 else 0 := by
  rcases hpi i with hi | hi
  · rcases hpi j with hj | hj
    · simp [assignmentSameSide, hi, hj]
    · simp [assignmentSameSide, hi, hj]
  · rcases hpi j with hj | hj
    · simp [assignmentSameSide, hi, hj]
    · simp [assignmentSameSide, hi, hj]

end Erdos23
