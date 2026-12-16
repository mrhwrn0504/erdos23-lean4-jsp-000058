module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring

public section

/-!
Soundness of an exact finite weighted-row certificate.  The rows `a i` are arbitrary
finite score vectors.  If a nonnegative rational combination is uniformly
negative on every atom, then no probability distribution can make all row
expectations nonnegative.
-/

namespace Erdos23

private theorem weighted_sum_swap
    {H I : Type*} [Fintype H] [Fintype I]
    (q : H → ℚ) (w : I → ℚ) (a : I → H → ℚ) :
    (∑ i, w i * (∑ h, q h * a i h)) =
      ∑ h, q h * (∑ i, w i * a i h) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Exact finite dual certificate soundness: a probability distribution must
have negative expectation on at least one row if a nonnegative row
combination is strictly negative at every atom. -/
theorem finite_weighted_row_certificate_sound
    {H I : Type*} [Fintype H] [Fintype I]
    (q : H → ℚ) (w : I → ℚ) (a : I → H → ℚ) (δ : ℚ)
    (hq_nonneg : ∀ h, 0 ≤ q h)
    (hq_sum : ∑ h, q h = 1)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hδ : 0 < δ)
    (hcert : ∀ h, ∑ i, w i * a i h ≤ -δ) :
    ∃ i, ∑ h, q h * a i h < 0 := by
  by_contra h
  have hall : ∀ i, 0 ≤ ∑ h, q h * a i h := by
    intro i
    exact le_of_not_gt (fun hi => h ⟨i, hi⟩)
  have hweighted_nonneg :
      0 ≤ ∑ i, w i * (∑ h, q h * a i h) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw_nonneg i) (hall i)
  have hweighted_eq :
      (∑ i, w i * (∑ h, q h * a i h)) =
        ∑ h, q h * (∑ i, w i * a i h) :=
    weighted_sum_swap q w a
  have hweighted_neg :
      (∑ h, q h * (∑ i, w i * a i h)) < 0 := by
    calc
      (∑ h, q h * (∑ i, w i * a i h)) ≤ ∑ h, q h * (-δ) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hcert h) (hq_nonneg h)
      _ = -δ := by rw [← Finset.sum_mul, hq_sum, one_mul]
      _ < 0 := neg_lt_zero.mpr hδ
  rw [hweighted_eq] at hweighted_nonneg
  exact (not_lt_of_ge hweighted_nonneg) hweighted_neg

/-- Converting the package's negative score `cutMass - 2*T*rootMass < 0`
into the corresponding conditional cut ratio bound. -/
theorem negative_score_implies_ratio_bound
    (cutMass threshold rootMass : ℚ)
    (hroot : 0 < rootMass)
    (hscore : cutMass - 2 * threshold * rootMass < 0) :
    cutMass / (2 * rootMass) < threshold := by
  have hden : 0 < 2 * rootMass := mul_pos zero_lt_two hroot
  have hcut : cutMass < (2 * threshold) * rootMass :=
    sub_lt_zero.mp hscore
  apply (div_lt_iff₀ hden).2
  calc
    cutMass < (2 * threshold) * rootMass := hcut
    _ = threshold * (2 * rootMass) := by ring

end Erdos23
