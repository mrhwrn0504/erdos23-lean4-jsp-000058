module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Probability that two independent binary cut labels agree, when their
probabilities of label `1` are `p` and `q`. -/
def sameSideProbability (p q : ℚ) : ℚ := p*q + (1-p)*(1-q)

/-- Probability that the same two independent labels disagree. -/
def differentSideProbability (p q : ℚ) : ℚ := p*(1-q) + (1-p)*q

theorem binary_cut_probabilities_sum (p q : ℚ) :
    sameSideProbability p q + differentSideProbability p q = 1 := by
  unfold sameSideProbability differentSideProbability
  ring

/-- The same-side expression used by `umat` is a valid probability whenever
both input coordinates lie in `[0,1]`. -/
theorem same_side_probability_range
    (p q : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ sameSideProbability p q ∧ sameSideProbability p q ≤ 1 := by
  have hsame : 0 ≤ sameSideProbability p q := by
    unfold sameSideProbability
    exact add_nonneg (mul_nonneg hp0 hq0)
      (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1))
  have hdiff : 0 ≤ differentSideProbability p q := by
    unfold differentSideProbability
    exact add_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hq1))
      (mul_nonneg (sub_nonneg.mpr hp1) hq0)
  have hsum := binary_cut_probabilities_sum p q
  constructor
  · exact hsame
  · linarith

end Erdos23
