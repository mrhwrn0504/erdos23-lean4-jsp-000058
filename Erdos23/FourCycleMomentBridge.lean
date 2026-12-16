import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos23

private def fourCycleNumerator (b t r : ℝ) : ℝ :=
  (2 * b * (b + 4) + 4) * t +
    (2 * b * (b + 4) - b) * r - 2 * b * (t + r + 1) ^ 2

private theorem fourCycle_numerator_nonneg
    (b t r : ℕ) (hb : 1 ≤ b) (ht : t ≤ b) (hr : r ≤ 2)
    (hd : 4 ≤ t + r) :
    0 ≤ fourCycleNumerator (b : ℝ) (t : ℝ) (r : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have htR : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast ht
  have hrR : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  have hdR : (4 : ℝ) ≤ (t : ℝ) + (r : ℝ) := by
    exact_mod_cast hd
  have hrCases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hrCases with hr0 | hr1 | hr2
  · subst r
    have htLo : 4 ≤ t := by omega
    have hbLo : 4 ≤ b := by omega
    let B : ℝ := b
    let T : ℝ := t
    let F (z : ℝ) := fourCycleNumerator B z 0
    have hFlo : 0 ≤ F 4 := by
      dsimp [F, fourCycleNumerator, B]
      have hprod : 0 ≤ (B - 4) * B := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hFhi : 0 ≤ F B := by
      dsimp [F, fourCycleNumerator, B]
      positivity
    have hTL : 4 ≤ T := by exact_mod_cast htLo
    have hTB : T ≤ B := by exact_mod_cast htR
    by_cases hEq : B = 4
    · have hT : T = 4 := by linarith
      simpa [F, hT] using hFlo
    · have hspan : 0 < B - 4 := by linarith
      have hid : (B - 4) * F T = (B - T) * F 4 +
          (T - 4) * F B + 2 * B * (T - 4) * (B - T) := by
        dsimp [F, fourCycleNumerator]
        ring
      have hmix : 0 ≤ (B - 4) * F T := by
        rw [hid]
        have h1 : 0 ≤ (B - T) * F 4 :=
          mul_nonneg (by linarith) hFlo
        have h2 : 0 ≤ (T - 4) * F B :=
          mul_nonneg (by linarith) hFhi
        have h3 : 0 ≤ 2 * B * (T - 4) * (B - T) := by positivity
        linarith
      by_contra! hneg
      have : (B - 4) * F T < 0 := mul_neg_of_pos_of_neg hspan hneg
      exact (not_lt_of_ge hmix) this
  · subst r
    have htLo : 3 ≤ t := by omega
    have hbLo : 3 ≤ b := by omega
    let B : ℝ := b
    let T : ℝ := t
    let F (z : ℝ) := fourCycleNumerator B z 1
    have hFlo : 0 ≤ F 3 := by
      dsimp [F, fourCycleNumerator, B]
      have hprod : 0 ≤ (B - 3) * B := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hFhi : 0 ≤ F B := by
      dsimp [F, fourCycleNumerator, B]
      positivity
    have hTL : 3 ≤ T := by exact_mod_cast htLo
    have hTB : T ≤ B := by exact_mod_cast htR
    by_cases hEq : B = 3
    · have hT : T = 3 := by linarith
      simpa [F, hT] using hFlo
    · have hspan : 0 < B - 3 := by linarith
      have hid : (B - 3) * F T = (B - T) * F 3 +
          (T - 3) * F B + 2 * B * (T - 3) * (B - T) := by
        dsimp [F, fourCycleNumerator]
        ring
      have hmix : 0 ≤ (B - 3) * F T := by
        rw [hid]
        have h1 : 0 ≤ (B - T) * F 3 :=
          mul_nonneg (by linarith) hFlo
        have h2 : 0 ≤ (T - 3) * F B :=
          mul_nonneg (by linarith) hFhi
        have h3 : 0 ≤ 2 * B * (T - 3) * (B - T) := by positivity
        linarith
      by_contra! hneg
      have : (B - 3) * F T < 0 := mul_neg_of_pos_of_neg hspan hneg
      exact (not_lt_of_ge hmix) this
  · subst r
    have htLo : 2 ≤ t := by omega
    have hbLo : 2 ≤ b := by omega
    let B : ℝ := b
    let T : ℝ := t
    let F (z : ℝ) := fourCycleNumerator B z 2
    have hFlo : 0 ≤ F 2 := by
      dsimp [F, fourCycleNumerator, B]
      have hprod : 0 ≤ (B - 2) * B := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hFhi : 0 ≤ F B := by
      dsimp [F, fourCycleNumerator, B]
      norm_num
    have hTL : 2 ≤ T := by exact_mod_cast htLo
    have hTB : T ≤ B := by exact_mod_cast htR
    by_cases hEq : B = 2
    · have hT : T = 2 := by linarith
      simpa [F, hT] using hFlo
    · have hspan : 0 < B - 2 := by linarith
      have hid : (B - 2) * F T = (B - T) * F 2 +
          (T - 2) * F B + 2 * B * (T - 2) * (B - T) := by
        dsimp [F, fourCycleNumerator]
        ring
      have hmix : 0 ≤ (B - 2) * F T := by
        rw [hid]
        have h1 : 0 ≤ (B - T) * F 2 :=
          mul_nonneg (by linarith) hFlo
        have h2 : 0 ≤ (T - 2) * F B :=
          mul_nonneg (by linarith) hFhi
        have h3 : 0 ≤ 2 * B * (T - 2) * (B - T) := by positivity
        linarith
      by_contra! hneg
      have : (B - 2) * F T < 0 := mul_neg_of_pos_of_neg hspan hneg
      exact (not_lt_of_ge hmix) this

/-- Pointwise arithmetic for the 4-cycle case with attached trees. The two
cut families pay for the bridge part `t` and cycle part `r`; this is the
exceptional `k=2` case not covered by the generic `k≥3` moment lemma. -/
theorem four_cycle_shifted_square_pointwise
    (b t r : ℕ) (hb : 1 ≤ b) (ht : t ≤ b) (hr : r ≤ 2)
    (hd : 4 ≤ t + r) :
    ((b : ℝ) + 4 + 2 / (b : ℝ)) * (t : ℝ) +
      ((b : ℝ) + 4 - (1 / 2 : ℝ)) * (r : ℝ) ≥
        ((t + r : ℕ) : ℝ) + 1 ^ 2 := by
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hnum := fourCycle_numerator_nonneg b t r hb ht hr hd
  have hscale :
      fourCycleNumerator (b : ℝ) (t : ℝ) (r : ℝ) =
        2 * (b : ℝ) * (((b : ℝ) + 4 + 2 / (b : ℝ)) * (t : ℝ) +
          ((b : ℝ) + 4 - (1 / 2 : ℝ)) * (r : ℝ) -
          (((t + r : ℕ) : ℝ) + 1) ^ 2) := by
    dsimp [fourCycleNumerator]
    push_cast
    field_simp
    <;> ring
  rw [hscale] at hnum
  by_contra! hneg
  have hmul : 2 * (b : ℝ) * (((b : ℝ) + 4 + 2 / (b : ℝ)) * (t : ℝ) +
      ((b : ℝ) + 4 - (1 / 2 : ℝ)) * (r : ℝ) -
      (((t + r : ℕ) : ℝ) + 1) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hneg
  linarith

/-- Weighted version of the 4-cycle arithmetic bound. Once the bridge and
cycle cut systems give moments at most `b` and `4`, respectively, the
shifted-square objective is at most `(b+4)^2`. -/
theorem four_cycle_shifted_square_bound_of_two_moments
    {ι : Type*} [Fintype ι]
    (b : ℕ) (hb : 1 ≤ b) (x : ι → ℝ) (t r : ι → ℕ)
    (hx : ∀ i, 0 ≤ x i)
    (ht : ∀ i, t i ≤ b) (hr : ∀ i, r i ≤ 2)
    (hd : ∀ i, 4 ≤ t i + r i)
    (hbridge : (∑ i, (t i : ℝ) * x i) ≤ (b : ℝ))
    (hcycle : (∑ i, (r i : ℝ) * x i) ≤ 4) :
    (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) ≤
      ((b + 4 : ℕ) : ℝ) ^ 2 := by
  classical
  let λ : ℝ := (b : ℝ) + 4 + 2 / (b : ℝ)
  let μ : ℝ := (b : ℝ) + 4 - (1 / 2 : ℝ)
  have hλ : 0 ≤ λ := by dsimp [λ]; positivity
  have hμ : 0 ≤ μ := by
    dsimp [μ]
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  calc
    _ ≤ ∑ i, (λ * (t i : ℝ) + μ * (r i : ℝ)) * x i := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := four_cycle_shifted_square_pointwise b (t i) (r i)
        hb (ht i) (hr i) (hd i)
      dsimp [λ, μ] at hp ⊢
      exact mul_le_mul_of_nonneg_right hp (hx i)
    _ = λ * (∑ i, (t i : ℝ) * x i) + μ * (∑ i, (r i : ℝ) * x i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
    _ ≤ λ * (b : ℝ) + μ * 4 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hbridge hλ)
        (mul_le_mul_of_nonneg_left hcycle hμ)
    _ = ((b + 4 : ℕ) : ℝ) ^ 2 := by
      dsimp [λ, μ]
      have hbpos : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      field_simp [hbpos]
      <;> push_cast
      <;> ring

end Erdos23
