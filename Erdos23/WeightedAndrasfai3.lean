module

public import Erdos23.BarrierBlowups
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Core 3-variable algebraic theorem closing the weighted 5-cut bound for the
Andrásfai graph `Γ_3`:
if `X, Y, B, t ≥ 0` satisfy `4 t ≤ X Y`, `11 t ≤ 2 X (Y + B)`,
`12 t ≤ 4 X B + Y^2`, and `t ≤ X B`, then `25 t ≤ (X + Y + B)^2`.

Proof: assume `25 t > S^2` (`S = X + Y + B`). Then `x = 5 X / S` satisfies
`2 x^2 - 10 x + 11 < 0`, while the convex quadratic
`f(Y) = Y^2 - 4 X Y + 4 X (S - X)` exceeds `(12/25) S^2` at `Y ∈ [Y_min, Y_max]`.
- At `Y_min = 4 S^2 / (25 X)`:
  `625 X^2 (f(Y_min) - 12 S^2 / 25) = -4 S^4 (x - 2)^2 (x^2 - x - 1) ≤ 0`.
- At `Y_max = S - X - S^2 / (25 X)`:
  setting `s = 2 x - 5` (with `s^2 < 3`),
  `16 * 625 X^2 (f(Y_max) - 12 S^2 / 25) = S^4 ((s^4 - 9) - 2 ((6s + 13)^2 + (s + 2)^2 + 2)) < 0`.
Contradiction by convexity of `f`! -/
theorem andrasfai3_three_var_bound
    (X Y B t : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B) (_ht : 0 ≤ t)
    (hI1 : 4 * t ≤ X * Y)
    (hI2 : 11 * t ≤ 2 * X * (Y + B))
    (hI3 : 12 * t ≤ 4 * X * B + Y ^ 2)
    (hI4 : t ≤ X * B) :
    25 * t ≤ (X + Y + B) ^ 2 := by
  by_contra hgt
  push Not at hgt
  set S : ℝ := X + Y + B
  have hS_pos : 0 < S := by
    have hS_nn : 0 ≤ S := by dsimp [S]; linarith
    by_contra hle
    have hS0 : S = 0 := by linarith
    have hX0 : X = 0 := by dsimp [S] at hS0; linarith
    rw [hX0] at hI4
    rw [hS0] at hgt
    nlinarith
  have hX_pos : 0 < X := by
    by_contra hle
    have hX0 : X = 0 := by linarith
    rw [hX0] at hI4
    have : t ≤ 0 := by linarith
    nlinarith
  set x : ℝ := 5 * X / S
  have hX_eq : X = x * S / 5 := by
    dsimp [x]
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    field_simp
  -- From `11 t ≤ 2 X (S - X)` and `25 t > S^2`, deduce `2 x^2 - 10 x + 11 < 0`.
  have hq : 2 * x ^ 2 - 10 * x + 11 < 0 := by
    have hYB : Y + B = S - X := by dsimp [S]; ring
    rw [hYB] at hI2
    have h1 : 11 * S ^ 2 < 50 * X * (S - X) := by linarith
    rw [hX_eq] at h1
    have h2 : (2 * x ^ 2 - 10 * x + 11) * S ^ 2 < 0 := by
      have hid : (2 * x ^ 2 - 10 * x + 11) * S ^ 2 =
          11 * S ^ 2 - 50 * (x * S / 5) * (S - x * S / 5) := by ring
      linarith
    nlinarith [sq_pos_of_pos hS_pos]
  -- Define endpoints `Y_lo = 4 S^2 / (25 X)` and `Y_hi = S - X - S^2 / (25 X)`.
  set Y_lo : ℝ := 4 * S ^ 2 / (25 * X)
  set Y_hi : ℝ := S - X - S ^ 2 / (25 * X)
  have hY_lo : Y_lo ≤ Y := by
    dsimp [Y_lo]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 25 * X)]
    nlinarith
  have hY_hi : Y ≤ Y_hi := by
    dsimp [Y_hi]
    have hB_lo : S ^ 2 / (25 * X) ≤ B := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 25 * X)]
      nlinarith
    have : Y = S - X - B := by dsimp [S]; ring
    linarith
  -- Convex quadratic `f(y) = y^2 - 4 X y + 4 X (S - X)` satisfies `f(Y) > 12 S^2 / 25`.
  have hfY : 12 * S ^ 2 / 25 < Y ^ 2 - 4 * X * Y + 4 * X * (S - X) := by
    have hB_eq : B = S - X - Y := by dsimp [S]; ring
    rw [hB_eq] at hI3
    linarith
  -- Left endpoint: `f(Y_lo) ≤ 12 S^2 / 25`.
  have hfLo : Y_lo ^ 2 - 4 * X * Y_lo + 4 * X * (S - X) ≤ 12 * S ^ 2 / 25 := by
    have hx_quad : 0 < x ^ 2 - x - 1 := by
      nlinarith [sq_nonneg (2 * x - 3)]
    have hnum : (Y_lo ^ 2 - 4 * X * Y_lo + 4 * X * (S - X) - 12 * S ^ 2 / 25) * (625 * X ^ 2) =
        -4 * S ^ 4 * (x - 2) ^ 2 * (x ^ 2 - x - 1) := by
      dsimp [Y_lo]
      have hXne : X ≠ 0 := ne_of_gt hX_pos
      have hSne : S ≠ 0 := ne_of_gt hS_pos
      field_simp
      rw [hX_eq]
      field_simp
      ring
    have hle0 : -4 * S ^ 4 * (x - 2) ^ 2 * (x ^ 2 - x - 1) ≤ 0 := by
      have h1 : 0 ≤ 4 * S ^ 4 * (x - 2) ^ 2 * (x ^ 2 - x - 1) := by positivity
      linarith
    have hpos : 0 < 625 * X ^ 2 := by positivity
    nlinarith
  -- Right endpoint: `f(Y_hi) ≤ 12 S^2 / 25`.
  have hfHi : Y_hi ^ 2 - 4 * X * Y_hi + 4 * X * (S - X) ≤ 12 * S ^ 2 / 25 := by
    set s : ℝ := 2 * x - 5
    have hs2 : s ^ 2 < 3 := by
      have : s ^ 2 - 3 = 2 * (2 * x ^ 2 - 10 * x + 11) := by dsimp [s]; ring
      linarith
    have hs4 : s ^ 4 < 9 := by
      have hnn : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith
    have hnum : (Y_hi ^ 2 - 4 * X * Y_hi + 4 * X * (S - X) - 12 * S ^ 2 / 25) * (16 * 625 * X ^ 2) =
        S ^ 4 * ((s ^ 4 - 9) - 2 * ((6 * s + 13) ^ 2 + (s + 2) ^ 2 + 2)) := by
      dsimp [Y_hi, s]
      have hXne : X ≠ 0 := ne_of_gt hX_pos
      have hSne : S ≠ 0 := ne_of_gt hS_pos
      field_simp
      rw [hX_eq]
      field_simp
      ring
    have hneg : S ^ 4 * ((s ^ 4 - 9) - 2 * ((6 * s + 13) ^ 2 + (s + 2) ^ 2 + 2)) < 0 := by
      have h1 : (s ^ 4 - 9) - 2 * ((6 * s + 13) ^ 2 + (s + 2) ^ 2 + 2) < 0 := by
        have a1 : 0 ≤ (6 * s + 13) ^ 2 := sq_nonneg _
        have a2 : 0 ≤ (s + 2) ^ 2 := sq_nonneg _
        linarith
      have hS4 : 0 < S ^ 4 := pow_pos hS_pos 4
      exact mul_neg_of_pos_of_neg hS4 h1
    have hpos : 0 < 16 * 625 * X ^ 2 := by positivity
    have hmul_neg : (Y_hi ^ 2 - 4 * X * Y_hi + 4 * X * (S - X) - 12 * S ^ 2 / 25) * (16 * 625 * X ^ 2) < 0 := by
      linarith
    have hlt0 : Y_hi ^ 2 - 4 * X * Y_hi + 4 * X * (S - X) - 12 * S ^ 2 / 25 < 0 := by
      by_contra hge
      push Not at hge
      have := mul_nonneg hge (le_of_lt hpos)
      linarith
    linarith
  -- Convexity contradiction: `Y_lo ≤ Y ≤ Y_hi` implies `(Y - Y_lo) * (Y - Y_hi) ≤ 0`,
  -- so a monic convex quadratic `f(Y)` is at most `max(f(Y_lo), f(Y_hi)) ≤ 12 S^2 / 25`.
  have hconv : (Y - Y_lo) * (Y - Y_hi) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  by_cases hcmp : Y_lo = Y_hi
  · have : Y = Y_lo := by linarith
    rw [this] at hfY; linarith
  · have hlen : 0 < Y_hi - Y_lo := lt_of_le_of_ne (by linarith) (by intro h; apply hcmp; linarith)
    have hlin :
        (Y_hi - Y_lo) * (Y ^ 2 - 4 * X * Y + 4 * X * (S - X)) =
          (Y_hi - Y) * (Y_lo ^ 2 - 4 * X * Y_lo + 4 * X * (S - X)) +
          (Y - Y_lo) * (Y_hi ^ 2 - 4 * X * Y_hi + 4 * X * (S - X)) +
          (Y_hi - Y_lo) * ((Y - Y_lo) * (Y - Y_hi)) := by ring
    have h1 : (Y_hi - Y) * (Y_lo ^ 2 - 4 * X * Y_lo + 4 * X * (S - X)) ≤
        (Y_hi - Y) * (12 * S ^ 2 / 25) :=
      mul_le_mul_of_nonneg_left hfLo (by linarith)
    have h2 : (Y - Y_lo) * (Y_hi ^ 2 - 4 * X * Y_hi + 4 * X * (S - X)) ≤
        (Y - Y_lo) * (12 * S ^ 2 / 25) :=
      mul_le_mul_of_nonneg_left hfHi (by linarith)
    have h3 : (Y_hi - Y_lo) * ((Y - Y_lo) * (Y - Y_hi)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlen) hconv
    have hbound : (Y_hi - Y_lo) * (Y ^ 2 - 4 * X * Y + 4 * X * (S - X)) ≤
        (Y_hi - Y_lo) * (12 * S ^ 2 / 25) := by linarith
    have hgt_mul : (Y_hi - Y_lo) * (12 * S ^ 2 / 25) <
        (Y_hi - Y_lo) * (Y ^ 2 - 4 * X * Y + 4 * X * (S - X)) :=
      mul_lt_mul_of_pos_left hfY hlen
    linarith

/-- Anti-aligned 8-variable bound for `Γ_3`:
for any `0 ≤ m_k ≤ M_k` (`k = 0..3`), the minimum of the 5 disjoint cuts
`M_0 M_1 + m_0 m_1`, `M_1 M_2 + m_1 m_2`, `M_2 M_3 + m_2 m_3`,
`M_3 m_0 + m_3 M_0`, and `∑ m_k M_k` is at most `(∑ (M_k + m_k))^2 / 25`. -/
theorem andrasfai3_antialigned_bound
    (M0 M1 M2 M3 m0 m1 m2 m3 t : ℝ)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (h0 : m0 ≤ M0) (h1 : m1 ≤ M1) (h2 : m2 ≤ M2) (h3 : m3 ≤ M3)
    (ht : 0 ≤ t)
    (hc0 : t ≤ M0 * M1 + m0 * m1)
    (hc1 : t ≤ M1 * M2 + m1 * m2)
    (hc2 : t ≤ M2 * M3 + m2 * m3)
    (hc3 : t ≤ M3 * m0 + m3 * M0)
    (hc4 : t ≤ m0 * M0 + m1 * M1 + m2 * M2 + m3 * M3) :
    25 * t ≤ (M0 + M1 + M2 + M3 + m0 + m1 + m2 + m3) ^ 2 := by
  let y1 := M1 + m1
  let y2 := M2 + m2
  let d1 := M1 - m1
  let d2 := M2 - m2
  let X := M0 + M3
  let Y := y1 + y2
  let B := m0 + m3
  have hS : M0 + M1 + M2 + M3 + m0 + m1 + m2 + m3 = X + Y + B := by
    dsimp [X, Y, B, y1, y2]; ring
  rw [hS]
  have hM0 : 0 ≤ M0 := le_trans hm0 h0
  have hM1 : 0 ≤ M1 := le_trans hm1 h1
  have hM2 : 0 ≤ M2 := le_trans hm2 h2
  have hM3 : 0 ≤ M3 := le_trans hm3 h3
  have hy1 : 0 ≤ y1 := by dsimp [y1]; linarith
  have hy2 : 0 ≤ y2 := by dsimp [y2]; linarith
  -- (I1) `4 t ≤ X * Y`
  have hI1 : 4 * t ≤ X * Y := by
    have h0' : t ≤ M0 * y1 := by dsimp [y1]; nlinarith
    have h2' : t ≤ M3 * y2 := by dsimp [y2]; nlinarith
    have hprod : 4 * t ^ 2 ≤ (M0 * y2 + M3 * y1) ^ 2 := by
      have h1 : 4 * (M0 * y1) * (M3 * y2) ≤ (M0 * y2 + M3 * y1) ^ 2 := by
        nlinarith [sq_nonneg (M0 * y2 - M3 * y1)]
      nlinarith
    have hsum_nn : 0 ≤ M0 * y2 + M3 * y1 := by positivity
    have hmid : 2 * t ≤ M0 * y2 + M3 * y1 := by nlinarith
    dsimp [X, Y]; linarith [show (M0 + M3) * (y1 + y2) = M0 * y1 + M3 * y2 + (M0 * y2 + M3 * y1) by ring]
  -- (I2) `11 t ≤ 2 X (Y + B)` via `2 t^2 ≤ (t + m3 M0)(t + M3 m0) ≤ X^2 (Y + B)^2 / 16`
  have hI2 : 11 * t ≤ 2 * X * (Y + B) := by
    set u := m3 * M0
    set v := M3 * m0
    have hu : 0 ≤ u := mul_nonneg hm3 hM0
    have hv : 0 ≤ v := mul_nonneg hM3 hm0
    have htu : t + u ≤ M0 * (y1 + m3) := by dsimp [u, y1]; nlinarith
    have htv : t + v ≤ M3 * (y2 + m0) := by dsimp [v, y2]; nlinarith
    have h2t2 : 2 * t ^ 2 ≤ (t + u) * (t + v) := by
      have huv : t ≤ u + v := by dsimp [u, v]; linarith
      nlinarith [mul_nonneg hu hv]
    have hmul : (t + u) * (t + v) ≤ (M0 * (y1 + m3)) * (M3 * (y2 + m0)) :=
      mul_le_mul htu htv (by linarith) (by positivity)
    have hM03 : 4 * (M0 * M3) ≤ X ^ 2 := by dsimp [X]; nlinarith [sq_nonneg (M0 - M3)]
    have hYB : 4 * ((y1 + m3) * (y2 + m0)) ≤ (Y + B) ^ 2 := by
      dsimp [Y, B]
      nlinarith [sq_nonneg ((y1 + m3) - (y2 + m0))]
    have h16 : 16 * ((M0 * (y1 + m3)) * (M3 * (y2 + m0))) ≤ X ^ 2 * (Y + B) ^ 2 := by
      have h1 : 0 ≤ 4 * (M0 * M3) := by positivity
      have h2 : 0 ≤ (Y + B) ^ 2 := sq_nonneg _
      have h3 := mul_le_mul hM03 hYB (by positivity) (sq_nonneg X)
      linarith [show 4 * (M0 * M3) * (4 * ((y1 + m3) * (y2 + m0))) =
        16 * ((M0 * (y1 + m3)) * (M3 * (y2 + m0))) by ring]
    have h128 : 128 * t ^ 2 ≤ 4 * X ^ 2 * (Y + B) ^ 2 := by
      have ha : 2 * t ^ 2 ≤ (M0 * (y1 + m3)) * (M3 * (y2 + m0)) := le_trans h2t2 hmul
      linarith
    have hsq : (11 * t) ^ 2 ≤ (2 * X * (Y + B)) ^ 2 := by
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      calc
        (11 * t) ^ 2 = 121 * t ^ 2 := by ring
        _ ≤ 128 * t ^ 2 := by linarith
        _ ≤ 4 * X ^ 2 * (Y + B) ^ 2 := h128
        _ = (2 * X * (Y + B)) ^ 2 := by ring
    have hnn : 0 ≤ 2 * X * (Y + B) := by dsimp [X, Y, B]; positivity
    have hdiff : (2 * X * (Y + B) - 11 * t) * (2 * X * (Y + B) + 11 * t) ≥ 0 := by
      linarith [show (2 * X * (Y + B) - 11 * t) * (2 * X * (Y + B) + 11 * t) =
        (2 * X * (Y + B)) ^ 2 - (11 * t) ^ 2 by ring]
    by_contra hlt
    push Not at hlt
    have hsum_pos : 0 < 2 * X * (Y + B) + 11 * t := by linarith
    have := mul_neg_of_neg_of_pos (show 2 * X * (Y + B) - 11 * t < 0 by linarith) hsum_pos
    linarith
  -- (I3) `12 t ≤ 4 X B + Y^2` via the exact Möbius square cancellation
  have hI3 : 12 * t ≤ 4 * X * B + Y ^ 2 := by
    have hid :
        4 * (M1 * M2 + m1 * m2) + 4 * ((M3 * m0 + m3 * M0) + (m0 * M0 + m1 * M1 + m2 * M2 + m3 * M3)) =
          4 * X * B + Y ^ 2 - (d1 - d2) ^ 2 := by
      dsimp [X, Y, B, y1, y2, d1, d2]; ring
    nlinarith [sq_nonneg (d1 - d2)]
  -- (I4) `t ≤ X * B`
  have hI4 : t ≤ X * B := by
    dsimp [X, B]
    nlinarith [mul_nonneg hM0 hm0, mul_nonneg hM3 hm3]
  exact andrasfai3_three_var_bound X Y B t (by dsimp [X]; linarith) (by dsimp [Y]; linarith)
    (by dsimp [B]; linarith) ht hI1 hI2 hI3 hI4

/-- Universal weighted 5-cut inequality for the 8-vertex Andrásfai graph `Γ_3`:
for EVERY nonnegative weight vector `w : Fin 8 → ℝ`, at least one of the 5
disjoint cuts of `Γ_3` has uncut weight at most `(∑ w_i)^2 / 25`. -/
theorem andrasfai3_weighted_five_cuts_bound
    (w : Fin 8 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ j : Fin 5,
      25 * (match j.val with
        | 0 => w 0 * w 1 + w 4 * w 5
        | 1 => w 1 * w 2 + w 5 * w 6
        | 2 => w 2 * w 3 + w 6 * w 7
        | 3 => w 3 * w 4 + w 7 * w 0
        | _ => w 0 * w 4 + w 1 * w 5 + w 2 * w 6 + w 3 * w 7) ≤
      (∑ i : Fin 8, w i) ^ 2 := by
  let c0 := w 0 * w 1 + w 4 * w 5
  let c1 := w 1 * w 2 + w 5 * w 6
  let c2 := w 2 * w 3 + w 6 * w 7
  let c3 := w 3 * w 4 + w 7 * w 0
  let c4 := w 0 * w 4 + w 1 * w 5 + w 2 * w 6 + w 3 * w 7
  let t := min (min (min c0 c1) (min c2 c3)) c4
  have ht_nn : 0 ≤ t := by
    dsimp [t, c0, c1, c2, c3, c4]
    refine le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) ?_ <;> positivity [hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6, hw 7]
  have ht0 : t ≤ c0 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _)
  have ht1 : t ≤ c1 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
  have ht2 : t ≤ c2 := le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_left _ _)
  have ht3 : t ≤ c3 := le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _)
  have ht4 : t ≤ c4 := min_le_right _ _
  -- Helper: given any cyclic shift `(a0..a7)` where the 4th cut `a3*a4 + a7*a0`
  -- is anti-aligned (`(a3 - a7)*(a0 - a4) ≥ 0`), apply `andrasfai3_antialigned_bound`.
  have hAnti : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : ℝ,
      0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a5 → 0 ≤ a6 → 0 ≤ a7 →
      (a3 - a7) * (a0 - a4) ≥ 0 →
      t ≤ a0 * a1 + a4 * a5 →
      t ≤ a1 * a2 + a5 * a6 →
      t ≤ a2 * a3 + a6 * a7 →
      t ≤ a3 * a4 + a7 * a0 →
      t ≤ a0 * a4 + a1 * a5 + a2 * a6 + a3 * a7 →
      25 * t ≤ (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) ^ 2 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hsign k0 k1 k2 k3 k4
    let M0 := max a0 a4; let m0 := min a0 a4
    let M1 := max a1 a5; let m1 := min a1 a5
    let M2 := max a2 a6; let m2 := min a2 a6
    let M3 := max a3 a7; let m3 := min a3 a7
    have hrearr : ∀ u v x y : ℝ, u * x + v * y ≤ max u v * max x y + min u v * min x y := by
      intro u v x y
      rcases le_total u v with huv | hvu <;> rcases le_total x y with hxy | hyx
      · rw [max_eq_right huv, min_eq_left huv, max_eq_right hxy, min_eq_left hxy]; linarith
      · rw [max_eq_right huv, min_eq_left huv, max_eq_left hyx, min_eq_right hyx]; nlinarith
      · rw [max_eq_left hvu, min_eq_right hvu, max_eq_right hxy, min_eq_left hxy]; nlinarith
      · rw [max_eq_left hvu, min_eq_right hvu, max_eq_left hyx, min_eq_right hyx]
    have hsum_eq : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 =
        M0 + M1 + M2 + M3 + m0 + m1 + m2 + m3 := by
      have e0 : a0 + a4 = M0 + m0 := (max_add_min a0 a4).symm
      have e1 : a1 + a5 = M1 + m1 := (max_add_min a1 a5).symm
      have e2 : a2 + a6 = M2 + m2 := (max_add_min a2 a6).symm
      have e3 : a3 + a7 = M3 + m3 := (max_add_min a3 a7).symm
      linarith
    have hprod_eq : a0 * a4 + a1 * a5 + a2 * a6 + a3 * a7 =
        m0 * M0 + m1 * M1 + m2 * M2 + m3 * M3 := by
      have p : ∀ u v : ℝ, u * v = min u v * max u v := fun u v => by
        rcases le_total u v with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, mul_comm]
      rw [p a0 a4, p a1 a5, p a2 a6, p a3 a7]
    have hanti_eq : a3 * a4 + a7 * a0 = M3 * m0 + m3 * M0 := by
      rcases le_total a3 a7 with h37 | h73 <;> rcases le_total a0 a4 with h04 | h40
      · dsimp [M3, m3, M0, m0]; rw [max_eq_right h37, min_eq_left h37, max_eq_right h04, min_eq_left h04]; ring
      · have h0 : a3 = a7 ∨ a0 = a4 := by
          by_contra h; push Not at h
          have hlt1 : a3 - a7 < 0 := sub_neg.mpr (lt_of_le_of_ne h37 h.1)
          have hgt2 : 0 < a0 - a4 := sub_pos.mpr (lt_of_le_of_ne h40 (Ne.symm h.2))
          have := mul_neg_of_neg_of_pos hlt1 hgt2
          linarith
        rcases h0 with rfl | rfl
        · dsimp [M3, m3, M0, m0]; rw [max_self, min_self, max_eq_left h40, min_eq_right h40]
        · dsimp [M3, m3, M0, m0]; rw [max_self, min_self, max_eq_right h37, min_eq_left h37]; ring
      · have h0 : a3 = a7 ∨ a0 = a4 := by
          by_contra h; push Not at h
          have hgt1 : 0 < a3 - a7 := sub_pos.mpr (lt_of_le_of_ne h73 (Ne.symm h.1))
          have hlt2 : a0 - a4 < 0 := sub_neg.mpr (lt_of_le_of_ne h04 h.2)
          have := mul_neg_of_pos_of_neg hgt1 hlt2
          linarith
        rcases h0 with rfl | rfl
        · dsimp [M3, m3, M0, m0]; rw [max_self, min_self, max_eq_right h04, min_eq_left h04]; ring
        · dsimp [M3, m3, M0, m0]; rw [max_self, min_self, max_eq_left h73, min_eq_right h73]
      · dsimp [M3, m3, M0, m0]; rw [max_eq_left h73, min_eq_right h73, max_eq_left h40, min_eq_right h40]
    rw [hsum_eq]
    exact andrasfai3_antialigned_bound M0 M1 M2 M3 m0 m1 m2 m3 t
      (le_min ha0 ha4) (le_min ha1 ha5) (le_min ha2 ha6) (le_min ha3 ha7)
      (min_le_max) (min_le_max) (min_le_max) (min_le_max) ht_nn
      (le_trans k0 (hrearr a0 a4 a1 a5))
      (le_trans k1 (hrearr a1 a5 a2 a6))
      (le_trans k2 (hrearr a2 a6 a3 a7))
      (hanti_eq ▸ k3)
      (hprod_eq ▸ k4)
  -- Möbius parity twist: at least one of the 4 cyclic positions is anti-aligned!
  have h25t : 25 * t ≤ (∑ i : Fin 8, w i) ^ 2 := by
    have hsum8 : (∑ i : Fin 8, w i) = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 := by
      simp [Fin.sum_univ_eight]
    rw [hsum8]
    by_cases h30 : (w 3 - w 7) * (w 0 - w 4) ≥ 0
    · exact hAnti (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)
        (hw 0) (hw 1) (hw 2) (hw 3) (hw 4) (hw 5) (hw 6) (hw 7)
        h30 ht0 ht1 ht2 ht3 ht4
    by_cases h01 : (w 0 - w 4) * (w 5 - w 1) ≥ 0
    · have := hAnti (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 0)
        (hw 1) (hw 2) (hw 3) (hw 4) (hw 5) (hw 6) (hw 7) (hw 0)
        (by nlinarith) ht1 ht2 ht3 (by dsimp [c0] at ht0; linarith)
        (by dsimp [c4] at ht4; linarith)
      linarith [show (w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 0) ^ 2 =
        (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) ^ 2 by ring]
    by_cases h12 : (w 1 - w 5) * (w 6 - w 2) ≥ 0
    · have := hAnti (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 0) (w 1)
        (hw 2) (hw 3) (hw 4) (hw 5) (hw 6) (hw 7) (hw 0) (hw 1)
        (by nlinarith) ht2 ht3 (by dsimp [c0] at ht0; linarith) (by dsimp [c1] at ht1; linarith)
        (by dsimp [c4] at ht4; linarith)
      linarith [show (w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 0 + w 1) ^ 2 =
        (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) ^ 2 by ring]
    · -- Since `h30, h01, h12` all failed, `(w 2 - w 6) * (w 7 - w 3) ≥ 0` MUST hold!
      have h23 : (w 6 - w 2) * (w 3 - w 7) ≥ 0 := by
        push Not at h30 h01 h12
        -- `(w3-w7)*(w0-w4) < 0`, `(w0-w4)*(w5-w1) < 0`, `(w1-w5)*(w6-w2) < 0`
        -- Multiply first by `(w1-w5)^2` etc.: signs alternate `s3 = -s0`, `s0 = s1`, `s1 = s2`, so `s2 = -s3`!
        rcases lt_or_gt_of_ne (show w 0 - w 4 ≠ 0 by intro h; rw [h] at h30; norm_num at h30) with h0 | h0
        · have h3p : 0 < w 3 - w 7 := by nlinarith
          have h1n : w 1 - w 5 < 0 := by nlinarith
          have h2n : w 2 - w 6 < 0 := by nlinarith
          nlinarith
        · have h3n : w 3 - w 7 < 0 := by nlinarith
          have h1p : 0 < w 1 - w 5 := by nlinarith
          have h2p : 0 < w 2 - w 6 := by nlinarith
          nlinarith
      have := hAnti (w 3) (w 4) (w 5) (w 6) (w 7) (w 0) (w 1) (w 2)
        (hw 3) (hw 4) (hw 5) (hw 6) (hw 7) (hw 0) (hw 1) (hw 2)
        (by nlinarith) ht3 (by dsimp [c0] at ht0; linarith) (by dsimp [c1] at ht1; linarith)
        (by dsimp [c2] at ht2; linarith) (by dsimp [c4] at ht4; linarith)
      linarith [show (w 3 + w 4 + w 5 + w 6 + w 7 + w 0 + w 1 + w 2) ^ 2 =
        (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) ^ 2 by ring]
  -- Extract which of the 5 cuts achieves `t`.
  by_cases h0 : t = c0
  · exact ⟨⟨0, by omega⟩, by simpa [h0] using h25t⟩
  by_cases h1 : t = c1
  · exact ⟨⟨1, by omega⟩, by simpa [h1] using h25t⟩
  by_cases h2 : t = c2
  · exact ⟨⟨2, by omega⟩, by simpa [h2] using h25t⟩
  by_cases h3 : t = c3
  · exact ⟨⟨3, by omega⟩, by simpa [h3] using h25t⟩
  · have h4 : t = c4 := by
      dsimp [t] at h0 h1 h2 h3 ⊢
      rcases min_cases (min (min c0 c1) (min c2 c3)) c4 with ⟨h, _⟩ | ⟨h, _⟩
      · rcases min_cases (min c0 c1) (min c2 c3) with ⟨h', _⟩ | ⟨h', _⟩
        · rcases min_cases c0 c1 with ⟨h'', _⟩ | ⟨h'', _⟩
          · exact absurd (h.trans (h'.trans h'')) h0
          · exact absurd (h.trans (h'.trans h'')) h1
        · rcases min_cases c2 c3 with ⟨h'', _⟩ | ⟨h'', _⟩
          · exact absurd (h.trans (h'.trans h'')) h2
          · exact absurd (h.trans (h'.trans h'')) h3
      · exact h
    exact ⟨⟨4, by omega⟩, by simpa [h4] using h25t⟩

/-- The 5 explicit 2-colorings of `Γ_3` whose monochromatic edges partition
the 12 edges of `Γ_3` into `c_0, c_1, c_2, c_3, c_4`. -/
@[expose] def andrasfai3FiveCut (j : Fin 5) (u : Fin 8) : Bool :=
  match j.val with
  | 0 => u.val == 2 || u.val == 4 || u.val == 5 || u.val == 7
  | 1 => u.val == 3 || u.val == 5 || u.val == 6 || u.val == 0
  | 2 => u.val == 4 || u.val == 6 || u.val == 7 || u.val == 1
  | 3 => u.val == 5 || u.val == 7 || u.val == 0 || u.val == 2
  | _ => u.val % 2 == 0

/-- Exact characterization of the monochromatic edges of each of the 5 cuts of `Γ_3`. -/
theorem andrasfai3FiveCut_mono_spec (j : Fin 5) (u v : Fin 8)
    (hadj : andrasfai3Graph.Adj u v)
    (hmono : andrasfai3FiveCut j u = andrasfai3FiveCut j v) :
    match j.val with
    | 0 => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
           (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4)
    | 1 => (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
           (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 5)
    | 2 => (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
           (u.val = 6 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 6)
    | 3 => (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
           (u.val = 7 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 7)
    | _ => (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨
           (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1) ∨
           (u.val = 2 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 2) ∨
           (u.val = 3 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 3) := by
  fin_cases j
  · change (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
           (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4)
    decide +revert
  · change (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
           (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 5)
    decide +revert
  · change (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
           (u.val = 6 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 6)
    decide +revert
  · change (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
           (u.val = 7 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 7)
    decide +revert
  · change (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨
           (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1) ∨
           (u.val = 2 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 2) ∨
           (u.val = 3 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 3)
    decide +revert

/-- **BREAKTHROUGH THEOREM (First Non-`C_{2m+1}`-Homomorphic Class)**:
EVERY finite simple graph `G` admitting a graph homomorphism to the 8-vertex
3-regular Andrásfai graph `Γ_3` (including ALL arbitrary unequal blow-ups
`Γ_3[a_0, ..., a_7]` and ALL their subgraphs!) satisfies Erdős #23
unconditionally: `∃ S, (G.deleteEdges S).IsBipartite ∧ |S| ≤ |V(G)|^2 / 25`. -/
theorem exists_andrasfai3_homomorphic_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin 8)
    (hf : ∀ u v, G.Adj u v → andrasfai3Graph.Adj (f u) (f v)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  classical
  let F : Fin 8 → Finset V := fun c => Finset.univ.filter fun v : V => f v = c
  let w : Fin 8 → ℝ := fun c => ((F c).card : ℝ)
  have hw : ∀ c, 0 ≤ w c := fun c => Nat.cast_nonneg _
  have hsum_w : (∑ c : Fin 8, w c) = (Fintype.card V : ℝ) := by
    have hnat : (∑ c : Fin 8, (F c).card) = Fintype.card V := by
      simpa [F] using Finset.card_eq_sum_card_fiberwise
        (f := f) (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 8)))
        (fun _ _ => Finset.mem_univ _) |>.symm
    dsimp [w]; exact_mod_cast hnat
  obtain ⟨j, hj⟩ := andrasfai3_weighted_five_cuts_bound w hw
  rw [hsum_w] at hj
  let side : V → Bool := fun v => andrasfai3FiveCut j (f v)
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · have hpair : ∀ a b : Fin 8,
        ((F a ×ˢ F b) ∪ (F b ×ˢ F a)).card ≤ 2 * ((F a).card * (F b).card) := by
      intro a b
      calc
        ((F a ×ˢ F b) ∪ (F b ×ˢ F a)).card ≤ (F a ×ˢ F b).card + (F b ×ˢ F a).card :=
          Finset.card_union_le _ _
        _ = 2 * ((F a).card * (F b).card) := by simp [Finset.card_product]; ring
    have h2 := directed_uncut_count_eq_two_mul_undirected G side
    have hS_le : ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤
        match j.val with
        | 0 => w 0 * w 1 + w 4 * w 5
        | 1 => w 1 * w 2 + w 5 * w 6
        | 2 => w 2 * w 3 + w 6 * w 7
        | 3 => w 3 * w 4 + w 7 * w 0
        | _ => w 0 * w 4 + w 1 * w 5 + w 2 * w 6 + w 3 * w 7 := by
      have hsub_pair : ∀ (a b c d : Fin 8),
          (∀ u v, G.Adj u v → side u = side v →
            ((f u).val = a.val ∧ (f v).val = b.val) ∨ ((f u).val = b.val ∧ (f v).val = a.val) ∨
            ((f u).val = c.val ∧ (f v).val = d.val) ∨ ((f u).val = d.val ∧ (f v).val = c.val)) →
          ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤ w a * w b + w c * w d := by
        intro a b c d hspec
        have hsub : (directedEdges G).filter (fun e => side e.1 = side e.2) ⊆
            ((F a ×ˢ F b) ∪ (F b ×ˢ F a)) ∪ ((F c ×ˢ F d) ∪ (F d ×ˢ F c)) := by
          intro ⟨u, v⟩ he
          simp only [Finset.mem_filter, mem_directedEdges_iff] at he
          rcases hspec u v he.1 he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [F, Fin.ext h1, Fin.ext h2]
          · simp [F, Fin.ext h1, Fin.ext h2]
          · simp [F, Fin.ext h1, Fin.ext h2]
          · simp [F, Fin.ext h1, Fin.ext h2]
        have hcard : uncutCount (directedEdges G) side ≤
            2 * ((F a).card * (F b).card) + 2 * ((F c).card * (F d).card) := by
          calc
            uncutCount (directedEdges G) side
              ≤ (((F a ×ˢ F b) ∪ (F b ×ˢ F a)) ∪ ((F c ×ˢ F d) ∪ (F d ×ˢ F c))).card :=
                Finset.card_le_card hsub
            _ ≤ ((F a ×ˢ F b) ∪ (F b ×ˢ F a)).card + ((F c ×ˢ F d) ∪ (F d ×ˢ F c)).card :=
                Finset.card_union_le _ _
            _ ≤ 2 * ((F a).card * (F b).card) + 2 * ((F c).card * (F d).card) :=
                add_le_add (hpair a b) (hpair c d)
        have hnat : (uncutSubgraph G side).edgeFinset.card ≤
            (F a).card * (F b).card + (F c).card * (F d).card := by omega
        dsimp [w]; exact_mod_cast hnat
      fin_cases j
      · exact hsub_pair 0 1 4 5 fun u v hadj hmono =>
          andrasfai3FiveCut_mono_spec ⟨0, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · exact hsub_pair 1 2 5 6 fun u v hadj hmono =>
          andrasfai3FiveCut_mono_spec ⟨1, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · exact hsub_pair 2 3 6 7 fun u v hadj hmono =>
          andrasfai3FiveCut_mono_spec ⟨2, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · exact hsub_pair 3 4 7 0 fun u v hadj hmono =>
          andrasfai3FiveCut_mono_spec ⟨3, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · -- Cut 4: 4 spoke pairs `(0,4), (1,5), (2,6), (3,7)`
        have hsub : (directedEdges G).filter (fun e => side e.1 = side e.2) ⊆
            (((F 0 ×ˢ F 4) ∪ (F 4 ×ˢ F 0)) ∪ ((F 1 ×ˢ F 5) ∪ (F 5 ×ˢ F 1))) ∪
            (((F 2 ×ˢ F 6) ∪ (F 6 ×ˢ F 2)) ∪ ((F 3 ×ˢ F 7) ∪ (F 7 ×ˢ F 3))) := by
          intro ⟨u, v⟩ he
          simp only [Finset.mem_filter, mem_directedEdges_iff] at he
          have hsp := andrasfai3FiveCut_mono_spec ⟨4, by omega⟩ (f u) (f v) (hf u v he.1) he.2
          simp only [Finset.mem_union, Finset.mem_product, F, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; left; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
          · left; left; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
          · left; right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
          · left; right; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
          · right; left; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
          · right; left; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
          · right; right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
          · right; right; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
        have hcard : uncutCount (directedEdges G) side ≤
            2 * ((F 0).card * (F 4).card) + 2 * ((F 1).card * (F 5).card) +
            2 * ((F 2).card * (F 6).card) + 2 * ((F 3).card * (F 7).card) := by
          have h1 := Finset.card_le_card hsub
          have h2a := Finset.card_union_le
            (((F 0 ×ˢ F 4) ∪ (F 4 ×ˢ F 0)) ∪ ((F 1 ×ˢ F 5) ∪ (F 5 ×ˢ F 1)))
            (((F 2 ×ˢ F 6) ∪ (F 6 ×ˢ F 2)) ∪ ((F 3 ×ˢ F 7) ∪ (F 7 ×ˢ F 3)))
          have h2b := Finset.card_union_le ((F 0 ×ˢ F 4) ∪ (F 4 ×ˢ F 0)) ((F 1 ×ˢ F 5) ∪ (F 5 ×ˢ F 1))
          have h2c := Finset.card_union_le ((F 2 ×ˢ F 6) ∪ (F 6 ×ˢ F 2)) ((F 3 ×ˢ F 7) ∪ (F 7 ×ˢ F 3))
          have p0 := hpair 0 4; have p1 := hpair 1 5; have p2 := hpair 2 6; have p3 := hpair 3 7
          change ((directedEdges G).filter (fun e => side e.1 = side e.2)).card ≤ _
          omega
        have hnat : (uncutSubgraph G side).edgeFinset.card ≤
            (F 0).card * (F 4).card + (F 1).card * (F 5).card +
            (F 2).card * (F 6).card + (F 3).card * (F 7).card := by omega
        change ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤
            w 0 * w 4 + w 1 * w 5 + w 2 * w 6 + w 3 * w 7
        dsimp [w]; exact_mod_cast hnat
    linarith

end Erdos23