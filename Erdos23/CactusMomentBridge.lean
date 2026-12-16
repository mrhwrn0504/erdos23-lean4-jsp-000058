module
public import Erdos23.GammaBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public section
namespace Erdos23

/-- Concave quadratic positivity on an interval `[l, u]`: if `a ≥ 0` and
`q(t) = -a * t^2 + c * t + d` is nonnegative at both endpoints `l` and `u`,
then it is nonnegative throughout `[l, u]`. -/
theorem concave_quadratic_nonneg_of_endpoints
    (a c d l u t : ℝ) (ha : 0 ≤ a) (hl : l ≤ t) (hu : t ≤ u)
    (hfl : 0 ≤ -a * l ^ 2 + c * l + d)
    (hfu : 0 ≤ -a * u ^ 2 + c * u + d) :
    0 ≤ -a * t ^ 2 + c * t + d := by
  by_cases hlu : l = u
  · have htl : t = l := le_antisymm (by linarith) hl
    rw [htl]
    exact hfl
  · have hpos : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) hlu)
    have hident :
        (u - l) * (-a * t ^ 2 + c * t + d) =
          (u - t) * (-a * l ^ 2 + c * l + d) +
            (t - l) * (-a * u ^ 2 + c * u + d) +
            a * (u - l) * (u - t) * (t - l) := by
      ring
    have h1 : 0 ≤ (u - t) * (-a * l ^ 2 + c * l + d) :=
      mul_nonneg (sub_nonneg.mpr hu) hfl
    have h2 : 0 ≤ (t - l) * (-a * u ^ 2 + c * u + d) :=
      mul_nonneg (sub_nonneg.mpr hl) hfu
    have h3 : 0 ≤ a * (u - l) * (u - t) * (t - l) := by
      have h1' : 0 ≤ a * (u - l) := mul_nonneg ha (le_of_lt hpos)
      have h2' : 0 ≤ (u - t) * (t - l) := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
      nlinarith
    have hprod : 0 ≤ (u - l) * (-a * t ^ 2 + c * t + d) := by linarith
    exact nonneg_of_mul_nonneg_right hprod hpos

/-- Unicyclic `C4` with `b` attached bridge edges (`N = b + 4`): closes the
remaining `L = 4` case of the unicyclic bipartite LP-Q arithmetic bridge. -/
theorem unicyclic_c4_weighted_shifted_square_bound
    {ι : Type*} [Fintype ι]
    (b : ℕ) (x : ι → ℝ) (t r : ι → ℕ)
    (hx : ∀ i, 0 ≤ x i)
    (hrle : ∀ i, r i ≤ 2)
    (hdlo : ∀ i, 4 ≤ t i + r i)
    (htle : ∀ i, t i ≤ b)
    (ht : (∑ i, (t i : ℝ) * x i) ≤ (b : ℝ))
    (hr : (∑ i, (r i : ℝ) * x i) ≤ 4) :
    (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) ≤
      ((b + 4 : ℕ) : ℝ) ^ 2 := by
  by_cases hb : b = 0
  · subst hb
    have hzero : ∀ i : ι, False := by
      intro i
      have h1 := hrle i
      have h2 := hdlo i
      have h3 := htle i
      omega
    have hsum : (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact False.elim (hzero i)
    rw [hsum]
    positivity
  · have hbposNat : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbposNat
    let B : ℝ := (b : ℝ)
    have hpoint : ∀ i,
        B * ((((t i + r i : ℕ) : ℝ) + 1) ^ 2) ≤
          (B ^ 2 + 4 * B + 2) * (t i : ℝ) + B * (B + 7 / 2) * (r i : ℝ) := by
      intro i
      have hri : r i = 0 ∨ r i = 1 ∨ r i = 2 := by
        have := hrle i; omega
      have hti_hi : (t i : ℝ) ≤ B := by dsimp [B]; exact_mod_cast htle i
      rcases hri with h0 | h1 | h2
      · have hti_lo : (4 : ℝ) ≤ (t i : ℝ) := by
          have := hdlo i; rw [h0] at this; exact_mod_cast this
        have hB4 : (4 : ℝ) ≤ B := hti_lo.trans hti_hi
        have hq := concave_quadratic_nonneg_of_endpoints
          B (B ^ 2 + 2 * B + 2) (-B) 4 B (t i : ℝ)
          (le_of_lt hbpos) hti_lo hti_hi
          (by nlinarith)
          (by nlinarith)
        have hcast : (((t i + r i : ℕ) : ℝ) + 1) = (t i : ℝ) + 1 := by
          rw [h0]; simp
        rw [hcast, h0]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        nlinarith [hq]
      · have hti_lo : (3 : ℝ) ≤ (t i : ℝ) := by
          have := hdlo i; rw [h1] at this
          have : 3 ≤ t i := by omega
          exact_mod_cast this
        have hB3 : (3 : ℝ) ≤ B := hti_lo.trans hti_hi
        have hq := concave_quadratic_nonneg_of_endpoints
          B (B ^ 2 + 2) (B ^ 2 - (1 : ℝ) / 2 * B) 3 B (t i : ℝ)
          (le_of_lt hbpos) hti_lo hti_hi
          (by nlinarith)
          (by nlinarith)
        have hcast : (((t i + r i : ℕ) : ℝ) + 1) = (t i : ℝ) + 2 := by
          rw [h1]; push_cast; ring
        rw [hcast, h1]
        simp only [Nat.cast_one, mul_one]
        nlinarith [hq]
      · have hti_lo : (2 : ℝ) ≤ (t i : ℝ) := by
          have := hdlo i; rw [h2] at this
          have : 2 ≤ t i := by omega
          exact_mod_cast this
        have hB2 : (2 : ℝ) ≤ B := hti_lo.trans hti_hi
        have hq := concave_quadratic_nonneg_of_endpoints
          B (B ^ 2 - 2 * B + 2) (2 * B ^ 2 - 2 * B) 2 B (t i : ℝ)
          (le_of_lt hbpos) hti_lo hti_hi
          (by nlinarith)
          (by nlinarith)
        have hcast : (((t i + r i : ℕ) : ℝ) + 1) = (t i : ℝ) + 3 := by
          rw [h2]; push_cast; ring
        rw [hcast, h2]
        simp only [Nat.cast_ofNat]
        nlinarith [hq]
    have hscaled :
        B * (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) ≤
          (B ^ 2 + 4 * B + 2) * (∑ i, (t i : ℝ) * x i) +
            B * (B + 7 / 2) * (∑ i, (r i : ℝ) * x i) := by
      calc
        B * (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) =
            ∑ i, (B * ((((t i + r i : ℕ) : ℝ) + 1) ^ 2)) * x i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i, ((B ^ 2 + 4 * B + 2) * (t i : ℝ) +
              B * (B + 7 / 2) * (r i : ℝ)) * x i := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right (hpoint i) (hx i)
        _ = (B ^ 2 + 4 * B + 2) * (∑ i, (t i : ℝ) * x i) +
              B * (B + 7 / 2) * (∑ i, (r i : ℝ) * x i) := by
          have hsplit :
              (∑ i, ((B ^ 2 + 4 * B + 2) * (t i : ℝ) +
                B * (B + 7 / 2) * (r i : ℝ)) * x i) =
              (∑ i, (B ^ 2 + 4 * B + 2) * ((t i : ℝ) * x i)) +
                (∑ i, (B * (B + 7 / 2)) * ((r i : ℝ) * x i)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
    have hc1 : 0 ≤ B ^ 2 + 4 * B + 2 := by positivity
    have hc2 : 0 ≤ B * (B + 7 / 2) := by positivity
    have hrhs :
        (B ^ 2 + 4 * B + 2) * (∑ i, (t i : ℝ) * x i) +
          B * (B + 7 / 2) * (∑ i, (r i : ℝ) * x i) ≤
        B * ((b + 4 : ℕ) : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left ht hc1
      have h2 := mul_le_mul_of_nonneg_left hr hc2
      have hcast : ((b + 4 : ℕ) : ℝ) = B + 4 := by
        dsimp [B]; push_cast; ring
      rw [hcast]
      nlinarith
    exact le_of_mul_le_mul_left (hscaled.trans hrhs) hbpos

/-- Bipartite cactus arithmetic bridge with `q ≥ 3` cycle blocks:
given `N ≥ 1 + 3q`, distances `1 ≤ d_i ≤ N - 1 - q`, and first moment
`∑ d_i x_i ≤ N - 1 + q`, the shifted-square sum is at most `N^2`. -/
theorem cactus_weighted_shifted_square_bound_ge_three
    {ι : Type*} [Fintype ι]
    (N q : ℕ) (hq : 3 ≤ q) (hN : 1 + 3 * q ≤ N)
    (x : ι → ℝ) (d : ι → ℕ)
    (hx : ∀ i, 0 ≤ x i)
    (hdlo : ∀ i, 1 ≤ d i)
    (hdhi : ∀ i, d i ≤ N - 1 - q)
    (hmoment : (∑ i, (d i : ℝ) * x i) ≤ ((N - 1 + q : ℕ) : ℝ)) :
    (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) ≤ (N : ℝ) ^ 2 := by
  let D : ℝ := ((N - 1 - q : ℕ) : ℝ)
  have hDposNat : 1 ≤ N - 1 - q := by omega
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast hDposNat
  have hpoint : ∀ i, D * ((d i : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 2 * (d i : ℝ) := by
    intro i
    have h1 : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hdlo i
    have h2 : (d i : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hdhi i
    have hfact : 0 ≤ (D - (d i : ℝ)) * (D * (d i : ℝ) - 1) :=
      mul_nonneg (sub_nonneg.mpr h2) (by nlinarith [hDpos, h1, h2])
    nlinarith [hfact]
  have hscaled :
      D * (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) ≤
        (D + 1) ^ 2 * (∑ i, (d i : ℝ) * x i) := by
    calc
      D * (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) =
          ∑ i, (D * ((d i : ℝ) + 1) ^ 2) * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, ((D + 1) ^ 2 * (d i : ℝ)) * x i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hpoint i) (hx i)
      _ = (D + 1) ^ 2 * (∑ i, (d i : ℝ) * x i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hDcast : D = (N : ℝ) - 1 - (q : ℝ) := by
    dsimp [D]
    have h1 : 1 + q ≤ N := by omega
    have h2 : N - 1 - q + (1 + q) = N := by omega
    have h3 : (((N - 1 - q) + (1 + q) : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hMcast : ((N - 1 + q : ℕ) : ℝ) = (N : ℝ) - 1 + (q : ℝ) := by
    have h1 : 1 ≤ N := by omega
    have h2 : N - 1 + q + 1 = N + q := by omega
    have h3 : (((N - 1 + q) + 1 : ℕ) : ℝ) = ((N + q : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hNR : 1 + 3 * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpoly : (D + 1) ^ 2 * ((N - 1 + q : ℕ) : ℝ) ≤ D * (N : ℝ) ^ 2 := by
    rw [hDcast, hMcast]
    have hdiff :
        ((N : ℝ) - 1 - (q : ℝ)) * (N : ℝ) ^ 2 -
          ((N : ℝ) - 1 - (q : ℝ) + 1) ^ 2 * ((N : ℝ) - 1 + (q : ℝ)) =
        (q : ℝ) * (((q : ℝ) - 2) * (N : ℝ) - (q : ℝ) ^ 2 + (q : ℝ)) := by
      ring
    have hinner :
        0 ≤ ((q : ℝ) - 2) * (N : ℝ) - (q : ℝ) ^ 2 + (q : ℝ) := by
      have hmul : ((q : ℝ) - 2) * (1 + 3 * (q : ℝ)) ≤ ((q : ℝ) - 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hNR (by linarith)
      nlinarith
    have hnonneg : 0 ≤ (q : ℝ) * (((q : ℝ) - 2) * (N : ℝ) - (q : ℝ) ^ 2 + (q : ℝ)) :=
      mul_nonneg (by linarith) hinner
    linarith
  have hprod :
      D * (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) ≤ D * (N : ℝ) ^ 2 :=
    hscaled.trans ((mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)).trans hpoly)
  exact le_of_mul_le_mul_left hprod hDpos

/-- Bipartite cactus arithmetic bridge with `q = 2` cycle blocks, at least one
having length `≥ 6`: `N ≥ 9`, `1 ≤ d_i ≤ N - 4`, and `∑ d_i x_i ≤ N + 1`. -/
theorem cactus_weighted_shifted_square_bound_two_long
    {ι : Type*} [Fintype ι]
    (N : ℕ) (hN : 9 ≤ N)
    (x : ι → ℝ) (d : ι → ℕ)
    (hx : ∀ i, 0 ≤ x i)
    (hdlo : ∀ i, 1 ≤ d i)
    (hdhi : ∀ i, d i ≤ N - 4)
    (hmoment : (∑ i, (d i : ℝ) * x i) ≤ (N : ℝ) + 1) :
    (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) ≤ (N : ℝ) ^ 2 := by
  let D : ℝ := ((N - 4 : ℕ) : ℝ)
  have hDpos : 0 < D := by
    dsimp [D]
    have : 1 ≤ N - 4 := by omega
    exact_mod_cast this
  have hpoint : ∀ i, D * ((d i : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 2 * (d i : ℝ) := by
    intro i
    have h1 : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hdlo i
    have h2 : (d i : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hdhi i
    have hfact : 0 ≤ (D - (d i : ℝ)) * (D * (d i : ℝ) - 1) :=
      mul_nonneg (sub_nonneg.mpr h2) (by nlinarith [hDpos, h1, h2])
    nlinarith [hfact]
  have hscaled :
      D * (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) ≤
        (D + 1) ^ 2 * (∑ i, (d i : ℝ) * x i) := by
    calc
      D * (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) =
          ∑ i, (D * ((d i : ℝ) + 1) ^ 2) * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, ((D + 1) ^ 2 * (d i : ℝ)) * x i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hpoint i) (hx i)
      _ = (D + 1) ^ 2 * (∑ i, (d i : ℝ) * x i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hDcast : D = (N : ℝ) - 4 := by
    dsimp [D]
    have h1 : N - 4 + 4 = N := by omega
    have h2 : (((N - 4) + 4 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hNR : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpoly : (D + 1) ^ 2 * ((N : ℝ) + 1) ≤ D * (N : ℝ) ^ 2 := by
    rw [hDcast]
    nlinarith
  have hprod :
      D * (∑ i, ((d i : ℝ) + 1) ^ 2 * x i) ≤ D * (N : ℝ) ^ 2 :=
    hscaled.trans ((mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)).trans hpoly)
  exact le_of_mul_le_mul_left hprod hDpos

/-- Bipartite cactus arithmetic bridge with `q = 2` four-cycle blocks and
`b ≥ 1` bridge edges (`N = b + 7`): closes the final case of the bipartite
cactus LP-Q arithmetic bridge. -/
theorem cactus_weighted_shifted_square_bound_two_c4
    {ι : Type*} [Fintype ι]
    (b : ℕ) (hb : 1 ≤ b) (x : ι → ℝ) (t r : ι → ℕ)
    (hx : ∀ i, 0 ≤ x i)
    (hrle : ∀ i, r i ≤ 4)
    (hdlo : ∀ i, 4 ≤ t i + r i)
    (htle : ∀ i, t i ≤ b)
    (ht : (∑ i, (t i : ℝ) * x i) ≤ (b : ℝ))
    (hr : (∑ i, (r i : ℝ) * x i) ≤ 8) :
    (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) ≤
      ((b + 7 : ℕ) : ℝ) ^ 2 := by
  let B : ℝ := (b : ℝ)
  have hb1 : (1 : ℝ) ≤ B := by dsimp [B]; exact_mod_cast hb
  have hbpos : 0 < B := by linarith
  have hpoint : ∀ i,
      B * ((((t i + r i : ℕ) : ℝ) + 1) ^ 2) ≤
        (B ^ 2 + 6 * B + 1) * (t i : ℝ) + B * (B + 6) * (r i : ℝ) := by
    intro i
    let R : ℝ := (r i : ℝ)
    let T : ℝ := (t i : ℝ)
    have hRnn : 0 ≤ R := Nat.cast_nonneg _
    have hR4 : R ≤ 4 := by dsimp [R]; exact_mod_cast hrle i
    have hTlo : 4 - R ≤ T := by
      have h : (4 : ℝ) ≤ T + R := by
        dsimp [T, R]
        exact_mod_cast hdlo i
      linarith
    have hThi : T ≤ B := by dsimp [T, B]; exact_mod_cast htle i
    have hq := concave_quadratic_nonneg_of_endpoints
      B (B ^ 2 + 6 * B + 1 - 2 * B * (R + 1))
      (B * (B + 6) * R - B * (R + 1) ^ 2)
      (4 - R) B T (le_of_lt hbpos) hTlo hThi
      (by
        have hfl :
            -B * (4 - R) ^ 2 + (B ^ 2 + 6 * B + 1 - 2 * B * (R + 1)) * (4 - R) +
              (B * (B + 6) * R - B * (R + 1) ^ 2) =
            B * (4 * B - 1) + (4 - R) := by
          ring
        rw [hfl]
        nlinarith)
      (by
        have hfu :
            -B * B ^ 2 + (B ^ 2 + 6 * B + 1 - 2 * B * (R + 1)) * B +
              (B * (B + 6) * R - B * (R + 1) ^ 2) =
            B * (4 - R) * (B + R) := by
          ring
        rw [hfu]
        have h1 : 0 ≤ B * (4 - R) := mul_nonneg (le_of_lt hbpos) (by linarith)
        exact mul_nonneg h1 (by linarith))
    have hcast : (((t i + r i : ℕ) : ℝ) + 1) = T + R + 1 := by
      dsimp [T, R]; push_cast; ring
    rw [hcast]
    change B * (T + R + 1) ^ 2 ≤ (B ^ 2 + 6 * B + 1) * T + B * (B + 6) * R
    nlinarith [hq]
  have hscaled :
      B * (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) ≤
        (B ^ 2 + 6 * B + 1) * (∑ i, (t i : ℝ) * x i) +
          B * (B + 6) * (∑ i, (r i : ℝ) * x i) := by
    calc
      B * (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) =
          ∑ i, (B * ((((t i + r i : ℕ) : ℝ) + 1) ^ 2)) * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, ((B ^ 2 + 6 * B + 1) * (t i : ℝ) +
            B * (B + 6) * (r i : ℝ)) * x i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hpoint i) (hx i)
      _ = (B ^ 2 + 6 * B + 1) * (∑ i, (t i : ℝ) * x i) +
            B * (B + 6) * (∑ i, (r i : ℝ) * x i) := by
        have hsplit :
            (∑ i, ((B ^ 2 + 6 * B + 1) * (t i : ℝ) +
              B * (B + 6) * (r i : ℝ)) * x i) =
            (∑ i, (B ^ 2 + 6 * B + 1) * ((t i : ℝ) * x i)) +
              (∑ i, (B * (B + 6)) * ((r i : ℝ) * x i)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
  have hc1 : 0 ≤ B ^ 2 + 6 * B + 1 := by positivity
  have hc2 : 0 ≤ B * (B + 6) := by positivity
  have hrhs :
      (B ^ 2 + 6 * B + 1) * (∑ i, (t i : ℝ) * x i) +
        B * (B + 6) * (∑ i, (r i : ℝ) * x i) ≤
      B * ((b + 7 : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht hc1
    have h2 := mul_le_mul_of_nonneg_left hr hc2
    have hcast : ((b + 7 : ℕ) : ℝ) = B + 7 := by
      dsimp [B]; push_cast; ring
    rw [hcast]
    nlinarith
  exact le_of_mul_le_mul_left (hscaled.trans hrhs) hbpos

end Erdos23
