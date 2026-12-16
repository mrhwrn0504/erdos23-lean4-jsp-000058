module

public import Erdos23.BarrierBlowups
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

public section

namespace Erdos23

/-!
# Weighted Petersen Graph (`KG(5, 2)`) Homomorphism Theorem for Erdős #23

This file proves unconditionally that EVERY finite simple graph `G` admitting a
graph homomorphism to the 10-vertex 3-regular girth-5 Petersen graph (including
ALL arbitrary unequal blow-ups `P[a_0, ..., a_9]` and ALL their subgraphs!)
satisfies Erdős Problem #23: `β(G) ≤ |V(G)|^2 / 25`.

The Petersen graph is the second non-`C_{2m+1}`-homomorphic barrier class closed
unconditionally in this repository (after `Γ_3`), and sits directly inside
Balogh–Clemen–Lidický's open mid-density band `(0.2486, 0.3197)` at edge density
`d = 3/10 = 0.3000`.

## Proof Architecture (Kneser `KG(5, 2)` 5-Cut Partition + Pure Algebra)

1. Identify the 10 vertices of the Petersen graph with the 10 edges `w_{ij}` of `K_5`
   (`0 ≤ i < j ≤ 4`). The 15 edges of Petersen partition into 5 disjoint 3-edge
   minimum-cut uncut sets `c_0, ..., c_4`, where `c_m` is the matching polynomial
   of `K_4 = K_5 \ {m}`:
     `c_m = w_{ab} w_{cd} + w_{ac} w_{bd} + w_{ad} w_{bc}`.
2. By `S_5` symmetry, take the heaviest edge `x = w_{01}` (`x ≥ w_{ij}` for all `i, j`),
   group `u_k = w_{0k} + w_{1k} ≤ 2x` and `v_k = w_{ij} ≤ x` (`{i,j,k} = {2,3,4}`),
   and sort `a ≤ b ≤ c` among `{u_2, u_3, u_4}`. Then:
     `2 t ≤ a v_2 + b v_3 + c v_4`,  `t ≤ x v_2 + b c`,  `t ≤ x v_3 + a c`.
3. Scaling by `s = S / 5` (no `Real.sqrt` needed!), we obtain two exact polynomial
   lower bounds on `V = v_2 + v_3 + v_4`:
   - **(LB1)**: `c V > 2 + (c - a) l_2 + (c - b) l_3`
   - **(LB2)**: `b V > 2 - (c - b) x + (b - a) l_2`
   where `l_2 = max(0, (1 - b c)/x)`, `l_3 = max(0, (1 - a c)/x)`.
4. **Branch A (`x ≥ 1`)**: `(LB1)` alone proves `S > 5` via 1-line squares/cubes
   `(c - 2)^2`, `2(c - 1)^2`, `(c - 1)^3`.
5. **Branch B (`x < 1`)**: The denominator-free sum `(LB1) + (LB2)` gives
   `(b + c)(S - 5) > P := 2 b x + (b + c)(a + b + c - 5) + 4 + (b + c - 2 a) l_2 + (c - b) l_3`.
   Linearity in `a` reduces `P ≥ 0` to `B1`, `B2` (`(b + c - 2)^2 ≥ 0`), and `B3_hi`
   (a 3-regime quadratic in `x` closed by explicit discriminants and `5(2bc+K) ≥ 6(b-D)`).
-/

/-- Helper: `z + 2/z > 5/2` for all `z > 0`. -/
private lemma add_two_div_gt_five_halves {z : ℝ} (hz : 0 < z) :
    (5 : ℝ) / 2 < z + 2 / z := by
  have h1 : 0 < 2 * z ^ 2 - 5 * z + 4 := by
    have : 2 * z ^ 2 - 5 * z + 4 = 2 * (z - 5 / 4) ^ 2 + 7 / 8 := by ring
    nlinarith
  have h2 : (5 : ℝ) / 2 * z < z * z + 2 := by nlinarith
  have h3 : (5 : ℝ) / 2 * z < (z + 2 / z) * z := by
    have : (z + 2 / z) * z = z * z + 2 := by field_simp
    linarith
  nlinarith

/-- Helper for Branch A, `a = 0, b = 1/c, c ≥ 1, x ≥ 1, c ≤ 2x`:
`x + c + 3/c + (1 - 1/c^2)/x ≥ 5`. -/
private lemma petersen_branchA_zero_inv
    {x c : ℝ} (hx : 1 ≤ x) (hc1 : 1 ≤ c) (hc2x : c ≤ 2 * x) :
    5 ≤ x + c + 3 / c + (1 - 1 / c ^ 2) / x := by
  have hcpos : 0 < c := by linarith
  have hxpos : 0 < x := by linarith
  have hnum : 0 ≤ 1 - 1 / c ^ 2 := by
    have h1 : (1 : ℝ) ≤ c ^ 2 := by nlinarith
    have h2 : 1 / c ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
    linarith
  -- For `x ≥ 1`, `x + (1 - 1/c^2)/x` is increasing in `x` since `1 - 1/c^2 ≤ 1 ≤ x^2`.
  have hmono : ∀ x0 : ℝ, 1 ≤ x0 → x0 ≤ x →
      x0 + (1 - 1 / c ^ 2) / x0 ≤ x + (1 - 1 / c ^ 2) / x := by
    intro x0 hx0 hx0x
    have hx0pos : 0 < x0 := by linarith
    have h1 : 1 - 1 / c ^ 2 ≤ x0 * x := by
      have : (0 : ℝ) ≤ 1 / c ^ 2 := by positivity
      nlinarith
    have hdiff : (x + (1 - 1 / c ^ 2) / x) - (x0 + (1 - 1 / c ^ 2) / x0) =
        (x - x0) * (x0 * x - (1 - 1 / c ^ 2)) / (x0 * x) := by
      field_simp; ring
    rw [← sub_nonneg, hdiff]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  by_cases hc2 : c ≤ 2
  · have hstep := hmono 1 (le_refl 1) hx
    have hgoal : 5 ≤ 1 + c + 3 / c + (1 - 1 / c ^ 2) / 1 := by
      have hcube : 0 ≤ (c - 1) ^ 3 := by
        have : 0 ≤ c - 1 := by linarith
        positivity
      have hid : (1 + c + 3 / c + (1 - 1 / c ^ 2) / 1 - 5) * c ^ 2 = (c - 1) ^ 3 := by
        field_simp; ring
      have hc2pos : 0 < c ^ 2 := by positivity
      nlinarith
    linarith
  · push Not at hc2
    have hstep := hmono (c / 2) (by linarith) (by linarith)
    have hgoal : 5 ≤ c / 2 + c + 3 / c + (1 - 1 / c ^ 2) / (c / 2) := by
      have hpoly : 0 ≤ 3 * c ^ 4 - 10 * c ^ 3 + 10 * c ^ 2 - 4 := by
        have : 3 * c ^ 4 - 10 * c ^ 3 + 10 * c ^ 2 - 4 =
            (c - 2) * (3 * c ^ 3 - 4 * c ^ 2 + 2 * c + 4) + 4 := by ring
        have h3 : 0 ≤ 3 * c ^ 3 - 4 * c ^ 2 + 2 * c + 4 := by
          have : 3 * c ^ 3 - 4 * c ^ 2 + 2 * c + 4 = c ^ 2 * (3 * c - 4) + 2 * c + 4 := by ring
          nlinarith
        nlinarith
      have hid : (c / 2 + c + 3 / c + (1 - 1 / c ^ 2) / (c / 2) - 5) * (2 * c ^ 3) =
          3 * c ^ 4 - 10 * c ^ 3 + 10 * c ^ 2 - 4 := by
        field_simp; ring
      have hc3pos : 0 < 2 * c ^ 3 := by positivity
      nlinarith
    linarith

/-- Branch A (`x ≥ 1`): `S_1 ≥ 5` unconditionally for all `0 ≤ a ≤ b ≤ c ≤ 2x`, `c > 0`. -/
private lemma petersen_branchA_ge_five
    {x a b c : ℝ} (hx : 1 ≤ x) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcpos : 0 < c) (hc2x : c ≤ 2 * x) :
    5 ≤ x + a + b + c + 2 / c +
      ((c - a) / c) * max 0 ((1 - b * c) / x) +
      ((c - b) / c) * max 0 ((1 - a * c) / x) := by
  have hxpos : 0 < x := by linarith
  -- Base case `1 ≤ a*c` (so `a ≥ 1/c` and `b ≥ 1/c`)
  have hBase : ∀ a' b' : ℝ, 1 ≤ a' * c → a' ≤ b' → b' ≤ c →
      5 ≤ x + a' + b' + c + 2 / c := by
    intro a' b' ha'c ha'b' _
    have ha'_ge : 1 / c ≤ a' := by rw [div_le_iff₀ hcpos]; linarith
    have hb'_ge : 1 / c ≤ b' := by linarith
    by_cases hc2 : c ≤ 2
    · have hid : (1 + 1 / c + 1 / c + c + 2 / c - 5) * c = (c - 2) ^ 2 := by
        field_simp; ring
      have hsq : 0 ≤ (c - 2) ^ 2 := sq_nonneg _
      have : 5 ≤ 1 + 1 / c + 1 / c + c + 2 / c := by nlinarith
      linarith
    · push Not at hc2
      have hid : (c / 2 + 1 / c + 1 / c + c + 2 / c - 5) * (2 * c) =
          (c - 2) * (3 * c - 4) := by field_simp; ring
      have hprod : 0 ≤ (c - 2) * (3 * c - 4) := by nlinarith
      have : 5 ≤ c / 2 + 1 / c + 1 / c + c + 2 / c := by nlinarith
      linarith
  -- Case 1: `1 ≤ a*c`
  by_cases hac : 1 ≤ a * c
  · have h1 := hBase a b hac hab hbc
    have h2 : 0 ≤ ((c - a) / c) * max 0 ((1 - b * c) / x) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (le_max_left _ _)
    have h3 : 0 ≤ ((c - b) / c) * max 0 ((1 - a * c) / x) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (le_max_left _ _)
    linarith
  push Not at hac
  -- Helper for Case 2 (`a*c ≤ 1 ≤ b*c`, so `c ≥ 1`):
  have hCase2 : ∀ a' b' : ℝ, 0 ≤ a' → a' * c ≤ 1 → 1 ≤ b' * c → b' ≤ c →
      5 ≤ x + a' + b' + c + 2 / c + ((c - b') / c) * ((1 - a' * c) / x) := by
    intro a' b' ha'0 ha'c hb'c hb'c_le
    have hc1 : 1 ≤ c := by nlinarith
    have hb'_ge : 1 / c ≤ b' := by rw [div_le_iff₀ hcpos]; linarith
    have ha'_le : a' ≤ 1 / c := by rw [le_div_iff₀ hcpos]; linarith
    -- Linear in `a'` on `[0, 1/c]`: check endpoints `a' = 0` and `a' = 1/c`
    have h_hi : 5 ≤ x + (1 / c) + b' + c + 2 / c + ((c - b') / c) * ((1 - (1 / c) * c) / x) := by
      have h0 : (1 - (1 / c) * c) / x = 0 := by field_simp; ring
      rw [h0, mul_zero, add_zero]
      exact hBase (1 / c) b' (by field_simp; linarith) hb'_ge hb'c_le
    have h_lo : 5 ≤ x + 0 + b' + c + 2 / c + ((c - b') / c) * ((1 - 0 * c) / x) := by
      -- Linear in `b'` on `[1/c, c]`: check endpoints `b' = 1/c` and `b' = c`
      have h_b_hi : 5 ≤ x + 0 + c + c + 2 / c + ((c - c) / c) * ((1 - 0 * c) / x) := by
        have hsq : 0 ≤ 2 * (c - 1) ^ 2 := by positivity
        have hid : (1 + c + c + 2 / c - 5) * c = 2 * (c - 1) ^ 2 := by field_simp; ring
        have : 5 ≤ 1 + c + c + 2 / c := by nlinarith
        have hsimp : x + 0 + c + c + 2 / c + ((c - c) / c) * ((1 - 0 * c) / x) =
            x + c + c + 2 / c := by ring
        linarith
      have h_b_lo : 5 ≤ x + 0 + (1 / c) + c + 2 / c + ((c - 1 / c) / c) * ((1 - 0 * c) / x) := by
        have heq : x + 0 + (1 / c) + c + 2 / c + ((c - 1 / c) / c) * ((1 - 0 * c) / x) =
            x + c + 3 / c + (1 - 1 / c ^ 2) / x := by field_simp; ring
        rw [heq]
        exact petersen_branchA_zero_inv hx hc1 hc2x
      -- Convex combination in `b'` between `1/c` and `c`
      by_cases hceq : c = 1 / c
      · have hb'eq : b' = 1 / c := by linarith
        rw [hb'eq]; exact h_b_lo
      · have hden : 0 < c - 1 / c := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hceq))
        let t := (b' - 1 / c) / (c - 1 / c)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hden' : c - 1 / c ≠ 0 := ne_of_gt hden
        have hlin : (1 - t) * (1 / c) + t * c = b' := by
          dsimp only [t]
          have h1 : 1 - (b' - 1 / c) / (c - 1 / c) = (c - b') / (c - 1 / c) := by
            rw [one_sub_div hden']; ring
          rw [h1]
          have h2 : (c - b') / (c - 1 / c) * (1 / c) + (b' - 1 / c) / (c - 1 / c) * c =
              ((c - b') * (1 / c) + (b' - 1 / c) * c) / (c - 1 / c) := by ring
          rw [h2, div_eq_iff hden']; ring
        have hcomb : x + 0 + b' + c + 2 / c + ((c - b') / c) * ((1 - 0 * c) / x) =
            (1 - t) * (x + 0 + (1 / c) + c + 2 / c + ((c - 1 / c) / c) * ((1 - 0 * c) / x)) +
            t * (x + 0 + c + c + 2 / c + ((c - c) / c) * ((1 - 0 * c) / x)) := by
          conv_lhs => rw [← hlin]
          ring
        rw [hcomb]; nlinarith
    -- Convex combination in `a'` between `0` and `1/c`
    let s := a' * c
    have hs0 : 0 ≤ s := mul_nonneg ha'0 (le_of_lt hcpos)
    have hs1 : s ≤ 1 := ha'c
    have hcomb : x + a' + b' + c + 2 / c + ((c - b') / c) * ((1 - a' * c) / x) =
        (1 - s) * (x + 0 + b' + c + 2 / c + ((c - b') / c) * ((1 - 0 * c) / x)) +
        s * (x + (1 / c) + b' + c + 2 / c + ((c - b') / c) * ((1 - (1 / c) * c) / x)) := by
      dsimp only [s]; field_simp; ring
    rw [hcomb]; nlinarith
  -- Case 2: `a*c < 1 ≤ b*c`
  by_cases hbc1 : 1 ≤ b * c
  · have h1 := hCase2 a b ha0 (le_of_lt hac) hbc1 hbc
    have h2 : 0 ≤ ((c - a) / c) * max 0 ((1 - b * c) / x) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (le_max_left _ _)
    have h3 : (1 - a * c) / x ≤ max 0 ((1 - a * c) / x) := le_max_right _ _
    have h4 : 0 ≤ (c - b) / c := div_nonneg (by linarith) (by linarith)
    nlinarith
  -- Case 3: `a*c ≤ b*c < 1`
  push Not at hbc1
  have hmax2 : (1 - b * c) / x ≤ max 0 ((1 - b * c) / x) := le_max_right _ _
  have hmax3 : (1 - a * c) / x ≤ max 0 ((1 - a * c) / x) := le_max_right _ _
  have hca0 : 0 ≤ (c - a) / c := div_nonneg (by linarith) (by linarith)
  have hcb0 : 0 ≤ (c - b) / c := div_nonneg (by linarith) (by linarith)
  suffices hS : 5 ≤ x + a + b + c + 2 / c +
      ((c - a) / c) * ((1 - b * c) / x) + ((c - b) / c) * ((1 - a * c) / x) by
    nlinarith
  -- Bilinear in `(a, b)` on `0 ≤ a ≤ b ≤ m := min c (1/c)`:
  -- Evaluate at the 3 vertices `(0, 0)`, `(0, m)`, `(m, m)`!
  let F : ℝ → ℝ → ℝ := fun u v =>
    x + u + v + c + 2 / c + ((c - u) / c) * ((1 - v * c) / x) +
      ((c - v) / c) * ((1 - u * c) / x)
  have h00 : 5 ≤ F 0 0 := by
    have heq : F 0 0 = (x + 2 / x) + (c + 2 / c) := by dsimp [F]; field_simp; ring
    rw [heq]
    have h1 := add_two_div_gt_five_halves hxpos
    have h2 := add_two_div_gt_five_halves hcpos
    linarith
  let m := min c (1 / c)
  have hm_pos : 0 < m := lt_min hcpos (by positivity)
  have hb_le_m : b ≤ m := le_min hbc (by rw [le_div_iff₀ hcpos]; linarith)
  have h0m : 5 ≤ F 0 m := by
    by_cases hc1 : 1 ≤ c
    · have hm_eq : m = 1 / c := min_eq_right (by rw [div_le_iff₀ hcpos]; nlinarith)
      rw [hm_eq]
      have hF : F 0 (1 / c) = x + 0 + (1 / c) + c + 2 / c +
          ((c - 1 / c) / c) * ((1 - 0 * c) / x) := by dsimp [F]; field_simp; ring
      rw [hF]
      exact hCase2 0 (1 / c) (le_refl 0) (by linarith) (by field_simp; linarith)
        (by rw [div_le_iff₀ hcpos]; nlinarith)
    · push Not at hc1
      have hm_eq : m = c := min_eq_left (by rw [le_div_iff₀ hcpos]; nlinarith)
      rw [hm_eq]
      have hF : F 0 c = x + 2 * c + 2 / c + (1 - c ^ 2) / x := by
        dsimp [F]; field_simp; ring
      rw [hF]
      have hnn : 0 ≤ (1 - c ^ 2) / x := div_nonneg (by nlinarith) (le_of_lt hxpos)
      have hid : (1 + 2 * c + 2 / c - 5) * c = 2 * (c - 1) ^ 2 := by field_simp; ring
      have hsq : 0 ≤ 2 * (c - 1) ^ 2 := by positivity
      have hpos : 0 ≤ 1 + 2 * c + 2 / c - 5 := nonneg_of_mul_nonneg_left (by linarith) hcpos
      linarith
  have hmm : 5 ≤ F m m := by
    by_cases hc1 : 1 ≤ c
    · have hm_eq : m = 1 / c := min_eq_right (by rw [div_le_iff₀ hcpos]; nlinarith)
      rw [hm_eq]
      have hF : F (1 / c) (1 / c) = x + 1 / c + 1 / c + c + 2 / c := by
        dsimp [F]; field_simp; ring
      rw [hF]
      exact hBase (1 / c) (1 / c) (by field_simp; linarith) (le_refl _)
        (by rw [div_le_iff₀ hcpos]; nlinarith)
    · push Not at hc1
      have hm_eq : m = c := min_eq_left (by rw [le_div_iff₀ hcpos]; nlinarith)
      rw [hm_eq]
      have hF : F c c = x + 3 * c + 2 / c := by dsimp [F]; field_simp; ring
      rw [hF]
      have hsq : 0 ≤ 3 * c ^ 2 - 4 * c + 2 := by
        have : 3 * c ^ 2 - 4 * c + 2 = 3 * (c - 2 / 3) ^ 2 + 2 / 3 := by ring
        nlinarith [sq_nonneg (c - 2 / 3)]
      have hid : (1 + 3 * c + 2 / c - 5) * c = 3 * c ^ 2 - 4 * c + 2 := by field_simp; ring
      have hpos : 0 ≤ 1 + 3 * c + 2 / c - 5 := nonneg_of_mul_nonneg_left (by linarith) hcpos
      linarith
  -- Convex combination in the triangle `0 ≤ a ≤ b ≤ m`:
  -- `(a, b) = (1 - b/m) (0, 0) + ((b - a)/m) (0, m) + (a/m) (m, m)`?
  -- Wait: `F` has cross term `a*b`! Check: `F(u, v)` is linear in `u` for fixed `v`,
  -- AND linear in `v` for fixed `u`!
  -- First express `F a b` as convex comb of `F 0 b` and `F b b` (linear in `u ∈ [0, b]`):
  -- Wait: `F b b` is NOT linear in `b`, it's quadratic in `b`!
  -- Instead, express `F a b` as convex comb of `F 0 b` and `F m b`? No, `b ≤ m` so `a ∈ [0, b]`
  -- means `a` is between `0` and `m`? YES: `0 ≤ a ≤ m`, AND `0 ≤ b ≤ m`!
  -- Since `F(u, v)` is bilinear on the SQUARE `[0, m] × [0, m]` and `F(u, v) = F(v, u)`:
  -- `F(a, b) = (1-a/m)(1-b/m) F(0,0) + (1-a/m)(b/m) F(0,m) + (a/m)(1-b/m) F(m,0) + (a/m)(b/m) F(m,m)`!
  -- And `F(m, 0) = F(0, m)` by symmetry!!
  have hm0 : F m 0 = F 0 m := by dsimp [F]; ring
  let p := a / m
  let q := b / m
  have hp0 : 0 ≤ p := div_nonneg ha0 (le_of_lt hm_pos)
  have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hm_pos)
  have hq1 : q ≤ 1 := (div_le_one hm_pos).mpr hb_le_m
  have hbilin : F a b = (1 - p) * (1 - q) * F 0 0 + (1 - p) * q * F 0 m +
      p * (1 - q) * F m 0 + p * q * F m m := by
    dsimp only [F, p, q]; field_simp; ring
  change 5 ≤ F a b
  rw [hbilin, hm0]
  have hsum : (1 - p) * (1 - q) + (1 - p) * q + p * (1 - q) + p * q = 1 := by ring
  have w1 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)
  have w2 : 0 ≤ (1 - p) * q := mul_nonneg (sub_nonneg.mpr hp1) hq0
  have w3 : 0 ≤ p * (1 - q) := mul_nonneg hp0 (sub_nonneg.mpr hq1)
  have w4 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have b1 : (1 - p) * (1 - q) * 5 ≤ (1 - p) * (1 - q) * F 0 0 := mul_le_mul_of_nonneg_left h00 w1
  have b2 : (1 - p) * q * 5 ≤ (1 - p) * q * F 0 m := mul_le_mul_of_nonneg_left h0m w2
  have b3 : p * (1 - q) * 5 ≤ p * (1 - q) * F 0 m := mul_le_mul_of_nonneg_left h0m w3
  have b4 : p * q * 5 ≤ p * q * F m m := mul_le_mul_of_nonneg_left hmm w4
  linarith

/-- Branch B, Subcase B1 (`1 ≤ c ≤ 2`, `1/c ≤ b ≤ c`):
`b*c + (b + c) * (1/c + b + c - 5) + 4 ≥ 0`. -/
private lemma petersen_B1_nonneg
    {b c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (hb_lo : 1 ≤ b * c) :
    0 ≤ b * c + (b + c) * (1 / c + b + c - 5) + 4 := by
  have hcpos : 0 < c := by linarith
  let d := b - 1 / c
  have hd0 : 0 ≤ d := by
    have : 1 / c ≤ b := by rw [div_le_iff₀ hcpos]; linarith
    linarith
  have hbase : 0 ≤ (2 - c) * (1 + c * (c - 1) * (2 - c)) := by
    have h1 : 0 ≤ 2 - c := by linarith
    have h2 : 0 ≤ c * (c - 1) * (2 - c) :=
      mul_nonneg (mul_nonneg (le_of_lt hcpos) (by linarith)) h1
    nlinarith
  have hlin : 0 ≤ 3 * c ^ 2 - 5 * c + 3 := by
    have : 3 * c ^ 2 - 5 * c + 3 = 3 * (c - 5 / 6) ^ 2 + 11 / 12 := by ring
    nlinarith
  have hid : (b * c + (b + c) * (1 / c + b + c - 5) + 4) * c ^ 2 =
      (2 - c) * (1 + c * (c - 1) * (2 - c)) +
      c ^ 2 * d ^ 2 + c * d * (3 * c ^ 2 - 5 * c + 3) := by
    dsimp only [d]; field_simp; ring
  have hc2pos : 0 < c ^ 2 := by positivity
  have hrhs : 0 ≤ (2 - c) * (1 + c * (c - 1) * (2 - c)) +
      c ^ 2 * d ^ 2 + c * d * (3 * c ^ 2 - 5 * c + 3) := by
    nlinarith [sq_nonneg d, mul_nonneg (mul_nonneg (le_of_lt hcpos) hd0) hlin]
  nlinarith

/-- Branch B, Subcase B2 (`x ≤ 1`, `c ≤ 2x`, `c > 0`, `b ≥ 0`):
`(b + c) * (x + (1 - x^2)/c + b + c - 5) + 4 ≥ 0`. -/
private lemma petersen_B2_nonneg
    {x b c : ℝ} (hx1 : x ≤ 1) (hcpos : 0 < c) (hc2x : c ≤ 2 * x) (hb0 : 0 ≤ b) :
    0 ≤ (b + c) * (x + (1 - x ^ 2) / c + b + c - 5) + 4 := by
  have h1 : 1 ≤ x + (1 - x ^ 2) / c := by
    have hid : (x + (1 - x ^ 2) / c - 1) * c = (1 - x) * (1 + x - c) := by field_simp; ring
    have hnn : 0 ≤ (1 - x) * (1 + x - c) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hbc0 : 0 ≤ b + c := by linarith
  have hsq : 0 ≤ (b + c - 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Branch B, Subcase B3_hi at `x = 1`: `P_hi(1) ≥ 0` for `0 < c ≤ 2`, `0 ≤ b ≤ min(c, 1/c)`. -/
private lemma petersen_B3_hi_at_one
    {b c : ℝ} (hcpos : 0 < c) (hc2 : c ≤ 2) (_hb0 : 0 ≤ b) (hbc_le : b * c ≤ 1) :
    0 ≤ 2 * b + ((b + c) * (2 * b + c - 5) + 4) + 2 * (c - b) * (1 - b * c) := by
  -- Expand as quadratic in `b`: `2(1+c) b^2 - (2c^2 - 3c + 5) b + (c^2 - 3c + 4)`
  have hquad : 2 * b + ((b + c) * (2 * b + c - 5) + 4) + 2 * (c - b) * (1 - b * c) =
      (2 + 2 * c) * b ^ 2 - (2 * c ^ 2 - 3 * c + 5) * b + (c ^ 2 - 3 * c + 4) := by ring
  rw [hquad]
  by_cases hc19 : c ≤ 19 / 10
  · -- Discriminant `4c^4 - 20c^3 + 45c^2 - 38c - 7 ≤ 0` on `[0, 1.9]`
    have hdisc : (2 * c ^ 2 - 3 * c + 5) ^ 2 ≤ 4 * (2 + 2 * c) * (c ^ 2 - 3 * c + 4) := by
      have hid : 4 * (2 + 2 * c) * (c ^ 2 - 3 * c + 4) - (2 * c ^ 2 - 3 * c + 5) ^ 2 =
          -4 * c ^ 4 + 20 * c ^ 3 - 45 * c ^ 2 + 38 * c + 7 := by ring
      rw [← sub_nonneg, hid]
      have hfactor : -4 * c ^ 4 + 20 * c ^ 3 - 45 * c ^ 2 + 38 * c + 7 =
          (2 - c) * (4 * c ^ 3 - 12 * c ^ 2 + 21 * c + 4) - 1 := by ring
      -- Wait: at c = 1.9, `-4(1.9)^4 + 20(1.9)^3 - 45(1.9)^2 + 38(1.9) + 7 = 1.75 > 0`!
      -- Even cleaner: write as `s = c - 1 ∈ [-1, 0.9]`:
      let s := c - 1
      have hs_lo : -1 ≤ s := by dsimp [s]; linarith
      have hs_hi : s ≤ 9 / 10 := by dsimp [s]; linarith
      have hid2 : -4 * c ^ 4 + 20 * c ^ 3 - 45 * c ^ 2 + 38 * c + 7 =
          16 - 4 * s ^ 4 + 4 * s ^ 3 - 9 * s ^ 2 - 8 * s := by dsimp [s]; ring
      rw [hid2]
      have h2 : s ^ 2 ≤ 1 := by nlinarith
      have h1 : s ^ 4 ≤ 1 := by nlinarith [sq_nonneg s, h2]
      by_cases hs0 : 0 ≤ s
      · have hs3 : 0 ≤ s ^ 3 := by positivity
        have hs4 : s ^ 4 ≤ (9 / 10 : ℝ) ^ 2 * s ^ 2 := by nlinarith [sq_nonneg s]
        nlinarith [sq_nonneg (s - 1 / 2)]
      · push Not at hs0
        have hs3 : -1 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
        nlinarith [sq_nonneg (s + 1 / 2)]
    have ha_pos : 0 < 2 + 2 * c := by linarith
    have hcomp : 4 * (2 + 2 * c) * ((2 + 2 * c) * b ^ 2 - (2 * c ^ 2 - 3 * c + 5) * b +
        (c ^ 2 - 3 * c + 4)) =
        (2 * (2 + 2 * c) * b - (2 * c ^ 2 - 3 * c + 5)) ^ 2 +
        (4 * (2 + 2 * c) * (c ^ 2 - 3 * c + 4) - (2 * c ^ 2 - 3 * c + 5) ^ 2) := by ring
    nlinarith [sq_nonneg (2 * (2 + 2 * c) * b - (2 * c ^ 2 - 3 * c + 5))]
  · -- For `1.9 < c ≤ 2`, decreasing on `[0, 1/c]`, minimized at `b = 1/c`!
    push Not at hc19
    let d := 1 / c - b
    have hd0 : 0 ≤ d := by
      have : b ≤ 1 / c := by rw [le_div_iff₀ hcpos]; linarith
      linarith
    have hbase : 0 ≤ (2 - c) * (c ^ 2 * (3 - c) + (1 - c)) := by
      have h1 : 0 ≤ 2 - c := by linarith
      have h2 : 0 ≤ c ^ 2 * (3 - c) + (1 - c) := by nlinarith
      nlinarith
    have hslope : 0 ≤ 2 * c ^ 3 - 3 * c ^ 2 + c - 4 := by
      have : 2 * c ^ 3 - 3 * c ^ 2 + c - 4 = (c - 19 / 10) * (2 * c ^ 2 + 4 / 5 * c + 63 / 25) +
          197 / 250 := by ring
      nlinarith
    have hid : ((2 + 2 * c) * b ^ 2 - (2 * c ^ 2 - 3 * c + 5) * b + (c ^ 2 - 3 * c + 4)) * c ^ 2 =
        (2 - c) * (c ^ 2 * (3 - c) + (1 - c)) +
        (2 + 2 * c) * c ^ 2 * d ^ 2 + c * d * (2 * c ^ 3 - 3 * c ^ 2 + c - 4) := by
      dsimp only [d]; field_simp; ring
    have hc2pos : 0 < c ^ 2 := by positivity
    nlinarith [sq_nonneg d, mul_nonneg (mul_nonneg (le_of_lt hcpos) hd0) hslope]

/-- Branch B, Subcase B3_hi at `x = c/2`: `c * P_hi(c/2) ≥ 0` for `0 < c ≤ 2`,
`0 ≤ b ≤ c`, `b * c ≤ 1`. -/
private lemma petersen_B3_hi_at_half_c
    {b c : ℝ} (hcpos : 0 < c) (hc2 : c ≤ 2) (_hb0 : 0 ≤ b) (hbc : b ≤ c) (hbc_le : b * c ≤ 1) :
    0 ≤ b * c ^ 2 + c * ((b + c) * (2 * b + c - 5) + 4) + 4 * (c - b) * (1 - b * c) := by
  have hquad : b * c ^ 2 + c * ((b + c) * (2 * b + c - 5) + 4) + 4 * (c - b) * (1 - b * c) =
      6 * c * b ^ 2 - (5 * c + 4) * b + c * (c ^ 2 - 5 * c + 8) := by ring
  rw [hquad]
  by_cases hc08 : c ≤ 4 / 5
  · -- Decreasing on `[0, c]`, minimized at `b = c`
    let d := c - b
    have hd0 : 0 ≤ d := by linarith
    have hbase : 0 ≤ 7 * c ^ 2 - 10 * c + 4 := by
      have : 7 * c ^ 2 - 10 * c + 4 = 7 * (c - 5 / 7) ^ 2 + 3 / 7 := by ring
      nlinarith
    have hslope : 0 ≤ 5 * c + 4 - 12 * c ^ 2 := by nlinarith
    have hid : 6 * c * b ^ 2 - (5 * c + 4) * b + c * (c ^ 2 - 5 * c + 8) =
        c * (7 * c ^ 2 - 10 * c + 4) + 6 * c * d ^ 2 + d * (5 * c + 4 - 12 * c ^ 2) := by
      dsimp only [d]; ring
    rw [hid]
    nlinarith [sq_nonneg d, mul_nonneg (le_of_lt hcpos) hbase, mul_nonneg hd0 hslope]
  · push Not at hc08
    by_cases hc16 : c ≤ 8 / 5
    · -- On `[0.8, 1.6]`, discriminant `(5c + 4)^2 - 24 c^2 (c^2 - 5c + 8) ≤ 0`!
      have hdisc : (5 * c + 4) ^ 2 ≤ 24 * c ^ 2 * (c ^ 2 - 5 * c + 8) := by
        have hid : 24 * c ^ 2 * (c ^ 2 - 5 * c + 8) - (5 * c + 4) ^ 2 =
            24 * c ^ 4 - 120 * c ^ 3 + 167 * c ^ 2 - 40 * c - 16 := by ring
        rw [← sub_nonneg, hid]
        let s := c - 6 / 5
        have hs_lo : -2 / 5 ≤ s := by dsimp [s]; linarith
        have hs_hi : s ≤ 2 / 5 := by dsimp [s]; linarith
        have hs2 : s ^ 2 ≤ 4 / 25 := by nlinarith
        have hid2 : 24 * c ^ 4 - 120 * c ^ 3 + 167 * c ^ 2 - 40 * c - 16 =
            24 * s ^ 4 - 24 / 5 * s ^ 3 - 1441 / 25 * s ^ 2 + 1036 / 125 * s + 11804 / 625 := by
          dsimp [s]; ring
        rw [hid2]
        have hs4 : 0 ≤ s ^ 4 := by positivity
        have hs3_ub : s ^ 3 ≤ 8 / 125 := by nlinarith [sq_nonneg s]
        nlinarith
      have hcomp : 24 * c * (6 * c * b ^ 2 - (5 * c + 4) * b + c * (c ^ 2 - 5 * c + 8)) =
          (12 * c * b - (5 * c + 4)) ^ 2 + (24 * c ^ 2 * (c ^ 2 - 5 * c + 8) - (5 * c + 4) ^ 2) := by
        ring
      nlinarith [sq_nonneg (12 * c * b - (5 * c + 4))]
    · -- On `(1.6, 2]`, decreasing on `[0, 1/c]`, minimized at `b = 1/c`!
      push Not at hc16
      let d := 1 / c - b
      have hd0 : 0 ≤ d := by
        have : b ≤ 1 / c := by rw [le_div_iff₀ hcpos]; linarith
        linarith
      have hbase : 0 ≤ (2 - c) * (1 + c * (c - 1) * (2 - c)) := by
        have h1 : 0 ≤ 2 - c := by linarith
        have h2 : 0 ≤ c * (c - 1) * (2 - c) :=
      mul_nonneg (mul_nonneg (le_of_lt hcpos) (by linarith)) h1
        nlinarith
      have hslope : 0 ≤ 5 * c - 8 := by linarith
      have hid : (6 * c * b ^ 2 - (5 * c + 4) * b + c * (c ^ 2 - 5 * c + 8)) * c =
          (2 - c) * (1 + c * (c - 1) * (2 - c)) + 6 * c ^ 2 * d ^ 2 + c * d * (5 * c - 8) := by
        dsimp only [d]; field_simp; ring
      nlinarith [sq_nonneg d, mul_nonneg (mul_nonneg (le_of_lt hcpos) hd0) hslope]

/-- Helper: `-36 c^4 + 420 c^3 - 1325 c^2 + 1570 c - 569 ≥ 0` on `[7/10, 2]`. -/
private lemma petersen_R_disc_nonneg {c : ℝ} (hc07 : 7 / 10 < c) (hc2 : c ≤ 2) :
    0 ≤ -36 * c ^ 4 + 420 * c ^ 3 - 1325 * c ^ 2 + 1570 * c - 569 := by
  by_cases hc1 : c ≤ 1
  · let s := c - 1
    have hs_lo : -3 / 10 ≤ s := by dsimp [s]; linarith
    have hs_hi : s ≤ 0 := by dsimp [s]; linarith
    have hid : -36 * c ^ 4 + 420 * c ^ 3 - 1325 * c ^ 2 + 1570 * c - 569 =
        -36 * s ^ 4 + 276 * s ^ 3 - 281 * s ^ 2 + 36 * s + 60 := by dsimp [s]; ring
    rw [hid]
    have hs2 : s ^ 2 ≤ 9 / 100 := by nlinarith
    have hs3 : -27 / 1000 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
    have hs4 : s ^ 4 ≤ 81 / 10000 := by nlinarith [sq_nonneg s]
    linarith
  · push Not at hc1
    let s := c - 3 / 2
    have hs_lo : -1 / 2 ≤ s := by dsimp [s]; linarith
    have hs_hi : s ≤ 1 / 2 := by dsimp [s]; linarith
    have hid : -36 * c ^ 4 + 420 * c ^ 3 - 1325 * c ^ 2 + 1570 * c - 569 =
        -36 * s ^ 4 + 204 * s ^ 3 + 79 * s ^ 2 - 56 * s + 40 := by dsimp [s]; ring
    rw [hid]
    have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
    have hs4 : s ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg s]
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    by_cases hs0 : 0 ≤ s
    · have hs3 : 0 ≤ s ^ 3 := by positivity
      linarith
    · push Not at hs0
      have hs3 : -1 / 8 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
      linarith

/-- Branch B, Subcase B3_hi (`0 < x ≤ 1`, `0 < c ≤ 2x`, `0 ≤ b ≤ c`, `b*c ≤ 1`):
`2 b x + (b + c)(2 b + c - 5) + 4 + 2(c - b)(1 - b c)/x ≥ 0`. -/
private lemma petersen_B3_hi_nonneg
    {x b c : ℝ} (hxpos : 0 < x) (hx1 : x ≤ 1) (hcpos : 0 < c) (hc2x : c ≤ 2 * x)
    (hb0 : 0 ≤ b) (hbc : b ≤ c) (hbc_le : b * c ≤ 1) :
    0 ≤ 2 * b * x + ((b + c) * (2 * b + c - 5) + 4) + 2 * (c - b) * (1 - b * c) / x := by
  have hc2 : c ≤ 2 := by linarith
  let K := (b + c) * (2 * b + c - 5) + 4
  let D := (c - b) * (1 - b * c)
  have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
  have hgoal_eq : 2 * b * x + ((b + c) * (2 * b + c - 5) + 4) + 2 * (c - b) * (1 - b * c) / x =
      2 * b * x + K + 2 * D / x := by dsimp only [K, D]; ring
  rw [hgoal_eq]
  -- Regime 1: `b ≤ D` (`2 b x + 2 D / x` decreasing on `(0, 1]`, minimized at `x = 1`)
  by_cases h1 : b ≤ D
  · have hstep : 2 * b * 1 + 2 * D / 1 ≤ 2 * b * x + 2 * D / x := by
      have hid : (2 * b * x + 2 * D / x) - (2 * b * 1 + 2 * D / 1) =
          2 * (1 - x) * (D - b * x) / x := by field_simp; ring
      rw [← sub_nonneg, hid]
      have hDbx : 0 ≤ D - b * x := by nlinarith
      exact div_nonneg (mul_nonneg (by linarith) hDbx) (le_of_lt hxpos)
    have hat1 := petersen_B3_hi_at_one hcpos hc2 hb0 hbc_le
    dsimp only [K, D] at hat1 hstep ⊢
    linarith
  -- Regime 2: `4 * D ≤ b * c ^ 2` (`2 b x + 2 D / x` increasing on `[c/2, ∞)`, min at `x = c/2`)
  by_cases h2 : 4 * D ≤ b * c ^ 2
  · have hstep : 2 * b * (c / 2) + 2 * D / (c / 2) ≤ 2 * b * x + 2 * D / x := by
      have hid : (2 * b * x + 2 * D / x) - (2 * b * (c / 2) + 2 * D / (c / 2)) =
          (2 * x - c) * (2 * b * c * x - 4 * D) / (2 * c * x) := by field_simp; ring
      rw [← sub_nonneg, hid]
      have hnum : 0 ≤ 2 * b * c * x - 4 * D := by nlinarith
      exact div_nonneg (mul_nonneg (by linarith) hnum) (by positivity)
    have hatc2 := petersen_B3_hi_at_half_c hcpos hc2 hb0 hbc hbc_le
    have hatc2' : 0 ≤ 2 * b * (c / 2) + K + 2 * D / (c / 2) := by
      have hid : (2 * b * (c / 2) + K + 2 * D / (c / 2)) * c =
          b * c ^ 2 + c * K + 4 * D := by field_simp; ring
      nlinarith
    linarith
  -- Regime 3: `b * c ^ 2 < 4 * D` and `D < b`:
  -- We prove `2 * b * c + K ≥ 0`, hence if `K < 0`, `K^2 ≤ 4 b^2 c^2 < 16 b D`,
  -- so `2 b x^2 + K x + 2 D ≥ 0` for all `x > 0`!
  push Not at h1 h2
  by_cases hK : 0 ≤ K
  · have : 0 ≤ 2 * b * x := by positivity
    have : 0 ≤ 2 * D / x := div_nonneg (by linarith) (le_of_lt hxpos)
    linarith
  push Not at hK
  -- Prove `5 * (2 * b * c + K) ≥ 6 * (b - D) ≥ 0`!
  have h2bcK : 0 ≤ 2 * b * c + K := by
    have hR : 0 ≤ (10 + 6 * c) * b ^ 2 + (25 * c - 6 * c ^ 2 - 37) * b +
        (5 * c ^ 2 - 19 * c + 20) := by
      by_cases hc07 : c ≤ 7 / 10
      · -- Decreasing on `[0, c]`, minimized at `b = c`
        let d := c - b
        have hd0 : 0 ≤ d := by linarith
        have hbase : 0 ≤ 40 * c ^ 2 - 56 * c + 20 := by
          have : 40 * c ^ 2 - 56 * c + 20 = 40 * (c - 7 / 10) ^ 2 + 2 / 5 := by ring
          nlinarith
        have hslope : 0 ≤ 37 - 45 * c - 6 * c ^ 2 := by nlinarith
        have hid : (10 + 6 * c) * b ^ 2 + (25 * c - 6 * c ^ 2 - 37) * b +
            (5 * c ^ 2 - 19 * c + 20) =
            (40 * c ^ 2 - 56 * c + 20) + (10 + 6 * c) * d ^ 2 +
            d * (37 - 45 * c - 6 * c ^ 2) := by dsimp only [d]; ring
        rw [hid]
        nlinarith [sq_nonneg d, mul_nonneg hd0 hslope]
      · -- On `(0.7, 2]`, discriminant in `b` is `≤ 0`!
        push Not at hc07
        have hdisc : (25 * c - 6 * c ^ 2 - 37) ^ 2 ≤
            4 * (10 + 6 * c) * (5 * c ^ 2 - 19 * c + 20) := by
          have hid : 4 * (10 + 6 * c) * (5 * c ^ 2 - 19 * c + 20) -
              (25 * c - 6 * c ^ 2 - 37) ^ 2 =
              -36 * c ^ 4 + 420 * c ^ 3 - 1325 * c ^ 2 + 1570 * c - 569 := by ring
          rw [← sub_nonneg, hid]
          exact petersen_R_disc_nonneg hc07 hc2
        have hcomp : 4 * (10 + 6 * c) * ((10 + 6 * c) * b ^ 2 + (25 * c - 6 * c ^ 2 - 37) * b +
            (5 * c ^ 2 - 19 * c + 20)) =
            (2 * (10 + 6 * c) * b + (25 * c - 6 * c ^ 2 - 37)) ^ 2 +
            (4 * (10 + 6 * c) * (5 * c ^ 2 - 19 * c + 20) -
              (25 * c - 6 * c ^ 2 - 37) ^ 2) := by ring
        have h4pos : 0 < 4 * (10 + 6 * c) := by linarith
        have hsq_nn : 0 ≤ (2 * (10 + 6 * c) * b + (25 * c - 6 * c ^ 2 - 37)) ^ 2 := sq_nonneg _
        have hmul_nn : 0 ≤ 4 * (10 + 6 * c) * ((10 + 6 * c) * b ^ 2 +
            (25 * c - 6 * c ^ 2 - 37) * b + (5 * c ^ 2 - 19 * c + 20)) := by linarith
        exact nonneg_of_mul_nonneg_right hmul_nn h4pos
    have hid : 5 * (2 * b * c + K) =
        ((10 + 6 * c) * b ^ 2 + (25 * c - 6 * c ^ 2 - 37) * b + (5 * c ^ 2 - 19 * c + 20)) +
        6 * (b - D) := by dsimp only [K, D]; ring
    linarith
  -- Now `0 < -K ≤ 2 b c`, so `K^2 ≤ 4 b^2 c^2 < 16 b D`!
  have hK2 : K ^ 2 ≤ 16 * b * D := by
    have h1 : K ^ 2 ≤ (2 * b * c) ^ 2 := by nlinarith
    have h2 : (2 * b * c) ^ 2 = 4 * b * (b * c ^ 2) := by ring
    nlinarith
  have hbpos : 0 < b := lt_of_le_of_lt hD0 h1
  have hcomp : 8 * b * x * (2 * b * x + K + 2 * D / x) =
      (4 * b * x + K) ^ 2 + (16 * b * D - K ^ 2) := by field_simp; ring
  have h8bx : 0 < 8 * b * x := by positivity
  nlinarith [sq_nonneg (4 * b * x + K)]

/-- Branch B (`x < 1`): `P ≥ 0` unconditionally for all `0 ≤ a ≤ b ≤ c ≤ 2x`,
`x^2 + a*c ≥ 1`, `c > 0`. -/
private lemma petersen_branchB_nonneg
    {x a b c : ℝ} (hxpos : 0 < x) (hx1 : x ≤ 1) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcpos : 0 < c) (hc2x : c ≤ 2 * x) (hxac : 1 ≤ x ^ 2 + a * c) :
    0 ≤ 2 * b * x + (b + c) * (a + b + c - 5) + 4 +
      (b + c - 2 * a) * max 0 ((1 - b * c) / x) +
      (c - b) * max 0 ((1 - a * c) / x) := by
  have hc2 : c ≤ 2 := by linarith
  -- Case B1: `1 ≤ a*c`
  by_cases hac : 1 ≤ a * c
  · have hc1 : 1 ≤ c := by nlinarith
    have hb_lo : 1 ≤ b * c := by nlinarith
    have ha_lo : 1 / c ≤ a := by rw [div_le_iff₀ hcpos]; linarith
    have h1 := petersen_B1_nonneg hc1 hc2 hb_lo
    have h2 : 0 ≤ (b + c - 2 * a) * max 0 ((1 - b * c) / x) :=
      mul_nonneg (by linarith) (le_max_left _ _)
    have h3 : 0 ≤ (c - b) * max 0 ((1 - a * c) / x) :=
      mul_nonneg (by linarith) (le_max_left _ _)
    have h4 : b * c ≤ 2 * b * x := by nlinarith
    have h5 : (b + c) * (1 / c + b + c - 5) ≤ (b + c) * (a + b + c - 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  push Not at hac
  have ha_lo : (1 - x ^ 2) / c ≤ a := by rw [div_le_iff₀ hcpos]; linarith
  have hmax3 : (1 - a * c) / x ≤ max 0 ((1 - a * c) / x) := le_max_right _ _
  -- Case B2: `a*c < 1 ≤ b*c`
  by_cases hbc1 : 1 ≤ b * c
  · have hc1 : 1 ≤ c := by nlinarith
    have h2 : 0 ≤ (b + c - 2 * a) * max 0 ((1 - b * c) / x) :=
      mul_nonneg (by linarith) (le_max_left _ _)
    suffices hP : 0 ≤ 2 * b * x + (b + c) * (a + b + c - 5) + 4 +
        (c - b) * ((1 - a * c) / x) by nlinarith
    -- Linear in `a ∈ [(1-x^2)/c, 1/c]`: check both endpoints!
    let a0 := (1 - x ^ 2) / c
    let a1 := 1 / c
    have ha_le : a ≤ a1 := by dsimp [a1]; rw [le_div_iff₀ hcpos]; linarith
    have h_at_a0 : 0 ≤ 2 * b * x + (b + c) * (a0 + b + c - 5) + 4 +
        (c - b) * ((1 - a0 * c) / x) := by
      have hid : 2 * b * x + (b + c) * (a0 + b + c - 5) + 4 + (c - b) * ((1 - a0 * c) / x) =
          (b + c) * (x + (1 - x ^ 2) / c + b + c - 5) + 4 := by
        dsimp only [a0]; field_simp; ring
      rw [hid]
      exact petersen_B2_nonneg hx1 hcpos hc2x (by linarith)
    have h_at_a1 : 0 ≤ 2 * b * x + (b + c) * (a1 + b + c - 5) + 4 +
        (c - b) * ((1 - a1 * c) / x) := by
      have hid : 2 * b * x + (b + c) * (a1 + b + c - 5) + 4 + (c - b) * ((1 - a1 * c) / x) =
          2 * b * x + (b + c) * (1 / c + b + c - 5) + 4 := by
        dsimp only [a1]; field_simp; ring
      rw [hid]
      have hB1 := petersen_B1_nonneg hc1 hc2 hbc1
      nlinarith
    have hden : 0 < a1 - a0 := by
      have : a1 - a0 = x ^ 2 / c := by dsimp [a0, a1]; ring
      rw [this]; positivity
    let t := (a - a0) / (a1 - a0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hcomb : 2 * b * x + (b + c) * (a + b + c - 5) + 4 + (c - b) * ((1 - a * c) / x) =
        (1 - t) * (2 * b * x + (b + c) * (a0 + b + c - 5) + 4 + (c - b) * ((1 - a0 * c) / x)) +
        t * (2 * b * x + (b + c) * (a1 + b + c - 5) + 4 + (c - b) * ((1 - a1 * c) / x)) := by
      dsimp only [t]; field_simp; ring
    rw [hcomb]; nlinarith
  -- Case B3: `a*c ≤ b*c < 1`
  push Not at hbc1
  have hmax2 : (1 - b * c) / x ≤ max 0 ((1 - b * c) / x) := le_max_right _ _
  suffices hP : 0 ≤ 2 * b * x + (b + c) * (a + b + c - 5) + 4 +
      (b + c - 2 * a) * ((1 - b * c) / x) + (c - b) * ((1 - a * c) / x) by
    nlinarith
  -- Linear in `a ∈ [(1-x^2)/c, b]`: check both endpoints!
  let a0 := (1 - x ^ 2) / c
  have ha0_le_a : a0 ≤ a := ha_lo
  have h_at_a0 : 0 ≤ 2 * b * x + (b + c) * (a0 + b + c - 5) + 4 +
      (b + c - 2 * a0) * ((1 - b * c) / x) + (c - b) * ((1 - a0 * c) / x) := by
    have hB2 := petersen_B2_nonneg (x := x) (b := b) (c := c) hx1 hcpos hc2x (by linarith)
    have hterm : 0 ≤ (b + c - 2 * a0) * ((1 - b * c) / x) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (le_of_lt hxpos))
    have hid : 2 * b * x + (b + c) * (a0 + b + c - 5) + 4 +
        (b + c - 2 * a0) * ((1 - b * c) / x) + (c - b) * ((1 - a0 * c) / x) =
        ((b + c) * (x + (1 - x ^ 2) / c + b + c - 5) + 4) +
        (b + c - 2 * a0) * ((1 - b * c) / x) := by
      dsimp only [a0]; field_simp; ring
    linarith
  have h_at_b : 0 ≤ 2 * b * x + (b + c) * (b + b + c - 5) + 4 +
      (b + c - 2 * b) * ((1 - b * c) / x) + (c - b) * ((1 - b * c) / x) := by
    have hid : 2 * b * x + (b + c) * (b + b + c - 5) + 4 +
        (b + c - 2 * b) * ((1 - b * c) / x) + (c - b) * ((1 - b * c) / x) =
        2 * b * x + ((b + c) * (2 * b + c - 5) + 4) + 2 * (c - b) * (1 - b * c) / x := by
      field_simp; ring
    rw [hid]
    exact petersen_B3_hi_nonneg hxpos hx1 hcpos hc2x (by linarith) hbc (le_of_lt hbc1)
  by_cases heq : b = a0
  · have haeq : a = a0 := by linarith
    rw [haeq]; exact h_at_a0
  · have hden : 0 < b - a0 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr heq))
    let t := (a - a0) / (b - a0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hcomb : 2 * b * x + (b + c) * (a + b + c - 5) + 4 +
        (b + c - 2 * a) * ((1 - b * c) / x) + (c - b) * ((1 - a * c) / x) =
        (1 - t) * (2 * b * x + (b + c) * (a0 + b + c - 5) + 4 +
          (b + c - 2 * a0) * ((1 - b * c) / x) + (c - b) * ((1 - a0 * c) / x)) +
        t * (2 * b * x + (b + c) * (b + b + c - 5) + 4 +
          (b + c - 2 * b) * ((1 - b * c) / x) + (c - b) * ((1 - b * c) / x)) := by
      dsimp only [t]; field_simp; ring
    rw [hcomb]; nlinarith

/-- Normalized impossibility lemma (`S = 5`, strict `> 2, > 1, > 1`):
unifies Branch A (`x ≥ 1`) and Branch B (`x < 1`). -/
private lemma petersen_normalized_impossible
    {x a b c v2 v3 v4 : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc2x : c ≤ 2 * x)
    (hv20 : 0 ≤ v2) (hv30 : 0 ≤ v3) (_hv40 : 0 ≤ v4)
    (hv2x : v2 ≤ x) (hv3x : v3 ≤ x) (hv4x : v4 ≤ x)
    (hsum : x + a + b + c + v2 + v3 + v4 = 5)
    (hI : 2 < a * v2 + b * v3 + c * v4)
    (hII : 1 < x * v2 + b * c)
    (hIII : 1 < x * v3 + a * c) : False := by
  have hcpos : 0 < c := by nlinarith
  have hxpos : 0 < x := by linarith
  let l2 := max 0 ((1 - b * c) / x)
  let l3 := max 0 ((1 - a * c) / x)
  have hl2 : l2 ≤ v2 := max_le hv20 (by rw [div_le_iff₀ hxpos]; linarith)
  have hl3 : l3 ≤ v3 := max_le hv30 (by rw [div_le_iff₀ hxpos]; linarith)
  -- (LB1): `c * (v2 + v3 + v4) > 2 + (c - a) * l2 + (c - b) * l3`
  have hLB1 : 2 + (c - a) * l2 + (c - b) * l3 < c * (v2 + v3 + v4) := by
    have hid : c * (v2 + v3 + v4) = (a * v2 + b * v3 + c * v4) +
        (c - a) * v2 + (c - b) * v3 := by ring
    nlinarith
  -- (LB2): `b * (v2 + v3 + v4) > 2 - (c - b) * x + (b - a) * l2`
  have hLB2 : 2 - (c - b) * x + (b - a) * l2 < b * (v2 + v3 + v4) := by
    have hid : b * (v2 + v3 + v4) = (a * v2 + b * v3 + c * v4) - (c - b) * v4 +
        (b - a) * v2 := by ring
    nlinarith
  by_cases hx1 : 1 ≤ x
  · -- Branch A (`x ≥ 1`): `S_1 ≥ 5`, contradicting `S = 5 < S_1`!
    have hA := petersen_branchA_ge_five hx1 ha0 hab hbc hcpos hc2x
    have hV_gt : 2 / c + ((c - a) / c) * l2 + ((c - b) / c) * l3 < v2 + v3 + v4 := by
      have hid : (2 / c + ((c - a) / c) * l2 + ((c - b) / c) * l3) * c =
          2 + (c - a) * l2 + (c - b) * l3 := by field_simp
      nlinarith
    dsimp only [l2, l3] at hV_gt
    linarith
  · -- Branch B (`x < 1`): `(LB1) + (LB2)` contradicts `P ≥ 0`!
    push Not at hx1
    have hxac : 1 ≤ x ^ 2 + a * c := by nlinarith
    have hB := petersen_branchB_nonneg hxpos (le_of_lt hx1) ha0 hab hbc hcpos hc2x hxac
    have hadd : 4 - (c - b) * x + (b + c - 2 * a) * l2 + (c - b) * l3 <
        (b + c) * (v2 + v3 + v4) := by linarith
    have hsub : v2 + v3 + v4 = 5 - x - a - b - c := by linarith
    rw [hsub] at hadd
    have hP_neg : 2 * b * x + (b + c) * (a + b + c - 5) + 4 +
        (b + c - 2 * a) * l2 + (c - b) * l3 < 0 := by linarith
    dsimp only [l2, l3] at hP_neg
    linarith

/-- Homogeneous 7-variable core theorem (`25 t ≤ S^2`):
for all `0 ≤ a ≤ b ≤ c ≤ 2x`, `0 ≤ v_i ≤ x`, if `2 t ≤ a v_2 + b v_3 + c v_4`,
`t ≤ x v_2 + b c`, `t ≤ x v_3 + a c`, then `25 t ≤ (x + a + b + c + v_2 + v_3 + v_4)^2`. -/
theorem petersen_ordered_seven_var_bound
    {x a b c v2 v3 v4 t : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc2x : c ≤ 2 * x)
    (hv20 : 0 ≤ v2) (hv30 : 0 ≤ v3) (hv40 : 0 ≤ v4)
    (hv2x : v2 ≤ x) (hv3x : v3 ≤ x) (hv4x : v4 ≤ x)
    (hI : 2 * t ≤ a * v2 + b * v3 + c * v4)
    (hII : t ≤ x * v2 + b * c)
    (hIII : t ≤ x * v3 + a * c) :
    25 * t ≤ (x + a + b + c + v2 + v3 + v4) ^ 2 := by
  by_contra hlt
  push Not at hlt
  let S := x + a + b + c + v2 + v3 + v4
  have hx0 : 0 ≤ x := by linarith
  have hS0 : 0 ≤ S := by dsimp [S]; linarith
  have hSpos : 0 < S := by
    by_contra hle
    have hSeq : S = 0 := le_antisymm (not_lt.mp hle) hS0
    have : x = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ v2 = 0 ∧ v3 = 0 ∧ v4 = 0 := by
      dsimp [S] at hSeq; constructor <;> [skip; constructor <;> [skip; constructor <;>
        [skip; constructor <;> [skip; constructor <;> [skip; constructor]]]]] <;> linarith
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    nlinarith
  let s := S / 5
  have hspos : 0 < s := by dsimp [s]; linarith
  have hts : s ^ 2 < t := by dsimp [s, S]; nlinarith
  exact petersen_normalized_impossible
    (x := x / s) (a := a / s) (b := b / s) (c := c / s)
    (v2 := v2 / s) (v3 := v3 / s) (v4 := v4 / s)
    (div_nonneg ha0 (le_of_lt hspos))
    (div_le_div_of_nonneg_right hab (le_of_lt hspos))
    (div_le_div_of_nonneg_right hbc (le_of_lt hspos))
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hc2x (le_of_lt hspos))
    (div_nonneg hv20 (le_of_lt hspos))
    (div_nonneg hv30 (le_of_lt hspos))
    (div_nonneg hv40 (le_of_lt hspos))
    (div_le_div_of_nonneg_right hv2x (le_of_lt hspos))
    (div_le_div_of_nonneg_right hv3x (le_of_lt hspos))
    (div_le_div_of_nonneg_right hv4x (le_of_lt hspos))
    (by have hS_ne : S ≠ 0 := ne_of_gt hSpos
        dsimp only [s]; field_simp [hS_ne]; dsimp only [S])
    (by have : (a / s) * (v2 / s) + (b / s) * (v3 / s) + (c / s) * (v4 / s) =
          (a * v2 + b * v3 + c * v4) / s ^ 2 := by field_simp
        rw [this, lt_div_iff₀ (by positivity)]; linarith)
    (by have : (x / s) * (v2 / s) + (b / s) * (c / s) = (x * v2 + b * c) / s ^ 2 := by field_simp
        rw [this, lt_div_iff₀ (by positivity)]; linarith)
    (by have : (x / s) * (v3 / s) + (a / s) * (c / s) = (x * v3 + a * c) / s ^ 2 := by field_simp
        rw [this, lt_div_iff₀ (by positivity)]; linarith)

/-- Core Kneser `KG(5, 2)` 10-variable bound when `x` is the heaviest of the 10 edges
of `K_5`. Groups `u_i = a_i + b_i ≤ 2x`, sorts `(u_2, u_3, u_4)`, and applies
`petersen_ordered_seven_var_bound`. -/
theorem petersen_k5_core_bound
    {x a2 a3 a4 b2 b3 b4 v2 v3 v4 t : ℝ}
    (ha20 : 0 ≤ a2) (ha30 : 0 ≤ a3) (ha40 : 0 ≤ a4)
    (hb20 : 0 ≤ b2) (hb30 : 0 ≤ b3) (hb40 : 0 ≤ b4)
    (hv20 : 0 ≤ v2) (hv30 : 0 ≤ v3) (hv40 : 0 ≤ v4)
    (ha2x : a2 ≤ x) (ha3x : a3 ≤ x) (ha4x : a4 ≤ x)
    (hb2x : b2 ≤ x) (hb3x : b3 ≤ x) (hb4x : b4 ≤ x)
    (hv2x : v2 ≤ x) (hv3x : v3 ≤ x) (hv4x : v4 ≤ x)
    (hc0 : t ≤ b2 * v2 + b3 * v3 + b4 * v4)
    (hc1 : t ≤ a2 * v2 + a3 * v3 + a4 * v4)
    (hc2 : t ≤ x * v2 + a3 * b4 + a4 * b3)
    (hc3 : t ≤ x * v3 + a2 * b4 + a4 * b2)
    (hc4 : t ≤ x * v4 + a2 * b3 + a3 * b2) :
    25 * t ≤ (x + a2 + a3 + a4 + b2 + b3 + b4 + v2 + v3 + v4) ^ 2 := by
  let u2 := a2 + b2
  let u3 := a3 + b3
  let u4 := a4 + b4
  have hu20 : 0 ≤ u2 := by dsimp [u2]; linarith
  have hu30 : 0 ≤ u3 := by dsimp [u3]; linarith
  have hu40 : 0 ≤ u4 := by dsimp [u4]; linarith
  have hu2x : u2 ≤ 2 * x := by dsimp [u2]; linarith
  have hu3x : u3 ≤ 2 * x := by dsimp [u3]; linarith
  have hu4x : u4 ≤ 2 * x := by dsimp [u4]; linarith
  have hsum : x + u2 + u3 + u4 + v2 + v3 + v4 =
      x + a2 + a3 + a4 + b2 + b3 + b4 + v2 + v3 + v4 := by dsimp [u2, u3, u4]; ring
  have hI : 2 * t ≤ u2 * v2 + u3 * v3 + u4 * v4 := by
    dsimp [u2, u3, u4]; linarith
  have hII : t ≤ x * v2 + u3 * u4 := by
    have : a3 * b4 + a4 * b3 ≤ u3 * u4 := by dsimp [u3, u4]; nlinarith
    linarith
  have hIII : t ≤ x * v3 + u2 * u4 := by
    have : a2 * b4 + a4 * b2 ≤ u2 * u4 := by dsimp [u2, u4]; nlinarith
    linarith
  have hIV : t ≤ x * v4 + u2 * u3 := by
    have : a2 * b3 + a3 * b2 ≤ u2 * u3 := by dsimp [u2, u3]; nlinarith
    linarith
  -- Sort `(u2, u3, u4)` into ascending order (6 permutations)
  rw [← hsum]
  rcases le_total u2 u3 with h23 | h32
  · rcases le_total u3 u4 with h34 | h43
    · exact petersen_ordered_seven_var_bound hu20 h23 h34 hu4x hv20 hv30 hv40 hv2x hv3x hv4x
        hI hII hIII
    · rcases le_total u2 u4 with h24 | h42
      · have := petersen_ordered_seven_var_bound hu20 h24 h43 hu3x hv20 hv40 hv30 hv2x hv4x hv3x
          (by linarith) (by linarith) (by linarith)
        have heq : x + u2 + u4 + u3 + v2 + v4 + v3 = x + u2 + u3 + u4 + v2 + v3 + v4 := by ring
        rwa [heq] at this
      · have := petersen_ordered_seven_var_bound hu40 h42 h23 hu3x hv40 hv20 hv30 hv4x hv2x hv3x
          (by linarith) (by linarith) (by linarith)
        have heq : x + u4 + u2 + u3 + v4 + v2 + v3 = x + u2 + u3 + u4 + v2 + v3 + v4 := by ring
        rwa [heq] at this
  · rcases le_total u2 u4 with h24 | h42
    · have := petersen_ordered_seven_var_bound hu30 h32 h24 hu4x hv30 hv20 hv40 hv3x hv2x hv4x
        (by linarith) (by linarith) (by linarith)
      have heq : x + u3 + u2 + u4 + v3 + v2 + v4 = x + u2 + u3 + u4 + v2 + v3 + v4 := by ring
      rwa [heq] at this
    · rcases le_total u3 u4 with h34 | h43
      · have := petersen_ordered_seven_var_bound hu30 h34 h42 hu2x hv30 hv40 hv20 hv3x hv4x hv2x
          (by linarith) (by linarith) (by linarith)
        have heq : x + u3 + u4 + u2 + v3 + v4 + v2 = x + u2 + u3 + u4 + v2 + v3 + v4 := by ring
        rwa [heq] at this
      · have := petersen_ordered_seven_var_bound hu40 h43 h32 hu2x hv40 hv30 hv20 hv4x hv3x hv2x
          (by linarith) (by linarith) (by linarith)
        have heq : x + u4 + u3 + u2 + v4 + v3 + v2 = x + u2 + u3 + u4 + v2 + v3 + v4 := by ring
        rwa [heq] at this

/-- **Weighted Petersen 5-Cut Theorem**:
For ANY nonnegative vertex weights `w : Fin 10 → ℝ` on the Petersen graph,
at least one of its 5 disjoint minimum cuts has uncut weight at most `(∑ w_i)^2 / 25`. -/
theorem petersen_weighted_five_cuts_bound (w : Fin 10 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ j : Fin 5,
      (match j.val with
      | 0 => w 0 * w 1 + w 7 * w 9 + w 3 * w 8
      | 1 => w 5 * w 7 + w 1 * w 6 + w 3 * w 4
      | 2 => w 0 * w 5 + w 2 * w 3 + w 9 * w 6
      | 3 => w 6 * w 8 + w 2 * w 7 + w 4 * w 0
      | _ => w 1 * w 2 + w 8 * w 5 + w 4 * w 9) ≤ (∑ i : Fin 10, w i) ^ 2 / 25 := by
  let c0 := w 0 * w 1 + w 7 * w 9 + w 3 * w 8
  let c1 := w 5 * w 7 + w 1 * w 6 + w 3 * w 4
  let c2 := w 0 * w 5 + w 2 * w 3 + w 9 * w 6
  let c3 := w 6 * w 8 + w 2 * w 7 + w 4 * w 0
  let c4 := w 1 * w 2 + w 8 * w 5 + w 4 * w 9
  let t := min (min (min (min c0 c1) c2) c3) c4
  have ht0 : t ≤ c0 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
    (le_trans (min_le_left _ _) (min_le_left _ _)))
  have ht1 : t ≤ c1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
    (le_trans (min_le_left _ _) (min_le_right _ _)))
  have ht2 : t ≤ c2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht3 : t ≤ c3 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht4 : t ≤ c4 := min_le_right _ _
  have hsum : (∑ i : Fin 10, w i) =
      w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by
    simp [Fin.sum_univ_succ]; ring
  -- Pick `iMax : Fin 10` maximizing `w` on `Finset.univ`
  obtain ⟨iMax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 10)) w
    ⟨0, Finset.mem_univ 0⟩
  have h25t : 25 * t ≤ (∑ i : Fin 10, w i) ^ 2 := by
    rw [hsum]
    -- Kneser `KG(5, 2)` correspondence (vertex `u` ↔ edge `{p, q}` of `K_5` missing from cuts `p, q`):
    -- `2 ↔ {0,1}`, `4 ↔ {0,2}`, `5 ↔ {0,3}`, `6 ↔ {0,4}`,
    -- `8 ↔ {1,2}`, `9 ↔ {1,3}`, `0 ↔ {1,4}`,
    -- `1 ↔ {2,3}`, `7 ↔ {2,4}`, `3 ↔ {3,4}`.
    fin_cases iMax
    · -- `w 0` (`{1,4}`) is max: map `(1,4,0,2,3)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 0) (a2 := w 2) (a3 := w 8) (a4 := w 9) (b2 := w 6) (b3 := w 7) (b4 := w 3)
        (v2 := w 1) (v3 := w 5) (v4 := w 4) (t := t)
        (hw 2) (hw 8) (hw 9) (hw 6) (hw 7) (hw 3) (hw 1) (hw 5) (hw 4)
        (hmax 2 (Finset.mem_univ _)) (hmax 8 (Finset.mem_univ _)) (hmax 9 (Finset.mem_univ _))
        (hmax 6 (Finset.mem_univ _)) (hmax 7 (Finset.mem_univ _)) (hmax 3 (Finset.mem_univ _))
        (hmax 1 (Finset.mem_univ _)) (hmax 5 (Finset.mem_univ _)) (hmax 4 (Finset.mem_univ _))
        (by dsimp [c1] at ht1; linarith) (by dsimp [c4] at ht4; linarith)
        (by dsimp [c0] at ht0; linarith) (by dsimp [c2] at ht2; linarith)
        (by dsimp [c3] at ht3; linarith)
      have hs : w 0 + w 2 + w 8 + w 9 + w 6 + w 7 + w 3 + w 1 + w 5 + w 4 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 1` (`{2,3}`) is max: map `(2,3,0,1,4)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 1) (a2 := w 4) (a3 := w 8) (a4 := w 7) (b2 := w 5) (b3 := w 9) (b4 := w 3)
        (v2 := w 0) (v3 := w 6) (v4 := w 2) (t := t)
        (hw 4) (hw 8) (hw 7) (hw 5) (hw 9) (hw 3) (hw 0) (hw 6) (hw 2)
        (hmax 4 (Finset.mem_univ _)) (hmax 8 (Finset.mem_univ _)) (hmax 7 (Finset.mem_univ _))
        (hmax 5 (Finset.mem_univ _)) (hmax 9 (Finset.mem_univ _)) (hmax 3 (Finset.mem_univ _))
        (hmax 0 (Finset.mem_univ _)) (hmax 6 (Finset.mem_univ _)) (hmax 2 (Finset.mem_univ _))
        (by dsimp [c2] at ht2; linarith) (by dsimp [c3] at ht3; linarith)
        (by dsimp [c0] at ht0; linarith) (by dsimp [c1] at ht1; linarith)
        (by dsimp [c4] at ht4; linarith)
      have hs : w 1 + w 4 + w 8 + w 7 + w 5 + w 9 + w 3 + w 0 + w 6 + w 2 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 2` (`{0,1}`) is max: identity map `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 2) (a2 := w 4) (a3 := w 5) (a4 := w 6) (b2 := w 8) (b3 := w 9) (b4 := w 0)
        (v2 := w 3) (v3 := w 7) (v4 := w 1) (t := t)
        (hw 4) (hw 5) (hw 6) (hw 8) (hw 9) (hw 0) (hw 3) (hw 7) (hw 1)
        (hmax 4 (Finset.mem_univ _)) (hmax 5 (Finset.mem_univ _)) (hmax 6 (Finset.mem_univ _))
        (hmax 8 (Finset.mem_univ _)) (hmax 9 (Finset.mem_univ _)) (hmax 0 (Finset.mem_univ _))
        (hmax 3 (Finset.mem_univ _)) (hmax 7 (Finset.mem_univ _)) (hmax 1 (Finset.mem_univ _))
        (by dsimp [c0] at ht0; linarith) (by dsimp [c1] at ht1; linarith)
        (by dsimp [c2] at ht2; linarith) (by dsimp [c3] at ht3; linarith)
        (by dsimp [c4] at ht4; linarith)
      have hs : w 2 + w 4 + w 5 + w 6 + w 8 + w 9 + w 0 + w 3 + w 7 + w 1 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 3` (`{3,4}`) is max: map `(3,4,0,1,2)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 3) (a2 := w 5) (a3 := w 9) (a4 := w 1) (b2 := w 6) (b3 := w 0) (b4 := w 7)
        (v2 := w 8) (v3 := w 4) (v4 := w 2) (t := t)
        (hw 5) (hw 9) (hw 1) (hw 6) (hw 0) (hw 7) (hw 8) (hw 4) (hw 2)
        (hmax 5 (Finset.mem_univ _)) (hmax 9 (Finset.mem_univ _)) (hmax 1 (Finset.mem_univ _))
        (hmax 6 (Finset.mem_univ _)) (hmax 0 (Finset.mem_univ _)) (hmax 7 (Finset.mem_univ _))
        (hmax 8 (Finset.mem_univ _)) (hmax 4 (Finset.mem_univ _)) (hmax 2 (Finset.mem_univ _))
        (by dsimp [c3] at ht3; linarith) (by dsimp [c4] at ht4; linarith)
        (by dsimp [c0] at ht0; linarith) (by dsimp [c1] at ht1; linarith)
        (by dsimp [c2] at ht2; linarith)
      have hs : w 3 + w 5 + w 9 + w 1 + w 6 + w 0 + w 7 + w 8 + w 4 + w 2 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 4` (`{0,2}`) is max: map `(0,2,1,3,4)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 4) (a2 := w 2) (a3 := w 5) (a4 := w 6) (b2 := w 8) (b3 := w 1) (b4 := w 7)
        (v2 := w 3) (v3 := w 0) (v4 := w 9) (t := t)
        (hw 2) (hw 5) (hw 6) (hw 8) (hw 1) (hw 7) (hw 3) (hw 0) (hw 9)
        (hmax 2 (Finset.mem_univ _)) (hmax 5 (Finset.mem_univ _)) (hmax 6 (Finset.mem_univ _))
        (hmax 8 (Finset.mem_univ _)) (hmax 1 (Finset.mem_univ _)) (hmax 7 (Finset.mem_univ _))
        (hmax 3 (Finset.mem_univ _)) (hmax 0 (Finset.mem_univ _)) (hmax 9 (Finset.mem_univ _))
        (by dsimp [c0] at ht0; linarith) (by dsimp [c2] at ht2; linarith)
        (by dsimp [c1] at ht1; linarith) (by dsimp [c3] at ht3; linarith)
        (by dsimp [c4] at ht4; linarith)
      have hs : w 4 + w 2 + w 5 + w 6 + w 8 + w 1 + w 7 + w 3 + w 0 + w 9 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 5` (`{0,3}`) is max: map `(0,3,1,2,4)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 5) (a2 := w 2) (a3 := w 4) (a4 := w 6) (b2 := w 9) (b3 := w 1) (b4 := w 3)
        (v2 := w 7) (v3 := w 0) (v4 := w 8) (t := t)
        (hw 2) (hw 4) (hw 6) (hw 9) (hw 1) (hw 3) (hw 7) (hw 0) (hw 8)
        (hmax 2 (Finset.mem_univ _)) (hmax 4 (Finset.mem_univ _)) (hmax 6 (Finset.mem_univ _))
        (hmax 9 (Finset.mem_univ _)) (hmax 1 (Finset.mem_univ _)) (hmax 3 (Finset.mem_univ _))
        (hmax 7 (Finset.mem_univ _)) (hmax 0 (Finset.mem_univ _)) (hmax 8 (Finset.mem_univ _))
        (by dsimp [c0] at ht0; linarith) (by dsimp [c3] at ht3; linarith)
        (by dsimp [c1] at ht1; linarith) (by dsimp [c2] at ht2; linarith)
        (by dsimp [c4] at ht4; linarith)
      have hs : w 5 + w 2 + w 4 + w 6 + w 9 + w 1 + w 3 + w 7 + w 0 + w 8 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 6` (`{0,4}`) is max: map `(0,4,1,2,3)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 6) (a2 := w 2) (a3 := w 4) (a4 := w 5) (b2 := w 0) (b3 := w 7) (b4 := w 3)
        (v2 := w 1) (v3 := w 9) (v4 := w 8) (t := t)
        (hw 2) (hw 4) (hw 5) (hw 0) (hw 7) (hw 3) (hw 1) (hw 9) (hw 8)
        (hmax 2 (Finset.mem_univ _)) (hmax 4 (Finset.mem_univ _)) (hmax 5 (Finset.mem_univ _))
        (hmax 0 (Finset.mem_univ _)) (hmax 7 (Finset.mem_univ _)) (hmax 3 (Finset.mem_univ _))
        (hmax 1 (Finset.mem_univ _)) (hmax 9 (Finset.mem_univ _)) (hmax 8 (Finset.mem_univ _))
        (by dsimp [c0] at ht0; linarith) (by dsimp [c4] at ht4; linarith)
        (by dsimp [c1] at ht1; linarith) (by dsimp [c2] at ht2; linarith)
        (by dsimp [c3] at ht3; linarith)
      have hs : w 6 + w 2 + w 4 + w 5 + w 0 + w 7 + w 3 + w 1 + w 9 + w 8 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 7` (`{2,4}`) is max: map `(2,4,0,1,3)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 7) (a2 := w 4) (a3 := w 8) (a4 := w 1) (b2 := w 6) (b3 := w 0) (b4 := w 3)
        (v2 := w 9) (v3 := w 5) (v4 := w 2) (t := t)
        (hw 4) (hw 8) (hw 1) (hw 6) (hw 0) (hw 3) (hw 9) (hw 5) (hw 2)
        (hmax 4 (Finset.mem_univ _)) (hmax 8 (Finset.mem_univ _)) (hmax 1 (Finset.mem_univ _))
        (hmax 6 (Finset.mem_univ _)) (hmax 0 (Finset.mem_univ _)) (hmax 3 (Finset.mem_univ _))
        (hmax 9 (Finset.mem_univ _)) (hmax 5 (Finset.mem_univ _)) (hmax 2 (Finset.mem_univ _))
        (by dsimp [c2] at ht2; linarith) (by dsimp [c4] at ht4; linarith)
        (by dsimp [c0] at ht0; linarith) (by dsimp [c1] at ht1; linarith)
        (by dsimp [c3] at ht3; linarith)
      have hs : w 7 + w 4 + w 8 + w 1 + w 6 + w 0 + w 3 + w 9 + w 5 + w 2 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 8` (`{1,2}`) is max: map `(1,2,0,3,4)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 8) (a2 := w 2) (a3 := w 9) (a4 := w 0) (b2 := w 4) (b3 := w 1) (b4 := w 7)
        (v2 := w 3) (v3 := w 6) (v4 := w 5) (t := t)
        (hw 2) (hw 9) (hw 0) (hw 4) (hw 1) (hw 7) (hw 3) (hw 6) (hw 5)
        (hmax 2 (Finset.mem_univ _)) (hmax 9 (Finset.mem_univ _)) (hmax 0 (Finset.mem_univ _))
        (hmax 4 (Finset.mem_univ _)) (hmax 1 (Finset.mem_univ _)) (hmax 7 (Finset.mem_univ _))
        (hmax 3 (Finset.mem_univ _)) (hmax 6 (Finset.mem_univ _)) (hmax 5 (Finset.mem_univ _))
        (by dsimp [c1] at ht1; linarith) (by dsimp [c2] at ht2; linarith)
        (by dsimp [c0] at ht0; linarith) (by dsimp [c3] at ht3; linarith)
        (by dsimp [c4] at ht4; linarith)
      have hs : w 8 + w 2 + w 9 + w 0 + w 4 + w 1 + w 7 + w 3 + w 6 + w 5 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
    · -- `w 9` (`{1,3}`) is max: map `(1,3,0,2,4)` to `(0,1,2,3,4)`
      have h := petersen_k5_core_bound
        (x := w 9) (a2 := w 2) (a3 := w 8) (a4 := w 0) (b2 := w 5) (b3 := w 1) (b4 := w 3)
        (v2 := w 7) (v3 := w 6) (v4 := w 4) (t := t)
        (hw 2) (hw 8) (hw 0) (hw 5) (hw 1) (hw 3) (hw 7) (hw 6) (hw 4)
        (hmax 2 (Finset.mem_univ _)) (hmax 8 (Finset.mem_univ _)) (hmax 0 (Finset.mem_univ _))
        (hmax 5 (Finset.mem_univ _)) (hmax 1 (Finset.mem_univ _)) (hmax 3 (Finset.mem_univ _))
        (hmax 7 (Finset.mem_univ _)) (hmax 6 (Finset.mem_univ _)) (hmax 4 (Finset.mem_univ _))
        (by dsimp [c1] at ht1; linarith) (by dsimp [c3] at ht3; linarith)
        (by dsimp [c0] at ht0; linarith) (by dsimp [c2] at ht2; linarith)
        (by dsimp [c4] at ht4; linarith)
      have hs : w 9 + w 2 + w 8 + w 0 + w 5 + w 1 + w 3 + w 7 + w 6 + w 4 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 := by ring
      rwa [hs] at h
  have ht_le : t ≤ (∑ i : Fin 10, w i) ^ 2 / 25 := by linarith
  by_cases h0 : t = c0
  · exact ⟨⟨0, by omega⟩, by simpa [h0] using ht_le⟩
  by_cases h1 : t = c1
  · exact ⟨⟨1, by omega⟩, by simpa [h1] using ht_le⟩
  by_cases h2 : t = c2
  · exact ⟨⟨2, by omega⟩, by simpa [h2] using ht_le⟩
  by_cases h3 : t = c3
  · exact ⟨⟨3, by omega⟩, by simpa [h3] using ht_le⟩
  have h4 : t = c4 := by
    dsimp only [t]
    rcases min_cases (min (min (min c0 c1) c2) c3) c4 with ⟨h, _⟩ | ⟨h, _⟩
    · rcases min_cases (min (min c0 c1) c2) c3 with ⟨h', _⟩ | ⟨h', _⟩
      · rcases min_cases (min c0 c1) c2 with ⟨h'', _⟩ | ⟨h'', _⟩
        · rcases min_cases c0 c1 with ⟨h''', _⟩ | ⟨h''', _⟩
          · exact absurd (h.trans (h'.trans (h''.trans h'''))) h0
          · exact absurd (h.trans (h'.trans (h''.trans h'''))) h1
        · exact absurd (h.trans (h'.trans h'')) h2
      · exact absurd (h.trans h') h3
    · exact h
  exact ⟨⟨4, by omega⟩, by simpa [h4] using ht_le⟩

/-- The 5 explicit 2-colorings of the Petersen graph whose monochromatic edges
partition all 15 edges of Petersen into 5 disjoint 3-edge matchings `c_0, ..., c_4`. -/
@[expose] def petersenFiveCut (j : Fin 5) (u : Fin 10) : Bool :=
  match j.val with
  | 0 => u.val == 2 || u.val == 4 || u.val == 5 || u.val == 6
  | 1 => u.val == 1 || u.val == 3 || u.val == 4 || u.val == 5 || u.val == 6 || u.val == 7
  | 2 => u.val == 1 || u.val == 4 || u.val == 7 || u.val == 8
  | 3 => u.val == 1 || u.val == 3 || u.val == 5 || u.val == 9
  | _ => u.val == 1 || u.val == 2 || u.val == 4 || u.val == 5 || u.val == 8 || u.val == 9

/-- Exact characterization of the monochromatic edges of each of the 5 cuts of Petersen. -/
theorem petersenFiveCut_mono_spec (j : Fin 5) (u v : Fin 10)
    (hadj : petersenGraph.Adj u v)
    (hmono : petersenFiveCut j u = petersenFiveCut j v) :
    match j.val with
    | 0 => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
           (u.val = 7 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 7) ∨
           (u.val = 3 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 3)
    | 1 => (u.val = 5 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 5) ∨
           (u.val = 1 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 1) ∨
           (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3)
    | 2 => (u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 0) ∨
           (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
           (u.val = 9 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 9)
    | 3 => (u.val = 6 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 6) ∨
           (u.val = 2 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 2) ∨
           (u.val = 4 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 4)
    | _ => (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
           (u.val = 8 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 8) ∨
           (u.val = 4 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 4) := by
  fin_cases j
  · change (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
           (u.val = 7 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 7) ∨
           (u.val = 3 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 3)
    decide +revert
  · change (u.val = 5 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 5) ∨
           (u.val = 1 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 1) ∨
           (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3)
    decide +revert
  · change (u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 0) ∨
           (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
           (u.val = 9 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 9)
    decide +revert
  · change (u.val = 6 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 6) ∨
           (u.val = 2 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 2) ∨
           (u.val = 4 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 4)
    decide +revert
  · change (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
           (u.val = 8 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 8) ∨
           (u.val = 4 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 4)
    decide +revert

/-- **BREAKTHROUGH THEOREM (Petersen-Homomorphic Class in the Open Mid-Density Band)**:
EVERY finite simple graph `G` admitting a graph homomorphism to the 10-vertex
3-regular girth-5 Petersen graph (including ALL arbitrary unequal blow-ups
`P[a_0, ..., a_9]` and ALL their subgraphs!) satisfies Erdős #23 unconditionally:
`∃ S, (G.deleteEdges S).IsBipartite ∧ |S| ≤ |V(G)|^2 / 25`. -/
theorem exists_petersen_homomorphic_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin 10)
    (hf : ∀ u v, G.Adj u v → petersenGraph.Adj (f u) (f v)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  classical
  let F : Fin 10 → Finset V := fun c => Finset.univ.filter fun v : V => f v = c
  let w : Fin 10 → ℝ := fun c => ((F c).card : ℝ)
  have hw : ∀ c, 0 ≤ w c := fun c => Nat.cast_nonneg _
  have hsum_w : (∑ c : Fin 10, w c) = (Fintype.card V : ℝ) := by
    have hnat : (∑ c : Fin 10, (F c).card) = Fintype.card V := by
      simpa [F] using Finset.card_eq_sum_card_fiberwise
        (f := f) (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 10)))
        (fun _ _ => Finset.mem_univ _) |>.symm
    dsimp [w]; exact_mod_cast hnat
  obtain ⟨j, hj⟩ := petersen_weighted_five_cuts_bound w hw
  rw [hsum_w] at hj
  let side : V → Bool := fun v => petersenFiveCut j (f v)
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · have hpair : ∀ a b : Fin 10,
        ((F a ×ˢ F b) ∪ (F b ×ˢ F a)).card ≤ 2 * ((F a).card * (F b).card) := by
      intro a b
      calc
        ((F a ×ˢ F b) ∪ (F b ×ˢ F a)).card ≤ (F a ×ˢ F b).card + (F b ×ˢ F a).card :=
          Finset.card_union_le _ _
        _ = 2 * ((F a).card * (F b).card) := by simp [Finset.card_product]; ring
    have h2 := directed_uncut_count_eq_two_mul_undirected G side
    have hsub_triple : ∀ (a1 b1 a2 b2 a3 b3 : Fin 10),
        (∀ u v, G.Adj u v → side u = side v →
          ((f u).val = a1.val ∧ (f v).val = b1.val) ∨ ((f u).val = b1.val ∧ (f v).val = a1.val) ∨
          ((f u).val = a2.val ∧ (f v).val = b2.val) ∨ ((f u).val = b2.val ∧ (f v).val = a2.val) ∨
          ((f u).val = a3.val ∧ (f v).val = b3.val) ∨ ((f u).val = b3.val ∧ (f v).val = a3.val)) →
        ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤
          w a1 * w b1 + w a2 * w b2 + w a3 * w b3 := by
      intro a1 b1 a2 b2 a3 b3 hspec
      have hsub : (directedEdges G).filter (fun e => side e.1 = side e.2) ⊆
          (((F a1 ×ˢ F b1) ∪ (F b1 ×ˢ F a1)) ∪ ((F a2 ×ˢ F b2) ∪ (F b2 ×ˢ F a2))) ∪
          ((F a3 ×ˢ F b3) ∪ (F b3 ×ˢ F a3)) := by
        intro ⟨u, v⟩ he
        simp only [Finset.mem_filter, mem_directedEdges_iff] at he
        simp only [Finset.mem_union, Finset.mem_product, F, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rcases hspec u v he.1 he.2 with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; left; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · left; left; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · left; right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · left; right; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · right; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
      have hcard : uncutCount (directedEdges G) side ≤
          2 * ((F a1).card * (F b1).card) + 2 * ((F a2).card * (F b2).card) +
          2 * ((F a3).card * (F b3).card) := by
        have h1 := Finset.card_le_card hsub
        have h2a := Finset.card_union_le
          (((F a1 ×ˢ F b1) ∪ (F b1 ×ˢ F a1)) ∪ ((F a2 ×ˢ F b2) ∪ (F b2 ×ˢ F a2)))
          ((F a3 ×ˢ F b3) ∪ (F b3 ×ˢ F a3))
        have h2b := Finset.card_union_le
          ((F a1 ×ˢ F b1) ∪ (F b1 ×ˢ F a1)) ((F a2 ×ˢ F b2) ∪ (F b2 ×ˢ F a2))
        have p1 := hpair a1 b1; have p2 := hpair a2 b2; have p3 := hpair a3 b3
        change ((directedEdges G).filter (fun e => side e.1 = side e.2)).card ≤ _
        omega
      have hnat : (uncutSubgraph G side).edgeFinset.card ≤
          (F a1).card * (F b1).card + (F a2).card * (F b2).card +
          (F a3).card * (F b3).card := by omega
      dsimp [w]; exact_mod_cast hnat
    have hS_le : ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤
        match j.val with
        | 0 => w 0 * w 1 + w 7 * w 9 + w 3 * w 8
        | 1 => w 5 * w 7 + w 1 * w 6 + w 3 * w 4
        | 2 => w 0 * w 5 + w 2 * w 3 + w 9 * w 6
        | 3 => w 6 * w 8 + w 2 * w 7 + w 4 * w 0
        | _ => w 1 * w 2 + w 8 * w 5 + w 4 * w 9 := by
      fin_cases j
      · exact hsub_triple 0 1 7 9 3 8 fun u v hadj hmono =>
          petersenFiveCut_mono_spec ⟨0, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · exact hsub_triple 5 7 1 6 3 4 fun u v hadj hmono =>
          petersenFiveCut_mono_spec ⟨1, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · exact hsub_triple 0 5 2 3 9 6 fun u v hadj hmono =>
          petersenFiveCut_mono_spec ⟨2, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · exact hsub_triple 6 8 2 7 4 0 fun u v hadj hmono =>
          petersenFiveCut_mono_spec ⟨3, by omega⟩ (f u) (f v) (hf u v hadj) hmono
      · exact hsub_triple 1 2 8 5 4 9 fun u v hadj hmono =>
          petersenFiveCut_mono_spec ⟨4, by omega⟩ (f u) (f v) (hf u v hadj) hmono
    linarith

end Erdos23
