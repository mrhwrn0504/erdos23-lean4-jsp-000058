import Erdos23.LPQBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos23

/-- A center of mass c, middle classes of total mass B and leaves of
total mass A. X counts each demand once. -/
theorem radius_two_mass_bound (A B c X : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ c) (hx : 0 ≤ X)
    (hcentral : 2 * X ≤ c * B)
    (hleaf : (2 * X)^2 ≤ A * (Real.sqrt X * A / 2 * B)) :
    25 * X ≤ (A+B+c)^2 := by
  let r := Real.sqrt X
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = X := Real.sq_sqrt hx
  rcases hr.eq_or_lt with h | h
  · rw [← he, ← h]
    simpa using sq_nonneg (A+B+c)
  have h1 : 2*r ≤ c + B/2 := by
    by_contra! hn
    nlinarith [sq_nonneg (c - B/2), mul_pos (sub_pos.mpr hn)
      (show 0 < 2*r+(c+B/2) by linarith)]
  have h2 : 8 * r^3 ≤ A^2 * B := by
    change _ ≤ A * (r * A / 2 * B) at hleaf
    rw [← he] at hleaf
    apply le_of_mul_le_mul_left _ h
    nlinarith only [hleaf]
  have h3 : 3*r ≤ A + B/2 := by
    have hap : 0 < A := by
      by_contra! hn
      have := le_antisymm hn ha
      rw [this] at h2
      have hr3 : 0 < r^3 := by positivity
      linarith
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hap)
    nlinarith only [h2, mul_nonneg (sq_nonneg (A-2*r)) (show 0 ≤ A+r by linarith)]
  have hh : 5*r ≤ A+B+c := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ A+B+c+5*r by linarith)]

variable {ι : Type*} [Fintype ι]

theorem radius_two_load_bound (a b d : ι → ℝ) (c X : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) (hx : 0 ≤ X)
    (hd : ∀ i, 0 ≤ d i) (htotal : ∑ i, d i = 2 * X)
    (honce : ∀ i, d i ≤ X)
    (hpair : ∀ i, d i ≤ a i * ((∑ j, a j) - a i))
    (houter : ∀ i, d i ≤ a i * b i)
    (hinner : ∀ i, d i ≤ c * b i) :
    25 * X ≤ ((∑ i, a i) + (∑ i, b i) + c)^2 := by
  let A := ∑ i, a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => ha i)
  have hB : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb i)
  apply radius_two_mass_bound _ _ _ _ hA hB hc hx
  · rw [← htotal, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hinner i)
  let k := Real.sqrt X * A / 2
  have hk : 0 ≤ k := by unfold k; positivity
  have hd' (i : ι) : d i ≤ k := by
    have hp : d i ≤ a i * (A - a i) := hpair i
    have hhalf : d i ≤ (A/2)^2 := by nlinarith [sq_nonneg (A/2-a i)]
    rcases le_total (Real.sqrt X) (A/2) with h | h
    · unfold k
      nlinarith [Real.sq_sqrt hx, honce i, Real.sqrt_nonneg X]
    · unfold k
      nlinarith
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := d) (f := a) (g := fun i => k * b i) (fun i _ => ha i)
    (fun i _ => mul_nonneg hk (hb i)) (fun i _ => by
      rw [sq, mul_left_comm (a i) k]
      exact mul_le_mul (hd' i) (houter i) (hd i) hk)
  rw [htotal, ← Finset.mul_sum] at hcs
  exact hcs

/-- Arbitrarily many branches. A symmetric zero-diagonal demand matrix
counts each unordered leaf pair twice. Only the two cuts per branch are used. -/
theorem radius_two_weighted_lpq (a b : ι → ℝ) (c : ℝ) (x : ι → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c)
    (hsym : ∀ i j, x i j = x j i) (hdiag : ∀ i, x i i = 0)
    (h0 : ∀ i j, 0 ≤ x i j) (hcap : ∀ i j, x i j ≤ a i * a j)
    (houter : ∀ i, ∑ j, x i j ≤ a i * b i)
    (hinner : ∀ i, ∑ j, x i j ≤ c * b i) :
    25 * ((∑ i, ∑ j, x i j) / 2) ≤ ((∑ i, a i) + (∑ i, b i) + c)^2 := by
  classical
  let d := fun i => ∑ j, x i j
  have hd : ∀ i, 0 ≤ d i := fun i => Finset.sum_nonneg (fun j _ => h0 i j)
  have hsum : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd i)
  refine radius_two_load_bound a b d c _ ha hb hc (div_nonneg hsum (by norm_num))
    hd (by unfold d; ring) ?_ ?_ houter hinner
  · intro i
    have hcol : ∑ j ∈ Finset.univ.erase i, x j i = d i := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hdiag, sub_zero]
      exact Finset.sum_congr rfl (fun j _ => hsym j i)
    have ht : ∑ j ∈ Finset.univ.erase i, x j i ≤ ∑ j ∈ Finset.univ.erase i, d j :=
      Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := x j)
        (fun k _ => h0 j k) (Finset.mem_univ i)
    rw [hcol, Finset.sum_erase_eq_sub (Finset.mem_univ i)] at ht
    change d i ≤ (∑ j, d j) / 2
    linarith
  · intro i
    have ht := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hcap i j)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hdiag, sub_zero,
      ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)] at ht
    exact ht

/-- Three subdivided arms. A partition charges for each cut tree edge
and for each pair of leaves still in the same block. -/
def armCost {α : Type*} [DecidableEq α] (x y : α) : ℕ := if x = y then 0 else 1

theorem tripod_integer_obstruction {α : Type*} [DecidableEq α] (o a b c u v w : α) :
    2 ≤ armCost o a + armCost o b + armCost o c +
      armCost a u + armCost b v + armCost c w +
      (if u = v then 1 else 0) + (if u = w then 1 else 0) +
      (if v = w then 1 else 0) := by
  have h (i j : α) : armCost o j ≤ armCost o i + armCost i j := by
    unfold armCost
    split_ifs <;> grind
  have hh : 2 ≤ armCost o u + armCost o v + armCost o w +
      (if u = v then 1 else 0) + (if u = w then 1 else 0) +
      (if v = w then 1 else 0) := by
    unfold armCost
    split_ifs <;> grind
  have hu := h a u
  have hv := h b v
  have hw := h c w
  omega

theorem tripod_fractional_certificate (x y z : ℝ)
    (hu : x+y ≤ 1) (hv : x+z ≤ 1) (hw : y+z ≤ 1) :
    x+y+z ≤ 3/2 ∧ 25*(x+y+z) < 7^2 := by constructor <;> linarith

end Erdos23
