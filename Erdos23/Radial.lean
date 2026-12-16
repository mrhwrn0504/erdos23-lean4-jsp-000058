import Erdos23.TwinCenters

namespace Erdos23

variable {ι : Type*} [Fintype ι]

/-- An extra half layer at the outer end, using the endpoint caps. -/
theorem radial_outer (a b q : ι → ℝ) (x : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : 0 ≤ x) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 2*x)
    (hone : ∀ i, q i ≤ x)
    (hpair : ∀ i, q i ≤ a i*((∑ j, a j)-a i))
    (hcut : ∀ i, q i ≤ a i*b i) :
    3*Real.sqrt x ≤ (∑ i, a i) + (∑ i, b i)/2 := by
  let A := ∑ i, a i
  let B := ∑ i, b i
  let r := Real.sqrt x
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = x := Real.sq_sqrt hx
  change 3*r ≤ A+B/2
  rcases hr.eq_or_lt with he|he
  · linarith
  have hq' (i : ι) : q i ≤ r*A/2 := by
    have h : q i ≤ a i*(A-a i) := hpair i
    rcases le_total r (A/2) with ht|ht
    · nlinarith [hone i]
    · nlinarith [sq_nonneg (A/2-a i)]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := q) (f := a) (g := fun i => r*A/2*b i) (fun i _ => ha i)
    (fun i _ => mul_nonneg (by positivity) (hb i)) (fun i _ => by
      rw [sq, mul_left_comm (a i) (r*A/2)]
      exact mul_le_mul (hq' i) (hcut i) (hq i) (by positivity))
  rw [hs, ← Finset.mul_sum, ← hr2] at hcs
  change _ ≤ A * (r*A/2 * B) at hcs
  have h : 8*r^3 ≤ A^2*B := by
    apply le_of_mul_le_mul_left _ he
    linarith only [hcs]
  have hap : 0 < A := by
    by_contra! hn
    rw [le_antisymm hn hA] at h
    linarith [show 0 < r^3 by positivity]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hap)
  linarith only [h, mul_nonneg (sq_nonneg (A-2*r)) (show 0 ≤ A+r by linarith)]

/-- k+2 noncentral layers, numbered from the center outwards.
The same loads cross every successive pair of layers. -/
theorem radial_load_bound (k : ℕ) (a : ℕ → ι → ℝ) (c x : ℝ) (q : ι → ℝ)
    (ha : ∀ j i, 0 ≤ a j i) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 2*x) (hone : ∀ i, q i ≤ x)
    (hpair : ∀ i, q i ≤ a (k+1) i*((∑ j, a (k+1) j)-a (k+1) i))
    (hcut : ∀ j, j ≤ k → ∀ i, q i ≤ a (j+1) i * a j i)
    (hcen : 2*x ≤ c * ∑ i, a 0 i) :
    (2*((k:ℝ)+2)+1)^2*x ≤ (c+∑ j ∈ Finset.range (k+2), ∑ i, a j i)^2 := by
  let A := fun j => ∑ i, a j i
  let r := Real.sqrt x
  have hA (j) : 0 ≤ A j := Finset.sum_nonneg fun i _ => ha j i
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = x := Real.sq_sqrt hx
  have h0 : 2*r ≤ c+A 0/2 := by
    change _ ≤ c*A 0 at hcen
    by_contra! hn
    linarith only [hr2, hcen, sq_nonneg (c-A 0/2),
      mul_pos (sub_pos.mpr hn) (show 0 < 2*r+(c+A 0/2) by linarith [hA 0])]
  have hstep (j : ℕ) (hj : j < k) : 4*r ≤ A (j+1)+A j := by
    have h := outer_shared_capacity (a (j+1)) (a j) q (fun _ => 0) x
      (ha _) (ha _) hq (fun _ => le_rfl) hx hs hone (fun i => by
        rw [add_zero]; exact hcut j hj.le i)
    simp only [Finset.sum_const_zero, add_zero] at h
    change _ ≤ A (j+1)*A j at h
    by_contra! hn
    linarith only [h, hr2, sq_nonneg (A (j+1)-A j),
      mul_pos (sub_pos.mpr hn) (show 0 < 4*r+(A (j+1)+A j) by linarith [hA j,hA (j+1)])]
  have hi (j : ℕ) (hj : j ≤ k) :
      2*((j:ℝ)+1)*r ≤ c + (∑ t ∈ Finset.range j, A t) + A j/2 := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hj), hstep j hj]
  have ht : 3*r ≤ A (k+1)+A k/2 :=
    radial_outer _ _ q x (ha _) (ha _) hx hq hs hone hpair (hcut k le_rfl)
  have hlast : (2*((k:ℝ)+2)+1)*r ≤ c+∑ j ∈ Finset.range (k+2), A j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [hi k le_rfl,ht]
  have h := pow_le_pow_left₀ (by positivity) hlast 2
  rw [mul_pow, hr2] at h
  exact h

end Erdos23
