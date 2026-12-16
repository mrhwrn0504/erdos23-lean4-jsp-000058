import Erdos23.MixedRadial

namespace Erdos23

/-- Shift both odd weights by 2k, with the cost of k common layers. -/
theorem shift_mixed_budget (k x y m n : ℝ) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hm : 0 ≤ m) (hbase : 25*x+49*y ≤ m^2)
    (hn : m+2*k*Real.sqrt (x+y) ≤ n) :
    (5+2*k)^2*x+(7+2*k)^2*y ≤ n^2 := by
  let r := Real.sqrt (x+y)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = x+y := Real.sq_sqrt (by positivity)
  have h : 5*x+7*y ≤ m*r := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right hbase (add_nonneg hx hy)
    rw [← he] at hh
    linarith only [hh, mul_pos (sub_pos.mpr h) (show 0 < 5*x+7*y+m*r by
      linarith [mul_nonneg hm hr]), mul_nonneg hx hy,
      congrArg (fun z : ℝ => (25*x+49*y)*z) he]
  change m+2*k*r ≤ n at hn
  linarith only [pow_le_pow_left₀ (by positivity) hn 2, hbase,
    mul_le_mul_of_nonneg_left h hk,congrArg (fun z : ℝ => k^2*z) he]

/-- p and q count branch incidences for endpoints at depths k+2 and k+3.
Both sets of paths traverse all the inner branch cuts. -/
theorem consecutive_depth_load_bound {ι : Type*} [Fintype ι]
    (k : ℕ) (a : ℕ → ι → ℝ) (p q : ι → ℝ) (c x y : ℝ)
    (ha : ∀ j i, 0 ≤ a j i) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i, p i = 2*x) (hsq : ∑ i, q i = 2*y)
    (hop : ∀ i, p i ≤ x) (hoq : ∀ i, q i ≤ y)
    (hpp : ∀ i, p i ≤ a (k+1) i*((∑ j, a (k+1) j)-a (k+1) i))
    (hpq : ∀ i, q i ≤ a (k+2) i*((∑ j, a (k+2) j)-a (k+2) i))
    (hca : 2*(x+y) ≤ c*(∑ i, a 0 i))
    (hab : ∀ j, j ≤ k → ∀ i, p i+q i ≤ a j i*a (j+1) i)
    (hbd : ∀ i, q i ≤ a (k+2) i*a (k+1) i) :
    (5+2*(k:ℝ))^2*x+(7+2*(k:ℝ))^2*y ≤
      (c+∑ j ∈ Finset.range (k+3), ∑ i, a j i)^2 := by
  let A := fun j => ∑ i, a j i
  let r := Real.sqrt (x+y)
  have hA (j) : 0 ≤ A j := Finset.sum_nonneg fun i _ => ha j i
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = x+y := Real.sq_sqrt (by positivity)
  have hlink (j : ℕ) (hj : j ≤ k) : 4*r^2 ≤ A j*A (j+1) := by
    have ht := outer_shared_capacity (a j) (a (j+1)) (fun i => p i+q i)
      (fun _ => 0) (x+y) (ha _) (ha _) (fun i => add_nonneg (hp i) (hq i))
      (fun _ => le_rfl) (by positivity) (by rw [Finset.sum_add_distrib,hsp,hsq,mul_add])
      (fun i => add_le_add (hop i) (hoq i)) (fun i => by rw [add_zero]; exact hab j hj i)
    simp only [Finset.sum_const_zero, add_zero] at ht
    rw [he]; exact ht
  let C := fun j => c+(∑ i ∈ Finset.range j, A i)-2*(j:ℝ)*r
  have hind (j : ℕ) (hj : j ≤ k) : 0 ≤ C j ∧ 2*(x+y) ≤ C j * A j := by
    induction j with
    | zero => simpa [C, A] using And.intro hc hca
    | succ j ih =>
      obtain ⟨h₁,h₂⟩ := ih (Nat.le_of_succ_le hj)
      have hc' : C (j+1) = C j+A j-2*r := by
        unfold C
        rw [Finset.sum_range_succ,Nat.cast_succ]
        ring
      have h3 : 2*r ≤ C j+A j/2 := by
        by_contra! h
        linarith only [he,h₂,sq_nonneg (C j-A j/2),mul_pos (sub_pos.mpr h)
          (show 0 < 2*r+(C j+A j/2) by linarith [hA j])]
      have h4 : A j/2 ≤ C (j+1) := by linarith
      exact ⟨le_trans (by linarith [hA j]) h4, by
        linarith only [he,hlink j (Nat.le_of_succ_le hj),mul_le_mul_of_nonneg_right h4 (hA (j+1))]⟩
  obtain ⟨hck,hcA⟩ := hind k le_rfl
  have ht := mixed_radial_load_bound (a k) (a (k+1)) (a (k+2)) p q (C k) x y
    (ha _) (ha _) (ha _) hck hx hy hp hq hsp hsq hop hoq hpp hpq hcA (hab k le_rfl) hbd
  apply shift_mixed_budget _ _ _ (C k+A k+A (k+1)+A (k+2)) _ (by positivity) hx hy
    (by linarith [hA k,hA (k+1),hA (k+2)]) ht
  change _ + 2*(k:ℝ)*r ≤ c+∑ j ∈ Finset.range (k+3), A j
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  unfold C
  linarith

end Erdos23
