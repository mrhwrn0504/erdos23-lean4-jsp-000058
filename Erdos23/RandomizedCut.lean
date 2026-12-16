module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order

public section

namespace Erdos23

/-- A finite random choice has an outcome whose cost is no greater than its
expected cost. -/
theorem exists_cost_le_finite_average
    {C : Type*} [Fintype C]
    (p cost : C → ℚ)
    (hp : ∀ c, 0 ≤ p c)
    (hsum : ∑ c, p c = 1) :
    ∃ c, cost c ≤ ∑ c, p c * cost c := by
  classical
  by_contra hnone
  let avg : ℚ := ∑ c, p c * cost c
  have hgt : ∀ c, avg < cost c := by
    intro c
    exact lt_of_not_ge (fun hle => hnone ⟨c, hle⟩)
  have hpos : ∃ c, 0 < p c := by
    by_contra h
    have hnonpos : ∀ c, p c ≤ 0 := by
      intro c
      exact le_of_not_gt (fun hc => h ⟨c, hc⟩)
    have hzero : ∀ c, p c = 0 := fun c => le_antisymm (hnonpos c) (hp c)
    have h01 : (0 : ℚ) = 1 := by simp [hzero] at hsum
    exact zero_ne_one h01
  obtain ⟨c₀, hc₀⟩ := hpos
  have hstrict :
      (∑ c, p c * avg) < ∑ c, p c * cost c := by
    apply Finset.sum_lt_sum
    · intro c hc
      exact mul_le_mul_of_nonneg_left (hgt c).le (hp c)
    · exact ⟨c₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hgt c₀) hc₀⟩
  have hleft : ∑ c, p c * avg = avg := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hright : ∑ c, p c * cost c = avg := by
    rfl
  rw [hleft, hright] at hstrict
  exact (lt_irrefl avg) hstrict

/-- If every edge is left uncut with probability at most its bound, some
sampled cut has total uncut cost at most the sum of those edgewise bounds. -/
theorem exists_cut_with_cost_le_edge_bounds
    {C E : Type*} [Fintype C] [Fintype E]
    (p : C → ℚ) (uncut : E → C → ℚ) (bound : E → ℚ)
    (hp : ∀ c, 0 ≤ p c)
    (hpsum : ∑ c, p c = 1)
    (hedge : ∀ e, ∑ c, p c * uncut e c ≤ bound e) :
    ∃ c, (∑ e, uncut e c) ≤ ∑ e, bound e := by
  have hexpect :
      (∑ c, p c * (∑ e, uncut e c)) =
        ∑ e, ∑ c, p c * uncut e c := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have havg_bound :
      (∑ c, p c * (∑ e, uncut e c)) ≤ ∑ e, bound e := by
    rw [hexpect]
    exact Finset.sum_le_sum fun e _ => hedge e
  obtain ⟨c, hc⟩ := exists_cost_le_finite_average p (fun c => ∑ e, uncut e c) hp hpsum
  exact ⟨c, hc.trans havg_bound⟩

end Erdos23
