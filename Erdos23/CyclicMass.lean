module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- For any permutation, some adjacent pair has product at most the square
of the mean. No cyclicity assumption is necessary. -/
theorem exists_small_permuted_product {I : Type*} [Fintype I] [Nonempty I]
    (σ : Equiv.Perm I) (a : I → ℚ) (ha : ∀ i, 0 ≤ a i) :
    ∃ i, a i * a (σ i) ≤ ((∑ j, a j) / Fintype.card I)^2 := by
  classical
  let m : ℚ := (∑ j, a j) / Fintype.card I
  have hn : (0 : ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hm : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ => ha i) hn.le
  have hsum : ∑ i, (a i + a (σ i)) = ∑ _i : I, 2 * m := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [m]
    field_simp
    ring
  by_contra! h
  have hlt : ∀ i, 2 * m < a i + a (σ i) := by
    intro i
    have hi : m^2 < a i * a (σ i) := h i
    by_contra! hh
    have hh' : (a i + a (σ i))^2 ≤ (2*m)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2*m - (a i + a (σ i)) by linarith)
        (show 0 ≤ 2*m + (a i + a (σ i)) by linarith [ha i, ha (σ i)])]
    nlinarith [sq_nonneg (a i - a (σ i))]
  have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun i _ => hlt i)
  rw [hsum] at hh
  exact (lt_irrefl _) hh

end Erdos23
