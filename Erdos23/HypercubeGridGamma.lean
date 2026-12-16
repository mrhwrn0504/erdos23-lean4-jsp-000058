module

public import Erdos23.GammaBridge
public import Erdos23.WeightedFiveCycle
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Elementary helper: for any integer `r` with `1 ≤ r ≤ D`,
`(r + 1)^2 * D ≤ (D + 1)^2 * r` (equivalently `(D - r) * (r * D - 1) ≥ 0`). -/
theorem sq_add_one_mul_le_of_le
    (r D : ℕ) (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    ((r : ℝ) + 1) ^ 2 * (D : ℝ) ≤ ((D : ℝ) + 1) ^ 2 * (r : ℝ) := by
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrD' : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hrD
  have hD1' : (1 : ℝ) ≤ (D : ℝ) := le_trans hr1' hrD'
  have hfact : ((D : ℝ) + 1) ^ 2 * (r : ℝ) - ((r : ℝ) + 1) ^ 2 * (D : ℝ) =
      ((D : ℝ) - (r : ℝ)) * ((r : ℝ) * (D : ℝ) - 1) := by ring
  have hnonneg : 0 ≤ ((D : ℝ) - (r : ℝ)) * ((r : ℝ) * (D : ℝ) - 1) := by
    apply mul_nonneg
    · linarith
    · nlinarith
  linarith

/-- Elementary induction: `(d + 1)^2 ≤ 2^(d + 1)` for every `d ≥ 4`. -/
theorem add_one_sq_le_two_pow_succ (d : ℕ) (hd : 4 ≤ d) :
    (d + 1) ^ 2 ≤ 2 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    rw [hpow]
    have hstep : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
      nlinarith
    calc
      (k + 1 + 1) ^ 2 = (k + 2) ^ 2 := by ring
      _ ≤ 2 * (k + 1) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (k + 1) := by omega

/-- All-cut LP-Q `Γ(Q_d) ≤ (2^d)^2` bound for EVERY `d`-dimensional hypercube
`Q_d` (`d : ℕ`, `N = 2^d`, `E = d * 2^(d-1)`), including `Q_4` (the exact
max-cut bipartite subgraph of the 16-vertex Clebsch barrier graph, achieving
`Γ(Q_4) = 200 ≤ 256` with ratio `25/32`).

The `d` coordinate hyperplane cuts each have capacity `2^(d-1)` and separate
each pair `p` at Hamming distance `d_H(p)` exactly `d_H(p)` times, yielding
the first-moment bound `∑ d_H(p) * x_p ≤ d * 2^(d-1)`. -/
theorem hypercube_all_cut_lpq_gamma_bound
    {P : Type*} [Fintype P]
    (d : ℕ)
    (x : P → ℝ) (dist : P → ℕ)
    (hx : ∀ p, 0 ≤ x p)
    (hdlo : ∀ p, 4 ≤ dist p)
    (hdhi : ∀ p, dist p ≤ d)
    (hCoordMoment : (∑ p : P, (dist p : ℝ) * x p) ≤ (d : ℝ) * (2 : ℝ) ^ (d - 1)) :
    (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) ≤ ((2 ^ d : ℕ) : ℝ) ^ 2 := by
  by_cases hd4 : d < 4
  · have hEmpty : ∀ p : P, False := fun p => by
      have h1 := hdlo p; have h2 := hdhi p; omega
    have hzero : (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) = 0 :=
      Finset.sum_eq_zero fun p _ => False.elim (hEmpty p)
    rw [hzero]
    positivity
  · push Not at hd4
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hterm : ∀ p : P,
        ((dist p : ℝ) + 1) ^ 2 * x p * (d : ℝ) ≤
          ((d : ℝ) + 1) ^ 2 * ((dist p : ℝ) * x p) := by
      intro p
      have h1 := sq_add_one_mul_le_of_le (dist p) d (by have := hdlo p; omega) (hdhi p)
      have h2 := mul_le_mul_of_nonneg_right h1 (hx p)
      linarith
    have hsum_d :
        (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) * (d : ℝ) ≤
          ((d : ℝ) + 1) ^ 2 * (∑ p : P, (dist p : ℝ) * x p) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hterm p
    have hstep1 :
        (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) * (d : ℝ) ≤
          ((d : ℝ) + 1) ^ 2 * ((d : ℝ) * (2 : ℝ) ^ (d - 1)) := by
      refine le_trans hsum_d ?_
      exact mul_le_mul_of_nonneg_left hCoordMoment (by positivity)
    have hstep2 :
        (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) ≤
          ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (d - 1) := by
      nlinarith
    have hpow_nat : (d + 1) ^ 2 ≤ 2 ^ (d + 1) := add_one_sq_le_two_pow_succ d hd4
    have hpow_real : ((d : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast hpow_nat
    have h2 : (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (d - 1) = ((2 ^ d : ℕ) : ℝ) ^ 2 := by
      have hsub : d + 1 + (d - 1) = 2 * d := by omega
      rw [← pow_add, hsub]
      push_cast
      rw [← pow_mul, mul_comm]
    refine le_trans hstep2 ?_
    calc
      ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (d - 1)
        ≤ (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hpow_real (by positivity)
      _ = ((2 ^ d : ℕ) : ℝ) ^ 2 := h2

/-- All-cut LP-Q `Γ(P_k □ P_k) ≤ (k^2)^2` bound for EVERY `k × k` square grid
`P_k □ P_k` (`k : ℕ`, `N = k^2`, unbounded treewidth and genus).

The `k - 1` horizontal cuts and `k - 1` vertical cuts each have capacity `k`
and separate every pair `p` at Manhattan distance `d_1(p)` exactly `d_1(p)`
times, yielding `∑ d_1(p) * x_p ≤ 2 * k * (k - 1)` with `4 ≤ d_1(p) ≤ 2k - 2`. -/
theorem squareGrid_all_cut_lpq_gamma_bound
    {P : Type*} [Fintype P]
    (k : ℕ)
    (x : P → ℝ) (dist : P → ℕ)
    (hx : ∀ p, 0 ≤ x p)
    (hdlo : ∀ p, 4 ≤ dist p)
    (hdhi : ∀ p, dist p ≤ 2 * k - 2)
    (hGridMoment : (∑ p : P, (dist p : ℝ) * x p) ≤ (2 * k * (k - 1) : ℕ)) :
    (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) ≤ ((k ^ 2 : ℕ) : ℝ) ^ 2 := by
  by_cases hk3 : k < 3
  · have hEmpty : ∀ p : P, False := fun p => by
      have h1 := hdlo p; have h2 := hdhi p; omega
    have hzero : (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) = 0 :=
      Finset.sum_eq_zero fun p _ => False.elim (hEmpty p)
    rw [hzero]
    positivity
  · push Not at hk3
    let D : ℕ := 2 * k - 2
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by dsimp [D]; omega)
    have hterm : ∀ p : P,
        ((dist p : ℝ) + 1) ^ 2 * x p * (D : ℝ) ≤
          ((D : ℝ) + 1) ^ 2 * ((dist p : ℝ) * x p) := by
      intro p
      have h1 := sq_add_one_mul_le_of_le (dist p) D (by have := hdlo p; omega) (hdhi p)
      have h2 := mul_le_mul_of_nonneg_right h1 (hx p)
      linarith
    have hsum_D :
        (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) * (D : ℝ) ≤
          ((D : ℝ) + 1) ^ 2 * (∑ p : P, (dist p : ℝ) * x p) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hterm p
    have hMom_eq : ((2 * k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * (D : ℝ) := by
      have hnat : 2 * k * (k - 1) = k * D := by
        dsimp [D]
        have h2 : 2 * k - 2 = 2 * (k - 1) := by omega
        rw [h2]; ring
      exact_mod_cast hnat
    have hstep1 :
        (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) * (D : ℝ) ≤
          ((D : ℝ) + 1) ^ 2 * ((k : ℝ) * (D : ℝ)) := by
      refine le_trans hsum_D ?_
      rw [← hMom_eq]
      exact mul_le_mul_of_nonneg_left hGridMoment (by positivity)
    have hstep2 :
        (∑ p : P, ((dist p : ℝ) + 1) ^ 2 * x p) ≤ ((D : ℝ) + 1) ^ 2 * (k : ℝ) := by
      nlinarith
    -- Check `k * (2k - 1)^2 ≤ k^4` for `k ≥ 4`, and for `k = 3`, `3 * 25 = 75 ≤ 81 = 3^4`!
    have hD_val : (D : ℝ) + 1 = 2 * (k : ℝ) - 1 := by
      have hnat : D + 1 = 2 * k - 1 := by dsimp [D]; omega
      have : ((D + 1 : ℕ) : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)] at this
      linarith
    have hpoly : ((D : ℝ) + 1) ^ 2 * (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ 2 := by
      rw [hD_val]
      push_cast
      have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      by_cases hk4 : k = 3
      · subst hk4; norm_num
      · have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
        nlinarith [sq_nonneg ((k : ℝ) - 4)]
    exact le_trans hstep2 hpoly

/-- Necessity of the simple-graph box constraint `0 ≤ x_p ≤ 1` in LP-Q:
on the 7-vertex double-`C_4` graph `P_5[1, 2, 1, 2, 1]`, the unique distance-4
pair `{u_0, u_4}` has min-cut capacity 2, so the *unboxed* LP-Q achieves
`25 * 2 = 50 > 49 = 7^2`, whereas the box-constrained LP-Q (`x_p ≤ 1`) gives
`25 * 1 = 25 ≤ 49`. -/
theorem doubleC4_unboxed_lpq_exceeds_n_sq :
    (25 : ℚ) * 2 > (7 : ℚ) ^ 2 ∧ (25 : ℚ) * 1 ≤ (7 : ℚ) ^ 2 := by
  norm_num

/-- Box-constrained LP-Q bound for EVERY arbitrary unequal blow-up
`P_5[a_0, a_1, a_2, a_3, a_4]` (`N = a_0 + a_1 + a_2 + a_3 + a_4`):
the 4 layer cuts bound `x ≤ a_0 a_1, a_1 a_2, a_2 a_3, a_3 a_4` and the
simple-graph box constraint `x_p ≤ 1` over `U_0 × U_4` supplies the 5th bound
`x ≤ a_4 a_0`, reducing directly to the weighted 5-cycle inequality
`25 * x ≤ (a_0 + a_1 + a_2 + a_3 + a_4)^2`. -/
theorem path5_blowup_box_lpq_gamma_bound
    (a : Fin 5 → ℚ) (ha : ∀ i, 0 ≤ a i) (x : ℚ)
    (hL0 : x ≤ a 0 * a 1)
    (hL1 : x ≤ a 1 * a 2)
    (hL2 : x ≤ a 2 * a 3)
    (hL3 : x ≤ a 3 * a 4)
    (hBox : x ≤ a 4 * a 0) :
    25 * x ≤ (∑ i : Fin 5, a i) ^ 2 := by
  have hsmall := five_cycle_small_adjacent_product (a 0) (a 1) (a 2) (a 3) (a 4)
    (ha 0) (ha 1) (ha 2) (ha 3) (ha 4)
  have hsum : (∑ i : Fin 5, a i) = a 0 + a 1 + a 2 + a 3 + a 4 := by
    simp [Fin.sum_univ_five]
  rw [hsum]
  rcases hsmall with h0 | h1 | h2 | h3 | h4 <;> linarith

end Erdos23