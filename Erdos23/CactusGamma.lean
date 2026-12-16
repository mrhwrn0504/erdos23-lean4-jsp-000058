module

public import Erdos23.CactusMomentBridge
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Unified bipartite cactus cut-system LP-Q Γ bound covering ALL cycle-block
counts `q : ℕ` (`q = 0` forest, `q = 1` unicyclic `C_4` or `L ≥ 6`, `q = 2`
with `C_4+C_4` or a longer cycle, and `q ≥ 3`).

Given `q` even cycle blocks of lengths `2 * k j` (`k j ≥ 2`) and `b` bridges,
the vertex count of a connected bipartite cactus is
`N = 1 + b + ∑ j : Fin q, (2 * k j - 1)`.
If bridge cuts bound `∑ t_p x_p ≤ b` and half-cycle cuts on each cycle block
`j` bound `∑ r_{j,p} x_p ≤ 2 * k j` with `r_{j,p} ≤ k j` and
`4 ≤ t_p + ∑_j r_{j,p}`, then `∑_p (d_p + 1)^2 x_p ≤ N^2` (except in the
degenerate `q = 2, k = (2,2), b = 0` case, which additionally uses `∑ x_p ≤ 1`
since there is only one eligible pair at distance 4). -/
theorem bipartite_cactus_unified_gamma_bound
    {P : Type*} [Fintype P]
    (q b : ℕ) (k : Fin q → ℕ) (hk : ∀ j, 2 ≤ k j)
    (x : P → ℝ) (t : P → ℕ) (r : Fin q → P → ℕ)
    (hx : ∀ p, 0 ≤ x p)
    (htle : ∀ p, t p ≤ b)
    (hrle : ∀ j p, r j p ≤ k j)
    (hdlo : ∀ p, 4 ≤ t p + ∑ j : Fin q, r j p)
    (ht_mom : (∑ p : P, (t p : ℝ) * x p) ≤ (b : ℝ))
    (hr_mom : ∀ j : Fin q, (∑ p : P, (r j p : ℝ) * x p) ≤ ((2 * k j : ℕ) : ℝ))
    (hTwoC4Zero : q = 2 → b = 0 → (∀ j, k j = 2) → (∑ p : P, x p) ≤ 1) :
    (∑ p : P, (((t p + ∑ j : Fin q, r j p : ℕ) : ℝ) + 1) ^ 2 * x p) ≤
      ((1 + b + ∑ j : Fin q, (2 * k j - 1) : ℕ) : ℝ) ^ 2 := by
  let N : ℕ := 1 + b + ∑ j : Fin q, (2 * k j - 1)
  let d : P → ℕ := fun p => t p + ∑ j : Fin q, r j p
  -- Helper: total first moment bound `∑ d_p x_p ≤ b + ∑ 2 * k j`
  have htotal_mom :
      (∑ p : P, (d p : ℝ) * x p) ≤ (b : ℝ) + ∑ j : Fin q, ((2 * k j : ℕ) : ℝ) := by
    have hsplit :
        (∑ p : P, (d p : ℝ) * x p) =
          (∑ p : P, (t p : ℝ) * x p) + ∑ j : Fin q, ∑ p : P, (r j p : ℝ) * x p := by
      have h1 : ∀ p : P, (d p : ℝ) * x p =
          (t p : ℝ) * x p + ∑ j : Fin q, (r j p : ℝ) * x p := by
        intro p
        dsimp [d]
        push_cast
        rw [add_mul, Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [hsplit]
    exact add_le_add ht_mom (Finset.sum_le_sum fun j _ => hr_mom j)
  -- Helper: `b + ∑ 2 * k j = N - 1 + q`
  have hE_eq : b + ∑ j : Fin q, 2 * k j = N - 1 + q := by
    have hsum : (∑ j : Fin q, 2 * k j) = (∑ j : Fin q, (2 * k j - 1)) + q := by
      have h1 : ∀ j : Fin q, 2 * k j = (2 * k j - 1) + 1 := by
        intro j; have := hk j; omega
      calc
        (∑ j : Fin q, 2 * k j) = ∑ j : Fin q, ((2 * k j - 1) + 1) :=
          Finset.sum_congr rfl fun j _ => h1 j
        _ = (∑ j : Fin q, (2 * k j - 1)) + ∑ _j : Fin q, 1 := Finset.sum_add_distrib
        _ = (∑ j : Fin q, (2 * k j - 1)) + q := by simp
    dsimp [N]
    omega
  -- Helper: `N ≥ 1 + 3 * q`
  have hN_ge : 1 + 3 * q ≤ N := by
    have hsum : 3 * q ≤ ∑ j : Fin q, (2 * k j - 1) := by
      calc
        3 * q = ∑ _j : Fin q, 3 := by simp [mul_comm]
        _ ≤ ∑ j : Fin q, (2 * k j - 1) :=
          Finset.sum_le_sum fun j _ => by have := hk j; omega
    dsimp [N]; omega
  -- Case split on q = 0, q = 1, q = 2, q ≥ 3
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · -- q = 0 (forest)
      by_cases hb0 : b = 0
      · subst hb0
        have hempty : ∀ p : P, False := by
          intro p; have h1 := hdlo p; have h2 := htle p; simp at h1; omega
        have hzero : (∑ p : P, (((d p : ℕ) : ℝ) + 1) ^ 2 * x p) = 0 :=
          Finset.sum_eq_zero fun p _ => False.elim (hempty p)
        dsimp [d] at hzero
        rw [hzero]
        positivity
      · have hN2 : 2 ≤ N := by dsimp [N]; simp; omega
        have hN_eq : N = b + 1 := by dsimp [N]; simp; omega
        have hmom : (∑ p : P, (d p : ℝ) * x p) ≤ (N : ℝ) - 1 := by
          have h1 : (b : ℝ) + ∑ j : Fin 0, ((2 * k j : ℕ) : ℝ) = (N : ℝ) - 1 := by
            simp [hN_eq]
          linarith [htotal_mom]
        have hres := gamma_weighted_le_n_sq_of_distance_moment x d N hN2 hx
          (fun p => by have := hdlo p; dsimp [d]; omega)
          (fun p => by have := htle p; dsimp [d]; simp; omega)
          hmom
        simpa [d, N] using hres
    · -- q = 1 (unicyclic)
      let k0 := k 0
      have hk0 : 2 ≤ k0 := hk 0
      have hN1 : N = b + 2 * k0 := by
        dsimp [N, k0]
        rw [Fin.sum_univ_one]
        omega
      have hr0_mom : (∑ p : P, (r 0 p : ℝ) * x p) ≤ ((2 * k0 : ℕ) : ℝ) :=
        hr_mom 0
      have hd_eq : ∀ p : P, d p = t p + r 0 p := by
        intro p; dsimp [d]; rw [Fin.sum_univ_one]
      by_cases hk03 : 3 ≤ k0
      · -- Longer cycle L = 2*k0 ≥ 6
        let D : ℝ := (b + k0 : ℕ)
        have hDplus : D + 3 ≤ (N : ℝ) := by
          dsimp [D]; exact_mod_cast (show b + k0 + 3 ≤ N by omega)
        have hmom : (∑ p : P, (d p : ℝ) * x p) ≤ (N : ℝ) := by
          have h1 : (b : ℝ) + ∑ j : Fin 1, ((2 * k j : ℕ) : ℝ) = (N : ℝ) := by
            rw [Fin.sum_univ_one, hN1]; dsimp [k0]; push_cast; ring
          linarith [htotal_mom]
        have hpoint : ∀ p : P, ((d p : ℝ) + 1) ^ 2 ≤ (D + 3) * (d p : ℝ) := by
          intro p
          have hlo : (1 : ℝ) ≤ (d p : ℝ) := by
            have := hdlo p; exact_mod_cast (show 1 ≤ d p by dsimp [d]; omega)
          have hhi : (d p : ℝ) ≤ D := by
            dsimp [D]
            have h1 := htle p; have h2 := hrle 0 p; have h3 := hd_eq p
            exact_mod_cast (show d p ≤ b + k0 by omega)
          nlinarith
        calc
          (∑ p : P, (((t p + ∑ j : Fin 1, r j p : ℕ) : ℝ) + 1) ^ 2 * x p) =
              ∑ p : P, ((d p : ℝ) + 1) ^ 2 * x p := rfl
          _ ≤ ∑ p : P, ((D + 3) * (d p : ℝ)) * x p :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hpoint p) (hx p)
          _ = (D + 3) * ∑ p : P, (d p : ℝ) * x p := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          _ ≤ (D + 3) * (N : ℝ) := mul_le_mul_of_nonneg_left hmom (by dsimp [D]; positivity)
          _ ≤ (N : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      · -- k0 = 2 (C_4 + trees)
        have hk02 : k0 = 2 := by omega
        have hN4 : N = b + 4 := by omega
        have hrew :
            (∑ p : P, (((t p + ∑ j : Fin 1, r j p : ℕ) : ℝ) + 1) ^ 2 * x p) =
            ∑ p : P, (((t p + r 0 p : ℕ) : ℝ) + 1) ^ 2 * x p := by
          apply Finset.sum_congr rfl; intro p _; rw [Fin.sum_univ_one]
        rw [hrew]
        change _ ≤ (N : ℝ) ^ 2
        rw [hN4]
        exact unicyclic_c4_weighted_shifted_square_bound b x t (r 0) hx
          (fun p => by have := hrle 0 p; dsimp [k0] at hk02; omega)
          (fun p => by have := hdlo p; rw [Fin.sum_univ_one] at this; exact this)
          htle ht_mom (by have h := hr0_mom; rw [hk02] at h; simpa using h)
    · -- q = 2
      let k0 := k 0
      let k1 := k 1
      have hk0 : 2 ≤ k0 := hk 0
      have hk1 : 2 ≤ k1 := hk 1
      have hN2_eq : N = b + 2 * k0 + 2 * k1 - 1 := by
        dsimp [N, k0, k1]
        rw [Fin.sum_univ_two]
        omega
      by_cases hboth : k0 = 2 ∧ k1 = 2
      · -- q = 2, C_4 + C_4
        rcases hboth with ⟨hk02, hk12⟩
        have hN7 : N = b + 7 := by omega
        by_cases hb0 : b = 0
        · -- b = 0, N = 7, every eligible pair has d = 4 and ∑ x p ≤ 1
          have hsum1 : (∑ p : P, x p) ≤ 1 := hTwoC4Zero rfl hb0 (fun j => by
            fin_cases j
            · exact hk02
            · exact hk12)
          have hd4 : ∀ p : P, d p = 4 := by
            intro p
            have h1 := hdlo p
            have h2 := htle p
            have h3 := hrle 0 p
            have h4 := hrle 1 p
            dsimp [d] at h1 ⊢
            rw [Fin.sum_univ_two] at h1 ⊢
            dsimp [k0, k1] at hk02 hk12
            omega
          calc
            (∑ p : P, (((t p + ∑ j : Fin 2, r j p : ℕ) : ℝ) + 1) ^ 2 * x p) =
                ∑ p : P, (25 : ℝ) * x p := by
              apply Finset.sum_congr rfl; intro p _
              have h := hd4 p; dsimp [d] at h; rw [h]; norm_num
            _ = 25 * ∑ p : P, x p := by rw [← Finset.mul_sum]
            _ ≤ 25 * 1 := mul_le_mul_of_nonneg_left hsum1 (by norm_num)
            _ ≤ (N : ℝ) ^ 2 := by
              have hNval : N = 7 := by omega
              rw [hNval]; norm_num
        · -- b ≥ 1: apply `cactus_weighted_shifted_square_bound_two_c4`!
          let rtot : P → ℕ := fun p => r 0 p + r 1 p
          have hrew :
              (∑ p : P, (((t p + ∑ j : Fin 2, r j p : ℕ) : ℝ) + 1) ^ 2 * x p) =
              ∑ p : P, (((t p + rtot p : ℕ) : ℝ) + 1) ^ 2 * x p := by
            apply Finset.sum_congr rfl; intro p _; dsimp [rtot]; rw [Fin.sum_univ_two]
          rw [hrew]
          change _ ≤ (N : ℝ) ^ 2
          rw [hN7]
          have hr_tot_mom : (∑ p : P, (rtot p : ℝ) * x p) ≤ 8 := by
            have hsplit : (∑ p : P, (rtot p : ℝ) * x p) =
                (∑ p : P, (r 0 p : ℝ) * x p) +
                (∑ p : P, (r 1 p : ℝ) * x p) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro p _; dsimp [rtot]; push_cast; ring
            rw [hsplit]
            dsimp [k0, k1] at hk02 hk12
            have h0' : (∑ p : P, (r 0 p : ℝ) * x p) ≤ 4 := by
              have := hr_mom 0; rw [hk02] at this; norm_num at this; exact this
            have h1' : (∑ p : P, (r 1 p : ℝ) * x p) ≤ 4 := by
              have := hr_mom 1; rw [hk12] at this; norm_num at this; exact this
            linarith
          exact cactus_weighted_shifted_square_bound_two_c4 b (by omega) x t rtot hx
            (fun p => by
              have h0 := hrle 0 p; have h1 := hrle 1 p
              dsimp [rtot]; dsimp [k0, k1] at hk02 hk12; omega)
            (fun p => by have h := hdlo p; rw [Fin.sum_univ_two] at h; exact h)
            htle ht_mom hr_tot_mom
      · -- q = 2 with at least one cycle of length ≥ 6 (k0 ≥ 3 or k1 ≥ 3)
        have hN9 : 9 ≤ N := by omega
        have hdhi : ∀ p : P, d p ≤ N - 4 := by
          intro p
          have h0 := htle p; have h1 := hrle 0 p; have h2 := hrle 1 p
          dsimp [d]; rw [Fin.sum_univ_two]
          dsimp [k0, k1] at hN2_eq hboth hk0 hk1 ⊢
          omega
        have hmom : (∑ p : P, (d p : ℝ) * x p) ≤ (N : ℝ) + 1 := by
          have h1 : (b : ℝ) + ∑ j : Fin 2, ((2 * k j : ℕ) : ℝ) = (N : ℝ) + 1 := by
            rw [Fin.sum_univ_two]
            have hnat : b + 2 * k0 + 2 * k1 = N + 1 := by omega
            have hcast : ((b + 2 * k0 + 2 * k1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            dsimp [k0, k1] at hcast
            push_cast at hcast ⊢
            linarith
          linarith [htotal_mom]
        exact cactus_weighted_shifted_square_bound_two_long N hN9 x d hx
          (fun p => by have := hdlo p; dsimp [d]; omega) hdhi hmom
  · -- q ≥ 3: apply `cactus_weighted_shifted_square_bound_ge_three`!
    have hdhi : ∀ p : P, d p ≤ N - 1 - q := by
      intro p
      have h1 : ∑ j : Fin q, r j p ≤ ∑ j : Fin q, k j :=
        Finset.sum_le_sum fun j _ => hrle j p
      have h2 : (∑ j : Fin q, k j) + q ≤ ∑ j : Fin q, (2 * k j - 1) := by
        have hpt : ∀ j : Fin q, k j + 1 ≤ 2 * k j - 1 := by
          intro j; have := hk j; omega
        calc
          (∑ j : Fin q, k j) + q = (∑ j : Fin q, k j) + ∑ _j : Fin q, 1 := by simp
          _ = ∑ j : Fin q, (k j + 1) := Finset.sum_add_distrib.symm
          _ ≤ ∑ j : Fin q, (2 * k j - 1) := Finset.sum_le_sum fun j _ => hpt j
      have h3 := htle p
      dsimp [d, N]
      omega
    have hmom : (∑ p : P, (d p : ℝ) * x p) ≤ ((N - 1 + q : ℕ) : ℝ) := by
      have hcast : ((b + ∑ j : Fin q, 2 * k j : ℕ) : ℝ) = ((N - 1 + q : ℕ) : ℝ) := by
        exact_mod_cast hE_eq
      push_cast at hcast htotal_mom ⊢
      linarith [htotal_mom]
    exact cactus_weighted_shifted_square_bound_ge_three N q hq3 hN_ge x d hx
      (fun p => by have := hdlo p; dsimp [d]; omega) hdhi hmom

end Erdos23
