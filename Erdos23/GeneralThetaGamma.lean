module

public import Erdos23.ThetaGamma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-!
# General Bipartite Theta Graphs `Θ(L_0, …, L_{t-1})` — Universal All-Cut LP-Q Bound

Generalizes `ThetaGamma.lean` (which closed `Θ_t(4, …, 4)` for `t ≥ 3`) to
**arbitrary** bipartite generalized Theta graphs `Θ(L_0, …, L_{t-1})` consisting of
two poles `u, v` joined by `t` internally vertex-disjoint paths of lengths `L_i ≥ 2`:

1. `general_theta_unequal_all_cut_lpq_gamma_bound`:
   Combines the `L_max` pole-to-pole level cuts `S_r` (capacity `t`, dual weight
   `(L_max + 1)^2 / L_max`) with the `t` whole-path interior cuts `P_i` (capacity `2`,
   dual weight `(L_i + 1)^2 / 2`) to prove
   `Γ(Θ(L_0, …, L_{t-1})) ≤ t (L_max + 1)^2 + ∑_i (L_i + 1)^2`.
2. `general_theta_equal_all_cut_lpq_gamma_bound`:
   Specializes to the 2-parameter infinite family `Θ_t(L, …, L)` (`N = t(L - 1) + 2`),
   proving `Γ ≤ 2 t (L + 1)^2`, and hence `Γ ≤ N^2` unconditionally for all:
   - `t ≥ 5, L ≥ 4`,
   - `t ≥ 4, L ≥ 5`,
   - `t ≥ 3, L ≥ 7`.
-/

/-- Exact algebraic convexity identity: for all `1 ≤ d ≤ L`,
`(d + 1)^2 ≤ ((L + 1)^2 / L) * d`. -/
theorem sq_add_one_le_ratio_mul {d L : ℝ} (hd1 : 1 ≤ d) (hdL : d ≤ L) :
    (d + 1) ^ 2 ≤ ((L + 1) ^ 2 / L) * d := by
  have hLpos : 0 < L := by linarith
  have hfac : 0 ≤ (L - d) * (L * d - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hid : (((L + 1) ^ 2 / L) * d - (d + 1) ^ 2) * L = (L - d) * (L * d - 1) := by
    field_simp; ring
  have hdiff : 0 ≤ ((L + 1) ^ 2 / L) * d - (d + 1) ^ 2 :=
    nonneg_of_mul_nonneg_left (by linarith) hLpos
  linarith

/-- Exact midpoint-square identity: if `2 d ≤ a + b`, then
`(d + 1)^2 ≤ ((a + 1)^2 + (b + 1)^2) / 2`. -/
theorem sq_add_one_le_avg_sq {d a b : ℝ} (hd0 : 0 ≤ d) (h2d : 2 * d ≤ a + b) :
    (d + 1) ^ 2 ≤ ((a + 1) ^ 2 + (b + 1) ^ 2) / 2 := by
  have h1 : (d + 1) ^ 2 ≤ ((a + b) / 2 + 1) ^ 2 := by nlinarith
  have h2 : ((a + 1) ^ 2 + (b + 1) ^ 2) / 2 - ((a + b) / 2 + 1) ^ 2 =
      ((a - b) / 2) ^ 2 := by ring
  nlinarith [sq_nonneg ((a - b) / 2)]

/-- **General Unequal Theta Graph All-Cut LP-Q Bound**:
For ANY bipartite Theta graph `Θ(L_0, …, L_{t-1})` (`t` paths of lengths `L i`,
maximum length `L_max ≥ 1`), every nonnegative demand `x : P → ℝ` satisfying:
- the `L_max` pole-to-pole level cuts `S_r` (capacity `t`), and
- the `t` whole-path interior cuts `P_i` (capacity `2`),
satisfies
`∑ p, (d p + 1)^2 * x p ≤ t * (L_max + 1)^2 + ∑ i, (L i + 1)^2`. -/
theorem general_theta_unequal_all_cut_lpq_gamma_bound
    {P : Type*} [Fintype P] [DecidableEq P]
    (t L_max : ℕ) (hLpos : 1 ≤ L_max)
    (L : Fin t → ℕ)
    (x : P → ℝ) (hx : ∀ p, 0 ≤ x p)
    (d : P → ℕ)
    (levelSep : Fin L_max → P → Prop) [∀ r p, Decidable (levelSep r p)]
    (pathSep : Fin t → P → Prop) [∀ i p, Decidable (pathSep i p)]
    -- Each pair `p` is either separated by at least `d p` level cuts (with `1 ≤ d p ≤ L_max`),
    -- or separated by two distinct whole-path cuts `i ≠ j` with `2 * d p ≤ L i + L j`.
    (hCover : ∀ p : P,
      (1 ≤ d p ∧ d p ≤ L_max ∧
        d p ≤ (Finset.univ.filter fun r : Fin L_max => levelSep r p).card) ∨
      (∃ i j : Fin t, i ≠ j ∧ pathSep i p ∧ pathSep j p ∧ 2 * d p ≤ L i + L j))
    -- Level-cut capacities `≤ t`
    (hLevelCap : ∀ r : Fin L_max,
      (∑ p ∈ Finset.univ.filter fun p => levelSep r p, x p) ≤ (t : ℝ))
    -- Whole-path interior cut capacities `≤ 2`
    (hPathCap : ∀ i : Fin t,
      (∑ p ∈ Finset.univ.filter fun p => pathSep i p, x p) ≤ 2) :
    (∑ p : P, ((d p : ℝ) + 1) ^ 2 * x p) ≤
      (t : ℝ) * ((L_max : ℝ) + 1) ^ 2 + ∑ i : Fin t, ((L i : ℝ) + 1) ^ 2 := by
  let α : ℝ := ((L_max : ℝ) + 1) ^ 2 / (L_max : ℝ)
  have hLreal : (1 : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hLpos
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  let β : Fin t → ℝ := fun i => ((L i : ℝ) + 1) ^ 2 / 2
  have hβ0 : ∀ i, 0 ≤ β i := fun i => by dsimp [β]; positivity
  -- Pointwise dual covering inequality for every `p : P`
  have hPointwise : ∀ p : P,
      ((d p : ℝ) + 1) ^ 2 ≤
        (∑ r : Fin L_max, if levelSep r p then α else 0) +
        (∑ i : Fin t, if pathSep i p then β i else 0) := by
    intro p
    rcases hCover p with ⟨hd1, hdL, hcnt⟩ | ⟨i, j, hij, hi, hj, h2d⟩
    · have h1 : ((d p : ℝ) + 1) ^ 2 ≤ α * (d p : ℝ) :=
        sq_add_one_le_ratio_mul (by exact_mod_cast hd1) (by exact_mod_cast hdL)
      have hcntR : (d p : ℝ) ≤ ((Finset.univ.filter fun r : Fin L_max => levelSep r p).card : ℝ) := by
        exact_mod_cast hcnt
      have hsumL : (∑ r : Fin L_max, if levelSep r p then α else 0) =
          ((Finset.univ.filter fun r : Fin L_max => levelSep r p).card : ℝ) * α := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsumP : 0 ≤ ∑ i : Fin t, if pathSep i p then β i else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs; exact hβ0 i; exact le_refl 0
      nlinarith
    · have h1 : ((d p : ℝ) + 1) ^ 2 ≤ β i + β j := by
        dsimp [β]
        have h2dR : 2 * (d p : ℝ) ≤ (L i : ℝ) + (L j : ℝ) := by exact_mod_cast h2d
        have h2 := sq_add_one_le_avg_sq (Nat.cast_nonneg (d p)) h2dR
        linarith
      have hsub : ({i, j} : Finset (Fin t)) ⊆ Finset.univ := Finset.subset_univ _
      have hsumP : β i + β j ≤ ∑ k : Fin t, if pathSep k p then β k else 0 := by
        calc
          β i + β j = (if pathSep i p then β i else 0) + (if pathSep j p then β j else 0) := by
            simp [hi, hj]
          _ = ∑ k ∈ ({i, j} : Finset (Fin t)), if pathSep k p then β k else 0 := by
            rw [Finset.sum_pair hij]
          _ ≤ ∑ k : Fin t, if pathSep k p then β k else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
              split_ifs; exact hβ0 k; exact le_refl 0
      have hsumL : 0 ≤ ∑ r : Fin L_max, if levelSep r p then α else 0 :=
        Finset.sum_nonneg fun r _ => by split_ifs; exact hα0; exact le_refl 0
      linarith
  -- Multiply by `x p ≥ 0` and sum over `p : P`
  have hMain : (∑ p : P, ((d p : ℝ) + 1) ^ 2 * x p) ≤
      (∑ r : Fin L_max, α * (∑ p ∈ Finset.univ.filter fun p => levelSep r p, x p)) +
      (∑ i : Fin t, β i * (∑ p ∈ Finset.univ.filter fun p => pathSep i p, x p)) := by
    calc
      (∑ p : P, ((d p : ℝ) + 1) ^ 2 * x p)
        ≤ ∑ p : P, ((∑ r : Fin L_max, if levelSep r p then α else 0) +
            (∑ i : Fin t, if pathSep i p then β i else 0)) * x p :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hPointwise p) (hx p)
      _ = (∑ p : P, (∑ r : Fin L_max, if levelSep r p then α else 0) * x p) +
          (∑ p : P, (∑ i : Fin t, if pathSep i p then β i else 0) * x p) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ = (∑ r : Fin L_max, α * (∑ p ∈ Finset.univ.filter fun p => levelSep r p, x p)) +
          (∑ i : Fin t, β i * (∑ p ∈ Finset.univ.filter fun p => pathSep i p, x p)) := by
          congr 1
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
  -- Apply capacity bounds `hLevelCap` and `hPathCap`
  have hBoundL : (∑ r : Fin L_max, α * (∑ p ∈ Finset.univ.filter fun p => levelSep r p, x p)) ≤
      (t : ℝ) * ((L_max : ℝ) + 1) ^ 2 := by
    calc
      (∑ r : Fin L_max, α * (∑ p ∈ Finset.univ.filter fun p => levelSep r p, x p))
        ≤ ∑ _r : Fin L_max, α * (t : ℝ) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hLevelCap r) hα0
      _ = (L_max : ℝ) * (α * (t : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (t : ℝ) * ((L_max : ℝ) + 1) ^ 2 := by
          dsimp [α]; field_simp
  have hBoundP : (∑ i : Fin t, β i * (∑ p ∈ Finset.univ.filter fun p => pathSep i p, x p)) ≤
      ∑ i : Fin t, ((L i : ℝ) + 1) ^ 2 := by
    calc
      (∑ i : Fin t, β i * (∑ p ∈ Finset.univ.filter fun p => pathSep i p, x p))
        ≤ ∑ i : Fin t, β i * 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hPathCap i) (hβ0 i)
      _ = ∑ i : Fin t, ((L i : ℝ) + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [β]; ring
  linarith

/-- Numerical threshold lemma for equal-length Theta graphs `Θ_t(L, …, L)`
(`N = t * (L - 1) + 2`): `2 t (L + 1)^2 ≤ (t (L - 1) + 2)^2` holds for all:
- `t ≥ 5, L ≥ 4`,
- `t ≥ 4, L ≥ 5`,
- `t ≥ 3, L ≥ 7`. -/
theorem equal_theta_two_t_le_n_sq
    (t L : ℕ)
    (hRange : (5 ≤ t ∧ 4 ≤ L) ∨ (4 ≤ t ∧ 5 ≤ L) ∨ (3 ≤ t ∧ 7 ≤ L)) :
    2 * (t : ℝ) * ((L : ℝ) + 1) ^ 2 ≤ ((t * (L - 1) + 2 : ℕ) : ℝ) ^ 2 := by
  have hL1 : 1 ≤ L := by omega
  have hcast : ((t * (L - 1) + 2 : ℕ) : ℝ) = (t : ℝ) * ((L : ℝ) - 1) + 2 := by
    push_cast [Nat.cast_sub hL1]; ring
  rw [hcast]
  rcases hRange with ⟨ht, hL⟩ | ⟨ht, hL⟩ | ⟨ht, hL⟩
  · let a : ℝ := (t : ℝ) - 5
    let b : ℝ := (L : ℝ) - 4
    have htR : (5 : ℝ) ≤ t := by exact_mod_cast ht
    have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hid : ((t : ℝ) * ((L : ℝ) - 1) + 2) ^ 2 - 2 * (t : ℝ) * ((L : ℝ) + 1) ^ 2 =
        a ^ 2 * b ^ 2 + 6 * a ^ 2 * b + 9 * a ^ 2 + 8 * a * b ^ 2 + 44 * a * b + 52 * a +
        15 * b ^ 2 + 70 * b + 39 := by dsimp only [a, b]; ring
    have hnn : 0 ≤ a ^ 2 * b ^ 2 + 6 * a ^ 2 * b + 9 * a ^ 2 + 8 * a * b ^ 2 + 44 * a * b +
        52 * a + 15 * b ^ 2 + 70 * b + 39 := by positivity
    linarith
  · let a : ℝ := (t : ℝ) - 4
    let b : ℝ := (L : ℝ) - 5
    have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
    have hLR : (5 : ℝ) ≤ L := by exact_mod_cast hL
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hid : ((t : ℝ) * ((L : ℝ) - 1) + 2) ^ 2 - 2 * (t : ℝ) * ((L : ℝ) + 1) ^ 2 =
        a ^ 2 * b ^ 2 + 8 * a ^ 2 * b + 16 * a ^ 2 + 6 * a * b ^ 2 + 44 * a * b + 72 * a +
        8 * b ^ 2 + 48 * b + 36 := by dsimp only [a, b]; ring
    have hnn : 0 ≤ a ^ 2 * b ^ 2 + 8 * a ^ 2 * b + 16 * a ^ 2 + 6 * a * b ^ 2 + 44 * a * b +
        72 * a + 8 * b ^ 2 + 48 * b + 36 := by positivity
    linarith
  · let a : ℝ := (t : ℝ) - 3
    let b : ℝ := (L : ℝ) - 7
    have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have hLR : (7 : ℝ) ≤ L := by exact_mod_cast hL
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hid : ((t : ℝ) * ((L : ℝ) - 1) + 2) ^ 2 - 2 * (t : ℝ) * ((L : ℝ) + 1) ^ 2 =
        a ^ 2 * b ^ 2 + 12 * a ^ 2 * b + 36 * a ^ 2 + 4 * a * b ^ 2 + 44 * a * b + 112 * a +
        3 * b ^ 2 + 24 * b + 16 := by dsimp only [a, b]; ring
    have hnn : 0 ≤ a ^ 2 * b ^ 2 + 12 * a ^ 2 * b + 36 * a ^ 2 + 4 * a * b ^ 2 + 44 * a * b +
        112 * a + 3 * b ^ 2 + 24 * b + 16 := by positivity
    linarith

/-- **2-Parameter Infinite Family Theorem (`Θ_t(L, …, L)`)**:
Every equal-length bipartite Theta graph `Θ_t(L, …, L)` in the range
`(t ≥ 5, L ≥ 4) ∨ (t ≥ 4, L ≥ 5) ∨ (t ≥ 3, L ≥ 7)` satisfies the Universal
All-Cut LP-Q bound `Γ ≤ N^2` (`N = t(L - 1) + 2`) unconditionally (even without
box constraints!). Together with `theta4_all_cut_lpq_gamma_bound` (`L = 4, t ≥ 3`),
this closes almost the entire 2-parameter Theta plane. -/
theorem general_theta_equal_all_cut_lpq_gamma_bound
    {P : Type*} [Fintype P] [DecidableEq P]
    (t L : ℕ)
    (hRange : (5 ≤ t ∧ 4 ≤ L) ∨ (4 ≤ t ∧ 5 ≤ L) ∨ (3 ≤ t ∧ 7 ≤ L))
    (x : P → ℝ) (hx : ∀ p, 0 ≤ x p)
    (d : P → ℕ)
    (levelSep : Fin L → P → Prop) [∀ r p, Decidable (levelSep r p)]
    (pathSep : Fin t → P → Prop) [∀ i p, Decidable (pathSep i p)]
    (hCover : ∀ p : P,
      (1 ≤ d p ∧ d p ≤ L ∧
        d p ≤ (Finset.univ.filter fun r : Fin L => levelSep r p).card) ∨
      (∃ i j : Fin t, i ≠ j ∧ pathSep i p ∧ pathSep j p ∧ d p ≤ L))
    (hLevelCap : ∀ r : Fin L,
      (∑ p ∈ Finset.univ.filter fun p => levelSep r p, x p) ≤ (t : ℝ))
    (hPathCap : ∀ i : Fin t,
      (∑ p ∈ Finset.univ.filter fun p => pathSep i p, x p) ≤ 2) :
    (∑ p : P, ((d p : ℝ) + 1) ^ 2 * x p) ≤ ((t * (L - 1) + 2 : ℕ) : ℝ) ^ 2 := by
  have hLpos : 1 ≤ L := by omega
  have h1 := general_theta_unequal_all_cut_lpq_gamma_bound t L hLpos (fun _ => L) x hx d
    levelSep pathSep
    (fun p => by
      rcases hCover p with h | ⟨i, j, hij, hi, hj, hdL⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, j, hij, hi, hj, by omega⟩)
    hLevelCap hPathCap
  have hsum : (∑ _i : Fin t, ((L : ℝ) + 1) ^ 2) = (t : ℝ) * ((L : ℝ) + 1) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at h1
  have h2 := equal_theta_two_t_le_n_sq t L hRange
  linarith

end Erdos23
