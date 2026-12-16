import Erdos23.GammaBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos23

/-- Arbitrary-capacity cut constraints control the moment whose distance is
the number of selected cuts separating a demand. This is the double-counting
step needed when different cut families have different capacities. -/
theorem cut_finset_capacity_bounds_distance_moment
    {P F : Type*} [Fintype P] [DecidableEq F]
    (cuts : Finset F) (separates : F → P → Bool)
    (x : P → ℝ) (capacity : F → ℝ)
    (hcut : ∀ f ∈ cuts,
      (∑ p, (if separates f p then x p else 0)) ≤ capacity f) :
    (∑ p, (cutFinsetDistance cuts separates p : ℝ) * x p) ≤
      ∑ f ∈ cuts, capacity f := by
  classical
  have hdistance_repr (p : P) :
      (cutFinsetDistance cuts separates p : ℝ) =
        ∑ f ∈ cuts, (if separates f p then (1 : ℝ) else 0) := by
    simp [cutFinsetDistance]
  have hswap :
      (∑ p, (cutFinsetDistance cuts separates p : ℝ) * x p) =
        ∑ f ∈ cuts, ∑ p, (if separates f p then x p else 0) := by
    calc
      _ = ∑ p, ((∑ f ∈ cuts,
            (if separates f p then (1 : ℝ) else 0)) * x p) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← hdistance_repr p]
      _ = ∑ p, ∑ f ∈ cuts,
            (if separates f p then x p else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro f hf
        by_cases h : separates f p <;> simp [h]
      _ = ∑ f ∈ cuts, ∑ p, (if separates f p then x p else 0) := by
        rw [Finset.sum_comm]
  rw [hswap]
  exact Finset.sum_le_sum fun f hf => hcut f hf

/-- Two independent cut families can control the shifted-square objective
when their nonnegative integer contributions add to an eligible distance.
This packages the arithmetic step used in the unicyclic LP-Q argument: bridge
cuts pay for `t`, half-cycle cuts pay for `r`, `d=t+r` is at least one, and
`d≤b+k` with `k≥3`. -/
theorem weighted_shifted_square_bound_of_two_cut_moments
    {ι : Type*} [Fintype ι]
    (b k : ℕ) (hk : 3 ≤ k)
    (x : ι → ℝ) (t r : ι → ℕ)
    (hx : ∀ i, 0 ≤ x i)
    (hdpos : ∀ i, 1 ≤ t i + r i)
    (hdmax : ∀ i, t i + r i ≤ b + k)
    (ht : (∑ i, (t i : ℝ) * x i) ≤ (b : ℝ))
    (hr : (∑ i, (r i : ℝ) * x i) ≤ ((2 * k : ℕ) : ℝ)) :
    (∑ i, (((t i + r i : ℕ) : ℝ) + 1) ^ 2 * x i) ≤
      ((b + 2 * k : ℕ) : ℝ) ^ 2 := by
  classical
  let D : ℝ := (b + k : ℕ)
  let N : ℝ := (b + 2 * k : ℕ)
  have hDplus : D + 3 ≤ N := by
    dsimp [D, N]
    exact_mod_cast (show b + k + 3 ≤ b + 2 * k by omega)
  have hNnonneg : 0 ≤ N := by
    dsimp [N]
    positivity
  have hmoment_eq :
      (∑ i, (((t i + r i : ℕ) : ℝ) * x i)) =
        (∑ i, (t i : ℝ) * x i) + (∑ i, (r i : ℝ) * x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Nat.cast_add]
    ring
  have hmoment :
      (∑ i, (((t i + r i : ℕ) : ℝ) * x i)) ≤ N := by
    rw [hmoment_eq]
    dsimp [N]
    simpa only [Nat.cast_add] using add_le_add ht hr
  have hpoint : ∀ i,
      ((((t i + r i : ℕ) : ℝ) + 1) ^ 2) ≤
        (D + 3) * (((t i + r i : ℕ) : ℝ)) := by
    intro i
    have hlow : (1 : ℝ) ≤ ((t i + r i : ℕ) : ℝ) := by
      exact_mod_cast hdpos i
    have hhigh : ((t i + r i : ℕ) : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast hdmax i
    have hnonneg : (0 : ℝ) ≤ ((t i + r i : ℕ) : ℝ) := by linarith
    have hsq :
        (((t i + r i : ℕ) : ℝ)) ^ 2 ≤
          D * (((t i + r i : ℕ) : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hhigh hnonneg]
    calc
      (((t i + r i : ℕ) : ℝ) + 1) ^ 2 =
          (((t i + r i : ℕ) : ℝ)) ^ 2 +
            2 * (((t i + r i : ℕ) : ℝ)) + 1 := by ring
      _ ≤ D * (((t i + r i : ℕ) : ℝ)) +
            2 * (((t i + r i : ℕ) : ℝ)) +
            (((t i + r i : ℕ) : ℝ)) := by nlinarith [hsq, hlow]
      _ = (D + 3) * (((t i + r i : ℕ) : ℝ)) := by ring
  calc
    _ ≤ ∑ i, (D + 3) * (((t i + r i : ℕ) : ℝ)) * x i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hpoint i) (hx i)
    _ = (D + 3) * ∑ i, (((t i + r i : ℕ) : ℝ) * x i) := by
      calc
        _ = ∑ i, (D + 3) * ((((t i + r i : ℕ) : ℝ) * x i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.mul_sum]
    _ ≤ (D + 3) * N := by
      apply mul_le_mul_of_nonneg_left hmoment
      dsimp [D]
      positivity
    _ ≤ N ^ 2 := by
      nlinarith

/-- Two cut families with arbitrary capacities supply the two moment bounds
needed by `weighted_shifted_square_bound_of_two_cut_moments`. Distances here
are defined as the respective numbers of separating cuts. -/
theorem weighted_shifted_square_bound_of_two_cut_families
    {P F R : Type*} [Fintype P] [DecidableEq F] [DecidableEq R]
    (cutsT : Finset F) (cutsR : Finset R)
    (separatesT : F → P → Bool) (separatesR : R → P → Bool)
    (x : P → ℝ) (capacityT : F → ℝ) (capacityR : R → ℝ)
    (b k : ℕ) (hk : 3 ≤ k)
    (hx : ∀ p, 0 ≤ x p)
    (hpos : ∀ p, 1 ≤ cutFinsetDistance cutsT separatesT p +
      cutFinsetDistance cutsR separatesR p)
    (hdiam : ∀ p, cutFinsetDistance cutsT separatesT p +
      cutFinsetDistance cutsR separatesR p ≤ b + k)
    (hcutT : ∀ f ∈ cutsT,
      (∑ p, (if separatesT f p then x p else 0)) ≤ capacityT f)
    (hcutR : ∀ f ∈ cutsR,
      (∑ p, (if separatesR f p then x p else 0)) ≤ capacityR f)
    (hcapT : (∑ f ∈ cutsT, capacityT f) ≤ (b : ℝ))
    (hcapR : (∑ f ∈ cutsR, capacityR f) ≤ ((2 * k : ℕ) : ℝ)) :
    (∑ p, (((cutFinsetDistance cutsT separatesT p +
      cutFinsetDistance cutsR separatesR p : ℕ) : ℝ) + 1) ^ 2 * x p) ≤
        ((b + 2 * k : ℕ) : ℝ) ^ 2 := by
  let t := cutFinsetDistance cutsT separatesT
  let r := cutFinsetDistance cutsR separatesR
  have ht : (∑ p, (t p : ℝ) * x p) ≤ (b : ℝ) := by
    calc
      _ ≤ ∑ f ∈ cutsT, capacityT f :=
        cut_finset_capacity_bounds_distance_moment
          cutsT separatesT x capacityT hcutT
      _ ≤ (b : ℝ) := hcapT
  have hr : (∑ p, (r p : ℝ) * x p) ≤ ((2 * k : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ f ∈ cutsR, capacityR f :=
        cut_finset_capacity_bounds_distance_moment
          cutsR separatesR x capacityR hcutR
      _ ≤ ((2 * k : ℕ) : ℝ) := hcapR
  have hpos' : ∀ p, 1 ≤ t p + r p := by
    intro p
    simpa [t, r] using hpos p
  have hdiam' : ∀ p, t p + r p ≤ b + k := by
    intro p
    simpa [t, r] using hdiam p
  simpa [t, r] using
    weighted_shifted_square_bound_of_two_cut_moments
      b k hk x t r hx hpos' hdiam' ht hr

end Erdos23
