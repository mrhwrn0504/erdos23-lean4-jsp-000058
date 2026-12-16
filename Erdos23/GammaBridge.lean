module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- If every selected pair has distance at least four, a bound on the sum of
the squared shifted distances bounds the number of selected pairs by one
twenty-fifth of that sum. -/
theorem cardinal_le_n_sq_div_25_of_gamma_bound
    {E : Type*} [DecidableEq E]
    (s : Finset E) (d : E → ℕ) (N : ℕ)
    (hd : ∀ e ∈ s, 4 ≤ d e)
    (hΓ : (∑ e ∈ s, ((d e : ℝ) + 1) ^ 2) ≤ (N : ℝ) ^ 2) :
    (s.card : ℝ) ≤ (N : ℝ) ^ 2 / 25 := by
  have hterm : ∀ e ∈ s, (25 : ℝ) ≤ ((d e : ℝ) + 1) ^ 2 := by
    intro e he
    have hd' : (5 : ℝ) ≤ (d e : ℝ) + 1 := by
      have hcast : (4 : ℝ) ≤ (d e : ℝ) := by exact_mod_cast hd e he
      linarith
    nlinarith
  have hsum : (∑ e ∈ s, (25 : ℝ)) ≤ ∑ e ∈ s, ((d e : ℝ) + 1) ^ 2 := by
    exact Finset.sum_le_sum fun e he => hterm e he
  have hcard : (s.card : ℝ) * 25 = ∑ e ∈ s, (25 : ℝ) := by
    simp
  have hcard' : (s.card : ℝ) * 25 ≤ (N : ℝ) ^ 2 := by
    rw [hcard]
    exact hsum.trans hΓ
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 25)).2 (by nlinarith)

/-- On the eligible pairs (those at distance at least four), the weighted
objective of the indicator of a selected set is exactly the sum over that
set. This is the finite-sum interface needed to identify a feasible LP-Q
demand vector with the graph's Γ sum. -/
theorem eligible_indicator_weighted_objective_eq_sum
    {E : Type*} [Fintype E] [DecidableEq E]
    (s : Finset E) (d : E → ℕ) (w : E → ℝ)
    (hd : ∀ e ∈ s, 4 ≤ d e) :
    (∑ e ∈ Finset.univ.filter (fun e => 4 ≤ d e),
      w e * (if e ∈ s then 1 else 0)) =
      ∑ e ∈ s, w e := by
  classical
  let eligible := Finset.univ.filter (fun e => 4 ≤ d e)
  have hs : s ⊆ eligible := by
    intro e he
    simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hd e he
  have hzero : ∀ e ∈ eligible, e ∉ s →
      w e * (if e ∈ s then 1 else 0) = 0 := by
    intro e _ he
    simp [he]
  have hsum := Finset.sum_subset hs hzero
  calc
    (∑ e ∈ eligible, w e * (if e ∈ s then 1 else 0)) =
        ∑ e ∈ s, w e * (if e ∈ s then 1 else 0) := hsum.symm
    _ = ∑ e ∈ s, w e := by
      apply Finset.sum_congr rfl
      intro e he
      simp [he]



/-- A first-moment distance bound on a tree-like support implies the
squared-distance bound needed by the Γ route. The combinatorial input still
has to prove the distance moment bound; this lemma isolates the exact
arithmetic step. -/
theorem gamma_weighted_le_n_sq_of_distance_moment
    {E : Type*} [Fintype E]
    (x : E → ℝ) (d : E → ℕ) (N : ℕ)
    (hN : 2 ≤ N)
    (hx : ∀ e, 0 ≤ x e)
    (hdlo : ∀ e, 1 ≤ d e)
    (hdhi : ∀ e, d e ≤ N - 1)
    (hmoment : (∑ e, (d e : ℝ) * x e) ≤ (N : ℝ) - 1) :
    (∑ e, ((d e : ℝ) + 1) ^ 2 * x e) ≤ (N : ℝ) ^ 2 := by
  have hNreal : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpoint : ∀ e,
      ((N : ℝ) - 1) * ((d e : ℝ) + 1) ^ 2 ≤
        (N : ℝ) ^ 2 * (d e : ℝ) := by
    intro e
    have hdlo' : (1 : ℝ) ≤ (d e : ℝ) := by exact_mod_cast hdlo e
    have hdhi' : (d e : ℝ) ≤ (N : ℝ) - 1 := by
      have hdNat : d e + 1 ≤ N := by have hde := hdhi e; omega
      have hdCast : (d e : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hdNat
      linarith
    have hfactor :
        0 ≤ ((N : ℝ) - 1 - (d e : ℝ)) *
          (((N : ℝ) - 1) * (d e : ℝ) - 1) :=
      mul_nonneg (sub_nonneg.mpr hdhi') (by nlinarith [hNreal, hdlo'])
    nlinarith [hfactor]
  have hscaled :
      ((N : ℝ) - 1) *
          (∑ e, ((d e : ℝ) + 1) ^ 2 * x e) ≤
        (N : ℝ) ^ 2 * (∑ e, (d e : ℝ) * x e) := by
    calc
      _ = ∑ e, (((N : ℝ) - 1) * ((d e : ℝ) + 1) ^ 2 * x e) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ ≤ ∑ e, ((N : ℝ) ^ 2 * (d e : ℝ) * x e) := by
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_right (hpoint e) (hx e)
      _ = (N : ℝ) ^ 2 * (∑ e, (d e : ℝ) * x e) := by
        calc
          _ = ∑ e, (N : ℝ) ^ 2 * ((d e : ℝ) * x e) := by
            apply Finset.sum_congr rfl
            intro e he
            ring
          _ = _ := by rw [Finset.mul_sum]
  have hscaled' :
      ((N : ℝ) - 1) *
          (∑ e, ((d e : ℝ) + 1) ^ 2 * x e) ≤
        (N : ℝ) ^ 2 * ((N : ℝ) - 1) :=
    hscaled.trans (mul_le_mul_of_nonneg_left hmoment (sq_nonneg (N : ℝ)))
  have hpositive : 0 < (N : ℝ) - 1 := by linarith
  have hdiv := (div_le_iff₀ hpositive).2 hscaled'
  have hcancel :
      (((N : ℝ) - 1) *
          (∑ e, ((d e : ℝ) + 1) ^ 2 * x e)) /
          ((N : ℝ) - 1) =
        ∑ e, ((d e : ℝ) + 1) ^ 2 * x e := by
    exact mul_div_cancel_left₀ _ hpositive.ne'
  rw [hcancel] at hdiv
  exact hdiv



/-- Distance counted by the number of cuts in a finite cut family that
separate a demand pair. -/
def cutFamilyDistance
    {F P : Type*} [Fintype F]
    (separates : F → P → Bool) (p : P) : ℕ :=
  (Finset.univ.filter fun f => separates f p).card

/-- The finite-cardinality estimate used by the unit-cut Γ certificate. -/
theorem cutFamilyDistance_le_card
    {F P : Type*} [Fintype F]
    (separates : F → P → Bool) (p : P) :
    cutFamilyDistance separates p ≤ Fintype.card F := by
  unfold cutFamilyDistance
  calc
    (Finset.univ.filter fun f => separates f p).card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = Fintype.card F := by simp

/-- Unit-capacity cut constraints control the first distance moment: sum each
cut load, then exchange the pair and cut sums. -/
theorem cut_family_unit_capacity_bounds_distance_moment
    {P F : Type*} [Fintype P] [Fintype F]
    (separates : F → P → Bool) (x : P → ℝ) (N : ℕ)
    (hF : Fintype.card F ≤ N - 1)
    (hNpos : 1 ≤ N)
    (hcut : ∀ f,
      (∑ p, (if separates f p then x p else 0)) ≤ 1) :
    (∑ p, (cutFamilyDistance separates p : ℝ) * x p) ≤ (N : ℝ) - 1 := by
  classical
  have hdistance_repr (p : P) :
      (cutFamilyDistance separates p : ℝ) =
        ∑ f, (if separates f p then (1 : ℝ) else 0) := by
    unfold cutFamilyDistance
    simp
  have hswap :
      (∑ p, (cutFamilyDistance separates p : ℝ) * x p) =
        ∑ f, ∑ p, (if separates f p then x p else 0) := by
    calc
      _ = ∑ p, ((∑ f, (if separates f p then (1 : ℝ) else 0)) * x p) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← hdistance_repr p]
      _ = ∑ p, ∑ f, (if separates f p then x p else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro f hf
        by_cases h : separates f p <;> simp [h]
      _ = ∑ f, ∑ p, (if separates f p then x p else 0) := Finset.sum_comm
  have hloads :
      (∑ f, ∑ p, (if separates f p then x p else 0)) ≤
        (Fintype.card F : ℝ) := by
    calc
      _ ≤ ∑ f, (1 : ℝ) := Finset.sum_le_sum fun f _ => hcut f
      _ = (Fintype.card F : ℝ) := by simp
  have hFreal : (Fintype.card F : ℝ) ≤ (N : ℝ) - 1 := by
    calc
      (Fintype.card F : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hF
      _ = (N : ℝ) - 1 := by rw [Nat.cast_sub hNpos]; norm_num
  rw [hswap]
  exact hloads.trans hFreal

/-- Abstract forest certificate: if every demand has positive distance,
there are at most N-1 unit-capacity cuts, and the distance is the number of
separating cuts, then the Γ bound follows. A concrete tree instance must still
supply cuts whose separation count is graph distance. -/
theorem gamma_bound_of_unit_cut_family
    {P F : Type*} [Fintype P] [Fintype F]
    (separates : F → P → Bool) (x : P → ℝ) (N : ℕ)
    (hN : 2 ≤ N)
    (hx : ∀ p, 0 ≤ x p)
    (hpositiveDistance : ∀ p, 1 ≤ cutFamilyDistance separates p)
    (hcut : ∀ f,
      (∑ p, (if separates f p then x p else 0)) ≤ 1)
    (hF : Fintype.card F ≤ N - 1) :
    (∑ p, ((cutFamilyDistance separates p : ℝ) + 1) ^ 2 * x p) ≤
      (N : ℝ) ^ 2 := by
  apply gamma_weighted_le_n_sq_of_distance_moment
    x (cutFamilyDistance separates) N hN hx hpositiveDistance
  · intro p
    exact (cutFamilyDistance_le_card separates p).trans hF
  · exact cut_family_unit_capacity_bounds_distance_moment
      separates x N hF (by omega) hcut



/-- Distance counted over a specified finite family of cuts. -/
@[expose] def cutFinsetDistance
    {F P : Type*} [DecidableEq F]
    (cuts : Finset F) (separates : F → P → Bool) (p : P) : ℕ :=
  (cuts.filter fun f => separates f p).card

/-- The number of selected cuts separating one demand is bounded by the
number of cuts in the finite family. -/
theorem cutFinsetDistance_le_card
    {F P : Type*} [DecidableEq F]
    (cuts : Finset F) (separates : F → P → Bool) (p : P) :
    cutFinsetDistance cuts separates p ≤ cuts.card := by
  unfold cutFinsetDistance
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Summing unit-capacity cut constraints over a specified finite cut family
bounds the first distance moment, where distance counts separating cuts. -/
theorem cut_finset_unit_capacity_bounds_distance_moment
    {P F : Type*} [Fintype P] [DecidableEq F]
    (cuts : Finset F) (separates : F → P → Bool)
    (x : P → ℝ) (N : ℕ)
    (hCuts : cuts.card ≤ N - 1)
    (hNpos : 1 ≤ N)
    (hcut : ∀ f ∈ cuts,
      (∑ p, (if separates f p then x p else 0)) ≤ 1) :
    (∑ p, (cutFinsetDistance cuts separates p : ℝ) * x p) ≤
      (N : ℝ) - 1 := by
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
  have hloads :
      (∑ f ∈ cuts, ∑ p, (if separates f p then x p else 0)) ≤
        (cuts.card : ℝ) := by
    calc
      _ ≤ ∑ f ∈ cuts, (1 : ℝ) :=
        Finset.sum_le_sum fun f hf => hcut f hf
      _ = (cuts.card : ℝ) := by simp
  have hCutsReal : (cuts.card : ℝ) ≤ (N : ℝ) - 1 := by
    calc
      (cuts.card : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hCuts
      _ = (N : ℝ) - 1 := by rw [Nat.cast_sub hNpos]; norm_num
  rw [hswap]
  exact hloads.trans hCutsReal

/-- A finite cut-family unit-load certificate proves the Γ bound. -/
theorem gamma_bound_of_unit_cut_finset
    {P F : Type*} [Fintype P] [DecidableEq F]
    (cuts : Finset F) (separates : F → P → Bool)
    (x : P → ℝ) (d : P → ℕ) (N : ℕ)
    (hN : 2 ≤ N)
    (hx : ∀ p, 0 ≤ x p)
    (hdpos : ∀ p, 1 ≤ d p)
    (hdupper : ∀ p, d p ≤ N - 1)
    (hdist : ∀ p, d p = cutFinsetDistance cuts separates p)
    (hCuts : cuts.card ≤ N - 1)
    (hcut : ∀ f ∈ cuts,
      (∑ p, (if separates f p then x p else 0)) ≤ 1) :
    (∑ p, ((d p : ℝ) + 1) ^ 2 * x p) ≤ (N : ℝ) ^ 2 := by
  have hsumEq :
      (∑ p : P, (d p : ℝ) * x p) =
        ∑ p : P, (cutFinsetDistance cuts separates p : ℝ) * x p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hdist p]
  have hmoment :
      (∑ p : P, (d p : ℝ) * x p) ≤ (N : ℝ) - 1 := by
    calc
      _ = ∑ p : P, (cutFinsetDistance cuts separates p : ℝ) * x p := hsumEq
      _ ≤ _ := cut_finset_unit_capacity_bounds_distance_moment
        cuts separates x N hCuts (by omega) hcut
  exact gamma_weighted_le_n_sq_of_distance_moment
    x d N hN hx hdpos hdupper hmoment

end Erdos23
