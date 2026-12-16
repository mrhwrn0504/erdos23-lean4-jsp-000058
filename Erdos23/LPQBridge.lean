module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Abstract finite LP-Q feasibility: demands lie in `[0,1]`, and the sum of
demands separated by each cut is bounded by that cut's capacity. -/
@[expose]
def lpqFeasible {E C : Type*} [Fintype E] [DecidableEq E]
    (eligible : Finset E) (separated : C → E → Bool)
    (capacity : C → ℝ) (x : E → ℝ) : Prop :=
  (∀ e ∈ eligible, 0 ≤ x e ∧ x e ≤ 1) ∧
  ∀ c, (∑ e ∈ eligible.filter (fun e => separated c e), x e) ≤ capacity c

/-- Weighted LP-Q objective on the eligible demand pairs. -/
@[expose] def lpqObjective {E : Type*} [DecidableEq E]
    (eligible : Finset E) (weight x : E → ℝ) : ℝ :=
  ∑ e ∈ eligible, weight e * x e

private theorem lpq_weighted_cut_sum_swap
    {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
    (eligible : Finset E) (y : C → ℚ) (x : E → ℚ) (a : C → E → ℚ) :
    (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) =
      ∑ c, y c * (∑ e ∈ eligible, a c e * x e) := by
  classical
  calc
    (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) =
        ∑ e ∈ eligible, ∑ c, y c * a c e * x e := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.sum_mul]
    _ = ∑ c, ∑ e ∈ eligible, y c * a c e * x e := by
          rw [Finset.sum_comm]
    _ = ∑ c, y c * (∑ e ∈ eligible, a c e * x e) := by
          apply Finset.sum_congr rfl
          intro c hc
          calc
            (∑ e ∈ eligible, y c * a c e * x e) =
                ∑ e ∈ eligible, y c * (a c e * x e) := by
                  apply Finset.sum_congr rfl
                  intro e he
                  ring
            _ = y c * (∑ e ∈ eligible, a c e * x e) := by
                  rw [← Finset.mul_sum]

/-- Exact weak duality for the finite LP-Q model with unit upper bounds.
The cut multipliers cover every objective coefficient, and the additional
nonnegative multipliers certify the constraints `x e ≤ 1`. -/
theorem lpq_exact_dual_certificate_sound
    {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
    (eligible : Finset E) (separated : C → E → Bool)
    (capacity : C → ℚ) (weight x : E → ℚ) (y : C → ℚ) (z : E → ℚ)
    (hx0 : ∀ e ∈ eligible, 0 ≤ x e)
    (hx1 : ∀ e ∈ eligible, x e ≤ 1)
    (hcuts : ∀ c,
      (∑ e ∈ eligible.filter (fun e => separated c e), x e) ≤ capacity c)
    (hy : ∀ c, 0 ≤ y c)
    (hz : ∀ e ∈ eligible, 0 ≤ z e)
    (hcover : ∀ e ∈ eligible,
      weight e ≤ (∑ c, y c * (if separated c e then (1 : ℚ) else 0)) + z e) :
    (∑ e ∈ eligible, weight e * x e) ≤
      (∑ c, capacity c * y c) + ∑ e ∈ eligible, z e := by
  classical
  let a : C → E → ℚ := fun c e => if separated c e then 1 else 0
  have hfilter : ∀ c,
      (∑ e ∈ eligible, a c e * x e) =
        ∑ e ∈ eligible.filter (fun e => separated c e), x e := by
    intro c
    calc
      (∑ e ∈ eligible, a c e * x e) =
          ∑ e ∈ eligible, if separated c e then x e else 0 := by
            apply Finset.sum_congr rfl
            intro e he
            by_cases hsep : separated c e <;> simp [a, hsep]
      _ = ∑ e ∈ eligible.filter (fun e => separated c e), x e := by
            rw [Finset.sum_filter]
  calc
    (∑ e ∈ eligible, weight e * x e) ≤
        ∑ e ∈ eligible,
          ((∑ c, y c * a c e) + z e) * x e := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_right (hcover e he) (hx0 e he)
    _ = (∑ c, y c * (∑ e ∈ eligible.filter
          (fun e => separated c e), x e)) +
          ∑ e ∈ eligible, z e * x e := by
      calc
        (∑ e ∈ eligible,
            ((∑ c, y c * a c e) + z e) * x e) =
            (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) +
              ∑ e ∈ eligible, z e * x e := by
          calc
            (∑ e ∈ eligible,
                ((∑ c, y c * a c e) + z e) * x e) =
                ∑ e ∈ eligible,
                  ((∑ c, y c * a c e) * x e + z e * x e) := by
                apply Finset.sum_congr rfl
                intro e he
                ring
            _ = (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) +
                ∑ e ∈ eligible, z e * x e := by
                  rw [Finset.sum_add_distrib]
        _ = (∑ c, y c * (∑ e ∈ eligible, a c e * x e)) +
              ∑ e ∈ eligible, z e * x e := by
                rw [lpq_weighted_cut_sum_swap]
        _ = (∑ c, y c * (∑ e ∈ eligible.filter
              (fun e => separated c e), x e)) +
              ∑ e ∈ eligible, z e * x e := by
                congr 1
                apply Finset.sum_congr rfl
                intro c hc
                rw [hfilter]
    _ ≤ (∑ c, capacity c * y c) + ∑ e ∈ eligible, z e := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro c hc
        calc
          y c * (∑ e ∈ eligible.filter (fun e => separated c e), x e) ≤
              y c * capacity c := mul_le_mul_of_nonneg_left (hcuts c) (hy c)
          _ = capacity c * y c := by ring
      · apply Finset.sum_le_sum
        intro e he
        calc
          z e * x e ≤ z e * 1 := mul_le_mul_of_nonneg_left (hx1 e he) (hz e he)
          _ = z e := by ring

private theorem lpq_real_weighted_cut_sum_swap
    {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
    (eligible : Finset E) (y : C → ℝ) (x : E → ℝ) (a : C → E → ℝ) :
    (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) =
      ∑ c, y c * (∑ e ∈ eligible, a c e * x e) := by
  classical
  calc
    (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) =
        ∑ e ∈ eligible, ∑ c, y c * a c e * x e := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.sum_mul]
    _ = ∑ c, ∑ e ∈ eligible, y c * a c e * x e := by
          rw [Finset.sum_comm]
    _ = ∑ c, y c * (∑ e ∈ eligible, a c e * x e) := by
          apply Finset.sum_congr rfl
          intro c hc
          calc
            (∑ e ∈ eligible, y c * a c e * x e) =
                ∑ e ∈ eligible, y c * (a c e * x e) := by
                  apply Finset.sum_congr rfl
                  intro e he
                  ring
            _ = y c * (∑ e ∈ eligible, a c e * x e) := by
                  rw [← Finset.mul_sum]

/-- Weak duality for the real LP-Q relaxation. In contrast with the rational
certificate lemma above, the primal demand vector here may be any real vector;
this is the form needed to apply exact rational dual certificates to the
real-valued LP-Q definition. -/
theorem lpq_real_dual_certificate_sound
    {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
    (eligible : Finset E) (separated : C → E → Bool)
    (capacity : C → ℝ) (weight x : E → ℝ) (y : C → ℝ) (z : E → ℝ)
    (hx0 : ∀ e ∈ eligible, 0 ≤ x e)
    (hx1 : ∀ e ∈ eligible, x e ≤ 1)
    (hcuts : ∀ c,
      (∑ e ∈ eligible.filter (fun e => separated c e), x e) ≤ capacity c)
    (hy : ∀ c, 0 ≤ y c)
    (hz : ∀ e ∈ eligible, 0 ≤ z e)
    (hcover : ∀ e ∈ eligible,
      weight e ≤ (∑ c, y c * (if separated c e then (1 : ℝ) else 0)) + z e) :
    (∑ e ∈ eligible, weight e * x e) ≤
      (∑ c, capacity c * y c) + ∑ e ∈ eligible, z e := by
  classical
  let a : C → E → ℝ := fun c e => if separated c e then 1 else 0
  have hfilter : ∀ c,
      (∑ e ∈ eligible, a c e * x e) =
        ∑ e ∈ eligible.filter (fun e => separated c e), x e := by
    intro c
    calc
      (∑ e ∈ eligible, a c e * x e) =
          ∑ e ∈ eligible, if separated c e then x e else 0 := by
            apply Finset.sum_congr rfl
            intro e he
            by_cases hsep : separated c e <;> simp [a, hsep]
      _ = ∑ e ∈ eligible.filter (fun e => separated c e), x e := by
            rw [Finset.sum_filter]
  calc
    (∑ e ∈ eligible, weight e * x e) ≤
        ∑ e ∈ eligible,
          ((∑ c, y c * a c e) + z e) * x e := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_right (hcover e he) (hx0 e he)
    _ = (∑ c, y c * (∑ e ∈ eligible.filter
          (fun e => separated c e), x e)) +
          ∑ e ∈ eligible, z e * x e := by
      calc
        (∑ e ∈ eligible,
            ((∑ c, y c * a c e) + z e) * x e) =
            (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) +
              ∑ e ∈ eligible, z e * x e := by
          calc
            (∑ e ∈ eligible,
                ((∑ c, y c * a c e) + z e) * x e) =
                ∑ e ∈ eligible,
                  ((∑ c, y c * a c e) * x e + z e * x e) := by
                apply Finset.sum_congr rfl
                intro e he
                ring
            _ = (∑ e ∈ eligible, (∑ c, y c * a c e) * x e) +
                ∑ e ∈ eligible, z e * x e := by
                  rw [Finset.sum_add_distrib]
        _ = (∑ c, y c * (∑ e ∈ eligible, a c e * x e)) +
              ∑ e ∈ eligible, z e * x e := by
                congr 1
                exact lpq_real_weighted_cut_sum_swap eligible y x a
        _ = (∑ c, y c * (∑ e ∈ eligible.filter
              (fun e => separated c e), x e)) +
              ∑ e ∈ eligible, z e * x e := by
                congr 1
                apply Finset.sum_congr rfl
                intro c hc
                rw [hfilter]
    _ ≤ (∑ c, capacity c * y c) + ∑ e ∈ eligible, z e := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro c hc
        calc
          y c * (∑ e ∈ eligible.filter (fun e => separated c e), x e) ≤
              y c * capacity c := mul_le_mul_of_nonneg_left (hcuts c) (hy c)
          _ = capacity c * y c := by ring
      · apply Finset.sum_le_sum
        intro e he
        calc
          z e * x e ≤ z e * 1 := mul_le_mul_of_nonneg_left (hx1 e he) (hz e he)
          _ = z e := by ring

/-- An exact rational dual certificate bounds every real feasible primal
vector for the corresponding rational LP-Q data. This is the formal bridge
needed to use solver-free rational certificates for the real-valued LP-Q
relaxation. -/
theorem lpq_rational_dual_certificate_sound_for_real_primal
    {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
    (eligible : Finset E) (separated : C → E → Bool)
    (capacity : C → ℚ) (weight : E → ℚ) (x : E → ℝ)
    (y : C → ℚ) (z : E → ℚ)
    (hx0 : ∀ e ∈ eligible, 0 ≤ x e)
    (hx1 : ∀ e ∈ eligible, x e ≤ 1)
    (hcuts : ∀ c,
      (∑ e ∈ eligible.filter (fun e => separated c e), x e) ≤
        (capacity c : ℝ))
    (hy : ∀ c, 0 ≤ y c)
    (hz : ∀ e ∈ eligible, 0 ≤ z e)
    (hcover : ∀ e ∈ eligible,
      weight e ≤
        (∑ c, y c * (if separated c e then (1 : ℚ) else 0)) + z e) :
    (∑ e ∈ eligible, (weight e : ℝ) * x e) ≤
      (∑ c, (capacity c : ℝ) * (y c : ℝ)) +
        ∑ e ∈ eligible, (z e : ℝ) := by
  have hy' : ∀ c, 0 ≤ (y c : ℝ) := by
    intro c
    exact_mod_cast hy c
  have hz' : ∀ e ∈ eligible, 0 ≤ (z e : ℝ) := by
    intro e he
    exact_mod_cast hz e he
  have hcover' : ∀ e ∈ eligible,
      (weight e : ℝ) ≤
        (∑ c, (y c : ℝ) *
          (if separated c e then (1 : ℝ) else 0)) + (z e : ℝ) := by
    intro e he
    have hsum :
        ((∑ c, y c * (if separated c e then (1 : ℚ) else 0) : ℚ) : ℝ) =
          ∑ c, (y c : ℝ) *
            (if separated c e then (1 : ℝ) else 0) := by
      rw [Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Rat.cast_mul]
      by_cases hsep : separated c e = true <;> simp [hsep]
    have hc : (weight e : ℝ) ≤
        ((∑ c, y c * (if separated c e then (1 : ℚ) else 0) : ℚ) : ℝ) +
          (z e : ℝ) := by
      exact_mod_cast hcover e he
    rw [hsum] at hc
    exact hc
  exact lpq_real_dual_certificate_sound eligible separated
    (fun c => (capacity c : ℝ)) (fun e => (weight e : ℝ)) x
    (fun c => (y c : ℝ)) (fun e => (z e : ℝ))
    hx0 hx1 hcuts hy' hz' hcover'

/-- A feasible demand vector on a subset of the eligible pairs extends by zero
to a feasible vector on the full eligible set. -/
theorem lpq_extend_feasible_by_zero
    {E C : Type*} [Fintype E] [DecidableEq E]
    (eligible selected : Finset E) (separated : C → E → Bool)
    (capacity : C → ℝ) (x : E → ℝ) (hsub : selected ⊆ eligible)
    (hx : lpqFeasible selected separated capacity x) :
    lpqFeasible eligible separated capacity
      (fun e => if e ∈ selected then x e else 0) := by
  classical
  constructor
  · intro e he
    by_cases hs : e ∈ selected
    · simpa [hs] using hx.1 e hs
    · simp [hs]
  · intro c
    let full := eligible.filter (fun e => separated c e)
    let part := selected.filter (fun e => separated c e)
    have hpart : part ⊆ full := by
      intro e he
      simp only [part, full, Finset.mem_filter] at he ⊢
      exact ⟨hsub he.1, he.2⟩
    have hzero : ∀ e ∈ full, e ∉ part →
        (if e ∈ selected then x e else 0) = 0 := by
      intro e he hnot
      by_cases hs : e ∈ selected
      · have hsep : separated c e = true := (Finset.mem_filter.mp he).2
        have : e ∈ part := Finset.mem_filter.mpr ⟨hs, hsep⟩
        exact (hnot this).elim
      · simp [hs]
    have hsum := Finset.sum_subset hpart hzero
    have hpartsum :
        (∑ e ∈ part, if e ∈ selected then x e else 0) =
          ∑ e ∈ part, x e := by
      apply Finset.sum_congr rfl
      intro e he
      have hs : e ∈ selected := (Finset.mem_filter.mp he).1
      simp [hs]
    calc
      (∑ e ∈ full, if e ∈ selected then x e else 0) =
          ∑ e ∈ part, if e ∈ selected then x e else 0 := hsum.symm
      _ = ∑ e ∈ part, x e := hpartsum
      _ ≤ capacity c := hx.2 c

/-- A zero-one demand supported on `s` is feasible whenever `s` is eligible
and its separated mass obeys every cut capacity. -/
theorem lpq_indicator_feasible_of_cut_bounds
    {E C : Type*} [Fintype E] [DecidableEq E]
    (eligible s : Finset E) (separated : C → E → Bool)
    (capacity : C → ℝ) (_hsub : s ⊆ eligible)
    (hcuts : ∀ c,
      (∑ e ∈ eligible.filter (fun e => separated c e),
        if e ∈ s then (1 : ℝ) else 0) ≤ capacity c) :
    lpqFeasible eligible separated capacity (fun e => if e ∈ s then 1 else 0) := by
  constructor
  · intro e he
    by_cases hs : e ∈ s <;> simp [hs]
  · intro c
    exact hcuts c

/-- Any universal LP-Q objective bound also bounds the weight of every
selected set whose indicator satisfies the cut constraints. -/
theorem lpq_universal_bound_controls_selected_weight
    {E C : Type*} [Fintype E] [DecidableEq E]
    (eligible s : Finset E) (separated : C → E → Bool)
    (capacity : C → ℝ) (weight : E → ℝ) (bound : ℝ)
    (hsub : s ⊆ eligible)
    (hcuts : ∀ c,
      (∑ e ∈ eligible.filter (fun e => separated c e),
        if e ∈ s then (1 : ℝ) else 0) ≤ capacity c)
    (hbound : ∀ x, lpqFeasible eligible separated capacity x →
      lpqObjective eligible weight x ≤ bound) :
    (∑ e ∈ s, weight e) ≤ bound := by
  let x : E → ℝ := fun e => if e ∈ s then 1 else 0
  have hfeasible : lpqFeasible eligible separated capacity x := by
    simpa [x] using lpq_indicator_feasible_of_cut_bounds
      eligible s separated capacity hsub hcuts
  have hobjective : lpqObjective eligible weight x = ∑ e ∈ s, weight e := by
    unfold lpqObjective x
    have hzero : ∀ e ∈ eligible, e ∉ s →
        weight e * (if e ∈ s then 1 else 0) = 0 := by
      intro e _ hnot
      simp [hnot]
    have hsum := Finset.sum_subset hsub hzero
    calc
      (∑ e ∈ eligible, weight e * (if e ∈ s then 1 else 0)) =
          ∑ e ∈ s, weight e * (if e ∈ s then 1 else 0) := hsum.symm
      _ = ∑ e ∈ s, weight e := by
        apply Finset.sum_congr rfl
        intro e he
        simp [he]
  rw [← hobjective]
  exact hbound x hfeasible


/-- Weak duality for a finite LP with arbitrary nonnegative primal upper
bounds. The cut rows may have general rational coefficients; this covers
aggregated weighted blow-up demands, where a class-pair variable can be as
large as the product of its class sizes. -/
theorem lpq_weighted_dual_certificate_sound
    {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C]
    (eligible : Finset E) (coeff : C → E → ℝ)
    (capacity y : C → ℝ) (upper weight x z : E → ℝ) :
    (∀ e ∈ eligible, 0 ≤ x e) →
    (∀ e ∈ eligible, x e ≤ upper e) →
    (∀ c, (∑ e ∈ eligible, coeff c e * x e) ≤ capacity c) →
    (∀ c, 0 ≤ y c) →
    (∀ e ∈ eligible, 0 ≤ z e) →
    (∀ e ∈ eligible,
      weight e ≤ (∑ c, y c * coeff c e) + z e) →
    (∑ e ∈ eligible, weight e * x e) ≤
      (∑ c, capacity c * y c) + ∑ e ∈ eligible, upper e * z e := by
  intro hx0 hxupper hcuts hy hz hcover
  calc
    (∑ e ∈ eligible, weight e * x e) ≤
        ∑ e ∈ eligible, ((∑ c, y c * coeff c e) + z e) * x e := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_right (hcover e he) (hx0 e he)
    _ = (∑ e ∈ eligible, (∑ c, y c * coeff c e) * x e) +
          ∑ e ∈ eligible, z e * x e := by
      calc
        (∑ e ∈ eligible, ((∑ c, y c * coeff c e) + z e) * x e) =
            ∑ e ∈ eligible,
              ((∑ c, y c * coeff c e) * x e + z e * x e) := by
                apply Finset.sum_congr rfl
                intro e he
                ring
        _ = (∑ e ∈ eligible, (∑ c, y c * coeff c e) * x e) +
              ∑ e ∈ eligible, z e * x e := by
                rw [Finset.sum_add_distrib]
    _ = (∑ c, y c * (∑ e ∈ eligible, coeff c e * x e)) +
          ∑ e ∈ eligible, z e * x e := by
      congr 1
      exact lpq_real_weighted_cut_sum_swap eligible y x coeff
    _ ≤ (∑ c, capacity c * y c) +
          ∑ e ∈ eligible, upper e * z e := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro c hc
        calc
          y c * (∑ e ∈ eligible, coeff c e * x e) ≤
              y c * capacity c := mul_le_mul_of_nonneg_left (hcuts c) (hy c)
          _ = capacity c * y c := by ring
      · apply Finset.sum_le_sum
        intro e he
        calc
          z e * x e ≤ z e * upper e :=
            mul_le_mul_of_nonneg_left (hxupper e he) (hz e he)
          _ = upper e * z e := by ring


/-- Sum of clone-level demands in the fiber belonging to one base demand. -/
def aggregateFiberDemand {E F : Type*} [DecidableEq F]
    (fiber : E → Finset F) (x : E → F → ℝ) (e : E) : ℝ :=
  ∑ f ∈ fiber e, x e f

/-- Aggregating clone-pair variables preserves cut feasibility. Each clone
variable is at most one, so its fiber sum is at most the number of clone pairs.
If every clone pair in a base-demand fiber is separated by a cut exactly when
the base demand is separated, the base cut load is the corresponding
clone-level cut load. This is the formal aggregation bridge used for weighted
blow-ups. -/
theorem aggregate_fiber_demands_cut_feasible
    {E F C : Type*} [DecidableEq E] [DecidableEq F] [Fintype C]
    (eligible : Finset E) (fiber : E → Finset F)
    (baseSeparated : C → E → Bool)
    (cloneSeparated : C → E → F → Bool)
    (capacity : C → ℝ) (x : E → F → ℝ)
    (hx : ∀ e ∈ eligible, ∀ f ∈ fiber e,
      0 ≤ x e f ∧ x e f ≤ 1)
    (hseparated : ∀ c e f,
      cloneSeparated c e f = baseSeparated c e)
    (hcloneCuts : ∀ c,
      (∑ e ∈ eligible, ∑ f ∈ fiber e,
        if cloneSeparated c e f then x e f else 0) ≤ capacity c) :
    (∀ e ∈ eligible,
      0 ≤ aggregateFiberDemand fiber x e ∧
      aggregateFiberDemand fiber x e ≤ (fiber e).card) ∧
    (∀ c,
      (∑ e ∈ eligible.filter (fun e => baseSeparated c e),
        aggregateFiberDemand fiber x e) ≤ capacity c) := by
  constructor
  · intro e he
    constructor
    · unfold aggregateFiberDemand
      apply Finset.sum_nonneg
      intro f hf
      exact (hx e he f hf).1
    · unfold aggregateFiberDemand
      calc
        (∑ f ∈ fiber e, x e f) ≤ ∑ f ∈ fiber e, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro f hf
          exact (hx e he f hf).2
        _ = (fiber e).card := by simp
  · intro c
    rw [Finset.sum_filter]
    calc
      (∑ e ∈ eligible,
        (if baseSeparated c e then aggregateFiberDemand fiber x e else 0)) =
        ∑ e ∈ eligible, ∑ f ∈ fiber e,
          (if cloneSeparated c e f then x e f else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hb : baseSeparated c e = true
        · have hcf : ∀ f ∈ fiber e, cloneSeparated c e f = true := by
            intro f hf
            rw [hseparated c e f]
            exact hb
          simp [hb, aggregateFiberDemand]
          apply Finset.sum_congr rfl
          intro f hf
          simp [hcf f hf]
        · have hcf : ∀ f ∈ fiber e, cloneSeparated c e f = false := by
            intro f hf
            rw [hseparated c e f]
            cases h : baseSeparated c e <;> simp_all
          simp [hb]
          symm
          apply Finset.sum_eq_zero
          intro f hf
          simp [hcf f hf]
      _ ≤ capacity c := hcloneCuts c

end Erdos23
