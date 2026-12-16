module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Erdos23.SimpleGraphCut

public section

namespace Erdos23

/-- Probability mass of a Boolean event in a finite weighted sample space. -/
def finiteEventMass {C : Type*} [Fintype C]
    (p : C → ℚ) (event : C → Bool) : ℚ :=
  ∑ c, p c * (if event c then 1 else 0)

/-- Event-restricted weighted lower bound: if every outcome has cost at least
threshold, then the cost mass on any event is at least threshold times the
event mass. This is the finite conditional-row principle used by rooted cuts. -/
theorem finite_event_weighted_cost_lower_bound
    {C : Type*} [Fintype C]
    (p cost : C → ℚ) (event : C → Bool) (threshold : ℚ)
    (hp : ∀ c, 0 ≤ p c)
    (hcost : ∀ c, threshold ≤ cost c) :
    threshold * finiteEventMass p event ≤
      ∑ c, p c * (if event c then cost c else 0) := by
  classical
  have hterms : ∀ c,
      p c * (if event c then threshold else 0) ≤
        p c * (if event c then cost c else 0) := by
    intro c
    by_cases he : event c
    · simp [he]
      exact mul_le_mul_of_nonneg_left (hcost c) (hp c)
    · simp [he]
  calc
    threshold * finiteEventMass p event =
        ∑ c, p c * (if event c then threshold else 0) := by
      unfold finiteEventMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases he : event c
      · simp [he]
        ring
      · simp [he]
    _ ≤ ∑ c, p c * (if event c then cost c else 0) :=
      Finset.sum_le_sum fun c _ => hterms c

/-- Finite maximum-cut row soundness. A finite random root configuration may
select any cut of G and any event (for example, one fixed labelled root type).
The event-restricted uncut-edge mass is bounded below by the maximum-cut
uncut-edge count times the probability mass of that event. -/
theorem finite_maximum_cut_root_row_sound
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (maximumSide : V → Bool)
    (hMaximum : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) maximumSide)
    (p : C → ℚ) (event : C → Bool) (rootCut : C → V → Bool)
    (hp : ∀ c, 0 ≤ p c) :
    ((uncutSubgraph G maximumSide).edgeFinset.card : ℚ) *
        finiteEventMass p event ≤
      ∑ c, p c * (if event c then
        ((uncutSubgraph G (rootCut c)).edgeFinset.card : ℚ) else 0) := by
  apply finite_event_weighted_cost_lower_bound p
    (fun c => ((uncutSubgraph G (rootCut c)).edgeFinset.card : ℚ))
    event ((uncutSubgraph G maximumSide).edgeFinset.card : ℚ) hp
  intro c
  have hmin := maximum_cut_minimizes_undirected_uncut_edge_count
    G maximumSide hMaximum (rootCut c)
  exact_mod_cast hmin

/-- Density-normalized form of finite rooted-row soundness. Dividing the
uncut-edge counts by any positive common sample-space denominator gives the
row inequality `monoDensity ≥ (β / denominator) * rootMass`. -/
theorem finite_maximum_cut_root_density_row_sound
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (maximumSide : V → Bool)
    (hMaximum : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) maximumSide)
    (p : C → ℚ) (event : C → Bool) (rootCut : C → V → Bool)
    (hp : ∀ c, 0 ≤ p c) (denominator : ℚ) (hdenominator : 0 < denominator) :
    (((uncutSubgraph G maximumSide).edgeFinset.card : ℚ) / denominator) *
        finiteEventMass p event ≤
      ∑ c, p c * (if event c then
        (((uncutSubgraph G (rootCut c)).edgeFinset.card : ℚ) / denominator) else 0) := by
  apply finite_event_weighted_cost_lower_bound p
    (fun c => ((uncutSubgraph G (rootCut c)).edgeFinset.card : ℚ) / denominator)
    event (((uncutSubgraph G maximumSide).edgeFinset.card : ℚ) / denominator) hp
  intro c
  have hmin := maximum_cut_minimizes_undirected_uncut_edge_count
    G maximumSide hMaximum (rootCut c)
  have hcount :
      ((uncutSubgraph G maximumSide).edgeFinset.card : ℚ) ≤
        ((uncutSubgraph G (rootCut c)).edgeFinset.card : ℚ) := by
    exact_mod_cast hmin
  exact (div_le_div_iff_of_pos_right hdenominator).2 hcount

end Erdos23
