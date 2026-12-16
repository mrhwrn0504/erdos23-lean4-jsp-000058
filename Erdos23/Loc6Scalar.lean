module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- A formal outcome is a six-subset of the ten vertices together with one of
the three matching labels used for its four-vertex complement. -/
abbrev Loc6SixSet := {s : Finset (Fin 10) // s.card = 6}
abbrev Loc6PairOutcome := Loc6SixSet × Fin 3

/-- The four vertices outside a sampled six-set. -/
def loc6Complement (s : Loc6SixSet) : Finset (Fin 10) :=
  Finset.univ \ s.1

theorem loc6_complement_card (s : Loc6SixSet) :
    (loc6Complement s).card = 4 := by
  rw [loc6Complement, Finset.card_sdiff_of_subset (Finset.subset_univ s.1)]
  simp [s.2]

/-- Number the four complementary vertices in increasing order, matching the
`rest = tuple(v for v in range(10) if v not in six_set)` convention in the
scalar replayer. -/
noncomputable def loc6RemainingVertex (s : Loc6SixSet) (i : Fin 4) : Fin 10 :=
  (loc6Complement s).orderEmbOfFin (loc6_complement_card s) i

theorem loc6_remaining_vertex_strictMono (s : Loc6SixSet) :
    StrictMono (loc6RemainingVertex s) := by
  intro i j hij
  exact (loc6Complement s).orderEmbOfFin (loc6_complement_card s) |>.strictMono hij

theorem loc6_remaining_vertex_mem_complement (s : Loc6SixSet) (i : Fin 4) :
    loc6RemainingVertex s i ∈ loc6Complement s := by
  exact (loc6Complement s).orderEmbOfFin_mem (loc6_complement_card s) i

theorem loc6_remaining_vertex_range (s : Loc6SixSet) :
    Set.range (loc6RemainingVertex s) = {v : Fin 10 | v ∉ s.1} := by
  change Set.range
    ((loc6Complement s).orderEmbOfFin (loc6_complement_card s)) =
      {v : Fin 10 | v ∉ s.1}
  rw [Finset.range_orderEmbOfFin]
  ext v
  simp [loc6Complement]

/-- Partner maps for the three perfect matchings on four labeled vertices.
The labels are respectively `01|23`, `02|13`, and `03|12`. -/
def loc6MatchingPartner (m : Fin 3) (v : Fin 4) : Fin 4 :=
  if m.val = 0 then
    if v.val = 0 then 1 else if v.val = 1 then 0
    else if v.val = 2 then 3 else 2
  else if m.val = 1 then
    if v.val = 0 then 2 else if v.val = 1 then 3
    else if v.val = 2 then 0 else 1
  else
    if v.val = 0 then 3 else if v.val = 1 then 2
    else if v.val = 2 then 1 else 0

/-- The unordered edges of a matching, oriented by the natural order on
`Fin 4` so each pair occurs exactly once. -/
def loc6MatchingEdges (m : Fin 3) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ loc6MatchingPartner m p.1 = p.2

/-- The two ordered edge pairs `(x,y)` accumulated by the scalar replayer. -/
def loc6MatchingPairEdges (m : Fin 3) :
    (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if m.val = 0 then ((0, 1), (2, 3))
  else if m.val = 1 then ((0, 2), (1, 3))
  else ((0, 3), (1, 2))

theorem loc6_matching_partner_involutive (m : Fin 3) (v : Fin 4) :
    loc6MatchingPartner m (loc6MatchingPartner m v) = v := by
  revert m v
  decide

theorem loc6_matching_partner_fixedpoint_free (m : Fin 3) (v : Fin 4) :
    loc6MatchingPartner m v ≠ v := by
  revert m v
  decide

theorem loc6_matching_edges_01_23 :
    loc6MatchingEdges 0 =
      {((0 : Fin 4), 1), ((2 : Fin 4), 3)} := by
  decide

theorem loc6_matching_edges_02_13 :
    loc6MatchingEdges 1 =
      {((0 : Fin 4), 2), ((1 : Fin 4), 3)} := by
  decide

theorem loc6_matching_edges_03_12 :
    loc6MatchingEdges 2 =
      {((0 : Fin 4), 3), ((1 : Fin 4), 2)} := by
  decide

theorem loc6_matching_pair_edges_set (m : Fin 3) :
    ({(loc6MatchingPairEdges m).1, (loc6MatchingPairEdges m).2} :
      Finset (Fin 4 × Fin 4)) = loc6MatchingEdges m := by
  fin_cases m <;> decide

/-- The edge indicator selected by one endpoint pair of a matching on the
ordered complement of a six-set. -/
noncomputable def loc6GraphEdgeIndicator (G : SimpleGraph (Fin 10))
    (s : Loc6SixSet) (e : Fin 4 × Fin 4) : ℚ := by
  classical
  exact if G.Adj (loc6RemainingVertex s e.1) (loc6RemainingVertex s e.2)
    then 1 else 0

/-- The first and second edge indicators `x,y` used for one six-set and one
matching in `verify_loc6_scalar_weights.py`. -/
noncomputable def loc6GraphPairIndicators (G : SimpleGraph (Fin 10))
    (o : Loc6PairOutcome) : ℚ × ℚ :=
  (loc6GraphEdgeIndicator G o.1 (loc6MatchingPairEdges o.2).1,
    loc6GraphEdgeIndicator G o.1 (loc6MatchingPairEdges o.2).2)

noncomputable def loc6GraphPairX (G : SimpleGraph (Fin 10))
    (o : Loc6PairOutcome) : ℚ := (loc6GraphPairIndicators G o).1

noncomputable def loc6GraphPairY (G : SimpleGraph (Fin 10))
    (o : Loc6PairOutcome) : ℚ := (loc6GraphPairIndicators G o).2

theorem loc6_graph_pair_indicator_first_eq_one_iff
    (G : SimpleGraph (Fin 10)) (o : Loc6PairOutcome) :
    (loc6GraphPairIndicators G o).1 = 1 ↔
      G.Adj
        (loc6RemainingVertex o.1 (loc6MatchingPairEdges o.2).1.1)
        (loc6RemainingVertex o.1 (loc6MatchingPairEdges o.2).1.2) := by
  classical
  simp [loc6GraphPairIndicators, loc6GraphEdgeIndicator]

theorem loc6_graph_pair_indicator_second_eq_one_iff
    (G : SimpleGraph (Fin 10)) (o : Loc6PairOutcome) :
    (loc6GraphPairIndicators G o).2 = 1 ↔
      G.Adj
        (loc6RemainingVertex o.1 (loc6MatchingPairEdges o.2).2.1)
        (loc6RemainingVertex o.1 (loc6MatchingPairEdges o.2).2.2) := by
  classical
  simp [loc6GraphPairIndicators, loc6GraphEdgeIndicator]

/-- Every fixed-point-free involution on four labels is represented by exactly
one of the three pairing labels used by the scalar replayer. -/
theorem loc6_matching_enumeration_complete
    (σ : Fin 4 → Fin 4)
    (hinvol : ∀ v, σ (σ v) = v)
    (hfixed : ∀ v, σ v ≠ v) :
    ∃ m : Fin 3, ∀ v, loc6MatchingPartner m v = σ v := by
  classical
  revert σ hinvol hfixed
  set_option maxRecDepth 10000 in
  decide

theorem loc6_matching_enumeration_unique
    (m₁ m₂ : Fin 3)
    (h : ∀ v, loc6MatchingPartner m₁ v = loc6MatchingPartner m₂ v) :
    m₁ = m₂ := by
  fin_cases m₁ <;> fin_cases m₂ <;>
    first
    | rfl
    | have h0 := h (0 : Fin 4); norm_num [loc6MatchingPartner] at h0

/-- The six-subset/matching sample space used by the loc6 scalar replayer has
exactly 630 outcomes. -/
theorem loc6_pair_outcome_card : Fintype.card Loc6PairOutcome = 630 := by
  change Fintype.card
      ({s : Finset (Fin 10) // s.card = 6} × Fin 3) = 630
  rw [Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.card_finset_len (α := Fin 10) 6]
  norm_num [Nat.choose]

/-- The three exact counts accumulated for a pair of disjoint edge indicators
over a finite collection of six-set/matching outcomes. -/
def loc6PairCountC {A : Type*} [Fintype A] : ℚ :=
  ∑ _a : A, (1 : ℚ)

theorem loc6_pair_count_C_eq_630 :
    loc6PairCountC (A := Loc6PairOutcome) = 630 := by
  calc
    loc6PairCountC (A := Loc6PairOutcome) =
        (Fintype.card Loc6PairOutcome : ℚ) := by simp [loc6PairCountC]
    _ = 630 := by exact_mod_cast loc6_pair_outcome_card

def loc6PairCountE {A : Type*} [Fintype A]
    (x y : A → ℚ) : ℚ :=
  ∑ a, (x a + y a)

def loc6PairCountP {A : Type*} [Fintype A]
    (x y : A → ℚ) : ℚ :=
  ∑ a, x a * y a

/-- The `ll` coefficient formula is exactly the average of
`(x-lo)(y-lo)` over the finite outcome set. -/
theorem loc6_ll_pair_average_identity
    {A : Type*} [Fintype A] (x y : A → ℚ) (lo denominator : ℚ) :
    (loc6PairCountP x y - lo * loc6PairCountE x y +
      lo ^ 2 * loc6PairCountC (A := A)) / denominator =
    (∑ a, (x a - lo) * (y a - lo)) / denominator := by
  have hnum :
      loc6PairCountP x y - lo * loc6PairCountE x y +
        lo ^ 2 * loc6PairCountC (A := A) =
      ∑ a, (x a - lo) * (y a - lo) := by
    simp only [loc6PairCountP, loc6PairCountE, loc6PairCountC]
    calc
      (∑ a, x a * y a) - lo * (∑ a, (x a + y a)) +
          lo ^ 2 * (∑ _a : A, (1 : ℚ)) =
        (∑ a, x a * y a) - (∑ a, lo * (x a + y a)) +
          (∑ _a : A, lo ^ 2 * (1 : ℚ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ a, (x a * y a - lo * (x a + y a) + lo ^ 2 * 1) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      _ = ∑ a, ((x a - lo) * (y a - lo)) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
  exact congrArg (fun z : ℚ => z / denominator) hnum

/-- The `hh` coefficient formula is exactly the average of
`(x-hi)(y-hi)` over the finite outcome set. -/
theorem loc6_hh_pair_average_identity
    {A : Type*} [Fintype A] (x y : A → ℚ) (hi denominator : ℚ) :
    (loc6PairCountP x y - hi * loc6PairCountE x y +
      hi ^ 2 * loc6PairCountC (A := A)) / denominator =
    (∑ a, (x a - hi) * (y a - hi)) / denominator := by
  simpa using loc6_ll_pair_average_identity x y hi denominator

/-- The `lh` coefficient formula is the symmetrized average of the mixed
products `(x-lo)(hi-y)` and `(y-lo)(hi-x)`. -/
theorem loc6_lh_pair_average_identity
    {A : Type*} [Fintype A] (x y : A → ℚ) (lo hi denominator : ℚ) :
    (((hi + lo) / 2) * loc6PairCountE x y -
      loc6PairCountP x y - lo * hi * loc6PairCountC (A := A)) /
      denominator =
    (∑ a, ((x a - lo) * (hi - y a) +
      (y a - lo) * (hi - x a)) / 2) / denominator := by
  have hnum :
      ((hi + lo) / 2) * loc6PairCountE x y -
        loc6PairCountP x y - lo * hi * loc6PairCountC (A := A) =
      ∑ a, ((x a - lo) * (hi - y a) +
        (y a - lo) * (hi - x a)) / 2 := by
    simp only [loc6PairCountE, loc6PairCountP, loc6PairCountC]
    calc
      ((hi + lo) / 2) * (∑ a, (x a + y a)) -
          (∑ a, x a * y a) - lo * hi * (∑ _a : A, (1 : ℚ)) =
        (∑ a, ((hi + lo) / 2) * (x a + y a)) -
          (∑ a, x a * y a) -
            (∑ _a : A, (lo * hi) * (1 : ℚ)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ a, (((hi + lo) / 2) * (x a + y a) -
          x a * y a - (lo * hi) * 1) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ a, ((x a - lo) * (hi - y a) +
          (y a - lo) * (hi - x a)) / 2 := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
  exact congrArg (fun z : ℚ => z / denominator) hnum

/-- The `ll` coefficient identity applies to the two actual edge indicators
sampled from each six-set and complementary matching of a simple graph. -/
theorem loc6_graph_ll_pair_average_identity
    (G : SimpleGraph (Fin 10)) (lo denominator : ℚ) :
    (loc6PairCountP (loc6GraphPairX G) (loc6GraphPairY G) -
      lo * loc6PairCountE (loc6GraphPairX G) (loc6GraphPairY G) +
      lo ^ 2 * loc6PairCountC (A := Loc6PairOutcome)) / denominator =
    (∑ o : Loc6PairOutcome,
      (loc6GraphPairX G o - lo) * (loc6GraphPairY G o - lo)) /
      denominator := by
  exact loc6_ll_pair_average_identity
    (loc6GraphPairX G) (loc6GraphPairY G) lo denominator

theorem loc6_graph_hh_pair_average_identity
    (G : SimpleGraph (Fin 10)) (hi denominator : ℚ) :
    (loc6PairCountP (loc6GraphPairX G) (loc6GraphPairY G) -
      hi * loc6PairCountE (loc6GraphPairX G) (loc6GraphPairY G) +
      hi ^ 2 * loc6PairCountC (A := Loc6PairOutcome)) / denominator =
    (∑ o : Loc6PairOutcome,
      (loc6GraphPairX G o - hi) * (loc6GraphPairY G o - hi)) /
      denominator := by
  exact loc6_hh_pair_average_identity
    (loc6GraphPairX G) (loc6GraphPairY G) hi denominator

theorem loc6_graph_lh_pair_average_identity
    (G : SimpleGraph (Fin 10)) (lo hi denominator : ℚ) :
    (((hi + lo) / 2) *
        loc6PairCountE (loc6GraphPairX G) (loc6GraphPairY G) -
      loc6PairCountP (loc6GraphPairX G) (loc6GraphPairY G) -
      lo * hi * loc6PairCountC (A := Loc6PairOutcome)) / denominator =
    (∑ o : Loc6PairOutcome,
      ((loc6GraphPairX G o - lo) * (hi - loc6GraphPairY G o) +
        (loc6GraphPairY G o - lo) * (hi - loc6GraphPairX G o)) / 2) /
      denominator := by
  exact loc6_lh_pair_average_identity
    (loc6GraphPairX G) (loc6GraphPairY G) lo hi denominator

end Erdos23

end
