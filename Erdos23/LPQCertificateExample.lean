module

public import Erdos23.LPQBridge
public import Erdos23.SimpleGraphCut
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

public section

namespace Erdos23

/-- The order-six Graph Atlas graph attached to the checked certificate. -/
def atlas6Edges : Finset (Fin 6 × Fin 6) :=
  {(0, 4), (0, 5), (1, 3), (2, 3), (3, 4)}

/-- The simple graph encoded by the recovered order-six certificate edge list.
The stored ordered pairs are interpreted as undirected edges. -/
def atlas6AdjBool (u v : Fin 6) : Bool :=
  decide ((u, v) ∈ atlas6Edges ∨ (v, u) ∈ atlas6Edges)

theorem atlas6AdjBool_symmetric :
    ∀ u v, atlas6AdjBool u v = atlas6AdjBool v u := by
  decide +kernel

theorem atlas6AdjBool_irreflexive :
    ∀ u, ¬ atlas6AdjBool u u = true := by
  decide +kernel

def atlas6Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.mk' ⟨atlas6AdjBool,
    atlas6AdjBool_symmetric, atlas6AdjBool_irreflexive⟩

noncomputable instance : DecidableRel atlas6Graph.Adj :=
  fun u v => Classical.propDecidable _

noncomputable instance : Fintype atlas6Graph.edgeSet :=
  atlas6Graph.fintypeEdgeSet

def atlas6ExpectedUndirectedEdges : Finset (Sym2 (Fin 6)) :=
  {s((0 : Fin 6), 4), s(0, 5), s(1, 3), s(2, 3), s(3, 4)}

set_option maxHeartbeats 0 in
theorem atlas6Graph_edgeFinset_eq :
    atlas6Graph.edgeFinset = atlas6ExpectedUndirectedEdges := by
  ext e
  refine Sym2.inductionOn e ?_
  intro u v
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change atlas6AdjBool u v = true ↔ _
  simp [atlas6ExpectedUndirectedEdges, atlas6AdjBool, atlas6Edges]
  <;> tauto

theorem atlas6Graph_edgeFinset_card : atlas6Graph.edgeFinset.card = 5 := by
  rw [atlas6Graph_edgeFinset_eq]
  norm_num [atlas6ExpectedUndirectedEdges]

/-- A bipartition coloring for the certificate tree. -/
def atlas6Side (v : Fin 6) : Bool :=
  if v.val = 0 then false else if v.val = 3 then false else true

theorem atlas6Graph_edges_cross_side :
    ∀ u v, atlas6Graph.Adj u v → atlas6Side u ≠ atlas6Side v := by
  intro u v huv
  change atlas6AdjBool u v = true at huv
  fin_cases u <;> fin_cases v <;>
    norm_num [atlas6AdjBool, atlas6Side, atlas6Edges] at *

theorem atlas6Graph_triangle_free :
    ∀ a b c, atlas6Graph.Adj a b → atlas6Graph.Adj b c →
      atlas6Graph.Adj c a → False := by
  intro a b c hab hbc hca
  change atlas6AdjBool a b = true at hab
  change atlas6AdjBool b c = true at hbc
  change atlas6AdjBool c a = true at hca
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [atlas6AdjBool, atlas6Edges] at *

theorem atlas6Graph_walk_length_parity {u v : Fin 6}
    (p : atlas6Graph.Walk u v) :
    p.length % 2 = if atlas6Side u = atlas6Side v then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons u v w h tail ih =>
      have hcross := atlas6Graph_edges_cross_side u v h
      cases hu : atlas6Side u <;> cases hv : atlas6Side v <;>
        cases hw : atlas6Side w <;>
        simp_all [SimpleGraph.Walk.length_cons, Nat.add_mod]

theorem atlas6NoCommonNeighbor_15 :
    ¬ ∃ w, atlas6Graph.Adj 1 w ∧ atlas6Graph.Adj w 5 := by
  rintro ⟨w, h1, h2⟩
  fin_cases w <;>
    norm_num [atlas6Graph, SimpleGraph.mk', atlas6AdjBool, atlas6Edges] at *

theorem atlas6NoCommonNeighbor_25 :
    ¬ ∃ w, atlas6Graph.Adj 2 w ∧ atlas6Graph.Adj w 5 := by
  rintro ⟨w, h1, h2⟩
  fin_cases w <;>
    norm_num [atlas6Graph, SimpleGraph.mk', atlas6AdjBool, atlas6Edges] at *

theorem atlas6NoWalkLengthTwo_15 :
    ¬ ∃ p : atlas6Graph.Walk 1 5, p.length = 2 := by
  rintro ⟨p, hp⟩
  cases p with
  | @cons _ mid _ h₁ tail =>
      cases tail with
      | nil => simp at hp
      | @cons _ last _ h₂ rest =>
          cases rest with
          | nil => exact atlas6NoCommonNeighbor_15 ⟨mid, h₁, h₂⟩
          | @cons _ _ _ _ _ => simp [SimpleGraph.Walk.length_cons] at hp

theorem atlas6NoWalkLengthTwo_25 :
    ¬ ∃ p : atlas6Graph.Walk 2 5, p.length = 2 := by
  rintro ⟨p, hp⟩
  cases p with
  | @cons _ mid _ h₁ tail =>
      cases tail with
      | nil => simp at hp
      | @cons _ last _ h₂ rest =>
          cases rest with
          | nil => exact atlas6NoCommonNeighbor_25 ⟨mid, h₁, h₂⟩
          | @cons _ _ _ _ _ => simp [SimpleGraph.Walk.length_cons] at hp

def atlas6Walk15 : atlas6Graph.Walk 1 5 := by
  apply SimpleGraph.Walk.cons
  · change atlas6AdjBool 1 3 = true
    norm_num [atlas6AdjBool, atlas6Edges]
  · apply SimpleGraph.Walk.cons
    · change atlas6AdjBool 3 4 = true
      norm_num [atlas6AdjBool, atlas6Edges]
    · apply SimpleGraph.Walk.cons
      · change atlas6AdjBool 4 0 = true
        norm_num [atlas6AdjBool, atlas6Edges]
      · apply SimpleGraph.Walk.cons
        · change atlas6AdjBool 0 5 = true
          norm_num [atlas6AdjBool, atlas6Edges]
        · exact SimpleGraph.Walk.nil

def atlas6Walk25 : atlas6Graph.Walk 2 5 := by
  apply SimpleGraph.Walk.cons
  · change atlas6AdjBool 2 3 = true
    norm_num [atlas6AdjBool, atlas6Edges]
  · apply SimpleGraph.Walk.cons
    · change atlas6AdjBool 3 4 = true
      norm_num [atlas6AdjBool, atlas6Edges]
    · apply SimpleGraph.Walk.cons
      · change atlas6AdjBool 4 0 = true
        norm_num [atlas6AdjBool, atlas6Edges]
      · apply SimpleGraph.Walk.cons
        · change atlas6AdjBool 0 5 = true
          norm_num [atlas6AdjBool, atlas6Edges]
        · exact SimpleGraph.Walk.nil

theorem atlas6Graph_dist_15 : atlas6Graph.dist 1 5 = 4 := by
  have hreach : atlas6Graph.Reachable 1 5 := atlas6Walk15.reachable
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hparity := atlas6Graph_walk_length_parity p
  have hsame : atlas6Side (1 : Fin 6) = atlas6Side 5 := by decide
  have heven : atlas6Graph.dist 1 5 % 2 = 0 := by
    have hlen : p.length % 2 = 0 := by simpa [hsame] using hparity
    rw [hp] at hlen
    exact hlen
  have hpos : 0 < atlas6Graph.dist 1 5 :=
    hreach.pos_dist_of_ne (by decide)
  have hneTwo : atlas6Graph.dist 1 5 ≠ 2 := by
    intro h
    exact atlas6NoWalkLengthTwo_15 ⟨p, by simpa [h] using hp⟩
  have hle : atlas6Graph.dist 1 5 ≤ 4 := by
    calc
      atlas6Graph.dist 1 5 ≤ atlas6Walk15.length := SimpleGraph.dist_le _
      _ = 4 := by rfl
  omega

theorem atlas6Graph_dist_25 : atlas6Graph.dist 2 5 = 4 := by
  have hreach : atlas6Graph.Reachable 2 5 := atlas6Walk25.reachable
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hparity := atlas6Graph_walk_length_parity p
  have hsame : atlas6Side (2 : Fin 6) = atlas6Side 5 := by decide
  have heven : atlas6Graph.dist 2 5 % 2 = 0 := by
    have hlen : p.length % 2 = 0 := by simpa [hsame] using hparity
    rw [hp] at hlen
    exact hlen
  have hpos : 0 < atlas6Graph.dist 2 5 :=
    hreach.pos_dist_of_ne (by decide)
  have hneTwo : atlas6Graph.dist 2 5 ≠ 2 := by
    intro h
    exact atlas6NoWalkLengthTwo_25 ⟨p, by simpa [h] using hp⟩
  have hle : atlas6Graph.dist 2 5 ≤ 4 := by
    calc
      atlas6Graph.dist 2 5 ≤ atlas6Walk25.length := SimpleGraph.dist_le _
      _ = 4 := by rfl
  omega

theorem atlas6Graph_dist_two_of_length_two {u v : Fin 6}
    (p : atlas6Graph.Walk u v) (hp : p.length = 2) (hne : u ≠ v)
    (hsame : atlas6Side u = atlas6Side v) : atlas6Graph.dist u v = 2 := by
  have hreach : atlas6Graph.Reachable u v := p.reachable
  have hpos : 0 < atlas6Graph.dist u v := hreach.pos_dist_of_ne hne
  have hnotadj : ¬ atlas6Graph.Adj u v := by
    intro hadj
    exact (atlas6Graph_edges_cross_side u v hadj) hsame
  have hgt : 1 < atlas6Graph.dist u v :=
    hreach.one_lt_dist_of_ne_of_not_adj hne hnotadj
  have hle : atlas6Graph.dist u v ≤ 2 := by
    calc
      atlas6Graph.dist u v ≤ p.length := SimpleGraph.dist_le p
      _ = 2 := hp
  omega

def atlas6Walk03 : atlas6Graph.Walk 0 3 := by
  apply SimpleGraph.Walk.cons
  · change atlas6AdjBool 0 4 = true
    norm_num [atlas6AdjBool, atlas6Edges]
  · apply SimpleGraph.Walk.cons
    · change atlas6AdjBool 4 3 = true
      norm_num [atlas6AdjBool, atlas6Edges]
    · exact SimpleGraph.Walk.nil

def atlas6Walk12 : atlas6Graph.Walk 1 2 := by
  apply SimpleGraph.Walk.cons
  · change atlas6AdjBool 1 3 = true
    norm_num [atlas6AdjBool, atlas6Edges]
  · apply SimpleGraph.Walk.cons
    · change atlas6AdjBool 3 2 = true
      norm_num [atlas6AdjBool, atlas6Edges]
    · exact SimpleGraph.Walk.nil

def atlas6Walk14 : atlas6Graph.Walk 1 4 := by
  apply SimpleGraph.Walk.cons
  · change atlas6AdjBool 1 3 = true
    norm_num [atlas6AdjBool, atlas6Edges]
  · apply SimpleGraph.Walk.cons
    · change atlas6AdjBool 3 4 = true
      norm_num [atlas6AdjBool, atlas6Edges]
    · exact SimpleGraph.Walk.nil

def atlas6Walk24 : atlas6Graph.Walk 2 4 := by
  apply SimpleGraph.Walk.cons
  · change atlas6AdjBool 2 3 = true
    norm_num [atlas6AdjBool, atlas6Edges]
  · apply SimpleGraph.Walk.cons
    · change atlas6AdjBool 3 4 = true
      norm_num [atlas6AdjBool, atlas6Edges]
    · exact SimpleGraph.Walk.nil

def atlas6Walk45 : atlas6Graph.Walk 4 5 := by
  apply SimpleGraph.Walk.cons
  · change atlas6AdjBool 4 0 = true
    norm_num [atlas6AdjBool, atlas6Edges]
  · apply SimpleGraph.Walk.cons
    · change atlas6AdjBool 0 5 = true
      norm_num [atlas6AdjBool, atlas6Edges]
    · exact SimpleGraph.Walk.nil

theorem atlas6Graph_dist_03 : atlas6Graph.dist 0 3 = 2 :=
  atlas6Graph_dist_two_of_length_two atlas6Walk03 (by rfl) (by decide) (by decide)

theorem atlas6Graph_dist_12 : atlas6Graph.dist 1 2 = 2 :=
  atlas6Graph_dist_two_of_length_two atlas6Walk12 (by rfl) (by decide) (by decide)

theorem atlas6Graph_dist_14 : atlas6Graph.dist 1 4 = 2 :=
  atlas6Graph_dist_two_of_length_two atlas6Walk14 (by rfl) (by decide) (by decide)

theorem atlas6Graph_dist_24 : atlas6Graph.dist 2 4 = 2 :=
  atlas6Graph_dist_two_of_length_two atlas6Walk24 (by rfl) (by decide) (by decide)

theorem atlas6Graph_dist_45 : atlas6Graph.dist 4 5 = 2 :=
  atlas6Graph_dist_two_of_length_two atlas6Walk45 (by rfl) (by decide) (by decide)

noncomputable def atlas6GraphDistanceEligiblePairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun e =>
    e.1.val < e.2.val ∧ atlas6Side e.1 = atlas6Side e.2 ∧
      4 ≤ atlas6Graph.dist e.1 e.2

def atlas6GraphDistanceEligiblePairsListed : Finset (Fin 6 × Fin 6) :=
  {((1 : Fin 6), (5 : Fin 6)), ((2 : Fin 6), (5 : Fin 6))}

theorem atlas6Graph_eligible_pair_list_complete :
    atlas6GraphDistanceEligiblePairs = atlas6GraphDistanceEligiblePairsListed := by
  classical
  ext e
  rcases e with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;>
    simp [atlas6GraphDistanceEligiblePairs,
      atlas6GraphDistanceEligiblePairsListed, atlas6Side,
      atlas6Graph_dist_03, atlas6Graph_dist_12, atlas6Graph_dist_14,
      atlas6Graph_dist_15, atlas6Graph_dist_24, atlas6Graph_dist_25,
      atlas6Graph_dist_45]

/-- The boundary edges of the certificate's cut `{5}`. -/
def atlas6Cut5Boundary : Finset (Fin 6 × Fin 6) :=
  atlas6Edges.filter fun e => (e.1 = 5) ≠ (e.2 = 5)

theorem atlas6Cut5Boundary_eq : atlas6Cut5Boundary = {(0, 5)} := by
  decide

def atlas6Cut5Capacity : ℚ := atlas6Cut5Boundary.card

theorem atlas6Cut5Capacity_eq_one : atlas6Cut5Capacity = 1 := by
  norm_num [atlas6Cut5Capacity, atlas6Cut5Boundary_eq]

/-- The two certificate demands are the pairs `{1,5}` and `{2,5}`. -/
def atlas6PairLeft (e : Fin 2) : Fin 6 := if e.val = 0 then 1 else 2

def atlas6PairRight (_e : Fin 2) : Fin 6 := 5

def atlas6GraphPairCrossesCut (S : Finset (Fin 6)) (e : Fin 2) : Bool :=
  decide ((atlas6PairLeft e ∈ S) ≠ (atlas6PairRight e ∈ S))

def atlas6GraphEdgeCrossesCut (S : Finset (Fin 6)) : Sym2 (Fin 6) → Bool :=
  Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)), by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]⟩

noncomputable def atlas6GraphCutCapacity (S : Finset (Fin 6)) : ℝ :=
  ((atlas6Graph.edgeFinset.filter
    (fun e => atlas6GraphEdgeCrossesCut S e = true)).card : ℝ)

theorem atlas6ExpectedEdgeCut5_eq :
    atlas6ExpectedUndirectedEdges.filter
      (fun e => atlas6GraphEdgeCrossesCut {5} e = true) = {s(0, 5)} := by
  ext e
  refine Sym2.inductionOn e ?_
  intro u v
  simp [atlas6ExpectedUndirectedEdges, atlas6GraphEdgeCrossesCut,
    Sym2.lift_mk]
  fin_cases u <;> fin_cases v <;>
    norm_num [atlas6ExpectedUndirectedEdges, atlas6GraphEdgeCrossesCut,
      Sym2.lift_mk]

def atlas6GraphLPQFeasible (x : Fin 2 → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ S : Finset (Fin 6),
    (∑ e ∈ (Finset.univ : Finset (Fin 2)).filter
      (fun e => atlas6GraphPairCrossesCut S e), x e) ≤
      atlas6GraphCutCapacity S)

theorem atlas6GraphCut5Capacity_eq_one :
    atlas6GraphCutCapacity {5} = 1 := by
  unfold atlas6GraphCutCapacity
  rw [atlas6Graph_edgeFinset_eq]
  rw [atlas6ExpectedEdgeCut5_eq]
  norm_num

theorem atlas6GraphCut5Separates_all (e : Fin 2) :
    atlas6GraphPairCrossesCut {5} e = true := by
  fin_cases e <;>
    norm_num [atlas6GraphPairCrossesCut, atlas6PairLeft, atlas6PairRight]

def atlas6CertificatePairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun e =>
    (atlas6PairLeft e, atlas6PairRight e)

theorem atlas6CertificatePairs_eq_eligiblePairs :
    atlas6CertificatePairs = atlas6GraphDistanceEligiblePairs := by
  rw [atlas6Graph_eligible_pair_list_complete]
  ext e
  simp [atlas6CertificatePairs, atlas6GraphDistanceEligiblePairsListed,
    atlas6PairLeft, atlas6PairRight]
  <;> tauto

theorem atlas6Graph_lpq_weighted_bound
    (x : Fin 2 → ℝ) (hx : atlas6GraphLPQFeasible x) :
    (∑ e : Fin 2,
      (((atlas6Graph.dist (atlas6PairLeft e) (atlas6PairRight e) + 1) ^ 2 : ℕ) : ℝ)
        * x e) ≤ 25 := by
  have hrow := hx.2 {5}
  have hsum : x 0 + x 1 ≤ 1 := by
    rw [atlas6GraphCut5Capacity_eq_one] at hrow
    have hfilter :
        (Finset.univ : Finset (Fin 2)).filter
          (fun e => atlas6GraphPairCrossesCut {5} e) = Finset.univ := by
      ext e
      fin_cases e <;>
        norm_num [atlas6GraphPairCrossesCut, atlas6PairLeft, atlas6PairRight]
    rw [hfilter] at hrow
    simpa [Fin.sum_univ_succ] using hrow
  have hweights :
      (∑ e : Fin 2,
        (((atlas6Graph.dist (atlas6PairLeft e) (atlas6PairRight e) + 1) ^ 2 : ℕ) : ℝ)
          * x e) = 25 * x 0 + 25 * x 1 := by
    norm_num [Fin.sum_univ_succ, atlas6PairLeft, atlas6PairRight,
      atlas6Graph_dist_15, atlas6Graph_dist_25]
  rw [hweights]
  linarith

def atlas6Cut5Separates (e : Fin 2) : Bool :=
  decide ((atlas6PairLeft e = 5) ≠ (atlas6PairRight e = 5))

theorem atlas6Cut5Separates_all (e : Fin 2) : atlas6Cut5Separates e = true := by
  fin_cases e <;> norm_num [atlas6Cut5Separates, atlas6PairLeft,
    atlas6PairRight]

/-- The exact order-six Graph Atlas certificate for the tree with edges
`{04, 05, 13, 23, 34}` has two eligible pairs, each of weight 25. Its only
nonzero cut multiplier is 25 on the cut `{5}`, whose capacity is one and
which separates both pairs. This theorem formalizes the resulting supported
dual certificate, including the capacity and separation facts computed from
the listed edge and pair data. The independent data replay additionally
establishes pair eligibility by graph distance and the full 32-cut table. -/
theorem atlas_order6_two_pair_certificate_bound
    (x : Fin 2 → ℝ)
    (hx0 : ∀ e, 0 ≤ x e)
    (hx1 : ∀ e, x e ≤ 1)
    (hcut : (∑ e ∈ (Finset.univ : Finset (Fin 2)).filter
      (fun e => atlas6Cut5Separates e = true), x e) ≤
        (atlas6Cut5Capacity : ℝ)) :
    25 * x 0 + 25 * x 1 ≤ 25 := by
  have hcuts : ∀ c : Unit,
      (∑ e ∈ (Finset.univ : Finset (Fin 2)).filter
        (fun e => atlas6Cut5Separates e = true), x e) ≤
          atlas6Cut5Capacity := by
    intro c
    exact hcut
  have hbound := lpq_rational_dual_certificate_sound_for_real_primal
    (E := Fin 2) (C := Unit) (eligible := Finset.univ)
    (separated := fun _ e => atlas6Cut5Separates e)
    (capacity := fun _ => atlas6Cut5Capacity)
    (weight := fun _ => (25 : ℚ)) x
    (y := fun _ => (25 : ℚ)) (z := fun _ => (0 : ℚ))
    (by intro e he; exact hx0 e)
    (by intro e he; exact hx1 e)
    hcuts
    (by intro c; norm_num)
    (by
      intro e he
      fin_cases e <;> norm_num [atlas6Cut5Separates, atlas6PairLeft,
        atlas6PairRight])
    (by
      intro e he
      rw [atlas6Cut5Separates_all e]
      norm_num)
  have hbound' : 25 * x 0 + 25 * x 1 ≤ 25 := by
    simpa [Fin.sum_univ_succ, atlas6Cut5Capacity_eq_one] using hbound
  exact hbound'

/-- The full 32-cut LP-Q instance for this order-six graph is bounded by the
same exact certificate. The cut capacities are computed from the listed graph
edges and binary cut masks; the rational dual vector is 25 on mask 16 (`{5}`)
and zero elsewhere. -/
def atlas6MaskContains (c : Fin 32) (v : Fin 6) : Bool :=
  if v.val = 0 then false else Nat.testBit c.val (v.val - 1)

def atlas6CrossesMask (c : Fin 32) (u v : Fin 6) : Bool :=
  atlas6MaskContains c u != atlas6MaskContains c v

def atlas6CutCapacityQ (c : Fin 32) : ℚ :=
  ∑ e ∈ atlas6Edges,
    if atlas6CrossesMask c e.1 e.2 then (1 : ℚ) else 0

def atlas6MaskSeparates (c : Fin 32) (e : Fin 2) : Bool :=
  atlas6CrossesMask c (atlas6PairLeft e) (atlas6PairRight e)

def atlas6CertificateDual (c : Fin 32) : ℚ :=
  if c.val = 16 then 25 else 0

theorem atlas6Mask16Capacity_eq_one :
    atlas6CutCapacityQ ⟨16, by decide⟩ = 1 := by
  decide +kernel

theorem atlas6Mask16Separates_all (e : Fin 2) :
    atlas6MaskSeparates ⟨16, by decide⟩ e = true := by
  fin_cases e <;> decide +kernel

/-- Exact weak-duality replay of the full 32-cut order-six certificate for
arbitrary real LP-Q demands. This formalizes all cut capacities from the edge
list and uses the certificate's sole nonzero multiplier at the `{5}` cut. -/
theorem atlas_order6_full_lp_certificate_bound
    (x : Fin 2 → ℝ)
    (hx : lpqFeasible Finset.univ atlas6MaskSeparates
      (fun c => (atlas6CutCapacityQ c : ℝ)) x) :
    25 * x 0 + 25 * x 1 ≤ 25 := by
  have hcuts : ∀ c : Fin 32,
      (∑ e ∈ Finset.univ.filter (fun e => atlas6MaskSeparates c e), x e) ≤
        (atlas6CutCapacityQ c : ℝ) := hx.2
  have hcover : ∀ e ∈ (Finset.univ : Finset (Fin 2)),
      (25 : ℚ) ≤
        (∑ c : Fin 32, atlas6CertificateDual c *
          (if atlas6MaskSeparates c e then (1 : ℚ) else 0)) + 0 := by
    intro e he
    rw [Finset.sum_eq_single_of_mem (⟨16, by decide⟩ : Fin 32) (by simp)]
    · rw [atlas6Mask16Separates_all e]
      norm_num [atlas6CertificateDual]
    · intro c hc hne
      have hval : c.val ≠ 16 := by
        intro hv
        apply hne
        exact Fin.ext hv
      have hdual : atlas6CertificateDual c = 0 := by
        simp [atlas6CertificateDual, hval]
      simp [hdual]
  have hdualObjective :
      (∑ c : Fin 32, atlas6CutCapacityQ c * atlas6CertificateDual c) = 25 := by
    rw [Finset.sum_eq_single_of_mem (⟨16, by decide⟩ : Fin 32) (by simp)]
    · rw [atlas6Mask16Capacity_eq_one]
      norm_num [atlas6CertificateDual]
    · intro c hc hne
      have hval : c.val ≠ 16 := by
        intro hv
        apply hne
        exact Fin.ext hv
      have hdual : atlas6CertificateDual c = 0 := by
        simp [atlas6CertificateDual, hval]
      simp [hdual]
  have hbound := lpq_rational_dual_certificate_sound_for_real_primal
    (E := Fin 2) (C := Fin 32) (eligible := Finset.univ)
    (separated := atlas6MaskSeparates) (capacity := atlas6CutCapacityQ)
    (weight := fun _ => (25 : ℚ)) x
    (y := atlas6CertificateDual) (z := fun _ => (0 : ℚ))
    (by intro e he; exact (hx.1 e he).1)
    (by intro e he; exact (hx.1 e he).2)
    hcuts
    (by
      intro c
      unfold atlas6CertificateDual
      split_ifs <;> norm_num)
    (by intro e he; norm_num)
    hcover
  have hsum : (∑ e ∈ Finset.univ, (25 : ℝ) * x e) ≤ 25 := by
    have hdualObjectiveReal :
        (∑ c : Fin 32, (atlas6CutCapacityQ c : ℝ) *
          (atlas6CertificateDual c : ℝ)) = 25 := by
      exact_mod_cast hdualObjective
    simpa [hdualObjectiveReal] using hbound
  simpa [Fin.sum_univ_succ] using hsum



/-- P7's unordered same-side class pairs at distance at least four, represented
with increasing endpoints. The even-difference condition is the bipartition
condition for the path. -/
def path7EligiblePairs : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter fun q =>
    q.1.val < q.2.val ∧
      4 ≤ q.2.val - q.1.val ∧
      (q.2.val - q.1.val) % 2 = 0

def path7EligiblePairsListed : Finset (Fin 7 × Fin 7) :=
  {((0 : Fin 7), (4 : Fin 7)), ((0 : Fin 7), (6 : Fin 7)),
    ((1 : Fin 7), (5 : Fin 7)), ((2 : Fin 7), (6 : Fin 7))}

theorem path7_eligible_pair_list_complete :
    path7EligiblePairs = path7EligiblePairsListed := by
  decide


/-- The four eligible demand classes in the weighted blow-up of the seven-vertex
path with masses (8,24,21,23,23,16,9): (0,4), (0,6), (1,5), (2,6).
Every path distance is even and at least four. -/
def path7PairLeftIndex (p : Fin 4) : ℕ :=
  if p.val = 2 then 1 else if p.val = 3 then 2 else 0

def path7PairRightIndex (p : Fin 4) : ℕ :=
  if p.val = 0 then 4 else if p.val = 2 then 5 else 6

def path7IndexedPair (p : Fin 4) : Fin 7 × Fin 7 :=
  (⟨path7PairLeftIndex p, by fin_cases p <;> decide⟩,
    ⟨path7PairRightIndex p, by fin_cases p <;> decide⟩)

def path7IndexedPairs : Finset (Fin 7 × Fin 7) :=
  Finset.univ.image path7IndexedPair

theorem path7_indexed_pair_list_eq :
    path7IndexedPairs = path7EligiblePairsListed := by
  decide

theorem path7_indexed_pair_list_complete :
    path7IndexedPairs = path7EligiblePairs := by
  rw [path7_indexed_pair_list_eq, path7_eligible_pair_list_complete]


/-- The seven class masses used in the randomized P7 diagnostic. -/
def path7Mass (v : ℕ) : ℕ :=
  if v = 0 then 8 else if v = 1 then 24 else if v = 2 then 21 else
  if v = 3 then 23 else if v = 4 then 23 else if v = 5 then 16 else 9

/-- Squared shifted distance, derived from the endpoints on the path. -/
def path7PairWeight (p : Fin 4) : ℝ :=
  (((path7PairRightIndex p - path7PairLeftIndex p + 1) ^ 2 : ℕ) : ℝ)

/-- Product-of-class-sizes upper bound for each aggregated demand. -/
def path7PairUpper (p : Fin 4) : ℝ :=
  ((path7Mass (path7PairLeftIndex p) *
    path7Mass (path7PairRightIndex p) : ℕ) : ℝ)

/-- A prefix cut of P7 places all classes through c on one side. -/
def path7PrefixSeparated (c : Fin 6) (p : Fin 4) : Bool :=
  decide (path7PairLeftIndex p ≤ c.val ∧
    c.val < path7PairRightIndex p)

/-- Capacity of edge c--(c+1) in the weighted path blow-up. -/
def path7EdgeCapacity (c : Fin 6) : ℝ :=
  ((path7Mass c.val * path7Mass (c.val + 1) : ℕ) : ℝ)

/-- Incidence of a class-pair demand with edge c--(c+1) in P7. -/
def path7EdgeIncidence (c : Fin 6) (p : Fin 4) : ℝ :=
  if path7PrefixSeparated c p then 1 else 0

/-- Clone indices in a class of the indicated size. The class masses
in this example are all at most 24, so Fin 25 includes every active index. -/
def path7CloneClass (n : ℕ) : Finset (Fin 25) :=
  Finset.Iio ⟨path7Mass n, by unfold path7Mass; split_ifs <;> omega⟩

theorem path7_clone_class_card (n : ℕ) :
    (path7CloneClass n).card = path7Mass n := by
  simp [path7CloneClass]

/-- Clone-pair fiber over a base demand; the two coordinates index actual
vertices within its endpoint classes. -/
def path7CloneFiber (p : Fin 4) : Finset (Fin 25 × Fin 25) :=
  path7CloneClass (path7PairLeftIndex p) ×ˢ
    path7CloneClass (path7PairRightIndex p)

theorem path7_clone_fiber_card (p : Fin 4) :
    (path7CloneFiber p).card =
      path7Mass (path7PairLeftIndex p) *
        path7Mass (path7PairRightIndex p) := by
  simp [path7CloneFiber, Finset.card_product, path7_clone_class_card]


abbrev Path7CloneVertex := Fin 7 × Fin 25
abbrev Path7BlowupEdge := Fin 6 × (Fin 25 × Fin 25)

def path7NextClass (c : Fin 6) : Fin 7 :=
  ⟨c.val + 1, by omega⟩

def path7EdgeLeftVertex (e : Path7BlowupEdge) : Path7CloneVertex :=
  (⟨e.1.val, by omega⟩, e.2.1)

def path7EdgeRightVertex (e : Path7BlowupEdge) : Path7CloneVertex :=
  (path7NextClass e.1, e.2.2)

/-- The class-pair clone edges between consecutive path classes. -/
def path7EdgeCloneFiber (c : Fin 6) : Finset (Fin 25 × Fin 25) :=
  path7CloneClass c.val ×ˢ path7CloneClass (c.val + 1)

theorem path7_edge_clone_fiber_card (c : Fin 6) :
    (path7EdgeCloneFiber c).card =
      path7Mass c.val * path7Mass (c.val + 1) := by
  simp [path7EdgeCloneFiber, Finset.card_product, path7_clone_class_card]

/-- The finite edge set of the complete-bipartite blow-up of P7, with every
edge oriented from the lower-indexed class to the next class. -/
def path7BlowupEdges : Finset Path7BlowupEdge :=
  Finset.univ.filter fun e => e.2 ∈ path7EdgeCloneFiber e.1

/-- A vertex set representing the prefix side through class c. Inactive
slots are harmless isolated vertices in this ambient finite encoding. -/
def path7PrefixVertexSet (c : Fin 6) : Finset Path7CloneVertex :=
  Finset.univ.filter fun v => v.1.val ≤ c.val

def path7EdgeCrossesCut (S : Finset Path7CloneVertex)
    (e : Path7BlowupEdge) : Bool :=
  decide ((path7EdgeLeftVertex e ∈ S) ≠ (path7EdgeRightVertex e ∈ S))

def path7CutCapacity (S : Finset Path7CloneVertex) : ℝ :=
  ((path7BlowupEdges.filter (fun e => path7EdgeCrossesCut S e = true)).card : ℝ)

def path7PrefixBoundaryEdges (c : Fin 6) : Finset Path7BlowupEdge :=
  path7BlowupEdges.filter
    (fun e => path7EdgeCrossesCut (path7PrefixVertexSet c) e = true)


theorem path7_edge_crosses_prefix_iff (c : Fin 6)
    (e : Path7BlowupEdge) :
    path7EdgeCrossesCut (path7PrefixVertexSet c) e = true ↔
      e.1.val = c.val := by
  simp [path7EdgeCrossesCut, path7PrefixVertexSet, path7EdgeLeftVertex,
    path7EdgeRightVertex, path7NextClass, Finset.mem_filter]
  omega

theorem path7_prefix_boundary_edges_eq_image (c : Fin 6) :
    path7PrefixBoundaryEdges c =
      Finset.image (fun f => (c, f)) (path7EdgeCloneFiber c) := by
  ext e
  rcases e with ⟨i, a, b⟩
  simp [path7PrefixBoundaryEdges, path7BlowupEdges,
    path7EdgeCloneFiber, path7_edge_crosses_prefix_iff]
  constructor
  · rintro ⟨hab, hval⟩
    have hi : i = c := Fin.ext hval
    subst i
    exact ⟨hab, rfl⟩
  · rintro ⟨hab, hEq⟩
    have hi : i = c := hEq.symm
    subst i
    exact ⟨hab, rfl⟩

theorem path7_prefix_cut_capacity_eq (c : Fin 6) :
    path7CutCapacity (path7PrefixVertexSet c) = path7EdgeCapacity c := by
  change ((path7PrefixBoundaryEdges c).card : ℝ) = path7EdgeCapacity c
  rw [path7_prefix_boundary_edges_eq_image]
  have hinj : Function.Injective
      (fun f : Fin 25 × Fin 25 => (c, f)) := by
    intro f g h
    exact congrArg Prod.snd h
  rw [Finset.card_image_of_injective _ hinj]
  unfold path7EdgeCapacity
  exact_mod_cast path7_edge_clone_fiber_card c

def path7DemandLeftVertex (p : Fin 4) (f : Fin 25 × Fin 25) :
    Path7CloneVertex :=
  (⟨path7PairLeftIndex p, by fin_cases p <;> decide⟩, f.1)

def path7DemandRightVertex (p : Fin 4) (f : Fin 25 × Fin 25) :
    Path7CloneVertex :=
  (⟨path7PairRightIndex p, by fin_cases p <;> decide⟩, f.2)

def path7DemandCrossesCut (S : Finset Path7CloneVertex)
    (p : Fin 4) (f : Fin 25 × Fin 25) : Bool :=
  decide ((path7DemandLeftVertex p f ∈ S) ≠
    (path7DemandRightVertex p f ∈ S))

def path7FullCloneLPQFeasible (x : Fin 4 → Fin 25 × Fin 25 → ℝ) : Prop :=
  (∀ p f, f ∈ path7CloneFiber p → 0 ≤ x p f ∧ x p f ≤ 1) ∧
  (∀ S : Finset Path7CloneVertex,
    (∑ p ∈ (Finset.univ : Finset (Fin 4)),
      ∑ f ∈ path7CloneFiber p,
        if path7DemandCrossesCut S p f then x p f else 0) ≤
      path7CutCapacity S)


/-- Exact dual prices: 25 on the central edge cut and 24 on the
(0,6) endpoint-product constraint. -/
def path7CutDual (c : Fin 6) : ℝ :=
  if c.val = 2 then 25 else 0

def path7UpperDual (p : Fin 4) : ℝ :=
  if p.val = 1 then 24 else 0

/-- A rational weak-duality certificate bounds every aggregated feasible
demand vector on this weighted P7 blow-up by 13,803. This certifies the
particular sampled LP instance exactly; it is not a uniform theorem for trees. -/
theorem path7_sample_dual_bound (x : Fin 4 → ℝ)
    (hx0 : ∀ p, 0 ≤ x p)
    (hxupper : ∀ p, x p ≤ path7PairUpper p)
    (hcuts : ∀ c,
      (∑ p : Fin 4, path7EdgeIncidence c p * x p) ≤ path7EdgeCapacity c) :
    (∑ p : Fin 4, path7PairWeight p * x p) ≤ 13803 := by
  have hcentral : ∀ p : Fin 4,
      path7EdgeIncidence ⟨2, by decide⟩ p = 1 := by
    intro p
    fin_cases p <;> norm_num [path7EdgeIncidence, path7PrefixSeparated,
      path7PairLeftIndex, path7PairRightIndex]
  have hcover : ∀ p ∈ (Finset.univ : Finset (Fin 4)),
      path7PairWeight p ≤
        (∑ c : Fin 6, path7CutDual c * path7EdgeIncidence c p) +
          path7UpperDual p := by
    intro p hp
    have hcentral' : path7EdgeIncidence (2 : Fin 6) p = 1 := by
      simpa using hcentral p
    have hsum :
        (∑ c : Fin 6, path7CutDual c * path7EdgeIncidence c p) = 25 := by
      rw [Finset.sum_eq_single_of_mem (⟨2, by decide⟩ : Fin 6) (by simp)]
      · simp [path7CutDual, hcentral']
      · intro c hc hne
        have hval : c.val ≠ 2 := by
          intro h
          apply hne
          exact Fin.ext h
        simp [path7CutDual, hval]
    rw [hsum]
    fin_cases p <;> norm_num [path7PairWeight, path7PairLeftIndex,
      path7PairRightIndex, path7UpperDual]
  have hweak := lpq_weighted_dual_certificate_sound
    (E := Fin 4) (C := Fin 6) (eligible := Finset.univ)
    path7EdgeIncidence path7EdgeCapacity path7CutDual path7PairUpper
    path7PairWeight x path7UpperDual
    (by intro p hp; exact hx0 p)
    (by intro p hp; exact hxupper p)
    hcuts
    (by intro c; unfold path7CutDual; split_ifs <;> norm_num)
    (by intro p hp; unfold path7UpperDual; split_ifs <;> norm_num)
    hcover
  have hcutSum :
      (∑ c : Fin 6, path7EdgeCapacity c * path7CutDual c) = 12075 := by
    rw [Finset.sum_eq_single_of_mem (⟨2, by decide⟩ : Fin 6) (by simp)]
    · norm_num [path7EdgeCapacity, path7Mass, path7CutDual]
    · intro c hc hne
      have hval : c.val ≠ 2 := by
        intro h
        apply hne
        exact Fin.ext h
      simp [path7CutDual, hval]
  have hupperSum :
      (∑ p : Fin 4, path7PairUpper p * path7UpperDual p) = 1728 := by
    rw [Finset.sum_eq_single_of_mem (⟨1, by decide⟩ : Fin 4) (by simp)]
    · norm_num [path7PairUpper, path7Mass, path7PairLeftIndex,
        path7PairRightIndex, path7UpperDual]
    · intro p hp hne
      have hval : p.val ≠ 1 := by
        intro h
        apply hne
        exact Fin.ext h
      simp [path7UpperDual, hval]
  rw [hcutSum, hupperSum] at hweak
  norm_num at hweak
  exact hweak


/-- Feasible primal point returned by the diagnostic optimizer. -/
def path7PrimalDemand (p : Fin 4) : ℝ :=
  if p.val = 0 then 115 else if p.val = 1 then 72 else
  if p.val = 2 then 224 else 72

theorem path7_primal_is_feasible :
    (∀ p, 0 ≤ path7PrimalDemand p ∧
      path7PrimalDemand p ≤ path7PairUpper p) ∧
    (∀ c, (∑ p : Fin 4,
      path7EdgeIncidence c p * path7PrimalDemand p) ≤ path7EdgeCapacity c) := by
  constructor
  · intro p
    fin_cases p <;>
      norm_num [path7PrimalDemand, path7PairUpper, path7Mass,
        path7PairLeftIndex, path7PairRightIndex]
  · intro c
    fin_cases c <;>
      norm_num [Fin.sum_univ_succ, path7EdgeIncidence, path7PrefixSeparated,
        path7PrimalDemand, path7PairLeftIndex, path7PairRightIndex,
        path7EdgeCapacity, path7Mass]

theorem path7_primal_objective :
    (∑ p : Fin 4, path7PairWeight p * path7PrimalDemand p) = 13803 := by
  norm_num [Fin.sum_univ_succ, path7PairWeight, path7PairLeftIndex,
    path7PairRightIndex, path7PrimalDemand]

/-- The exact optimum of the recorded weighted-P7 LP instance: the dual
certificate gives the upper bound and the explicit feasible point attains it. -/
theorem path7_sample_optimum_exact :
    (∀ x : Fin 4 → ℝ,
      (∀ p, 0 ≤ x p) →
      (∀ p, x p ≤ path7PairUpper p) →
      (∀ c, (∑ p : Fin 4, path7EdgeIncidence c p * x p) ≤
        path7EdgeCapacity c) →
      (∑ p : Fin 4, path7PairWeight p * x p) ≤ 13803) ∧
    ∃ x : Fin 4 → ℝ,
      (∀ p, 0 ≤ x p ∧ x p ≤ path7PairUpper p) ∧
      (∀ c, (∑ p : Fin 4, path7EdgeIncidence c p * x p) ≤
        path7EdgeCapacity c) ∧
      (∑ p : Fin 4, path7PairWeight p * x p) = 13803 := by
  constructor
  · intro x hx0 hxupper hcuts
    exact path7_sample_dual_bound x hx0 hxupper hcuts
  · refine ⟨path7PrimalDemand, path7_primal_is_feasible.1,
      path7_primal_is_feasible.2, path7_primal_objective⟩


/-- Prefix-cut feasible clone demands aggregate to a vector bounded by the
exact P7 relaxation certificate. Any full clone-level LP-Q feasible vector
satisfies these prefix-cut constraints; this theorem isolates that necessary
aggregation step without claiming that its primal witness satisfies every
clone-level cut. -/
theorem path7_clone_prefix_lp_bound
    (x : Fin 4 → Fin 25 × Fin 25 → ℝ)
    (hx : ∀ p ∈ (Finset.univ : Finset (Fin 4)),
      ∀ f ∈ path7CloneFiber p, 0 ≤ x p f ∧ x p f ≤ 1)
    (hcuts : ∀ c : Fin 6,
      (∑ p ∈ (Finset.univ : Finset (Fin 4)),
        ∑ f ∈ path7CloneFiber p,
          if path7PrefixSeparated c p then x p f else 0) ≤
            path7EdgeCapacity c) :
    (∑ p : Fin 4,
      path7PairWeight p * aggregateFiberDemand path7CloneFiber x p) ≤ 13803 := by
  have hag := aggregate_fiber_demands_cut_feasible
    (eligible := (Finset.univ : Finset (Fin 4)))
    (fiber := path7CloneFiber)
    (baseSeparated := path7PrefixSeparated)
    (cloneSeparated := fun c p f => path7PrefixSeparated c p)
    (capacity := path7EdgeCapacity) (x := x) hx
    (by intro c p f; rfl) hcuts
  have hupper : ∀ p, aggregateFiberDemand path7CloneFiber x p ≤
      path7PairUpper p := by
    intro p
    have hp := hag.1 p (by simp)
    calc
      aggregateFiberDemand path7CloneFiber x p ≤
          (path7CloneFiber p).card := hp.2
      _ = path7PairUpper p := by
        unfold path7PairUpper
        exact_mod_cast path7_clone_fiber_card p
  have hcutsEdge : ∀ c : Fin 6,
      (∑ p : Fin 4,
        path7EdgeIncidence c p *
          aggregateFiberDemand path7CloneFiber x p) ≤ path7EdgeCapacity c := by
    intro c
    simpa [path7EdgeIncidence, Finset.sum_filter] using hag.2 c
  exact path7_sample_dual_bound
    (fun p => aggregateFiberDemand path7CloneFiber x p)
    (by intro p; exact (hag.1 p (by simp)).1)
    hupper hcutsEdge


theorem path7_demand_crosses_prefix (c : Fin 6) (p : Fin 4)
    (f : Fin 25 × Fin 25) :
    path7DemandCrossesCut (path7PrefixVertexSet c) p f =
      path7PrefixSeparated c p := by
  fin_cases p <;> fin_cases c <;>
    norm_num [path7DemandCrossesCut, path7PrefixVertexSet,
      path7DemandLeftVertex, path7DemandRightVertex,
      path7PrefixSeparated, path7PairLeftIndex, path7PairRightIndex,
      Finset.mem_filter]

/-- The full clone-level LP-Q constraints for the explicitly defined
weighted blow-up of P7 imply the 13,803 bound. The proof restricts the
all-subsets cut condition to the six prefix cuts, whose capacities have been
computed from the actual blow-up edge set above. -/
theorem path7_full_clone_lpq_bound
    (x : Fin 4 → Fin 25 × Fin 25 → ℝ)
    (hfull : path7FullCloneLPQFeasible x) :
    (∑ p : Fin 4,
      path7PairWeight p * aggregateFiberDemand path7CloneFiber x p) ≤ 13803 := by
  have hx : ∀ p ∈ (Finset.univ : Finset (Fin 4)),
      ∀ f ∈ path7CloneFiber p, 0 ≤ x p f ∧ x p f ≤ 1 := by
    intro p hp f hf
    exact hfull.1 p f hf
  have hcuts : ∀ c : Fin 6,
      (∑ p ∈ (Finset.univ : Finset (Fin 4)),
        ∑ f ∈ path7CloneFiber p,
          if path7PrefixSeparated c p then x p f else 0) ≤
            path7EdgeCapacity c := by
    intro c
    have hc := hfull.2 (path7PrefixVertexSet c)
    rw [path7_prefix_cut_capacity_eq c] at hc
    simpa only [path7_demand_crosses_prefix c] using hc
  exact path7_clone_prefix_lp_bound x hx hcuts

end Erdos23
