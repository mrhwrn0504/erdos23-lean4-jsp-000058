module

public import Erdos23.CutGeometry
public import Erdos23.GammaBridge
public import Erdos23.LPQBridge
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

public section

namespace Erdos23

/-- A graph on a finite vertex type has a finite type of undirected edges. -/
noncomputable instance graphEdgeSetFintype
    {V : Type*} [Fintype V] (G : SimpleGraph V) : Fintype G.edgeSet := by
  classical
  exact G.fintypeEdgeSet

/-- The finite list of both orientations of the edges of a finite simple
graph. -/
def directedEdges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  Finset.univ.filter fun p => G.Adj p.1 p.2

theorem mem_directedEdges_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) :
    p ∈ directedEdges G ↔ G.Adj p.1 p.2 := by
  simp [directedEdges]

theorem directedEdges_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (directedEdges G).card = 2 * G.edgeFinset.card := by
  classical
  calc
    (directedEdges G).card = (Finset.univ.filter
        (fun p : V × V => G.Adj p.1 p.2)).card := rfl
    _ = 2 * G.edgeFinset.card := by
      have hi : (graphEdgeSetFintype G) = G.fintypeEdgeSet := Subsingleton.elim _ _
      change _ = 2 * (@SimpleGraph.edgeFinset V G (graphEdgeSetFintype G)).card
      rw [hi]
      simpa using G.two_mul_card_edgeFinset.symm

/-- The spanning subgraph consisting of the edges crossing a given cut. -/
@[expose] def cutSubgraph {V : Type*} (G : SimpleGraph V) (side : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ side u ≠ side v
  symm.symm u v h := by
    exact ⟨G.symm.symm u v h.1, h.2.symm⟩
  loopless.irrefl u h := by
    exact G.loopless.irrefl u h.1

/-- The spanning subgraph of original edges left uncut by a two-coloring. -/
@[expose] def uncutSubgraph {V : Type*} (G : SimpleGraph V) (side : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ side u = side v
  symm.symm u v h := by
    exact ⟨G.symm.symm u v h.1, h.2.symm⟩
  loopless.irrefl u h := by
    exact G.loopless.irrefl u h.1

/-- Cut edges of `G` that also cross a specified vertex-set boundary. -/
@[expose] def cutBoundarySubgraph {V : Type*}
    (G : SimpleGraph V) (side : V → Bool) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ side u ≠ side v ∧ ((u ∈ S) ≠ (v ∈ S))
  symm.symm u v h := by
    exact ⟨G.symm.symm u v h.1, h.2.1.symm, h.2.2.symm⟩
  loopless.irrefl u h := by
    exact G.loopless.irrefl u h.1

/-- Uncut edges of `G` that cross a specified vertex-set boundary. -/
def uncutBoundarySubgraph {V : Type*}
    (G : SimpleGraph V) (side : V → Bool) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ side u = side v ∧ ((u ∈ S) ≠ (v ∈ S))
  symm.symm u v h := by
    exact ⟨G.symm.symm u v h.1, h.2.1.symm, h.2.2.symm⟩
  loopless.irrefl u h := by
    exact G.loopless.irrefl u h.1

/-- Boolean predicate that an unordered vertex pair is separated by a cut
specified by a finite vertex set. -/
@[expose] def pairSeparatedBy {V : Type*} [DecidableEq V] (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide ((u ∈ S) ≠ (v ∈ S)), by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]⟩

/-- Whether an unordered vertex pair lies on one side of the maximum-cut
bipartition. -/
def pairSameSideAs {V : Type*} (side : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (side u = side v), by
    intro u v
    simp [eq_comm]⟩

/-- The uncut graph edges crossing a vertex-set boundary are exactly the
uncut edges whose unordered endpoint pair is separated by that set. -/
theorem uncutBoundary_edgeFinset_eq_filter
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (S : Finset V) :
    (uncutBoundarySubgraph G side S).edgeFinset =
      (uncutSubgraph G side).edgeFinset.filter (fun e => pairSeparatedBy S e) := by
  classical
  ext e
  obtain ⟨u, v⟩ := e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  simp [uncutBoundarySubgraph, uncutSubgraph, pairSeparatedBy,
    Sym2.lift_mk, and_assoc]

/-- Convert the elementary crossing-walk encoding to Mathlib's graph walk in
the actual cut subgraph. -/
theorem exists_cutSubgraphWalk_of_crossingWalk
    {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    {u v : V} {n : ℕ} (p : CrossingWalk G.Adj side u v n) :
    Nonempty ((cutSubgraph G side).Walk u v) := by
  induction p with
  | nil x => exact ⟨SimpleGraph.Walk.nil⟩
  | @cons x y z n hEdge hCross tail ih =>
      rcases ih with ⟨tailWalk⟩
      exact ⟨SimpleGraph.Walk.cons ⟨hEdge, hCross⟩ tailWalk⟩

/-- Every walk in the cut subgraph is a crossing walk in the original graph. -/
theorem cutSubgraphWalkToCrossingWalk
    {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    {u v : V} (p : (cutSubgraph G side).Walk u v) :
    CrossingWalk G.Adj side u v p.length := by
  induction p with
  | nil => exact CrossingWalk.nil _
  | @cons x y z hEdge tail ih =>
      exact CrossingWalk.cons hEdge.1 hEdge.2 ih

/-- A natural-number realization of the shortest walk length, for connected
vertex pairs. -/
theorem walk_length_exists
    {V : Type*} (G : SimpleGraph V) (u v : V) (hconn : Nonempty (G.Walk u v)) :
    ∃ n, ∃ p : G.Walk u v, p.length = n := by
  rcases hconn with ⟨p⟩
  exact ⟨p.length, p, rfl⟩

noncomputable def shortestWalkLength
    {V : Type*} (G : SimpleGraph V) (u v : V) (hconn : Nonempty (G.Walk u v)) : ℕ :=
  by
    classical
    exact Nat.find (walk_length_exists G u v hconn)

/-- Reversing graph walks preserves length, so shortest-walk distance is
symmetric. -/
theorem shortestWalkLength_symm
    {V : Type*} (G : SimpleGraph V) (u v : V)
    (hconnUV : Nonempty (G.Walk u v)) (hconnVU : Nonempty (G.Walk v u)) :
    shortestWalkLength G u v hconnUV = shortestWalkLength G v u hconnVU := by
  classical
  apply Nat.le_antisymm
  · rcases Nat.find_spec (walk_length_exists G v u hconnVU) with ⟨p, hp⟩
    have hmin : shortestWalkLength G u v hconnUV ≤ p.reverse.length := by
      unfold shortestWalkLength
      exact Nat.find_min' (walk_length_exists G u v hconnUV) ⟨p.reverse, rfl⟩
    calc
      shortestWalkLength G u v hconnUV ≤ p.reverse.length := hmin
      _ = p.length := p.length_reverse
      _ = shortestWalkLength G v u hconnVU := hp
  · rcases Nat.find_spec (walk_length_exists G u v hconnUV) with ⟨p, hp⟩
    have hmin : shortestWalkLength G v u hconnVU ≤ p.reverse.length := by
      unfold shortestWalkLength
      exact Nat.find_min' (walk_length_exists G v u hconnVU) ⟨p.reverse, rfl⟩
    calc
      shortestWalkLength G v u hconnVU ≤ p.reverse.length := hmin
      _ = p.length := p.length_reverse
      _ = shortestWalkLength G u v hconnUV := hp

/-- Total graph distance: shortest-walk length for connected pairs, and zero
for pairs in different connected components. -/
@[expose] noncomputable def graphWalkDistance {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact if hconn : Nonempty (G.Walk u v) then shortestWalkLength G u v hconn else 0

/-- The total graph distance is symmetric, including the disconnected case. -/
theorem graphWalkDistance_symm
    {V : Type*} (G : SimpleGraph V) (u v : V) :
    graphWalkDistance G u v = graphWalkDistance G v u := by
  classical
  by_cases hconn : Nonempty (G.Walk u v)
  · have hconn' : Nonempty (G.Walk v u) := by
      rcases hconn with ⟨p⟩
      exact ⟨p.reverse⟩
    simp [graphWalkDistance, hconn, hconn', shortestWalkLength_symm]
  · have hconn' : ¬ Nonempty (G.Walk v u) := by
      intro h
      rcases h with ⟨p⟩
      exact hconn ⟨p.reverse⟩
    simp [graphWalkDistance, hconn, hconn']

/-- The shortest-path distance in the cut subgraph, indexed by undirected
vertex pairs. -/
@[expose] noncomputable def cutSubgraphDistance {V : Type*}
    (G : SimpleGraph V) (side : V → Bool) : Sym2 V → ℕ :=
  (Sym2.lift ⟨fun u v => graphWalkDistance (cutSubgraph G side) u v,
    fun u v => graphWalkDistance_symm (cutSubgraph G side) u v⟩ : Sym2 V → ℕ)

/-- The shortest-walk length is at most the length of any walk. -/
theorem shortestWalkLength_le_length
    {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    shortestWalkLength G u v ⟨p⟩ ≤ p.length := by
  classical
  unfold shortestWalkLength
  exact Nat.find_min' (walk_length_exists G u v ⟨p⟩) ⟨p, rfl⟩

/-- The shortest-walk length is attained by a walk. -/
theorem exists_walk_attaining_shortestWalkLength
    {V : Type*} (G : SimpleGraph V) (u v : V) (hconn : Nonempty (G.Walk u v)) :
    ∃ p : G.Walk u v, p.length = shortestWalkLength G u v hconn := by
  classical
  unfold shortestWalkLength
  exact Nat.find_spec (walk_length_exists G u v hconn)

/-- Every cut-subgraph walk between the endpoints of an uncut edge in a
triangle-free graph has length at least four. -/
theorem cutSubgraph_walk_length_ge_four
    {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    {u v : V} (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (huv : G.Adj u v) (hUncut : side u = side v)
    (p : (cutSubgraph G side).Walk u v) : 4 ≤ p.length := by
  apply trianglefree_uncut_crossing_walk_length_ge_four
    (Adj := G.Adj) hTriangle (fun a b h => G.symm.symm a b h)
    (fun a => G.loopless.irrefl a) huv hUncut
  exact cutSubgraphWalkToCrossingWalk G side p

/-- Maximum-cut reachability expressed as an actual Mathlib walk in the
crossing-edge subgraph. -/
theorem maximum_cut_uncut_edge_connected_in_cutSubgraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    {u v : V} (huv : G.Adj u v) (hUncut : side u = side v) :
    Nonempty ((cutSubgraph G side).Walk u v) := by
  have hcross := maximum_cut_uncut_edge_preserves_crossing_reachability
    (directedEdges G) (fun a b hab => by
      simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact G.symm.symm a b hab)
    side hMax (root := u) (u := u) (v := v)
    ⟨0, CrossingWalk.nil u⟩ (by simpa [directedEdges] using huv) hUncut
  have hcross' : ∃ n, CrossingWalk G.Adj side u v n := by
    simpa [directedEdges] using hcross
  rcases hcross' with ⟨n, p⟩
  exact exists_cutSubgraphWalk_of_crossingWalk G side p

/-- For an uncut edge of a maximum cut in a triangle-free graph, the actual
shortest-path distance in the cut subgraph is at least four. -/
theorem maximum_cut_uncut_edge_shortestWalkLength_ge_four
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    {u v : V} (huv : G.Adj u v) (hUncut : side u = side v) :
    4 ≤ shortestWalkLength (cutSubgraph G side) u v
      (maximum_cut_uncut_edge_connected_in_cutSubgraph G side hMax huv hUncut) := by
  let hconn := maximum_cut_uncut_edge_connected_in_cutSubgraph G side hMax huv hUncut
  rcases exists_walk_attaining_shortestWalkLength (cutSubgraph G side) u v hconn with
    ⟨p, hp⟩
  rw [← hp]
  exact cutSubgraph_walk_length_ge_four G side hTriangle huv hUncut p

/-- Every undirected uncut edge has cut-subgraph distance at least four. -/
theorem maximum_cut_cutSubgraphDistance_ge_four
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    {e : Sym2 V} (he : e ∈ (uncutSubgraph G side).edgeFinset) :
    4 ≤ cutSubgraphDistance G side e := by
  obtain ⟨u, v⟩ := e
  have heMem := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heMem
  have he' : G.Adj u v ∧ side u = side v := by
    simpa [uncutSubgraph] using heMem
  rcases he' with ⟨huv, hUncut⟩
  let hconn := maximum_cut_uncut_edge_connected_in_cutSubgraph G side hMax huv hUncut
  have hdist := maximum_cut_uncut_edge_shortestWalkLength_ge_four
    G hTriangle side hMax huv hUncut
  rw [cutSubgraphDistance, Sym2.lift_mk]
  change 4 ≤ graphWalkDistance (cutSubgraph G side) u v
  rw [graphWalkDistance, dite_eq_left hconn]
  exact hdist

/-- The edges left after deleting the uncut edges are exactly the crossing
edges of the coloring. -/
theorem delete_uncutSubgraph_eq_cutSubgraph
    {V : Type*} (G : SimpleGraph V) (side : V → Bool) :
    G.deleteEdges (uncutSubgraph G side).edgeSet = cutSubgraph G side := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj]
  by_cases hSide : side u = side v <;>
    simp [SimpleGraph.mem_edgeSet, cutSubgraph, uncutSubgraph, hSide]

/-- Every cut subgraph is bipartite, witnessed by the original two coloring
classes. -/
theorem cutSubgraph_isBipartite
    {V : Type*} (G : SimpleGraph V) (side : V → Bool) :
    (cutSubgraph G side).IsBipartite := by
  apply (SimpleGraph.isBipartite_iff_exists_isBipartiteWith).2
  refine ⟨{v | side v = false}, {v | side v = true}, ?_⟩
  constructor
  · rw [Set.disjoint_left]
    intro v hvFalse hvTrue
    simp only [Set.mem_ofPred_eq] at hvFalse hvTrue
    rw [hvFalse] at hvTrue
    cases hvTrue
  · intro u v hadj
    have hcross := hadj.2
    cases hu : side u <;> cases hv : side v <;> simp_all [Set.mem_ofPred_eq]

/-- The oriented cut count is exactly twice the usual number of undirected
cut edges. -/
theorem directed_cut_count_eq_two_mul_undirected
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) :
    cutCount (directedEdges G) side = 2 * (cutSubgraph G side).edgeFinset.card := by
  classical
  have h := (cutSubgraph G side).two_mul_card_edgeFinset
  have hEdges : (directedEdges G).filter (fun p => side p.1 ≠ side p.2) =
      Finset.univ.filter (fun (p : V × V) => (cutSubgraph G side).Adj p.1 p.2) := by
    unfold directedEdges
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    rcases p with ⟨u, v⟩
    rfl
  calc
    cutCount (directedEdges G) side =
        (Finset.univ.filter (fun (p : V × V) => (cutSubgraph G side).Adj p.1 p.2)).card := by
      change ((directedEdges G).filter (fun p => side p.1 ≠ side p.2)).card = _
      rw [hEdges]
    _ = 2 * (cutSubgraph G side).edgeFinset.card := h.symm

/-- The oriented uncut count is twice the undirected number of uncut edges. -/
theorem directed_uncut_count_eq_two_mul_undirected
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) :
    uncutCount (directedEdges G) side = 2 * (uncutSubgraph G side).edgeFinset.card := by
  classical
  have h := (uncutSubgraph G side).two_mul_card_edgeFinset
  have hEdges : (directedEdges G).filter (fun p => side p.1 = side p.2) =
      Finset.univ.filter (fun (p : V × V) => (uncutSubgraph G side).Adj p.1 p.2) := by
    unfold directedEdges
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    rcases p with ⟨u, v⟩
    rfl
  calc
    uncutCount (directedEdges G) side =
        (Finset.univ.filter (fun (p : V × V) => (uncutSubgraph G side).Adj p.1 p.2)).card := by
      change ((directedEdges G).filter (fun p => side p.1 = side p.2)).card = _
      rw [hEdges]
    _ = 2 * (uncutSubgraph G side).edgeFinset.card := h.symm

/-- The directed maximum-cut boundary constraint is exactly twice its
undirected `SimpleGraph` form. -/
theorem directed_uncut_boundary_count_eq_two_mul_undirected
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (S : Finset V) :
    uncutCount (boundaryEdges (directedEdges G) S) side =
      2 * (uncutBoundarySubgraph G side S).edgeFinset.card := by
  classical
  have h := (uncutBoundarySubgraph G side S).two_mul_card_edgeFinset
  have hEdges :
      (directedEdges G).filter (fun p => side p.1 = side p.2 ∧
        ((p.1 ∈ S) ≠ (p.2 ∈ S))) =
      Finset.univ.filter (fun (p : V × V) =>
        (uncutBoundarySubgraph G side S).Adj p.1 p.2) := by
    unfold directedEdges
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    rcases p with ⟨u, v⟩
    rfl
  calc
    uncutCount (boundaryEdges (directedEdges G) S) side =
        ((directedEdges G).filter (fun p => side p.1 = side p.2 ∧
          ((p.1 ∈ S) ≠ (p.2 ∈ S)))).card := by
      simp [uncutCount, boundaryEdges, Finset.filter_filter, and_comm]
    _ = (Finset.univ.filter (fun (p : V × V) =>
          (uncutBoundarySubgraph G side S).Adj p.1 p.2)).card := by
      rw [hEdges]
    _ = 2 * (uncutBoundarySubgraph G side S).edgeFinset.card := h.symm

/-- The cut-edge crossing count on the same boundary also converts from
oriented pairs to undirected edges with the factor of two. -/
theorem directed_cut_boundary_count_eq_two_mul_undirected
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (S : Finset V) :
    cutCount (boundaryEdges (directedEdges G) S) side =
      2 * (cutBoundarySubgraph G side S).edgeFinset.card := by
  classical
  have h := (cutBoundarySubgraph G side S).two_mul_card_edgeFinset
  have hEdges :
      (directedEdges G).filter (fun p => side p.1 ≠ side p.2 ∧
        ((p.1 ∈ S) ≠ (p.2 ∈ S))) =
      Finset.univ.filter (fun (p : V × V) =>
        (cutBoundarySubgraph G side S).Adj p.1 p.2) := by
    unfold directedEdges
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    rcases p with ⟨u, v⟩
    rfl
  calc
    cutCount (boundaryEdges (directedEdges G) S) side =
        ((directedEdges G).filter (fun p => side p.1 ≠ side p.2 ∧
          ((p.1 ∈ S) ≠ (p.2 ∈ S)))).card := by
      simp [cutCount, boundaryEdges, Finset.filter_filter, and_comm]
    _ = (Finset.univ.filter (fun (p : V × V) =>
          (cutBoundarySubgraph G side S).Adj p.1 p.2)).card := by
      rw [hEdges]
    _ = 2 * (cutBoundarySubgraph G side S).edgeFinset.card := h.symm

/-- In a maximum cut, every edge boundary separates no more uncut graph edges
than cut graph edges, in the usual undirected graph-count convention. -/
theorem maximum_cut_undirected_boundary_constraint
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (S : Finset V) :
    (uncutBoundarySubgraph G side S).edgeFinset.card ≤
      (cutBoundarySubgraph G side S).edgeFinset.card := by
  have h := maximum_cut_uncut_boundary_le_cut_boundary (directedEdges G) side hMax S
  rw [directed_uncut_boundary_count_eq_two_mul_undirected,
    directed_cut_boundary_count_eq_two_mul_undirected] at h
  omega

/-- The uncut-edge indicator is feasible for the full LP-Q pair set of the
maximum-cut subgraph. The pair set consists of same-side pairs at cut-subgraph
distance at least four; its boundary sums reduce exactly to the uncut-edge
boundary counts already controlled by maximum-cut optimality. -/
theorem maximum_cut_uncut_indicator_lpq_feasible
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side) :
    lpqFeasible
      (Finset.univ.filter (fun e : Sym2 V =>
        pairSameSideAs side e &&
          decide (4 ≤ cutSubgraphDistance G side e)))
      (fun S e => pairSeparatedBy S e)
      (fun S => ((cutBoundarySubgraph G side S).edgeFinset.card : ℝ))
      (fun e => if e ∈ (uncutSubgraph G side).edgeFinset then 1 else 0) := by
  classical
  let selected := (uncutSubgraph G side).edgeFinset
  let eligible := Finset.univ.filter (fun e : Sym2 V =>
    pairSameSideAs side e && decide (4 ≤ cutSubgraphDistance G side e))
  let separated : Finset V → Sym2 V → Bool := pairSeparatedBy
  let capacity := fun S => ((cutBoundarySubgraph G side S).edgeFinset.card : ℝ)
  have hsub : selected ⊆ eligible := by
    intro e he
    simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨u, v⟩ := e
    have he' : G.Adj u v ∧ side u = side v := by
      have hm := he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hm
      simpa [uncutSubgraph] using hm
    rcases he' with ⟨huv, hsame⟩
    rw [Bool.and_eq_true]
    constructor
    · simp [pairSameSideAs, Sym2.lift_mk, hsame]
    · simpa using maximum_cut_cutSubgraphDistance_ge_four
        G hTriangle side hMax he
  have hselected : lpqFeasible selected separated capacity (fun _ => (1 : ℝ)) := by
    change (∀ e ∈ selected, 0 ≤ (fun _ : Sym2 V => (1 : ℝ)) e ∧
        (fun _ : Sym2 V => (1 : ℝ)) e ≤ 1) ∧
      (∀ S, (∑ e ∈ selected.filter (fun e => separated S e),
        (fun _ : Sym2 V => (1 : ℝ)) e) ≤ capacity S)
    constructor
    · intro e he
      norm_num
    · intro S
      have hsum :
          (∑ e ∈ selected.filter (fun e => separated S e), (1 : ℝ)) =
            (uncutBoundarySubgraph G side S).edgeFinset.card := by
        calc
          (∑ e ∈ selected.filter (fun e => separated S e), (1 : ℝ)) =
              ((selected.filter (fun e => separated S e)).card : ℝ) := by simp
          _ = ((uncutBoundarySubgraph G side S).edgeFinset.card : ℝ) := by
            rw [← uncutBoundary_edgeFinset_eq_filter]
      rw [hsum]
      change ((uncutBoundarySubgraph G side S).edgeFinset.card : ℝ) ≤
        ((cutBoundarySubgraph G side S).edgeFinset.card : ℝ)
      exact_mod_cast maximum_cut_undirected_boundary_constraint G side hMax S
  have hextended := lpq_extend_feasible_by_zero
    eligible selected separated capacity (fun _ => (1 : ℝ)) hsub hselected
  simpa [eligible, selected, separated, capacity] using hextended

/-- Every finite simple graph has a maximum cut. -/
theorem exists_maximum_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ side : V → Bool, ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side := by
  classical
  obtain ⟨side, hside, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V → Bool))
      (fun s => cutCount (directedEdges G) s) ⟨fun _ => false, Finset.mem_univ _⟩
  exact ⟨side, fun side' => hmax side' (Finset.mem_univ _)⟩

/-- A maximum cut minimizes the usual undirected number of uncut edges. -/
theorem maximum_cut_minimizes_undirected_uncut_edge_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side) :
    ∀ side' : V → Bool,
      (uncutSubgraph G side).edgeFinset.card ≤
        (uncutSubgraph G side').edgeFinset.card := by
  intro side'
  have h := maximum_cut_minimizes_uncut_count (directedEdges G) side hMax side'
  rw [directed_uncut_count_eq_two_mul_undirected (G := G) side,
      directed_uncut_count_eq_two_mul_undirected (G := G) side'] at h
  omega

/-- Any edge set whose deletion makes a graph bipartite contains all edges
uncut by some two-coloring of the original graph. -/
theorem exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V))
    (hBip : (G.deleteEdges (S : Set (Sym2 V))).IsBipartite) :
    ∃ side : V → Bool,
      (uncutSubgraph G side).edgeFinset ⊆ S := by
  classical
  obtain ⟨left, right, hLR⟩ :=
    SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hBip
  let side : V → Bool := fun v => decide (v ∈ left)
  refine ⟨side, ?_⟩
  intro e he
  obtain ⟨u, v⟩ := e
  have heMem := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heMem
  have he' : G.Adj u v ∧ side u = side v := by
    simpa [uncutSubgraph] using heMem
  by_contra hnot
  have hret : (G.deleteEdges (S : Set (Sym2 V))).Adj u v := by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨he'.1, hnot⟩
  rcases hLR.mem_of_adj hret with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hvnot : v ∉ left := by
      intro hvleft
      exact (Set.disjoint_left.mp hLR.disjoint hvleft) hv
    have hEq := he'.2
    simp [side, hu, hvnot] at hEq
  · have hunot : u ∉ left := by
      intro huLeft
      exact (Set.disjoint_left.mp hLR.disjoint huLeft) hu
    have hEq := he'.2
    simp [side, hunot, hv] at hEq

/-- The maximum-cut uncut-edge count is bounded above by the size of every
edge set whose deletion makes the graph bipartite. -/
theorem maximum_cut_uncut_count_le_bipartizing_deletion_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (S : Finset (Sym2 V))
    (hBip : (G.deleteEdges (S : Set (Sym2 V))).IsBipartite) :
    (uncutSubgraph G side).edgeFinset.card ≤ S.card := by
  obtain ⟨side', hsubset⟩ :=
    exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion G S hBip
  exact (maximum_cut_minimizes_undirected_uncut_edge_count G side hMax side').trans
    (Finset.card_le_card hsubset)

/-- A maximum cut's uncut edges form a minimum-cardinality edge set whose
deletion makes a finite simple graph bipartite. -/
theorem exists_minimum_bipartizing_deletion_of_maximum_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      ∀ T : Finset (Sym2 V),
        (G.deleteEdges (T : Set (Sym2 V))).IsBipartite → S.card ≤ T.card := by
  let S := (uncutSubgraph G side).edgeFinset
  refine ⟨S, ?_, ?_⟩
  · have hS : (S : Set (Sym2 V)) = (uncutSubgraph G side).edgeSet := by
      simp [S]
    rw [hS, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · intro T hT
    exact maximum_cut_uncut_count_le_bipartizing_deletion_card
      G side hMax T hT

/-- For a maximum cut, the uncut-edge formulation of the bipartization bound
is equivalent to the existence of a bipartizing deletion with the same real
cardinality bound. This packages the identity `β(G) = min |S|` for edge sets
whose deletion makes `G` bipartite. -/
theorem maximum_cut_uncut_card_le_iff_bipartizing_deletion_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (bound : ℝ) :
    ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤ bound ↔
      ∃ S : Finset (Sym2 V),
        (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
        (S.card : ℝ) ≤ bound := by
  constructor
  · intro hbound
    let S := (uncutSubgraph G side).edgeFinset
    refine ⟨S, ?_, hbound⟩
    have hS : (S : Set (Sym2 V)) = (uncutSubgraph G side).edgeSet := by
      simp [S]
    rw [hS, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · rintro ⟨S, hBip, hbound⟩
    have hcard := maximum_cut_uncut_count_le_bipartizing_deletion_card
      G side hMax S hBip
    have hreal : ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hcard
    linarith

/-- A Γ bound on the edges left uncut by a coloring implies the target
`N²/25` bound for their number. -/
theorem uncut_edge_card_le_n_sq_div_25_of_gamma_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (N : ℕ) (distance : Sym2 V → ℕ)
    (hDistance : ∀ e ∈ (uncutSubgraph G side).edgeFinset, 4 ≤ distance e)
    (hGamma : (∑ e ∈ (uncutSubgraph G side).edgeFinset,
      ((distance e : ℝ) + 1) ^ 2) ≤ (N : ℝ) ^ 2) :
    ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤ (N : ℝ) ^ 2 / 25 := by
  exact cardinal_le_n_sq_div_25_of_gamma_bound
    (uncutSubgraph G side).edgeFinset distance N hDistance hGamma

/-- A maximum cut satisfying the Γ bound gives an explicit edge deletion set
of size at most `N²/25` whose remaining graph is bipartite. -/
theorem exists_bipartizing_deletion_of_gamma_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (N : ℕ) (distance : Sym2 V → ℕ)
    (_hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (hDistance : ∀ e ∈ (uncutSubgraph G side).edgeFinset, 4 ≤ distance e)
    (hGamma : (∑ e ∈ (uncutSubgraph G side).edgeFinset,
      ((distance e : ℝ) + 1) ^ 2) ≤ (N : ℝ) ^ 2) :
    ∃ S : Finset (Sym2 V),
      (S.card : ℝ) ≤ (N : ℝ) ^ 2 / 25 ∧
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite := by
  let S := (uncutSubgraph G side).edgeFinset
  refine ⟨S, ?_, ?_⟩
  · exact uncut_edge_card_le_n_sq_div_25_of_gamma_bound
      G side N distance hDistance hGamma
  · have hS : (S : Set (Sym2 V)) = (uncutSubgraph G side).edgeSet := by
      simp [S]
    rw [hS, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side

/-- If the actual shortest-path distances in a maximum-cut subgraph satisfy
the Γ bound, deleting the uncut edges proves the Erdős #23 bound. -/
theorem exists_bipartizing_deletion_of_cutSubgraphGamma_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (side : V → Bool) (N : ℕ)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (hGamma : (∑ e ∈ (uncutSubgraph G side).edgeFinset,
      ((cutSubgraphDistance G side e : ℝ) + 1) ^ 2) ≤ (N : ℝ) ^ 2) :
    ∃ S : Finset (Sym2 V),
      (S.card : ℝ) ≤ (N : ℝ) ^ 2 / 25 ∧
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite := by
  exact exists_bipartizing_deletion_of_gamma_bound G side N
    (cutSubgraphDistance G side) hMax
    (fun e he => maximum_cut_cutSubgraphDistance_ge_four
      G hTriangle side hMax he)
    hGamma

/-- A universal LP-Q bound for the same-side pairs at cut-subgraph distance
at least four implies Erdős #23. The uncut graph edges give a feasible
zero-one demand; extending it by zero to all eligible pairs preserves every
cut constraint and its weighted objective is exactly Γ. -/
theorem exists_bipartizing_deletion_of_lpq_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (hLPQ : ∀ x,
      lpqFeasible
        (Finset.univ.filter (fun e : Sym2 V =>
          pairSameSideAs side e &&
            decide (4 ≤ cutSubgraphDistance G side e)))
        (fun S e => pairSeparatedBy S e)
        (fun S => ((cutBoundarySubgraph G side S).edgeFinset.card : ℝ)) x →
      (∑ e ∈ Finset.univ.filter (fun e : Sym2 V =>
          pairSameSideAs side e &&
            decide (4 ≤ cutSubgraphDistance G side e)),
        ((cutSubgraphDistance G side e : ℝ) + 1) ^ 2 * x e) ≤
          (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset (Sym2 V),
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite := by
  classical
  let selected := (uncutSubgraph G side).edgeFinset
  let eligible := Finset.univ.filter (fun e : Sym2 V =>
    pairSameSideAs side e && decide (4 ≤ cutSubgraphDistance G side e))
  let separated : Finset V → Sym2 V → Bool := pairSeparatedBy
  let capacity := fun S => ((cutBoundarySubgraph G side S).edgeFinset.card : ℝ)
  let weight := fun e : Sym2 V => ((cutSubgraphDistance G side e : ℝ) + 1) ^ 2
  have hsub : selected ⊆ eligible := by
    intro e he
    simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨u, v⟩ := e
    have he' : G.Adj u v ∧ side u = side v := by
      have hm := he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hm
      simpa [uncutSubgraph] using hm
    rcases he' with ⟨_, hsame⟩
    rw [Bool.and_eq_true]
    constructor
    · simp [pairSameSideAs, Sym2.lift_mk, hsame]
    · simpa using maximum_cut_cutSubgraphDistance_ge_four
        G hTriangle side hMax he
  have hfeasible : lpqFeasible eligible separated capacity
      (fun e => if e ∈ selected then (1 : ℝ) else 0) := by
    simpa [eligible, selected, separated, capacity] using
      maximum_cut_uncut_indicator_lpq_feasible G hTriangle side hMax
  have hparts :
      (∀ e ∈ eligible, 0 ≤ (fun e => if e ∈ selected then (1 : ℝ) else 0) e ∧
        (fun e => if e ∈ selected then (1 : ℝ) else 0) e ≤ 1) ∧
      (∀ S, (∑ e ∈ eligible.filter (fun e => separated S e),
        (fun e => if e ∈ selected then (1 : ℝ) else 0) e) ≤ capacity S) := by
    simpa [lpqFeasible] using hfeasible
  have hcuts : ∀ S,
      (∑ e ∈ eligible.filter (fun e => separated S e),
        if e ∈ selected then (1 : ℝ) else 0) ≤ capacity S := hparts.2
  have hbound : ∀ x, lpqFeasible eligible separated capacity x →
      lpqObjective eligible weight x ≤ (Fintype.card V : ℝ) ^ 2 := by
    intro x hx
    have hx' : lpqFeasible
        (Finset.univ.filter (fun e : Sym2 V =>
          pairSameSideAs side e && decide (4 ≤ cutSubgraphDistance G side e)))
        (fun S e => pairSeparatedBy S e)
        (fun S => ((cutBoundarySubgraph G side S).edgeFinset.card : ℝ)) x := by
      simpa [eligible, separated, capacity] using hx
    have h := hLPQ x hx'
    simpa [lpqObjective, eligible, weight] using h
  have hGamma : (∑ e ∈ selected, weight e) ≤ (Fintype.card V : ℝ) ^ 2 :=
    lpq_universal_bound_controls_selected_weight
      eligible selected separated capacity weight ((Fintype.card V : ℝ) ^ 2)
      hsub hcuts hbound
  exact exists_bipartizing_deletion_of_cutSubgraphGamma_bound
    G hTriangle side (Fintype.card V) hMax
    (by simpa [selected, weight] using hGamma)

end Erdos23
