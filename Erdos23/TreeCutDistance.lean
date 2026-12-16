module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Sym.Sym2
public import Erdos23.GammaBridge
public import Erdos23.SimpleGraphCut

public section

namespace Erdos23

/-- In a tree, deleting a potential edge disconnects the endpoints of the
unique path exactly when that edge belongs to the path. -/
theorem tree_path_edge_cut_separates_iff
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (hG : G.IsTree)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (e : Sym2 V) :
    ¬ (G.deleteEdges {e}).Reachable u v ↔ e ∈ p.edges := by
  classical
  cases e with
  | h a b =>
    constructor
    · intro hsep
      by_contra he
      apply hsep
      apply (SimpleGraph.reachable_deleteEdges_iff_exists_walk).2
      exact ⟨p, by simpa using he⟩
    · intro he hreach
      obtain ⟨q, hqAvoid⟩ :=
        (SimpleGraph.reachable_deleteEdges_iff_exists_walk).1 hreach
      have hqPath : q.bypass.IsPath := q.bypass_isPath
      have hEq : q.bypass = p := by
        have hsub := hG.isAcyclic.subsingleton_path u v
        exact congrArg Subtype.val (hsub.elim ⟨q.bypass, hqPath⟩ ⟨p, hp⟩)
      have he' : s(a, b) ∈ q.bypass.edges := by
        simpa [hEq] using he
      exact hqAvoid (q.edges_bypass_subset_edges he')

/-- For a tree path, the set of potential edges whose deletion separates its
endpoints is its path-edge set; its cardinality is the graph distance. -/
noncomputable def treeCutSeparatingEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e : Sym2 V => ¬ (G.deleteEdges {e}).Reachable u v)

theorem tree_edge_cut_separation_count_eq_dist
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) (u v : V) :
    (treeCutSeparatingEdges G u v).card = G.dist u v := by
  classical
  obtain ⟨p, hp, hplen⟩ := hG.connected.exists_path_of_dist u v
  have hset :
      treeCutSeparatingEdges G u v = p.edges.toFinset := by
    ext e
    simp only [treeCutSeparatingEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_toFinset]
    exact tree_path_edge_cut_separates_iff G hG p hp e
  calc
    _ = p.edges.toFinset.card := congrArg Finset.card hset
    _ = p.edges.length := List.toFinset_card_of_nodup hp.edges_nodup
    _ = p.length := by simp
    _ = G.dist u v := hplen

/-- The component on the u side after deleting the tree edge {u,v}. -/
noncomputable def treeEdgeComponent
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter
    (fun w => (G.deleteEdges {s(u, v)}).Reachable u w)

/-- In a tree, an original edge crosses the component cut obtained by
deleting {u,v} exactly when it is {u,v}. -/
theorem tree_edge_component_cut_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) {u v a b : V}
    (huv : G.Adj u v) :
    (G.Adj a b ∧
      ((a ∈ treeEdgeComponent G u v) ≠
        (b ∈ treeEdgeComponent G u v))) ↔ s(a, b) = s(u, v) := by
  classical
  let S := treeEdgeComponent G u v
  have hbr : G.IsBridge s(u, v) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) huv
  have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := by
    simpa [SimpleGraph.isBridge_iff] using hbr
  have huS : u ∈ S := by simp [S, treeEdgeComponent]
  have hvS : v ∉ S := by simp [S, treeEdgeComponent, hnot]
  constructor
  · rintro ⟨hab, hcross⟩
    by_contra hne
    have hnotE : s(a, b) ∉ ({s(u, v)} : Set (Sym2 V)) := by
      simpa using hne
    have habDel : (G.deleteEdges {s(u, v)}).Adj a b := by
      apply (G.deleteEdges {s(u, v)}).mem_edgeSet.mp
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact (Set.mem_sdiff _).2
        ⟨G.mem_edgeSet.mpr hab, hnotE⟩
    have heqMem :
        (a ∈ S) = (b ∈ S) := by
      by_cases ha : a ∈ S
      · have hreachA : (G.deleteEdges {s(u, v)}).Reachable u a := by
          simpa [S, treeEdgeComponent] using ha
        have hreachB := hreachA.trans habDel.reachable
        have hb : b ∈ S := by
          simpa [S, treeEdgeComponent] using hreachB
        simp [ha, hb]
      · by_cases hb : b ∈ S
        · have hreachB : (G.deleteEdges {s(u, v)}).Reachable u b := by
            simpa [S, treeEdgeComponent] using hb
          have hreachA := hreachB.trans habDel.symm.reachable
          have ha' : a ∈ S := by
            simpa [S, treeEdgeComponent] using hreachA
          exact False.elim (ha ha')
        · simp [ha, hb]
    exact hcross heqMem
  · intro he
    rcases (Sym2.eq_iff).mp he with h | h
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨huv, ?_⟩
      change (a ∈ S) ≠ (b ∈ S)
      intro heq
      exact hvS (heq.mp huS)
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨G.symm.symm _ _ huv, ?_⟩
      change (a ∈ S) ≠ (b ∈ S)
      intro heq
      exact hvS (heq.mpr huS)



/-- Whether an unordered pair is split by a vertex set. -/
def treePairSeparatedBy {V : Type*} [DecidableEq V]
    (S : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a b => (a ∈ S) ≠ (b ∈ S), by
    intro a b
    simp [eq_comm]⟩

/-- The graph edges crossing a vertex-set cut. -/
noncomputable def graphEdgeBoundaryFinset
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => treePairSeparatedBy S e)

/-- Deleting any tree edge leaves a component cut with boundary consisting
of exactly that edge. -/
theorem tree_edge_component_boundary_eq_singleton
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) {u v : V} (huv : G.Adj u v) :
    graphEdgeBoundaryFinset G (treeEdgeComponent G u v) = {s(u, v)} := by
  classical
  ext e
  obtain ⟨a, b⟩ := e
  unfold graphEdgeBoundaryFinset
  simp only [Finset.mem_filter, Finset.mem_singleton]
  change (s(a, b) ∈ G.edgeFinset ∧
    treePairSeparatedBy (treeEdgeComponent G u v) s(a, b)) ↔
      s(a, b) = s(u, v)
  simp only [SimpleGraph.mem_edgeFinset, treePairSeparatedBy, Sym2.lift_mk]
  exact tree_edge_component_cut_iff G hG huv



/-- The component cut associated with a tree edge separates two vertices
exactly when deleting that edge disconnects them. -/
theorem tree_edge_component_separates_iff_delete_unreachable
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) {u v a b : V} :
    ((a ∈ treeEdgeComponent G u v) ≠
      (b ∈ treeEdgeComponent G u v)) ↔
        ¬ (G.deleteEdges {s(u, v)}).Reachable a b := by
  classical
  let S := treeEdgeComponent G u v
  constructor
  · intro hsep hreach
    have hsame : (a ∈ S) = (b ∈ S) := by
      apply propext
      constructor
      · intro ha
        have hUa : (G.deleteEdges {s(u, v)}).Reachable u a := by
          simpa [S, treeEdgeComponent] using ha
        have hUb := hUa.trans hreach
        simpa [S, treeEdgeComponent] using hUb
      · intro hb
        have hUb : (G.deleteEdges {s(u, v)}).Reachable u b := by
          simpa [S, treeEdgeComponent] using hb
        have hUa := hUb.trans hreach.symm
        simpa [S, treeEdgeComponent] using hUa
    exact hsep hsame
  · intro hnotReach
    by_contra hsame
    have hsame' : (a ∈ S) = (b ∈ S) := hsame
    by_cases ha : a ∈ S
    · have hb : b ∈ S := hsame'.mp ha
      have hUa : (G.deleteEdges {s(u, v)}).Reachable u a := by
        simpa [S, treeEdgeComponent] using ha
      have hUb : (G.deleteEdges {s(u, v)}).Reachable u b := by
        simpa [S, treeEdgeComponent] using hb
      exact hnotReach (hUa.symm.trans hUb)
    · have hb : b ∉ S := by
        intro hb
        exact ha (hsame'.mpr hb)
      have hUa : ¬ (G.deleteEdges {s(u, v)}).Reachable u a := by
        simpa [S, treeEdgeComponent] using ha
      have hUb : ¬ (G.deleteEdges {s(u, v)}).Reachable u b := by
        simpa [S, treeEdgeComponent] using hb
      obtain ⟨p, hp, _⟩ := hG.connected.exists_path_of_dist a b
      have hUa' : ¬ (G.deleteEdges {s(v, u)}).Reachable a u := by
        intro h
        apply hUa
        simpa [Sym2.eq_swap] using h.symm
      have hUb' : ¬ (G.deleteEdges {s(v, u)}).Reachable b u := by
        intro h
        apply hUb
        simpa [Sym2.eq_swap] using h.symm
      have havoid' :
          s(v, u) ∉ p.edges :=
        hp.isTrail.notMem_edges_of_not_reachable hUa' hUb'
      have havoid : s(u, v) ∉ p.edges := by
        simpa [Sym2.eq_swap] using havoid'
      exact hnotReach
        ((SimpleGraph.reachable_deleteEdges_iff_exists_walk).2 ⟨p, havoid⟩)



/-- Ordered endpoint pairs whose tree distance is at least four. -/
abbrev treeEligiblePairs {V : Type*} (G : SimpleGraph V) :=
  {p : V × V // 4 ≤ G.dist p.1 p.2}

/-- Whether the component cut of a potential tree edge separates an ordered
endpoint pair. -/
noncomputable def treeEdgeSeparatesPair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) (p : V × V) : Bool :=
  decide ((p.1 ∈ treeEdgeComponent G e.out.1 e.out.2) ≠
    (p.2 ∈ treeEdgeComponent G e.out.1 e.out.2))

set_option maxHeartbeats 3000000

/-- The component cuts indexed by the actual edges of a tree separate each
eligible pair exactly as many times as its tree distance. -/
theorem tree_edge_cut_family_distance_eq_dist
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (p : treeEligiblePairs G) :
    cutFinsetDistance G.edgeFinset
      (fun e q => treeEdgeSeparatesPair G e q.1) p =
        G.dist p.1.1 p.1.2 := by
  classical
  obtain ⟨path, hpath, hlen⟩ :=
    hG.connected.exists_path_of_dist p.1.1 p.1.2
  have hset :
      G.edgeFinset.filter
        (fun e => treeEdgeSeparatesPair G e p.1) =
          path.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨he, hsepBool⟩
      have hsep : (p.1.1 ∈ treeEdgeComponent G e.out.1 e.out.2) ≠
          (p.1.2 ∈ treeEdgeComponent G e.out.1 e.out.2) :=
        of_decide_eq_true hsepBool
      have hnotReach :=
        (tree_edge_component_separates_iff_delete_unreachable
          G hG).mp hsep
      have hnotReach' :
          ¬ (G.deleteEdges {e}).Reachable p.1.1 p.1.2 := by
        simpa [e.out_eq] using hnotReach
      exact (tree_path_edge_cut_separates_iff
        G hG path hpath e).mp hnotReach'
    · intro hePath
      have hnotReach :
          ¬ (G.deleteEdges {e}).Reachable p.1.1 p.1.2 :=
        (tree_path_edge_cut_separates_iff
          G hG path hpath e).mpr hePath
      have hnotReach' :
          ¬ (G.deleteEdges {s(e.out.1, e.out.2)}).Reachable p.1.1 p.1.2 := by
        simpa [e.out_eq] using hnotReach
      have hsep :=
        (tree_edge_component_separates_iff_delete_unreachable
          G hG).mpr hnotReach'
      have heGraph : e ∈ G.edgeSet := path.edges_subset_edgeSet hePath
      have heFin : e ∈ G.edgeFinset := by
        simpa [SimpleGraph.mem_edgeFinset] using heGraph
      exact ⟨heFin, decide_eq_true hsep⟩
  calc
    cutFinsetDistance G.edgeFinset
        (fun e q => treeEdgeSeparatesPair G e q.1) p =
        (G.edgeFinset.filter
          (fun e => treeEdgeSeparatesPair G e p.1)).card := rfl
    _ = path.edges.toFinset.card := congrArg Finset.card hset
    _ = path.edges.length := List.toFinset_card_of_nodup hpath.edges_nodup
    _ = path.length := by simp
    _ = G.dist p.1.1 p.1.2 := hlen

/-- LP-Q's unit-capacity component-cut constraints imply the Γ bound when
the supply graph is a finite tree with at least two vertices. Every tree edge
contributes one unit-capacity cut, and there are |V|-1 such cuts. -/
theorem tree_component_cut_lpq_gamma_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hN : 2 ≤ Fintype.card V)
    (x : treeEligiblePairs G → ℝ)
    (hx : ∀ p, 0 ≤ x p)
    (hcut : ∀ e ∈ G.edgeFinset,
      (∑ p, (if treeEdgeSeparatesPair G e p.1 then x p else 0)) ≤ 1) :
    (∑ p : treeEligiblePairs G,
      ((G.dist p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x p) ≤
        (Fintype.card V : ℝ) ^ 2 := by
  classical
  let d : treeEligiblePairs G → ℕ := fun p => G.dist p.1.1 p.1.2
  have hEdges : G.edgeFinset.card ≤ Fintype.card V - 1 := by
    have h := hG.card_edgeFinset
    omega
  have hdpos : ∀ p, 1 ≤ d p := by
    intro p
    dsimp [d]
    exact le_trans (by norm_num) p.2
  have hdupper : ∀ p, d p ≤ Fintype.card V - 1 := by
    intro p
    dsimp [d]
    obtain ⟨path, hpath, hlen⟩ :=
      hG.connected.exists_path_of_dist p.1.1 p.1.2
    have hlenle := hpath.isTrail.length_le_card_edgeFinset
    omega
  have hdist : ∀ p, d p =
      cutFinsetDistance G.edgeFinset
        (fun e q => treeEdgeSeparatesPair G e q.1) p := by
    intro p
    exact (tree_edge_cut_family_distance_eq_dist G hG p).symm
  exact gamma_bound_of_unit_cut_finset
    G.edgeFinset
    (fun e q => treeEdgeSeparatesPair G e q.1)
    x d (Fintype.card V) hN hx hdpos hdupper hdist hEdges hcut
/-- The full vertex-set cut constraints imply the Γ bound for the
tree-distance LP-Q model. The proof extracts the unit-capacity component
cut of each tree edge, then applies the finite cut-family moment bound. -/
theorem tree_all_cut_lpq_gamma_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hN : 2 ≤ Fintype.card V)
    (x : treeEligiblePairs G → ℝ)
    (hx : ∀ p, 0 ≤ x p)
    (hcut : ∀ S : Finset V,
      (∑ p : treeEligiblePairs G,
        (if decide ((p.1.1 ∈ S) ≠ (p.1.2 ∈ S)) then x p else 0)) ≤
          (graphEdgeBoundaryFinset G S).card) :
    (∑ p : treeEligiblePairs G,
      ((G.dist p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x p) ≤
        (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hcomponent : ∀ e ∈ G.edgeFinset,
      (∑ p : treeEligiblePairs G,
        (if treeEdgeSeparatesPair G e p.1 then x p else 0)) ≤ 1 := by
    intro e he
    let S := treeEdgeComponent G e.out.1 e.out.2
    have heGraph : e ∈ G.edgeSet := by
      simpa [SimpleGraph.mem_edgeFinset] using he
    have hmem : s(e.out.1, e.out.2) ∈ G.edgeSet := by
      simpa [e.out_eq] using heGraph
    have heAdj : G.Adj e.out.1 e.out.2 := G.mem_edgeSet.mp hmem
    have hboundary := tree_edge_component_boundary_eq_singleton G hG heAdj
    have hsum :
        (∑ p : treeEligiblePairs G,
          (if treeEdgeSeparatesPair G e p.1 then x p else 0)) =
        (∑ p : treeEligiblePairs G,
          (if decide ((p.1.1 ∈ S) ≠ (p.1.2 ∈ S)) then x p else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [S, treeEdgeSeparatesPair]
    calc
      _ = _ := hsum
      _ ≤ (graphEdgeBoundaryFinset G S).card := hcut S
      _ = 1 := by rw [hboundary]; simp
  exact tree_component_cut_lpq_gamma_bound G hG hN x hx hcomponent

end Erdos23
