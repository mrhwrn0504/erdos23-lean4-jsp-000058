module

public import Erdos23.SimpleGraphCut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace Erdos23

/-- The 16-vertex 5-regular triangle-free Clebsch (folded 5-cube) graph on
`Fin 16`, where `u` and `v` are adjacent iff `u ^^^ v ∈ {1, 2, 4, 8, 15}`
(Hamming distance 1 or 4 in `GF(2)^4`). This is the central mid-density
barrier example in `erdos23-barriers-order9` (40 edges, density 5/16,
minimum bipartizing deletion 8 edges = `1/32 < 1/25`). -/
@[expose] def clebschAdj (u v : Fin 16) : Bool :=
  let x := u.val ^^^ v.val
  x == 1 || x == 2 || x == 4 || x == 8 || x == 15

@[expose] def clebschGraph : SimpleGraph (Fin 16) where
  Adj u v := clebschAdj u v = true
  symm.symm u v h := by revert u v h; decide
  loopless.irrefl u h := by revert u h; decide

instance clebschGraphDecidableRel : DecidableRel clebschGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (clebschAdj u v = true))

/-- The Clebsch graph is triangle-free. -/
theorem clebschGraph_triangleFree :
    ∀ a b c : Fin 16, clebschGraph.Adj a b → clebschGraph.Adj b c →
      clebschGraph.Adj c a → False := by
  decide

/-- Every vertex of the Clebsch graph has degree 5. -/
theorem clebschGraph_five_regular :
    ∀ u : Fin 16, (Finset.univ.filter fun v : Fin 16 => clebschGraph.Adj u v).card = 5 := by
  decide

/-- Explicit finite set of directed edges of the Clebsch graph. -/
theorem clebschGraph_directedEdges_eq :
    directedEdges clebschGraph =
      Finset.univ.filter (fun p : Fin 16 × Fin 16 => clebschAdj p.1 p.2 = true) := by
  ext p
  rw [mem_directedEdges_iff, Finset.mem_filter]
  simp [clebschGraph]

/-- The Clebsch graph has 80 directed edges (40 undirected edges). -/
theorem clebschGraph_directedEdges_card :
    (directedEdges clebschGraph).card = 80 := by
  rw [clebschGraph_directedEdges_eq]
  decide

theorem clebschGraph_edge_card :
    clebschGraph.edgeFinset.card = 40 := by
  have h := directedEdges_card clebschGraph
  rw [clebschGraph_directedEdges_card] at h
  omega

/-- Explicit parity cut of the Clebsch graph (side = parity of popcount in
`GF(2)^4`), leaving all 32 Hamming-1 edges crossing and only the 8 Hamming-4
(antipodal `x ^^^ 15`) edges uncut. -/
def clebschParityCut (u : Fin 16) : Bool :=
  (((u.val &&& 1) + ((u.val >>> 1) &&& 1) + ((u.val >>> 2) &&& 1) + ((u.val >>> 3) &&& 1)) % 2) == 0

theorem clebschGraph_parityCut_uncut_directed :
    uncutCount (directedEdges clebschGraph) clebschParityCut = 16 := by
  rw [clebschGraph_directedEdges_eq]
  decide

/-- The Clebsch graph admits a bipartizing deletion of 8 edges, achieving
`8 / 16^2 = 1/32 < 1/25` (confirming it satisfies Erdős #23 strictly while
lying in the mid-density band `2*16^2/25 = 20.48 < 40 < 51.2 = 16^2/5`). -/
theorem clebschGraph_bipartizing_deletion_eight :
    ∃ S : Finset (Sym2 (Fin 16)),
      (clebschGraph.deleteEdges (S : Set (Sym2 (Fin 16)))).IsBipartite ∧
      S.card = 8 ∧
      (S.card : ℚ) < (Fintype.card (Fin 16) : ℚ) ^ 2 / 25 := by
  classical
  refine ⟨(uncutSubgraph clebschGraph clebschParityCut).edgeFinset, ?_, ?_, ?_⟩
  · have h : (((uncutSubgraph clebschGraph clebschParityCut).edgeFinset : Finset (Sym2 (Fin 16))) :
        Set (Sym2 (Fin 16))) = (uncutSubgraph clebschGraph clebschParityCut).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite clebschGraph clebschParityCut
  · have h := directed_uncut_count_eq_two_mul_undirected clebschGraph clebschParityCut
    rw [clebschGraph_parityCut_uncut_directed] at h
    omega
  · have h := directed_uncut_count_eq_two_mul_undirected clebschGraph clebschParityCut
    rw [clebschGraph_parityCut_uncut_directed] at h
    have h8 : (uncutSubgraph clebschGraph clebschParityCut).edgeFinset.card = 8 := by omega
    rw [h8, Fintype.card_fin]
    norm_num

end Erdos23
