import Erdos23.Loc6RootOrbitAction
import Erdos23.Loc6Scalar

namespace Erdos23

/-- Labeled matrices obtained by permuting the 38 stored representatives. -/
abbrev Loc6Listed := {A : Loc6AdjMatrix // ∃ r : Loc6RootId,
  A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r)}

abbrev loc6ValidMasks : Finset Nat :=
  (Finset.range 32768).filter (fun m => loc6MaskTriangleFree m = true)

theorem loc6_mask_bound (A : Loc6AdjMatrix) : loc6MaskFromAdj A < 32768 := by
  rw [loc6_mask_from_adj_edge_index_sum]
  have hsub : (loc6AdjEdgePairs A).image (fun e => loc6EdgeIndex e.1 e.2) ⊆
      Finset.range 15 := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (loc6_edge_index_lt_15 e.1 e.2
      (Fin.ne_of_val_ne (ne_of_lt (Finset.mem_filter.mp he).2.1)))
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub)
    (by decide : (∑ k ∈ Finset.range 15, (2 : Nat) ^ k) < 32768)

theorem loc6_listed_decodes (A : Loc6Listed) :
    loc6MaskAdj (loc6MaskFromAdj A.val) = A.val := by
  obtain ⟨A, r, hr⟩ := A
  obtain ⟨p, rfl⟩ := MulAction.mem_orbit_iff.mp hr
  funext i j
  apply loc6_mask_from_adj_roundtrip
  · exact fun a b => loc6_root_adj_symmetric r (p.symm a) (p.symm b)
  · exact fun a => Bool.eq_false_iff.mpr (loc6_root_adj_irreflexive r (p.symm a))

theorem loc6_listed_is_valid (A : Loc6Listed) :
    loc6MaskFromAdj A.val ∈ loc6ValidMasks := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (loc6_mask_bound _), ?_⟩
  unfold loc6MaskTriangleFree
  apply decide_eq_true
  rw [loc6_listed_decodes A]
  obtain ⟨A, r, hr⟩ := A
  obtain ⟨p, rfl⟩ := MulAction.mem_orbit_iff.mp hr
  rintro i j k ⟨hij, hjk, hki⟩
  apply loc6_root_graph_triangle_free r {p.symm i, p.symm j, p.symm k}
  exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,
    (show (loc6RootGraph r).Adj (p.symm k) (p.symm i) from hki).symm, hjk⟩

def loc6EncodeListed (A : Loc6Listed) : ↥loc6ValidMasks :=
  ⟨loc6MaskFromAdj A.val, loc6_listed_is_valid A⟩

/-- Injectivity comes from decoding. Only then is equality of counts used. -/
theorem loc6_encode_listed_bijective : Function.Bijective loc6EncodeListed := by
  classical
  letI : Fintype Loc6Listed := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro A B h
    apply Subtype.ext
    have he : loc6MaskFromAdj A.val = loc6MaskFromAdj B.val := congrArg Subtype.val h
    exact (loc6_listed_decodes A).symm.trans
      ((congrArg loc6MaskAdj he).trans (loc6_listed_decodes B))
  · rw [Fintype.card_coe, show loc6ValidMasks.card = 5789 from loc6_trianglefree_mask_count_all]
    simpa only [← Nat.card_eq_fintype_card] using loc6_root_matrix_orbit_union_card

theorem loc6_trianglefree_mask_covered (m : Nat) (hm : m < 32768)
    (ht : loc6MaskTriangleFree m = true) :
    ∃! r : Loc6RootId, loc6MaskAdj m ∈ MulAction.orbit (Equiv.Perm Loc6Vertex)
      (loc6RootAdj r) := by
  obtain ⟨A, hA⟩ := loc6_encode_listed_bijective.2
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ht⟩⟩
  have he : loc6MaskFromAdj A.val = m := congrArg Subtype.val hA
  rw [← he, loc6_listed_decodes A]
  obtain ⟨r, hr⟩ := A.property
  refine ⟨r, hr, ?_⟩
  intro s hs
  by_contra hne
  exact Set.disjoint_left.mp (loc6_root_matrix_orbits_pairwise_disjoint s r hne) hs hr

/-- Completeness and uniqueness as graphs, with no encoding hypothesis. -/
theorem loc6_root_classification (G : SimpleGraph Loc6Vertex) (ht : G.CliqueFree 3) :
    ∃! r : Loc6RootId, Nonempty (G ≃g loc6RootGraph r) := by
  classical
  let A : Loc6AdjMatrix := fun i j => decide (G.Adj i j)
  have hsym : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A, G.adj_comm i j]
  have hdiag : ∀ i, A i i = false := by simp [A]
  have hdec : loc6MaskAdj (loc6MaskFromAdj A) = A :=
    funext fun i => funext fun j => loc6_mask_from_adj_roundtrip A hsym hdiag i j
  have htf : loc6MaskTriangleFree (loc6MaskFromAdj A) = true := by
    unfold loc6MaskTriangleFree
    apply decide_eq_true
    rw [hdec]
    simp only [A, decide_eq_true_eq]
    rintro i j k ⟨hij, hjk, hki⟩
    exact ht {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij, hki.symm, hjk⟩)
  obtain ⟨r, hr, _⟩ := loc6_trianglefree_mask_covered _ (loc6_mask_bound A) htf
  rw [hdec] at hr
  obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp hr
  have f : Nonempty (G ≃g loc6RootGraph r) := by
    refine ⟨{ toEquiv := p.symm, map_rel_iff' := ?_ }⟩
    intro i j
    change (p • loc6RootAdj r) i j = true ↔ G.Adj i j
    rw [hp]
    exact decide_eq_true_iff
  refine ⟨r, f, ?_⟩
  rintro s ⟨g⟩
  by_contra hne
  exact loc6_root_graphs_pairwise_nonisomorphic s r hne ⟨g.symm.trans f.some⟩

/-- Same vertex order as the increasing six-tuples in the scalar replayer. -/
noncomputable def loc6SampledGraph (G : SimpleGraph (Fin 10)) (s : Loc6SixSet) :=
  G.comap (s.val.orderEmbOfFin s.property)

theorem loc6_sampled_classification (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (s : Loc6SixSet) :
    ∃! r : Loc6RootId, Nonempty (loc6SampledGraph G s ≃g loc6RootGraph r) := by
  apply loc6_root_classification
  exact ht.comap ⟨(SimpleGraph.Embedding.comap
    (s.val.orderEmbOfFin s.property).toEmbedding G).toCopy⟩

noncomputable def loc6SampledId (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (s : Loc6SixSet) := Classical.choose (loc6_sampled_classification G ht s).exists

theorem loc6_sampled_id_iff (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (s : Loc6SixSet) (r : Loc6RootId) :
    loc6SampledId G ht s = r ↔ Nonempty (loc6SampledGraph G s ≃g loc6RootGraph r) := by
  have hx : Nonempty (loc6SampledGraph G s ≃g loc6RootGraph (loc6SampledId G ht s)) :=
    Classical.choose_spec (loc6_sampled_classification G ht s).exists
  exact ⟨fun e => e ▸ hx, fun hr => (loc6_sampled_classification G ht s).unique hx hr⟩

/-- The three matchings keep the same induced root. -/
abbrev Loc6Group (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3) (r : Loc6RootId) :=
  {o : Loc6PairOutcome // loc6SampledId G ht o.1 = r}

theorem loc6_groups_sum (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (f : Loc6PairOutcome → ℚ) :
    (∑ r : Loc6RootId, ∑ o : Loc6Group G ht r, f o.val) = ∑ o, f o :=
  Fintype.sum_fiberwise (fun o : Loc6PairOutcome => loc6SampledId G ht o.1) f

theorem loc6_groups_count (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3) :
    (∑ r : Loc6RootId, loc6PairCountC (A := Loc6Group G ht r)) = 630 :=
  (loc6_groups_sum G ht (fun _ => 1)).trans loc6_pair_count_C_eq_630

/-- The denominator is the number of all outcomes even for an empty group. -/
theorem loc6_group_scalar_rows (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (r : Loc6RootId) (lo hi : ℚ) :
    let x := fun o : Loc6Group G ht r => loc6GraphPairX G o.val
    let y := fun o : Loc6Group G ht r => loc6GraphPairY G o.val
    let C := loc6PairCountC (A := Loc6Group G ht r)
    let E := loc6PairCountE x y
    let P := loc6PairCountP x y
    (P - lo * E + lo ^ 2 * C) / 630 = (∑ o, (x o - lo) * (y o - lo)) / 630 ∧
    (P - hi * E + hi ^ 2 * C) / 630 = (∑ o, (x o - hi) * (y o - hi)) / 630 ∧
    (((hi + lo) / 2) * E - P - lo * hi * C) / 630 =
      (∑ o, ((x o - lo) * (hi - y o) + (y o - lo) * (hi - x o)) / 2) / 630 := by
  intro x y C E P
  exact ⟨loc6_ll_pair_average_identity x y lo 630, loc6_hh_pair_average_identity x y hi 630,
    loc6_lh_pair_average_identity x y lo hi 630⟩

end Erdos23
