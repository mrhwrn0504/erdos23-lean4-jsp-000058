module

public import Erdos23.MidDensityCuts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Count of closed 4-walks (homomorphic `C_4`s) `(u, v, y, x)` with
`u ~ v ~ y ~ x ~ u`. -/
@[expose] def homC4Count {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  ∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V,
    if G.Adj u v ∧ G.Adj v y ∧ G.Adj y x ∧ G.Adj x u then (1 : ℚ) else 0

/-- For any edge `u ~ v` in a triangle-free graph, the directed cross-edge count
between `N(u)` and `N(v)` equals twice the number of closed 4-walks extending
the directed edge `(u, v)`. -/
theorem directedCrossCount_neighbors_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (u v : V) :
    directedCrossCount G (neighborFinset G u) (neighborFinset G v) =
      2 * ∑ x : V, ∑ y : V,
        if G.Adj v y ∧ G.Adj y x ∧ G.Adj x u then (1 : ℚ) else 0 := by
  classical
  have hpt : ∀ x y : V,
      (if G.Adj x y ∧ ((x ∈ neighborFinset G u ∧ y ∈ neighborFinset G v) ∨
          (x ∈ neighborFinset G v ∧ y ∈ neighborFinset G u)) then (1 : ℚ) else 0) =
      (if G.Adj v y ∧ G.Adj y x ∧ G.Adj x u then (1 : ℚ) else 0) +
      (if G.Adj v x ∧ G.Adj x y ∧ G.Adj y u then (1 : ℚ) else 0) := by
    intro x y
    by_cases h1 : G.Adj v y ∧ G.Adj y x ∧ G.Adj x u
    · have h2 : ¬ (G.Adj v x ∧ G.Adj x y ∧ G.Adj y u) := by
        rintro ⟨_, hxy, hyu⟩
        exact hTriangle u x y (G.symm.symm _ _ h1.2.2) hxy hyu
      have hxy : G.Adj x y := G.symm.symm _ _ h1.2.1
      have hux : x ∈ neighborFinset G u := by
        simp [neighborFinset, G.symm.symm _ _ h1.2.2]
      have hvy : y ∈ neighborFinset G v := by
        simp [neighborFinset, h1.1]
      rw [ite_eq_left ⟨hxy, Or.inl ⟨hux, hvy⟩⟩, ite_eq_left h1, ite_eq_right h2]
      ring
    · by_cases h2 : G.Adj v x ∧ G.Adj x y ∧ G.Adj y u
      · have hxv : x ∈ neighborFinset G v := by simp [neighborFinset, h2.1]
        have hyu : y ∈ neighborFinset G u := by simp [neighborFinset, G.symm.symm _ _ h2.2.2]
        rw [ite_eq_left ⟨h2.2.1, Or.inr ⟨hxv, hyu⟩⟩, ite_eq_right h1, ite_eq_left h2]
        ring
      · have hnot : ¬ (G.Adj x y ∧ ((x ∈ neighborFinset G u ∧ y ∈ neighborFinset G v) ∨
            (x ∈ neighborFinset G v ∧ y ∈ neighborFinset G u))) := by
          rintro ⟨hxy, ⟨hux, hvy⟩ | ⟨hvx, huy⟩⟩
          · exact h1 ⟨(Finset.mem_filter.mp hvy).2, G.symm.symm _ _ hxy,
              G.symm.symm _ _ (Finset.mem_filter.mp hux).2⟩
          · exact h2 ⟨(Finset.mem_filter.mp hvx).2, hxy,
              G.symm.symm _ _ (Finset.mem_filter.mp huy).2⟩
        simp [h1, h2, hnot]
  unfold directedCrossCount
  have hsum :
      (∑ x : V, ∑ y : V,
        if G.Adj x y ∧ ((x ∈ neighborFinset G u ∧ y ∈ neighborFinset G v) ∨
          (x ∈ neighborFinset G v ∧ y ∈ neighborFinset G u)) then (1 : ℚ) else 0) =
      (∑ x : V, ∑ y : V, if G.Adj v y ∧ G.Adj y x ∧ G.Adj x u then (1 : ℚ) else 0) +
      (∑ x : V, ∑ y : V, if G.Adj v x ∧ G.Adj x y ∧ G.Adj y u then (1 : ℚ) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    exact hpt x y
  rw [hsum]
  have hswap :
      (∑ x : V, ∑ y : V, if G.Adj v x ∧ G.Adj x y ∧ G.Adj y u then (1 : ℚ) else 0) =
      (∑ x : V, ∑ y : V, if G.Adj v y ∧ G.Adj y x ∧ G.Adj x u then (1 : ℚ) else 0) := by
    rw [Finset.sum_comm]
  rw [hswap]
  ring

/-- Summing `directedCrossCount G (N(u)) (N(v))` over all directed edges `(u, v)`
in a triangle-free graph equals `2 * homC4Count G`. -/
theorem sum_directedCrossCount_over_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    (∑ p ∈ directedEdges G,
        directedCrossCount G (neighborFinset G p.1) (neighborFinset G p.2)) =
      2 * homC4Count G := by
  classical
  have h1 :
      (∑ p ∈ directedEdges G,
          directedCrossCount G (neighborFinset G p.1) (neighborFinset G p.2)) =
        ∑ u : V, ∑ v : V,
          if G.Adj u v then directedCrossCount G (neighborFinset G u) (neighborFinset G v) else 0 := by
    have he : directedEdges G = Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := by
      ext p; simp [mem_directedEdges_iff]
    rw [he, Finset.sum_filter, Fintype.sum_prod_type]
  rw [h1]
  unfold homC4Count
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  rw [directedCrossCount_neighbors_eq_two_mul G hTriangle u v]
  by_cases huv : G.Adj u v
  · simp [huv]
  · simp [huv]

/-- Averaging the edge-neighborhood seeded cut over all edges yields a cut
controlled directly by the homomorphic 4-cycle count:
`4 * e(G) * uncut ≤ 2 * e(G)^2 - homC4Count G`. -/
theorem exists_cut_le_edge_sub_homC4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∃ side : V → Bool,
      4 * (G.edgeFinset.card : ℚ) * ((uncutSubgraph G side).edgeFinset.card : ℚ) ≤
        2 * (G.edgeFinset.card : ℚ) ^ 2 - homC4Count G := by
  classical
  by_cases he : G.edgeFinset.card = 0
  · have hnoAdj : ∀ u v : V, ¬ G.Adj u v := by
      intro u v huv
      have hmem : s(u, v) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using huv
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
    have hC4 : homC4Count G = 0 := by
      unfold homC4Count
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      simp [hnoAdj u v]
    refine ⟨fun _ => false, ?_⟩
    simp [he, hC4]
  · have hePos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero he
    have hdirPos : (directedEdges G).Nonempty := by
      rw [← Finset.card_pos, directedEdges_card]
      omega
    have hsum := sum_directedCrossCount_over_edges G hTriangle
    have hex : ∃ p ∈ directedEdges G,
        homC4Count G ≤ (G.edgeFinset.card : ℚ) *
          directedCrossCount G (neighborFinset G p.1) (neighborFinset G p.2) := by
      by_contra! h
      have hlt : ∀ p ∈ directedEdges G,
          (G.edgeFinset.card : ℚ) *
              directedCrossCount G (neighborFinset G p.1) (neighborFinset G p.2) <
            homC4Count G := fun p hp => h p hp
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hdirPos hlt
      rw [← Finset.mul_sum, hsum] at hsum_lt
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      have hcard : ((directedEdges G).card : ℚ) = 2 * (G.edgeFinset.card : ℚ) := by
        exact_mod_cast directedEdges_card G
      rw [hcard] at hsum_lt
      linarith
    obtain ⟨p, hp, hcross⟩ := hex
    have hpAdj : G.Adj p.1 p.2 := (mem_directedEdges_iff G p).mp hp
    have hDisj : Disjoint (neighborFinset G p.1) (neighborFinset G p.2) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hTriangle p.1 p.2 w hpAdj (Finset.mem_filter.mp hw2).2
        (G.symm.symm _ _ (Finset.mem_filter.mp hw1).2)
    have hA : ∀ x ∈ neighborFinset G p.1, ∀ y ∈ neighborFinset G p.1, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact hTriangle p.1 x y (Finset.mem_filter.mp hx).2 hxy
        (G.symm.symm _ _ (Finset.mem_filter.mp hy).2)
    have hB : ∀ x ∈ neighborFinset G p.2, ∀ y ∈ neighborFinset G p.2, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact hTriangle p.2 x y (Finset.mem_filter.mp hx).2 hxy
        (G.symm.symm _ _ (Finset.mem_filter.mp hy).2)
    obtain ⟨side, hside⟩ :=
      exists_seeded_disjoint_indep_cut G (neighborFinset G p.1) (neighborFinset G p.2) hDisj hA hB
    refine ⟨side, ?_⟩
    have heNonneg : (0 : ℚ) ≤ (G.edgeFinset.card : ℚ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hside heNonneg
    nlinarith

/-- Direct `C_4`-to-Erdős #23 bridge: if a triangle-free graph satisfies
`2 * e(G)^2 - homC4Count G ≤ 4 * e(G) * |V|^2 / 25`, then it admits a
bipartizing deletion of size at most `|V|^2 / 25`. -/
theorem exists_bipartizing_deletion_of_homC4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hbound : 2 * (G.edgeFinset.card : ℚ) ^ 2 - homC4Count G ≤
      4 * (G.edgeFinset.card : ℚ) * ((Fintype.card V : ℚ) ^ 2 / 25)) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  classical
  by_cases he : G.edgeFinset.card = 0
  · refine ⟨∅, ?_, by simp; positivity⟩
    apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    refine ⟨Set.univ, ∅, Set.disjoint_empty _, ?_⟩
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    have hmem : s(u, v) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using huv.1
    have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    omega
  · obtain ⟨side, hside⟩ := exists_cut_le_edge_sub_homC4 G hTriangle
    refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
    · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
          (uncutSubgraph G side).edgeSet := by simp
      rw [h, delete_uncutSubgraph_eq_cutSubgraph]
      exact cutSubgraph_isBipartite G side
    · have hePos : (0 : ℚ) < 4 * (G.edgeFinset.card : ℚ) := by
        have : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero he
        have hq : (0 : ℚ) < (G.edgeFinset.card : ℚ) := by exact_mod_cast this
        linarith
      exact le_of_mul_le_mul_left (hside.trans hbound) hePos

end Erdos23
