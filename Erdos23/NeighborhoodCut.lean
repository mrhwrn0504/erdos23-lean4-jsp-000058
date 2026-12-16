module
public import Erdos23.WeightedHalfCut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public section
namespace Erdos23

/-- Neighborhood cut determined by placing the neighborhood of `v` on one side
and the remaining vertices on the other. -/
def neighborCut {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : V → Bool :=
  fun u => decide (G.Adj v u)

/-- Rational vertex degree computed directly from adjacency indicators. -/
@[expose] def ratDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : ℚ :=
  ∑ y : V, if G.Adj x y then 1 else 0

/-- The sum of rational vertex degrees equals twice the number of edges. -/
theorem sum_ratDegree_eq_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : V, ratDegree G x) = 2 * (G.edgeFinset.card : ℚ) := by
  classical
  have hcard : ((directedEdges G).card : ℚ) = 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast directedEdges_card G
  have he : directedEdges G = Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := by
    ext p
    simp [mem_directedEdges_iff]
  rw [he, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type] at hcard
  simpa only [ratDegree, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcard

/-- Exact directed uncut-edge identity for the neighborhood cut of `v` in a
triangle-free graph: every edge incident to `N(v)` crosses the cut, and no edge
lies inside `N(v)`. -/
theorem neighborCut_directedMonoMass_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (v : V) :
    directedMonoMass G (fun _ => 1) (neighborCut G v) +
        2 * (∑ x : V, if G.Adj v x then ratDegree G x else 0) =
      2 * (G.edgeFinset.card : ℚ) := by
  classical
  have hpt : ∀ x y : V,
      (if G.Adj x y ∧ neighborCut G v x = neighborCut G v y then (1 : ℚ) * 1 else 0) +
        (if G.Adj x y ∧ G.Adj v x then (1 : ℚ) else 0) +
        (if G.Adj x y ∧ G.Adj v y then (1 : ℚ) else 0) =
      (if G.Adj x y then (1 : ℚ) else 0) := by
    intro x y
    by_cases hxy : G.Adj x y
    · by_cases hvx : G.Adj v x
      · have hvy : ¬ G.Adj v y := fun hvy => hTriangle v x y hvx hxy (G.symm.symm _ _ hvy)
        simp [neighborCut, hxy, hvx, hvy]
      · by_cases hvy : G.Adj v y
        · simp [neighborCut, hxy, hvx, hvy]
        · simp [neighborCut, hxy, hvx, hvy]
    · simp [hxy]
  have hsum :
      directedMonoMass G (fun _ => 1) (neighborCut G v) +
        (∑ x : V, ∑ y : V, if G.Adj x y ∧ G.Adj v x then (1 : ℚ) else 0) +
        (∑ x : V, ∑ y : V, if G.Adj x y ∧ G.Adj v y then (1 : ℚ) else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0 := by
    unfold directedMonoMass
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact hpt x y
  have h1 :
      (∑ x : V, ∑ y : V, if G.Adj x y ∧ G.Adj v x then (1 : ℚ) else 0) =
        ∑ x : V, if G.Adj v x then ratDegree G x else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hvx : G.Adj v x
    · simp [ratDegree, hvx]
    · simp [hvx]
  have h2 :
      (∑ x : V, ∑ y : V, if G.Adj x y ∧ G.Adj v y then (1 : ℚ) else 0) =
        ∑ x : V, if G.Adj v x then ratDegree G x else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hvy : G.Adj v y
    · simp only [hvy, and_true, ite_true, ratDegree]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxy : G.Adj x y
      · have hyx : G.Adj y x := G.symm.symm _ _ hxy
        simp [hxy, hyx]
      · have hyx : ¬ G.Adj y x := fun hyx => hxy (G.symm.symm _ _ hyx)
        simp [hxy, hyx]
    · simp [hvy]
  have htot :
      (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0) =
        2 * (G.edgeFinset.card : ℚ) := by
    simpa [ratDegree] using sum_ratDegree_eq_two_mul_edges G
  rw [h1, h2, htot] at hsum
  linarith

/-- Elementary Cauchy–Schwarz inequality for finite rational sums. -/
theorem sq_sum_le_card_mul_sum_sq_rat {V : Type*} [Fintype V] (f : V → ℚ) :
    (∑ x : V, f x) ^ 2 ≤ (Fintype.card V : ℚ) * ∑ x : V, (f x) ^ 2 := by
  have hnonneg : (0 : ℚ) ≤ ∑ x : V, ∑ y : V, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexpand :
      (∑ x : V, ∑ y : V, (f x - f y) ^ 2) =
        2 * (Fintype.card V : ℚ) * (∑ x : V, (f x) ^ 2) - 2 * (∑ x : V, f x) ^ 2 := by
    have hstep :
        (∑ x : V, ∑ y : V, (f x - f y) ^ 2) =
          (∑ x : V, ∑ _y : V, (f x) ^ 2) -
            2 * (∑ x : V, ∑ y : V, f x * f y) +
            (∑ _x : V, ∑ y : V, (f y) ^ 2) := by
      have hsub : ∀ x y : V, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 := by
        intro x y; ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hstep]
    have h1 : (∑ x : V, ∑ _y : V, (f x) ^ 2) = (Fintype.card V : ℚ) * ∑ x : V, (f x) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (∑ _x : V, ∑ y : V, (f y) ^ 2) = (Fintype.card V : ℚ) * ∑ y : V, (f y) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (∑ x : V, ∑ y : V, f x * f y) = (∑ x : V, f x) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [h1, h2, h3]
    ring
  linarith

/-- Averaging the neighborhood cut over all vertices yields a cut whose uncut
edge count satisfies `|V|^2 * uncut ≤ |V|^2 * e(G) - 4 * e(G)^2` (the
Erdős–Faudree–Pach–Spencer neighborhood-cut bound). -/
theorem exists_neighborCut_uncut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∃ side : V → Bool,
      (Fintype.card V : ℚ) ^ 2 * ((uncutSubgraph G side).edgeFinset.card : ℚ) ≤
        (Fintype.card V : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) -
          4 * (G.edgeFinset.card : ℚ) ^ 2 := by
  classical
  by_cases hV : Nonempty V
  · have huncut : ∀ v : V,
        ((uncutSubgraph G (neighborCut G v)).edgeFinset.card : ℚ) +
          (∑ x : V, if G.Adj v x then ratDegree G x else 0) =
          (G.edgeFinset.card : ℚ) := by
      intro v
      have h := neighborCut_directedMonoMass_add G hTriangle v
      rw [directedMonoMass_unit_eq] at h
      linarith
    have hsum_deg :
        (∑ v : V, ∑ x : V, if G.Adj v x then ratDegree G x else 0) =
          ∑ x : V, (ratDegree G x) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have hsymm :
          (∑ v : V, if G.Adj v x then ratDegree G x else 0) =
            (∑ v : V, if G.Adj x v then (1 : ℚ) else 0) * ratDegree G x := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hxv : G.Adj x v
        · have hvx : G.Adj v x := G.symm.symm _ _ hxv
          simp [hxv, hvx]
        · have hvx : ¬ G.Adj v x := fun hvx => hxv (G.symm.symm _ _ hvx)
          simp [hxv, hvx]
      rw [hsymm]
      change ratDegree G x * ratDegree G x = (ratDegree G x) ^ 2
      ring
    have hsum_uncut :
        (∑ v : V, ((uncutSubgraph G (neighborCut G v)).edgeFinset.card : ℚ)) +
          (∑ x : V, (ratDegree G x) ^ 2) =
          (Fintype.card V : ℚ) * (G.edgeFinset.card : ℚ) := by
      have h := Finset.sum_congr rfl (fun v (_ : v ∈ (Finset.univ : Finset V)) => huncut v)
      rw [Finset.sum_add_distrib, hsum_deg] at h
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      exact h
    have hcs := sq_sum_le_card_mul_sum_sq_rat (ratDegree G)
    rw [sum_ratDegree_eq_two_mul_edges] at hcs
    have hcard_nonneg : (0 : ℚ) ≤ (Fintype.card V : ℚ) := Nat.cast_nonneg _
    have hbound :
        (Fintype.card V : ℚ) *
            (∑ v : V, ((uncutSubgraph G (neighborCut G v)).edgeFinset.card : ℚ)) ≤
          (Fintype.card V : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) -
            4 * (G.edgeFinset.card : ℚ) ^ 2 := by
      nlinarith [hsum_uncut, hcs]
    by_contra! h
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    have hlt : ∀ v ∈ (Finset.univ : Finset V),
        (Fintype.card V : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) -
            4 * (G.edgeFinset.card : ℚ) ^ 2 <
          (Fintype.card V : ℚ) ^ 2 *
            ((uncutSubgraph G (neighborCut G v)).edgeFinset.card : ℚ) := by
      intro v _
      exact h (neighborCut G v)
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum_lt
    have hVpos : (0 : ℚ) < (Fintype.card V : ℚ) := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV
      exact_mod_cast this
    have hscaled :
        (Fintype.card V : ℚ) *
            ((Fintype.card V : ℚ) *
              (∑ v : V, ((uncutSubgraph G (neighborCut G v)).edgeFinset.card : ℚ))) ≤
          (Fintype.card V : ℚ) *
            ((Fintype.card V : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) -
              4 * (G.edgeFinset.card : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt hVpos)
    nlinarith [hsum_lt, hscaled]
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    refine ⟨fun _ => false, ?_⟩
    have hedge : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero]
      ext e
      obtain ⟨u, _⟩ := e
      exact False.elim (hEmpty.false u)
    simp [hedge]

/-- Mantel's theorem as an immediate corollary of the neighborhood-cut bound:
every triangle-free finite graph has at most `|V|^2 / 4` edges. -/
theorem mantel_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    4 * (G.edgeFinset.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 := by
  obtain ⟨side, hside⟩ := exists_neighborCut_uncut_bound G hTriangle
  have hnonneg : (0 : ℚ) ≤
      (Fintype.card V : ℚ) ^ 2 * ((uncutSubgraph G side).edgeFinset.card : ℚ) := by
    positivity
  have hquad : 4 * (G.edgeFinset.card : ℚ) ^ 2 ≤
      (Fintype.card V : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) := by
    linarith
  by_cases he : G.edgeFinset.card = 0
  · rw [he]
    simp
  · have hepos : (0 : ℚ) < (G.edgeFinset.card : ℚ) := by
      have : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero he
      exact_mod_cast this
    nlinarith

/-- High-density case of Erdős #23: every triangle-free graph with at least
`|V|^2 / 5` edges can be made bipartite by deleting at most `|V|^2 / 25` edges. -/
theorem exists_bipartizing_deletion_of_dense {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (he : (Fintype.card V : ℚ) ^ 2 / 5 ≤ (G.edgeFinset.card : ℚ)) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  classical
  obtain ⟨side, hside⟩ := exists_neighborCut_uncut_bound G hTriangle
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · by_cases hV : Fintype.card V = 0
    · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
      have huncut : (uncutSubgraph G side).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero]
        ext e
        obtain ⟨u, _⟩ := e
        exact False.elim (hEmpty.false u)
      simp [huncut]
    · have hVpos : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by
        have : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
        have hq : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast this
        positivity
      have hfactor :
          (Fintype.card V : ℚ) ^ 2 * ((Fintype.card V : ℚ) ^ 2 / 25) -
            ((Fintype.card V : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) -
              4 * (G.edgeFinset.card : ℚ) ^ 2) =
            (5 * (G.edgeFinset.card : ℚ) - (Fintype.card V : ℚ) ^ 2) *
              (20 * (G.edgeFinset.card : ℚ) - (Fintype.card V : ℚ) ^ 2) / 25 := by
        ring
      have h1 : (0 : ℚ) ≤ 5 * (G.edgeFinset.card : ℚ) - (Fintype.card V : ℚ) ^ 2 := by
        linarith
      have h2 : (0 : ℚ) ≤ 20 * (G.edgeFinset.card : ℚ) - (Fintype.card V : ℚ) ^ 2 := by
        have hVnn : (0 : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 := by positivity
        linarith
      have hdiff_nonneg :
          (0 : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 * ((Fintype.card V : ℚ) ^ 2 / 25) -
            ((Fintype.card V : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) -
              4 * (G.edgeFinset.card : ℚ) ^ 2) := by
        rw [hfactor]
        exact div_nonneg (mul_nonneg h1 h2) (by norm_num)
      have hmul :
          (Fintype.card V : ℚ) ^ 2 * ((uncutSubgraph G side).edgeFinset.card : ℚ) ≤
            (Fintype.card V : ℚ) ^ 2 * ((Fintype.card V : ℚ) ^ 2 / 25) := by
        linarith
      exact le_of_mul_le_mul_left hmul hVpos

/-- Combining the random-cut sparse bound and the neighborhood-cut dense bound
closes Erdős #23 outside the open mid-density interval
`2|V|^2/25 < e(G) < |V|^2/5`. -/
theorem exists_bipartizing_deletion_outside_mid_density {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hband : (G.edgeFinset.card : ℚ) ≤ (2 : ℚ) * (Fintype.card V : ℚ) ^ 2 / 25 ∨
      (Fintype.card V : ℚ) ^ 2 / 5 ≤ (G.edgeFinset.card : ℚ)) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  rcases hband with hsparse | hdense
  · exact exists_bipartizing_deletion_of_sparse G hsparse
  · exact exists_bipartizing_deletion_of_dense G hTriangle hdense

end Erdos23
