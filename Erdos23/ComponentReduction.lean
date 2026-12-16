module

public import Erdos23.WeightedHalfCut
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Subadditivity of squares for finite sums of nonnegative rationals:
`∑ i ∈ s, (f i)^2 ≤ (∑ i ∈ s, f i)^2`. -/
theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith [mul_nonneg hfa hsum_nn]

/-- If `G` admits a vertex partition `part : V → ι` with no edges crossing
between distinct parts, and each induced part satisfies the Erdős #23
bipartization bound, then `G` satisfies the Erdős #23 bipartization bound. -/
theorem exists_bipartizing_deletion_of_partition
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → ι)
    (hNoCross : ∀ u v, G.Adj u v → part u = part v)
    (hPart : ∀ i : ι,
      ∃ S : Finset (Sym2 {v : V // part v = i}),
        ((G.induce {v : V | part v = i}).deleteEdges (S : Set (Sym2 {v : V // part v = i}))).IsBipartite ∧
        (S.card : ℚ) ≤ (Fintype.card {v : V // part v = i} : ℚ) ^ 2 / 25) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  classical
  have hCut : ∀ i : ι,
      ∃ side_i : {v : V // part v = i} → Bool,
        directedMonoMass (G.induce {v : V | part v = i}) (fun _ => 1) side_i ≤
          2 * ((Fintype.card {v : V // part v = i} : ℚ) ^ 2 / 25) := by
    intro i
    obtain ⟨S, hBip, hCard⟩ := hPart i
    obtain ⟨side_i, hsub⟩ :=
      exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion
        (G.induce {v : V | part v = i}) S hBip
    refine ⟨side_i, ?_⟩
    rw [directedMonoMass_unit_eq]
    have hle : ((uncutSubgraph (G.induce {v : V | part v = i}) side_i).edgeFinset.card : ℚ) ≤
        (S.card : ℚ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  choose side_i hside_i using hCut
  let side : V → Bool := fun v => side_i (part v) ⟨v, rfl⟩
  have hmass_eq :
      directedMonoMass G (fun _ => 1) side =
        ∑ i : ι, directedMonoMass (G.induce {v : V | part v = i}) (fun _ => 1) (side_i i) := by
    unfold directedMonoMass
    -- Split outer sum over V by fiber of `part`
    have houter :
        (∑ u : V, ∑ v : V,
            if G.Adj u v ∧ side u = side v then (1 : ℚ) * 1 else 0) =
          ∑ i : ι, ∑ u : {x : V // part x = i}, ∑ v : V,
            if G.Adj u.val v ∧ side u.val = side v then (1 : ℚ) * 1 else 0 := by
      let e := Equiv.sigmaFiberEquiv part
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_sigma]
      rfl
    rw [houter]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    have hinner :
        (∑ v : V, if G.Adj u.val v ∧ side u.val = side v then (1 : ℚ) * 1 else 0) =
          ∑ j : ι, ∑ v : {x : V // part x = j},
            if G.Adj u.val v.val ∧ side u.val = side v.val then (1 : ℚ) * 1 else 0 := by
      let e := Equiv.sigmaFiberEquiv part
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_sigma]
      rfl
    rw [hinner]
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro v _
      have hu : side u.val = side_i i u := by
        dsimp [side]
        cases u with
        | mk x hx => subst hx; rfl
      have hv : side v.val = side_i i v := by
        dsimp [side]
        cases v with
        | mk y hy => subst hy; rfl
      simp only [hu, hv, SimpleGraph.induce_adj]
    · intro j _ hji
      apply Finset.sum_eq_zero
      intro v _
      have hnot : ¬ G.Adj u.val v.val := by
        intro hadj
        have heq := hNoCross u.val v.val hadj
        rw [u.property, v.property] at heq
        exact hji heq.symm
      simp [hnot]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hcard_sum :
      (∑ i : ι, (Fintype.card {v : V // part v = i} : ℚ)) = (Fintype.card V : ℚ) := by
    have hnat : (∑ i : ι, Fintype.card {v : V // part v = i}) = Fintype.card V := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv part)
    exact_mod_cast hnat
  have hsq :
      (∑ i : ι, (Fintype.card {v : V // part v = i} : ℚ) ^ 2) ≤ (Fintype.card V : ℚ) ^ 2 := by
    rw [← hcard_sum]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ
      (fun i => (Fintype.card {v : V // part v = i} : ℚ))
      (fun i _ => Nat.cast_nonneg _)
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · have hbound :
        directedMonoMass G (fun _ => 1) side ≤ 2 * ((Fintype.card V : ℚ) ^ 2 / 25) := by
      calc
        directedMonoMass G (fun _ => 1) side =
            ∑ i : ι, directedMonoMass (G.induce {v : V | part v = i}) (fun _ => 1) (side_i i) :=
          hmass_eq
        _ ≤ ∑ i : ι, 2 * ((Fintype.card {v : V // part v = i} : ℚ) ^ 2 / 25) :=
          Finset.sum_le_sum fun i _ => hside_i i
        _ = (2 / 25 : ℚ) * ∑ i : ι, (Fintype.card {v : V // part v = i} : ℚ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ (2 / 25 : ℚ) * (Fintype.card V : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 2 * ((Fintype.card V : ℚ) ^ 2 / 25) := by ring
    rw [directedMonoMass_unit_eq] at hbound
    linarith

/-- Connected-component reduction for Erdős #23: if every connected component
of a finite simple graph `G` satisfies the `N^2 / 25` bipartizing deletion
bound, then `G` itself satisfies it. -/
theorem exists_bipartizing_deletion_of_connected_components
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent]
    (hComp : ∀ c : G.ConnectedComponent,
      ∃ S : Finset (Sym2 {v : V // G.connectedComponentMk v = c}),
        ((G.induce {v : V | G.connectedComponentMk v = c}).deleteEdges
          (S : Set (Sym2 {v : V // G.connectedComponentMk v = c}))).IsBipartite ∧
        (S.card : ℚ) ≤ (Fintype.card {v : V // G.connectedComponentMk v = c} : ℚ) ^ 2 / 25) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 :=
  exists_bipartizing_deletion_of_partition G G.connectedComponentMk
    (fun _ _ hadj => SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
    hComp

end Erdos23
