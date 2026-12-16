module
public import Erdos23.WeightedFiveCycle
public import Erdos23.RandomizedCut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public section
namespace Erdos23

/-- Pairwise mass cost is at most half the total off-diagonal mass
under a uniformly random two-colouring. -/
theorem exists_cut_half_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℚ) :
    ∃ side : V → Bool, directedMonoMass G w side ≤
      (∑ u, ∑ v, if G.Adj u v then w u * w v else 0) / 2 := by
  classical
  let total : ℚ := ∑ u, ∑ v, if G.Adj u v then w u * w v else 0
  have hflip : ∀ u v : V, G.Adj u v →
      (∑ s : V → Bool, if s u = s v then w u * w v else 0) * 2 =
        (Fintype.card (V → Bool) : ℚ) * (w u * w v) := by
    intro u v huv
    have huv' : u ≠ v := G.ne_of_adj huv
    let flip : (V → Bool) ≃ (V → Bool) :=
      { toFun := fun s x => if x = u then !(s x) else s x
        invFun := fun s x => if x = u then !(s x) else s x
        left_inv := by intro s; funext x; by_cases h : x = u <;> simp [h]
        right_inv := by intro s; funext x; by_cases h : x = u <;> simp [h] }
    have hf : ∀ s : V → Bool,
        (if s u = s v then w u * w v else 0) +
          (if (flip s) u = (flip s) v then w u * w v else 0) = w u * w v := by
      intro s
      have hv : v ≠ u := Ne.symm huv'
      simp only [flip, Equiv.coe_fn_mk, hv, ite_false]
      cases s u <;> cases s v <;> simp
    have he := Equiv.sum_comp flip (fun s : V → Bool => if s u = s v then w u * w v else 0)
    have hh := Finset.sum_congr rfl (fun s (_ : s ∈ (Finset.univ : Finset (V → Bool))) => hf s)
    rw [Finset.sum_add_distrib, he] at hh
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    linarith
  have hsum : (∑ s : V → Bool, directedMonoMass G w s) * 2 =
      (Fintype.card (V → Bool) : ℚ) * total := by
    simp only [directedMonoMass]
    dsimp [total]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (V → Bool)))]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj u v
    · simpa [h, Finset.sum_mul, ite_mul] using hflip u v h
    · simp [h]
  by_contra! h
  have hn : (Finset.univ : Finset (V → Bool)).Nonempty := Finset.univ_nonempty
  have hh := Finset.sum_lt_sum_of_nonempty hn (fun s _ => h s)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  dsimp [total] at hsum
  linarith

theorem directedMonoMass_unit_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) :
    directedMonoMass G (fun _ => 1) side =
      2 * ((uncutSubgraph G side).edgeFinset.card : ℚ) := by
  classical
  have h : directedMonoMass G (fun _ => 1) side =
      (uncutCount (directedEdges G) side : ℚ) := by
    unfold directedMonoMass
    unfold uncutCount
    simp only [mul_one]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [Finset.sum_filter]
    have he : directedEdges G = Finset.univ.filter
        (fun p : V × V => G.Adj p.1 p.2) := by
      ext p
      simp [mem_directedEdges_iff]
    rw [he, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [ite_and]
  rw [h, directed_uncut_count_eq_two_mul_undirected]
  norm_cast

/-- The low-edge case of the conjecture follows by a random cut. -/
theorem exists_bipartizing_deletion_of_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : (G.edgeFinset.card : ℚ) ≤ (2 : ℚ) * (Fintype.card V : ℚ)^2 / 25) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ)^2 / 25 := by
  classical
  obtain ⟨side, hs⟩ := exists_cut_half_weight G (fun _ => 1)
  have ht : (∑ u, ∑ v, if G.Adj u v then (1 : ℚ) * 1 else 0) =
      2 * (G.edgeFinset.card : ℚ) := by
    have h := directedEdges_card G
    have he : directedEdges G = Finset.univ.filter
        (fun p : V × V => G.Adj p.1 p.2) := by
      ext p
      simp [mem_directedEdges_iff]
    have h' : ((directedEdges G).card : ℚ) = 2 * (G.edgeFinset.card : ℚ) := by
      exact_mod_cast h
    rw [he, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type] at h'
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_one] using h'
  rw [directedMonoMass_unit_eq, ht] at hs
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · linarith

end Erdos23
