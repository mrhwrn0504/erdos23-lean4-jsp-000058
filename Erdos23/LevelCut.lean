import Erdos23.SimpleGraphCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Erdos23

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges with a separation of at least four levels, in both orientations. -/
def levelFar (L : V → ℕ) (e : V × V) : Prop :=
  L e.1 + 4 ≤ L e.2 ∨ L e.2 + 4 ≤ L e.1

instance (L : V → ℕ) (e : V × V) : Decidable (levelFar L e) := by
  unfold levelFar
  infer_instance

def levelBin (r : Fin 5) (n : ℕ) := (n + (4 - r.val)) / 5
def levelClass (L : V → ℕ) (r : Fin 5) :=
  Finset.univ.filter fun v => L v % 5 = r.val

def nearLevels (L : V → ℕ) (u v : V) := L u ≤ L v + 1 ∧ L v ≤ L u + 1

private theorem bin_endpoints (r : Fin 5) (a b : ℕ)
    (h : ((a ≤ b + 1 ∧ b ≤ a + 1) ∧ levelBin r a ≠ levelBin r b) ∨
      ((a + 4 ≤ b ∨ b + 4 ≤ a) ∧ levelBin r a = levelBin r b)) :
    (a % 5 = r.val ∧ b % 5 = (r+1).val) ∨
    (b % 5 = r.val ∧ a % 5 = (r+1).val) := by
  have hn : (r+1).val = (r.val+1)%5 := by rfl
  rw [hn]
  unfold levelBin at h
  have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr <;> rw [hr] at h ⊢ <;> omega

/-- A partition version of dominance. Sum over all single-bin flips.
Each inter-bin edge is counted twice. -/
theorem maximum_cut_bin_dominance {ι : Type*} [DecidableEq ι]
    (E : Finset (V × V)) (s : V → Bool)
    (hMax : ∀ t, cutCount E t ≤ cutCount E s) (b : V → ι) :
    (E.filter fun e => s e.1 = s e.2 ∧ b e.1 ≠ b e.2).card ≤
      (E.filter fun e => s e.1 ≠ s e.2 ∧ b e.1 ≠ b e.2).card := by
  classical
  let I := Finset.univ.image b
  let S := fun i => Finset.univ.filter (fun v => b v = i)
  have hcount (F : Finset (V × V)) :
      (∑ i ∈ I, (boundaryEdges F (S i)).card) =
        2 * (F.filter fun e => b e.1 ≠ b e.2).card := by
    simp only [boundaryEdges, Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    rintro ⟨u,v⟩ _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : b u = b v
    · simp [h]
    have ht : I.filter (fun i => (b u = i) ≠ (b v = i)) = {b u,b v} := by
      ext i
      by_cases hu : b u = i
      · subst i
        simp [I, Ne.symm h]
      by_cases hv : b v = i
      · subst i
        simp [I, h]
      simp [hu,hv,Ne.symm hu,Ne.symm hv]
    rw [← Finset.card_filter, ht]
    simp [h]
  have hh := Finset.sum_le_sum (s := I) fun i _ =>
    maximum_cut_uncut_boundary_le_cut_boundary E s hMax (S i)
  have hu := hcount (E.filter fun e => s e.1 = s e.2)
  have hc := hcount (E.filter fun e => s e.1 ≠ s e.2)
  simp only [uncutCount, cutCount, boundaryEdges, Finset.filter_filter] at hh hu hc
  simp only [and_comm] at hh
  rw [hu,hc] at hh
  omega

/-- At a fixed offset, an internal long pair and a crossing short edge
belong to disjoint subsets of the same two residue classes. -/
theorem level_far_pair_cap (E : Finset (V × V)) (s : V → Bool)
    (hMax : ∀ t, cutCount E t ≤ cutCount E s)
    (L : V → ℕ) (hL : ∀ e ∈ E, s e.1 ≠ s e.2 → nearLevels L e.1 e.2)
    (r : Fin 5) :
    (E.filter fun e => s e.1 = s e.2 ∧ levelFar L e).card ≤
      2 * ((levelClass L r).card * (levelClass L (r+1)).card) := by
  classical
  let b := fun v => levelBin r (L v)
  let F := E.filter fun e => s e.1 = s e.2 ∧ levelFar L e
  let P := fun e : V × V => b e.1 ≠ b e.2
  let C := E.filter fun e => s e.1 ≠ s e.2 ∧ P e
  let U := F.filter fun e => ¬ P e
  have hb : (F.filter P).card ≤ C.card := by
    apply le_trans _ (maximum_cut_bin_dominance E s hMax b)
    apply Finset.card_le_card
    intro e he
    obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
    obtain ⟨he,hs,_⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he,hs,hp⟩
  have hd : Disjoint C U := by
    apply Finset.disjoint_left.mpr
    intro e hc hu
    exact (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hc).2.2
  let X := levelClass L r
  let Y := levelClass L (r+1)
  have hsub : C ∪ U ⊆ X ×ˢ Y ∪ Y ×ˢ X := by
    intro e he
    have hh : (nearLevels L e.1 e.2 ∧ b e.1 ≠ b e.2) ∨
        (levelFar L e ∧ b e.1 = b e.2) := by
      rcases Finset.mem_union.mp he with hc | hu
      · obtain ⟨he, hs, hp⟩ := Finset.mem_filter.mp hc
        exact Or.inl ⟨hL e he hs,hp⟩
      · obtain ⟨hf,hp⟩ := Finset.mem_filter.mp hu
        exact Or.inr ⟨(Finset.mem_filter.mp hf).2.2, not_ne_iff.mp hp⟩
    have hm := bin_endpoints r (L e.1) (L e.2) hh
    simp only [X, Y, levelClass, Finset.mem_union, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact hm.imp id And.symm
  calc
    _ = (F.filter P).card + U.card := (Finset.card_filter_add_card_filter_not P).symm
    _ ≤ C.card + U.card := Nat.add_le_add_right hb _
    _ = (C ∪ U).card := (Finset.card_union_of_disjoint hd).symm
    _ ≤ (X ×ˢ Y ∪ Y ×ˢ X).card := Finset.card_le_card hsub
    _ ≤ (X ×ˢ Y).card + (Y ×ˢ X).card := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_product, Finset.card_product, Nat.mul_comm Y.card, two_mul]

omit [DecidableEq V] in
theorem level_partition_card (L : V → ℕ) :
    (∑ r : Fin 5, (levelClass L r).card) = Fintype.card V := by
  let f : V → Fin 5 := fun v => ⟨L v % 5, Nat.mod_lt _ (by decide)⟩
  have h : ∀ r : Fin 5, levelClass L r = Finset.univ.filter (fun v => f v = r) := by
    intro r
    ext v
    simp [levelClass, f, Fin.ext_iff]
  simp_rw [h]
  simpa using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
    (t := Finset.univ) (f := f) (fun i _ => Finset.mem_univ _)).symm

/-- The cheapest consecutive two classes have total mass at most 2N/5. -/
theorem five_class_budget (a : Fin 5 → ℕ) :
    ∃ r : Fin 5, 25 * (a r * a (r+1)) ≤ (∑ i, a i)^2 := by
  have hh : ∑ i, (a i + a (i+1)) = 2 * ∑ i, a i := by
    rw [Finset.sum_add_distrib, two_mul]
    exact congrArg _ (Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) a)
  obtain ⟨r,_,hr⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5))
    (fun i => a i + a (i+1)) Finset.univ_nonempty
  have h := Finset.sum_le_sum (s := Finset.univ) hr
  rw [hh] at h
  have hd : 5 * (a r + a (r+1)) ≤ 2 * ∑ i, a i := by simpa using h
  refine ⟨r, ?_⟩
  have hsq := Nat.pow_le_pow_left hd 2
  have hab : 4 * (a r * a (r+1)) ≤ (a r + a (r+1))^2 := by
    have ht : (4 : ℤ) * ((a r : ℤ) * a (r+1)) ≤ ((a r : ℤ) + a (r+1))^2 := by
      nlinarith [sq_nonneg ((a r : ℤ) - a (r+1))]
    exact_mod_cast ht
  rw [mul_pow, mul_pow] at hsq
  omega

/-- Counts both orientations. The estimate holds on any subset of the
uncut edges whose endpoints the same height function separates by four. -/
theorem maximum_cut_far_bound (E : Finset (V × V)) (s : V → Bool)
    (hMax : ∀ t, cutCount E t ≤ cutCount E s)
    (L : V → ℕ) (hL : ∀ e ∈ E, s e.1 ≠ s e.2 → nearLevels L e.1 e.2) :
    25 * (E.filter fun e => s e.1 = s e.2 ∧ levelFar L e).card ≤
      2 * (Fintype.card V)^2 := by
  obtain ⟨r, hr⟩ := five_class_budget (fun i => (levelClass L i).card)
  rw [level_partition_card] at hr
  have h := level_far_pair_cap E s hMax L hL r
  omega

/-- Arbitrary order. The two height assumptions are explicit, and the result
does not require the stronger squared-distance estimate. -/
theorem exists_bipartizing_deletion_of_levels
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool)
    (hMax : ∀ t, cutCount (directedEdges G) t ≤ cutCount (directedEdges G) s)
    (L : V → ℕ)
    (hshort : ∀ u v, G.Adj u v → s u ≠ s v → nearLevels L u v)
    (hlong : ∀ u v, G.Adj u v → s u = s v → levelFar L (u,v)) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 := by
  apply (maximum_cut_uncut_card_le_iff_bipartizing_deletion_bound G s hMax _).mp
  have h := maximum_cut_far_bound (directedEdges G) s hMax L
    (fun e he => hshort _ _ (Finset.mem_filter.mp he).2)
  have hf : ((directedEdges G).filter fun e => s e.1 = s e.2 ∧ levelFar L e) =
      (directedEdges G).filter fun e => s e.1 = s e.2 := by
    refine Finset.filter_congr ?_
    rintro ⟨u,v⟩ he
    exact and_iff_left_of_imp (hlong u v (Finset.mem_filter.mp he).2)
  rw [hf] at h
  change 25 * uncutCount (directedEdges G) s ≤ _ at h
  rw [directed_uncut_count_eq_two_mul_undirected] at h
  have hnat : (uncutSubgraph G s).edgeFinset.card * 25 ≤ (Fintype.card V)^2 := by omega
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 25)).mpr
  exact_mod_cast hnat

end Erdos23
