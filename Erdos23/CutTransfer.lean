module

public import Erdos23.RandomizedCut
public import Erdos23.SimpleGraphCut
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace Erdos23

/-- Pulling cuts back along an edge map transfers an edgewise probability
bound to a total weighted uncut cost. The edge map need not be injective. -/
theorem exists_pullback_cut_weighted_bound
    {C E F : Type*} [Fintype C] [Fintype E]
    (edgeMap : E → F) (p : C → ℚ) (uncut : F → C → ℚ)
    (weight : E → ℚ) (q : ℚ)
    (hp : ∀ c, 0 ≤ p c) (hpsum : ∑ c, p c = 1)
    (hw : ∀ e, 0 ≤ weight e)
    (hq : ∀ e, (∑ c, p c * uncut (edgeMap e) c) ≤ q) :
    ∃ c, (∑ e, weight e * uncut (edgeMap e) c) ≤ q * ∑ e, weight e := by
  have hedge : ∀ e, (∑ c, p c * (weight e * uncut (edgeMap e) c)) ≤
      q * weight e := by
    intro e
    calc
      _ = weight e * (∑ c, p c * uncut (edgeMap e) c) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ac_rfl
      _ ≤ weight e * q := mul_le_mul_of_nonneg_left (hq e) (hw e)
      _ = q * weight e := mul_comm _ _
  obtain ⟨c, hc⟩ := exists_cut_with_cost_le_edge_bounds p
    (fun e c => weight e * uncut (edgeMap e) c) (fun e => q * weight e)
    hp hpsum hedge
  exact ⟨c, by simpa only [Finset.mul_sum] using hc⟩

/-- Alternating labels around a five-cycle, with the break rotated by `j`. -/
def fiveCycleCut (j v : Fin 5) : Bool := (v - j).val % 2 == 0

theorem fiveCycle_edge_uncut_once (u v : Fin 5)
    (h : u + 1 = v ∨ v + 1 = u) :
    (∑ j : Fin 5, if fiveCycleCut j u = fiveCycleCut j v then (1 : ℚ) else 0) = 1 := by
  revert u v
  decide +kernel

theorem fiveCycle_uncut_colors (j u v : Fin 5)
    (hadj : u + 1 = v ∨ v + 1 = u)
    (heq : fiveCycleCut j u = fiveCycleCut j v) :
    (u = j ∧ v = j - 1) ∨ (v = j ∧ u = j - 1) := by
  revert j u v
  decide +kernel

/-- A graph whose edges map to the five-cycle admits a cut leaving at most
one fifth of its nonnegative edge weight uncut. -/
theorem exists_fiveCycle_pullback_cut
    {V E : Type*} [Fintype E] (color : V → Fin 5)
    (left right : E → V) (weight : E → ℚ)
    (hw : ∀ e, 0 ≤ weight e)
    (hadj : ∀ e, color (left e) + 1 = color (right e) ∨
      color (right e) + 1 = color (left e)) :
    ∃ j : Fin 5,
      (∑ e, weight e * (if fiveCycleCut j (color (left e)) =
        fiveCycleCut j (color (right e)) then 1 else 0)) ≤
        (1 : ℚ) / 5 * ∑ e, weight e := by
  let uncut : Fin 5 × Fin 5 → Fin 5 → ℚ := fun uv j =>
    if fiveCycleCut j uv.1 = fiveCycleCut j uv.2 then 1 else 0
  have hp : ∀ j : Fin 5, (0 : ℚ) ≤ 1 / 5 := by intro j; norm_num
  have hs : (∑ _j : Fin 5, (1 : ℚ) / 5) = 1 := by norm_num
  have hq : ∀ e, (∑ j : Fin 5, ((1 : ℚ) / 5) *
      uncut (color (left e), color (right e)) j) ≤ 1 / 5 := by
    intro e
    rw [← Finset.mul_sum]
    have h := fiveCycle_edge_uncut_once _ _ (hadj e)
    change (1 : ℚ) / 5 * (∑ j : Fin 5, if fiveCycleCut j (color (left e)) =
      fiveCycleCut j (color (right e)) then 1 else 0) ≤ 1 / 5
    rw [h, mul_one]
  exact exists_pullback_cut_weighted_bound
    (fun e => (color (left e), color (right e)))
    (fun _ : Fin 5 => (1 : ℚ) / 5) uncut weight (1 / 5) hp hs hw hq

/-- A homomorphism to the five-cycle gives an uncut edge count at most
one fifth of the edge count. Both orientations of each edge are counted. -/
theorem exists_fiveCycle_graph_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → color u + 1 = color v ∨ color v + 1 = color u) :
    ∃ side : V → Bool, 5 * uncutCount (directedEdges G) side ≤
      (directedEdges G).card := by
  classical
  let edges := directedEdges G
  obtain ⟨j, hj⟩ := exists_fiveCycle_pullback_cut
    (fun e : V => color e) (fun e : {e // e ∈ edges} => e.val.1)
    (fun e : {e // e ∈ edges} => e.val.2) (fun _ => 1)
    (by intro e; exact zero_le_one)
    (by
      intro e
      have he : G.Adj e.val.1 e.val.2 := by
        have hm : e.val ∈ directedEdges G := e.property
        exact (mem_directedEdges_iff G e.val).mp hm
      exact hadj _ _ he)
  refine ⟨fun v => fiveCycleCut j (color v), ?_⟩
  have hcount : (∑ e : {e // e ∈ edges},
      (if fiveCycleCut j (color e.val.1) = fiveCycleCut j (color e.val.2)
        then (1 : ℚ) else 0)) =
      (uncutCount edges (fun v => fiveCycleCut j (color v)) : ℚ) := by
    classical
    rw [← Finset.sum_subtype edges (fun _ => Iff.rfl)
      (fun e => if fiveCycleCut j (color e.1) = fiveCycleCut j (color e.2)
        then (1 : ℚ) else 0)]
    simp [uncutCount]
  simp only [one_mul] at hj
  rw [hcount] at hj
  have hcard : (∑ _e : {e // e ∈ edges}, (1 : ℚ)) = (edges.card : ℚ) := by simp
  rw [hcard] at hj
  have h : (5 : ℚ) * (uncutCount edges (fun v => fiveCycleCut j (color v)) : ℚ) ≤
      (edges.card : ℚ) := by linarith
  exact_mod_cast h

/-- The five-cycle transfer in undirected edge counts. -/
theorem exists_fiveCycle_graph_cut_undirected
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → color u + 1 = color v ∨ color v + 1 = color u) :
    ∃ side : V → Bool, 5 * (uncutSubgraph G side).edgeFinset.card ≤
      G.edgeFinset.card := by
  obtain ⟨side, hside⟩ := exists_fiveCycle_graph_cut G color hadj
  refine ⟨side, ?_⟩
  rw [directed_uncut_count_eq_two_mul_undirected] at hside
  have htotal : (directedEdges G).card = 2 * G.edgeFinset.card := by
    exact directedEdges_card G
  rw [htotal] at hside
  omega

/-- Among five nonnegative class masses some consecutive product is at most
the square of their mean. -/
theorem five_cycle_small_adjacent_product
    (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    a*b ≤ ((a+b+c+d+e)/5)^2 ∨ b*c ≤ ((a+b+c+d+e)/5)^2 ∨
    c*d ≤ ((a+b+c+d+e)/5)^2 ∨ d*e ≤ ((a+b+c+d+e)/5)^2 ∨
    e*a ≤ ((a+b+c+d+e)/5)^2 := by
  let m := (a+b+c+d+e)/5
  have hmean : 5*m = a+b+c+d+e := by dsimp [m]; ring
  have hpair : ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → m*m < x*y → 2*m < x+y := by
    intro x y hx hy hxy
    have hm : 0 ≤ m := by dsimp [m]; positivity
    by_contra h
    have hs : (x+y)^2 ≤ (2*m)^2 := by
      have := le_of_not_gt h
      nlinarith [mul_nonneg (show 0 ≤ 2*m-(x+y) by linarith)
        (show 0 ≤ 2*m+(x+y) by linarith)]
    nlinarith [sq_nonneg (x-y)]
  change a*b ≤ m^2 ∨ b*c ≤ m^2 ∨ c*d ≤ m^2 ∨ d*e ≤ m^2 ∨ e*a ≤ m^2
  by_contra h
  push Not at h
  have hab := hpair a b ha hb (by nlinarith [h.1])
  have hbc := hpair b c hb hc (by nlinarith [h.2.1])
  have hcd := hpair c d hc hd (by nlinarith [h.2.2.1])
  have hde := hpair d e hd he (by nlinarith [h.2.2.2.1])
  have hea := hpair e a he ha (by nlinarith [h.2.2.2.2])
  linarith

def fiveCycleFiber {V : Type*} [Fintype V] (color : V → Fin 5)
    (i : Fin 5) : Finset V := Finset.univ.filter fun v => color v = i

theorem fiveCycle_fiber_card_sum {V : Type*} [Fintype V]
    (color : V → Fin 5) : (∑ i : Fin 5, (fiveCycleFiber color i).card) = Fintype.card V := by
  classical
  simpa [fiveCycleFiber] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
      (Finset.univ : Finset (Fin 5)) color)

theorem fiveCycle_uncut_count_le_fibers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → color u + 1 = color v ∨ color v + 1 = color u)
    (j : Fin 5) :
    uncutCount (directedEdges G) (fun v => fiveCycleCut j (color v)) ≤
      2 * ((fiveCycleFiber color j).card * (fiveCycleFiber color (j - 1)).card) := by
  classical
  let A := fiveCycleFiber color j
  let B := fiveCycleFiber color (j - 1)
  have hs : (directedEdges G).filter
      (fun p => fiveCycleCut j (color p.1) = fiveCycleCut j (color p.2)) ⊆
      (A ×ˢ B) ∪ (B ×ˢ A) := by
    intro p hp
    obtain ⟨hg, he⟩ := Finset.mem_filter.mp hp
    have had := hadj _ _ ((mem_directedEdges_iff G p).mp hg)
    rcases fiveCycle_uncut_colors j _ _ had he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨by simpa [A, fiveCycleFiber] using h.1, by simpa [B, fiveCycleFiber] using h.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨by simpa [B, fiveCycleFiber] using h.2, by simpa [A, fiveCycleFiber] using h.1⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le (A ×ˢ B) (B ×ˢ A))
  simp only [Finset.card_product] at hc
  change ((directedEdges G).filter _).card ≤ _
  dsimp [A, B] at hc
  simpa [Nat.mul_comm, two_mul] using hc

/-- Every subgraph admitting a homomorphism to the five-cycle can be made
bipartite by deleting at most the square of its order divided by 25. -/
theorem exists_fiveCycle_graph_cut_n_sq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → color u + 1 = color v ∨ color v + 1 = color u) :
    ∃ side : V → Bool, ((uncutSubgraph G side).edgeFinset.card : ℚ) ≤
      (Fintype.card V : ℚ)^2 / 25 := by
  classical
  let n : Fin 5 → ℚ := fun i => (fiveCycleFiber color i).card
  have hn : ∀ i, 0 ≤ n i := fun i => Nat.cast_nonneg _
  have hsum : n 0 + n 1 + n 2 + n 3 + n 4 = Fintype.card V := by
    have h : (∑ i, n i) = (Fintype.card V : ℚ) := by
      dsimp [n]
      exact_mod_cast fiveCycle_fiber_card_sum color
    simpa [Fin.sum_univ_succ, add_assoc] using h
  have hsmall := five_cycle_small_adjacent_product (n 0) (n 1) (n 2) (n 3) (n 4)
    (hn _) (hn _) (hn _) (hn _) (hn _)
  rw [hsum] at hsmall
  have hex : ∃ j : Fin 5, n j * n (j - 1) ≤ (Fintype.card V : ℚ)^2 / 25 := by
    have heq : ((Fintype.card V : ℚ) / 5)^2 = (Fintype.card V : ℚ)^2 / 25 := by ring
    rw [heq] at hsmall
    rcases hsmall with h | h | h | h | h
    · exact ⟨1, by simpa [mul_comm] using h⟩
    · exact ⟨2, by simpa [mul_comm] using h⟩
    · exact ⟨3, by simpa [mul_comm] using h⟩
    · exact ⟨4, by simpa [mul_comm] using h⟩
    · exact ⟨0, by simpa [show (0 : Fin 5) - 1 = 4 by decide, mul_comm] using h⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨fun v => fiveCycleCut j (color v), ?_⟩
  have hc := fiveCycle_uncut_count_le_fibers G color hadj j
  rw [directed_uncut_count_eq_two_mul_undirected] at hc
  have hc' : (2 : ℚ) * (uncutSubgraph G (fun v => fiveCycleCut j (color v))).edgeFinset.card ≤
      2 * (n j * n (j - 1)) := by
    dsimp [n]
    exact_mod_cast hc
  linarith

/-- A graph mapping to the five-cycle can be made bipartite within the
conjectured deletion bound. -/
theorem exists_fiveCycle_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → color u + 1 = color v ∨ color v + 1 = color u) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ)^2 / 25 := by
  classical
  obtain ⟨side, hside⟩ := exists_fiveCycle_graph_cut_n_sq G color hadj
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, hside⟩
  have he : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
      (uncutSubgraph G side).edgeSet := by simp
  rw [he, delete_uncutSubgraph_eq_cutSubgraph]
  exact cutSubgraph_isBipartite G side

end Erdos23
