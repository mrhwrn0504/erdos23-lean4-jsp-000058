module

public import Erdos23.AndrasfaiErdosSos
public import Erdos23.ResidualReduction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Every non-bipartite triangle-free finite simple graph has at least 5
vertices (coming from the distinct vertices of a shortest odd closed walk). -/
theorem five_le_card_of_triangleFree_not_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hNotBip : ¬ G.IsBipartite) :
    5 ≤ Fintype.card V := by
  classical
  have hex := exists_odd_closed_walk_of_not_isBipartite G hNotBip
  let L := Nat.find hex
  have hSpec := Nat.find_spec hex
  have hOdd : L % 2 = 1 := hSpec.1
  obtain ⟨v₀, w, hwLen⟩ := hSpec.2
  have hMin : ∀ (u : V) (w' : G.Walk u u), w'.length % 2 = 1 → w.length ≤ w'.length := by
    intro u w' hOdd'
    rw [hwLen]
    exact Nat.find_min' hex ⟨hOdd', u, w', rfl⟩
  have hLge5 : 5 ≤ w.length := by
    have hne1 : w.length ≠ 1 := fun h1 =>
      G.loopless.irrefl v₀ (adj_of_walk_length_one w h1)
    have hne3 : w.length ≠ 3 := by
      intro h3
      obtain ⟨p1, hp1⟩ := exists_subwalk_getVert G w 0 1 (by omega) (by omega)
      obtain ⟨p2, hp2⟩ := exists_subwalk_getVert G w 1 2 (by omega) (by omega)
      obtain ⟨p3, hp3⟩ := exists_subwalk_getVert G w 2 3 (by omega) (by omega)
      have h0 : w.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero w
      have h3v : w.getVert 3 = v₀ := by rw [← h3, SimpleGraph.Walk.getVert_length]
      have ha1 : G.Adj (w.getVert 0) (w.getVert 1) := adj_of_walk_length_one p1 hp1
      have ha2 : G.Adj (w.getVert 1) (w.getVert 2) := adj_of_walk_length_one p2 hp2
      have ha3 : G.Adj (w.getVert 2) (w.getVert 3) := adj_of_walk_length_one p3 hp3
      rw [h3v] at ha3
      rw [h0] at ha1
      exact hTriangle _ _ _ ha1 ha2 ha3
    omega
  have hInj : ∀ {i j : ℕ}, i < w.length → j < w.length → w.getVert i = w.getVert j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi heq.symm (Ne.symm hne) (by omega)
    obtain ⟨p1, hp1⟩ := exists_subwalk_getVert G w i j (le_of_lt hlt) (le_of_lt hj)
    obtain ⟨p2a, hp2a⟩ := exists_subwalk_getVert G w j w.length (le_of_lt hj) (le_refl _)
    obtain ⟨p2b, hp2b⟩ := exists_subwalk_getVert G w 0 i (Nat.zero_le _) (le_of_lt hi)
    have hL : w.getVert w.length = w.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    let c1 : G.Walk (w.getVert i) (w.getVert i) := p1.copy rfl heq.symm
    let c2 : G.Walk (w.getVert j) (w.getVert j) := ((p2a.copy rfl hL).append p2b).copy rfl heq
    have hc1 : c1.length = j - i := by simp [c1, hp1]
    have hc2 : c2.length = w.length - j + i := by simp [c2, hp2a, hp2b]
    have hoddCase : c1.length % 2 = 1 ∨ c2.length % 2 = 1 := by omega
    rcases hoddCase with h1 | h2
    · have := hMin (w.getVert i) c1 h1; omega
    · have := hMin (w.getVert j) c2 h2; omega
  let f : Fin 5 → V := fun m => w.getVert m.val
  have hfInj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (hInj (by omega : a.val < w.length) (by omega : b.val < w.length) hab)
  simpa using Fintype.card_le_of_injective f hfInj

/-- Every non-bipartite triangle-free finite simple graph has at least 5
undirected edges (the distinct edges of a shortest odd closed walk). -/
theorem five_le_edges_of_triangleFree_not_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hNotBip : ¬ G.IsBipartite) :
    5 ≤ G.edgeFinset.card := by
  classical
  have hex := exists_odd_closed_walk_of_not_isBipartite G hNotBip
  let L := Nat.find hex
  have hSpec := Nat.find_spec hex
  have hOdd : L % 2 = 1 := hSpec.1
  obtain ⟨v₀, w, hwLen⟩ := hSpec.2
  have hMin : ∀ (u : V) (w' : G.Walk u u), w'.length % 2 = 1 → w.length ≤ w'.length := by
    intro u w' hOdd'
    rw [hwLen]
    exact Nat.find_min' hex ⟨hOdd', u, w', rfl⟩
  have hLge5 : 5 ≤ w.length := by
    have hne1 : w.length ≠ 1 := fun h1 =>
      G.loopless.irrefl v₀ (adj_of_walk_length_one w h1)
    have hne3 : w.length ≠ 3 := by
      intro h3
      obtain ⟨p1, hp1⟩ := exists_subwalk_getVert G w 0 1 (by omega) (by omega)
      obtain ⟨p2, hp2⟩ := exists_subwalk_getVert G w 1 2 (by omega) (by omega)
      obtain ⟨p3, hp3⟩ := exists_subwalk_getVert G w 2 3 (by omega) (by omega)
      have h0 : w.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero w
      have h3v : w.getVert 3 = v₀ := by rw [← h3, SimpleGraph.Walk.getVert_length]
      have ha1 : G.Adj (w.getVert 0) (w.getVert 1) := adj_of_walk_length_one p1 hp1
      have ha2 : G.Adj (w.getVert 1) (w.getVert 2) := adj_of_walk_length_one p2 hp2
      have ha3 : G.Adj (w.getVert 2) (w.getVert 3) := adj_of_walk_length_one p3 hp3
      rw [h3v] at ha3
      rw [h0] at ha1
      exact hTriangle _ _ _ ha1 ha2 ha3
    omega
  have hInj : ∀ {i j : ℕ}, i < w.length → j < w.length → w.getVert i = w.getVert j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi heq.symm (Ne.symm hne) (by omega)
    obtain ⟨p1, hp1⟩ := exists_subwalk_getVert G w i j (le_of_lt hlt) (le_of_lt hj)
    obtain ⟨p2a, hp2a⟩ := exists_subwalk_getVert G w j w.length (le_of_lt hj) (le_refl _)
    obtain ⟨p2b, hp2b⟩ := exists_subwalk_getVert G w 0 i (Nat.zero_le _) (le_of_lt hi)
    have hL : w.getVert w.length = w.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    let c1 : G.Walk (w.getVert i) (w.getVert i) := p1.copy rfl heq.symm
    let c2 : G.Walk (w.getVert j) (w.getVert j) := ((p2a.copy rfl hL).append p2b).copy rfl heq
    have hc1 : c1.length = j - i := by simp [c1, hp1]
    have hc2 : c2.length = w.length - j + i := by simp [c2, hp2a, hp2b]
    have hoddCase : c1.length % 2 = 1 ∨ c2.length % 2 = 1 := by omega
    rcases hoddCase with h1 | h2
    · have := hMin (w.getVert i) c1 h1; omega
    · have := hMin (w.getVert j) c2 h2; omega
  let ef : Fin 5 → Sym2 V := fun m => s(w.getVert m.val, w.getVert (m.val + 1))
  have hefMem : ∀ m : Fin 5, ef m ∈ G.edgeFinset := by
    intro m
    obtain ⟨p, hp⟩ := exists_subwalk_getVert G w m.val (m.val + 1) (by omega) (by omega)
    have hadj : G.Adj (w.getVert m.val) (w.getVert (m.val + 1)) :=
      adj_of_walk_length_one p (by omega)
    simpa [ef, SimpleGraph.mem_edgeFinset] using hadj
  have hefInj : Function.Injective ef := by
    intro a b hab
    simp only [ef, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hInj (by omega) (by omega) h1)
    · have ha1 : a.val = b.val + 1 := by
        by_cases hb4 : b.val + 1 < w.length
        · exact hInj (by omega) hb4 h1
        · have hbw : b.val + 1 = w.length := by omega
          have h0 : w.getVert (b.val + 1) = w.getVert 0 := by
            rw [hbw, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
          rw [h0] at h1
          have ha0 : a.val = 0 := hInj (by omega) (by omega) h1
          have hb0 : a.val + 1 = b.val := hInj (by omega) (by omega) h2
          omega
      have hb1 : a.val + 1 = b.val := by
        by_cases ha4 : a.val + 1 < w.length
        · exact hInj ha4 (by omega) h2
        · have haw : a.val + 1 = w.length := by omega
          have h0 : w.getVert (a.val + 1) = w.getVert 0 := by
            rw [haw, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
          rw [h0] at h2
          have hb0 : 0 = b.val := hInj (by omega) (by omega) h2
          omega
      omega
  have hcard : (Finset.image ef Finset.univ).card ≤ G.edgeFinset.card :=
    Finset.card_le_card fun e he => by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he
      exact hefMem m
  rw [Finset.card_image_of_injective _ hefInj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Every triangle-free graph on at most 4 vertices is bipartite. -/
theorem triangleFree_of_card_le_four_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hCard : Fintype.card V ≤ 4) :
    G.IsBipartite := by
  by_contra hNotBip
  have h5 := five_le_card_of_triangleFree_not_isBipartite G hTriangle hNotBip
  omega

/-- Every triangle-free graph with at most 4 edges is bipartite. -/
theorem triangleFree_of_edges_le_four_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hEdges : G.edgeFinset.card ≤ 4) :
    G.IsBipartite := by
  by_contra hNotBip
  have h5 := five_le_edges_of_triangleFree_not_isBipartite G hTriangle hNotBip
  omega

/-- Erdős #23 holds unconditionally for every triangle-free graph on at most 5
vertices. -/
theorem erdos23_of_card_le_five
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hCard : Fintype.card V ≤ 5) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  by_cases hE : G.edgeFinset.card ≤ 4
  · refine ⟨∅, ?_, by simp; positivity⟩
    simpa using triangleFree_of_edges_le_four_isBipartite G hTriangle hE
  · have h5 : 5 ≤ G.edgeFinset.card := by omega
    have hDense : (Fintype.card V : ℚ) ^ 2 / 5 ≤ (G.edgeFinset.card : ℚ) := by
      have hV : (Fintype.card V : ℚ) ≤ 5 := by exact_mod_cast hCard
      have hE' : (5 : ℚ) ≤ (G.edgeFinset.card : ℚ) := by exact_mod_cast h5
      have hVnn : (0 : ℚ) ≤ (Fintype.card V : ℚ) := Nat.cast_nonneg _
      nlinarith
    exact exists_bipartizing_deletion_of_dense G hTriangle hDense

/-- Every graph in the residual core `IsResidualCore H` has at least 6 vertices. -/
theorem residualCore_card_ge_six
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hRes : IsResidualCore H) :
    6 ≤ Fintype.card V := by
  by_contra hlt
  have h5 : Fintype.card V ≤ 5 := by omega
  have hE5 : H.edgeFinset.card < 5 := by
    have h1 := hRes.2.2.1
    have hV : (Fintype.card V : ℚ) ≤ 5 := by exact_mod_cast h5
    have hVnn : (0 : ℚ) ≤ (Fintype.card V : ℚ) := Nat.cast_nonneg _
    have hlt5 : (H.edgeFinset.card : ℚ) < 5 := by nlinarith
    exact_mod_cast hlt5
  have hBip : H.IsBipartite :=
    triangleFree_of_edges_le_four_isBipartite H hRes.1.1 (by omega)
  -- A bipartite graph with `e(H) < 5` violates `IsResidualCore`: actually for `|V| ≤ 5`,
  -- `2|V|^2/25 < e < |V|^2/5` forces `|V| ≥ 4` and `e ≤ 4`, so `H` is bipartite,
  -- and even simpler: a bipartite graph has `α(H) ≥ |V|/2`... wait, we already
  -- know `H` has a bipartition `(L, R)` so one side has size `≥ |V|/2`, and
  -- for `IsMaximalTriangleFree H` on a bipartite graph, `H` is complete bipartite!
  -- Even simpler: for `|V| ≤ 5` and `e ≤ 4`, check `IsMaximalTriangleFree` directly:
  -- any bipartite maximal triangle-free graph is complete bipartite `K_{a, b}` with `a + b = |V|`,
  -- so `e = a * b`, and either `a ≥ 3|V|/5` or `b ≥ 3|V|/5` or `e = a*b ≥ |V|^2/5`!
  obtain ⟨L, R, hLR⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hBip
  classical
  let Lf : Finset V := Finset.univ.filter fun v => v ∈ L
  let Rf : Finset V := Finset.univ.filter fun v => v ∈ R
  have hIndL : ∀ u ∈ Lf, ∀ v ∈ Lf, ¬ H.Adj u v := by
    intro u hu v hv huv
    have huL : u ∈ L := (Finset.mem_filter.mp hu).2
    have hvL : v ∈ L := (Finset.mem_filter.mp hv).2
    rcases hLR.mem_of_adj huv with ⟨_, h⟩ | ⟨h, _⟩
    · exact Set.disjoint_left.mp hLR.disjoint hvL h
    · exact Set.disjoint_left.mp hLR.disjoint huL h
  have hIndR : ∀ u ∈ Rf, ∀ v ∈ Rf, ¬ H.Adj u v := by
    intro u hu v hv huv
    have huR : u ∈ R := (Finset.mem_filter.mp hu).2
    have hvR : v ∈ R := (Finset.mem_filter.mp hv).2
    rcases hLR.mem_of_adj huv with ⟨h, _⟩ | ⟨_, h⟩
    · exact Set.disjoint_left.mp hLR.disjoint h huR
    · exact Set.disjoint_left.mp hLR.disjoint h hvR
  have hLlt : 5 * (Lf.card : ℚ) < 3 * (Fintype.card V : ℚ) := hRes.2.2.2.2.1 Lf hIndL
  have hRlt : 5 * (Rf.card : ℚ) < 3 * (Fintype.card V : ℚ) := hRes.2.2.2.2.1 Rf hIndR
  -- Every vertex not in L ∪ R is isolated, hence can be added to Lf
  let Lf' : Finset V := Finset.univ.filter fun v => v ∉ R
  have hIndL' : ∀ u ∈ Lf', ∀ v ∈ Lf', ¬ H.Adj u v := by
    intro u hu v hv huv
    have huR : u ∉ R := (Finset.mem_filter.mp hu).2
    have hvR : v ∉ R := (Finset.mem_filter.mp hv).2
    rcases hLR.mem_of_adj huv with ⟨_, h⟩ | ⟨h, _⟩
    · exact hvR h
    · exact huR h
  have hL'lt : 5 * (Lf'.card : ℚ) < 3 * (Fintype.card V : ℚ) := hRes.2.2.2.2.1 Lf' hIndL'
  have hsum : Lf'.card + Rf.card = Fintype.card V := by
    have hdisj : Disjoint Lf' Rf := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : Lf' ∪ Rf = Finset.univ := by
      ext v; simp only [Lf', Rf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact em' (v ∈ R)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  -- Now `5 * Lf'.card < 3 * N` and `5 * Rf.card < 3 * N` with `Lf'.card + Rf.card = N` and `N ≤ 5`
  -- forces `N = 2` (1+1) or `N = 4` (2+2) or `N = 5` (2+3), in ALL of which `K_{Lf', Rf}` has `e = a*b ≥ N^2/5`!
  -- Wait: since `H` is maximal triangle-free, every `u ∈ Lf', v ∈ Rf` MUST be adjacent!
  have hcomplete : ∀ u ∈ Lf', ∀ v ∈ Rf, H.Adj u v := by
    intro u hu v hv
    by_contra hnotAdj
    have hne : u ≠ v := by
      intro heq; subst heq; exact (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    obtain ⟨w, huw, hvw⟩ := hRes.1.2 u v hne hnotAdj
    by_cases hwR : w ∈ R
    · exact hIndR v hv w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR⟩) hvw
    · exact hIndL' u hu w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR⟩) huw
  have hEdgeGe : Lf'.card * Rf.card ≤ H.edgeFinset.card := by
    have hinj : (Lf' ×ˢ Rf).card ≤ H.edgeFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
      · intro p hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        simpa [SimpleGraph.mem_edgeFinset] using hcomplete p.1 h1 p.2 h2
      · intro p1 hp1 p2 hp2 heq
        obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp1
        obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp2
        simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          rw [h1] at h1a
          exact (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2b).2
    simpa [Finset.card_product] using hinj
  have hE_lt : (H.edgeFinset.card : ℚ) < (Fintype.card V : ℚ) ^ 2 / 5 := hRes.2.2.1
  have hProd_lt : (Lf'.card : ℚ) * (Rf.card : ℚ) < (Fintype.card V : ℚ) ^ 2 / 5 := by
    have : ((Lf'.card * Rf.card : ℕ) : ℚ) ≤ (H.edgeFinset.card : ℚ) := by exact_mod_cast hEdgeGe
    push_cast at this
    linarith
  have hsumQ : (Lf'.card : ℚ) + (Rf.card : ℚ) = (Fintype.card V : ℚ) := by exact_mod_cast hsum
  -- From `5a < 3N`, `5b < 3N`, `a + b = N`, we have `a*b = (N^2 - (a-b)^2)/4 ≥ (N^2 - (N/5)^2)/4 = 6N^2/25 > N^2/5`!
  have hdiff : -(Fintype.card V : ℚ) / 5 < (Lf'.card : ℚ) - (Rf.card : ℚ) ∧
      (Lf'.card : ℚ) - (Rf.card : ℚ) < (Fintype.card V : ℚ) / 5 := by
    constructor <;> linarith
  have hsq : ((Lf'.card : ℚ) - (Rf.card : ℚ)) ^ 2 ≤ ((Fintype.card V : ℚ) / 5) ^ 2 := by
    nlinarith [sq_nonneg ((Lf'.card : ℚ) - (Rf.card : ℚ) - (Fintype.card V : ℚ) / 5),
      sq_nonneg ((Lf'.card : ℚ) - (Rf.card : ℚ) + (Fintype.card V : ℚ) / 5)]
  nlinarith

end Erdos23
