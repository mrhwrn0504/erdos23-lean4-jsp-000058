module

public import Erdos23.NeighborhoodCut
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Extracting a subwalk between indices `i ≤ j ≤ p.length` along any graph walk. -/
theorem exists_subwalk_getVert {V : Type*} (G : SimpleGraph V) :
    ∀ {a b : V} (p : G.Walk a b) (i j : ℕ), i ≤ j → j ≤ p.length →
      ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j - i := by
  intro a b p
  induction p with
  | nil =>
    intro i j hij hj
    have hi : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi; subst hj0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons x y z hxy tail ih =>
    intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero =>
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ j' =>
        simp only [SimpleGraph.Walk.length_cons] at hj
        obtain ⟨q, hq⟩ := ih 0 j' (Nat.zero_le _) (by omega)
        have h0 : tail.getVert 0 = y := SimpleGraph.Walk.getVert_zero tail
        let q' : G.Walk x (tail.getVert j') := SimpleGraph.Walk.cons hxy (q.copy h0 rfl)
        have hlen : q'.length = j' + 1 := by
          simp only [q', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy]
          omega
        exact ⟨q', hlen⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [SimpleGraph.Walk.length_cons] at hj
        obtain ⟨q, hq⟩ := ih i' j' (by omega) (by omega)
        exact ⟨q, by simpa using hq⟩

/-- A walk of length 1 witnesses adjacency between its endpoints. -/
theorem adj_of_walk_length_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at hp
  | @cons x y z hxy tail =>
    cases tail with
    | nil => exact hxy
    | cons _ _ => simp at hp

/-- Every non-bipartite finite simple graph contains a closed walk of odd length. -/
theorem exists_odd_closed_walk_of_not_isBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hNotBip : ¬ G.IsBipartite) :
    ∃ (L : ℕ), L % 2 = 1 ∧ ∃ (v : V) (w : G.Walk v v), w.length = L := by
  classical
  -- Choose a representative vertex in each connected component
  let rep : G.ConnectedComponent → V := fun c => c.exists_rep.choose
  have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c => c.exists_rep.choose_spec
  let col : V → Bool := fun v => (G.dist (rep (G.connectedComponentMk v)) v) % 2 == 0
  have hbad : ∃ u v : V, G.Adj u v ∧ col u = col v := by
    by_contra h
    push Not at h
    apply hNotBip
    rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
    refine ⟨{v | col v = true}, {v | col v = false}, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv1 hv2
      simp only [Set.mem_ofPred_eq] at hv1 hv2
      rw [hv1] at hv2
      cases hv2
    · intro u v huv
      have hne := h u v huv
      cases hu : col u <;> cases hv : col v <;> simp_all
  obtain ⟨u, v, huv, hcol⟩ := hbad
  let c := G.connectedComponentMk u
  have hc : G.connectedComponentMk v = c := (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).symm
  let r := rep c
  have hru : G.Reachable r u := SimpleGraph.ConnectedComponent.exact (hrep c)
  have hrv : G.Reachable r v := SimpleGraph.ConnectedComponent.exact ((hrep c).trans hc.symm)
  obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hrv.exists_walk_length_eq_dist
  have hmod : G.dist r u % 2 = G.dist r v % 2 := by
    have h1 : col u = (G.dist r u % 2 == 0) := rfl
    have h2 : col v = (G.dist r v % 2 == 0) := by dsimp [col, r, c]; rw [hc]
    rw [h1, h2] at hcol
    by_cases hu0 : G.dist r u % 2 = 0 <;> by_cases hv0 : G.dist r v % 2 = 0 <;> simp_all
  let w : G.Walk r r := (p.concat huv).append q.reverse
  refine ⟨w.length, ?_, r, w, rfl⟩
  simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
    SimpleGraph.Walk.length_reverse, hp, hq]
  omega

/-- On a minimum-length odd closed walk in a triangle-free graph, no vertex can
be adjacent to three distinct vertices of the walk. -/
theorem min_odd_walk_no_three_neighbors {V : Type*} (G : SimpleGraph V)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    {v₀ : V} {w : G.Walk v₀ v₀} (hOdd : w.length % 2 = 1)
    (hMin : ∀ (u : V) (w' : G.Walk u u), w'.length % 2 = 1 → w.length ≤ w'.length)
    (x : V) {i j l : ℕ} (hij : i < j) (hjl : j < l) (hlL : l < w.length)
    (hxi : G.Adj x (w.getVert i)) (hxj : G.Adj x (w.getVert j))
    (hxl : G.Adj x (w.getVert l)) : False := by
  obtain ⟨p1, hp1⟩ := exists_subwalk_getVert G w i j (le_of_lt hij) (by omega)
  obtain ⟨p2, hp2⟩ := exists_subwalk_getVert G w j l (le_of_lt hjl) (le_of_lt hlL)
  obtain ⟨p3a, hp3a⟩ := exists_subwalk_getVert G w l w.length (le_of_lt hlL) (le_refl _)
  obtain ⟨p3b, hp3b⟩ := exists_subwalk_getVert G w 0 i (Nat.zero_le _) (by omega)
  have hL : w.getVert w.length = w.getVert 0 := by
    rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  let p3 : G.Walk (w.getVert l) (w.getVert i) := (p3a.copy rfl hL).append p3b
  have hp3 : p3.length = w.length - l + i := by
    simp [p3, hp3a, hp3b]
  have hd1_ne1 : p1.length ≠ 1 := fun h1 =>
    hTriangle x (w.getVert i) (w.getVert j) hxi (adj_of_walk_length_one p1 h1) (G.symm.symm _ _ hxj)
  have hd2_ne1 : p2.length ≠ 1 := fun h1 =>
    hTriangle x (w.getVert j) (w.getVert l) hxj (adj_of_walk_length_one p2 h1) (G.symm.symm _ _ hxl)
  have hd3_ne1 : p3.length ≠ 1 := fun h1 =>
    hTriangle x (w.getVert l) (w.getVert i) hxl (adj_of_walk_length_one p3 h1) (G.symm.symm _ _ hxi)
  have hd1_ge2 : 2 ≤ p1.length := by omega
  have hd2_ge2 : 2 ≤ p2.length := by omega
  have hd3_ge2 : 2 ≤ p3.length := by omega
  have hsum : p1.length + p2.length + p3.length = w.length := by omega
  have hcase : p1.length % 2 = 1 ∨ p2.length % 2 = 1 ∨ p3.length % 2 = 1 := by omega
  rcases hcase with h1 | h2 | h3
  · let w1 : G.Walk x x := SimpleGraph.Walk.cons hxi (p1.concat (G.symm.symm _ _ hxj))
    have hw1 : w1.length = p1.length + 2 := by simp [w1]
    have hle := hMin x w1 (by omega)
    omega
  · let w2 : G.Walk x x := SimpleGraph.Walk.cons hxj (p2.concat (G.symm.symm _ _ hxl))
    have hw2 : w2.length = p2.length + 2 := by simp [w2]
    have hle := hMin x w2 (by omega)
    omega
  · let w3 : G.Walk x x := SimpleGraph.Walk.cons hxl (p3.concat (G.symm.symm _ _ hxi))
    have hw3 : w3.length = p3.length + 2 := by simp [w3]
    have hle := hMin x w3 (by omega)
    omega

/-- The Andrásfai–Erdős–Sós theorem (1974): every triangle-free finite simple
graph with minimum degree strictly greater than `2|V|/5` is bipartite. -/
theorem andrasfai_erdos_sos_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hMinDeg : ∀ v : V, 2 * (Fintype.card V : ℚ) < 5 * ratDegree G v) :
    G.IsBipartite := by
  classical
  by_contra hNotBip
  have hex := exists_odd_closed_walk_of_not_isBipartite G hNotBip
  let L := Nat.find hex
  have hSpec := Nat.find_spec hex
  have hOdd : L % 2 = 1 := hSpec.1
  obtain ⟨v₀, w, hwLen⟩ := hSpec.2
  have hMin : ∀ (u : V) (w' : G.Walk u u), w'.length % 2 = 1 → w.length ≤ w'.length := by
    intro u w' hOdd'
    rw [hwLen]
    exact Nat.find_min' hex ⟨hOdd', u, w', rfl⟩
  -- Length of a minimum odd closed walk in a triangle-free graph is at least 5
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
  -- The vertices `w.getVert i` for `i < w.length` are pairwise distinct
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
  -- Consider the first 5 distinct vertices of the cycle
  let f : Fin 5 → V := fun m => w.getVert m.val
  have hfInj : Function.Injective f := by
    intro a b hab
    have h := hInj (by omega : a.val < w.length) (by omega : b.val < w.length) hab
    exact Fin.ext h
  -- Every vertex `x` is adjacent to at most 2 of these 5 vertices
  have hle2 : ∀ x : V,
      (∑ m : Fin 5, if G.Adj x (f m) then (1 : ℚ) else 0) ≤ 2 := by
    intro x
    let Sx : Finset (Fin 5) := Finset.univ.filter fun m => G.Adj x (f m)
    have hcard : Sx.card ≤ 2 := by
      by_contra hgt
      have h3 : 2 < Sx.card := by omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
      have hxa : G.Adj x (w.getVert a.val) := (Finset.mem_filter.mp ha).2
      have hxb : G.Adj x (w.getVert b.val) := (Finset.mem_filter.mp hb).2
      have hxc : G.Adj x (w.getVert c.val) := (Finset.mem_filter.mp hc).2
      -- Sort the three distinct indices in `Fin 5`
      have hord : ∀ (p q r : Fin 5), p ≠ q → p ≠ r → q ≠ r →
          G.Adj x (w.getVert p.val) → G.Adj x (w.getVert q.val) → G.Adj x (w.getVert r.val) →
          False := by
        intro p q r hpq hpr hqr hxp hxq hxr
        have hp_lt : p.val < w.length := by omega
        have hq_lt : q.val < w.length := by omega
        have hr_lt : r.val < w.length := by omega
        have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        have hpr' : p.val ≠ r.val := fun h => hpr (Fin.ext h)
        have hqr' : q.val ≠ r.val := fun h => hqr (Fin.ext h)
        rcases lt_or_gt_of_ne hpq' with h1 | h1
        · rcases lt_or_gt_of_ne hqr' with h2 | h2
          · exact min_odd_walk_no_three_neighbors G hTriangle (by omega) hMin x h1 h2 hr_lt hxp hxq hxr
          · rcases lt_or_gt_of_ne hpr' with h3 | h3
            · exact min_odd_walk_no_three_neighbors G hTriangle (by omega) hMin x h3 h2 hq_lt hxp hxr hxq
            · exact min_odd_walk_no_three_neighbors G hTriangle (by omega) hMin x h3 h1 hq_lt hxr hxp hxq
        · rcases lt_or_gt_of_ne hpr' with h2 | h2
          · exact min_odd_walk_no_three_neighbors G hTriangle (by omega) hMin x h1 h2 hr_lt hxq hxp hxr
          · rcases lt_or_gt_of_ne hqr' with h3 | h3
            · exact min_odd_walk_no_three_neighbors G hTriangle (by omega) hMin x h3 h2 hp_lt hxq hxr hxp
            · exact min_odd_walk_no_three_neighbors G hTriangle (by omega) hMin x h3 h1 hp_lt hxr hxq hxp
      exact hord a b c hab hac hbc hxa hxb hxc
    have hsum_eq : (∑ m : Fin 5, if G.Adj x (f m) then (1 : ℚ) else 0) = (Sx.card : ℚ) := by
      simp [Sx]
    rw [hsum_eq]
    exact_mod_cast hcard
  -- Double counting: `2|V| < ∑ m, ratDegree G (f m) ≤ 2|V|`
  have hupper : (∑ m : Fin 5, ratDegree G (f m)) ≤ 2 * (Fintype.card V : ℚ) := by
    have hswap :
        (∑ m : Fin 5, ratDegree G (f m)) =
          ∑ x : V, ∑ m : Fin 5, if G.Adj x (f m) then (1 : ℚ) else 0 := by
      unfold ratDegree
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro m _
      by_cases h : G.Adj (f m) x
      · have h' : G.Adj x (f m) := G.symm.symm _ _ h
        simp [h, h']
      · have h' : ¬ G.Adj x (f m) := fun h' => h (G.symm.symm _ _ h')
        simp [h, h']
    rw [hswap]
    calc
      (∑ x : V, ∑ m : Fin 5, if G.Adj x (f m) then (1 : ℚ) else 0) ≤
          ∑ _x : V, (2 : ℚ) := Finset.sum_le_sum fun x _ => hle2 x
      _ = 2 * (Fintype.card V : ℚ) := by simp [mul_comm]
  have hlower : 10 * (Fintype.card V : ℚ) < 5 * (∑ m : Fin 5, ratDegree G (f m)) := by
    have hlt : ∀ m ∈ (Finset.univ : Finset (Fin 5)),
        2 * (Fintype.card V : ℚ) < 5 * ratDegree G (f m) := fun m _ => hMinDeg (f m)
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 5)) hlt
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hsum_lt
    linarith
  linarith

/-- Immediate Erdős #23 corollary of Andrásfai–Erdős–Sós: any triangle-free
graph with minimum degree strictly greater than `2|V|/5` requires zero edge
deletions to be bipartite. -/
theorem exists_bipartizing_deletion_of_min_degree_gt_two_fifths
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hMinDeg : ∀ v : V, 2 * (Fintype.card V : ℚ) < 5 * ratDegree G v) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  refine ⟨∅, ?_, by simp; positivity⟩
  simpa using andrasfai_erdos_sos_bipartite G hTriangle hMinDeg

end Erdos23
