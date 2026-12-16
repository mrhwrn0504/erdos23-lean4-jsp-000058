module

public import Erdos23.ResidualReduction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Extending a bipartizing deletion of `G - v` to `G` adds at most
`deg(v) / 2` edges: placing `v` on the cheaper of the two sides gives
`2 * |S| ≤ 2 * |S'| + deg(v)`. -/
theorem exists_bipartizing_deletion_extend_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (S' : Finset (Sym2 {u : V // u ≠ v}))
    (hBip' : ((G.induce {u : V | u ≠ v}).deleteEdges
      (S' : Set (Sym2 {u : V // u ≠ v}))).IsBipartite) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      2 * (S.card : ℚ) ≤ 2 * (S'.card : ℚ) + ratDegree G v := by
  classical
  let G' : SimpleGraph {u : V // u ≠ v} := G.induce {u : V | u ≠ v}
  obtain ⟨side', hsub'⟩ :=
    exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion G' S' hBip'
  let sideT : V → Bool := fun x => if hx : x = v then true else side' ⟨x, hx⟩
  let sideF : V → Bool := fun x => if hx : x = v then false else side' ⟨x, hx⟩
  have hsum :
      directedMonoMass G (fun _ => 1) sideT + directedMonoMass G (fun _ => 1) sideF =
        2 * directedMonoMass G' (fun _ => 1) side' + 2 * ratDegree G v := by
    unfold directedMonoMass
    simp only [mul_one]
    have hsplit :
        (∑ x : V, ∑ y : V, if G.Adj x y ∧ sideT x = sideT y then (1 : ℚ) else 0) +
        (∑ x : V, ∑ y : V, if G.Adj x y ∧ sideF x = sideF y then (1 : ℚ) else 0) =
        ∑ x : V, ∑ y : V,
          ((if G.Adj x y ∧ sideT x = sideT y then (1 : ℚ) else 0) +
           (if G.Adj x y ∧ sideF x = sideF y then (1 : ℚ) else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
    rw [hsplit]
    -- Separate x = v from x ≠ v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hxv :
        (∑ y : V,
          ((if G.Adj v y ∧ sideT v = sideT y then (1 : ℚ) else 0) +
           (if G.Adj v y ∧ sideF v = sideF y then (1 : ℚ) else 0))) = ratDegree G v := by
      unfold ratDegree
      apply Finset.sum_congr rfl; intro y _
      by_cases hvy : G.Adj v y
      · have hne : y ≠ v := (G.ne_of_adj hvy).symm
        simp only [hvy, true_and, sideT, sideF, dite_true, hne, dite_false]
        cases side' ⟨y, hne⟩ <;> norm_num
      · simp [hvy]
    rw [hxv]
    -- For x ≠ v, separate y = v from y ≠ v
    have hrest :
        (∑ x ∈ Finset.univ.erase v, ∑ y : V,
          ((if G.Adj x y ∧ sideT x = sideT y then (1 : ℚ) else 0) +
           (if G.Adj x y ∧ sideF x = sideF y then (1 : ℚ) else 0))) =
        ratDegree G v +
          2 * ∑ x : {u : V // u ≠ v}, ∑ y : {u : V // u ≠ v},
            if G'.Adj x y ∧ side' x = side' y then (1 : ℚ) else 0 := by
      have hinner : ∀ x ∈ Finset.univ.erase v,
          (∑ y : V,
            ((if G.Adj x y ∧ sideT x = sideT y then (1 : ℚ) else 0) +
             (if G.Adj x y ∧ sideF x = sideF y then (1 : ℚ) else 0))) =
          (if G.Adj v x then (1 : ℚ) else 0) +
          2 * ∑ y ∈ Finset.univ.erase v,
            if G.Adj x y ∧ sideT x = sideT y then (1 : ℚ) else 0 := by
        intro x hx
        have hxv_ne : x ≠ v := (Finset.mem_erase.mp hx).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · by_cases hxv_adj : G.Adj x v
          · have hvx : G.Adj v x := G.symm.symm _ _ hxv_adj
            simp only [hxv_adj, hvx, true_and, ite_true, sideT, sideF, hxv_ne, dite_false, dite_true]
            cases side' ⟨x, hxv_ne⟩ <;> norm_num
          · have hvx : ¬ G.Adj v x := fun h => hxv_adj (G.symm.symm _ _ h)
            simp [hxv_adj, hvx]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y hy
          have hyv_ne : y ≠ v := (Finset.mem_erase.mp hy).1
          have hTF : (sideT x = sideT y) ↔ (sideF x = sideF y) := by
            simp [sideT, sideF, hxv_ne, hyv_ne]
          by_cases h : G.Adj x y ∧ sideT x = sideT y
          · have h' : G.Adj x y ∧ sideF x = sideF y := ⟨h.1, hTF.mp h.2⟩
            simp [h, h']; ring
          · have h' : ¬ (G.Adj x y ∧ sideF x = sideF y) := fun h' => h ⟨h'.1, hTF.mpr h'.2⟩
            simp [h, h']
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · unfold ratDegree
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        simp
      · congr 1
        rw [Finset.sum_subtype (p := fun u : V => u ≠ v) (Finset.univ.erase v)
          (fun u => by simp)]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_subtype (p := fun u : V => u ≠ v) (Finset.univ.erase v)
          (fun u => by simp)]
        apply Finset.sum_congr rfl; intro y _
        have hs : sideT x.val = sideT y.val ↔ side' x = side' y := by
          simp [sideT, x.property, y.property]
        by_cases h : G.Adj x.val y.val ∧ sideT x.val = sideT y.val
        · have h' : G'.Adj x y ∧ side' x = side' y := ⟨h.1, hs.mp h.2⟩
          simp [h, h']
        · have h' : ¬ (G'.Adj x y ∧ side' x = side' y) := fun h' => h ⟨h'.1, hs.mpr h'.2⟩
          simp [h, h']
    rw [hrest]
    ring
  rw [directedMonoMass_unit_eq, directedMonoMass_unit_eq, directedMonoMass_unit_eq] at hsum
  have hS' : ((uncutSubgraph G' side').edgeFinset.card : ℚ) ≤ (S'.card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub'
  have hsum_le :
      ((uncutSubgraph G sideT).edgeFinset.card : ℚ) +
        ((uncutSubgraph G sideF).edgeFinset.card : ℚ) ≤
      2 * (S'.card : ℚ) + ratDegree G v := by linarith
  by_cases hle : ((uncutSubgraph G sideT).edgeFinset.card : ℚ) ≤
      ((uncutSubgraph G sideF).edgeFinset.card : ℚ)
  · refine ⟨(uncutSubgraph G sideT).edgeFinset, ?_, by linarith⟩
    have h : (((uncutSubgraph G sideT).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G sideT).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G sideT
  · refine ⟨(uncutSubgraph G sideF).edgeFinset, ?_, by linarith⟩
    have h : (((uncutSubgraph G sideF).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G sideF).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G sideF

/-- Transporting a bipartizing deletion along a graph vertex bijection. -/
theorem bipartizing_deletion_of_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    (G : SimpleGraph V) (S : Finset (Sym2 W))
    (hBip : ((G.map e.toEmbedding).deleteEdges (S : Set (Sym2 W))).IsBipartite) :
    ∃ T : Finset (Sym2 V), (G.deleteEdges (T : Set (Sym2 V))).IsBipartite ∧ T.card ≤ S.card := by
  classical
  let T : Finset (Sym2 V) := S.image (Sym2.map e.symm)
  refine ⟨T, ?_, Finset.card_image_le⟩
  rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith] at hBip ⊢
  obtain ⟨left, right, hLR⟩ := hBip
  refine ⟨{v | e v ∈ left}, {v | e v ∈ right}, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.mp hLR.disjoint hv1 hv2
  · intro u v huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    have hmap : (G.map e.toEmbedding).Adj (e u) (e v) :=
      ⟨e.injective.ne (G.ne_of_adj huv.1), u, v, huv.1, rfl, rfl⟩
    have hnotS : s(e u, e v) ∉ (S : Set (Sym2 W)) := by
      intro hmem
      apply huv.2
      change s(u, v) ∈ T
      refine Finset.mem_image.mpr ⟨s(e u, e v), hmem, ?_⟩
      rw [Sym2.map_mk]
      simp
    exact hLR.mem_of_adj (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hmap, hnotS⟩)

/-- Strengthened minimal-counterexample reduction for Erdős #23:
by strong induction on `|V|`, it suffices to prove Erdős #23 for graphs `H` on
`Fin n` satisfying `IsResidualCore H` together with the strict positive minimum
degree lower bound `4 * n - 2 < 25 * deg(v)` for every vertex `v`. -/
theorem erdos23_of_minimal_residual_core
    (hCore : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsResidualCore H →
      (∀ v : Fin n, 4 * (n : ℚ) - 2 < 25 * ratDegree H v) →
      ∃ S : Finset (Sym2 (Fin n)),
        (H.deleteEdges (S : Set (Sym2 (Fin n)))).IsBipartite ∧
        (S.card : ℚ) ≤ (n : ℚ) ^ 2 / 25) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) →
      ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
        (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  have hFin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) →
      ∃ S : Finset (Sym2 (Fin n)), (G.deleteEdges (S : Set (Sym2 (Fin n)))).IsBipartite ∧
        (S.card : ℚ) ≤ (n : ℚ) ^ 2 / 25 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hTri
      classical
      have hres := erdos23_of_residual_core (V := Fin n) (fun H _ hRes => by
        by_cases hDeg : ∀ v : Fin n, 4 * (n : ℚ) - 2 < 25 * ratDegree H v
        · simpa only [Fintype.card_fin] using hCore n H hRes hDeg
        · push Not at hDeg
          obtain ⟨v, hv⟩ := hDeg
          have hnPos : 1 ≤ n := by
            have : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
            omega
          let W := {u : Fin n // u ≠ v}
          have hcardW : Fintype.card W = n - 1 := by
            simp [W, Fintype.card_subtype_compl]
          let eW : W ≃ Fin (n - 1) := (Fintype.equivFin W).trans (finCongr hcardW)
          let H' : SimpleGraph W := H.induce {u : Fin n | u ≠ v}
          let H'' : SimpleGraph (Fin (n - 1)) := H'.map eW.toEmbedding
          have hTri'' : ∀ a b c, H''.Adj a b → H''.Adj b c → H''.Adj c a → False := by
            intro a b c hab hbc hca
            obtain ⟨_, x1, y1, h1, hx1, hy1⟩ := hab
            obtain ⟨_, x2, y2, h2, hx2, hy2⟩ := hbc
            obtain ⟨_, x3, y3, h3, hx3, hy3⟩ := hca
            have he1 : y1 = x2 := eW.injective (hy1.trans hx2.symm)
            have he2 : y2 = x3 := eW.injective (hy2.trans hx3.symm)
            have he3 : y3 = x1 := eW.injective (hy3.trans hx1.symm)
            subst he1; subst he2; rw [he3] at h3
            exact hRes.1.1 x1.val y1.val y2.val h1 h2 h3
          obtain ⟨S'', hBip'', hCard''⟩ := ih (n - 1) (by omega) H'' hTri''
          obtain ⟨S', hBip', hCardS'⟩ := bipartizing_deletion_of_equiv eW H' S'' hBip''
          obtain ⟨S, hBip, hCardS⟩ := exists_bipartizing_deletion_extend_vertex H v S' hBip'
          refine ⟨S, hBip, ?_⟩
          have hS'le : (S'.card : ℚ) ≤ ((n - 1 : ℕ) : ℚ) ^ 2 / 25 :=
            (Nat.cast_le.mpr hCardS').trans hCard''
          have hcastSub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
            rw [Nat.cast_sub hnPos]; norm_num
          rw [hcastSub] at hS'le
          rw [Fintype.card_fin]
          nlinarith) G hTri
      simpa only [Fintype.card_fin] using hres
  intro V _ _ G hTri
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
  have hTri' : ∀ a b c, G'.Adj a b → G'.Adj b c → G'.Adj c a → False := by
    intro a b c hab hbc hca
    obtain ⟨_, x1, y1, h1, hx1, hy1⟩ := hab
    obtain ⟨_, x2, y2, h2, hx2, hy2⟩ := hbc
    obtain ⟨_, x3, y3, h3, hx3, hy3⟩ := hca
    have he1 : y1 = x2 := eV.injective (hy1.trans hx2.symm)
    have he2 : y2 = x3 := eV.injective (hy2.trans hx3.symm)
    have he3 : y3 = x1 := eV.injective (hy3.trans hx1.symm)
    subst he1; subst he2; rw [he3] at h3
    exact hTri x1 y1 y2 h1 h2 h3
  obtain ⟨S', hBip', hCard'⟩ := hFin (Fintype.card V) G' hTri'
  obtain ⟨S, hBip, hCardS⟩ := bipartizing_deletion_of_equiv eV G S' hBip'
  exact ⟨S, hBip, (Nat.cast_le.mpr hCardS).trans hCard'⟩

end Erdos23
