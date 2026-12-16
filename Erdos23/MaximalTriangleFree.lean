module

public import Erdos23.SimpleGraphCut
public import Mathlib.Tactic.Linarith

public section

namespace Erdos23

/-- A simple graph is maximal triangle-free if it is triangle-free and every
pair of distinct non-adjacent vertices has a common neighbor (so adding any
missing edge creates a triangle). -/
@[expose] def IsMaximalTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)

/-- Adding one non-edge `{u, v}` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm.symm a b h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm.symm _ _ h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless.irrefl a h := by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.loopless.irrefl a h
    · exact huv h
    · exact huv h.symm

/-- Adding a non-edge `{u, v}` whose endpoints have no common neighbor preserves
triangle-freeness. -/
theorem addEdge_triangleFree {V : Type*} (G : SimpleGraph V)
    (hTri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    {u v : V} (huv : u ≠ v) (hno : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    ∀ a b c, (addEdge G u v huv).Adj a b → (addEdge G u v huv).Adj b c →
      (addEdge G u v huv).Adj c a → False := by
  intro a b c hab hbc hca
  have hcase : ∀ x y z, (addEdge G u v huv).Adj x y → (addEdge G u v huv).Adj y z →
      (addEdge G u v huv).Adj z x → (x = u ∧ y = v) → False := by
    intro x y z _ hyz hzx ⟨rfl, rfl⟩
    rcases hyz with hyz | ⟨h1, _⟩ | ⟨_, rfl⟩
    · rcases hzx with hzx | ⟨_, h3⟩ | ⟨rfl, _⟩
      · exact hno z ⟨G.symm.symm _ _ hzx, hyz⟩
      · exact huv h3
      · exact G.loopless.irrefl _ hyz
    · exact huv h1.symm
    · rcases hzx with hzx | ⟨_, h3⟩ | ⟨h3, _⟩
      · exact G.loopless.irrefl _ hzx
      · exact huv h3
      · exact huv h3
  rcases hab with hab | h1 | h2
  · rcases hbc with hbc | h3 | h4
    · rcases hca with hca | h5 | h6
      · exact hTri a b c hab hbc hca
      · exact hcase c a b (Or.inr (Or.inl h5)) (Or.inl hab) (Or.inl hbc) h5
      · exact hcase a c b (Or.inr (Or.inl ⟨h6.2, h6.1⟩))
          ((addEdge G u v huv).symm.symm _ _ (Or.inl hbc))
          ((addEdge G u v huv).symm.symm _ _ (Or.inl hab)) ⟨h6.2, h6.1⟩
    · exact hcase b c a (Or.inr (Or.inl h3)) hca (Or.inl hab) h3
    · exact hcase c b a (Or.inr (Or.inl ⟨h4.2, h4.1⟩))
        ((addEdge G u v huv).symm.symm _ _ (Or.inl hab))
        ((addEdge G u v huv).symm.symm _ _ hca) ⟨h4.2, h4.1⟩
  · exact hcase a b c (Or.inr (Or.inl h1)) hbc hca h1
  · exact hcase b a c (Or.inr (Or.inl ⟨h2.2, h2.1⟩))
      ((addEdge G u v huv).symm.symm _ _ hca)
      ((addEdge G u v huv).symm.symm _ _ hbc) ⟨h2.2, h2.1⟩

/-- Every finite triangle-free graph extends to a maximal triangle-free
supergraph on the same vertex set. -/
theorem exists_maximalTriangleFree_supergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hTri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∃ H : SimpleGraph V, (∀ u v, G.Adj u v → H.Adj u v) ∧ IsMaximalTriangleFree H := by
  classical
  let nonEdges : SimpleGraph V → Finset (V × V) := fun F =>
    Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ¬ F.Adj p.1 p.2
  have hrec : ∀ n : ℕ, ∀ F : SimpleGraph V,
      (∀ a b c, F.Adj a b → F.Adj b c → F.Adj c a → False) →
      (nonEdges F).card = n →
      ∃ H : SimpleGraph V, (∀ u v, F.Adj u v → H.Adj u v) ∧ IsMaximalTriangleFree H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hFTri hcard
      by_cases hMax : ∀ u v, u ≠ v → ¬ F.Adj u v → ∃ w, F.Adj u w ∧ F.Adj v w
      · exact ⟨F, fun _ _ h => h, hFTri, hMax⟩
      · push Not at hMax
        obtain ⟨u, v, huv, hnotAdj, hnoCommon⟩ := hMax
        let F' := addEdge F u v huv
        have hF'Tri := addEdge_triangleFree F hFTri huv (fun w hw => hnoCommon w hw.1 hw.2)
        have hsub : nonEdges F' ⊂ nonEdges F := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro p hp
            simp only [nonEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
          · intro heq
            have hmem : (u, v) ∈ nonEdges F := by
              simp [nonEdges, huv, hnotAdj]
            rw [← heq] at hmem
            simp [nonEdges, F', addEdge] at hmem
        have hlt : (nonEdges F').card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        obtain ⟨H, hFH, hHMax⟩ := ih (nonEdges F').card hlt F' hF'Tri rfl
        exact ⟨H, fun a b hab => hFH a b (Or.inl hab), hHMax⟩
  exact hrec (nonEdges G).card G hTri rfl

/-- Any bipartizing edge deletion of a supergraph `H ≥ G` is also a bipartizing
edge deletion of `G` with the same cardinality. -/
theorem bipartizing_deletion_of_supergraph {V : Type*}
    (G H : SimpleGraph V) (hle : ∀ u v, G.Adj u v → H.Adj u v)
    (S : Finset (Sym2 V))
    (hBip : (H.deleteEdges (S : Set (Sym2 V))).IsBipartite) :
    (G.deleteEdges (S : Set (Sym2 V))).IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith] at hBip ⊢
  obtain ⟨left, right, hLR⟩ := hBip
  refine ⟨left, right, hLR.disjoint, ?_⟩
  intro u v huv
  rw [SimpleGraph.deleteEdges_adj] at huv
  exact hLR.mem_of_adj (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hle u v huv.1, huv.2⟩)

/-- Reduction of Erdős #23 to maximal triangle-free graphs (which have diameter
at most 2): if every maximal triangle-free graph on `V` admits a bipartizing
deletion of size at most `|V|^2 / 25`, then every triangle-free graph on `V`
does. -/
theorem exists_bipartizing_deletion_of_maximalTriangleFree
    {V : Type*} [Fintype V] [DecidableEq V]
    (hMaxBound : ∀ H : SimpleGraph V, IsMaximalTriangleFree H →
      ∃ S : Finset (Sym2 V), (H.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
        (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25)
    (G : SimpleGraph V)
    (hTri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  obtain ⟨H, hGH, hHMax⟩ := exists_maximalTriangleFree_supergraph G hTri
  obtain ⟨S, hHBip, hSCard⟩ := hMaxBound H hHMax
  exact ⟨S, bipartizing_deletion_of_supergraph G H hGH S hHBip, hSCard⟩

/-- Every maximal triangle-free graph has diameter at most 2: any two distinct
vertices are connected by a walk of length at most 2. -/
theorem maximalTriangleFree_exists_walk_le_two {V : Type*}
    (H : SimpleGraph V) (hMax : IsMaximalTriangleFree H) (u v : V) :
    ∃ w : H.Walk u v, w.length ≤ 2 := by
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · by_cases hadj : H.Adj u v
    · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
    · obtain ⟨x, hux, hvx⟩ := hMax.2 u v huv hadj
      exact ⟨SimpleGraph.Walk.cons hux (SimpleGraph.Walk.cons (H.symm.symm _ _ hvx) SimpleGraph.Walk.nil),
        by simp⟩

end Erdos23
