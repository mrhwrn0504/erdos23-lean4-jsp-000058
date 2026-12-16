module

public import Erdos23.MaximalTriangleFree
public import Erdos23.AndrasfaiErdosSos
public import Erdos23.EdgeSeededAverage
public import Mathlib.Tactic.Linarith

public section

namespace Erdos23

/-- Predicate capturing the residual core of Erdős #23 after applying all
unconditional reductions formalized in this library:
1. maximal triangle-free (hence diameter ≤ 2 and connected when nonempty),
2. mid-density edge count `2|V|^2/25 < e(H) < |V|^2/5`,
3. minimum degree `δ(H) ≤ 2|V|/5` (escaping Andrásfai–Erdős–Sós),
4. independence number `α(H) < 3|V|/5` (escaping the independent-set Mantel cut),
5. low homomorphic 4-cycle count `4 e(H) |V|^2 / 25 < 2 e(H)^2 - homC4Count H`
   (escaping the averaged edge-neighborhood seeded cut). -/
@[expose] def IsResidualCore {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  IsMaximalTriangleFree H ∧
  (2 : ℚ) * (Fintype.card V : ℚ) ^ 2 / 25 < (H.edgeFinset.card : ℚ) ∧
  (H.edgeFinset.card : ℚ) < (Fintype.card V : ℚ) ^ 2 / 5 ∧
  (∃ v : V, 5 * ratDegree H v ≤ 2 * (Fintype.card V : ℚ)) ∧
  (∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    5 * (I.card : ℚ) < 3 * (Fintype.card V : ℚ)) ∧
  4 * (H.edgeFinset.card : ℚ) * ((Fintype.card V : ℚ) ^ 2 / 25) <
    2 * (H.edgeFinset.card : ℚ) ^ 2 - homC4Count H

/-- Every nonempty maximal triangle-free graph is connected (in fact has
diameter at most 2). -/
theorem maximalTriangleFree_connected {V : Type*} [Nonempty V]
    (H : SimpleGraph V) (hMax : IsMaximalTriangleFree H) :
    H.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨w, _⟩ := maximalTriangleFree_exists_walk_le_two H hMax u v
  exact ⟨w⟩

/-- Master unconditional reduction theorem for Erdős #23:
to prove the `|V|^2 / 25` bipartizing deletion bound for ALL finite
triangle-free graphs on `V`, it suffices to prove it for graphs satisfying
`IsResidualCore H`. -/
theorem erdos23_of_residual_core {V : Type*} [Fintype V] [DecidableEq V]
    (hCore : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsResidualCore H →
      ∃ S : Finset (Sym2 V), (H.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
        (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25)
    (G : SimpleGraph V)
    (hTri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  classical
  apply exists_bipartizing_deletion_of_maximalTriangleFree _ G hTri
  intro H hMax
  by_cases hSparse : (H.edgeFinset.card : ℚ) ≤ (2 : ℚ) * (Fintype.card V : ℚ) ^ 2 / 25
  · exact exists_bipartizing_deletion_of_sparse H hSparse
  by_cases hDense : (Fintype.card V : ℚ) ^ 2 / 5 ≤ (H.edgeFinset.card : ℚ)
  · exact exists_bipartizing_deletion_of_dense H hMax.1 hDense
  by_cases hMinDeg : ∀ v : V, 2 * (Fintype.card V : ℚ) < 5 * ratDegree H v
  · exact exists_bipartizing_deletion_of_min_degree_gt_two_fifths H hMax.1 hMinDeg
  by_cases hIndep : ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) ∧
      3 * (Fintype.card V : ℚ) ≤ 5 * (I.card : ℚ)
  · obtain ⟨I, hI, hLarge⟩ := hIndep
    exact exists_bipartizing_deletion_of_large_indep_set H hMax.1 I hI hLarge
  by_cases hC4 : 2 * (H.edgeFinset.card : ℚ) ^ 2 - homC4Count H ≤
      4 * (H.edgeFinset.card : ℚ) * ((Fintype.card V : ℚ) ^ 2 / 25)
  · exact exists_bipartizing_deletion_of_homC4_bound H hMax.1 hC4
  push Not at hSparse hDense hMinDeg hIndep hC4
  exact hCore H ⟨hMax, hSparse, hDense, hMinDeg, hIndep, hC4⟩

end Erdos23
