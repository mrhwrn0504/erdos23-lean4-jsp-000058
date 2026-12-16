module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0672 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1731,
  edges := [(0, 7), (0, 8), (1, 2), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 3, 2, 2, 1, 1, 3, 0, 1, 4, 4, 3, 3, 2, 2, 2, 1, 0, 3, 3, 2, 2, 1, 1, 3, 4, 3, 0, 2, 1, 1, 2, 2, 3, 4, 3, 2, 0, 1, 1, 2, 2, 2, 3, 2, 1, 1, 0, 2, 1, 1, 2, 3, 2, 1, 1, 2, 0, 1, 1, 1, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 2, 7, 5, 5, 7, 7, 0, 0, 7, 1, 1, 5, 5, 7, 7, 2, 2, 7, 2, 2, 5, 5, 7, 7, 2, 2, 7, 2, 7, 3, 5, 3, 3, 5, 5, 7, 2, 7, 5, 4, 4, 4, 5, 5, 7, 2, 7, 5, 5, 5, 3, 5, 5, 7, 2, 7, 6, 6, 3, 6, 6, 6, 7, 2, 7, 5, 5, 7, 7, 7, 0, 8, 2, 8, 5, 5, 8, 8, 0, 8],
  demands := [(1, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0672_valid : lpqSparseCertificateCheck lpqK7Order9Cert0672 = true := by
  decide +kernel

theorem lpqK7Order9Cert0672_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0672 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0672_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0672.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0672 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0672 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0672 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0672 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0672 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0672 lpqK7Order9Cert0672_semantic_valid) s

theorem lpqK7Order9Cert0672_real_primal_bound (x : Fin lpqK7Order9Cert0672.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0672 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0672 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0672 lpqK7Order9Cert0672_valid x h

def lpqK7Order9Cert0673 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1735,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 2, 2, 1, 1, 3, 0, 3, 3, 2, 1, 1, 2, 2, 4, 3, 0, 2, 1, 2, 2, 3, 3, 2, 3, 2, 0, 1, 2, 2, 1, 1, 3, 2, 1, 1, 0, 1, 1, 2, 2, 2, 1, 2, 2, 1, 0, 2, 1, 1, 2, 1, 2, 2, 1, 2, 0, 1, 1, 1, 2, 3, 1, 2, 1, 1, 0, 2, 1, 2, 3, 1, 2, 1, 1, 2, 0],
  parents := [0, 5, 4, 7, 3, 7, 7, 0, 0, 7, 1, 4, 4, 5, 1, 1, 5, 5, 7, 5, 2, 4, 2, 4, 4, 3, 3, 7, 5, 4, 3, 3, 4, 4, 3, 3, 7, 5, 4, 4, 4, 4, 4, 3, 3, 7, 5, 4, 4, 5, 5, 1, 5, 5, 7, 6, 4, 4, 6, 1, 6, 6, 6, 7, 5, 4, 7, 3, 7, 7, 7, 0, 8, 5, 4, 8, 3, 8, 8, 0, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0673_valid : lpqSparseCertificateCheck lpqK7Order9Cert0673 = true := by
  decide +kernel

theorem lpqK7Order9Cert0673_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0673 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0673_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0673.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0673 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0673 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0673 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0673 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0673 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0673 lpqK7Order9Cert0673_semantic_valid) s

theorem lpqK7Order9Cert0673_real_primal_bound (x : Fin lpqK7Order9Cert0673.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0673 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0673 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0673 lpqK7Order9Cert0673_valid x h

def lpqK7Order9Cert0674 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1741,
  edges := [(0, 6), (1, 5), (1, 8), (2, 3), (2, 8), (3, 7), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 2, 3, 1, 2, 3, 4, 0, 2, 3, 2, 1, 3, 2, 1, 4, 2, 0, 1, 2, 3, 3, 2, 1, 3, 3, 1, 0, 3, 2, 2, 1, 2, 2, 2, 2, 3, 0, 1, 1, 2, 1, 3, 1, 3, 2, 1, 0, 2, 1, 2, 1, 3, 3, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 3, 1, 1, 2, 1, 2, 2, 1, 0],
  parents := [0, 5, 8, 7, 6, 4, 0, 6, 4, 6, 1, 8, 7, 5, 1, 4, 5, 1, 6, 8, 2, 2, 8, 7, 7, 3, 2, 6, 8, 3, 3, 8, 7, 7, 3, 2, 6, 5, 8, 7, 4, 4, 4, 5, 4, 6, 5, 8, 7, 5, 5, 4, 5, 1, 6, 5, 8, 7, 6, 4, 6, 6, 4, 6, 5, 3, 7, 5, 7, 7, 7, 7, 6, 8, 8, 2, 8, 1, 4, 8, 8],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0674_valid : lpqSparseCertificateCheck lpqK7Order9Cert0674 = true := by
  decide +kernel

theorem lpqK7Order9Cert0674_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0674 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0674_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0674.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0674 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0674 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0674 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0674 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0674 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0674 lpqK7Order9Cert0674_semantic_valid) s

theorem lpqK7Order9Cert0674_real_primal_bound (x : Fin lpqK7Order9Cert0674.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0674 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0674 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0674 lpqK7Order9Cert0674_valid x h

def lpqK7Order9Cert0675 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1745,
  edges := [(0, 5), (1, 7), (1, 8), (2, 4), (2, 8), (3, 4), (3, 7), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 4, 5, 1, 2, 3, 3, 4, 0, 2, 2, 3, 3, 2, 1, 1, 4, 2, 0, 2, 1, 3, 2, 3, 1, 4, 2, 2, 0, 1, 3, 2, 1, 3, 5, 3, 1, 1, 0, 4, 3, 2, 2, 1, 3, 3, 3, 4, 0, 1, 2, 2, 2, 2, 2, 2, 3, 1, 0, 1, 1, 3, 1, 3, 1, 2, 2, 1, 0, 2, 3, 1, 1, 3, 2, 2, 1, 2, 0],
  parents := [0, 7, 8, 7, 3, 0, 5, 6, 6, 5, 1, 8, 7, 3, 6, 7, 1, 1, 5, 8, 2, 4, 2, 6, 8, 3, 2, 5, 7, 4, 3, 3, 6, 7, 3, 2, 5, 8, 4, 4, 4, 6, 8, 3, 2, 5, 7, 8, 7, 3, 5, 5, 6, 6, 5, 7, 8, 7, 3, 6, 6, 6, 6, 5, 7, 8, 7, 3, 6, 7, 7, 1, 5, 8, 8, 7, 2, 6, 8, 1, 8],
  demands := [(0, 1), (0, 2), (0, 3), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0675_valid : lpqSparseCertificateCheck lpqK7Order9Cert0675 = true := by
  decide +kernel

theorem lpqK7Order9Cert0675_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0675 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0675_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0675.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0675 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0675 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0675 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0675 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0675 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0675 lpqK7Order9Cert0675_semantic_valid) s

theorem lpqK7Order9Cert0675_real_primal_bound (x : Fin lpqK7Order9Cert0675.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0675 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0675 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0675 lpqK7Order9Cert0675_valid x h

def lpqK7Order9Cert0676 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1747,
  edges := [(0, 4), (1, 6), (1, 7), (2, 5), (2, 7), (3, 5), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 3, 1, 1, 3, 2, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 6, 5, 5, 0, 8, 8, 8, 4, 4, 1, 7, 6, 8, 3, 1, 1, 6, 4, 7, 2, 5, 8, 2, 3, 2, 5, 4, 6, 5, 3, 8, 3, 3, 2, 5, 4, 6, 5, 5, 4, 8, 8, 8, 4, 4, 7, 5, 5, 8, 5, 3, 2, 5, 4, 6, 7, 6, 8, 3, 6, 1, 6, 4, 7, 7, 6, 8, 2, 1, 7, 7, 4, 6, 5, 5, 8, 8, 8, 8, 8],
  demands := [(0, 1), (0, 2), (0, 3)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0676_valid : lpqSparseCertificateCheck lpqK7Order9Cert0676 = true := by
  decide +kernel

theorem lpqK7Order9Cert0676_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0676 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0676_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0676.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0676 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0676 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0676 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0676 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0676 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0676 lpqK7Order9Cert0676_semantic_valid) s

theorem lpqK7Order9Cert0676_real_primal_bound (x : Fin lpqK7Order9Cert0676.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0676 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0676 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0676 lpqK7Order9Cert0676_valid x h

def lpqK7Order9Cert0677 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1749,
  edges := [(0, 8), (1, 6), (1, 7), (2, 3), (2, 7), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 2, 2, 3, 3, 1, 4, 0, 2, 3, 2, 2, 1, 1, 3, 4, 2, 0, 1, 2, 2, 3, 1, 3, 3, 3, 1, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0, 1, 3, 1, 3, 1, 3, 2, 1, 1, 0, 2, 2, 3, 1, 1, 2, 1, 3, 2, 0, 2, 1, 3, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 7, 5, 8, 8, 4, 4, 0, 8, 1, 7, 5, 6, 6, 1, 1, 4, 8, 7, 2, 2, 7, 3, 5, 2, 5, 8, 7, 3, 3, 7, 3, 5, 2, 5, 8, 6, 7, 5, 4, 6, 4, 4, 4, 8, 6, 3, 5, 6, 5, 5, 2, 5, 8, 6, 7, 5, 6, 6, 6, 1, 4, 8, 7, 7, 2, 7, 6, 1, 7, 4, 8, 6, 7, 5, 8, 8, 4, 4, 8],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0677_valid : lpqSparseCertificateCheck lpqK7Order9Cert0677 = true := by
  decide +kernel

theorem lpqK7Order9Cert0677_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0677 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0677_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0677.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0677 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0677 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0677 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0677 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0677 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0677 lpqK7Order9Cert0677_semantic_valid) s

theorem lpqK7Order9Cert0677_real_primal_bound (x : Fin lpqK7Order9Cert0677.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0677 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0677 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0677 lpqK7Order9Cert0677_valid x h

def lpqK7Order9Cert0678 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1750,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 5, 4, 4, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 3, 2, 1, 1, 5, 2, 2, 0, 1, 1, 4, 3, 3, 4, 3, 1, 1, 0, 2, 3, 2, 2, 4, 1, 3, 1, 2, 0, 3, 2, 2, 1, 2, 2, 4, 3, 3, 0, 1, 1, 2, 1, 1, 3, 2, 2, 1, 0, 2, 2, 1, 1, 3, 2, 2, 1, 2, 0],
  parents := [0, 7, 7, 5, 2, 1, 0, 6, 6, 6, 1, 7, 5, 3, 1, 7, 1, 1, 6, 7, 2, 4, 2, 3, 7, 2, 2, 6, 5, 4, 3, 3, 3, 7, 2, 2, 6, 7, 4, 4, 4, 3, 7, 2, 2, 6, 5, 7, 5, 3, 5, 7, 1, 1, 6, 7, 7, 5, 2, 1, 6, 6, 6, 6, 7, 7, 5, 2, 1, 7, 7, 1, 6, 8, 8, 5, 2, 1, 8, 1, 8],
  demands := [(0, 4), (0, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0678_valid : lpqSparseCertificateCheck lpqK7Order9Cert0678 = true := by
  decide +kernel

theorem lpqK7Order9Cert0678_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0678 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0678_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0678.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0678 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0678 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0678 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0678 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0678 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0678 lpqK7Order9Cert0678_semantic_valid) s

theorem lpqK7Order9Cert0678_real_primal_bound (x : Fin lpqK7Order9Cert0678.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0678 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0678 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0678 lpqK7Order9Cert0678_valid x h

def lpqK7Order9Cert0679 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1751,
  edges := [(0, 3), (1, 7), (1, 8), (2, 6), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 1, 4, 2, 3, 3, 5, 4, 0, 2, 3, 2, 2, 3, 1, 1, 4, 2, 0, 3, 2, 2, 1, 3, 1, 1, 3, 3, 0, 3, 1, 2, 2, 4, 4, 2, 2, 3, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 3, 1, 3, 2, 1, 1, 2, 0, 2, 5, 1, 1, 4, 1, 3, 2, 2, 0],
  parents := [0, 7, 6, 0, 6, 3, 5, 5, 2, 3, 1, 8, 5, 7, 7, 4, 1, 1, 3, 8, 2, 5, 6, 6, 2, 4, 2, 3, 7, 6, 3, 6, 3, 5, 5, 2, 3, 7, 6, 5, 4, 6, 4, 4, 4, 3, 7, 6, 5, 6, 5, 5, 5, 2, 3, 8, 6, 5, 6, 6, 6, 4, 2, 3, 7, 8, 5, 7, 7, 4, 7, 1, 3, 8, 8, 5, 8, 7, 2, 1, 8],
  demands := [(0, 1), (0, 2), (0, 4), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0679_valid : lpqSparseCertificateCheck lpqK7Order9Cert0679 = true := by
  decide +kernel

theorem lpqK7Order9Cert0679_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0679 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0679_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0679.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0679 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0679 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0679 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0679 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0679 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0679 lpqK7Order9Cert0679_semantic_valid) s

theorem lpqK7Order9Cert0679_real_primal_bound (x : Fin lpqK7Order9Cert0679.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0679 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0679 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0679 lpqK7Order9Cert0679_valid x h

def lpqK7Order9Cert0680 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1752,
  edges := [(0, 7), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 7), (4, 8), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 3, 3, 3, 1, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 1, 3, 1, 3, 2, 2, 2, 2, 0, 1, 1, 3, 1, 2, 3, 3, 1, 1, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 5, 4, 7, 3, 3, 8, 0, 7, 7, 1, 6, 5, 3, 1, 1, 3, 5, 7, 6, 2, 4, 2, 3, 2, 3, 4, 7, 5, 4, 3, 3, 3, 2, 3, 4, 7, 6, 4, 4, 4, 3, 2, 3, 4, 7, 5, 6, 5, 3, 5, 1, 3, 5, 7, 6, 6, 5, 2, 1, 6, 8, 6, 7, 5, 4, 7, 3, 3, 8, 7, 7, 7, 5, 4, 4, 8, 8, 8, 8, 8],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0680_valid : lpqSparseCertificateCheck lpqK7Order9Cert0680 = true := by
  decide +kernel

theorem lpqK7Order9Cert0680_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0680 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0680_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0680.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0680 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0680 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0680 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0680 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0680 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0680 lpqK7Order9Cert0680_semantic_valid) s

theorem lpqK7Order9Cert0680_real_primal_bound (x : Fin lpqK7Order9Cert0680.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0680 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0680 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0680 lpqK7Order9Cert0680_valid x h

def lpqK7Order9Cert0681 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1759,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 7), (3, 4), (3, 8), (4, 5), (5, 6), (5, 7)],
  sideColors := [0, 0, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 2, 3, 1, 1, 2, 0, 2, 2, 3, 2, 1, 3, 1, 2, 2, 0, 4, 3, 2, 1, 1, 3, 2, 2, 4, 0, 1, 2, 3, 3, 1, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 3, 3, 1, 1, 3, 2, 1, 0, 2, 2, 1, 3, 1, 3, 2, 1, 2, 0, 2, 1, 1, 3, 1, 2, 3, 2, 2, 0],
  parents := [0, 8, 7, 8, 5, 7, 2, 0, 0, 8, 1, 6, 8, 5, 6, 1, 2, 1, 7, 6, 2, 8, 5, 6, 2, 2, 1, 8, 8, 6, 3, 3, 4, 5, 5, 3, 8, 8, 6, 4, 4, 4, 5, 5, 3, 7, 6, 6, 4, 5, 5, 5, 5, 3, 8, 6, 6, 8, 5, 6, 6, 2, 1, 7, 8, 7, 8, 5, 7, 2, 7, 0, 8, 8, 7, 8, 3, 7, 1, 0, 8],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0681_valid : lpqSparseCertificateCheck lpqK7Order9Cert0681 = true := by
  decide +kernel

theorem lpqK7Order9Cert0681_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0681 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0681_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0681.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0681 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0681 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0681 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0681 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0681 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0681 lpqK7Order9Cert0681_semantic_valid) s

theorem lpqK7Order9Cert0681_real_primal_bound (x : Fin lpqK7Order9Cert0681.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0681 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0681 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0681 lpqK7Order9Cert0681_valid x h

def lpqK7Order9Cert0682 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1760,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 5), (2, 6), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 2, 1, 2, 0, 2, 2, 3, 1, 3, 2, 1, 2, 2, 0, 4, 3, 1, 1, 2, 3, 2, 2, 4, 0, 1, 3, 3, 2, 1, 3, 3, 3, 1, 0, 2, 2, 1, 2, 3, 1, 1, 3, 2, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 3, 1, 2, 2, 2, 1, 0],
  parents := [0, 8, 6, 8, 7, 2, 0, 6, 0, 8, 1, 5, 8, 7, 1, 2, 5, 1, 6, 5, 2, 8, 7, 2, 2, 5, 1, 8, 8, 5, 3, 3, 7, 7, 4, 3, 8, 8, 5, 4, 4, 7, 7, 4, 3, 8, 5, 5, 8, 7, 5, 2, 5, 1, 6, 8, 6, 8, 7, 2, 6, 6, 0, 6, 5, 5, 4, 7, 7, 7, 7, 7, 8, 8, 6, 8, 3, 1, 0, 8, 8],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0682_valid : lpqSparseCertificateCheck lpqK7Order9Cert0682 = true := by
  decide +kernel

theorem lpqK7Order9Cert0682_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0682 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0682_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0682.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0682 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0682 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0682 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0682 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0682 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0682 lpqK7Order9Cert0682_semantic_valid) s

theorem lpqK7Order9Cert0682_real_primal_bound (x : Fin lpqK7Order9Cert0682.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0682 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0682 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0682 lpqK7Order9Cert0682_valid x h

def lpqK7Order9Cert0683 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1761,
  edges := [(0, 3), (1, 6), (1, 8), (2, 5), (2, 8), (3, 7), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 1, 4, 3, 3, 2, 3, 4, 0, 2, 3, 2, 3, 1, 2, 1, 4, 2, 0, 3, 2, 1, 3, 2, 1, 1, 3, 3, 0, 3, 2, 2, 1, 2, 4, 2, 2, 3, 0, 1, 1, 2, 1, 3, 3, 1, 2, 1, 0, 2, 1, 2, 3, 1, 3, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 3, 1, 1, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 5, 0, 5, 7, 7, 3, 7, 3, 1, 8, 7, 6, 4, 1, 6, 1, 3, 8, 2, 7, 5, 2, 4, 5, 2, 3, 6, 5, 3, 5, 7, 7, 3, 7, 3, 6, 5, 7, 4, 4, 4, 5, 4, 3, 8, 5, 7, 5, 5, 4, 5, 2, 3, 6, 8, 7, 6, 4, 6, 6, 1, 3, 6, 5, 7, 5, 7, 7, 7, 7, 3, 8, 8, 7, 8, 2, 1, 8, 8],
  demands := [(0, 1), (0, 2), (0, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0683_valid : lpqSparseCertificateCheck lpqK7Order9Cert0683 = true := by
  decide +kernel

theorem lpqK7Order9Cert0683_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0683 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0683_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0683.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0683 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0683 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0683 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0683 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0683 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0683 lpqK7Order9Cert0683_semantic_valid) s

theorem lpqK7Order9Cert0683_real_primal_bound (x : Fin lpqK7Order9Cert0683.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0683 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0683 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0683 lpqK7Order9Cert0683_valid x h

def lpqK7Order9Cert0684 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1768,
  edges := [(0, 8), (1, 5), (1, 7), (2, 4), (2, 6), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 3, 2, 3, 1, 4, 0, 3, 2, 2, 1, 2, 1, 3, 3, 3, 0, 3, 1, 2, 1, 2, 2, 2, 2, 3, 0, 2, 1, 2, 1, 1, 2, 2, 1, 2, 0, 3, 2, 1, 1, 3, 1, 2, 1, 3, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 1, 3, 1, 2, 1, 1, 2, 1, 0, 2, 1, 3, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 5, 4, 8, 8, 3, 8, 3, 0, 8, 1, 6, 5, 7, 1, 5, 1, 3, 8, 7, 2, 7, 2, 6, 2, 4, 4, 8, 5, 6, 3, 7, 3, 5, 3, 3, 8, 7, 4, 7, 4, 6, 2, 4, 4, 8, 5, 6, 5, 7, 5, 5, 1, 3, 8, 5, 6, 5, 2, 6, 6, 6, 6, 8, 7, 4, 7, 7, 1, 7, 7, 3, 8, 5, 4, 8, 8, 3, 8, 3, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0684_valid : lpqSparseCertificateCheck lpqK7Order9Cert0684 = true := by
  decide +kernel

theorem lpqK7Order9Cert0684_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0684 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0684_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0684.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0684 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0684 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0684 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0684 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0684 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0684 lpqK7Order9Cert0684_semantic_valid) s

theorem lpqK7Order9Cert0684_real_primal_bound (x : Fin lpqK7Order9Cert0684.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0684 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0684 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0684 lpqK7Order9Cert0684_valid x h

def lpqK7Order9Cert0685 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1769,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 3, 3, 3, 1, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 4, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 5, 2, 3, 2, 0, 8, 1, 7, 6, 6, 3, 1, 1, 3, 8, 7, 2, 5, 5, 2, 3, 2, 2, 8, 6, 5, 3, 5, 3, 3, 2, 3, 8, 6, 5, 5, 4, 4, 4, 4, 2, 8, 7, 5, 5, 5, 5, 3, 2, 2, 8, 6, 7, 6, 6, 3, 6, 1, 3, 8, 7, 7, 6, 7, 2, 1, 7, 2, 8, 7, 8, 8, 5, 2, 3, 2, 8],
  demands := [(0, 1), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0685_valid : lpqSparseCertificateCheck lpqK7Order9Cert0685 = true := by
  decide +kernel

theorem lpqK7Order9Cert0685_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0685 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0685_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0685.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0685 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0685 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0685 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0685 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0685 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0685 lpqK7Order9Cert0685_semantic_valid) s

theorem lpqK7Order9Cert0685_real_primal_bound (x : Fin lpqK7Order9Cert0685.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0685 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0685 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0685 lpqK7Order9Cert0685_valid x h

def lpqK7Order9Cert0686 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1770,
  edges := [(0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 3, 3, 2, 1, 4, 0, 2, 2, 3, 1, 1, 2, 3, 2, 2, 0, 2, 1, 3, 1, 2, 1, 2, 2, 2, 0, 1, 1, 3, 2, 1, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 3, 1, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 3, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 6, 8, 8, 2, 3, 2, 8, 0, 8, 1, 6, 5, 3, 1, 1, 5, 3, 8, 6, 2, 4, 2, 3, 2, 4, 2, 8, 5, 4, 3, 3, 3, 2, 4, 3, 8, 6, 4, 4, 4, 3, 2, 4, 2, 8, 5, 6, 5, 3, 5, 1, 5, 3, 8, 6, 6, 5, 2, 1, 6, 6, 2, 8, 5, 4, 4, 7, 7, 7, 7, 7, 8, 6, 8, 8, 2, 3, 2, 8, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0686_valid : lpqSparseCertificateCheck lpqK7Order9Cert0686 = true := by
  decide +kernel

theorem lpqK7Order9Cert0686_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0686 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0686_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0686.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0686 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0686 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0686 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0686 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0686 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0686 lpqK7Order9Cert0686_semantic_valid) s

theorem lpqK7Order9Cert0686_real_primal_bound (x : Fin lpqK7Order9Cert0686.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0686 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0686 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0686 lpqK7Order9Cert0686_valid x h

def lpqK7Order9Cert0687 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1773,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 3, 2, 1, 1, 2, 0, 2, 3, 2, 1, 2, 3, 1, 2, 2, 0, 3, 2, 1, 2, 1, 3, 3, 3, 3, 0, 1, 2, 1, 2, 2, 2, 2, 2, 1, 0, 3, 2, 1, 1, 3, 1, 1, 2, 3, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 3, 1, 2, 1, 2, 1, 0, 2, 1, 1, 3, 2, 1, 2, 1, 2, 0],
  parents := [0, 8, 7, 4, 7, 2, 7, 0, 0, 8, 1, 5, 6, 8, 1, 5, 2, 1, 7, 5, 2, 6, 7, 2, 5, 2, 1, 7, 8, 7, 3, 3, 6, 3, 4, 4, 7, 8, 7, 4, 4, 6, 3, 4, 4, 8, 5, 5, 6, 8, 5, 5, 2, 1, 7, 5, 5, 6, 3, 6, 6, 6, 6, 7, 8, 7, 4, 7, 2, 7, 7, 0, 8, 8, 7, 4, 8, 1, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0687_valid : lpqSparseCertificateCheck lpqK7Order9Cert0687 = true := by
  decide +kernel

theorem lpqK7Order9Cert0687_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0687 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0687_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0687.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0687 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0687 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0687 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0687 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0687 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0687 lpqK7Order9Cert0687_semantic_valid) s

theorem lpqK7Order9Cert0687_real_primal_bound (x : Fin lpqK7Order9Cert0687.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0687 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0687 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0687 lpqK7Order9Cert0687_valid x h

def lpqK7Order9Cert0688 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1783,
  edges := [(0, 7), (0, 8), (1, 6), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 2, 3, 1, 1, 4, 0, 2, 4, 3, 2, 1, 3, 3, 2, 2, 0, 2, 3, 2, 1, 1, 1, 2, 4, 2, 0, 1, 2, 3, 1, 1, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 3, 1, 1, 3, 2, 1, 0, 2, 2, 1, 3, 1, 1, 2, 1, 2, 0, 2, 1, 3, 1, 1, 2, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 3, 7, 2, 0, 0, 7, 1, 6, 7, 5, 6, 1, 2, 2, 7, 6, 2, 7, 5, 6, 2, 2, 2, 7, 6, 7, 3, 3, 4, 5, 3, 3, 7, 6, 7, 4, 4, 4, 5, 3, 3, 7, 6, 6, 4, 5, 5, 5, 5, 5, 7, 6, 6, 7, 5, 6, 6, 2, 2, 7, 6, 7, 7, 3, 7, 2, 7, 0, 8, 6, 8, 8, 3, 8, 2, 0, 8],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0688_valid : lpqSparseCertificateCheck lpqK7Order9Cert0688 = true := by
  decide +kernel

theorem lpqK7Order9Cert0688_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0688 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0688_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0688.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0688 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0688 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0688 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0688 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0688 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0688 lpqK7Order9Cert0688_semantic_valid) s

theorem lpqK7Order9Cert0688_real_primal_bound (x : Fin lpqK7Order9Cert0688.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0688 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0688 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0688 lpqK7Order9Cert0688_valid x h

def lpqK7Order9Cert0689 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1785,
  edges := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 3, 1, 2, 2, 2, 3, 0, 2, 3, 2, 2, 1, 1, 1, 3, 2, 0, 1, 2, 2, 1, 3, 3, 4, 3, 1, 0, 1, 3, 2, 2, 2, 3, 2, 2, 1, 0, 2, 1, 1, 1, 1, 2, 2, 3, 2, 0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 6, 2, 6, 0, 5, 5, 5, 5, 1, 6, 2, 6, 6, 1, 1, 1, 5, 6, 2, 2, 3, 6, 2, 4, 4, 5, 6, 3, 3, 3, 6, 2, 4, 4, 5, 6, 3, 4, 4, 6, 4, 4, 4, 5, 6, 6, 2, 6, 5, 5, 5, 5, 5, 6, 6, 2, 6, 6, 6, 1, 1, 5, 7, 6, 4, 7, 7, 1, 7, 1, 5, 8, 6, 4, 8, 8, 1, 1, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0689_valid : lpqSparseCertificateCheck lpqK7Order9Cert0689 = true := by
  decide +kernel

theorem lpqK7Order9Cert0689_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0689 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0689_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0689.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0689 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0689 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0689 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0689 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0689 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0689 lpqK7Order9Cert0689_semantic_valid) s

theorem lpqK7Order9Cert0689_real_primal_bound (x : Fin lpqK7Order9Cert0689.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0689 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0689 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0689 lpqK7Order9Cert0689_valid x h

def lpqK7Order9Cert0690 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1786,
  edges := [(0, 6), (1, 5), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 3, 1, 2, 3, 4, 0, 2, 2, 3, 1, 3, 2, 1, 2, 2, 0, 2, 1, 3, 1, 2, 1, 4, 2, 2, 0, 1, 1, 3, 2, 1, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 3, 1, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 8, 6, 4, 2, 7, 0, 6, 2, 6, 1, 8, 5, 3, 1, 7, 5, 1, 6, 8, 2, 4, 2, 3, 2, 4, 2, 6, 5, 4, 3, 3, 3, 2, 4, 3, 6, 8, 4, 4, 4, 3, 2, 4, 2, 6, 5, 8, 5, 3, 5, 7, 5, 1, 6, 8, 6, 4, 2, 7, 6, 6, 2, 6, 5, 4, 4, 7, 7, 7, 7, 7, 6, 8, 8, 8, 2, 1, 2, 8, 8],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0690_valid : lpqSparseCertificateCheck lpqK7Order9Cert0690 = true := by
  decide +kernel

theorem lpqK7Order9Cert0690_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0690 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0690_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0690.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0690 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0690 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0690 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0690 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0690 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0690 lpqK7Order9Cert0690_semantic_valid) s

theorem lpqK7Order9Cert0690_real_primal_bound (x : Fin lpqK7Order9Cert0690.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0690 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0690 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0690 lpqK7Order9Cert0690_valid x h

def lpqK7Order9Cert0691 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1787,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 3), (2, 7), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 3, 2, 1, 1, 2, 0, 4, 3, 2, 1, 2, 3, 1, 2, 4, 0, 1, 2, 3, 2, 1, 3, 3, 3, 1, 0, 3, 2, 1, 2, 2, 2, 2, 2, 3, 0, 1, 2, 1, 1, 3, 1, 3, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 3, 1, 2, 1, 2, 1, 0, 2, 1, 1, 3, 2, 1, 2, 1, 2, 0],
  parents := [0, 8, 7, 2, 7, 4, 7, 0, 0, 8, 1, 7, 6, 5, 1, 5, 4, 1, 7, 5, 2, 2, 7, 6, 3, 2, 6, 7, 5, 3, 3, 7, 6, 3, 2, 6, 7, 5, 7, 6, 4, 4, 5, 4, 4, 8, 5, 7, 6, 5, 5, 5, 4, 1, 7, 5, 3, 6, 5, 6, 6, 6, 6, 7, 8, 7, 2, 7, 4, 7, 7, 0, 8, 8, 7, 6, 8, 1, 8, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0691_valid : lpqSparseCertificateCheck lpqK7Order9Cert0691 = true := by
  decide +kernel

theorem lpqK7Order9Cert0691_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0691 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0691_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0691.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0691 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0691 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0691 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0691 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0691 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0691 lpqK7Order9Cert0691_semantic_valid) s

theorem lpqK7Order9Cert0691_real_primal_bound (x : Fin lpqK7Order9Cert0691.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0691 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0691 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0691 lpqK7Order9Cert0691_valid x h

def lpqK7Order9Cert0692 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1788,
  edges := [(0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 2, 2, 1, 1, 4, 0, 3, 1, 2, 4, 4, 3, 3, 3, 3, 0, 2, 1, 1, 1, 2, 2, 3, 1, 2, 0, 1, 3, 3, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 2, 4, 1, 3, 2, 0, 2, 1, 1, 2, 4, 1, 3, 2, 2, 0, 1, 1, 1, 3, 2, 2, 1, 1, 1, 0, 2, 1, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 3, 4, 4, 7, 7, 7, 0, 0, 7, 1, 4, 1, 3, 2, 2, 4, 4, 7, 3, 2, 4, 2, 2, 2, 4, 4, 7, 3, 4, 3, 3, 2, 2, 4, 4, 7, 3, 4, 4, 4, 2, 2, 4, 4, 7, 3, 5, 4, 2, 5, 2, 5, 5, 7, 3, 6, 4, 2, 2, 6, 6, 6, 7, 3, 4, 4, 7, 7, 7, 7, 0, 8, 3, 4, 4, 8, 8, 8, 0, 8],
  demands := [(0, 1), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0692_valid : lpqSparseCertificateCheck lpqK7Order9Cert0692 = true := by
  decide +kernel

theorem lpqK7Order9Cert0692_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0692 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0692_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0692.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0692 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0692 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0692 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0692 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0692 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0692 lpqK7Order9Cert0692_semantic_valid) s

theorem lpqK7Order9Cert0692_real_primal_bound (x : Fin lpqK7Order9Cert0692.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0692 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0692 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0692 lpqK7Order9Cert0692_valid x h

def lpqK7Order9Cert0693 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1789,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 3, 2, 2, 1, 1, 4, 0, 4, 3, 1, 2, 2, 3, 3, 2, 4, 0, 1, 3, 2, 2, 1, 1, 3, 3, 1, 0, 2, 1, 1, 2, 2, 3, 1, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0, 1, 1, 1, 3, 1, 2, 2, 1, 1, 0, 2, 1, 3, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 4, 7, 2, 5, 7, 7, 0, 0, 7, 1, 3, 5, 1, 4, 4, 5, 5, 7, 4, 2, 2, 5, 3, 3, 2, 2, 7, 4, 3, 3, 5, 3, 3, 2, 2, 7, 4, 3, 5, 4, 4, 4, 5, 5, 7, 4, 3, 5, 5, 5, 3, 5, 5, 7, 4, 3, 6, 6, 3, 6, 6, 6, 7, 4, 7, 2, 5, 7, 7, 7, 0, 8, 4, 8, 2, 5, 8, 8, 0, 8],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0693_valid : lpqSparseCertificateCheck lpqK7Order9Cert0693 = true := by
  decide +kernel

theorem lpqK7Order9Cert0693_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0693 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0693_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0693.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0693 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0693 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0693 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0693 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0693 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0693 lpqK7Order9Cert0693_semantic_valid) s

theorem lpqK7Order9Cert0693_real_primal_bound (x : Fin lpqK7Order9Cert0693.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0693 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0693 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0693 lpqK7Order9Cert0693_valid x h

def lpqK7Order9Cert0694 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1803,
  edges := [(0, 6), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 6, 6, 3, 0, 1, 1, 6, 1, 7, 6, 6, 3, 1, 1, 1, 6, 7, 2, 5, 5, 2, 3, 2, 2, 6, 6, 5, 3, 5, 3, 3, 2, 2, 6, 6, 5, 5, 4, 4, 4, 4, 4, 6, 7, 5, 5, 5, 5, 3, 2, 2, 6, 6, 7, 6, 6, 3, 6, 1, 1, 6, 7, 7, 6, 7, 2, 1, 7, 1, 6, 8, 8, 6, 8, 2, 1, 1, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0694_valid : lpqSparseCertificateCheck lpqK7Order9Cert0694 = true := by
  decide +kernel

theorem lpqK7Order9Cert0694_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0694 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0694_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0694.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0694 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0694 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0694 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0694 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0694 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0694 lpqK7Order9Cert0694_semantic_valid) s

theorem lpqK7Order9Cert0694_real_primal_bound (x : Fin lpqK7Order9Cert0694.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0694 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0694 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0694 lpqK7Order9Cert0694_valid x h

def lpqK7Order9Cert0695 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1804,
  edges := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 2, 1, 1, 3, 3, 3, 0, 3, 1, 1, 2, 2, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 1, 2, 1, 2, 0, 2, 3, 1, 1, 1, 2, 1, 2, 2, 0, 1, 1, 3, 3, 1, 2, 1, 3, 1, 0, 2, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 2, 3, 2, 1, 1, 3, 2, 2, 0, 2, 3, 2, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 4, 5, 6, 5, 0, 0, 2, 2, 6, 1, 6, 1, 1, 4, 3, 3, 3, 5, 4, 2, 6, 5, 2, 2, 2, 2, 6, 3, 6, 3, 1, 4, 3, 3, 3, 5, 4, 5, 1, 4, 4, 4, 3, 3, 5, 4, 5, 6, 5, 5, 0, 2, 2, 6, 3, 6, 6, 6, 0, 6, 2, 2, 5, 3, 7, 7, 5, 2, 2, 7, 2, 5, 3, 8, 8, 5, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0695_valid : lpqSparseCertificateCheck lpqK7Order9Cert0695 = true := by
  decide +kernel

theorem lpqK7Order9Cert0695_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0695 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0695_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0695.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0695 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0695 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0695 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0695 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0695 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0695 lpqK7Order9Cert0695_semantic_valid) s

theorem lpqK7Order9Cert0695_real_primal_bound (x : Fin lpqK7Order9Cert0695.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0695 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0695 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0695 lpqK7Order9Cert0695_valid x h

def lpqK7Order9Cert0696 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1811,
  edges := [(0, 4), (1, 2), (1, 7), (1, 8), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 1, 2, 2, 3, 3, 4, 0, 1, 2, 3, 2, 2, 1, 1, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 3, 1, 2, 1, 2, 1, 1, 0, 2, 3, 1, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 2, 3, 4, 0, 4, 4, 3, 3, 4, 1, 1, 2, 3, 7, 7, 1, 1, 4, 2, 2, 2, 3, 7, 7, 1, 1, 4, 2, 3, 3, 3, 4, 4, 3, 3, 4, 2, 3, 4, 4, 4, 4, 3, 3, 4, 7, 3, 4, 5, 5, 4, 5, 5, 4, 7, 3, 4, 6, 4, 6, 6, 6, 4, 7, 1, 7, 3, 7, 7, 7, 1, 4, 8, 1, 8, 3, 8, 8, 1, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0696_valid : lpqSparseCertificateCheck lpqK7Order9Cert0696 = true := by
  decide +kernel

theorem lpqK7Order9Cert0696_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0696 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0696_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0696.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0696 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0696 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0696 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0696 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0696 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0696 lpqK7Order9Cert0696_semantic_valid) s

theorem lpqK7Order9Cert0696_real_primal_bound (x : Fin lpqK7Order9Cert0696.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0696 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0696 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0696 lpqK7Order9Cert0696_valid x h

def lpqK7Order9Cert0697 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1819,
  edges := [(0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 2, 3, 1, 2, 0, 2, 2, 3, 1, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 4, 2, 2, 0, 1, 1, 2, 1, 3, 3, 3, 1, 1, 0, 2, 1, 2, 2, 3, 1, 3, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 3, 1, 1, 1, 2, 2, 1, 0, 2, 1, 1, 1, 3, 2, 2, 1, 2, 0],
  parents := [0, 8, 8, 5, 2, 1, 8, 1, 0, 8, 1, 7, 5, 3, 1, 5, 1, 1, 8, 7, 2, 4, 2, 3, 4, 2, 2, 8, 5, 4, 3, 3, 3, 4, 3, 2, 8, 7, 4, 4, 4, 3, 4, 2, 2, 8, 5, 7, 5, 3, 5, 5, 1, 1, 8, 5, 4, 4, 6, 6, 6, 6, 6, 8, 7, 7, 7, 2, 1, 7, 7, 1, 8, 8, 8, 5, 2, 1, 8, 1, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0697_valid : lpqSparseCertificateCheck lpqK7Order9Cert0697 = true := by
  decide +kernel

theorem lpqK7Order9Cert0697_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0697 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0697_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0697.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0697 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0697 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0697 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0697 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0697 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0697 lpqK7Order9Cert0697_semantic_valid) s

theorem lpqK7Order9Cert0697_real_primal_bound (x : Fin lpqK7Order9Cert0697.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0697 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0697 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0697 lpqK7Order9Cert0697_valid x h

def lpqK7Order9Cert0698 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1820,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 2, 3, 1, 1, 2, 0, 3, 2, 2, 2, 1, 3, 1, 3, 3, 0, 3, 1, 1, 2, 2, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0, 2, 1, 1, 3, 2, 2, 1, 2, 2, 0, 1, 1, 1, 3, 1, 2, 1, 1, 1, 0, 2, 2, 1, 3, 2, 1, 1, 1, 2, 0, 2, 1, 1, 2, 1, 3, 1, 2, 2, 0],
  parents := [0, 8, 4, 7, 7, 7, 3, 0, 0, 8, 1, 4, 6, 6, 6, 1, 3, 1, 7, 6, 2, 6, 2, 2, 4, 4, 5, 7, 6, 4, 3, 6, 6, 3, 3, 3, 7, 6, 4, 6, 4, 2, 4, 4, 5, 7, 6, 5, 6, 2, 5, 5, 5, 5, 8, 6, 4, 6, 6, 6, 6, 3, 1, 7, 8, 4, 7, 7, 7, 3, 7, 0, 8, 8, 5, 8, 7, 8, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0698_valid : lpqSparseCertificateCheck lpqK7Order9Cert0698 = true := by
  decide +kernel

theorem lpqK7Order9Cert0698_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0698 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0698_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0698.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0698 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0698 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0698 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0698 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0698 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0698 lpqK7Order9Cert0698_semantic_valid) s

theorem lpqK7Order9Cert0698_real_primal_bound (x : Fin lpqK7Order9Cert0698.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0698 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0698 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0698 lpqK7Order9Cert0698_valid x h

def lpqK7Order9Cert0699 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1827,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 1, 2, 2, 3, 3, 2, 0, 2, 3, 1, 2, 2, 1, 1, 4, 2, 0, 1, 3, 2, 2, 1, 1, 3, 3, 1, 0, 2, 1, 1, 2, 2, 1, 1, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0, 1, 1, 3, 1, 1, 2, 2, 1, 1, 0, 2, 3, 1, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 4, 7, 5, 0, 4, 4, 1, 1, 4, 1, 7, 5, 1, 4, 4, 1, 1, 4, 7, 2, 2, 5, 3, 3, 2, 2, 4, 7, 3, 3, 5, 3, 3, 2, 2, 4, 4, 7, 5, 4, 4, 4, 1, 1, 4, 4, 3, 5, 5, 5, 3, 5, 5, 4, 4, 3, 6, 6, 3, 6, 6, 6, 4, 7, 7, 2, 1, 7, 7, 7, 1, 4, 8, 8, 2, 1, 8, 8, 1, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0699_valid : lpqSparseCertificateCheck lpqK7Order9Cert0699 = true := by
  decide +kernel

theorem lpqK7Order9Cert0699_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0699 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0699_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0699.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0699 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0699 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0699 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0699 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0699 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0699 lpqK7Order9Cert0699_semantic_valid) s

theorem lpqK7Order9Cert0699_real_primal_bound (x : Fin lpqK7Order9Cert0699.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0699 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0699 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0699 lpqK7Order9Cert0699_valid x h

def lpqK7Order9Cert0700 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1833,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 4, 4, 3, 3, 2, 0, 3, 2, 1, 2, 2, 1, 1, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 3, 3, 2, 2, 4, 2, 1, 2, 3, 0, 2, 1, 1, 4, 2, 1, 2, 3, 2, 0, 1, 1, 3, 1, 2, 1, 2, 1, 1, 0, 2, 3, 1, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 4, 3, 4, 0, 7, 7, 1, 1, 4, 1, 3, 4, 1, 7, 7, 1, 1, 4, 4, 2, 2, 3, 2, 2, 3, 3, 4, 4, 3, 3, 3, 2, 2, 3, 3, 4, 4, 3, 4, 4, 7, 7, 1, 1, 4, 7, 5, 2, 3, 5, 2, 5, 5, 4, 7, 6, 2, 3, 2, 6, 6, 6, 4, 7, 3, 7, 1, 7, 7, 7, 1, 4, 8, 3, 8, 1, 8, 8, 1, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0700_valid : lpqSparseCertificateCheck lpqK7Order9Cert0700 = true := by
  decide +kernel

theorem lpqK7Order9Cert0700_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0700 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0700_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0700.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0700 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0700 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0700 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0700 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0700 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0700 lpqK7Order9Cert0700_semantic_valid) s

theorem lpqK7Order9Cert0700_real_primal_bound (x : Fin lpqK7Order9Cert0700.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0700 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0700 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0700 lpqK7Order9Cert0700_valid x h

def lpqK7Order9Cert0701 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1835,
  edges := [(0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 2, 1, 1, 4, 0, 1, 2, 1, 2, 2, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 1, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 2, 3, 7, 3, 7, 7, 0, 0, 7, 1, 1, 2, 1, 4, 4, 3, 3, 7, 2, 2, 2, 1, 4, 4, 3, 3, 7, 2, 3, 3, 3, 4, 4, 3, 3, 7, 4, 1, 4, 4, 4, 4, 3, 3, 7, 4, 1, 4, 5, 5, 4, 5, 5, 7, 4, 1, 4, 6, 4, 6, 6, 6, 7, 2, 3, 7, 3, 7, 7, 7, 0, 8, 2, 3, 8, 3, 8, 8, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0701_valid : lpqSparseCertificateCheck lpqK7Order9Cert0701 = true := by
  decide +kernel

theorem lpqK7Order9Cert0701_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0701 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0701_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0701.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0701 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0701 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0701 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0701 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0701 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0701 lpqK7Order9Cert0701_semantic_valid) s

theorem lpqK7Order9Cert0701_real_primal_bound (x : Fin lpqK7Order9Cert0701.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0701 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0701 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0701 lpqK7Order9Cert0701_valid x h

def lpqK7Order9Cert0702 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1836,
  edges := [(0, 2), (1, 2), (1, 6), (1, 7), (1, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 4, 4, 4, 3, 3, 3, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 3, 3, 3, 2, 2, 2, 4, 2, 3, 0, 2, 2, 1, 1, 1, 4, 2, 3, 2, 0, 2, 1, 1, 1, 4, 2, 3, 2, 2, 0, 1, 1, 1, 3, 1, 2, 1, 1, 1, 0, 2, 2, 3, 1, 2, 1, 1, 1, 2, 0, 2, 3, 1, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 2, 0, 6, 6, 6, 1, 1, 1, 2, 1, 1, 6, 6, 6, 1, 1, 1, 2, 2, 2, 6, 6, 6, 1, 1, 1, 2, 6, 1, 3, 6, 6, 3, 3, 3, 2, 6, 1, 6, 4, 6, 4, 4, 4, 2, 6, 1, 6, 6, 5, 5, 5, 5, 2, 6, 1, 6, 6, 6, 6, 1, 1, 2, 7, 1, 7, 7, 7, 1, 7, 1, 2, 8, 1, 8, 8, 8, 1, 1, 8],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0702_valid : lpqSparseCertificateCheck lpqK7Order9Cert0702 = true := by
  decide +kernel

theorem lpqK7Order9Cert0702_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0702 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0702_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0702.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0702 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0702 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0702 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0702 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0702 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0702 lpqK7Order9Cert0702_semantic_valid) s

theorem lpqK7Order9Cert0702_real_primal_bound (x : Fin lpqK7Order9Cert0702.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0702 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0702 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0702 lpqK7Order9Cert0702_valid x h

def lpqK7Order9Cert0703 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1837,
  edges := [(0, 1), (1, 4), (1, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 4, 4, 2, 2, 3, 3, 3, 1, 0, 3, 3, 1, 1, 2, 2, 2, 4, 3, 0, 2, 2, 2, 1, 1, 1, 4, 3, 2, 0, 2, 2, 1, 1, 1, 2, 1, 2, 2, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2, 0, 1, 1, 1, 3, 2, 1, 1, 1, 1, 0, 2, 2, 3, 2, 1, 1, 1, 1, 2, 0, 2, 3, 2, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 0, 6, 6, 1, 1, 4, 4, 4, 1, 1, 6, 6, 1, 1, 4, 4, 4, 1, 4, 2, 6, 6, 6, 2, 2, 2, 1, 4, 6, 3, 6, 6, 3, 3, 3, 1, 4, 6, 6, 4, 1, 4, 4, 4, 1, 5, 6, 6, 1, 5, 5, 5, 5, 1, 4, 6, 6, 6, 6, 6, 2, 2, 1, 4, 7, 7, 7, 7, 2, 7, 2, 1, 4, 8, 8, 8, 8, 2, 2, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0703_valid : lpqSparseCertificateCheck lpqK7Order9Cert0703 = true := by
  decide +kernel

theorem lpqK7Order9Cert0703_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0703 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0703_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0703.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0703 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0703 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0703 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0703 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0703 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0703 lpqK7Order9Cert0703_semantic_valid) s

theorem lpqK7Order9Cert0703_real_primal_bound (x : Fin lpqK7Order9Cert0703.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0703 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0703 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0703 lpqK7Order9Cert0703_valid x h

def lpqK7Order9Cert0704 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1839,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 2, 1, 1, 1, 4, 0, 1, 2, 2, 2, 3, 3, 3, 3, 1, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1, 2, 2, 1, 2, 2, 0, 1, 1, 1, 1, 3, 2, 1, 1, 1, 0, 2, 2, 1, 3, 2, 1, 1, 1, 2, 0, 2, 1, 3, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 6, 6, 6, 0, 0, 0, 6, 1, 1, 2, 2, 2, 3, 3, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 6, 2, 3, 3, 2, 2, 3, 3, 3, 6, 2, 4, 2, 4, 2, 4, 4, 4, 6, 2, 5, 2, 2, 5, 5, 5, 5, 6, 2, 3, 6, 6, 6, 6, 0, 0, 7, 2, 3, 7, 7, 7, 0, 7, 0, 8, 2, 3, 8, 8, 8, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0704_valid : lpqSparseCertificateCheck lpqK7Order9Cert0704 = true := by
  decide +kernel

theorem lpqK7Order9Cert0704_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0704 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0704_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0704.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0704 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0704 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0704 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0704 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0704 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0704 lpqK7Order9Cert0704_semantic_valid) s

theorem lpqK7Order9Cert0704_real_primal_bound (x : Fin lpqK7Order9Cert0704.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0704 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0704 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0704 lpqK7Order9Cert0704_valid x h

def lpqK7Order9Cert0705 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1842,
  edges := [(0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 5, 4, 4, 1, 1, 2, 0, 1, 3, 3, 2, 2, 1, 1, 3, 1, 0, 2, 2, 1, 1, 2, 2, 5, 3, 2, 0, 2, 1, 1, 4, 4, 5, 3, 2, 2, 0, 1, 1, 4, 4, 4, 2, 1, 1, 1, 0, 2, 3, 3, 4, 2, 1, 1, 1, 2, 0, 3, 3, 1, 1, 2, 4, 4, 3, 3, 0, 2, 1, 1, 2, 4, 4, 3, 3, 2, 0],
  parents := [0, 7, 1, 5, 5, 2, 2, 0, 0, 7, 1, 1, 5, 5, 2, 2, 1, 1, 7, 2, 2, 5, 5, 2, 2, 1, 1, 7, 2, 5, 3, 5, 3, 3, 1, 1, 7, 2, 5, 5, 4, 4, 4, 1, 1, 7, 2, 5, 5, 5, 5, 2, 1, 1, 7, 2, 6, 6, 6, 2, 6, 1, 1, 7, 7, 1, 5, 5, 2, 2, 7, 0, 8, 8, 1, 5, 5, 2, 2, 0, 8],
  demands := [(0, 5), (0, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(62, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0705_valid : lpqSparseCertificateCheck lpqK7Order9Cert0705 = true := by
  decide +kernel

theorem lpqK7Order9Cert0705_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0705 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0705_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0705.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0705 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0705 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0705 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0705 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0705 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0705 lpqK7Order9Cert0705_semantic_valid) s

theorem lpqK7Order9Cert0705_real_primal_bound (x : Fin lpqK7Order9Cert0705.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0705 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0705 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0705 lpqK7Order9Cert0705_valid x h

def lpqK7Order9Cert0706 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1843,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 3, 3, 1, 1, 2, 2, 0, 4, 4, 3, 3, 1, 1, 2, 4, 4, 0, 2, 1, 1, 3, 3, 2, 4, 4, 2, 0, 1, 1, 3, 3, 1, 3, 3, 1, 1, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 7, 7, 5, 5, 0, 0, 0, 0, 7, 1, 7, 5, 5, 0, 0, 1, 1, 7, 7, 2, 5, 5, 0, 0, 2, 2, 5, 7, 7, 3, 5, 3, 3, 0, 0, 5, 7, 7, 5, 4, 4, 4, 0, 0, 5, 7, 7, 5, 5, 5, 0, 0, 0, 6, 7, 7, 6, 6, 0, 6, 0, 0, 7, 7, 7, 5, 5, 0, 0, 7, 0, 8, 8, 8, 5, 5, 0, 0, 0, 8],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0706_valid : lpqSparseCertificateCheck lpqK7Order9Cert0706 = true := by
  decide +kernel

theorem lpqK7Order9Cert0706_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0706 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0706_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0706.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0706 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0706 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0706 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0706 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0706 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0706 lpqK7Order9Cert0706_semantic_valid) s

theorem lpqK7Order9Cert0706_real_primal_bound (x : Fin lpqK7Order9Cert0706.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0706 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0706 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0706 lpqK7Order9Cert0706_valid x h

def lpqK7Order9Cert0707 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1844,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 4, 1, 1, 2, 0, 2, 3, 1, 2, 2, 1, 1, 2, 2, 0, 1, 3, 2, 2, 1, 1, 3, 3, 1, 0, 2, 1, 1, 2, 2, 3, 1, 3, 2, 0, 1, 1, 2, 2, 4, 2, 2, 1, 1, 0, 2, 3, 3, 4, 2, 2, 1, 1, 2, 0, 3, 3, 1, 1, 1, 2, 2, 3, 3, 0, 2, 1, 1, 1, 2, 2, 3, 3, 2, 0],
  parents := [0, 7, 7, 2, 1, 4, 4, 0, 0, 7, 1, 7, 5, 1, 4, 4, 1, 1, 7, 7, 2, 2, 5, 3, 3, 2, 2, 7, 7, 3, 3, 5, 3, 3, 2, 2, 7, 4, 7, 5, 4, 4, 4, 1, 1, 7, 4, 3, 5, 5, 5, 3, 2, 2, 7, 4, 3, 6, 6, 3, 6, 2, 2, 7, 7, 7, 2, 1, 4, 4, 7, 0, 8, 8, 8, 2, 1, 4, 4, 0, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0707_valid : lpqSparseCertificateCheck lpqK7Order9Cert0707 = true := by
  decide +kernel

theorem lpqK7Order9Cert0707_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0707 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0707_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0707.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0707 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0707 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0707 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0707 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0707 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0707 lpqK7Order9Cert0707_semantic_valid) s

theorem lpqK7Order9Cert0707_real_primal_bound (x : Fin lpqK7Order9Cert0707.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0707 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0707 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0707 lpqK7Order9Cert0707_valid x h

def lpqK7Order9Cert0708 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1845,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 4, 4, 1, 1, 2, 0, 3, 2, 1, 2, 2, 1, 1, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 2, 1, 0, 1, 1, 2, 2, 4, 2, 1, 2, 1, 0, 2, 3, 3, 4, 2, 1, 2, 1, 2, 0, 3, 3, 1, 1, 2, 1, 2, 3, 3, 0, 2, 1, 1, 2, 1, 2, 3, 3, 2, 0],
  parents := [0, 7, 3, 7, 1, 4, 4, 0, 0, 7, 1, 3, 4, 1, 4, 4, 1, 1, 7, 4, 2, 2, 3, 2, 2, 3, 3, 7, 4, 3, 3, 3, 2, 2, 3, 3, 7, 4, 3, 4, 4, 4, 4, 1, 1, 7, 4, 5, 2, 5, 5, 2, 3, 3, 7, 4, 6, 2, 6, 2, 6, 3, 3, 7, 7, 3, 7, 1, 4, 4, 7, 0, 8, 8, 3, 8, 1, 4, 4, 0, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0708_valid : lpqSparseCertificateCheck lpqK7Order9Cert0708 = true := by
  decide +kernel

theorem lpqK7Order9Cert0708_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0708 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0708_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0708.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0708 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0708 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0708 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0708 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0708 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0708 lpqK7Order9Cert0708_semantic_valid) s

theorem lpqK7Order9Cert0708_real_primal_bound (x : Fin lpqK7Order9Cert0708.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0708 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0708 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0708 lpqK7Order9Cert0708_valid x h

def lpqK7Order9Cert0709 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1848,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 3, 3, 1, 1, 4, 0, 2, 2, 2, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 5, 7, 7, 3, 3, 0, 0, 7, 1, 5, 5, 5, 1, 1, 3, 3, 7, 5, 2, 5, 5, 2, 2, 3, 3, 7, 5, 5, 3, 5, 3, 3, 3, 3, 7, 5, 5, 5, 4, 4, 4, 4, 4, 7, 5, 5, 5, 5, 5, 1, 3, 3, 7, 6, 6, 6, 6, 1, 6, 3, 3, 7, 5, 5, 7, 7, 3, 3, 7, 0, 8, 5, 5, 8, 8, 3, 3, 0, 8],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0709_valid : lpqSparseCertificateCheck lpqK7Order9Cert0709 = true := by
  decide +kernel

theorem lpqK7Order9Cert0709_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0709 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0709_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0709.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0709 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0709 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0709 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0709 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0709 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0709 lpqK7Order9Cert0709_semantic_valid) s

theorem lpqK7Order9Cert0709_real_primal_bound (x : Fin lpqK7Order9Cert0709.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0709 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0709 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0709 lpqK7Order9Cert0709_valid x h

def lpqK7Order9Cert0710 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1851,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 2, 1, 1, 3, 0, 2, 2, 3, 1, 1, 2, 2, 3, 2, 0, 2, 1, 3, 1, 2, 2, 3, 2, 2, 0, 1, 1, 3, 2, 2, 2, 3, 1, 1, 0, 2, 2, 1, 1, 2, 1, 3, 1, 2, 0, 2, 1, 1, 2, 1, 1, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 2, 1, 2, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 5, 4, 4, 7, 7, 7, 0, 0, 7, 1, 6, 5, 3, 1, 1, 5, 5, 7, 6, 2, 4, 2, 3, 2, 4, 4, 7, 5, 4, 3, 3, 3, 2, 4, 4, 7, 6, 4, 4, 4, 3, 2, 4, 4, 7, 5, 6, 5, 3, 5, 1, 5, 5, 7, 6, 6, 5, 2, 1, 6, 6, 6, 7, 5, 4, 4, 7, 7, 7, 7, 0, 8, 5, 4, 4, 8, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0710_valid : lpqSparseCertificateCheck lpqK7Order9Cert0710 = true := by
  decide +kernel

theorem lpqK7Order9Cert0710_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0710 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0710_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0710.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0710 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0710 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0710 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0710 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0710 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0710 lpqK7Order9Cert0710_semantic_valid) s

theorem lpqK7Order9Cert0710_real_primal_bound (x : Fin lpqK7Order9Cert0710.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0710 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0710 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0710 lpqK7Order9Cert0710_valid x h

def lpqK7Order9Cert0711 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1853,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 7), (3, 4), (3, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 2, 3, 1, 1, 2, 0, 4, 2, 3, 2, 1, 3, 1, 2, 4, 0, 2, 1, 2, 3, 1, 3, 4, 2, 2, 0, 1, 2, 1, 3, 3, 3, 3, 1, 1, 0, 3, 2, 2, 4, 2, 2, 2, 2, 3, 0, 1, 1, 1, 3, 1, 3, 1, 2, 1, 0, 2, 2, 1, 3, 1, 3, 2, 1, 2, 0, 2, 1, 1, 3, 3, 4, 1, 2, 2, 0],
  parents := [0, 8, 7, 4, 2, 7, 5, 0, 0, 8, 1, 4, 6, 3, 6, 1, 5, 1, 7, 6, 2, 4, 2, 7, 3, 2, 0, 7, 6, 4, 3, 3, 6, 3, 2, 1, 7, 6, 4, 4, 4, 7, 3, 2, 0, 7, 6, 7, 6, 3, 5, 5, 5, 5, 8, 6, 4, 6, 3, 6, 6, 5, 1, 7, 8, 7, 4, 2, 7, 5, 7, 0, 8, 8, 7, 6, 2, 8, 1, 0, 8],
  demands := [(0, 3), (1, 2), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(14, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0711_valid : lpqSparseCertificateCheck lpqK7Order9Cert0711 = true := by
  decide +kernel

theorem lpqK7Order9Cert0711_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0711 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0711_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0711.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0711 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0711 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0711 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0711 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0711 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0711 lpqK7Order9Cert0711_semantic_valid) s

theorem lpqK7Order9Cert0711_real_primal_bound (x : Fin lpqK7Order9Cert0711.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0711 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0711 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0711 lpqK7Order9Cert0711_valid x h

def lpqK7Order9Cert0712 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1854,
  edges := [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5), (4, 8), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 4, 0, 2, 1, 3, 1, 3, 2, 4, 2, 2, 0, 1, 1, 3, 3, 2, 3, 3, 1, 1, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 7, 6, 4, 2, 8, 0, 0, 6, 7, 1, 4, 5, 3, 1, 8, 1, 5, 6, 5, 2, 4, 2, 3, 2, 8, 4, 6, 5, 4, 3, 3, 3, 2, 8, 4, 6, 5, 4, 4, 4, 3, 2, 8, 4, 7, 5, 4, 5, 3, 5, 8, 1, 5, 6, 7, 6, 4, 2, 8, 6, 0, 6, 7, 7, 6, 5, 8, 1, 0, 7, 7, 6, 5, 4, 4, 8, 8, 8, 8, 8],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0712_valid : lpqSparseCertificateCheck lpqK7Order9Cert0712 = true := by
  decide +kernel

theorem lpqK7Order9Cert0712_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0712 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0712_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0712.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0712 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0712 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0712 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0712 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0712 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0712 lpqK7Order9Cert0712_semantic_valid) s

theorem lpqK7Order9Cert0712_real_primal_bound (x : Fin lpqK7Order9Cert0712.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0712 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0712 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0712 lpqK7Order9Cert0712_valid x h

def lpqK7Order9Cert0713 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1856,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 0, 4, 2, 2, 3, 1, 3, 1, 2, 4, 0, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 7, 2, 4, 0, 0, 8, 1, 5, 6, 6, 3, 1, 4, 1, 7, 6, 2, 5, 5, 2, 3, 2, 3, 8, 6, 5, 3, 5, 3, 3, 2, 3, 7, 6, 5, 5, 4, 4, 4, 4, 3, 7, 6, 5, 5, 5, 5, 3, 2, 3, 8, 6, 5, 6, 6, 3, 6, 4, 1, 7, 8, 7, 8, 7, 2, 4, 7, 0, 8, 8, 7, 8, 7, 3, 1, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0713_valid : lpqSparseCertificateCheck lpqK7Order9Cert0713 = true := by
  decide +kernel

theorem lpqK7Order9Cert0713_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0713 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0713_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0713.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0713 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0713 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0713 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0713 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0713 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0713 lpqK7Order9Cert0713_semantic_valid) s

theorem lpqK7Order9Cert0713_real_primal_bound (x : Fin lpqK7Order9Cert0713.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0713 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0713 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0713 lpqK7Order9Cert0713_valid x h

def lpqK7Order9Cert0714 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1857,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 2, 1, 2, 0, 4, 2, 3, 1, 3, 2, 1, 2, 4, 0, 2, 1, 3, 1, 2, 3, 2, 2, 2, 0, 1, 1, 3, 2, 1, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 3, 1, 2, 2, 2, 1, 0],
  parents := [0, 8, 6, 8, 2, 7, 0, 6, 0, 8, 1, 4, 5, 3, 1, 7, 5, 1, 6, 5, 2, 4, 2, 3, 2, 4, 3, 8, 5, 4, 3, 3, 3, 2, 4, 3, 6, 5, 4, 4, 4, 3, 2, 4, 3, 8, 5, 4, 5, 3, 5, 7, 5, 1, 6, 8, 6, 8, 2, 7, 6, 6, 0, 6, 5, 4, 4, 7, 7, 7, 7, 7, 8, 8, 6, 8, 3, 1, 0, 8, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0714_valid : lpqSparseCertificateCheck lpqK7Order9Cert0714 = true := by
  decide +kernel

theorem lpqK7Order9Cert0714_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0714 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0714_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0714.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0714 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0714 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0714 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0714 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0714 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0714 lpqK7Order9Cert0714_semantic_valid) s

theorem lpqK7Order9Cert0714_real_primal_bound (x : Fin lpqK7Order9Cert0714.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0714 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0714 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0714 lpqK7Order9Cert0714_valid x h

def lpqK7Order9Cert0715 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1859,
  edges := [(0, 5), (0, 6), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 1, 2, 2, 3, 0, 2, 3, 1, 2, 2, 1, 1, 3, 2, 0, 1, 3, 2, 2, 1, 1, 2, 3, 1, 0, 4, 3, 1, 2, 2, 2, 1, 3, 4, 0, 1, 3, 2, 2, 1, 2, 2, 3, 1, 0, 2, 1, 1, 1, 2, 2, 1, 3, 2, 0, 1, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 4, 7, 6, 5, 0, 0, 5, 5, 5, 1, 7, 2, 1, 4, 7, 1, 1, 6, 7, 2, 2, 1, 7, 3, 2, 2, 6, 7, 3, 3, 1, 7, 3, 2, 2, 5, 4, 7, 2, 4, 4, 7, 1, 1, 5, 4, 7, 6, 5, 5, 0, 5, 5, 6, 7, 3, 6, 5, 0, 6, 6, 6, 5, 7, 7, 2, 1, 7, 7, 7, 1, 5, 8, 8, 2, 1, 8, 8, 1, 8],
  demands := [(3, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0715_valid : lpqSparseCertificateCheck lpqK7Order9Cert0715 = true := by
  decide +kernel

theorem lpqK7Order9Cert0715_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0715 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0715_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0715.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0715 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0715 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0715 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0715 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0715 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0715 lpqK7Order9Cert0715_semantic_valid) s

theorem lpqK7Order9Cert0715_real_primal_bound (x : Fin lpqK7Order9Cert0715.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0715 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0715 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0715 lpqK7Order9Cert0715_valid x h

def lpqK7Order9Cert0716 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1863,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 2, 1, 1, 3, 0, 2, 3, 1, 2, 1, 2, 2, 3, 2, 0, 1, 3, 2, 1, 2, 2, 2, 3, 1, 0, 2, 1, 2, 1, 1, 2, 1, 3, 2, 0, 1, 2, 1, 1, 1, 2, 2, 1, 1, 0, 3, 2, 2, 2, 1, 1, 2, 2, 3, 0, 1, 1, 1, 2, 2, 1, 1, 2, 1, 0, 2, 1, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 4, 3, 5, 5, 0, 7, 0, 0, 5, 1, 6, 5, 1, 4, 1, 4, 4, 5, 6, 2, 2, 5, 3, 2, 3, 3, 5, 6, 3, 3, 5, 3, 2, 3, 3, 5, 4, 6, 5, 4, 4, 1, 4, 4, 5, 4, 3, 5, 5, 5, 7, 0, 0, 7, 6, 6, 2, 1, 4, 6, 6, 6, 7, 4, 3, 7, 7, 0, 7, 7, 0, 8, 4, 3, 8, 8, 0, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0716_valid : lpqSparseCertificateCheck lpqK7Order9Cert0716 = true := by
  decide +kernel

theorem lpqK7Order9Cert0716_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0716 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0716_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0716.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0716 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0716 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0716 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0716 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0716 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0716 lpqK7Order9Cert0716_semantic_valid) s

theorem lpqK7Order9Cert0716_real_primal_bound (x : Fin lpqK7Order9Cert0716.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0716 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0716 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0716 lpqK7Order9Cert0716_valid x h

def lpqK7Order9Cert0717 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1868,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 6, 7, 2, 1, 0, 0, 7, 1, 7, 6, 6, 3, 1, 1, 1, 7, 7, 2, 5, 5, 2, 3, 2, 2, 7, 6, 5, 3, 5, 3, 3, 2, 2, 7, 6, 5, 5, 4, 4, 4, 4, 4, 7, 7, 5, 5, 5, 5, 3, 2, 2, 7, 6, 7, 6, 6, 3, 6, 1, 1, 7, 7, 7, 6, 7, 2, 1, 7, 0, 8, 8, 8, 6, 8, 2, 1, 0, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0717_valid : lpqSparseCertificateCheck lpqK7Order9Cert0717 = true := by
  decide +kernel

theorem lpqK7Order9Cert0717_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0717 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0717_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0717.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0717 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0717 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0717 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0717 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0717 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0717 lpqK7Order9Cert0717_semantic_valid) s

theorem lpqK7Order9Cert0717_real_primal_bound (x : Fin lpqK7Order9Cert0717.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0717 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0717 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0717 lpqK7Order9Cert0717_valid x h

def lpqK7Order9Cert0718 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1870,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 1, 1, 3, 0, 2, 3, 1, 1, 2, 2, 2, 3, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 1, 2, 1, 3, 2, 0, 2, 1, 1, 1, 2, 1, 1, 2, 2, 0, 1, 3, 3, 1, 2, 2, 1, 1, 1, 0, 2, 2, 1, 2, 2, 1, 1, 3, 2, 0, 2, 1, 2, 2, 1, 1, 3, 2, 2, 0],
  parents := [0, 4, 3, 6, 6, 6, 0, 0, 0, 6, 1, 5, 6, 1, 1, 4, 4, 4, 6, 5, 2, 2, 6, 2, 3, 3, 3, 6, 5, 3, 3, 6, 2, 3, 3, 3, 6, 4, 5, 6, 4, 1, 4, 4, 4, 6, 5, 5, 2, 1, 5, 5, 4, 4, 6, 4, 3, 6, 6, 6, 6, 0, 0, 7, 4, 3, 7, 7, 6, 0, 7, 0, 8, 4, 3, 8, 8, 6, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0718_valid : lpqSparseCertificateCheck lpqK7Order9Cert0718 = true := by
  decide +kernel

theorem lpqK7Order9Cert0718_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0718 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0718_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0718.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0718 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0718 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0718 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0718 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0718 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0718 lpqK7Order9Cert0718_semantic_valid) s

theorem lpqK7Order9Cert0718_real_primal_bound (x : Fin lpqK7Order9Cert0718.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0718 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0718 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0718 lpqK7Order9Cert0718_valid x h

def lpqK7Order9Cert0719 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1871,
  edges := [(0, 5), (0, 8), (1, 4), (1, 7), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 2, 3, 1, 4, 0, 2, 2, 1, 3, 2, 1, 3, 2, 2, 0, 2, 3, 1, 2, 1, 1, 2, 2, 2, 0, 1, 3, 2, 1, 1, 3, 1, 3, 1, 0, 2, 1, 2, 2, 1, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 3, 1, 1, 1, 2, 2, 1, 0, 2, 1, 3, 1, 1, 2, 2, 1, 2, 0],
  parents := [0, 7, 5, 8, 6, 0, 5, 2, 0, 8, 1, 7, 4, 1, 6, 4, 1, 3, 5, 7, 2, 7, 6, 2, 5, 2, 2, 8, 4, 7, 3, 3, 6, 4, 3, 3, 8, 4, 7, 4, 4, 6, 4, 1, 3, 5, 7, 5, 8, 6, 5, 5, 2, 0, 5, 4, 5, 4, 6, 6, 6, 6, 6, 5, 7, 7, 7, 1, 2, 7, 7, 2, 8, 7, 8, 8, 3, 0, 8, 2, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0719_valid : lpqSparseCertificateCheck lpqK7Order9Cert0719 = true := by
  decide +kernel

theorem lpqK7Order9Cert0719_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0719 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0719_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0719.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0719 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0719 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0719 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0719 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0719 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0719 lpqK7Order9Cert0719_semantic_valid) s

theorem lpqK7Order9Cert0719_real_primal_bound (x : Fin lpqK7Order9Cert0719.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0719 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0719 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0719 lpqK7Order9Cert0719_valid x h

end Erdos23
