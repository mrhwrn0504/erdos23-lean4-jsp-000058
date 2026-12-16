module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2015,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0672_valid : lpqSparseCertificateCheck lpqOrder10Cert0672 = true := by
  decide +kernel

theorem lpqOrder10Cert0672_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0672 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0672_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0672.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0672 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0672 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0672 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0672 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0672 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0672 lpqOrder10Cert0672_semantic_valid) s

theorem lpqOrder10Cert0672_real_primal_bound (x : Fin lpqOrder10Cert0672.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0672 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0672 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0672 lpqOrder10Cert0672_valid x h

def lpqOrder10Cert0673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2016,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 2, 7, 1, 7, 8, 8, 9, 0, 1, 1, 2, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 7, 7, 9, 9, 9, 5, 0, 2, 3, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 7, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0673_valid : lpqSparseCertificateCheck lpqOrder10Cert0673 = true := by
  decide +kernel

theorem lpqOrder10Cert0673_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0673 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0673_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0673.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0673 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0673 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0673 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0673 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0673 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0673 lpqOrder10Cert0673_semantic_valid) s

theorem lpqOrder10Cert0673_real_primal_bound (x : Fin lpqOrder10Cert0673.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0673 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0673 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0673 lpqOrder10Cert0673_valid x h

def lpqOrder10Cert0674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2017,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 7, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 7, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0674_valid : lpqSparseCertificateCheck lpqOrder10Cert0674 = true := by
  decide +kernel

theorem lpqOrder10Cert0674_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0674 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0674_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0674.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0674 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0674 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0674 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0674 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0674 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0674 lpqOrder10Cert0674_semantic_valid) s

theorem lpqOrder10Cert0674_real_primal_bound (x : Fin lpqOrder10Cert0674.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0674 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0674 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0674 lpqOrder10Cert0674_valid x h

def lpqOrder10Cert0675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2018,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 7, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0675_valid : lpqSparseCertificateCheck lpqOrder10Cert0675 = true := by
  decide +kernel

theorem lpqOrder10Cert0675_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0675 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0675_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0675.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0675 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0675 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0675 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0675 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0675 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0675 lpqOrder10Cert0675_semantic_valid) s

theorem lpqOrder10Cert0675_real_primal_bound (x : Fin lpqOrder10Cert0675.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0675 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0675 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0675 lpqOrder10Cert0675_valid x h

def lpqOrder10Cert0676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2019,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0676_valid : lpqSparseCertificateCheck lpqOrder10Cert0676 = true := by
  decide +kernel

theorem lpqOrder10Cert0676_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0676 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0676_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0676.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0676 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0676 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0676 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0676 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0676 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0676 lpqOrder10Cert0676_semantic_valid) s

theorem lpqOrder10Cert0676_real_primal_bound (x : Fin lpqOrder10Cert0676.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0676 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0676 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0676 lpqOrder10Cert0676_valid x h

def lpqOrder10Cert0677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2035,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 1, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 1, 7, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 1, 1, 7, 7, 7, 8, 8, 9, 0, 7, 1, 1, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 7, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0677_valid : lpqSparseCertificateCheck lpqOrder10Cert0677 = true := by
  decide +kernel

theorem lpqOrder10Cert0677_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0677 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0677_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0677.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0677 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0677 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0677 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0677 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0677 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0677 lpqOrder10Cert0677_semantic_valid) s

theorem lpqOrder10Cert0677_real_primal_bound (x : Fin lpqOrder10Cert0677.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0677 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0677 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0677 lpqOrder10Cert0677_valid x h

def lpqOrder10Cert0678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2036,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 8, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 1, 9, 9, 9, 9, 8, 5, 0, 0, 1, 5, 6, 7, 7, 9, 8, 9, 6, 0, 1, 0, 7, 7, 7, 9, 8, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (4, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0678_valid : lpqSparseCertificateCheck lpqOrder10Cert0678 = true := by
  decide +kernel

theorem lpqOrder10Cert0678_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0678 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0678_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0678.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0678 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0678 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0678 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0678 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0678 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0678 lpqOrder10Cert0678_semantic_valid) s

theorem lpqOrder10Cert0678_real_primal_bound (x : Fin lpqOrder10Cert0678.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0678 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0678 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0678 lpqOrder10Cert0678_valid x h

def lpqOrder10Cert0679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2037,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 1, 5, 6, 7, 7, 9, 9, 9, 6, 0, 1, 0, 7, 7, 7, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 5), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0679_valid : lpqSparseCertificateCheck lpqOrder10Cert0679 = true := by
  decide +kernel

theorem lpqOrder10Cert0679_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0679 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0679_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0679.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0679 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0679 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0679 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0679 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0679 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0679 lpqOrder10Cert0679_semantic_valid) s

theorem lpqOrder10Cert0679_real_primal_bound (x : Fin lpqOrder10Cert0679.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0679 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0679 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0679 lpqOrder10Cert0679_valid x h

def lpqOrder10Cert0680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2038,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 1, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 1, 1, 7, 7, 7, 8, 8, 9, 0, 7, 1, 1, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0680_valid : lpqSparseCertificateCheck lpqOrder10Cert0680 = true := by
  decide +kernel

theorem lpqOrder10Cert0680_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0680 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0680_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0680.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0680 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0680 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0680 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0680 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0680 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0680 lpqOrder10Cert0680_semantic_valid) s

theorem lpqOrder10Cert0680_real_primal_bound (x : Fin lpqOrder10Cert0680.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0680 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0680 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0680 lpqOrder10Cert0680_valid x h

def lpqOrder10Cert0681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2039,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 7, 7, 9, 9, 9, 6, 0, 1, 0, 7, 7, 7, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0681_valid : lpqSparseCertificateCheck lpqOrder10Cert0681 = true := by
  decide +kernel

theorem lpqOrder10Cert0681_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0681 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0681_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0681.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0681 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0681 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0681 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0681 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0681 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0681 lpqOrder10Cert0681_semantic_valid) s

theorem lpqOrder10Cert0681_real_primal_bound (x : Fin lpqOrder10Cert0681.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0681 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0681 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0681 lpqOrder10Cert0681_valid x h

def lpqOrder10Cert0682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2049,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0682_valid : lpqSparseCertificateCheck lpqOrder10Cert0682 = true := by
  decide +kernel

theorem lpqOrder10Cert0682_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0682 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0682_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0682.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0682 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0682 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0682 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0682 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0682 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0682 lpqOrder10Cert0682_semantic_valid) s

theorem lpqOrder10Cert0682_real_primal_bound (x : Fin lpqOrder10Cert0682.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0682 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0682 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0682 lpqOrder10Cert0682_valid x h

def lpqOrder10Cert0683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2050,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0683_valid : lpqSparseCertificateCheck lpqOrder10Cert0683 = true := by
  decide +kernel

theorem lpqOrder10Cert0683_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0683 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0683_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0683.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0683 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0683 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0683 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0683 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0683 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0683 lpqOrder10Cert0683_semantic_valid) s

theorem lpqOrder10Cert0683_real_primal_bound (x : Fin lpqOrder10Cert0683.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0683 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0683 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0683 lpqOrder10Cert0683_valid x h

def lpqOrder10Cert0684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2051,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0684_valid : lpqSparseCertificateCheck lpqOrder10Cert0684 = true := by
  decide +kernel

theorem lpqOrder10Cert0684_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0684 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0684_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0684.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0684 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0684 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0684 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0684 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0684 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0684 lpqOrder10Cert0684_semantic_valid) s

theorem lpqOrder10Cert0684_real_primal_bound (x : Fin lpqOrder10Cert0684.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0684 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0684 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0684 lpqOrder10Cert0684_valid x h

def lpqOrder10Cert0685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2056,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 7, 7, 9, 9, 5, 0, 0, 3, 5, 6, 7, 7, 9, 9, 9, 6, 0, 1, 0, 7, 7, 7, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 3, 9, 7, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 5), (2, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0685_valid : lpqSparseCertificateCheck lpqOrder10Cert0685 = true := by
  decide +kernel

theorem lpqOrder10Cert0685_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0685 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0685_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0685.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0685 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0685 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0685 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0685 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0685 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0685 lpqOrder10Cert0685_semantic_valid) s

theorem lpqOrder10Cert0685_real_primal_bound (x : Fin lpqOrder10Cert0685.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0685 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0685 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0685 lpqOrder10Cert0685_valid x h

def lpqOrder10Cert0686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2057,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 7, 7, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 7, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0686_valid : lpqSparseCertificateCheck lpqOrder10Cert0686 = true := by
  decide +kernel

theorem lpqOrder10Cert0686_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0686 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0686_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0686.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0686 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0686 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0686 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0686 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0686 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0686 lpqOrder10Cert0686_semantic_valid) s

theorem lpqOrder10Cert0686_real_primal_bound (x : Fin lpqOrder10Cert0686.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0686 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0686 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0686 lpqOrder10Cert0686_valid x h

def lpqOrder10Cert0687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2058,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 9, 9, 9, 0, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 1, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 9, 7, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 7, 7, 8, 8, 8, 0, 0, 8, 3, 7, 9, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0687_valid : lpqSparseCertificateCheck lpqOrder10Cert0687 = true := by
  decide +kernel

theorem lpqOrder10Cert0687_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0687 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0687_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0687.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0687 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0687 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0687 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0687 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0687 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0687 lpqOrder10Cert0687_semantic_valid) s

theorem lpqOrder10Cert0687_real_primal_bound (x : Fin lpqOrder10Cert0687.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0687 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0687 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0687 lpqOrder10Cert0687_valid x h

def lpqOrder10Cert0688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2059,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 9, 9, 9, 0, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 9, 7, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 7, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0688_valid : lpqSparseCertificateCheck lpqOrder10Cert0688 = true := by
  decide +kernel

theorem lpqOrder10Cert0688_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0688 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0688_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0688.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0688 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0688 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0688 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0688 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0688 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0688 lpqOrder10Cert0688_semantic_valid) s

theorem lpqOrder10Cert0688_real_primal_bound (x : Fin lpqOrder10Cert0688.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0688 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0688 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0688 lpqOrder10Cert0688_valid x h

def lpqOrder10Cert0689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2060,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 9, 9, 9, 0, 1, 0, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 7, 7, 8, 8, 8, 0, 0, 8, 3, 7, 9, 9, 9, 9, 9, 0, 1, 3, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0689_valid : lpqSparseCertificateCheck lpqOrder10Cert0689 = true := by
  decide +kernel

theorem lpqOrder10Cert0689_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0689 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0689_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0689.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0689 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0689 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0689 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0689 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0689 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0689 lpqOrder10Cert0689_semantic_valid) s

theorem lpqOrder10Cert0689_real_primal_bound (x : Fin lpqOrder10Cert0689.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0689 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0689 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0689 lpqOrder10Cert0689_valid x h

def lpqOrder10Cert0690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2061,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 9, 9, 9, 0, 1, 0, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 7, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0690_valid : lpqSparseCertificateCheck lpqOrder10Cert0690 = true := by
  decide +kernel

theorem lpqOrder10Cert0690_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0690 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0690_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0690.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0690 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0690 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0690 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0690 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0690 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0690 lpqOrder10Cert0690_semantic_valid) s

theorem lpqOrder10Cert0690_real_primal_bound (x : Fin lpqOrder10Cert0690.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0690 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0690 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0690 lpqOrder10Cert0690_valid x h

def lpqOrder10Cert0691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2069,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 2, 5, 3, 3, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 1, 7, 1, 7, 8, 9, 9, 0, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 7, 9, 7, 9, 4, 9, 0, 1, 1, 4, 7, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 1, 7, 7, 7, 8, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 7, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0691_valid : lpqSparseCertificateCheck lpqOrder10Cert0691 = true := by
  decide +kernel

theorem lpqOrder10Cert0691_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0691 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0691_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0691.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0691 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0691 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0691 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0691 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0691 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0691 lpqOrder10Cert0691_semantic_valid) s

theorem lpqOrder10Cert0691_real_primal_bound (x : Fin lpqOrder10Cert0691.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0691 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0691 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0691 lpqOrder10Cert0691_valid x h

def lpqOrder10Cert0692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2070,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 1, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 1, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 4, 7, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 1, 1, 7, 7, 7, 8, 8, 9, 0, 7, 1, 1, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 7, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0692_valid : lpqSparseCertificateCheck lpqOrder10Cert0692 = true := by
  decide +kernel

theorem lpqOrder10Cert0692_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0692 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0692_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0692.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0692 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0692 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0692 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0692 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0692 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0692 lpqOrder10Cert0692_semantic_valid) s

theorem lpqOrder10Cert0692_real_primal_bound (x : Fin lpqOrder10Cert0692.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0692 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0692 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0692 lpqOrder10Cert0692_valid x h

def lpqOrder10Cert0693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2071,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 1, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0693_valid : lpqSparseCertificateCheck lpqOrder10Cert0693 = true := by
  decide +kernel

theorem lpqOrder10Cert0693_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0693 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0693_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0693.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0693 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0693 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0693 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0693 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0693 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0693 lpqOrder10Cert0693_semantic_valid) s

theorem lpqOrder10Cert0693_real_primal_bound (x : Fin lpqOrder10Cert0693.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0693 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0693 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0693 lpqOrder10Cert0693_valid x h

def lpqOrder10Cert0694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2072,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 4, 2, 4, 0, 2, 2, 5, 3, 1, 1, 4, 2, 4, 2, 0, 2, 5, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 1, 1, 7, 8, 7, 3, 8, 8, 0, 1, 3, 3, 7, 8, 7, 8, 4, 8, 0, 1, 4, 4, 7, 8, 7, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 1, 1, 7, 7, 7, 8, 8, 8, 0, 7, 1, 1, 7, 8, 7, 8, 8, 8, 0, 1, 8, 1, 7, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0694_valid : lpqSparseCertificateCheck lpqOrder10Cert0694 = true := by
  decide +kernel

theorem lpqOrder10Cert0694_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0694 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0694_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0694.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0694 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0694 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0694 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0694 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0694 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0694 lpqOrder10Cert0694_semantic_valid) s

theorem lpqOrder10Cert0694_real_primal_bound (x : Fin lpqOrder10Cert0694.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0694 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0694 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0694 lpqOrder10Cert0694_valid x h

def lpqOrder10Cert0695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2073,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 1, 0, 9, 8, 7, 3, 8, 8, 0, 1, 3, 3, 9, 8, 7, 8, 4, 8, 0, 1, 4, 4, 9, 8, 7, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 9, 9, 9, 6, 0, 1, 0, 7, 7, 7, 9, 9, 9, 0, 7, 1, 0, 7, 8, 7, 8, 8, 8, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0695_valid : lpqSparseCertificateCheck lpqOrder10Cert0695 = true := by
  decide +kernel

theorem lpqOrder10Cert0695_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0695 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0695_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0695.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0695 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0695 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0695 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0695 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0695 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0695 lpqOrder10Cert0695_semantic_valid) s

theorem lpqOrder10Cert0695_real_primal_bound (x : Fin lpqOrder10Cert0695.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0695 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0695 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0695 lpqOrder10Cert0695_valid x h

def lpqOrder10Cert0696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2074,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 2, 7, 1, 7, 8, 8, 8, 0, 1, 1, 2, 7, 7, 2, 9, 9, 9, 0, 2, 1, 2, 7, 8, 9, 3, 8, 8, 0, 1, 3, 3, 7, 8, 9, 8, 4, 8, 0, 1, 4, 4, 7, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 1, 2, 7, 7, 7, 8, 8, 8, 0, 7, 1, 2, 7, 8, 7, 8, 8, 8, 0, 1, 8, 3, 7, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0696_valid : lpqSparseCertificateCheck lpqOrder10Cert0696 = true := by
  decide +kernel

theorem lpqOrder10Cert0696_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0696 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0696_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0696.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0696 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0696 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0696 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0696 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0696 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0696 lpqOrder10Cert0696_semantic_valid) s

theorem lpqOrder10Cert0696_real_primal_bound (x : Fin lpqOrder10Cert0696.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0696 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0696 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0696 lpqOrder10Cert0696_valid x h

def lpqOrder10Cert0697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2075,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 8, 0, 1, 3, 3, 9, 8, 9, 8, 4, 8, 0, 1, 4, 4, 9, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 9, 9, 9, 6, 0, 1, 0, 7, 7, 7, 9, 9, 9, 0, 7, 1, 0, 7, 8, 7, 8, 8, 8, 0, 1, 8, 3, 9, 7, 9, 9, 9, 9, 0, 0, 3, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0697_valid : lpqSparseCertificateCheck lpqOrder10Cert0697 = true := by
  decide +kernel

theorem lpqOrder10Cert0697_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0697 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0697_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0697.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0697 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0697 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0697 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0697 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0697 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0697 lpqOrder10Cert0697_semantic_valid) s

theorem lpqOrder10Cert0697_real_primal_bound (x : Fin lpqOrder10Cert0697.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0697 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0697 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0697 lpqOrder10Cert0697_valid x h

def lpqOrder10Cert0698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2076,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 1, 2, 7, 8, 9, 3, 8, 8, 0, 1, 3, 3, 7, 8, 9, 8, 4, 8, 0, 1, 4, 4, 7, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 1, 1, 7, 7, 7, 8, 8, 8, 0, 7, 1, 1, 7, 8, 7, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0698_valid : lpqSparseCertificateCheck lpqOrder10Cert0698 = true := by
  decide +kernel

theorem lpqOrder10Cert0698_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0698 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0698_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0698.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0698 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0698 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0698 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0698 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0698 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0698 lpqOrder10Cert0698_semantic_valid) s

theorem lpqOrder10Cert0698_real_primal_bound (x : Fin lpqOrder10Cert0698.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0698 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0698 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0698 lpqOrder10Cert0698_valid x h

def lpqOrder10Cert0699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2077,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 8, 0, 1, 3, 3, 9, 8, 9, 8, 4, 8, 0, 1, 4, 4, 9, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 9, 9, 9, 6, 0, 1, 0, 7, 7, 7, 9, 9, 9, 0, 7, 1, 0, 7, 8, 7, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0699_valid : lpqSparseCertificateCheck lpqOrder10Cert0699 = true := by
  decide +kernel

theorem lpqOrder10Cert0699_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0699 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0699_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0699.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0699 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0699 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0699 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0699 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0699 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0699 lpqOrder10Cert0699_semantic_valid) s

theorem lpqOrder10Cert0699_real_primal_bound (x : Fin lpqOrder10Cert0699.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0699 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0699 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0699 lpqOrder10Cert0699_valid x h

def lpqOrder10Cert0700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2087,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0700_valid : lpqSparseCertificateCheck lpqOrder10Cert0700 = true := by
  decide +kernel

theorem lpqOrder10Cert0700_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0700 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0700_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0700.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0700 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0700 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0700 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0700 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0700 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0700 lpqOrder10Cert0700_semantic_valid) s

theorem lpqOrder10Cert0700_real_primal_bound (x : Fin lpqOrder10Cert0700.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0700 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0700 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0700 lpqOrder10Cert0700_valid x h

def lpqOrder10Cert0701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2088,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0701_valid : lpqSparseCertificateCheck lpqOrder10Cert0701 = true := by
  decide +kernel

theorem lpqOrder10Cert0701_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0701 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0701_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0701.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0701 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0701 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0701 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0701 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0701 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0701 lpqOrder10Cert0701_semantic_valid) s

theorem lpqOrder10Cert0701_real_primal_bound (x : Fin lpqOrder10Cert0701.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0701 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0701 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0701 lpqOrder10Cert0701_valid x h

def lpqOrder10Cert0702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2089,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 7, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0702_valid : lpqSparseCertificateCheck lpqOrder10Cert0702 = true := by
  decide +kernel

theorem lpqOrder10Cert0702_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0702 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0702_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0702.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0702 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0702 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0702 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0702 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0702 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0702 lpqOrder10Cert0702_semantic_valid) s

theorem lpqOrder10Cert0702_real_primal_bound (x : Fin lpqOrder10Cert0702.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0702 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0702 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0702 lpqOrder10Cert0702_valid x h

def lpqOrder10Cert0703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2090,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 8, 7, 8, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0703_valid : lpqSparseCertificateCheck lpqOrder10Cert0703 = true := by
  decide +kernel

theorem lpqOrder10Cert0703_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0703 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0703_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0703.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0703 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0703 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0703 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0703 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0703 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0703 lpqOrder10Cert0703_semantic_valid) s

theorem lpqOrder10Cert0703_real_primal_bound (x : Fin lpqOrder10Cert0703.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0703 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0703 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0703 lpqOrder10Cert0703_valid x h

def lpqOrder10Cert0704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2091,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0704_valid : lpqSparseCertificateCheck lpqOrder10Cert0704 = true := by
  decide +kernel

theorem lpqOrder10Cert0704_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0704 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0704_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0704.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0704 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0704 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0704 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0704 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0704 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0704 lpqOrder10Cert0704_semantic_valid) s

theorem lpqOrder10Cert0704_real_primal_bound (x : Fin lpqOrder10Cert0704.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0704 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0704 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0704 lpqOrder10Cert0704_valid x h

def lpqOrder10Cert0705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2097,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 7, 8, 8, 3, 8, 8, 0, 1, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 4, 7, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 1, 1, 7, 7, 7, 8, 8, 8, 0, 7, 1, 1, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0705_valid : lpqSparseCertificateCheck lpqOrder10Cert0705 = true := by
  decide +kernel

theorem lpqOrder10Cert0705_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0705 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0705_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0705.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0705 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0705 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0705 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0705 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0705 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0705 lpqOrder10Cert0705_semantic_valid) s

theorem lpqOrder10Cert0705_real_primal_bound (x : Fin lpqOrder10Cert0705.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0705 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0705 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0705 lpqOrder10Cert0705_valid x h

def lpqOrder10Cert0706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2098,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 0, 1, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 9, 8, 8, 3, 8, 8, 0, 1, 3, 3, 9, 8, 8, 8, 4, 8, 0, 1, 4, 4, 9, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 9, 9, 9, 6, 0, 1, 0, 7, 7, 7, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0706_valid : lpqSparseCertificateCheck lpqOrder10Cert0706 = true := by
  decide +kernel

theorem lpqOrder10Cert0706_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0706 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0706_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0706.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0706 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0706 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0706 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0706 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0706 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0706 lpqOrder10Cert0706_semantic_valid) s

theorem lpqOrder10Cert0706_real_primal_bound (x : Fin lpqOrder10Cert0706.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0706 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0706 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0706 lpqOrder10Cert0706_valid x h

def lpqOrder10Cert0707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2101,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0707_valid : lpqSparseCertificateCheck lpqOrder10Cert0707 = true := by
  decide +kernel

theorem lpqOrder10Cert0707_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0707 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0707_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0707.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0707 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0707 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0707 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0707 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0707 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0707 lpqOrder10Cert0707_semantic_valid) s

theorem lpqOrder10Cert0707_real_primal_bound (x : Fin lpqOrder10Cert0707.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0707 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0707 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0707 lpqOrder10Cert0707_valid x h

def lpqOrder10Cert0708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2152,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 5, 5, 3, 1, 1, 4, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 5, 5, 5, 0, 2, 2, 4, 4, 1, 3, 5, 5, 5, 2, 0, 2, 4, 4, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 4, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 6, 7, 1, 7, 8, 9, 9, 0, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 2, 6, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 7, 7, 8, 4, 9, 9, 0, 0, 4, 6, 7, 7, 8, 9, 5, 9, 0, 0, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 7, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 9), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0708_valid : lpqSparseCertificateCheck lpqOrder10Cert0708 = true := by
  decide +kernel

theorem lpqOrder10Cert0708_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0708 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0708_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0708.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0708 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0708 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0708 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0708 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0708 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0708 lpqOrder10Cert0708_semantic_valid) s

theorem lpqOrder10Cert0708_real_primal_bound (x : Fin lpqOrder10Cert0708.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0708 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0708 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0708 lpqOrder10Cert0708_valid x h

def lpqOrder10Cert0709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2160,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 4, 2, 3, 1, 1, 3, 3, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 4, 4, 1, 1, 3, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 6, 7, 7, 1, 7, 9, 9, 9, 0, 1, 6, 7, 7, 7, 2, 9, 9, 9, 0, 2, 6, 7, 6, 7, 7, 3, 8, 9, 8, 9, 3, 3, 6, 7, 7, 8, 4, 9, 8, 9, 4, 4, 7, 7, 7, 9, 9, 5, 8, 9, 3, 5, 6, 7, 7, 8, 8, 9, 6, 0, 6, 7, 7, 7, 7, 9, 9, 9, 0, 7, 6, 7, 6, 7, 7, 8, 8, 9, 8, 9, 8, 3, 7, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(1, 8), (2, 8), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0709_valid : lpqSparseCertificateCheck lpqOrder10Cert0709 = true := by
  decide +kernel

theorem lpqOrder10Cert0709_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0709 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0709_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0709.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0709 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0709 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0709 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0709 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0709 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0709 lpqOrder10Cert0709_semantic_valid) s

theorem lpqOrder10Cert0709_real_primal_bound (x : Fin lpqOrder10Cert0709.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0709 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0709 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0709 lpqOrder10Cert0709_valid x h

def lpqOrder10Cert0710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2162,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 6, 7, 1, 7, 8, 9, 9, 0, 1, 1, 8, 7, 7, 2, 8, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 8, 8, 8, 4, 9, 9, 0, 9, 4, 6, 8, 8, 8, 9, 5, 9, 0, 9, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 8, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0710_valid : lpqSparseCertificateCheck lpqOrder10Cert0710 = true := by
  decide +kernel

theorem lpqOrder10Cert0710_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0710 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0710_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0710.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0710 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0710 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0710 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0710 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0710 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0710 lpqOrder10Cert0710_semantic_valid) s

theorem lpqOrder10Cert0710_real_primal_bound (x : Fin lpqOrder10Cert0710.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0710 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0710 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0710 lpqOrder10Cert0710_valid x h

def lpqOrder10Cert0711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2198,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 5, 5, 5, 3, 1, 4, 4, 2, 2, 0, 5, 5, 5, 3, 1, 4, 4, 3, 5, 5, 0, 2, 2, 2, 4, 1, 1, 3, 5, 5, 2, 0, 2, 2, 4, 1, 1, 3, 5, 5, 2, 2, 0, 2, 4, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 4, 2, 0, 3, 3, 2, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 6, 6, 7, 1, 7, 8, 8, 8, 0, 1, 6, 6, 7, 7, 2, 8, 8, 8, 0, 2, 6, 6, 6, 7, 7, 3, 8, 8, 8, 0, 3, 3, 6, 7, 7, 8, 4, 8, 8, 0, 4, 4, 6, 7, 7, 8, 8, 5, 8, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 0, 7, 6, 6, 6, 7, 7, 8, 8, 8, 8, 0, 8, 3, 6, 7, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(1, 8), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0711_valid : lpqSparseCertificateCheck lpqOrder10Cert0711 = true := by
  decide +kernel

theorem lpqOrder10Cert0711_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0711 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0711_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0711.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0711 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0711 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0711 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0711 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0711 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0711 lpqOrder10Cert0711_semantic_valid) s

theorem lpqOrder10Cert0711_real_primal_bound (x : Fin lpqOrder10Cert0711.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0711 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0711 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0711 lpqOrder10Cert0711_valid x h

def lpqOrder10Cert0712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2201,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 6, 6, 7, 1, 7, 9, 9, 9, 0, 1, 6, 7, 7, 7, 2, 9, 9, 9, 0, 2, 6, 7, 6, 7, 7, 3, 8, 8, 8, 9, 3, 3, 6, 7, 7, 8, 4, 8, 8, 9, 4, 4, 6, 7, 7, 8, 8, 5, 8, 9, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 9, 9, 9, 0, 7, 6, 7, 6, 7, 7, 8, 8, 8, 8, 9, 8, 3, 6, 7, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(1, 8), (2, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0712_valid : lpqSparseCertificateCheck lpqOrder10Cert0712 = true := by
  decide +kernel

theorem lpqOrder10Cert0712_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0712 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0712_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0712.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0712 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0712 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0712 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0712 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0712 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0712 lpqOrder10Cert0712_semantic_valid) s

theorem lpqOrder10Cert0712_real_primal_bound (x : Fin lpqOrder10Cert0712.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0712 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0712 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0712 lpqOrder10Cert0712_valid x h

def lpqOrder10Cert0713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2214,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 6, 7, 1, 7, 8, 9, 9, 0, 1, 1, 7, 7, 7, 2, 8, 9, 9, 0, 2, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 7, 7, 8, 4, 9, 9, 9, 9, 4, 6, 7, 7, 8, 9, 5, 9, 9, 9, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 7, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0713_valid : lpqSparseCertificateCheck lpqOrder10Cert0713 = true := by
  decide +kernel

theorem lpqOrder10Cert0713_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0713 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0713_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0713.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0713 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0713 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0713 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0713 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0713 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0713 lpqOrder10Cert0713_semantic_valid) s

theorem lpqOrder10Cert0713_real_primal_bound (x : Fin lpqOrder10Cert0713.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0713 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0713 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0713 lpqOrder10Cert0713_valid x h

def lpqOrder10Cert0714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2227,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 2, 3, 1, 3, 1, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 4, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 0, 2, 8, 8, 7, 3, 8, 9, 0, 0, 3, 1, 8, 8, 7, 8, 4, 9, 0, 0, 4, 1, 7, 9, 9, 8, 8, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 7, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 8, 8, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0714_valid : lpqSparseCertificateCheck lpqOrder10Cert0714 = true := by
  decide +kernel

theorem lpqOrder10Cert0714_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0714 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0714_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0714.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0714 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0714 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0714 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0714 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0714 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0714 lpqOrder10Cert0714_semantic_valid) s

theorem lpqOrder10Cert0714_real_primal_bound (x : Fin lpqOrder10Cert0714.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0714 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0714 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0714 lpqOrder10Cert0714_valid x h

def lpqOrder10Cert0715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2228,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 4, 5, 3, 1, 3, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 4, 2, 2, 4, 4, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 3, 1, 1, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 1, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 7, 8, 8, 3, 8, 9, 0, 1, 3, 1, 7, 8, 8, 8, 4, 9, 0, 1, 4, 1, 7, 9, 9, 8, 8, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 1, 1, 7, 7, 7, 8, 8, 9, 0, 7, 1, 1, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 7, 9, 9, 8, 8, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (3, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0715_valid : lpqSparseCertificateCheck lpqOrder10Cert0715 = true := by
  decide +kernel

theorem lpqOrder10Cert0715_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0715 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0715_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0715.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0715 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0715 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0715 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0715 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0715 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0715 lpqOrder10Cert0715_semantic_valid) s

theorem lpqOrder10Cert0715_real_primal_bound (x : Fin lpqOrder10Cert0715.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0715 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0715 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0715 lpqOrder10Cert0715_valid x h

def lpqOrder10Cert0716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2229,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 4, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 1, 8, 8, 8, 8, 4, 9, 0, 0, 4, 1, 7, 9, 9, 8, 8, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 8, 8, 9, 0, 1, 1, 9],
  demands := [(0, 5), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0716_valid : lpqSparseCertificateCheck lpqOrder10Cert0716 = true := by
  decide +kernel

theorem lpqOrder10Cert0716_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0716 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0716_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0716.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0716 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0716 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0716 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0716 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0716 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0716 lpqOrder10Cert0716_semantic_valid) s

theorem lpqOrder10Cert0716_real_primal_bound (x : Fin lpqOrder10Cert0716.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0716 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0716 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0716 lpqOrder10Cert0716_valid x h

def lpqOrder10Cert0717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2230,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 3, 1, 3, 1, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 9, 8, 8, 0, 1, 0, 1, 7, 7, 2, 9, 8, 8, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 7, 7, 8, 4, 8, 0, 0, 4, 3, 8, 7, 7, 8, 8, 5, 0, 0, 5, 3, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 7, 7, 8, 8, 8, 0, 0, 8, 3, 7, 9, 9, 9, 8, 8, 0, 1, 3, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(323, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0717_valid : lpqSparseCertificateCheck lpqOrder10Cert0717 = true := by
  decide +kernel

theorem lpqOrder10Cert0717_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0717 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0717_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0717.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0717 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0717 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0717 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0717 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0717 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0717 lpqOrder10Cert0717_semantic_valid) s

theorem lpqOrder10Cert0717_real_primal_bound (x : Fin lpqOrder10Cert0717.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0717 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0717 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0717 lpqOrder10Cert0717_valid x h

def lpqOrder10Cert0718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2231,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 4, 2, 0, 2, 5, 3, 1, 3, 4, 2, 4, 2, 2, 0, 5, 3, 1, 3, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 9, 8, 8, 0, 2, 1, 2, 7, 8, 9, 3, 8, 8, 0, 1, 3, 3, 7, 8, 7, 8, 4, 8, 0, 1, 4, 1, 7, 8, 7, 8, 8, 5, 0, 1, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 1, 1, 7, 7, 7, 8, 8, 8, 0, 7, 1, 1, 7, 8, 7, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 9, 8, 8, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0718_valid : lpqSparseCertificateCheck lpqOrder10Cert0718 = true := by
  decide +kernel

theorem lpqOrder10Cert0718_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0718 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0718_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0718.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0718 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0718 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0718 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0718 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0718 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0718 lpqOrder10Cert0718_semantic_valid) s

theorem lpqOrder10Cert0718_real_primal_bound (x : Fin lpqOrder10Cert0718.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0718 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0718 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0718 lpqOrder10Cert0718_valid x h

def lpqOrder10Cert0719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2232,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 9, 8, 8, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 1, 8, 8, 7, 8, 8, 5, 0, 0, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 8, 7, 8, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 8, 8, 0, 1, 1, 9],
  demands := [(2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0719_valid : lpqSparseCertificateCheck lpqOrder10Cert0719 = true := by
  decide +kernel

theorem lpqOrder10Cert0719_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0719 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0719_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0719.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0719 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0719 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0719 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0719 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0719 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0719 lpqOrder10Cert0719_semantic_valid) s

theorem lpqOrder10Cert0719_real_primal_bound (x : Fin lpqOrder10Cert0719.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0719 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0719 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0719 lpqOrder10Cert0719_valid x h

end Erdos23
