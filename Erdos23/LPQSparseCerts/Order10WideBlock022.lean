module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1056 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3082,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 2, 6, 1, 7, 8, 9, 9, 1, 1, 1, 2, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 9, 9, 0, 0, 3, 3, 7, 7, 9, 9, 4, 9, 0, 2, 3, 4, 7, 7, 9, 9, 9, 5, 0, 2, 3, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 2, 7, 7, 7, 8, 9, 9, 0, 7, 0, 2, 8, 8, 7, 8, 9, 9, 0, 0, 8, 3, 7, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1056_valid : lpqSparseCertificateCheck lpqOrder10Cert1056 = true := by
  decide +kernel

theorem lpqOrder10Cert1056_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1056 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1056_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1056.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1056 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1056 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1056 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1056 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1056 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1056 lpqOrder10Cert1056_semantic_valid) s

theorem lpqOrder10Cert1056_real_primal_bound (x : Fin lpqOrder10Cert1056.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1056 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1056 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1056 lpqOrder10Cert1056_valid x h

def lpqOrder10Cert1057 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3083,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 9, 9, 0, 0, 3, 3, 9, 6, 9, 9, 4, 9, 0, 0, 0, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 7, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1057_valid : lpqSparseCertificateCheck lpqOrder10Cert1057 = true := by
  decide +kernel

theorem lpqOrder10Cert1057_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1057 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1057_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1057.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1057 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1057 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1057 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1057 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1057 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1057 lpqOrder10Cert1057_semantic_valid) s

theorem lpqOrder10Cert1057_real_primal_bound (x : Fin lpqOrder10Cert1057.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1057 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1057 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1057 lpqOrder10Cert1057_valid x h

def lpqOrder10Cert1058 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3084,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 9, 9, 0, 0, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 7, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1058_valid : lpqSparseCertificateCheck lpqOrder10Cert1058 = true := by
  decide +kernel

theorem lpqOrder10Cert1058_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1058 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1058_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1058.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1058 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1058 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1058 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1058 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1058 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1058 lpqOrder10Cert1058_semantic_valid) s

theorem lpqOrder10Cert1058_real_primal_bound (x : Fin lpqOrder10Cert1058.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1058 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1058 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1058 lpqOrder10Cert1058_valid x h

def lpqOrder10Cert1059 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3089,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 3, 3, 3, 2, 0, 4, 2, 2, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 1, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 7, 6, 1, 7, 8, 9, 9, 1, 1, 1, 7, 7, 7, 2, 8, 9, 9, 0, 2, 0, 7, 8, 8, 7, 3, 9, 9, 0, 0, 3, 8, 7, 7, 7, 8, 4, 9, 0, 9, 9, 4, 7, 7, 7, 8, 9, 5, 0, 9, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 7, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 7, 8, 9, 9, 0, 0, 8, 8, 7, 7, 7, 8, 9, 9, 0, 9, 9, 9],
  demands := [(2, 3), (4, 6), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1059_valid : lpqSparseCertificateCheck lpqOrder10Cert1059 = true := by
  decide +kernel

theorem lpqOrder10Cert1059_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1059 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1059_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1059.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1059 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1059 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1059 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1059 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1059 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1059 lpqOrder10Cert1059_semantic_valid) s

theorem lpqOrder10Cert1059_real_primal_bound (x : Fin lpqOrder10Cert1059.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1059 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1059 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1059 lpqOrder10Cert1059_valid x h

def lpqOrder10Cert1060 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3091,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 0, 7, 8, 8, 7, 3, 9, 9, 0, 0, 3, 8, 6, 6, 7, 8, 4, 9, 9, 9, 9, 4, 6, 6, 7, 8, 9, 5, 9, 9, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 7, 8, 9, 9, 0, 0, 8, 8, 6, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1060_valid : lpqSparseCertificateCheck lpqOrder10Cert1060 = true := by
  decide +kernel

theorem lpqOrder10Cert1060_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1060 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1060_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1060.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1060 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1060 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1060 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1060 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1060 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1060 lpqOrder10Cert1060_semantic_valid) s

theorem lpqOrder10Cert1060_real_primal_bound (x : Fin lpqOrder10Cert1060.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1060 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1060 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1060 lpqOrder10Cert1060_valid x h

def lpqOrder10Cert1061 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3095,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 9, 8, 4, 9, 0, 0, 0, 4, 9, 9, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1061_valid : lpqSparseCertificateCheck lpqOrder10Cert1061 = true := by
  decide +kernel

theorem lpqOrder10Cert1061_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1061 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1061_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1061.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1061 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1061 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1061 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1061 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1061 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1061 lpqOrder10Cert1061_semantic_valid) s

theorem lpqOrder10Cert1061_real_primal_bound (x : Fin lpqOrder10Cert1061.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1061 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1061 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1061 lpqOrder10Cert1061_valid x h

def lpqOrder10Cert1062 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3096,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 7, 9, 4, 9, 0, 0, 0, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1062_valid : lpqSparseCertificateCheck lpqOrder10Cert1062 = true := by
  decide +kernel

theorem lpqOrder10Cert1062_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1062 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1062_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1062.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1062 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1062 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1062 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1062 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1062 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1062 lpqOrder10Cert1062_semantic_valid) s

theorem lpqOrder10Cert1062_real_primal_bound (x : Fin lpqOrder10Cert1062.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1062 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1062 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1062 lpqOrder10Cert1062_valid x h

def lpqOrder10Cert1063 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3097,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 0, 7, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 6, 9, 9, 4, 9, 0, 0, 0, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1063_valid : lpqSparseCertificateCheck lpqOrder10Cert1063 = true := by
  decide +kernel

theorem lpqOrder10Cert1063_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1063 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1063_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1063.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1063 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1063 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1063 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1063 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1063 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1063 lpqOrder10Cert1063_semantic_valid) s

theorem lpqOrder10Cert1063_real_primal_bound (x : Fin lpqOrder10Cert1063.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1063 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1063 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1063 lpqOrder10Cert1063_valid x h

def lpqOrder10Cert1064 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3098,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1064_valid : lpqSparseCertificateCheck lpqOrder10Cert1064 = true := by
  decide +kernel

theorem lpqOrder10Cert1064_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1064 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1064_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1064.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1064 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1064 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1064 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1064 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1064 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1064 lpqOrder10Cert1064_semantic_valid) s

theorem lpqOrder10Cert1064_real_primal_bound (x : Fin lpqOrder10Cert1064.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1064 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1064 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1064 lpqOrder10Cert1064_valid x h

def lpqOrder10Cert1065 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3102,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 6, 7, 8, 4, 9, 9, 9, 9, 4, 6, 6, 7, 8, 9, 5, 9, 9, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1065_valid : lpqSparseCertificateCheck lpqOrder10Cert1065 = true := by
  decide +kernel

theorem lpqOrder10Cert1065_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1065 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1065_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1065.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1065 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1065 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1065 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1065 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1065 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1065 lpqOrder10Cert1065_semantic_valid) s

theorem lpqOrder10Cert1065_real_primal_bound (x : Fin lpqOrder10Cert1065.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1065 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1065 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1065 lpqOrder10Cert1065_valid x h

def lpqOrder10Cert1066 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3105,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 7, 8, 4, 9, 0, 0, 0, 4, 9, 9, 7, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 8, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1066_valid : lpqSparseCertificateCheck lpqOrder10Cert1066 = true := by
  decide +kernel

theorem lpqOrder10Cert1066_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1066 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1066_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1066.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1066 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1066 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1066 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1066 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1066 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1066 lpqOrder10Cert1066_semantic_valid) s

theorem lpqOrder10Cert1066_real_primal_bound (x : Fin lpqOrder10Cert1066.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1066 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1066 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1066 lpqOrder10Cert1066_valid x h

def lpqOrder10Cert1067 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3106,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 1, 7, 7, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1067_valid : lpqSparseCertificateCheck lpqOrder10Cert1067 = true := by
  decide +kernel

theorem lpqOrder10Cert1067_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1067 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1067_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1067.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1067 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1067 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1067 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1067 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1067 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1067 lpqOrder10Cert1067_semantic_valid) s

theorem lpqOrder10Cert1067_real_primal_bound (x : Fin lpqOrder10Cert1067.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1067 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1067 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1067 lpqOrder10Cert1067_valid x h

def lpqOrder10Cert1068 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3107,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1068_valid : lpqSparseCertificateCheck lpqOrder10Cert1068 = true := by
  decide +kernel

theorem lpqOrder10Cert1068_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1068 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1068_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1068.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1068 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1068 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1068 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1068 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1068 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1068 lpqOrder10Cert1068_semantic_valid) s

theorem lpqOrder10Cert1068_real_primal_bound (x : Fin lpqOrder10Cert1068.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1068 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1068 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1068 lpqOrder10Cert1068_valid x h

def lpqOrder10Cert1069 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3108,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1069_valid : lpqSparseCertificateCheck lpqOrder10Cert1069 = true := by
  decide +kernel

theorem lpqOrder10Cert1069_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1069 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1069_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1069.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1069 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1069 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1069 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1069 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1069 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1069 lpqOrder10Cert1069_semantic_valid) s

theorem lpqOrder10Cert1069_real_primal_bound (x : Fin lpqOrder10Cert1069.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1069 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1069 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1069 lpqOrder10Cert1069_valid x h

def lpqOrder10Cert1070 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3109,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1070_valid : lpqSparseCertificateCheck lpqOrder10Cert1070 = true := by
  decide +kernel

theorem lpqOrder10Cert1070_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1070 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1070_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1070.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1070 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1070 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1070 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1070 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1070 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1070 lpqOrder10Cert1070_semantic_valid) s

theorem lpqOrder10Cert1070_real_primal_bound (x : Fin lpqOrder10Cert1070.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1070 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1070 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1070 lpqOrder10Cert1070_valid x h

def lpqOrder10Cert1071 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3114,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 7, 9, 8, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 9, 9, 9, 8, 5, 1, 1, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 8, 9, 1, 1, 2, 9],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1071_valid : lpqSparseCertificateCheck lpqOrder10Cert1071 = true := by
  decide +kernel

theorem lpqOrder10Cert1071_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1071 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1071_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1071.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1071 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1071 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1071 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1071 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1071 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1071 lpqOrder10Cert1071_semantic_valid) s

theorem lpqOrder10Cert1071_real_primal_bound (x : Fin lpqOrder10Cert1071.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1071 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1071 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1071 lpqOrder10Cert1071_valid x h

def lpqOrder10Cert1072 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3115,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 9, 8, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1072_valid : lpqSparseCertificateCheck lpqOrder10Cert1072 = true := by
  decide +kernel

theorem lpqOrder10Cert1072_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1072 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1072_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1072.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1072 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1072 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1072 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1072 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1072 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1072 lpqOrder10Cert1072_semantic_valid) s

theorem lpqOrder10Cert1072_real_primal_bound (x : Fin lpqOrder10Cert1072.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1072 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1072 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1072 lpqOrder10Cert1072_valid x h

def lpqOrder10Cert1073 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3116,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 1, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 7, 9, 9, 5, 1, 1, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 3, 6, 9, 7, 9, 9, 9, 1, 1, 3, 9],
  demands := [(0, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1073_valid : lpqSparseCertificateCheck lpqOrder10Cert1073 = true := by
  decide +kernel

theorem lpqOrder10Cert1073_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1073 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1073_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1073.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1073 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1073 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1073 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1073 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1073 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1073 lpqOrder10Cert1073_semantic_valid) s

theorem lpqOrder10Cert1073_real_primal_bound (x : Fin lpqOrder10Cert1073.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1073 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1073 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1073 lpqOrder10Cert1073_valid x h

def lpqOrder10Cert1074 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3117,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1074_valid : lpqSparseCertificateCheck lpqOrder10Cert1074 = true := by
  decide +kernel

theorem lpqOrder10Cert1074_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1074 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1074_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1074.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1074 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1074 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1074 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1074 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1074 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1074 lpqOrder10Cert1074_semantic_valid) s

theorem lpqOrder10Cert1074_real_primal_bound (x : Fin lpqOrder10Cert1074.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1074 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1074 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1074 lpqOrder10Cert1074_valid x h

def lpqOrder10Cert1075 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3118,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 0, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1075_valid : lpqSparseCertificateCheck lpqOrder10Cert1075 = true := by
  decide +kernel

theorem lpqOrder10Cert1075_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1075 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1075_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1075.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1075 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1075 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1075 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1075 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1075 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1075 lpqOrder10Cert1075_semantic_valid) s

theorem lpqOrder10Cert1075_real_primal_bound (x : Fin lpqOrder10Cert1075.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1075 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1075 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1075 lpqOrder10Cert1075_valid x h

def lpqOrder10Cert1076 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3119,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 1, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1076_valid : lpqSparseCertificateCheck lpqOrder10Cert1076 = true := by
  decide +kernel

theorem lpqOrder10Cert1076_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1076 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1076_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1076.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1076 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1076 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1076 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1076 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1076 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1076 lpqOrder10Cert1076_semantic_valid) s

theorem lpqOrder10Cert1076_real_primal_bound (x : Fin lpqOrder10Cert1076.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1076 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1076 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1076 lpqOrder10Cert1076_valid x h

def lpqOrder10Cert1077 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3120,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1077_valid : lpqSparseCertificateCheck lpqOrder10Cert1077 = true := by
  decide +kernel

theorem lpqOrder10Cert1077_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1077 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1077_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1077.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1077 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1077 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1077 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1077 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1077 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1077 lpqOrder10Cert1077_semantic_valid) s

theorem lpqOrder10Cert1077_real_primal_bound (x : Fin lpqOrder10Cert1077.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1077 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1077 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1077 lpqOrder10Cert1077_valid x h

def lpqOrder10Cert1078 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3125,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1078_valid : lpqSparseCertificateCheck lpqOrder10Cert1078 = true := by
  decide +kernel

theorem lpqOrder10Cert1078_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1078 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1078_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1078.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1078 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1078 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1078 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1078 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1078 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1078 lpqOrder10Cert1078_semantic_valid) s

theorem lpqOrder10Cert1078_real_primal_bound (x : Fin lpqOrder10Cert1078.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1078 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1078 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1078 lpqOrder10Cert1078_valid x h

def lpqOrder10Cert1079 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3126,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1079_valid : lpqSparseCertificateCheck lpqOrder10Cert1079 = true := by
  decide +kernel

theorem lpqOrder10Cert1079_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1079 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1079_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1079.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1079 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1079 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1079 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1079 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1079 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1079 lpqOrder10Cert1079_semantic_valid) s

theorem lpqOrder10Cert1079_real_primal_bound (x : Fin lpqOrder10Cert1079.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1079 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1079 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1079 lpqOrder10Cert1079_valid x h

def lpqOrder10Cert1080 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3127,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1080_valid : lpqSparseCertificateCheck lpqOrder10Cert1080 = true := by
  decide +kernel

theorem lpqOrder10Cert1080_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1080 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1080_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1080.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1080 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1080 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1080 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1080 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1080 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1080 lpqOrder10Cert1080_semantic_valid) s

theorem lpqOrder10Cert1080_real_primal_bound (x : Fin lpqOrder10Cert1080.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1080 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1080 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1080 lpqOrder10Cert1080_valid x h

def lpqOrder10Cert1081 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3129,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1081_valid : lpqSparseCertificateCheck lpqOrder10Cert1081 = true := by
  decide +kernel

theorem lpqOrder10Cert1081_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1081 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1081_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1081.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1081 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1081 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1081 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1081 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1081 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1081 lpqOrder10Cert1081_semantic_valid) s

theorem lpqOrder10Cert1081_real_primal_bound (x : Fin lpqOrder10Cert1081.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1081 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1081 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1081 lpqOrder10Cert1081_valid x h

def lpqOrder10Cert1082 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3130,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 1, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 9, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 6, 9, 7, 9, 9, 9, 1, 1, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1082_valid : lpqSparseCertificateCheck lpqOrder10Cert1082 = true := by
  decide +kernel

theorem lpqOrder10Cert1082_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1082 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1082_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1082.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1082 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1082 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1082 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1082 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1082 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1082 lpqOrder10Cert1082_semantic_valid) s

theorem lpqOrder10Cert1082_real_primal_bound (x : Fin lpqOrder10Cert1082.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1082 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1082 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1082 lpqOrder10Cert1082_valid x h

def lpqOrder10Cert1083 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3131,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 9, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1083_valid : lpqSparseCertificateCheck lpqOrder10Cert1083 = true := by
  decide +kernel

theorem lpqOrder10Cert1083_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1083 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1083_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1083.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1083 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1083 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1083 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1083 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1083 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1083 lpqOrder10Cert1083_semantic_valid) s

theorem lpqOrder10Cert1083_real_primal_bound (x : Fin lpqOrder10Cert1083.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1083 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1083 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1083 lpqOrder10Cert1083_valid x h

def lpqOrder10Cert1084 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3132,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 0, 0, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 6, 9, 3, 8, 8, 0, 0, 3, 3, 8, 6, 9, 8, 4, 8, 0, 0, 4, 4, 8, 6, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1084_valid : lpqSparseCertificateCheck lpqOrder10Cert1084 = true := by
  decide +kernel

theorem lpqOrder10Cert1084_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1084 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1084_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1084.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1084 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1084 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1084 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1084 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1084 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1084 lpqOrder10Cert1084_semantic_valid) s

theorem lpqOrder10Cert1084_real_primal_bound (x : Fin lpqOrder10Cert1084.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1084 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1084 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1084 lpqOrder10Cert1084_valid x h

def lpqOrder10Cert1085 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3133,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 6, 9, 9, 9, 9, 9, 1, 1, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1085_valid : lpqSparseCertificateCheck lpqOrder10Cert1085 = true := by
  decide +kernel

theorem lpqOrder10Cert1085_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1085 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1085_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1085.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1085 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1085 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1085 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1085 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1085 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1085 lpqOrder10Cert1085_semantic_valid) s

theorem lpqOrder10Cert1085_real_primal_bound (x : Fin lpqOrder10Cert1085.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1085 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1085 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1085 lpqOrder10Cert1085_valid x h

def lpqOrder10Cert1086 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3134,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1086_valid : lpqSparseCertificateCheck lpqOrder10Cert1086 = true := by
  decide +kernel

theorem lpqOrder10Cert1086_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1086 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1086_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1086.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1086 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1086 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1086 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1086 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1086 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1086 lpqOrder10Cert1086_semantic_valid) s

theorem lpqOrder10Cert1086_real_primal_bound (x : Fin lpqOrder10Cert1086.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1086 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1086 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1086 lpqOrder10Cert1086_valid x h

def lpqOrder10Cert1087 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3137,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1087_valid : lpqSparseCertificateCheck lpqOrder10Cert1087 = true := by
  decide +kernel

theorem lpqOrder10Cert1087_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1087 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1087_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1087.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1087 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1087 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1087 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1087 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1087 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1087 lpqOrder10Cert1087_semantic_valid) s

theorem lpqOrder10Cert1087_real_primal_bound (x : Fin lpqOrder10Cert1087.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1087 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1087 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1087 lpqOrder10Cert1087_valid x h

def lpqOrder10Cert1088 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3138,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1088_valid : lpqSparseCertificateCheck lpqOrder10Cert1088 = true := by
  decide +kernel

theorem lpqOrder10Cert1088_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1088 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1088_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1088.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1088 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1088 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1088 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1088 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1088 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1088 lpqOrder10Cert1088_semantic_valid) s

theorem lpqOrder10Cert1088_real_primal_bound (x : Fin lpqOrder10Cert1088.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1088 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1088 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1088 lpqOrder10Cert1088_valid x h

def lpqOrder10Cert1089 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3139,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 2, 6, 1, 7, 8, 9, 9, 1, 1, 1, 2, 7, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 7, 7, 9, 9, 4, 9, 0, 2, 2, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 2, 7, 7, 7, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1089_valid : lpqSparseCertificateCheck lpqOrder10Cert1089 = true := by
  decide +kernel

theorem lpqOrder10Cert1089_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1089 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1089_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1089.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1089 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1089 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1089 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1089 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1089 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1089 lpqOrder10Cert1089_semantic_valid) s

theorem lpqOrder10Cert1089_real_primal_bound (x : Fin lpqOrder10Cert1089.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1089 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1089 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1089 lpqOrder10Cert1089_valid x h

def lpqOrder10Cert1090 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3140,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 1, 2, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 7, 7, 9, 9, 9, 5, 0, 2, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 7, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1090_valid : lpqSparseCertificateCheck lpqOrder10Cert1090 = true := by
  decide +kernel

theorem lpqOrder10Cert1090_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1090 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1090_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1090.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1090 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1090 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1090 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1090 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1090 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1090 lpqOrder10Cert1090_semantic_valid) s

theorem lpqOrder10Cert1090_real_primal_bound (x : Fin lpqOrder10Cert1090.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1090 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1090 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1090 lpqOrder10Cert1090_valid x h

def lpqOrder10Cert1091 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3141,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 0, 2, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1091_valid : lpqSparseCertificateCheck lpqOrder10Cert1091 = true := by
  decide +kernel

theorem lpqOrder10Cert1091_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1091 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1091_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1091.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1091 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1091 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1091 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1091 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1091 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1091 lpqOrder10Cert1091_semantic_valid) s

theorem lpqOrder10Cert1091_real_primal_bound (x : Fin lpqOrder10Cert1091.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1091 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1091 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1091 lpqOrder10Cert1091_valid x h

def lpqOrder10Cert1092 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3142,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 1, 2, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1092_valid : lpqSparseCertificateCheck lpqOrder10Cert1092 = true := by
  decide +kernel

theorem lpqOrder10Cert1092_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1092 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1092_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1092.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1092 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1092 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1092 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1092 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1092 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1092 lpqOrder10Cert1092_semantic_valid) s

theorem lpqOrder10Cert1092_real_primal_bound (x : Fin lpqOrder10Cert1092.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1092 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1092 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1092 lpqOrder10Cert1092_valid x h

def lpqOrder10Cert1093 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3143,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 0, 2, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 6, 9, 3, 8, 8, 0, 0, 3, 3, 8, 6, 9, 8, 4, 8, 0, 0, 4, 4, 8, 6, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 7, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1093_valid : lpqSparseCertificateCheck lpqOrder10Cert1093 = true := by
  decide +kernel

theorem lpqOrder10Cert1093_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1093 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1093_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1093.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1093 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1093 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1093 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1093 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1093 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1093 lpqOrder10Cert1093_semantic_valid) s

theorem lpqOrder10Cert1093_real_primal_bound (x : Fin lpqOrder10Cert1093.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1093 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1093 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1093 lpqOrder10Cert1093_valid x h

def lpqOrder10Cert1094 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3144,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 1, 2, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 7, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1094_valid : lpqSparseCertificateCheck lpqOrder10Cert1094 = true := by
  decide +kernel

theorem lpqOrder10Cert1094_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1094 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1094_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1094.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1094 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1094 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1094 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1094 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1094 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1094 lpqOrder10Cert1094_semantic_valid) s

theorem lpqOrder10Cert1094_real_primal_bound (x : Fin lpqOrder10Cert1094.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1094 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1094 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1094 lpqOrder10Cert1094_valid x h

def lpqOrder10Cert1095 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3145,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 2, 2, 6, 1, 7, 8, 8, 8, 1, 1, 2, 2, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 7, 7, 8, 3, 8, 8, 0, 2, 3, 3, 7, 7, 8, 8, 4, 8, 0, 2, 4, 4, 7, 7, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 2, 2, 7, 7, 7, 8, 8, 8, 0, 7, 2, 2, 7, 7, 8, 8, 8, 8, 0, 2, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1095_valid : lpqSparseCertificateCheck lpqOrder10Cert1095 = true := by
  decide +kernel

theorem lpqOrder10Cert1095_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1095 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1095_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1095.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1095 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1095 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1095 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1095 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1095 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1095 lpqOrder10Cert1095_semantic_valid) s

theorem lpqOrder10Cert1095_real_primal_bound (x : Fin lpqOrder10Cert1095.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1095 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1095 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1095 lpqOrder10Cert1095_valid x h

def lpqOrder10Cert1096 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3146,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 2, 0, 6, 1, 7, 9, 9, 9, 1, 1, 2, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 9, 7, 8, 3, 8, 8, 0, 2, 3, 3, 9, 7, 8, 8, 4, 8, 0, 2, 4, 4, 9, 7, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 2, 0, 7, 7, 7, 9, 9, 9, 0, 7, 2, 0, 7, 7, 8, 8, 8, 8, 0, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1096_valid : lpqSparseCertificateCheck lpqOrder10Cert1096 = true := by
  decide +kernel

theorem lpqOrder10Cert1096_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1096 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1096_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1096.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1096 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1096 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1096 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1096 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1096 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1096 lpqOrder10Cert1096_semantic_valid) s

theorem lpqOrder10Cert1096_real_primal_bound (x : Fin lpqOrder10Cert1096.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1096 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1096 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1096 lpqOrder10Cert1096_valid x h

def lpqOrder10Cert1097 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3147,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 2, 0, 6, 1, 7, 9, 9, 9, 1, 1, 2, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 9, 9, 8, 3, 8, 8, 0, 2, 3, 3, 9, 9, 8, 8, 4, 8, 0, 2, 4, 4, 9, 9, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 2, 0, 7, 7, 7, 9, 9, 9, 0, 7, 2, 0, 7, 7, 8, 8, 8, 8, 0, 2, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1097_valid : lpqSparseCertificateCheck lpqOrder10Cert1097 = true := by
  decide +kernel

theorem lpqOrder10Cert1097_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1097 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1097_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1097.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1097 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1097 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1097 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1097 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1097 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1097 lpqOrder10Cert1097_semantic_valid) s

theorem lpqOrder10Cert1097_real_primal_bound (x : Fin lpqOrder10Cert1097.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1097 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1097 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1097 lpqOrder10Cert1097_valid x h

def lpqOrder10Cert1098 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3152,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1098_valid : lpqSparseCertificateCheck lpqOrder10Cert1098 = true := by
  decide +kernel

theorem lpqOrder10Cert1098_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1098 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1098_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1098.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1098 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1098 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1098 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1098 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1098 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1098 lpqOrder10Cert1098_semantic_valid) s

theorem lpqOrder10Cert1098_real_primal_bound (x : Fin lpqOrder10Cert1098.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1098 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1098 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1098 lpqOrder10Cert1098_valid x h

def lpqOrder10Cert1099 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3153,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1099_valid : lpqSparseCertificateCheck lpqOrder10Cert1099 = true := by
  decide +kernel

theorem lpqOrder10Cert1099_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1099 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1099_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1099.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1099 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1099 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1099 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1099 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1099 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1099 lpqOrder10Cert1099_semantic_valid) s

theorem lpqOrder10Cert1099_real_primal_bound (x : Fin lpqOrder10Cert1099.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1099 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1099 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1099 lpqOrder10Cert1099_valid x h

def lpqOrder10Cert1100 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3154,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 0, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1100_valid : lpqSparseCertificateCheck lpqOrder10Cert1100 = true := by
  decide +kernel

theorem lpqOrder10Cert1100_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1100 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1100_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1100.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1100 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1100 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1100 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1100 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1100 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1100 lpqOrder10Cert1100_semantic_valid) s

theorem lpqOrder10Cert1100_real_primal_bound (x : Fin lpqOrder10Cert1100.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1100 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1100 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1100 lpqOrder10Cert1100_valid x h

def lpqOrder10Cert1101 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3155,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1101_valid : lpqSparseCertificateCheck lpqOrder10Cert1101 = true := by
  decide +kernel

theorem lpqOrder10Cert1101_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1101 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1101_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1101.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1101 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1101 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1101 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1101 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1101 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1101 lpqOrder10Cert1101_semantic_valid) s

theorem lpqOrder10Cert1101_real_primal_bound (x : Fin lpqOrder10Cert1101.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1101 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1101 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1101 lpqOrder10Cert1101_valid x h

def lpqOrder10Cert1102 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3156,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1102_valid : lpqSparseCertificateCheck lpqOrder10Cert1102 = true := by
  decide +kernel

theorem lpqOrder10Cert1102_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1102 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1102_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1102.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1102 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1102 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1102 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1102 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1102 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1102 lpqOrder10Cert1102_semantic_valid) s

theorem lpqOrder10Cert1102_real_primal_bound (x : Fin lpqOrder10Cert1102.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1102 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1102 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1102 lpqOrder10Cert1102_valid x h

def lpqOrder10Cert1103 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3158,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1103_valid : lpqSparseCertificateCheck lpqOrder10Cert1103 = true := by
  decide +kernel

theorem lpqOrder10Cert1103_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1103 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1103_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1103.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1103 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1103 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1103 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1103 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1103 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1103 lpqOrder10Cert1103_semantic_valid) s

theorem lpqOrder10Cert1103_real_primal_bound (x : Fin lpqOrder10Cert1103.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1103 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1103 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1103 lpqOrder10Cert1103_valid x h

end Erdos23
