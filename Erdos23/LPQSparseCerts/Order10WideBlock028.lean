module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3687,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1344_valid : lpqSparseCertificateCheck lpqOrder10Cert1344 = true := by
  decide +kernel

theorem lpqOrder10Cert1344_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1344 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1344_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1344.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1344 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1344 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1344 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1344 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1344 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1344 lpqOrder10Cert1344_semantic_valid) s

theorem lpqOrder10Cert1344_real_primal_bound (x : Fin lpqOrder10Cert1344.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1344 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1344 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1344 lpqOrder10Cert1344_valid x h

def lpqOrder10Cert1345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3688,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 6, 7, 7, 9, 5, 0, 0, 4, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 4, 9, 6, 7, 7, 9, 9, 0, 0, 4, 9],
  demands := [(1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1345_valid : lpqSparseCertificateCheck lpqOrder10Cert1345 = true := by
  decide +kernel

theorem lpqOrder10Cert1345_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1345 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1345_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1345.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1345 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1345 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1345 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1345 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1345 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1345 lpqOrder10Cert1345_semantic_valid) s

theorem lpqOrder10Cert1345_real_primal_bound (x : Fin lpqOrder10Cert1345.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1345 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1345 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1345 lpqOrder10Cert1345_valid x h

def lpqOrder10Cert1346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3689,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1346_valid : lpqSparseCertificateCheck lpqOrder10Cert1346 = true := by
  decide +kernel

theorem lpqOrder10Cert1346_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1346 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1346_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1346.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1346 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1346 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1346 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1346 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1346 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1346 lpqOrder10Cert1346_semantic_valid) s

theorem lpqOrder10Cert1346_real_primal_bound (x : Fin lpqOrder10Cert1346.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1346 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1346 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1346 lpqOrder10Cert1346_valid x h

def lpqOrder10Cert1347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3690,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 4, 4, 1, 3, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 2, 0, 6, 1, 7, 7, 9, 9, 1, 0, 2, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 0, 7, 6, 7, 3, 8, 8, 0, 3, 3, 0, 9, 6, 8, 8, 4, 8, 0, 2, 4, 4, 9, 6, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 2, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 7, 6, 8, 8, 8, 8, 0, 2, 8, 4, 9, 6, 7, 7, 9, 9, 0, 0, 4, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1347_valid : lpqSparseCertificateCheck lpqOrder10Cert1347 = true := by
  decide +kernel

theorem lpqOrder10Cert1347_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1347 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1347_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1347.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1347 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1347 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1347 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1347 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1347 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1347 lpqOrder10Cert1347_semantic_valid) s

theorem lpqOrder10Cert1347_real_primal_bound (x : Fin lpqOrder10Cert1347.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1347 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1347 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1347 lpqOrder10Cert1347_valid x h

def lpqOrder10Cert1348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3691,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 0, 7, 6, 7, 3, 8, 8, 0, 3, 3, 0, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1348_valid : lpqSparseCertificateCheck lpqOrder10Cert1348 = true := by
  decide +kernel

theorem lpqOrder10Cert1348_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1348 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1348_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1348.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1348 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1348 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1348 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1348 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1348 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1348 lpqOrder10Cert1348_semantic_valid) s

theorem lpqOrder10Cert1348_real_primal_bound (x : Fin lpqOrder10Cert1348.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1348 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1348 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1348 lpqOrder10Cert1348_valid x h

def lpqOrder10Cert1349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3692,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 0, 7, 8, 7, 3, 8, 8, 0, 3, 3, 0, 9, 8, 8, 8, 4, 8, 1, 2, 4, 4, 9, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 4, 9, 6, 7, 7, 9, 9, 0, 0, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1349_valid : lpqSparseCertificateCheck lpqOrder10Cert1349 = true := by
  decide +kernel

theorem lpqOrder10Cert1349_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1349 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1349_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1349.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1349 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1349 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1349 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1349 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1349 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1349 lpqOrder10Cert1349_semantic_valid) s

theorem lpqOrder10Cert1349_real_primal_bound (x : Fin lpqOrder10Cert1349.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1349 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1349 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1349 lpqOrder10Cert1349_valid x h

def lpqOrder10Cert1350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3693,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 0, 7, 8, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1350_valid : lpqSparseCertificateCheck lpqOrder10Cert1350 = true := by
  decide +kernel

theorem lpqOrder10Cert1350_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1350 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1350_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1350.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1350 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1350 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1350 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1350 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1350 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1350 lpqOrder10Cert1350_semantic_valid) s

theorem lpqOrder10Cert1350_real_primal_bound (x : Fin lpqOrder10Cert1350.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1350 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1350 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1350 lpqOrder10Cert1350_valid x h

def lpqOrder10Cert1351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3698,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 2, 4, 4, 0, 2, 3, 5, 3, 1, 4, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 1, 7, 8, 7, 3, 9, 9, 0, 3, 3, 1, 6, 9, 8, 8, 4, 9, 1, 0, 1, 4, 6, 9, 8, 8, 9, 5, 1, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 1, 7, 6, 7, 7, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 6, 9, 8, 8, 9, 9, 1, 0, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1351_valid : lpqSparseCertificateCheck lpqOrder10Cert1351 = true := by
  decide +kernel

theorem lpqOrder10Cert1351_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1351 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1351_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1351.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1351 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1351 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1351 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1351 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1351 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1351 lpqOrder10Cert1351_semantic_valid) s

theorem lpqOrder10Cert1351_real_primal_bound (x : Fin lpqOrder10Cert1351.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1351 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1351 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1351 lpqOrder10Cert1351_valid x h

def lpqOrder10Cert1352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3699,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 4, 6, 3, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 4, 6, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 5, 2, 0, 2, 4, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 7, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 1, 7, 6, 7, 3, 8, 9, 0, 3, 0, 1, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 6, 9, 8, 7, 9, 5, 1, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 6, 9, 8, 7, 9, 9, 1, 0, 1, 9],
  demands := [(0, 5), (1, 3), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1352_valid : lpqSparseCertificateCheck lpqOrder10Cert1352 = true := by
  decide +kernel

theorem lpqOrder10Cert1352_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1352 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1352_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1352.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1352 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1352 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1352 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1352 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1352 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1352 lpqOrder10Cert1352_semantic_valid) s

theorem lpqOrder10Cert1352_real_primal_bound (x : Fin lpqOrder10Cert1352.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1352 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1352 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1352 lpqOrder10Cert1352_valid x h

def lpqOrder10Cert1353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3700,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 5, 2, 0, 2, 4, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 7, 7, 9, 9, 1, 0, 0, 1, 7, 6, 2, 7, 8, 9, 0, 2, 2, 4, 7, 6, 7, 3, 8, 9, 0, 3, 3, 4, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 8, 8, 9, 5, 1, 0, 4, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 4, 6, 9, 8, 8, 9, 9, 1, 0, 4, 9],
  demands := [(0, 5), (1, 2), (1, 3), (2, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(273, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1353_valid : lpqSparseCertificateCheck lpqOrder10Cert1353 = true := by
  decide +kernel

theorem lpqOrder10Cert1353_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1353 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1353_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1353.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1353 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1353 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1353 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1353 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1353 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1353 lpqOrder10Cert1353_semantic_valid) s

theorem lpqOrder10Cert1353_real_primal_bound (x : Fin lpqOrder10Cert1353.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1353 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1353 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1353 lpqOrder10Cert1353_valid x h

def lpqOrder10Cert1354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3701,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 5, 2, 0, 2, 4, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 1, 7, 8, 7, 3, 8, 9, 0, 3, 3, 1, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 6, 9, 8, 8, 9, 5, 1, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 1, 7, 6, 7, 7, 8, 9, 0, 7, 2, 1, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 8, 8, 9, 9, 1, 0, 1, 9],
  demands := [(0, 4), (0, 5), (2, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1354_valid : lpqSparseCertificateCheck lpqOrder10Cert1354 = true := by
  decide +kernel

theorem lpqOrder10Cert1354_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1354 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1354_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1354.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1354 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1354 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1354 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1354 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1354 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1354 lpqOrder10Cert1354_semantic_valid) s

theorem lpqOrder10Cert1354_real_primal_bound (x : Fin lpqOrder10Cert1354.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1354 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1354 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1354 lpqOrder10Cert1354_valid x h

def lpqOrder10Cert1355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3702,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 1, 7, 8, 7, 3, 8, 9, 0, 3, 3, 1, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 8, 8, 9, 5, 1, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 8, 8, 9, 9, 1, 0, 1, 9],
  demands := [(0, 5), (2, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1355_valid : lpqSparseCertificateCheck lpqOrder10Cert1355 = true := by
  decide +kernel

theorem lpqOrder10Cert1355_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1355 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1355_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1355.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1355 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1355 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1355 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1355 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1355 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1355 lpqOrder10Cert1355_semantic_valid) s

theorem lpqOrder10Cert1355_real_primal_bound (x : Fin lpqOrder10Cert1355.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1355 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1355 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1355 lpqOrder10Cert1355_valid x h

def lpqOrder10Cert1356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3703,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 4, 2, 3, 1, 3, 3, 1, 1, 2, 4, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 2, 6, 1, 7, 7, 8, 8, 1, 0, 1, 4, 7, 6, 2, 7, 9, 9, 0, 2, 4, 2, 7, 6, 7, 3, 9, 9, 0, 3, 4, 3, 6, 8, 9, 9, 4, 8, 1, 2, 4, 4, 6, 8, 9, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 2, 7, 6, 7, 7, 9, 9, 0, 7, 1, 2, 6, 8, 9, 9, 8, 8, 1, 0, 8, 4, 7, 8, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1356_valid : lpqSparseCertificateCheck lpqOrder10Cert1356 = true := by
  decide +kernel

theorem lpqOrder10Cert1356_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1356 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1356_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1356.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1356 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1356 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1356 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1356 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1356 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1356 lpqOrder10Cert1356_semantic_valid) s

theorem lpqOrder10Cert1356_real_primal_bound (x : Fin lpqOrder10Cert1356.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1356 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1356 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1356 lpqOrder10Cert1356_valid x h

def lpqOrder10Cert1357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3704,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 4, 2, 3, 1, 3, 3, 1, 1, 2, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 7, 7, 8, 8, 1, 0, 1, 0, 7, 6, 2, 7, 9, 9, 0, 2, 4, 2, 7, 6, 7, 3, 9, 9, 0, 3, 4, 3, 9, 8, 9, 9, 4, 8, 1, 0, 4, 4, 9, 8, 9, 9, 8, 5, 1, 0, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 1, 0, 6, 8, 9, 9, 8, 8, 1, 0, 8, 4, 9, 6, 9, 9, 9, 9, 0, 0, 4, 9],
  demands := [(1, 2), (1, 3), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1357_valid : lpqSparseCertificateCheck lpqOrder10Cert1357 = true := by
  decide +kernel

theorem lpqOrder10Cert1357_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1357 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1357_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1357.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1357 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1357 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1357 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1357 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1357 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1357 lpqOrder10Cert1357_semantic_valid) s

theorem lpqOrder10Cert1357_real_primal_bound (x : Fin lpqOrder10Cert1357.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1357 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1357 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1357 lpqOrder10Cert1357_valid x h

def lpqOrder10Cert1358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3705,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 4, 2, 3, 1, 3, 3, 1, 1, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 9, 9, 8, 8, 1, 0, 1, 1, 7, 9, 2, 7, 9, 9, 0, 2, 1, 2, 7, 9, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 9, 9, 4, 8, 1, 0, 4, 4, 9, 8, 9, 9, 8, 5, 1, 0, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 1, 0, 6, 8, 9, 9, 8, 8, 1, 0, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1358_valid : lpqSparseCertificateCheck lpqOrder10Cert1358 = true := by
  decide +kernel

theorem lpqOrder10Cert1358_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1358 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1358_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1358.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1358 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1358 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1358 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1358 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1358 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1358 lpqOrder10Cert1358_semantic_valid) s

theorem lpqOrder10Cert1358_real_primal_bound (x : Fin lpqOrder10Cert1358.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1358 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1358 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1358 lpqOrder10Cert1358_valid x h

def lpqOrder10Cert1359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3712,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 9, 7, 7, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 7, 7, 9, 9, 0, 0, 1, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1359_valid : lpqSparseCertificateCheck lpqOrder10Cert1359 = true := by
  decide +kernel

theorem lpqOrder10Cert1359_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1359 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1359_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1359.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1359 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1359 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1359 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1359 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1359 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1359 lpqOrder10Cert1359_semantic_valid) s

theorem lpqOrder10Cert1359_real_primal_bound (x : Fin lpqOrder10Cert1359.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1359 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1359 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1359 lpqOrder10Cert1359_valid x h

def lpqOrder10Cert1360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3713,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1360_valid : lpqSparseCertificateCheck lpqOrder10Cert1360 = true := by
  decide +kernel

theorem lpqOrder10Cert1360_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1360 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1360_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1360.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1360 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1360 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1360 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1360 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1360 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1360 lpqOrder10Cert1360_semantic_valid) s

theorem lpqOrder10Cert1360_real_primal_bound (x : Fin lpqOrder10Cert1360.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1360 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1360 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1360 lpqOrder10Cert1360_valid x h

def lpqOrder10Cert1361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3714,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 9, 7, 8, 8, 1, 0, 1, 1, 7, 9, 2, 7, 9, 9, 0, 2, 0, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 2, 8, 8, 9, 7, 4, 8, 0, 0, 4, 4, 8, 8, 9, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 1, 6, 9, 9, 7, 9, 9, 1, 2, 1, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1361_valid : lpqSparseCertificateCheck lpqOrder10Cert1361 = true := by
  decide +kernel

theorem lpqOrder10Cert1361_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1361 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1361_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1361.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1361 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1361 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1361 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1361 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1361 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1361 lpqOrder10Cert1361_semantic_valid) s

theorem lpqOrder10Cert1361_real_primal_bound (x : Fin lpqOrder10Cert1361.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1361 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1361 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1361 lpqOrder10Cert1361_valid x h

def lpqOrder10Cert1362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3715,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 9, 7, 8, 8, 1, 0, 1, 1, 7, 9, 2, 7, 9, 9, 0, 2, 0, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 9, 7, 4, 8, 0, 0, 4, 4, 8, 8, 9, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1362_valid : lpqSparseCertificateCheck lpqOrder10Cert1362 = true := by
  decide +kernel

theorem lpqOrder10Cert1362_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1362 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1362_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1362.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1362 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1362 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1362 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1362 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1362 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1362 lpqOrder10Cert1362_semantic_valid) s

theorem lpqOrder10Cert1362_real_primal_bound (x : Fin lpqOrder10Cert1362.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1362 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1362 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1362 lpqOrder10Cert1362_valid x h

def lpqOrder10Cert1363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3716,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 1, 4, 7, 6, 2, 7, 9, 9, 0, 2, 0, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 4, 7, 8, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(1, 2), (1, 3), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1363_valid : lpqSparseCertificateCheck lpqOrder10Cert1363 = true := by
  decide +kernel

theorem lpqOrder10Cert1363_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1363 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1363_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1363.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1363 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1363 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1363 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1363 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1363 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1363 lpqOrder10Cert1363_semantic_valid) s

theorem lpqOrder10Cert1363_real_primal_bound (x : Fin lpqOrder10Cert1363.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1363 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1363 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1363 lpqOrder10Cert1363_valid x h

def lpqOrder10Cert1364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3717,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 1, 0, 7, 6, 2, 7, 9, 9, 0, 2, 0, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1364_valid : lpqSparseCertificateCheck lpqOrder10Cert1364 = true := by
  decide +kernel

theorem lpqOrder10Cert1364_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1364 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1364_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1364.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1364 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1364 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1364 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1364 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1364 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1364 lpqOrder10Cert1364_semantic_valid) s

theorem lpqOrder10Cert1364_real_primal_bound (x : Fin lpqOrder10Cert1364.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1364 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1364 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1364 lpqOrder10Cert1364_valid x h

def lpqOrder10Cert1365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3718,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 9, 9, 8, 8, 1, 0, 1, 1, 7, 9, 2, 7, 9, 9, 0, 2, 0, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1365_valid : lpqSparseCertificateCheck lpqOrder10Cert1365 = true := by
  decide +kernel

theorem lpqOrder10Cert1365_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1365 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1365_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1365.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1365 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1365 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1365 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1365 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1365 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1365 lpqOrder10Cert1365_semantic_valid) s

theorem lpqOrder10Cert1365_real_primal_bound (x : Fin lpqOrder10Cert1365.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1365 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1365 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1365 lpqOrder10Cert1365_valid x h

def lpqOrder10Cert1366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3719,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 9, 9, 8, 8, 1, 0, 1, 1, 7, 9, 2, 7, 9, 9, 0, 2, 0, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1366_valid : lpqSparseCertificateCheck lpqOrder10Cert1366 = true := by
  decide +kernel

theorem lpqOrder10Cert1366_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1366 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1366_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1366.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1366 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1366 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1366 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1366 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1366 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1366 lpqOrder10Cert1366_semantic_valid) s

theorem lpqOrder10Cert1366_real_primal_bound (x : Fin lpqOrder10Cert1366.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1366 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1366 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1366 lpqOrder10Cert1366_valid x h

def lpqOrder10Cert1367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3723,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 9, 6, 9, 7, 9, 9, 0, 0, 2, 9],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1367_valid : lpqSparseCertificateCheck lpqOrder10Cert1367 = true := by
  decide +kernel

theorem lpqOrder10Cert1367_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1367 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1367_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1367.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1367 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1367 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1367 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1367 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1367 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1367 lpqOrder10Cert1367_semantic_valid) s

theorem lpqOrder10Cert1367_real_primal_bound (x : Fin lpqOrder10Cert1367.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1367 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1367 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1367 lpqOrder10Cert1367_valid x h

def lpqOrder10Cert1368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3724,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1368_valid : lpqSparseCertificateCheck lpqOrder10Cert1368 = true := by
  decide +kernel

theorem lpqOrder10Cert1368_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1368 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1368_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1368.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1368 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1368 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1368 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1368 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1368 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1368 lpqOrder10Cert1368_semantic_valid) s

theorem lpqOrder10Cert1368_real_primal_bound (x : Fin lpqOrder10Cert1368.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1368 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1368 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1368 lpqOrder10Cert1368_valid x h

def lpqOrder10Cert1369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3725,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 9, 7, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 2, 8, 9, 8, 7, 4, 8, 0, 0, 4, 4, 8, 9, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 9, 9, 7, 9, 9, 1, 2, 2, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1369_valid : lpqSparseCertificateCheck lpqOrder10Cert1369 = true := by
  decide +kernel

theorem lpqOrder10Cert1369_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1369 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1369_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1369.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1369 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1369 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1369 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1369 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1369 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1369 lpqOrder10Cert1369_semantic_valid) s

theorem lpqOrder10Cert1369_real_primal_bound (x : Fin lpqOrder10Cert1369.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1369 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1369 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1369 lpqOrder10Cert1369_valid x h

def lpqOrder10Cert1370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3726,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 9, 7, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 0, 8, 9, 8, 7, 4, 8, 0, 0, 4, 4, 8, 9, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1370_valid : lpqSparseCertificateCheck lpqOrder10Cert1370 = true := by
  decide +kernel

theorem lpqOrder10Cert1370_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1370 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1370_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1370.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1370 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1370 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1370 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1370 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1370 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1370 lpqOrder10Cert1370_semantic_valid) s

theorem lpqOrder10Cert1370_real_primal_bound (x : Fin lpqOrder10Cert1370.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1370 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1370 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1370 lpqOrder10Cert1370_valid x h

def lpqOrder10Cert1371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3727,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 9, 9, 1, 0, 0, 1, 7, 6, 2, 7, 8, 8, 0, 2, 2, 3, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 6, 7, 7, 8, 8, 0, 7, 0, 3, 8, 6, 8, 7, 8, 8, 0, 0, 8, 4, 6, 9, 7, 9, 9, 9, 1, 3, 4, 9],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1371_valid : lpqSparseCertificateCheck lpqOrder10Cert1371 = true := by
  decide +kernel

theorem lpqOrder10Cert1371_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1371 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1371_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1371.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1371 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1371 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1371 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1371 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1371 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1371 lpqOrder10Cert1371_semantic_valid) s

theorem lpqOrder10Cert1371_real_primal_bound (x : Fin lpqOrder10Cert1371.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1371 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1371 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1371 lpqOrder10Cert1371_valid x h

def lpqOrder10Cert1372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3728,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 0, 0, 1, 7, 6, 2, 7, 8, 8, 0, 2, 2, 0, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1372_valid : lpqSparseCertificateCheck lpqOrder10Cert1372 = true := by
  decide +kernel

theorem lpqOrder10Cert1372_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1372 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1372_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1372.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1372 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1372 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1372 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1372 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1372 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1372 lpqOrder10Cert1372_semantic_valid) s

theorem lpqOrder10Cert1372_real_primal_bound (x : Fin lpqOrder10Cert1372.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1372 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1372 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1372 lpqOrder10Cert1372_valid x h

def lpqOrder10Cert1373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3729,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 0, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 7, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1373_valid : lpqSparseCertificateCheck lpqOrder10Cert1373 = true := by
  decide +kernel

theorem lpqOrder10Cert1373_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1373 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1373_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1373.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1373 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1373 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1373 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1373 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1373 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1373 lpqOrder10Cert1373_semantic_valid) s

theorem lpqOrder10Cert1373_real_primal_bound (x : Fin lpqOrder10Cert1373.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1373 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1373 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1373 lpqOrder10Cert1373_valid x h

def lpqOrder10Cert1374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3730,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1374_valid : lpqSparseCertificateCheck lpqOrder10Cert1374 = true := by
  decide +kernel

theorem lpqOrder10Cert1374_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1374 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1374_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1374.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1374 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1374 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1374 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1374 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1374 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1374 lpqOrder10Cert1374_semantic_valid) s

theorem lpqOrder10Cert1374_real_primal_bound (x : Fin lpqOrder10Cert1374.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1374 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1374 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1374 lpqOrder10Cert1374_valid x h

def lpqOrder10Cert1375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3731,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1375_valid : lpqSparseCertificateCheck lpqOrder10Cert1375 = true := by
  decide +kernel

theorem lpqOrder10Cert1375_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1375 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1375_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1375.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1375 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1375 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1375 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1375 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1375 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1375 lpqOrder10Cert1375_semantic_valid) s

theorem lpqOrder10Cert1375_real_primal_bound (x : Fin lpqOrder10Cert1375.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1375 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1375 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1375 lpqOrder10Cert1375_valid x h

def lpqOrder10Cert1376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3732,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1376_valid : lpqSparseCertificateCheck lpqOrder10Cert1376 = true := by
  decide +kernel

theorem lpqOrder10Cert1376_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1376 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1376_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1376.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1376 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1376 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1376 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1376 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1376 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1376 lpqOrder10Cert1376_semantic_valid) s

theorem lpqOrder10Cert1376_real_primal_bound (x : Fin lpqOrder10Cert1376.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1376 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1376 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1376 lpqOrder10Cert1376_valid x h

def lpqOrder10Cert1377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3738,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 2, 2, 4, 0, 2, 3, 3, 3, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 2, 6, 9, 9, 8, 4, 9, 1, 2, 1, 4, 6, 9, 9, 8, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 1, 7, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 6, 9, 9, 8, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1377_valid : lpqSparseCertificateCheck lpqOrder10Cert1377 = true := by
  decide +kernel

theorem lpqOrder10Cert1377_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1377 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1377_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1377.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1377 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1377 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1377 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1377 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1377 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1377 lpqOrder10Cert1377_semantic_valid) s

theorem lpqOrder10Cert1377_real_primal_bound (x : Fin lpqOrder10Cert1377.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1377 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1377 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1377 lpqOrder10Cert1377_valid x h

def lpqOrder10Cert1378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3739,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 2, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 6, 9, 9, 8, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 1, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 9, 8, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1378_valid : lpqSparseCertificateCheck lpqOrder10Cert1378 = true := by
  decide +kernel

theorem lpqOrder10Cert1378_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1378 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1378_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1378.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1378 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1378 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1378 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1378 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1378 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1378 lpqOrder10Cert1378_semantic_valid) s

theorem lpqOrder10Cert1378_real_primal_bound (x : Fin lpqOrder10Cert1378.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1378 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1378 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1378 lpqOrder10Cert1378_valid x h

def lpqOrder10Cert1379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3740,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 2, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 8, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 8, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1379_valid : lpqSparseCertificateCheck lpqOrder10Cert1379 = true := by
  decide +kernel

theorem lpqOrder10Cert1379_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1379 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1379_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1379.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1379 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1379 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1379 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1379 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1379 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1379 lpqOrder10Cert1379_semantic_valid) s

theorem lpqOrder10Cert1379_real_primal_bound (x : Fin lpqOrder10Cert1379.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1379 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1379 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1379 lpqOrder10Cert1379_valid x h

def lpqOrder10Cert1380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3741,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 4, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 1, 6, 1, 8, 7, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 2, 2, 6, 8, 8, 7, 4, 8, 1, 2, 4, 4, 6, 8, 8, 7, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 1, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 7, 8, 8, 1, 2, 8, 1, 6, 9, 9, 7, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(443, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1380_valid : lpqSparseCertificateCheck lpqOrder10Cert1380 = true := by
  decide +kernel

theorem lpqOrder10Cert1380_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1380 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1380_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1380.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1380 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1380 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1380 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1380 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1380 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1380 lpqOrder10Cert1380_semantic_valid) s

theorem lpqOrder10Cert1380_real_primal_bound (x : Fin lpqOrder10Cert1380.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1380 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1380 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1380 lpqOrder10Cert1380_valid x h

def lpqOrder10Cert1381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3742,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 2, 0, 9, 8, 8, 7, 4, 8, 1, 2, 4, 4, 9, 8, 8, 7, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 8, 1, 2, 8, 1, 9, 9, 9, 7, 9, 9, 0, 0, 1, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1381_valid : lpqSparseCertificateCheck lpqOrder10Cert1381 = true := by
  decide +kernel

theorem lpqOrder10Cert1381_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1381 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1381_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1381.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1381 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1381 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1381 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1381 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1381 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1381 lpqOrder10Cert1381_semantic_valid) s

theorem lpqOrder10Cert1381_real_primal_bound (x : Fin lpqOrder10Cert1381.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1381 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1381 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1381 lpqOrder10Cert1381_valid x h

def lpqOrder10Cert1382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3743,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 1, 6, 1, 8, 9, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 3, 7, 9, 7, 3, 9, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 8, 1, 2, 4, 4, 6, 8, 8, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 1, 7, 6, 7, 7, 8, 8, 0, 7, 2, 3, 6, 8, 8, 9, 8, 8, 1, 2, 8, 1, 6, 9, 8, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1382_valid : lpqSparseCertificateCheck lpqOrder10Cert1382 = true := by
  decide +kernel

theorem lpqOrder10Cert1382_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1382 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1382_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1382.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1382 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1382 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1382 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1382 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1382 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1382 lpqOrder10Cert1382_semantic_valid) s

theorem lpqOrder10Cert1382_real_primal_bound (x : Fin lpqOrder10Cert1382.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1382 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1382 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1382 lpqOrder10Cert1382_valid x h

def lpqOrder10Cert1383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3744,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 9, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 0, 7, 9, 7, 3, 9, 9, 0, 3, 2, 3, 9, 8, 8, 9, 4, 8, 1, 2, 4, 4, 9, 8, 8, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 9, 8, 8, 1, 2, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1383_valid : lpqSparseCertificateCheck lpqOrder10Cert1383 = true := by
  decide +kernel

theorem lpqOrder10Cert1383_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1383 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1383_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1383.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1383 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1383 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1383 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1383 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1383 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1383 lpqOrder10Cert1383_semantic_valid) s

theorem lpqOrder10Cert1383_real_primal_bound (x : Fin lpqOrder10Cert1383.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1383 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1383 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1383 lpqOrder10Cert1383_valid x h

def lpqOrder10Cert1384 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3745,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 2, 6, 1, 8, 7, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 8, 1, 2, 4, 4, 6, 8, 8, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 7, 8, 8, 1, 2, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 3), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1384_valid : lpqSparseCertificateCheck lpqOrder10Cert1384 = true := by
  decide +kernel

theorem lpqOrder10Cert1384_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1384 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1384_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1384.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1384 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1384 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1384 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1384 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1384 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1384 lpqOrder10Cert1384_semantic_valid) s

theorem lpqOrder10Cert1384_real_primal_bound (x : Fin lpqOrder10Cert1384.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1384 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1384 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1384 lpqOrder10Cert1384_valid x h

def lpqOrder10Cert1385 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3746,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 2, 3, 9, 8, 8, 9, 4, 8, 1, 2, 4, 4, 9, 8, 8, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 8, 1, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1385_valid : lpqSparseCertificateCheck lpqOrder10Cert1385 = true := by
  decide +kernel

theorem lpqOrder10Cert1385_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1385 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1385_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1385.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1385 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1385 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1385 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1385 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1385 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1385 lpqOrder10Cert1385_semantic_valid) s

theorem lpqOrder10Cert1385_real_primal_bound (x : Fin lpqOrder10Cert1385.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1385 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1385 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1385 lpqOrder10Cert1385_valid x h

def lpqOrder10Cert1386 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3747,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 1, 6, 1, 8, 9, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 8, 1, 2, 4, 4, 6, 8, 8, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 1, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 9, 8, 8, 1, 2, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1386_valid : lpqSparseCertificateCheck lpqOrder10Cert1386 = true := by
  decide +kernel

theorem lpqOrder10Cert1386_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1386 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1386_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1386.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1386 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1386 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1386 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1386 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1386 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1386 lpqOrder10Cert1386_semantic_valid) s

theorem lpqOrder10Cert1386_real_primal_bound (x : Fin lpqOrder10Cert1386.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1386 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1386 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1386 lpqOrder10Cert1386_valid x h

def lpqOrder10Cert1387 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3748,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 9, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 2, 3, 9, 8, 8, 9, 4, 8, 1, 2, 4, 4, 9, 8, 8, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 9, 8, 8, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1387_valid : lpqSparseCertificateCheck lpqOrder10Cert1387 = true := by
  decide +kernel

theorem lpqOrder10Cert1387_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1387 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1387_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1387.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1387 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1387 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1387 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1387 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1387 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1387 lpqOrder10Cert1387_semantic_valid) s

theorem lpqOrder10Cert1387_real_primal_bound (x : Fin lpqOrder10Cert1387.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1387 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1387 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1387 lpqOrder10Cert1387_valid x h

def lpqOrder10Cert1388 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3751,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1388_valid : lpqSparseCertificateCheck lpqOrder10Cert1388 = true := by
  decide +kernel

theorem lpqOrder10Cert1388_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1388 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1388_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1388.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1388 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1388 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1388 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1388 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1388 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1388 lpqOrder10Cert1388_semantic_valid) s

theorem lpqOrder10Cert1388_real_primal_bound (x : Fin lpqOrder10Cert1388.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1388 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1388 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1388 lpqOrder10Cert1388_valid x h

def lpqOrder10Cert1389 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3752,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1389_valid : lpqSparseCertificateCheck lpqOrder10Cert1389 = true := by
  decide +kernel

theorem lpqOrder10Cert1389_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1389 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1389_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1389.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1389 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1389 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1389 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1389 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1389 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1389 lpqOrder10Cert1389_semantic_valid) s

theorem lpqOrder10Cert1389_real_primal_bound (x : Fin lpqOrder10Cert1389.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1389 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1389 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1389 lpqOrder10Cert1389_valid x h

def lpqOrder10Cert1390 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3753,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 9, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 0, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1390_valid : lpqSparseCertificateCheck lpqOrder10Cert1390 = true := by
  decide +kernel

theorem lpqOrder10Cert1390_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1390 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1390_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1390.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1390 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1390 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1390 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1390 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1390 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1390 lpqOrder10Cert1390_semantic_valid) s

theorem lpqOrder10Cert1390_real_primal_bound (x : Fin lpqOrder10Cert1390.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1390 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1390 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1390 lpqOrder10Cert1390_valid x h

def lpqOrder10Cert1391 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3754,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1391_valid : lpqSparseCertificateCheck lpqOrder10Cert1391 = true := by
  decide +kernel

theorem lpqOrder10Cert1391_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1391 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1391_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1391.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1391 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1391 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1391 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1391 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1391 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1391 lpqOrder10Cert1391_semantic_valid) s

theorem lpqOrder10Cert1391_real_primal_bound (x : Fin lpqOrder10Cert1391.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1391 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1391 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1391 lpqOrder10Cert1391_valid x h

end Erdos23
