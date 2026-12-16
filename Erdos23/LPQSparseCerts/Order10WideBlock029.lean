module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1392 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3755,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 8, 9, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1392_valid : lpqSparseCertificateCheck lpqOrder10Cert1392 = true := by
  decide +kernel

theorem lpqOrder10Cert1392_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1392 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1392_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1392.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1392 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1392 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1392 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1392 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1392 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1392 lpqOrder10Cert1392_semantic_valid) s

theorem lpqOrder10Cert1392_real_primal_bound (x : Fin lpqOrder10Cert1392.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1392 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1392 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1392 lpqOrder10Cert1392_valid x h

def lpqOrder10Cert1393 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3756,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 9, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1393_valid : lpqSparseCertificateCheck lpqOrder10Cert1393 = true := by
  decide +kernel

theorem lpqOrder10Cert1393_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1393 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1393_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1393.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1393 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1393 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1393 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1393 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1393 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1393 lpqOrder10Cert1393_semantic_valid) s

theorem lpqOrder10Cert1393_real_primal_bound (x : Fin lpqOrder10Cert1393.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1393 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1393 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1393 lpqOrder10Cert1393_valid x h

def lpqOrder10Cert1394 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3758,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 2, 6, 1, 8, 8, 9, 9, 1, 0, 1, 2, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 3, 7, 8, 9, 9, 4, 9, 0, 2, 2, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 2, 7, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1394_valid : lpqSparseCertificateCheck lpqOrder10Cert1394 = true := by
  decide +kernel

theorem lpqOrder10Cert1394_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1394 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1394_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1394.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1394 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1394 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1394 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1394 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1394 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1394 lpqOrder10Cert1394_semantic_valid) s

theorem lpqOrder10Cert1394_real_primal_bound (x : Fin lpqOrder10Cert1394.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1394 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1394 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1394 lpqOrder10Cert1394_valid x h

def lpqOrder10Cert1395 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3759,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 2, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1395_valid : lpqSparseCertificateCheck lpqOrder10Cert1395 = true := by
  decide +kernel

theorem lpqOrder10Cert1395_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1395 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1395_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1395.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1395 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1395 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1395 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1395 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1395 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1395 lpqOrder10Cert1395_semantic_valid) s

theorem lpqOrder10Cert1395_real_primal_bound (x : Fin lpqOrder10Cert1395.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1395 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1395 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1395 lpqOrder10Cert1395_valid x h

def lpqOrder10Cert1396 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3760,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1396_valid : lpqSparseCertificateCheck lpqOrder10Cert1396 = true := by
  decide +kernel

theorem lpqOrder10Cert1396_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1396 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1396_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1396.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1396 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1396 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1396 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1396 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1396 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1396 lpqOrder10Cert1396_semantic_valid) s

theorem lpqOrder10Cert1396_real_primal_bound (x : Fin lpqOrder10Cert1396.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1396 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1396 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1396 lpqOrder10Cert1396_valid x h

def lpqOrder10Cert1397 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3761,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 8, 7, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1397_valid : lpqSparseCertificateCheck lpqOrder10Cert1397 = true := by
  decide +kernel

theorem lpqOrder10Cert1397_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1397 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1397_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1397.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1397 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1397 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1397 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1397 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1397 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1397 lpqOrder10Cert1397_semantic_valid) s

theorem lpqOrder10Cert1397_real_primal_bound (x : Fin lpqOrder10Cert1397.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1397 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1397 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1397 lpqOrder10Cert1397_valid x h

def lpqOrder10Cert1398 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3762,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 4, 4, 6, 6, 1, 3, 5, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 4, 6, 2, 2, 0, 2, 5, 3, 1, 1, 4, 6, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 2, 2, 6, 1, 7, 7, 8, 8, 1, 0, 2, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 3, 7, 6, 8, 8, 4, 8, 0, 2, 4, 4, 7, 6, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 2, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 7, 6, 8, 8, 8, 8, 0, 2, 8, 2, 7, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1398_valid : lpqSparseCertificateCheck lpqOrder10Cert1398 = true := by
  decide +kernel

theorem lpqOrder10Cert1398_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1398 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1398_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1398.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1398 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1398 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1398 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1398 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1398 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1398 lpqOrder10Cert1398_semantic_valid) s

theorem lpqOrder10Cert1398_real_primal_bound (x : Fin lpqOrder10Cert1398.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1398 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1398 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1398 lpqOrder10Cert1398_valid x h

def lpqOrder10Cert1399 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3763,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 4, 4, 1, 3, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 2, 0, 6, 1, 7, 7, 9, 9, 1, 0, 2, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 3, 9, 6, 8, 8, 4, 8, 0, 2, 4, 4, 9, 6, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 2, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 7, 6, 8, 8, 8, 8, 0, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1399_valid : lpqSparseCertificateCheck lpqOrder10Cert1399 = true := by
  decide +kernel

theorem lpqOrder10Cert1399_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1399 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1399_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1399.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1399 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1399 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1399 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1399 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1399 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1399 lpqOrder10Cert1399_semantic_valid) s

theorem lpqOrder10Cert1399_real_primal_bound (x : Fin lpqOrder10Cert1399.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1399 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1399 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1399 lpqOrder10Cert1399_valid x h

def lpqOrder10Cert1400 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3764,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 2, 1, 6, 1, 9, 9, 9, 9, 1, 0, 2, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 8, 8, 0, 3, 3, 3, 7, 9, 8, 8, 4, 8, 1, 2, 4, 4, 7, 9, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 2, 1, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 7, 9, 8, 8, 8, 8, 0, 2, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [(0, 4), (0, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1400_valid : lpqSparseCertificateCheck lpqOrder10Cert1400 = true := by
  decide +kernel

theorem lpqOrder10Cert1400_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1400 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1400_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1400.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1400 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1400 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1400 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1400 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1400 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1400 lpqOrder10Cert1400_semantic_valid) s

theorem lpqOrder10Cert1400_real_primal_bound (x : Fin lpqOrder10Cert1400.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1400 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1400 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1400 lpqOrder10Cert1400_valid x h

def lpqOrder10Cert1401 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3765,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 2, 0, 6, 1, 9, 9, 9, 9, 1, 0, 2, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 8, 8, 0, 3, 3, 3, 9, 9, 8, 8, 4, 8, 0, 2, 4, 4, 9, 9, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 2, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 7, 9, 8, 8, 8, 8, 0, 2, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1401_valid : lpqSparseCertificateCheck lpqOrder10Cert1401 = true := by
  decide +kernel

theorem lpqOrder10Cert1401_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1401 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1401_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1401.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1401 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1401 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1401 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1401 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1401 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1401 lpqOrder10Cert1401_semantic_valid) s

theorem lpqOrder10Cert1401_real_primal_bound (x : Fin lpqOrder10Cert1401.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1401 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1401 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1401 lpqOrder10Cert1401_valid x h

def lpqOrder10Cert1402 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3768,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1402_valid : lpqSparseCertificateCheck lpqOrder10Cert1402 = true := by
  decide +kernel

theorem lpqOrder10Cert1402_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1402 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1402_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1402.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1402 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1402 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1402 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1402 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1402 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1402 lpqOrder10Cert1402_semantic_valid) s

theorem lpqOrder10Cert1402_real_primal_bound (x : Fin lpqOrder10Cert1402.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1402 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1402 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1402 lpqOrder10Cert1402_valid x h

def lpqOrder10Cert1403 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3769,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1403_valid : lpqSparseCertificateCheck lpqOrder10Cert1403 = true := by
  decide +kernel

theorem lpqOrder10Cert1403_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1403 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1403_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1403.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1403 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1403 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1403 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1403 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1403 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1403 lpqOrder10Cert1403_semantic_valid) s

theorem lpqOrder10Cert1403_real_primal_bound (x : Fin lpqOrder10Cert1403.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1403 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1403 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1403 lpqOrder10Cert1403_valid x h

def lpqOrder10Cert1404 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3770,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 8, 8, 0, 3, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1404_valid : lpqSparseCertificateCheck lpqOrder10Cert1404 = true := by
  decide +kernel

theorem lpqOrder10Cert1404_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1404 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1404_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1404.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1404 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1404 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1404 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1404 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1404 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1404 lpqOrder10Cert1404_semantic_valid) s

theorem lpqOrder10Cert1404_real_primal_bound (x : Fin lpqOrder10Cert1404.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1404 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1404 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1404 lpqOrder10Cert1404_valid x h

def lpqOrder10Cert1405 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3771,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 8, 0, 2, 2, 2, 7, 9, 7, 3, 8, 8, 0, 3, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1405_valid : lpqSparseCertificateCheck lpqOrder10Cert1405 = true := by
  decide +kernel

theorem lpqOrder10Cert1405_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1405 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1405_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1405.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1405 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1405 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1405 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1405 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1405 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1405 lpqOrder10Cert1405_semantic_valid) s

theorem lpqOrder10Cert1405_real_primal_bound (x : Fin lpqOrder10Cert1405.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1405 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1405 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1405 lpqOrder10Cert1405_valid x h

def lpqOrder10Cert1406 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3773,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 1, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 3, 6, 8, 8, 8, 4, 8, 1, 2, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 1, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1406_valid : lpqSparseCertificateCheck lpqOrder10Cert1406 = true := by
  decide +kernel

theorem lpqOrder10Cert1406_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1406 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1406_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1406.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1406 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1406 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1406 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1406 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1406 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1406 lpqOrder10Cert1406_semantic_valid) s

theorem lpqOrder10Cert1406_real_primal_bound (x : Fin lpqOrder10Cert1406.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1406 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1406 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1406 lpqOrder10Cert1406_valid x h

def lpqOrder10Cert1407 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3774,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 3, 9, 8, 8, 8, 4, 8, 1, 2, 4, 4, 9, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1407_valid : lpqSparseCertificateCheck lpqOrder10Cert1407 = true := by
  decide +kernel

theorem lpqOrder10Cert1407_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1407 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1407_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1407.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1407 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1407 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1407 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1407 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1407 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1407 lpqOrder10Cert1407_semantic_valid) s

theorem lpqOrder10Cert1407_real_primal_bound (x : Fin lpqOrder10Cert1407.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1407 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1407 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1407 lpqOrder10Cert1407_valid x h

def lpqOrder10Cert1408 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3775,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1408_valid : lpqSparseCertificateCheck lpqOrder10Cert1408 = true := by
  decide +kernel

theorem lpqOrder10Cert1408_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1408 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1408_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1408.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1408 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1408 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1408 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1408 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1408 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1408 lpqOrder10Cert1408_semantic_valid) s

theorem lpqOrder10Cert1408_real_primal_bound (x : Fin lpqOrder10Cert1408.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1408 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1408 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1408 lpqOrder10Cert1408_valid x h

def lpqOrder10Cert1409 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3815,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 7, 7, 9, 9, 1, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 9, 7, 4, 9, 0, 0, 0, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1409_valid : lpqSparseCertificateCheck lpqOrder10Cert1409 = true := by
  decide +kernel

theorem lpqOrder10Cert1409_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1409 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1409_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1409.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1409 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1409 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1409 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1409 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1409 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1409 lpqOrder10Cert1409_semantic_valid) s

theorem lpqOrder10Cert1409_real_primal_bound (x : Fin lpqOrder10Cert1409.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1409 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1409 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1409 lpqOrder10Cert1409_valid x h

def lpqOrder10Cert1410 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3816,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 7, 7, 9, 9, 1, 1, 1, 0, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 6, 9, 9, 4, 9, 0, 0, 0, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1410_valid : lpqSparseCertificateCheck lpqOrder10Cert1410 = true := by
  decide +kernel

theorem lpqOrder10Cert1410_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1410 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1410_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1410.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1410 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1410 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1410 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1410 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1410 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1410 lpqOrder10Cert1410_semantic_valid) s

theorem lpqOrder10Cert1410_real_primal_bound (x : Fin lpqOrder10Cert1410.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1410 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1410 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1410 lpqOrder10Cert1410_valid x h

def lpqOrder10Cert1411 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3817,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 7, 7, 9, 9, 1, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1411_valid : lpqSparseCertificateCheck lpqOrder10Cert1411 = true := by
  decide +kernel

theorem lpqOrder10Cert1411_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1411 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1411_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1411.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1411 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1411 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1411 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1411 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1411 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1411 lpqOrder10Cert1411_semantic_valid) s

theorem lpqOrder10Cert1411_real_primal_bound (x : Fin lpqOrder10Cert1411.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1411 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1411 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1411 lpqOrder10Cert1411_valid x h

def lpqOrder10Cert1412 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3819,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 6, 6, 1, 7, 7, 9, 9, 1, 1, 1, 6, 7, 7, 2, 7, 9, 9, 0, 2, 2, 7, 7, 7, 7, 3, 9, 9, 0, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 9, 4, 6, 6, 7, 7, 9, 5, 9, 9, 9, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1412_valid : lpqSparseCertificateCheck lpqOrder10Cert1412 = true := by
  decide +kernel

theorem lpqOrder10Cert1412_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1412 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1412_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1412.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1412 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1412 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1412 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1412 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1412 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1412 lpqOrder10Cert1412_semantic_valid) s

theorem lpqOrder10Cert1412_real_primal_bound (x : Fin lpqOrder10Cert1412.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1412 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1412 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1412 lpqOrder10Cert1412_valid x h

def lpqOrder10Cert1413 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3821,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1413_valid : lpqSparseCertificateCheck lpqOrder10Cert1413 = true := by
  decide +kernel

theorem lpqOrder10Cert1413_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1413 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1413_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1413.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1413 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1413 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1413 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1413 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1413 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1413 lpqOrder10Cert1413_semantic_valid) s

theorem lpqOrder10Cert1413_real_primal_bound (x : Fin lpqOrder10Cert1413.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1413 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1413 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1413 lpqOrder10Cert1413_valid x h

def lpqOrder10Cert1414 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3822,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1414_valid : lpqSparseCertificateCheck lpqOrder10Cert1414 = true := by
  decide +kernel

theorem lpqOrder10Cert1414_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1414 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1414_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1414.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1414 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1414 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1414 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1414 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1414 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1414 lpqOrder10Cert1414_semantic_valid) s

theorem lpqOrder10Cert1414_real_primal_bound (x : Fin lpqOrder10Cert1414.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1414 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1414 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1414 lpqOrder10Cert1414_valid x h

def lpqOrder10Cert1415 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3823,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 0, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1415_valid : lpqSparseCertificateCheck lpqOrder10Cert1415 = true := by
  decide +kernel

theorem lpqOrder10Cert1415_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1415 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1415_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1415.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1415 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1415 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1415 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1415 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1415 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1415 lpqOrder10Cert1415_semantic_valid) s

theorem lpqOrder10Cert1415_real_primal_bound (x : Fin lpqOrder10Cert1415.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1415 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1415 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1415 lpqOrder10Cert1415_valid x h

def lpqOrder10Cert1416 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3824,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1416_valid : lpqSparseCertificateCheck lpqOrder10Cert1416 = true := by
  decide +kernel

theorem lpqOrder10Cert1416_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1416 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1416_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1416.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1416 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1416 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1416 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1416 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1416 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1416 lpqOrder10Cert1416_semantic_valid) s

theorem lpqOrder10Cert1416_real_primal_bound (x : Fin lpqOrder10Cert1416.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1416 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1416 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1416 lpqOrder10Cert1416_valid x h

def lpqOrder10Cert1417 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3827,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1417_valid : lpqSparseCertificateCheck lpqOrder10Cert1417 = true := by
  decide +kernel

theorem lpqOrder10Cert1417_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1417 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1417_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1417.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1417 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1417 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1417 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1417 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1417 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1417 lpqOrder10Cert1417_semantic_valid) s

theorem lpqOrder10Cert1417_real_primal_bound (x : Fin lpqOrder10Cert1417.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1417 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1417 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1417 lpqOrder10Cert1417_valid x h

def lpqOrder10Cert1418 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3828,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1418_valid : lpqSparseCertificateCheck lpqOrder10Cert1418 = true := by
  decide +kernel

theorem lpqOrder10Cert1418_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1418 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1418_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1418.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1418 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1418 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1418 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1418 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1418 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1418 lpqOrder10Cert1418_semantic_valid) s

theorem lpqOrder10Cert1418_real_primal_bound (x : Fin lpqOrder10Cert1418.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1418 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1418 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1418 lpqOrder10Cert1418_valid x h

def lpqOrder10Cert1419 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3829,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1419_valid : lpqSparseCertificateCheck lpqOrder10Cert1419 = true := by
  decide +kernel

theorem lpqOrder10Cert1419_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1419 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1419_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1419.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1419 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1419 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1419 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1419 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1419 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1419 lpqOrder10Cert1419_semantic_valid) s

theorem lpqOrder10Cert1419_real_primal_bound (x : Fin lpqOrder10Cert1419.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1419 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1419 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1419 lpqOrder10Cert1419_valid x h

def lpqOrder10Cert1420 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3830,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 9, 9, 0, 2, 0, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1420_valid : lpqSparseCertificateCheck lpqOrder10Cert1420 = true := by
  decide +kernel

theorem lpqOrder10Cert1420_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1420 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1420_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1420.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1420 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1420 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1420 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1420 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1420 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1420 lpqOrder10Cert1420_semantic_valid) s

theorem lpqOrder10Cert1420_real_primal_bound (x : Fin lpqOrder10Cert1420.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1420 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1420 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1420 lpqOrder10Cert1420_valid x h

def lpqOrder10Cert1421 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3831,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 0, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1421_valid : lpqSparseCertificateCheck lpqOrder10Cert1421 = true := by
  decide +kernel

theorem lpqOrder10Cert1421_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1421 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1421_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1421.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1421 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1421 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1421 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1421 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1421 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1421 lpqOrder10Cert1421_semantic_valid) s

theorem lpqOrder10Cert1421_real_primal_bound (x : Fin lpqOrder10Cert1421.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1421 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1421 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1421 lpqOrder10Cert1421_valid x h

def lpqOrder10Cert1422 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3833,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1422_valid : lpqSparseCertificateCheck lpqOrder10Cert1422 = true := by
  decide +kernel

theorem lpqOrder10Cert1422_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1422 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1422_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1422.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1422 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1422 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1422 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1422 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1422 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1422 lpqOrder10Cert1422_semantic_valid) s

theorem lpqOrder10Cert1422_real_primal_bound (x : Fin lpqOrder10Cert1422.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1422 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1422 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1422 lpqOrder10Cert1422_valid x h

def lpqOrder10Cert1423 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3834,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1423_valid : lpqSparseCertificateCheck lpqOrder10Cert1423 = true := by
  decide +kernel

theorem lpqOrder10Cert1423_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1423 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1423_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1423.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1423 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1423 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1423 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1423 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1423 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1423 lpqOrder10Cert1423_semantic_valid) s

theorem lpqOrder10Cert1423_real_primal_bound (x : Fin lpqOrder10Cert1423.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1423 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1423 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1423 lpqOrder10Cert1423_valid x h

def lpqOrder10Cert1424 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3835,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1424_valid : lpqSparseCertificateCheck lpqOrder10Cert1424 = true := by
  decide +kernel

theorem lpqOrder10Cert1424_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1424 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1424_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1424.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1424 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1424 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1424 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1424 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1424 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1424 lpqOrder10Cert1424_semantic_valid) s

theorem lpqOrder10Cert1424_real_primal_bound (x : Fin lpqOrder10Cert1424.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1424 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1424 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1424 lpqOrder10Cert1424_valid x h

def lpqOrder10Cert1425 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3836,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1425_valid : lpqSparseCertificateCheck lpqOrder10Cert1425 = true := by
  decide +kernel

theorem lpqOrder10Cert1425_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1425 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1425_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1425.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1425 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1425 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1425 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1425 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1425 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1425 lpqOrder10Cert1425_semantic_valid) s

theorem lpqOrder10Cert1425_real_primal_bound (x : Fin lpqOrder10Cert1425.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1425 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1425 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1425 lpqOrder10Cert1425_valid x h

def lpqOrder10Cert1426 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3837,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1426_valid : lpqSparseCertificateCheck lpqOrder10Cert1426 = true := by
  decide +kernel

theorem lpqOrder10Cert1426_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1426 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1426_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1426.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1426 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1426 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1426 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1426 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1426 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1426 lpqOrder10Cert1426_semantic_valid) s

theorem lpqOrder10Cert1426_real_primal_bound (x : Fin lpqOrder10Cert1426.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1426 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1426 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1426 lpqOrder10Cert1426_valid x h

def lpqOrder10Cert1427 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3839,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 0, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1427_valid : lpqSparseCertificateCheck lpqOrder10Cert1427 = true := by
  decide +kernel

theorem lpqOrder10Cert1427_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1427 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1427_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1427.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1427 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1427 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1427 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1427 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1427 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1427 lpqOrder10Cert1427_semantic_valid) s

theorem lpqOrder10Cert1427_real_primal_bound (x : Fin lpqOrder10Cert1427.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1427 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1427 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1427 lpqOrder10Cert1427_valid x h

def lpqOrder10Cert1428 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3840,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 0, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1428_valid : lpqSparseCertificateCheck lpqOrder10Cert1428 = true := by
  decide +kernel

theorem lpqOrder10Cert1428_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1428 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1428_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1428.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1428 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1428 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1428 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1428 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1428 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1428 lpqOrder10Cert1428_semantic_valid) s

theorem lpqOrder10Cert1428_real_primal_bound (x : Fin lpqOrder10Cert1428.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1428 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1428 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1428 lpqOrder10Cert1428_valid x h

def lpqOrder10Cert1429 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3841,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 7, 7, 9, 9, 1, 1, 0, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1429_valid : lpqSparseCertificateCheck lpqOrder10Cert1429 = true := by
  decide +kernel

theorem lpqOrder10Cert1429_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1429 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1429_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1429.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1429 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1429 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1429 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1429 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1429 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1429 lpqOrder10Cert1429_semantic_valid) s

theorem lpqOrder10Cert1429_real_primal_bound (x : Fin lpqOrder10Cert1429.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1429 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1429 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1429 lpqOrder10Cert1429_valid x h

def lpqOrder10Cert1430 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3842,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 9, 9, 1, 1, 0, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1430_valid : lpqSparseCertificateCheck lpqOrder10Cert1430 = true := by
  decide +kernel

theorem lpqOrder10Cert1430_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1430 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1430_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1430.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1430 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1430 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1430 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1430 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1430 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1430 lpqOrder10Cert1430_semantic_valid) s

theorem lpqOrder10Cert1430_real_primal_bound (x : Fin lpqOrder10Cert1430.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1430 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1430 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1430 lpqOrder10Cert1430_valid x h

def lpqOrder10Cert1431 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3843,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1431_valid : lpqSparseCertificateCheck lpqOrder10Cert1431 = true := by
  decide +kernel

theorem lpqOrder10Cert1431_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1431 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1431_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1431.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1431 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1431 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1431 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1431 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1431 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1431 lpqOrder10Cert1431_semantic_valid) s

theorem lpqOrder10Cert1431_real_primal_bound (x : Fin lpqOrder10Cert1431.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1431 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1431 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1431 lpqOrder10Cert1431_valid x h

def lpqOrder10Cert1432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3853,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 3, 1, 3, 1, 2, 2, 4, 0, 6, 6, 3, 3, 1, 5, 4, 4, 2, 6, 0, 2, 5, 3, 5, 1, 4, 4, 2, 6, 2, 0, 5, 3, 5, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 5, 5, 2, 2, 0, 4, 3, 3, 1, 5, 1, 1, 4, 2, 4, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 2, 6, 1, 7, 8, 9, 9, 1, 1, 1, 2, 7, 7, 2, 8, 9, 9, 0, 2, 0, 2, 8, 8, 7, 3, 9, 9, 0, 0, 3, 2, 7, 7, 9, 8, 4, 9, 0, 2, 0, 4, 7, 7, 9, 8, 9, 5, 0, 2, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 2, 7, 7, 7, 8, 9, 9, 0, 7, 0, 2, 8, 8, 7, 8, 9, 9, 0, 0, 8, 2, 7, 7, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (6, 9), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(282, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1432_valid : lpqSparseCertificateCheck lpqOrder10Cert1432 = true := by
  decide +kernel

theorem lpqOrder10Cert1432_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1432 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1432_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1432.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1432 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1432 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1432 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1432 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1432 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1432 lpqOrder10Cert1432_semantic_valid) s

theorem lpqOrder10Cert1432_real_primal_bound (x : Fin lpqOrder10Cert1432.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1432 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1432 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1432 lpqOrder10Cert1432_valid x h

def lpqOrder10Cert1433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3854,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 4, 2, 4, 0, 2, 5, 3, 3, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 2, 6, 1, 7, 8, 9, 9, 1, 1, 1, 2, 7, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 2, 7, 7, 9, 8, 4, 9, 0, 2, 2, 4, 7, 7, 9, 8, 9, 5, 0, 2, 2, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 2, 7, 7, 7, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 7, 7, 9, 8, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1433_valid : lpqSparseCertificateCheck lpqOrder10Cert1433 = true := by
  decide +kernel

theorem lpqOrder10Cert1433_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1433 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1433_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1433.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1433 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1433 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1433 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1433 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1433 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1433 lpqOrder10Cert1433_semantic_valid) s

theorem lpqOrder10Cert1433_real_primal_bound (x : Fin lpqOrder10Cert1433.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1433 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1433 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1433 lpqOrder10Cert1433_valid x h

def lpqOrder10Cert1434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3855,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 1, 2, 7, 7, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 3, 7, 7, 9, 9, 8, 5, 0, 2, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 7, 7, 9, 9, 8, 9, 0, 2, 3, 9],
  demands := [(0, 5), (1, 5), (2, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1434_valid : lpqSparseCertificateCheck lpqOrder10Cert1434 = true := by
  decide +kernel

theorem lpqOrder10Cert1434_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1434 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1434_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1434.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1434 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1434 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1434 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1434 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1434 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1434 lpqOrder10Cert1434_semantic_valid) s

theorem lpqOrder10Cert1434_real_primal_bound (x : Fin lpqOrder10Cert1434.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1434 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1434 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1434 lpqOrder10Cert1434_valid x h

def lpqOrder10Cert1435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3856,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 0, 2, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 7, 7, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (276, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1435_valid : lpqSparseCertificateCheck lpqOrder10Cert1435 = true := by
  decide +kernel

theorem lpqOrder10Cert1435_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1435 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1435_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1435.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1435 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1435 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1435 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1435 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1435 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1435 lpqOrder10Cert1435_semantic_valid) s

theorem lpqOrder10Cert1435_real_primal_bound (x : Fin lpqOrder10Cert1435.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1435 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1435 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1435 lpqOrder10Cert1435_valid x h

def lpqOrder10Cert1436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3857,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 1, 2, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 2, 7, 7, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1436_valid : lpqSparseCertificateCheck lpqOrder10Cert1436 = true := by
  decide +kernel

theorem lpqOrder10Cert1436_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1436 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1436_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1436.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1436 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1436 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1436 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1436 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1436 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1436 lpqOrder10Cert1436_semantic_valid) s

theorem lpqOrder10Cert1436_real_primal_bound (x : Fin lpqOrder10Cert1436.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1436 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1436 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1436 lpqOrder10Cert1436_valid x h

def lpqOrder10Cert1437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3858,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 4, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 0, 2, 7, 7, 2, 9, 9, 8, 0, 2, 0, 2, 8, 6, 9, 3, 8, 8, 0, 0, 3, 3, 8, 6, 9, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 7, 7, 9, 9, 9, 8, 0, 2, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1437_valid : lpqSparseCertificateCheck lpqOrder10Cert1437 = true := by
  decide +kernel

theorem lpqOrder10Cert1437_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1437 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1437_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1437.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1437 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1437 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1437 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1437 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1437 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1437 lpqOrder10Cert1437_semantic_valid) s

theorem lpqOrder10Cert1437_real_primal_bound (x : Fin lpqOrder10Cert1437.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1437 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1437 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1437 lpqOrder10Cert1437_valid x h

def lpqOrder10Cert1438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3859,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 1, 2, 7, 7, 2, 9, 9, 8, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 7, 7, 9, 9, 9, 8, 0, 2, 3, 9],
  demands := [(2, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1438_valid : lpqSparseCertificateCheck lpqOrder10Cert1438 = true := by
  decide +kernel

theorem lpqOrder10Cert1438_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1438 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1438_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1438.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1438 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1438 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1438 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1438 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1438 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1438 lpqOrder10Cert1438_semantic_valid) s

theorem lpqOrder10Cert1438_real_primal_bound (x : Fin lpqOrder10Cert1438.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1438 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1438 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1438 lpqOrder10Cert1438_valid x h

def lpqOrder10Cert1439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3860,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 2, 2, 6, 1, 7, 8, 8, 8, 1, 1, 2, 2, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 7, 7, 8, 3, 8, 8, 0, 2, 3, 3, 7, 7, 8, 8, 4, 8, 0, 2, 4, 4, 7, 7, 8, 8, 8, 5, 0, 2, 5, 2, 6, 6, 7, 8, 8, 8, 6, 0, 2, 2, 7, 7, 7, 8, 8, 8, 0, 7, 2, 2, 7, 7, 8, 8, 8, 8, 0, 2, 8, 2, 7, 7, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1439_valid : lpqSparseCertificateCheck lpqOrder10Cert1439 = true := by
  decide +kernel

theorem lpqOrder10Cert1439_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1439 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1439_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1439.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1439 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1439 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1439 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1439 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1439 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1439 lpqOrder10Cert1439_semantic_valid) s

theorem lpqOrder10Cert1439_real_primal_bound (x : Fin lpqOrder10Cert1439.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1439 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1439 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1439 lpqOrder10Cert1439_valid x h

end Erdos23
