module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3608,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 5), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1296_valid : lpqSparseCertificateCheck lpqOrder10Cert1296 = true := by
  decide +kernel

theorem lpqOrder10Cert1296_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1296 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1296_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1296.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1296 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1296 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1296 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1296 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1296 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1296 lpqOrder10Cert1296_semantic_valid) s

theorem lpqOrder10Cert1296_real_primal_bound (x : Fin lpqOrder10Cert1296.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1296 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1296 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1296 lpqOrder10Cert1296_valid x h

def lpqOrder10Cert1297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3609,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 6, 8, 8, 8, 4, 9, 1, 2, 4, 2, 9, 6, 9, 7, 8, 5, 0, 0, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 9, 6, 9, 7, 8, 9, 0, 0, 2, 9],
  demands := [(0, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1297_valid : lpqSparseCertificateCheck lpqOrder10Cert1297 = true := by
  decide +kernel

theorem lpqOrder10Cert1297_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1297 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1297_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1297.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1297 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1297 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1297 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1297 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1297 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1297 lpqOrder10Cert1297_semantic_valid) s

theorem lpqOrder10Cert1297_real_primal_bound (x : Fin lpqOrder10Cert1297.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1297 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1297 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1297 lpqOrder10Cert1297_valid x h

def lpqOrder10Cert1298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3610,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1298_valid : lpqSparseCertificateCheck lpqOrder10Cert1298 = true := by
  decide +kernel

theorem lpqOrder10Cert1298_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1298 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1298_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1298.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1298 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1298 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1298 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1298 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1298 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1298 lpqOrder10Cert1298_semantic_valid) s

theorem lpqOrder10Cert1298_real_primal_bound (x : Fin lpqOrder10Cert1298.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1298 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1298 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1298 lpqOrder10Cert1298_valid x h

def lpqOrder10Cert1299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3611,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 0, 7, 6, 7, 3, 9, 8, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1299_valid : lpqSparseCertificateCheck lpqOrder10Cert1299 = true := by
  decide +kernel

theorem lpqOrder10Cert1299_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1299 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1299_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1299.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1299 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1299 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1299 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1299 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1299 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1299 lpqOrder10Cert1299_semantic_valid) s

theorem lpqOrder10Cert1299_real_primal_bound (x : Fin lpqOrder10Cert1299.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1299 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1299 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1299 lpqOrder10Cert1299_valid x h

def lpqOrder10Cert1300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3612,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 8, 0, 0, 1, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 0, 7, 6, 7, 3, 9, 8, 0, 3, 2, 3, 9, 8, 8, 9, 4, 8, 1, 2, 4, 4, 6, 8, 8, 7, 8, 5, 1, 2, 5, 4, 6, 6, 7, 7, 9, 8, 6, 0, 1, 0, 7, 6, 7, 7, 9, 8, 0, 7, 2, 0, 6, 8, 8, 7, 8, 8, 1, 2, 8, 4, 9, 6, 7, 9, 9, 8, 0, 0, 4, 9],
  demands := [(0, 5), (1, 3), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1300_valid : lpqSparseCertificateCheck lpqOrder10Cert1300 = true := by
  decide +kernel

theorem lpqOrder10Cert1300_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1300 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1300_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1300.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1300 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1300 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1300 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1300 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1300 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1300 lpqOrder10Cert1300_semantic_valid) s

theorem lpqOrder10Cert1300_real_primal_bound (x : Fin lpqOrder10Cert1300.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1300 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1300 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1300 lpqOrder10Cert1300_valid x h

def lpqOrder10Cert1301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3613,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 0, 7, 6, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 3), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1301_valid : lpqSparseCertificateCheck lpqOrder10Cert1301 = true := by
  decide +kernel

theorem lpqOrder10Cert1301_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1301 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1301_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1301.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1301 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1301 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1301 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1301 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1301 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1301 lpqOrder10Cert1301_semantic_valid) s

theorem lpqOrder10Cert1301_real_primal_bound (x : Fin lpqOrder10Cert1301.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1301 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1301 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1301 lpqOrder10Cert1301_valid x h

def lpqOrder10Cert1302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3614,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 4, 4, 4, 6, 1, 3, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 6, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 8, 0, 0, 2, 0, 6, 1, 7, 7, 9, 8, 1, 0, 2, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 0, 9, 6, 8, 8, 4, 8, 0, 2, 4, 4, 7, 6, 8, 8, 8, 5, 0, 2, 5, 2, 6, 6, 7, 7, 9, 8, 6, 0, 2, 0, 7, 6, 7, 7, 9, 8, 0, 7, 2, 0, 7, 6, 8, 8, 8, 8, 0, 2, 8, 2, 9, 6, 9, 7, 9, 8, 0, 0, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1302_valid : lpqSparseCertificateCheck lpqOrder10Cert1302 = true := by
  decide +kernel

theorem lpqOrder10Cert1302_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1302 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1302_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1302.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1302 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1302 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1302 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1302 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1302 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1302 lpqOrder10Cert1302_semantic_valid) s

theorem lpqOrder10Cert1302_real_primal_bound (x : Fin lpqOrder10Cert1302.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1302 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1302 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1302 lpqOrder10Cert1302_valid x h

def lpqOrder10Cert1303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3615,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 0, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1303_valid : lpqSparseCertificateCheck lpqOrder10Cert1303 = true := by
  decide +kernel

theorem lpqOrder10Cert1303_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1303 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1303_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1303.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1303 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1303 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1303 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1303 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1303 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1303 lpqOrder10Cert1303_semantic_valid) s

theorem lpqOrder10Cert1303_real_primal_bound (x : Fin lpqOrder10Cert1303.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1303 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1303 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1303 lpqOrder10Cert1303_valid x h

def lpqOrder10Cert1304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3616,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 8, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 0, 9, 8, 8, 8, 4, 8, 1, 2, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 2, 6, 6, 7, 7, 9, 8, 6, 0, 1, 0, 7, 6, 7, 7, 9, 8, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 2, 9, 6, 9, 7, 9, 8, 0, 0, 2, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1304_valid : lpqSparseCertificateCheck lpqOrder10Cert1304 = true := by
  decide +kernel

theorem lpqOrder10Cert1304_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1304 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1304_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1304.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1304 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1304 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1304 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1304 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1304 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1304 lpqOrder10Cert1304_semantic_valid) s

theorem lpqOrder10Cert1304_real_primal_bound (x : Fin lpqOrder10Cert1304.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1304 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1304 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1304 lpqOrder10Cert1304_valid x h

def lpqOrder10Cert1305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3617,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1305_valid : lpqSparseCertificateCheck lpqOrder10Cert1305 = true := by
  decide +kernel

theorem lpqOrder10Cert1305_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1305 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1305_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1305.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1305 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1305 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1305 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1305 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1305 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1305 lpqOrder10Cert1305_semantic_valid) s

theorem lpqOrder10Cert1305_real_primal_bound (x : Fin lpqOrder10Cert1305.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1305 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1305 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1305 lpqOrder10Cert1305_valid x h

def lpqOrder10Cert1306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3625,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 9, 7, 9, 8, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1306_valid : lpqSparseCertificateCheck lpqOrder10Cert1306 = true := by
  decide +kernel

theorem lpqOrder10Cert1306_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1306 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1306_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1306.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1306 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1306 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1306 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1306 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1306 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1306 lpqOrder10Cert1306_semantic_valid) s

theorem lpqOrder10Cert1306_real_primal_bound (x : Fin lpqOrder10Cert1306.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1306 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1306 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1306 lpqOrder10Cert1306_valid x h

def lpqOrder10Cert1307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3630,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 2, 0, 6, 8, 8, 7, 4, 9, 1, 2, 4, 1, 9, 9, 9, 7, 8, 5, 0, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 9, 1, 2, 8, 1, 9, 9, 9, 7, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (1, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1307_valid : lpqSparseCertificateCheck lpqOrder10Cert1307 = true := by
  decide +kernel

theorem lpqOrder10Cert1307_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1307 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1307_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1307.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1307 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1307 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1307 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1307 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1307 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1307 lpqOrder10Cert1307_semantic_valid) s

theorem lpqOrder10Cert1307_real_primal_bound (x : Fin lpqOrder10Cert1307.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1307 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1307 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1307 lpqOrder10Cert1307_valid x h

def lpqOrder10Cert1308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3631,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 9, 7, 3, 8, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 9, 1, 2, 4, 1, 9, 9, 7, 9, 8, 5, 0, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 9, 8, 9, 1, 2, 8, 1, 9, 9, 7, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1308_valid : lpqSparseCertificateCheck lpqOrder10Cert1308 = true := by
  decide +kernel

theorem lpqOrder10Cert1308_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1308 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1308_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1308.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1308 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1308 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1308 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1308 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1308 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1308 lpqOrder10Cert1308_semantic_valid) s

theorem lpqOrder10Cert1308_real_primal_bound (x : Fin lpqOrder10Cert1308.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1308 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1308 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1308 lpqOrder10Cert1308_valid x h

def lpqOrder10Cert1309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3632,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 2, 3, 6, 8, 8, 7, 4, 9, 1, 2, 4, 2, 9, 6, 9, 9, 8, 5, 0, 0, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 9, 1, 2, 8, 2, 9, 6, 9, 9, 8, 9, 0, 0, 2, 9],
  demands := [(0, 4), (1, 3), (1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(137, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1309_valid : lpqSparseCertificateCheck lpqOrder10Cert1309 = true := by
  decide +kernel

theorem lpqOrder10Cert1309_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1309 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1309_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1309.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1309 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1309 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1309 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1309 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1309 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1309 lpqOrder10Cert1309_semantic_valid) s

theorem lpqOrder10Cert1309_real_primal_bound (x : Fin lpqOrder10Cert1309.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1309 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1309 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1309 lpqOrder10Cert1309_valid x h

def lpqOrder10Cert1310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3633,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 1, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 9, 1, 2, 4, 1, 6, 9, 9, 9, 8, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 1, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 9, 8, 9, 1, 2, 8, 1, 6, 9, 9, 9, 8, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1310_valid : lpqSparseCertificateCheck lpqOrder10Cert1310 = true := by
  decide +kernel

theorem lpqOrder10Cert1310_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1310 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1310_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1310.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1310 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1310 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1310 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1310 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1310 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1310 lpqOrder10Cert1310_semantic_valid) s

theorem lpqOrder10Cert1310_real_primal_bound (x : Fin lpqOrder10Cert1310.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1310 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1310 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1310 lpqOrder10Cert1310_valid x h

def lpqOrder10Cert1311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3634,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 9, 1, 2, 4, 1, 9, 9, 9, 9, 8, 5, 0, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 9, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1311_valid : lpqSparseCertificateCheck lpqOrder10Cert1311 = true := by
  decide +kernel

theorem lpqOrder10Cert1311_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1311 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1311_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1311.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1311 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1311 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1311 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1311 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1311 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1311 lpqOrder10Cert1311_semantic_valid) s

theorem lpqOrder10Cert1311_real_primal_bound (x : Fin lpqOrder10Cert1311.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1311 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1311 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1311 lpqOrder10Cert1311_valid x h

def lpqOrder10Cert1312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3635,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 9, 9, 0, 3, 2, 3, 9, 8, 8, 9, 4, 9, 1, 2, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 4, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 9, 1, 2, 8, 4, 9, 6, 7, 9, 9, 9, 0, 0, 4, 9],
  demands := [(1, 3), (1, 5), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1312_valid : lpqSparseCertificateCheck lpqOrder10Cert1312 = true := by
  decide +kernel

theorem lpqOrder10Cert1312_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1312 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1312_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1312.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1312 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1312 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1312 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1312 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1312 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1312 lpqOrder10Cert1312_semantic_valid) s

theorem lpqOrder10Cert1312_real_primal_bound (x : Fin lpqOrder10Cert1312.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1312 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1312 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1312 lpqOrder10Cert1312_valid x h

def lpqOrder10Cert1313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3636,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 9, 7, 3, 9, 9, 0, 3, 2, 3, 9, 8, 8, 9, 4, 9, 1, 2, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 9, 8, 9, 1, 2, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1313_valid : lpqSparseCertificateCheck lpqOrder10Cert1313 = true := by
  decide +kernel

theorem lpqOrder10Cert1313_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1313 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1313_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1313.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1313 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1313 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1313 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1313 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1313 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1313 lpqOrder10Cert1313_semantic_valid) s

theorem lpqOrder10Cert1313_real_primal_bound (x : Fin lpqOrder10Cert1313.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1313 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1313 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1313 lpqOrder10Cert1313_valid x h

def lpqOrder10Cert1314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3637,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 2, 6, 1, 8, 7, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 9, 1, 2, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 2, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 7, 8, 9, 1, 2, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 3), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1314_valid : lpqSparseCertificateCheck lpqOrder10Cert1314 = true := by
  decide +kernel

theorem lpqOrder10Cert1314_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1314 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1314_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1314.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1314 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1314 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1314 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1314 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1314 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1314 lpqOrder10Cert1314_semantic_valid) s

theorem lpqOrder10Cert1314_real_primal_bound (x : Fin lpqOrder10Cert1314.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1314 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1314 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1314 lpqOrder10Cert1314_valid x h

def lpqOrder10Cert1315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3638,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 2, 3, 9, 8, 8, 9, 4, 9, 1, 2, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 9, 1, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 3), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1315_valid : lpqSparseCertificateCheck lpqOrder10Cert1315 = true := by
  decide +kernel

theorem lpqOrder10Cert1315_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1315 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1315_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1315.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1315 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1315 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1315 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1315 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1315 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1315 lpqOrder10Cert1315_semantic_valid) s

theorem lpqOrder10Cert1315_real_primal_bound (x : Fin lpqOrder10Cert1315.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1315 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1315 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1315 lpqOrder10Cert1315_valid x h

def lpqOrder10Cert1316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3639,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 2, 3, 9, 8, 8, 9, 4, 9, 1, 2, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 9, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1316_valid : lpqSparseCertificateCheck lpqOrder10Cert1316 = true := by
  decide +kernel

theorem lpqOrder10Cert1316_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1316 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1316_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1316.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1316 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1316 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1316 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1316 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1316 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1316 lpqOrder10Cert1316_semantic_valid) s

theorem lpqOrder10Cert1316_real_primal_bound (x : Fin lpqOrder10Cert1316.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1316 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1316 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1316 lpqOrder10Cert1316_valid x h

def lpqOrder10Cert1317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3645,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 0, 7, 7, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 7, 9, 9, 8, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 7, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1317_valid : lpqSparseCertificateCheck lpqOrder10Cert1317 = true := by
  decide +kernel

theorem lpqOrder10Cert1317_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1317 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1317_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1317.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1317 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1317 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1317 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1317 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1317 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1317 lpqOrder10Cert1317_semantic_valid) s

theorem lpqOrder10Cert1317_real_primal_bound (x : Fin lpqOrder10Cert1317.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1317 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1317 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1317 lpqOrder10Cert1317_valid x h

def lpqOrder10Cert1318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3648,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 1, 6, 9, 9, 9, 8, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 8, 9, 1, 2, 1, 9],
  demands := [(0, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1318_valid : lpqSparseCertificateCheck lpqOrder10Cert1318 = true := by
  decide +kernel

theorem lpqOrder10Cert1318_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1318 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1318_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1318.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1318 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1318 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1318 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1318 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1318 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1318 lpqOrder10Cert1318_semantic_valid) s

theorem lpqOrder10Cert1318_real_primal_bound (x : Fin lpqOrder10Cert1318.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1318 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1318 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1318 lpqOrder10Cert1318_valid x h

def lpqOrder10Cert1319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3649,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1319_valid : lpqSparseCertificateCheck lpqOrder10Cert1319 = true := by
  decide +kernel

theorem lpqOrder10Cert1319_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1319 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1319_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1319.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1319 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1319 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1319 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1319 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1319 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1319 lpqOrder10Cert1319_semantic_valid) s

theorem lpqOrder10Cert1319_real_primal_bound (x : Fin lpqOrder10Cert1319.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1319 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1319 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1319 lpqOrder10Cert1319_valid x h

def lpqOrder10Cert1320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3650,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 7, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 2, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 6, 9, 9, 7, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 6, 9, 9, 7, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1320_valid : lpqSparseCertificateCheck lpqOrder10Cert1320 = true := by
  decide +kernel

theorem lpqOrder10Cert1320_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1320 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1320_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1320.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1320 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1320 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1320 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1320 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1320 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1320 lpqOrder10Cert1320_semantic_valid) s

theorem lpqOrder10Cert1320_real_primal_bound (x : Fin lpqOrder10Cert1320.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1320 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1320 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1320 lpqOrder10Cert1320_valid x h

def lpqOrder10Cert1321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3651,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1321_valid : lpqSparseCertificateCheck lpqOrder10Cert1321 = true := by
  decide +kernel

theorem lpqOrder10Cert1321_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1321 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1321_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1321.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1321 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1321 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1321 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1321 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1321 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1321 lpqOrder10Cert1321_semantic_valid) s

theorem lpqOrder10Cert1321_real_primal_bound (x : Fin lpqOrder10Cert1321.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1321 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1321 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1321 lpqOrder10Cert1321_valid x h

def lpqOrder10Cert1322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3652,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 3, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 6, 9, 8, 9, 9, 5, 1, 3, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 6, 9, 8, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1322_valid : lpqSparseCertificateCheck lpqOrder10Cert1322 = true := by
  decide +kernel

theorem lpqOrder10Cert1322_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1322 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1322_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1322.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1322 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1322 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1322 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1322 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1322 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1322 lpqOrder10Cert1322_semantic_valid) s

theorem lpqOrder10Cert1322_real_primal_bound (x : Fin lpqOrder10Cert1322.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1322 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1322 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1322 lpqOrder10Cert1322_valid x h

def lpqOrder10Cert1323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3653,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1323_valid : lpqSparseCertificateCheck lpqOrder10Cert1323 = true := by
  decide +kernel

theorem lpqOrder10Cert1323_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1323 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1323_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1323.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1323 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1323 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1323 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1323 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1323 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1323 lpqOrder10Cert1323_semantic_valid) s

theorem lpqOrder10Cert1323_real_primal_bound (x : Fin lpqOrder10Cert1323.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1323 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1323 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1323 lpqOrder10Cert1323_valid x h

def lpqOrder10Cert1324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3654,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 8, 7, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 3), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1324_valid : lpqSparseCertificateCheck lpqOrder10Cert1324 = true := by
  decide +kernel

theorem lpqOrder10Cert1324_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1324 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1324_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1324.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1324 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1324 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1324 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1324 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1324 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1324 lpqOrder10Cert1324_semantic_valid) s

theorem lpqOrder10Cert1324_real_primal_bound (x : Fin lpqOrder10Cert1324.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1324 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1324 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1324 lpqOrder10Cert1324_valid x h

def lpqOrder10Cert1325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3655,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1325_valid : lpqSparseCertificateCheck lpqOrder10Cert1325 = true := by
  decide +kernel

theorem lpqOrder10Cert1325_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1325 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1325_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1325.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1325 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1325 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1325 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1325 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1325 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1325 lpqOrder10Cert1325_semantic_valid) s

theorem lpqOrder10Cert1325_real_primal_bound (x : Fin lpqOrder10Cert1325.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1325 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1325 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1325 lpqOrder10Cert1325_valid x h

def lpqOrder10Cert1326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3656,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1326_valid : lpqSparseCertificateCheck lpqOrder10Cert1326 = true := by
  decide +kernel

theorem lpqOrder10Cert1326_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1326 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1326_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1326.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1326 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1326 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1326 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1326 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1326 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1326 lpqOrder10Cert1326_semantic_valid) s

theorem lpqOrder10Cert1326_real_primal_bound (x : Fin lpqOrder10Cert1326.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1326 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1326 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1326 lpqOrder10Cert1326_valid x h

def lpqOrder10Cert1327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3657,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1327_valid : lpqSparseCertificateCheck lpqOrder10Cert1327 = true := by
  decide +kernel

theorem lpqOrder10Cert1327_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1327 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1327_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1327.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1327 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1327 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1327 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1327 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1327 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1327 lpqOrder10Cert1327_semantic_valid) s

theorem lpqOrder10Cert1327_real_primal_bound (x : Fin lpqOrder10Cert1327.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1327 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1327 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1327 lpqOrder10Cert1327_valid x h

def lpqOrder10Cert1328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3664,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 9, 9, 8, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 9, 9, 9, 8, 5, 1, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 8, 9, 1, 2, 2, 9],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1328_valid : lpqSparseCertificateCheck lpqOrder10Cert1328 = true := by
  decide +kernel

theorem lpqOrder10Cert1328_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1328 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1328_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1328.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1328 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1328 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1328 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1328 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1328 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1328 lpqOrder10Cert1328_semantic_valid) s

theorem lpqOrder10Cert1328_real_primal_bound (x : Fin lpqOrder10Cert1328.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1328 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1328 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1328 lpqOrder10Cert1328_valid x h

def lpqOrder10Cert1329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3665,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 9, 9, 8, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1329_valid : lpqSparseCertificateCheck lpqOrder10Cert1329 = true := by
  decide +kernel

theorem lpqOrder10Cert1329_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1329 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1329_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1329.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1329 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1329 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1329 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1329 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1329 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1329 lpqOrder10Cert1329_semantic_valid) s

theorem lpqOrder10Cert1329_real_primal_bound (x : Fin lpqOrder10Cert1329.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1329 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1329 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1329 lpqOrder10Cert1329_valid x h

def lpqOrder10Cert1330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3666,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 9, 7, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 2, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 7, 9, 5, 1, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 7, 9, 9, 1, 2, 2, 9],
  demands := [(0, 5), (1, 3), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1330_valid : lpqSparseCertificateCheck lpqOrder10Cert1330 = true := by
  decide +kernel

theorem lpqOrder10Cert1330_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1330 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1330_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1330.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1330 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1330 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1330 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1330 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1330 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1330 lpqOrder10Cert1330_semantic_valid) s

theorem lpqOrder10Cert1330_real_primal_bound (x : Fin lpqOrder10Cert1330.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1330 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1330 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1330 lpqOrder10Cert1330_valid x h

def lpqOrder10Cert1331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3667,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 9, 7, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 0, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1331_valid : lpqSparseCertificateCheck lpqOrder10Cert1331 = true := by
  decide +kernel

theorem lpqOrder10Cert1331_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1331 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1331_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1331.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1331 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1331 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1331 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1331 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1331 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1331 lpqOrder10Cert1331_semantic_valid) s

theorem lpqOrder10Cert1331_real_primal_bound (x : Fin lpqOrder10Cert1331.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1331 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1331 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1331 lpqOrder10Cert1331_valid x h

def lpqOrder10Cert1332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3668,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 4, 6, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 6, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 0, 0, 2, 7, 6, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 7, 6, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 7, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (478, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1332_valid : lpqSparseCertificateCheck lpqOrder10Cert1332 = true := by
  decide +kernel

theorem lpqOrder10Cert1332_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1332 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1332_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1332.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1332 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1332 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1332 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1332 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1332 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1332 lpqOrder10Cert1332_semantic_valid) s

theorem lpqOrder10Cert1332_real_primal_bound (x : Fin lpqOrder10Cert1332.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1332 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1332 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1332 lpqOrder10Cert1332_valid x h

def lpqOrder10Cert1333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3669,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 0, 0, 0, 7, 6, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1333_valid : lpqSparseCertificateCheck lpqOrder10Cert1333 = true := by
  decide +kernel

theorem lpqOrder10Cert1333_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1333 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1333_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1333.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1333 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1333 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1333 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1333 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1333 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1333 lpqOrder10Cert1333_semantic_valid) s

theorem lpqOrder10Cert1333_real_primal_bound (x : Fin lpqOrder10Cert1333.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1333 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1333 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1333 lpqOrder10Cert1333_valid x h

def lpqOrder10Cert1334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3670,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1334_valid : lpqSparseCertificateCheck lpqOrder10Cert1334 = true := by
  decide +kernel

theorem lpqOrder10Cert1334_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1334 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1334_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1334.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1334 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1334 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1334 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1334 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1334 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1334 lpqOrder10Cert1334_semantic_valid) s

theorem lpqOrder10Cert1334_real_primal_bound (x : Fin lpqOrder10Cert1334.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1334 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1334 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1334 lpqOrder10Cert1334_valid x h

def lpqOrder10Cert1335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3671,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 8, 9, 0, 2, 2, 2, 7, 9, 7, 3, 8, 9, 0, 3, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1335_valid : lpqSparseCertificateCheck lpqOrder10Cert1335 = true := by
  decide +kernel

theorem lpqOrder10Cert1335_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1335 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1335_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1335.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1335 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1335 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1335 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1335 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1335 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1335 lpqOrder10Cert1335_semantic_valid) s

theorem lpqOrder10Cert1335_real_primal_bound (x : Fin lpqOrder10Cert1335.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1335 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1335 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1335 lpqOrder10Cert1335_valid x h

def lpqOrder10Cert1336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3677,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 1, 6, 9, 9, 9, 8, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 1, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 9, 9, 8, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1336_valid : lpqSparseCertificateCheck lpqOrder10Cert1336 = true := by
  decide +kernel

theorem lpqOrder10Cert1336_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1336 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1336_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1336.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1336 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1336 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1336 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1336 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1336 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1336 lpqOrder10Cert1336_semantic_valid) s

theorem lpqOrder10Cert1336_real_primal_bound (x : Fin lpqOrder10Cert1336.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1336 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1336 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1336 lpqOrder10Cert1336_valid x h

def lpqOrder10Cert1337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3678,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 1, 9, 9, 9, 9, 8, 5, 0, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1337_valid : lpqSparseCertificateCheck lpqOrder10Cert1337 = true := by
  decide +kernel

theorem lpqOrder10Cert1337_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1337 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1337_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1337.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1337 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1337 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1337 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1337 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1337 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1337 lpqOrder10Cert1337_semantic_valid) s

theorem lpqOrder10Cert1337_real_primal_bound (x : Fin lpqOrder10Cert1337.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1337 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1337 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1337 lpqOrder10Cert1337_valid x h

def lpqOrder10Cert1338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3679,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 0, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 7, 9, 9, 0, 0, 1, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1338_valid : lpqSparseCertificateCheck lpqOrder10Cert1338 = true := by
  decide +kernel

theorem lpqOrder10Cert1338_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1338 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1338_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1338.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1338 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1338 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1338 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1338 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1338 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1338 lpqOrder10Cert1338_semantic_valid) s

theorem lpqOrder10Cert1338_real_primal_bound (x : Fin lpqOrder10Cert1338.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1338 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1338 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1338 lpqOrder10Cert1338_valid x h

def lpqOrder10Cert1339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3680,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1339_valid : lpqSparseCertificateCheck lpqOrder10Cert1339 = true := by
  decide +kernel

theorem lpqOrder10Cert1339_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1339 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1339_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1339.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1339 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1339 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1339 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1339 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1339 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1339 lpqOrder10Cert1339_semantic_valid) s

theorem lpqOrder10Cert1339_real_primal_bound (x : Fin lpqOrder10Cert1339.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1339 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1339 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1339 lpqOrder10Cert1339_valid x h

def lpqOrder10Cert1340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3681,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 1, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1340_valid : lpqSparseCertificateCheck lpqOrder10Cert1340 = true := by
  decide +kernel

theorem lpqOrder10Cert1340_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1340 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1340_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1340.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1340 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1340 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1340 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1340 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1340 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1340 lpqOrder10Cert1340_semantic_valid) s

theorem lpqOrder10Cert1340_real_primal_bound (x : Fin lpqOrder10Cert1340.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1340 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1340 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1340 lpqOrder10Cert1340_valid x h

def lpqOrder10Cert1341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3682,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1341_valid : lpqSparseCertificateCheck lpqOrder10Cert1341 = true := by
  decide +kernel

theorem lpqOrder10Cert1341_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1341 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1341_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1341.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1341 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1341 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1341 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1341 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1341 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1341 lpqOrder10Cert1341_semantic_valid) s

theorem lpqOrder10Cert1341_real_primal_bound (x : Fin lpqOrder10Cert1341.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1341 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1341 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1341 lpqOrder10Cert1341_valid x h

def lpqOrder10Cert1342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3685,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1342_valid : lpqSparseCertificateCheck lpqOrder10Cert1342 = true := by
  decide +kernel

theorem lpqOrder10Cert1342_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1342 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1342_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1342.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1342 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1342 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1342 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1342 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1342 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1342 lpqOrder10Cert1342_semantic_valid) s

theorem lpqOrder10Cert1342_real_primal_bound (x : Fin lpqOrder10Cert1342.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1342 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1342 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1342 lpqOrder10Cert1342_valid x h

def lpqOrder10Cert1343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3686,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 1, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1343_valid : lpqSparseCertificateCheck lpqOrder10Cert1343 = true := by
  decide +kernel

theorem lpqOrder10Cert1343_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1343 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1343_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1343.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1343 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1343 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1343 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1343 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1343 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1343 lpqOrder10Cert1343_semantic_valid) s

theorem lpqOrder10Cert1343_real_primal_bound (x : Fin lpqOrder10Cert1343.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1343 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1343 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1343 lpqOrder10Cert1343_valid x h

end Erdos23
