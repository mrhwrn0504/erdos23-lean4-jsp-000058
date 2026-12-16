module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2400 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6029,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 2, 8, 1, 8, 9, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 9, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 2, 8, 6, 8, 9, 8, 0, 6, 0, 1, 1, 7, 8, 7, 7, 8, 0, 1, 7, 0, 2, 8, 8, 8, 7, 8, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2400_valid : lpqSparseCertificateCheck lpqOrder10Cert2400 = true := by
  decide +kernel

theorem lpqOrder10Cert2400_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2400 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2400_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2400.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2400 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2400 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2400 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2400 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2400 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2400 lpqOrder10Cert2400_semantic_valid) s

theorem lpqOrder10Cert2400_real_primal_bound (x : Fin lpqOrder10Cert2400.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2400 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2400 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2400 lpqOrder10Cert2400_valid x h

def lpqOrder10Cert2401 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6030,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 9, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 9, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 9, 8, 0, 6, 0, 1, 1, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2401_valid : lpqSparseCertificateCheck lpqOrder10Cert2401 = true := by
  decide +kernel

theorem lpqOrder10Cert2401_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2401 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2401_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2401.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2401 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2401 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2401 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2401 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2401 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2401 lpqOrder10Cert2401_semantic_valid) s

theorem lpqOrder10Cert2401_real_primal_bound (x : Fin lpqOrder10Cert2401.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2401 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2401 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2401 lpqOrder10Cert2401_valid x h

def lpqOrder10Cert2402 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6044,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 8, 0, 1, 0, 0, 2, 7, 1, 9, 9, 9, 0, 1, 2, 2, 1, 7, 9, 2, 7, 8, 0, 1, 2, 2, 2, 7, 9, 7, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 1, 0, 4, 4, 5, 9, 7, 7, 8, 5, 1, 0, 0, 2, 7, 6, 9, 9, 9, 0, 6, 2, 2, 1, 7, 9, 7, 7, 8, 0, 1, 7, 0, 2, 8, 9, 8, 8, 8, 0, 1, 0, 8, 2, 7, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2402_valid : lpqSparseCertificateCheck lpqOrder10Cert2402 = true := by
  decide +kernel

theorem lpqOrder10Cert2402_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2402 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2402_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2402.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2402 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2402 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2402 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2402 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2402 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2402 lpqOrder10Cert2402_semantic_valid) s

theorem lpqOrder10Cert2402_real_primal_bound (x : Fin lpqOrder10Cert2402.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2402 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2402 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2402 lpqOrder10Cert2402_valid x h

def lpqOrder10Cert2403 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6045,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 8, 0, 1, 0, 0, 0, 9, 1, 9, 9, 9, 0, 1, 0, 0, 1, 7, 9, 2, 7, 8, 0, 1, 2, 2, 2, 7, 9, 7, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 1, 0, 4, 4, 5, 9, 7, 7, 8, 5, 1, 0, 0, 0, 9, 6, 9, 9, 9, 0, 6, 0, 0, 1, 7, 9, 7, 7, 8, 0, 1, 7, 0, 0, 8, 9, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2403_valid : lpqSparseCertificateCheck lpqOrder10Cert2403 = true := by
  decide +kernel

theorem lpqOrder10Cert2403_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2403 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2403_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2403.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2403 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2403 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2403 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2403 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2403 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2403 lpqOrder10Cert2403_semantic_valid) s

theorem lpqOrder10Cert2403_real_primal_bound (x : Fin lpqOrder10Cert2403.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2403 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2403 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2403 lpqOrder10Cert2403_valid x h

def lpqOrder10Cert2404 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6051,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 5, 3, 3, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 2, 2, 7, 1, 8, 8, 8, 0, 1, 2, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 2, 2, 7, 6, 8, 8, 8, 0, 6, 2, 1, 1, 7, 8, 7, 7, 8, 0, 1, 7, 2, 2, 7, 8, 8, 8, 8, 0, 1, 2, 8, 1, 7, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2404_valid : lpqSparseCertificateCheck lpqOrder10Cert2404 = true := by
  decide +kernel

theorem lpqOrder10Cert2404_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2404 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2404_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2404.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2404 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2404 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2404 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2404 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2404 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2404 lpqOrder10Cert2404_semantic_valid) s

theorem lpqOrder10Cert2404_real_primal_bound (x : Fin lpqOrder10Cert2404.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2404 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2404 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2404 lpqOrder10Cert2404_valid x h

def lpqOrder10Cert2405 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6052,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 8, 0, 1, 2, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 9, 7, 7, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 8, 0, 6, 2, 1, 1, 7, 9, 7, 7, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2405_valid : lpqSparseCertificateCheck lpqOrder10Cert2405 = true := by
  decide +kernel

theorem lpqOrder10Cert2405_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2405 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2405_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2405.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2405 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2405 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2405 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2405 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2405 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2405 lpqOrder10Cert2405_semantic_valid) s

theorem lpqOrder10Cert2405_real_primal_bound (x : Fin lpqOrder10Cert2405.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2405 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2405 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2405 lpqOrder10Cert2405_valid x h

def lpqOrder10Cert2406 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6061,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 8, 8, 0, 6, 0, 1, 1, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2406_valid : lpqSparseCertificateCheck lpqOrder10Cert2406 = true := by
  decide +kernel

theorem lpqOrder10Cert2406_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2406 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2406_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2406.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2406 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2406 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2406 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2406 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2406 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2406 lpqOrder10Cert2406_semantic_valid) s

theorem lpqOrder10Cert2406_real_primal_bound (x : Fin lpqOrder10Cert2406.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2406 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2406 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2406 lpqOrder10Cert2406_valid x h

def lpqOrder10Cert2407 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6114,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 5, 5, 3, 3, 1, 4, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 3, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 0, 1, 2, 5, 5, 5, 6, 7, 3, 8, 8, 8, 0, 3, 3, 5, 6, 7, 8, 4, 8, 8, 0, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 7, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 5, 5, 5, 6, 7, 8, 8, 8, 8, 0, 8, 3, 5, 6, 7, 9, 9, 9, 8, 0, 3, 9],
  demands := [(1, 9), (2, 8), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2407_valid : lpqSparseCertificateCheck lpqOrder10Cert2407 = true := by
  decide +kernel

theorem lpqOrder10Cert2407_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2407 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2407_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2407.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2407 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2407 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2407 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2407 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2407 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2407 lpqOrder10Cert2407_semantic_valid) s

theorem lpqOrder10Cert2407_real_primal_bound (x : Fin lpqOrder10Cert2407.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2407 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2407 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2407 lpqOrder10Cert2407_valid x h

def lpqOrder10Cert2408 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6121,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 3, 1, 3, 1, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 0, 7, 7, 2, 8, 9, 9, 0, 2, 0, 2, 8, 8, 7, 3, 9, 9, 0, 0, 3, 0, 9, 6, 9, 8, 4, 9, 0, 0, 0, 4, 9, 6, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 7, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(282, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2408_valid : lpqSparseCertificateCheck lpqOrder10Cert2408 = true := by
  decide +kernel

theorem lpqOrder10Cert2408_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2408 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2408_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2408.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2408 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2408 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2408 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2408 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2408 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2408 lpqOrder10Cert2408_semantic_valid) s

theorem lpqOrder10Cert2408_real_primal_bound (x : Fin lpqOrder10Cert2408.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2408 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2408 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2408 lpqOrder10Cert2408_valid x h

def lpqOrder10Cert2409 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6123,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 7, 9, 0, 9, 0, 2, 5, 5, 1, 8, 8, 9, 9, 1, 9, 1, 6, 7, 8, 2, 7, 9, 0, 9, 2, 2, 7, 7, 8, 7, 3, 9, 0, 9, 3, 3, 7, 5, 6, 7, 7, 4, 9, 9, 9, 1, 4, 5, 6, 7, 7, 9, 5, 9, 0, 2, 5, 5, 6, 8, 8, 9, 9, 6, 9, 1, 6, 7, 8, 7, 7, 9, 0, 9, 7, 2, 7, 7, 8, 8, 8, 9, 9, 1, 2, 8, 6, 5, 6, 7, 7, 9, 9, 9, 9, 1, 9],
  demands := [(0, 1), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2409_valid : lpqSparseCertificateCheck lpqOrder10Cert2409 = true := by
  decide +kernel

theorem lpqOrder10Cert2409_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2409 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2409_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2409.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2409 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2409 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2409 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2409 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2409 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2409 lpqOrder10Cert2409_semantic_valid) s

theorem lpqOrder10Cert2409_real_primal_bound (x : Fin lpqOrder10Cert2409.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2409 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2409 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2409 lpqOrder10Cert2409_valid x h

def lpqOrder10Cert2410 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6124,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 0, 1, 2, 7, 5, 5, 6, 7, 3, 8, 8, 8, 8, 3, 3, 5, 6, 7, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 7, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 7, 5, 5, 6, 7, 8, 8, 8, 8, 8, 8, 3, 5, 6, 7, 9, 9, 9, 8, 8, 3, 9],
  demands := [(1, 9), (2, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2410_valid : lpqSparseCertificateCheck lpqOrder10Cert2410 = true := by
  decide +kernel

theorem lpqOrder10Cert2410_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2410 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2410_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2410.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2410 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2410 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2410 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2410 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2410 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2410 lpqOrder10Cert2410_semantic_valid) s

theorem lpqOrder10Cert2410_real_primal_bound (x : Fin lpqOrder10Cert2410.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2410 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2410 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2410 lpqOrder10Cert2410_valid x h

def lpqOrder10Cert2411 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6160,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 8, 8, 0, 1, 2, 7, 7, 5, 6, 7, 3, 8, 8, 8, 8, 3, 3, 5, 6, 7, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 7, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 8, 8, 0, 1, 7, 7, 7, 5, 6, 7, 8, 8, 8, 8, 8, 8, 3, 5, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2411_valid : lpqSparseCertificateCheck lpqOrder10Cert2411 = true := by
  decide +kernel

theorem lpqOrder10Cert2411_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2411 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2411_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2411.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2411 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2411 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2411 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2411 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2411 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2411 lpqOrder10Cert2411_semantic_valid) s

theorem lpqOrder10Cert2411_real_primal_bound (x : Fin lpqOrder10Cert2411.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2411 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2411 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2411 lpqOrder10Cert2411_valid x h

def lpqOrder10Cert2412 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6161,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 7, 7, 9, 0, 1, 1, 1, 1, 7, 7, 2, 7, 9, 0, 1, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 7, 7, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2412_valid : lpqSparseCertificateCheck lpqOrder10Cert2412 = true := by
  decide +kernel

theorem lpqOrder10Cert2412_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2412 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2412_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2412.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2412 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2412 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2412 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2412 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2412 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2412 lpqOrder10Cert2412_semantic_valid) s

theorem lpqOrder10Cert2412_real_primal_bound (x : Fin lpqOrder10Cert2412.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2412 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2412 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2412 lpqOrder10Cert2412_valid x h

def lpqOrder10Cert2413 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6165,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 8, 8, 0, 1, 2, 7, 7, 5, 6, 7, 3, 8, 8, 8, 8, 3, 3, 5, 6, 7, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 7, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 8, 8, 0, 1, 7, 7, 7, 5, 6, 7, 8, 8, 8, 8, 8, 8, 3, 5, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2413_valid : lpqSparseCertificateCheck lpqOrder10Cert2413 = true := by
  decide +kernel

theorem lpqOrder10Cert2413_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2413 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2413_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2413.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2413 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2413 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2413 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2413 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2413 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2413 lpqOrder10Cert2413_semantic_valid) s

theorem lpqOrder10Cert2413_real_primal_bound (x : Fin lpqOrder10Cert2413.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2413 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2413 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2413 lpqOrder10Cert2413_valid x h

def lpqOrder10Cert2414 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6166,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 7, 7, 8, 0, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 1, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 7, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2414_valid : lpqSparseCertificateCheck lpqOrder10Cert2414 = true := by
  decide +kernel

theorem lpqOrder10Cert2414_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2414 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2414_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2414.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2414 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2414 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2414 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2414 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2414 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2414 lpqOrder10Cert2414_semantic_valid) s

theorem lpqOrder10Cert2414_real_primal_bound (x : Fin lpqOrder10Cert2414.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2414 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2414 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2414 lpqOrder10Cert2414_valid x h

def lpqOrder10Cert2415 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6169,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 7, 7, 8, 0, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 1, 2, 2, 2, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 7, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2415_valid : lpqSparseCertificateCheck lpqOrder10Cert2415 = true := by
  decide +kernel

theorem lpqOrder10Cert2415_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2415 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2415_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2415.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2415 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2415 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2415 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2415 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2415 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2415 lpqOrder10Cert2415_semantic_valid) s

theorem lpqOrder10Cert2415_real_primal_bound (x : Fin lpqOrder10Cert2415.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2415 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2415 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2415 lpqOrder10Cert2415_valid x h

def lpqOrder10Cert2416 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6191,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 5, 5, 3, 1, 3, 4, 2, 2, 4, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 3, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 0, 6, 8, 8, 7, 3, 9, 9, 0, 0, 3, 6, 6, 6, 7, 8, 4, 9, 9, 0, 0, 4, 6, 6, 7, 8, 9, 5, 9, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 6, 8, 8, 7, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2416_valid : lpqSparseCertificateCheck lpqOrder10Cert2416 = true := by
  decide +kernel

theorem lpqOrder10Cert2416_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2416 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2416_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2416.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2416 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2416 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2416 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2416 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2416 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2416 lpqOrder10Cert2416_semantic_valid) s

theorem lpqOrder10Cert2416_real_primal_bound (x : Fin lpqOrder10Cert2416.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2416 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2416 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2416 lpqOrder10Cert2416_valid x h

def lpqOrder10Cert2417 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6192,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 2, 7, 1, 7, 8, 9, 0, 1, 1, 1, 2, 7, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 7, 7, 9, 9, 4, 0, 1, 2, 2, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 2, 7, 6, 7, 8, 9, 0, 6, 1, 1, 2, 7, 7, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 2, 7, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2417_valid : lpqSparseCertificateCheck lpqOrder10Cert2417 = true := by
  decide +kernel

theorem lpqOrder10Cert2417_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2417 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2417_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2417.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2417 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2417 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2417 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2417 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2417 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2417 lpqOrder10Cert2417_semantic_valid) s

theorem lpqOrder10Cert2417_real_primal_bound (x : Fin lpqOrder10Cert2417.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2417 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2417 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2417 lpqOrder10Cert2417_valid x h

def lpqOrder10Cert2418 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6193,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 7, 8, 8, 0, 1, 1, 1, 2, 7, 7, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 7, 8, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 7, 7, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2418_valid : lpqSparseCertificateCheck lpqOrder10Cert2418 = true := by
  decide +kernel

theorem lpqOrder10Cert2418_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2418 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2418_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2418.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2418 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2418 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2418 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2418 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2418 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2418 lpqOrder10Cert2418_semantic_valid) s

theorem lpqOrder10Cert2418_real_primal_bound (x : Fin lpqOrder10Cert2418.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2418 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2418 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2418 lpqOrder10Cert2418_valid x h

def lpqOrder10Cert2419 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6194,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 5, 5, 4, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 7, 8, 8, 0, 1, 1, 0, 2, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 7, 8, 3, 8, 0, 1, 0, 3, 3, 8, 7, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 7, 8, 8, 0, 6, 1, 0, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 7, 8, 8, 8, 0, 1, 0, 8, 2, 7, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2419_valid : lpqSparseCertificateCheck lpqOrder10Cert2419 = true := by
  decide +kernel

theorem lpqOrder10Cert2419_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2419 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2419_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2419.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2419 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2419 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2419 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2419 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2419 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2419 lpqOrder10Cert2419_semantic_valid) s

theorem lpqOrder10Cert2419_real_primal_bound (x : Fin lpqOrder10Cert2419.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2419 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2419 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2419 lpqOrder10Cert2419_valid x h

def lpqOrder10Cert2420 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6195,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 7, 8, 8, 0, 1, 1, 1, 2, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 7, 8, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 8, 8, 8, 0, 1, 0, 8, 2, 7, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2420_valid : lpqSparseCertificateCheck lpqOrder10Cert2420 = true := by
  decide +kernel

theorem lpqOrder10Cert2420_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2420 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2420_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2420.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2420 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2420 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2420 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2420 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2420 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2420 lpqOrder10Cert2420_semantic_valid) s

theorem lpqOrder10Cert2420_real_primal_bound (x : Fin lpqOrder10Cert2420.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2420 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2420 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2420 lpqOrder10Cert2420_valid x h

def lpqOrder10Cert2421 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6206,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 6, 7, 9, 4, 9, 0, 0, 0, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 6, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2421_valid : lpqSparseCertificateCheck lpqOrder10Cert2421 = true := by
  decide +kernel

theorem lpqOrder10Cert2421_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2421 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2421_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2421.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2421 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2421 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2421 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2421 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2421 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2421 lpqOrder10Cert2421_semantic_valid) s

theorem lpqOrder10Cert2421_real_primal_bound (x : Fin lpqOrder10Cert2421.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2421 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2421 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2421 lpqOrder10Cert2421_valid x h

def lpqOrder10Cert2422 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6208,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 0, 2, 8, 1, 8, 8, 9, 0, 1, 0, 1, 2, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 3, 7, 8, 9, 9, 4, 0, 1, 2, 2, 4, 5, 8, 7, 7, 9, 5, 1, 0, 0, 2, 8, 6, 8, 8, 9, 0, 6, 0, 1, 2, 7, 8, 7, 7, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2422_valid : lpqSparseCertificateCheck lpqOrder10Cert2422 = true := by
  decide +kernel

theorem lpqOrder10Cert2422_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2422 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2422_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2422.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2422 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2422 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2422 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2422 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2422 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2422 lpqOrder10Cert2422_semantic_valid) s

theorem lpqOrder10Cert2422_real_primal_bound (x : Fin lpqOrder10Cert2422.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2422 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2422 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2422 lpqOrder10Cert2422_valid x h

def lpqOrder10Cert2423 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6209,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 5, 3, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 2, 8, 1, 8, 7, 8, 0, 1, 0, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 2, 8, 6, 8, 7, 8, 0, 6, 0, 1, 2, 7, 8, 7, 7, 8, 0, 1, 7, 0, 2, 8, 8, 8, 7, 8, 0, 1, 0, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(1, 3), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2423_valid : lpqSparseCertificateCheck lpqOrder10Cert2423 = true := by
  decide +kernel

theorem lpqOrder10Cert2423_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2423 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2423_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2423.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2423 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2423 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2423 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2423 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2423 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2423 lpqOrder10Cert2423_semantic_valid) s

theorem lpqOrder10Cert2423_real_primal_bound (x : Fin lpqOrder10Cert2423.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2423 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2423 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2423 lpqOrder10Cert2423_valid x h

def lpqOrder10Cert2424 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6211,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 5, 3, 3, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 2, 2, 7, 1, 8, 8, 8, 0, 1, 2, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 2, 2, 7, 6, 8, 8, 8, 0, 6, 2, 1, 2, 7, 8, 7, 7, 8, 0, 1, 7, 2, 2, 7, 8, 8, 8, 8, 0, 1, 2, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((49 : ℚ) / (2 : ℚ))), (463, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2424_valid : lpqSparseCertificateCheck lpqOrder10Cert2424 = true := by
  decide +kernel

theorem lpqOrder10Cert2424_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2424 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2424_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2424.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2424 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2424 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2424 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2424 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2424 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2424 lpqOrder10Cert2424_semantic_valid) s

theorem lpqOrder10Cert2424_real_primal_bound (x : Fin lpqOrder10Cert2424.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2424 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2424 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2424 lpqOrder10Cert2424_valid x h

def lpqOrder10Cert2425 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6212,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 2, 8, 1, 8, 8, 8, 0, 1, 0, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 2, 8, 6, 8, 8, 8, 0, 6, 0, 1, 2, 7, 8, 7, 7, 8, 0, 1, 7, 0, 2, 8, 8, 8, 8, 8, 0, 1, 0, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2425_valid : lpqSparseCertificateCheck lpqOrder10Cert2425 = true := by
  decide +kernel

theorem lpqOrder10Cert2425_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2425 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2425_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2425.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2425 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2425 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2425 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2425 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2425 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2425 lpqOrder10Cert2425_semantic_valid) s

theorem lpqOrder10Cert2425_real_primal_bound (x : Fin lpqOrder10Cert2425.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2425 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2425 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2425 lpqOrder10Cert2425_valid x h

def lpqOrder10Cert2426 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6219,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2426_valid : lpqSparseCertificateCheck lpqOrder10Cert2426 = true := by
  decide +kernel

theorem lpqOrder10Cert2426_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2426 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2426_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2426.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2426 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2426 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2426 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2426 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2426 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2426 lpqOrder10Cert2426_semantic_valid) s

theorem lpqOrder10Cert2426_real_primal_bound (x : Fin lpqOrder10Cert2426.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2426 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2426 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2426 lpqOrder10Cert2426_valid x h

def lpqOrder10Cert2427 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6220,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 2, 7, 1, 7, 7, 9, 0, 1, 1, 1, 2, 7, 7, 2, 7, 9, 0, 1, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 7, 7, 9, 9, 4, 0, 1, 2, 2, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 2, 7, 6, 7, 7, 9, 0, 6, 1, 1, 2, 7, 7, 7, 7, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 2, 7, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2427_valid : lpqSparseCertificateCheck lpqOrder10Cert2427 = true := by
  decide +kernel

theorem lpqOrder10Cert2427_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2427 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2427_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2427.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2427 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2427 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2427 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2427 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2427 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2427 lpqOrder10Cert2427_semantic_valid) s

theorem lpqOrder10Cert2427_real_primal_bound (x : Fin lpqOrder10Cert2427.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2427 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2427 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2427 lpqOrder10Cert2427_valid x h

def lpqOrder10Cert2428 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6221,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 2, 7, 1, 7, 7, 8, 0, 1, 1, 1, 2, 7, 7, 2, 7, 8, 0, 1, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 2, 7, 6, 7, 7, 8, 0, 6, 1, 1, 2, 7, 7, 7, 7, 8, 0, 1, 7, 0, 2, 8, 8, 8, 7, 8, 0, 1, 0, 8, 2, 7, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2428_valid : lpqSparseCertificateCheck lpqOrder10Cert2428 = true := by
  decide +kernel

theorem lpqOrder10Cert2428_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2428 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2428_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2428.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2428 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2428 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2428 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2428 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2428 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2428 lpqOrder10Cert2428_semantic_valid) s

theorem lpqOrder10Cert2428_real_primal_bound (x : Fin lpqOrder10Cert2428.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2428 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2428 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2428 lpqOrder10Cert2428_valid x h

def lpqOrder10Cert2429 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6222,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 2, 7, 1, 7, 7, 8, 0, 1, 1, 1, 2, 7, 7, 2, 7, 8, 0, 1, 2, 2, 2, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 2, 7, 6, 7, 7, 8, 0, 6, 1, 1, 2, 7, 7, 7, 7, 8, 0, 1, 7, 0, 2, 8, 8, 8, 8, 8, 0, 1, 0, 8, 2, 7, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2429_valid : lpqSparseCertificateCheck lpqOrder10Cert2429 = true := by
  decide +kernel

theorem lpqOrder10Cert2429_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2429 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2429_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2429.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2429 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2429 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2429 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2429 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2429 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2429 lpqOrder10Cert2429_semantic_valid) s

theorem lpqOrder10Cert2429_real_primal_bound (x : Fin lpqOrder10Cert2429.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2429 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2429 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2429 lpqOrder10Cert2429_valid x h

def lpqOrder10Cert2430 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6229,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 2, 0, 2, 8, 1, 8, 8, 7, 0, 1, 2, 1, 2, 8, 8, 2, 7, 7, 0, 1, 2, 2, 2, 8, 8, 7, 3, 7, 0, 1, 3, 3, 3, 8, 8, 7, 7, 4, 0, 1, 4, 2, 4, 5, 8, 8, 8, 7, 5, 1, 2, 0, 2, 8, 6, 8, 8, 7, 0, 6, 2, 1, 2, 8, 8, 7, 7, 7, 0, 1, 7, 2, 2, 8, 8, 8, 8, 7, 0, 1, 2, 8, 2, 8, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2430_valid : lpqSparseCertificateCheck lpqOrder10Cert2430 = true := by
  decide +kernel

theorem lpqOrder10Cert2430_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2430 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2430_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2430.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2430 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2430 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2430 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2430 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2430 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2430 lpqOrder10Cert2430_semantic_valid) s

theorem lpqOrder10Cert2430_real_primal_bound (x : Fin lpqOrder10Cert2430.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2430 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2430 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2430 lpqOrder10Cert2430_valid x h

def lpqOrder10Cert2431 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6232,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 2, 2, 0, 9, 1, 9, 9, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 7, 0, 1, 2, 2, 2, 9, 9, 7, 3, 7, 0, 1, 3, 3, 3, 9, 9, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 2, 2, 0, 9, 6, 9, 9, 9, 0, 6, 2, 2, 1, 9, 9, 7, 7, 7, 0, 1, 7, 2, 2, 9, 9, 8, 8, 8, 0, 1, 2, 8, 2, 9, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2431_valid : lpqSparseCertificateCheck lpqOrder10Cert2431 = true := by
  decide +kernel

theorem lpqOrder10Cert2431_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2431 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2431_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2431.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2431 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2431 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2431 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2431 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2431 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2431 lpqOrder10Cert2431_semantic_valid) s

theorem lpqOrder10Cert2431_real_primal_bound (x : Fin lpqOrder10Cert2431.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2431 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2431 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2431 lpqOrder10Cert2431_valid x h

def lpqOrder10Cert2432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6233,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 0, 0, 0, 7, 6, 2, 8, 8, 8, 0, 2, 0, 0, 8, 6, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (3, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2432_valid : lpqSparseCertificateCheck lpqOrder10Cert2432 = true := by
  decide +kernel

theorem lpqOrder10Cert2432_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2432 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2432_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2432.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2432 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2432 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2432 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2432 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2432 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2432 lpqOrder10Cert2432_semantic_valid) s

theorem lpqOrder10Cert2432_real_primal_bound (x : Fin lpqOrder10Cert2432.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2432 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2432 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2432 lpqOrder10Cert2432_valid x h

def lpqOrder10Cert2433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6234,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 1, 2, 2, 2, 8, 8, 7, 3, 7, 0, 1, 3, 3, 3, 9, 8, 7, 7, 4, 0, 1, 4, 2, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 0, 8, 8, 7, 7, 7, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 8, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2433_valid : lpqSparseCertificateCheck lpqOrder10Cert2433 = true := by
  decide +kernel

theorem lpqOrder10Cert2433_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2433 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2433_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2433.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2433 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2433 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2433 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2433 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2433 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2433 lpqOrder10Cert2433_semantic_valid) s

theorem lpqOrder10Cert2433_real_primal_bound (x : Fin lpqOrder10Cert2433.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2433 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2433 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2433 lpqOrder10Cert2433_valid x h

def lpqOrder10Cert2434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6236,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 3, 3, 3, 0, 6, 4, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 8, 0, 1, 2, 0, 2, 8, 1, 9, 9, 9, 0, 1, 2, 2, 1, 8, 9, 2, 7, 7, 0, 1, 2, 2, 2, 8, 9, 7, 3, 7, 0, 1, 3, 3, 3, 8, 9, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 8, 8, 8, 5, 1, 2, 0, 2, 8, 6, 9, 9, 9, 0, 6, 2, 2, 1, 8, 9, 7, 7, 7, 0, 1, 7, 2, 2, 8, 9, 8, 8, 8, 0, 1, 2, 8, 2, 8, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2434_valid : lpqSparseCertificateCheck lpqOrder10Cert2434 = true := by
  decide +kernel

theorem lpqOrder10Cert2434_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2434 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2434_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2434.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2434 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2434 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2434 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2434 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2434 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2434 lpqOrder10Cert2434_semantic_valid) s

theorem lpqOrder10Cert2434_real_primal_bound (x : Fin lpqOrder10Cert2434.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2434 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2434 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2434 lpqOrder10Cert2434_valid x h

def lpqOrder10Cert2435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6237,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 8, 0, 1, 2, 0, 0, 9, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 7, 0, 1, 2, 2, 2, 8, 9, 7, 3, 7, 0, 1, 3, 3, 3, 8, 9, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 8, 8, 8, 5, 1, 2, 0, 0, 9, 6, 9, 9, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 7, 0, 1, 7, 2, 2, 8, 9, 8, 8, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2435_valid : lpqSparseCertificateCheck lpqOrder10Cert2435 = true := by
  decide +kernel

theorem lpqOrder10Cert2435_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2435 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2435_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2435.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2435 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2435 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2435 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2435 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2435 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2435 lpqOrder10Cert2435_semantic_valid) s

theorem lpqOrder10Cert2435_real_primal_bound (x : Fin lpqOrder10Cert2435.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2435 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2435 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2435 lpqOrder10Cert2435_valid x h

def lpqOrder10Cert2436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6241,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 2, 0, 0, 8, 1, 8, 8, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 1, 2, 2, 2, 8, 8, 7, 3, 7, 0, 1, 3, 3, 3, 8, 8, 7, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 2, 0, 0, 8, 6, 8, 8, 8, 0, 6, 2, 1, 1, 8, 8, 7, 7, 7, 0, 1, 7, 2, 2, 8, 8, 8, 8, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2436_valid : lpqSparseCertificateCheck lpqOrder10Cert2436 = true := by
  decide +kernel

theorem lpqOrder10Cert2436_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2436 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2436_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2436.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2436 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2436 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2436 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2436 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2436 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2436 lpqOrder10Cert2436_semantic_valid) s

theorem lpqOrder10Cert2436_real_primal_bound (x : Fin lpqOrder10Cert2436.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2436 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2436 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2436 lpqOrder10Cert2436_valid x h

def lpqOrder10Cert2437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6244,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 7, 7, 8, 0, 1, 1, 1, 0, 7, 7, 2, 7, 8, 0, 1, 2, 2, 2, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 7, 7, 8, 0, 6, 1, 1, 0, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2437_valid : lpqSparseCertificateCheck lpqOrder10Cert2437 = true := by
  decide +kernel

theorem lpqOrder10Cert2437_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2437 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2437_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2437.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2437 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2437 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2437 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2437 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2437 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2437 lpqOrder10Cert2437_semantic_valid) s

theorem lpqOrder10Cert2437_real_primal_bound (x : Fin lpqOrder10Cert2437.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2437 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2437 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2437 lpqOrder10Cert2437_valid x h

def lpqOrder10Cert2438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6252,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 1, 3, 1, 1, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 7, 0, 1, 0, 0, 0, 9, 1, 9, 9, 9, 0, 1, 0, 0, 1, 7, 9, 2, 7, 7, 0, 1, 2, 2, 2, 7, 9, 7, 3, 7, 0, 1, 3, 3, 3, 7, 9, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 7, 7, 7, 5, 1, 0, 0, 0, 9, 6, 9, 9, 9, 0, 6, 0, 0, 1, 7, 9, 7, 7, 7, 0, 1, 7, 0, 0, 8, 9, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2438_valid : lpqSparseCertificateCheck lpqOrder10Cert2438 = true := by
  decide +kernel

theorem lpqOrder10Cert2438_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2438 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2438_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2438.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2438 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2438 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2438 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2438 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2438 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2438 lpqOrder10Cert2438_semantic_valid) s

theorem lpqOrder10Cert2438_real_primal_bound (x : Fin lpqOrder10Cert2438.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2438 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2438 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2438 lpqOrder10Cert2438_valid x h

def lpqOrder10Cert2439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6255,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 7, 0, 1, 0, 0, 2, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 1, 2, 2, 2, 7, 8, 7, 3, 7, 0, 1, 3, 3, 3, 7, 9, 7, 7, 4, 0, 1, 4, 0, 4, 5, 8, 7, 7, 7, 5, 1, 0, 0, 2, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 7, 7, 0, 1, 7, 0, 2, 8, 8, 8, 8, 7, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2439_valid : lpqSparseCertificateCheck lpqOrder10Cert2439 = true := by
  decide +kernel

theorem lpqOrder10Cert2439_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2439 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2439_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2439.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2439 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2439 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2439 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2439 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2439 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2439 lpqOrder10Cert2439_semantic_valid) s

theorem lpqOrder10Cert2439_real_primal_bound (x : Fin lpqOrder10Cert2439.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2439 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2439 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2439 lpqOrder10Cert2439_valid x h

def lpqOrder10Cert2440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6256,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 1, 3, 1, 1, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 7, 0, 1, 0, 0, 2, 7, 1, 9, 9, 9, 0, 1, 2, 2, 1, 7, 9, 2, 7, 7, 0, 1, 2, 2, 2, 7, 9, 7, 3, 7, 0, 1, 3, 3, 3, 7, 9, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 7, 7, 7, 5, 1, 0, 0, 2, 7, 6, 9, 9, 9, 0, 6, 2, 2, 1, 7, 9, 7, 7, 7, 0, 1, 7, 0, 2, 8, 9, 8, 8, 8, 0, 1, 0, 8, 2, 7, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2440_valid : lpqSparseCertificateCheck lpqOrder10Cert2440 = true := by
  decide +kernel

theorem lpqOrder10Cert2440_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2440 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2440_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2440.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2440 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2440 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2440 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2440 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2440 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2440 lpqOrder10Cert2440_semantic_valid) s

theorem lpqOrder10Cert2440_real_primal_bound (x : Fin lpqOrder10Cert2440.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2440 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2440 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2440 lpqOrder10Cert2440_valid x h

def lpqOrder10Cert2441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6257,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 7, 0, 1, 0, 2, 0, 9, 1, 8, 8, 8, 0, 1, 2, 1, 1, 7, 8, 2, 7, 7, 0, 1, 2, 2, 2, 7, 8, 7, 3, 7, 0, 1, 3, 3, 3, 7, 8, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 7, 7, 7, 5, 1, 0, 2, 0, 9, 6, 8, 8, 8, 0, 6, 2, 1, 1, 7, 9, 7, 7, 7, 0, 1, 7, 2, 0, 9, 8, 8, 8, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2441_valid : lpqSparseCertificateCheck lpqOrder10Cert2441 = true := by
  decide +kernel

theorem lpqOrder10Cert2441_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2441 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2441_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2441.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2441 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2441 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2441 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2441 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2441 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2441 lpqOrder10Cert2441_semantic_valid) s

theorem lpqOrder10Cert2441_real_primal_bound (x : Fin lpqOrder10Cert2441.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2441 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2441 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2441 lpqOrder10Cert2441_valid x h

def lpqOrder10Cert2442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6263,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 7, 0, 1, 0, 0, 0, 8, 1, 8, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 1, 2, 2, 2, 7, 8, 7, 3, 7, 0, 1, 3, 3, 3, 7, 8, 7, 7, 4, 0, 1, 4, 4, 4, 5, 8, 7, 7, 7, 5, 1, 0, 0, 0, 8, 6, 8, 8, 8, 0, 6, 0, 1, 1, 7, 8, 7, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2442_valid : lpqSparseCertificateCheck lpqOrder10Cert2442 = true := by
  decide +kernel

theorem lpqOrder10Cert2442_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2442 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2442_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2442.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2442 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2442 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2442 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2442 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2442 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2442 lpqOrder10Cert2442_semantic_valid) s

theorem lpqOrder10Cert2442_real_primal_bound (x : Fin lpqOrder10Cert2442.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2442 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2442 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2442 lpqOrder10Cert2442_valid x h

def lpqOrder10Cert2443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6280,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 0, 1, 0, 0, 0, 7, 1, 7, 7, 7, 0, 1, 1, 1, 1, 7, 7, 2, 7, 7, 0, 1, 2, 2, 2, 7, 7, 7, 3, 7, 0, 1, 3, 3, 3, 7, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 7, 7, 7, 7, 5, 1, 0, 0, 0, 7, 6, 7, 7, 7, 0, 6, 1, 1, 1, 7, 7, 7, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2443_valid : lpqSparseCertificateCheck lpqOrder10Cert2443 = true := by
  decide +kernel

theorem lpqOrder10Cert2443_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2443 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2443_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2443.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2443 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2443 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2443 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2443 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2443 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2443 lpqOrder10Cert2443_semantic_valid) s

theorem lpqOrder10Cert2443_real_primal_bound (x : Fin lpqOrder10Cert2443.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2443 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2443 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2443 lpqOrder10Cert2443_valid x h

def lpqOrder10Cert2444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6289,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 6, 1, 5, 1, 3, 5, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 2, 4, 2, 0, 7, 3, 5, 3, 1, 1, 5, 3, 5, 7, 0, 6, 2, 4, 6, 5, 1, 3, 3, 3, 6, 0, 4, 2, 2, 1, 3, 1, 3, 5, 2, 4, 0, 2, 4, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 1, 3, 1, 1, 6, 2, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 2, 1, 7, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 1, 7, 8, 8, 3, 9, 0, 1, 2, 3, 3, 7, 9, 8, 9, 4, 0, 1, 2, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 2, 1, 7, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 2, 1, 7, 8, 8, 8, 9, 0, 1, 2, 8, 1, 7, 9, 8, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 1), (0, 3), (0, 4), (2, 4), (5, 6), (5, 8), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2444_valid : lpqSparseCertificateCheck lpqOrder10Cert2444 = true := by
  decide +kernel

theorem lpqOrder10Cert2444_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2444 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2444_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2444.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2444 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2444 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2444 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2444 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2444 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2444 lpqOrder10Cert2444_semantic_valid) s

theorem lpqOrder10Cert2444_real_primal_bound (x : Fin lpqOrder10Cert2444.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2444 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2444 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2444 lpqOrder10Cert2444_valid x h

def lpqOrder10Cert2445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6290,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 2, 0, 0, 8, 1, 8, 9, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 9, 0, 1, 2, 2, 3, 9, 8, 7, 3, 9, 0, 1, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 3, 0, 4, 5, 8, 8, 9, 9, 5, 1, 2, 0, 0, 8, 6, 8, 9, 9, 0, 6, 2, 1, 0, 8, 8, 7, 7, 9, 0, 1, 7, 2, 3, 8, 8, 8, 9, 9, 0, 1, 2, 8, 0, 9, 8, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(1, 3), (1, 4), (2, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (227, ((25 : ℚ) / (2 : ℚ))), (332, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2445_valid : lpqSparseCertificateCheck lpqOrder10Cert2445 = true := by
  decide +kernel

theorem lpqOrder10Cert2445_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2445 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2445_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2445.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2445 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2445 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2445 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2445 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2445 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2445 lpqOrder10Cert2445_semantic_valid) s

theorem lpqOrder10Cert2445_real_primal_bound (x : Fin lpqOrder10Cert2445.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2445 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2445 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2445 lpqOrder10Cert2445_valid x h

def lpqOrder10Cert2446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6291,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 4, 6, 2, 3, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 4, 6, 2, 0, 4, 5, 7, 1, 5, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 5, 7, 3, 4, 0, 6, 2, 4, 3, 5, 1, 1, 3, 4, 6, 0, 4, 2, 1, 1, 3, 5, 1, 2, 2, 4, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 9, 7, 8, 0, 1, 2, 0, 0, 8, 1, 9, 7, 8, 0, 1, 2, 1, 0, 9, 8, 2, 7, 9, 0, 1, 2, 0, 2, 9, 8, 7, 3, 9, 0, 1, 3, 0, 2, 8, 8, 9, 7, 4, 0, 1, 2, 4, 4, 5, 8, 9, 7, 8, 5, 1, 2, 0, 0, 8, 6, 9, 7, 8, 0, 6, 2, 1, 0, 9, 8, 7, 7, 9, 0, 1, 7, 0, 2, 8, 8, 9, 7, 8, 0, 1, 2, 8, 0, 9, 8, 9, 7, 9, 0, 1, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (68, ((49 : ℚ) / (2 : ℚ))), (101, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2446_valid : lpqSparseCertificateCheck lpqOrder10Cert2446 = true := by
  decide +kernel

theorem lpqOrder10Cert2446_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2446 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2446_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2446.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2446 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2446 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2446 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2446 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2446 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2446 lpqOrder10Cert2446_semantic_valid) s

theorem lpqOrder10Cert2446_real_primal_bound (x : Fin lpqOrder10Cert2446.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2446 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2446 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2446 lpqOrder10Cert2446_valid x h

def lpqOrder10Cert2447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6292,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 5, 5, 3, 1, 3, 4, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 5, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 2, 2, 4, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 0, 0, 1, 0, 5, 6, 1, 7, 8, 9, 0, 1, 1, 1, 8, 6, 7, 2, 8, 9, 0, 1, 2, 1, 8, 8, 8, 7, 3, 9, 0, 0, 1, 3, 8, 5, 8, 7, 8, 4, 9, 0, 1, 9, 4, 5, 6, 7, 8, 9, 5, 0, 1, 0, 5, 6, 6, 7, 8, 9, 0, 6, 1, 0, 5, 6, 7, 7, 8, 9, 0, 1, 7, 1, 8, 8, 8, 7, 8, 9, 0, 0, 1, 8, 8, 5, 8, 7, 8, 9, 9, 0, 1, 9, 9],
  demands := [(0, 2), (2, 3), (2, 9), (4, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2447_valid : lpqSparseCertificateCheck lpqOrder10Cert2447 = true := by
  decide +kernel

theorem lpqOrder10Cert2447_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2447 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2447_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2447.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2447 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2447 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2447 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2447 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2447 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2447 lpqOrder10Cert2447_semantic_valid) s

theorem lpqOrder10Cert2447_real_primal_bound (x : Fin lpqOrder10Cert2447.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2447 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2447 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2447 lpqOrder10Cert2447_valid x h

end Erdos23
