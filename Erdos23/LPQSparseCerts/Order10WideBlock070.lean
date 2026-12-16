module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9897,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 0, 0, 2, 5, 1, 6, 8, 8, 1, 1, 1, 1, 2, 6, 6, 2, 9, 9, 0, 2, 2, 0, 2, 8, 8, 9, 3, 8, 0, 0, 0, 3, 3, 8, 8, 9, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 8, 8, 5, 0, 0, 0, 2, 6, 6, 6, 8, 8, 0, 6, 0, 0, 2, 7, 7, 7, 8, 8, 0, 0, 7, 0, 2, 8, 8, 6, 8, 8, 0, 0, 0, 8, 3, 6, 6, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3360_valid : lpqSparseCertificateCheck lpqOrder10Cert3360 = true := by
  decide +kernel

theorem lpqOrder10Cert3360_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3360 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3360_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3360.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3360 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3360 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3360 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3360 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3360 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3360 lpqOrder10Cert3360_semantic_valid) s

theorem lpqOrder10Cert3360_real_primal_bound (x : Fin lpqOrder10Cert3360.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3360 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3360 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3360 lpqOrder10Cert3360_valid x h

def lpqOrder10Cert3361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9898,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 9, 0, 0, 2, 0, 0, 5, 1, 8, 8, 9, 1, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 9, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 5, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3361_valid : lpqSparseCertificateCheck lpqOrder10Cert3361 = true := by
  decide +kernel

theorem lpqOrder10Cert3361_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3361 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3361_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3361.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3361 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3361 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3361 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3361 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3361 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3361 lpqOrder10Cert3361_semantic_valid) s

theorem lpqOrder10Cert3361_real_primal_bound (x : Fin lpqOrder10Cert3361.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3361 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3361 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3361 lpqOrder10Cert3361_valid x h

def lpqOrder10Cert3362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9899,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 0, 0, 2, 5, 1, 6, 8, 8, 1, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 8, 8, 5, 0, 0, 0, 2, 6, 6, 6, 8, 8, 0, 6, 0, 0, 2, 7, 7, 7, 8, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3362_valid : lpqSparseCertificateCheck lpqOrder10Cert3362 = true := by
  decide +kernel

theorem lpqOrder10Cert3362_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3362 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3362_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3362.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3362 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3362 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3362 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3362 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3362 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3362 lpqOrder10Cert3362_semantic_valid) s

theorem lpqOrder10Cert3362_real_primal_bound (x : Fin lpqOrder10Cert3362.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3362 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3362 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3362 lpqOrder10Cert3362_valid x h

def lpqOrder10Cert3363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9903,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 0, 6, 6, 2, 7, 9, 9, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 6, 6, 9, 4, 9, 0, 0, 0, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3363_valid : lpqSparseCertificateCheck lpqOrder10Cert3363 = true := by
  decide +kernel

theorem lpqOrder10Cert3363_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3363 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3363_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3363.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3363 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3363 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3363 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3363 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3363 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3363 lpqOrder10Cert3363_semantic_valid) s

theorem lpqOrder10Cert3363_real_primal_bound (x : Fin lpqOrder10Cert3363.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3363 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3363 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3363 lpqOrder10Cert3363_valid x h

def lpqOrder10Cert3364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9904,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 7, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3364_valid : lpqSparseCertificateCheck lpqOrder10Cert3364 = true := by
  decide +kernel

theorem lpqOrder10Cert3364_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3364 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3364_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3364.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3364 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3364 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3364 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3364 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3364 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3364 lpqOrder10Cert3364_semantic_valid) s

theorem lpqOrder10Cert3364_real_primal_bound (x : Fin lpqOrder10Cert3364.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3364 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3364 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3364 lpqOrder10Cert3364_valid x h

def lpqOrder10Cert3365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9917,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 1, 1, 6, 6, 6, 7, 8, 0, 6, 0, 1, 1, 7, 7, 6, 7, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3365_valid : lpqSparseCertificateCheck lpqOrder10Cert3365 = true := by
  decide +kernel

theorem lpqOrder10Cert3365_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3365 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3365_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3365.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3365 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3365 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3365 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3365 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3365 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3365 lpqOrder10Cert3365_semantic_valid) s

theorem lpqOrder10Cert3365_real_primal_bound (x : Fin lpqOrder10Cert3365.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3365 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3365 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3365 lpqOrder10Cert3365_valid x h

def lpqOrder10Cert3366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9918,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 7, 0, 0, 1, 1, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 9, 7, 7, 3, 7, 1, 2, 3, 3, 3, 5, 7, 7, 7, 4, 1, 2, 4, 4, 1, 5, 5, 6, 9, 7, 5, 0, 1, 1, 0, 6, 5, 6, 9, 7, 0, 6, 2, 2, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 9, 7, 0, 0, 1, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3366_valid : lpqSparseCertificateCheck lpqOrder10Cert3366 = true := by
  decide +kernel

theorem lpqOrder10Cert3366_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3366 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3366_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3366.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3366 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3366 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3366 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3366 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3366 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3366 lpqOrder10Cert3366_semantic_valid) s

theorem lpqOrder10Cert3366_real_primal_bound (x : Fin lpqOrder10Cert3366.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3366 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3366 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3366 lpqOrder10Cert3366_valid x h

def lpqOrder10Cert3367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9919,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 2, 5, 1, 6, 7, 8, 1, 1, 1, 0, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 5, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 6, 7, 8, 0, 0, 7, 0, 3, 8, 5, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(1, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3367_valid : lpqSparseCertificateCheck lpqOrder10Cert3367 = true := by
  decide +kernel

theorem lpqOrder10Cert3367_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3367 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3367_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3367.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3367 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3367 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3367 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3367 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3367 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3367 lpqOrder10Cert3367_semantic_valid) s

theorem lpqOrder10Cert3367_real_primal_bound (x : Fin lpqOrder10Cert3367.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3367 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3367 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3367 lpqOrder10Cert3367_valid x h

def lpqOrder10Cert3368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9920,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 6, 7, 8, 1, 1, 1, 0, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 5, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 5, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3368_valid : lpqSparseCertificateCheck lpqOrder10Cert3368 = true := by
  decide +kernel

theorem lpqOrder10Cert3368_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3368 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3368_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3368.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3368 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3368 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3368 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3368 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3368 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3368 lpqOrder10Cert3368_semantic_valid) s

theorem lpqOrder10Cert3368_real_primal_bound (x : Fin lpqOrder10Cert3368.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3368 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3368 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3368 lpqOrder10Cert3368_valid x h

def lpqOrder10Cert3369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9924,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3369_valid : lpqSparseCertificateCheck lpqOrder10Cert3369 = true := by
  decide +kernel

theorem lpqOrder10Cert3369_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3369 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3369_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3369.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3369 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3369 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3369 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3369 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3369 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3369 lpqOrder10Cert3369_semantic_valid) s

theorem lpqOrder10Cert3369_real_primal_bound (x : Fin lpqOrder10Cert3369.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3369 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3369 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3369 lpqOrder10Cert3369_valid x h

def lpqOrder10Cert3370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9925,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 1, 5, 1, 6, 7, 9, 1, 1, 1, 0, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 6, 7, 8, 0, 0, 7, 0, 1, 8, 5, 8, 8, 8, 0, 0, 0, 8, 2, 5, 9, 9, 9, 9, 1, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3370_valid : lpqSparseCertificateCheck lpqOrder10Cert3370 = true := by
  decide +kernel

theorem lpqOrder10Cert3370_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3370 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3370_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3370.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3370 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3370 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3370 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3370 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3370 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3370 lpqOrder10Cert3370_semantic_valid) s

theorem lpqOrder10Cert3370_real_primal_bound (x : Fin lpqOrder10Cert3370.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3370 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3370 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3370 lpqOrder10Cert3370_valid x h

def lpqOrder10Cert3371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9926,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 6, 7, 9, 1, 1, 1, 0, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 5, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3371_valid : lpqSparseCertificateCheck lpqOrder10Cert3371 = true := by
  decide +kernel

theorem lpqOrder10Cert3371_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3371 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3371_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3371.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3371 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3371 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3371 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3371 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3371 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3371 lpqOrder10Cert3371_semantic_valid) s

theorem lpqOrder10Cert3371_real_primal_bound (x : Fin lpqOrder10Cert3371.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3371 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3371 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3371 lpqOrder10Cert3371_valid x h

def lpqOrder10Cert3372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9927,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 6, 7, 8, 1, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3372_valid : lpqSparseCertificateCheck lpqOrder10Cert3372 = true := by
  decide +kernel

theorem lpqOrder10Cert3372_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3372 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3372_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3372.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3372 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3372 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3372 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3372 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3372 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3372 lpqOrder10Cert3372_semantic_valid) s

theorem lpqOrder10Cert3372_real_primal_bound (x : Fin lpqOrder10Cert3372.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3372 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3372 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3372 lpqOrder10Cert3372_valid x h

def lpqOrder10Cert3373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9948,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3373_valid : lpqSparseCertificateCheck lpqOrder10Cert3373 = true := by
  decide +kernel

theorem lpqOrder10Cert3373_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3373 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3373_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3373.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3373 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3373 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3373 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3373 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3373 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3373 lpqOrder10Cert3373_semantic_valid) s

theorem lpqOrder10Cert3373_real_primal_bound (x : Fin lpqOrder10Cert3373.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3373 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3373 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3373 lpqOrder10Cert3373_valid x h

def lpqOrder10Cert3374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9949,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 5, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3374_valid : lpqSparseCertificateCheck lpqOrder10Cert3374 = true := by
  decide +kernel

theorem lpqOrder10Cert3374_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3374 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3374_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3374.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3374 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3374 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3374 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3374 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3374 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3374 lpqOrder10Cert3374_semantic_valid) s

theorem lpqOrder10Cert3374_real_primal_bound (x : Fin lpqOrder10Cert3374.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3374 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3374 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3374 lpqOrder10Cert3374_valid x h

def lpqOrder10Cert3375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9950,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 6, 7, 8, 1, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3375_valid : lpqSparseCertificateCheck lpqOrder10Cert3375 = true := by
  decide +kernel

theorem lpqOrder10Cert3375_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3375 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3375_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3375.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3375 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3375 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3375 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3375 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3375 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3375 lpqOrder10Cert3375_semantic_valid) s

theorem lpqOrder10Cert3375_real_primal_bound (x : Fin lpqOrder10Cert3375.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3375 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3375 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3375 lpqOrder10Cert3375_valid x h

def lpqOrder10Cert3376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9951,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 6, 7, 8, 1, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3376_valid : lpqSparseCertificateCheck lpqOrder10Cert3376 = true := by
  decide +kernel

theorem lpqOrder10Cert3376_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3376 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3376_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3376.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3376 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3376 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3376 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3376 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3376 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3376 lpqOrder10Cert3376_semantic_valid) s

theorem lpqOrder10Cert3376_real_primal_bound (x : Fin lpqOrder10Cert3376.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3376 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3376 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3376 lpqOrder10Cert3376_valid x h

def lpqOrder10Cert3377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9952,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3377_valid : lpqSparseCertificateCheck lpqOrder10Cert3377 = true := by
  decide +kernel

theorem lpqOrder10Cert3377_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3377 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3377_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3377.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3377 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3377 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3377 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3377 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3377 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3377 lpqOrder10Cert3377_semantic_valid) s

theorem lpqOrder10Cert3377_real_primal_bound (x : Fin lpqOrder10Cert3377.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3377 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3377 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3377 lpqOrder10Cert3377_valid x h

def lpqOrder10Cert3378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9953,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3378_valid : lpqSparseCertificateCheck lpqOrder10Cert3378 = true := by
  decide +kernel

theorem lpqOrder10Cert3378_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3378 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3378_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3378.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3378 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3378 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3378 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3378 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3378 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3378 lpqOrder10Cert3378_semantic_valid) s

theorem lpqOrder10Cert3378_real_primal_bound (x : Fin lpqOrder10Cert3378.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3378 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3378 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3378 lpqOrder10Cert3378_valid x h

def lpqOrder10Cert3379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9954,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 6, 7, 8, 1, 1, 1, 1, 0, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3379_valid : lpqSparseCertificateCheck lpqOrder10Cert3379 = true := by
  decide +kernel

theorem lpqOrder10Cert3379_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3379 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3379_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3379.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3379 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3379 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3379 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3379 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3379 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3379 lpqOrder10Cert3379_semantic_valid) s

theorem lpqOrder10Cert3379_real_primal_bound (x : Fin lpqOrder10Cert3379.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3379 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3379 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3379 lpqOrder10Cert3379_valid x h

def lpqOrder10Cert3380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9955,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 0, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3380_valid : lpqSparseCertificateCheck lpqOrder10Cert3380 = true := by
  decide +kernel

theorem lpqOrder10Cert3380_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3380 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3380_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3380.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3380 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3380 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3380 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3380 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3380 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3380 lpqOrder10Cert3380_semantic_valid) s

theorem lpqOrder10Cert3380_real_primal_bound (x : Fin lpqOrder10Cert3380.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3380 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3380 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3380 lpqOrder10Cert3380_valid x h

def lpqOrder10Cert3381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9956,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 7, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3381_valid : lpqSparseCertificateCheck lpqOrder10Cert3381 = true := by
  decide +kernel

theorem lpqOrder10Cert3381_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3381 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3381_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3381.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3381 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3381 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3381 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3381 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3381 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3381 lpqOrder10Cert3381_semantic_valid) s

theorem lpqOrder10Cert3381_real_primal_bound (x : Fin lpqOrder10Cert3381.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3381 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3381 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3381 lpqOrder10Cert3381_valid x h

def lpqOrder10Cert3382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9957,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3382_valid : lpqSparseCertificateCheck lpqOrder10Cert3382 = true := by
  decide +kernel

theorem lpqOrder10Cert3382_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3382 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3382_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3382.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3382 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3382 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3382 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3382 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3382 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3382 lpqOrder10Cert3382_semantic_valid) s

theorem lpqOrder10Cert3382_real_primal_bound (x : Fin lpqOrder10Cert3382.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3382 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3382 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3382 lpqOrder10Cert3382_valid x h

def lpqOrder10Cert3383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9969,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 2, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 7, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 2, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 2, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3383_valid : lpqSparseCertificateCheck lpqOrder10Cert3383 = true := by
  decide +kernel

theorem lpqOrder10Cert3383_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3383 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3383_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3383.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3383 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3383 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3383 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3383 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3383 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3383 lpqOrder10Cert3383_semantic_valid) s

theorem lpqOrder10Cert3383_real_primal_bound (x : Fin lpqOrder10Cert3383.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3383 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3383 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3383 lpqOrder10Cert3383_valid x h

def lpqOrder10Cert3384 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9970,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 2, 6, 1, 6, 7, 8, 0, 1, 1, 0, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 6, 7, 8, 0, 0, 7, 0, 3, 8, 6, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(1, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3384_valid : lpqSparseCertificateCheck lpqOrder10Cert3384 = true := by
  decide +kernel

theorem lpqOrder10Cert3384_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3384 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3384_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3384.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3384 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3384 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3384 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3384 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3384 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3384 lpqOrder10Cert3384_semantic_valid) s

theorem lpqOrder10Cert3384_real_primal_bound (x : Fin lpqOrder10Cert3384.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3384 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3384 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3384 lpqOrder10Cert3384_valid x h

def lpqOrder10Cert3385 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9971,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 0, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 6, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3385_valid : lpqSparseCertificateCheck lpqOrder10Cert3385 = true := by
  decide +kernel

theorem lpqOrder10Cert3385_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3385 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3385_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3385.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3385 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3385 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3385 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3385 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3385 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3385 lpqOrder10Cert3385_semantic_valid) s

theorem lpqOrder10Cert3385_real_primal_bound (x : Fin lpqOrder10Cert3385.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3385 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3385 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3385 lpqOrder10Cert3385_valid x h

def lpqOrder10Cert3386 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9976,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 8, 9, 0, 1, 0, 1, 1, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 4, 7, 9, 9, 7, 4, 0, 0, 4, 0, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 6, 6, 7, 7, 0, 0, 7, 0, 4, 8, 8, 8, 8, 7, 0, 0, 0, 8, 1, 6, 9, 9, 8, 9, 0, 1, 4, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3386_valid : lpqSparseCertificateCheck lpqOrder10Cert3386 = true := by
  decide +kernel

theorem lpqOrder10Cert3386_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3386 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3386_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3386.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3386 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3386 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3386 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3386 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3386 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3386 lpqOrder10Cert3386_semantic_valid) s

theorem lpqOrder10Cert3386_real_primal_bound (x : Fin lpqOrder10Cert3386.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3386 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3386 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3386 lpqOrder10Cert3386_valid x h

def lpqOrder10Cert3387 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9977,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 7, 7, 0, 1, 0, 0, 0, 8, 1, 6, 8, 8, 0, 1, 0, 1, 2, 9, 6, 2, 9, 9, 0, 2, 0, 1, 2, 7, 8, 9, 3, 7, 0, 1, 3, 3, 3, 7, 8, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 9, 7, 7, 5, 1, 0, 0, 0, 8, 6, 6, 8, 8, 0, 6, 0, 1, 2, 7, 8, 9, 7, 7, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 8, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3387_valid : lpqSparseCertificateCheck lpqOrder10Cert3387 = true := by
  decide +kernel

theorem lpqOrder10Cert3387_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3387 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3387_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3387.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3387 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3387 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3387 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3387 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3387 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3387 lpqOrder10Cert3387_semantic_valid) s

theorem lpqOrder10Cert3387_real_primal_bound (x : Fin lpqOrder10Cert3387.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3387 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3387 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3387 lpqOrder10Cert3387_valid x h

def lpqOrder10Cert3388 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9978,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 0, 7, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 0, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3388_valid : lpqSparseCertificateCheck lpqOrder10Cert3388 = true := by
  decide +kernel

theorem lpqOrder10Cert3388_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3388 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3388_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3388.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3388 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3388 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3388 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3388 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3388 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3388 lpqOrder10Cert3388_semantic_valid) s

theorem lpqOrder10Cert3388_real_primal_bound (x : Fin lpqOrder10Cert3388.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3388 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3388 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3388 lpqOrder10Cert3388_valid x h

def lpqOrder10Cert3389 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9980,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 8, 9, 0, 1, 0, 1, 1, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 0, 7, 9, 9, 7, 4, 0, 0, 4, 0, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 6, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 7, 0, 0, 0, 8, 0, 9, 9, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3389_valid : lpqSparseCertificateCheck lpqOrder10Cert3389 = true := by
  decide +kernel

theorem lpqOrder10Cert3389_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3389 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3389_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3389.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3389 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3389 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3389 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3389 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3389 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3389 lpqOrder10Cert3389_semantic_valid) s

theorem lpqOrder10Cert3389_real_primal_bound (x : Fin lpqOrder10Cert3389.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3389 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3389 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3389 lpqOrder10Cert3389_valid x h

def lpqOrder10Cert3390 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9982,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 0, 0, 8, 1, 6, 8, 9, 0, 1, 0, 1, 1, 8, 6, 2, 8, 9, 0, 2, 0, 2, 1, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 9, 8, 7, 4, 0, 1, 4, 0, 4, 5, 8, 8, 7, 7, 5, 1, 0, 0, 0, 8, 6, 6, 8, 9, 0, 6, 0, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 9, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3390_valid : lpqSparseCertificateCheck lpqOrder10Cert3390 = true := by
  decide +kernel

theorem lpqOrder10Cert3390_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3390 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3390_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3390.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3390 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3390 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3390 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3390 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3390 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3390 lpqOrder10Cert3390_semantic_valid) s

theorem lpqOrder10Cert3390_real_primal_bound (x : Fin lpqOrder10Cert3390.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3390 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3390 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3390 lpqOrder10Cert3390_valid x h

def lpqOrder10Cert3391 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9983,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 8, 9, 0, 1, 0, 1, 1, 6, 6, 2, 8, 7, 0, 2, 0, 2, 1, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 9, 6, 7, 4, 0, 0, 4, 0, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 6, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 7, 0, 0, 0, 8, 1, 6, 9, 6, 9, 9, 0, 1, 3, 1, 9],
  demands := [(2, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3391_valid : lpqSparseCertificateCheck lpqOrder10Cert3391 = true := by
  decide +kernel

theorem lpqOrder10Cert3391_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3391 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3391_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3391.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3391 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3391 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3391 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3391 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3391 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3391 lpqOrder10Cert3391_semantic_valid) s

theorem lpqOrder10Cert3391_real_primal_bound (x : Fin lpqOrder10Cert3391.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3391 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3391 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3391 lpqOrder10Cert3391_valid x h

def lpqOrder10Cert3392 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9984,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 8, 9, 0, 1, 0, 1, 1, 6, 6, 2, 8, 7, 0, 2, 0, 2, 0, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 9, 6, 7, 4, 0, 0, 4, 0, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 6, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 7, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3392_valid : lpqSparseCertificateCheck lpqOrder10Cert3392 = true := by
  decide +kernel

theorem lpqOrder10Cert3392_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3392 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3392_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3392.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3392 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3392 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3392 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3392 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3392 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3392 lpqOrder10Cert3392_semantic_valid) s

theorem lpqOrder10Cert3392_real_primal_bound (x : Fin lpqOrder10Cert3392.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3392 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3392 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3392 lpqOrder10Cert3392_valid x h

def lpqOrder10Cert3393 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9987,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 2, 5, 1, 6, 7, 8, 1, 1, 1, 1, 2, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 2, 5, 5, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 8, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3393_valid : lpqSparseCertificateCheck lpqOrder10Cert3393 = true := by
  decide +kernel

theorem lpqOrder10Cert3393_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3393 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3393_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3393.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3393 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3393 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3393 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3393 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3393 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3393 lpqOrder10Cert3393_semantic_valid) s

theorem lpqOrder10Cert3393_real_primal_bound (x : Fin lpqOrder10Cert3393.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3393 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3393 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3393 lpqOrder10Cert3393_valid x h

def lpqOrder10Cert3394 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9988,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3394_valid : lpqSparseCertificateCheck lpqOrder10Cert3394 = true := by
  decide +kernel

theorem lpqOrder10Cert3394_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3394 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3394_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3394.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3394 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3394 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3394 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3394 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3394 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3394 lpqOrder10Cert3394_semantic_valid) s

theorem lpqOrder10Cert3394_real_primal_bound (x : Fin lpqOrder10Cert3394.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3394 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3394 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3394 lpqOrder10Cert3394_valid x h

def lpqOrder10Cert3395 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9989,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 7, 0, 2, 1, 2, 1, 7, 7, 8, 3, 7, 0, 1, 3, 3, 3, 7, 7, 8, 7, 4, 0, 1, 4, 0, 4, 5, 7, 8, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 8, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 9, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3395_valid : lpqSparseCertificateCheck lpqOrder10Cert3395 = true := by
  decide +kernel

theorem lpqOrder10Cert3395_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3395 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3395_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3395.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3395 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3395 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3395 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3395 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3395 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3395 lpqOrder10Cert3395_semantic_valid) s

theorem lpqOrder10Cert3395_real_primal_bound (x : Fin lpqOrder10Cert3395.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3395 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3395 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3395 lpqOrder10Cert3395_valid x h

def lpqOrder10Cert3396 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9990,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 1, 0, 1, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 7, 7, 0, 2, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 7, 5, 1, 1, 0, 1, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3396_valid : lpqSparseCertificateCheck lpqOrder10Cert3396 = true := by
  decide +kernel

theorem lpqOrder10Cert3396_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3396 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3396_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3396.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3396 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3396 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3396 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3396 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3396 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3396 lpqOrder10Cert3396_semantic_valid) s

theorem lpqOrder10Cert3396_real_primal_bound (x : Fin lpqOrder10Cert3396.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3396 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3396 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3396 lpqOrder10Cert3396_valid x h

def lpqOrder10Cert3397 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9991,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 0, 0, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 6, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 9, 6, 9, 9, 0, 0, 1, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3397_valid : lpqSparseCertificateCheck lpqOrder10Cert3397 = true := by
  decide +kernel

theorem lpqOrder10Cert3397_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3397 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3397_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3397.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3397 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3397 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3397 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3397 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3397 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3397 lpqOrder10Cert3397_semantic_valid) s

theorem lpqOrder10Cert3397_real_primal_bound (x : Fin lpqOrder10Cert3397.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3397 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3397 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3397 lpqOrder10Cert3397_valid x h

def lpqOrder10Cert3398 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9992,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 2, 5, 1, 6, 7, 8, 1, 1, 1, 1, 2, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 7, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3398_valid : lpqSparseCertificateCheck lpqOrder10Cert3398 = true := by
  decide +kernel

theorem lpqOrder10Cert3398_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3398 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3398_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3398.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3398 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3398 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3398 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3398 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3398 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3398 lpqOrder10Cert3398_semantic_valid) s

theorem lpqOrder10Cert3398_real_primal_bound (x : Fin lpqOrder10Cert3398.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3398 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3398 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3398 lpqOrder10Cert3398_valid x h

def lpqOrder10Cert3399 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9993,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 1, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3399_valid : lpqSparseCertificateCheck lpqOrder10Cert3399 = true := by
  decide +kernel

theorem lpqOrder10Cert3399_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3399 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3399_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3399.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3399 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3399 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3399 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3399 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3399 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3399 lpqOrder10Cert3399_semantic_valid) s

theorem lpqOrder10Cert3399_real_primal_bound (x : Fin lpqOrder10Cert3399.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3399 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3399 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3399 lpqOrder10Cert3399_valid x h

def lpqOrder10Cert3400 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9994,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 1, 1, 7, 7, 2, 6, 8, 0, 2, 2, 3, 3, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 8, 7, 8, 4, 0, 3, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 3, 3, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3400_valid : lpqSparseCertificateCheck lpqOrder10Cert3400 = true := by
  decide +kernel

theorem lpqOrder10Cert3400_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3400 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3400_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3400.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3400 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3400 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3400 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3400 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3400 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3400 lpqOrder10Cert3400_semantic_valid) s

theorem lpqOrder10Cert3400_real_primal_bound (x : Fin lpqOrder10Cert3400.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3400 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3400 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3400 lpqOrder10Cert3400_valid x h

def lpqOrder10Cert3401 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9995,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 2, 5, 1, 6, 7, 7, 1, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 3, 5, 5, 6, 7, 7, 5, 0, 0, 0, 2, 6, 6, 6, 7, 7, 0, 6, 0, 0, 2, 7, 7, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 8, 0, 2, 3, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3401_valid : lpqSparseCertificateCheck lpqOrder10Cert3401 = true := by
  decide +kernel

theorem lpqOrder10Cert3401_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3401 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3401_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3401.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3401 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3401 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3401 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3401 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3401 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3401 lpqOrder10Cert3401_semantic_valid) s

theorem lpqOrder10Cert3401_real_primal_bound (x : Fin lpqOrder10Cert3401.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3401 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3401 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3401 lpqOrder10Cert3401_valid x h

def lpqOrder10Cert3402 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9996,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 0, 6, 6, 2, 8, 7, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 6, 7, 4, 0, 0, 4, 0, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 7, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3402_valid : lpqSparseCertificateCheck lpqOrder10Cert3402 = true := by
  decide +kernel

theorem lpqOrder10Cert3402_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3402 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3402_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3402.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3402 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3402 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3402 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3402 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3402 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3402 lpqOrder10Cert3402_semantic_valid) s

theorem lpqOrder10Cert3402_real_primal_bound (x : Fin lpqOrder10Cert3402.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3402 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3402 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3402 lpqOrder10Cert3402_valid x h

def lpqOrder10Cert3403 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9997,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 1, 6, 6, 2, 8, 7, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 6, 7, 4, 0, 0, 4, 0, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 7, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3403_valid : lpqSparseCertificateCheck lpqOrder10Cert3403 = true := by
  decide +kernel

theorem lpqOrder10Cert3403_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3403 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3403_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3403.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3403 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3403 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3403 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3403 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3403 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3403 lpqOrder10Cert3403_semantic_valid) s

theorem lpqOrder10Cert3403_real_primal_bound (x : Fin lpqOrder10Cert3403.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3403 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3403 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3403 lpqOrder10Cert3403_valid x h

def lpqOrder10Cert3404 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10007,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 9, 0, 2, 0, 0, 0, 5, 1, 7, 7, 9, 1, 2, 1, 1, 1, 7, 7, 2, 6, 9, 0, 2, 2, 2, 2, 7, 7, 6, 3, 9, 0, 3, 3, 3, 3, 9, 9, 9, 9, 4, 0, 2, 0, 0, 4, 5, 5, 7, 7, 9, 5, 2, 0, 0, 0, 7, 7, 6, 6, 9, 0, 6, 2, 2, 2, 7, 7, 7, 7, 9, 0, 2, 7, 0, 0, 8, 8, 8, 8, 9, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3404_valid : lpqSparseCertificateCheck lpqOrder10Cert3404 = true := by
  decide +kernel

theorem lpqOrder10Cert3404_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3404 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3404_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3404.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3404 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3404 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3404 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3404 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3404 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3404 lpqOrder10Cert3404_semantic_valid) s

theorem lpqOrder10Cert3404_real_primal_bound (x : Fin lpqOrder10Cert3404.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3404 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3404 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3404 lpqOrder10Cert3404_valid x h

def lpqOrder10Cert3405 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10008,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 8, 8, 0, 1, 0, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 8, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 6, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3405_valid : lpqSparseCertificateCheck lpqOrder10Cert3405 = true := by
  decide +kernel

theorem lpqOrder10Cert3405_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3405 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3405_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3405.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3405 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3405 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3405 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3405 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3405 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3405 lpqOrder10Cert3405_semantic_valid) s

theorem lpqOrder10Cert3405_real_primal_bound (x : Fin lpqOrder10Cert3405.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3405 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3405 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3405 lpqOrder10Cert3405_valid x h

def lpqOrder10Cert3406 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10009,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 7, 7, 8, 1, 2, 1, 1, 1, 7, 7, 2, 6, 8, 0, 2, 2, 2, 2, 7, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3406_valid : lpqSparseCertificateCheck lpqOrder10Cert3406 = true := by
  decide +kernel

theorem lpqOrder10Cert3406_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3406 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3406_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3406.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3406 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3406 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3406 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3406 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3406 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3406 lpqOrder10Cert3406_semantic_valid) s

theorem lpqOrder10Cert3406_real_primal_bound (x : Fin lpqOrder10Cert3406.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3406 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3406 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3406 lpqOrder10Cert3406_valid x h

def lpqOrder10Cert3407 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10010,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 4, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 1, 1, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 6, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 0, 9, 9, 6, 9, 9, 0, 1, 1, 0, 9],
  demands := [(0, 2), (2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3407_valid : lpqSparseCertificateCheck lpqOrder10Cert3407 = true := by
  decide +kernel

theorem lpqOrder10Cert3407_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3407 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3407_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3407.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3407 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3407 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3407 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3407 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3407 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3407 lpqOrder10Cert3407_semantic_valid) s

theorem lpqOrder10Cert3407_real_primal_bound (x : Fin lpqOrder10Cert3407.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3407 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3407 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3407 lpqOrder10Cert3407_valid x h

end Erdos23
