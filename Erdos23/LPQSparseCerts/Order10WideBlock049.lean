module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5888,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 0, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 9, 7, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (18, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2352_valid : lpqSparseCertificateCheck lpqOrder10Cert2352 = true := by
  decide +kernel

theorem lpqOrder10Cert2352_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2352 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2352_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2352.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2352 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2352 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2352 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2352 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2352 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2352 lpqOrder10Cert2352_semantic_valid) s

theorem lpqOrder10Cert2352_real_primal_bound (x : Fin lpqOrder10Cert2352.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2352 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2352 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2352 lpqOrder10Cert2352_valid x h

def lpqOrder10Cert2353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5890,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 4, 4, 3, 5, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 5, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 0, 8, 1, 7, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 8, 8, 0, 1, 2, 0, 0, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 0, 8, 6, 7, 8, 8, 0, 6, 0, 1, 0, 7, 8, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 8, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2353_valid : lpqSparseCertificateCheck lpqOrder10Cert2353 = true := by
  decide +kernel

theorem lpqOrder10Cert2353_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2353 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2353_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2353.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2353 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2353 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2353 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2353 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2353 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2353 lpqOrder10Cert2353_semantic_valid) s

theorem lpqOrder10Cert2353_real_primal_bound (x : Fin lpqOrder10Cert2353.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2353 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2353 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2353 lpqOrder10Cert2353_valid x h

def lpqOrder10Cert2354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5891,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 0, 7, 8, 2, 8, 9, 0, 1, 2, 2, 0, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 8, 7, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 0, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 8, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2354_valid : lpqSparseCertificateCheck lpqOrder10Cert2354 = true := by
  decide +kernel

theorem lpqOrder10Cert2354_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2354 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2354_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2354.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2354 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2354 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2354 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2354 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2354 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2354 lpqOrder10Cert2354_semantic_valid) s

theorem lpqOrder10Cert2354_real_primal_bound (x : Fin lpqOrder10Cert2354.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2354 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2354 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2354 lpqOrder10Cert2354_valid x h

def lpqOrder10Cert2355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5893,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 0, 8, 1, 8, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 8, 8, 0, 1, 2, 2, 0, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 0, 8, 6, 8, 8, 8, 0, 6, 0, 1, 0, 7, 8, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 8, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2355_valid : lpqSparseCertificateCheck lpqOrder10Cert2355 = true := by
  decide +kernel

theorem lpqOrder10Cert2355_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2355 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2355_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2355.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2355 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2355 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2355 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2355 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2355 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2355 lpqOrder10Cert2355_semantic_valid) s

theorem lpqOrder10Cert2355_real_primal_bound (x : Fin lpqOrder10Cert2355.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2355 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2355 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2355 lpqOrder10Cert2355_valid x h

def lpqOrder10Cert2356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5902,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 7, 7, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 9, 9, 0, 1, 2, 5, 7, 5, 6, 7, 3, 8, 8, 8, 9, 3, 3, 5, 6, 7, 8, 4, 8, 8, 9, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 7, 7, 6, 7, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 7, 8, 8, 8, 8, 9, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2356_valid : lpqSparseCertificateCheck lpqOrder10Cert2356 = true := by
  decide +kernel

theorem lpqOrder10Cert2356_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2356 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2356_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2356.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2356 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2356 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2356 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2356 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2356 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2356 lpqOrder10Cert2356_semantic_valid) s

theorem lpqOrder10Cert2356_real_primal_bound (x : Fin lpqOrder10Cert2356.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2356 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2356 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2356 lpqOrder10Cert2356_valid x h

def lpqOrder10Cert2357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5905,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 7, 7, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 8, 8, 0, 1, 2, 7, 7, 5, 6, 7, 3, 8, 8, 8, 8, 3, 3, 5, 6, 7, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 7, 7, 6, 7, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 8, 8, 0, 1, 7, 7, 7, 5, 6, 7, 8, 8, 8, 8, 8, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2357_valid : lpqSparseCertificateCheck lpqOrder10Cert2357 = true := by
  decide +kernel

theorem lpqOrder10Cert2357_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2357 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2357_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2357.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2357 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2357 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2357 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2357 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2357 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2357 lpqOrder10Cert2357_semantic_valid) s

theorem lpqOrder10Cert2357_real_primal_bound (x : Fin lpqOrder10Cert2357.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2357 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2357 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2357 lpqOrder10Cert2357_valid x h

def lpqOrder10Cert2358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5907,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 4, 2, 4, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 0, 7, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 0, 9, 7, 9, 8, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 0, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 9, 8, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (3, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2358_valid : lpqSparseCertificateCheck lpqOrder10Cert2358 = true := by
  decide +kernel

theorem lpqOrder10Cert2358_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2358 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2358_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2358.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2358 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2358 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2358 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2358 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2358 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2358 lpqOrder10Cert2358_semantic_valid) s

theorem lpqOrder10Cert2358_real_primal_bound (x : Fin lpqOrder10Cert2358.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2358 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2358 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2358 lpqOrder10Cert2358_valid x h

def lpqOrder10Cert2359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5908,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 9, 8, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 0, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 8, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2359_valid : lpqSparseCertificateCheck lpqOrder10Cert2359 = true := by
  decide +kernel

theorem lpqOrder10Cert2359_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2359 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2359_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2359.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2359 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2359 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2359 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2359 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2359 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2359 lpqOrder10Cert2359_semantic_valid) s

theorem lpqOrder10Cert2359_real_primal_bound (x : Fin lpqOrder10Cert2359.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2359 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2359 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2359 lpqOrder10Cert2359_valid x h

def lpqOrder10Cert2360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5909,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 5, 5, 4, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 0, 0, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 7, 8, 3, 8, 0, 1, 0, 3, 3, 8, 7, 8, 8, 4, 0, 1, 0, 4, 0, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 0, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 8, 0, 1, 0, 0, 9],
  demands := [(1, 3), (1, 4), (5, 6), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2360_valid : lpqSparseCertificateCheck lpqOrder10Cert2360 = true := by
  decide +kernel

theorem lpqOrder10Cert2360_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2360 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2360_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2360.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2360 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2360 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2360 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2360 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2360 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2360 lpqOrder10Cert2360_semantic_valid) s

theorem lpqOrder10Cert2360_real_primal_bound (x : Fin lpqOrder10Cert2360.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2360 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2360 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2360 lpqOrder10Cert2360_valid x h

def lpqOrder10Cert2361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5910,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 7, 9, 8, 0, 1, 1, 0, 1, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 1, 0, 3, 3, 8, 7, 8, 8, 4, 0, 1, 0, 4, 2, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 7, 9, 8, 0, 6, 1, 0, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 1, 0, 8, 2, 7, 9, 9, 9, 8, 0, 1, 1, 2, 9],
  demands := [(1, 4), (5, 6), (5, 9), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2361_valid : lpqSparseCertificateCheck lpqOrder10Cert2361 = true := by
  decide +kernel

theorem lpqOrder10Cert2361_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2361 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2361_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2361.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2361 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2361 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2361 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2361 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2361 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2361 lpqOrder10Cert2361_semantic_valid) s

theorem lpqOrder10Cert2361_real_primal_bound (x : Fin lpqOrder10Cert2361.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2361 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2361 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2361 lpqOrder10Cert2361_valid x h

def lpqOrder10Cert2362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5911,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 0, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 8, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2362_valid : lpqSparseCertificateCheck lpqOrder10Cert2362 = true := by
  decide +kernel

theorem lpqOrder10Cert2362_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2362 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2362_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2362.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2362 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2362 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2362 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2362 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2362 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2362 lpqOrder10Cert2362_semantic_valid) s

theorem lpqOrder10Cert2362_real_primal_bound (x : Fin lpqOrder10Cert2362.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2362 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2362 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2362 lpqOrder10Cert2362_valid x h

def lpqOrder10Cert2363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5927,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 3, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 5, 7, 1, 7, 8, 9, 8, 1, 1, 6, 7, 7, 7, 2, 9, 9, 0, 1, 2, 5, 7, 5, 6, 7, 3, 9, 8, 8, 9, 3, 3, 5, 7, 7, 9, 4, 9, 8, 9, 3, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 5, 7, 6, 7, 8, 9, 8, 6, 1, 6, 7, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 7, 8, 9, 8, 8, 9, 8, 3, 5, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(2, 8), (4, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2363_valid : lpqSparseCertificateCheck lpqOrder10Cert2363 = true := by
  decide +kernel

theorem lpqOrder10Cert2363_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2363 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2363_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2363.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2363 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2363 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2363 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2363 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2363 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2363 lpqOrder10Cert2363_semantic_valid) s

theorem lpqOrder10Cert2363_real_primal_bound (x : Fin lpqOrder10Cert2363.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2363 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2363 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2363 lpqOrder10Cert2363_valid x h

def lpqOrder10Cert2364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5930,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 1, 3, 1, 2, 1, 2, 0, 2, 3, 4, 3, 1, 1, 2, 3, 2, 2, 0, 3, 2, 3, 3, 1, 2, 1, 3, 3, 3, 0, 5, 2, 2, 2, 1, 4, 2, 4, 2, 5, 0, 3, 5, 3, 4, 1, 1, 3, 3, 2, 3, 0, 2, 2, 1, 2, 3, 1, 3, 2, 5, 2, 0, 2, 1, 4, 1, 1, 1, 2, 3, 2, 2, 0, 1, 2, 2, 2, 2, 1, 4, 1, 1, 1, 0, 3, 1, 3, 1, 4, 1, 2, 4, 2, 3, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 0, 7, 1, 7, 8, 9, 8, 1, 1, 6, 0, 7, 7, 2, 8, 9, 0, 1, 2, 7, 2, 5, 6, 7, 3, 9, 8, 8, 8, 3, 0, 9, 7, 9, 8, 4, 0, 8, 0, 5, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 0, 7, 6, 7, 8, 9, 8, 6, 1, 6, 0, 7, 7, 7, 8, 9, 0, 1, 7, 7, 0, 5, 6, 7, 8, 9, 8, 8, 8, 8, 0, 9, 7, 9, 8, 9, 0, 8, 0, 5, 9],
  demands := [(1, 4), (3, 9), (4, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2364_valid : lpqSparseCertificateCheck lpqOrder10Cert2364 = true := by
  decide +kernel

theorem lpqOrder10Cert2364_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2364 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2364_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2364.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2364 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2364 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2364 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2364 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2364 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2364 lpqOrder10Cert2364_semantic_valid) s

theorem lpqOrder10Cert2364_real_primal_bound (x : Fin lpqOrder10Cert2364.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2364 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2364 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2364 lpqOrder10Cert2364_valid x h

def lpqOrder10Cert2365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5932,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 0, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 8, 9, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 0, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2365_valid : lpqSparseCertificateCheck lpqOrder10Cert2365 = true := by
  decide +kernel

theorem lpqOrder10Cert2365_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2365 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2365_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2365.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2365 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2365 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2365 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2365 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2365 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2365 lpqOrder10Cert2365_semantic_valid) s

theorem lpqOrder10Cert2365_real_primal_bound (x : Fin lpqOrder10Cert2365.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2365 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2365 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2365 lpqOrder10Cert2365_valid x h

def lpqOrder10Cert2366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5933,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 0, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 9, 7, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2366_valid : lpqSparseCertificateCheck lpqOrder10Cert2366 = true := by
  decide +kernel

theorem lpqOrder10Cert2366_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2366 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2366_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2366.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2366 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2366 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2366 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2366 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2366 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2366 lpqOrder10Cert2366_semantic_valid) s

theorem lpqOrder10Cert2366_real_primal_bound (x : Fin lpqOrder10Cert2366.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2366 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2366 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2366 lpqOrder10Cert2366_valid x h

def lpqOrder10Cert2367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5935,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 5, 7, 1, 7, 8, 9, 8, 1, 1, 6, 7, 7, 7, 2, 8, 9, 0, 1, 2, 7, 7, 5, 6, 7, 3, 9, 8, 8, 8, 3, 3, 5, 7, 7, 9, 4, 9, 8, 9, 3, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 5, 7, 6, 7, 8, 9, 8, 6, 1, 6, 7, 7, 7, 7, 8, 9, 0, 1, 7, 7, 7, 5, 6, 7, 8, 9, 8, 8, 8, 8, 3, 5, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(4, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2367_valid : lpqSparseCertificateCheck lpqOrder10Cert2367 = true := by
  decide +kernel

theorem lpqOrder10Cert2367_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2367 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2367_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2367.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2367 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2367 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2367 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2367 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2367 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2367 lpqOrder10Cert2367_semantic_valid) s

theorem lpqOrder10Cert2367_real_primal_bound (x : Fin lpqOrder10Cert2367.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2367 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2367 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2367 lpqOrder10Cert2367_valid x h

def lpqOrder10Cert2368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5937,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 5, 1, 3, 1, 2, 2, 2, 4, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 7, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 0, 3, 8, 8, 8, 7, 4, 0, 1, 0, 4, 0, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 7, 8, 0, 6, 0, 1, 0, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 8, 9, 9, 8, 0, 1, 0, 0, 9],
  demands := [(1, 3), (3, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2368_valid : lpqSparseCertificateCheck lpqOrder10Cert2368 = true := by
  decide +kernel

theorem lpqOrder10Cert2368_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2368 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2368_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2368.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2368 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2368 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2368 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2368 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2368 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2368 lpqOrder10Cert2368_semantic_valid) s

theorem lpqOrder10Cert2368_real_primal_bound (x : Fin lpqOrder10Cert2368.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2368 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2368 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2368 lpqOrder10Cert2368_valid x h

def lpqOrder10Cert2369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5939,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 3, 1, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 5, 3, 3, 5, 0, 6, 2, 4, 2, 5, 1, 3, 3, 3, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 2, 0, 7, 1, 8, 8, 8, 0, 1, 2, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 2, 4, 2, 5, 8, 7, 7, 8, 5, 1, 0, 2, 0, 7, 6, 8, 8, 8, 0, 6, 2, 1, 2, 7, 8, 7, 7, 8, 0, 1, 7, 2, 0, 7, 8, 8, 8, 8, 0, 1, 2, 8, 2, 9, 8, 9, 9, 8, 0, 1, 0, 2, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2369_valid : lpqSparseCertificateCheck lpqOrder10Cert2369 = true := by
  decide +kernel

theorem lpqOrder10Cert2369_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2369 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2369_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2369.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2369 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2369 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2369 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2369 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2369 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2369 lpqOrder10Cert2369_semantic_valid) s

theorem lpqOrder10Cert2369_real_primal_bound (x : Fin lpqOrder10Cert2369.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2369 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2369 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2369 lpqOrder10Cert2369_valid x h

def lpqOrder10Cert2370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5940,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 0, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 8, 8, 0, 6, 0, 1, 0, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 8, 9, 9, 8, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2370_valid : lpqSparseCertificateCheck lpqOrder10Cert2370 = true := by
  decide +kernel

theorem lpqOrder10Cert2370_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2370 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2370_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2370.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2370 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2370 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2370 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2370 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2370 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2370 lpqOrder10Cert2370_semantic_valid) s

theorem lpqOrder10Cert2370_real_primal_bound (x : Fin lpqOrder10Cert2370.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2370 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2370 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2370 lpqOrder10Cert2370_valid x h

def lpqOrder10Cert2371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5945,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (8, 9)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 1, 4, 1, 2, 1, 3, 0, 3, 3, 2, 2, 1, 4, 1, 2, 2, 3, 0, 2, 3, 3, 4, 1, 2, 1, 2, 3, 2, 0, 3, 3, 4, 1, 2, 1, 3, 2, 3, 3, 0, 2, 3, 4, 1, 2, 1, 2, 3, 3, 2, 0, 3, 2, 1, 2, 4, 1, 4, 4, 3, 3, 0, 5, 2, 3, 1, 4, 1, 1, 4, 2, 5, 0, 3, 2, 2, 1, 2, 2, 1, 1, 2, 3, 0, 1, 1, 2, 1, 1, 2, 2, 3, 2, 1, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 5, 0, 5, 1, 9, 9, 8, 8, 1, 0, 1, 8, 7, 8, 2, 7, 8, 0, 1, 2, 9, 2, 7, 8, 7, 3, 8, 0, 1, 3, 9, 3, 5, 8, 9, 9, 4, 8, 1, 0, 4, 8, 5, 8, 7, 7, 8, 5, 1, 0, 5, 0, 5, 6, 9, 9, 8, 8, 6, 0, 1, 8, 7, 8, 7, 7, 8, 0, 1, 7, 5, 0, 5, 8, 9, 9, 8, 8, 1, 0, 8, 8, 9, 8, 9, 9, 8, 0, 1, 0, 9, 9],
  demands := [(0, 6), (1, 7), (2, 6), (3, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2371_valid : lpqSparseCertificateCheck lpqOrder10Cert2371 = true := by
  decide +kernel

theorem lpqOrder10Cert2371_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2371 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2371_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2371.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2371 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2371 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2371 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2371 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2371 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2371 lpqOrder10Cert2371_semantic_valid) s

theorem lpqOrder10Cert2371_real_primal_bound (x : Fin lpqOrder10Cert2371.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2371 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2371 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2371 lpqOrder10Cert2371_valid x h

def lpqOrder10Cert2372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5946,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 4, 4, 3, 5, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 5, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 0, 8, 1, 7, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 8, 8, 0, 1, 2, 0, 0, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 0, 8, 6, 7, 8, 8, 0, 6, 0, 1, 1, 7, 8, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2372_valid : lpqSparseCertificateCheck lpqOrder10Cert2372 = true := by
  decide +kernel

theorem lpqOrder10Cert2372_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2372 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2372_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2372.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2372 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2372 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2372 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2372 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2372 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2372 lpqOrder10Cert2372_semantic_valid) s

theorem lpqOrder10Cert2372_real_primal_bound (x : Fin lpqOrder10Cert2372.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2372 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2372 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2372 lpqOrder10Cert2372_valid x h

def lpqOrder10Cert2373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5949,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (7, 8), (8, 9)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 1, 4, 1, 2, 1, 3, 0, 3, 3, 2, 2, 1, 2, 1, 2, 2, 3, 0, 2, 3, 3, 4, 1, 2, 1, 2, 3, 2, 0, 3, 3, 4, 1, 2, 1, 3, 2, 3, 3, 0, 2, 3, 2, 1, 2, 1, 2, 3, 3, 2, 0, 3, 2, 1, 2, 4, 1, 4, 4, 3, 3, 0, 3, 2, 3, 1, 2, 1, 1, 2, 2, 3, 0, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 0, 1, 1, 2, 1, 1, 2, 2, 3, 2, 1, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 5, 0, 5, 1, 7, 7, 8, 8, 1, 8, 1, 8, 7, 8, 2, 7, 8, 0, 1, 2, 7, 2, 7, 8, 7, 3, 8, 0, 1, 3, 7, 3, 5, 8, 7, 7, 4, 8, 1, 8, 4, 8, 5, 8, 7, 7, 8, 5, 1, 0, 5, 0, 5, 6, 7, 7, 8, 8, 6, 8, 1, 8, 7, 8, 7, 7, 8, 0, 1, 7, 7, 0, 5, 8, 7, 7, 8, 8, 1, 8, 8, 8, 9, 8, 9, 9, 8, 0, 1, 0, 9, 9],
  demands := [(0, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2373_valid : lpqSparseCertificateCheck lpqOrder10Cert2373 = true := by
  decide +kernel

theorem lpqOrder10Cert2373_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2373 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2373_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2373.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2373 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2373 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2373 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2373 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2373 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2373 lpqOrder10Cert2373_semantic_valid) s

theorem lpqOrder10Cert2373_real_primal_bound (x : Fin lpqOrder10Cert2373.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2373 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2373 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2373 lpqOrder10Cert2373_valid x h

def lpqOrder10Cert2374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5952,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 0, 9, 9, 9, 7, 4, 0, 1, 0, 1, 4, 5, 9, 7, 7, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 9, 7, 7, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 9, 7, 9, 0, 1, 0, 1, 9],
  demands := [(3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2374_valid : lpqSparseCertificateCheck lpqOrder10Cert2374 = true := by
  decide +kernel

theorem lpqOrder10Cert2374_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2374 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2374_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2374.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2374 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2374 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2374 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2374 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2374 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2374 lpqOrder10Cert2374_semantic_valid) s

theorem lpqOrder10Cert2374_real_primal_bound (x : Fin lpqOrder10Cert2374.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2374 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2374 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2374 lpqOrder10Cert2374_valid x h

def lpqOrder10Cert2375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5953,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 3, 5, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 2, 0, 7, 1, 8, 8, 9, 0, 1, 2, 1, 2, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 8, 9, 9, 4, 0, 1, 0, 2, 4, 5, 8, 7, 7, 9, 5, 1, 0, 2, 0, 7, 6, 8, 8, 9, 0, 6, 2, 1, 2, 7, 8, 7, 7, 9, 0, 1, 7, 2, 0, 7, 8, 8, 8, 9, 0, 1, 2, 8, 2, 9, 8, 9, 9, 9, 0, 1, 0, 2, 9],
  demands := [(0, 1), (1, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (161, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2375_valid : lpqSparseCertificateCheck lpqOrder10Cert2375 = true := by
  decide +kernel

theorem lpqOrder10Cert2375_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2375 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2375_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2375.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2375 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2375 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2375 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2375 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2375 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2375 lpqOrder10Cert2375_semantic_valid) s

theorem lpqOrder10Cert2375_real_primal_bound (x : Fin lpqOrder10Cert2375.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2375 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2375 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2375 lpqOrder10Cert2375_valid x h

def lpqOrder10Cert2376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5954,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 1, 4, 5, 9, 7, 7, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 9, 7, 7, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2376_valid : lpqSparseCertificateCheck lpqOrder10Cert2376 = true := by
  decide +kernel

theorem lpqOrder10Cert2376_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2376 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2376_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2376.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2376 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2376 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2376 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2376 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2376 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2376 lpqOrder10Cert2376_semantic_valid) s

theorem lpqOrder10Cert2376_real_primal_bound (x : Fin lpqOrder10Cert2376.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2376 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2376 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2376 lpqOrder10Cert2376_valid x h

def lpqOrder10Cert2377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5960,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 3, 1, 3, 3, 2, 2, 0, 4, 2, 1, 1, 3, 1, 1, 4, 2, 4, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 7, 9, 0, 9, 0, 2, 5, 5, 1, 8, 8, 9, 9, 1, 2, 1, 6, 7, 8, 2, 7, 9, 0, 1, 2, 2, 5, 7, 8, 7, 3, 9, 0, 1, 3, 3, 5, 5, 6, 7, 7, 4, 9, 9, 0, 1, 4, 5, 6, 7, 7, 9, 5, 9, 0, 2, 5, 5, 6, 8, 8, 9, 9, 6, 2, 1, 6, 7, 8, 7, 7, 9, 0, 9, 7, 2, 5, 7, 8, 8, 8, 9, 9, 1, 2, 8, 6, 5, 6, 7, 7, 9, 9, 9, 0, 1, 9],
  demands := [(0, 1), (2, 9), (3, 9), (4, 7), (4, 8), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2377_valid : lpqSparseCertificateCheck lpqOrder10Cert2377 = true := by
  decide +kernel

theorem lpqOrder10Cert2377_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2377 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2377_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2377.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2377 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2377 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2377 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2377 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2377 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2377 lpqOrder10Cert2377_semantic_valid) s

theorem lpqOrder10Cert2377_real_primal_bound (x : Fin lpqOrder10Cert2377.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2377 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2377 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2377 lpqOrder10Cert2377_valid x h

def lpqOrder10Cert2378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5963,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 5, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 0, 8, 1, 7, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 0, 8, 6, 7, 8, 8, 0, 6, 0, 1, 0, 7, 8, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 2), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2378_valid : lpqSparseCertificateCheck lpqOrder10Cert2378 = true := by
  decide +kernel

theorem lpqOrder10Cert2378_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2378 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2378_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2378.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2378 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2378 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2378 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2378 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2378 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2378 lpqOrder10Cert2378_semantic_valid) s

theorem lpqOrder10Cert2378_real_primal_bound (x : Fin lpqOrder10Cert2378.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2378 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2378 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2378 lpqOrder10Cert2378_valid x h

def lpqOrder10Cert2379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5965,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 7, 9, 0, 9, 0, 9, 5, 5, 1, 8, 8, 9, 9, 1, 9, 1, 6, 7, 8, 2, 7, 9, 0, 9, 2, 2, 7, 7, 8, 7, 3, 9, 0, 9, 3, 3, 7, 5, 6, 7, 7, 4, 9, 9, 9, 9, 4, 5, 6, 7, 7, 9, 5, 9, 0, 9, 5, 5, 6, 8, 8, 9, 9, 6, 9, 1, 6, 7, 8, 7, 7, 9, 0, 9, 7, 2, 7, 7, 8, 8, 8, 9, 9, 1, 2, 8, 8, 5, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2379_valid : lpqSparseCertificateCheck lpqOrder10Cert2379 = true := by
  decide +kernel

theorem lpqOrder10Cert2379_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2379 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2379_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2379.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2379 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2379 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2379 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2379 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2379 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2379 lpqOrder10Cert2379_semantic_valid) s

theorem lpqOrder10Cert2379_real_primal_bound (x : Fin lpqOrder10Cert2379.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2379 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2379 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2379 lpqOrder10Cert2379_valid x h

def lpqOrder10Cert2380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5966,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 0, 2, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 3, 8, 9, 9, 9, 4, 0, 1, 2, 1, 4, 5, 8, 7, 7, 9, 5, 1, 0, 0, 2, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 7, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2380_valid : lpqSparseCertificateCheck lpqOrder10Cert2380 = true := by
  decide +kernel

theorem lpqOrder10Cert2380_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2380 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2380_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2380.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2380 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2380 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2380 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2380 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2380 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2380 lpqOrder10Cert2380_semantic_valid) s

theorem lpqOrder10Cert2380_real_primal_bound (x : Fin lpqOrder10Cert2380.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2380 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2380 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2380 lpqOrder10Cert2380_valid x h

def lpqOrder10Cert2381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5967,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 7, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2381_valid : lpqSparseCertificateCheck lpqOrder10Cert2381 = true := by
  decide +kernel

theorem lpqOrder10Cert2381_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2381 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2381_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2381.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2381 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2381 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2381 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2381 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2381 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2381 lpqOrder10Cert2381_semantic_valid) s

theorem lpqOrder10Cert2381_real_primal_bound (x : Fin lpqOrder10Cert2381.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2381 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2381 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2381 lpqOrder10Cert2381_valid x h

def lpqOrder10Cert2382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5977,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 9, 9, 0, 1, 2, 5, 7, 5, 6, 7, 3, 8, 8, 8, 9, 3, 3, 5, 6, 7, 8, 4, 8, 8, 9, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 7, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 7, 8, 8, 8, 8, 9, 8, 3, 5, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2382_valid : lpqSparseCertificateCheck lpqOrder10Cert2382 = true := by
  decide +kernel

theorem lpqOrder10Cert2382_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2382 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2382_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2382.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2382 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2382 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2382 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2382 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2382 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2382 lpqOrder10Cert2382_semantic_valid) s

theorem lpqOrder10Cert2382_real_primal_bound (x : Fin lpqOrder10Cert2382.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2382 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2382 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2382 lpqOrder10Cert2382_valid x h

def lpqOrder10Cert2383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5978,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 4, 3, 3, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 8, 8, 0, 1, 2, 0, 0, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2383_valid : lpqSparseCertificateCheck lpqOrder10Cert2383 = true := by
  decide +kernel

theorem lpqOrder10Cert2383_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2383 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2383_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2383.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2383 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2383 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2383 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2383 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2383 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2383 lpqOrder10Cert2383_semantic_valid) s

theorem lpqOrder10Cert2383_real_primal_bound (x : Fin lpqOrder10Cert2383.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2383 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2383 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2383 lpqOrder10Cert2383_valid x h

def lpqOrder10Cert2384 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5979,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 0, 7, 7, 2, 8, 9, 0, 1, 2, 2, 0, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 7, 7, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 0, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2384_valid : lpqSparseCertificateCheck lpqOrder10Cert2384 = true := by
  decide +kernel

theorem lpqOrder10Cert2384_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2384 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2384_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2384.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2384 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2384 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2384 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2384 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2384 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2384 lpqOrder10Cert2384_semantic_valid) s

theorem lpqOrder10Cert2384_real_primal_bound (x : Fin lpqOrder10Cert2384.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2384 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2384 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2384 lpqOrder10Cert2384_valid x h

def lpqOrder10Cert2385 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5980,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 5, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 5, 5, 4, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 0, 0, 7, 7, 2, 8, 8, 0, 1, 2, 2, 0, 8, 7, 8, 3, 8, 0, 1, 0, 3, 3, 8, 7, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 0, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 3), (1, 4), (5, 6), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2385_valid : lpqSparseCertificateCheck lpqOrder10Cert2385 = true := by
  decide +kernel

theorem lpqOrder10Cert2385_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2385 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2385_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2385.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2385 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2385 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2385 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2385 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2385 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2385 lpqOrder10Cert2385_semantic_valid) s

theorem lpqOrder10Cert2385_real_primal_bound (x : Fin lpqOrder10Cert2385.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2385 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2385 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2385 lpqOrder10Cert2385_valid x h

def lpqOrder10Cert2386 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5981,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 7, 9, 9, 0, 1, 1, 0, 1, 7, 7, 2, 8, 8, 0, 1, 2, 2, 1, 8, 9, 8, 3, 8, 0, 1, 0, 3, 3, 8, 9, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 7, 9, 9, 0, 6, 1, 0, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 1, 0, 8, 3, 7, 9, 7, 9, 9, 0, 1, 1, 3, 9],
  demands := [(5, 6), (5, 9), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2386_valid : lpqSparseCertificateCheck lpqOrder10Cert2386 = true := by
  decide +kernel

theorem lpqOrder10Cert2386_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2386 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2386_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2386.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2386 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2386 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2386 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2386 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2386 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2386 lpqOrder10Cert2386_semantic_valid) s

theorem lpqOrder10Cert2386_real_primal_bound (x : Fin lpqOrder10Cert2386.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2386 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2386 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2386 lpqOrder10Cert2386_valid x h

def lpqOrder10Cert2387 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5982,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 8, 8, 0, 1, 2, 2, 0, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2387_valid : lpqSparseCertificateCheck lpqOrder10Cert2387 = true := by
  decide +kernel

theorem lpqOrder10Cert2387_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2387 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2387_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2387.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2387 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2387 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2387 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2387 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2387 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2387 lpqOrder10Cert2387_semantic_valid) s

theorem lpqOrder10Cert2387_real_primal_bound (x : Fin lpqOrder10Cert2387.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2387 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2387 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2387 lpqOrder10Cert2387_valid x h

def lpqOrder10Cert2388 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6000,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 7, 8, 4, 9, 0, 0, 0, 4, 9, 9, 7, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 6, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 8, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2388_valid : lpqSparseCertificateCheck lpqOrder10Cert2388 = true := by
  decide +kernel

theorem lpqOrder10Cert2388_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2388 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2388_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2388.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2388 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2388 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2388 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2388 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2388 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2388 lpqOrder10Cert2388_semantic_valid) s

theorem lpqOrder10Cert2388_real_primal_bound (x : Fin lpqOrder10Cert2388.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2388 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2388 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2388 lpqOrder10Cert2388_valid x h

def lpqOrder10Cert2389 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6001,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 0, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 0, 9, 8, 9, 7, 4, 0, 1, 0, 0, 4, 5, 8, 7, 7, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 0, 7, 8, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 8, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (3, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2389_valid : lpqSparseCertificateCheck lpqOrder10Cert2389 = true := by
  decide +kernel

theorem lpqOrder10Cert2389_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2389 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2389_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2389.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2389 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2389 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2389 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2389 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2389 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2389 lpqOrder10Cert2389_semantic_valid) s

theorem lpqOrder10Cert2389_real_primal_bound (x : Fin lpqOrder10Cert2389.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2389 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2389 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2389 lpqOrder10Cert2389_valid x h

def lpqOrder10Cert2390 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6002,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 7, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 8, 0, 1, 2, 2, 0, 7, 8, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 7, 8, 0, 6, 0, 1, 0, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 8, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 3), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2390_valid : lpqSparseCertificateCheck lpqOrder10Cert2390 = true := by
  decide +kernel

theorem lpqOrder10Cert2390_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2390 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2390_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2390.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2390 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2390 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2390 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2390 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2390 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2390 lpqOrder10Cert2390_semantic_valid) s

theorem lpqOrder10Cert2390_real_primal_bound (x : Fin lpqOrder10Cert2390.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2390 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2390 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2390 lpqOrder10Cert2390_valid x h

def lpqOrder10Cert2391 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6004,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 3, 3, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 2, 0, 7, 1, 8, 8, 8, 0, 1, 2, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 0, 9, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 7, 7, 9, 5, 1, 0, 2, 0, 7, 6, 8, 8, 8, 0, 6, 2, 1, 2, 7, 8, 7, 7, 9, 0, 1, 7, 2, 0, 7, 8, 8, 8, 8, 0, 1, 2, 8, 2, 9, 8, 9, 7, 9, 0, 1, 0, 2, 9],
  demands := [(0, 1), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2391_valid : lpqSparseCertificateCheck lpqOrder10Cert2391 = true := by
  decide +kernel

theorem lpqOrder10Cert2391_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2391 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2391_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2391.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2391 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2391 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2391 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2391 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2391 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2391 lpqOrder10Cert2391_semantic_valid) s

theorem lpqOrder10Cert2391_real_primal_bound (x : Fin lpqOrder10Cert2391.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2391 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2391 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2391 lpqOrder10Cert2391_valid x h

def lpqOrder10Cert2392 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6005,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 3, 0, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 8, 8, 0, 6, 0, 1, 0, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 8, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2392_valid : lpqSparseCertificateCheck lpqOrder10Cert2392 = true := by
  decide +kernel

theorem lpqOrder10Cert2392_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2392 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2392_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2392.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2392 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2392 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2392 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2392 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2392 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2392 lpqOrder10Cert2392_semantic_valid) s

theorem lpqOrder10Cert2392_real_primal_bound (x : Fin lpqOrder10Cert2392.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2392 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2392 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2392 lpqOrder10Cert2392_valid x h

def lpqOrder10Cert2393 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6011,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 9, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2393_valid : lpqSparseCertificateCheck lpqOrder10Cert2393 = true := by
  decide +kernel

theorem lpqOrder10Cert2393_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2393 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2393_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2393.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2393 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2393 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2393 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2393 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2393 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2393 lpqOrder10Cert2393_semantic_valid) s

theorem lpqOrder10Cert2393_real_primal_bound (x : Fin lpqOrder10Cert2393.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2393 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2393 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2393 lpqOrder10Cert2393_valid x h

def lpqOrder10Cert2394 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6012,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 3, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 5, 1, 3, 3, 4, 2, 2, 4, 0, 5, 3, 3, 1, 3, 1, 3, 3, 3, 5, 0, 4, 2, 4, 2, 3, 1, 3, 5, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 8, 0, 1, 0, 2, 0, 9, 1, 8, 7, 8, 0, 1, 2, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 9, 7, 3, 8, 0, 1, 3, 2, 0, 9, 8, 8, 7, 4, 0, 1, 2, 4, 1, 5, 9, 7, 7, 8, 5, 1, 0, 2, 0, 9, 6, 8, 7, 8, 0, 6, 2, 1, 1, 7, 9, 7, 7, 8, 0, 1, 7, 2, 0, 9, 8, 8, 7, 8, 0, 1, 2, 8, 1, 9, 9, 9, 7, 8, 0, 1, 0, 1, 9],
  demands := [(0, 4), (1, 3), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2394_valid : lpqSparseCertificateCheck lpqOrder10Cert2394 = true := by
  decide +kernel

theorem lpqOrder10Cert2394_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2394 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2394_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2394.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2394 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2394 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2394 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2394 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2394 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2394 lpqOrder10Cert2394_semantic_valid) s

theorem lpqOrder10Cert2394_real_primal_bound (x : Fin lpqOrder10Cert2394.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2394 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2394 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2394 lpqOrder10Cert2394_valid x h

def lpqOrder10Cert2395 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6013,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 0, 2, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 2, 8, 9, 9, 8, 4, 0, 1, 2, 1, 4, 5, 8, 7, 7, 9, 5, 1, 0, 0, 2, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 7, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 8, 9, 9, 8, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (3, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2395_valid : lpqSparseCertificateCheck lpqOrder10Cert2395 = true := by
  decide +kernel

theorem lpqOrder10Cert2395_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2395 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2395_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2395.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2395 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2395 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2395 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2395 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2395 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2395 lpqOrder10Cert2395_semantic_valid) s

theorem lpqOrder10Cert2395_real_primal_bound (x : Fin lpqOrder10Cert2395.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2395 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2395 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2395 lpqOrder10Cert2395_valid x h

def lpqOrder10Cert2396 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6014,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 0, 1, 0, 2, 0, 9, 1, 8, 9, 8, 0, 1, 2, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 0, 7, 9, 7, 3, 9, 0, 1, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 9, 7, 7, 9, 5, 1, 0, 2, 0, 9, 6, 8, 9, 8, 0, 6, 2, 1, 1, 7, 9, 7, 7, 9, 0, 1, 7, 2, 0, 9, 8, 8, 9, 8, 0, 1, 2, 8, 1, 9, 9, 7, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2396_valid : lpqSparseCertificateCheck lpqOrder10Cert2396 = true := by
  decide +kernel

theorem lpqOrder10Cert2396_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2396 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2396_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2396.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2396 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2396 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2396 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2396 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2396 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2396 lpqOrder10Cert2396_semantic_valid) s

theorem lpqOrder10Cert2396_real_primal_bound (x : Fin lpqOrder10Cert2396.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2396 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2396 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2396 lpqOrder10Cert2396_valid x h

def lpqOrder10Cert2397 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6015,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 4, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 5, 3, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 2, 0, 7, 1, 8, 7, 8, 0, 1, 2, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 7, 7, 9, 5, 1, 0, 2, 0, 7, 6, 8, 7, 8, 0, 6, 2, 1, 2, 7, 8, 7, 7, 9, 0, 1, 7, 2, 0, 7, 8, 8, 7, 8, 0, 1, 2, 8, 2, 9, 8, 9, 9, 9, 0, 1, 0, 2, 9],
  demands := [(0, 1), (1, 3), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2397_valid : lpqSparseCertificateCheck lpqOrder10Cert2397 = true := by
  decide +kernel

theorem lpqOrder10Cert2397_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2397 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2397_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2397.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2397 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2397 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2397 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2397 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2397 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2397 lpqOrder10Cert2397_semantic_valid) s

theorem lpqOrder10Cert2397_real_primal_bound (x : Fin lpqOrder10Cert2397.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2397 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2397 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2397 lpqOrder10Cert2397_valid x h

def lpqOrder10Cert2398 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6016,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 0, 1, 0, 2, 0, 9, 1, 8, 9, 8, 0, 1, 2, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 9, 7, 3, 9, 0, 1, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 9, 7, 7, 9, 5, 1, 0, 2, 0, 9, 6, 8, 9, 8, 0, 6, 2, 1, 1, 7, 9, 7, 7, 9, 0, 1, 7, 2, 0, 9, 8, 8, 9, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2398_valid : lpqSparseCertificateCheck lpqOrder10Cert2398 = true := by
  decide +kernel

theorem lpqOrder10Cert2398_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2398 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2398_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2398.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2398 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2398 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2398 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2398 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2398 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2398 lpqOrder10Cert2398_semantic_valid) s

theorem lpqOrder10Cert2398_real_primal_bound (x : Fin lpqOrder10Cert2398.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2398 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2398 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2398 lpqOrder10Cert2398_valid x h

def lpqOrder10Cert2399 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6028,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2399_valid : lpqSparseCertificateCheck lpqOrder10Cert2399 = true := by
  decide +kernel

theorem lpqOrder10Cert2399_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2399 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2399_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2399.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2399 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2399 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2399 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2399 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2399 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2399 lpqOrder10Cert2399_semantic_valid) s

theorem lpqOrder10Cert2399_real_primal_bound (x : Fin lpqOrder10Cert2399.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2399 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2399 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2399 lpqOrder10Cert2399_valid x h

end Erdos23
