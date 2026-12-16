module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3494,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 6, 6, 6, 1, 8, 9, 8, 8, 1, 2, 6, 6, 6, 6, 2, 7, 8, 8, 8, 2, 2, 2, 6, 6, 7, 3, 9, 9, 9, 3, 2, 3, 6, 6, 8, 9, 4, 8, 8, 2, 4, 4, 6, 6, 8, 9, 8, 5, 8, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 6, 6, 6, 6, 7, 7, 8, 8, 8, 7, 2, 2, 6, 6, 8, 7, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1248_valid : lpqSparseCertificateCheck lpqOrder10Cert1248 = true := by
  decide +kernel

theorem lpqOrder10Cert1248_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1248 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1248_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1248.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1248 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1248 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1248 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1248 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1248 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1248 lpqOrder10Cert1248_semantic_valid) s

theorem lpqOrder10Cert1248_real_primal_bound (x : Fin lpqOrder10Cert1248.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1248 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1248 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1248 lpqOrder10Cert1248_valid x h

def lpqOrder10Cert1249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3502,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 6, 6, 6, 1, 8, 8, 8, 8, 1, 2, 6, 6, 6, 6, 2, 7, 8, 8, 8, 2, 2, 2, 6, 6, 7, 3, 8, 8, 8, 3, 3, 3, 6, 6, 8, 8, 4, 8, 8, 2, 4, 4, 6, 6, 8, 8, 8, 5, 8, 2, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 6, 6, 6, 6, 7, 7, 8, 8, 8, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1249_valid : lpqSparseCertificateCheck lpqOrder10Cert1249 = true := by
  decide +kernel

theorem lpqOrder10Cert1249_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1249 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1249_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1249.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1249 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1249 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1249 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1249 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1249 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1249 lpqOrder10Cert1249_semantic_valid) s

theorem lpqOrder10Cert1249_real_primal_bound (x : Fin lpqOrder10Cert1249.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1249 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1249 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1249 lpqOrder10Cert1249_valid x h

def lpqOrder10Cert1250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3504,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 9, 0, 6, 6, 1, 8, 8, 9, 9, 1, 9, 1, 6, 8, 8, 2, 7, 9, 9, 9, 2, 2, 7, 8, 8, 7, 3, 9, 9, 9, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 0, 4, 6, 6, 7, 7, 9, 5, 9, 9, 0, 5, 6, 6, 8, 8, 9, 9, 6, 9, 0, 6, 8, 8, 7, 7, 9, 9, 9, 7, 2, 7, 8, 8, 8, 8, 9, 9, 0, 2, 8, 6, 6, 6, 7, 7, 9, 9, 9, 9, 0, 9],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1250_valid : lpqSparseCertificateCheck lpqOrder10Cert1250 = true := by
  decide +kernel

theorem lpqOrder10Cert1250_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1250 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1250_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1250.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1250 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1250 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1250 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1250 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1250 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1250 lpqOrder10Cert1250_semantic_valid) s

theorem lpqOrder10Cert1250_real_primal_bound (x : Fin lpqOrder10Cert1250.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1250 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1250 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1250 lpqOrder10Cert1250_valid x h

def lpqOrder10Cert1251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3512,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 3, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 1, 1, 1, 8, 8, 2, 8, 9, 9, 0, 0, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 8, 8, 4, 9, 0, 0, 0, 4, 9, 9, 8, 8, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 8, 8, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1251_valid : lpqSparseCertificateCheck lpqOrder10Cert1251 = true := by
  decide +kernel

theorem lpqOrder10Cert1251_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1251 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1251_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1251.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1251 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1251 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1251 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1251 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1251 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1251 lpqOrder10Cert1251_semantic_valid) s

theorem lpqOrder10Cert1251_real_primal_bound (x : Fin lpqOrder10Cert1251.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1251 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1251 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1251 lpqOrder10Cert1251_valid x h

def lpqOrder10Cert1252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3513,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 9, 0, 6, 6, 1, 8, 8, 9, 9, 1, 9, 1, 6, 8, 8, 2, 7, 9, 9, 9, 2, 2, 7, 8, 8, 7, 3, 9, 9, 9, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 9, 4, 6, 6, 7, 7, 9, 5, 9, 9, 9, 5, 6, 6, 8, 8, 9, 9, 6, 9, 0, 6, 8, 8, 7, 7, 9, 9, 9, 7, 2, 7, 8, 8, 8, 8, 9, 9, 0, 2, 8, 8, 6, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1252_valid : lpqSparseCertificateCheck lpqOrder10Cert1252 = true := by
  decide +kernel

theorem lpqOrder10Cert1252_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1252 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1252_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1252.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1252 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1252 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1252 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1252 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1252 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1252 lpqOrder10Cert1252_semantic_valid) s

theorem lpqOrder10Cert1252_real_primal_bound (x : Fin lpqOrder10Cert1252.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1252 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1252 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1252 lpqOrder10Cert1252_valid x h

def lpqOrder10Cert1253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3517,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 7, 8, 8, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 2, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 9, 9, 8, 8, 5, 1, 1, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 8, 8, 9, 1, 1, 2, 9],
  demands := [(0, 5), (1, 3), (1, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1253_valid : lpqSparseCertificateCheck lpqOrder10Cert1253 = true := by
  decide +kernel

theorem lpqOrder10Cert1253_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1253 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1253_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1253.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1253 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1253 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1253 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1253 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1253 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1253 lpqOrder10Cert1253_semantic_valid) s

theorem lpqOrder10Cert1253_real_primal_bound (x : Fin lpqOrder10Cert1253.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1253 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1253 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1253 lpqOrder10Cert1253_valid x h

def lpqOrder10Cert1254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3518,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1254_valid : lpqSparseCertificateCheck lpqOrder10Cert1254 = true := by
  decide +kernel

theorem lpqOrder10Cert1254_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1254 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1254_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1254.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1254 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1254 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1254 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1254 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1254 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1254 lpqOrder10Cert1254_semantic_valid) s

theorem lpqOrder10Cert1254_real_primal_bound (x : Fin lpqOrder10Cert1254.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1254 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1254 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1254 lpqOrder10Cert1254_valid x h

def lpqOrder10Cert1255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3519,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 1, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 8, 8, 1, 1, 0, 1, 7, 7, 2, 9, 8, 8, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 3, 8, 6, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 6, 9, 9, 9, 8, 8, 1, 1, 3, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1255_valid : lpqSparseCertificateCheck lpqOrder10Cert1255 = true := by
  decide +kernel

theorem lpqOrder10Cert1255_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1255 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1255_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1255.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1255 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1255 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1255 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1255 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1255 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1255 lpqOrder10Cert1255_semantic_valid) s

theorem lpqOrder10Cert1255_real_primal_bound (x : Fin lpqOrder10Cert1255.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1255 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1255 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1255 lpqOrder10Cert1255_valid x h

def lpqOrder10Cert1256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3520,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 0, 7, 7, 2, 9, 8, 8, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 0, 8, 8, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1256_valid : lpqSparseCertificateCheck lpqOrder10Cert1256 = true := by
  decide +kernel

theorem lpqOrder10Cert1256_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1256 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1256_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1256.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1256 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1256 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1256 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1256 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1256 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1256 lpqOrder10Cert1256_semantic_valid) s

theorem lpqOrder10Cert1256_real_primal_bound (x : Fin lpqOrder10Cert1256.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1256 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1256 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1256 lpqOrder10Cert1256_valid x h

def lpqOrder10Cert1257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3521,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 1, 3, 4, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 8, 0, 0, 2, 0, 6, 1, 7, 9, 8, 8, 1, 1, 2, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 9, 7, 8, 3, 8, 8, 0, 2, 3, 3, 7, 7, 8, 8, 4, 8, 0, 2, 4, 2, 7, 7, 8, 8, 8, 5, 0, 2, 5, 2, 6, 6, 7, 9, 8, 8, 6, 0, 2, 0, 7, 7, 7, 9, 8, 8, 0, 7, 2, 0, 7, 7, 8, 8, 8, 8, 0, 2, 8, 2, 9, 6, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1257_valid : lpqSparseCertificateCheck lpqOrder10Cert1257 = true := by
  decide +kernel

theorem lpqOrder10Cert1257_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1257 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1257_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1257.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1257 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1257 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1257 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1257 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1257 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1257 lpqOrder10Cert1257_semantic_valid) s

theorem lpqOrder10Cert1257_real_primal_bound (x : Fin lpqOrder10Cert1257.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1257 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1257 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1257 lpqOrder10Cert1257_valid x h

def lpqOrder10Cert1258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3522,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 0, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 0, 8, 6, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1258_valid : lpqSparseCertificateCheck lpqOrder10Cert1258 = true := by
  decide +kernel

theorem lpqOrder10Cert1258_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1258 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1258_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1258.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1258 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1258 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1258 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1258 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1258 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1258 lpqOrder10Cert1258_semantic_valid) s

theorem lpqOrder10Cert1258_real_primal_bound (x : Fin lpqOrder10Cert1258.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1258 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1258 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1258 lpqOrder10Cert1258_valid x h

def lpqOrder10Cert1259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3523,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 8, 8, 1, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 2, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 8, 8, 1, 1, 2, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1259_valid : lpqSparseCertificateCheck lpqOrder10Cert1259 = true := by
  decide +kernel

theorem lpqOrder10Cert1259_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1259 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1259_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1259.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1259 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1259 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1259 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1259 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1259 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1259 lpqOrder10Cert1259_semantic_valid) s

theorem lpqOrder10Cert1259_real_primal_bound (x : Fin lpqOrder10Cert1259.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1259 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1259 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1259 lpqOrder10Cert1259_valid x h

def lpqOrder10Cert1260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3524,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1260_valid : lpqSparseCertificateCheck lpqOrder10Cert1260 = true := by
  decide +kernel

theorem lpqOrder10Cert1260_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1260 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1260_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1260.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1260 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1260 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1260 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1260 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1260 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1260 lpqOrder10Cert1260_semantic_valid) s

theorem lpqOrder10Cert1260_real_primal_bound (x : Fin lpqOrder10Cert1260.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1260 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1260 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1260 lpqOrder10Cert1260_valid x h

def lpqOrder10Cert1261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3530,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 3, 3, 2, 3, 1, 2, 1, 3, 3, 3, 0, 2, 3, 2, 4, 1, 2, 3, 3, 3, 2, 0, 3, 2, 4, 1, 2, 2, 4, 2, 3, 3, 0, 3, 3, 2, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 2, 2, 2, 1, 1, 2, 1, 3, 0, 1, 1, 3, 1, 2, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 0, 6, 1, 7, 8, 8, 9, 1, 1, 6, 0, 7, 7, 2, 8, 8, 9, 0, 2, 9, 2, 6, 6, 9, 3, 8, 9, 8, 0, 3, 8, 6, 6, 9, 8, 4, 9, 8, 0, 4, 8, 9, 6, 9, 8, 8, 5, 0, 0, 9, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 0, 7, 7, 7, 8, 8, 9, 0, 7, 6, 0, 6, 6, 9, 8, 8, 9, 8, 0, 8, 8, 9, 6, 9, 8, 8, 9, 0, 0, 9, 9],
  demands := [(1, 5), (3, 7), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1261_valid : lpqSparseCertificateCheck lpqOrder10Cert1261 = true := by
  decide +kernel

theorem lpqOrder10Cert1261_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1261 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1261_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1261.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1261 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1261 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1261 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1261 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1261 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1261 lpqOrder10Cert1261_semantic_valid) s

theorem lpqOrder10Cert1261_real_primal_bound (x : Fin lpqOrder10Cert1261.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1261 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1261 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1261 lpqOrder10Cert1261_valid x h

def lpqOrder10Cert1262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3532,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 3, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 6, 6, 6, 1, 8, 8, 8, 9, 1, 2, 6, 6, 6, 6, 2, 7, 8, 9, 8, 2, 2, 2, 6, 6, 7, 3, 8, 9, 8, 3, 3, 2, 6, 6, 8, 8, 4, 9, 8, 2, 4, 4, 6, 6, 9, 7, 9, 5, 9, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 6, 6, 6, 6, 7, 7, 8, 9, 8, 7, 2, 2, 6, 6, 8, 8, 8, 9, 8, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1262_valid : lpqSparseCertificateCheck lpqOrder10Cert1262 = true := by
  decide +kernel

theorem lpqOrder10Cert1262_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1262 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1262_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1262.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1262 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1262 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1262 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1262 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1262 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1262 lpqOrder10Cert1262_semantic_valid) s

theorem lpqOrder10Cert1262_real_primal_bound (x : Fin lpqOrder10Cert1262.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1262 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1262 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1262 lpqOrder10Cert1262_valid x h

def lpqOrder10Cert1263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3534,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 7), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 3, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 3, 3, 1, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 6, 6, 6, 6, 1, 7, 7, 8, 9, 1, 6, 6, 6, 6, 6, 2, 7, 8, 9, 7, 2, 2, 2, 6, 6, 7, 3, 8, 9, 7, 3, 3, 2, 6, 6, 8, 8, 4, 9, 8, 2, 4, 4, 6, 6, 9, 7, 9, 5, 9, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 6, 6, 6, 6, 6, 7, 7, 8, 9, 7, 7, 2, 2, 6, 6, 8, 8, 8, 9, 8, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1263_valid : lpqSparseCertificateCheck lpqOrder10Cert1263 = true := by
  decide +kernel

theorem lpqOrder10Cert1263_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1263 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1263_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1263.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1263 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1263 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1263 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1263 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1263 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1263 lpqOrder10Cert1263_semantic_valid) s

theorem lpqOrder10Cert1263_real_primal_bound (x : Fin lpqOrder10Cert1263.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1263 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1263 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1263 lpqOrder10Cert1263_valid x h

def lpqOrder10Cert1264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3538,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 1, 4, 2, 2, 4, 0, 2, 3, 3, 1, 3, 4, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 2, 3, 6, 8, 8, 7, 4, 8, 1, 2, 4, 2, 6, 8, 8, 7, 8, 5, 1, 2, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 1, 0, 7, 6, 7, 7, 8, 8, 0, 7, 2, 0, 6, 8, 8, 7, 8, 8, 1, 2, 8, 2, 9, 6, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(153, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1264_valid : lpqSparseCertificateCheck lpqOrder10Cert1264 = true := by
  decide +kernel

theorem lpqOrder10Cert1264_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1264 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1264_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1264.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1264 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1264 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1264 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1264 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1264 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1264 lpqOrder10Cert1264_semantic_valid) s

theorem lpqOrder10Cert1264_real_primal_bound (x : Fin lpqOrder10Cert1264.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1264 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1264 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1264 lpqOrder10Cert1264_valid x h

def lpqOrder10Cert1265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3539,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 1, 2, 2, 2, 4, 0, 2, 3, 3, 1, 3, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 7, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 3, 8, 8, 8, 7, 4, 8, 0, 0, 4, 0, 8, 8, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1265_valid : lpqSparseCertificateCheck lpqOrder10Cert1265 = true := by
  decide +kernel

theorem lpqOrder10Cert1265_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1265 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1265_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1265.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1265 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1265 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1265 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1265 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1265 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1265 lpqOrder10Cert1265_semantic_valid) s

theorem lpqOrder10Cert1265_real_primal_bound (x : Fin lpqOrder10Cert1265.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1265 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1265 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1265 lpqOrder10Cert1265_valid x h

def lpqOrder10Cert1266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3540,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 4, 4, 6, 6, 1, 3, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 4, 6, 2, 2, 0, 2, 5, 3, 1, 3, 4, 6, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 2, 0, 6, 1, 7, 7, 8, 8, 1, 0, 2, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 3, 7, 6, 8, 8, 4, 8, 0, 2, 4, 2, 7, 6, 8, 8, 8, 5, 0, 2, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 2, 0, 7, 6, 7, 7, 8, 8, 0, 7, 2, 0, 7, 6, 8, 8, 8, 8, 0, 2, 8, 2, 9, 6, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1266_valid : lpqSparseCertificateCheck lpqOrder10Cert1266 = true := by
  decide +kernel

theorem lpqOrder10Cert1266_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1266 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1266_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1266.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1266 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1266 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1266 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1266 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1266 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1266 lpqOrder10Cert1266_semantic_valid) s

theorem lpqOrder10Cert1266_real_primal_bound (x : Fin lpqOrder10Cert1266.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1266 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1266 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1266 lpqOrder10Cert1266_valid x h

def lpqOrder10Cert1267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3541,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 0, 8, 6, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1267_valid : lpqSparseCertificateCheck lpqOrder10Cert1267 = true := by
  decide +kernel

theorem lpqOrder10Cert1267_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1267 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1267_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1267.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1267 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1267 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1267 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1267 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1267 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1267 lpqOrder10Cert1267_semantic_valid) s

theorem lpqOrder10Cert1267_real_primal_bound (x : Fin lpqOrder10Cert1267.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1267 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1267 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1267 lpqOrder10Cert1267_valid x h

def lpqOrder10Cert1268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3542,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 3, 4, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 3, 6, 8, 8, 8, 4, 8, 1, 2, 4, 2, 6, 8, 8, 8, 8, 5, 1, 2, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 1, 0, 7, 6, 7, 7, 8, 8, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 2, 9, 6, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1268_valid : lpqSparseCertificateCheck lpqOrder10Cert1268 = true := by
  decide +kernel

theorem lpqOrder10Cert1268_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1268 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1268_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1268.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1268 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1268 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1268 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1268 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1268 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1268 lpqOrder10Cert1268_semantic_valid) s

theorem lpqOrder10Cert1268_real_primal_bound (x : Fin lpqOrder10Cert1268.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1268 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1268 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1268 lpqOrder10Cert1268_valid x h

def lpqOrder10Cert1269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3543,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1269_valid : lpqSparseCertificateCheck lpqOrder10Cert1269 = true := by
  decide +kernel

theorem lpqOrder10Cert1269_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1269 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1269_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1269.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1269 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1269 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1269 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1269 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1269 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1269 lpqOrder10Cert1269_semantic_valid) s

theorem lpqOrder10Cert1269_real_primal_bound (x : Fin lpqOrder10Cert1269.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1269 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1269 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1269 lpqOrder10Cert1269_valid x h

def lpqOrder10Cert1270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3548,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 3, 1, 4, 2, 2, 2, 0, 3, 5, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 5, 5, 2, 0, 4, 4, 4, 1, 3, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 3, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 4, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 8, 0, 2, 6, 6, 6, 1, 8, 7, 8, 8, 1, 2, 6, 6, 6, 6, 2, 7, 8, 8, 8, 2, 2, 2, 6, 6, 7, 3, 8, 8, 8, 3, 2, 2, 6, 6, 8, 7, 4, 8, 8, 2, 4, 4, 6, 6, 8, 7, 8, 5, 8, 2, 5, 5, 6, 6, 8, 7, 8, 8, 6, 2, 6, 6, 6, 6, 7, 7, 8, 8, 8, 7, 2, 2, 6, 6, 8, 7, 8, 8, 8, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1270_valid : lpqSparseCertificateCheck lpqOrder10Cert1270 = true := by
  decide +kernel

theorem lpqOrder10Cert1270_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1270 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1270_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1270.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1270 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1270 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1270 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1270 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1270 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1270 lpqOrder10Cert1270_semantic_valid) s

theorem lpqOrder10Cert1270_real_primal_bound (x : Fin lpqOrder10Cert1270.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1270 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1270 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1270 lpqOrder10Cert1270_valid x h

def lpqOrder10Cert1271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3551,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 4, 4, 2, 1, 3, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 3, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 3, 3, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 6, 6, 6, 6, 1, 7, 7, 8, 8, 1, 6, 6, 6, 6, 6, 2, 7, 8, 8, 7, 2, 2, 2, 6, 6, 7, 3, 8, 8, 7, 3, 2, 2, 6, 6, 8, 7, 4, 8, 8, 2, 4, 4, 6, 6, 8, 7, 8, 5, 8, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 6, 6, 6, 6, 6, 7, 7, 8, 8, 7, 7, 2, 2, 6, 6, 8, 7, 8, 8, 8, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1271_valid : lpqSparseCertificateCheck lpqOrder10Cert1271 = true := by
  decide +kernel

theorem lpqOrder10Cert1271_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1271 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1271_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1271.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1271 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1271 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1271 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1271 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1271 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1271 lpqOrder10Cert1271_semantic_valid) s

theorem lpqOrder10Cert1271_real_primal_bound (x : Fin lpqOrder10Cert1271.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1271 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1271 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1271 lpqOrder10Cert1271_valid x h

def lpqOrder10Cert1272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3558,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 0, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 7, 7, 4, 9, 0, 0, 1, 4, 9, 9, 7, 7, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 9, 9, 7, 7, 9, 9, 0, 0, 1, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1272_valid : lpqSparseCertificateCheck lpqOrder10Cert1272 = true := by
  decide +kernel

theorem lpqOrder10Cert1272_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1272 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1272_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1272.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1272 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1272 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1272 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1272 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1272 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1272 lpqOrder10Cert1272_semantic_valid) s

theorem lpqOrder10Cert1272_real_primal_bound (x : Fin lpqOrder10Cert1272.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1272 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1272 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1272 lpqOrder10Cert1272_valid x h

def lpqOrder10Cert1273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3559,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 6, 9, 7, 4, 9, 0, 0, 2, 4, 9, 6, 9, 7, 9, 5, 0, 0, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 2, 9, 6, 9, 7, 9, 9, 0, 0, 2, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1273_valid : lpqSparseCertificateCheck lpqOrder10Cert1273 = true := by
  decide +kernel

theorem lpqOrder10Cert1273_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1273 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1273_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1273.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1273 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1273 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1273 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1273 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1273 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1273 lpqOrder10Cert1273_semantic_valid) s

theorem lpqOrder10Cert1273_real_primal_bound (x : Fin lpqOrder10Cert1273.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1273 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1273 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1273 lpqOrder10Cert1273_valid x h

def lpqOrder10Cert1274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3560,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 9, 7, 4, 9, 0, 0, 1, 4, 9, 9, 9, 7, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 9, 9, 9, 7, 9, 9, 0, 0, 1, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1274_valid : lpqSparseCertificateCheck lpqOrder10Cert1274 = true := by
  decide +kernel

theorem lpqOrder10Cert1274_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1274 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1274_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1274.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1274 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1274 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1274 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1274 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1274 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1274 lpqOrder10Cert1274_semantic_valid) s

theorem lpqOrder10Cert1274_real_primal_bound (x : Fin lpqOrder10Cert1274.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1274 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1274 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1274 lpqOrder10Cert1274_valid x h

def lpqOrder10Cert1275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3561,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 2, 6, 1, 8, 8, 9, 9, 1, 0, 1, 2, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 3, 7, 8, 9, 9, 4, 9, 0, 2, 2, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 2, 7, 6, 7, 7, 9, 9, 0, 7, 2, 2, 6, 8, 8, 8, 9, 9, 1, 2, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1275_valid : lpqSparseCertificateCheck lpqOrder10Cert1275 = true := by
  decide +kernel

theorem lpqOrder10Cert1275_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1275 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1275_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1275.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1275 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1275 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1275 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1275 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1275 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1275 lpqOrder10Cert1275_semantic_valid) s

theorem lpqOrder10Cert1275_real_primal_bound (x : Fin lpqOrder10Cert1275.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1275 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1275 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1275 lpqOrder10Cert1275_valid x h

def lpqOrder10Cert1276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3562,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 3, 9, 6, 9, 9, 4, 9, 0, 0, 2, 4, 9, 6, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1276_valid : lpqSparseCertificateCheck lpqOrder10Cert1276 = true := by
  decide +kernel

theorem lpqOrder10Cert1276_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1276 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1276_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1276.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1276 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1276 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1276 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1276 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1276 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1276 lpqOrder10Cert1276_semantic_valid) s

theorem lpqOrder10Cert1276_real_primal_bound (x : Fin lpqOrder10Cert1276.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1276 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1276 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1276 lpqOrder10Cert1276_valid x h

def lpqOrder10Cert1277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3563,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 1, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1277_valid : lpqSparseCertificateCheck lpqOrder10Cert1277 = true := by
  decide +kernel

theorem lpqOrder10Cert1277_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1277 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1277_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1277.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1277 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1277 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1277 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1277 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1277 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1277 lpqOrder10Cert1277_semantic_valid) s

theorem lpqOrder10Cert1277_real_primal_bound (x : Fin lpqOrder10Cert1277.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1277 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1277 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1277 lpqOrder10Cert1277_valid x h

def lpqOrder10Cert1278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3567,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 6, 6, 6, 1, 8, 9, 8, 8, 1, 2, 6, 6, 6, 6, 2, 7, 8, 8, 8, 2, 2, 3, 6, 6, 7, 3, 9, 9, 9, 3, 2, 3, 6, 6, 8, 9, 4, 8, 8, 2, 4, 4, 6, 6, 8, 9, 8, 5, 8, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 6, 6, 6, 6, 7, 7, 8, 8, 8, 7, 2, 3, 6, 6, 8, 7, 8, 8, 8, 2, 8, 4, 6, 6, 7, 9, 9, 9, 9, 3, 4, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1278_valid : lpqSparseCertificateCheck lpqOrder10Cert1278 = true := by
  decide +kernel

theorem lpqOrder10Cert1278_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1278 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1278_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1278.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1278 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1278 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1278 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1278 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1278 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1278 lpqOrder10Cert1278_semantic_valid) s

theorem lpqOrder10Cert1278_real_primal_bound (x : Fin lpqOrder10Cert1278.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1278 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1278 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1278 lpqOrder10Cert1278_valid x h

def lpqOrder10Cert1279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3569,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 7, 9, 9, 0, 2, 2, 7, 7, 8, 7, 3, 9, 9, 0, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 9, 4, 6, 6, 7, 7, 9, 5, 9, 9, 9, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 6, 7, 6, 7, 7, 9, 9, 0, 7, 2, 7, 6, 8, 8, 8, 9, 9, 1, 2, 8, 8, 6, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1279_valid : lpqSparseCertificateCheck lpqOrder10Cert1279 = true := by
  decide +kernel

theorem lpqOrder10Cert1279_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1279 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1279_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1279.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1279 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1279 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1279 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1279 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1279 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1279 lpqOrder10Cert1279_semantic_valid) s

theorem lpqOrder10Cert1279_real_primal_bound (x : Fin lpqOrder10Cert1279.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1279 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1279 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1279 lpqOrder10Cert1279_valid x h

def lpqOrder10Cert1280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3572,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 9, 7, 4, 9, 0, 0, 0, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 6, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1280_valid : lpqSparseCertificateCheck lpqOrder10Cert1280 = true := by
  decide +kernel

theorem lpqOrder10Cert1280_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1280 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1280_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1280.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1280 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1280 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1280 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1280 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1280 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1280 lpqOrder10Cert1280_semantic_valid) s

theorem lpqOrder10Cert1280_real_primal_bound (x : Fin lpqOrder10Cert1280.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1280 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1280 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1280 lpqOrder10Cert1280_valid x h

def lpqOrder10Cert1281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3573,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 3, 9, 6, 9, 9, 4, 9, 0, 0, 0, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 6, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1281_valid : lpqSparseCertificateCheck lpqOrder10Cert1281 = true := by
  decide +kernel

theorem lpqOrder10Cert1281_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1281 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1281_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1281.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1281 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1281 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1281 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1281 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1281 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1281 lpqOrder10Cert1281_semantic_valid) s

theorem lpqOrder10Cert1281_real_primal_bound (x : Fin lpqOrder10Cert1281.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1281 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1281 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1281 lpqOrder10Cert1281_valid x h

def lpqOrder10Cert1282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3574,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 3, 6, 9, 9, 9, 4, 9, 1, 2, 1, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 1, 7, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1282_valid : lpqSparseCertificateCheck lpqOrder10Cert1282 = true := by
  decide +kernel

theorem lpqOrder10Cert1282_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1282 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1282_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1282.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1282 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1282 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1282 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1282 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1282 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1282 lpqOrder10Cert1282_semantic_valid) s

theorem lpqOrder10Cert1282_real_primal_bound (x : Fin lpqOrder10Cert1282.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1282 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1282 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1282 lpqOrder10Cert1282_valid x h

def lpqOrder10Cert1283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3575,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 6, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1283_valid : lpqSparseCertificateCheck lpqOrder10Cert1283 = true := by
  decide +kernel

theorem lpqOrder10Cert1283_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1283 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1283_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1283.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1283 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1283 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1283 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1283 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1283 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1283 lpqOrder10Cert1283_semantic_valid) s

theorem lpqOrder10Cert1283_real_primal_bound (x : Fin lpqOrder10Cert1283.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1283 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1283 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1283 lpqOrder10Cert1283_valid x h

def lpqOrder10Cert1284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3583,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 0, 0, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 6, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1284_valid : lpqSparseCertificateCheck lpqOrder10Cert1284 = true := by
  decide +kernel

theorem lpqOrder10Cert1284_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1284 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1284_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1284.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1284 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1284 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1284 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1284 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1284 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1284 lpqOrder10Cert1284_semantic_valid) s

theorem lpqOrder10Cert1284_real_primal_bound (x : Fin lpqOrder10Cert1284.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1284 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1284 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1284 lpqOrder10Cert1284_valid x h

def lpqOrder10Cert1285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3584,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 9, 8, 1, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 1, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 6, 9, 7, 9, 9, 8, 1, 1, 3, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1285_valid : lpqSparseCertificateCheck lpqOrder10Cert1285 = true := by
  decide +kernel

theorem lpqOrder10Cert1285_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1285 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1285_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1285.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1285 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1285 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1285 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1285 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1285 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1285 lpqOrder10Cert1285_semantic_valid) s

theorem lpqOrder10Cert1285_real_primal_bound (x : Fin lpqOrder10Cert1285.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1285 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1285 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1285 lpqOrder10Cert1285_valid x h

def lpqOrder10Cert1286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3585,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 0, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1286_valid : lpqSparseCertificateCheck lpqOrder10Cert1286 = true := by
  decide +kernel

theorem lpqOrder10Cert1286_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1286 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1286_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1286.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1286 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1286 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1286 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1286 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1286 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1286 lpqOrder10Cert1286_semantic_valid) s

theorem lpqOrder10Cert1286_real_primal_bound (x : Fin lpqOrder10Cert1286.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1286 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1286 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1286 lpqOrder10Cert1286_valid x h

def lpqOrder10Cert1287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3586,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 0, 7, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 6, 7, 8, 4, 9, 0, 0, 0, 4, 9, 6, 7, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 7, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1287_valid : lpqSparseCertificateCheck lpqOrder10Cert1287 = true := by
  decide +kernel

theorem lpqOrder10Cert1287_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1287 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1287_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1287.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1287 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1287 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1287 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1287 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1287 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1287 lpqOrder10Cert1287_semantic_valid) s

theorem lpqOrder10Cert1287_real_primal_bound (x : Fin lpqOrder10Cert1287.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1287 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1287 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1287 lpqOrder10Cert1287_valid x h

def lpqOrder10Cert1288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3587,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 0, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1288_valid : lpqSparseCertificateCheck lpqOrder10Cert1288 = true := by
  decide +kernel

theorem lpqOrder10Cert1288_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1288 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1288_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1288.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1288 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1288 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1288 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1288 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1288 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1288 lpqOrder10Cert1288_semantic_valid) s

theorem lpqOrder10Cert1288_real_primal_bound (x : Fin lpqOrder10Cert1288.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1288 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1288 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1288 lpqOrder10Cert1288_valid x h

def lpqOrder10Cert1289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3588,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 7, 9, 8, 9, 1, 1, 0, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 1, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 3, 6, 9, 7, 9, 8, 5, 1, 1, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 3, 6, 9, 7, 9, 8, 9, 1, 1, 3, 9],
  demands := [(0, 5), (1, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1289_valid : lpqSparseCertificateCheck lpqOrder10Cert1289 = true := by
  decide +kernel

theorem lpqOrder10Cert1289_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1289 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1289_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1289.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1289 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1289 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1289 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1289 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1289 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1289 lpqOrder10Cert1289_semantic_valid) s

theorem lpqOrder10Cert1289_real_primal_bound (x : Fin lpqOrder10Cert1289.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1289 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1289 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1289 lpqOrder10Cert1289_valid x h

def lpqOrder10Cert1290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3589,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1290_valid : lpqSparseCertificateCheck lpqOrder10Cert1290 = true := by
  decide +kernel

theorem lpqOrder10Cert1290_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1290 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1290_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1290.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1290 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1290 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1290 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1290 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1290 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1290 lpqOrder10Cert1290_semantic_valid) s

theorem lpqOrder10Cert1290_real_primal_bound (x : Fin lpqOrder10Cert1290.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1290 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1290 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1290 lpqOrder10Cert1290_valid x h

def lpqOrder10Cert1291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3590,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 8, 0, 0, 2, 0, 6, 1, 7, 9, 9, 8, 1, 1, 2, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 0, 9, 7, 8, 3, 8, 8, 0, 2, 3, 3, 9, 7, 8, 8, 4, 8, 0, 2, 4, 4, 7, 7, 8, 8, 8, 5, 0, 2, 5, 3, 6, 6, 7, 9, 9, 8, 6, 0, 2, 0, 7, 7, 7, 9, 9, 8, 0, 7, 2, 0, 7, 7, 8, 8, 8, 8, 0, 2, 8, 3, 9, 6, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1291_valid : lpqSparseCertificateCheck lpqOrder10Cert1291 = true := by
  decide +kernel

theorem lpqOrder10Cert1291_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1291 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1291_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1291.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1291 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1291 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1291 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1291 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1291 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1291 lpqOrder10Cert1291_semantic_valid) s

theorem lpqOrder10Cert1291_real_primal_bound (x : Fin lpqOrder10Cert1291.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1291 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1291 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1291 lpqOrder10Cert1291_valid x h

def lpqOrder10Cert1292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3591,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 0, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 0, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1292_valid : lpqSparseCertificateCheck lpqOrder10Cert1292 = true := by
  decide +kernel

theorem lpqOrder10Cert1292_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1292 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1292_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1292.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1292 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1292 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1292 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1292 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1292 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1292 lpqOrder10Cert1292_semantic_valid) s

theorem lpqOrder10Cert1292_real_primal_bound (x : Fin lpqOrder10Cert1292.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1292 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1292 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1292 lpqOrder10Cert1292_valid x h

def lpqOrder10Cert1293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3592,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 9, 8, 1, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 1, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 3, 6, 9, 7, 9, 9, 8, 1, 1, 3, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1293_valid : lpqSparseCertificateCheck lpqOrder10Cert1293 = true := by
  decide +kernel

theorem lpqOrder10Cert1293_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1293 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1293_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1293.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1293 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1293 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1293 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1293 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1293 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1293 lpqOrder10Cert1293_semantic_valid) s

theorem lpqOrder10Cert1293_real_primal_bound (x : Fin lpqOrder10Cert1293.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1293 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1293 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1293 lpqOrder10Cert1293_valid x h

def lpqOrder10Cert1294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3593,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 1, 0, 7, 7, 2, 8, 8, 8, 0, 2, 2, 0, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1294_valid : lpqSparseCertificateCheck lpqOrder10Cert1294 = true := by
  decide +kernel

theorem lpqOrder10Cert1294_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1294 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1294_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1294.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1294 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1294 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1294 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1294 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1294 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1294 lpqOrder10Cert1294_semantic_valid) s

theorem lpqOrder10Cert1294_real_primal_bound (x : Fin lpqOrder10Cert1294.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1294 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1294 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1294 lpqOrder10Cert1294_valid x h

def lpqOrder10Cert1295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3602,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 0, 7, 1, 7, 8, 9, 9, 0, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 7, 8, 4, 9, 0, 0, 0, 4, 9, 9, 7, 8, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 8, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1295_valid : lpqSparseCertificateCheck lpqOrder10Cert1295 = true := by
  decide +kernel

theorem lpqOrder10Cert1295_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1295 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1295_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1295.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1295 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1295 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1295 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1295 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1295 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1295 lpqOrder10Cert1295_semantic_valid) s

theorem lpqOrder10Cert1295_real_primal_bound (x : Fin lpqOrder10Cert1295.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1295 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1295 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1295 lpqOrder10Cert1295_valid x h

end Erdos23
