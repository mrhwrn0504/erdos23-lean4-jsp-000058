module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3408 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10011,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 1, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 1, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 8, 0, 1, 7, 1, 1, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3408_valid : lpqSparseCertificateCheck lpqOrder10Cert3408 = true := by
  decide +kernel

theorem lpqOrder10Cert3408_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3408 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3408_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3408.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3408 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3408 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3408 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3408 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3408 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3408 lpqOrder10Cert3408_semantic_valid) s

theorem lpqOrder10Cert3408_real_primal_bound (x : Fin lpqOrder10Cert3408.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3408 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3408 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3408 lpqOrder10Cert3408_valid x h

def lpqOrder10Cert3409 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10012,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 8, 1, 0, 1, 0, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 3, 8, 5, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 3, 3, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (1, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(81, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3409_valid : lpqSparseCertificateCheck lpqOrder10Cert3409 = true := by
  decide +kernel

theorem lpqOrder10Cert3409_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3409 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3409_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3409.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3409 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3409 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3409 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3409 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3409 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3409 lpqOrder10Cert3409_semantic_valid) s

theorem lpqOrder10Cert3409_real_primal_bound (x : Fin lpqOrder10Cert3409.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3409 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3409 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3409 lpqOrder10Cert3409_valid x h

def lpqOrder10Cert3410 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10013,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 4, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 2, 5, 1, 6, 7, 8, 1, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 6, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 8, 9, 0, 2, 0, 2, 9],
  demands := [(5, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3410_valid : lpqSparseCertificateCheck lpqOrder10Cert3410 = true := by
  decide +kernel

theorem lpqOrder10Cert3410_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3410 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3410_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3410.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3410 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3410 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3410 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3410 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3410 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3410 lpqOrder10Cert3410_semantic_valid) s

theorem lpqOrder10Cert3410_real_primal_bound (x : Fin lpqOrder10Cert3410.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3410 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3410 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3410 lpqOrder10Cert3410_valid x h

def lpqOrder10Cert3411 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10017,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3411_valid : lpqSparseCertificateCheck lpqOrder10Cert3411 = true := by
  decide +kernel

theorem lpqOrder10Cert3411_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3411 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3411_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3411.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3411 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3411 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3411 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3411 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3411 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3411 lpqOrder10Cert3411_semantic_valid) s

theorem lpqOrder10Cert3411_real_primal_bound (x : Fin lpqOrder10Cert3411.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3411 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3411 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3411 lpqOrder10Cert3411_valid x h

def lpqOrder10Cert3412 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10018,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 1, 1, 3, 2, 3, 2, 0, 2, 2, 3, 1, 3, 1, 2, 1, 2, 2, 0, 2, 3, 3, 1, 1, 2, 1, 4, 2, 2, 0, 5, 3, 3, 1, 4, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 4, 1, 1, 3, 3, 2, 0, 2, 2, 1, 2, 1, 3, 1, 3, 2, 2, 0, 2, 1, 2, 3, 1, 1, 1, 4, 2, 2, 0, 3, 2, 2, 2, 2, 4, 1, 1, 1, 3, 0, 3, 3, 1, 1, 1, 4, 2, 2, 2, 3, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 5, 1, 5, 1, 7, 7, 8, 1, 0, 1, 5, 1, 6, 7, 2, 7, 8, 0, 2, 2, 6, 2, 5, 7, 7, 3, 8, 1, 2, 3, 5, 3, 5, 5, 6, 7, 4, 8, 8, 1, 4, 1, 5, 5, 6, 7, 8, 5, 0, 1, 5, 1, 6, 5, 6, 7, 8, 0, 6, 2, 6, 2, 5, 7, 7, 7, 8, 1, 2, 7, 5, 1, 5, 5, 6, 7, 8, 8, 8, 1, 8, 1, 5, 9, 9, 9, 8, 1, 2, 1, 5, 9],
  demands := [(0, 3), (3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(327, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3412_valid : lpqSparseCertificateCheck lpqOrder10Cert3412 = true := by
  decide +kernel

theorem lpqOrder10Cert3412_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3412 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3412_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3412.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3412 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3412 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3412 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3412 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3412 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3412 lpqOrder10Cert3412_semantic_valid) s

theorem lpqOrder10Cert3412_real_primal_bound (x : Fin lpqOrder10Cert3412.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3412 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3412 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3412 lpqOrder10Cert3412_valid x h

def lpqOrder10Cert3413 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10019,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 4, 5, 1, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 6, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 1, 8, 6, 6, 3, 8, 0, 3, 3, 1, 1, 8, 8, 8, 6, 4, 0, 1, 1, 4, 4, 5, 8, 8, 6, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 6, 8, 0, 1, 1, 8, 0, 9, 9, 8, 6, 9, 0, 1, 1, 0, 9],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3413_valid : lpqSparseCertificateCheck lpqOrder10Cert3413 = true := by
  decide +kernel

theorem lpqOrder10Cert3413_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3413 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3413_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3413.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3413 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3413 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3413 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3413 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3413 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3413 lpqOrder10Cert3413_semantic_valid) s

theorem lpqOrder10Cert3413_real_primal_bound (x : Fin lpqOrder10Cert3413.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3413 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3413 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3413 lpqOrder10Cert3413_valid x h

def lpqOrder10Cert3414 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10020,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 2, 5, 1, 7, 8, 8, 1, 2, 1, 0, 2, 7, 7, 2, 6, 8, 0, 2, 2, 2, 2, 8, 7, 6, 3, 8, 0, 3, 2, 3, 3, 8, 5, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 8, 0, 6, 2, 2, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 2, 8, 5, 8, 8, 8, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3414_valid : lpqSparseCertificateCheck lpqOrder10Cert3414 = true := by
  decide +kernel

theorem lpqOrder10Cert3414_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3414 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3414_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3414.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3414 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3414 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3414 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3414 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3414 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3414 lpqOrder10Cert3414_semantic_valid) s

theorem lpqOrder10Cert3414_real_primal_bound (x : Fin lpqOrder10Cert3414.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3414 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3414 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3414 lpqOrder10Cert3414_valid x h

def lpqOrder10Cert3415 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10021,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 3, 5, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 5, 2, 0, 4, 2, 4, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 7, 0, 0, 1, 0, 1, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 7, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 5, 7, 8, 7, 4, 1, 0, 4, 1, 4, 5, 5, 6, 8, 7, 5, 0, 1, 0, 1, 6, 5, 6, 8, 7, 0, 6, 1, 0, 1, 5, 7, 8, 7, 7, 1, 0, 7, 1, 1, 8, 8, 8, 8, 7, 0, 0, 1, 8, 1, 5, 9, 8, 9, 9, 1, 0, 1, 1, 9],
  demands := [(0, 4), (2, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3415_valid : lpqSparseCertificateCheck lpqOrder10Cert3415 = true := by
  decide +kernel

theorem lpqOrder10Cert3415_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3415 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3415_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3415.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3415 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3415 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3415 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3415 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3415 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3415 lpqOrder10Cert3415_semantic_valid) s

theorem lpqOrder10Cert3415_real_primal_bound (x : Fin lpqOrder10Cert3415.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3415 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3415 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3415 lpqOrder10Cert3415_valid x h

def lpqOrder10Cert3416 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10022,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 2, 5, 1, 7, 8, 8, 1, 2, 1, 1, 2, 7, 7, 2, 6, 9, 0, 2, 2, 3, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 8, 9, 8, 4, 0, 3, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 9, 0, 6, 2, 3, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 2, 8, 8, 7, 8, 8, 0, 3, 0, 8, 3, 7, 7, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3416_valid : lpqSparseCertificateCheck lpqOrder10Cert3416 = true := by
  decide +kernel

theorem lpqOrder10Cert3416_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3416 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3416_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3416.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3416 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3416 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3416 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3416 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3416 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3416 lpqOrder10Cert3416_semantic_valid) s

theorem lpqOrder10Cert3416_real_primal_bound (x : Fin lpqOrder10Cert3416.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3416 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3416 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3416 lpqOrder10Cert3416_valid x h

def lpqOrder10Cert3417 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10023,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 2, 5, 1, 7, 8, 8, 1, 2, 1, 1, 2, 7, 7, 2, 6, 8, 0, 2, 2, 2, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 8, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 8, 0, 6, 2, 2, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 2, 8, 8, 8, 8, 8, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3417_valid : lpqSparseCertificateCheck lpqOrder10Cert3417 = true := by
  decide +kernel

theorem lpqOrder10Cert3417_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3417 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3417_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3417.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3417 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3417 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3417 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3417 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3417 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3417 lpqOrder10Cert3417_semantic_valid) s

theorem lpqOrder10Cert3417_real_primal_bound (x : Fin lpqOrder10Cert3417.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3417 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3417 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3417 lpqOrder10Cert3417_valid x h

def lpqOrder10Cert3418 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10031,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 8, 7, 9, 1, 0, 1, 0, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 6, 6, 7, 4, 9, 0, 4, 0, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 6, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3418_valid : lpqSparseCertificateCheck lpqOrder10Cert3418 = true := by
  decide +kernel

theorem lpqOrder10Cert3418_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3418 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3418_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3418.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3418 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3418 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3418 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3418 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3418 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3418 lpqOrder10Cert3418_semantic_valid) s

theorem lpqOrder10Cert3418_real_primal_bound (x : Fin lpqOrder10Cert3418.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3418 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3418 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3418 lpqOrder10Cert3418_valid x h

def lpqOrder10Cert3419 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10032,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 4, 5, 1, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 6, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 3, 1, 1, 8, 8, 8, 6, 4, 0, 1, 1, 4, 4, 5, 8, 8, 6, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 6, 8, 0, 1, 1, 8, 0, 9, 9, 9, 6, 9, 0, 1, 1, 0, 9],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3419_valid : lpqSparseCertificateCheck lpqOrder10Cert3419 = true := by
  decide +kernel

theorem lpqOrder10Cert3419_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3419 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3419_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3419.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3419 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3419 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3419 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3419 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3419 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3419 lpqOrder10Cert3419_semantic_valid) s

theorem lpqOrder10Cert3419_real_primal_bound (x : Fin lpqOrder10Cert3419.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3419 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3419 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3419 lpqOrder10Cert3419_valid x h

def lpqOrder10Cert3420 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10033,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 3, 5, 1, 6, 7, 7, 1, 1, 1, 1, 3, 6, 6, 2, 8, 7, 0, 2, 0, 2, 3, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 6, 7, 4, 0, 0, 4, 0, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 3, 6, 6, 6, 7, 7, 0, 6, 0, 0, 3, 7, 7, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 7, 0, 0, 0, 8, 3, 7, 7, 8, 9, 9, 0, 0, 3, 3, 9],
  demands := [(2, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3420_valid : lpqSparseCertificateCheck lpqOrder10Cert3420 = true := by
  decide +kernel

theorem lpqOrder10Cert3420_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3420 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3420_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3420.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3420 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3420 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3420 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3420 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3420 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3420 lpqOrder10Cert3420_semantic_valid) s

theorem lpqOrder10Cert3420_real_primal_bound (x : Fin lpqOrder10Cert3420.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3420 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3420 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3420 lpqOrder10Cert3420_valid x h

def lpqOrder10Cert3421 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10034,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 3, 5, 1, 6, 7, 7, 1, 1, 1, 1, 3, 6, 6, 2, 8, 8, 0, 2, 0, 2, 3, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 3, 6, 6, 6, 7, 7, 0, 6, 0, 0, 3, 7, 7, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 7, 7, 8, 9, 9, 0, 0, 3, 3, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3421_valid : lpqSparseCertificateCheck lpqOrder10Cert3421 = true := by
  decide +kernel

theorem lpqOrder10Cert3421_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3421 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3421_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3421.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3421 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3421 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3421 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3421 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3421 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3421 lpqOrder10Cert3421_semantic_valid) s

theorem lpqOrder10Cert3421_real_primal_bound (x : Fin lpqOrder10Cert3421.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3421 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3421 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3421 lpqOrder10Cert3421_valid x h

def lpqOrder10Cert3422 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10036,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 1, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 0, 0, 8, 5, 2, 7, 8, 0, 0, 2, 2, 2, 8, 5, 7, 3, 8, 0, 0, 3, 3, 3, 8, 5, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 5, 7, 7, 8, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3422_valid : lpqSparseCertificateCheck lpqOrder10Cert3422 = true := by
  decide +kernel

theorem lpqOrder10Cert3422_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3422 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3422_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3422.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3422 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3422 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3422 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3422 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3422 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3422 lpqOrder10Cert3422_semantic_valid) s

theorem lpqOrder10Cert3422_real_primal_bound (x : Fin lpqOrder10Cert3422.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3422 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3422 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3422 lpqOrder10Cert3422_valid x h

def lpqOrder10Cert3423 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10037,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 1, 1, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 6, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 7, 8, 5, 0, 1, 1, 1, 6, 6, 7, 7, 8, 0, 6, 1, 1, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3423_valid : lpqSparseCertificateCheck lpqOrder10Cert3423 = true := by
  decide +kernel

theorem lpqOrder10Cert3423_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3423 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3423_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3423.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3423 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3423 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3423 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3423 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3423 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3423 lpqOrder10Cert3423_semantic_valid) s

theorem lpqOrder10Cert3423_real_primal_bound (x : Fin lpqOrder10Cert3423.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3423 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3423 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3423 lpqOrder10Cert3423_valid x h

def lpqOrder10Cert3424 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10038,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 0, 0, 3, 5, 1, 6, 8, 8, 1, 1, 1, 1, 3, 6, 6, 2, 8, 8, 0, 2, 2, 2, 3, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 8, 8, 5, 0, 0, 0, 3, 6, 6, 6, 8, 8, 0, 6, 0, 0, 3, 7, 7, 7, 8, 8, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 8, 8, 8, 9, 9, 0, 0, 0, 3, 9],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3424_valid : lpqSparseCertificateCheck lpqOrder10Cert3424 = true := by
  decide +kernel

theorem lpqOrder10Cert3424_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3424 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3424_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3424.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3424 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3424 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3424 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3424 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3424 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3424 lpqOrder10Cert3424_semantic_valid) s

theorem lpqOrder10Cert3424_real_primal_bound (x : Fin lpqOrder10Cert3424.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3424 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3424 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3424 lpqOrder10Cert3424_valid x h

def lpqOrder10Cert3425 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10040,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 0, 6, 6, 2, 7, 9, 9, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 6, 6, 7, 4, 9, 0, 0, 0, 4, 9, 6, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3425_valid : lpqSparseCertificateCheck lpqOrder10Cert3425 = true := by
  decide +kernel

theorem lpqOrder10Cert3425_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3425 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3425_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3425.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3425 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3425 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3425 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3425 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3425 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3425 lpqOrder10Cert3425_semantic_valid) s

theorem lpqOrder10Cert3425_real_primal_bound (x : Fin lpqOrder10Cert3425.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3425 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3425 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3425 lpqOrder10Cert3425_valid x h

def lpqOrder10Cert3426 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10041,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 3, 1, 3, 3, 5, 5, 0, 2, 4, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 1, 1, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 6, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 4, 1, 5, 6, 6, 7, 7, 5, 0, 1, 1, 1, 6, 6, 6, 7, 7, 0, 6, 1, 1, 1, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 7, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3426_valid : lpqSparseCertificateCheck lpqOrder10Cert3426 = true := by
  decide +kernel

theorem lpqOrder10Cert3426_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3426 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3426_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3426.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3426 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3426 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3426 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3426 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3426 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3426 lpqOrder10Cert3426_semantic_valid) s

theorem lpqOrder10Cert3426_real_primal_bound (x : Fin lpqOrder10Cert3426.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3426 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3426 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3426 lpqOrder10Cert3426_valid x h

def lpqOrder10Cert3427 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10042,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 1, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 5, 7, 7, 3, 8, 1, 2, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 1, 1, 6, 5, 6, 7, 8, 0, 6, 2, 2, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3427_valid : lpqSparseCertificateCheck lpqOrder10Cert3427 = true := by
  decide +kernel

theorem lpqOrder10Cert3427_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3427 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3427_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3427.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3427 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3427 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3427 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3427 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3427 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3427 lpqOrder10Cert3427_semantic_valid) s

theorem lpqOrder10Cert3427_real_primal_bound (x : Fin lpqOrder10Cert3427.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3427 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3427 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3427 lpqOrder10Cert3427_valid x h

def lpqOrder10Cert3428 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10043,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 3, 5, 1, 6, 7, 8, 1, 1, 1, 1, 3, 6, 6, 2, 7, 8, 0, 2, 2, 2, 3, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 3, 6, 6, 6, 7, 8, 0, 6, 0, 0, 3, 7, 7, 7, 7, 8, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 7, 7, 7, 9, 9, 0, 0, 3, 3, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3428_valid : lpqSparseCertificateCheck lpqOrder10Cert3428 = true := by
  decide +kernel

theorem lpqOrder10Cert3428_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3428 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3428_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3428.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3428 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3428 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3428 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3428 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3428 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3428 lpqOrder10Cert3428_semantic_valid) s

theorem lpqOrder10Cert3428_real_primal_bound (x : Fin lpqOrder10Cert3428.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3428 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3428 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3428 lpqOrder10Cert3428_valid x h

def lpqOrder10Cert3429 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10045,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 4, 2, 0, 2, 5, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 5, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 8, 9, 7, 0, 2, 0, 0, 4, 5, 1, 8, 9, 7, 1, 2, 1, 1, 4, 8, 8, 2, 6, 9, 0, 2, 0, 2, 2, 8, 8, 6, 3, 9, 0, 3, 4, 2, 3, 7, 7, 9, 9, 4, 0, 2, 4, 0, 4, 5, 5, 8, 9, 7, 5, 2, 0, 0, 4, 8, 8, 6, 6, 9, 0, 6, 0, 2, 2, 7, 7, 8, 9, 7, 0, 2, 7, 0, 4, 8, 8, 8, 6, 7, 0, 2, 0, 8, 2, 8, 8, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(0, 3), (1, 3), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(294, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3429_valid : lpqSparseCertificateCheck lpqOrder10Cert3429 = true := by
  decide +kernel

theorem lpqOrder10Cert3429_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3429 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3429_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3429.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3429 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3429 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3429 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3429 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3429 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3429 lpqOrder10Cert3429_semantic_valid) s

theorem lpqOrder10Cert3429_real_primal_bound (x : Fin lpqOrder10Cert3429.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3429 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3429 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3429 lpqOrder10Cert3429_valid x h

def lpqOrder10Cert3430 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10046,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 7, 0, 2, 0, 0, 4, 5, 1, 8, 8, 7, 1, 2, 1, 1, 4, 8, 8, 2, 6, 9, 0, 2, 0, 2, 2, 8, 8, 6, 3, 9, 0, 3, 0, 3, 3, 7, 7, 9, 9, 4, 0, 2, 4, 0, 4, 5, 5, 8, 8, 7, 5, 2, 0, 0, 4, 8, 8, 6, 6, 9, 0, 6, 0, 2, 2, 7, 7, 8, 8, 7, 0, 2, 7, 0, 4, 8, 8, 8, 8, 7, 0, 2, 0, 8, 2, 8, 8, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3430_valid : lpqSparseCertificateCheck lpqOrder10Cert3430 = true := by
  decide +kernel

theorem lpqOrder10Cert3430_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3430 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3430_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3430.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3430 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3430 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3430 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3430 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3430 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3430 lpqOrder10Cert3430_semantic_valid) s

theorem lpqOrder10Cert3430_real_primal_bound (x : Fin lpqOrder10Cert3430.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3430 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3430 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3430 lpqOrder10Cert3430_valid x h

def lpqOrder10Cert3431 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10047,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 4, 4, 6, 1, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 4, 6, 2, 2, 0, 5, 5, 1, 1, 3, 1, 1, 3, 3, 5, 0, 2, 4, 4, 2, 1, 1, 3, 3, 5, 2, 0, 4, 4, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 7, 0, 0, 2, 2, 0, 5, 1, 9, 9, 7, 1, 1, 2, 2, 0, 9, 5, 2, 7, 7, 0, 0, 2, 2, 2, 9, 5, 7, 3, 7, 0, 0, 3, 3, 3, 9, 5, 7, 7, 4, 0, 0, 4, 4, 2, 5, 5, 9, 9, 7, 5, 0, 2, 2, 0, 6, 6, 9, 9, 7, 0, 6, 2, 2, 0, 9, 5, 7, 7, 7, 0, 0, 7, 2, 2, 9, 5, 8, 8, 8, 0, 0, 2, 8, 2, 9, 5, 9, 9, 7, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3431_valid : lpqSparseCertificateCheck lpqOrder10Cert3431 = true := by
  decide +kernel

theorem lpqOrder10Cert3431_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3431 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3431_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3431.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3431 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3431 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3431 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3431 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3431 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3431 lpqOrder10Cert3431_semantic_valid) s

theorem lpqOrder10Cert3431_real_primal_bound (x : Fin lpqOrder10Cert3431.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3431 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3431 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3431 lpqOrder10Cert3431_valid x h

def lpqOrder10Cert3432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10048,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 3, 1, 2, 0, 4, 4, 2, 1, 5, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 4, 4, 2, 0, 2, 5, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 5, 3, 0, 4, 2, 4, 2, 3, 5, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 8, 7, 0, 2, 0, 4, 0, 5, 1, 9, 8, 7, 1, 2, 1, 4, 0, 9, 7, 2, 6, 8, 0, 2, 4, 2, 2, 9, 7, 6, 3, 8, 0, 3, 4, 3, 2, 7, 7, 8, 8, 4, 0, 2, 4, 4, 4, 5, 5, 9, 8, 7, 5, 2, 0, 4, 0, 9, 7, 6, 6, 8, 0, 6, 4, 2, 2, 7, 7, 9, 8, 7, 0, 2, 7, 4, 0, 9, 7, 8, 8, 8, 0, 2, 4, 8, 2, 9, 5, 9, 6, 9, 0, 2, 0, 2, 9],
  demands := [(0, 3), (1, 2), (1, 3), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(166, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3432_valid : lpqSparseCertificateCheck lpqOrder10Cert3432 = true := by
  decide +kernel

theorem lpqOrder10Cert3432_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3432 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3432_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3432.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3432 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3432 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3432 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3432 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3432 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3432 lpqOrder10Cert3432_semantic_valid) s

theorem lpqOrder10Cert3432_real_primal_bound (x : Fin lpqOrder10Cert3432.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3432 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3432 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3432 lpqOrder10Cert3432_valid x h

def lpqOrder10Cert3433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10049,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 4, 2, 0, 2, 5, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 5, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 8, 9, 7, 0, 2, 0, 0, 4, 5, 1, 8, 9, 7, 1, 2, 1, 1, 4, 8, 8, 2, 6, 8, 0, 2, 0, 2, 2, 8, 8, 6, 3, 9, 0, 3, 4, 2, 3, 7, 7, 8, 9, 4, 0, 2, 4, 4, 4, 5, 5, 8, 9, 7, 5, 2, 0, 0, 4, 8, 8, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 8, 9, 7, 0, 2, 7, 0, 4, 8, 8, 8, 6, 8, 0, 2, 0, 8, 2, 8, 8, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(0, 3), (1, 3), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(294, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3433_valid : lpqSparseCertificateCheck lpqOrder10Cert3433 = true := by
  decide +kernel

theorem lpqOrder10Cert3433_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3433 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3433_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3433.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3433 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3433 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3433 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3433 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3433 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3433 lpqOrder10Cert3433_semantic_valid) s

theorem lpqOrder10Cert3433_real_primal_bound (x : Fin lpqOrder10Cert3433.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3433 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3433 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3433 lpqOrder10Cert3433_valid x h

def lpqOrder10Cert3434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10050,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 4, 2, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 7, 0, 2, 0, 4, 0, 5, 1, 9, 9, 7, 1, 2, 1, 4, 1, 9, 9, 2, 6, 8, 0, 2, 4, 2, 2, 9, 9, 6, 3, 8, 0, 3, 4, 3, 3, 7, 7, 8, 8, 4, 0, 2, 4, 4, 4, 5, 5, 9, 9, 7, 5, 2, 0, 4, 0, 9, 9, 6, 6, 8, 0, 6, 4, 2, 2, 7, 7, 9, 9, 7, 0, 2, 7, 4, 0, 9, 9, 8, 8, 8, 0, 2, 4, 8, 2, 9, 9, 9, 9, 9, 0, 2, 0, 2, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3434_valid : lpqSparseCertificateCheck lpqOrder10Cert3434 = true := by
  decide +kernel

theorem lpqOrder10Cert3434_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3434 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3434_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3434.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3434 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3434 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3434 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3434 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3434 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3434 lpqOrder10Cert3434_semantic_valid) s

theorem lpqOrder10Cert3434_real_primal_bound (x : Fin lpqOrder10Cert3434.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3434 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3434 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3434 lpqOrder10Cert3434_valid x h

def lpqOrder10Cert3435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10056,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 2, 1, 3, 1, 3, 2, 2, 0, 4, 4, 2, 1, 3, 1, 3, 2, 4, 4, 0, 2, 2, 3, 1, 3, 1, 2, 4, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 0, 1, 0, 6, 6, 2, 7, 7, 8, 2, 0, 2, 0, 7, 6, 6, 3, 7, 9, 0, 3, 0, 3, 7, 6, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 7, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3435_valid : lpqSparseCertificateCheck lpqOrder10Cert3435 = true := by
  decide +kernel

theorem lpqOrder10Cert3435_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3435 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3435_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3435.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3435 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3435 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3435 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3435 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3435 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3435 lpqOrder10Cert3435_semantic_valid) s

theorem lpqOrder10Cert3435_real_primal_bound (x : Fin lpqOrder10Cert3435.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3435 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3435 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3435 lpqOrder10Cert3435_valid x h

def lpqOrder10Cert3436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10057,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 3, 5, 1, 6, 8, 8, 1, 1, 0, 1, 3, 6, 6, 2, 7, 7, 0, 2, 2, 2, 3, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 3, 6, 6, 6, 7, 7, 0, 6, 0, 1, 3, 7, 5, 7, 7, 7, 0, 0, 7, 2, 3, 5, 8, 8, 8, 8, 1, 1, 2, 8, 3, 7, 8, 7, 9, 9, 0, 0, 3, 3, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3436_valid : lpqSparseCertificateCheck lpqOrder10Cert3436 = true := by
  decide +kernel

theorem lpqOrder10Cert3436_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3436 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3436_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3436.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3436 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3436 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3436 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3436 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3436 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3436 lpqOrder10Cert3436_semantic_valid) s

theorem lpqOrder10Cert3436_real_primal_bound (x : Fin lpqOrder10Cert3436.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3436 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3436 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3436 lpqOrder10Cert3436_valid x h

def lpqOrder10Cert3437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10058,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 3, 5, 1, 6, 8, 8, 1, 1, 0, 1, 3, 6, 6, 2, 7, 7, 0, 2, 2, 2, 3, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 3, 6, 6, 6, 7, 7, 0, 6, 0, 0, 3, 7, 5, 7, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 7, 8, 7, 9, 9, 0, 0, 3, 3, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3437_valid : lpqSparseCertificateCheck lpqOrder10Cert3437 = true := by
  decide +kernel

theorem lpqOrder10Cert3437_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3437 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3437_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3437.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3437 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3437 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3437 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3437 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3437 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3437 lpqOrder10Cert3437_semantic_valid) s

theorem lpqOrder10Cert3437_real_primal_bound (x : Fin lpqOrder10Cert3437.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3437 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3437 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3437 lpqOrder10Cert3437_valid x h

def lpqOrder10Cert3438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10060,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 3, 5, 1, 6, 7, 7, 1, 1, 1, 1, 3, 6, 6, 2, 7, 7, 0, 2, 2, 2, 3, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 3, 6, 6, 6, 7, 7, 0, 6, 0, 0, 3, 7, 7, 7, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 7, 7, 7, 9, 9, 0, 0, 3, 3, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3438_valid : lpqSparseCertificateCheck lpqOrder10Cert3438 = true := by
  decide +kernel

theorem lpqOrder10Cert3438_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3438 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3438_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3438.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3438 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3438 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3438 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3438 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3438 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3438 lpqOrder10Cert3438_semantic_valid) s

theorem lpqOrder10Cert3438_real_primal_bound (x : Fin lpqOrder10Cert3438.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3438 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3438 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3438 lpqOrder10Cert3438_valid x h

def lpqOrder10Cert3439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10070,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 1, 6, 6, 2, 7, 9, 9, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 6, 7, 4, 9, 0, 0, 0, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3439_valid : lpqSparseCertificateCheck lpqOrder10Cert3439 = true := by
  decide +kernel

theorem lpqOrder10Cert3439_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3439 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3439_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3439.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3439 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3439 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3439 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3439 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3439 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3439 lpqOrder10Cert3439_semantic_valid) s

theorem lpqOrder10Cert3439_real_primal_bound (x : Fin lpqOrder10Cert3439.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3439 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3439 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3439 lpqOrder10Cert3439_valid x h

def lpqOrder10Cert3440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10071,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 9, 5, 9, 9, 7, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3440_valid : lpqSparseCertificateCheck lpqOrder10Cert3440 = true := by
  decide +kernel

theorem lpqOrder10Cert3440_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3440 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3440_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3440.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3440 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3440 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3440 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3440 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3440 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3440 lpqOrder10Cert3440_semantic_valid) s

theorem lpqOrder10Cert3440_real_primal_bound (x : Fin lpqOrder10Cert3440.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3440 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3440 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3440 lpqOrder10Cert3440_valid x h

def lpqOrder10Cert3441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10073,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3441_valid : lpqSparseCertificateCheck lpqOrder10Cert3441 = true := by
  decide +kernel

theorem lpqOrder10Cert3441_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3441 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3441_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3441.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3441 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3441 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3441 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3441 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3441 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3441 lpqOrder10Cert3441_semantic_valid) s

theorem lpqOrder10Cert3441_real_primal_bound (x : Fin lpqOrder10Cert3441.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3441 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3441 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3441 lpqOrder10Cert3441_valid x h

def lpqOrder10Cert3442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10074,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 7, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 9, 7, 6, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3442_valid : lpqSparseCertificateCheck lpqOrder10Cert3442 = true := by
  decide +kernel

theorem lpqOrder10Cert3442_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3442 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3442_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3442.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3442 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3442 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3442 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3442 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3442 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3442 lpqOrder10Cert3442_semantic_valid) s

theorem lpqOrder10Cert3442_real_primal_bound (x : Fin lpqOrder10Cert3442.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3442 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3442 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3442 lpqOrder10Cert3442_valid x h

def lpqOrder10Cert3443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10075,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 1, 0, 1, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 7, 5, 1, 1, 0, 1, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3443_valid : lpqSparseCertificateCheck lpqOrder10Cert3443 = true := by
  decide +kernel

theorem lpqOrder10Cert3443_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3443 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3443_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3443.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3443 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3443 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3443 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3443 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3443 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3443 lpqOrder10Cert3443_semantic_valid) s

theorem lpqOrder10Cert3443_real_primal_bound (x : Fin lpqOrder10Cert3443.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3443 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3443 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3443 lpqOrder10Cert3443_valid x h

def lpqOrder10Cert3444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10076,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 3, 0, 0, 5, 1, 8, 8, 9, 1, 0, 3, 1, 1, 6, 8, 2, 8, 9, 0, 2, 3, 2, 0, 8, 8, 8, 3, 7, 0, 0, 3, 3, 3, 9, 9, 8, 7, 4, 0, 0, 4, 3, 4, 5, 5, 6, 8, 9, 5, 0, 3, 0, 0, 6, 5, 6, 8, 9, 0, 6, 3, 0, 0, 8, 8, 8, 7, 7, 0, 0, 7, 3, 3, 8, 8, 8, 8, 9, 0, 0, 3, 8, 0, 9, 9, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3444_valid : lpqSparseCertificateCheck lpqOrder10Cert3444 = true := by
  decide +kernel

theorem lpqOrder10Cert3444_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3444 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3444_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3444.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3444 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3444 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3444 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3444 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3444 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3444 lpqOrder10Cert3444_semantic_valid) s

theorem lpqOrder10Cert3444_real_primal_bound (x : Fin lpqOrder10Cert3444.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3444 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3444 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3444 lpqOrder10Cert3444_valid x h

def lpqOrder10Cert3445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10077,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 1, 0, 7, 7, 2, 6, 8, 0, 2, 2, 2, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 2, 8, 8, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 2, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 8, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3445_valid : lpqSparseCertificateCheck lpqOrder10Cert3445 = true := by
  decide +kernel

theorem lpqOrder10Cert3445_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3445 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3445_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3445.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3445 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3445 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3445 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3445 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3445 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3445 lpqOrder10Cert3445_semantic_valid) s

theorem lpqOrder10Cert3445_real_primal_bound (x : Fin lpqOrder10Cert3445.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3445 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3445 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3445 lpqOrder10Cert3445_valid x h

def lpqOrder10Cert3446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10080,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 8, 7, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 6, 6, 7, 4, 9, 0, 4, 0, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 6, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3446_valid : lpqSparseCertificateCheck lpqOrder10Cert3446 = true := by
  decide +kernel

theorem lpqOrder10Cert3446_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3446 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3446_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3446.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3446 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3446 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3446 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3446 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3446 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3446 lpqOrder10Cert3446_semantic_valid) s

theorem lpqOrder10Cert3446_real_primal_bound (x : Fin lpqOrder10Cert3446.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3446 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3446 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3446 lpqOrder10Cert3446_valid x h

def lpqOrder10Cert3447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10081,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 9, 0, 2, 0, 0, 1, 5, 1, 7, 9, 9, 1, 2, 1, 0, 1, 7, 7, 2, 6, 9, 0, 2, 2, 2, 3, 8, 9, 6, 3, 9, 0, 3, 2, 3, 3, 5, 9, 7, 9, 4, 1, 3, 1, 3, 4, 5, 5, 7, 8, 9, 5, 2, 0, 0, 1, 7, 7, 6, 6, 9, 0, 6, 2, 2, 3, 7, 7, 7, 8, 9, 0, 2, 7, 0, 1, 8, 5, 8, 8, 9, 0, 2, 0, 8, 3, 5, 9, 7, 9, 9, 1, 3, 1, 3, 9],
  demands := [(0, 4), (2, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3447_valid : lpqSparseCertificateCheck lpqOrder10Cert3447 = true := by
  decide +kernel

theorem lpqOrder10Cert3447_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3447 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3447_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3447.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3447 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3447 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3447 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3447 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3447 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3447 lpqOrder10Cert3447_semantic_valid) s

theorem lpqOrder10Cert3447_real_primal_bound (x : Fin lpqOrder10Cert3447.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3447 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3447 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3447 lpqOrder10Cert3447_valid x h

def lpqOrder10Cert3448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10082,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 1, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 7, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3448_valid : lpqSparseCertificateCheck lpqOrder10Cert3448 = true := by
  decide +kernel

theorem lpqOrder10Cert3448_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3448 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3448_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3448.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3448 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3448 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3448 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3448 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3448 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3448 lpqOrder10Cert3448_semantic_valid) s

theorem lpqOrder10Cert3448_real_primal_bound (x : Fin lpqOrder10Cert3448.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3448 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3448 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3448 lpqOrder10Cert3448_valid x h

def lpqOrder10Cert3449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10083,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 1, 0, 7, 7, 2, 6, 8, 0, 2, 2, 3, 3, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 8, 7, 8, 4, 0, 3, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 3, 3, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 5, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3449_valid : lpqSparseCertificateCheck lpqOrder10Cert3449 = true := by
  decide +kernel

theorem lpqOrder10Cert3449_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3449 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3449_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3449.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3449 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3449 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3449 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3449 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3449 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3449 lpqOrder10Cert3449_semantic_valid) s

theorem lpqOrder10Cert3449_real_primal_bound (x : Fin lpqOrder10Cert3449.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3449 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3449 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3449 lpqOrder10Cert3449_valid x h

def lpqOrder10Cert3450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10084,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 0, 1, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 6, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 2, 0, 1, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 1, 5, 9, 7, 9, 9, 1, 0, 1, 1, 9],
  demands := [(2, 4), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3450_valid : lpqSparseCertificateCheck lpqOrder10Cert3450 = true := by
  decide +kernel

theorem lpqOrder10Cert3450_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3450 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3450_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3450.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3450 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3450 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3450 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3450 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3450 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3450 lpqOrder10Cert3450_semantic_valid) s

theorem lpqOrder10Cert3450_real_primal_bound (x : Fin lpqOrder10Cert3450.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3450 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3450 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3450 lpqOrder10Cert3450_valid x h

def lpqOrder10Cert3451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10085,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 0, 0, 7, 7, 2, 6, 8, 0, 2, 2, 2, 3, 8, 7, 6, 3, 8, 0, 3, 2, 3, 3, 8, 5, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 2, 3, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(1, 3), (1, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3451_valid : lpqSparseCertificateCheck lpqOrder10Cert3451 = true := by
  decide +kernel

theorem lpqOrder10Cert3451_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3451 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3451_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3451.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3451 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3451 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3451 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3451 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3451 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3451 lpqOrder10Cert3451_semantic_valid) s

theorem lpqOrder10Cert3451_real_primal_bound (x : Fin lpqOrder10Cert3451.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3451 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3451 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3451 lpqOrder10Cert3451_valid x h

def lpqOrder10Cert3452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10086,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 1, 5, 1, 7, 9, 9, 1, 2, 1, 0, 1, 7, 7, 2, 6, 8, 0, 2, 2, 2, 3, 8, 9, 6, 3, 8, 0, 3, 2, 3, 3, 8, 9, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 1, 7, 7, 6, 6, 8, 0, 6, 2, 2, 3, 7, 7, 7, 8, 8, 0, 2, 7, 0, 1, 8, 5, 8, 8, 8, 0, 2, 0, 8, 3, 5, 9, 7, 9, 9, 1, 3, 1, 3, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3452_valid : lpqSparseCertificateCheck lpqOrder10Cert3452 = true := by
  decide +kernel

theorem lpqOrder10Cert3452_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3452 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3452_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3452.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3452 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3452 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3452 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3452 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3452 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3452 lpqOrder10Cert3452_semantic_valid) s

theorem lpqOrder10Cert3452_real_primal_bound (x : Fin lpqOrder10Cert3452.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3452 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3452 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3452 lpqOrder10Cert3452_valid x h

def lpqOrder10Cert3453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10087,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 1, 0, 7, 7, 2, 6, 8, 0, 2, 2, 2, 3, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 8, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 2, 3, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3453_valid : lpqSparseCertificateCheck lpqOrder10Cert3453 = true := by
  decide +kernel

theorem lpqOrder10Cert3453_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3453 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3453_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3453.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3453 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3453 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3453 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3453 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3453 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3453 lpqOrder10Cert3453_semantic_valid) s

theorem lpqOrder10Cert3453_real_primal_bound (x : Fin lpqOrder10Cert3453.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3453 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3453 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3453 lpqOrder10Cert3453_valid x h

def lpqOrder10Cert3454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10094,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 8, 9, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 0, 7, 9, 6, 7, 4, 9, 0, 4, 0, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 6, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3454_valid : lpqSparseCertificateCheck lpqOrder10Cert3454 = true := by
  decide +kernel

theorem lpqOrder10Cert3454_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3454 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3454_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3454.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3454 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3454 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3454 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3454 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3454 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3454 lpqOrder10Cert3454_semantic_valid) s

theorem lpqOrder10Cert3454_real_primal_bound (x : Fin lpqOrder10Cert3454.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3454 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3454 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3454 lpqOrder10Cert3454_valid x h

def lpqOrder10Cert3455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10095,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 9, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 7, 0, 3, 2, 3, 2, 7, 9, 7, 8, 4, 0, 2, 4, 0, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 7, 0, 2, 0, 8, 0, 9, 9, 9, 8, 9, 0, 2, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3455_valid : lpqSparseCertificateCheck lpqOrder10Cert3455 = true := by
  decide +kernel

theorem lpqOrder10Cert3455_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3455 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3455_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3455.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3455 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3455 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3455 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3455 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3455 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3455 lpqOrder10Cert3455_semantic_valid) s

theorem lpqOrder10Cert3455_real_primal_bound (x : Fin lpqOrder10Cert3455.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3455 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3455 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3455 lpqOrder10Cert3455_valid x h

end Erdos23
