module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0432 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1139,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 3, 2, 2, 1, 1, 3, 0, 3, 4, 4, 1, 1, 2, 2, 2, 3, 0, 1, 1, 2, 2, 1, 1, 3, 4, 1, 0, 2, 3, 3, 2, 2, 3, 4, 1, 2, 0, 3, 3, 2, 2, 2, 1, 2, 3, 3, 0, 2, 1, 1, 2, 1, 2, 3, 3, 2, 0, 1, 1, 1, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 5, 7, 2, 2, 7, 7, 0, 0, 7, 1, 7, 2, 2, 1, 1, 5, 5, 7, 5, 2, 2, 2, 7, 7, 2, 2, 7, 5, 3, 3, 2, 7, 7, 2, 2, 7, 5, 4, 2, 4, 7, 7, 2, 2, 7, 5, 7, 2, 2, 5, 1, 5, 5, 7, 6, 7, 2, 2, 1, 6, 6, 6, 7, 5, 7, 2, 2, 7, 7, 7, 0, 8, 5, 8, 2, 2, 8, 8, 0, 8],
  demands := [(1, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0432_valid : lpqSparseCertificateCheck lpqK7Order9Cert0432 = true := by
  decide +kernel

theorem lpqK7Order9Cert0432_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0432 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0432_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0432.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0432 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0432 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0432 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0432 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0432 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0432 lpqK7Order9Cert0432_semantic_valid) s

theorem lpqK7Order9Cert0432_real_primal_bound (x : Fin lpqK7Order9Cert0432.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0432 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0432 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0432 lpqK7Order9Cert0432_valid x h

def lpqK7Order9Cert0433 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1140,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 2, 2, 1, 1, 2, 0, 1, 2, 3, 4, 4, 1, 1, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 4, 3, 2, 1, 0, 2, 3, 3, 2, 4, 3, 2, 1, 2, 0, 3, 3, 1, 1, 2, 1, 2, 3, 3, 0, 2, 1, 1, 2, 1, 2, 3, 3, 2, 0],
  parents := [0, 7, 3, 4, 0, 4, 4, 0, 0, 7, 1, 1, 2, 3, 4, 4, 1, 1, 7, 2, 2, 2, 3, 4, 4, 1, 1, 4, 2, 3, 3, 3, 4, 4, 3, 3, 4, 7, 3, 4, 4, 4, 4, 0, 0, 4, 7, 3, 4, 5, 5, 4, 0, 0, 4, 7, 3, 4, 6, 4, 6, 0, 0, 7, 7, 1, 7, 0, 4, 4, 7, 0, 8, 8, 1, 8, 0, 4, 4, 0, 8],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0433_valid : lpqSparseCertificateCheck lpqK7Order9Cert0433 = true := by
  decide +kernel

theorem lpqK7Order9Cert0433_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0433 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0433_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0433.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0433 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0433 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0433 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0433 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0433 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0433 lpqK7Order9Cert0433_semantic_valid) s

theorem lpqK7Order9Cert0433_real_primal_bound (x : Fin lpqK7Order9Cert0433.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0433 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0433 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0433 lpqK7Order9Cert0433_valid x h

def lpqK7Order9Cert0434 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1141,
  edges := [(0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 3, 2, 2, 1, 1, 3, 0, 1, 2, 2, 1, 1, 2, 2, 2, 1, 0, 1, 1, 2, 2, 1, 1, 3, 2, 1, 0, 2, 3, 3, 2, 2, 3, 2, 1, 2, 0, 3, 3, 2, 2, 2, 1, 2, 3, 3, 0, 2, 1, 1, 2, 1, 2, 3, 3, 2, 0, 1, 1, 1, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 2, 7, 2, 2, 7, 7, 0, 0, 7, 1, 1, 2, 2, 1, 1, 2, 2, 7, 2, 2, 2, 2, 1, 1, 2, 2, 7, 2, 3, 3, 2, 1, 1, 2, 2, 7, 2, 4, 2, 4, 1, 1, 2, 2, 7, 5, 1, 2, 2, 5, 1, 5, 5, 7, 6, 1, 2, 2, 1, 6, 6, 6, 7, 2, 7, 2, 2, 7, 7, 7, 0, 8, 2, 8, 2, 2, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0434_valid : lpqSparseCertificateCheck lpqK7Order9Cert0434 = true := by
  decide +kernel

theorem lpqK7Order9Cert0434_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0434 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0434_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0434.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0434 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0434 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0434 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0434 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0434 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0434 lpqK7Order9Cert0434_semantic_valid) s

theorem lpqK7Order9Cert0434_real_primal_bound (x : Fin lpqK7Order9Cert0434.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0434 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0434 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0434 lpqK7Order9Cert0434_valid x h

def lpqK7Order9Cert0435 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1144,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 3, 2, 2, 1, 1, 3, 0, 4, 3, 2, 3, 1, 2, 2, 3, 4, 0, 3, 4, 1, 3, 2, 2, 2, 3, 3, 0, 1, 2, 2, 1, 1, 3, 2, 4, 1, 0, 3, 1, 2, 2, 2, 3, 1, 2, 3, 0, 2, 1, 1, 2, 1, 3, 2, 1, 2, 0, 1, 1, 1, 2, 2, 1, 2, 1, 1, 0, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 6, 5, 7, 3, 7, 7, 0, 0, 7, 1, 5, 4, 6, 7, 1, 6, 6, 7, 6, 2, 7, 3, 2, 7, 5, 5, 7, 6, 5, 3, 3, 7, 4, 3, 3, 7, 6, 5, 4, 4, 7, 4, 3, 3, 7, 6, 5, 7, 3, 5, 7, 5, 5, 7, 6, 5, 4, 6, 7, 6, 6, 6, 7, 6, 5, 7, 3, 7, 7, 7, 0, 8, 6, 5, 8, 3, 8, 8, 0, 8],
  demands := [(1, 2), (2, 4)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0435_valid : lpqSparseCertificateCheck lpqK7Order9Cert0435 = true := by
  decide +kernel

theorem lpqK7Order9Cert0435_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0435 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0435_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0435.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0435 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0435 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0435 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0435 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0435 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0435 lpqK7Order9Cert0435_semantic_valid) s

theorem lpqK7Order9Cert0435_real_primal_bound (x : Fin lpqK7Order9Cert0435.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0435 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0435 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0435 lpqK7Order9Cert0435_valid x h

def lpqK7Order9Cert0436 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1145,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 8), (3, 4), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 3, 4, 2, 1, 3, 0, 3, 3, 2, 2, 1, 1, 2, 2, 3, 0, 2, 3, 1, 2, 2, 1, 2, 3, 2, 0, 1, 3, 2, 2, 1, 3, 2, 3, 1, 0, 2, 1, 1, 2, 3, 2, 1, 3, 2, 0, 1, 1, 2, 4, 1, 2, 2, 1, 1, 0, 2, 3, 2, 1, 2, 2, 1, 1, 2, 0, 1, 1, 2, 1, 1, 2, 2, 3, 1, 0],
  parents := [0, 7, 8, 8, 3, 2, 5, 8, 0, 8, 1, 5, 4, 6, 6, 1, 1, 7, 8, 6, 2, 8, 6, 2, 5, 5, 2, 8, 6, 8, 3, 3, 6, 4, 4, 3, 8, 6, 8, 4, 4, 6, 4, 4, 3, 8, 6, 5, 8, 6, 5, 5, 5, 2, 8, 6, 5, 4, 6, 6, 6, 1, 7, 8, 7, 5, 4, 7, 7, 1, 7, 7, 8, 7, 8, 8, 3, 2, 5, 8, 8],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0436_valid : lpqSparseCertificateCheck lpqK7Order9Cert0436 = true := by
  decide +kernel

theorem lpqK7Order9Cert0436_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0436 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0436_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0436.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0436 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0436 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0436 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0436 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0436 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0436 lpqK7Order9Cert0436_semantic_valid) s

theorem lpqK7Order9Cert0436_real_primal_bound (x : Fin lpqK7Order9Cert0436.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0436 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0436 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0436 lpqK7Order9Cert0436_valid x h

def lpqK7Order9Cert0437 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1146,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 3, 2, 1, 1, 3, 0, 3, 3, 2, 2, 1, 2, 2, 2, 3, 0, 2, 3, 1, 2, 1, 1, 2, 3, 2, 0, 1, 3, 2, 1, 1, 3, 2, 3, 1, 0, 2, 1, 2, 2, 3, 2, 1, 3, 2, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 1, 1, 2, 1, 1, 2, 2, 1, 0, 2, 1, 2, 1, 1, 2, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 3, 2, 7, 0, 0, 7, 1, 5, 4, 6, 6, 1, 6, 6, 7, 6, 2, 7, 6, 2, 5, 2, 2, 7, 6, 7, 3, 3, 6, 4, 3, 3, 7, 6, 7, 4, 4, 6, 4, 3, 3, 7, 6, 5, 7, 6, 5, 5, 2, 2, 7, 6, 5, 4, 6, 6, 6, 6, 6, 7, 6, 7, 7, 3, 2, 7, 7, 0, 8, 6, 8, 8, 3, 2, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0437_valid : lpqSparseCertificateCheck lpqK7Order9Cert0437 = true := by
  decide +kernel

theorem lpqK7Order9Cert0437_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0437 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0437_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0437.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0437 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0437 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0437 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0437 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0437 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0437 lpqK7Order9Cert0437_semantic_valid) s

theorem lpqK7Order9Cert0437_real_primal_bound (x : Fin lpqK7Order9Cert0437.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0437 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0437 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0437 lpqK7Order9Cert0437_valid x h

def lpqK7Order9Cert0438 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1148,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 3, 3, 3, 0, 4, 3, 3, 1, 2, 2, 2, 3, 4, 0, 3, 1, 3, 2, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 1, 2, 3, 1, 2, 0, 2, 1, 1, 1, 2, 1, 3, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 3, 2, 2, 1, 1, 1, 2, 0, 2, 3, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 5, 4, 6, 6, 6, 0, 3, 3, 6, 1, 4, 6, 6, 1, 5, 5, 5, 6, 5, 2, 6, 2, 6, 4, 4, 4, 6, 5, 4, 3, 6, 6, 3, 3, 3, 6, 5, 4, 6, 4, 6, 4, 4, 4, 6, 5, 4, 6, 6, 5, 5, 5, 5, 6, 5, 4, 6, 6, 6, 6, 3, 3, 6, 5, 4, 7, 7, 7, 3, 7, 3, 6, 5, 4, 8, 8, 8, 3, 3, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0438_valid : lpqSparseCertificateCheck lpqK7Order9Cert0438 = true := by
  decide +kernel

theorem lpqK7Order9Cert0438_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0438 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0438_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0438.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0438 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0438 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0438 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0438 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0438 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0438 lpqK7Order9Cert0438_semantic_valid) s

theorem lpqK7Order9Cert0438_real_primal_bound (x : Fin lpqK7Order9Cert0438.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0438 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0438 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0438 lpqK7Order9Cert0438_valid x h

def lpqK7Order9Cert0439 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1150,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 3, 2, 2, 1, 1, 3, 0, 4, 3, 2, 3, 1, 2, 2, 3, 4, 0, 3, 2, 1, 3, 2, 2, 2, 3, 3, 0, 1, 2, 2, 1, 1, 3, 2, 2, 1, 0, 1, 1, 2, 2, 2, 3, 1, 2, 1, 0, 2, 1, 1, 2, 1, 3, 2, 1, 2, 0, 1, 1, 1, 2, 2, 1, 2, 1, 1, 0, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 6, 5, 7, 3, 7, 7, 0, 0, 7, 1, 5, 4, 6, 4, 1, 6, 6, 7, 6, 2, 4, 5, 2, 4, 5, 5, 7, 6, 5, 3, 3, 4, 4, 3, 3, 7, 6, 5, 4, 4, 4, 4, 3, 3, 7, 6, 5, 4, 5, 5, 4, 5, 5, 7, 6, 5, 4, 6, 4, 6, 6, 6, 7, 6, 5, 7, 3, 7, 7, 7, 0, 8, 6, 5, 8, 3, 8, 8, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0439_valid : lpqSparseCertificateCheck lpqK7Order9Cert0439 = true := by
  decide +kernel

theorem lpqK7Order9Cert0439_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0439 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0439_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0439.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0439 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0439 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0439 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0439 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0439 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0439 lpqK7Order9Cert0439_semantic_valid) s

theorem lpqK7Order9Cert0439_real_primal_bound (x : Fin lpqK7Order9Cert0439.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0439 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0439 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0439 lpqK7Order9Cert0439_valid x h

def lpqK7Order9Cert0440 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1151,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 3, 2, 1, 1, 3, 0, 3, 2, 3, 2, 1, 2, 2, 2, 3, 0, 3, 2, 1, 2, 1, 1, 3, 2, 3, 0, 1, 2, 1, 2, 2, 2, 3, 2, 1, 0, 1, 2, 1, 1, 3, 2, 1, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 4, 7, 2, 7, 0, 0, 7, 1, 5, 6, 3, 6, 1, 6, 6, 7, 6, 2, 4, 5, 2, 5, 2, 2, 7, 6, 5, 3, 3, 4, 3, 4, 4, 7, 6, 5, 4, 4, 4, 3, 4, 4, 7, 6, 5, 4, 5, 5, 5, 2, 2, 7, 6, 5, 6, 3, 6, 6, 6, 6, 7, 6, 7, 4, 7, 2, 7, 7, 0, 8, 6, 8, 4, 8, 2, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0440_valid : lpqSparseCertificateCheck lpqK7Order9Cert0440 = true := by
  decide +kernel

theorem lpqK7Order9Cert0440_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0440 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0440_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0440.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0440 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0440 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0440 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0440 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0440 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0440 lpqK7Order9Cert0440_semantic_valid) s

theorem lpqK7Order9Cert0440_real_primal_bound (x : Fin lpqK7Order9Cert0440.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0440 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0440 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0440 lpqK7Order9Cert0440_valid x h

def lpqK7Order9Cert0441 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1152,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 3, 2, 2, 1, 1, 3, 0, 2, 3, 4, 3, 1, 2, 2, 3, 2, 0, 3, 2, 1, 1, 2, 2, 2, 3, 3, 0, 1, 2, 2, 1, 1, 3, 4, 2, 1, 0, 1, 3, 2, 2, 2, 3, 1, 2, 1, 0, 2, 1, 1, 2, 1, 1, 2, 3, 2, 0, 1, 1, 1, 2, 2, 1, 2, 1, 1, 0, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 6, 5, 7, 3, 7, 7, 0, 0, 7, 1, 6, 7, 5, 2, 1, 6, 6, 7, 6, 2, 4, 5, 2, 2, 5, 5, 7, 6, 5, 3, 3, 4, 7, 3, 3, 7, 6, 5, 4, 4, 4, 7, 3, 3, 7, 6, 5, 4, 5, 5, 2, 5, 5, 7, 6, 6, 7, 5, 2, 6, 6, 6, 7, 6, 5, 7, 3, 7, 7, 7, 0, 8, 6, 5, 8, 3, 8, 8, 0, 8],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0441_valid : lpqSparseCertificateCheck lpqK7Order9Cert0441 = true := by
  decide +kernel

theorem lpqK7Order9Cert0441_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0441 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0441_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0441.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0441 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0441 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0441 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0441 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0441 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0441 lpqK7Order9Cert0441_semantic_valid) s

theorem lpqK7Order9Cert0441_real_primal_bound (x : Fin lpqK7Order9Cert0441.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0441 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0441 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0441 lpqK7Order9Cert0441_valid x h

def lpqK7Order9Cert0442 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1153,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 3, 3, 1, 1, 2, 0, 2, 3, 2, 1, 1, 1, 1, 2, 2, 0, 1, 2, 3, 3, 1, 1, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 3, 1, 3, 2, 1, 0, 2, 2, 2, 3, 1, 3, 2, 1, 2, 0, 2, 2, 1, 1, 1, 2, 1, 2, 2, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 2, 7, 1, 1, 0, 0, 7, 1, 7, 4, 5, 1, 1, 1, 1, 7, 7, 2, 2, 3, 4, 4, 2, 2, 7, 7, 3, 3, 3, 4, 4, 2, 2, 7, 5, 3, 4, 4, 4, 4, 4, 4, 7, 5, 7, 4, 5, 5, 1, 1, 1, 7, 6, 7, 4, 6, 1, 6, 1, 1, 7, 7, 7, 2, 7, 1, 1, 7, 0, 8, 8, 8, 2, 8, 1, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0442_valid : lpqSparseCertificateCheck lpqK7Order9Cert0442 = true := by
  decide +kernel

theorem lpqK7Order9Cert0442_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0442 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0442_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0442.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0442 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0442 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0442 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0442 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0442 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0442 lpqK7Order9Cert0442_semantic_valid) s

theorem lpqK7Order9Cert0442_real_primal_bound (x : Fin lpqK7Order9Cert0442.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0442 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0442 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0442 lpqK7Order9Cert0442_valid x h

def lpqK7Order9Cert0443 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1154,
  edges := [(0, 5), (0, 6), (1, 4), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 5, 5, 2, 0, 0, 2, 2, 6, 1, 4, 4, 1, 2, 1, 1, 1, 5, 4, 2, 4, 2, 2, 1, 2, 2, 5, 4, 4, 3, 3, 3, 3, 1, 1, 6, 4, 4, 4, 4, 2, 1, 1, 1, 5, 6, 5, 5, 2, 5, 0, 2, 2, 6, 6, 5, 6, 1, 0, 6, 1, 1, 6, 7, 7, 4, 1, 2, 1, 7, 1, 6, 8, 8, 4, 1, 2, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0443_valid : lpqSparseCertificateCheck lpqK7Order9Cert0443 = true := by
  decide +kernel

theorem lpqK7Order9Cert0443_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0443 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0443_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0443.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0443 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0443 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0443 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0443 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0443 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0443 lpqK7Order9Cert0443_semantic_valid) s

theorem lpqK7Order9Cert0443_real_primal_bound (x : Fin lpqK7Order9Cert0443.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0443 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0443 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0443 lpqK7Order9Cert0443_valid x h

def lpqK7Order9Cert0444 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1155,
  edges := [(0, 4), (0, 6), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 2, 1, 3, 3, 2, 0, 2, 1, 3, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 1, 3, 3, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2, 3, 1, 3, 2, 2, 1, 2, 0, 2, 3, 1, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 6, 4, 2, 0, 4, 0, 5, 5, 6, 1, 3, 1, 2, 3, 1, 1, 1, 4, 3, 2, 2, 2, 3, 2, 1, 1, 6, 3, 3, 3, 2, 3, 1, 1, 1, 4, 6, 4, 2, 4, 4, 0, 5, 5, 4, 3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 0, 6, 6, 1, 1, 6, 7, 3, 1, 5, 7, 1, 7, 1, 6, 8, 3, 1, 5, 8, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0444_valid : lpqSparseCertificateCheck lpqK7Order9Cert0444 = true := by
  decide +kernel

theorem lpqK7Order9Cert0444_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0444 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0444_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0444.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0444 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0444 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0444 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0444 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0444 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0444 lpqK7Order9Cert0444_semantic_valid) s

theorem lpqK7Order9Cert0444_real_primal_bound (x : Fin lpqK7Order9Cert0444.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0444 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0444 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0444 lpqK7Order9Cert0444_valid x h

def lpqK7Order9Cert0445 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1156,
  edges := [(0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 2, 2, 1, 1, 2, 0, 1, 3, 3, 2, 2, 1, 1, 3, 1, 0, 2, 2, 1, 1, 2, 2, 3, 3, 2, 0, 2, 1, 1, 2, 2, 3, 3, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2, 2, 2, 1, 1, 0, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 1, 5, 5, 7, 7, 0, 0, 7, 1, 1, 5, 5, 2, 2, 1, 1, 7, 2, 2, 5, 5, 2, 2, 1, 1, 7, 2, 5, 3, 5, 3, 3, 5, 5, 7, 2, 5, 5, 4, 4, 4, 5, 5, 7, 2, 5, 5, 5, 5, 2, 5, 5, 7, 2, 6, 6, 6, 2, 6, 6, 6, 7, 7, 1, 5, 5, 7, 7, 7, 0, 8, 8, 1, 5, 5, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0445_valid : lpqSparseCertificateCheck lpqK7Order9Cert0445 = true := by
  decide +kernel

theorem lpqK7Order9Cert0445_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0445 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0445_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0445.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0445 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0445 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0445 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0445 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0445 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0445 lpqK7Order9Cert0445_semantic_valid) s

theorem lpqK7Order9Cert0445_real_primal_bound (x : Fin lpqK7Order9Cert0445.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0445 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0445 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0445 lpqK7Order9Cert0445_valid x h

def lpqK7Order9Cert0446 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1166,
  edges := [(0, 7), (0, 8), (1, 6), (2, 4), (3, 5), (3, 7), (3, 8), (4, 5), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 5, 2, 4, 3, 2, 1, 1, 3, 0, 4, 3, 3, 2, 1, 2, 2, 5, 4, 0, 3, 1, 2, 3, 4, 4, 2, 3, 3, 0, 2, 1, 2, 1, 1, 4, 3, 1, 2, 0, 1, 2, 3, 3, 3, 2, 2, 1, 1, 0, 1, 2, 2, 2, 1, 3, 2, 2, 1, 0, 1, 1, 1, 2, 4, 1, 3, 2, 1, 0, 2, 1, 2, 4, 1, 3, 2, 1, 2, 0],
  parents := [0, 6, 4, 7, 5, 3, 7, 0, 0, 7, 1, 4, 5, 5, 6, 1, 6, 6, 7, 6, 2, 5, 2, 4, 5, 3, 3, 7, 6, 4, 3, 5, 3, 5, 3, 3, 7, 6, 4, 5, 4, 4, 5, 3, 3, 7, 6, 4, 5, 5, 5, 5, 3, 3, 7, 6, 4, 5, 5, 6, 6, 6, 6, 7, 6, 4, 7, 5, 3, 7, 7, 0, 8, 6, 4, 8, 5, 3, 8, 0, 8],
  demands := [(0, 4), (1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0446_valid : lpqSparseCertificateCheck lpqK7Order9Cert0446 = true := by
  decide +kernel

theorem lpqK7Order9Cert0446_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0446 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0446_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0446.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0446 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0446 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0446 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0446 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0446 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0446 lpqK7Order9Cert0446_semantic_valid) s

theorem lpqK7Order9Cert0446_real_primal_bound (x : Fin lpqK7Order9Cert0446.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0446 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0446 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0446 lpqK7Order9Cert0446_valid x h

def lpqK7Order9Cert0447 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1167,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 4, 3, 2, 1, 1, 3, 0, 3, 2, 3, 4, 1, 2, 2, 2, 3, 0, 3, 2, 1, 2, 1, 1, 3, 2, 3, 0, 1, 2, 1, 2, 2, 4, 3, 2, 1, 0, 1, 2, 3, 3, 3, 4, 1, 2, 1, 0, 3, 2, 2, 2, 1, 2, 1, 2, 3, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 0],
  parents := [0, 6, 7, 6, 5, 2, 7, 0, 0, 7, 1, 7, 6, 3, 4, 1, 6, 6, 7, 6, 2, 4, 5, 2, 7, 2, 2, 7, 6, 5, 3, 3, 4, 3, 6, 6, 7, 6, 5, 4, 4, 4, 3, 6, 6, 7, 6, 5, 4, 5, 5, 7, 2, 2, 7, 6, 7, 6, 3, 4, 6, 6, 6, 7, 6, 7, 6, 5, 2, 7, 7, 0, 8, 6, 8, 6, 5, 2, 8, 0, 8],
  demands := [(0, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0447_valid : lpqSparseCertificateCheck lpqK7Order9Cert0447 = true := by
  decide +kernel

theorem lpqK7Order9Cert0447_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0447 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0447_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0447.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0447 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0447 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0447 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0447 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0447 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0447 lpqK7Order9Cert0447_semantic_valid) s

theorem lpqK7Order9Cert0447_real_primal_bound (x : Fin lpqK7Order9Cert0447.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0447 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0447 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0447 lpqK7Order9Cert0447_valid x h

def lpqK7Order9Cert0448 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1168,
  edges := [(0, 8), (1, 4), (1, 8), (2, 3), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 3, 2, 2, 3, 1, 2, 0, 4, 3, 1, 2, 2, 3, 1, 4, 4, 0, 1, 3, 2, 2, 1, 3, 3, 3, 1, 0, 4, 3, 1, 2, 2, 3, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 3, 3, 1, 2, 2, 1, 1, 0, 2, 1, 1, 3, 2, 2, 1, 1, 2, 0],
  parents := [0, 8, 7, 6, 1, 8, 8, 5, 0, 8, 1, 7, 6, 1, 4, 8, 5, 1, 8, 8, 2, 2, 5, 7, 3, 2, 6, 8, 8, 3, 3, 5, 7, 3, 2, 6, 8, 4, 7, 6, 4, 4, 8, 5, 1, 8, 4, 7, 2, 5, 5, 7, 5, 5, 8, 8, 3, 6, 5, 7, 6, 6, 6, 8, 4, 7, 2, 5, 7, 7, 7, 5, 8, 8, 7, 6, 1, 8, 8, 5, 8],
  demands := [(0, 2), (1, 2), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(102, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0448_valid : lpqSparseCertificateCheck lpqK7Order9Cert0448 = true := by
  decide +kernel

theorem lpqK7Order9Cert0448_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0448 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0448_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0448.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0448 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0448 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0448 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0448 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0448 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0448 lpqK7Order9Cert0448_semantic_valid) s

theorem lpqK7Order9Cert0448_real_primal_bound (x : Fin lpqK7Order9Cert0448.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0448 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0448 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0448 lpqK7Order9Cert0448_valid x h

def lpqK7Order9Cert0449 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1169,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 4, 3, 2, 1, 1, 3, 0, 3, 2, 3, 2, 1, 2, 2, 2, 3, 0, 3, 2, 1, 2, 1, 1, 3, 2, 3, 0, 1, 2, 1, 2, 2, 4, 3, 2, 1, 0, 1, 2, 3, 3, 3, 2, 1, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 0],
  parents := [0, 6, 7, 6, 5, 2, 7, 0, 0, 7, 1, 5, 6, 3, 6, 1, 6, 6, 7, 6, 2, 4, 5, 2, 5, 2, 2, 7, 6, 5, 3, 3, 4, 3, 6, 6, 7, 6, 5, 4, 4, 4, 3, 6, 6, 7, 6, 5, 4, 5, 5, 5, 2, 2, 7, 6, 5, 6, 3, 6, 6, 6, 6, 7, 6, 7, 6, 5, 2, 7, 7, 0, 8, 6, 8, 6, 5, 2, 8, 0, 8],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0449_valid : lpqSparseCertificateCheck lpqK7Order9Cert0449 = true := by
  decide +kernel

theorem lpqK7Order9Cert0449_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0449 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0449_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0449.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0449 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0449 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0449 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0449 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0449 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0449 lpqK7Order9Cert0449_semantic_valid) s

theorem lpqK7Order9Cert0449_real_primal_bound (x : Fin lpqK7Order9Cert0449.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0449 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0449 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0449 lpqK7Order9Cert0449_valid x h

def lpqK7Order9Cert0450 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1175,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 5), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 4, 3, 2, 1, 3, 3, 3, 0, 3, 3, 2, 1, 2, 4, 4, 2, 3, 0, 2, 3, 2, 1, 1, 1, 4, 3, 2, 0, 1, 2, 3, 1, 1, 3, 2, 3, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 3, 3, 1, 2, 1, 3, 2, 1, 0, 2, 2, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 4, 1, 1, 2, 3, 2, 2, 0],
  parents := [0, 5, 6, 7, 5, 6, 0, 2, 2, 6, 1, 6, 4, 5, 1, 5, 3, 3, 6, 5, 2, 7, 5, 6, 2, 2, 2, 6, 5, 7, 3, 3, 4, 5, 3, 3, 6, 5, 7, 4, 4, 4, 5, 3, 3, 6, 5, 6, 4, 5, 5, 5, 3, 3, 6, 5, 6, 7, 5, 6, 6, 2, 2, 6, 5, 7, 7, 3, 6, 2, 7, 2, 6, 5, 8, 8, 3, 6, 2, 2, 8],
  demands := [(0, 3), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0450_valid : lpqSparseCertificateCheck lpqK7Order9Cert0450 = true := by
  decide +kernel

theorem lpqK7Order9Cert0450_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0450 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0450_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0450.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0450 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0450 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0450 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0450 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0450 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0450 lpqK7Order9Cert0450_semantic_valid) s

theorem lpqK7Order9Cert0450_real_primal_bound (x : Fin lpqK7Order9Cert0450.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0450 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0450 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0450 lpqK7Order9Cert0450_valid x h

def lpqK7Order9Cert0451 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1177,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 3, 3, 1, 1, 4, 0, 3, 2, 2, 1, 1, 3, 3, 3, 3, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 1, 1, 3, 1, 2, 1, 1, 0, 2, 2, 2, 3, 1, 2, 1, 1, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 4, 7, 7, 3, 3, 0, 0, 7, 1, 4, 5, 5, 1, 1, 3, 3, 7, 5, 2, 5, 2, 4, 4, 4, 4, 7, 5, 4, 3, 5, 3, 3, 3, 3, 7, 5, 4, 5, 4, 4, 4, 4, 4, 7, 5, 4, 5, 5, 5, 1, 3, 3, 7, 6, 4, 6, 6, 1, 6, 3, 3, 7, 5, 4, 7, 7, 3, 3, 7, 0, 8, 5, 4, 8, 8, 3, 3, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0451_valid : lpqSparseCertificateCheck lpqK7Order9Cert0451 = true := by
  decide +kernel

theorem lpqK7Order9Cert0451_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0451 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0451_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0451.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0451 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0451 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0451 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0451 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0451 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0451 lpqK7Order9Cert0451_semantic_valid) s

theorem lpqK7Order9Cert0451_real_primal_bound (x : Fin lpqK7Order9Cert0451.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0451 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0451 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0451 lpqK7Order9Cert0451_valid x h

def lpqK7Order9Cert0452 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1178,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 3, 2, 3, 2, 4, 1, 1, 5, 0, 6, 3, 2, 5, 1, 4, 4, 3, 6, 0, 3, 4, 1, 5, 2, 2, 2, 3, 3, 0, 1, 2, 2, 1, 1, 3, 2, 4, 1, 0, 3, 1, 2, 2, 2, 5, 1, 2, 3, 0, 4, 1, 1, 4, 1, 5, 2, 1, 4, 0, 3, 3, 1, 4, 2, 1, 2, 1, 3, 0, 2, 1, 4, 2, 1, 2, 1, 3, 2, 0],
  parents := [0, 6, 5, 7, 3, 7, 4, 0, 0, 7, 1, 5, 4, 6, 7, 1, 3, 3, 7, 6, 2, 7, 3, 2, 4, 5, 5, 7, 6, 5, 3, 3, 7, 4, 3, 3, 7, 6, 5, 4, 4, 7, 4, 3, 3, 7, 6, 5, 7, 3, 5, 4, 5, 5, 7, 6, 5, 4, 6, 7, 6, 3, 3, 7, 6, 5, 7, 3, 7, 4, 7, 0, 8, 6, 5, 8, 3, 8, 4, 0, 8],
  demands := [(0, 6), (1, 2), (1, 7), (1, 8), (2, 4), (5, 6)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0452_valid : lpqSparseCertificateCheck lpqK7Order9Cert0452 = true := by
  decide +kernel

theorem lpqK7Order9Cert0452_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0452 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0452_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0452.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0452 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0452 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0452 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0452 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0452 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0452 lpqK7Order9Cert0452_semantic_valid) s

theorem lpqK7Order9Cert0452_real_primal_bound (x : Fin lpqK7Order9Cert0452.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0452 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0452 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0452 lpqK7Order9Cert0452_valid x h

def lpqK7Order9Cert0453 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1179,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 3, 3, 1, 1, 4, 0, 5, 2, 4, 1, 1, 3, 3, 3, 5, 0, 3, 1, 4, 4, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 4, 1, 2, 0, 3, 3, 1, 1, 3, 1, 4, 1, 3, 0, 2, 2, 2, 3, 1, 4, 1, 3, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 4, 7, 7, 3, 3, 0, 0, 7, 1, 4, 5, 7, 1, 1, 3, 3, 7, 5, 2, 7, 2, 3, 3, 4, 4, 7, 5, 4, 3, 7, 3, 3, 3, 3, 7, 5, 4, 7, 4, 3, 3, 4, 4, 7, 5, 4, 5, 7, 5, 1, 3, 3, 7, 6, 4, 6, 7, 1, 6, 3, 3, 7, 5, 4, 7, 7, 3, 3, 7, 0, 8, 5, 4, 8, 8, 3, 3, 0, 8],
  demands := [(0, 1), (1, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0453_valid : lpqSparseCertificateCheck lpqK7Order9Cert0453 = true := by
  decide +kernel

theorem lpqK7Order9Cert0453_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0453 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0453_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0453.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0453 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0453 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0453 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0453 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0453 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0453 lpqK7Order9Cert0453_semantic_valid) s

theorem lpqK7Order9Cert0453_real_primal_bound (x : Fin lpqK7Order9Cert0453.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0453 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0453 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0453 lpqK7Order9Cert0453_valid x h

def lpqK7Order9Cert0454 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1181,
  edges := [(0, 7), (0, 8), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 3, 2, 3, 4, 2, 1, 1, 5, 0, 2, 5, 4, 1, 3, 4, 4, 3, 2, 0, 3, 2, 1, 1, 2, 2, 2, 5, 3, 0, 1, 4, 2, 1, 1, 3, 4, 2, 1, 0, 3, 1, 2, 2, 4, 1, 1, 4, 3, 0, 2, 3, 3, 2, 3, 1, 2, 1, 2, 0, 1, 1, 1, 4, 2, 1, 2, 3, 1, 0, 2, 1, 4, 2, 1, 2, 3, 1, 2, 0],
  parents := [0, 5, 6, 7, 3, 2, 7, 0, 0, 7, 1, 5, 4, 6, 1, 2, 6, 6, 7, 5, 2, 4, 6, 2, 2, 6, 6, 7, 5, 6, 3, 3, 2, 4, 3, 3, 7, 5, 6, 4, 4, 2, 4, 3, 3, 7, 5, 5, 4, 6, 5, 2, 6, 6, 7, 5, 6, 4, 6, 2, 6, 6, 6, 7, 5, 6, 7, 3, 2, 7, 7, 0, 8, 5, 6, 8, 3, 2, 8, 0, 8],
  demands := [(0, 5), (1, 4), (1, 7), (1, 8), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(19, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0454_valid : lpqSparseCertificateCheck lpqK7Order9Cert0454 = true := by
  decide +kernel

theorem lpqK7Order9Cert0454_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0454 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0454_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0454.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0454 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0454 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0454 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0454 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0454 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0454 lpqK7Order9Cert0454_semantic_valid) s

theorem lpqK7Order9Cert0454_real_primal_bound (x : Fin lpqK7Order9Cert0454.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0454 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0454 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0454 lpqK7Order9Cert0454_valid x h

def lpqK7Order9Cert0455 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1182,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 3, 5, 5, 1, 1, 6, 0, 4, 2, 3, 1, 1, 5, 5, 2, 4, 0, 2, 1, 3, 3, 1, 1, 4, 2, 2, 0, 1, 1, 1, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 5, 1, 3, 1, 2, 0, 2, 4, 4, 5, 1, 3, 1, 2, 2, 0, 4, 4, 1, 5, 1, 3, 2, 4, 4, 0, 2, 1, 5, 1, 3, 2, 4, 4, 2, 0],
  parents := [0, 5, 7, 4, 2, 3, 3, 0, 0, 7, 1, 4, 5, 3, 1, 1, 2, 2, 7, 5, 2, 4, 2, 3, 3, 2, 2, 7, 5, 4, 3, 3, 3, 3, 2, 2, 7, 5, 4, 4, 4, 3, 3, 2, 2, 7, 5, 4, 5, 3, 5, 1, 2, 2, 7, 6, 4, 6, 3, 1, 6, 2, 2, 7, 5, 7, 4, 2, 3, 3, 7, 0, 8, 5, 8, 4, 2, 3, 3, 0, 8],
  demands := [(0, 1), (0, 3), (1, 2), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(53, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0455_valid : lpqSparseCertificateCheck lpqK7Order9Cert0455 = true := by
  decide +kernel

theorem lpqK7Order9Cert0455_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0455 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0455_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0455.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0455 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0455 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0455 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0455 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0455 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0455 lpqK7Order9Cert0455_semantic_valid) s

theorem lpqK7Order9Cert0455_real_primal_bound (x : Fin lpqK7Order9Cert0455.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0455 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0455 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0455 lpqK7Order9Cert0455_valid x h

def lpqK7Order9Cert0456 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1183,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 5, 4, 3, 2, 4, 1, 1, 3, 0, 2, 3, 2, 1, 1, 2, 2, 5, 2, 0, 1, 2, 3, 1, 4, 4, 4, 3, 1, 0, 1, 2, 2, 3, 3, 3, 2, 2, 1, 0, 1, 1, 2, 2, 2, 1, 3, 2, 1, 0, 2, 1, 1, 4, 1, 1, 2, 1, 2, 0, 3, 3, 1, 2, 4, 3, 2, 1, 3, 0, 2, 1, 2, 4, 3, 2, 1, 3, 2, 0],
  parents := [0, 5, 6, 4, 5, 7, 1, 0, 0, 7, 1, 6, 4, 5, 1, 1, 5, 5, 7, 6, 2, 2, 3, 4, 2, 5, 5, 7, 6, 3, 3, 3, 4, 2, 5, 5, 7, 5, 3, 4, 4, 4, 4, 5, 5, 7, 5, 6, 4, 5, 5, 1, 5, 5, 7, 6, 6, 2, 6, 1, 6, 5, 5, 7, 5, 6, 4, 5, 7, 1, 7, 0, 8, 5, 6, 4, 5, 8, 1, 0, 8],
  demands := [(0, 3), (0, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(46, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0456_valid : lpqSparseCertificateCheck lpqK7Order9Cert0456 = true := by
  decide +kernel

theorem lpqK7Order9Cert0456_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0456 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0456_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0456.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0456 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0456 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0456 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0456 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0456 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0456 lpqK7Order9Cert0456_semantic_valid) s

theorem lpqK7Order9Cert0456_real_primal_bound (x : Fin lpqK7Order9Cert0456.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0456 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0456 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0456 lpqK7Order9Cert0456_valid x h

def lpqK7Order9Cert0457 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1184,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 2, 3, 3, 1, 1, 4, 0, 4, 3, 2, 1, 1, 3, 3, 2, 4, 0, 1, 2, 3, 3, 1, 1, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 3, 1, 3, 2, 1, 0, 2, 2, 2, 3, 1, 3, 2, 1, 2, 0, 2, 2, 1, 3, 1, 2, 1, 2, 2, 0, 2, 1, 3, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 5, 7, 2, 7, 4, 4, 0, 0, 7, 1, 3, 4, 5, 1, 1, 4, 4, 7, 5, 2, 2, 3, 4, 4, 2, 2, 7, 5, 3, 3, 3, 4, 4, 2, 2, 7, 5, 3, 4, 4, 4, 4, 4, 4, 7, 5, 3, 4, 5, 5, 1, 4, 4, 7, 6, 3, 4, 6, 1, 6, 4, 4, 7, 5, 7, 2, 7, 4, 4, 7, 0, 8, 5, 8, 2, 8, 4, 4, 0, 8],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0457_valid : lpqSparseCertificateCheck lpqK7Order9Cert0457 = true := by
  decide +kernel

theorem lpqK7Order9Cert0457_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0457 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0457_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0457.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0457 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0457 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0457 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0457 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0457 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0457 lpqK7Order9Cert0457_semantic_valid) s

theorem lpqK7Order9Cert0457_real_primal_bound (x : Fin lpqK7Order9Cert0457.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0457 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0457 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0457 lpqK7Order9Cert0457_valid x h

def lpqK7Order9Cert0458 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1185,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 3, 5, 4, 4, 1, 1, 6, 0, 4, 3, 1, 2, 2, 5, 5, 2, 4, 0, 1, 3, 2, 2, 1, 1, 3, 3, 1, 0, 2, 1, 1, 2, 2, 5, 1, 3, 2, 0, 1, 1, 4, 4, 4, 2, 2, 1, 1, 0, 2, 3, 3, 4, 2, 2, 1, 1, 2, 0, 3, 3, 1, 5, 1, 2, 4, 3, 3, 0, 2, 1, 5, 1, 2, 4, 3, 3, 2, 0],
  parents := [0, 4, 7, 2, 5, 3, 3, 0, 0, 7, 1, 3, 5, 1, 4, 4, 2, 2, 7, 4, 2, 2, 5, 3, 3, 2, 2, 7, 4, 3, 3, 5, 3, 3, 2, 2, 7, 4, 3, 5, 4, 4, 4, 2, 2, 7, 4, 3, 5, 5, 5, 3, 2, 2, 7, 4, 3, 6, 6, 3, 6, 2, 2, 7, 4, 7, 2, 5, 3, 3, 7, 0, 8, 4, 8, 2, 5, 3, 3, 0, 8],
  demands := [(0, 1), (0, 5), (0, 6), (1, 2), (4, 7), (4, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0458_valid : lpqSparseCertificateCheck lpqK7Order9Cert0458 = true := by
  decide +kernel

theorem lpqK7Order9Cert0458_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0458 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0458_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0458.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0458 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0458 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0458 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0458 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0458 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0458 lpqK7Order9Cert0458_semantic_valid) s

theorem lpqK7Order9Cert0458_real_primal_bound (x : Fin lpqK7Order9Cert0458.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0458 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0458 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0458 lpqK7Order9Cert0458_valid x h

def lpqK7Order9Cert0459 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1188,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 4, 4, 1, 1, 3, 0, 3, 4, 1, 5, 5, 2, 2, 2, 3, 0, 1, 2, 2, 2, 1, 1, 3, 4, 1, 0, 3, 1, 1, 2, 2, 2, 1, 2, 3, 0, 4, 4, 1, 1, 4, 5, 2, 1, 4, 0, 2, 3, 3, 4, 5, 2, 1, 4, 2, 0, 3, 3, 1, 2, 1, 2, 1, 3, 3, 0, 2, 1, 2, 1, 2, 1, 3, 3, 2, 0],
  parents := [0, 4, 7, 2, 7, 3, 3, 0, 0, 7, 1, 7, 2, 1, 3, 3, 4, 4, 7, 4, 2, 2, 7, 3, 3, 2, 2, 7, 4, 3, 3, 7, 3, 3, 2, 2, 7, 4, 7, 2, 4, 3, 3, 4, 4, 7, 4, 3, 5, 7, 5, 3, 2, 2, 7, 4, 3, 6, 7, 3, 6, 2, 2, 7, 4, 7, 2, 7, 3, 3, 7, 0, 8, 4, 8, 2, 8, 3, 3, 0, 8],
  demands := [(0, 5), (0, 6), (1, 3), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(52, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0459_valid : lpqSparseCertificateCheck lpqK7Order9Cert0459 = true := by
  decide +kernel

theorem lpqK7Order9Cert0459_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0459 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0459_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0459.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0459 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0459 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0459 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0459 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0459 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0459 lpqK7Order9Cert0459_semantic_valid) s

theorem lpqK7Order9Cert0459_real_primal_bound (x : Fin lpqK7Order9Cert0459.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0459 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0459 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0459 lpqK7Order9Cert0459_valid x h

def lpqK7Order9Cert0460 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1189,
  edges := [(0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 4, 4, 1, 1, 3, 0, 3, 2, 1, 1, 1, 2, 2, 2, 3, 0, 1, 2, 4, 4, 1, 1, 3, 2, 1, 0, 1, 3, 3, 2, 2, 2, 1, 2, 1, 0, 2, 2, 1, 1, 4, 1, 4, 3, 2, 0, 2, 3, 3, 4, 1, 4, 3, 2, 2, 0, 3, 3, 1, 2, 1, 2, 1, 3, 3, 0, 2, 1, 2, 1, 2, 1, 3, 3, 2, 0],
  parents := [0, 4, 7, 2, 7, 1, 1, 0, 0, 7, 1, 3, 4, 1, 1, 1, 4, 4, 7, 4, 2, 2, 3, 1, 1, 2, 2, 7, 4, 3, 3, 3, 1, 1, 2, 2, 7, 4, 3, 4, 4, 1, 1, 4, 4, 7, 5, 3, 4, 1, 5, 1, 4, 4, 7, 6, 3, 4, 1, 1, 6, 4, 4, 7, 4, 7, 2, 7, 1, 1, 7, 0, 8, 4, 8, 2, 8, 1, 1, 0, 8],
  demands := [(0, 5), (0, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0460_valid : lpqSparseCertificateCheck lpqK7Order9Cert0460 = true := by
  decide +kernel

theorem lpqK7Order9Cert0460_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0460 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0460_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0460.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0460 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0460 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0460 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0460 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0460 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0460 lpqK7Order9Cert0460_semantic_valid) s

theorem lpqK7Order9Cert0460_real_primal_bound (x : Fin lpqK7Order9Cert0460.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0460 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0460 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0460 lpqK7Order9Cert0460_valid x h

def lpqK7Order9Cert0461 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1191,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 4, 4, 1, 1, 4, 0, 3, 2, 1, 2, 2, 3, 3, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 2, 1, 0, 1, 1, 2, 2, 4, 2, 1, 2, 1, 0, 2, 3, 3, 4, 2, 1, 2, 1, 2, 0, 3, 3, 1, 3, 2, 1, 2, 3, 3, 0, 2, 1, 3, 2, 1, 2, 3, 3, 2, 0],
  parents := [0, 4, 3, 7, 3, 2, 2, 0, 0, 7, 1, 3, 4, 1, 4, 4, 3, 3, 7, 4, 2, 2, 3, 2, 2, 3, 3, 7, 4, 3, 3, 3, 2, 2, 3, 3, 7, 4, 3, 4, 4, 4, 4, 3, 3, 7, 4, 5, 2, 5, 5, 2, 3, 3, 7, 4, 6, 2, 6, 2, 6, 3, 3, 7, 4, 3, 7, 3, 2, 2, 7, 0, 8, 4, 3, 8, 3, 2, 2, 0, 8],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0461_valid : lpqSparseCertificateCheck lpqK7Order9Cert0461 = true := by
  decide +kernel

theorem lpqK7Order9Cert0461_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0461 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0461_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0461.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0461 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0461 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0461 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0461 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0461 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0461 lpqK7Order9Cert0461_semantic_valid) s

theorem lpqK7Order9Cert0461_real_primal_bound (x : Fin lpqK7Order9Cert0461.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0461 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0461 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0461 lpqK7Order9Cert0461_valid x h

def lpqK7Order9Cert0462 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1192,
  edges := [(0, 8), (1, 4), (2, 3), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 2, 2, 3, 1, 4, 0, 4, 5, 1, 2, 4, 3, 3, 4, 4, 0, 1, 3, 2, 2, 1, 3, 3, 5, 1, 0, 4, 3, 1, 2, 2, 3, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 2, 4, 2, 1, 3, 2, 0, 1, 1, 3, 3, 1, 2, 2, 1, 1, 0, 2, 1, 3, 3, 2, 2, 1, 1, 2, 0],
  parents := [0, 4, 7, 6, 5, 8, 8, 5, 0, 8, 1, 7, 2, 1, 4, 7, 5, 5, 8, 4, 2, 2, 5, 7, 3, 2, 6, 8, 4, 3, 3, 5, 7, 3, 2, 6, 8, 4, 7, 2, 4, 4, 7, 5, 5, 8, 4, 7, 2, 5, 5, 7, 5, 5, 8, 4, 3, 6, 5, 7, 6, 6, 6, 8, 4, 7, 2, 5, 7, 7, 7, 5, 8, 4, 7, 6, 5, 8, 8, 5, 8],
  demands := [(0, 1), (0, 2), (1, 2), (1, 6), (3, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0462_valid : lpqSparseCertificateCheck lpqK7Order9Cert0462 = true := by
  decide +kernel

theorem lpqK7Order9Cert0462_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0462 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0462_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0462.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0462 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0462 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0462 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0462 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0462 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0462 lpqK7Order9Cert0462_semantic_valid) s

theorem lpqK7Order9Cert0462_real_primal_bound (x : Fin lpqK7Order9Cert0462.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0462 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0462 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0462 lpqK7Order9Cert0462_valid x h

def lpqK7Order9Cert0463 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1193,
  edges := [(0, 7), (1, 4), (1, 8), (2, 3), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 2, 2, 1, 3, 4, 0, 2, 3, 1, 2, 2, 3, 1, 4, 2, 0, 1, 3, 2, 2, 3, 1, 3, 3, 1, 0, 4, 3, 1, 2, 2, 3, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 1, 3, 3, 2, 2, 1, 1, 0, 2, 3, 1, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 4, 8, 6, 5, 7, 7, 0, 5, 7, 1, 8, 2, 1, 4, 8, 5, 1, 7, 8, 2, 2, 1, 8, 3, 6, 2, 7, 8, 3, 3, 1, 8, 3, 6, 2, 7, 4, 8, 2, 4, 4, 8, 5, 1, 7, 4, 8, 6, 5, 5, 7, 5, 5, 7, 8, 3, 6, 5, 7, 6, 6, 6, 7, 4, 8, 6, 5, 7, 7, 7, 5, 7, 8, 8, 2, 1, 8, 8, 5, 8],
  demands := [(0, 1), (0, 2), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0463_valid : lpqSparseCertificateCheck lpqK7Order9Cert0463 = true := by
  decide +kernel

theorem lpqK7Order9Cert0463_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0463 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0463_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0463.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0463 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0463 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0463 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0463 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0463 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0463 lpqK7Order9Cert0463_semantic_valid) s

theorem lpqK7Order9Cert0463_real_primal_bound (x : Fin lpqK7Order9Cert0463.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0463 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0463 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0463 lpqK7Order9Cert0463_valid x h

def lpqK7Order9Cert0464 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1194,
  edges := [(0, 4), (1, 7), (1, 8), (2, 3), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 5, 1, 2, 4, 3, 3, 4, 0, 2, 3, 3, 2, 2, 1, 1, 4, 2, 0, 1, 3, 2, 2, 3, 1, 5, 3, 1, 0, 4, 3, 1, 2, 2, 1, 3, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 4, 2, 2, 1, 3, 2, 0, 1, 1, 3, 1, 3, 2, 2, 1, 1, 0, 2, 3, 1, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 8, 6, 0, 4, 7, 5, 5, 4, 1, 8, 6, 5, 7, 7, 1, 1, 4, 8, 2, 2, 5, 8, 3, 6, 2, 4, 8, 3, 3, 5, 8, 3, 6, 2, 4, 7, 8, 6, 4, 4, 7, 5, 5, 4, 7, 8, 6, 5, 5, 7, 5, 5, 4, 7, 3, 6, 5, 7, 6, 6, 6, 4, 7, 8, 6, 5, 7, 7, 7, 1, 4, 8, 8, 2, 5, 8, 8, 1, 8],
  demands := [(0, 1), (0, 2), (0, 6), (3, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0464_valid : lpqSparseCertificateCheck lpqK7Order9Cert0464 = true := by
  decide +kernel

theorem lpqK7Order9Cert0464_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0464 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0464_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0464.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0464 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0464 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0464 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0464 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0464 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0464 lpqK7Order9Cert0464_semantic_valid) s

theorem lpqK7Order9Cert0464_real_primal_bound (x : Fin lpqK7Order9Cert0464.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0464 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0464 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0464 lpqK7Order9Cert0464_valid x h

def lpqK7Order9Cert0465 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1195,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 7), (3, 5), (3, 8), (4, 5), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 2, 2, 0, 4, 2, 3, 1, 1, 3, 2, 2, 4, 0, 2, 1, 3, 3, 1, 2, 4, 2, 2, 0, 1, 3, 1, 3, 3, 3, 3, 1, 1, 0, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 7, 4, 2, 0, 0, 8, 1, 6, 8, 7, 3, 1, 2, 1, 7, 6, 2, 8, 7, 4, 2, 2, 1, 8, 8, 7, 3, 5, 3, 1, 4, 3, 7, 8, 7, 5, 4, 4, 2, 4, 3, 8, 8, 7, 5, 5, 5, 1, 4, 3, 8, 6, 6, 8, 7, 3, 6, 2, 1, 7, 8, 7, 8, 7, 4, 2, 7, 0, 8, 8, 7, 8, 7, 3, 1, 0, 8],
  demands := [(1, 4), (2, 3), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0465_valid : lpqSparseCertificateCheck lpqK7Order9Cert0465 = true := by
  decide +kernel

theorem lpqK7Order9Cert0465_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0465 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0465_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0465.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0465 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0465 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0465 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0465 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0465 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0465 lpqK7Order9Cert0465_semantic_valid) s

theorem lpqK7Order9Cert0465_real_primal_bound (x : Fin lpqK7Order9Cert0465.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0465 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0465 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0465 lpqK7Order9Cert0465_valid x h

def lpqK7Order9Cert0466 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1196,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 2, 1, 1, 2, 0, 2, 2, 3, 1, 2, 3, 1, 2, 2, 0, 4, 3, 1, 2, 1, 3, 2, 2, 4, 0, 1, 3, 2, 3, 1, 3, 3, 3, 1, 0, 4, 1, 2, 2, 3, 1, 1, 3, 4, 0, 3, 2, 2, 2, 2, 2, 2, 1, 3, 0, 1, 1, 1, 3, 1, 3, 2, 2, 1, 0, 2, 1, 1, 3, 1, 2, 2, 1, 2, 0],
  parents := [0, 8, 7, 8, 6, 2, 7, 0, 0, 8, 1, 5, 8, 3, 1, 8, 2, 1, 7, 5, 2, 8, 6, 2, 7, 2, 1, 8, 8, 7, 3, 3, 1, 4, 6, 3, 8, 8, 7, 4, 4, 1, 4, 6, 3, 8, 5, 5, 8, 3, 5, 8, 2, 1, 7, 8, 7, 4, 6, 2, 6, 6, 6, 7, 8, 7, 8, 6, 2, 7, 7, 0, 8, 8, 7, 8, 3, 1, 8, 0, 8],
  demands := [(2, 3), (4, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0466_valid : lpqSparseCertificateCheck lpqK7Order9Cert0466 = true := by
  decide +kernel

theorem lpqK7Order9Cert0466_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0466 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0466_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0466.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0466 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0466 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0466 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0466 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0466 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0466 lpqK7Order9Cert0466_semantic_valid) s

theorem lpqK7Order9Cert0466_real_primal_bound (x : Fin lpqK7Order9Cert0466.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0466 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0466 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0466 lpqK7Order9Cert0466_valid x h

def lpqK7Order9Cert0467 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1197,
  edges := [(0, 7), (0, 8), (1, 4), (1, 8), (2, 3), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 0, 2, 3, 1, 2, 2, 3, 1, 2, 2, 0, 1, 3, 2, 2, 3, 1, 3, 3, 1, 0, 4, 3, 1, 2, 2, 3, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 1, 3, 3, 2, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 8, 8, 6, 5, 7, 7, 0, 0, 8, 1, 8, 2, 1, 4, 8, 5, 1, 8, 8, 2, 2, 1, 8, 3, 6, 2, 8, 8, 3, 3, 1, 8, 3, 6, 2, 8, 4, 8, 2, 4, 4, 8, 5, 1, 7, 4, 8, 6, 5, 5, 7, 5, 5, 7, 8, 3, 6, 5, 7, 6, 6, 6, 7, 8, 8, 6, 5, 7, 7, 7, 0, 8, 8, 8, 2, 1, 8, 8, 0, 8],
  demands := [(3, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0467_valid : lpqSparseCertificateCheck lpqK7Order9Cert0467 = true := by
  decide +kernel

theorem lpqK7Order9Cert0467_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0467 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0467_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0467.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0467 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0467 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0467 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0467 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0467 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0467 lpqK7Order9Cert0467_semantic_valid) s

theorem lpqK7Order9Cert0467_real_primal_bound (x : Fin lpqK7Order9Cert0467.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0467 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0467 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0467 lpqK7Order9Cert0467_valid x h

def lpqK7Order9Cert0468 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1202,
  edges := [(0, 7), (0, 8), (1, 6), (2, 3), (2, 5), (3, 4), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 3, 2, 1, 1, 3, 0, 3, 4, 3, 2, 1, 2, 2, 4, 3, 0, 1, 2, 1, 2, 3, 3, 3, 4, 1, 0, 1, 2, 3, 2, 2, 2, 3, 2, 1, 0, 1, 2, 1, 1, 3, 2, 1, 2, 1, 0, 1, 2, 2, 2, 1, 2, 3, 2, 1, 0, 1, 1, 1, 2, 3, 2, 1, 2, 1, 0, 2, 1, 2, 3, 2, 1, 2, 1, 2, 0],
  parents := [0, 6, 3, 4, 7, 4, 7, 0, 0, 7, 1, 5, 2, 5, 6, 1, 6, 6, 7, 6, 2, 2, 3, 2, 5, 4, 4, 7, 6, 3, 3, 3, 2, 5, 4, 4, 7, 6, 3, 4, 4, 4, 5, 4, 4, 7, 6, 5, 2, 5, 5, 5, 4, 4, 7, 6, 5, 2, 5, 6, 6, 6, 6, 7, 6, 3, 4, 7, 4, 7, 7, 0, 8, 6, 3, 4, 8, 4, 8, 0, 8],
  demands := [(0, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0468_valid : lpqSparseCertificateCheck lpqK7Order9Cert0468 = true := by
  decide +kernel

theorem lpqK7Order9Cert0468_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0468 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0468_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0468.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0468 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0468 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0468 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0468 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0468 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0468 lpqK7Order9Cert0468_semantic_valid) s

theorem lpqK7Order9Cert0468_real_primal_bound (x : Fin lpqK7Order9Cert0468.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0468 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0468 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0468 lpqK7Order9Cert0468_valid x h

def lpqK7Order9Cert0469 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1203,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 2, 2, 1, 1, 3, 0, 5, 3, 4, 1, 1, 2, 2, 4, 5, 0, 2, 1, 4, 4, 3, 3, 2, 3, 2, 0, 1, 2, 2, 1, 1, 3, 4, 1, 1, 0, 3, 3, 2, 2, 2, 1, 4, 2, 3, 0, 2, 1, 1, 2, 1, 4, 2, 3, 2, 0, 1, 1, 1, 2, 3, 1, 2, 1, 1, 0, 2, 1, 2, 3, 1, 2, 1, 1, 2, 0],
  parents := [0, 5, 4, 7, 3, 7, 7, 0, 0, 7, 1, 4, 7, 3, 1, 1, 5, 5, 7, 5, 2, 4, 2, 7, 7, 3, 3, 7, 5, 4, 3, 3, 7, 7, 3, 3, 7, 5, 4, 4, 4, 7, 7, 3, 3, 7, 5, 4, 7, 3, 5, 1, 5, 5, 7, 6, 4, 7, 3, 1, 6, 6, 6, 7, 5, 4, 7, 3, 7, 7, 7, 0, 8, 5, 4, 8, 3, 8, 8, 0, 8],
  demands := [(0, 2), (1, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0469_valid : lpqSparseCertificateCheck lpqK7Order9Cert0469 = true := by
  decide +kernel

theorem lpqK7Order9Cert0469_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0469 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0469_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0469.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0469 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0469 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0469 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0469 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0469 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0469 lpqK7Order9Cert0469_semantic_valid) s

theorem lpqK7Order9Cert0469_real_primal_bound (x : Fin lpqK7Order9Cert0469.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0469 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0469 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0469 lpqK7Order9Cert0469_valid x h

def lpqK7Order9Cert0470 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1204,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 4, 2, 2, 1, 1, 3, 0, 2, 2, 3, 1, 1, 2, 2, 3, 2, 0, 2, 1, 3, 1, 2, 2, 3, 2, 2, 0, 1, 1, 3, 2, 2, 4, 3, 1, 1, 0, 2, 2, 3, 3, 2, 1, 3, 1, 2, 0, 2, 1, 1, 2, 1, 1, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 3, 1, 1, 0, 2, 1, 2, 2, 2, 3, 1, 1, 2, 0],
  parents := [0, 5, 6, 5, 3, 7, 7, 0, 0, 7, 1, 6, 5, 3, 1, 1, 5, 5, 7, 6, 2, 4, 2, 3, 2, 6, 6, 7, 5, 4, 3, 3, 3, 2, 5, 5, 7, 6, 4, 4, 4, 3, 2, 6, 6, 7, 5, 6, 5, 3, 5, 1, 5, 5, 7, 6, 6, 5, 2, 1, 6, 6, 6, 7, 5, 6, 5, 3, 7, 7, 7, 0, 8, 5, 6, 5, 3, 8, 8, 0, 8],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0470_valid : lpqSparseCertificateCheck lpqK7Order9Cert0470 = true := by
  decide +kernel

theorem lpqK7Order9Cert0470_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0470 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0470_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0470.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0470 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0470 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0470 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0470 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0470 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0470 lpqK7Order9Cert0470_semantic_valid) s

theorem lpqK7Order9Cert0470_real_primal_bound (x : Fin lpqK7Order9Cert0470.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0470 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0470 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0470 lpqK7Order9Cert0470_valid x h

def lpqK7Order9Cert0471 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1205,
  edges := [(0, 7), (0, 8), (1, 4), (1, 8), (2, 3), (2, 7), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 0, 4, 3, 1, 2, 2, 3, 1, 2, 4, 0, 1, 3, 2, 2, 1, 3, 3, 3, 1, 0, 4, 3, 1, 2, 2, 3, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 1, 3, 1, 2, 2, 1, 1, 0, 2, 1, 1, 3, 2, 2, 1, 1, 2, 0],
  parents := [0, 8, 7, 2, 5, 7, 7, 0, 0, 8, 1, 7, 6, 1, 4, 8, 5, 1, 7, 8, 2, 2, 5, 7, 3, 2, 6, 7, 8, 3, 3, 5, 7, 3, 2, 6, 8, 4, 7, 6, 4, 4, 8, 5, 1, 7, 4, 7, 2, 5, 5, 7, 5, 5, 7, 8, 3, 6, 5, 7, 6, 6, 6, 7, 8, 7, 2, 5, 7, 7, 7, 0, 8, 8, 7, 6, 1, 8, 8, 0, 8],
  demands := [(1, 2), (3, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0471_valid : lpqSparseCertificateCheck lpqK7Order9Cert0471 = true := by
  decide +kernel

theorem lpqK7Order9Cert0471_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0471 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0471_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0471.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0471 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0471 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0471 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0471 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0471 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0471 lpqK7Order9Cert0471_semantic_valid) s

theorem lpqK7Order9Cert0471_real_primal_bound (x : Fin lpqK7Order9Cert0471.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0471 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0471 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0471 lpqK7Order9Cert0471_valid x h

def lpqK7Order9Cert0472 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1206,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 3, 2, 2, 1, 1, 3, 0, 2, 3, 2, 1, 1, 2, 2, 3, 2, 0, 1, 2, 3, 1, 2, 2, 4, 3, 1, 0, 1, 2, 2, 3, 3, 3, 2, 2, 1, 0, 1, 1, 2, 2, 2, 1, 3, 2, 1, 0, 2, 1, 1, 2, 1, 1, 2, 1, 2, 0, 1, 1, 1, 2, 2, 3, 2, 1, 1, 0, 2, 1, 2, 2, 3, 2, 1, 1, 2, 0],
  parents := [0, 5, 6, 4, 5, 7, 7, 0, 0, 7, 1, 6, 4, 5, 1, 1, 5, 5, 7, 6, 2, 2, 3, 4, 2, 6, 6, 7, 6, 3, 3, 3, 4, 2, 6, 6, 7, 5, 3, 4, 4, 4, 4, 5, 5, 7, 5, 6, 4, 5, 5, 1, 5, 5, 7, 6, 6, 2, 6, 1, 6, 6, 6, 7, 5, 6, 4, 5, 7, 7, 7, 0, 8, 5, 6, 4, 5, 8, 8, 0, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0472_valid : lpqSparseCertificateCheck lpqK7Order9Cert0472 = true := by
  decide +kernel

theorem lpqK7Order9Cert0472_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0472 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0472_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0472.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0472 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0472 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0472 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0472 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0472 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0472 lpqK7Order9Cert0472_semantic_valid) s

theorem lpqK7Order9Cert0472_real_primal_bound (x : Fin lpqK7Order9Cert0472.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0472 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0472 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0472 lpqK7Order9Cert0472_valid x h

def lpqK7Order9Cert0473 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1207,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 2, 1, 1, 3, 0, 4, 3, 3, 1, 1, 2, 2, 3, 4, 0, 1, 1, 3, 3, 2, 2, 2, 3, 1, 0, 2, 2, 2, 1, 1, 2, 3, 1, 2, 0, 2, 2, 1, 1, 2, 1, 3, 2, 2, 0, 2, 1, 1, 2, 1, 3, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 1, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 5, 3, 7, 7, 7, 7, 0, 0, 7, 1, 3, 7, 7, 1, 1, 5, 5, 7, 5, 2, 2, 2, 7, 7, 3, 3, 7, 5, 3, 3, 2, 7, 7, 3, 3, 7, 5, 4, 2, 4, 7, 7, 4, 4, 7, 5, 3, 7, 7, 5, 1, 5, 5, 7, 6, 3, 7, 7, 1, 6, 6, 6, 7, 5, 3, 7, 7, 7, 7, 7, 0, 8, 5, 3, 8, 8, 8, 8, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0473_valid : lpqSparseCertificateCheck lpqK7Order9Cert0473 = true := by
  decide +kernel

theorem lpqK7Order9Cert0473_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0473 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0473_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0473.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0473 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0473 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0473 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0473 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0473 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0473 lpqK7Order9Cert0473_semantic_valid) s

theorem lpqK7Order9Cert0473_real_primal_bound (x : Fin lpqK7Order9Cert0473.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0473 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0473 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0473 lpqK7Order9Cert0473_valid x h

def lpqK7Order9Cert0474 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1212,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 4, 4, 1, 1, 3, 0, 3, 2, 1, 3, 3, 2, 2, 2, 3, 0, 1, 2, 2, 2, 1, 1, 3, 2, 1, 0, 1, 1, 1, 2, 2, 2, 1, 2, 1, 0, 2, 2, 1, 1, 4, 3, 2, 1, 2, 0, 2, 3, 3, 4, 3, 2, 1, 2, 2, 0, 3, 3, 1, 2, 1, 2, 1, 3, 3, 0, 2, 1, 2, 1, 2, 1, 3, 3, 2, 0],
  parents := [0, 4, 7, 2, 7, 3, 3, 0, 0, 7, 1, 3, 4, 1, 3, 3, 4, 4, 7, 4, 2, 2, 3, 3, 3, 2, 2, 7, 4, 3, 3, 3, 3, 3, 2, 2, 7, 4, 3, 4, 4, 3, 3, 4, 4, 7, 4, 3, 5, 3, 5, 3, 2, 2, 7, 4, 3, 6, 3, 3, 6, 2, 2, 7, 4, 7, 2, 7, 3, 3, 7, 0, 8, 4, 8, 2, 8, 3, 3, 0, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0474_valid : lpqSparseCertificateCheck lpqK7Order9Cert0474 = true := by
  decide +kernel

theorem lpqK7Order9Cert0474_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0474 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0474_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0474.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0474 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0474 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0474 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0474 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0474 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0474 lpqK7Order9Cert0474_semantic_valid) s

theorem lpqK7Order9Cert0474_real_primal_bound (x : Fin lpqK7Order9Cert0474.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0474 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0474 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0474 lpqK7Order9Cert0474_valid x h

def lpqK7Order9Cert0475 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1214,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 1, 2, 2, 3, 3, 2, 0, 2, 3, 1, 2, 2, 1, 1, 4, 2, 0, 1, 3, 2, 2, 1, 1, 3, 3, 1, 0, 2, 1, 1, 2, 2, 1, 1, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 3, 3, 2, 2, 2, 1, 1, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 0, 2, 3, 1, 1, 2, 2, 3, 3, 2, 0],
  parents := [0, 4, 7, 5, 0, 4, 4, 1, 1, 4, 1, 7, 5, 1, 4, 4, 1, 1, 4, 7, 2, 2, 5, 3, 3, 2, 2, 4, 7, 3, 3, 5, 3, 3, 2, 2, 4, 4, 7, 5, 4, 4, 4, 1, 1, 4, 4, 3, 5, 5, 5, 3, 2, 2, 4, 4, 3, 6, 6, 3, 6, 2, 2, 4, 7, 7, 2, 1, 4, 4, 7, 1, 4, 8, 8, 2, 1, 4, 4, 1, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0475_valid : lpqSparseCertificateCheck lpqK7Order9Cert0475 = true := by
  decide +kernel

theorem lpqK7Order9Cert0475_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0475 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0475_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0475.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0475 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0475 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0475 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0475 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0475 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0475 lpqK7Order9Cert0475_semantic_valid) s

theorem lpqK7Order9Cert0475_real_primal_bound (x : Fin lpqK7Order9Cert0475.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0475 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0475 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0475 lpqK7Order9Cert0475_valid x h

def lpqK7Order9Cert0476 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1216,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 2, 2, 3, 3, 2, 0, 3, 2, 1, 2, 2, 1, 1, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 3, 3, 2, 2, 1, 2, 1, 2, 0, 3, 3, 3, 1, 2, 1, 2, 3, 3, 0, 2, 3, 1, 2, 1, 2, 3, 3, 2, 0],
  parents := [0, 4, 3, 4, 0, 4, 4, 1, 1, 4, 1, 3, 4, 1, 4, 4, 1, 1, 4, 4, 2, 2, 3, 2, 2, 3, 3, 4, 4, 3, 3, 3, 2, 2, 3, 3, 4, 4, 3, 4, 4, 4, 4, 1, 1, 4, 4, 5, 2, 5, 5, 2, 3, 3, 4, 4, 6, 2, 6, 2, 6, 3, 3, 4, 7, 3, 7, 1, 4, 4, 7, 1, 4, 8, 3, 8, 1, 4, 4, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0476_valid : lpqSparseCertificateCheck lpqK7Order9Cert0476 = true := by
  decide +kernel

theorem lpqK7Order9Cert0476_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0476 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0476_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0476.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0476 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0476 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0476 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0476 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0476 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0476 lpqK7Order9Cert0476_semantic_valid) s

theorem lpqK7Order9Cert0476_real_primal_bound (x : Fin lpqK7Order9Cert0476.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0476 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0476 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0476 lpqK7Order9Cert0476_valid x h

def lpqK7Order9Cert0477 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1222,
  edges := [(0, 5), (0, 6), (1, 2), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 1, 1, 3, 3, 2, 0, 1, 2, 2, 3, 1, 3, 3, 3, 1, 0, 3, 1, 2, 2, 4, 4, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 3, 3, 1, 3, 2, 1, 1, 0, 2, 2, 2, 1, 1, 2, 1, 1, 2, 0, 2, 2, 3, 3, 4, 1, 3, 2, 2, 0, 2, 3, 3, 4, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 4, 5, 5, 0, 0, 3, 3, 6, 1, 1, 6, 2, 4, 1, 3, 3, 6, 2, 2, 6, 2, 4, 1, 3, 3, 5, 6, 4, 3, 5, 3, 3, 3, 3, 5, 2, 4, 5, 4, 4, 4, 3, 3, 5, 6, 4, 5, 5, 5, 0, 3, 3, 6, 6, 1, 6, 6, 0, 6, 3, 3, 5, 6, 4, 7, 5, 3, 3, 7, 3, 5, 6, 4, 8, 5, 3, 3, 3, 8],
  demands := [(2, 7), (2, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0477_valid : lpqSparseCertificateCheck lpqK7Order9Cert0477 = true := by
  decide +kernel

theorem lpqK7Order9Cert0477_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0477 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0477_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0477.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0477 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0477 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0477 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0477 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0477 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0477 lpqK7Order9Cert0477_semantic_valid) s

theorem lpqK7Order9Cert0477_real_primal_bound (x : Fin lpqK7Order9Cert0477.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0477 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0477 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0477 lpqK7Order9Cert0477_valid x h

def lpqK7Order9Cert0478 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1223,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 3, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 1, 3, 3, 3, 1, 3, 1, 1, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 6, 4, 0, 2, 2, 6, 1, 7, 5, 5, 1, 4, 3, 3, 6, 5, 2, 7, 6, 4, 2, 2, 2, 6, 5, 7, 3, 5, 3, 4, 3, 3, 6, 5, 6, 5, 4, 4, 4, 3, 3, 6, 5, 7, 5, 5, 5, 4, 3, 3, 6, 5, 6, 7, 6, 4, 6, 2, 2, 6, 5, 7, 7, 6, 3, 2, 7, 2, 6, 5, 8, 8, 6, 3, 2, 2, 8],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0478_valid : lpqSparseCertificateCheck lpqK7Order9Cert0478 = true := by
  decide +kernel

theorem lpqK7Order9Cert0478_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0478 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0478_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0478.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0478 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0478 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0478 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0478 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0478 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0478 lpqK7Order9Cert0478_semantic_valid) s

theorem lpqK7Order9Cert0478_real_primal_bound (x : Fin lpqK7Order9Cert0478.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0478 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0478 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0478 lpqK7Order9Cert0478_valid x h

def lpqK7Order9Cert0479 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1227,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 3, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 1, 3, 1, 1, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 3, 0, 2, 2, 6, 1, 6, 5, 5, 1, 3, 4, 4, 6, 5, 2, 6, 6, 3, 2, 2, 2, 6, 5, 6, 3, 5, 3, 3, 4, 4, 6, 5, 6, 5, 4, 4, 4, 4, 4, 6, 5, 6, 5, 5, 5, 3, 4, 4, 6, 5, 6, 6, 6, 3, 6, 2, 2, 6, 5, 7, 6, 7, 4, 2, 7, 2, 6, 5, 8, 6, 8, 4, 2, 2, 8],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0479_valid : lpqSparseCertificateCheck lpqK7Order9Cert0479 = true := by
  decide +kernel

theorem lpqK7Order9Cert0479_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0479 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0479_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0479.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0479 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0479 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0479 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0479 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0479 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0479 lpqK7Order9Cert0479_semantic_valid) s

theorem lpqK7Order9Cert0479_real_primal_bound (x : Fin lpqK7Order9Cert0479.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0479 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0479 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0479 lpqK7Order9Cert0479_valid x h

end Erdos23
